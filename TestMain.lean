import Leanquill
import LeanquillSqlite

open Leanquill
open LeanquillSqlite
open scoped Leanquill.Syntax

private abbrev itemsSchema : Schema :=
  [ .int "id" .primaryKey
  , .text "sku" .unique
  , .text "name"
  , .int "quantity"
  , .bool "active"
  ]

private abbrev notesSchema : Schema :=
  [ .int "id" .primaryKey
  , .int "item_id"
  , .nullText "body"
  ]

private abbrev tagsSchema : Schema :=
  [ .int "id" .primaryKey
  , .int "note_id"
  , .text "label"
  ]

private def items : Table "items" itemsSchema := {}
private def notes : Table "notes" notesSchema := {}
private def tags : Table "tags" tagsSchema := {}

private structure Item where
  id : Int64
  sku : String
  name : String
  quantity : Int64
  active : Bool
  deriving DecidableEq, Repr

private instance : FromRow Item (Schema.stripConstraints itemsSchema) where
  fromRow := fun (id, sku, name, quantity, active, ()) =>
    .ok { id, sku, name, quantity, active }

private def expect (cond : Bool) (msg : String) : IO Unit := do
  if !cond then
    throw (.userError s!"Assertion failed: {msg}")

private def expectThrows (action : IO α) (msg : String) : IO Unit := do
  let threw ←
    try
      let _ ← action
      pure false
    catch _ =>
      pure true
  if !threw then
    throw (.userError s!"Expected error but succeeded: {msg}")

private def testPureCompiler : IO Unit := do
  -- Identifier escaping round-trip & injectivity on tricky inputs
  let trickyIdents := [
    "users",
    "a\"b",
    "\"\"quoted\"\"",
    "table with spaces",
    "semi; -- comment /* block */",
    "日本語テーブル"
  ]
  for id in trickyIdents do
    expect (validIdent id) s!"validIdent should accept {repr id}"
    let q := quoteIdent id
    match unquoteIdent q.toList with
    | some (decoded, []) => expect (decoded == id) s!"unquoteIdent mismatch for {repr id}"
    | other => throw (.userError s!"unquoteIdent failed for {repr id}: {repr other}")

  expect (!validIdent "") "validIdent must reject empty string"
  expect (!validIdent (String.ofList ['a', Char.ofNat 0, 'b'])) "validIdent must reject NUL"

  -- Lexical + syntactic round-trip on a full LEFT JOIN query
  let q :=
    fromTable items
      |>.leftJoin notes (fun r => r.col "items" "id" ==. r.col "notes" "item_id")
      |>.where' (fun r => r.col "items" "name" like. "%tea%" &&. r.col "items" "quantity" >=. (2 : Int64))
      |>.orderBy (fun r => r.col "items" "id") .desc
      |>.limitOffset 5 1
      |>.select (fun r =>
        .cons "id" (r.col "items" "id")
          (.cons "name" (r.col "items" "name")
            (.single "body" (r.col "notes" "body"))))
  let toks := emitStmt q.toRaw
  expect (parseStmt toks == some q.toRaw) "parseStmt must invert emitStmt for LEFT JOIN"
  let (pieces, params) := assignSlots toks
  expect (pieceSlots pieces == List.range' 1 params.length) "slots must be contiguous 1..N"
  let sql := renderPieces pieces
  expect (lexPieces sql == some pieces) "lexPieces must invert renderPieces"

  -- Parameter erasure invariance (SQLi payload produces identical SQL string)
  let q1 :=
    fromTable items
      |>.where' (fun r => r.col "items" "name" ==. "Sencha")
      |>.selectAll
  let q2 :=
    fromTable items
      |>.where' (fun r => r.col "items" "name" ==. "'; DROP TABLE items; --")
      |>.selectAll
  match q1.compile, q2.compile with
  | .ok c1, .ok c2 =>
    expect (c1.sql == c2.sql) "SQL text must be identical across parameter values"
    expect (c1.params != c2.params) "Params must carry distinct values"
  | _, _ => throw (.userError "Expected compile to succeed")

  -- Parameter count limit enforcement (> 32766 rejected)
  let hugeParams : List TypedParam := List.replicate (maxSqliteParams + 1) ⟨.int, .int 1⟩
  let hugeRaw : RawStmt := .select {
    fromTable := "items"
    fromAlias := "items"
    projections := [⟨.col "items" "id", "id"⟩]
    whereCond := some (.inList (.col "items" "id") ⟨.int, .int 0⟩ hugeParams)
  }
  match compileRaw hugeRaw with
  | .error (.tooManyParams cnt lim) =>
    expect (cnt == maxSqliteParams + 2 && lim == maxSqliteParams) "Expected exact tooManyParams count"
  | other => throw (.userError s!"Expected tooManyParams, got {repr other}")

  -- Row decode / encode & error cases
  let rowVals : List SqlValue := [.int 1, .text "SKU", .text "Tea", .int 10, .bool true]
  match decodeRow itemsSchema rowVals with
  | .ok r => expect (encodeRow itemsSchema r == rowVals) "Row round-trip failed"
  | .error e => throw (.userError s!"decodeRow failed: {repr e}")
  match decodeRow itemsSchema [.null, .text "SKU", .text "Tea", .int 10, .bool true] with
  | .error (.unexpectedNull "id") => pure ()
  | _ => throw (.userError "NOT NULL column must reject NULL")
  match decodeRow itemsSchema [.int 1] with
  | .error (.arityMismatch 4 0) => pure ()
  | _ => throw (.userError "Arity mismatch check failed")

private def testSqliteExecution : IO Unit := do
  let db ← Database.openMemory

  -- 1. CREATE TABLE ... STRICT and PRAGMA table_info verification
  db.createTable (createTable items (ifNotExists := true))
  db.createTable (createTable notes (ifNotExists := true))
  db.createTable (createTable tags (ifNotExists := true))

  match ← db.verifyTableSchema items with
  | .ok () => pure ()
  | .error msg => throw (.userError s!"verifyTableSchema items failed: {msg}")

  let wrongSchema : Schema := [.int "id" .primaryKey, .text "wrong_col"]
  let wrongTable : Table "items" wrongSchema := {}
  match ← db.verifyTableSchema wrongTable with
  | .error _ => pure ()
  | .ok () => throw (.userError "verifyTableSchema must detect mismatched columns")

  -- 2. INSERT ... RETURNING into Lean structure
  let sencha : Item ← db.insertReturningOneAs
    (insertInto items
      |>.col "sku" "TEA-01"
      |>.col "name" "Sencha"
      |>.col "quantity" (12 : Int64)
      |>.col "active" true
      |>.returningAll)
  expect (sencha.id == 1 && sencha.sku == "TEA-01" && sencha.active == true) "Inserted sencha mismatch"

  let matcha : Item ← db.insertReturningOneAs
    (insertInto items
      |>.col "sku" "TEA-02"
      |>.col "name" "Matcha"
      |>.col "quantity" (5 : Int64)
      |>.col "active" false
      |>.returningAll)
  expect (matcha.id == 2 && matcha.active == false) "Inserted matcha mismatch"

  -- 3. ON CONFLICT DO NOTHING and ON CONFLICT DO UPDATE ... RETURNING
  let ignored ← db.execInsert
    (insertInto items
      |>.col "sku" "TEA-01"
      |>.col "name" "Duplicate"
      |>.col "quantity" (99 : Int64)
      |>.col "active" true
      |>.onConflictDoNothing ["sku"])
  expect (ignored == 0) "ON CONFLICT DO NOTHING should affect 0 rows"

  let upserted : Item ← db.insertReturningOneAs
    (insertInto items
      |>.col "sku" "TEA-01"
      |>.col "name" "Sencha"
      |>.col "quantity" (20 : Int64)
      |>.col "active" true
      |>.onConflictDoUpdate ["sku"] (fun u => u.set "quantity" (20 : Int64))
      |>.returningAll)
  expect (upserted.id == 1 && upserted.quantity == 20) "UPSERT quantity mismatch"

  -- 4. Primary-key lookup, LIKE search, IN list (non-empty and empty), LIMIT/OFFSET
  let byPk : Option Item ← db.queryOneAs
    (fromTable items
      |>.where' (fun r => r.col "items" "id" ==. sencha.id)
      |>.selectAll)
  expect (byPk == some upserted) "Primary-key lookup mismatch"

  let byLike : List Item ← db.queryAs
    (fromTable items
      |>.where' (fun r => r.col "items" "name" like. "%cha%")
      |>.orderBy (fun r => r.col "items" "id") .asc
      |>.limitOffset 1 1
      |>.selectAll)
  expect (byLike == [matcha]) "LIKE + LIMIT/OFFSET mismatch"

  let inNonEmpty : List Item ← db.queryAs
    (fromTable items
      |>.where' (fun r => Expr.inListOf (r.col "items" "sku") ["TEA-01", "TEA-99"])
      |>.selectAll)
  expect (inNonEmpty == [upserted]) "Non-empty IN list mismatch"

  let inEmpty : List Item ← db.queryAs
    (fromTable items
      |>.where' (fun r => Expr.inListOf (r.col "items" "sku") [])
      |>.selectAll)
  expect (inEmpty.isEmpty) "Empty IN list must return 0 rows cleanly"

  -- 5. LEFT JOIN (nullable right columns), 3-table join, COALESCE, IS NULL, self-join
  let noteRow ← db.insertReturning
    (insertInto notes
      |>.col "item_id" sencha.id
      |>.col "body" (some "Spring harvest")
      |>.returningAll)
  let noteId : Int64 := match noteRow with
    | [(nid, _, _, ())] => nid
    | _ => 0
  expect (noteId > 0) "Note insert failed"

  let _ ← db.execInsert
    (insertInto tags
      |>.col "note_id" noteId
      |>.col "label" "organic"
      |>.build)

  let leftRows : List (String × Option String × Unit) ← db.query
    (fromTable items
      |>.leftJoin notes (fun r => r.col "items" "id" ==. r.col "notes" "item_id")
      |>.orderBy (fun r => r.col "items" "id") .asc
      |>.select (fun r =>
        .cons "name" (r.col "items" "name")
          (.single "body" (r.col "notes" "body"))))
  expect (leftRows == [("Sencha", some "Spring harvest", ()), ("Matcha", none, ())])
    s!"LEFT JOIN rows mismatch: {repr leftRows}"

  let coalescedRows : List (String × String × Unit) ← db.query
    (fromTable items
      |>.leftJoin notes (fun r => r.col "items" "id" ==. r.col "notes" "item_id")
      |>.where' (fun r => Expr.isNull (r.col "notes" "body"))
      |>.select (fun r =>
        .cons "name" (r.col "items" "name")
          (.single "fallback" (Expr.coalesce (r.col "notes" "body") (.param (t := .text) "none")))))
  expect (coalescedRows == [("Matcha", "none", ())])
    s!"COALESCE + IS NULL mismatch: {repr coalescedRows}"

  let threeTable : List (String × String × Unit) ← db.query
    (fromTable items
      |>.innerJoin notes (fun r => r.col "items" "id" ==. r.col "notes" "item_id")
      |>.innerJoin tags (fun r => r.col "notes" "id" ==. r.col "tags" "note_id")
      |>.select (fun r =>
        .cons "name" (r.col "items" "name")
          (.single "label" (r.col "tags" "label"))))
  expect (threeTable == [("Sencha", "organic", ())]) "3-table join mismatch"

  let selfJoin : List (String × String × Unit) ← db.query
    (fromTable items
      |>.innerJoinAs items "other" (fun r => r.col "items" "quantity" >. r.col "other" "quantity")
      |>.select (fun r =>
        .cons "bigger" (r.col "items" "sku")
          (.single "smaller" (r.col "other" "sku"))))
  expect (selfJoin == [("TEA-01", "TEA-02", ())]) "Self-join mismatch"

  -- 6. UPDATE ... RETURNING and DELETE ... RETURNING
  let updatedRows : List Item ← db.updateReturningAs
    (updateTable items
      |>.set "quantity" (30 : Int64)
      |>.where' (fun r => r.col "items" "sku" ==. "TEA-02")
      |>.returningAll)
  match updatedRows with
  | [u] => expect (u.quantity == 30) "UPDATE ... RETURNING quantity mismatch"
  | _ => throw (.userError "UPDATE ... RETURNING expected 1 row")

  let deletedRows : List Item ← db.deleteReturningAs
    (deleteFrom items
      |>.where' (fun r => r.col "items" "sku" ==. "TEA-02")
      |>.returningAll)
  match deletedRows with
  | [d] => expect (d.sku == "TEA-02") "DELETE ... RETURNING sku mismatch"
  | _ => throw (.userError "DELETE ... RETURNING expected 1 row")

  -- 7. SQL injection payload & statement cache reuse
  let beforeStats ← db.cacheStats
  let findByName (n : String) :=
    fromTable items
      |>.where' (fun r => r.col "items" "name" ==. n)
      |>.selectAll
  let r1 : List Item ← db.queryAs (findByName "Sencha")
  let r2 : List Item ← db.queryAs (findByName "Sencha'; DROP TABLE items; --")
  let afterStats ← db.cacheStats
  expect (r1.length == 1 && r2.isEmpty) "SQLi payload query mismatch"
  expect (afterStats.hits > beforeStats.hits) "Expected prepared statement cache hit"

  -- 8. NUL byte rejection in TEXT parameter binding
  expectThrows
    (db.queryAs (α := Item) (findByName (String.ofList ['a', Char.ofNat 0, 'b'])))
    "NUL byte in TEXT parameter must be rejected"

  -- 9. STRICT table rejects TEXT in INTEGER column
  expectThrows
    (db.execRaw { sql := "INSERT INTO \"items\" (\"sku\", \"name\", \"quantity\", \"active\") VALUES ('BAD', 'Bad', 'not-an-int', 1)" })
    "STRICT table must reject TEXT in INTEGER column"

  -- 10. Transactions: rollback on error, commit on success
  expectThrows (db.transaction fun tx => do
    let _ ← tx.execInsert
      (insertInto items
        |>.col "sku" "TX-ROLLBACK"
        |>.col "name" "RolledBack"
        |>.col "quantity" (1 : Int64)
        |>.col "active" true
        |>.build)
    throw (.userError "force rollback") : IO Unit) "Transaction rollback should propagate error"

  let afterRb : Option Item ← db.queryOneAs
    (fromTable items |>.where' (fun r => r.col "items" "sku" ==. "TX-ROLLBACK") |>.selectAll)
  expect (afterRb.isNone) "Rolled-back row must not exist"

  db.transaction fun tx => do
    let _ ← tx.execInsert
      (insertInto items
        |>.col "sku" "TX-COMMIT"
        |>.col "name" "Committed"
        |>.col "quantity" (7 : Int64)
        |>.col "active" true
        |>.build)
  let afterCommit : Option Item ← db.queryOneAs
    (fromTable items |>.where' (fun r => r.col "items" "sku" ==. "TX-COMMIT") |>.selectAll)
  expect (afterCommit.isSome) "Committed row must exist"

  -- 11. Boundary value round-trips through real SQLite (Int64 extremes, quotes, UTF-8, Bool)
  let boundarySchema : Schema := [.int "n", .text "s", .bool "b"]
  let boundaryInts : List Int64 := [Int64.minValue, -1, 0, 1, 42, Int64.maxValue]
  let boundaryStrs : List String := ["", "'single'", "\"double\"", "日本語🍵", "a; --\n\tline"]
  for n in boundaryInts do
    for s in boundaryStrs do
      for b in [false, true] do
        let rows : List (Int64 × String × Bool × Unit) ← db.queryRaw
          { sql := "SELECT ?1, ?2, ?3", params := [.int n, .text s, .bool b] }
          boundarySchema
        expect (rows == [(n, s, b, ())]) s!"SQLite wire round-trip failed for ({n}, {repr s}, {b})"

def main : IO Unit := do
  testPureCompiler
  testSqliteExecution
  IO.println "All leanquill unit and SQLite integration tests passed."
