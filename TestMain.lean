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

quill_row Item for (Schema.stripConstraints itemsSchema) := id sku name quantity active

private structure Label where
  text : Option String
  deriving DecidableEq, Repr

-- `quill_row` maps fields by position, so the field name may differ from the column name
quill_row Label for [.nullText "label"] := text

example (item : Item) :
    FromRow.fromRow (ToRow.toRow (s := Schema.stripConstraints itemsSchema) item) = .ok item :=
  LawfulRow.fromRow_toRow item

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

private def lexRoundTrip (d : Dialect) (stmt : RawStmt) (label : String) : IO Unit := do
  let toks := emitStmtFor d stmt
  expect (parseStmtFor d toks == some (stmt.ddlNormFor d)) s!"parseStmtFor must invert emitStmtFor: {label}"
  let (pieces, _) := assignSlots toks
  expect (lexPiecesWith d (renderPiecesWith d pieces) == some pieces)
    s!"lexPiecesWith must invert renderPiecesWith: {label}"

private def expectSql (res : Except CompileError CompiledSql) (sql : String) : IO Unit :=
  match res with
  | .ok c => expect (c.sql == sql) s!"SQL mismatch:\n  expected {sql}\n  actual   {c.sql}"
  | .error e => throw (.userError s!"Expected compile to succeed: {repr e}")

private def testQuillRow : IO Unit := do
  let schema := Schema.stripConstraints itemsSchema
  let item : Item := { id := 7, sku := "S", name := "N", quantity := 3, active := true }
  let cells := encodeRow schema (ToRow.toRow item)
  expect (cells == [.int 7, .text "S", .text "N", .int 3, .bool true]) "quill_row ToRow column order"
  match decodeRow schema cells with
  | .ok r =>
    match (FromRow.fromRow r : Except String Item) with
    | .ok back => expect (back == item) "quill_row FromRow must invert ToRow"
    | .error e => throw (.userError s!"quill_row FromRow failed: {e}")
  | .error e => throw (.userError s!"quill_row decode failed: {repr e}")
  let label : Label := { text := none }
  expect (encodeRow [.nullText "label"] (ToRow.toRow label) == [.null]) "quill_row single nullable field"

private def testPostgresDialect : IO Unit := do
  expectSql ((createTable items (ifNotExists := true)).compileFor .postgres)
    "CREATE TABLE IF NOT EXISTS \"items\" (\"id\" BIGINT PRIMARY KEY NOT NULL, \"sku\" TEXT UNIQUE NOT NULL, \"name\" TEXT NOT NULL, \"quantity\" BIGINT NOT NULL, \"active\" BOOLEAN NOT NULL)"
  expectSql ((createTable items (ifNotExists := true)).compileFor .sqlite)
    "CREATE TABLE IF NOT EXISTS \"items\" (\"id\" INTEGER PRIMARY KEY NOT NULL, \"sku\" TEXT UNIQUE NOT NULL, \"name\" TEXT NOT NULL, \"quantity\" INTEGER NOT NULL, \"active\" INTEGER NOT NULL) STRICT"

  let grouped :=
    fromTable items
      |>.where' (fun r => r.col "items" "active" ==. true)
      |>.groupBy (fun r => r.col "items" "name")
      |>.having (fun _ => AggExpr.countAll.gtv (1 : Int64))
      |>.orderByAgg (fun r => .max (r.col "items" "quantity")) .desc
      |>.limit 5
      |>.selectAgg (fun r =>
        .cons "name" (.expr (r.col "items" "name"))
          (.single "n" (.count (r.col "items" "id"))))
  expectSql (grouped.compileFor .postgres)
    "SELECT \"items\".\"name\" AS \"name\", COUNT(\"items\".\"id\") AS \"n\" FROM \"items\" AS \"items\" WHERE (\"items\".\"active\" = $1) GROUP BY \"items\".\"name\" HAVING (COUNT(*) > $2) ORDER BY MAX(\"items\".\"quantity\") DESC LIMIT 5"

  let insert :=
    insertInto items
      |>.col "sku" "A"
      |>.col "name" "B"
      |>.col "quantity" (1 : Int64)
      |>.col "active" true
      |>.onConflictDoUpdate ["sku"] (fun u => u.set "quantity" (2 : Int64))
      |>.returning (fun r => .single "id" (r.col "items" "id"))
  expectSql (insert.compileFor .postgres)
    "INSERT INTO \"items\" (\"sku\", \"name\", \"quantity\", \"active\") VALUES ($1, $2, $3, $4) ON CONFLICT (\"sku\") DO UPDATE SET \"quantity\" = $5 RETURNING \"items\".\"id\" AS \"id\""
  let update :=
    updateTable items |>.set "quantity" (3 : Int64) |>.where' (fun r => r.col "items" "sku" ==. "A")
  expectSql (update.compileFor .postgres)
    "UPDATE \"items\" SET \"quantity\" = $1 WHERE (\"items\".\"sku\" = $2)"
  let delete := deleteFrom items |>.where' (fun r => r.col "items" "sku" ==. "A")
  expectSql (delete.compileFor .postgres) "DELETE FROM \"items\" WHERE (\"items\".\"sku\" = $1)"

  for d in [Dialect.sqlite, .postgres] do
    lexRoundTrip d (createTable items).toRaw "CREATE TABLE"
    lexRoundTrip d grouped.toRaw "GROUP BY"
    lexRoundTrip d insert.toRaw "INSERT"
    lexRoundTrip d update.toRaw "UPDATE"
    lexRoundTrip d delete.toRaw "DELETE"
    match grouped.compileFor d, insert.compileFor d with
    | .ok a, .ok b =>
      expect (a.params == collectStmtParams grouped.toRaw) "GROUP BY parameter order"
      expect (b.params == collectStmtParams insert.toRaw) "INSERT parameter order"
    | _, _ => throw (.userError "Expected both dialects to compile")

  -- Each lexer accepts only its own placeholder
  expect (lexPiecesWith .postgres "?1" == none) "PostgreSQL lexer must reject ?1"
  expect (lexPiecesWith .sqlite "$1" == none) "SQLite lexer must reject $1"

  -- Parameter limits differ by dialect
  let many (n : Nat) : RawStmt := .select {
    fromTable := "items"
    fromAlias := "items"
    projections := [⟨.col "items" "id", "id"⟩]
    whereCond := some (.inList (.col "items" "id") ⟨.int, .int 0⟩ (List.replicate (n - 1) ⟨.int, .int 1⟩))
  }
  expect ((compileRawFor .postgres (many (maxSqliteParams + 1))).isOk) "PostgreSQL accepts 32767 parameters"
  match compileRawFor .postgres (many (maxPostgresParams + 1)) with
  | .error (.tooManyParams 65536 65535) => pure ()
  | _ => throw (.userError "PostgreSQL must reject 65536 parameters")

private def testAggregateValidity : IO Unit := do
  let base : RawSelect := {
    fromTable := "items"
    fromAlias := "items"
    projections := [⟨.countAll, "n"⟩]
  }
  let scope : Scope := [("items", false, itemsSchema)]
  let isInvalid (stmt : RawStmt) : Bool :=
    match compileRaw stmt with
    | .error .invalidStatement => true
    | _ => false
  let cond : RawExpr := .bin .gt .countAll (.param ⟨.int, .int 0⟩)
  expect ((compileRaw (.select base)).isOk) "COUNT(*) projection must compile"
  expect (isInvalid (.select { base with whereCond := some cond })) "WHERE must reject aggregates"
  expect (isInvalid (.select { base with joins := [⟨.inner, "notes", "notes", cond⟩] })) "ON must reject aggregates"
  expect (isInvalid (.select { base with groupBy := [.countAll] })) "GROUP BY must reject aggregates"
  expect (isInvalid (.select { base with projections := [⟨.agg .sum .countAll, "n"⟩] })) "Nested aggregates must be rejected"
  expect (isInvalid (.delete { tableName := "items", returning := [⟨.countAll, "n"⟩] })) "RETURNING must reject aggregates"
  let name : RawExpr := .col "items" "name"
  let bare := { base with projections := [⟨name, "name"⟩, ⟨.countAll, "n"⟩] }
  match checkRawSelect scope bare, checkRawSelect scope { bare with groupBy := [name] } with
  | .error .invalidGrouping, .ok out => expect (out == [.text "name", .int "n"]) "Grouped output schema"
  | _, _ => throw (.userError "checkRawSelect must require bare columns to be GROUP BY keys")
  -- SQLite rejects HAVING or an aggregate ORDER BY without GROUP BY or an aggregate projection
  let constant := { base with projections := [⟨.boolLit true, "k"⟩] }
  for q in [{ constant with havingCond := some cond }, { constant with orderBy := [⟨.countAll, .asc⟩] }] do
    match checkRawSelect scope q with
    | .error .invalidGrouping => pure ()
    | _ => throw (.userError "Aggregate clause without GROUP BY or aggregate projection must be rejected")
  match checkRawSelect scope { base with projections := [⟨.agg .sum name, "s"⟩] } with
  | .error (.typeMismatch .int .text) => pure ()
  | _ => throw (.userError "SUM over TEXT must be rejected")

private def testAggregateExecution : IO Unit := do
  let db ← Database.openMemory
  db.createTable (createTable items)

  -- Aggregates without GROUP BY over an empty table: COUNT is 0, SUM/MIN/MAX are NULL
  let summary :=
    fromTable items
      |>.selectAgg (fun r =>
        .cons "n" .countAll
          (.cons "names" (.count (r.col "items" "name"))
            (.cons "total" (.sum (r.col "items" "quantity"))
              (.cons "lo" (.min (r.col "items" "quantity"))
                (.cons "hi" (.max (r.col "items" "name"))
                  (.single "safe" ((AggExpr.sum (r.col "items" "quantity")).coalescev (0 : Int64))))))))
  let empty : List (Int64 × Int64 × Option Int64 × Option Int64 × Option String × Int64 × Unit) ←
    db.query summary
  expect (empty == [(0, 0, none, none, none, 0, ())]) s!"Empty aggregate mismatch: {repr empty}"

  let rows : List (String × String × Int64 × Bool) :=
    [("A", "Sencha", 12, true), ("B", "Matcha", 5, true), ("C", "Sencha", 8, false), ("D", "Hojicha", 1, true)]
  for (sku, name, quantity, active) in rows do
    let _ ← db.execInsert
      (insertInto items
        |>.col "sku" sku
        |>.col "name" name
        |>.col "quantity" quantity
        |>.col "active" active
        |>.build)
  let full : List (Int64 × Int64 × Option Int64 × Option Int64 × Option String × Int64 × Unit) ←
    db.query summary
  expect (full == [(4, 4, some 26, some 1, some "Sencha", 26, ())]) "Full-table aggregate mismatch"

  let byName (minTotal : Int64) :=
    fromTable items
      |>.groupBy (fun r => r.col "items" "name")
      |>.having (fun r => (AggExpr.sum (r.col "items" "quantity")).gev minTotal)
      |>.orderByAgg (fun r => .sum (r.col "items" "quantity")) .desc
      |>.selectAgg (fun r =>
        .cons "name" (.expr (r.col "items" "name"))
          (.cons "n" .countAll
            (.cons "total" (.sum (r.col "items" "quantity"))
              (.cons "lo" (.min (r.col "items" "quantity"))
                (.single "hi" (.max (r.col "items" "quantity")))))))
  let grouped : List (String × Int64 × Option Int64 × Option Int64 × Option Int64 × Unit) ←
    db.query (byName 5)
  expect (grouped == [("Sencha", 2, some 20, some 8, some 12, ()), ("Matcha", 1, some 5, some 5, some 5, ())])
    "GROUP BY + HAVING + aggregate ORDER BY mismatch"
  expect ((← db.query (byName 100)).isEmpty) "HAVING must filter every group"

  let total : List (Int64 × Unit) ← db.query
    (fromTable items
      |>.having (fun _ => AggExpr.countAll.gev (1 : Int64))
      |>.selectAgg (fun _ => .single "n" .countAll))
  expect (total == [(4, ())]) "HAVING without GROUP BY mismatch"

  -- WHERE runs before grouping, HAVING combines with AND, and Bool survives MIN/MAX
  let active : List (String × Option Bool × Unit) ← db.query
    (fromTable items
      |>.where' (fun r => r.col "items" "quantity" >. (1 : Int64))
      |>.groupBy (fun r => r.col "items" "name")
      |>.having (fun _ => AggExpr.countAll.gev (1 : Int64))
      |>.having (fun r => (AggExpr.min (r.col "items" "active")).eqv false)
      |>.selectAgg (fun r =>
        .cons "name" (.expr (r.col "items" "name"))
          (.single "allActive" (.min (r.col "items" "active")))))
  expect (active == [("Sencha", some false, ())]) "WHERE + chained HAVING mismatch"

  -- COUNT(col) skips NULL in a LEFT JOIN, and SUM over an all-NULL group is NULL
  db.createTable (createTable notes)
  let _ ← db.execInsert (insertInto notes |>.col "item_id" (1 : Int64) |>.col "body" (some "x") |>.build)
  let joined : List (Int64 × Int64 × Option Int64 × Unit) ← db.query
    (fromTable items
      |>.leftJoin notes (fun r => r.col "items" "id" ==. r.col "notes" "item_id")
      |>.where' (fun r => r.col "items" "id" <=. (2 : Int64))
      |>.groupBy (fun r => r.col "items" "id")
      |>.orderBy (fun r => r.col "items" "id")
      |>.selectAgg (fun r =>
        .cons "id" (.expr (r.col "items" "id"))
          (.cons "notes" (.count (r.col "notes" "id"))
            (.single "sum" (.sum (r.col "notes" "item_id"))))))
  expect (joined == [(1, 1, some 1, ()), (2, 0, none, ())]) "LEFT JOIN aggregate mismatch"

private abbrev itemsAdded : Schema := itemsSchema ++ [.nullText "origin", .nullBool "organic"]
private abbrev itemsDropped : Schema :=
  [ .int "id" .primaryKey
  , .text "sku" .unique
  , .text "name"
  , .bool "active"
  , .nullText "origin"
  , .nullBool "organic"
  ]
private abbrev itemsRetyped : Schema :=
  [ .int "id" .primaryKey
  , .text "sku" .unique
  , .int "name"
  ]

private def itemsAddedTable : Table "items" itemsAdded := {}
private def itemsDroppedTable : Table "items" itemsDropped := {}
private def itemsRetypedTable : Table "items" itemsRetyped := {}

private def testMigrationPlanner : IO Unit := do
  let plan (a b : Schema) := planTableMigration "items" (some a) (some b)
  expect (plan itemsSchema itemsSchema == []) "Matching schemas need no migration"
  expect (planTableMigration "items" none (some itemsSchema) == [.createTable "items" itemsSchema]) "Missing table plan"
  expect (planTableMigration "items" (some itemsSchema) none == []) "A missing target must not drop the table"
  expect (plan itemsSchema itemsAdded ==
    [.addColumn "items" (.nullText "origin"), .addColumn "items" (.nullBool "organic")]) "ADD COLUMN plan"
  expect (plan itemsAdded itemsDropped == [.dropColumn "items" "quantity"]) "DROP COLUMN plan"
  -- Changes SQLite cannot make in place: type change, reorder, UNIQUE addition or removal, PK drop
  let rebuilds : List (Schema × Schema) :=
    [ (itemsDropped, itemsRetyped)
    , ([.int "a", .int "b"], [.int "b", .int "a"])
    , ([.int "a"], [.int "a", .text "u" .unique])
    , ([.int "a", .text "u" .unique], [.int "a"])
    , ([.int "id" .primaryKey, .int "a"], [.int "a"])
    , ([.int "a"], [.int "b"]) ]
  for (a, b) in rebuilds do
    expect (plan a b == [.recreateTable "items" b]) s!"Expected a rebuild: {repr a} to {repr b}"
    expect (applyMigrationPlan (some a) (plan a b) == some b) "Rebuild must reach the target"
  expect ((plan itemsAdded itemsDropped).flatMap classifyMigrationOp == [.destructiveDrop "quantity"]) "Drop hazard"
  expect ((plan itemsDropped itemsRetyped).flatMap classifyMigrationOp == [.tableRebuild "items"]) "Rebuild hazard"
  expect (classifyMigrationOp (.addColumn "items" (.int "n")) == [.notNullAddWithoutDefault "n"]) "NOT NULL hazard"

  let ops : List MigrationOp :=
    [ .createTable "items" itemsSchema
    , .addColumn "items" (.nullBool "b\"q")
    , .dropColumn "items" "quantity"
    , .recreateTable "items" itemsRetyped ]
  for d in [Dialect.sqlite, .postgres] do
    for op in ops do
      expect (parseMigrationOpFor d (emitMigrationOpFor d op) == some (op.ddlNormFor d)) "Migration DDL parse-back"
  let sqls (res : Except CompileError (List CompiledSql)) : List String :=
    match res with
    | .ok stmts => stmts.map (·.sql)
    | .error _ => []
  expect (sqls (compileMigrationOp (.addColumn "items" (.nullBool "b"))) ==
    ["ALTER TABLE \"items\" ADD COLUMN \"b\" INTEGER"]) "SQLite ADD COLUMN SQL"
  expect (sqls (compileMigrationOpFor .postgres (.addColumn "items" (.nullBool "b"))) ==
    ["ALTER TABLE \"items\" ADD COLUMN \"b\" BOOLEAN"]) "PostgreSQL ADD COLUMN SQL"
  expect (sqls (compileMigrationOp (.recreateTable "t" [.nullInt "a"])) ==
    ["DROP TABLE \"t\"", "CREATE TABLE \"t\" (\"a\" INTEGER) STRICT"]) "Rebuild SQL"
  expect (!(compileMigrationOp (.dropColumn "" "a")).isOk) "Invalid table names must be rejected"

private def testMigrationExecution : IO Unit := do
  let db ← Database.openMemory
  expect ((← db.inspectTableSchema "items") == none) "Missing table must inspect as none"

  -- CREATE TABLE through the planner, then an idempotent re-run (Bool and UNIQUE columns included)
  expect ((← db.migrateTable items) == [.createTable "items" itemsSchema]) "Initial migration must create the table"
  expect ((← db.migrateTable items) == []) "Re-running a migration must be a no-op"
  expect ((← db.inspectTableSchema "items") == some itemsSchema.sqliteLiveNorm) "Inspected schema mismatch"

  let insert :=
    insertInto items
      |>.col "sku" "TEA-01"
      |>.col "name" "Sencha"
      |>.col "quantity" (12 : Int64)
      |>.col "active" true
      |>.build
  let _ ← db.execInsert insert

  -- ADD COLUMN keeps rows
  expect ((← db.planTableMigration itemsAddedTable) ==
    [.addColumn "items" (.nullText "origin"), .addColumn "items" (.nullBool "organic")]) "Live ADD COLUMN plan"
  expect ((← db.migrateTable itemsAddedTable).length == 2) "ADD COLUMN migration"
  expect ((← db.migrateTable itemsAddedTable) == []) "ADD COLUMN re-run must be a no-op"
  let added : List (Int64 × String × String × Int64 × Bool × Option String × Option Bool × Unit) ←
    db.query (fromTable itemsAddedTable |>.selectAll)
  expect (added == [(1, "TEA-01", "Sencha", 12, true, none, none, ())]) "ADD COLUMN must keep existing rows"

  -- DROP COLUMN is destructive: refused without opt-in, and the schema stays unchanged
  expectThrows (db.migrateTable itemsDroppedTable) "DROP COLUMN requires allowDestructive"
  expect ((← db.inspectTableSchema "items") == some itemsAdded.sqliteLiveNorm) "Refused migration must not change the table"
  expect ((← db.migrateTable itemsDroppedTable (allowDestructive := true)) == [.dropColumn "items" "quantity"])
    "DROP COLUMN migration"
  let dropped : List (Int64 × String × String × Bool × Option String × Option Bool × Unit) ←
    db.query (fromTable itemsDroppedTable |>.selectAll)
  expect (dropped == [(1, "TEA-01", "Sencha", true, none, none, ())]) "DROP COLUMN must keep the other columns"

  -- A type change needs a rebuild, which discards rows
  let rebuildPlan ← db.planTableMigration itemsRetypedTable
  expect (rebuildPlan.flatMap classifyMigrationOp == [.tableRebuild "items"]) "Type change must be a rebuild hazard"
  expectThrows (db.migrateTable itemsRetypedTable) "Table rebuild requires allowDestructive"
  expect ((← db.query (fromTable itemsDroppedTable |>.selectAll)).length == 1) "Refused rebuild must keep rows"
  let _ ← db.migrateTable itemsRetypedTable (allowDestructive := true)
  match ← db.verifyTableSchema itemsRetypedTable with
  | .ok () => pure ()
  | .error msg => throw (.userError s!"Rebuilt table does not match: {msg}")
  expect ((← db.query (fromTable itemsRetypedTable |>.selectAll)).isEmpty) "Rebuild starts with an empty table"

  -- Adding a NOT NULL column fails on a non-empty table and rolls back earlier ADD COLUMN statements
  let small : Table "small" [.int "a"] := {}
  let wider : Table "small" [.int "a", .nullInt "b", .int "c"] := {}
  let _ ← db.migrateTable small
  let _ ← db.execInsert (insertInto small |>.col "a" (1 : Int64) |>.build)
  expectThrows (db.migrateTable wider) "NOT NULL column without default on a non-empty table"
  expect ((← db.inspectTableSchema "small") == some [.int "a"]) "Failed migration must roll back completely"
  let _ ← db.execDelete (deleteFrom small)
  expect ((← db.migrateTable wider).length == 2) "NOT NULL column can be added to an empty table"

  -- Inside a caller transaction, a failed migration keeps the caller's earlier work
  db.transaction fun tx => do
    let _ ← tx.execInsert (insertInto wider |>.col "a" (1 : Int64) |>.col "c" (2 : Int64) |>.build)
    expectThrows (tx.migrateTable small) "Destructive migration inside a transaction"
  let kept : List (Int64 × Option Int64 × Int64 × Unit) ← db.query (fromTable wider |>.selectAll)
  expect (kept == [(1, none, 2, ())]) "Outer transaction must commit"

  -- Live tables outside the Schema model are reported instead of being misread
  for (name, ddl) in
      [ ("composite", "CREATE TABLE composite (a INTEGER, b INTEGER, PRIMARY KEY (a, b)) STRICT")
      , ("multi", "CREATE TABLE multi (a INTEGER, b INTEGER, UNIQUE (a, b)) STRICT")
      , ("floats", "CREATE TABLE floats (a REAL) STRICT") ] do
    let _ ← db.execRaw { sql := ddl }
    expectThrows (db.inspectTableSchema name) s!"Unsupported live table: {name}"

def main : IO Unit := do
  testPureCompiler
  testQuillRow
  testPostgresDialect
  testAggregateValidity
  testMigrationPlanner
  testSqliteExecution
  testAggregateExecution
  testMigrationExecution
  IO.println "All leanquill unit and SQLite integration tests passed."
