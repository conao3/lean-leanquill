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
  let rollbackQuery :=
    fromTable items |>.where' (fun r => r.col "items" "sku" ==. "TX-ROLLBACK") |>.selectAll
  try
    db.transaction fun tx => do
      let _ ← tx.execInsert
        (insertInto items
          |>.col "sku" "TX-ROLLBACK"
          |>.col "name" "RolledBack"
          |>.col "quantity" (1 : Int64)
          |>.col "active" true
          |>.build)
      let pending : Option Item ← tx.queryOneAs rollbackQuery
      expect pending.isSome "Inserted row must be visible before rollback"
      throw (.userError "force rollback")
    throw (.userError "Transaction swallowed the rollback error")
  catch err =>
    unless err matches .userError "force rollback" do throw err

  let afterRb : Option Item ← db.queryOneAs rollbackQuery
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
  -- Changes SQLite cannot make in place, with the copied and lost columns
  let toItems : ForeignKey := { table := "items", column := "id" }
  let rebuilds : List (Schema × Schema × List String × List String) :=
    [ ([.int "a", .int "b"], [.int "b", .int "a"], ["b", "a"], [])
    , ([.int "a"], [.int "a" .unique], ["a"], [])
    , ([.int "a" .unique], [.int "a"], ["a"], [])
    , ([.int "a"], [.nullInt "a"], ["a"], [])
    , ([.int "a"], [.int "a", .nullText "u" .unique], ["a"], [])
    , ([.int "a"], [.int "a" .none toItems], ["a"], [])
    , ([.int "a" .none toItems], [.int "a"], ["a"], [])
    , ([.int "a", .text "u" .unique], [.int "a"], ["a"], ["u"])
    , ([.int "a", .int "p" .none toItems], [.int "a"], ["a"], ["p"])
    , ([.int "id" .primaryKey, .int "a"], [.int "a"], ["a"], ["id"])
    , ([.int "a", .int "b"], [.nullText "b", .int "a"], ["a"], ["b"]) ]
  for (a, b, copyCols, lostCols) in rebuilds do
    expect (plan a b == [.rebuildTable "items" "leanquill_rebuild_items" b copyCols lostCols])
      s!"Expected a rebuild with rows: {repr a} to {repr b}"
    expect (applyMigrationPlan (some a) (plan a b) == some b) "Rebuild must reach the target"
    expect (isDestructiveMigration (plan a b) == !lostCols.isEmpty) "Only lost columns make a rebuild destructive"
    expect ((plan a b).flatMap classifyMigrationOp == .tableCopy "items" :: lostCols.map .destructiveDrop) "Rebuild hazards"
  -- No safe copy: incompatible NOT NULL column, new NOT NULL column, narrowed nullability, nothing in common
  let recreates : List (Schema × Schema) :=
    [ (itemsDropped, itemsRetyped)
    , ([.int "a"], [.int "a", .text "u" .unique])
    , ([.nullInt "a", .int "b"], [.int "a", .int "b"])
    , ([.int "a"], [.nullInt "id" .primaryKey, .int "a"])
    , ([.int "a"], [.int "b"]) ]
  for (a, b) in recreates do
    expect (plan a b == [.recreateTable "items" b]) s!"Expected an empty rebuild: {repr a} to {repr b}"
    expect (applyMigrationPlan (some a) (plan a b) == some b) "Recreation must reach the target"
    expect (isDestructiveMigration (plan a b)) "Recreation is destructive"
  expect (plan [.int "a"] [.int "a", .nullInt "p" .none toItems] == [.addColumn "items" (.nullInt "p" .none toItems)])
    "A foreign key column can be added in place"
  -- The row-level model keeps copied values and fills new columns with NULL
  expect (rebuildRow [.int "a", .text "b"] [.nullText "c", .text "b", .int "a"] ["b", "a"] [.int 1, .text "x"] ==
    [.null, .text "x", .int 1]) "Rebuilt row"
  expect ((plan itemsAdded itemsDropped).flatMap classifyMigrationOp == [.destructiveDrop "quantity"]) "Drop hazard"
  expect ((plan itemsDropped itemsRetyped).flatMap classifyMigrationOp == [.tableRebuild "items"]) "Rebuild hazard"
  expect (classifyMigrationOp (.addColumn "items" (.int "n")) == [.notNullAddWithoutDefault "n"]) "NOT NULL hazard"

  let ops : List MigrationOp :=
    [ .createTable "items" itemsSchema
    , .addColumn "items" (.nullBool "b\"q")
    , .dropColumn "items" "quantity"
    , .recreateTable "items" itemsRetyped
    , .rebuildTable "items" "tmp" itemsRetyped ["sku", "id"] ["quantity"] ]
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
  let rebuild : MigrationOp := .rebuildTable "t" "tmp" [.nullBool "b", .int "a" .unique] ["b", "a"] []
  for (d, create) in
      [ (Dialect.sqlite, "CREATE TABLE \"tmp\" (\"b\" INTEGER, \"a\" INTEGER UNIQUE NOT NULL) STRICT")
      , (.postgres, "CREATE TABLE \"tmp\" (\"b\" BOOLEAN, \"a\" BIGINT UNIQUE NOT NULL)") ] do
    expect (sqls (compileMigrationOpFor d rebuild) ==
      [ create
      , "INSERT INTO \"tmp\" (\"b\", \"a\") SELECT \"t\".\"b\", \"t\".\"a\" FROM \"t\""
      , "DROP TABLE \"t\""
      , "ALTER TABLE \"tmp\" RENAME TO \"t\"" ]) "Rebuild with rows SQL"
  expect (!(compileMigrationOp (.dropColumn "" "a")).isOk) "Invalid table names must be rejected"
  let invalidRebuilds : List MigrationOp :=
    [ .rebuildTable "t" "t" [.int "a"] ["a"] []
    , .rebuildTable "t" "tmp" [.int "a"] [] []
    , .rebuildTable "t" "tmp" [.int "a"] ["a", "a"] []
    , .rebuildTable "t" "tmp" [.int "a"] ["b"] [] ]
  for op in invalidRebuilds do
    expect (!(compileMigrationOp op).isOk) s!"Invalid rebuild must be rejected: {repr op}"

private def testRenderedExpressions : IO Unit := do
  let p : TypedParam := ⟨.int, .int 8⟩
  let x := RawExpr.param p
  let a := RawExpr.boolLit true
  let b := RawExpr.boolLit false
  for d in [Dialect.sqlite, .postgres] do
    let slot (n : Nat) := s!"{d.placeholder}{n}"
    let cases : List (RawExpr × String) :=
      [ (.bin .mul (.bin .add x x) x, s!"(({slot 1} + {slot 2}) * {slot 3})")
      , (.bin .sub x (.bin .sub x x), s!"({slot 1} - ({slot 2} - {slot 3}))")
      , (.bin .and (.bin .or a b) (.not a), "((TRUE OR FALSE) AND (NOT TRUE))")
      , (.not (.isNull a), "(NOT (TRUE IS NULL))")
      , (.isNull (.not a), "((NOT TRUE) IS NULL)")
      , (.not (.inList x p [p]), s!"(NOT ({slot 1} IN ({slot 2}, {slot 3})))") ]
    for (expr, sql) in cases do
      let (pieces, params) := assignSlots (emitExpr expr)
      expect (renderPiecesWith d pieces == sql) s!"Unexpected precedence: {sql}"
      expect (parseRenderedExpr d sql params == some expr) s!"Parse-back failed: {sql}"
    for bad in [s!"{slot 2}", s!"({slot 1} + {slot 1})", "TRUE OR FALSE", "TRUE FALSE"] do
      expect ((parseRenderedExpr d bad (if bad.startsWith "TRUE" then [] else [p, p])).isNone)
        s!"Accepted malformed expression: {bad}"
    expect ((parseRenderedExpr d (slot 1) []).isNone) "Missing parameter"
    expect ((parseRenderedExpr d "TRUE" [p]).isNone) "Unused parameter"

-- `NOT` binds more loosely than `IS NULL`, comparisons, and `IN`, so it needs its own parentheses
private def testNotPrecedence : IO Unit := do
  let flags : Table "flags" [.int "id" .primaryKey, .nullBool "a"] := {}
  let nested :=
    fromTable flags
      |>.orderBy (fun r => r.col "flags" "id")
      |>.select (fun r =>
        let notA := Expr.not (r.col "flags" "a")
        .cons "isNull" (.isNull notA)
          (.cons "isNotNull" (.isNotNull notA)
            (.cons "less" (notA <. false)
              (.cons "among" (.inList notA true [])
                (.single "right" (Expr.boolLit true ==. notA))))))
  let column := "\"flags\".\"a\""
  for d in [Dialect.sqlite, .postgres] do
    lexRoundTrip d nested.toRaw "NOT"
    let p (n : Nat) := s!"{d.placeholder}{n}"
    expectSql (nested.compileFor d)
      s!"SELECT ((NOT {column}) IS NULL) AS \"isNull\", ((NOT {column}) IS NOT NULL) AS \"isNotNull\", ((NOT {column}) < {p 1}) AS \"less\", ((NOT {column}) IN ({p 2})) AS \"among\", (TRUE = (NOT {column})) AS \"right\" FROM \"flags\" AS \"flags\" ORDER BY \"flags\".\"id\" ASC"
  let db ← Database.openMemory
  db.createTable (createTable flags)
  for a in [some true, some false, none] do
    let _ ← db.execInsert (insertInto flags |>.col "a" a |>.build)
  let rows : List (Bool × Bool × Option Bool × Option Bool × Option Bool × Unit) ← db.query nested
  expect (rows ==
    [ (false, true, some false, some false, some false, ())
    , (false, true, some false, some true, some true, ())
    , (true, false, none, none, none, ()) ]) s!"NOT precedence mismatch: {repr rows}"

private def testDriverChecks : IO Unit := do
  let db ← Database.openMemory

  -- SQLite reads an unbound parameter as NULL, so a wrong parameter count must be an error
  let two (params : List SqlValue) := db.queryRaw { sql := "SELECT ?1, ?2", params } [.nullInt "a", .nullInt "b"]
  expect ((← two [.int 1, .int 2]).length == 1) "Matching parameter count"
  expectThrows (two [.int 1]) "Missing raw parameter in a query"
  expectThrows (two [.int 1, .int 2, .int 3]) "Extra raw parameter in a query"
  let _ ← db.execRaw { sql := "CREATE TABLE raw (a INTEGER) STRICT" }
  expectThrows (db.execRaw { sql := "INSERT INTO raw VALUES (?1)" }) "Missing raw parameter in a statement"
  let rawRows : List (Int64 × Unit) ← db.queryRaw { sql := "SELECT COUNT(*) FROM raw" } [.int "n"]
  expect (rawRows == [(0, ())]) "A rejected raw statement must not run"

  -- TEXT cells are read by length, not up to the first NUL byte
  let texts : List (String × String × Unit) ← db.queryRaw
    { sql := "SELECT 'a' || char(0) || 'b', ''" } [.text "s", .text "empty"]
  expect (texts == [(String.ofList ['a', Char.ofNat 0, 'b'], "", ())]) "TEXT with a NUL byte must not be truncated"
  expectThrows (db.queryRaw { sql := "SELECT CAST(x'ff' AS TEXT)" } [.text "s"]) "TEXT that is not UTF-8"

  -- The statement cache is bounded and evicts the least recently used statement
  db.createTable (createTable items)
  let page (n : Nat) := fromTable items |>.limit n |>.selectAll
  let max := 9223372036854775807
  let _ ← db.query (page max)
  let before ← db.cacheStats
  expectThrows (db.query (page (max + 1))) "LIMIT overflow"
  expectThrows (db.query (fromTable items |>.limitOffset 1 (max + 1) |>.selectAll)) "OFFSET overflow"
  expect ((← db.cacheStats) == before) "Overflow rejected before preparation"
  for n in List.range (maxCachedStatements + 10) do
    let _ ← db.query (page (n + 1))
    let _ ← db.query (page 0)
  let full ← db.cacheStats
  expect (full.entries == maxCachedStatements) s!"Cache size: {full.entries}"
  let _ ← db.query (page 0)
  let _ ← db.query (page (maxCachedStatements + 10))
  expect ((← db.cacheStats).hits == full.hits + 2) "Recently used statements stay cached"
  let _ ← db.query (page 1)
  expect ((← db.cacheStats) == { entries := maxCachedStatements, hits := full.hits + 2 }) "Old statements are evicted"

private def testSchemaVerification : IO Unit := do
  let db ← Database.openMemory
  let keyed : Table "keyed" [.int "id" .primaryKey, .text "code" .unique] := {}
  let verify : IO Bool := return (← db.verifyTableSchema keyed).isOk
  let _ ← db.execRaw { sql := "CREATE TABLE keyed (id INTEGER PRIMARY KEY, code TEXT UNIQUE NOT NULL)" }
  let called ← IO.mkRef false
  expectThrows (db.withVerifiedTable keyed fun _ => called.set true) "Non-STRICT table"
  expect ((← db.planTableMigration keyed).isEmpty) "Non-STRICT columns already match"
  expectThrows (db.migrateTable keyed) "Migration must reject non-STRICT storage"
  expect (!(← called.get)) "Failed verification must prevent execution"
  let _ ← db.execRaw { sql := "DROP TABLE keyed" }
  -- INTEGER PRIMARY KEY never stores NULL, so verification and migration both accept it without NOT NULL
  let _ ← db.execRaw { sql := "CREATE TABLE keyed (id INTEGER PRIMARY KEY, code TEXT NOT NULL) STRICT" }
  expect (!(← verify)) "A missing UNIQUE must be reported"
  let _ ← db.execRaw { sql := "CREATE UNIQUE INDEX partial_code ON keyed (code) WHERE id > 1" }
  expect (!(← verify)) "A partial index does not make a column UNIQUE"
  let _ ← db.execRaw { sql := "CREATE UNIQUE INDEX composite ON keyed (code, id)" }
  expect (!(← verify)) "A composite index does not make one column UNIQUE"
  db.createIndex (createIndex keyed "keyed_code" ["code"] (unique := true))
  expect (← verify) "A unique index backs a UNIQUE column"
  db.withVerifiedTable keyed fun _ => called.set true
  expect (← called.get) "Successful verification runs the action"
  let _ ← db.execRaw { sql := "DROP TABLE keyed" }
  let _ ← db.execRaw { sql := "CREATE TABLE keyed (id INTEGER PRIMARY KEY, code TEXT UNIQUE NOT NULL) STRICT" }
  expect (← verify) "A UNIQUE constraint backs a UNIQUE column"
  expect ((← db.planTableMigration keyed) == []) "Verification and migration must agree"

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
      , ("floats", "CREATE TABLE floats (a REAL) STRICT")
      , ("generated", "CREATE TABLE generated (a INTEGER, b INTEGER AS (a + 1)) STRICT") ] do
    let _ ← db.execRaw { sql := ddl }
    expectThrows (db.inspectTableSchema name) s!"Unsupported live table: {name}"

private abbrev partsSchema : Schema :=
  [ .int "id" .primaryKey
  , .int "item_id" .none (some { table := "items", column := "id", onDelete := some .cascade })
  , .nullInt "alt_id" .none (some { table := "items", column := "id", onDelete := some .setNull })
  , .text "label"
  ]

private abbrev partsReordered : Schema :=
  [ .int "id" .primaryKey
  , .text "label" .unique
  , .nullText "extra"
  , .nullInt "alt_id" .none (some { table := "items", column := "id", onDelete := some .setNull })
  , .int "item_id" .none (some { table := "items", column := "id", onDelete := some .cascade })
  ]

private abbrev itemsReordered : Schema :=
  [ .int "id" .primaryKey
  , .text "name" .unique
  , .text "sku" .unique
  , .nullInt "quantity"
  , .bool "active"
  , .nullText "origin"
  ]

private def parts : Table "parts" partsSchema := {}
private def partsReorderedTable : Table "parts" partsReordered := {}
private def itemsReorderedTable : Table "items" itemsReordered := {}

private def partsByItem := createIndex parts "parts_by_item" ["item_id", "label"]

-- Unknown, repeated, or missing columns and invalid index names do not elaborate
example : True := by
  fail_if_success have := createIndex parts "i" ["missing"]
  fail_if_success have := createIndex parts "i" ["label", "label"]
  fail_if_success have := createIndex parts "i" []
  fail_if_success have := createIndex parts "" ["label"]
  fail_if_success have := dropIndex ""
  have := createIndex parts "i" ["label"]
  trivial

private def testForeignKeyAndIndexSql : IO Unit := do
  expectSql (createTable parts).compile
    "CREATE TABLE \"parts\" (\"id\" INTEGER PRIMARY KEY NOT NULL, \"item_id\" INTEGER NOT NULL REFERENCES \"items\" (\"id\") ON DELETE CASCADE, \"alt_id\" INTEGER REFERENCES \"items\" (\"id\") ON DELETE SET NULL, \"label\" TEXT NOT NULL) STRICT"
  expectSql ((createTable parts).compileFor .postgres)
    "CREATE TABLE \"parts\" (\"id\" BIGINT PRIMARY KEY NOT NULL, \"item_id\" BIGINT NOT NULL REFERENCES \"items\" (\"id\") ON DELETE CASCADE, \"alt_id\" BIGINT REFERENCES \"items\" (\"id\") ON DELETE SET NULL, \"label\" TEXT NOT NULL)"
  let uniqueIndex := createIndex parts "u" ["label"] (unique := true) (ifNotExists := true)
  for d in [Dialect.sqlite, .postgres] do
    expectSql (partsByItem.compileFor d) "CREATE INDEX \"parts_by_item\" ON \"parts\" (\"item_id\", \"label\")"
    expectSql (uniqueIndex.compileFor d) "CREATE UNIQUE INDEX IF NOT EXISTS \"u\" ON \"parts\" (\"label\")"
    expectSql ((dropIndex "u").compileFor d) "DROP INDEX \"u\""
    expectSql ((dropIndex "u" (ifExists := true)).compileFor d) "DROP INDEX IF EXISTS \"u\""
    lexRoundTrip d (createTable parts).toRaw "REFERENCES"
    lexRoundTrip d partsByItem.toRaw "CREATE INDEX"
    lexRoundTrip d uniqueIndex.toRaw "CREATE UNIQUE INDEX"
    lexRoundTrip d (dropIndex "u").toRaw "DROP INDEX"
    lexRoundTrip d (dropIndex "u" (ifExists := true)).toRaw "DROP INDEX IF EXISTS"
    for action in [none, some FkAction.cascade, some .setNull, some .restrict] do
      let cols : Schema := [.nullInt "p" .unique (some { table := "a\"b", column := "c", onDelete := action }), .int "q"]
      lexRoundTrip d (.createTable { tableName := "t", columns := cols }) s!"ON DELETE {repr action}"
  let invalid : List RawStmt :=
    [ .createIndex { indexName := "", tableName := "t", columns := ["a"] }
    , .createIndex { indexName := "i", tableName := "", columns := ["a"] }
    , .createIndex { indexName := "i", tableName := "t", columns := [] }
    , .createIndex { indexName := "i", tableName := "t", columns := ["a", "a"] }
    , .dropIndex { indexName := "" }
    , .createTable { tableName := "t", columns := [.int "a" .none (some { table := "", column := "id" })] } ]
  for stmt in invalid do
    expect (!(compileRaw stmt).isOk) s!"Invalid statement must be rejected: {repr stmt}"

private def insertItem (db : Database) (sku name : String) (quantity : Int64) : IO Unit := do
  let _ ← db.execInsert
    (insertInto items
      |>.col "sku" sku
      |>.col "name" name
      |>.col "quantity" quantity
      |>.col "active" true
      |>.build)

private def insertPart (db : Database) (itemId : Int64) (altId : Option Int64) (label : String) : IO Unit := do
  let _ ← db.execInsert
    (insertInto parts
      |>.col "item_id" itemId
      |>.col "alt_id" altId
      |>.col "label" label
      |>.build)

private def partRows (db : Database) : IO (List (Int64 × Int64 × Option Int64 × String × Unit)) :=
  db.query (fromTable parts |>.selectAll)

private def indexNames (db : Database) (tableName : String) : IO (List String) := do
  let rows : List (String × Unit) ← db.queryRaw
    { sql := "SELECT name FROM sqlite_schema WHERE type = 'index' AND sql IS NOT NULL AND tbl_name = ?1 ORDER BY name",
      params := [.text tableName] }
    [.text "name"]
  return rows.map (·.1)

private def testForeignKeyAndIndexExecution : IO Unit := do
  let db ← Database.openMemory
  db.createTable (createTable items)
  db.createTable (createTable parts)
  match ← db.verifyTableSchema parts with
  | .ok () => pure ()
  | .error msg => throw (.userError s!"verifyTableSchema parts failed: {msg}")
  let withoutFk : Table "parts" [.int "id" .primaryKey, .int "item_id", .nullInt "alt_id", .text "label"] := {}
  match ← db.verifyTableSchema withoutFk with
  | .error _ => pure ()
  | .ok () => throw (.userError "verifyTableSchema must detect an undeclared foreign key")
  expect ((← db.inspectTableSchema "parts") == some partsSchema) "Inspected foreign keys"
  expect ((← db.migrateTable parts) == []) "A table with foreign keys needs no migration"

  -- SQLite enforces foreign keys only after enableForeignKeys, which has no effect in a transaction
  expect (!(← db.foreignKeysEnabled)) "Foreign keys are not enforced by default"
  insertPart db 99 none "orphan"
  let _ ← db.execDelete (deleteFrom parts)
  expectThrows (db.transaction (·.enableForeignKeys)) "enableForeignKeys inside a transaction"
  db.enableForeignKeys
  expect (← db.foreignKeysEnabled) "Foreign keys must be enforced"
  expectThrows (insertPart db 99 none "orphan") "Missing parent row"
  insertItem db "A" "Sencha" 1
  insertItem db "B" "Matcha" 2
  insertPart db 1 (some 2) "lid"
  insertPart db 2 (some 1) "cup"
  let _ ← db.execDelete (deleteFrom items |>.where' (fun r => r.col "items" "sku" ==. "A"))
  let rows : List (Int64 × Int64 × Option Int64 × String × Unit) ← db.query (fromTable parts |>.selectAll)
  expect (rows == [(2, 2, none, "cup", ())]) s!"ON DELETE CASCADE and SET NULL mismatch: {repr rows}"

  -- ON DELETE RESTRICT
  let strictParts : Table "strict_parts" [.int "item_id" .none (some { table := "items", column := "id", onDelete := some .restrict })] := {}
  db.createTable (createTable strictParts)
  let _ ← db.execInsert (insertInto strictParts |>.col "item_id" (2 : Int64) |>.build)
  expectThrows (db.execDelete (deleteFrom items)) "ON DELETE RESTRICT"

  -- CREATE INDEX, uniqueness, and DROP INDEX
  db.createIndex partsByItem
  expectThrows (db.createIndex partsByItem) "Index already exists"
  db.createIndex (createIndex parts "parts_by_item" ["item_id"] (ifNotExists := true))
  db.createIndex (createIndex parts "parts_label" ["label"] (unique := true))
  expect ((← indexNames db "parts") == ["parts_by_item", "parts_label"]) "Created indexes"
  expectThrows (insertPart db 2 none "cup") "UNIQUE INDEX must reject duplicates"
  expect ((← db.migrateTable parts) == []) "Separate indexes are not part of the schema"
  db.dropIndex (dropIndex "parts_label")
  insertPart db 2 none "cup"
  expectThrows (db.dropIndex (dropIndex "parts_label")) "Index does not exist"
  db.dropIndex (dropIndex "parts_label" (ifExists := true))
  expect ((← indexNames db "parts") == ["parts_by_item"]) "Dropped index"

  -- Foreign keys outside the Schema model are reported
  for (name, ddl) in
      [ ("fk_update", "CREATE TABLE fk_update (a INTEGER REFERENCES items (id) ON UPDATE CASCADE) STRICT")
      , ("fk_default", "CREATE TABLE fk_default (a INTEGER REFERENCES items (id) ON DELETE SET DEFAULT) STRICT")
      , ("fk_implicit", "CREATE TABLE fk_implicit (a INTEGER REFERENCES items) STRICT")
      , ("fk_double", "CREATE TABLE fk_double (a INTEGER REFERENCES items (id) REFERENCES parts (id)) STRICT")
      , ("fk_multi", "CREATE TABLE fk_multi (a INTEGER, b INTEGER, FOREIGN KEY (a, b) REFERENCES items (id, sku)) STRICT") ] do
    let _ ← db.execRaw { sql := ddl }
    expectThrows (db.inspectTableSchema name) s!"Unsupported foreign key: {name}"

private def testRebuildGuards : IO Unit := do
  let db ← Database.openMemory
  let _ ← db.execRaw { sql := "CREATE TABLE p (id INTEGER PRIMARY KEY) STRICT" }
  let _ ← db.execRaw { sql := "INSERT INTO p VALUES (1)" }
  let _ ← db.execRaw { sql := "CREATE TABLE c (a INTEGER NOT NULL REFERENCES p(id), b INTEGER NOT NULL) STRICT" }
  let _ ← db.execRaw { sql := "INSERT INTO c VALUES (2,1), (1,2)" }
  db.enableForeignKeys
  let old : Table "c" [.int "a" .none (some { table := "p", column := "id" }), .int "b"] := {}
  let moved : Table "c" [.int "a", .int "b" .none (some { table := "p", column := "id" })] := {}
  expectThrows (db.migrateTable moved) "A violation on row 2 cannot replace one on row 1"
  expect ((← db.verifyTableSchema old).isOk) "Failed migration must restore the old reference"
  expect (← db.foreignKeysEnabled) "Restore enforcement after a violation swap"

  let target : Table "t" [.int "b", .int "a"] := {}
  let _ ← db.execRaw { sql := "CREATE TABLE t (a INTEGER NOT NULL, b INTEGER NOT NULL) STRICT" }
  let _ ← db.execRaw { sql := "CREATE TEMP TABLE log (n INTEGER)" }
  let _ ← db.execRaw { sql := "CREATE TEMP TRIGGER record_a AFTER INSERT ON main.t BEGIN INSERT INTO log VALUES (NEW.a); END" }
  expectThrows (db.migrateTable target) "Rebuild must not discard a TEMP trigger"
  let _ ← db.execRaw { sql := "INSERT INTO t (a,b) VALUES (3,4)" }
  let logged : List (Int64 × Unit) ← db.queryRaw { sql := "SELECT n FROM log" } [.int "n"]
  expect (logged == [(3, ())]) "TEMP trigger must still fire"

  IO.FS.withTempFile fun _ path => do
    let localDb ← Database.openFile path
    let _ ← localDb.execRaw { sql := "CREATE TEMP TABLE t (a INTEGER NOT NULL, b INTEGER NOT NULL) STRICT" }
    let _ ← localDb.execRaw { sql := "INSERT INTO t VALUES (41,42)" }
    expectThrows (localDb.migrateTable target) "Rebuild must not persist TEMP rows"
    let rows : List (Int64 × Int64 × Unit) ← localDb.queryRaw { sql := "SELECT a,b FROM temp.t" } [.int "a", .int "b"]
    expect (rows == [(41, 42, ())]) "Refusal must keep TEMP rows"
    let reopened ← Database.openFile path
    expect ((← reopened.inspectTableSchema "t").isNone) "No persistent copy on another connection"

private def testRebuildExecution : IO Unit := do
  let db ← Database.openMemory
  db.enableForeignKeys
  db.createTable (createTable items)
  db.createTable (createTable parts)
  db.createIndex (createIndex items "items_quantity" ["quantity", "sku"])
  insertItem db "A" "Sencha" 12
  insertItem db "B" "Matcha" 5
  insertItem db "C" "It's \"tea\"" (-9223372036854775808)
  insertPart db 1 (some 2) "lid"
  insertPart db 3 none "cup"
  let _ ← db.execDelete (deleteFrom items |>.where' (fun r => r.col "items" "sku" ==. "B"))
  let _ ← db.execRaw { sql := "CREATE TABLE log (n INTEGER) STRICT" }
  let _ ← db.execRaw { sql := "CREATE TRIGGER items_log AFTER INSERT ON items BEGIN INSERT INTO log VALUES (NEW.id); END" }
  let before ← partRows db
  expect (before == [(1, 1, none, "lid", ()), (2, 3, none, "cup", ())]) "Rows before the rebuild"

  -- Reordering, a new UNIQUE, relaxed nullability, and a new nullable column copy every row.
  -- No destructive opt-in is needed, and referencing rows survive the DROP TABLE.
  let plan ← db.planTableMigration itemsReorderedTable
  expect (plan == [.rebuildTable "items" "leanquill_rebuild_items" itemsReordered
    ["id", "name", "sku", "quantity", "active"] []]) s!"Live rebuild plan: {repr plan}"
  expect (!isDestructiveMigration plan) "A full copy is not destructive"
  -- Inside a transaction SQLite cannot suspend foreign keys, so DROP TABLE would delete parts rows
  expectThrows (db.transaction (·.migrateTable itemsReorderedTable)) "Rebuild of a referenced table in a transaction"
  expect ((← partRows db) == before) "Refused rebuild must keep referencing rows"
  expect ((← db.migrateTable itemsReorderedTable) == plan) "Rebuild migration"
  expect ((← db.migrateTable itemsReorderedTable) == []) "Rebuild re-run must be a no-op"
  match ← db.verifyTableSchema itemsReorderedTable with
  | .ok () => pure ()
  | .error msg => throw (.userError s!"Rebuilt table does not match: {msg}")
  let rebuilt : List (Int64 × String × String × Option Int64 × Bool × Option String × Unit) ←
    db.query (fromTable itemsReorderedTable |>.orderBy (fun r => r.col "items" "id") |>.selectAll)
  expect (rebuilt == [(1, "Sencha", "A", some 12, true, none, ()),
    (3, "It's \"tea\"", "C", some (-9223372036854775808), true, none, ())]) s!"Rebuild must keep every row: {repr rebuilt}"
  expect ((← partRows db) == before) "Referencing rows must survive the rebuild"
  expect (← db.foreignKeysEnabled) "Foreign keys must be enforced again"
  expect ((← indexNames db "items") == ["items_quantity"]) "Indexes must survive the rebuild"
  let logged : List (Int64 × Unit) ← db.queryRaw { sql := "SELECT n FROM log" } [.int "n"]
  expect logged.isEmpty "Triggers must not fire for copied rows"
  let _ ← db.execInsert
    (insertInto itemsReorderedTable |>.col "name" "Hojicha" |>.col "sku" "D" |>.col "active" true |>.build)
  let logged : List (Int64 × Unit) ← db.queryRaw { sql := "SELECT n FROM log" } [.int "n"]
  expect (logged == [(4, ())]) "Triggers must survive the rebuild"
  let hojicha :=
    insertInto itemsReorderedTable |>.col "name" "Hojicha" |>.col "sku" "E" |>.col "active" true |>.build
  expectThrows (db.execInsert hojicha) "The new UNIQUE constraint must be enforced"

  -- The referencing table can be rebuilt too, also inside a transaction, and keeps its foreign keys
  let partsPlan ← db.transaction (·.migrateTable partsReorderedTable)
  expect (partsPlan == [.rebuildTable "parts" "leanquill_rebuild_parts" partsReordered
    ["id", "label", "alt_id", "item_id"] []]) "Foreign key columns are copied"
  let _ ← db.execDelete (deleteFrom itemsReorderedTable |>.where' (fun r => r.col "items" "id" ==. (1 : Int64)))
  let partsLeft : List (Int64 × String × Option String × Option Int64 × Int64 × Unit) ←
    db.query (fromTable partsReorderedTable |>.selectAll)
  expect (partsLeft == [(2, "cup", none, none, 3, ())]) "Rebuilt foreign keys must cascade"

  -- Existing rows that violate a new constraint abort the migration without changes
  let small : Table "small" [.int "a", .int "b"] := {}
  let uniqueSmall : Table "small" [.int "a" .unique, .int "b"] := {}
  let narrowSmall : Table "small" [.int "a" .unique] := {}
  db.createTable (createTable small)
  db.createIndex (createIndex small "small_b" ["b"])
  for (a, b) in ([(1, 1), (1, 2)] : List (Int64 × Int64)) do
    let _ ← db.execInsert (insertInto small |>.col "a" a |>.col "b" b |>.build)
  expectThrows (db.migrateTable uniqueSmall) "Duplicate values violate the new UNIQUE constraint"
  expect ((← db.inspectTableSchema "small") == some [.int "a", .int "b"]) "Failed rebuild must keep the schema"
  let smallRows : List (Int64 × Int64 × Unit) ← db.query (fromTable small |>.selectAll)
  expect (smallRows == [(1, 1, ()), (1, 2, ())]) "Failed rebuild must keep the rows"
  expect (← db.foreignKeysEnabled) "Foreign keys must be enforced after a failed migration"

  -- A partial copy is destructive, and an index on a lost column blocks it
  let _ ← db.execDelete (deleteFrom small |>.where' (fun r => r.col "small" "b" ==. (2 : Int64)))
  expectThrows (db.migrateTable narrowSmall) "A partial copy requires allowDestructive"
  expectThrows (db.migrateTable narrowSmall (allowDestructive := true)) "An index on a lost column blocks the rebuild"
  db.dropIndex (dropIndex "small_b")
  expect ((← db.migrateTable narrowSmall (allowDestructive := true)) ==
    [.rebuildTable "small" "leanquill_rebuild_small" [.int "a" .unique] ["a"] ["b"]]) "Partial copy"
  let narrowRows : List (Int64 × Unit) ← db.query (fromTable narrowSmall |>.selectAll)
  expect (narrowRows == [(1, ())]) "Partial copy must keep the copied column"

  -- Adding a foreign key checks existing rows, and recreating a referenced table reports orphans
  let owned : Table "small" [.int "a" .unique (some { table := "items", column := "id" })] := {}
  expectThrows (db.migrateTable owned) "Existing rows must satisfy a new foreign key"
  let _ ← db.execUpdate (updateTable narrowSmall |>.set "a" (3 : Int64))
  expect ((← db.migrateTable owned).length == 1) "New foreign key"
  let retyped : Table "items" [.text "id" .primaryKey] := {}
  expectThrows (db.migrateTable retyped (allowDestructive := true)) "Recreating a referenced table must not leave orphans"
  expect ((← db.query (fromTable itemsReorderedTable |>.selectAll)).length == 2) "Refused recreation must keep rows"

  -- SQLite cannot rename a table while a view refers to the dropped name, so the migration rolls back
  let viewed : Table "viewed" [.int "a", .int "b"] := {}
  let viewedReordered : Table "viewed" [.int "b", .int "a"] := {}
  db.createTable (createTable viewed)
  let _ ← db.execInsert (insertInto viewed |>.col "a" (1 : Int64) |>.col "b" (2 : Int64) |>.build)
  let _ ← db.execRaw { sql := "CREATE VIEW viewed_a AS SELECT a FROM viewed" }
  expectThrows (db.migrateTable viewedReordered) "Rebuild of a table used by a view"
  let viewedRows : List (Int64 × Unit) ← db.queryRaw { sql := "SELECT a FROM viewed_a" } [.int "a"]
  expect (viewedRows == [(1, ())]) "Refused rebuild must keep the table and its view"
  let _ ← db.execRaw { sql := "DROP VIEW viewed_a" }
  expect ((← db.migrateTable viewedReordered).length == 1) "Rebuild after dropping the view"

  -- ADD COLUMN accepts a foreign key while foreign keys are enforced
  let linked : Table "viewed" [.int "b", .int "a", .nullInt "item" .none (some { table := "items", column := "id", onDelete := some .setNull })] := {}
  expect (((← db.migrateTable linked).map MigrationOp.isDestructive) == [false]) "ADD COLUMN with a foreign key"
  expect ((← db.migrateTable linked) == []) "ADD COLUMN with a foreign key re-run must be a no-op"
  let link (item : Int64) := updateTable linked |>.set "item" item
  expectThrows (db.execUpdate (link 99)) "An added foreign key must be enforced"
  expect ((← db.execUpdate (link 3)) == 1) "An added foreign key accepts an existing row"

  -- Self-referencing tables
  let tree : Table "tree" [.int "id" .primaryKey, .nullInt "up" .none (some { table := "tree", column := "id", onDelete := some .cascade })] := {}
  let treeReordered : Table "tree" [.nullInt "up" .none (some { table := "tree", column := "id", onDelete := some .cascade }), .int "id" .primaryKey] := {}
  db.createTable (createTable tree)
  for (id, up) in ([(1, none), (2, some 1), (3, some 2)] : List (Int64 × Option Int64)) do
    let _ ← db.execInsert (insertInto tree |>.col "id" id |>.col "up" up |>.build)
  expect ((← db.migrateTable treeReordered).length == 1) "Self-referencing rebuild"
  let treeRows : List (Option Int64 × Int64 × Unit) ←
    db.query (fromTable treeReordered |>.orderBy (fun r => r.col "tree" "id") |>.selectAll)
  expect (treeRows == [(none, 1, ()), (some 1, 2, ()), (some 2, 3, ())])
    "Self-referencing rows must survive"
  let _ ← db.execDelete (deleteFrom treeReordered |>.where' (fun r => r.col "tree" "id" ==. (1 : Int64)))
  expect ((← db.query (fromTable treeReordered |>.selectAll)).isEmpty) "Self-referencing cascade after the rebuild"

def main : IO Unit := do
  testPureCompiler
  testQuillRow
  testPostgresDialect
  testAggregateValidity
  testMigrationPlanner
  testForeignKeyAndIndexSql
  testRenderedExpressions
  testNotPrecedence
  testSqliteExecution
  testDriverChecks
  testSchemaVerification
  testAggregateExecution
  testMigrationExecution
  testForeignKeyAndIndexExecution
  testRebuildGuards
  testRebuildExecution
  IO.println "All leanquill unit and SQLite integration tests passed."
