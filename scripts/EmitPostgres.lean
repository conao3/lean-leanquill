import Leanquill

/-! Writes a `psql` script of compiled PostgreSQL statements and its expected output.
Run by `scripts/check_postgres.sh`, which executes the script and compares the output. -/

open Leanquill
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
  , .int "item_id" .none (some { table := "items", column := "id", onDelete := some .cascade })
  , .nullText "body"
  ]

private abbrev notesAdded : Schema := notesSchema ++ [.nullBool "pinned", .nullInt "rank"]

private abbrev notesDropped : Schema := notesSchema ++ [.nullInt "rank"]

private abbrev notesRebuilt : Schema :=
  [ .int "id" .primaryKey
  , .nullInt "rank"
  , .nullText "body" .unique
  , .nullText "author"
  , .int "item_id" .none (some { table := "items", column := "id", onDelete := some .cascade })
  ]

private abbrev notesPartial : Schema :=
  [ .nullText "body"
  , .int "id" .primaryKey
  ]

private def items : Table "items" itemsSchema := {}
private def notes : Table "notes" notesSchema := {}
private def notesR : Table "notes" notesRebuilt := {}
private def notesP : Table "notes" notesPartial := {}

private structure Script where
  sql : Array String := #[]
  expected : Array String := #[]
  prepared : Nat := 0

private abbrev Emit := StateT Script IO

private def literal : SqlValue → String
  | .int v => s!"'{v}'"
  | .text s => "'" ++ s.replace "'" "''" ++ "'"
  | .bool b => if b then "true" else "false"
  | .null => "NULL"

private def step (label : String) (sql expected : List String) : Emit Unit :=
  modify fun s => { s with
    sql := s.sql ++ (s!"\\echo -- {label}" :: sql)
    expected := s.expected ++ (s!"-- {label}" :: expected) }

private def okOrThrow (label : String) : Except CompileError α → Emit α
  | .ok a => return a
  | .error e => throw (.userError s!"Compilation failed for {label}: {repr e}")

/-- `PREPARE` and `EXECUTE` lines binding the compiled parameters to `$1..$N`. -/
private def prepare (c : CompiledSql) : Emit (List String) := do
  let n := (← get).prepared
  modify fun s => { s with prepared := n + 1 }
  let types := c.params.map fun p => (Dialect.postgres.typeKw p.sqlType.prim).render
  let args := c.params.map fun p => literal p.value
  let parens (xs : List String) := if xs.isEmpty then "" else "(" ++ ", ".intercalate xs ++ ")"
  return [s!"PREPARE q{n} {parens types} AS {c.sql};", s!"EXECUTE q{n} {parens args};"]

/-- Execute a statement with bound parameters and expect these output lines: one per returned row
with `|` between columns, then the command tag for anything but `SELECT`. -/
private def run (label : String) (res : Except CompileError CompiledSql) (expected : List String) :
    Emit Unit := do
  step label (← prepare (← okOrThrow label res)) ("PREPARE" :: expected)

/-- Execute a DDL statement, which PostgreSQL cannot prepare. -/
private def ddl (label : String) (res : Except CompileError CompiledSql) (tag : String) : Emit Unit := do
  let c ← okOrThrow label res
  if !c.params.isEmpty then
    throw (.userError s!"DDL must not have parameters: {label}")
  step label [c.sql ++ ";"] [tag]

/-- Expect the last of `sql` to fail with this `SQLSTATE`. -/
private def failing (label : String) (sql : List String) (expected : List String) (code : String) : Emit Unit :=
  step label (["\\set ON_ERROR_STOP off"] ++ sql ++ ["\\echo SQLSTATE :SQLSTATE", "\\set ON_ERROR_STOP on"])
    (expected ++ [s!"SQLSTATE {code}"])

private def migrationSql (label : String) (ops : List MigrationOp) : Emit (List String) := do
  let stmts ← ops.mapM fun op => okOrThrow label (compileMigrationOpFor .postgres op)
  return stmts.flatten.map (·.sql ++ ";")

/-- Plan a migration, check the planned operations, and run it in one transaction. -/
private def migrate (label tableName : String) (current target : Schema) (plan : List MigrationOp)
    (tags : List String) : Emit Unit := do
  let ops := planTableMigration tableName (some current) (some target)
  if ops != plan then
    throw (.userError s!"Unexpected plan for {label}: {repr ops}")
  step label (["BEGIN;"] ++ (← migrationSql label ops) ++ ["COMMIT;"]) (["BEGIN"] ++ tags ++ ["COMMIT"])

private def query (label sql : String) (expected : List String) : Emit Unit :=
  step label [sql] expected

private def insertItem (id : Int64) (sku name : String) (quantity : Int64) (active : Bool) :=
  insertInto items
    |>.col "id" id
    |>.col "sku" sku
    |>.col "name" name
    |>.col "quantity" quantity
    |>.col "active" active

private def insertNote (id itemId : Int64) (body : Option String) :=
  insertInto notes |>.col "id" id |>.col "item_id" itemId |>.col "body" body

private def rebuildTags (rows : Nat) : List String :=
  ["CREATE TABLE", s!"INSERT 0 {rows}", "DROP TABLE", "ALTER TABLE"]

private def script : Emit Unit := do
  -- DDL
  ddl "CREATE TABLE items" ((createTable items).compileFor .postgres) "CREATE TABLE"
  ddl "CREATE TABLE IF NOT EXISTS items" ((createTable items (ifNotExists := true)).compileFor .postgres) "CREATE TABLE"
  ddl "CREATE TABLE notes" ((createTable notes).compileFor .postgres) "CREATE TABLE"
  let byItem := createIndex notes "notes_by_item" ["item_id", "id"]
  ddl "CREATE INDEX" (byItem.compileFor .postgres) "CREATE INDEX"
  ddl "CREATE UNIQUE INDEX IF NOT EXISTS"
    ((createIndex items "items_name" ["name"] (unique := true) (ifNotExists := true)).compileFor .postgres) "CREATE INDEX"

  -- INSERT, ON CONFLICT, and bound values
  let payload := "'; DROP TABLE items; --"
  run "INSERT ... RETURNING" ((insertItem 1 "TEA-01" "Sencha" 12 true).returningAll.compileFor .postgres)
    ["1|TEA-01|Sencha|12|t", "INSERT 0 1"]
  run "INSERT without RETURNING" ((insertItem 2 "TEA-02" "Matcha" 5 false).build.compileFor .postgres) ["INSERT 0 1"]
  run "INSERT of quotes and SQL" ((insertItem 3 "TEA-03" payload Int64.minValue true).returningAll.compileFor .postgres)
    [s!"3|TEA-03|{payload}|-9223372036854775808|t", "INSERT 0 1"]
  run "ON CONFLICT DO UPDATE ... RETURNING"
    (((insertItem 9 "TEA-01" "Ignored" 20 true).onConflictDoUpdate ["sku"]
      (fun u => u.set "quantity" (20 : Int64))).returningAll.compileFor .postgres)
    ["1|TEA-01|Sencha|20|t", "INSERT 0 1"]
  run "ON CONFLICT DO NOTHING"
    (((insertItem 9 "TEA-01" "Ignored" 99 true).onConflictDoNothing ["sku"]).compileFor .postgres) ["INSERT 0 0"]
  run "INSERT note" ((insertNote 1 1 (some "First harvest")).build.compileFor .postgres) ["INSERT 0 1"]
  run "INSERT note with NULL" ((insertNote 2 1 none).returningAll.compileFor .postgres) ["2|1|<NULL>", "INSERT 0 1"]
  run "INSERT note of another item" ((insertNote 3 3 (some "Kept")).build.compileFor .postgres) ["INSERT 0 1"]

  -- Constraints
  failing "REFERENCES violation"
    (← prepare (← okOrThrow "note" ((insertNote 9 99 none).build.compileFor .postgres))) ["PREPARE"] "23503"
  failing "UNIQUE INDEX violation"
    (← prepare (← okOrThrow "item" ((insertItem 9 "TEA-09" "Sencha" 1 true).build.compileFor .postgres))) ["PREPARE"] "23505"

  -- SELECT
  run "SELECT with LEFT JOIN"
    ((fromTable items
      |>.leftJoin notes (fun r => r.col "items" "id" ==. r.col "notes" "item_id")
      |>.where' (fun r => r.col "items" "quantity" >. (0 : Int64) &&. r.col "items" "name" like. "%cha%")
      |>.orderBy (fun r => r.col "items" "id") .asc
      |>.orderBy (fun r => r.col "notes" "id") .asc
      |>.limitOffset 10 1
      |>.select (fun r =>
        .cons "name" (r.col "items" "name")
          (.cons "body" (r.col "notes" "body")
            (.single "text" (Expr.coalesce (r.col "notes" "body") (.param (t := .text) "none")))))).compileFor .postgres)
    ["Sencha|<NULL>|none", "Matcha|<NULL>|none"]
  run "SELECT with IN and a bound Bool"
    ((fromTable items
      |>.where' (fun r => Expr.inListOf (r.col "items" "sku") ["TEA-01", "TEA-02"] &&. r.col "items" "active" ==. false)
      |>.selectAll).compileFor .postgres)
    ["2|TEA-02|Matcha|5|f"]
  run "NOT inside other expressions"
    ((fromTable items
      |>.leftJoin notes (fun r => r.col "items" "id" ==. r.col "notes" "item_id" &&. r.col "notes" "id" ==. (1 : Int64))
      |>.orderBy (fun r => r.col "items" "id")
      |>.select (fun r =>
        let noBody := Expr.not (r.col "notes" "body" ==. "First harvest")
        .cons "id" (r.col "items" "id")
          (.cons "unknown" (.isNull noBody)
            (.cons "among" (.inList noBody true [])
              (.single "right" (r.col "items" "active" ==. Expr.not (r.col "items" "active"))))))).compileFor .postgres)
    ["1|f|f|f", "2|t|<NULL>|f", "3|t|<NULL>|f"]
  run "SELECT by a bound SQL payload"
    ((fromTable items |>.where' (fun r => r.col "items" "name" ==. payload)
      |>.select (fun r => .single "id" (r.col "items" "id"))).compileFor .postgres) ["3"]
  run "GROUP BY, HAVING, COUNT, and SUM"
    ((fromTable items
      |>.innerJoin notes (fun r => r.col "items" "id" ==. r.col "notes" "item_id")
      |>.groupBy (fun r => r.col "items" "name")
      |>.having (fun r => (AggExpr.sum (r.col "items" "quantity")).gev (10 : Int64))
      |>.orderByAgg (fun _ => .countAll) .desc
      |>.selectAgg (fun r =>
        .cons "name" (.expr (r.col "items" "name"))
          (.cons "n" .countAll
            (.cons "bodies" (.count (r.col "notes" "body"))
              (.single "total" (.sum (r.col "items" "quantity"))))))).compileFor .postgres)
    ["Sencha|2|1|40"]

  -- UPDATE and DELETE
  run "UPDATE ... RETURNING"
    ((updateTable items |>.set "quantity" (7 : Int64) |>.where' (fun r => r.col "items" "sku" ==. "TEA-02")
      |>.returningAll).compileFor .postgres)
    ["2|TEA-02|Matcha|7|f", "UPDATE 1"]
  run "DELETE ... RETURNING"
    ((deleteFrom items |>.where' (fun r => r.col "items" "id" ==. (2 : Int64)) |>.returningAll).compileFor .postgres)
    ["2|TEA-02|Matcha|7|f", "DELETE 1"]

  -- Migrations on populated tables
  migrate "ADD COLUMN" "notes" notesSchema notesAdded
    [.addColumn "notes" (.nullBool "pinned"), .addColumn "notes" (.nullInt "rank")] ["ALTER TABLE", "ALTER TABLE"]
  migrate "DROP COLUMN" "notes" notesAdded notesDropped [.dropColumn "notes" "pinned"] ["ALTER TABLE"]
  migrate "Rebuild with every column" "notes" notesDropped notesRebuilt
    [.rebuildTable "notes" "leanquill_rebuild_notes" notesRebuilt ["id", "rank", "body", "item_id"] []] (rebuildTags 3)
  let allNotes :=
    fromTable notesR |>.orderBy (fun r => r.col "notes" "id") .asc |>.selectAll
  run "Rows after the rebuild" (allNotes.compileFor .postgres)
    ["1|<NULL>|First harvest|<NULL>|1", "2|<NULL>|<NULL>|<NULL>|1", "3|<NULL>|Kept|<NULL>|3"]
  query "Columns after the rebuild"
    "SELECT column_name, data_type, is_nullable FROM information_schema.columns WHERE table_name = 'notes' ORDER BY ordinal_position;"
    ["id|bigint|NO", "rank|bigint|YES", "body|text|YES", "author|text|YES", "item_id|bigint|NO"]
  let insertRebuilt (id itemId : Int64) (body : String) :=
    insertInto notesR |>.col "id" id |>.col "item_id" itemId |>.col "body" (some body) |>.build
  failing "UNIQUE after the rebuild"
    (← prepare (← okOrThrow "note" ((insertRebuilt 9 1 "Kept").compileFor .postgres))) ["PREPARE"] "23505"
  failing "REFERENCES after the rebuild"
    (← prepare (← okOrThrow "note" ((insertRebuilt 9 99 "New").compileFor .postgres))) ["PREPARE"] "23503"
  run "ON DELETE CASCADE after the rebuild"
    ((deleteFrom items |>.where' (fun r => r.col "items" "id" ==. (1 : Int64))).compileFor .postgres) ["DELETE 1"]
  run "Remaining rows" (allNotes.compileFor .postgres) ["3|<NULL>|Kept|<NULL>|3"]

  -- PostgreSQL refuses to drop a referenced table, and the transaction keeps everything
  let itemsReordered : Schema := itemsSchema.reverse
  let referenced ← migrationSql "referenced" (planTableMigration "items" (some itemsSchema) (some itemsReordered))
  failing "Rebuild of a referenced table" (["BEGIN;"] ++ referenced.take 3)
    ["BEGIN", "CREATE TABLE", "INSERT 0 1"] "2BP01"
  step "ROLLBACK" ["ROLLBACK;"] ["ROLLBACK"]

  migrate "Rebuild losing columns" "notes" notesRebuilt notesPartial
    [.rebuildTable "notes" "leanquill_rebuild_notes" notesPartial ["body", "id"] ["rank", "author", "item_id"]] (rebuildTags 1)
  run "Rows after losing columns" ((fromTable notesP |>.selectAll).compileFor .postgres) ["Kept|3"]
  migrate "Rebuild of the now unreferenced table" "items" itemsSchema itemsReordered
    [.rebuildTable "items" "leanquill_rebuild_items" itemsReordered ["active", "quantity", "name", "sku", "id"] []] (rebuildTags 1)
  query "Rows after reordering" "TABLE items;" [s!"t|-9223372036854775808|{payload}|TEA-03|3"]
  migrate "Recreated empty table" "items" itemsReordered [.text "id" .primaryKey]
    [.recreateTable "items" [.text "id" .primaryKey]] ["DROP TABLE", "CREATE TABLE"]
  query "No rows after recreation" "SELECT COUNT(*) FROM items;" ["0"]

  -- DROP INDEX
  ddl "CREATE INDEX to drop" ((createIndex notesP "notes_body" ["body"]).compileFor .postgres) "CREATE INDEX"
  ddl "DROP INDEX" ((dropIndex "notes_body").compileFor .postgres) "DROP INDEX"
  ddl "DROP INDEX IF EXISTS" ((dropIndex "notes_body" (ifExists := true)).compileFor .postgres) "DROP INDEX"
  let missing ← okOrThrow "missing index" ((dropIndex "notes_body").compileFor .postgres)
  failing "DROP INDEX of a missing index" [missing.sql ++ ";"] [] "42704"

def main (args : List String) : IO Unit := do
  let [sqlPath, expectedPath] := args
    | throw (.userError "usage: EmitPostgres.lean SQL_FILE EXPECTED_FILE")
  let ((), s) ← script.run {}
  IO.FS.writeFile sqlPath ("\n".intercalate s.sql.toList ++ "\n")
  IO.FS.writeFile expectedPath ("\n".intercalate s.expected.toList ++ "\n")
