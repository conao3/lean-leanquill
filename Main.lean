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
  ]

private abbrev notesSchema : Schema :=
  [ .int "id" .primaryKey
  , .int "item_id" .none (some { table := "items", column := "id", onDelete := some .cascade })
  , .nullText "body"
  ]

private def items : Table "items" itemsSchema := {}
private def notes : Table "notes" notesSchema := {}

private structure Item where
  id : Int64
  sku : String
  name : String
  quantity : Int64
  deriving DecidableEq, Repr

quill_row Item for (Schema.stripConstraints itemsSchema) := id sku name quantity

private structure ItemWithNote where
  id : Int64
  name : String
  body : Option String
  deriving DecidableEq, Repr

private abbrev itemNoteSchema : Schema :=
  [ .int "id"
  , .text "name"
  , .nullText "body"
  ]

quill_row ItemWithNote for itemNoteSchema := id name body

private structure StockTotal where
  name : String
  count : Int64
  total : Option Int64
  deriving DecidableEq, Repr

quill_row StockTotal for [.text "name", .int "n", .nullInt "total"] := name count total

private abbrev itemsSchemaV2 : Schema :=
  itemsSchema ++ [.nullText "origin"]

private def itemsV2 : Table "items" itemsSchemaV2 := {}

private abbrev itemsSchemaV3 : Schema :=
  [ .int "id" .primaryKey
  , .text "name" .unique
  , .text "sku" .unique
  , .int "quantity"
  , .nullText "origin"
  ]

private def itemsV3 : Table "items" itemsSchemaV3 := {}

private def showCompiled (label : String) (res : Except CompileError CompiledSql) : IO Unit := do
  match res with
  | .ok c =>
    IO.println s!"-- {label}"
    IO.println s!"sql:    {c.sql}"
    if !c.params.isEmpty then
      IO.println s!"params: {repr c.params}"
  | .error e =>
    throw (.userError s!"Compilation failed for {label}: {repr e}")

private def showMigration (ops : List MigrationOp) : IO Unit := do
  for op in ops do
    match compileMigrationOp op with
    | .ok stmts => stmts.forM fun stmt => IO.println s!"sql:    {stmt.sql}"
    | .error e => throw (.userError s!"Migration compilation failed: {repr e}")

def main : IO Unit := do
  let db ← Database.openMemory
  db.enableForeignKeys

  let ddlItems := createTable items (ifNotExists := true)
  let ddlNotes := createTable notes (ifNotExists := true)
  showCompiled "1. CREATE TABLE ... STRICT (items)" ddlItems.compile
  db.createTable ddlItems
  db.createTable ddlNotes

  match ← db.verifyTableSchema items with
  | .ok () => pure ()
  | .error msg => throw (.userError s!"Schema verification failed: {msg}")

  let insertSencha :=
    insertInto items
      |>.col "sku" "TEA-01"
      |>.col "name" "Sencha"
      |>.col "quantity" (12 : Int64)
      |>.returningAll
  showCompiled "2. INSERT ... RETURNING (decoded into Item)" insertSencha.compile
  let sencha : Item ← db.insertReturningOneAs insertSencha
  IO.println s!"result: {repr sencha}"

  let _matcha : Item ← db.insertReturningOneAs
    (insertInto items
      |>.col "sku" "TEA-02"
      |>.col "name" "Matcha"
      |>.col "quantity" (5 : Int64)
      |>.returningAll)

  let upsertSencha :=
    insertInto items
      |>.col "sku" "TEA-01"
      |>.col "name" "Sencha"
      |>.col "quantity" (20 : Int64)
      |>.onConflictDoUpdate ["sku"] (fun u => u.set "quantity" (20 : Int64))
      |>.returningAll
  showCompiled "3. ON CONFLICT DO UPDATE ... RETURNING" upsertSencha.compile
  let updated : Item ← db.insertReturningOneAs upsertSencha
  IO.println s!"result: {repr updated}"

  let _ ← db.execInsert
    (insertInto notes
      |>.col "item_id" sencha.id
      |>.col "body" (some "First harvest")
      |>.build)

  let leftJoinQuery (nameFilter : String) :=
    fromTable items
      |>.leftJoin notes (fun r => r.col "items" "id" ==. r.col "notes" "item_id")
      |>.where' (fun r => r.col "items" "name" ==. nameFilter)
      |>.orderBy (fun r => r.col "items" "id") .asc
      |>.limit 10
      |>.select (fun r =>
        .cons "id" (r.col "items" "id")
          (.cons "name" (r.col "items" "name")
            (.single "body" (r.col "notes" "body"))))

  let normalJoin := leftJoinQuery "Matcha"
  showCompiled "4. SELECT with LEFT JOIN (right column typed Option String)" normalJoin.compile
  let matchaRows : List ItemWithNote ← db.queryAs normalJoin
  IO.println s!"rows:   {repr matchaRows}"

  let sqliPayload := "Sencha'; DROP TABLE items; --"
  let sqliJoin := leftJoinQuery sqliPayload
  showCompiled "5. Same query with SQLi payload (statement cache hit)" sqliJoin.compile
  let sqliRows ← db.query sqliJoin
  let remaining : List Item ← db.queryAs
    (fromTable items
      |>.orderBy (fun r => r.col "items" "id") .asc
      |>.selectAll)
  IO.println s!"sqli rows: {sqliRows.length}, items table intact: {remaining.length} rows"

  let stats ← db.cacheStats
  IO.println s!"-- 6. Prepared statement cache"
  IO.println s!"entries: {stats.entries}, hits: {stats.hits}"

  let stockByName :=
    fromTable items
      |>.groupBy (fun r => r.col "items" "name")
      |>.having (fun r => (AggExpr.sum (r.col "items" "quantity")).gev (10 : Int64))
      |>.selectAgg (fun r =>
        .cons "name" (.expr (r.col "items" "name"))
          (.cons "n" .countAll
            (.single "total" (.sum (r.col "items" "quantity")))))
  showCompiled "7. GROUP BY with HAVING (SUM typed Option Int64)" stockByName.compile
  let stockRows : List StockTotal ← db.queryAs stockByName
  IO.println s!"rows:   {repr stockRows}"

  IO.println "-- 8. Schema migration (ADD COLUMN, then an idempotent re-run)"
  showMigration (← db.planTableMigration itemsV2)
  let applied ← db.migrateTable itemsV2
  let rerun ← db.migrateTable itemsV2
  IO.println s!"applied: {applied.length}, re-run: {rerun.length}"

  showCompiled "9. Foreign key" ddlNotes.compile
  let orphan := insertInto notes |>.col "item_id" (99 : Int64) |>.build
  let rejected ← try let _ ← db.execInsert orphan; pure false catch _ => pure true
  IO.println s!"note for a missing item rejected: {rejected}"

  let notesByItem := createIndex notes "notes_by_item" ["item_id"]
  showCompiled "10. CREATE INDEX (columns checked against the schema)" notesByItem.compile
  db.createIndex notesByItem

  IO.println "-- 11. Table rebuild that copies every row (reorder columns, add UNIQUE)"
  let rebuildPlan ← db.planTableMigration itemsV3
  showMigration rebuildPlan
  let before := (← db.query (fromTable itemsV2 |>.selectAll)).length
  let _ ← db.migrateTable itemsV3
  let after := (← db.query (fromTable itemsV3 |>.selectAll)).length
  let notesLeft := (← db.query (fromTable notes |>.selectAll)).length
  IO.println s!"destructive: {isDestructiveMigration rebuildPlan}, items: {before} -> {after}, notes: {notesLeft}"

  showCompiled "12. PostgreSQL dialect (compile only)" (ddlItems.compileFor .postgres)
  showCompiled "13. PostgreSQL placeholders" (stockByName.compileFor .postgres)
