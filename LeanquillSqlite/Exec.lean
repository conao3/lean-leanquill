import LeanquillSqlite.Conn
import Std.Data.HashSet

namespace LeanquillSqlite

open Leanquill

private def bindSqlValue (stmt : SQLite.Stmt) (idx : Int32) : SqlValue → IO Unit
  | .int v => stmt.bindInt64 idx v
  | .text s => do
    if s.toList.contains (Char.ofNat 0) then
      throw (.userError s!"Cannot bind TEXT parameter at ?{idx}: string contains NUL byte")
    stmt.bindText idx s
  | .bool b => stmt.bindInt64 idx (if b then 1 else 0)
  | .null => stmt.bindNull idx

private def bindTypedParams (stmt : SQLite.Stmt) (params : List TypedParam) : IO Unit := do
  let mut idx : Int32 := 1
  for p in params do
    if !p.wellTyped then
      throw (.userError s!"Parameter at ?{idx} does not match declared SqlType {repr p.sqlType}")
    bindSqlValue stmt idx p.value
    idx := idx + 1

/-- Bind the parameters of a `RawSql`. SQLite reads an unbound parameter as `NULL`, so a wrong number
of parameters is an error. -/
private def bindRawParams (stmt : SQLite.Stmt) (params : List SqlValue) : IO Unit := do
  let expected := (← stmt.bindParameterCount).toNat
  if params.length != expected then
    throw (.userError s!"Raw SQL expects {expected} parameters, got {params.length}")
  let mut idx : Int32 := 1
  for v in params do
    bindSqlValue stmt idx v
    idx := idx + 1

/-- Read a `TEXT` cell by its length in bytes. `columnText` alone stops at the first NUL byte, but it
must run first because it converts the cell to UTF-8. -/
private def readText (stmt : SQLite.Stmt) (col : ColumnDef) (idx : Int32) : IO String := do
  let _ ← stmt.columnText idx
  match String.fromUTF8? (← stmt.columnBlob idx) with
  | some s => return s
  | none => throw (.userError s!"Column '{col.name}' returned TEXT that is not valid UTF-8")

private def readCell (stmt : SQLite.Stmt) (col : ColumnDef) (idx : Int32) : IO SqlValue := do
  match ← stmt.columnType idx with
  | .null => return .null
  | .integer =>
    let n ← stmt.columnInt64 idx
    match col.sqlType.prim with
    | .bool =>
      if n == 0 then return .bool false
      else if n == 1 then return .bool true
      else throw (.userError s!"Column '{col.name}' expected boolean 0 or 1, got INTEGER {n}")
    | _ => return .int n
  | .text => return .text (← readText stmt col idx)
  | .float =>
    throw (.userError s!"Column '{col.name}' returned unexpected FLOAT value (possible integer overflow or non-STRICT table)")
  | .blob =>
    throw (.userError s!"Column '{col.name}' returned unexpected BLOB value")

private def readRowValues (stmt : SQLite.Stmt) (out : Schema) : IO (List SqlValue) := do
  let actual := stmt.columnCount.toNat
  if actual != out.length then
    throw (.userError s!"Column count mismatch: expected {out.length}, got {actual}")
  let mut vals : Array SqlValue := #[]
  let mut idx : Int32 := 0
  for col in out do
    let v ← readCell stmt col idx
    vals := vals.push v
    idx := idx + 1
  return vals.toList

private def decodeChecked (out : Schema) (vals : List SqlValue) : IO (Row out) := do
  match decodeRow out vals with
  | .ok r => return r
  | .error err => throw (.userError s!"Row decode failed: {repr err}")

private def compileOrThrow (res : Except CompileError CompiledSql) : IO CompiledSql :=
  match res with
  | .ok c => return c
  | .error err => throw (.userError s!"SQL compilation failed: {repr err}")

private def runCachedRows (sess : Session) (compiled : CompiledSql) (out : Schema) :
    IO (List (Row out)) := do
  let stmt ← sess.getOrPrepare compiled.sql
  try
    bindTypedParams stmt compiled.params
    let mut rows : Array (Row out) := #[]
    while ← stmt.step do
      let vals ← readRowValues stmt out
      let row ← decodeChecked out vals
      rows := rows.push row
    return rows.toList
  finally
    try
      stmt.reset
      stmt.clearBindings
    catch _ => pure ()

private def runCachedExec (sess : Session) (compiled : CompiledSql) : IO Int64 := do
  let stmt ← sess.getOrPrepare compiled.sql
  try
    bindTypedParams stmt compiled.params
    while ← stmt.step do
      pure ()
    sess.changes
  finally
    try
      stmt.reset
      stmt.clearBindings
    catch _ => pure ()

namespace Session

/-- Execute a `CREATE TABLE ... STRICT` DDL statement (not cached). -/
def createTable {name : String} {s : Schema} (sess : Session)
    (q : CreateTableQuery name s) : IO Unit := do
  let compiled ← compileOrThrow q.compile
  let st ← sess.ref.get
  st.db.exec compiled.sql

/-- Execute a `CREATE [UNIQUE] INDEX` DDL statement (not cached). -/
def createIndex {name : String} {s : Schema} (sess : Session)
    (q : CreateIndexQuery name s) : IO Unit := do
  let compiled ← compileOrThrow q.compile
  let st ← sess.ref.get
  st.db.exec compiled.sql

/-- Execute a `DROP INDEX` DDL statement (not cached). -/
def dropIndex (sess : Session) (q : DropIndexQuery) : IO Unit := do
  let compiled ← compileOrThrow q.compile
  let st ← sess.ref.get
  st.db.exec compiled.sql

/-- Execute a typed `SELECT` query and decode every row into `Row out`. -/
def query {sc : Scope} {out : Schema} (sess : Session) (q : SelectQuery sc out) :
    IO (List (Row out)) := do
  unless q.raw.limitOffset.all LimitOffset.inBounds do
    throw (.userError "LIMIT or OFFSET exceeds Int64 range")
  let compiled ← compileOrThrow q.compile
  runCachedRows sess compiled out

/-- Execute a typed `SELECT` query and decode every row into a Lean `structure` via `FromRow`. -/
def queryAs {α : Type} {sc : Scope} {out : Schema} [FromRow α out]
    (sess : Session) (q : SelectQuery sc out) : IO (List α) := do
  let rows ← sess.query q
  rows.mapM fun r =>
    match FromRow.fromRow r with
    | .ok a => return a
    | .error msg => throw (.userError s!"FromRow conversion failed: {msg}")

/-- Execute a typed `SELECT` query expecting at most one row. -/
def queryOne {sc : Scope} {out : Schema} (sess : Session) (q : SelectQuery sc out) :
    IO (Option (Row out)) := do
  match ← sess.query q with
  | [] => return none
  | [r] => return some r
  | _ => throw (.userError "Expected at most one row, got multiple rows")

/-- Execute a typed `SELECT` query expecting at most one row, decoded via `FromRow`. -/
def queryOneAs {α : Type} {sc : Scope} {out : Schema} [FromRow α out]
    (sess : Session) (q : SelectQuery sc out) : IO (Option α) := do
  match ← sess.queryAs (α := α) q with
  | [] => return none
  | [a] => return some a
  | _ => throw (.userError "Expected at most one row, got multiple rows")

/-- Execute a typed `INSERT` without `RETURNING`, returning affected row count. -/
def execInsert {name : String} {s : Schema} (sess : Session) (q : InsertQuery name s []) :
    IO Int64 := do
  let compiled ← compileOrThrow q.compile
  runCachedExec sess compiled

/-- Execute a typed `INSERT ... RETURNING` query and decode returned rows. -/
def insertReturning {name : String} {s ret : Schema} (sess : Session)
    (q : InsertQuery name s ret) : IO (List (Row ret)) := do
  let compiled ← compileOrThrow q.compile
  runCachedRows sess compiled ret

/-- Execute a typed `INSERT ... RETURNING` query and decode returned rows via `FromRow`. -/
def insertReturningAs {α : Type} {name : String} {s ret : Schema} [FromRow α ret]
    (sess : Session) (q : InsertQuery name s ret) : IO (List α) := do
  let rows ← sess.insertReturning q
  rows.mapM fun r =>
    match FromRow.fromRow r with
    | .ok a => return a
    | .error msg => throw (.userError s!"FromRow conversion failed: {msg}")

/-- Execute a typed `INSERT ... RETURNING` expecting exactly one returned row. -/
def insertReturningOneAs {α : Type} {name : String} {s ret : Schema} [FromRow α ret]
    (sess : Session) (q : InsertQuery name s ret) : IO α := do
  match ← sess.insertReturningAs (α := α) q with
  | [a] => return a
  | [] => throw (.userError "INSERT ... RETURNING produced no rows")
  | _ => throw (.userError "INSERT ... RETURNING produced multiple rows")

/-- Execute a typed `UPDATE` without `RETURNING`, returning affected row count. -/
def execUpdate {name : String} {s : Schema} (sess : Session) (q : UpdateQuery name s []) :
    IO Int64 := do
  let compiled ← compileOrThrow q.compile
  runCachedExec sess compiled

/-- Execute a typed `UPDATE ... RETURNING` query. -/
def updateReturning {name : String} {s ret : Schema} (sess : Session)
    (q : UpdateQuery name s ret) : IO (List (Row ret)) := do
  let compiled ← compileOrThrow q.compile
  runCachedRows sess compiled ret

/-- Execute a typed `UPDATE ... RETURNING` query decoded via `FromRow`. -/
def updateReturningAs {α : Type} {name : String} {s ret : Schema} [FromRow α ret]
    (sess : Session) (q : UpdateQuery name s ret) : IO (List α) := do
  let rows ← sess.updateReturning q
  rows.mapM fun r =>
    match FromRow.fromRow r with
    | .ok a => return a
    | .error msg => throw (.userError s!"FromRow conversion failed: {msg}")

/-- Execute a typed `DELETE` without `RETURNING`, returning affected row count. -/
def execDelete {name : String} {s : Schema} (sess : Session) (q : DeleteQuery name s []) :
    IO Int64 := do
  let compiled ← compileOrThrow q.compile
  runCachedExec sess compiled

/-- Execute a typed `DELETE ... RETURNING` query. -/
def deleteReturning {name : String} {s ret : Schema} (sess : Session)
    (q : DeleteQuery name s ret) : IO (List (Row ret)) := do
  let compiled ← compileOrThrow q.compile
  runCachedRows sess compiled ret

/-- Execute a typed `DELETE ... RETURNING` query decoded via `FromRow`. -/
def deleteReturningAs {α : Type} {name : String} {s ret : Schema} [FromRow α ret]
    (sess : Session) (q : DeleteQuery name s ret) : IO (List α) := do
  let rows ← sess.deleteReturning q
  rows.mapM fun r =>
    match FromRow.fromRow r with
    | .ok a => return a
    | .error msg => throw (.userError s!"FromRow conversion failed: {msg}")

/-- Execute an explicit raw SQL escape hatch (outside the compiler proof boundary). -/
def execRaw (sess : Session) (raw : RawSql) : IO Int64 := do
  if raw.sql.toList.contains (Char.ofNat 0) then
    throw (.userError "Raw SQL contains NUL byte")
  let st ← sess.ref.get
  let stmt ← st.db.prepare raw.sql
  try
    bindRawParams stmt raw.params
    while ← stmt.step do
      pure ()
    st.db.changes
  finally
    try
      stmt.reset
      stmt.clearBindings
    catch _ => pure ()

/-- Execute a raw SQL query (outside the compiler proof boundary) and decode against an explicit `Schema`. -/
def queryRaw (sess : Session) (raw : RawSql) (out : Schema) : IO (List (Row out)) := do
  if raw.sql.toList.contains (Char.ofNat 0) then
    throw (.userError "Raw SQL contains NUL byte")
  let st ← sess.ref.get
  let stmt ← st.db.prepare raw.sql
  try
    bindRawParams stmt raw.params
    let mut rows : Array (Row out) := #[]
    while ← stmt.step do
      let vals ← readRowValues stmt out
      let row ← decodeChecked out vals
      rows := rows.push row
    return rows.toList
  finally
    try
      stmt.reset
      stmt.clearBindings
    catch _ => pure ()

private def pragmaRows (sess : Session) (sql : String) (read : SQLite.Stmt → IO α) :
    IO (List α) := do
  let st ← sess.ref.get
  let stmt ← st.db.prepare sql
  try
    let mut rows : Array α := #[]
    while ← stmt.step do
      rows := rows.push (← read stmt)
    return rows.toList
  finally
    try
      stmt.reset
    catch _ => pure ()

/-- Whether SQLite enforces foreign keys on this connection (`PRAGMA foreign_keys`). -/
def foreignKeysEnabled (sess : Session) : IO Bool := do
  return (← pragmaRows sess "PRAGMA foreign_keys" (·.columnInt64 0)) == [1]

/-- Enforce foreign keys on this connection with `PRAGMA foreign_keys = ON`. SQLite does not enforce
them by default and ignores the change inside a transaction, which is reported as an error. -/
def enableForeignKeys (sess : Session) : IO Unit := do
  let st ← sess.ref.get
  st.db.exec "PRAGMA foreign_keys = ON"
  if !(← sess.foreignKeysEnabled) then
    throw (.userError "Cannot enable foreign keys inside a transaction")

/-- Read the foreign keys of a table via `PRAGMA foreign_key_list` as `(column, foreign key)` pairs.
Throws if one cannot be represented as a `ForeignKey`. -/
private def foreignKeys (sess : Session) (tableName : String) : IO (List (String × ForeignKey)) := do
  let unsupported {β : Type} (what : String) : IO β :=
    throw (.userError s!"Table '{tableName}' has {what}, which Schema cannot represent")
  let rows ← pragmaRows sess ("PRAGMA foreign_key_list(" ++ quoteIdent tableName ++ ")") fun stmt => do
    let refColumn ← match ← stmt.columnType 4 with
      | .null => pure none
      | _ => some <$> stmt.columnText 4
    return (← stmt.columnInt64 1, ← stmt.columnText 2, ← stmt.columnText 3, refColumn,
      ← stmt.columnText 5, ← stmt.columnText 6)
  let mut found : Array (String × ForeignKey) := #[]
  for (seq, table, column, refColumn, onUpdate, onDelete) in rows do
    if seq != 0 then
      unsupported "a composite foreign key"
    let some refColumn := refColumn | unsupported "a foreign key without a referenced column"
    if onUpdate != "NO ACTION" then
      unsupported s!"a foreign key with ON UPDATE {onUpdate}"
    let action ← match onDelete with
      | "NO ACTION" => pure none
      | "CASCADE" => pure (some FkAction.cascade)
      | "SET NULL" => pure (some FkAction.setNull)
      | "RESTRICT" => pure (some FkAction.restrict)
      | other => unsupported s!"a foreign key with ON DELETE {other}"
    if found.any (·.1 == column) then
      unsupported s!"several foreign keys on column '{column}'"
    found := found.push (column, { table, column := refColumn, onDelete := action })
  return found.toList

/-- Names of columns that a non-partial `UNIQUE` constraint or index covers alone. -/
private def enforcedUniqueColumns (sess : Session) (tableName : String) : IO (List String) := do
  let indexes ← pragmaRows sess ("PRAGMA index_list(" ++ quoteIdent tableName ++ ")") fun stmt => do
    return (← stmt.columnText 1, (← stmt.columnInt64 2) != 0 && (← stmt.columnInt64 4) == 0)
  let covered ← (indexes.filter (·.2)).mapM fun (indexName, _) =>
    pragmaRows sess ("PRAGMA index_info(" ++ quoteIdent indexName ++ ")") (·.columnText 2)
  return covered.filterMap fun
    | [col] => some col
    | _ => none

private def tableFlags (sess : Session) (name : String) : IO (List (String × Bool)) :=
  pragmaRows sess ("PRAGMA table_list(" ++ quoteIdent name ++ ")") fun row => do
    return (← row.columnText 0, (← row.columnInt64 5) == 1)

-- Unqualified SQLite names resolve to temp before main. Fail closed for ambiguous attachments.
private def resolvedStrict (flags : List (String × Bool)) : Bool :=
  (flags.lookup "temp" <|> flags.lookup "main").getD (flags.all (·.2) && !flags.isEmpty)

/-- Verify at startup that a live STRICT SQLite table matches a declared `Table` schema via `PRAGMA table_info`,
`PRAGMA index_list`, and `PRAGMA foreign_key_list`. A declared `UNIQUE` column may be backed by a
constraint or by a separate unique index. Undeclared `UNIQUE` constraints are not reported. An
`INTEGER PRIMARY KEY` never stores `NULL`, so its `NOT NULL` is not compared. -/
def verifyTableSchema {name : String} {s : Schema} (sess : Session) (_t : Table name s) :
    IO (Except String Unit) := do
  let st ← sess.ref.get
  let sql := "PRAGMA table_info(" ++ quoteIdent name ++ ")"
  let stmt ← st.db.prepare sql
  try
    let mut actual : Array (String × String × Bool × Bool) := #[]
    while ← stmt.step do
      let colName ← stmt.columnText 1
      let colType ← stmt.columnText 2
      let notNull ← stmt.columnInt64 3
      let pk ← stmt.columnInt64 5
      actual := actual.push (colName, colType, notNull != 0, pk != 0)
    if actual.isEmpty then
      return .error s!"Table '{name}' does not exist"
    if actual.size != s.length then
      return .error s!"Table '{name}' has {actual.size} columns, expected {s.length}"
    for (act, exp) in actual.toList.zip s do
      let (aname, atype, annotNull, apk) := act
      if aname != exp.name then
        return .error s!"Table '{name}' column name mismatch: expected '{exp.name}', found '{aname}'"
      let expType := exp.sqlType.prim.sqliteTypeName
      if atype.toUpper != expType then
        return .error s!"Table '{name}.{aname}' type mismatch: expected {expType}, found {atype}"
      let expNotNull := !exp.sqlType.nullable
      let rowIdKey := apk && exp.constraint == .primaryKey && expType == "INTEGER"
      if annotNull != expNotNull && !rowIdKey then
        return .error s!"Table '{name}.{aname}' NOT NULL mismatch: expected {expNotNull}, found {annotNull}"
      let expPk := exp.constraint == .primaryKey
      if apk != expPk then
        return .error s!"Table '{name}.{aname}' PRIMARY KEY mismatch: expected {expPk}, found {apk}"
    let strict := resolvedStrict (← sess.tableFlags name)
    let uniques ← sess.enforcedUniqueColumns name
    unless s.storageMatches strict uniques do
      if !strict then return .error s!"Table '{name}' is not STRICT"
      let missing := s.filter (fun c => c.constraint == .unique && !uniques.contains c.name)
      return .error s!"Table '{name}' lacks UNIQUE constraints or indexes for {missing.map (·.name)}"
    let fks ← try sess.foreignKeys name catch err => return .error (toString err)
    for exp in s do
      let live := fks.lookup exp.name
      if live != exp.references then
        return .error s!"Table '{name}.{exp.name}' REFERENCES mismatch: expected {repr exp.references}, found {repr live}"
    return .ok ()
  finally
    try
      stmt.reset
    catch _ => pure ()

/-- Names of columns covered by a single-column `UNIQUE` table constraint. -/
private def uniqueColumns (sess : Session) (tableName : String) : IO (List String) := do
  let indexes ← pragmaRows sess ("PRAGMA index_list(" ++ quoteIdent tableName ++ ")") fun stmt => do
    return (← stmt.columnText 1, ← stmt.columnText 3)
  let mut found : Array String := #[]
  for (indexName, origin) in indexes do
    if origin == "u" then
      let cols ← pragmaRows sess ("PRAGMA index_info(" ++ quoteIdent indexName ++ ")") (·.columnText 2)
      match cols with
      | [col] => found := found.push col
      | _ =>
        throw (.userError s!"Table '{tableName}' has a multi-column UNIQUE constraint, which Schema cannot represent")
  return found.toList

/-- Read the live columns of a table via `PRAGMA table_info`, `PRAGMA index_list`, and
`PRAGMA foreign_key_list`. Returns `none` if the table does not exist, and throws if a column type or constraint cannot be
represented as a `Schema`, or if the table has generated columns. SQLite stores `Bool` as `INTEGER`, so such columns are read back as `Int64`
columns (see `Schema.sqliteLiveNorm`). -/
def inspectTableSchema (sess : Session) (tableName : String) : IO (Option Schema) := do
  if !validIdent tableName then
    throw (.userError "Invalid table name: empty or contains a NUL byte")
  let cols ← pragmaRows sess ("PRAGMA table_info(" ++ quoteIdent tableName ++ ")") fun stmt => do
    let colName ← stmt.columnText 1
    let colType ← stmt.columnText 2
    let notNull ← stmt.columnInt64 3
    let pk ← stmt.columnInt64 5
    return (colName, colType, notNull != 0, pk != 0)
  if cols.isEmpty then
    return none
  -- `table_info` omits generated columns, which a rebuild would drop without reporting them
  let hidden ← pragmaRows sess ("PRAGMA table_xinfo(" ++ quoteIdent tableName ++ ")") (·.columnInt64 6)
  if hidden.any (· != 0) then
    throw (.userError s!"Table '{tableName}' has generated or hidden columns, which Schema cannot represent")
  if (cols.filter (·.2.2.2)).length > 1 then
    throw (.userError s!"Table '{tableName}' has a composite PRIMARY KEY, which Schema cannot represent")
  let uniques ← uniqueColumns sess tableName
  let fks ← sess.foreignKeys tableName
  let schema ← cols.mapM fun (colName, colType, notNull, pk) => do
    let prim ← match colType.toUpper with
      | "INTEGER" => pure SqlPrim.int
      | "TEXT" => pure SqlPrim.text
      | other =>
        throw (.userError s!"Table '{tableName}.{colName}' has unsupported column type {other}")
    let constraint : ColumnConstraint :=
      if pk then .primaryKey else if uniques.contains colName then .unique else .none
    return ({ name := colName, sqlType := ⟨prim, !notNull⟩, constraint,
              references := fks.lookup colName } : ColumnDef)
  return some schema

/-- Plan the migration from the live table to the declared `Table` schema. Both sides are
normalized with `Schema.sqliteLiveNorm`, so an up-to-date table yields an empty plan. The returned
operations carry the column definitions as declared in `s`. -/
def planTableMigration {name : String} {s : Schema} (sess : Session) (_t : Table name s) :
    IO (List MigrationOp) := do
  let live ← sess.inspectTableSchema name
  let plan := Leanquill.planTableMigration name (live.map Schema.sqliteLiveNorm) (some s.sqliteLiveNorm)
  return plan.map fun
    | .createTable n _ => .createTable n s
    | .recreateTable n _ => .recreateTable n s
    | .rebuildTable n tmp _ copyCols lostCols => .rebuildTable n tmp s copyCols lostCols
    | .addColumn n col => .addColumn n ((s.find? (·.name == col.name)).getD col)
    | op => op

/-- Tables with a foreign key to `tableName`, compared case-insensitively as SQLite does. -/
private def referencingTables (sess : Session) (tableName : String) : IO (List String) := do
  let tables ← pragmaRows sess "SELECT name FROM sqlite_schema WHERE type = 'table'" (·.columnText 0)
  tables.filterM fun table => do
    let targets ← pragmaRows sess ("PRAGMA foreign_key_list(" ++ quoteIdent table ++ ")") (·.columnText 2)
    return targets.any (·.toLower == tableName.toLower)

-- Compare the full foreign_key_check records. A count can hide one broken row
-- replacing another. WITHOUT ROWID tables have no row identity to compare.
private def foreignKeyViolations (sess : Session) (tables : List String) :
    IO (List (String × Option Int64 × String × Int64)) := do
  let rows ← tables.mapM fun table =>
    pragmaRows sess ("PRAGMA foreign_key_check(" ++ quoteIdent table ++ ")") fun stmt => do
      let rowId ← match ← stmt.columnType 1 with
        | .null => pure none
        | _ => some <$> stmt.columnInt64 1
      return (← stmt.columnText 0, rowId, ← stmt.columnText 2, ← stmt.columnInt64 3)
  return rows.flatten

/-- Separately created indexes and triggers of a table as `(name, sql)`, with triggers last. SQLite
drops them together with the table. -/
private def dependentObjects (sess : Session) (tableName : String) : IO (List (String × String)) := do
  let targets ← pragmaRows sess "SELECT tbl_name FROM sqlite_temp_schema WHERE type = 'trigger'"
    (·.columnText 0)
  if targets.any (·.toLower == tableName.toLower) then
    throw (.userError s!"Cannot replace table '{tableName}' with TEMP triggers")
  let rows ← pragmaRows sess
    "SELECT tbl_name, name, sql FROM sqlite_schema WHERE type IN ('index', 'trigger') AND sql IS NOT NULL ORDER BY type"
    fun stmt => return (← stmt.columnText 0, ← stmt.columnText 1, ← stmt.columnText 2)
  return (rows.filter (·.1.toLower == tableName.toLower)).map (·.2)

/-- Columns of an index. Expressions are reported as `none`. -/
private def indexColumns (sess : Session) (indexName : String) : IO (List (Option String)) :=
  pragmaRows sess ("PRAGMA index_info(" ++ quoteIdent indexName ++ ")") fun stmt => do
    match ← stmt.columnType 2 with
    | .null => return none
    | _ => some <$> stmt.columnText 2

/-- Run `action` with foreign key enforcement turned off, and turn it back on afterwards. `action`
receives whether enforcement was turned off by this call: SQLite ignores the change inside a
transaction. Dropping a table with enforcement on deletes its rows first, which applies
`ON DELETE` actions to the tables that reference it. -/
private def suspendForeignKeys (sess : Session) (action : Bool → IO α) : IO α := do
  let exec (sql : String) : IO Unit := do
    let st ← sess.ref.get
    st.db.exec sql
  if !(← sess.foreignKeysEnabled) then
    return ← action false
  exec "PRAGMA foreign_keys = OFF"
  if ← sess.foreignKeysEnabled then
    return ← action false
  try
    action true
  finally
    exec "PRAGMA foreign_keys = ON"

/-- Execute the planned operations inside a savepoint. `suspended` tells whether foreign key
enforcement was turned off for this migration, so that violations must be checked here. -/
private def migrateTableIn {name : String} {s : Schema} (sess : Session) (t : Table name s)
    (allowDestructive suspended : Bool) : IO (List MigrationOp) := do
  let exec (sql : String) : IO Unit := do
    let st ← sess.ref.get
    st.db.exec sql
  exec "SAVEPOINT leanquill_migrate"
  try
    let ops ← sess.planTableMigration t
    if isDestructiveMigration ops && !allowDestructive then
      let hazards := ops.flatMap classifyMigrationOp
      throw (.userError s!"Refusing destructive migration of table '{name}' without allowDestructive := true: {repr hazards}")
    let dropsTable := ops.any fun
      | .recreateTable _ _ | .rebuildTable _ _ _ _ _ => true
      | _ => false
    if dropsTable then
      -- Replacement DDL creates a persistent table, even when the source is temporary.
      if ((← sess.tableFlags name).lookup "temp").isSome then
        throw (.userError s!"Cannot replace TEMP table '{name}'")
    let children ← if dropsTable then sess.referencingTables name else pure []
    if !children.isEmpty && (← sess.foreignKeysEnabled) then
      throw (.userError s!"Cannot rebuild table '{name}' inside a transaction while foreign keys are enforced: dropping it would apply ON DELETE actions to {children}")
    -- A table that is referenced through a non-unique column cannot be checked, so any violation
    -- remaining after the migration is reported in that case.
    let related := name :: children.filter (·.toLower != name.toLower)
    let before ← if suspended && dropsTable then
        try sess.foreignKeyViolations related catch _ => pure []
      else pure []
    let objects ← if dropsTable then sess.dependentObjects name else pure []
    let indexes ← objects.mapM fun (object, _) => sess.indexColumns object
    for op in ops do
      match compileMigrationOp op with
      | .ok stmts => stmts.forM fun stmt => exec stmt.sql
      | .error err => throw (.userError s!"Migration compilation failed: {repr err}")
    for ((object, sql), columns) in objects.zip indexes do
      exec sql
      if (← sess.indexColumns object) != columns then
        throw (.userError s!"Index '{object}' uses a column that is missing from the declared schema of '{name}'. Drop the index first")
    if suspended && dropsTable then
      let after ← sess.foreignKeyViolations related
      let known := Std.HashSet.ofList before
      if after.any (fun v => v.2.1.isNone || !known.contains v) then
        throw (.userError s!"Migrating table '{name}' would leave a new or unidentifiable foreign key violation")
    if !ops.isEmpty then
      let remaining ← sess.planTableMigration t
      if !remaining.isEmpty then
        throw (.userError s!"Table '{name}' does not match its declared schema after migration: {repr remaining}")
    -- Column planning alone cannot distinguish ordinary tables from STRICT tables.
    unless resolvedStrict (← sess.tableFlags name) do
      throw (.userError s!"Table '{name}' is not STRICT")
    exec "RELEASE leanquill_migrate"
    return ops
  catch err =>
    try
      exec "ROLLBACK TO leanquill_migrate"
      exec "RELEASE leanquill_migrate"
    catch _ => pure ()
    throw err

/-- Migrate the live table to the declared `Table` schema and return the executed operations.

A plan that discards data (`isDestructiveMigration`) is rejected before any statement runs unless
`allowDestructive := true`. All statements run inside a savepoint, so a failure restores the
previous schema and rows. This also works inside `Database.transaction`. The resulting table must
be STRICT, even when the column plan is empty.

A plan that replaces the table (`rebuildTable` or `recreateTable`) also recreates its separately
created indexes and triggers. Replacement of TEMP tables or tables with TEMP triggers is refused.
While it runs, foreign key enforcement is suspended, and the
migration fails if it would leave new violations. SQLite cannot suspend enforcement inside a
transaction, so replacing a table that other tables reference is refused there. -/
def migrateTable {name : String} {s : Schema} (sess : Session) (t : Table name s)
    (allowDestructive : Bool := false) : IO (List MigrationOp) :=
  sess.suspendForeignKeys (sess.migrateTableIn t allowDestructive)

/-- `migrateTable` in its own immediate transaction. -/
private def migrateTableImmediate {name : String} {s : Schema} (sess : Session) (t : Table name s)
    (allowDestructive : Bool := false) : IO (List MigrationOp) :=
  sess.suspendForeignKeys fun suspended =>
    sess.transaction (fun tx => tx.migrateTableIn t allowDestructive suspended) .immediate

end Session

namespace Database

def createTable {name : String} {s : Schema} (db : Database) (q : CreateTableQuery name s) : IO Unit :=
  db.withSession (·.createTable q)

def createIndex {name : String} {s : Schema} (db : Database) (q : CreateIndexQuery name s) : IO Unit :=
  db.withSession (·.createIndex q)

def dropIndex (db : Database) (q : DropIndexQuery) : IO Unit :=
  db.withSession (·.dropIndex q)

/-- Enforce foreign keys on this connection (see `Session.enableForeignKeys`). -/
def enableForeignKeys (db : Database) : IO Unit :=
  db.withSession (·.enableForeignKeys)

def foreignKeysEnabled (db : Database) : IO Bool :=
  db.withSession (·.foreignKeysEnabled)

def query {sc : Scope} {out : Schema} (db : Database) (q : SelectQuery sc out) : IO (List (Row out)) :=
  db.withSession (·.query q)

def queryAs {α : Type} {sc : Scope} {out : Schema} [FromRow α out]
    (db : Database) (q : SelectQuery sc out) : IO (List α) :=
  db.withSession (·.queryAs (α := α) q)

def queryOne {sc : Scope} {out : Schema} (db : Database) (q : SelectQuery sc out) : IO (Option (Row out)) :=
  db.withSession (·.queryOne q)

def queryOneAs {α : Type} {sc : Scope} {out : Schema} [FromRow α out]
    (db : Database) (q : SelectQuery sc out) : IO (Option α) :=
  db.withSession (·.queryOneAs (α := α) q)

def execInsert {name : String} {s : Schema} (db : Database) (q : InsertQuery name s []) : IO Int64 :=
  db.withSession (·.execInsert q)

def insertReturning {name : String} {s ret : Schema} (db : Database) (q : InsertQuery name s ret) :
    IO (List (Row ret)) :=
  db.withSession (·.insertReturning q)

def insertReturningAs {α : Type} {name : String} {s ret : Schema} [FromRow α ret]
    (db : Database) (q : InsertQuery name s ret) : IO (List α) :=
  db.withSession (·.insertReturningAs (α := α) q)

def insertReturningOneAs {α : Type} {name : String} {s ret : Schema} [FromRow α ret]
    (db : Database) (q : InsertQuery name s ret) : IO α :=
  db.withSession (·.insertReturningOneAs (α := α) q)

def execUpdate {name : String} {s : Schema} (db : Database) (q : UpdateQuery name s []) : IO Int64 :=
  db.withSession (·.execUpdate q)

def updateReturning {name : String} {s ret : Schema} (db : Database) (q : UpdateQuery name s ret) :
    IO (List (Row ret)) :=
  db.withSession (·.updateReturning q)

def updateReturningAs {α : Type} {name : String} {s ret : Schema} [FromRow α ret]
    (db : Database) (q : UpdateQuery name s ret) : IO (List α) :=
  db.withSession (·.updateReturningAs (α := α) q)

def execDelete {name : String} {s : Schema} (db : Database) (q : DeleteQuery name s []) : IO Int64 :=
  db.withSession (·.execDelete q)

def deleteReturning {name : String} {s ret : Schema} (db : Database) (q : DeleteQuery name s ret) :
    IO (List (Row ret)) :=
  db.withSession (·.deleteReturning q)

def deleteReturningAs {α : Type} {name : String} {s ret : Schema} [FromRow α ret]
    (db : Database) (q : DeleteQuery name s ret) : IO (List α) :=
  db.withSession (·.deleteReturningAs (α := α) q)

def execRaw (db : Database) (raw : RawSql) : IO Int64 :=
  db.withSession (·.execRaw raw)

def queryRaw (db : Database) (raw : RawSql) (out : Schema) : IO (List (Row out)) :=
  db.withSession (·.queryRaw raw out)

/-- Hold the connection lock across schema verification and the dependent statements. -/
def withVerifiedTable {name : String} {s : Schema} (db : Database) (t : Table name s)
    (action : Session → IO α) : IO α :=
  db.withSession fun sess => do
    match ← sess.verifyTableSchema t with
    | .ok () => action sess
    | .error msg => throw (.userError msg)

def verifyTableSchema {name : String} {s : Schema} (db : Database) (t : Table name s) :
    IO (Except String Unit) :=
  db.withSession (·.verifyTableSchema t)

def inspectTableSchema (db : Database) (tableName : String) : IO (Option Schema) :=
  db.withSession (·.inspectTableSchema tableName)

def planTableMigration {name : String} {s : Schema} (db : Database) (t : Table name s) :
    IO (List MigrationOp) :=
  db.withSession (·.planTableMigration t)

/-- Migrate a table in its own immediate transaction (see `Session.migrateTable`). -/
def migrateTable {name : String} {s : Schema} (db : Database) (t : Table name s)
    (allowDestructive : Bool := false) : IO (List MigrationOp) :=
  db.withSession (·.migrateTableImmediate t allowDestructive)

end Database

end LeanquillSqlite
