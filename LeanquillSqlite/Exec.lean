import LeanquillSqlite.Conn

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

private def bindRawParams (stmt : SQLite.Stmt) (params : List SqlValue) : IO Unit := do
  let mut idx : Int32 := 1
  for v in params do
    bindSqlValue stmt idx v
    idx := idx + 1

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
  | .text => return .text (← stmt.columnText idx)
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

/-- Execute a typed `SELECT` query and decode every row into `Row out`. -/
def query {sc : Scope} {out : Schema} (sess : Session) (q : SelectQuery sc out) :
    IO (List (Row out)) := do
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

/-- Verify at startup that a live SQLite table matches a declared `Table` schema via `PRAGMA table_info`. -/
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
      if annotNull != expNotNull then
        return .error s!"Table '{name}.{aname}' NOT NULL mismatch: expected {expNotNull}, found {annotNull}"
      let expPk := exp.constraint == .primaryKey
      if apk != expPk then
        return .error s!"Table '{name}.{aname}' PRIMARY KEY mismatch: expected {expPk}, found {apk}"
    return .ok ()
  finally
    try
      stmt.reset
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

/-- Read the live columns of a table via `PRAGMA table_info` and `PRAGMA index_list`.
Returns `none` if the table does not exist, and throws if a column type or constraint cannot be
represented as a `Schema`. SQLite stores `Bool` as `INTEGER`, so such columns are read back as `Int64`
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
  if (cols.filter (·.2.2.2)).length > 1 then
    throw (.userError s!"Table '{tableName}' has a composite PRIMARY KEY, which Schema cannot represent")
  let uniques ← uniqueColumns sess tableName
  let schema ← cols.mapM fun (colName, colType, notNull, pk) => do
    let prim ← match colType.toUpper with
      | "INTEGER" => pure SqlPrim.int
      | "TEXT" => pure SqlPrim.text
      | other =>
        throw (.userError s!"Table '{tableName}.{colName}' has unsupported column type {other}")
    let constraint : ColumnConstraint :=
      if pk then .primaryKey else if uniques.contains colName then .unique else .none
    return ({ name := colName, sqlType := ⟨prim, !notNull⟩, constraint } : ColumnDef)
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
    | .addColumn n col => .addColumn n ((s.find? (·.name == col.name)).getD col)
    | op => op

/-- Migrate the live table to the declared `Table` schema and return the executed operations.

A plan that discards data (`isDestructiveMigration`) is rejected before any statement runs unless
`allowDestructive := true`. All statements run inside a savepoint, so a failure restores the
previous schema and rows. This also works inside `Database.transaction`. -/
def migrateTable {name : String} {s : Schema} (sess : Session) (t : Table name s)
    (allowDestructive : Bool := false) : IO (List MigrationOp) := do
  let exec (sql : String) : IO Unit := do
    let st ← sess.ref.get
    st.db.exec sql
  exec "SAVEPOINT leanquill_migrate"
  try
    let ops ← sess.planTableMigration t
    if isDestructiveMigration ops && !allowDestructive then
      let hazards := ops.flatMap classifyMigrationOp
      throw (.userError s!"Refusing destructive migration of table '{name}' without allowDestructive := true: {repr hazards}")
    for op in ops do
      match compileMigrationOp op with
      | .ok stmts => stmts.forM fun stmt => exec stmt.sql
      | .error err => throw (.userError s!"Migration compilation failed: {repr err}")
    if !ops.isEmpty then
      let remaining ← sess.planTableMigration t
      if !remaining.isEmpty then
        throw (.userError s!"Table '{name}' does not match its declared schema after migration: {repr remaining}")
    exec "RELEASE leanquill_migrate"
    return ops
  catch err =>
    try
      exec "ROLLBACK TO leanquill_migrate"
      exec "RELEASE leanquill_migrate"
    catch _ => pure ()
    throw err

end Session

namespace Database

def createTable {name : String} {s : Schema} (db : Database) (q : CreateTableQuery name s) : IO Unit :=
  db.withSession (·.createTable q)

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
  db.transaction (·.migrateTable t allowDestructive) .immediate

end Database

end LeanquillSqlite
