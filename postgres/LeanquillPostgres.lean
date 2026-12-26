import Leanquill
import Std.Sync.Mutex

open Leanquill

namespace LeanquillPostgres

/-- Text protocol parameter with a PostgreSQL type OID, including for typed NULLs. -/
abbrev Binding := Nat × Option String

def bind (p : TypedParam) : Except String Binding := do
  unless p.wellTyped do throw "parameter type mismatch"
  if p.value.hasNul then throw "TEXT parameter contains NUL"
  let oid := match p.sqlType.prim with
    | .int => 20
    | .text => 25
    | .bool => 16
  let value := match p.value with
    | .int n => some (toString n)
    | .text s => some s
    | .bool b => some (toString b)
    | .null => none
  return (oid, value)

/-- SQLSTATE is stable across PostgreSQL message locales. -/
def errorKind : String → String
  | "23505" => "unique violation"
  | "23503" => "foreign key violation"
  | "23502" => "not-null violation"
  | "22003" => "numeric overflow"
  | "40001" => "serialization failure"
  | "40P01" => "deadlock"
  | _ => "database error"

def decodeCell (prim : SqlPrim) : Option String → Except String SqlValue
  | none => .ok .null
  | some s => do
    match prim with
    | .text => return .text s
    | .bool =>
      match s with
      | "t" => return .bool true
      | "f" => return .bool false
      | _ => throw "invalid PostgreSQL boolean"
    | .int =>
      let some n := s.toInt? | throw "invalid PostgreSQL integer"
      let some v := checkedInt64 n | throw "PostgreSQL integer outside Int64 range"
      return .int v

abbrev Cells := Array (Option String)

def decode (out : Schema) (cells : Cells) : Except String (Row out) := do
  unless cells.size == out.length do throw "PostgreSQL row width mismatch"
  let mut values := #[]
  for col in out, cell in cells do
    values := values.push (← decodeCell col.sqlType.prim cell)
  (decodeRow out values.toList).mapError (fun err => s!"Row decode failed: {repr err}")

private opaque HandleType : NonemptyType
private abbrev Handle := HandleType.type

@[extern "lq_pg_open"] private opaque connect (url : @& String) : IO Handle
@[extern "lq_pg_run"] private opaque runParams (conn : @& Handle) (sql : @& String)
    (params : @& Array Binding) : IO (Except (String × String) (String × Array Cells))

structure Session where
  private mk ::
  private state : Std.Mutex (Option Handle)

/-- Serialize calls to libpq. Dropping the last handle releases the PGconn via PQfinish. -/
def withConnection (url : String) (action : Session → IO α) : IO α := do
  if (SqlValue.text url).hasNul then throw (.userError "Connection string contains NUL")
  let state ← Std.Mutex.new (some (← connect url))
  try
    action ⟨state⟩
  finally
    state.atomically (set (none : Option Handle))

private def checked (result : Except String α) : IO α :=
  match result with
  | .ok a => pure a
  | .error msg => throw (.userError msg)

/-- Execute a single statement through PQexecParams. SQL must be trusted, values are bound separately. -/
def Session.execute (sess : Session) (stmt : CompiledSql) : IO (String × Array Cells) := do
  if (SqlValue.text stmt.sql).hasNul then throw (.userError "SQL contains NUL")
  let params ← checked (stmt.params.toArray.mapM bind)
  sess.state.atomically do
    let some conn ← getThe (Option Handle) | throw (.userError "PostgreSQL session closed")
    match ← runParams conn stmt.sql params with
    | .ok result => return result
    | .error (code, msg) => throw (.userError s!"PostgreSQL {errorKind code} [{code}]: {msg}")

/-- Compile and execute DDL or DML, returning the command tag and any RETURNING rows. -/
def Session.run (sess : Session) (stmt : RawStmt) : IO (String × Array Cells) := do
  if let .select q := stmt then
    unless q.limitOffset.all LimitOffset.inBounds do
      throw (.userError "LIMIT or OFFSET exceeds Int64 range")
  let compiled ← checked ((compileRawFor .postgres stmt).mapError (fun e => reprStr e))
  sess.execute compiled

def Session.query {sc : Scope} {out : Schema} (sess : Session) (q : SelectQuery sc out) :
    IO (List (Row out)) := do
  let (_, rows) ← sess.run q.toRaw
  rows.toList.mapM fun cells => checked (decode out cells)

def Session.queryAs {α : Type} {sc : Scope} {out : Schema} [FromRow α out]
    (sess : Session) (q : SelectQuery sc out) : IO (List α) := do
  (← sess.query q).mapM fun row => checked (FromRow.fromRow row)

/-- Use a dedicated connection for a transaction. A caught statement error can cause PostgreSQL
to respond to COMMIT with ROLLBACK, which must also fail the action. -/
def withTransaction (url : String) (action : Session → IO α) : IO α :=
  withConnection url fun sess => do
    let control (sql : String) := sess.execute ⟨sql, []⟩
    let _ ← control "BEGIN"
    let result ← try
      action sess
    catch e =>
      try
        let _ ← control "ROLLBACK"
      catch _ => pure ()
      throw e
    let (tag, _) ← control "COMMIT"
    unless tag == "COMMIT" do throw (.userError s!"Transaction ended with {tag}")
    return result

end LeanquillPostgres
