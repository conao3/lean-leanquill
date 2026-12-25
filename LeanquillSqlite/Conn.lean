import Leanquill
import SQLite.LowLevel
import Std.Data.HashMap
import Std.Sync.Mutex

namespace LeanquillSqlite

open Leanquill

/-- Cache statistics for a SQLite connection. -/
structure CacheStats where
  entries : Nat
  hits : Nat
  deriving DecidableEq, Repr

/-- Maximum number of prepared statements kept per connection. `IN` lists of different lengths and
different `LIMIT` or `OFFSET` values compile to different SQL, so a cache without a bound would grow
for as long as the connection is open. -/
def maxCachedStatements : Nat := 256

/-- Internal connection state holding the SQLite handle and prepared-statement cache. -/
structure ConnState where
  db : SQLite
  cache : Std.HashMap String SQLite.Stmt := {}
  hits : Nat := 0
  /-- Time of the last use of each cached statement, counted in `clock` ticks. -/
  lastUsed : Std.HashMap String Nat := {}
  clock : Nat := 0

/-- Unlocked connection handle used inside `Database.withSession` and `Database.transaction`. -/
structure Session where
  ref : IO.Ref ConnState

/-- Thread-safe SQLite database handle suitable for sharing across concurrent HTTP handlers. -/
structure Database where
  state : Std.Mutex ConnState

/-- Open an in-memory SQLite database. -/
def Database.openMemory : IO Database := do
  let db ← SQLite.open ":memory:"
  let state ← Std.Mutex.new ({ db } : ConnState)
  return { state }

/-- Open a file-backed SQLite database with an optional busy timeout in milliseconds. -/
def Database.openFile (path : System.FilePath) (busyTimeoutMs : Int32 := 5000) : IO Database := do
  let db ← SQLite.open path busyTimeoutMs
  let state ← Std.Mutex.new ({ db } : ConnState)
  return { state }

/-- Run an operation with exclusive access to the underlying SQLite connection and statement cache.
The lock is not reentrant: inside `action`, use only the given `Session`, not the same `Database`. -/
def Database.withSession (db : Database) (action : Session → IO α) : IO α :=
  db.state.atomically do
    let initial ← getThe ConnState
    let ref ← IO.mkRef initial
    try
      action { ref }
    finally
      let updated ← ref.get
      set updated

/-- Run a transaction on a session that is not already inside one. Commits on success and rolls back
on exception. -/
def Session.transaction (sess : Session) (action : Session → IO α)
    (mode : SQLite.TransactionMode := .deferred) : IO α := do
  let st ← sess.ref.get
  st.db.beginTransaction mode
  try
    let res ← action sess
    let st' ← sess.ref.get
    st'.db.commit
    return res
  catch err =>
    try
      let st' ← sess.ref.get
      st'.db.rollback
    catch _ => pure ()
    throw err

/-- Run a database transaction atomically. Commits on success and rolls back on exception. -/
def Database.transaction (db : Database) (action : Session → IO α)
    (mode : SQLite.TransactionMode := .deferred) : IO α :=
  db.withSession (·.transaction action mode)

/-- Return prepared-statement cache statistics. -/
def Session.cacheStats (sess : Session) : IO CacheStats := do
  let st ← sess.ref.get
  return { entries := st.cache.size, hits := st.hits }

def Database.cacheStats (db : Database) : IO CacheStats :=
  db.withSession Session.cacheStats

/-- Drop the least recently used statement if the cache is full. -/
private def ConnState.makeRoom (st : ConnState) : ConnState :=
  if st.cache.size < maxCachedStatements then st
  else
    let oldest := st.lastUsed.fold (init := (none : Option (String × Nat))) fun acc sql time =>
      match acc with
      | some (_, best) => if time < best then some (sql, time) else acc
      | none => some (sql, time)
    match oldest with
    | some (sql, _) => { st with cache := st.cache.erase sql, lastUsed := st.lastUsed.erase sql }
    | none => st

/-- Obtain or prepare a cached SQLite statement for `sql`, keeping at most `maxCachedStatements`.
Caching by `sql` is justified by `Leanquill.compileRaw_erase_sql`. -/
def Session.getOrPrepare (sess : Session) (sql : String) : IO SQLite.Stmt := do
  let st ← sess.ref.get
  match st.cache[sql]? with
  | some stmt =>
    stmt.reset
    stmt.clearBindings
    sess.ref.set { st with
      hits := st.hits + 1
      lastUsed := st.lastUsed.insert sql st.clock
      clock := st.clock + 1 }
    return stmt
  | none =>
    let stmt ← st.db.prepare sql
    let st := st.makeRoom
    sess.ref.set { st with
      cache := st.cache.insert sql stmt
      lastUsed := st.lastUsed.insert sql st.clock
      clock := st.clock + 1 }
    return stmt

/-- Return the number of rows modified by the most recent DML statement on this session. -/
def Session.changes (sess : Session) : IO Int64 := do
  let st ← sess.ref.get
  st.db.changes

/-- Return the rowid of the most recent `INSERT` on this session. -/
def Session.lastInsertRowId (sess : Session) : IO Int64 := do
  let st ← sess.ref.get
  st.db.lastInsertRowId

end LeanquillSqlite
