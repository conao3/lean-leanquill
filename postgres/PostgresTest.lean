import LeanquillPostgres

open Leanquill LeanquillPostgres

private abbrev fields : Schema := [.int "id" .primaryKey, .text "label", .nullBool "active"]
private def entries : Table "lq_entries" fields := {}

private structure Entry where
  id : Int64
  label : String
  active : Option Bool
  deriving DecidableEq, Repr

quill_row Entry for (Schema.stripConstraints fields) := id label active

private def insertEntry (e : Entry) :=
  insertInto entries |>.col "id" e.id |>.col "label" e.label |>.col "active" e.active |>.build

private def sample : Entry := ⟨Int64.minValue, "a' $2 日本語", none⟩

private def expect (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (.userError msg)

private def offline : IO Unit := do
  let .ok stmt := (insertEntry sample).compileFor .postgres | throw (.userError "compile")
  expect (stmt.sql == "INSERT INTO \"lq_entries\" (\"id\", \"label\", \"active\") VALUES ($1, $2, $3)") stmt.sql
  expect ((stmt.params.mapM LeanquillPostgres.bind).toOption ==
    some [(20, some "-9223372036854775808"), (25, some sample.label), (16, none)]) "binding order"
  expect ((LeanquillPostgres.bind ⟨.bool, .bool true⟩).toOption == some (16, some "true")) "boolean"
  expect (!(LeanquillPostgres.bind ⟨.text, .null⟩).isOk) "non-null binding"
  expect (!(LeanquillPostgres.bind ⟨.text, .text "a\x00b"⟩).isOk) "NUL binding"
  expect (errorKind "23505" == "unique violation" && errorKind "40001" == "serialization failure" &&
    errorKind "XXXXX" == "database error") "SQLSTATE mapping"
  for n in [Int64.minValue, Int64.maxValue] do
    expect ((decodeCell .int (some (toString n))).toOption == some (.int n)) "Int64 boundary"
  for s in ["9223372036854775808", "-9223372036854775809", "1.2"] do
    expect (!(decodeCell .int (some s)).isOk) "invalid bigint"
  expect (!(decodeCell .bool (some "1")).isOk) "invalid boolean"
  expect (!(decode [.int "id"] #[none]).isOk) "unexpected NULL"
  expect (!(decode fields #[]).isOk) "row width"

private def live (url : String) : IO Unit := do
  withTransaction url fun sess => do
    let _ ← sess.execute ⟨"CREATE TEMP TABLE lq_entries (id BIGINT PRIMARY KEY, label TEXT NOT NULL, active BOOLEAN)", []⟩
    let overflow ← try
      let _ ← sess.query (fromTable entries |>.limit 9223372036854775808 |>.selectAll)
      pure false
    catch e => pure (e.toString.contains "LIMIT or OFFSET exceeds Int64 range")
    expect overflow "LIMIT must fail before PostgreSQL aborts the transaction"
    let second : Entry := ⟨Int64.maxValue, "", some false⟩
    let third : Entry := ⟨0, "true", some true⟩
    for e in [sample, second, third] do
      let (tag, _) ← sess.run (insertEntry e).toRaw
      expect (tag == "INSERT 0 1") tag
    let rows : List Entry ← sess.queryAs (fromTable entries |>.orderBy (fun r => r.col "lq_entries" "id") |>.selectAll)
    expect (rows == [sample, third, second]) s!"FromRow mismatch: {repr rows}"
  let rolledBack ← try
    withTransaction url fun sess => do
      let _ ← sess.execute ⟨"CREATE TEMP TABLE lq_entries (id BIGINT PRIMARY KEY, label TEXT, active BOOLEAN)", []⟩
      let _ ← sess.run (insertEntry sample).toRaw
      let _ ← sess.run (insertEntry sample).toRaw
      pure false
  catch e => pure (e.toString.contains "unique violation [23505]")
  expect rolledBack "duplicate key exception"
  let aborted ← try
    withTransaction url fun sess => do
      try
        let _ ← sess.execute ⟨"SELECT 1 / 0", []⟩
      catch _ => pure ()
      pure false
  catch e => pure (e.toString.contains "Transaction ended with ROLLBACK")
  expect aborted "COMMIT in an aborted transaction must fail"
  let closed ← withConnection url fun sess => pure sess
  let rejected ← try
    let _ ← closed.execute ⟨"SELECT 1", []⟩
    pure false
  catch e => pure (e.toString.contains "session closed")
  expect rejected "session cannot outlive the connection"

def main : IO Unit := do
  offline
  if let some url ← IO.getEnv "DATABASE_URL" then
    live url
    IO.println "PostgreSQL integration tests passed"
  IO.println "PostgreSQL offline tests passed"
