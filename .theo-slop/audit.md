# Stage 1 audit at 6253abac47c1a21c889e449570a9be9a8633dee0

Ten native runs passed all 15 groups each. The median was 138 ms. See
baseline.json for individual times and coverage. The API snapshot covers
all 20 core, SQLite and optional PostgreSQL modules. The existing snapshot
was retained after checking the module inventory and identical source tree. Live PostgreSQL and Nix
checks were outside this native test measurement.

## Findings for independent verification

The following SQLite observations came from a separate native Lean probe
linked with the test executable's Lake objects and bundled SQLite. Exact
fixtures, source locations and verification steps are in audit.json.

- **F5, high.** Reordering a TEMP table copied its contents into main.
  Check the lifetime of that copy on a file-backed connection.
- **F1, high.** Moving a foreign key from a to b shifted the offending row
  from 1 to 2. The migration accepted the new orphan because the count
  stayed at one. The transaction commits.
- **F2, medium.** Reordering two columns dropped a connection-local trigger
  on the main table. The number of matching TEMP triggers fell from 1 to 0.
- **F4, medium.** Migration returned an empty plan for a non-STRICT table
  that verification rejected. Clarify whether such input should be refused.
- **F3, medium, static test review.** The rollback check accepts an earlier
  insert failure. Keep the test and require evidence of the intended write
  and exception. The suggested negative control has not been run.

## Review scope

Reviewed compiler and rendering paths, SQLite execution and migrations,
PostgreSQL driver and test code, TestMain and the shell checks. A private
declaration reference scan and manual review yielded no substantiated
dead-code removal. Repeated migration calls check idempotence and repeated
cache queries check recency. Neither warrants deletion. No unnecessary
sleep was found in the Lean or shell tests. No victim sleep was flagged.

See ci-wins.md for execution costs and 10wh.md for paired renderer timings.
All recommendations await independent review. No production or test edits.

## Native reproduction for F1, F2, F4 and F5

After `lake build leanquill_test`, save this probe as `/tmp/Probe.lean`.

```lean
import LeanquillSqlite
open Leanquill LeanquillSqlite
def main : IO Unit := do
  let db ← Database.openMemory
  let run := fun sql => discard (db.execRaw { sql })
  let showVal := fun sql => do
    let rows : List (Int64 × Unit) ← db.queryRaw { sql } [.int "v"]
    IO.println (rows.map Prod.fst)
  run "CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT"
  run "INSERT INTO p VALUES (1)"
  run "CREATE TABLE c(a INTEGER NOT NULL REFERENCES p(id), b INTEGER NOT NULL) STRICT"
  run "INSERT INTO c VALUES (2,1),(1,2)"
  db.enableForeignKeys
  let fk := "SELECT rowid AS v FROM pragma_foreign_key_check"
  showVal fk
  let c : Table "c" [.int "a", .int "b" .none (some {table := "p", column := "id"})] := {}
  discard (db.migrateTable c)
  showVal fk
  let t : Table "t" [.int "b", .int "a"] := {}
  run "CREATE TABLE t(a INTEGER NOT NULL,b INTEGER NOT NULL) STRICT"
  run "CREATE TEMP TRIGGER tr AFTER INSERT ON main.t BEGIN SELECT 1; END"
  let tr := "SELECT count(*) AS v FROM sqlite_temp_schema WHERE name='tr'"
  showVal tr
  discard (db.migrateTable t)
  showVal tr
  run "DROP TABLE t"
  run "CREATE TABLE t(b INTEGER NOT NULL,a INTEGER NOT NULL)"
  IO.println (← db.migrateTable t).length
  IO.println (repr (← db.verifyTableSchema t))
  run "DROP TABLE t"
  run "CREATE TEMP TABLE t(a INTEGER NOT NULL,b INTEGER NOT NULL) STRICT"
  run "INSERT INTO t VALUES (41,42)"
  let loc := "SELECT count(*) AS v FROM main.sqlite_schema WHERE name='t'"
  showVal loc
  discard (db.migrateTable t)
  showVal loc
  showVal "SELECT a AS v FROM main.t"
```

Run from the repository root in Bash.

```bash
set -e
lake env lean -R /tmp -c /tmp/Probe.c /tmp/Probe.lean
sqlite=.lake/packages/leansqlite/.lake/build
leanc -O3 -o /tmp/lq-probe /tmp/Probe.c .lake/build/ir/Leanquill{,Sqlite}{,/*}.c.o.export "$sqlite"/ir/SQLite/{FFI,LowLevel}.c.o.export "$sqlite"/lib/libleansqlite.a
/tmp/lq-probe
```

Observed output in fixture order (orphan row IDs, TEMP trigger counts,
migration operation count and verifier result, main table counts and row).

```text
[1]
[2]
[1]
[0]
0
Except.error "Table 't' is not STRICT"
[0]
[1]
[41]
```
