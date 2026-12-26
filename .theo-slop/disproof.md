# Independent disproof

Reviewed Stage 1 at `520e19c46d1608cb49f94c054a15be4878d1cc24`.
All five audit findings survived. Counting the renderer and CI proposals separately brings the total to **6 survived, 1 disproved, 0 vetoed**.

## Scope and controls

I traced Database.migrateTable through suspension, the immediate transaction and the savepoint. Session.migrateTable can also run inside an existing transaction, where the foreign key guard differs. The probes use the outer Database path. In Migrate.lean:95-140, reordering breaks the kept prefix and moving a reference changes the column definition. Both cases allow copying both integer columns without a destructive flag.

I replayed the relevant SQL with Python SQLite 3.53.1 in a disposable file, including the savepoint and catalog lookup for rebuilds. Stage 1 used bundled SQLite 3.51.1. Lean and Lake were unavailable locally. I checked the test control flow and recomputed the supplied native timings without rerunning Lean or CI. The ten baseline runs have median 138.025 ms across 15 groups per run. No test speedup is claimed.

All 20 modules indexed in api-surface.before.txt match the audit base byte for byte. Keep all exports, including both Session and Database entry points, the pure planner and renderer equations. Main.lean uses verification and repeat migration. Preserve those callers and idempotence tests. No Lean or shell test sleep was found. No wait, timeout, retry or victim test is shortened or removed. No actions lock update is needed.

## F1 - Foreign key counts hide a new violation (survived)

LeanquillSqlite/Exec.lean:466-469,512-548

Moving the reference from a to b on c rows (2,1) and (1,2) with only p(1) changed foreign_key_check from (c,1,p,0) to (c,2,p,0). Both counts were one. The immediate transaction committed and restoring enforcement left row 2 invalid. TestMain.lean:1100-1104 covers a count increase. The guarantee at Exec.lean:562-565 also covers this swap. Require rollback when a new violation replaces an old one.

## F2 - A TEMP trigger stops firing (survived)

LeanquillSqlite/Exec.lean:473-478,529-538

A TEMP AFTER INSERT trigger on main.t logged a=1 before reordering a,b to b,a. The sqlite_schema query returned no objects. After replacement sqlite_temp_schema lacked the trigger and inserting a=3 left the log at [1]. The persistent trigger in TestMain.lean:1030-1060 exercises a different catalog. Preserve connection-local scope and behavior or refuse before dropping the table.

## F3 - Rollback test accepts an early exception (survived)

TestMain.lean:57-65,324-337 and LeanquillSqlite/Conn.lean:64-83

Static counterexample. An exception before tx.execInsert reaches the same catch in Session.transaction and is rethrown. expectThrows accepts it and TX-ROLLBACK is absent even if rollback did nothing. The separate commit case uses another SKU. This is a false positive in the test, with no demonstrated defect in transaction handling. Check visibility through tx, require the exact forced error outside the callback and keep the absence check.

## F4 - Migration can leave incompatible storage (survived)

LeanquillSqlite/Exec.lean:375-381,413-450,544-548

For ordinary t(a INTEGER NOT NULL,b INTEGER NOT NULL), table_info matched the declaration, table_list.strict was zero and inserting ('bad',1) stored text in a. Inspection omits strictness. Equal normalized columns give [] and skip re-planning. Verification rejects this same table, as expected by TestMain.lean:769. The discrepancy affects typed reads even though the column planner is correct. Detect it at the migration boundary without weakening verification or changing general inspection.

## F5 - TEMP rows persist across connections (survived)

Leanquill/Migrate.lean:185-190 and LeanquillSqlite/Exec.lean:413-417,531-548

In a fresh file, table_list(t) showed only temp.t with STRICT enabled. Reordering a,b to b,a created leanquill_rebuild_t in main. The unqualified SELECT and DROP resolved to temp.t. After rename, commit, close and reopen, SELECT a,b FROM main.t returned (41,42). TestMain.lean:1043-1053 checks values and schema but misses lifetime. Preserve the original database or refuse before copying. Check again on a new connection.

## P1 - Long SQLite slot lists render faster (survived)

Leanquill/Token.lean:580-595 and .theo-slop/10wh.md

Recomputed A/B from each set of 12 native pairs excluding warmup. The loaded median and third smallest ratio were 12.108x and 7.696x. After compilation they were 5.819x and 5.525x. All 12 quiet pairs cleared 1.5x. Forward rendering emits each piece once with the same adjacent needsSpace decision, avoiding repeated suffix copies. The harness compares bytes on 6,000 SQLite slots. Fixed AB order limits inference. Accept only this workload. Keep the public equations used by LexProof.lean and audit/Audit/Token.lean. Require proved equivalence for both dialects before using an optimized implementation in Compile.lean or Migrate.lean.

## CI1 - Skip a repeated Lake invocation (disproved)

Makefile (check, keel, build, check-postgres), scripts/check_postgres.sh:14 and .github/workflows/ci.yml

The serial check already builds Leanquill through keel. The seven warm samples have median 0.464108645 s and maximum 0.548420758 s. This falls below the one-second floor. Keep standalone setup and the independent offline nix build. No measured cache win or workflow edit.
