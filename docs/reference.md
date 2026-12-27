# leanquill Reference: Proofs, Drivers, Migrations & Dialects

## Foreign Keys, Indexes & Aggregates

- **Foreign keys**: `references := some { table, column, onDelete }` emits `REFERENCES "table" ("column")` with optional `ON DELETE CASCADE`, `SET NULL`, or `RESTRICT`. Call `db.enableForeignKeys` on each SQLite connection outside a transaction.
- **Indexes**: `createIndex table "name" ["col", ...]` accepts only distinct columns declared in the table schema (with optional `unique := true`, `ifNotExists := true`); `dropIndex "name"` removes an index.
- **Aggregates**: `groupBy`, `having`, `orderByAgg`, and `selectAgg` use `AggExpr` (`COUNT(*)`, `COUNT`, `SUM`, `MIN`, `MAX`). `WHERE`/`ON`/`GROUP BY` accept only scalar `Expr`, preventing nested/misplaced aggregates. `COUNT` returns `Int64`; `SUM`/`MIN`/`MAX` return `Option`. Non-aggregated columns in `selectAgg` must be `GROUP BY` keys.

## Proved Compiler Guarantees

`Leanquill` compiles typed queries (`Expr`, `AggExpr`, `SelectBuilder`, `InsertBuilder`, `UpdateBuilder`, `DeleteQuery`, `CreateTableQuery`, `CreateIndexQuery`, `DropIndexQuery`) through first-order `RawStmt`, `emitStmtFor`, `assignSlots`, and `renderPiecesWith` into `CompiledSql`.

| Theorem | Statement summary |
|---|---|
| `lexPiecesWith_renderPiecesWith` | Independent SQL lexer recovers exact `SqlPiece` list in both dialects, ruling out token merging and identifier delimiter escapes. |
| `renderPiecesWith_no_nul` | Rendered SQL never contains a NUL byte (`\x00`). |
| `unquoteIdent_quoteIdent` | Double-quoted identifier escaping round-trips for every string (`quoteIdent_injective`). |
| `parseStmtFor_emitStmtFor` | Independent parser requiring table-qualified `"alias"."col"` references recovers every valid `RawStmt`, including aggregates, `REFERENCES`, and index DDL. |
| `compileRawFor_erase_sql` | Replacing bound parameter values with a sentinel leaves emitted SQL unchanged (justifies SQL-keyed statement caching). |
| `assignSlots_slots_numbered` | Placeholders are numbered contiguously `1..N` with no gaps. |
| `compileRawFor_params` | Emitted `params` match `collectStmtParams` in left-to-right SQL order. |
| `compileRawFor_isOk_iff` | Succeeds iff structurally valid and within `d.maxParams` (32766 SQLite, 65535 PostgreSQL). |
| `decodeRow_encodeRow` | `decodeRow` inverts `encodeRow` and checks arity, types, and `NOT NULL`. |
| `selectQuery_check_ok` | Every typed `SelectQuery` passes `checkRawSelect` with exact output `Schema`. |
| `applyMigrationPlan_planTableMigration` | Applying a planned migration yields the target schema (`planTableMigration_self_empty`). |
| `planTableMigration_nondestructive_iff` | Nondestructive iff `ADD COLUMN` suffices or every existing column copies and new columns allow `NULL`. |
| `planTableMigration_rebuild_preserves_data` | Rebuilt rows satisfy target types/`NOT NULL` and keep all columns not reported as lost (`destructive_ops_flagged`). |
| `parseMigrationOpFor_emitMigrationOpFor` | Independent parser recovers every valid migration operation (including 4-statement rebuilds) in both dialects. |

### Trusted Computing Base

Outside the Lean proofs (tested in [TestMain.lean](../TestMain.lean) and [scripts/check_postgres.sh](../scripts/check_postgres.sh)): SQLite 3.51.1 (`leansqlite`), PostgreSQL / libpq (`postgres/driver.c`), SQLite `ALTER TABLE` and `rebuildRow` models, `migrateTable` FK/index/trigger wrapping, `SQLite.LowLevel` FFI, `LeanquillSqlite` runtime (NUL rejection, `Bool` mapping, statement cache, `RawSql`), and live-vs-declared schema agreement (`Database.verifyTableSchema`).

## SQLite Driver (`LeanquillSqlite`)

- `Database` (`Std.Mutex`-protected) and `Session` (`withSession`, `transaction`), 256-entry LRU prepared-statement cache keyed by SQL text.
- Typed helpers for `INSERT ... RETURNING`, `ON CONFLICT DO NOTHING/UPDATE`, `UPDATE`/`DELETE ... RETURNING`, `CREATE TABLE ... STRICT`, `CREATE INDEX`, `DROP INDEX`.
- `Database.verifyTableSchema` checks live SQLite tables (`STRICT`, `UNIQUE` columns); `db.withVerifiedTable` holds the lock during check + callback.
- `RawSql` (`execRaw`/`queryRaw`) explicit escape hatch outside the compiler proof boundary.

## Schema Migrations (`Database.migrateTable`)

`db.migrateTable table` diffs the live table against `Table` and applies the plan in one transaction (`db.planTableMigration` previews without executing). Refuses destructive changes unless `allowDestructive := true`.

| Change | Operation | Data |
|---|---|---|
| Table missing | `CREATE TABLE` | Nothing to lose |
| Appended non-PK/non-UNIQUE columns | `ADD COLUMN` | Kept (`NOT NULL` only on empty table) |
| Unconstrained column removed | `DROP COLUMN` | Column lost |
| Reorder, constraint/FK change, `NOT NULL` relaxed | Rebuild with rows | Kept |
| Constrained column removed or incompatible nullable change | Rebuild with rows | Affected columns lost |
| No copyable columns or new/incompatible `NOT NULL` | `DROP TABLE` + `CREATE TABLE` | All rows lost |

Rebuilds recreate indexes/triggers and suspend/recheck foreign keys outside transactions.

## PostgreSQL Driver (`LeanquillPostgres`) & Dialects

Build with `lake -d postgres build` (requires `pg_config` and libpq headers). Use `LeanquillPostgres.withConnection` / `withTransaction`, `session.query`, `session.queryAs`, and `session.run query.toRaw` (`PQexecParams` with `$1..$N`).

| Feature | SQLite (`compile`) | PostgreSQL (`compileFor .postgres`) |
|---|---|---|
| Placeholders | `?1`, `?2` | `$1`, `$2` |
| `Int64` / `String` / `Bool` | `INTEGER` / `TEXT` / `INTEGER` | `BIGINT` / `TEXT` / `BOOLEAN` |
| Table suffix | `STRICT` | none |
| Max params | 32766 | 65535 |
| Driver | `LeanquillSqlite` | `LeanquillPostgres` |

Both drivers check 64-bit bounds for `LIMIT`/`OFFSET` (`LimitOffset.inBounds_iff`, `checkedInt64_exact`). Note PostgreSQL differences: `SUM` over `BIGINT` returns `NUMERIC`, `MIN`/`MAX` reject `BOOLEAN`, `LIKE` is case-sensitive, identifiers > 63 bytes truncate, and `BIGINT PRIMARY KEY` does not auto-generate IDs.
