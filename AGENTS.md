# AGENTS.md

`conao3/lean-leanquill` (`leanquill`, Lean modules `Leanquill` and `LeanquillSqlite`) is a typed SQL query builder and proved SQL compiler for Lean 4 (`v4.35.0`). SQLite has proofs and live execution; the PostgreSQL dialect is compile-only in Lean (proofs, no driver), and its emitted SQL is executed against a temporary PostgreSQL server by `scripts/check_postgres.sh`.

## Repository Layout and Boundaries

- `Leanquill` (`Leanquill.lean`, `Leanquill/`): pure Lean 4 core (`Init` and `Std` only; no `SQLite` or `Lean` compiler imports). Contains the typed query builder, type-erased raw AST, SQL token emitter, lexical/syntactic round-trip parsers, row codec, `quill_row` instance macro (`RowMacro.lean`, written with `Init` macros only), aggregate expressions (`AggExpr.lean`), migration planner (`Migrate.lean`), and kernel-checked theorems.
- `LeanquillSqlite` (`LeanquillSqlite.lean`, `LeanquillSqlite/`): SQLite execution driver importing only `Leanquill` and `SQLite.LowLevel` from `leanprover/leansqlite` (`v4.35.0`, commit `4ed2f27ecf81792abc8ff848670ac4356d0c4794`). Provides `Std.Mutex`-protected `Database`, `Session`, a prepared-statement cache bounded by `maxCachedStatements`, transactions, NUL-byte rejection, storage-class normalization, `RawSql` parameter count checks, schema verification and inspection through `PRAGMA table_info`, `table_xinfo`, `index_list`, and `foreign_key_list`, foreign key enforcement, table migration, and the explicit `RawSql` escape hatch.
- `Main.lean` (`leanquill-demo`): runnable end-to-end demo executed by `nix run`.
- `TestMain.lean` (`leanquill_test`): unit tests and real in-memory SQLite integration tests executed by `lake test`.
- `scripts/Audit.lean`: axiom audit verifying every `Leanquill` and `LeanquillSqlite` declaration depends only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `scripts/check_postgres.sh`: starts a PostgreSQL cluster in `mktemp -d` on a Unix socket only, runs the `psql` script written by `scripts/EmitPostgres.lean` (`PREPARE` and `EXECUTE` with bound parameters), and compares every returned row and command tag. `EmitPostgres.lean` imports only `Leanquill`.
- `audit/`: independent Lake package using `leanassay` (`44daed079a085b56736f7193c6f2d856b3c6d05e`) with `set_option assay.failOnHole true`.
- This repository stays library-only. Interactive browser demos live in `conao3/sample` (`demos/leanquill/`).

## Verification Commands

Run inside `nix develop`:

- `make check`: runs `check-stack`, `check-toolchain`, `check-imports`, `format-check` (`treefmt --ci`), `keel` (`leankeel` with 6 deny rules), `lake test`, `scripts/check_postgres.sh`, `scripts/Audit.lean`, and `scripts/check_readme.sh`.
- `make audit`: runs `lake -d audit build --wfail` (`leanassay` mutation audit). Keep separate from `make check` and CI.
- `nix build`: builds the offline derivation (`packages.default`) and runs `lake test`. It does not use PostgreSQL.
- `nix run`: executes `leanquill-demo` against an in-memory SQLite database.

## Proved Guarantees and Mutation Audit Scope

### Proved Theorems (`Leanquill`)

Compiler theorems are stated for every `Dialect` (`...With d`, `...For d`). Names without the suffix are the `.sqlite` specializations.

- Lexical round-trip and NUL freedom: `lexPiecesWith_renderPiecesWith`, `renderPiecesWith_injective`, `renderPiecesWith_no_nul`, `unquoteIdent_quoteIdent`, `quoteIdent_injective`.
- Syntactic parse-back round-trip: `parseStmtFor_emitStmtFor` (independent parser requiring qualified `"alias"."col"` references in expressions; `ColumnDef.ddlNormFor` maps SQLite `Bool` columns to `INTEGER` and is the identity for PostgreSQL).
- Parameter non-interference: `compileRawFor_erase_sql` (justifies statement caching keyed by `sql`).
- Slot numbering and parameter alignment: `assignSlots_slots_numbered` (contiguous slots `1..N`), `assignSlots_params`, `compileRawFor_params`, `compileRawFor_isOk_iff` (enforcing `Dialect.maxParams`: 32766 for SQLite, 65535 for PostgreSQL).
- Aggregate placement: `validRawStmt` accepts aggregates only in `SELECT` projections, `HAVING`, and `ORDER BY`, and never nested. `checkRawSelect` additionally requires bare columns in aggregate queries to be `GROUP BY` keys, and an aggregate projection when `HAVING` or an aggregate `ORDER BY` is used without `GROUP BY`.
- Migration planning: `applyMigrationPlan_planTableMigration`, `planTableMigration_self_empty`, `planTableMigration_alter`, `planTableMigration_extend`, `planTableMigration_nondestructive_iff`, `planTableMigration_rebuild_preserves_data`, `destructive_ops_flagged`, `classifyMigrationOp_destructive`, `classifyMigrationOp_notNull`, `classifyMigrationOp_lostColumns`, `parseCopyRows_emitCopyRows`, `parseMigrationOpFor_emitMigrationOpFor`.
- Row codec soundness: `decodeRow_encodeRow`, `decodeRow_map_encodeRow`, `decodeRow_rejects_null_notNull`, `fromRow_decodeRow_encodeRow` (for every `quill_row` structure).
- Typed-to-raw soundness: `lowerExpr_check`, `lowerAggExpr_check`, `selectQuery_check_ok`, `selectQuery_proj_names`.
- Identifier validity equivalence: `validIdent_iff`.

### Mutation Audit Scope (`audit/`)

- Audited with `leanassay` (`0` holes): `validIdent`, `quoteIdent`, `assignSlots`, `renderPiecesWith`, `encodeRow`, `decodeRow`, `emitExpr`, `emitStmtFor`, `compileRawWithLimitFor` (which `compileRawFor` specializes at `Dialect.maxParams`), `planTableMigration`, `isDestructiveMigration`, `classifyMigrationOp`, `emitMigrationOpFor`, `emitCopyRows`, `emitColumnDefFor`, `emitReferences`, `emitOnDelete`, `emitCreateIndex`, `emitDropIndex`, `canCopyColumn`.
- `destructive_ops_flagged` is stated with an inline `match` that `leanassay` cannot execute, so `isDestructiveMigration` is audited with the executable `isDestructiveMigration_hazards`. `renderPiecesWith_no_nul` and `emitMigrationOpFor_params` kill no mutant and are left out of the `using` lists. `planTableMigration_rebuild_preserves_data` is also left out, because random operations never satisfy its membership hypothesis.
- Outside `leanassay` scope: typed front-end builders (`Expr`, `AggExpr`, `SelectBuilder`, `InsertBuilder`, `UpdateBuilder`, `DeleteQuery`, `CreateTableQuery`, `CreateIndexQuery`, `DropIndexQuery`) and `lowerExpr`/`lowerAggExpr`/`lowerProjection`/`lowerAggProjection`. Indexed dependent ASTs require custom proof-carrying generators; instead, `SelectQuery` carries a kernel proof of `checkRawSelect sc raw = .ok out` and `validRawSelect raw = true`, and `LeanquillSqlite` is covered by end-to-end SQLite integration tests in `TestMain.lean`.

## Trusted Computing Base (Outside Proofs)

- SQLite 3.51.1 parser, query planner, and `STRICT` table enforcement bundled in `leanprover/leansqlite`.
- `applyMigrationOp` as a model of SQLite `ALTER TABLE`, and `rebuildRow` as a model of `INSERT INTO ... SELECT` (checked against live SQLite in `TestMain.lean`).
- Operator precedence in both databases: `parseExprAux` accepts only the emitted form, so `emitExpr` must parenthesize every operator, including `(NOT e)`. `testNotPrecedence` and `scripts/check_postgres.sh` check it on live databases.
- PostgreSQL's parser and executor (representative statements are executed in `scripts/check_postgres.sh`).
- `SQLite.LowLevel` C bindings (`1`-based parameter binding, `0`-based column reads).
- `LeanquillSqlite` runtime checks (NUL rejection in `TEXT` bindings, `INTEGER` `0`/`1` boolean normalization, statement cache lifecycle and eviction, `RawSql` parameter counts, foreign key suspension and index recreation around rebuilds, `RawSql` escape hatch).
- Agreement between the live SQLite schema and the declared Lean `Schema` (checked at runtime via `verifyTableSchema`, brought in line by `migrateTable`).

## Migration Semantics

- `rebuildTable` creates `leanquill_rebuild_<table>`, copies `copyCols`, drops the old table, and renames. It is planned when at least one column can be copied and every other target column accepts `NULL`. The copied columns are selected as `"table"."column"`, because SQLite reads an unknown unqualified `"column"` as a string literal.
- `lostCols` records the current columns that are not copied. It is not in the emitted SQL, so `MigrationOp.ddlNormFor` clears it. A rebuild is destructive exactly when `lostCols` is not empty; `tableCopy` is its informational hazard.
- `recreateTable` is `DROP TABLE` plus `CREATE TABLE` and discards rows. `migrateTable` runs destructive plans only with `allowDestructive := true`.
- SQLite `DROP TABLE` applies `ON DELETE` actions when foreign keys are enforced, and ignores `PRAGMA foreign_keys` inside a transaction. `migrateTable` therefore suspends enforcement before its transaction, compares `PRAGMA foreign_key_check` counts, and restores enforcement. When it cannot suspend enforcement, it refuses to replace a referenced table.
- `migrateTable` recreates indexes and triggers from `sqlite_schema` after replacing a table, and compares `PRAGMA index_info` because SQLite accepts an index on a missing quoted column.
- `Session.planTableMigration` normalizes the live and declared schemas with `Schema.sqliteLiveNorm` (`Bool` as `INTEGER`, primary keys as `NOT NULL`), because `PRAGMA table_info` cannot tell them apart. `UNIQUE` is read from `PRAGMA index_list` and foreign keys from `PRAGMA foreign_key_list`.
- `Session.migrateTable` uses a savepoint so that it also works inside `Database.transaction`, and re-plans after execution to confirm the table matches.

## Conventions

- Default branch is `master`. All code, comments, tests, commit messages, and documentation are in English.
- Keep `lean-toolchain`, `audit/lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, and `flake.nix` (`leansqlite` rev) synchronized.
- Keep `.github/workflows/ci.yml` and `.github/workflows/actions.lock` synchronized using `gh actions-lock`.
