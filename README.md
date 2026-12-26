<p align="center">
  <img src="docs/assets/banner.png" alt="leanquill: Typed SQL query builder and proved SQLite compiler for Lean 4" width="880">
</p>

<h1 align="center">leanquill</h1>

<p align="center"><strong>Typed SQL query builder and proved SQLite compiler for Lean 4</strong></p>

<p align="center">
  <a href="https://github.com/conao3/lean-leanquill/releases"><img src="https://img.shields.io/github/v/release/conao3/lean-leanquill" alt="Release"></a>
  <a href="https://github.com/conao3/lean-leanquill/actions/workflows/ci.yml"><img src="https://github.com/conao3/lean-leanquill/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0-blue" alt="Apache 2.0"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.35.0-blue" alt="Lean 4.35.0"></a>
  <a href="https://github.com/conao3/lean-leanquill/stargazers"><img src="https://img.shields.io/github/stars/conao3/lean-leanquill?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="#try-the-demo">Try the demo</a> |
  <a href="#install">Install</a> |
  <a href="#quickstart">Quickstart</a> |
  <a href="#proved-compiler-guarantees">Proved guarantees</a> |
  <a href="#sqlite-driver">SQLite driver</a> |
  <a href="#postgresql-driver">PostgreSQL driver</a> |
  <a href="#schema-migrations">Migrations</a> |
  <a href="#sql-dialects">Dialects</a> |
  <a href="#name">Name</a> |
  <a href="#development">Development</a> |
  <a href="https://sample.conao3.com/leanquill/">Live demo</a>
</p>

Hand-written SQL strings drift from table definitions: misspelled column names silently turn into string literals under SQLite's double-quote quirk, `LEFT JOIN` columns produce unexpected `NULL` values at runtime, and parameter slots fall out of sync with bound values. `leanquill` checks table schemas, column types (`Int64`, `String`, `Bool`), nullability, and `LEFT JOIN` null lifting at compile time. It compiles queries to parameterized SQL with Lean 4 proofs over SQL emission, parameter binding, row encoding/decoding, and schema migration planning, then executes them against SQLite `STRICT` tables through [leansqlite](https://github.com/leanprover/leansqlite). The optional `LeanquillPostgres` package executes PostgreSQL queries through libpq using the same compiler and proofs. `make check` runs the compiled PostgreSQL statements against a temporary PostgreSQL server.

An interactive browser demo compiling typed SQL queries with `leanquill` is maintained in [conao3/sample](https://github.com/conao3/sample) and served at https://sample.conao3.com/leanquill/.

## Try the demo

Run the end-to-end SQLite demo:

```bash
nix run github:conao3/lean-leanquill
```

### Before and after

Before: untyped SQL string with a misspelled column `"nmae"`:

```text
-- SQLite silently interprets an unqualified unknown double-quoted identifier
-- as a string literal instead of failing at compile time:
SELECT "nmae" FROM "items"
=> returns "nmae" for every row
```

After: `leanquill` rejects misspelled columns at compile time, qualifies every column as `"alias"."col"`, binds every value as `?1..?N`, and decodes rows into typed Lean structures:

```text
-- 1. CREATE TABLE ... STRICT (items)
sql:    CREATE TABLE IF NOT EXISTS "items" ("id" INTEGER PRIMARY KEY NOT NULL, "sku" TEXT UNIQUE NOT NULL, "name" TEXT NOT NULL, "quantity" INTEGER NOT NULL) STRICT
-- 2. INSERT ... RETURNING (decoded into Item)
sql:    INSERT INTO "items" ("sku", "name", "quantity") VALUES (?1, ?2, ?3) RETURNING "items"."id" AS "id", "items"."sku" AS "sku", "items"."name" AS "name", "items"."quantity" AS "quantity"
params: [{ sqlType := { prim := Leanquill.SqlPrim.text, nullable := false }, value := Leanquill.SqlValue.text "TEA-01" },
 { sqlType := { prim := Leanquill.SqlPrim.text, nullable := false }, value := Leanquill.SqlValue.text "Sencha" },
 { sqlType := { prim := Leanquill.SqlPrim.int, nullable := false }, value := Leanquill.SqlValue.int 12 }]
result: { id := 1, sku := "TEA-01", name := "Sencha", quantity := 12 }
-- 3. ON CONFLICT DO UPDATE ... RETURNING
sql:    INSERT INTO "items" ("sku", "name", "quantity") VALUES (?1, ?2, ?3) ON CONFLICT ("sku") DO UPDATE SET "quantity" = ?4 RETURNING "items"."id" AS "id", "items"."sku" AS "sku", "items"."name" AS "name", "items"."quantity" AS "quantity"
params: [{ sqlType := { prim := Leanquill.SqlPrim.text, nullable := false }, value := Leanquill.SqlValue.text "TEA-01" },
 { sqlType := { prim := Leanquill.SqlPrim.text, nullable := false }, value := Leanquill.SqlValue.text "Sencha" },
 { sqlType := { prim := Leanquill.SqlPrim.int, nullable := false }, value := Leanquill.SqlValue.int 20 },
 { sqlType := { prim := Leanquill.SqlPrim.int, nullable := false }, value := Leanquill.SqlValue.int 20 }]
result: { id := 1, sku := "TEA-01", name := "Sencha", quantity := 20 }
-- 4. SELECT with LEFT JOIN (right column typed Option String)
sql:    SELECT "items"."id" AS "id", "items"."name" AS "name", "notes"."body" AS "body" FROM "items" AS "items" LEFT JOIN "notes" AS "notes" ON ("items"."id" = "notes"."item_id") WHERE ("items"."name" = ?1) ORDER BY "items"."id" ASC LIMIT 10
params: [{ sqlType := { prim := Leanquill.SqlPrim.text, nullable := false }, value := Leanquill.SqlValue.text "Matcha" }]
rows:   [{ id := 2, name := "Matcha", body := none }]
-- 5. Same query with SQLi payload (statement cache hit)
sql:    SELECT "items"."id" AS "id", "items"."name" AS "name", "notes"."body" AS "body" FROM "items" AS "items" LEFT JOIN "notes" AS "notes" ON ("items"."id" = "notes"."item_id") WHERE ("items"."name" = ?1) ORDER BY "items"."id" ASC LIMIT 10
params: [{ sqlType := { prim := Leanquill.SqlPrim.text, nullable := false },
   value := Leanquill.SqlValue.text "Sencha'; DROP TABLE items; --" }]
sqli rows: 0, items table intact: 2 rows
-- 6. Prepared statement cache
entries: 5, hits: 2
-- 7. GROUP BY with HAVING (SUM typed Option Int64)
sql:    SELECT "items"."name" AS "name", COUNT(*) AS "n", SUM("items"."quantity") AS "total" FROM "items" AS "items" GROUP BY "items"."name" HAVING (SUM("items"."quantity") >= ?1)
params: [{ sqlType := { prim := Leanquill.SqlPrim.int, nullable := false }, value := Leanquill.SqlValue.int 10 }]
rows:   [{ name := "Sencha", count := 1, total := some 20 }]
-- 8. Schema migration (ADD COLUMN, then an idempotent re-run)
sql:    ALTER TABLE "items" ADD COLUMN "origin" TEXT
applied: 1, re-run: 0
-- 9. Foreign key
sql:    CREATE TABLE IF NOT EXISTS "notes" ("id" INTEGER PRIMARY KEY NOT NULL, "item_id" INTEGER NOT NULL REFERENCES "items" ("id") ON DELETE CASCADE, "body" TEXT) STRICT
note for a missing item rejected: true
-- 10. CREATE INDEX (columns checked against the schema)
sql:    CREATE INDEX "notes_by_item" ON "notes" ("item_id")
-- 11. Table rebuild that copies every row (reorder columns, add UNIQUE)
sql:    CREATE TABLE "leanquill_rebuild_items" ("id" INTEGER PRIMARY KEY NOT NULL, "name" TEXT UNIQUE NOT NULL, "sku" TEXT UNIQUE NOT NULL, "quantity" INTEGER NOT NULL, "origin" TEXT) STRICT
sql:    INSERT INTO "leanquill_rebuild_items" ("id", "name", "sku", "quantity", "origin") SELECT "items"."id", "items"."name", "items"."sku", "items"."quantity", "items"."origin" FROM "items"
sql:    DROP TABLE "items"
sql:    ALTER TABLE "leanquill_rebuild_items" RENAME TO "items"
destructive: false, items: 2 -> 2, notes: 1
-- 12. PostgreSQL dialect (compile only)
sql:    CREATE TABLE IF NOT EXISTS "items" ("id" BIGINT PRIMARY KEY NOT NULL, "sku" TEXT UNIQUE NOT NULL, "name" TEXT NOT NULL, "quantity" BIGINT NOT NULL)
-- 13. PostgreSQL placeholders
sql:    SELECT "items"."name" AS "name", COUNT(*) AS "n", SUM("items"."quantity") AS "total" FROM "items" AS "items" GROUP BY "items"."name" HAVING (SUM("items"."quantity") >= $1)
params: [{ sqlType := { prim := Leanquill.SqlPrim.int, nullable := false }, value := Leanquill.SqlValue.int 10 }]
```

## Install

Use Lean `v4.35.0`. Add `leanquill` to `lakefile.toml` and run `lake update`:

```toml
[[require]]
name = "leanquill"
git = "https://github.com/conao3/lean-leanquill"
rev = "v0.3.0"
```

The root package exports 2 `lean_lib` targets:

- `Leanquill`: pure Lean 4 core (`Init` and `Std` only, no `SQLite` or `Lean` compiler imports).
- `LeanquillSqlite`: SQLite execution driver importing only `Leanquill` and `SQLite.LowLevel` from `leansqlite` (`v4.35.0`).

## Quickstart

Declare each table schema with `abbrev` so Lean resolves column names and types during elaboration:

```lean
import Leanquill
import LeanquillSqlite

open Leanquill
open LeanquillSqlite
open scoped Leanquill.Syntax

abbrev itemsSchema : Schema :=
  [ .int "id" .primaryKey
  , .text "sku" .unique
  , .text "name"
  , .int "quantity"
  ]

def items : Table "items" itemsSchema := {}

abbrev notesSchema : Schema :=
  [ .int "id" .primaryKey
  , .int "item_id" (references := some { table := "items", column := "id", onDelete := some .cascade })
  , .nullText "body"
  ]

def notes : Table "notes" notesSchema := {}

structure Item where
  id : Int64
  sku : String
  name : String
  quantity : Int64
  deriving DecidableEq, Repr

quill_row Item for (Schema.stripConstraints itemsSchema) := id sku name quantity

def runExample : IO Item := do
  let db ← Database.openMemory
  db.enableForeignKeys
  db.createTable (createTable items (ifNotExists := true))
  db.createTable (createTable notes (ifNotExists := true))
  db.createIndex (createIndex notes "notes_by_item" ["item_id"] (ifNotExists := true))
  let inserted : Item ← db.insertReturningOneAs
    (insertInto items
      |>.col "sku" "TEA-01"
      |>.col "name" "Sencha"
      |>.col "quantity" (12 : Int64)
      |>.returningAll)
  let found : Option Item ← db.queryOneAs
    (fromTable items
      |>.where' (fun r => r.col "items" "id" ==. inserted.id)
      |>.selectAll)
  let totals : List (String × Option Int64 × Unit) ← db.query
    (fromTable items
      |>.groupBy (fun r => r.col "items" "name")
      |>.having (fun _ => AggExpr.countAll.gev (1 : Int64))
      |>.selectAgg (fun r =>
        .cons "name" (.expr (r.col "items" "name"))
          (.single "total" (.sum (r.col "items" "quantity")))))
  IO.println s!"totals: {repr totals}"
  match found with
  | some item => return item
  | none => throw (.userError "Inserted item not found")
```

`quill_row` generates `FromRow` and `ToRow` instances for a structure together with a `LawfulRow` proof that they invert each other. List every field in column order: fields map to columns by position, so names may differ, and swapping two fields of the same type is not detected.

### Foreign keys and indexes

- `references := some { table, column, onDelete }` on a column emits `REFERENCES "table" ("column")`, with `ON DELETE CASCADE`, `SET NULL`, or `RESTRICT` when `onDelete` is set. The names must be valid identifiers, but `leanquill` does not check that the referenced table exists or that the referenced column is a `PRIMARY KEY` or `UNIQUE` column.
- SQLite ignores foreign keys unless each connection turns them on. Call `db.enableForeignKeys` after opening the database and outside a transaction.
- `createIndex table "name" ["column", ...]` accepts only distinct columns declared in the table's schema; anything else does not type-check. Pass `(unique := true)` or `(ifNotExists := true)` for the other forms. `dropIndex "name"` removes an index.

### Aggregates

`groupBy`, `having`, `orderByAgg`, and `selectAgg` build aggregate queries over `AggExpr`, which adds `COUNT(*)`, `COUNT`, `SUM`, `MIN`, and `MAX` to the scalar `Expr`:

- `WHERE`, `ON`, and `GROUP BY` accept only `Expr`, and aggregate arguments are `Expr`, so misplaced and nested aggregates do not type-check.
- `COUNT` returns `Int64`. `SUM`, `MIN`, and `MAX` return `Option` because SQL yields `NULL` for a group without non-null input.
- `selectAgg` rejects a column used outside an aggregate unless it is a `GROUP BY` key. Without this check, SQLite would return a value from an arbitrary row, or `NULL` for an empty table. Without `groupBy`, a query using `having` or `orderByAgg` also needs an aggregate projection, as SQLite requires.
- A query that uses `groupBy`, `having`, or `orderByAgg` must be finalized with `selectAgg`; `select` and `selectAll` do not accept it.

## Proved compiler guarantees

`Leanquill` uses a 2-layer compiler: the typed frontend (`Expr`, `AggExpr`, `SelectBuilder`, `InsertBuilder`, `UpdateBuilder`, `DeleteQuery`, `CreateTableQuery`, `CreateIndexQuery`, `DropIndexQuery`) lowers to a first-order unindexed AST (`RawStmt`), which compiles through `emitStmtFor`, `assignSlots`, and `renderPiecesWith` into `CompiledSql`. Each function takes a `Dialect`, and names without the suffix (`emitStmt`, `renderPieces`, `compileRaw`) are the SQLite specializations.

The pure core proves the following universal theorems over all valid inputs:

| Theorem | Statement summary |
|---|---|
| `lexPiecesWith_renderPiecesWith` | In both dialects, an independent SQL lexer recovers the exact `SqlPiece` list from `renderPiecesWith`, ruling out token merging (`?1` + `0`) and identifier delimiter escapes. |
| `renderPiecesWith_no_nul` | Rendered SQL from valid pieces never contains a NUL byte (`\x00`). |
| `unquoteIdent_quoteIdent` | Double-quoted SQL identifier escaping round-trips for every string; `quoteIdent_injective` follows directly. |
| `parseStmtFor_emitStmtFor` | In both dialects, an independent recursive-descent parser accepting only table-qualified `"alias"."col"` references in expressions recovers every valid `RawStmt` from `emitStmtFor`, including `GROUP BY`, `HAVING`, aggregates, `REFERENCES`, `CREATE INDEX`, and `DROP INDEX`. SQLite `CREATE TABLE` `Bool` columns are normalized to `INTEGER`. |
| `compileRawFor_erase_sql` | Replacing every bound parameter value with a fixed sentinel leaves the emitted SQL text unchanged, justifying statement caching keyed by `sql`. |
| `assignSlots_slots_numbered` | Parameter placeholders are numbered contiguously from 1 to N with no gaps (preventing SQLite's silent `NULL` binding on skipped slot numbers). |
| `compileRawFor_params` | Emitted `params` match `collectStmtParams` in exact left-to-right SQL order. |
| `compileRawFor_isOk_iff` | `compileRawFor d` succeeds if and only if the statement is structurally valid (aggregates only in `SELECT` projections, `HAVING`, and `ORDER BY`) and has at most `d.maxParams` parameters (32766 for SQLite, 65535 for PostgreSQL). |
| `decodeRow_encodeRow` and `decodeRow_map_encodeRow` | `decodeRow` inverts `encodeRow` and accepts a runtime value list if and only if it matches the schema's arity, types, and `NOT NULL` constraints. |
| `selectQuery_check_ok` | Every typed `SelectQuery` passes the independent `checkRawSelect` checker with the exact output `Schema`, including aggregate result types and `GROUP BY` coverage. |
| `applyMigrationPlan_planTableMigration` | Applying a planned migration to the current table schema yields exactly the target schema. |
| `planTableMigration_self_empty` | Planning between equal schemas returns no operations. |
| `planTableMigration_nondestructive_iff` | A plan is not flagged as destructive if and only if the target extends the current schema with columns that `ADD COLUMN` accepts, or every current column can be copied and every new column accepts `NULL`. |
| `planTableMigration_rebuild_preserves_data` | A planned rebuild reports exactly the columns it does not copy. In the row model `rebuildRow`, every rebuilt row satisfies the target's types and `NOT NULL` constraints, and every column not reported as lost keeps its value. |
| `destructive_ops_flagged` | `isDestructiveMigration` is true exactly for plans containing `DROP COLUMN`, a table recreated empty, or a rebuild that loses a column. |
| `parseMigrationOpFor_emitMigrationOpFor` | In both dialects, an independent parser recovers every valid migration operation from its emitted statements, including all 4 statements of a rebuild. The list of lost columns is not part of the SQL and is not recovered. |

### Trusted computing base

These components sit outside the Lean proofs. The SQLite parts are covered by integration tests in [TestMain.lean](TestMain.lean), and the PostgreSQL part by [scripts/check_postgres.sh](scripts/check_postgres.sh):

- SQLite 3.51.1's SQL parser, query executor, and `STRICT` table enforcement bundled in `leanprover/leansqlite`.
- PostgreSQL's parser, executor, libpq and the [native driver bindings](postgres/driver.c).
- The model of SQLite `ALTER TABLE` behavior in `applyMigrationOp` (which columns can be added or dropped in place) and the model of the row copy in `rebuildRow`.
- The `migrateTable` steps around a rebuild: suspending and checking foreign keys, and recreating indexes and triggers.
- `SQLite.LowLevel` C FFI bindings (1-based parameter binding and 0-based column reads).
- `LeanquillSqlite` runtime layer (rejecting NUL bytes in `TEXT` parameters, mapping `Bool` to `INTEGER` `0`/`1`, managing the prepared-statement cache, and executing `RawSql` escape hatches).
- Agreement between the live SQLite schema and the declared Lean `Schema` (verified at startup with `Database.verifyTableSchema`).

## SQLite driver

`LeanquillSqlite` wraps `SQLite.LowLevel` with:

- `Database` (`Std.Mutex`-protected connection) and `Session` (unlocked handle inside `withSession` and `transaction`) for safe sharing across concurrent tasks (such as HTTP handlers).
- Prepared-statement cache keyed by compiled SQL text, reusing statements via `reset` and `clearBindings`. It keeps the 256 most recently used statements per connection.
- Typed execution helpers for `INSERT ... RETURNING`, `ON CONFLICT (...) DO NOTHING`, `ON CONFLICT (...) DO UPDATE SET ...`, `UPDATE ... RETURNING`, `DELETE ... RETURNING`, `CREATE TABLE ... STRICT`, `CREATE INDEX`, and `DROP INDEX`.
- `Database.enableForeignKeys` to enforce declared foreign keys on the connection.
- `Database.verifyTableSchema` to validate existing SQLite tables against `Table` definitions using SQLite metadata. Verification requires `STRICT` via `PRAGMA table_list`. Each declared `UNIQUE` column needs a single-column constraint or an unconditional single-column unique index. Extra unique indexes are allowed.
- `db.withVerifiedTable items fun session => ...` holds the connection lock while checking the table and running the callback. A mismatch prevents the callback from running. Ordinary queries do not inspect the schema automatically.
- `Database.migrateTable` to bring a live table to its declared schema (see [Schema migrations](#schema-migrations)).
- `RawSql` (`execRaw` / `queryRaw`) as an explicit escape hatch outside the compiler proof boundary for SQLite syntax not covered by the builder. The number of parameters must match the SQL text, because SQLite would read a missing one as `NULL`.

## Schema migrations

`db.migrateTable table` compares the live table with its `Table` declaration and runs the difference in one transaction. Running it again on an up-to-date table does nothing. `db.planTableMigration table` returns the same operations without running them.

| Change | Operation | Data |
|---|---|---|
| Table does not exist | `CREATE TABLE` | Nothing to lose |
| New columns at the end, neither `PRIMARY KEY` nor `UNIQUE` | `ADD COLUMN` | Kept. A `NOT NULL` column can only be added to an empty table |
| Column without constraints removed | `DROP COLUMN` | The column is lost |
| Reorder, a constraint or foreign key added or removed, `NOT NULL` relaxed | Rebuild with rows | Kept |
| Constrained column removed, or a column changed to an incompatible nullable column | Rebuild with rows | Those columns are lost |
| No column can be copied, or a new or incompatible column is `NOT NULL` | `DROP TABLE` and `CREATE TABLE` | Every row is lost |

A rebuild creates a temporary table with the declared schema, copies the shared columns with `INSERT INTO ... SELECT`, drops the old table, and renames the temporary one. A renamed column counts as one column removed and one added.

`migrateTable` refuses every change that loses data unless called with `allowDestructive := true`. Any failure rolls back the whole migration, for example when existing rows violate a new `UNIQUE` constraint.

When it replaces a table, `migrateTable` also handles what SQLite would otherwise lose:

- Separately created indexes and triggers on the table are created again. An index on a column that is no longer declared stops the migration: drop the index first.
- With foreign keys enforced, SQLite's `DROP TABLE` would apply `ON DELETE` actions to referencing tables. `migrateTable` suspends enforcement, checks for new violations, and turns enforcement back on. SQLite does not allow this inside a transaction, so replacing a referenced table with `Session.migrateTable` inside `Database.transaction` is an error.
- A view on the table, or a trigger of another table that uses it, makes SQLite reject the rename. Drop it first and create it again afterwards.

SQLite stores `Bool` as `INTEGER`, so a change between `Int64` and `Bool` is not detected. Live tables with other column types, composite keys, multi-column `UNIQUE` constraints, generated columns, `ON UPDATE` actions, or `ON DELETE SET DEFAULT` are reported as errors. Default values, `CHECK` constraints, and separately created indexes are not compared, and a rebuild drops defaults and `CHECK` constraints because a `Schema` cannot declare them.

## PostgreSQL driver

The [postgres](postgres/) Lake package requires PostgreSQL client development files and `pg_config` on PATH. Run `lake -d postgres build` from this checkout. A Lake consumer can require `leanquill_postgres` from the local `postgres/` directory and import `LeanquillPostgres` in a native executable.

This example uses the quickstart's `items` and `Item` to read an existing PostgreSQL table.

```lean4
def loadItems (url : String) : IO (List Item) :=
  LeanquillPostgres.withTransaction url fun session =>
    session.queryAs (fromTable items |>.selectAll)
```

`withConnection` scopes a connection without starting a transaction. `withTransaction` uses a fresh connection, commits on success and rolls back on exceptions. Use the supplied session only inside the callback. `session.run query.toRaw` compiles DDL and writes and returns the command tag and text rows. `session.query` decodes typed rows and `session.queryAs` applies `FromRow`. The driver binds `$1` through `$N` in order with `PQexecParams`, including type information for NULLs. It rejects NUL bytes and out-of-range integer results. Server errors include the SQLSTATE when available.

Run `lake -d postgres test` for offline tests. Setting `DATABASE_URL` also runs temporary-table integration tests on that connection. `make check-postgres` starts its own disposable server and runs both the driver tests and SQL fixtures.

## SQL dialects

Every query type has `compileFor`, for example `query.compileFor .postgres`; `compile` is `compileFor .sqlite`.

| | SQLite | PostgreSQL |
|---|---|---|
| Placeholders | `?1`, `?2` | `$1`, `$2` |
| `Int64`, `String`, `Bool` columns | `INTEGER`, `TEXT`, `INTEGER` | `BIGINT`, `TEXT`, `BOOLEAN` |
| Table suffix | `STRICT` | none |
| Maximum parameters | 32766 | 65535 |
| Compiler proofs | Yes | Yes |
| Emitted SQL tested on a live server | Yes | Yes, in `make check` |
| Execution from Lean | Yes, `LeanquillSqlite` | Yes, `LeanquillPostgres` |

Both drivers check that typed SELECT limits and offsets fit signed 64-bit integers before execution. `LimitOffset.inBounds_iff`, `checkedInt64_exact` and `Schema.storageMatches_iff` specify the bounds, exact conversion and SQLite storage checks.

`parseRenderedExpr dialect sql params` reads the compiler's fully parenthesized expression syntax. It restores contiguous parameter slots, rejects trailing tokens and distinguishes expressions such as `(NOT (TRUE IS NULL))` and `((NOT TRUE) IS NULL)`.

The proofs cover emitted SQL. Database behavior is tested separately. [scripts/check_postgres.sh](scripts/check_postgres.sh) executes compiled statements on a temporary PostgreSQL server and compares the returned rows. It covers representative statements, not every query the builder can produce.

For PostgreSQL migrations, call `planTableMigration` with the current and target schemas, compile each operation with `compileMigrationOpFor .postgres`, and run the statements in one transaction. PostgreSQL refuses to drop a table that other tables reference, and a rebuild does not recreate indexes, triggers, or privileges.

Known differences to handle yourself: `SUM` over `BIGINT` returns `NUMERIC`, `MIN` and `MAX` do not accept `BOOLEAN`, `LIKE` is case-sensitive, identifiers longer than 63 bytes are truncated, and `BIGINT PRIMARY KEY` does not generate values as SQLite's `INTEGER PRIMARY KEY` does.

## Name

**leanquill** combines **Lean** and **Quill**, referencing compile-time SQL query builders and the writing quill used to draft queries.

## Development

Run the verification suite via Nix:

```bash
nix develop --command make check
nix develop --command make audit
nix build
```

- `make check`: validates repository metadata, Lean toolchain alignment, `Leanquill` import isolation, Nix formatting (`treefmt --ci`), `leankeel` hygiene rules, unit and SQLite integration tests (`lake test`), live PostgreSQL checks (`scripts/check_postgres.sh`), axiom audit (`scripts/Audit.lean`), and the README consumer build (`scripts/check_readme.sh`).
- `make audit`: runs the `leanassay` mutation audit (`audit/`) against the core compiler, row codec, and migration planner functions.
