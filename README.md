<p align="center">
  <img src="docs/assets/banner.png" alt="leanquill: Typed SQL query builder and proved SQLite compiler for Lean 4" width="880">
</p>

<h1 align="center">leanquill</h1>

<p align="center"><strong>Typed SQL query builder and proved SQLite compiler for Lean 4</strong></p>

<p align="center">
  <a href="https://github.com/conao3/lean-leanquill/actions/workflows/ci.yml"><img src="https://github.com/conao3/lean-leanquill/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0-blue" alt="Apache 2.0"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.35.0-blue" alt="Lean 4.35.0"></a>
</p>

<p align="center">
  <a href="#try-the-demo">Try the demo</a> |
  <a href="#install">Install</a> |
  <a href="#quickstart">Quickstart</a> |
  <a href="#proved-compiler-guarantees">Proved guarantees</a> |
  <a href="#sqlite-driver">SQLite driver</a> |
  <a href="#name">Name</a> |
  <a href="#development">Development</a> |
  <a href="https://sample.conao3.com/leanquill/">Live demo</a>
</p>

Hand-written SQL strings drift from table definitions: misspelled column names silently turn into string literals under SQLite's double-quote quirk, `LEFT JOIN` columns produce unexpected `NULL` values at runtime, and parameter slots fall out of sync with bound values. `leanquill` checks table schemas, column types (`Int64`, `String`, `Bool`), nullability, and `LEFT JOIN` null lifting at compile time. It compiles queries to parameterized SQLite `STRICT` SQL with Lean 4 proofs over SQL emission, parameter binding, and row encoding/decoding, then executes them through [leansqlite](https://github.com/leanprover/leansqlite).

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
```

## Install

Use Lean `v4.35.0`. Add `leanquill` to `lakefile.toml` and run `lake update`:

```toml
[[require]]
name = "leanquill"
git = "https://github.com/conao3/lean-leanquill"
rev = "v0.1.0"
```

The package exports 2 `lean_lib` targets:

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

structure Item where
  id : Int64
  sku : String
  name : String
  quantity : Int64
  deriving DecidableEq, Repr

instance : FromRow Item (Schema.stripConstraints itemsSchema) where
  fromRow := fun (id, sku, name, quantity, ()) => .ok { id, sku, name, quantity }

def runExample : IO Item := do
  let db ← Database.openMemory
  db.createTable (createTable items (ifNotExists := true))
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
  match found with
  | some item => return item
  | none => throw (.userError "Inserted item not found")
```

## Proved compiler guarantees

`Leanquill` uses a 2-layer compiler: the typed frontend (`Expr`, `SelectBuilder`, `InsertBuilder`, `UpdateBuilder`, `DeleteQuery`, `CreateTableQuery`) lowers to a first-order unindexed AST (`RawStmt`), which compiles through `emitStmt`, `assignSlots`, and `renderPieces` into `CompiledSql`.

The pure core proves the following universal theorems over all valid inputs:

| Theorem | Statement summary |
|---|---|
| `lexPieces_renderPieces` | An independent SQL lexer recovers the exact `SqlPiece` list from `renderPieces`, ruling out token merging (`?1` + `0`) and identifier delimiter escapes. |
| `renderPieces_no_nul` | Rendered SQL from valid pieces never contains a NUL byte (`\x00`). |
| `unquoteIdent_quoteIdent` | Double-quoted SQL identifier escaping round-trips for every string; `quoteIdent_injective` follows directly. |
| `parseStmt_emitStmt` | An independent recursive-descent parser accepting only table-qualified `"alias"."col"` references in expressions recovers every valid `RawStmt` from `emitStmt`, with `CREATE TABLE` `Bool` columns normalized to SQLite `INTEGER`. |
| `compileRaw_erase_sql` | Replacing every bound parameter value with a fixed sentinel leaves the emitted SQL text unchanged, justifying statement caching keyed by `sql`. |
| `assignSlots_slots_numbered` | Parameter placeholders are numbered contiguously `?1, ?2, ..., ?N` with no gaps (preventing SQLite's silent `NULL` binding on skipped slot numbers). |
| `compileRaw_params` | Emitted `params` match `collectStmtParams` in exact left-to-right SQL order. |
| `compileRaw_isOk_iff` | `compileRaw` succeeds if and only if the statement is structurally valid and has at most 32766 parameters (`maxSqliteParams`). |
| `decodeRow_encodeRow` and `decodeRow_map_encodeRow` | `decodeRow` inverts `encodeRow` and accepts a runtime value list if and only if it matches the schema's arity, types, and `NOT NULL` constraints. |
| `selectQuery_check_ok` | Every typed `SelectQuery` passes the independent `checkRawSelect` checker with the exact output `Schema`. |

### Trusted computing base

These components sit outside the Lean proofs and are covered by integration tests in [TestMain.lean](TestMain.lean):

- SQLite 3.51.1's SQL parser, query executor, and `STRICT` table enforcement bundled in `leanprover/leansqlite`.
- `SQLite.LowLevel` C FFI bindings (1-based parameter binding and 0-based column reads).
- `LeanquillSqlite` runtime layer (rejecting NUL bytes in `TEXT` parameters, mapping `Bool` to `INTEGER` `0`/`1`, managing the prepared-statement cache, and executing `RawSql` escape hatches).
- Agreement between the live SQLite schema and the declared Lean `Schema` (verified at startup with `Database.verifyTableSchema` via `PRAGMA table_info`).

## SQLite driver

`LeanquillSqlite` wraps `SQLite.LowLevel` with:

- `Database` (`Std.Mutex`-protected connection) and `Session` (unlocked handle inside `withSession` and `transaction`) for safe sharing across concurrent tasks (such as HTTP handlers).
- Prepared-statement cache keyed by compiled SQL text, reusing statements via `reset` and `clearBindings`.
- Typed execution helpers for `INSERT ... RETURNING`, `ON CONFLICT (...) DO NOTHING`, `ON CONFLICT (...) DO UPDATE SET ...`, `UPDATE ... RETURNING`, `DELETE ... RETURNING`, and `CREATE TABLE ... STRICT`.
- `Database.verifyTableSchema` to validate existing SQLite tables against `Table` definitions using `PRAGMA table_info`.
- `RawSql` (`execRaw` / `queryRaw`) as an explicit escape hatch outside the compiler proof boundary for SQLite syntax not covered by the builder.

## Name

**leanquill** combines **Lean** and **Quill**, referencing compile-time SQL query builders and the writing quill used to draft queries.

## Development

Run the verification suite via Nix:

```bash
nix develop --command make check
nix develop --command make audit
nix build
```

- `make check`: validates repository metadata, Lean toolchain alignment, `Leanquill` import isolation, Nix formatting (`treefmt --ci`), `leankeel` hygiene rules, unit and SQLite integration tests (`lake test`), axiom audit (`scripts/Audit.lean`), and the README consumer build (`scripts/check_readme.sh`).
- `make audit`: runs the `leanassay` mutation audit (`audit/`) against the core compiler and row codec functions.
