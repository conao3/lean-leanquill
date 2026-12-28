<p align="center">
  <img src="docs/assets/banner.png" alt="leanquill: Typed SQL query builder and proved SQLite compiler for Lean 4" width="880">
</p>

<h1 align="center">leanquill</h1>

<p align="center"><strong>Typed SQL query builder and proved SQLite compiler for Lean 4</strong></p>

<p align="center">
  <a href="https://github.com/conao3/lean-leanquill/releases"><img src="https://img.shields.io/github/v/release/conao3/lean-leanquill" alt="Release"></a>
  <a href="https://github.com/conao3/lean-leanquill/actions/workflows/ci.yml"><img src="https://github.com/conao3/lean-leanquill/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0-blue" alt="Apache 2.0"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.37.1-blue" alt="Lean 4.37.1"></a>
  <a href="https://github.com/conao3/lean-leanquill/stargazers"><img src="https://img.shields.io/github/stars/conao3/lean-leanquill?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="#quick-start">Quick start</a> |
  <a href="#install-and-example">Example</a> |
  <a href="#key-capabilities">Capabilities</a> |
  <a href="#documentation">Docs</a> |
  <a href="#development">Development</a> |
  <a href="https://sample.conao3.com/leanquill/">Live demo</a>
</p>

Hand-written SQL strings drift from table schemas: misspelled double-quoted columns silently become string literals in SQLite, `LEFT JOIN` columns yield unexpected `NULL`s at runtime, and parameter slots fall out of sync. `leanquill` type-checks table schemas, column types (`Int64`, `String`, `Bool`), nullability, and `LEFT JOIN` null lifting at compile time, compiles queries with Lean 4 proofs over SQL emission and parameter binding, and runs them against SQLite `STRICT` tables via [leansqlite](https://github.com/leanprover/leansqlite) (or PostgreSQL via `LeanquillPostgres`).

Try the browser SQL compiler demo at [sample.conao3.com/leanquill](https://sample.conao3.com/leanquill/).

## Quick start

Run the end-to-end SQLite demo with one command:

```bash
nix run github:conao3/lean-leanquill
```

**Before:** untyped SQL with a misspelled column `"nmae"` silently returns the literal `"nmae"` for every row in SQLite:

```text
SELECT "nmae" FROM "items"   -- compiles without error, returns "nmae" on every row
```

**After:** `leanquill` rejects unknown columns at compile time, qualifies every column as `"alias"."col"`, binds values as `?1..?N` (or `$1..$N` in PostgreSQL), and decodes rows into typed Lean structures:

```text
sql:    SELECT "items"."id" AS "id", "items"."name" AS "name", "notes"."body" AS "body"
        FROM "items" AS "items" LEFT JOIN "notes" AS "notes" ON ("items"."id" = "notes"."item_id")
        WHERE ("items"."name" = ?1) ORDER BY "items"."id" ASC LIMIT 10
params: [{ sqlType := { prim := text, nullable := false }, value := text "Matcha" }]
rows:   [{ id := 2, name := "Matcha", body := none }]
```

## Install and example

Use Lean `v4.37.1` and add `leanquill` to `lakefile.toml` (exports pure `Leanquill` with zero external deps and `LeanquillSqlite`):

```toml
[[require]]
name = "leanquill"
git = "https://github.com/conao3/lean-leanquill"
rev = "v0.3.0"
```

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

## Key capabilities

- **16 universal compiler & migration theorems**: Proves SQL lex/parse round-trips (`lexPiecesWith_renderPiecesWith`, `parseStmtFor_emitStmtFor`), NUL-free output, contiguous `?1..N` / `$1..N` parameter numbering, SQL-keyed statement caching (`compileRawFor_erase_sql`), row codec round-trips (`decodeRow_encodeRow`), and nondestructive migration planning.
- **Typed joins, aggregates & `quill_row`**: Compile-time checks for `LEFT JOIN` nullability, `GROUP BY`/`HAVING` aggregate scoping, foreign keys, indexes, and lawful `FromRow`/`ToRow` derivation.
- **SQLite & PostgreSQL drivers**: `LeanquillSqlite` adds a `Std.Mutex` `Database`, 256-entry prepared-statement cache, live schema verification (`verifyTableSchema`), and transactional `migrateTable`; `postgres/` provides `LeanquillPostgres` over libpq.

## Documentation

- [Reference guide](docs/reference.md): Full theorem table, trusted computing base, SQLite & PostgreSQL drivers, schema migration matrix, dialects, and foreign-key/aggregate rules.

## Development

```bash
nix develop --command make check   # metadata, toolchain, treefmt, leankeel, SQLite & live Postgres tests, axiom audit, README check
nix develop --command make audit   # leanassay mutation audit
nix build                          # isolated Nix build
```

## License

[Apache-2.0](LICENSE)
