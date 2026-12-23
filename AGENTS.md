# AGENTS.md

`conao3/lean-leanquill` (`leanquill`, Lean modules `Leanquill` and `LeanquillSqlite`) is a typed SQLite query builder and proved SQL compiler for Lean 4 (`v4.35.0`).

## Repository Layout and Boundaries

- `Leanquill` (`Leanquill.lean`, `Leanquill/`): pure Lean 4 core (`Init` and `Std` only; no `SQLite` or `Lean` compiler imports). Contains the typed query builder, type-erased raw AST, SQL token emitter, lexical/syntactic round-trip parsers, row codec, and kernel-checked theorems.
- `LeanquillSqlite` (`LeanquillSqlite.lean`, `LeanquillSqlite/`): SQLite execution driver importing only `Leanquill` and `SQLite.LowLevel` from `leanprover/leansqlite` (`v4.35.0`, commit `4ed2f27ecf81792abc8ff848670ac4356d0c4794`). Provides `Std.Mutex`-protected `Database`, `Session`, prepared-statement caching, transactions, NUL-byte rejection, storage-class normalization, `PRAGMA table_info` schema verification, and the explicit `RawSql` escape hatch.
- `Main.lean` (`leanquill-demo`): runnable end-to-end demo executed by `nix run`.
- `TestMain.lean` (`leanquill_test`): unit tests and real in-memory SQLite integration tests executed by `lake test`.
- `scripts/Audit.lean`: axiom audit verifying every `Leanquill` and `LeanquillSqlite` declaration depends only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `audit/`: independent Lake package using `leanassay` (`44daed079a085b56736f7193c6f2d856b3c6d05e`) with `set_option assay.failOnHole true`.
- This repository stays library-only. Interactive browser demos live in `conao3/sample` (`demos/leanquill/`).

## Verification Commands

Run inside `nix develop`:

- `make check`: runs `check-stack`, `check-toolchain`, `check-imports`, `format-check` (`treefmt --ci`), `keel` (`leankeel` with 6 deny rules), `lake test`, `scripts/Audit.lean`, and `scripts/check_readme.sh`.
- `make audit`: runs `lake -d audit build --wfail` (`leanassay` mutation audit). Keep separate from `make check` and CI.
- `nix build`: builds the offline derivation (`packages.default`) and runs `lake test`.
- `nix run`: executes `leanquill-demo` against an in-memory SQLite database.

## Proved Guarantees and Mutation Audit Scope

### Proved Theorems (`Leanquill`)

- Lexical round-trip and NUL freedom: `lexPieces_renderPieces`, `renderPieces_injective`, `renderPieces_no_nul`, `unquoteIdent_quoteIdent`, `quoteIdent_injective`.
- Syntactic parse-back round-trip: `parseStmt_emitStmt` (independent parser requiring qualified `"alias"."col"` references in expressions).
- Parameter non-interference: `compileRaw_erase_sql` (justifies statement caching keyed by `sql`).
- Slot numbering and parameter alignment: `assignSlots_slots_numbered` (`1..N` contiguous `?n` slots), `assignSlots_params`, `compileRaw_params`, `compileRaw_isOk_iff` (enforcing `maxSqliteParams = 32766`).
- Row codec soundness: `decodeRow_encodeRow`, `decodeRow_map_encodeRow`, `decodeRow_rejects_null_notNull`.
- Typed-to-raw soundness: `lowerExpr_check`, `selectQuery_check_ok`, `selectQuery_proj_names`.
- Identifier validity equivalence: `validIdent_iff`.

### Mutation Audit Scope (`audit/`)

- Audited with `leanassay` (`0` holes): `validIdent`, `quoteIdent`, `assignSlots`, `renderPieces`, `encodeRow`, `decodeRow`, `emitExpr`, `emitStmt`, `compileRawWithLimit` (which `compileRaw` specializes at `maxSqliteParams`).
- Outside `leanassay` scope: typed front-end builders (`Expr`, `SelectBuilder`, `InsertBuilder`, `UpdateBuilder`, `DeleteQuery`, `CreateTableQuery`) and `lowerExpr`/`lowerProjection`. Indexed dependent ASTs require custom proof-carrying generators; instead, `SelectQuery` carries a kernel proof of `checkRawSelect sc raw = .ok out` and `validRawSelect raw = true`, and `LeanquillSqlite` is covered by end-to-end SQLite integration tests in `TestMain.lean`.

## Trusted Computing Base (Outside Proofs)

- SQLite 3.51.1 parser, query planner, and `STRICT` table enforcement bundled in `leanprover/leansqlite`.
- `SQLite.LowLevel` C bindings (`1`-based parameter binding, `0`-based column reads).
- `LeanquillSqlite` runtime checks (NUL rejection in `TEXT` bindings, `INTEGER` `0`/`1` boolean normalization, statement cache lifecycle, `RawSql` escape hatch).
- Agreement between the live SQLite schema and the declared Lean `Schema` (checked at runtime via `verifyTableSchema`).

## Conventions

- Default branch is `master`. All code, comments, tests, commit messages, and documentation are in English.
- Keep `lean-toolchain`, `audit/lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, and `flake.nix` (`leansqlite` rev) synchronized.
- Keep `.github/workflows/ci.yml` and `.github/workflows/actions.lock` synchronized using `gh actions-lock`.
