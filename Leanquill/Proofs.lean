import Leanquill.Query
import Leanquill.LexProof
import Leanquill.Parse

namespace Leanquill

/-! ## Top-level compiler soundness theorems and non-vacuity witnesses -/

/-- Every typed `SelectQuery` lowers to a `RawSelect` that passes the independent type checker
with the exact output `Schema`. -/
theorem selectQuery_check_ok {sc : Scope} {out : Schema} (q : SelectQuery sc out) :
    checkRawSelect sc q.raw = .ok out :=
  q.rawChecked

/-- Every typed `SelectQuery` preserves output column names in exact schema order. -/
theorem selectQuery_proj_names {sc : Scope} {out : Schema} (q : SelectQuery sc out) :
    q.raw.projections.map (·.alias) = out.map (·.name) :=
  q.projNamesEq

/-- Every typed `SelectQuery` compiles cleanly in dialect `d` exactly when its parameter count
fits within the dialect's limit. -/
theorem selectQuery_compileFor_isOk (d : Dialect) {sc : Scope} {out : Schema}
    (q : SelectQuery sc out) :
    (q.compileFor d).isOk = true ↔ (collectSelectParams q.raw).length ≤ d.maxParams := by
  have h := compileRawFor_isOk_iff d (.select q.raw)
  simpa [SelectQuery.compileFor, SelectQuery.toRaw, validRawStmt, q.rawValid, collectStmtParams] using h

/-- Every typed `SelectQuery` compiles cleanly whenever its parameter count fits within SQLite's limit. -/
theorem selectQuery_compile_isOk {sc : Scope} {out : Schema} (q : SelectQuery sc out) :
    q.compile.isOk = true ↔ (collectSelectParams q.raw).length ≤ maxSqliteParams :=
  selectQuery_compileFor_isOk .sqlite q

/-! ## Non-vacuity witnesses

Demonstrate that the core theorem preconditions are satisfiable on realistic SQLite queries
(including `LEFT JOIN` null lifting, `INSERT ... RETURNING`, and `ON CONFLICT DO UPDATE`). -/
section NonVacuityExamples

open scoped Leanquill.Syntax

private abbrev exItems : Schema :=
  [ .int "id" .primaryKey
  , .text "sku" .unique
  , .text "name"
  , .int "quantity"
  ]

private abbrev exNotes : Schema :=
  [ .int "id" .primaryKey
  , .int "item_id"
  , .nullText "body"
  ]

private def exItemsTable : Table "items" exItems := {}
private def exNotesTable : Table "notes" exNotes := {}

private def exLeftJoinQuery :=
  fromTable exItemsTable
    |>.leftJoin exNotesTable (fun r => r.col "items" "id" ==. r.col "notes" "item_id")
    |>.where' (fun r => r.col "items" "name" like. "%tea%")
    |>.orderBy (fun r => r.col "items" "id") .asc
    |>.limit 10
    |>.select (fun r =>
      .cons "id" (r.col "items" "id")
        (.cons "name" (r.col "items" "name")
          (.single "body" (r.col "notes" "body"))))

example : validRawStmt exLeftJoinQuery.toRaw = true := by decide

example : parseStmt (emitStmt exLeftJoinQuery.toRaw) = some exLeftJoinQuery.toRaw :=
  parseStmt_emitStmt exLeftJoinQuery.toRaw (by decide)

private def exGroupQuery (minTotal : Int64) :=
  fromTable exItemsTable
    |>.where' (fun r => r.col "items" "quantity" >. (0 : Int64))
    |>.groupBy (fun r => r.col "items" "name")
    |>.having (fun r => (AggExpr.sum (r.col "items" "quantity")).gev minTotal)
    |>.orderByAgg (fun _ => .countAll) .desc
    |>.selectAgg (fun r =>
      .cons "name" (.expr (r.col "items" "name"))
        (.cons "n" .countAll
          (.single "total" (.sum (r.col "items" "quantity")))))

example : validRawStmt (exGroupQuery 5).toRaw = true := by decide

example (d : Dialect) :
    parseStmtFor d (emitStmtFor d (exGroupQuery 5).toRaw) = some (exGroupQuery 5).toRaw :=
  parseStmtFor_emitStmtFor d (exGroupQuery 5).toRaw (by decide)

private def exInsertUpsert :=
  insertInto exItemsTable
    |>.col "sku" "TEA-01"
    |>.col "name" "Sencha"
    |>.col "quantity" (12 : Int64)
    |>.onConflictDoUpdate ["sku"] (fun u => u.set "quantity" (20 : Int64))
    |>.returningAll

example : validRawStmt exInsertUpsert.toRaw = true := by decide

example : parseStmt (emitStmt exInsertUpsert.toRaw) = some exInsertUpsert.toRaw :=
  parseStmt_emitStmt exInsertUpsert.toRaw (by decide)

end NonVacuityExamples

end Leanquill
