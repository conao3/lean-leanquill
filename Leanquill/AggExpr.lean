import Leanquill.Expr

namespace Leanquill

/-- Typed expression that may contain aggregate function calls, used in `HAVING`, aggregate
projections, and aggregate `ORDER BY`. `WHERE`, `ON`, and `GROUP BY` accept only `Expr`, and
aggregate arguments are `Expr`, so misplaced and nested aggregates are unrepresentable.

`COUNT` is never `NULL`; `SUM`, `MIN`, and `MAX` are nullable because SQL returns `NULL` for a
group without non-null input. -/
inductive AggExpr (sc : Scope) : SqlType → Type where
  | expr {t : SqlType} : Expr sc t → AggExpr sc t
  | countAll : AggExpr sc .int
  | count {t : SqlType} : Expr sc t → AggExpr sc .int
  | sum {a : Bool} : Expr sc ⟨.int, a⟩ → AggExpr sc .nullableInt
  | min {p : SqlPrim} {a : Bool} : Expr sc ⟨p, a⟩ → AggExpr sc ⟨p, true⟩
  | max {p : SqlPrim} {a : Bool} : Expr sc ⟨p, a⟩ → AggExpr sc ⟨p, true⟩
  | eq {p : SqlPrim} {a b : Bool} : AggExpr sc ⟨p, a⟩ → AggExpr sc ⟨p, b⟩ → AggExpr sc ⟨.bool, a || b⟩
  | ne {p : SqlPrim} {a b : Bool} : AggExpr sc ⟨p, a⟩ → AggExpr sc ⟨p, b⟩ → AggExpr sc ⟨.bool, a || b⟩
  | lt {p : SqlPrim} {a b : Bool} : AggExpr sc ⟨p, a⟩ → AggExpr sc ⟨p, b⟩ → AggExpr sc ⟨.bool, a || b⟩
  | le {p : SqlPrim} {a b : Bool} : AggExpr sc ⟨p, a⟩ → AggExpr sc ⟨p, b⟩ → AggExpr sc ⟨.bool, a || b⟩
  | gt {p : SqlPrim} {a b : Bool} : AggExpr sc ⟨p, a⟩ → AggExpr sc ⟨p, b⟩ → AggExpr sc ⟨.bool, a || b⟩
  | ge {p : SqlPrim} {a b : Bool} : AggExpr sc ⟨p, a⟩ → AggExpr sc ⟨p, b⟩ → AggExpr sc ⟨.bool, a || b⟩
  | and {a b : Bool} : AggExpr sc ⟨.bool, a⟩ → AggExpr sc ⟨.bool, b⟩ → AggExpr sc ⟨.bool, a || b⟩
  | or {a b : Bool} : AggExpr sc ⟨.bool, a⟩ → AggExpr sc ⟨.bool, b⟩ → AggExpr sc ⟨.bool, a || b⟩
  | not {a : Bool} : AggExpr sc ⟨.bool, a⟩ → AggExpr sc ⟨.bool, a⟩
  | add {a b : Bool} : AggExpr sc ⟨.int, a⟩ → AggExpr sc ⟨.int, b⟩ → AggExpr sc ⟨.int, a || b⟩
  | sub {a b : Bool} : AggExpr sc ⟨.int, a⟩ → AggExpr sc ⟨.int, b⟩ → AggExpr sc ⟨.int, a || b⟩
  | mul {a b : Bool} : AggExpr sc ⟨.int, a⟩ → AggExpr sc ⟨.int, b⟩ → AggExpr sc ⟨.int, a || b⟩
  | isNull {t : SqlType} : AggExpr sc t → AggExpr sc ⟨.bool, false⟩
  | isNotNull {t : SqlType} : AggExpr sc t → AggExpr sc ⟨.bool, false⟩
  | coalesce {p : SqlPrim} {a b : Bool} :
      AggExpr sc ⟨p, a⟩ → AggExpr sc ⟨p, b⟩ → AggExpr sc ⟨p, a && b⟩

/-- Convert a literal, `Expr`, or `AggExpr` on the right-hand side of an aggregate operator. -/
class AggOperand (sc : Scope) (α : Type) (p : SqlPrim) (nb : outParam Bool) where
  toAggExpr : α → AggExpr sc ⟨p, nb⟩

instance {sc : Scope} {p : SqlPrim} {nb : Bool} : AggOperand sc (AggExpr sc ⟨p, nb⟩) p nb where
  toAggExpr := id

instance {sc : Scope} {α : Type} {p : SqlPrim} {nb : Bool} [Operand sc α p nb] :
    AggOperand sc α p nb where
  toAggExpr v := .expr (Operand.toExpr v)

namespace AggExpr

def eqv {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : AggExpr sc ⟨p, a⟩) (r : β) [AggOperand sc β p b] : AggExpr sc ⟨.bool, a || b⟩ :=
  .eq l (AggOperand.toAggExpr r)

def nev {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : AggExpr sc ⟨p, a⟩) (r : β) [AggOperand sc β p b] : AggExpr sc ⟨.bool, a || b⟩ :=
  .ne l (AggOperand.toAggExpr r)

def ltv {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : AggExpr sc ⟨p, a⟩) (r : β) [AggOperand sc β p b] : AggExpr sc ⟨.bool, a || b⟩ :=
  .lt l (AggOperand.toAggExpr r)

def lev {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : AggExpr sc ⟨p, a⟩) (r : β) [AggOperand sc β p b] : AggExpr sc ⟨.bool, a || b⟩ :=
  .le l (AggOperand.toAggExpr r)

def gtv {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : AggExpr sc ⟨p, a⟩) (r : β) [AggOperand sc β p b] : AggExpr sc ⟨.bool, a || b⟩ :=
  .gt l (AggOperand.toAggExpr r)

def gev {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : AggExpr sc ⟨p, a⟩) (r : β) [AggOperand sc β p b] : AggExpr sc ⟨.bool, a || b⟩ :=
  .ge l (AggOperand.toAggExpr r)

/-- `COALESCE(l, r)`, for example `(AggExpr.sum e).coalescev (0 : Int64)` for a total that is
never `NULL`. -/
def coalescev {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : AggExpr sc ⟨p, a⟩) (r : β) [AggOperand sc β p b] : AggExpr sc ⟨p, a && b⟩ :=
  .coalesce l (AggOperand.toAggExpr r)

end AggExpr

/-! ## Lowering to type-erased `RawExpr` and soundness proof -/

/-- Scalar expressions never lower to aggregate calls. -/
theorem lowerExpr_hasAgg {sc : Scope} {t : SqlType} (e : Expr sc t) :
    (lowerExpr e).hasAgg = false := by
  induction e with
  | col _ _ => rfl
  | param _ => rfl
  | boolLit _ => rfl
  | not _ ih => simpa [lowerExpr, RawExpr.hasAgg] using ih
  | isNull _ ih => simpa [lowerExpr, RawExpr.hasAgg] using ih
  | isNotNull _ ih => simpa [lowerExpr, RawExpr.hasAgg] using ih
  | inList _ _ _ ih => simpa [lowerExpr, RawExpr.hasAgg] using ih
  | _ _ _ ihl ihr => simp [lowerExpr, RawExpr.hasAgg, ihl, ihr]

def lowerAggExpr {sc : Scope} {t : SqlType} : AggExpr sc t → RawExpr
  | .expr e => lowerExpr e
  | .countAll => .countAll
  | .count e => .agg .count (lowerExpr e)
  | .sum e => .agg .sum (lowerExpr e)
  | .min e => .agg .min (lowerExpr e)
  | .max e => .agg .max (lowerExpr e)
  | .eq l r => .bin .eq (lowerAggExpr l) (lowerAggExpr r)
  | .ne l r => .bin .ne (lowerAggExpr l) (lowerAggExpr r)
  | .lt l r => .bin .lt (lowerAggExpr l) (lowerAggExpr r)
  | .le l r => .bin .le (lowerAggExpr l) (lowerAggExpr r)
  | .gt l r => .bin .gt (lowerAggExpr l) (lowerAggExpr r)
  | .ge l r => .bin .ge (lowerAggExpr l) (lowerAggExpr r)
  | .and l r => .bin .and (lowerAggExpr l) (lowerAggExpr r)
  | .or l r => .bin .or (lowerAggExpr l) (lowerAggExpr r)
  | .not e => .not (lowerAggExpr e)
  | .add l r => .bin .add (lowerAggExpr l) (lowerAggExpr r)
  | .sub l r => .bin .sub (lowerAggExpr l) (lowerAggExpr r)
  | .mul l r => .bin .mul (lowerAggExpr l) (lowerAggExpr r)
  | .isNull e => .isNull (lowerAggExpr e)
  | .isNotNull e => .isNotNull (lowerAggExpr e)
  | .coalesce l r => .coalesce (lowerAggExpr l) (lowerAggExpr r)

/-- The independent checker infers exactly the static type of every `AggExpr`. -/
theorem lowerAggExpr_check {sc : Scope} {t : SqlType} (e : AggExpr sc t)
    (hwf : Scope.wellFormed sc = true) :
    checkRawExpr sc (lowerAggExpr e) = .ok t := by
  induction e with
  | expr e => exact lowerExpr_check e hwf
  | countAll => rfl
  | count e =>
    simp [lowerAggExpr, checkRawExpr, checkAggArg, lowerExpr_check e hwf, lowerExpr_hasAgg, bind, Except.bind]
  | sum e =>
    simp [lowerAggExpr, checkRawExpr, checkAggArg, lowerExpr_check e hwf, lowerExpr_hasAgg, bind, Except.bind]
  | min e =>
    simp [lowerAggExpr, checkRawExpr, checkAggArg, lowerExpr_check e hwf, lowerExpr_hasAgg, bind, Except.bind]
  | max e =>
    simp [lowerAggExpr, checkRawExpr, checkAggArg, lowerExpr_check e hwf, lowerExpr_hasAgg, bind, Except.bind]
  | not _ ih => simp [lowerAggExpr, checkRawExpr, ih, bind, Except.bind]
  | isNull _ ih => simp [lowerAggExpr, checkRawExpr, ih, bind, Except.bind]
  | isNotNull _ ih => simp [lowerAggExpr, checkRawExpr, ih, bind, Except.bind]
  | _ _ _ ihl ihr => simp [lowerAggExpr, checkRawExpr, ihl, ihr, bind, Except.bind]

end Leanquill
