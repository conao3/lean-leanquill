import Leanquill.Raw
import Leanquill.Row

namespace Leanquill

/-- First-order typed SQL expression indexed by `Scope` and `SqlType`. -/
inductive Expr (sc : Scope) : SqlType → Type where
  | col (tableAlias colName : String) {t : SqlType} [HasScopedCol sc tableAlias colName t] : Expr sc t
  | param {t : SqlType} (v : ValueOf t) : Expr sc t
  | eq {p : SqlPrim} {a b : Bool} : Expr sc ⟨p, a⟩ → Expr sc ⟨p, b⟩ → Expr sc ⟨.bool, a || b⟩
  | ne {p : SqlPrim} {a b : Bool} : Expr sc ⟨p, a⟩ → Expr sc ⟨p, b⟩ → Expr sc ⟨.bool, a || b⟩
  | lt {p : SqlPrim} {a b : Bool} : Expr sc ⟨p, a⟩ → Expr sc ⟨p, b⟩ → Expr sc ⟨.bool, a || b⟩
  | le {p : SqlPrim} {a b : Bool} : Expr sc ⟨p, a⟩ → Expr sc ⟨p, b⟩ → Expr sc ⟨.bool, a || b⟩
  | gt {p : SqlPrim} {a b : Bool} : Expr sc ⟨p, a⟩ → Expr sc ⟨p, b⟩ → Expr sc ⟨.bool, a || b⟩
  | ge {p : SqlPrim} {a b : Bool} : Expr sc ⟨p, a⟩ → Expr sc ⟨p, b⟩ → Expr sc ⟨.bool, a || b⟩
  | and {a b : Bool} : Expr sc ⟨.bool, a⟩ → Expr sc ⟨.bool, b⟩ → Expr sc ⟨.bool, a || b⟩
  | or {a b : Bool} : Expr sc ⟨.bool, a⟩ → Expr sc ⟨.bool, b⟩ → Expr sc ⟨.bool, a || b⟩
  | not {a : Bool} : Expr sc ⟨.bool, a⟩ → Expr sc ⟨.bool, a⟩
  | add {a b : Bool} : Expr sc ⟨.int, a⟩ → Expr sc ⟨.int, b⟩ → Expr sc ⟨.int, a || b⟩
  | sub {a b : Bool} : Expr sc ⟨.int, a⟩ → Expr sc ⟨.int, b⟩ → Expr sc ⟨.int, a || b⟩
  | mul {a b : Bool} : Expr sc ⟨.int, a⟩ → Expr sc ⟨.int, b⟩ → Expr sc ⟨.int, a || b⟩
  | like {a b : Bool} : Expr sc ⟨.text, a⟩ → Expr sc ⟨.text, b⟩ → Expr sc ⟨.bool, a || b⟩
  | isNull {t : SqlType} : Expr sc t → Expr sc ⟨.bool, false⟩
  | isNotNull {t : SqlType} : Expr sc t → Expr sc ⟨.bool, false⟩
  | coalesce {p : SqlPrim} {a b : Bool} :
      Expr sc ⟨p, a⟩ → Expr sc ⟨p, b⟩ → Expr sc ⟨p, a && b⟩
  | inList {p : SqlPrim} {a : Bool} :
      Expr sc ⟨p, a⟩ → ValueOf ⟨p, false⟩ → List (ValueOf ⟨p, false⟩) → Expr sc ⟨.bool, a⟩
  | boolLit (b : Bool) : Expr sc ⟨.bool, false⟩

/-- Scope-carrying handle passed to query builder callbacks.
Immediately applied during query construction so the AST stays first-order. -/
structure Ref (sc : Scope) : Type where
  mk ::

/-- Look up a qualified column `(alias, name)` from a scope handle `Ref sc`. -/
def Ref.col {sc : Scope} (_ : Ref sc) (tableAlias colName : String) {t : SqlType}
    [HasScopedCol sc tableAlias colName t] : Expr sc t :=
  .col tableAlias colName

/-- Convert a literal or expression on the right-hand side of a comparison or arithmetic operator. -/
class Operand (sc : Scope) (α : Type) (p : SqlPrim) (nb : outParam Bool) where
  toExpr : α → Expr sc ⟨p, nb⟩

instance {sc : Scope} {p : SqlPrim} {nb : Bool} : Operand sc (Expr sc ⟨p, nb⟩) p nb where
  toExpr := id

instance {sc : Scope} : Operand sc String .text false where
  toExpr s := .param (t := .text) s

instance {sc : Scope} : Operand sc Int64 .int false where
  toExpr n := .param (t := .int) n

instance {sc : Scope} : Operand sc Nat .int false where
  toExpr n := .param (t := .int) (Int64.ofNat n)

instance {sc : Scope} : Operand sc Bool .bool false where
  toExpr b := .param (t := .bool) b

instance {sc : Scope} : Operand sc (Option String) .text true where
  toExpr s := .param (t := .nullableText) s

instance {sc : Scope} : Operand sc (Option Int64) .int true where
  toExpr n := .param (t := .nullableInt) n

instance {sc : Scope} : Operand sc (Option Bool) .bool true where
  toExpr b := .param (t := .nullableBool) b

namespace Expr

def val {sc : Scope} {t : SqlType} (v : ValueOf t) : Expr sc t := .param v

def eqv {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : Expr sc ⟨p, a⟩) (r : β) [Operand sc β p b] : Expr sc ⟨.bool, a || b⟩ :=
  .eq l (Operand.toExpr r)

def nev {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : Expr sc ⟨p, a⟩) (r : β) [Operand sc β p b] : Expr sc ⟨.bool, a || b⟩ :=
  .ne l (Operand.toExpr r)

def ltv {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : Expr sc ⟨p, a⟩) (r : β) [Operand sc β p b] : Expr sc ⟨.bool, a || b⟩ :=
  .lt l (Operand.toExpr r)

def lev {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : Expr sc ⟨p, a⟩) (r : β) [Operand sc β p b] : Expr sc ⟨.bool, a || b⟩ :=
  .le l (Operand.toExpr r)

def gtv {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : Expr sc ⟨p, a⟩) (r : β) [Operand sc β p b] : Expr sc ⟨.bool, a || b⟩ :=
  .gt l (Operand.toExpr r)

def gev {sc : Scope} {p : SqlPrim} {a b : Bool} {β : Type}
    (l : Expr sc ⟨p, a⟩) (r : β) [Operand sc β p b] : Expr sc ⟨.bool, a || b⟩ :=
  .ge l (Operand.toExpr r)

def addv {sc : Scope} {a b : Bool} {β : Type}
    (l : Expr sc ⟨.int, a⟩) (r : β) [Operand sc β .int b] : Expr sc ⟨.int, a || b⟩ :=
  .add l (Operand.toExpr r)

def subv {sc : Scope} {a b : Bool} {β : Type}
    (l : Expr sc ⟨.int, a⟩) (r : β) [Operand sc β .int b] : Expr sc ⟨.int, a || b⟩ :=
  .sub l (Operand.toExpr r)

def mulv {sc : Scope} {a b : Bool} {β : Type}
    (l : Expr sc ⟨.int, a⟩) (r : β) [Operand sc β .int b] : Expr sc ⟨.int, a || b⟩ :=
  .mul l (Operand.toExpr r)

def likev {sc : Scope} {a b : Bool} {β : Type}
    (l : Expr sc ⟨.text, a⟩) (r : β) [Operand sc β .text b] : Expr sc ⟨.bool, a || b⟩ :=
  .like l (Operand.toExpr r)

/-- Safe list membership for non-null expressions: empty list lowers directly to `FALSE`. -/
def inListOf {sc : Scope} {p : SqlPrim}
    (e : Expr sc ⟨p, false⟩) : List (ValueOf ⟨p, false⟩) → Expr sc ⟨.bool, false⟩
  | [] => .boolLit false
  | hd :: tl => .inList e hd tl

end Expr

namespace Syntax

scoped infixl:50 " ==. " => Expr.eqv
scoped infixl:50 " !=. " => Expr.nev
scoped infixl:50 " <. " => Expr.ltv
scoped infixl:50 " <=. " => Expr.lev
scoped infixl:50 " >. " => Expr.gtv
scoped infixl:50 " >=. " => Expr.gev
scoped infixl:35 " &&. " => Expr.and
scoped infixl:30 " ||. " => Expr.or
scoped infixl:65 " +. " => Expr.addv
scoped infixl:65 " -. " => Expr.subv
scoped infixl:70 " *. " => Expr.mulv
scoped infixl:50 " like. " => Expr.likev

end Syntax

/-! ## Lowering to type-erased `RawExpr` and soundness proof -/

def lowerExpr {sc : Scope} {t : SqlType} : Expr sc t → RawExpr
  | @Expr.col _ a n _ _ => .col a n
  | @Expr.param _ ty v => .param ⟨ty, encodeValue ty v⟩
  | .eq l r => .bin .eq (lowerExpr l) (lowerExpr r)
  | .ne l r => .bin .ne (lowerExpr l) (lowerExpr r)
  | .lt l r => .bin .lt (lowerExpr l) (lowerExpr r)
  | .le l r => .bin .le (lowerExpr l) (lowerExpr r)
  | .gt l r => .bin .gt (lowerExpr l) (lowerExpr r)
  | .ge l r => .bin .ge (lowerExpr l) (lowerExpr r)
  | .and l r => .bin .and (lowerExpr l) (lowerExpr r)
  | .or l r => .bin .or (lowerExpr l) (lowerExpr r)
  | .not e => .not (lowerExpr e)
  | .add l r => .bin .add (lowerExpr l) (lowerExpr r)
  | .sub l r => .bin .sub (lowerExpr l) (lowerExpr r)
  | .mul l r => .bin .mul (lowerExpr l) (lowerExpr r)
  | .like l r => .bin .like (lowerExpr l) (lowerExpr r)
  | .isNull e => .isNull (lowerExpr e)
  | .isNotNull e => .isNotNull (lowerExpr e)
  | .coalesce l r => .coalesce (lowerExpr l) (lowerExpr r)
  | @Expr.inList _ p _ e hd tl =>
    .inList (lowerExpr e)
      ⟨⟨p, false⟩, encodeValue ⟨p, false⟩ hd⟩
      (tl.map fun v => ⟨⟨p, false⟩, encodeValue ⟨p, false⟩ v⟩)
  | .boolLit b => .boolLit b

private theorem checkInListParams_nonNull {p : SqlPrim} (init : Bool)
    (vs : List (ValueOf ⟨p, false⟩)) :
    checkInListParams p init (vs.map fun v => ⟨⟨p, false⟩, encodeValue ⟨p, false⟩ v⟩) =
      .ok ⟨.bool, init⟩ := by
  induction vs generalizing init with
  | nil => rfl
  | cons v rest ih =>
    have hwt : (⟨⟨p, false⟩, encodeValue ⟨p, false⟩ v⟩ : TypedParam).wellTyped = true :=
      encodeValue_matchesType ⟨p, false⟩ v
    simp only [List.map_cons, checkInListParams, hwt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bne_self_eq_false, Bool.or_false]
    exact ih init

theorem lowerExpr_check {sc : Scope} {t : SqlType} (e : Expr sc t)
    (hwf : Scope.wellFormed sc = true) :
    checkRawExpr sc (lowerExpr e) = .ok t := by
  induction e with
  | @col a n t inst =>
    simp [lowerExpr, checkRawExpr, HasScopedCol.lookup_eq inst hwf]
  | @param ty v =>
    have hwt : (⟨ty, encodeValue ty v⟩ : TypedParam).wellTyped = true :=
      encodeValue_matchesType ty v
    simp [lowerExpr, checkRawExpr, hwt]
  | eq l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | ne l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | lt l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | le l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | gt l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | ge l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | and l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | or l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | not e ih =>
    simp [lowerExpr, checkRawExpr, ih, bind, Except.bind]
  | add l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | sub l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | mul l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | like l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | isNull e ih =>
    simp [lowerExpr, checkRawExpr, ih, bind, Except.bind]
  | isNotNull e ih =>
    simp [lowerExpr, checkRawExpr, ih, bind, Except.bind]
  | coalesce l r ihl ihr =>
    simp [lowerExpr, checkRawExpr, ihl, ihr, bind, Except.bind]
  | @inList p a e hd tl ih =>
    have hhd : (⟨⟨p, false⟩, encodeValue ⟨p, false⟩ hd⟩ : TypedParam).wellTyped = true :=
      encodeValue_matchesType ⟨p, false⟩ hd
    simp only [lowerExpr, checkRawExpr, ih, bind, Except.bind, checkInListParams, hhd,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_false]
    exact checkInListParams_nonNull a tl
  | boolLit b =>
    rfl

end Leanquill
