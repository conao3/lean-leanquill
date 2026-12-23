import Leanquill.Types

namespace Leanquill

/-- Lean runtime type corresponding to a `SqlPrim`. -/
@[reducible] def PrimType : SqlPrim → Type
  | .int => Int64
  | .text => String
  | .bool => Bool

/-- Lean runtime type corresponding to a `SqlType` (bare for NOT NULL, `Option` for nullable). -/
@[reducible] def ValueOf (t : SqlType) : Type :=
  if t.nullable then Option (PrimType t.prim) else PrimType t.prim

/-- Typed row represented as a right-nested tuple matching a `Schema`. -/
@[reducible] def Row : Schema → Type
  | [] => Unit
  | c :: cs => ValueOf c.sqlType × Row cs

instance instDecidableEqValueOf (t : SqlType) : DecidableEq (ValueOf t) := by
  cases t with
  | mk p nb =>
    cases p <;> cases nb <;> dsimp [ValueOf, PrimType] <;> infer_instance

instance instDecidableEqRow : (s : Schema) → DecidableEq (Row s)
  | [] => inferInstanceAs (DecidableEq Unit)
  | c :: cs =>
    let _ := instDecidableEqValueOf c.sqlType
    let _ := instDecidableEqRow cs
    inferInstanceAs (DecidableEq (ValueOf c.sqlType × Row cs))

/-- Errors reported when decoding a database result row against a `Schema`. -/
inductive DecodeError where
  | arityMismatch (expected actual : Nat)
  | unexpectedNull (column : String)
  | typeMismatch (column : String) (expected : SqlPrim) (actual : SqlValue)
  deriving DecidableEq, Repr

/-- Encode a typed `ValueOf t` into a runtime `SqlValue`. -/
def encodeValue : (t : SqlType) → ValueOf t → SqlValue
  | ⟨.int, false⟩, v => .int v
  | ⟨.text, false⟩, v => .text v
  | ⟨.bool, false⟩, v => .bool v
  | ⟨.int, true⟩, some v => .int v
  | ⟨.text, true⟩, some v => .text v
  | ⟨.bool, true⟩, some v => .bool v
  | ⟨_, true⟩, none => .null

/-- Decode a runtime `SqlValue` into `ValueOf t`, rejecting NULL for NOT NULL columns. -/
def decodeValue (colName : String) : (t : SqlType) → SqlValue → Except DecodeError (ValueOf t)
  | ⟨.int, false⟩, .int v => .ok v
  | ⟨.text, false⟩, .text v => .ok v
  | ⟨.bool, false⟩, .bool v => .ok v
  | ⟨_, false⟩, .null => .error (.unexpectedNull colName)
  | ⟨p, false⟩, v => .error (.typeMismatch colName p v)
  | ⟨.int, true⟩, .int v => .ok (some v)
  | ⟨.text, true⟩, .text v => .ok (some v)
  | ⟨.bool, true⟩, .bool v => .ok (some v)
  | ⟨_, true⟩, .null => .ok none
  | ⟨p, true⟩, v => .error (.typeMismatch colName p v)

/-- Encode a typed `Row s` into a flat `List SqlValue`. -/
def encodeRow : (s : Schema) → Row s → List SqlValue
  | [], () => []
  | c :: cs, (v, rest) => encodeValue c.sqlType v :: encodeRow cs rest

/-- Decode a `List SqlValue` into a typed `Row s`. -/
def decodeRow : (s : Schema) → List SqlValue → Except DecodeError (Row s)
  | [], [] => .ok ()
  | [], _ :: vs => .error (.arityMismatch 0 (vs.length + 1))
  | _ :: cs, [] => .error (.arityMismatch (cs.length + 1) 0)
  | c :: cs, v :: vs => do
    let hd ← decodeValue c.name c.sqlType v
    let tl ← decodeRow cs vs
    return (hd, tl)

/-- Decidable predicate stating that `vals` matches the length, types, and nullability of `s`. -/
def conforms : Schema → List SqlValue → Bool
  | [], [] => true
  | c :: cs, v :: vs => v.matchesType c.sqlType && conforms cs vs
  | _, _ => false

theorem encodeValue_matchesType (t : SqlType) (v : ValueOf t) :
    (encodeValue t v).matchesType t = true := by
  cases t with
  | mk p nb =>
    cases p <;> cases nb <;> cases v <;> rfl

theorem decodeValue_encodeValue (colName : String) (t : SqlType) (v : ValueOf t) :
    decodeValue colName t (encodeValue t v) = .ok v := by
  cases t with
  | mk p nb =>
    cases p <;> cases nb <;> cases v <;> rfl

theorem decodeValue_map_encodeValue (colName : String) (t : SqlType) (v : SqlValue) :
    (decodeValue colName t v).toOption.map (encodeValue t) =
      if v.matchesType t then some v else none := by
  cases t with
  | mk p nb =>
    cases p <;> cases nb <;> cases v <;> rfl

theorem decodeRow_encodeRow (s : Schema) (r : Row s) :
    decodeRow s (encodeRow s r) = .ok r := by
  induction s with
  | nil =>
    cases r
    rfl
  | cons c cs ih =>
    rcases r with ⟨v, rest⟩
    simp only [encodeRow, decodeRow, bind, Except.bind, decodeValue_encodeValue, ih]
    rfl

theorem decodeRow_map_encodeRow (s : Schema) (vals : List SqlValue) :
    (decodeRow s vals).toOption.map (encodeRow s) =
      if conforms s vals then some vals else none := by
  induction s generalizing vals with
  | nil =>
    cases vals with
    | nil => rfl
    | cons _ _ => rfl
  | cons c cs ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      simp only [decodeRow, conforms, bind, Except.bind]
      have hv := decodeValue_map_encodeValue c.name c.sqlType v
      cases hdv : decodeValue c.name c.sqlType v with
      | error e =>
        rw [hdv] at hv
        simp only [Except.toOption, Option.map] at hv
        by_cases hm : v.matchesType c.sqlType = true
        · rw [hm] at hv; simp at hv
        · have hmf : v.matchesType c.sqlType = false := Bool.eq_false_iff.mpr hm
          simp [hmf, Except.toOption]
      | ok val =>
        rw [hdv] at hv
        simp only [Except.toOption, Option.map] at hv
        by_cases hm : v.matchesType c.sqlType = true
        · rw [hm] at hv
          simp only [↓reduceIte, Option.some.injEq] at hv
          specialize ih vs
          cases hdr : decodeRow cs vs with
          | error e =>
            rw [hdr] at ih
            simp only [Except.toOption, Option.map] at ih
            by_cases hc : conforms cs vs = true
            · rw [hc] at ih; simp at ih
            · have hcf : conforms cs vs = false := Bool.eq_false_iff.mpr hc
              simp [hm, hcf, Except.toOption]
          | ok rest =>
            rw [hdr] at ih
            simp only [Except.toOption, Option.map] at ih
            by_cases hc : conforms cs vs = true
            · rw [hc] at ih
              simp only [↓reduceIte, Option.some.injEq] at ih
              simp [hm, hc, Except.toOption, encodeRow, hv, ih, pure, Except.pure]
            · have hcf : conforms cs vs = false := Bool.eq_false_iff.mpr hc
              rw [hcf] at ih; simp at ih
        · have hmf : v.matchesType c.sqlType = false := Bool.eq_false_iff.mpr hm
          rw [hmf] at hv; simp at hv

theorem decodeRow_rejects_null_notNull (c : ColumnDef) (cs : Schema) (vs : List SqlValue)
    (hnn : c.sqlType.nullable = false) :
    decodeRow (c :: cs) (.null :: vs) = .error (.unexpectedNull c.name) := by
  cases c with
  | mk nm st ct fk =>
    cases st with
    | mk p nb =>
      simp only at hnn
      subst hnn
      cases p <;> rfl

theorem decodeRow_arity_nil_cons (v : SqlValue) (vs : List SqlValue) :
    decodeRow [] (v :: vs) = .error (.arityMismatch 0 (vs.length + 1)) := rfl

theorem decodeRow_arity_cons_nil (c : ColumnDef) (cs : Schema) :
    decodeRow (c :: cs) [] = .error (.arityMismatch (cs.length + 1) 0) := rfl

/-- Convert a typed `Row s` into a user-defined Lean `structure`. -/
class FromRow (α : Type) (s : Schema) where
  fromRow : Row s → Except String α

/-- Convert a user-defined Lean `structure` into a typed `Row s`. -/
class ToRow (α : Type) (s : Schema) where
  toRow : α → Row s

instance {s : Schema} : FromRow (Row s) s where
  fromRow r := .ok r

instance {s : Schema} : ToRow (Row s) s where
  toRow r := r

end Leanquill
