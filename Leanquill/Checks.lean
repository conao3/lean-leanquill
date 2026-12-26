import Leanquill.Parse

namespace Leanquill

/-- Convert an unbounded SQL integer only when it fits the row codec. -/
def checkedInt64 (n : Int) : Option Int64 :=
  if h : Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt then
    some (Int64.ofIntLE n h.1 h.2)
  else none

theorem checkedInt64_exact {n : Int} {v : Int64} (h : checkedInt64 n = some v) :
    v.toInt = n := by
  unfold checkedInt64 at h
  split at h
  · cases h
    exact Int64.toInt_ofIntLE
  · contradiction

/-- LIMIT and OFFSET are emitted as natural number literals. Both engines require signed bigint. -/
def LimitOffset.inBounds (lo : LimitOffset) : Bool :=
  decide (lo.limit ≤ 9223372036854775807) &&
    lo.offset.all (fun off => decide (off ≤ 9223372036854775807))

theorem LimitOffset.inBounds_iff (lo : LimitOffset) :
    lo.inBounds = true ↔ lo.limit ≤ 9223372036854775807 ∧
      ∀ off ∈ lo.offset, off ≤ 9223372036854775807 := by
  simp [inBounds, Option.all_eq_true]

/-- Check the live STRICT flag and the columns covered by unconditional single-column unique keys. -/
def Schema.storageMatches (s : Schema) (strict : Bool) (keys : List String) : Bool :=
  strict && s.all (fun c => c.constraint != .unique || keys.contains c.name)

theorem Schema.storageMatches_iff (s : Schema) (strict : Bool) (keys : List String) :
    s.storageMatches strict keys = true ↔ strict = true ∧
      ∀ c ∈ s, c.constraint = .unique → c.name ∈ keys := by
  simp [storageMatches, List.all_eq_true]
  grind

/-- Parse one complete expression in the compiler's fully parenthesized SQL syntax.
Restore parameters only from contiguous slots, consuming every supplied value exactly once. -/
def parseRenderedExpr (d : Dialect) (sql : String) (params : List TypedParam) :
    Option RawExpr := do
  let pieces ← lexPiecesWith d sql
  let mut tokens := #[]
  let mut rest := params
  let mut nextSlot := 1
  for piece in pieces do
    match piece with
    | .lex l => tokens := tokens.push (SqlToken.lex l)
    | .slot n =>
      guard (n == nextSlot)
      let p :: ps := rest | none
      tokens := tokens.push (.param p)
      rest := ps
      nextSlot := nextSlot + 1
  guard rest.isEmpty
  let (e, []) ← parseExprAux tokens.size tokens.toList | none
  return e

end Leanquill
