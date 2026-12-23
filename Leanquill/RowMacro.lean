import Leanquill.Row

namespace Leanquill

/-- Lawful pair of `ToRow` and `FromRow` instances: converting a structure to a row and back
returns the original structure, and every decoded row is recovered by `toRow`. -/
class LawfulRow (α : Type) (s : Schema) [FromRow α s] [ToRow α s] : Prop where
  fromRow_toRow : ∀ a : α, FromRow.fromRow (ToRow.toRow (s := s) a) = .ok a
  toRow_of_fromRow : ∀ (r : Row s) (a : α), FromRow.fromRow r = .ok a → ToRow.toRow a = r

/-- Encoding a structure to database cells and decoding it back returns the original structure. -/
theorem fromRow_decodeRow_encodeRow {α : Type} (s : Schema) [FromRow α s] [ToRow α s]
    [LawfulRow α s] (a : α) :
    (decodeRow s (encodeRow s (ToRow.toRow a))).toOption.map FromRow.fromRow = some (.ok a) := by
  rw [decodeRow_encodeRow]
  exact congrArg some (LawfulRow.fromRow_toRow (s := s) a)

/-- `quill_row T for schema := f₁ f₂ ...` generates `FromRow T schema`, `ToRow T schema`, and a
proved `LawfulRow T schema` instance for the structure `T`.

List every field of `T` in schema column order. Fields map to columns by position, so a field may
have a different name from its column, and Lean rejects a field whose type differs from the
column type. Parenthesize a compound schema term:

```
quill_row Item for (Schema.stripConstraints itemsSchema) := id sku name quantity
```
-/
syntax (name := quillRow) "quill_row " ident " for " term:max " := " ident+ : command

macro_rules
  | `(quill_row $T:ident for $s:term := $fs:ident*) => do
    let row ← fs.foldrM (init := ← `(())) fun f acc => `(($f, $acc))
    `(instance : FromRow $T $s where
        fromRow := fun $row => .ok { $[$fs:ident],* }
      instance : ToRow $T $s where
        toRow := fun { $[$fs:ident],* } => $row
      instance : LawfulRow $T $s where
        fromRow_toRow := fun _ => rfl
        toRow_of_fromRow := fun _ _ h => by cases h; rfl)

end Leanquill
