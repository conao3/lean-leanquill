import Audit.Generators

open Leanquill Plausible LeanquillAudit

namespace LeanquillAudit

/-- Schemas drawn from a fixed column pool, so that two independent samples are often equal,
extensions of each other, or related by dropped, reordered, retyped, widened, narrowed, or
constrained columns. -/
def genSchema : Gen Schema := do
  let items : ForeignKey := ⟨"items", "id", some .setNull⟩
  let pool : List (ColumnDef × List ColumnDef) :=
    [ (.int "id" .primaryKey, [.text "id" .primaryKey, .int "id"])
    , (.text "name", [.int "name", .nullText "name", .text "name" .unique])
    , (.nullInt "qty", [.bool "qty", .int "qty", .nullInt "qty" .none items])
    , (.nullText "note", [.text "note" .unique, .nullText "note" .unique]) ]
  let mut cols : List ColumnDef := []
  for (usual, variants) in pool do
    let k ← Gen.chooseNatLt 0 12 (by omega)
    if k.val < 6 then
      cols := cols ++ [usual]
    else if k.val < 9 then
      cols := cols ++ (variants[k.val - 6]?).toList
  let k ← Gen.chooseNatLt 0 4 (by omega)
  pure (if k.val == 0 then cols.reverse else cols)

instance : Arbitrary (List ColumnDef) := ⟨genSchema⟩

instance : Arbitrary (List String) := ⟨do
  let k ← Gen.chooseNatLt 0 3 (by omega)
  pure (["qty", "note", "name"].drop k.val)⟩

/-- Rebuild operations copying a prefix of their columns. -/
def genRebuild : Gen MigrationOp := do
  let t ← genValidIdent
  let tmp ← genValidIdent
  let cols ← genSchema
  let k ← Gen.chooseNatLt 0 5 (by omega)
  let lost ← Arbitrary.arbitrary
  pure (.rebuildTable t tmp cols ((cols.map (·.name)).take k.val) lost)

instance : Arbitrary MigrationOp where
  arbitrary := Gen.oneOf #[
    (fun t s => MigrationOp.createTable t s) <$> genValidIdent <*> genSchema,
    (fun t c => MigrationOp.addColumn t c) <$> genValidIdent <*> Arbitrary.arbitrary,
    (fun t n => MigrationOp.dropColumn t n) <$> genValidIdent <*> genValidIdent,
    (fun t s => MigrationOp.recreateTable t s) <$> genValidIdent <*> genSchema,
    genRebuild]

end LeanquillAudit

set_option assay.failOnHole true

#assay planTableMigration using applyMigrationPlan_planTableMigration planTableMigration_self_empty planTableMigration_alter planTableMigration_nondestructive_iff
#assay isDestructiveMigration using isDestructiveMigration_hazards
#assay classifyMigrationOp using classifyMigrationOp_destructive classifyMigrationOp_notNull classifyMigrationOp_lostColumns
#assay emitMigrationOpFor using parseMigrationOpFor_emitMigrationOpFor
#assay emitCopyRows using parseCopyRows_emitCopyRows
