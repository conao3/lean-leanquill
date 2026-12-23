import Audit.Generators

open Leanquill Plausible LeanquillAudit

namespace LeanquillAudit

/-- Schemas drawn from a fixed column pool in table order, so that two independent samples are
often equal, extensions of each other, or related by dropped, retyped, or constrained columns. -/
def genSchema : Gen Schema := do
  let pool : List (ColumnDef × ColumnDef) :=
    [ (.int "id" .primaryKey, .text "id" .primaryKey)
    , (.text "name", .int "name")
    , (.nullInt "qty", .bool "qty")
    , (.nullText "note", .text "note" .unique) ]
  let mut cols : List ColumnDef := []
  for (usual, variant) in pool do
    let k ← Gen.chooseNatLt 0 8 (by omega)
    if k.val < 5 then
      cols := cols ++ [usual]
    else if k.val == 5 then
      cols := cols ++ [variant]
  pure cols

instance : Arbitrary (List ColumnDef) := ⟨genSchema⟩

instance : Arbitrary (List String) := ⟨do
  let k ← Gen.chooseNatLt 0 3 (by omega)
  pure (["qty", "note", "name"].drop k.val)⟩

instance : Arbitrary MigrationOp where
  arbitrary := Gen.oneOf #[
    (fun t s => MigrationOp.createTable t s) <$> genValidIdent <*> genSchema,
    (fun t c => MigrationOp.addColumn t c) <$> genValidIdent <*> Arbitrary.arbitrary,
    (fun t n => MigrationOp.dropColumn t n) <$> genValidIdent <*> genValidIdent,
    (fun t s => MigrationOp.recreateTable t s) <$> genValidIdent <*> genSchema]

end LeanquillAudit

set_option assay.failOnHole true

#assay planTableMigration using applyMigrationPlan_planTableMigration planTableMigration_self_empty planTableMigration_alter planTableMigration_nondestructive_iff
#assay isDestructiveMigration using isDestructiveMigration_hazards
#assay classifyMigrationOp using classifyMigrationOp_destructive classifyMigrationOp_notNull
#assay emitMigrationOpFor using parseMigrationOpFor_emitMigrationOpFor
