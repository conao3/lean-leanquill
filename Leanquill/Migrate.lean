import Leanquill.Parse
import Leanquill.Row

namespace Leanquill

/-! ## Schema migration operations and planning

The state of one table is an `Option Schema`, where `none` means the table does not exist.
`applyMigrationOp` models what SQLite accepts in `ALTER TABLE`; an operation SQLite rejects
leaves the state unchanged. -/

/-- One schema change on a single table. -/
inductive MigrationOp where
  /-- `CREATE TABLE` for a missing table. -/
  | createTable (tableName : String) (cols : Schema)
  /-- `ALTER TABLE ... ADD COLUMN`, which appends the column. -/
  | addColumn (tableName : String) (col : ColumnDef)
  /-- `ALTER TABLE ... DROP COLUMN`, which discards the column's data. -/
  | dropColumn (tableName : String) (colName : String)
  /-- `DROP TABLE` followed by `CREATE TABLE`, which discards every row. Used for changes that
  SQLite `ALTER TABLE` cannot make in place. -/
  | recreateTable (tableName : String) (cols : Schema)
  /-- Create `tempName` with `cols`, copy `copyCols` from every row, drop the old table, and rename
  `tempName` to `tableName`. Columns of `cols` outside `copyCols` become `NULL`. `lostCols` names the
  columns of the old table that are not copied. It is not part of the emitted SQL, because the
  statements alone do not reveal what the old table contained. -/
  | rebuildTable (tableName tempName : String) (cols : Schema) (copyCols lostCols : List String)
  deriving DecidableEq, Repr, Inhabited

/-- Risk attached to a migration operation. -/
inductive MigrationHazard where
  /-- The named column and its data are removed. -/
  | destructiveDrop (colName : String)
  /-- The table is dropped and created again, so its rows are lost. -/
  | tableRebuild (tableName : String)
  /-- The table is rewritten with its rows copied. This locks and rewrites the whole table, and
  fails if an existing row violates a new constraint. -/
  | tableCopy (tableName : String)
  /-- A `NOT NULL` column without a default is added, which fails unless the table is empty. -/
  | notNullAddWithoutDefault (colName : String)
  deriving DecidableEq, Repr, Inhabited

/-- `ALTER TABLE ... ADD COLUMN` cannot add `PRIMARY KEY` or `UNIQUE` columns. -/
def canAddColumn (col : ColumnDef) : Bool :=
  col.constraint == .none

/-- `ALTER TABLE ... DROP COLUMN` cannot drop `PRIMARY KEY`, `UNIQUE`, or foreign key columns. -/
def isDroppable (col : ColumnDef) : Bool :=
  col.constraint == .none && col.references.isNone

/-- `ALTER TABLE ... DROP COLUMN` needs an existing droppable column and at least one remaining
column. -/
def canDropColumn (s : Schema) (colName : String) : Bool :=
  s.any (fun c => c.name == colName && isDroppable c) &&
    s.any (fun c => c.name != colName)

/-- Whether a column stores `NULL`. Primary keys never do. -/
def acceptsNull (col : ColumnDef) : Bool :=
  col.sqlType.nullable && col.constraint != .primaryKey

/-- Whether every value of column `cur` can be stored in column `tgt` under the same name and type. -/
def canCopyColumn (cur tgt : ColumnDef) : Bool :=
  cur.name == tgt.name && cur.sqlType.prim == tgt.sqlType.prim &&
    (!cur.sqlType.nullable || acceptsNull tgt)

/-- Whether rows of `current` can be rebuilt as rows of `target` by copying `copyCols`: at least one
column is copied, each copied column is compatible, and every other column of `target` accepts the
`NULL` it receives. -/
def canRebuild (current target : Schema) (copyCols : List String) : Bool :=
  !copyCols.isEmpty &&
    copyCols.all (fun n => current.any fun c => c.name == n && target.any (canCopyColumn c)) &&
    target.all (fun c => copyCols.contains c.name || acceptsNull c)

/-- Effect of one operation on the table state. Rejected operations leave it unchanged. -/
def applyMigrationOp (state : Option Schema) (op : MigrationOp) : Option Schema :=
  match state, op with
  | none, .createTable _ cols => some cols
  | some s, .addColumn _ col =>
    if canAddColumn col && !(s.map (·.name)).contains col.name then some (s ++ [col]) else some s
  | some s, .dropColumn _ n =>
    if canDropColumn s n then some (s.filter (fun c => c.name != n)) else some s
  | some _, .recreateTable _ cols => some cols
  | some s, .rebuildTable t tmp cols copyCols _ =>
    if tmp != t && canRebuild s cols copyCols then some cols else some s
  | state, _ => state

/-- Apply a migration plan from left to right. -/
def applyMigrationPlan (state : Option Schema) (ops : List MigrationOp) : Option Schema :=
  ops.foldl applyMigrationOp state

/-- Columns of `current` absent from `target` (compared by full definition). -/
def droppedColumns (current target : Schema) : Schema :=
  current.filter (fun c => !target.contains c)

/-- Columns of `current` kept unchanged in `target`. -/
def keptColumns (current target : Schema) : Schema :=
  current.filter (fun c => target.contains c)

/-- Whether `target` is reachable from `current` with `DROP COLUMN` and `ADD COLUMN` only:
the kept columns are a non-empty prefix of `target`, every dropped column is droppable, every added
column is neither `PRIMARY KEY` nor `UNIQUE`, and no added column reuses the name of an existing column with a different
definition (which would silently discard its data). -/
def canAlterInPlace (current target : Schema) : Bool :=
  let kept := keptColumns current target
  let added := target.drop kept.length
  !kept.isEmpty &&
    target.take kept.length == kept &&
    (droppedColumns current target).all isDroppable &&
    added.all (fun c => canAddColumn c && !(current.map (·.name)).contains c.name)

/-- Names of the `target` columns whose data can be copied from `current`, in `target` order. -/
def copyColumns (current target : Schema) : List String :=
  (target.filter fun t => current.any (canCopyColumn · t)).map (·.name)

/-- Names of the `current` columns whose data is not copied. -/
def lostColumns (current : Schema) (copyCols : List String) : List String :=
  (current.map (·.name)).filter (fun n => !copyCols.contains n)

/-- Temporary table name used while rebuilding `tableName`. -/
def rebuildTempName (tableName : String) : String :=
  "leanquill_rebuild_" ++ tableName

/-- Plan the operations turning `current` into `target` for one table. Changes outside `ALTER TABLE`
rebuild the table with its rows when `canRebuild` allows it, and recreate it empty otherwise.
A missing target schema plans nothing: whole tables are never dropped. -/
def planTableMigration (tableName : String) (current target : Option Schema) : List MigrationOp :=
  match current, target with
  | _, none => []
  | none, some t => [.createTable tableName t]
  | some c, some t =>
    if c = t then []
    else if canAlterInPlace c t then
      (droppedColumns c t).map (fun d => .dropColumn tableName d.name) ++
        (t.drop (keptColumns c t).length).map (.addColumn tableName)
    else
      let copyCols := copyColumns c t
      if canRebuild c t copyCols then
        [.rebuildTable tableName (rebuildTempName tableName) t copyCols (lostColumns c copyCols)]
      else [.recreateTable tableName t]

/-- List the hazards of one operation. -/
def classifyMigrationOp : MigrationOp → List MigrationHazard
  | .createTable _ _ => []
  | .addColumn _ col => if col.sqlType.nullable then [] else [.notNullAddWithoutDefault col.name]
  | .dropColumn _ n => [.destructiveDrop n]
  | .recreateTable t _ => [.tableRebuild t]
  | .rebuildTable t _ _ _ lost => .tableCopy t :: lost.map .destructiveDrop

/-- Whether an operation discards stored data. A rebuild does so exactly when it loses a column. -/
def MigrationOp.isDestructive : MigrationOp → Bool
  | .dropColumn _ _ => true
  | .recreateTable _ _ => true
  | .rebuildTable _ _ _ _ lost => !lost.isEmpty
  | _ => false

/-- Whether a plan contains an operation that discards stored data. -/
def isDestructiveMigration (ops : List MigrationOp) : Bool :=
  ops.any MigrationOp.isDestructive

/-! ## DDL emission through the shared token pipeline -/

/-- Structural validity of the identifiers and schemas used by an operation. -/
def validMigrationOp : MigrationOp → Bool
  | .createTable t cols => validIdent t && validSchema cols
  | .addColumn t col => validIdent t && validColumnDef col
  | .dropColumn t n => validIdent t && validIdent n
  | .recreateTable t cols => validIdent t && validSchema cols
  | .rebuildTable t tmp cols copyCols _ =>
    validIdent t && validIdent tmp && tmp != t && validSchema cols &&
      !copyCols.isEmpty && copyCols.all validIdent && uniqueNames copyCols &&
      copyCols.all (fun n => (cols.map (·.name)).contains n)

/-- Emit the DDL statements of one operation for dialect `d`, one token list per statement. -/
def emitMigrationOpFor (d : Dialect) : MigrationOp → List (List SqlToken)
  | .createTable t cols => [emitCreateTableFor d { tableName := t, columns := cols }]
  | .addColumn t col =>
    [[.lex (.kw .alter), .lex (.kw .table), .lex (.ident t), .lex (.kw .add), .lex (.kw .column)] ++
      emitColumnDefFor d col]
  | .dropColumn t n =>
    [[.lex (.kw .alter), .lex (.kw .table), .lex (.ident t), .lex (.kw .drop), .lex (.kw .column),
      .lex (.ident n)]]
  | .recreateTable t cols =>
    [[.lex (.kw .drop), .lex (.kw .table), .lex (.ident t)],
      emitCreateTableFor d { tableName := t, columns := cols }]
  | .rebuildTable t tmp cols copyCols _ =>
    [emitCreateTableFor d { tableName := tmp, columns := cols },
      emitCopyRows t tmp copyCols,
      [.lex (.kw .drop), .lex (.kw .table), .lex (.ident t)],
      [.lex (.kw .alter), .lex (.kw .table), .lex (.ident tmp), .lex (.kw .rename), .lex (.kw .to),
        .lex (.ident t)]]

/-- Emit the SQLite DDL statements of one operation. -/
def emitMigrationOp : MigrationOp → List (List SqlToken) :=
  emitMigrationOpFor .sqlite

/-- Compile one operation to SQL statements for dialect `d`, using the same slot assignment and
rendering as `compileRawFor`. -/
def compileMigrationOpFor (d : Dialect) (op : MigrationOp) : Except CompileError (List CompiledSql) :=
  if validMigrationOp op then
    .ok ((emitMigrationOpFor d op).map fun toks =>
      let assigned := assignSlots toks
      ⟨renderPiecesWith d assigned.1, assigned.2⟩)
  else
    .error .invalidStatement

/-- Compile one operation to SQLite SQL statements. -/
def compileMigrationOp : MigrationOp → Except CompileError (List CompiledSql) :=
  compileMigrationOpFor .sqlite

/-- Parse the four statements of a table rebuild, checking that they agree on both table names. -/
def parseRebuildFor (d : Dialect) (create copy drop rename : List SqlToken) : Option MigrationOp :=
  match drop, rename with
  | [.lex (.kw .drop), .lex (.kw .table), .lex (.ident t)],
      [.lex (.kw .alter), .lex (.kw .table), .lex (.ident tmp), .lex (.kw .rename), .lex (.kw .to),
        .lex (.ident t')] =>
    match parseStmtFor d create, parseCopyRows copy with
    | some (.createTable ⟨created, false, cols⟩), some (source, target, copyCols) =>
      if t' = t ∧ source = t ∧ created = tmp ∧ target = tmp then
        some (.rebuildTable t tmp cols copyCols [])
      else none
    | _, _ => none
  | _, _ => none

/-- Independent parser recovering a migration operation from its DDL statements. The columns lost by
a rebuild are not visible in the statements, so they are reported as `[]`. -/
def parseMigrationOpFor (d : Dialect) : List (List SqlToken) → Option MigrationOp
  | [.lex (.kw .create) :: rest] =>
    match parseStmtFor d (.lex (.kw .create) :: rest) with
    | some (.createTable ⟨t, false, cols⟩) => some (.createTable t cols)
    | _ => none
  | [.lex (.kw .alter) :: .lex (.kw .table) :: .lex (.ident t) :: .lex (.kw .add) ::
      .lex (.kw .column) :: rest] =>
    match parseColumnDefFor d rest with
    | some (col, []) => some (.addColumn t col)
    | _ => none
  | [[.lex (.kw .alter), .lex (.kw .table), .lex (.ident t), .lex (.kw .drop), .lex (.kw .column),
      .lex (.ident n)]] => some (.dropColumn t n)
  | [[.lex (.kw .drop), .lex (.kw .table), .lex (.ident t)], stmt] =>
    match parseStmtFor d stmt with
    | some (.createTable ⟨t', false, cols⟩) => if t' = t then some (.recreateTable t cols) else none
    | _ => none
  | [create, copy, drop, rename] => parseRebuildFor d create copy drop rename
  | _ => none

/-- The operation denoted by the DDL emitted for dialect `d` (see `ColumnDef.ddlNormFor`). The
statements of a rebuild do not mention `lostCols`. -/
def MigrationOp.ddlNormFor (d : Dialect) : MigrationOp → MigrationOp
  | .createTable t cols => .createTable t (cols.map (ColumnDef.ddlNormFor d))
  | .addColumn t col => .addColumn t (col.ddlNormFor d)
  | .dropColumn t n => .dropColumn t n
  | .recreateTable t cols => .recreateTable t (cols.map (ColumnDef.ddlNormFor d))
  | .rebuildTable t tmp cols copyCols _ =>
    .rebuildTable t tmp (cols.map (ColumnDef.ddlNormFor d)) copyCols []

/-- Schema as recoverable from a live SQLite table: `Bool` columns are stored as `INTEGER`, and
primary keys count as `NOT NULL` whether or not the DDL says so. -/
def Schema.sqliteLiveNorm (s : Schema) : Schema :=
  s.map fun c =>
    let c' := c.sqliteDdlNorm
    if c'.constraint = .primaryKey then { c' with sqlType := ⟨c'.sqlType.prim, false⟩ } else c'

/-! ## Planner correctness -/

/-- Planning is idempotent: matching schemas need no migration. -/
theorem planTableMigration_self_empty (name : String) (s : Schema) :
    planTableMigration name (some s) (some s) = [] := by
  simp [planTableMigration]

private theorem applyMigrationPlan_append (state : Option Schema) (a b : List MigrationOp) :
    applyMigrationPlan state (a ++ b) = applyMigrationPlan (applyMigrationPlan state a) b := by
  simp [applyMigrationPlan]

private theorem eq_of_name_eq {s : Schema} (hnd : (s.map (·.name)).Nodup) {a b : ColumnDef}
    (ha : a ∈ s) (hb : b ∈ s) (hn : a.name = b.name) : a = b := by
  induction s with
  | nil => cases ha
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (hn ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (hn ▸ List.mem_map_of_mem ha') hnd.1
    · exact ih hnd.2 ha' hb'

/-- Dropping droppable columns one by one removes exactly those columns, as long as some
column survives. -/
private theorem applyMigrationPlan_drops (name : String) (ds s : Schema)
    (hnd : (s.map (·.name)).Nodup) (hndD : (ds.map (·.name)).Nodup)
    (hsub : ∀ d ∈ ds, d ∈ s) (hcon : ∀ d ∈ ds, isDroppable d = true)
    (hkeep : ∃ k ∈ s, k ∉ ds) :
    applyMigrationPlan (some s) (ds.map fun d => .dropColumn name d.name) =
      some (s.filter fun c => !ds.contains c) := by
  induction ds generalizing s with
  | nil => exact congrArg some (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | cons d rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hndD
    rcases hkeep with ⟨k, hks, hkd⟩
    have hds : d ∈ s := hsub d List.mem_cons_self
    have hkn : k.name ≠ d.name := by
      intro h
      exact hkd (eq_of_name_eq hnd hks hds h ▸ List.mem_cons_self)
    have hcan : canDropColumn s d.name = true := by
      simp only [canDropColumn, Bool.and_eq_true, List.any_eq_true]
      refine ⟨⟨d, hds, ?_⟩, ⟨k, hks, ?_⟩⟩
      · simpa using hcon d List.mem_cons_self
      · simpa using hkn
    have hstep : applyMigrationOp (some s) (.dropColumn name d.name) =
        some (s.filter fun c => c.name != d.name) := by
      simp [applyMigrationOp, hcan]
    have hfilter : ∀ c ∈ s, (c.name != d.name) = !(c == d) := by
      intro c hc
      by_cases h : c.name = d.name
      · have := eq_of_name_eq hnd hc hds h
        simp [this]
      · have hne : c ≠ d := fun heq => h (heq ▸ rfl)
        simp only [bne, beq_false_of_ne h, beq_false_of_ne hne]
    have hih := ih (s.filter fun c => c.name != d.name)
      (hnd.sublist (List.Sublist.map _ List.filter_sublist)) hndD.2
      (by
        intro e he
        refine List.mem_filter.mpr ⟨hsub e (List.mem_cons_of_mem _ he), ?_⟩
        have : e.name ≠ d.name := fun h => hndD.1 (h ▸ List.mem_map_of_mem he)
        simpa using this)
      (fun e he => hcon e (List.mem_cons_of_mem _ he))
      ⟨k, List.mem_filter.mpr ⟨hks, by simpa using hkn⟩, fun h => hkd (List.mem_cons_of_mem _ h)⟩
    simp only [List.map_cons, applyMigrationPlan, List.foldl_cons, hstep]
    simp only [applyMigrationPlan] at hih
    rw [hih, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro c hc
    rw [hfilter c hc]
    simp only [List.contains_cons, Bool.not_or, Bool.and_comm]

/-- Adding fresh addable columns appends them in order. -/
private theorem applyMigrationPlan_adds (name : String) (as s : Schema)
    (hnd : ((s ++ as).map (·.name)).Nodup) (hcon : ∀ a ∈ as, canAddColumn a = true) :
    applyMigrationPlan (some s) (as.map (.addColumn name)) = some (s ++ as) := by
  induction as generalizing s with
  | nil => simp [applyMigrationPlan]
  | cons a rest ih =>
    have hfresh : a.name ∉ s.map (·.name) := by
      intro hm
      rw [List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 _ hm _ (by simp) rfl
    have hstep : applyMigrationOp (some s) (.addColumn name a) = some (s ++ [a]) := by
      have hc : (s.map (·.name)).contains a.name = false := by
        cases h : (s.map (·.name)).contains a.name
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hfresh
      simp only [applyMigrationOp, hcon a List.mem_cons_self, hc, Bool.not_false, Bool.and_self,
        ↓reduceIte]
    have hih := ih (s ++ [a]) (by simpa using hnd) (fun b hb => hcon b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, applyMigrationPlan, List.foldl_cons, hstep]
    simp only [applyMigrationPlan] at hih
    rw [hih]
    simp

private theorem nodup_names_of_valid {s : Schema} (h : validSchema s = true) :
    (s.map (·.name)).Nodup := by
  simp only [validSchema, Bool.and_eq_true] at h
  exact (uniqueNames_iff_nodup _).mp h.2

theorem rebuildTempName_ne (tableName : String) : rebuildTempName tableName ≠ tableName := by
  intro h
  have hlen := congrArg String.length h
  simp [rebuildTempName, String.length_append] at hlen

/-- Round-trip soundness: applying the planned operations to the current table state yields
exactly the target schema. -/
theorem applyMigrationPlan_planTableMigration (name : String) (current : Option Schema)
    (target : Schema) (hcurrent : current.all validSchema = true)
    (htarget : validSchema target = true) :
    applyMigrationPlan current (planTableMigration name current (some target)) = some target := by
  cases current with
  | none => rfl
  | some c =>
    have hndC := nodup_names_of_valid (by simpa using hcurrent : validSchema c = true)
    have hndT := nodup_names_of_valid htarget
    simp only [planTableMigration]
    split
    · next h => simp [applyMigrationPlan, h]
    · split
      · next halter =>
        simp only [canAlterInPlace, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
          List.all_eq_true] at halter
        rcases halter with ⟨⟨⟨hne, htake⟩, hdropOk⟩, haddOk⟩
        have hsplit : keptColumns c target ++ target.drop (keptColumns c target).length = target := by
          conv => lhs; arg 1; rw [← htake]
          exact List.take_append_drop _ _
        rw [applyMigrationPlan_append, applyMigrationPlan_drops name (droppedColumns c target) c hndC
          (hndC.sublist (List.Sublist.map _ List.filter_sublist))
          (fun d hd => (List.mem_filter.mp hd).1) hdropOk]
        · have hkept : (c.filter fun x => !(droppedColumns c target).contains x) =
              keptColumns c target := by
            apply List.filter_congr
            intro x hx
            by_cases hm : x ∈ target <;> simp [droppedColumns, hm, hx]
          rw [hkept, applyMigrationPlan_adds name _ _ (by rw [hsplit]; exact hndT)
            (fun a ha => (haddOk a ha).1), hsplit]
        · cases hk : keptColumns c target with
          | nil => rw [hk] at hne; simp at hne
          | cons k ks =>
            have hkm : k ∈ keptColumns c target := by rw [hk]; exact List.mem_cons_self
            have hk' := List.mem_filter.mp hkm
            refine ⟨k, hk'.1, fun hd => ?_⟩
            have := (List.mem_filter.mp hd).2
            rw [hk'.2] at this
            cases this
      · split
        · next hrebuild =>
          simp [applyMigrationPlan, applyMigrationOp, rebuildTempName_ne, hrebuild]
        · rfl

/-- Removing droppable columns by name and appending fresh addable columns is planned
as exactly one `DROP COLUMN` per removed column in table order, followed by one `ADD COLUMN` per
new column in target order, as long as some column remains. -/
theorem planTableMigration_alter (name : String) (s extra : Schema) (removed : List String)
    (hs : (s.filter (fun c => !removed.contains c.name)).isEmpty = false)
    (hdrop : (s.filter (fun c => removed.contains c.name)).all isDroppable = true)
    (hadd : extra.all (fun c => canAddColumn c && !(s.map (·.name)).contains c.name) = true) :
    planTableMigration name (some s) (some (s.filter (fun c => !removed.contains c.name) ++ extra)) =
      (s.filter (fun c => removed.contains c.name)).map (fun c => .dropColumn name c.name) ++
        extra.map (.addColumn name) := by
  generalize hkeep : s.filter (fun c => !removed.contains c.name) = kept at hs ⊢
  have hfresh : ∀ c ∈ s, c ∉ extra := by
    intro c hc he
    have h := List.all_eq_true.mp hadd c he
    have hm : (s.map (·.name)).contains c.name = true :=
      List.contains_iff_mem.mpr (List.mem_map_of_mem hc)
    rw [hm] at h
    simp at h
  have hmem : ∀ c ∈ s, (kept ++ extra).contains c = !removed.contains c.name := by
    intro c hc
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_append]
    constructor
    · rintro (hk | he)
      · rw [← hkeep] at hk
        exact (List.mem_filter.mp hk).2
      · exact absurd he (hfresh c hc)
    · intro h
      exact Or.inl (hkeep ▸ List.mem_filter.mpr ⟨hc, h⟩)
  have hkept : keptColumns s (kept ++ extra) = kept := by
    rw [keptColumns, List.filter_congr hmem, hkeep]
  have hdropped : droppedColumns s (kept ++ extra) = s.filter (fun c => removed.contains c.name) := by
    apply List.filter_congr
    intro c hc
    rw [hmem c hc, Bool.not_not]
  simp only [planTableMigration]
  split
  · next h =>
    have hextra : extra = [] := by
      cases extra with
      | nil => rfl
      | cons e es => exact absurd List.mem_cons_self (hfresh e (by rw [h]; simp))
    have hnone : s.filter (fun c => removed.contains c.name) = [] := by
      rw [← hdropped]
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      have : c ∈ kept ++ extra := h ▸ hc
      rw [List.contains_iff_mem.mpr this]
      simp
    rw [hnone, hextra]
    rfl
  · have hcan : canAlterInPlace s (kept ++ extra) = true := by
      simp only [canAlterInPlace, hkept, hdropped, hs, hdrop, hadd, List.take_left, List.drop_left,
        beq_self_eq_true, Bool.not_false, Bool.and_self]
    simp only [hcan, hkept, hdropped, List.drop_left, ↓reduceIte]

/-- A pure extension by addable columns is planned as exactly one `ADD COLUMN` per new
column, in order. -/
theorem planTableMigration_extend (name : String) (s extra : Schema)
    (hs : s.isEmpty = false) (hvalid : validSchema (s ++ extra) = true)
    (hextra : extra.all canAddColumn = true) :
    planTableMigration name (some s) (some (s ++ extra)) = extra.map (.addColumn name) := by
  have hnd := nodup_names_of_valid hvalid
  have hall : s.filter (fun c => !([] : List String).contains c.name) = s :=
    List.filter_eq_self.mpr fun _ _ => rfl
  have hnone : s.filter (fun c => ([] : List String).contains c.name) = [] :=
    List.filter_eq_nil_iff.mpr fun _ _ => by simp
  have h := planTableMigration_alter name s extra [] (by rw [hall]; exact hs) (by rw [hnone]; rfl) (by
    apply List.all_eq_true.mpr
    intro a ha
    rw [Bool.and_eq_true]
    refine ⟨List.all_eq_true.mp hextra a ha, ?_⟩
    cases hc : (s.map (·.name)).contains a.name
    · rfl
    · rw [List.map_append, List.nodup_append] at hnd
      exact absurd rfl (hnd.2.2 _ (List.contains_iff_mem.mp hc) _ (List.mem_map_of_mem ha)))
  rwa [hall, hnone] at h

/-- `isDestructiveMigration` flags exactly the plans containing `DROP COLUMN`, a table recreated
empty, or a rebuild that does not copy every column. -/
theorem destructive_ops_flagged (ops : List MigrationOp) :
    (∃ op ∈ ops, match op with
      | .dropColumn _ _ | .recreateTable _ _ => True
      | .rebuildTable _ _ _ _ lost => lost ≠ []
      | _ => False) ↔ isDestructiveMigration ops = true := by
  simp only [isDestructiveMigration, List.any_eq_true]
  constructor
  · rintro ⟨op, hm, h⟩
    refine ⟨op, hm, ?_⟩
    cases op with
    | rebuildTable t tmp cols copyCols lost => simpa [MigrationOp.isDestructive] using h
    | _ => first | rfl | cases h
  · rintro ⟨op, hm, h⟩
    refine ⟨op, hm, ?_⟩
    cases op with
    | rebuildTable t tmp cols copyCols lost => simpa [MigrationOp.isDestructive] using h
    | _ => first | trivial | cases h

private theorem canCopyColumn_name {a b : ColumnDef} (h : canCopyColumn a b = true) :
    a.name = b.name := by
  simp only [canCopyColumn, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

private theorem mem_copyColumns {s t : Schema} {n : String} :
    n ∈ copyColumns s t ↔ ∃ c ∈ s, ∃ b ∈ t, canCopyColumn c b = true ∧ b.name = n := by
  simp only [copyColumns, List.mem_map, List.mem_filter, List.any_eq_true]
  constructor
  · rintro ⟨b, ⟨hb, c, hc, h⟩, hn⟩
    exact ⟨c, hc, b, hb, h, hn⟩
  · rintro ⟨c, hc, b, hb, h, hn⟩
    exact ⟨b, ⟨hb, c, hc, h⟩, hn⟩

/-- A plan keeps all stored data exactly when the target extends the current schema with addable
columns, or when every current column can be copied and every new column accepts `NULL`. Every other
change is reported as destructive. -/
theorem planTableMigration_nondestructive_iff (name : String) (s t : Schema)
    (hs : validSchema s = true) (ht : validSchema t = true) :
    isDestructiveMigration (planTableMigration name (some s) (some t)) = false ↔
      (s.isPrefixOf t = true ∧ (t.drop s.length).all canAddColumn = true) ∨
      (s.all (fun c => t.any (canCopyColumn c)) = true ∧
        t.all (fun c => (s.map (·.name)).contains c.name || acceptsNull c) = true) := by
  have hndS := nodup_names_of_valid hs
  have hndT := nodup_names_of_valid ht
  have hne : s.isEmpty = false := by
    simp only [validSchema, Bool.and_eq_true, Bool.not_eq_true'] at hs
    exact hs.1.1
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · intro h
    simp only [planTableMigration] at h
    split at h
    · next heq => subst heq; simp
    · split at h
      · next halter =>
        left
        have hdrop : droppedColumns s t = [] := by
          cases hd : droppedColumns s t with
          | nil => rfl
          | cons d ds => simp [hd, isDestructiveMigration, MigrationOp.isDestructive] at h
        have hkept : keptColumns s t = s := by
          apply List.filter_eq_self.mpr
          intro c hc
          have := List.filter_eq_nil_iff.mp hdrop c hc
          simpa using this
        simp only [canAlterInPlace, hkept, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at halter
        rcases halter with ⟨⟨⟨_, htake⟩, _⟩, hadd⟩
        exact ⟨htake ▸ List.take_prefix _ _, List.all_eq_true.mpr fun a ha => (hadd a ha).1⟩
      · split at h
        · next hrebuild =>
          right
          have hlost : lostColumns s (copyColumns s t) = [] := by
            simpa [isDestructiveMigration, MigrationOp.isDestructive] using h
          have hcopied : ∀ c ∈ s, c.name ∈ copyColumns s t := by
            intro c hc
            have := List.filter_eq_nil_iff.mp hlost c.name (List.mem_map_of_mem hc)
            simpa using this
          simp only [canRebuild, Bool.and_eq_true, List.all_eq_true] at hrebuild
          refine ⟨List.all_eq_true.mpr fun c hc => ?_, List.all_eq_true.mpr fun b hb => ?_⟩
          · rcases mem_copyColumns.mp (hcopied c hc) with ⟨c', hc', b, hb, hcan, hn⟩
            have : c' = c := eq_of_name_eq hndS hc' hc ((canCopyColumn_name hcan).trans hn)
            exact List.any_eq_true.mpr ⟨b, hb, this ▸ hcan⟩
          · have hor := hrebuild.2 b hb
            rw [Bool.or_eq_true] at hor ⊢
            refine hor.imp (fun hm => ?_) id
            rcases mem_copyColumns.mp (List.contains_iff_mem.mp hm) with ⟨c, hc, b', _, hcan, hn⟩
            rw [← hn, ← canCopyColumn_name hcan]
            exact List.contains_iff_mem.mpr (List.mem_map_of_mem hc)
        · simp [isDestructiveMigration, MigrationOp.isDestructive] at h
  · rintro (⟨⟨extra, rfl⟩, hextra⟩ | ⟨hall, hnull⟩)
    · rw [List.drop_left] at hextra
      rw [planTableMigration_extend name s extra hne ht hextra]
      simp [isDestructiveMigration, MigrationOp.isDestructive]
    · have hcopied : ∀ c ∈ s, c.name ∈ copyColumns s t := by
        intro c hc
        rcases List.any_eq_true.mp (List.all_eq_true.mp hall c hc) with ⟨b, hb, hcan⟩
        exact mem_copyColumns.mpr ⟨c, hc, b, hb, hcan, (canCopyColumn_name hcan).symm⟩
      simp only [planTableMigration]
      split
      · rfl
      · split
        · next halter =>
          have hdrop : droppedColumns s t = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro c hc hnot
            rcases List.any_eq_true.mp (List.all_eq_true.mp hall c hc) with ⟨b, hb, hcan⟩
            have hname := canCopyColumn_name hcan
            simp only [canAlterInPlace, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at halter
            rcases halter with ⟨⟨⟨_, htake⟩, _⟩, hadd⟩
            rw [← List.take_append_drop (keptColumns s t).length t, htake] at hb
            rcases List.mem_append.mp hb with hk | ha
            · have hk' := List.mem_filter.mp hk
              have := eq_of_name_eq hndS hk'.1 hc hname.symm
              rw [← this, hk'.2] at hnot
              cases hnot
            · have hfresh := (hadd b ha).2
              rw [← hname, List.contains_iff_mem.mpr (List.mem_map_of_mem hc)] at hfresh
              cases hfresh
          rw [hdrop, List.map_nil, List.nil_append, isDestructiveMigration, List.any_map]
          exact List.any_eq_false.mpr fun _ _ => by simp [MigrationOp.isDestructive]
        · have hrebuild : canRebuild s t (copyColumns s t) = true := by
            simp only [canRebuild, Bool.and_eq_true, List.all_eq_true]
            refine ⟨⟨?_, fun n hn => ?_⟩, fun b hb => ?_⟩
            · cases s with
              | nil => simp at hne
              | cons c cs =>
                have := hcopied c List.mem_cons_self
                cases hcc : copyColumns (c :: cs) t with
                | nil => rw [hcc] at this; cases this
                | cons _ _ => rfl
            · rcases mem_copyColumns.mp hn with ⟨c, hc, b, hb, hcan, hbn⟩
              refine List.any_eq_true.mpr ⟨c, hc, ?_⟩
              simp only [Bool.and_eq_true, beq_iff_eq]
              exact ⟨(canCopyColumn_name hcan).trans hbn, List.any_eq_true.mpr ⟨b, hb, hcan⟩⟩
            · have hor := List.all_eq_true.mp hnull b hb
              rw [Bool.or_eq_true] at hor ⊢
              refine hor.imp (fun hm => ?_) id
              rcases List.mem_map.mp (List.contains_iff_mem.mp hm) with ⟨c, hc, hcn⟩
              exact List.contains_iff_mem.mpr (hcn ▸ hcopied c hc)
          have hlost : lostColumns s (copyColumns s t) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro n hn
            rcases List.mem_map.mp hn with ⟨c, hc, rfl⟩
            simp [hcopied c hc]
          simp [hrebuild, hlost, isDestructiveMigration, MigrationOp.isDestructive]

/-! ## Row preservation of table rebuilds -/

/-- Value of the named column in a row laid out as `s`. -/
def Schema.cell : Schema → List SqlValue → String → Option SqlValue
  | c :: cs, v :: vs, n => if c.name == n then some v else Schema.cell cs vs n
  | _, _, _ => none

/-- The row that `emitCopyRows` inserts for `row`: copied columns keep their value, and every other
column of `target` is `NULL`. -/
def rebuildRow (current target : Schema) (copyCols : List String) (row : List SqlValue) :
    List SqlValue :=
  target.map fun c =>
    if copyCols.contains c.name then (Schema.cell current row c.name).getD .null else .null

private theorem cell_map (t : Schema) (f : ColumnDef → SqlValue) (hnd : (t.map (·.name)).Nodup)
    {c : ColumnDef} (hc : c ∈ t) : Schema.cell t (t.map f) c.name = some (f c) := by
  induction t with
  | nil => cases hc
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, Schema.cell]
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp
    · have hneq : d.name ≠ c.name := fun h => hnd.1 (h ▸ List.mem_map_of_mem hc')
      simp only [beq_false_of_ne hneq, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hc'

private theorem cell_of_conforms (s : Schema) (row : List SqlValue)
    (hnd : (s.map (·.name)).Nodup) (hrow : conforms s row = true) {c : ColumnDef} (hc : c ∈ s) :
    ∃ v, Schema.cell s row c.name = some v ∧ v.matchesType c.sqlType = true := by
  induction s generalizing row with
  | nil => cases hc
  | cons d ds ih =>
    cases row with
    | nil => cases hrow
    | cons v vs =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [conforms, Bool.and_eq_true] at hrow
      simp only [Schema.cell]
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨v, by simp, hrow.1⟩
      · have hneq : d.name ≠ c.name := fun h => hnd.1 (h ▸ List.mem_map_of_mem hc')
        simp only [beq_false_of_ne hneq, Bool.false_eq_true, ↓reduceIte]
        exact ih vs hnd.2 hrow.2 hc'

private theorem conforms_map (t : Schema) (f : ColumnDef → SqlValue)
    (h : ∀ c ∈ t, (f c).matchesType c.sqlType = true) : conforms t (t.map f) = true := by
  induction t with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, conforms, Bool.and_eq_true]
    exact ⟨h d List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

/-- `canCopyColumn` holds exactly for columns of the same name and type where a nullable column is
not narrowed to one that rejects `NULL`. -/
theorem canCopyColumn_iff (a b : ColumnDef) :
    canCopyColumn a b = true ↔
      a.name = b.name ∧ a.sqlType.prim = b.sqlType.prim ∧
        (a.sqlType.nullable = true → acceptsNull b = true) := by
  cases hn : a.sqlType.nullable <;> simp [canCopyColumn, hn, and_assoc]

/-- Every value stored in a column can be stored in a column it can be copied to. -/
theorem matchesType_of_canCopyColumn {a b : ColumnDef} {v : SqlValue}
    (h : canCopyColumn a b = true) (hv : v.matchesType a.sqlType = true) :
    v.matchesType b.sqlType = true := by
  rcases a with ⟨_, ⟨p, nb⟩, _, _⟩
  rcases b with ⟨_, ⟨q, mb⟩, ct, _⟩
  simp only [canCopyColumn, acceptsNull, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  rcases h with ⟨⟨_, rfl⟩, hnull⟩
  cases p <;> cases nb <;> cases mb <;> cases v <;> simp_all [SqlValue.matchesType]

/-- A planned rebuild creates exactly the target table and reports exactly the columns it does not
copy. For every row of the current table, the rebuilt row satisfies the types and `NOT NULL`
constraints of the target, and every column that is not reported as lost keeps its value. -/
theorem planTableMigration_rebuild_preserves_data (name : String) (s t : Schema)
    (hs : validSchema s = true) (ht : validSchema t = true)
    (tableName tempName : String) (cols : Schema) (copyCols lostCols : List String)
    (hplan : .rebuildTable tableName tempName cols copyCols lostCols ∈
      planTableMigration name (some s) (some t)) :
    tableName = name ∧ tempName ≠ tableName ∧ cols = t ∧ lostCols = lostColumns s copyCols ∧
      ∀ row, conforms s row = true →
        conforms t (rebuildRow s t copyCols row) = true ∧
        ∀ c ∈ s, c.name ∉ lostCols →
          Schema.cell t (rebuildRow s t copyCols row) c.name = Schema.cell s row c.name := by
  have hndS := nodup_names_of_valid hs
  have hndT := nodup_names_of_valid ht
  simp only [planTableMigration] at hplan
  split at hplan
  · cases hplan
  · split at hplan
    · rcases List.mem_append.mp hplan with h | h <;>
        rcases List.mem_map.mp h with ⟨_, _, h'⟩ <;> cases h'
    · split at hplan
      · next hrebuild =>
        simp only [List.mem_singleton, MigrationOp.rebuildTable.injEq] at hplan
        rcases hplan with ⟨rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rebuildTempName_ne _, rfl, rfl, fun row hrow => ?_⟩
        simp only [canRebuild, Bool.and_eq_true, List.all_eq_true] at hrebuild
        constructor
        · apply conforms_map
          intro b hb
          by_cases hm : b.name ∈ copyColumns s cols
          · rcases mem_copyColumns.mp hm with ⟨c, hc, b', hb', hcan, hn⟩
            have hbb : b' = b := eq_of_name_eq hndT hb' hb hn
            subst hbb
            rcases cell_of_conforms s row hndS hrow hc with ⟨v, hv, hmatch⟩
            rw [canCopyColumn_name hcan] at hv
            simp only [List.contains_iff_mem.mpr hm, ↓reduceIte, hv, Option.getD_some]
            exact matchesType_of_canCopyColumn hcan hmatch
          · have hnc : (copyColumns s cols).contains b.name = false := by simpa using hm
            have hnull := hrebuild.2 b hb
            simp only [hnc, Bool.false_or, acceptsNull, Bool.and_eq_true] at hnull
            simp only [hnc, Bool.false_eq_true, ↓reduceIte]
            rcases b with ⟨_, ⟨p, nb⟩, _, _⟩
            cases p <;> simp_all [SqlValue.matchesType]
        · intro c hc hkept
          have hm : c.name ∈ copyColumns s cols := by
            simpa [lostColumns, List.mem_map_of_mem hc] using hkept
          rcases mem_copyColumns.mp hm with ⟨_, _, b, hb, _, hn⟩
          rcases cell_of_conforms s row hndS hrow hc with ⟨v, hv, _⟩
          have hcell := cell_map cols (fun c =>
            if (copyColumns s cols).contains c.name then (Schema.cell s row c.name).getD .null
            else .null) hndT hb
          rw [hn] at hcell
          rw [rebuildRow, hcell]
          simp only [List.contains_iff_mem.mpr hm, ↓reduceIte, hv, Option.getD_some]
      · simp at hplan

/-- Whether a hazard means that stored data is lost. -/
def MigrationHazard.isDataLoss : MigrationHazard → Bool
  | .destructiveDrop _ => true
  | .tableRebuild _ => true
  | .tableCopy _ => false
  | .notNullAddWithoutDefault _ => false

/-- The reported hazards mention data loss exactly for the operations flagged as destructive. -/
theorem classifyMigrationOp_destructive (op : MigrationOp) :
    (classifyMigrationOp op).any MigrationHazard.isDataLoss = op.isDestructive := by
  cases op with
  | addColumn t col => cases h : col.sqlType.nullable <;> simp [classifyMigrationOp, MigrationOp.isDestructive, MigrationHazard.isDataLoss, h]
  | rebuildTable t tmp cols copyCols lost =>
    cases lost <;> simp [classifyMigrationOp, MigrationOp.isDestructive, MigrationHazard.isDataLoss]
  | _ => rfl

/-- Column named by a data loss hazard. -/
def MigrationHazard.lostColumn : MigrationHazard → Option String
  | .destructiveDrop n => some n
  | _ => none

/-- The hazards of a rebuild name exactly the columns that are not copied, in order. -/
theorem classifyMigrationOp_lostColumns (t tmp : String) (cols : Schema)
    (copyCols lostCols : List String) :
    (classifyMigrationOp (.rebuildTable t tmp cols copyCols lostCols)).filterMap
      MigrationHazard.lostColumn = lostCols := by
  simp only [classifyMigrationOp, List.filterMap_cons, MigrationHazard.lostColumn,
    List.filterMap_map]
  exact List.filterMap_some

/-- A plan is destructive exactly when its combined hazard report mentions data loss. -/
theorem isDestructiveMigration_hazards (ops : List MigrationOp) :
    isDestructiveMigration ops =
      (ops.flatMap classifyMigrationOp).any MigrationHazard.isDataLoss := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [isDestructiveMigration, List.any_cons, List.flatMap_cons, List.any_append,
      classifyMigrationOp_destructive] at ih ⊢
    rw [ih]

/-- The `NOT NULL` hazard is reported exactly when the emitted `ADD COLUMN` contains `NOT NULL`. -/
theorem classifyMigrationOp_notNull (d : Dialect) (t : String) (col : ColumnDef) :
    (classifyMigrationOp (.addColumn t col)).contains (.notNullAddWithoutDefault col.name) =
      (emitMigrationOpFor d (.addColumn t col)).flatten.contains (.lex (.kw .not)) := by
  cases col with
  | mk n ty ct fk =>
    have hfk : (emitReferences fk).contains (.lex (.kw .not)) = false := by
      match fk with
      | none => rfl
      | some ⟨_, _, none⟩ => simp [emitReferences, emitOnDelete]
      | some ⟨_, _, some a⟩ => cases a <;> simp [emitReferences, emitOnDelete]
    cases ty with
    | mk p nb =>
      cases d <;> cases p <;> cases nb <;> cases ct <;>
        simp_all [classifyMigrationOp, emitMigrationOpFor, emitColumnDefFor, Dialect.typeKw]

/-! ## Emission correctness -/

/-- Migration DDL never contains bound parameters. -/
theorem emitMigrationOpFor_params (d : Dialect) (op : MigrationOp) :
    ∀ toks ∈ emitMigrationOpFor d op, tokenParams toks = [] := by
  intro toks hm
  cases op with
  | createTable t cols =>
    rcases List.mem_singleton.mp hm with rfl
    exact emitCreateTableFor_params d _
  | addColumn t col =>
    rcases List.mem_singleton.mp hm with rfl
    exact emitColumnDefFor_params d col
  | dropColumn t n =>
    rcases List.mem_singleton.mp hm with rfl
    rfl
  | recreateTable t cols =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · rfl
    · rcases List.mem_singleton.mp hm' with rfl
      exact emitCreateTableFor_params d _
  | rebuildTable t tmp cols copyCols lost =>
    simp only [emitMigrationOpFor, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact emitCreateTableFor_params d _
    · exact emitCopyRows_params _ _ _
    · rfl
    · rfl

private theorem parse_createTable (d : Dialect) (t : String) (cols : Schema)
    (ht : validIdent t = true) (hc : validSchema cols = true) :
    parseStmtFor d (emitCreateTableFor d { tableName := t, columns := cols }) =
      some (.createTable ⟨t, false, cols.map (ColumnDef.ddlNormFor d)⟩) :=
  parseStmtFor_emitStmtFor d (.createTable { tableName := t, columns := cols })
    (by simp [validRawStmt, validRawCreateTable, ht, hc])

/-- Parse-back round-trip for migration DDL in every dialect: the emitted statements determine the
operation, its table, and its column definitions. -/
theorem parseMigrationOpFor_emitMigrationOpFor (d : Dialect) (op : MigrationOp)
    (hv : validMigrationOp op = true) :
    parseMigrationOpFor d (emitMigrationOpFor d op) = some (op.ddlNormFor d) := by
  cases op with
  | createTable t cols =>
    simp only [validMigrationOp, Bool.and_eq_true] at hv
    have h := parse_createTable d t cols hv.1 hv.2
    simp only [emitMigrationOpFor]
    simp only [emitCreateTableFor, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
    simp only [parseMigrationOpFor, h, MigrationOp.ddlNormFor]
  | addColumn t col =>
    simp only [validMigrationOp, Bool.and_eq_true] at hv
    have h := parseColumnDefFor_emit d col [] hv.2 (by simp [noColumnSuffix])
    rw [List.append_nil] at h
    simp only [emitMigrationOpFor, List.cons_append, List.nil_append, parseMigrationOpFor, h,
      MigrationOp.ddlNormFor]
  | dropColumn t n => rfl
  | recreateTable t cols =>
    simp only [validMigrationOp, Bool.and_eq_true] at hv
    have h := parse_createTable d t cols hv.1 hv.2
    simp only [emitMigrationOpFor, parseMigrationOpFor, h, ↓reduceIte, MigrationOp.ddlNormFor]
  | rebuildTable t tmp cols copyCols lost =>
    simp only [validMigrationOp, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨ht, htmp⟩, _⟩, hcols⟩, hne⟩, hcopy⟩, _⟩, _⟩
    have h := parse_createTable d tmp cols htmp hcols
    have hc := parseCopyRows_emitCopyRows t tmp copyCols ht htmp hne hcopy
    simp only [emitMigrationOpFor, parseMigrationOpFor, parseRebuildFor, h, hc, and_self, ↓reduceIte,
      MigrationOp.ddlNormFor]

/-- Live normalization keeps column names, so it preserves name validity and uniqueness. -/
theorem Schema.sqliteLiveNorm_names (s : Schema) :
    (Schema.sqliteLiveNorm s).map (·.name) = s.map (·.name) := by
  simp only [Schema.sqliteLiveNorm, List.map_map]
  apply List.map_congr_left
  intro c _
  cases c with
  | mk n t ct fk => cases t with | mk p nb => cases p <;> cases ct <;> rfl

end Leanquill
