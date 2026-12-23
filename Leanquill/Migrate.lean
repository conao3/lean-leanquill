import Leanquill.Parse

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
  deriving DecidableEq, Repr, Inhabited

/-- Risk attached to a migration operation. -/
inductive MigrationHazard where
  /-- The named column and its data are removed. -/
  | destructiveDrop (colName : String)
  /-- The table is dropped and created again, so its rows are lost. -/
  | tableRebuild (tableName : String)
  /-- A `NOT NULL` column without a default is added, which fails unless the table is empty. -/
  | notNullAddWithoutDefault (colName : String)
  deriving DecidableEq, Repr, Inhabited

/-- `ALTER TABLE ... ADD COLUMN` cannot add `PRIMARY KEY` or `UNIQUE` columns. -/
def canAddColumn (col : ColumnDef) : Bool :=
  col.constraint == .none

/-- `ALTER TABLE ... DROP COLUMN` needs an existing column without `PRIMARY KEY` or `UNIQUE`,
and at least one remaining column. -/
def canDropColumn (s : Schema) (colName : String) : Bool :=
  s.any (fun c => c.name == colName && c.constraint == .none) &&
    s.any (fun c => c.name != colName)

/-- Effect of one operation on the table state. Rejected operations leave it unchanged. -/
def applyMigrationOp (state : Option Schema) (op : MigrationOp) : Option Schema :=
  match state, op with
  | none, .createTable _ cols => some cols
  | some s, .addColumn _ col =>
    if canAddColumn col && !(s.map (·.name)).contains col.name then some (s ++ [col]) else some s
  | some s, .dropColumn _ n =>
    if canDropColumn s n then some (s.filter (fun c => c.name != n)) else some s
  | some _, .recreateTable _ cols => some cols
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
the kept columns are a non-empty prefix of `target`, every dropped and added column is
unconstrained, and no added column reuses the name of an existing column with a different
definition (which would silently discard its data). -/
def canAlterInPlace (current target : Schema) : Bool :=
  let kept := keptColumns current target
  let added := target.drop kept.length
  !kept.isEmpty &&
    target.take kept.length == kept &&
    (droppedColumns current target).all canAddColumn &&
    added.all (fun c => canAddColumn c && !(current.map (·.name)).contains c.name)

/-- Plan the operations turning `current` into `target` for one table. A missing target schema
plans nothing: whole tables are never dropped. -/
def planTableMigration (tableName : String) (current target : Option Schema) : List MigrationOp :=
  match current, target with
  | _, none => []
  | none, some t => [.createTable tableName t]
  | some c, some t =>
    if c = t then []
    else if canAlterInPlace c t then
      (droppedColumns c t).map (fun d => .dropColumn tableName d.name) ++
        (t.drop (keptColumns c t).length).map (.addColumn tableName)
    else [.recreateTable tableName t]

/-- List the hazards of one operation. -/
def classifyMigrationOp : MigrationOp → List MigrationHazard
  | .createTable _ _ => []
  | .addColumn _ col => if col.sqlType.nullable then [] else [.notNullAddWithoutDefault col.name]
  | .dropColumn _ n => [.destructiveDrop n]
  | .recreateTable t _ => [.tableRebuild t]

/-- Whether an operation discards stored data. -/
def MigrationOp.isDestructive : MigrationOp → Bool
  | .dropColumn _ _ => true
  | .recreateTable _ _ => true
  | _ => false

/-- Whether a plan contains an operation that discards stored data. -/
def isDestructiveMigration (ops : List MigrationOp) : Bool :=
  ops.any MigrationOp.isDestructive

/-! ## DDL emission through the shared token pipeline -/

/-- Structural validity of the identifiers and schemas used by an operation. -/
def validMigrationOp : MigrationOp → Bool
  | .createTable t cols => validIdent t && validSchema cols
  | .addColumn t col => validIdent t && validIdent col.name
  | .dropColumn t n => validIdent t && validIdent n
  | .recreateTable t cols => validIdent t && validSchema cols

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

/-- Independent parser recovering a migration operation from its DDL statements. -/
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
  | _ => none

/-- The operation denoted by the DDL emitted for dialect `d` (see `ColumnDef.ddlNormFor`). -/
def MigrationOp.ddlNormFor (d : Dialect) : MigrationOp → MigrationOp
  | .createTable t cols => .createTable t (cols.map (ColumnDef.ddlNormFor d))
  | .addColumn t col => .addColumn t (col.ddlNormFor d)
  | .dropColumn t n => .dropColumn t n
  | .recreateTable t cols => .recreateTable t (cols.map (ColumnDef.ddlNormFor d))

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

/-- Dropping unconstrained columns one by one removes exactly those columns, as long as some
column survives. -/
private theorem applyMigrationPlan_drops (name : String) (ds s : Schema)
    (hnd : (s.map (·.name)).Nodup) (hndD : (ds.map (·.name)).Nodup)
    (hsub : ∀ d ∈ ds, d ∈ s) (hcon : ∀ d ∈ ds, canAddColumn d = true)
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
      · simpa [canAddColumn] using hcon d List.mem_cons_self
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

/-- Adding fresh unconstrained columns appends them in order. -/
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
      · rfl

/-- Removing unconstrained columns by name and appending fresh unconstrained columns is planned
as exactly one `DROP COLUMN` per removed column in table order, followed by one `ADD COLUMN` per
new column in target order, as long as some column remains. -/
theorem planTableMigration_alter (name : String) (s extra : Schema) (removed : List String)
    (hs : (s.filter (fun c => !removed.contains c.name)).isEmpty = false)
    (hdrop : (s.filter (fun c => removed.contains c.name)).all canAddColumn = true)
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

/-- A pure extension by unconstrained columns is planned as exactly one `ADD COLUMN` per new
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

/-- `isDestructiveMigration` flags exactly the plans containing `DROP COLUMN` or a table rebuild. -/
theorem destructive_ops_flagged (ops : List MigrationOp) :
    (∃ op ∈ ops, match op with
      | .dropColumn _ _ | .recreateTable _ _ => True
      | _ => False) ↔ isDestructiveMigration ops = true := by
  simp only [isDestructiveMigration, List.any_eq_true]
  constructor
  · rintro ⟨op, hm, h⟩
    refine ⟨op, hm, ?_⟩
    cases op <;> first | rfl | cases h
  · rintro ⟨op, hm, h⟩
    refine ⟨op, hm, ?_⟩
    cases op <;> first | trivial | cases h

/-- A plan keeps all stored data exactly when the target extends the current schema with
unconstrained columns. Every other change is reported as destructive. -/
theorem planTableMigration_nondestructive_iff (name : String) (s t : Schema)
    (hs : validSchema s = true) (ht : validSchema t = true) :
    isDestructiveMigration (planTableMigration name (some s) (some t)) = false ↔
      s.isPrefixOf t = true ∧ (t.drop s.length).all canAddColumn = true := by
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
      · simp [isDestructiveMigration, MigrationOp.isDestructive] at h
  · rintro ⟨⟨extra, rfl⟩, hextra⟩
    rw [List.drop_left] at hextra
    rw [planTableMigration_extend name s extra hne ht hextra]
    simp [isDestructiveMigration, MigrationOp.isDestructive]

/-- Whether a hazard means that stored data is lost. -/
def MigrationHazard.isDataLoss : MigrationHazard → Bool
  | .destructiveDrop _ => true
  | .tableRebuild _ => true
  | .notNullAddWithoutDefault _ => false

/-- The reported hazards mention data loss exactly for the operations flagged as destructive. -/
theorem classifyMigrationOp_destructive (op : MigrationOp) :
    (classifyMigrationOp op).any MigrationHazard.isDataLoss = op.isDestructive := by
  cases op with
  | addColumn t col => cases h : col.sqlType.nullable <;> simp [classifyMigrationOp, MigrationOp.isDestructive, MigrationHazard.isDataLoss, h]
  | _ => rfl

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
  | mk n ty ct =>
    cases ty with
    | mk p nb =>
      cases d <;> cases p <;> cases nb <;> cases ct <;>
        simp [classifyMigrationOp, emitMigrationOpFor, emitColumnDefFor, Dialect.typeKw]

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
    have h := parseColumnDefFor_emit d col [] hv.2 ⟨by simp, by simp, by simp⟩
    rw [List.append_nil] at h
    simp only [emitMigrationOpFor, List.cons_append, List.nil_append, parseMigrationOpFor, h,
      MigrationOp.ddlNormFor]
  | dropColumn t n => rfl
  | recreateTable t cols =>
    simp only [validMigrationOp, Bool.and_eq_true] at hv
    have h := parse_createTable d t cols hv.1 hv.2
    simp only [emitMigrationOpFor, parseMigrationOpFor, h, ↓reduceIte, MigrationOp.ddlNormFor]

/-- Live normalization keeps column names, so it preserves name validity and uniqueness. -/
theorem Schema.sqliteLiveNorm_names (s : Schema) :
    (Schema.sqliteLiveNorm s).map (·.name) = s.map (·.name) := by
  simp only [Schema.sqliteLiveNorm, List.map_map]
  apply List.map_congr_left
  intro c _
  cases c with
  | mk n t ct => cases t with | mk p nb => cases p <;> cases ct <;> rfl

end Leanquill
