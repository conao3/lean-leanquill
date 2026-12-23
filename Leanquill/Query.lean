import Leanquill.AggExpr
import Leanquill.Compile

namespace Leanquill

/-! ## Scope monotonicity lemmas -/

theorem Scope.lookupCol_cons_fresh {sc : Scope} {a' : String} {l' : Bool} {s' : Schema}
    {a n : String} {t : SqlType}
    (hfresh : Scope.fresh sc a' = true)
    (hlook : Scope.lookupCol sc a n = some t) :
    Scope.lookupCol ((a', l', s') :: sc) a n = some t := by
  have hne : a' ≠ a := by
    intro heq
    subst heq
    have hmem : a' ∈ sc.map (·.1) := by
      clear hfresh
      induction sc with
      | nil => simp [Scope.lookupCol] at hlook
      | cons e rest ih =>
        rcases e with ⟨ea, el, es⟩
        simp only [Scope.lookupCol] at hlook
        by_cases h : ea == a'
        · have heq' : ea = a' := beq_iff_eq.mp h
          subst heq'
          exact List.mem_cons_self
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at hlook
          exact List.mem_cons_of_mem _ (ih hlook)
    simp only [Scope.fresh, Bool.not_eq_true'] at hfresh
    have hc : (sc.map (·.1)).contains a' = true := List.contains_iff_mem.mpr hmem
    rw [hc] at hfresh
    cases hfresh
  simp [Scope.lookupCol, beq_false_of_ne hne, hlook]

theorem checkRawExpr_cons_fresh {sc : Scope} {a' : String} {l' : Bool} {s' : Schema}
    {e : RawExpr} {t : SqlType}
    (hfresh : Scope.fresh sc a' = true)
    (hchk : checkRawExpr sc e = .ok t) :
    checkRawExpr ((a', l', s') :: sc) e = .ok t := by
  induction e generalizing t with
  | col a n =>
    simp only [checkRawExpr] at hchk ⊢
    cases hl : Scope.lookupCol sc a n with
    | none => rw [hl] at hchk; cases hchk
    | some ty =>
      rw [hl] at hchk
      cases hchk
      rw [Scope.lookupCol_cons_fresh hfresh hl]
  | param p =>
    exact hchk
  | bin op l r ihl ihr =>
    simp only [checkRawExpr, bind, Except.bind] at hchk ⊢
    cases hcl : checkRawExpr sc l with
    | error err => rw [hcl] at hchk; cases hchk
    | ok tl =>
      rw [hcl] at hchk
      rw [ihl hcl]
      cases hcr : checkRawExpr sc r with
      | error err => rw [hcr] at hchk; cases hchk
      | ok tr =>
        rw [hcr] at hchk
        rw [ihr hcr]
        exact hchk
  | not e ih =>
    simp only [checkRawExpr, bind, Except.bind] at hchk ⊢
    cases hc : checkRawExpr sc e with
    | error err => rw [hc] at hchk; cases hchk
    | ok te =>
      rw [hc] at hchk
      rw [ih hc]
      exact hchk
  | isNull e ih =>
    simp only [checkRawExpr, bind, Except.bind] at hchk ⊢
    cases hc : checkRawExpr sc e with
    | error err => rw [hc] at hchk; cases hchk
    | ok te =>
      rw [hc] at hchk
      rw [ih hc]
      exact hchk
  | isNotNull e ih =>
    simp only [checkRawExpr, bind, Except.bind] at hchk ⊢
    cases hc : checkRawExpr sc e with
    | error err => rw [hc] at hchk; cases hchk
    | ok te =>
      rw [hc] at hchk
      rw [ih hc]
      exact hchk
  | coalesce l r ihl ihr =>
    simp only [checkRawExpr, bind, Except.bind] at hchk ⊢
    cases hcl : checkRawExpr sc l with
    | error err => rw [hcl] at hchk; cases hchk
    | ok tl =>
      rw [hcl] at hchk
      rw [ihl hcl]
      cases hcr : checkRawExpr sc r with
      | error err => rw [hcr] at hchk; cases hchk
      | ok tr =>
        rw [hcr] at hchk
        rw [ihr hcr]
        exact hchk
  | inList e hd tl ih =>
    simp only [checkRawExpr, bind, Except.bind] at hchk ⊢
    cases hc : checkRawExpr sc e with
    | error err => rw [hc] at hchk; cases hchk
    | ok te =>
      rw [hc] at hchk
      rw [ih hc]
      exact hchk
  | boolLit b =>
    exact hchk
  | countAll =>
    exact hchk
  | agg op e ih =>
    simp only [checkRawExpr, bind, Except.bind] at hchk ⊢
    cases hc : checkRawExpr sc e with
    | error err => rw [hc] at hchk; cases hchk
    | ok te =>
      rw [hc] at hchk
      rw [ih hc]
      exact hchk

theorem lowerExpr_valid {sc : Scope} {t : SqlType} (e : Expr sc t)
    (hwf : Scope.wellFormed sc = true) :
    validRawExpr (lowerExpr e) = true := by
  induction e with
  | @col a n ty inst =>
    rcases inst.mem with ⟨isNull, s, hmSc, c, hmS, hn, _⟩
    simp only [Scope.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwf
    have hentry := hwf.2 (a, isNull, s) hmSc
    have hcol := List.all_eq_true.mp (all_validIdent_of_validSchema hentry.2) c hmS
    rw [hn] at hcol
    simp [lowerExpr, validRawExpr, hentry.1, hcol]
  | param _ => rfl
  | eq l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | ne l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | lt l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | le l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | gt l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | ge l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | and l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | or l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | not e ih => simp [lowerExpr, validRawExpr, ih]
  | add l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | sub l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | mul l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | like l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | isNull e ih => simp [lowerExpr, validRawExpr, ih]
  | isNotNull e ih => simp [lowerExpr, validRawExpr, ih]
  | coalesce l r ihl ihr => simp [lowerExpr, validRawExpr, ihl, ihr]
  | inList e _ _ ih => simp [lowerExpr, validRawExpr, ih]
  | boolLit _ => rfl

/-- Every typed scalar expression lowers to a valid aggregate-free `RawExpr`. -/
theorem lowerExpr_scalar {sc : Scope} {t : SqlType} (e : Expr sc t)
    (hwf : Scope.wellFormed sc = true) :
    validScalarExpr (lowerExpr e) = true := by
  simp [validScalarExpr, lowerExpr_valid e hwf, lowerExpr_hasAgg]

theorem lowerAggExpr_valid {sc : Scope} {t : SqlType} (e : AggExpr sc t)
    (hwf : Scope.wellFormed sc = true) :
    validRawExpr (lowerAggExpr e) = true := by
  induction e with
  | expr e => exact lowerExpr_valid e hwf
  | countAll => rfl
  | count e => simp [lowerAggExpr, validRawExpr, lowerExpr_valid e hwf, lowerExpr_hasAgg]
  | sum e => simp [lowerAggExpr, validRawExpr, lowerExpr_valid e hwf, lowerExpr_hasAgg]
  | min e => simp [lowerAggExpr, validRawExpr, lowerExpr_valid e hwf, lowerExpr_hasAgg]
  | max e => simp [lowerAggExpr, validRawExpr, lowerExpr_valid e hwf, lowerExpr_hasAgg]
  | not _ ih => simp [lowerAggExpr, validRawExpr, ih]
  | isNull _ ih => simp [lowerAggExpr, validRawExpr, ih]
  | isNotNull _ ih => simp [lowerAggExpr, validRawExpr, ih]
  | _ _ _ ihl ihr => simp [lowerAggExpr, validRawExpr, ihl, ihr]

theorem Scope.wellFormed_cons {sc : Scope} {a : String} {l : Bool} {s : Schema}
    (hwf : Scope.wellFormed sc = true)
    (hfresh : Scope.fresh sc a = true)
    (hva : validIdent a = true)
    (hvs : validSchema s = true) :
    Scope.wellFormed ((a, l, s) :: sc) = true := by
  simp only [Scope.wellFormed, Scope.fresh, List.map_cons, uniqueNames, List.all_cons,
    Bool.and_eq_true] at hwf hfresh ⊢
  exact ⟨⟨hfresh, hwf.1⟩, ⟨hva, hvs⟩, hwf.2⟩

/-! ## Typed Projection -/

/-- Typed projection list indexing the exact output `Schema`. -/
inductive Projection (sc : Scope) : Schema → Type where
  | single {t : SqlType} (alias : String) (e : Expr sc t)
      (hvalid : validIdent alias = true := by decide) :
      Projection sc [⟨alias, t, .none, none⟩]
  | cons {t : SqlType} {rest : Schema} (alias : String) (e : Expr sc t)
      (tail : Projection sc rest)
      (hvalid : validIdent alias = true := by decide)
      (hfresh : (rest.map (·.name)).contains alias = false := by decide) :
      Projection sc (⟨alias, t, .none, none⟩ :: rest)

def lowerProjection {sc : Scope} {out : Schema} : Projection sc out → List RawProj
  | .single a e _ => [⟨lowerExpr e, a⟩]
  | .cons a e tail _ _ => ⟨lowerExpr e, a⟩ :: lowerProjection tail

theorem lowerProjection_nonempty {sc : Scope} {out : Schema} (p : Projection sc out) :
    (lowerProjection p).isEmpty = false := by
  cases p <;> rfl

theorem lowerProjection_names {sc : Scope} {out : Schema} (p : Projection sc out) :
    (lowerProjection p).map (·.alias) = out.map (·.name) := by
  induction p with
  | single a e _ => rfl
  | cons a e tail _ _ ih => simp [lowerProjection, ih]

theorem lowerProjection_uniqueNames {sc : Scope} {out : Schema} (p : Projection sc out) :
    uniqueNames (out.map (·.name)) = true := by
  induction p with
  | single a e _ => rfl
  | cons a e tail _ hfresh ih =>
    simp only [List.map_cons, uniqueNames, hfresh, Bool.not_false, ih, Bool.and_self]

theorem lowerProjection_returning {sc : Scope} {out : Schema} (p : Projection sc out)
    (hwf : Scope.wellFormed sc = true) :
    (lowerProjection p).all validRawReturning = true := by
  induction p with
  | single a e hvalid =>
    simp [lowerProjection, validRawReturning, hvalid, lowerExpr_scalar e hwf]
  | cons a e tail hvalid _ ih =>
    simp [lowerProjection, validRawReturning, hvalid, lowerExpr_scalar e hwf, ih]

private theorem all_proj_of_returning {ps : List RawProj}
    (h : ps.all validRawReturning = true) : ps.all validRawProj = true :=
  List.all_eq_true.mpr fun p hm => validRawProj_of_returning (List.all_eq_true.mp h p hm)

private theorem any_hasAgg_of_returning {ps : List RawProj}
    (h : ps.all validRawReturning = true) : ps.any (·.expr.hasAgg) = false := by
  apply List.any_eq_false.mpr
  intro p hm
  have hp := List.all_eq_true.mp h p hm
  simp only [validRawReturning, Bool.and_eq_true] at hp
  simp [hasAgg_of_scalar hp.2]

theorem lowerProjection_valid {sc : Scope} {out : Schema} (p : Projection sc out)
    (hwf : Scope.wellFormed sc = true) :
    (lowerProjection p).all validRawProj = true :=
  all_proj_of_returning (lowerProjection_returning p hwf)

theorem lowerProjection_check {sc : Scope} {out : Schema} (p : Projection sc out)
    (hwf : Scope.wellFormed sc = true) :
    checkRawProjections sc (lowerProjection p) = .ok out := by
  induction p with
  | single a e hvalid =>
    simp [lowerProjection, checkRawProjections, hvalid, lowerExpr_check e hwf, bind, Except.bind]
  | cons a e tail hvalid _ ih =>
    simp [lowerProjection, checkRawProjections, hvalid, lowerExpr_check e hwf, ih, bind, Except.bind]

/-- Typed projection list that may contain aggregate calls, used by `SelectBuilder.selectAgg`. -/
inductive AggProjection (sc : Scope) : Schema → Type where
  | single {t : SqlType} (alias : String) (e : AggExpr sc t)
      (hvalid : validIdent alias = true := by decide) :
      AggProjection sc [⟨alias, t, .none, none⟩]
  | cons {t : SqlType} {rest : Schema} (alias : String) (e : AggExpr sc t)
      (tail : AggProjection sc rest)
      (hvalid : validIdent alias = true := by decide)
      (hfresh : (rest.map (·.name)).contains alias = false := by decide) :
      AggProjection sc (⟨alias, t, .none, none⟩ :: rest)

def lowerAggProjection {sc : Scope} {out : Schema} : AggProjection sc out → List RawProj
  | .single a e _ => [⟨lowerAggExpr e, a⟩]
  | .cons a e tail _ _ => ⟨lowerAggExpr e, a⟩ :: lowerAggProjection tail

theorem lowerAggProjection_nonempty {sc : Scope} {out : Schema} (p : AggProjection sc out) :
    (lowerAggProjection p).isEmpty = false := by
  cases p <;> rfl

theorem lowerAggProjection_names {sc : Scope} {out : Schema} (p : AggProjection sc out) :
    (lowerAggProjection p).map (·.alias) = out.map (·.name) := by
  induction p with
  | single a e _ => rfl
  | cons a e tail _ _ ih => simp [lowerAggProjection, ih]

theorem lowerAggProjection_uniqueNames {sc : Scope} {out : Schema} (p : AggProjection sc out) :
    uniqueNames (out.map (·.name)) = true := by
  induction p with
  | single a e _ => rfl
  | cons a e tail _ hfresh ih =>
    simp only [List.map_cons, uniqueNames, hfresh, Bool.not_false, ih, Bool.and_self]

theorem lowerAggProjection_valid {sc : Scope} {out : Schema} (p : AggProjection sc out)
    (hwf : Scope.wellFormed sc = true) :
    (lowerAggProjection p).all validRawProj = true := by
  induction p with
  | single a e hvalid =>
    simp [lowerAggProjection, validRawProj, hvalid, lowerAggExpr_valid e hwf]
  | cons a e tail hvalid _ ih =>
    simp [lowerAggProjection, validRawProj, hvalid, lowerAggExpr_valid e hwf, ih]

theorem lowerAggProjection_check {sc : Scope} {out : Schema} (p : AggProjection sc out)
    (hwf : Scope.wellFormed sc = true) :
    checkRawProjections sc (lowerAggProjection p) = .ok out := by
  induction p with
  | single a e hvalid =>
    simp [lowerAggProjection, checkRawProjections, hvalid, lowerAggExpr_check e hwf, bind, Except.bind]
  | cons a e tail hvalid _ ih =>
    simp [lowerAggProjection, checkRawProjections, hvalid, lowerAggExpr_check e hwf, ih, bind, Except.bind]

/-- Drop column constraints and foreign keys, which do not apply to result schemas. -/
@[reducible] def Schema.stripConstraints : Schema → Schema
  | [] => []
  | c :: cs => ⟨c.name, c.sqlType, .none, none⟩ :: Schema.stripConstraints cs

theorem Schema.stripConstraints_eq_map (s : Schema) :
    Schema.stripConstraints s = s.map (fun c => ⟨c.name, c.sqlType, .none, none⟩) := by
  induction s with
  | nil => rfl
  | cons c cs ih => simp [Schema.stripConstraints, ih]

theorem Schema.stripConstraints_names (s : Schema) :
    (Schema.stripConstraints s).map (·.name) = s.map (·.name) := by
  induction s with
  | nil => rfl
  | cons c cs ih => simp [Schema.stripConstraints, ih]

private def schemaRawProjs (alias : String) (s : Schema) : List RawProj :=
  s.map (fun c => ⟨.col alias c.name, c.name⟩)

private theorem schemaRawProjs_returning (alias : String) (s : Schema)
    (hva : validIdent alias = true) (hvs : validSchema s = true) :
    (schemaRawProjs alias s).all validRawReturning = true := by
  have hvalidCols : s.all (fun c => validIdent c.name) = true :=
    all_validIdent_of_validSchema hvs
  apply List.all_eq_true.mpr
  intro p hp
  rcases List.mem_map.mp hp with ⟨c, hmc, rfl⟩
  have hvc := List.all_eq_true.mp hvalidCols c hmc
  simp [validRawReturning, validScalarExpr, validRawExpr, RawExpr.hasAgg, hva, hvc]

/-! ## SELECT Builder and Typed Query -/

/-- `SELECT` builder over `sc`. `grouped` becomes `true` once `groupBy`, `having`, or
`orderByAgg` makes the query an aggregate query, which must be finalized with `selectAgg`. -/
structure SelectBuilder (sc : Scope) (grouped : Bool := false) : Type where
  fromTable : String
  fromAlias : String
  joins : List RawJoin := []
  whereCond : Option RawExpr := none
  groups : List RawExpr := []
  havingCond : Option RawExpr := none
  orders : List RawOrder := []
  limOff : Option LimitOffset := none
  scopeWf : Scope.wellFormed sc = true
  validFrom : validIdent fromTable = true ∧ validIdent fromAlias = true
  joinsOk : ∀ j ∈ joins, validRawJoin j = true ∧ ∃ b, checkRawExpr sc j.onCond = .ok ⟨.bool, b⟩
  whereOk : ∀ w, whereCond = some w → validScalarExpr w = true ∧ ∃ b, checkRawExpr sc w = .ok ⟨.bool, b⟩
  groupsOk : ∀ e ∈ groups, validScalarExpr e = true ∧ ∃ t, checkRawExpr sc e = .ok t
  havingOk : ∀ h, havingCond = some h → validRawExpr h = true ∧ ∃ b, checkRawExpr sc h = .ok ⟨.bool, b⟩
  ordersOk : ∀ o ∈ orders, validRawOrder o = true ∧ ∃ t, checkRawExpr sc o.expr = .ok t
  plainOk : grouped = false → groups = [] ∧ havingCond = none ∧ ∀ o ∈ orders, o.expr.hasAgg = false

structure SelectQuery (sc : Scope) (out : Schema) where
  raw : RawSelect
  scopeWf : Scope.wellFormed sc = true
  rawValid : validRawSelect raw = true
  rawChecked : checkRawSelect sc raw = .ok out
  projNamesEq : raw.projections.map (·.alias) = out.map (·.name)

def SelectQuery.toRaw {sc : Scope} {out : Schema} (q : SelectQuery sc out) : RawStmt :=
  .select q.raw

/-- Compile for an explicit SQL dialect. -/
def SelectQuery.compileFor (d : Dialect) {sc : Scope} {out : Schema} (q : SelectQuery sc out) :
    Except CompileError CompiledSql :=
  compileRawFor d q.toRaw

/-- Compile for SQLite. -/
def SelectQuery.compile {sc : Scope} {out : Schema} (q : SelectQuery sc out) :
    Except CompileError CompiledSql :=
  q.compileFor .sqlite

/-- Start a `SELECT` builder from a declared table using its own name as alias. -/
def fromTable {name : String} {s : Schema} (t : Table name s) :
    SelectBuilder [(name, false, s)] where
  fromTable := name
  fromAlias := name
  scopeWf := by
    simp [Scope.wellFormed, uniqueNames, t.validName, t.validCols]
  validFrom := ⟨t.validName, t.validName⟩
  joinsOk := by intro j hm; cases hm
  whereOk := by intro w h; cases h
  groupsOk := by intro e hm; cases hm
  havingOk := by intro h hh; cases hh
  ordersOk := by intro o hm; cases hm
  plainOk := by intro _; exact ⟨rfl, rfl, by intro o hm; cases hm⟩

/-- Start a `SELECT` builder from a declared table with an explicit alias. -/
def fromTableAs {name : String} {s : Schema} (t : Table name s) (alias : String)
    (hvalid : validIdent alias = true := by decide) :
    SelectBuilder [(alias, false, s)] where
  fromTable := name
  fromAlias := alias
  scopeWf := by
    simp [Scope.wellFormed, uniqueNames, hvalid, t.validCols]
  validFrom := ⟨t.validName, hvalid⟩
  joinsOk := by intro j hm; cases hm
  whereOk := by intro w h; cases h
  groupsOk := by intro e hm; cases hm
  havingOk := by intro h hh; cases hh
  ordersOk := by intro o hm; cases hm
  plainOk := by intro _; exact ⟨rfl, rfl, by intro o hm; cases hm⟩

private theorem validScalarExpr_and {l r : RawExpr}
    (hl : validScalarExpr l = true) (hr : validScalarExpr r = true) :
    validScalarExpr (.bin .and l r) = true := by
  simp only [validScalarExpr, Bool.and_eq_true] at hl hr
  simp only [Bool.not_eq_true'] at hl hr
  simp [validScalarExpr, validRawExpr, RawExpr.hasAgg, hl.1, hl.2, hr.1, hr.2]

namespace SelectBuilder

private def addJoin {sc : Scope} {name : String} {s : Schema} {b g : Bool}
    (kind : JoinKind) (isNull : Bool)
    (q : SelectBuilder sc g) (t : Table name s) (alias : String)
    (onCond : Ref ((alias, isNull, s) :: sc) → Expr ((alias, isNull, s) :: sc) ⟨.bool, b⟩)
    (hvalid : validIdent alias = true)
    (hfresh : Scope.fresh sc alias = true) :
    SelectBuilder ((alias, isNull, s) :: sc) g :=
  let sc' : Scope := (alias, isNull, s) :: sc
  let hwf' : Scope.wellFormed sc' = true :=
    Scope.wellFormed_cons q.scopeWf hfresh hvalid t.validCols
  let onExpr := onCond ⟨⟩
  let rawJ : RawJoin := ⟨kind, name, alias, lowerExpr onExpr⟩
  { fromTable := q.fromTable
    fromAlias := q.fromAlias
    joins := q.joins ++ [rawJ]
    whereCond := q.whereCond
    groups := q.groups
    havingCond := q.havingCond
    orders := q.orders
    limOff := q.limOff
    scopeWf := hwf'
    validFrom := q.validFrom
    joinsOk := by
      intro j hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · rcases q.joinsOk j hm1 with ⟨hv, ⟨bj, hchk⟩⟩
        exact ⟨hv, ⟨bj, checkRawExpr_cons_fresh hfresh hchk⟩⟩
      · rcases List.mem_singleton.mp hm2 with rfl
        refine ⟨?_, ⟨b, lowerExpr_check onExpr hwf'⟩⟩
        simp [rawJ, validRawJoin, t.validName, hvalid, lowerExpr_scalar onExpr hwf']
    whereOk := by
      intro w hw
      rcases q.whereOk w hw with ⟨hv, ⟨bw, hchk⟩⟩
      exact ⟨hv, ⟨bw, checkRawExpr_cons_fresh hfresh hchk⟩⟩
    groupsOk := by
      intro e hm
      rcases q.groupsOk e hm with ⟨hv, ⟨te, hchk⟩⟩
      exact ⟨hv, ⟨te, checkRawExpr_cons_fresh hfresh hchk⟩⟩
    havingOk := by
      intro h hh
      rcases q.havingOk h hh with ⟨hv, ⟨bh, hchk⟩⟩
      exact ⟨hv, ⟨bh, checkRawExpr_cons_fresh hfresh hchk⟩⟩
    ordersOk := by
      intro o hm
      rcases q.ordersOk o hm with ⟨hv, ⟨to', hchk⟩⟩
      exact ⟨hv, ⟨to', checkRawExpr_cons_fresh hfresh hchk⟩⟩
    plainOk := q.plainOk }

/-- `INNER JOIN` a table using its own name as alias. -/
def innerJoin {sc : Scope} {name : String} {s : Schema} {b g : Bool}
    (q : SelectBuilder sc g) (t : Table name s)
    (onCond : Ref ((name, false, s) :: sc) → Expr ((name, false, s) :: sc) ⟨.bool, b⟩)
    (hfresh : Scope.fresh sc name = true := by decide) :
    SelectBuilder ((name, false, s) :: sc) g :=
  addJoin .inner false q t name onCond t.validName hfresh

/-- `INNER JOIN` a table under an explicit alias (supports self-joins). -/
def innerJoinAs {sc : Scope} {name : String} {s : Schema} {b g : Bool}
    (q : SelectBuilder sc g) (t : Table name s) (alias : String)
    (onCond : Ref ((alias, false, s) :: sc) → Expr ((alias, false, s) :: sc) ⟨.bool, b⟩)
    (hvalid : validIdent alias = true := by decide)
    (hfresh : Scope.fresh sc alias = true := by decide) :
    SelectBuilder ((alias, false, s) :: sc) g :=
  addJoin .inner false q t alias onCond hvalid hfresh

/-- `LEFT JOIN` a table; all right-hand columns automatically become nullable in the scope. -/
def leftJoin {sc : Scope} {name : String} {s : Schema} {b g : Bool}
    (q : SelectBuilder sc g) (t : Table name s)
    (onCond : Ref ((name, true, s) :: sc) → Expr ((name, true, s) :: sc) ⟨.bool, b⟩)
    (hfresh : Scope.fresh sc name = true := by decide) :
    SelectBuilder ((name, true, s) :: sc) g :=
  addJoin .left true q t name onCond t.validName hfresh

/-- `LEFT JOIN` a table under an explicit alias; right-hand columns become nullable. -/
def leftJoinAs {sc : Scope} {name : String} {s : Schema} {b g : Bool}
    (q : SelectBuilder sc g) (t : Table name s) (alias : String)
    (onCond : Ref ((alias, true, s) :: sc) → Expr ((alias, true, s) :: sc) ⟨.bool, b⟩)
    (hvalid : validIdent alias = true := by decide)
    (hfresh : Scope.fresh sc alias = true := by decide) :
    SelectBuilder ((alias, true, s) :: sc) g :=
  addJoin .left true q t alias onCond hvalid hfresh

/-- Add a `WHERE` filter (multiple `.where'` calls combine with `AND`). -/
def where' {sc : Scope} {b g : Bool} (q : SelectBuilder sc g)
    (pred : Ref sc → Expr sc ⟨.bool, b⟩) : SelectBuilder sc g :=
  let e := pred ⟨⟩
  let re := lowerExpr e
  let nextW := match q.whereCond with
    | none => some re
    | some prev => some (.bin .and prev re)
  { q with
    whereCond := nextW
    whereOk := by
      intro w hw
      cases hprev : q.whereCond with
      | none =>
        simp only [nextW, hprev, Option.some.injEq] at hw
        subst hw
        exact ⟨lowerExpr_scalar e q.scopeWf, ⟨b, lowerExpr_check e q.scopeWf⟩⟩
      | some prev =>
        simp only [nextW, hprev, Option.some.injEq] at hw
        subst hw
        rcases q.whereOk prev hprev with ⟨hvPrev, ⟨bp, hchkPrev⟩⟩
        refine ⟨?_, ⟨bp || b, ?_⟩⟩
        · exact validScalarExpr_and hvPrev (lowerExpr_scalar e q.scopeWf)
        · simp [re, checkRawExpr, hchkPrev, lowerExpr_check e q.scopeWf, bind, Except.bind] }

/-- Append a `GROUP BY` key. The query must then be finalized with `selectAgg`. -/
def groupBy {sc : Scope} {t : SqlType} {g : Bool} (q : SelectBuilder sc g)
    (key : Ref sc → Expr sc t) : SelectBuilder sc true :=
  let e := key ⟨⟩
  { fromTable := q.fromTable
    fromAlias := q.fromAlias
    joins := q.joins
    whereCond := q.whereCond
    groups := q.groups ++ [lowerExpr e]
    havingCond := q.havingCond
    orders := q.orders
    limOff := q.limOff
    scopeWf := q.scopeWf
    validFrom := q.validFrom
    joinsOk := q.joinsOk
    whereOk := q.whereOk
    groupsOk := by
      intro k hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · exact q.groupsOk k hm1
      · rcases List.mem_singleton.mp hm2 with rfl
        exact ⟨lowerExpr_scalar e q.scopeWf, ⟨t, lowerExpr_check e q.scopeWf⟩⟩
    havingOk := q.havingOk
    ordersOk := q.ordersOk
    plainOk := by intro h; cases h }

/-- Add a `HAVING` filter over aggregates (multiple `.having` calls combine with `AND`). -/
def having {sc : Scope} {b g : Bool} (q : SelectBuilder sc g)
    (pred : Ref sc → AggExpr sc ⟨.bool, b⟩) : SelectBuilder sc true :=
  let e := pred ⟨⟩
  let re := lowerAggExpr e
  let nextH := match q.havingCond with
    | none => some re
    | some prev => some (.bin .and prev re)
  { fromTable := q.fromTable
    fromAlias := q.fromAlias
    joins := q.joins
    whereCond := q.whereCond
    groups := q.groups
    havingCond := nextH
    orders := q.orders
    limOff := q.limOff
    scopeWf := q.scopeWf
    validFrom := q.validFrom
    joinsOk := q.joinsOk
    whereOk := q.whereOk
    groupsOk := q.groupsOk
    havingOk := by
      intro h hh
      cases hprev : q.havingCond with
      | none =>
        simp only [nextH, hprev, Option.some.injEq] at hh
        subst hh
        exact ⟨lowerAggExpr_valid e q.scopeWf, ⟨b, lowerAggExpr_check e q.scopeWf⟩⟩
      | some prev =>
        simp only [nextH, hprev, Option.some.injEq] at hh
        subst hh
        rcases q.havingOk prev hprev with ⟨hvPrev, ⟨bp, hchkPrev⟩⟩
        refine ⟨?_, ⟨bp || b, ?_⟩⟩
        · simp [re, validRawExpr, hvPrev, lowerAggExpr_valid e q.scopeWf]
        · simp [re, checkRawExpr, hchkPrev, lowerAggExpr_check e q.scopeWf, bind, Except.bind]
    ordersOk := q.ordersOk
    plainOk := by intro h; cases h }

/-- Append an `ORDER BY` key. -/
def orderBy {sc : Scope} {t : SqlType} {g : Bool} (q : SelectBuilder sc g)
    (expr : Ref sc → Expr sc t) (dir : SortDir := .asc) : SelectBuilder sc g :=
  let e := expr ⟨⟩
  let ro : RawOrder := ⟨lowerExpr e, dir⟩
  { q with
    orders := q.orders ++ [ro]
    ordersOk := by
      intro o hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · exact q.ordersOk o hm1
      · rcases List.mem_singleton.mp hm2 with rfl
        exact ⟨lowerExpr_valid e q.scopeWf, ⟨t, lowerExpr_check e q.scopeWf⟩⟩
    plainOk := by
      intro hg
      rcases q.plainOk hg with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      intro o hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · exact h3 o hm1
      · rcases List.mem_singleton.mp hm2 with rfl
        exact lowerExpr_hasAgg e }

/-- Append an `ORDER BY` key that may contain aggregates. The query must then be finalized
with `selectAgg`. -/
def orderByAgg {sc : Scope} {t : SqlType} {g : Bool} (q : SelectBuilder sc g)
    (expr : Ref sc → AggExpr sc t) (dir : SortDir := .asc) : SelectBuilder sc true :=
  let e := expr ⟨⟩
  { fromTable := q.fromTable
    fromAlias := q.fromAlias
    joins := q.joins
    whereCond := q.whereCond
    groups := q.groups
    havingCond := q.havingCond
    orders := q.orders ++ [⟨lowerAggExpr e, dir⟩]
    limOff := q.limOff
    scopeWf := q.scopeWf
    validFrom := q.validFrom
    joinsOk := q.joinsOk
    whereOk := q.whereOk
    groupsOk := q.groupsOk
    havingOk := q.havingOk
    ordersOk := by
      intro o hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · exact q.ordersOk o hm1
      · rcases List.mem_singleton.mp hm2 with rfl
        exact ⟨lowerAggExpr_valid e q.scopeWf, ⟨t, lowerAggExpr_check e q.scopeWf⟩⟩
    plainOk := by intro h; cases h }

/-- Set `LIMIT`. -/
def limit {sc : Scope} {g : Bool} (q : SelectBuilder sc g) (n : Nat) : SelectBuilder sc g :=
  { q with limOff := some ⟨n, none⟩ }

/-- Set `LIMIT` and `OFFSET` together (SQLite forbids bare `OFFSET`). -/
def limitOffset {sc : Scope} {g : Bool} (q : SelectBuilder sc g) (lim off : Nat) : SelectBuilder sc g :=
  { q with limOff := some ⟨lim, some off⟩ }

private theorem checkJoins_loop (sc : Scope) (js : List RawJoin)
    (h : ∀ j ∈ js, validRawJoin j = true ∧ ∃ b, checkRawExpr sc j.onCond = .ok ⟨.bool, b⟩) :
    checkRawJoins sc js = .ok () := by
  induction js with
  | nil => rfl
  | cons j rest ih =>
    rcases h j List.mem_cons_self with ⟨hv, bj, hchk⟩
    have ih' := ih (fun j' hm => h j' (List.mem_cons_of_mem _ hm))
    simp only [validRawJoin, Bool.and_eq_true] at hv
    simp [checkRawJoins, hasAgg_of_scalar hv.2, hchk, ih', bind, Except.bind]

private theorem checkOrders_loop (sc : Scope) (os : List RawOrder)
    (h : ∀ o ∈ os, ∃ t, checkRawExpr sc o.expr = .ok t) :
    checkRawOrders sc os = .ok () := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    rcases h o List.mem_cons_self with ⟨to', hchk⟩
    have ih' := ih (fun o' hm => h o' (List.mem_cons_of_mem _ hm))
    simp [checkRawOrders, hchk, ih', bind, Except.bind]

private theorem checkWhere_ok (sc : Scope) (w? : Option RawExpr)
    (h : ∀ w, w? = some w → validScalarExpr w = true ∧ ∃ b, checkRawExpr sc w = .ok ⟨.bool, b⟩) :
    checkRawWhere sc w? = .ok () := by
  cases w? with
  | none => rfl
  | some w =>
    rcases h w rfl with ⟨hv, bw, hchk⟩
    simp [checkRawWhere, hasAgg_of_scalar hv, hchk, bind, Except.bind]

private theorem checkGroups_loop (sc : Scope) (es : List RawExpr)
    (h : ∀ e ∈ es, validScalarExpr e = true ∧ ∃ t, checkRawExpr sc e = .ok t) :
    checkRawGroupBy sc es = .ok () := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases h e List.mem_cons_self with ⟨hv, te, hchk⟩
    have ih' := ih (fun e' hm => h e' (List.mem_cons_of_mem _ hm))
    simp [checkRawGroupBy, hasAgg_of_scalar hv, hchk, ih', bind, Except.bind]

private theorem checkHaving_ok (sc : Scope) (h? : Option RawExpr)
    (h : ∀ e, h? = some e → ∃ b, checkRawExpr sc e = .ok ⟨.bool, b⟩) :
    checkRawHaving sc h? = .ok () := by
  cases h? with
  | none => rfl
  | some e =>
    rcases h e rfl with ⟨be, hchk⟩
    simp [checkRawHaving, hchk, bind, Except.bind]

/-- The type-erased `SELECT` built from the current clauses and a projection list. -/
def rawSelect {sc : Scope} {g : Bool} (q : SelectBuilder sc g) (projs : List RawProj) : RawSelect :=
  { fromTable := q.fromTable
    fromAlias := q.fromAlias
    joins := q.joins
    whereCond := q.whereCond
    groupBy := q.groups
    havingCond := q.havingCond
    projections := projs
    orderBy := q.orders
    limitOffset := q.limOff }

private theorem rawSelect_valid {sc : Scope} {g : Bool} (q : SelectBuilder sc g)
    (projs : List RawProj) (hne : projs.isEmpty = false)
    (hallP : projs.all validRawProj = true) :
    validRawSelect (q.rawSelect projs) = true := by
  have hallJ : q.joins.all validRawJoin = true :=
    List.all_eq_true.mpr (fun j hm => (q.joinsOk j hm).1)
  have hallW : q.whereCond.all validScalarExpr = true := by
    cases hw : q.whereCond with
    | none => rfl
    | some w => simpa using (q.whereOk w hw).1
  have hallG : q.groups.all validScalarExpr = true :=
    List.all_eq_true.mpr (fun e hm => (q.groupsOk e hm).1)
  have hallH : q.havingCond.all validRawExpr = true := by
    cases hh : q.havingCond with
    | none => rfl
    | some h => simpa using (q.havingOk h hh).1
  have hallO : q.orders.all validRawOrder = true :=
    List.all_eq_true.mpr (fun o hm => (q.ordersOk o hm).1)
  simp only [rawSelect, validRawSelect, q.validFrom.1, q.validFrom.2, hne, hallP, hallJ, hallW,
    hallG, hallH, hallO, Bool.not_false, Bool.and_self]

private theorem rawSelect_checked {sc : Scope} {g : Bool} {out : Schema} (q : SelectBuilder sc g)
    (projs : List RawProj) (hne : projs.isEmpty = false)
    (hprojs : checkRawProjections sc projs = .ok out)
    (huniq : uniqueNames (out.map (·.name)) = true)
    (hgroup : ((q.rawSelect projs).isAggregate && !(q.rawSelect projs).isGrouped) = false) :
    checkRawSelect sc (q.rawSelect projs) = .ok out := by
  have hjoins := checkJoins_loop sc q.joins q.joinsOk
  have hwhere := checkWhere_ok sc q.whereCond q.whereOk
  have hgroups := checkGroups_loop sc q.groups q.groupsOk
  have hhaving := checkHaving_ok sc q.havingCond (fun h hh => (q.havingOk h hh).2)
  have horders := checkOrders_loop sc q.orders (fun o hm => (q.ordersOk o hm).2)
  unfold checkRawSelect
  rw [hgroup]
  simp [rawSelect, q.scopeWf, hne, hjoins, hwhere, hgroups, hhaving, horders, hprojs, huniq,
    bind, Except.bind]

private theorem rawSelect_plain {sc : Scope} (q : SelectBuilder sc) (projs : List RawProj)
    (hnoAgg : projs.any (·.expr.hasAgg) = false) :
    ((q.rawSelect projs).isAggregate && !(q.rawSelect projs).isGrouped) = false := by
  rcases q.plainOk rfl with ⟨h1, h2, h3⟩
  have ho : q.orders.any (·.expr.hasAgg) = false :=
    List.any_eq_false.mpr (fun o hm => by simp [h3 o hm])
  simp [rawSelect, RawSelect.isAggregate, h1, h2, ho, hnoAgg]

/-- Finalize a non-aggregate `SELECT` query with a typed projection list. -/
def select {sc : Scope} {out : Schema} (q : SelectBuilder sc)
    (proj : Ref sc → Projection sc out) : SelectQuery sc out :=
  let p := proj ⟨⟩
  { raw := q.rawSelect (lowerProjection p)
    scopeWf := q.scopeWf
    rawValid := rawSelect_valid q _ (lowerProjection_nonempty p) (lowerProjection_valid p q.scopeWf)
    rawChecked := rawSelect_checked q _ (lowerProjection_nonempty p)
      (lowerProjection_check p q.scopeWf) (lowerProjection_uniqueNames p)
      (rawSelect_plain q _ (any_hasAgg_of_returning (lowerProjection_returning p q.scopeWf)))
    projNamesEq := lowerProjection_names p }

/-- Discharges the grouping obligation of `SelectBuilder.selectAgg`. -/
macro "leanquill_grouped" : tactic =>
  `(tactic| first
    | exact rfl
    | fail "every column outside an aggregate call must be a GROUP BY key, and HAVING or an aggregate ORDER BY without GROUP BY needs an aggregate projection")

/-- Finalize an aggregate `SELECT` query. Every column outside an aggregate call in the
projections, `HAVING`, and `ORDER BY` must be a `GROUP BY` key, and without `GROUP BY` a query using
`HAVING` or an aggregate `ORDER BY` needs an aggregate projection. Both are checked at compile time. -/
def selectAgg {sc : Scope} {out : Schema} {g : Bool} (q : SelectBuilder sc g)
    (proj : Ref sc → AggProjection sc out)
    (hgrouped : (q.rawSelect (lowerAggProjection (proj ⟨⟩))).isGrouped = true := by
      leanquill_grouped) : SelectQuery sc out :=
  let p := proj ⟨⟩
  { raw := q.rawSelect (lowerAggProjection p)
    scopeWf := q.scopeWf
    rawValid := rawSelect_valid q _ (lowerAggProjection_nonempty p) (lowerAggProjection_valid p q.scopeWf)
    rawChecked := rawSelect_checked q _ (lowerAggProjection_nonempty p)
      (lowerAggProjection_check p q.scopeWf) (lowerAggProjection_uniqueNames p)
      (by simp [p, hgrouped])
    projNamesEq := lowerAggProjection_names p }

private theorem schemaRawProjs_check (alias : String) (s : Schema)
    (hvalid : s.all (fun c => validIdent c.name) = true)
    (hsub : ∀ c ∈ s, Scope.lookupCol [(alias, false, s)] alias c.name = some c.sqlType) :
    checkRawProjections [(alias, false, s)] (schemaRawProjs alias s) =
      .ok (s.map (fun c => ⟨c.name, c.sqlType, .none, none⟩)) := by
  have hgen : ∀ (cs : Schema),
      (∀ c ∈ cs, validIdent c.name = true) →
      (∀ c ∈ cs, Scope.lookupCol [(alias, false, s)] alias c.name = some c.sqlType) →
      checkRawProjections [(alias, false, s)] (schemaRawProjs alias cs) =
        .ok (cs.map (fun c => ⟨c.name, c.sqlType, .none, none⟩)) := by
    intro cs
    induction cs with
    | nil =>
      intro _ _
      rfl
    | cons c rest ih =>
      intro hv hl
      have hvc : validIdent c.name = true := hv c List.mem_cons_self
      have hlc : Scope.lookupCol [(alias, false, s)] alias c.name = some c.sqlType :=
        hl c List.mem_cons_self
      have ihr := ih (fun x hm => hv x (List.mem_cons_of_mem _ hm))
        (fun x hm => hl x (List.mem_cons_of_mem _ hm))
      simp only [schemaRawProjs, List.map_cons, checkRawProjections, checkRawExpr, hvc, hlc,
        bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [schemaRawProjs] at ihr
      rw [ihr]
  exact hgen s (fun c hm => List.all_eq_true.mp hvalid c hm) hsub

/-- Select all columns of a single-table query directly. -/
def selectAll {alias : String} {s : Schema}
    (q : SelectBuilder [(alias, false, s)]) :
    SelectQuery [(alias, false, s)] (Schema.stripConstraints s) :=
  have hwf := q.scopeWf
  have hvs : validSchema s = true := by
    simp only [Scope.wellFormed, Bool.and_eq_true, List.all_cons, List.all_nil] at hwf
    exact hwf.2.1.2
  have hva : validIdent alias = true := by
    simp only [Scope.wellFormed, Bool.and_eq_true, List.all_cons, List.all_nil] at hwf
    exact hwf.2.1.1
  have hneP : (schemaRawProjs alias s).isEmpty = false := by
    simp only [validSchema, Bool.and_eq_true, Bool.not_eq_true'] at hvs
    simpa [schemaRawProjs] using hvs.1.1
  have hvalidCols : s.all (fun c => validIdent c.name) = true :=
    all_validIdent_of_validSchema hvs
  have huniqCols : uniqueNames (s.map (·.name)) = true := by
    simp only [validSchema, Bool.and_eq_true] at hvs
    exact hvs.2
  have hndS : (s.map (·.name)).Nodup := (uniqueNames_iff_nodup _).mp huniqCols
  have hret := schemaRawProjs_returning alias s hva hvs
  { raw := q.rawSelect (schemaRawProjs alias s)
    scopeWf := q.scopeWf
    rawValid := rawSelect_valid q _ hneP (all_proj_of_returning hret)
    rawChecked := by
      have hsub : ∀ c ∈ s, Scope.lookupCol [(alias, false, s)] alias c.name = some c.sqlType := by
        intro c hm
        simp [Scope.lookupCol, Schema.lookupType_of_mem_nodup hndS hm]
      have hprojs := schemaRawProjs_check alias s hvalidCols hsub
      rw [← Schema.stripConstraints_eq_map] at hprojs
      exact rawSelect_checked q _ hneP hprojs (by rw [Schema.stripConstraints_names]; exact huniqCols)
        (rawSelect_plain q _ (any_hasAgg_of_returning hret))
    projNamesEq := by
      simp [rawSelect, schemaRawProjs, Schema.stripConstraints_names] }

end SelectBuilder

/-! ## Typed DML (INSERT / UPDATE / DELETE) and DDL (CREATE TABLE ... STRICT) -/

/-- Typeclass checking that a value of nullability `vNull` can be assigned to a column of nullability `colNull`. -/
class CanAssignNull (vNull colNull : Bool) : Prop
instance : CanAssignNull false false := ⟨⟩
instance : CanAssignNull false true := ⟨⟩
instance : CanAssignNull true true := ⟨⟩

/-- Builder for `ON CONFLICT (...) DO UPDATE SET ...` assignments. -/
structure ConflictUpdateBuilder (tableName : String) (s : Schema) (nonEmpty : Bool) : Type where
  tableValid : validIdent tableName = true
  schemaValid : validSchema s = true
  sets : List RawAssign
  setsValid : sets.all validRawAssign = true
  nonEmptyOk : nonEmpty = true → sets.isEmpty = false

def ConflictUpdateBuilder.empty (tableName : String) (s : Schema)
    (ht : validIdent tableName = true) (hs : validSchema s = true) :
    ConflictUpdateBuilder tableName s false where
  tableValid := ht
  schemaValid := hs
  sets := []
  setsValid := rfl
  nonEmptyOk := by intro h; cases h

def ConflictUpdateBuilder.set {tableName : String} {s : Schema} {ne : Bool}
    {p : SqlPrim} {colNull vNull : Bool} {β : Type}
    (u : ConflictUpdateBuilder tableName s ne)
    (colName : String) (value : β)
    [HasCol s colName p colNull]
    [Operand [(tableName, false, s)] β p vNull]
    [CanAssignNull vNull colNull]
    (hvalidCol : validIdent colName = true := by decide) :
    ConflictUpdateBuilder tableName s true :=
  let hwf : Scope.wellFormed [(tableName, false, s)] = true := by
    simp [Scope.wellFormed, uniqueNames, u.tableValid, u.schemaValid]
  let e : Expr [(tableName, false, s)] ⟨p, vNull⟩ := Operand.toExpr value
  let assign : RawAssign := ⟨colName, lowerExpr e⟩
  { tableValid := u.tableValid
    schemaValid := u.schemaValid
    sets := u.sets ++ [assign]
    setsValid := by
      simp [assign, u.setsValid, validRawAssign, hvalidCol, lowerExpr_scalar e hwf]
    nonEmptyOk := by
      intro _
      cases u.sets <;> rfl }

/-- Typed `INSERT` builder (must specify at least one column via `.col` before finalizing). -/
structure InsertBuilder (tableName : String) (s : Schema) (nonEmpty : Bool) : Type where
  tableValid : validIdent tableName = true
  schemaValid : validSchema s = true
  columns : List String
  values : List RawExpr
  lenEq : columns.length = values.length
  colsValid : columns.all validIdent = true
  valsValid : values.all validScalarExpr = true
  nonEmptyOk : nonEmpty = true → columns.isEmpty = false

structure InsertQuery (tableName : String) (s : Schema) (ret : Schema) : Type where
  raw : RawInsert
  tableValid : validIdent tableName = true
  schemaValid : validSchema s = true
  rawValid : validRawInsert raw = true

def InsertQuery.toRaw {name : String} {s ret : Schema} (q : InsertQuery name s ret) : RawStmt :=
  .insert q.raw

/-- Compile for an explicit SQL dialect. -/
def InsertQuery.compileFor (d : Dialect) {name : String} {s ret : Schema} (q : InsertQuery name s ret) :
    Except CompileError CompiledSql :=
  compileRawFor d q.toRaw

/-- Compile for SQLite. -/
def InsertQuery.compile {name : String} {s ret : Schema} (q : InsertQuery name s ret) :
    Except CompileError CompiledSql :=
  q.compileFor .sqlite

def insertInto {name : String} {s : Schema} (t : Table name s) : InsertBuilder name s false where
  tableValid := t.validName
  schemaValid := t.validCols
  columns := []
  values := []
  lenEq := rfl
  colsValid := rfl
  valsValid := rfl
  nonEmptyOk := by intro h; cases h

namespace InsertBuilder

/-- Add a typed column assignment to an `INSERT` statement. -/
def col {name : String} {s : Schema} {ne : Bool} {p : SqlPrim} {colNull vNull : Bool} {β : Type}
    (b : InsertBuilder name s ne) (colName : String) (value : β)
    [HasCol s colName p colNull]
    [Operand [(name, false, s)] β p vNull]
    [CanAssignNull vNull colNull]
    (hvalidCol : validIdent colName = true := by decide) :
    InsertBuilder name s true :=
  let hwf : Scope.wellFormed [(name, false, s)] = true := by
    simp [Scope.wellFormed, uniqueNames, b.tableValid, b.schemaValid]
  let e : Expr [(name, false, s)] ⟨p, vNull⟩ := Operand.toExpr value
  { tableValid := b.tableValid
    schemaValid := b.schemaValid
    columns := b.columns ++ [colName]
    values := b.values ++ [lowerExpr e]
    lenEq := by simp [b.lenEq]
    colsValid := by simp [b.colsValid, hvalidCol]
    valsValid := by simp [b.valsValid, lowerExpr_scalar e hwf]
    nonEmptyOk := by
      intro _
      cases b.columns <;> rfl }

/-- Finalize an `INSERT` without `ON CONFLICT` or `RETURNING`. -/
def build {name : String} {s : Schema} (b : InsertBuilder name s true) :
    InsertQuery name s [] where
  raw := { tableName := name, columns := b.columns, values := b.values }
  tableValid := b.tableValid
  schemaValid := b.schemaValid
  rawValid := by
    have hne := b.nonEmptyOk rfl
    simp [validRawInsert, b.tableValid, hne, b.colsValid, b.lenEq, b.valsValid]

/-- Attach `ON CONFLICT (...) DO NOTHING`. -/
def onConflictDoNothing {name : String} {s : Schema} (b : InsertBuilder name s true)
    (targetCols : List String := [])
    (htarget : targetCols.all validIdent = true := by decide) :
    InsertQuery name s [] where
  raw :=
    { tableName := name
      columns := b.columns
      values := b.values
      conflict := some (.doNothing targetCols) }
  tableValid := b.tableValid
  schemaValid := b.schemaValid
  rawValid := by
    have hne := b.nonEmptyOk rfl
    simp [validRawInsert, validRawConflict, b.tableValid, hne, b.colsValid, b.lenEq, b.valsValid, htarget]

/-- Attach `ON CONFLICT (cols...) DO UPDATE SET ...`. -/
def onConflictDoUpdate {name : String} {s : Schema} (b : InsertBuilder name s true)
    (targetCols : List String)
    (updateFn : ConflictUpdateBuilder name s false → ConflictUpdateBuilder name s true)
    (htargetNe : targetCols.isEmpty = false := by decide)
    (htargetValid : targetCols.all validIdent = true := by decide) :
    InsertQuery name s [] :=
  let u := updateFn (ConflictUpdateBuilder.empty name s b.tableValid b.schemaValid)
  { raw :=
      { tableName := name
        columns := b.columns
        values := b.values
        conflict := some (.doUpdate targetCols u.sets) }
    tableValid := b.tableValid
    schemaValid := b.schemaValid
    rawValid := by
      have hne := b.nonEmptyOk rfl
      have huNe := u.nonEmptyOk rfl
      simp [validRawInsert, validRawConflict, b.tableValid, hne, b.colsValid, b.lenEq, b.valsValid,
        htargetNe, htargetValid, huNe, u.setsValid] }

/-- Finalize an `INSERT` with `RETURNING` of all columns of the table. -/
def returningAll {name : String} {s : Schema} (b : InsertBuilder name s true) :
    InsertQuery name s (Schema.stripConstraints s) where
  raw :=
    { tableName := name
      columns := b.columns
      values := b.values
      returning := schemaRawProjs name s }
  tableValid := b.tableValid
  schemaValid := b.schemaValid
  rawValid := by
    have hne := b.nonEmptyOk rfl
    simp [validRawInsert, b.tableValid, hne, b.colsValid, b.lenEq, b.valsValid,
      schemaRawProjs_returning name s b.tableValid b.schemaValid]

/-- Finalize an `INSERT` with a custom typed `RETURNING` projection. -/
def returning {name : String} {s out : Schema} (b : InsertBuilder name s true)
    (proj : Ref [(name, false, s)] → Projection [(name, false, s)] out) :
    InsertQuery name s out :=
  let hwf : Scope.wellFormed [(name, false, s)] = true := by
    simp [Scope.wellFormed, uniqueNames, b.tableValid, b.schemaValid]
  let p := proj ⟨⟩
  { raw :=
      { tableName := name
        columns := b.columns
        values := b.values
        returning := lowerProjection p }
    tableValid := b.tableValid
    schemaValid := b.schemaValid
    rawValid := by
      have hne := b.nonEmptyOk rfl
      simp [validRawInsert, b.tableValid, hne, b.colsValid, b.lenEq, b.valsValid,
        lowerProjection_returning p hwf] }

end InsertBuilder

namespace InsertQuery

/-- Attach `RETURNING` of all table columns to an `InsertQuery` (for example after `onConflictDoUpdate`). -/
def returningAll {name : String} {s ret : Schema} (q : InsertQuery name s ret) :
    InsertQuery name s (Schema.stripConstraints s) where
  raw := { q.raw with returning := schemaRawProjs name s }
  tableValid := q.tableValid
  schemaValid := q.schemaValid
  rawValid := by
    have hrv := q.rawValid
    simp only [validRawInsert, Bool.and_eq_true] at hrv ⊢
    exact ⟨hrv.1, schemaRawProjs_returning name s q.tableValid q.schemaValid⟩

/-- Attach a custom typed `RETURNING` projection to an `InsertQuery`. -/
def returning {name : String} {s ret out : Schema} (q : InsertQuery name s ret)
    (proj : Ref [(name, false, s)] → Projection [(name, false, s)] out) :
    InsertQuery name s out :=
  let hwf : Scope.wellFormed [(name, false, s)] = true := by
    simp [Scope.wellFormed, uniqueNames, q.tableValid, q.schemaValid]
  let p := proj ⟨⟩
  { raw := { q.raw with returning := lowerProjection p }
    tableValid := q.tableValid
    schemaValid := q.schemaValid
    rawValid := by
      have hrv := q.rawValid
      simp only [validRawInsert, Bool.and_eq_true] at hrv ⊢
      exact ⟨hrv.1, lowerProjection_returning p hwf⟩ }

end InsertQuery

/-! ## Typed UPDATE -/

structure UpdateBuilder (tableName : String) (s : Schema) : Type where
  tableValid : validIdent tableName = true
  schemaValid : validSchema s = true

structure UpdateQuery (tableName : String) (s : Schema) (ret : Schema) : Type where
  raw : RawUpdate
  tableValid : validIdent tableName = true
  schemaValid : validSchema s = true
  rawValid : validRawUpdate raw = true

def UpdateQuery.toRaw {name : String} {s ret : Schema} (q : UpdateQuery name s ret) : RawStmt :=
  .update q.raw

/-- Compile for an explicit SQL dialect. -/
def UpdateQuery.compileFor (d : Dialect) {name : String} {s ret : Schema} (q : UpdateQuery name s ret) :
    Except CompileError CompiledSql :=
  compileRawFor d q.toRaw

/-- Compile for SQLite. -/
def UpdateQuery.compile {name : String} {s ret : Schema} (q : UpdateQuery name s ret) :
    Except CompileError CompiledSql :=
  q.compileFor .sqlite

def updateTable {name : String} {s : Schema} (t : Table name s) : UpdateBuilder name s where
  tableValid := t.validName
  schemaValid := t.validCols

/-- Start an `UPDATE` statement with its first `SET` assignment (empty `SET` is unrepresentable). -/
def UpdateBuilder.set {name : String} {s : Schema} {p : SqlPrim} {colNull vNull : Bool} {β : Type}
    (b : UpdateBuilder name s) (colName : String) (value : β)
    [HasCol s colName p colNull]
    [Operand [(name, false, s)] β p vNull]
    [CanAssignNull vNull colNull]
    (hvalidCol : validIdent colName = true := by decide) :
    UpdateQuery name s [] :=
  let hwf : Scope.wellFormed [(name, false, s)] = true := by
    simp [Scope.wellFormed, uniqueNames, b.tableValid, b.schemaValid]
  let e : Expr [(name, false, s)] ⟨p, vNull⟩ := Operand.toExpr value
  { raw := { tableName := name, sets := [⟨colName, lowerExpr e⟩] }
    tableValid := b.tableValid
    schemaValid := b.schemaValid
    rawValid := by
      simp [validRawUpdate, validRawAssign, b.tableValid, hvalidCol, lowerExpr_scalar e hwf] }

namespace UpdateQuery

/-- Append another `SET` assignment to an `UpdateQuery`. -/
def set {name : String} {s ret : Schema} {p : SqlPrim} {colNull vNull : Bool} {β : Type}
    (q : UpdateQuery name s ret) (colName : String) (value : β)
    [HasCol s colName p colNull]
    [Operand [(name, false, s)] β p vNull]
    [CanAssignNull vNull colNull]
    (hvalidCol : validIdent colName = true := by decide) :
    UpdateQuery name s ret :=
  let hwf : Scope.wellFormed [(name, false, s)] = true := by
    simp [Scope.wellFormed, uniqueNames, q.tableValid, q.schemaValid]
  let e : Expr [(name, false, s)] ⟨p, vNull⟩ := Operand.toExpr value
  { raw := { q.raw with sets := q.raw.sets ++ [⟨colName, lowerExpr e⟩] }
    tableValid := q.tableValid
    schemaValid := q.schemaValid
    rawValid := by
      have hrv := q.rawValid
      simp only [validRawUpdate, Bool.and_eq_true] at hrv ⊢
      refine ⟨⟨⟨⟨hrv.1.1.1.1, ?_⟩, ?_⟩, hrv.1.2⟩, hrv.2⟩
      · cases q.raw.sets <;> rfl
      · simp [hrv.1.1.2, validRawAssign, hvalidCol, lowerExpr_scalar e hwf] }

/-- Add a `WHERE` filter to an `UpdateQuery` (multiple calls combine with `AND`). -/
def where' {name : String} {s ret : Schema} {b : Bool}
    (q : UpdateQuery name s ret)
    (pred : Ref [(name, false, s)] → Expr [(name, false, s)] ⟨.bool, b⟩) :
    UpdateQuery name s ret :=
  let hwf : Scope.wellFormed [(name, false, s)] = true := by
    simp [Scope.wellFormed, uniqueNames, q.tableValid, q.schemaValid]
  let e := pred ⟨⟩
  let re := lowerExpr e
  let nextW := match q.raw.whereCond with
    | none => some re
    | some prev => some (.bin .and prev re)
  { raw := { q.raw with whereCond := nextW }
    tableValid := q.tableValid
    schemaValid := q.schemaValid
    rawValid := by
      have hrv := q.rawValid
      simp only [validRawUpdate, Bool.and_eq_true] at hrv ⊢
      refine ⟨⟨hrv.1.1, ?_⟩, hrv.2⟩
      cases hw : q.raw.whereCond with
      | none => simp [nextW, re, hw, lowerExpr_scalar e hwf]
      | some prev =>
        have hprev : validScalarExpr prev = true := by simpa [hw] using hrv.1.2
        simp [nextW, re, hw, validScalarExpr_and hprev (lowerExpr_scalar e hwf)] }

/-- Attach `RETURNING` of all table columns to an `UpdateQuery`. -/
def returningAll {name : String} {s ret : Schema} (q : UpdateQuery name s ret) :
    UpdateQuery name s (Schema.stripConstraints s) where
  raw := { q.raw with returning := schemaRawProjs name s }
  tableValid := q.tableValid
  schemaValid := q.schemaValid
  rawValid := by
    have hrv := q.rawValid
    simp only [validRawUpdate, Bool.and_eq_true] at hrv ⊢
    exact ⟨hrv.1, schemaRawProjs_returning name s q.tableValid q.schemaValid⟩

end UpdateQuery

/-! ## Typed DELETE and CREATE TABLE ... STRICT -/

structure DeleteQuery (tableName : String) (s : Schema) (ret : Schema) where
  raw : RawDelete
  tableValid : validIdent tableName = true
  schemaValid : validSchema s = true
  rawValid : validRawDelete raw = true

def DeleteQuery.toRaw {name : String} {s ret : Schema} (q : DeleteQuery name s ret) : RawStmt :=
  .delete q.raw

/-- Compile for an explicit SQL dialect. -/
def DeleteQuery.compileFor (d : Dialect) {name : String} {s ret : Schema} (q : DeleteQuery name s ret) :
    Except CompileError CompiledSql :=
  compileRawFor d q.toRaw

/-- Compile for SQLite. -/
def DeleteQuery.compile {name : String} {s ret : Schema} (q : DeleteQuery name s ret) :
    Except CompileError CompiledSql :=
  q.compileFor .sqlite

def deleteFrom {name : String} {s : Schema} (t : Table name s) : DeleteQuery name s [] where
  raw := { tableName := name }
  tableValid := t.validName
  schemaValid := t.validCols
  rawValid := by simp [validRawDelete, t.validName]

namespace DeleteQuery

def where' {name : String} {s ret : Schema} {b : Bool}
    (q : DeleteQuery name s ret)
    (pred : Ref [(name, false, s)] → Expr [(name, false, s)] ⟨.bool, b⟩) :
    DeleteQuery name s ret :=
  let hwf : Scope.wellFormed [(name, false, s)] = true := by
    simp [Scope.wellFormed, uniqueNames, q.tableValid, q.schemaValid]
  let e := pred ⟨⟩
  let re := lowerExpr e
  let nextW := match q.raw.whereCond with
    | none => some re
    | some prev => some (.bin .and prev re)
  { raw := { q.raw with whereCond := nextW }
    tableValid := q.tableValid
    schemaValid := q.schemaValid
    rawValid := by
      have hrv := q.rawValid
      simp only [validRawDelete, Bool.and_eq_true] at hrv ⊢
      refine ⟨⟨hrv.1.1, ?_⟩, hrv.2⟩
      cases hw : q.raw.whereCond with
      | none => simp [nextW, re, hw, lowerExpr_scalar e hwf]
      | some prev =>
        have hprev : validScalarExpr prev = true := by simpa [hw] using hrv.1.2
        simp [nextW, re, hw, validScalarExpr_and hprev (lowerExpr_scalar e hwf)] }

def returningAll {name : String} {s ret : Schema} (q : DeleteQuery name s ret) :
    DeleteQuery name s (Schema.stripConstraints s) where
  raw := { q.raw with returning := schemaRawProjs name s }
  tableValid := q.tableValid
  schemaValid := q.schemaValid
  rawValid := by
    have hrv := q.rawValid
    simp only [validRawDelete, Bool.and_eq_true] at hrv ⊢
    exact ⟨hrv.1, schemaRawProjs_returning name s q.tableValid q.schemaValid⟩

end DeleteQuery

structure CreateTableQuery (tableName : String) (s : Schema) where
  raw : RawCreateTable
  rawValid : validRawCreateTable raw = true

def CreateTableQuery.toRaw {name : String} {s : Schema} (q : CreateTableQuery name s) : RawStmt :=
  .createTable q.raw

/-- Compile for an explicit SQL dialect. -/
def CreateTableQuery.compileFor (d : Dialect) {name : String} {s : Schema} (q : CreateTableQuery name s) :
    Except CompileError CompiledSql :=
  compileRawFor d q.toRaw

/-- Compile for SQLite. -/
def CreateTableQuery.compile {name : String} {s : Schema} (q : CreateTableQuery name s) :
    Except CompileError CompiledSql :=
  q.compileFor .sqlite

/-- Build a `CREATE TABLE ... STRICT` DDL statement directly from a `Table` declaration. -/
def createTable {name : String} {s : Schema} (t : Table name s) (ifNotExists : Bool := false) :
    CreateTableQuery name s where
  raw := { tableName := name, ifNotExists := ifNotExists, columns := s }
  rawValid := by simp [validRawCreateTable, t.validName, t.validCols]

/-! ## Typed CREATE INDEX and DROP INDEX -/

structure CreateIndexQuery (tableName : String) (s : Schema) where
  raw : RawCreateIndex
  rawValid : validRawCreateIndex raw = true
  tableEq : raw.tableName = tableName
  columnsExist : ∀ n ∈ raw.columns, ∃ c, c ∈ s ∧ c.name = n

def CreateIndexQuery.toRaw {name : String} {s : Schema} (q : CreateIndexQuery name s) : RawStmt :=
  .createIndex q.raw

/-- Compile for an explicit SQL dialect. -/
def CreateIndexQuery.compileFor (d : Dialect) {name : String} {s : Schema} (q : CreateIndexQuery name s) :
    Except CompileError CompiledSql :=
  compileRawFor d q.toRaw

/-- Compile for SQLite. -/
def CreateIndexQuery.compile {name : String} {s : Schema} (q : CreateIndexQuery name s) :
    Except CompileError CompiledSql :=
  q.compileFor .sqlite

/-- Build a `CREATE [UNIQUE] INDEX` statement on declared columns of `t`. Unknown columns, an
empty or repeated column list, and invalid index names are rejected during elaboration. -/
def createIndex {name : String} {s : Schema} (t : Table name s) (indexName : String)
    (columns : List String) [hcols : HasCols s columns]
    (unique : Bool := false) (ifNotExists : Bool := false)
    (hname : validIdent indexName = true := by decide)
    (hne : columns.isEmpty = false := by decide)
    (hdistinct : uniqueNames columns = true := by decide) :
    CreateIndexQuery name s where
  raw := { indexName, tableName := name, columns, unique, ifNotExists }
  rawValid := by
    simp [validRawCreateIndex, hname, t.validName, hne, hcols.validIdent t.validCols, hdistinct]
  tableEq := rfl
  columnsExist := hcols.mem

structure DropIndexQuery where
  raw : RawDropIndex
  rawValid : validRawDropIndex raw = true

def DropIndexQuery.toRaw (q : DropIndexQuery) : RawStmt :=
  .dropIndex q.raw

/-- Compile for an explicit SQL dialect. -/
def DropIndexQuery.compileFor (d : Dialect) (q : DropIndexQuery) : Except CompileError CompiledSql :=
  compileRawFor d q.toRaw

/-- Compile for SQLite. -/
def DropIndexQuery.compile (q : DropIndexQuery) : Except CompileError CompiledSql :=
  q.compileFor .sqlite

/-- Build a `DROP INDEX` statement. -/
def dropIndex (indexName : String) (ifExists : Bool := false)
    (hname : validIdent indexName = true := by decide) : DropIndexQuery where
  raw := { indexName, ifExists }
  rawValid := hname

end Leanquill
