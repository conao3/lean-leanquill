import Leanquill.Schema

namespace Leanquill

/-- Binary SQL operators supported in expressions. -/
inductive BinOp where
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  | and
  | or
  | add
  | sub
  | mul
  | like
  deriving DecidableEq, Repr, Inhabited

/-- Aggregate functions taking one scalar argument. `COUNT(*)` is `RawExpr.countAll`. -/
inductive AggOp where
  | count
  | sum
  | min
  | max
  deriving DecidableEq, Repr, Inhabited

/-- Type-erased, first-order SQL expression AST.
Column references are always table-qualified (`alias.col`) to prevent SQLite's
unqualified double-quoted string literal quirk.
`inList` carries a non-empty parameter list `(head, tail)` so `IN ()` is unrepresentable.
`validRawStmt` accepts `countAll` and `agg` only in `SELECT` projections, `HAVING`, and `ORDER BY`. -/
inductive RawExpr where
  | col (tableAlias colName : String)
  | param (p : TypedParam)
  | bin (op : BinOp) (lhs rhs : RawExpr)
  | not (e : RawExpr)
  | isNull (e : RawExpr)
  | isNotNull (e : RawExpr)
  | coalesce (lhs rhs : RawExpr)
  | inList (e : RawExpr) (head : TypedParam) (tail : List TypedParam)
  | boolLit (b : Bool)
  | countAll
  | agg (op : AggOp) (arg : RawExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Whether an expression contains an aggregate function call. -/
def RawExpr.hasAgg : RawExpr → Bool
  | .col _ _ => false
  | .param _ => false
  | .bin _ l r => l.hasAgg || r.hasAgg
  | .not e => e.hasAgg
  | .isNull e => e.hasAgg
  | .isNotNull e => e.hasAgg
  | .coalesce l r => l.hasAgg || r.hasAgg
  | .inList e _ _ => e.hasAgg
  | .boolLit _ => false
  | .countAll => true
  | .agg _ _ => true

/-- Whether every column reference outside an aggregate call is covered by the grouping `keys`,
either directly or as part of a whole expression listed in `keys`. With no keys, no bare
column is allowed, because an aggregate query over an empty table still returns one row whose
bare columns are `NULL`. -/
def RawExpr.groupedBy (keys : List RawExpr) : RawExpr → Bool
  | .col a n => keys.contains (.col a n)
  | .param _ => true
  | .bin op l r => keys.contains (.bin op l r) || (groupedBy keys l && groupedBy keys r)
  | .not e => keys.contains (.not e) || groupedBy keys e
  | .isNull e => keys.contains (.isNull e) || groupedBy keys e
  | .isNotNull e => keys.contains (.isNotNull e) || groupedBy keys e
  | .coalesce l r => keys.contains (.coalesce l r) || (groupedBy keys l && groupedBy keys r)
  | .inList e hd tl => keys.contains (.inList e hd tl) || groupedBy keys e
  | .boolLit _ => true
  | .countAll => true
  | .agg _ _ => true

inductive JoinKind where
  | inner
  | left
  deriving DecidableEq, Repr, Inhabited

structure RawJoin where
  kind : JoinKind
  tableName : String
  tableAlias : String
  onCond : RawExpr
  deriving DecidableEq, Repr, Inhabited

structure RawProj where
  expr : RawExpr
  alias : String
  deriving DecidableEq, Repr, Inhabited

inductive SortDir where
  | asc
  | desc
  deriving DecidableEq, Repr, Inhabited

structure RawOrder where
  expr : RawExpr
  dir : SortDir
  deriving DecidableEq, Repr, Inhabited

/-- LIMIT and optional OFFSET. Representing them together prevents bare `OFFSET`
without `LIMIT`, which is a syntax error in SQLite. -/
structure LimitOffset where
  limit : Nat
  offset : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

structure RawSelect where
  fromTable : String
  fromAlias : String
  joins : List RawJoin := []
  whereCond : Option RawExpr := none
  groupBy : List RawExpr := []
  havingCond : Option RawExpr := none
  projections : List RawProj
  orderBy : List RawOrder := []
  limitOffset : Option LimitOffset := none
  deriving DecidableEq, Repr, Inhabited

/-- Whether a `SELECT` is evaluated per group: it has `GROUP BY`, `HAVING`, or an aggregate
in its projections or `ORDER BY`. -/
def RawSelect.isAggregate (q : RawSelect) : Bool :=
  !q.groupBy.isEmpty || q.havingCond.isSome ||
    q.projections.any (·.expr.hasAgg) || q.orderBy.any (·.expr.hasAgg)

/-- Whether an aggregate query is well grouped: projections, `HAVING`, and `ORDER BY` use bare
columns only through `GROUP BY` keys, and without `GROUP BY` an aggregate in `HAVING` or `ORDER BY`
needs an aggregate projection (SQLite rejects the query otherwise). -/
def RawSelect.isGrouped (q : RawSelect) : Bool :=
  (!q.groupBy.isEmpty || q.projections.any (·.expr.hasAgg) ||
    (q.havingCond.isNone && !q.orderBy.any (·.expr.hasAgg))) &&
    q.projections.all (·.expr.groupedBy q.groupBy) &&
    q.havingCond.all (·.groupedBy q.groupBy) &&
    q.orderBy.all (·.expr.groupedBy q.groupBy)

structure RawAssign where
  column : String
  value : RawExpr
  deriving DecidableEq, Repr, Inhabited

inductive RawConflict where
  | doNothing (targetCols : List String)
  | doUpdate (targetCols : List String) (sets : List RawAssign)
  deriving DecidableEq, Repr, Inhabited

structure RawInsert where
  tableName : String
  columns : List String
  values : List RawExpr
  conflict : Option RawConflict := none
  returning : List RawProj := []
  deriving DecidableEq, Repr, Inhabited

structure RawUpdate where
  tableName : String
  sets : List RawAssign
  whereCond : Option RawExpr := none
  returning : List RawProj := []
  deriving DecidableEq, Repr, Inhabited

structure RawDelete where
  tableName : String
  whereCond : Option RawExpr := none
  returning : List RawProj := []
  deriving DecidableEq, Repr, Inhabited

structure RawCreateTable where
  tableName : String
  ifNotExists : Bool := false
  columns : List ColumnDef
  deriving DecidableEq, Repr, Inhabited

/-- `CREATE [UNIQUE] INDEX` over plain columns of one table. -/
structure RawCreateIndex where
  indexName : String
  tableName : String
  columns : List String
  unique : Bool := false
  ifNotExists : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure RawDropIndex where
  indexName : String
  ifExists : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Type-erased SQL statement AST. -/
inductive RawStmt where
  | select (q : RawSelect)
  | insert (q : RawInsert)
  | update (q : RawUpdate)
  | delete (q : RawDelete)
  | createTable (q : RawCreateTable)
  | createIndex (q : RawCreateIndex)
  | dropIndex (q : RawDropIndex)
  deriving DecidableEq, Repr, Inhabited

/-! ## Parameter erasure and collection -/

def eraseRawExpr : RawExpr → RawExpr
  | .col a n => .col a n
  | .param p => .param p.erase
  | .bin op l r => .bin op (eraseRawExpr l) (eraseRawExpr r)
  | .not e => .not (eraseRawExpr e)
  | .isNull e => .isNull (eraseRawExpr e)
  | .isNotNull e => .isNotNull (eraseRawExpr e)
  | .coalesce l r => .coalesce (eraseRawExpr l) (eraseRawExpr r)
  | .inList e hd tl => .inList (eraseRawExpr e) hd.erase (tl.map TypedParam.erase)
  | .boolLit b => .boolLit b
  | .countAll => .countAll
  | .agg op e => .agg op (eraseRawExpr e)

def eraseRawJoin (j : RawJoin) : RawJoin :=
  { j with onCond := eraseRawExpr j.onCond }

def eraseRawProj (p : RawProj) : RawProj :=
  { p with expr := eraseRawExpr p.expr }

def eraseRawOrder (o : RawOrder) : RawOrder :=
  { o with expr := eraseRawExpr o.expr }

def eraseRawAssign (a : RawAssign) : RawAssign :=
  { a with value := eraseRawExpr a.value }

def eraseRawConflict : RawConflict → RawConflict
  | .doNothing cols => .doNothing cols
  | .doUpdate cols sets => .doUpdate cols (sets.map eraseRawAssign)

def eraseRawSelect (q : RawSelect) : RawSelect :=
  { q with
    joins := q.joins.map eraseRawJoin
    whereCond := q.whereCond.map eraseRawExpr
    groupBy := q.groupBy.map eraseRawExpr
    havingCond := q.havingCond.map eraseRawExpr
    projections := q.projections.map eraseRawProj
    orderBy := q.orderBy.map eraseRawOrder }

def eraseRawInsert (q : RawInsert) : RawInsert :=
  { q with
    values := q.values.map eraseRawExpr
    conflict := q.conflict.map eraseRawConflict
    returning := q.returning.map eraseRawProj }

def eraseRawUpdate (q : RawUpdate) : RawUpdate :=
  { q with
    sets := q.sets.map eraseRawAssign
    whereCond := q.whereCond.map eraseRawExpr
    returning := q.returning.map eraseRawProj }

def eraseRawDelete (q : RawDelete) : RawDelete :=
  { q with
    whereCond := q.whereCond.map eraseRawExpr
    returning := q.returning.map eraseRawProj }

def eraseRawStmt : RawStmt → RawStmt
  | .select q => .select (eraseRawSelect q)
  | .insert q => .insert (eraseRawInsert q)
  | .update q => .update (eraseRawUpdate q)
  | .delete q => .delete (eraseRawDelete q)
  | .createTable q => .createTable q
  | .createIndex q => .createIndex q
  | .dropIndex q => .dropIndex q

/-- Collect bound parameters in SQL emission order (left-to-right). -/
def collectExprParams : RawExpr → List TypedParam
  | .col _ _ => []
  | .param p => [p]
  | .bin _ l r => collectExprParams l ++ collectExprParams r
  | .not e => collectExprParams e
  | .isNull e => collectExprParams e
  | .isNotNull e => collectExprParams e
  | .coalesce l r => collectExprParams l ++ collectExprParams r
  | .inList e hd tl => collectExprParams e ++ (hd :: tl)
  | .boolLit _ => []
  | .countAll => []
  | .agg _ e => collectExprParams e

def collectProjsParams (ps : List RawProj) : List TypedParam :=
  ps.flatMap (fun p => collectExprParams p.expr)

def collectJoinsParams (js : List RawJoin) : List TypedParam :=
  js.flatMap (fun j => collectExprParams j.onCond)

def collectOrdersParams (os : List RawOrder) : List TypedParam :=
  os.flatMap (fun o => collectExprParams o.expr)

def collectAssignsParams (as : List RawAssign) : List TypedParam :=
  as.flatMap (fun a => collectExprParams a.value)

def collectConflictParams : Option RawConflict → List TypedParam
  | none => []
  | some (.doNothing _) => []
  | some (.doUpdate _ sets) => collectAssignsParams sets

def collectSelectParams (q : RawSelect) : List TypedParam :=
  collectProjsParams q.projections ++
  collectJoinsParams q.joins ++
  (q.whereCond.map collectExprParams).getD [] ++
  q.groupBy.flatMap collectExprParams ++
  (q.havingCond.map collectExprParams).getD [] ++
  collectOrdersParams q.orderBy

def collectInsertParams (q : RawInsert) : List TypedParam :=
  q.values.flatMap collectExprParams ++
  collectConflictParams q.conflict ++
  collectProjsParams q.returning

def collectUpdateParams (q : RawUpdate) : List TypedParam :=
  collectAssignsParams q.sets ++
  (q.whereCond.map collectExprParams).getD [] ++
  collectProjsParams q.returning

def collectDeleteParams (q : RawDelete) : List TypedParam :=
  (q.whereCond.map collectExprParams).getD [] ++
  collectProjsParams q.returning

def collectStmtParams : RawStmt → List TypedParam
  | .select q => collectSelectParams q
  | .insert q => collectInsertParams q
  | .update q => collectUpdateParams q
  | .delete q => collectDeleteParams q
  | .createTable _ => []
  | .createIndex _ => []
  | .dropIndex _ => []

/-! ## Structural validity of raw statements -/

/-- Structural validity: every identifier is valid and aggregate calls are not nested. -/
def validRawExpr : RawExpr → Bool
  | .col a n => validIdent a && validIdent n
  | .param _ => true
  | .bin _ l r => validRawExpr l && validRawExpr r
  | .not e => validRawExpr e
  | .isNull e => validRawExpr e
  | .isNotNull e => validRawExpr e
  | .coalesce l r => validRawExpr l && validRawExpr r
  | .inList e _ _ => validRawExpr e
  | .boolLit _ => true
  | .countAll => true
  | .agg _ e => validRawExpr e && !e.hasAgg

/-- Valid expression free of aggregate calls, as required in `WHERE`, `ON`, `GROUP BY`,
`INSERT` values, `SET`, and `RETURNING`. -/
def validScalarExpr (e : RawExpr) : Bool :=
  validRawExpr e && !e.hasAgg

theorem validRawExpr_of_scalar {e : RawExpr} (h : validScalarExpr e = true) :
    validRawExpr e = true := by
  simp only [validScalarExpr, Bool.and_eq_true] at h
  exact h.1

theorem hasAgg_of_scalar {e : RawExpr} (h : validScalarExpr e = true) :
    e.hasAgg = false := by
  simp only [validScalarExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

def validRawJoin (j : RawJoin) : Bool :=
  validIdent j.tableName && validIdent j.tableAlias && validScalarExpr j.onCond

def validRawProj (p : RawProj) : Bool :=
  validIdent p.alias && validRawExpr p.expr

/-- Valid `RETURNING` item: a valid projection without aggregate calls. -/
def validRawReturning (p : RawProj) : Bool :=
  validIdent p.alias && validScalarExpr p.expr

theorem validRawProj_of_returning {p : RawProj} (h : validRawReturning p = true) :
    validRawProj p = true := by
  simp only [validRawReturning, validRawProj, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, validRawExpr_of_scalar h.2⟩

def validRawOrder (o : RawOrder) : Bool :=
  validRawExpr o.expr

def validRawAssign (a : RawAssign) : Bool :=
  validIdent a.column && validScalarExpr a.value

def validRawConflict : RawConflict → Bool
  | .doNothing cols => cols.all validIdent
  | .doUpdate cols sets => !cols.isEmpty && cols.all validIdent && !sets.isEmpty && sets.all validRawAssign

def validRawSelect (q : RawSelect) : Bool :=
  validIdent q.fromTable &&
  validIdent q.fromAlias &&
  !q.projections.isEmpty &&
  q.projections.all validRawProj &&
  q.joins.all validRawJoin &&
  q.whereCond.all validScalarExpr &&
  q.groupBy.all validScalarExpr &&
  q.havingCond.all validRawExpr &&
  q.orderBy.all validRawOrder

def validRawInsert (q : RawInsert) : Bool :=
  validIdent q.tableName &&
  !q.columns.isEmpty &&
  q.columns.all validIdent &&
  q.columns.length == q.values.length &&
  q.values.all validScalarExpr &&
  q.conflict.all validRawConflict &&
  q.returning.all validRawReturning

def validRawUpdate (q : RawUpdate) : Bool :=
  validIdent q.tableName &&
  !q.sets.isEmpty &&
  q.sets.all validRawAssign &&
  q.whereCond.all validScalarExpr &&
  q.returning.all validRawReturning

def validRawDelete (q : RawDelete) : Bool :=
  validIdent q.tableName &&
  q.whereCond.all validScalarExpr &&
  q.returning.all validRawReturning

def validRawCreateTable (q : RawCreateTable) : Bool :=
  validIdent q.tableName && validSchema q.columns

/-- Valid index: valid names and a non-empty list of distinct columns. -/
def validRawCreateIndex (q : RawCreateIndex) : Bool :=
  validIdent q.indexName &&
  validIdent q.tableName &&
  !q.columns.isEmpty &&
  q.columns.all validIdent &&
  uniqueNames q.columns

def validRawDropIndex (q : RawDropIndex) : Bool :=
  validIdent q.indexName

def validRawStmt : RawStmt → Bool
  | .select q => validRawSelect q
  | .insert q => validRawInsert q
  | .update q => validRawUpdate q
  | .delete q => validRawDelete q
  | .createTable q => validRawCreateTable q
  | .createIndex q => validRawCreateIndex q
  | .dropIndex q => validRawDropIndex q

theorem hasAgg_erase (e : RawExpr) : (eraseRawExpr e).hasAgg = e.hasAgg := by
  induction e with
  | bin op l r ihl ihr => simp [eraseRawExpr, RawExpr.hasAgg, ihl, ihr]
  | coalesce l r ihl ihr => simp [eraseRawExpr, RawExpr.hasAgg, ihl, ihr]
  | not e ih => simp [eraseRawExpr, RawExpr.hasAgg, ih]
  | isNull e ih => simp [eraseRawExpr, RawExpr.hasAgg, ih]
  | isNotNull e ih => simp [eraseRawExpr, RawExpr.hasAgg, ih]
  | inList e hd tl ih => simp [eraseRawExpr, RawExpr.hasAgg, ih]
  | _ => rfl

theorem validRawExpr_erase (e : RawExpr) :
    validRawExpr (eraseRawExpr e) = validRawExpr e := by
  induction e with
  | col a n => rfl
  | param p => rfl
  | bin op l r ihl ihr => simp [eraseRawExpr, validRawExpr, ihl, ihr]
  | not e ih => simp [eraseRawExpr, validRawExpr, ih]
  | isNull e ih => simp [eraseRawExpr, validRawExpr, ih]
  | isNotNull e ih => simp [eraseRawExpr, validRawExpr, ih]
  | coalesce l r ihl ihr => simp [eraseRawExpr, validRawExpr, ihl, ihr]
  | inList e hd tl ih => simp [eraseRawExpr, validRawExpr, ih]
  | boolLit b => rfl
  | countAll => rfl
  | agg op e ih => simp [eraseRawExpr, validRawExpr, ih, hasAgg_erase]

theorem validScalarExpr_erase (e : RawExpr) :
    validScalarExpr (eraseRawExpr e) = validScalarExpr e := by
  simp [validScalarExpr, validRawExpr_erase, hasAgg_erase]

theorem validRawStmt_erase (stmt : RawStmt) :
    validRawStmt (eraseRawStmt stmt) = validRawStmt stmt := by
  have hrets : ∀ ps : List RawProj,
      (ps.map eraseRawProj).all validRawReturning = ps.all validRawReturning := by
    intro ps
    simp [List.all_map, Function.comp_def, eraseRawProj, validRawReturning, validScalarExpr_erase]
    rfl
  have hassigns : ∀ as : List RawAssign,
      (as.map eraseRawAssign).all validRawAssign = as.all validRawAssign := by
    intro as
    simp [List.all_map, Function.comp_def, eraseRawAssign, validRawAssign, validScalarExpr_erase]
    rfl
  have hopt : ∀ o : Option RawExpr,
      (o.map eraseRawExpr).all validScalarExpr = o.all validScalarExpr := by
    intro o
    cases o <;> simp [validScalarExpr_erase]
  have hexprs : ∀ es : List RawExpr,
      (es.map eraseRawExpr).all validScalarExpr = es.all validScalarExpr := by
    intro es
    simp [List.all_map, Function.comp_def, validScalarExpr_erase]
  cases stmt with
  | select q =>
    have hprojs : (q.projections.map eraseRawProj).all validRawProj = q.projections.all validRawProj := by
      simp [List.all_map, Function.comp_def, eraseRawProj, validRawProj, validRawExpr_erase]
      rfl
    have hjoins : (q.joins.map eraseRawJoin).all validRawJoin = q.joins.all validRawJoin := by
      simp [List.all_map, Function.comp_def, eraseRawJoin, validRawJoin, validScalarExpr_erase]
      rfl
    have horders : (q.orderBy.map eraseRawOrder).all validRawOrder = q.orderBy.all validRawOrder := by
      simp [List.all_map, Function.comp_def, eraseRawOrder, validRawOrder, validRawExpr_erase]
      rfl
    have hhaving : (q.havingCond.map eraseRawExpr).all validRawExpr = q.havingCond.all validRawExpr := by
      cases q.havingCond <;> simp [validRawExpr_erase]
    simp only [eraseRawStmt, eraseRawSelect, validRawStmt, validRawSelect, hprojs, hjoins, hopt,
      hexprs, hhaving, horders, List.isEmpty_map]
  | insert q =>
    have hconf : (q.conflict.map eraseRawConflict).all validRawConflict = q.conflict.all validRawConflict := by
      cases q.conflict with
      | none => rfl
      | some c =>
        cases c with
        | doNothing cols => rfl
        | doUpdate cols sets => simp [eraseRawConflict, validRawConflict, hassigns]
    simp only [eraseRawStmt, eraseRawInsert, validRawStmt, validRawInsert, hexprs, hconf, hrets,
      List.length_map]
  | update q =>
    simp only [eraseRawStmt, eraseRawUpdate, validRawStmt, validRawUpdate, hassigns, hopt, hrets,
      List.isEmpty_map]
  | delete q =>
    simp only [eraseRawStmt, eraseRawDelete, validRawStmt, validRawDelete, hopt, hrets]
  | createTable q => rfl
  | createIndex q => rfl
  | dropIndex q => rfl

/-! ## Independent decidable type checker on RawExpr and RawSelect -/

inductive CheckError where
  | invalidScope
  | unknownColumn (tableAlias colName : String)
  | typeMismatch (expected actual : SqlPrim)
  | invalidParam (p : TypedParam)
  | expectedNonNull (actual : SqlType)
  | emptyProjections
  | invalidProjectionAlias (alias : String)
  | duplicateProjectionAlias (alias : String)
  | nestedAggregate
  | misplacedAggregate
  | invalidGrouping
  deriving DecidableEq, Repr

/-- Check a list of parameters in an `IN (...)` list against the target primitive type. -/
def checkInListParams (expected : SqlPrim) (anyNull : Bool) :
    List TypedParam → Except CheckError SqlType
  | [] => .ok ⟨.bool, anyNull⟩
  | p :: rest =>
    if !p.wellTyped then .error (.invalidParam p)
    else if p.sqlType.prim != expected then .error (.typeMismatch expected p.sqlType.prim)
    else checkInListParams expected (anyNull || p.sqlType.nullable) rest

/-- Result type of an aggregate over an argument of type `t`. `COUNT` never returns `NULL`;
`SUM`, `MIN`, and `MAX` return `NULL` for a group without non-null input. -/
def checkAggArg (t : SqlType) : AggOp → Except CheckError SqlType
  | .count => .ok ⟨.int, false⟩
  | .sum => if t.prim == .int then .ok ⟨.int, true⟩ else .error (.typeMismatch .int t.prim)
  | .min => .ok ⟨t.prim, true⟩
  | .max => .ok ⟨t.prim, true⟩

/-- Type-check a `RawExpr` against a `Scope`, returning its inferred `SqlType`. -/
def checkRawExpr (sc : Scope) : RawExpr → Except CheckError SqlType
  | .col a n =>
    match Scope.lookupCol sc a n with
    | some t => .ok t
    | none => .error (.unknownColumn a n)
  | .param p =>
    if p.wellTyped then .ok p.sqlType else .error (.invalidParam p)
  | .bin op l r => do
    let tl ← checkRawExpr sc l
    let tr ← checkRawExpr sc r
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge =>
      if tl.prim == tr.prim then
        .ok ⟨.bool, tl.nullable || tr.nullable⟩
      else
        .error (.typeMismatch tl.prim tr.prim)
    | .and | .or =>
      if tl.prim != .bool then .error (.typeMismatch .bool tl.prim)
      else if tr.prim != .bool then .error (.typeMismatch .bool tr.prim)
      else .ok ⟨.bool, tl.nullable || tr.nullable⟩
    | .add | .sub | .mul =>
      if tl.prim != .int then .error (.typeMismatch .int tl.prim)
      else if tr.prim != .int then .error (.typeMismatch .int tr.prim)
      else .ok ⟨.int, tl.nullable || tr.nullable⟩
    | .like =>
      if tl.prim != .text then .error (.typeMismatch .text tl.prim)
      else if tr.prim != .text then .error (.typeMismatch .text tr.prim)
      else .ok ⟨.bool, tl.nullable || tr.nullable⟩
  | .not e => do
    let t ← checkRawExpr sc e
    if t.prim == .bool then .ok ⟨.bool, t.nullable⟩
    else .error (.typeMismatch .bool t.prim)
  | .isNull e => do
    let _ ← checkRawExpr sc e
    .ok ⟨.bool, false⟩
  | .isNotNull e => do
    let _ ← checkRawExpr sc e
    .ok ⟨.bool, false⟩
  | .coalesce l r => do
    let tl ← checkRawExpr sc l
    let tr ← checkRawExpr sc r
    if tl.prim == tr.prim then
      .ok ⟨tl.prim, tl.nullable && tr.nullable⟩
    else
      .error (.typeMismatch tl.prim tr.prim)
  | .inList e hd tl => do
    let te ← checkRawExpr sc e
    checkInListParams te.prim te.nullable (hd :: tl)
  | .boolLit _ => .ok ⟨.bool, false⟩
  | .countAll => .ok ⟨.int, false⟩
  | .agg op e => do
    let t ← checkRawExpr sc e
    if e.hasAgg then .error .nestedAggregate else checkAggArg t op

/-- Check projection list against a `Scope` and compute the output `Schema`. -/
def checkRawProjections (sc : Scope) : List RawProj → Except CheckError Schema
  | [] => .ok []
  | p :: ps => do
    if !validIdent p.alias then throw (.invalidProjectionAlias p.alias)
    let t ← checkRawExpr sc p.expr
    let rest ← checkRawProjections sc ps
    .ok (⟨p.alias, t, .none, none⟩ :: rest)

def checkRawJoins (sc : Scope) : List RawJoin → Except CheckError Unit
  | [] => .ok ()
  | j :: rest => do
    if j.onCond.hasAgg then throw .misplacedAggregate
    let tj ← checkRawExpr sc j.onCond
    if tj.prim != .bool then throw (.typeMismatch .bool tj.prim)
    checkRawJoins sc rest

def checkRawOrders (sc : Scope) : List RawOrder → Except CheckError Unit
  | [] => .ok ()
  | o :: rest => do
    let _ ← checkRawExpr sc o.expr
    checkRawOrders sc rest

def checkRawWhere (sc : Scope) : Option RawExpr → Except CheckError Unit
  | none => .ok ()
  | some w => do
    if w.hasAgg then throw .misplacedAggregate
    let tw ← checkRawExpr sc w
    if tw.prim != .bool then throw (.typeMismatch .bool tw.prim)
    .ok ()

def checkRawGroupBy (sc : Scope) : List RawExpr → Except CheckError Unit
  | [] => .ok ()
  | e :: rest => do
    if e.hasAgg then throw .misplacedAggregate
    let _ ← checkRawExpr sc e
    checkRawGroupBy sc rest

def checkRawHaving (sc : Scope) : Option RawExpr → Except CheckError Unit
  | none => .ok ()
  | some h => do
    let th ← checkRawExpr sc h
    if th.prim != .bool then throw (.typeMismatch .bool th.prim)
    .ok ()

/-- Type-check a `RawSelect` given its resolved `Scope`, returning the output `Schema`. -/
def checkRawSelect (sc : Scope) (q : RawSelect) : Except CheckError Schema := do
  if !Scope.wellFormed sc then throw .invalidScope
  if q.projections.isEmpty then throw .emptyProjections
  checkRawJoins sc q.joins
  checkRawWhere sc q.whereCond
  checkRawGroupBy sc q.groupBy
  checkRawHaving sc q.havingCond
  checkRawOrders sc q.orderBy
  if q.isAggregate && !q.isGrouped then throw .invalidGrouping
  let out ← checkRawProjections sc q.projections
  if !uniqueNames (out.map (·.name)) then
    match out with
    | c :: _ => throw (.duplicateProjectionAlias c.name)
    | [] => throw .emptyProjections
  .ok out

end Leanquill
