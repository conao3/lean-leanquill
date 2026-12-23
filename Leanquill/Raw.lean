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

/-- Type-erased, first-order SQL expression AST.
Column references are always table-qualified (`alias.col`) to prevent SQLite's
unqualified double-quoted string literal quirk.
`inList` carries a non-empty parameter list `(head, tail)` so `IN ()` is unrepresentable. -/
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
  deriving DecidableEq, Repr, Inhabited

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
  projections : List RawProj
  orderBy : List RawOrder := []
  limitOffset : Option LimitOffset := none
  deriving DecidableEq, Repr, Inhabited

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

/-- Type-erased SQL statement AST. -/
inductive RawStmt where
  | select (q : RawSelect)
  | insert (q : RawInsert)
  | update (q : RawUpdate)
  | delete (q : RawDelete)
  | createTable (q : RawCreateTable)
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

/-! ## Structural validity of raw statements -/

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

def validRawJoin (j : RawJoin) : Bool :=
  validIdent j.tableName && validIdent j.tableAlias && validRawExpr j.onCond

def validRawProj (p : RawProj) : Bool :=
  validIdent p.alias && validRawExpr p.expr

def validRawOrder (o : RawOrder) : Bool :=
  validRawExpr o.expr

def validRawAssign (a : RawAssign) : Bool :=
  validIdent a.column && validRawExpr a.value

def validRawConflict : RawConflict → Bool
  | .doNothing cols => cols.all validIdent
  | .doUpdate cols sets => !cols.isEmpty && cols.all validIdent && !sets.isEmpty && sets.all validRawAssign

def validRawSelect (q : RawSelect) : Bool :=
  validIdent q.fromTable &&
  validIdent q.fromAlias &&
  !q.projections.isEmpty &&
  q.projections.all validRawProj &&
  q.joins.all validRawJoin &&
  q.whereCond.all validRawExpr &&
  q.orderBy.all validRawOrder

def validRawInsert (q : RawInsert) : Bool :=
  validIdent q.tableName &&
  !q.columns.isEmpty &&
  q.columns.all validIdent &&
  q.columns.length == q.values.length &&
  q.values.all validRawExpr &&
  q.conflict.all validRawConflict &&
  q.returning.all validRawProj

def validRawUpdate (q : RawUpdate) : Bool :=
  validIdent q.tableName &&
  !q.sets.isEmpty &&
  q.sets.all validRawAssign &&
  q.whereCond.all validRawExpr &&
  q.returning.all validRawProj

def validRawDelete (q : RawDelete) : Bool :=
  validIdent q.tableName &&
  q.whereCond.all validRawExpr &&
  q.returning.all validRawProj

def validRawCreateTable (q : RawCreateTable) : Bool :=
  validIdent q.tableName && validSchema q.columns

def validRawStmt : RawStmt → Bool
  | .select q => validRawSelect q
  | .insert q => validRawInsert q
  | .update q => validRawUpdate q
  | .delete q => validRawDelete q
  | .createTable q => validRawCreateTable q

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

theorem validRawStmt_erase (stmt : RawStmt) :
    validRawStmt (eraseRawStmt stmt) = validRawStmt stmt := by
  have hprojs : ∀ ps : List RawProj, (ps.map eraseRawProj).all validRawProj = ps.all validRawProj := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p rest ih => simp [eraseRawProj, validRawProj, validRawExpr_erase, ih]
  have hassigns : ∀ as : List RawAssign, (as.map eraseRawAssign).all validRawAssign = as.all validRawAssign := by
    intro as
    induction as with
    | nil => rfl
    | cons a rest ih => simp [eraseRawAssign, validRawAssign, validRawExpr_erase, ih]
  have hopt : ∀ o : Option RawExpr, (o.map eraseRawExpr).all validRawExpr = o.all validRawExpr := by
    intro o
    cases o with
    | none => rfl
    | some e => simp [validRawExpr_erase]
  cases stmt with
  | select q =>
    have hjoins : (q.joins.map eraseRawJoin).all validRawJoin = q.joins.all validRawJoin := by
      induction q.joins with
      | nil => rfl
      | cons j rest ih => simp [eraseRawJoin, validRawJoin, validRawExpr_erase, ih]
    have horders : (q.orderBy.map eraseRawOrder).all validRawOrder = q.orderBy.all validRawOrder := by
      induction q.orderBy with
      | nil => rfl
      | cons o rest ih => simp [eraseRawOrder, validRawOrder, validRawExpr_erase, ih]
    simp [eraseRawStmt, eraseRawSelect, validRawStmt, validRawSelect, hprojs, hjoins, hopt, horders]
  | insert q =>
    have hvals : (q.values.map eraseRawExpr).all validRawExpr = q.values.all validRawExpr := by
      induction q.values with
      | nil => rfl
      | cons e rest ih => simp [validRawExpr_erase, ih]
    have hconf : (q.conflict.map eraseRawConflict).all validRawConflict = q.conflict.all validRawConflict := by
      cases q.conflict with
      | none => rfl
      | some c =>
        cases c with
        | doNothing cols => rfl
        | doUpdate cols sets => simp [eraseRawConflict, validRawConflict, hassigns]
    simp [eraseRawStmt, eraseRawInsert, validRawStmt, validRawInsert, hvals, hconf, hprojs]
  | update q =>
    simp [eraseRawStmt, eraseRawUpdate, validRawStmt, validRawUpdate, hassigns, hopt, hprojs]
  | delete q =>
    simp [eraseRawStmt, eraseRawDelete, validRawStmt, validRawDelete, hopt, hprojs]
  | createTable q => rfl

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
  deriving DecidableEq, Repr

/-- Check a list of parameters in an `IN (...)` list against the target primitive type. -/
def checkInListParams (expected : SqlPrim) (anyNull : Bool) :
    List TypedParam → Except CheckError SqlType
  | [] => .ok ⟨.bool, anyNull⟩
  | p :: rest =>
    if !p.wellTyped then .error (.invalidParam p)
    else if p.sqlType.prim != expected then .error (.typeMismatch expected p.sqlType.prim)
    else checkInListParams expected (anyNull || p.sqlType.nullable) rest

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

/-- Check projection list against a `Scope` and compute the output `Schema`. -/
def checkRawProjections (sc : Scope) : List RawProj → Except CheckError Schema
  | [] => .ok []
  | p :: ps => do
    if !validIdent p.alias then throw (.invalidProjectionAlias p.alias)
    let t ← checkRawExpr sc p.expr
    let rest ← checkRawProjections sc ps
    .ok (⟨p.alias, t, .none⟩ :: rest)

def checkRawJoins (sc : Scope) : List RawJoin → Except CheckError Unit
  | [] => .ok ()
  | j :: rest => do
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
    let tw ← checkRawExpr sc w
    if tw.prim != .bool then throw (.typeMismatch .bool tw.prim)
    .ok ()

/-- Type-check a `RawSelect` given its resolved `Scope`, returning the output `Schema`. -/
def checkRawSelect (sc : Scope) (q : RawSelect) : Except CheckError Schema := do
  if !Scope.wellFormed sc then throw .invalidScope
  if q.projections.isEmpty then throw .emptyProjections
  checkRawJoins sc q.joins
  checkRawWhere sc q.whereCond
  checkRawOrders sc q.orderBy
  let out ← checkRawProjections sc q.projections
  if !uniqueNames (out.map (·.name)) then
    match out with
    | c :: _ => throw (.duplicateProjectionAlias c.name)
    | [] => throw .emptyProjections
  .ok out

end Leanquill
