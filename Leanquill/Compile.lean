import Leanquill.Token

namespace Leanquill

/-! ## Statement-to-token emission (pure, first-order, total) -/

def BinOp.toTokens : BinOp → List SqlToken
  | .eq => [.lex (.sym .eq)]
  | .ne => [.lex (.sym .ne)]
  | .lt => [.lex (.sym .lt)]
  | .le => [.lex (.sym .le)]
  | .gt => [.lex (.sym .gt)]
  | .ge => [.lex (.sym .ge)]
  | .and => [.lex (.kw .and)]
  | .or => [.lex (.kw .or)]
  | .add => [.lex (.sym .plus)]
  | .sub => [.lex (.sym .minus)]
  | .mul => [.lex (.sym .star)]
  | .like => [.lex (.kw .like)]

def AggOp.toKw : AggOp → Kw
  | .count => .count
  | .sum => .sum
  | .min => .min
  | .max => .max

def intersperseComma : List (List SqlToken) → List SqlToken
  | [] => []
  | [x] => x
  | x :: xs => x ++ [.lex (.sym .comma)] ++ intersperseComma xs

def emitParamList : List TypedParam → List SqlToken
  | [] => []
  | [p] => [.param p]
  | p :: ps => .param p :: .lex (.sym .comma) :: emitParamList ps

/-- Emit a `RawExpr` to `List SqlToken`.
Every composite expression is parenthesized for LL(1) unambiguity and safe operator precedence.
This includes `NOT`, which binds more loosely than comparisons, `IS NULL`, and `IN`. -/
def emitExpr : RawExpr → List SqlToken
  | .col a n => [.lex (.qcol a n)]
  | .param p => [.param p]
  | .bin op l r =>
    [.lex (.sym .lparen)] ++ emitExpr l ++ op.toTokens ++ emitExpr r ++ [.lex (.sym .rparen)]
  | .not e =>
    [.lex (.sym .lparen), .lex (.kw .not)] ++ emitExpr e ++ [.lex (.sym .rparen)]
  | .isNull e =>
    [.lex (.sym .lparen)] ++ emitExpr e ++ [.lex (.kw .is), .lex (.kw .null), .lex (.sym .rparen)]
  | .isNotNull e =>
    [.lex (.sym .lparen)] ++ emitExpr e ++ [.lex (.kw .is), .lex (.kw .not), .lex (.kw .null), .lex (.sym .rparen)]
  | .coalesce l r =>
    [.lex (.kw .coalesce), .lex (.sym .lparen)] ++ emitExpr l ++ [.lex (.sym .comma)] ++ emitExpr r ++ [.lex (.sym .rparen)]
  | .inList e hd tl =>
    [.lex (.sym .lparen)] ++ emitExpr e ++ [.lex (.kw .in), .lex (.sym .lparen)] ++
      emitParamList (hd :: tl) ++ [.lex (.sym .rparen), .lex (.sym .rparen)]
  | .boolLit true => [.lex (.kw .true)]
  | .boolLit false => [.lex (.kw .false)]
  | .countAll =>
    [.lex (.kw .count), .lex (.sym .lparen), .lex (.sym .star), .lex (.sym .rparen)]
  | .agg op e =>
    [.lex (.kw op.toKw), .lex (.sym .lparen)] ++ emitExpr e ++ [.lex (.sym .rparen)]

def emitProj (p : RawProj) : List SqlToken :=
  emitExpr p.expr ++ [.lex (.kw .as), .lex (.ident p.alias)]

def emitProjList : List RawProj → List SqlToken
  | [] => []
  | [p] => emitProj p
  | p :: ps => emitProj p ++ [.lex (.sym .comma)] ++ emitProjList ps

def emitJoin (j : RawJoin) : List SqlToken :=
  let kindKw := match j.kind with | .inner => Kw.inner | .left => Kw.left
  [.lex (.kw kindKw), .lex (.kw .join), .lex (.ident j.tableName), .lex (.kw .as),
    .lex (.ident j.tableAlias), .lex (.kw .on)] ++ emitExpr j.onCond

def emitJoins : List RawJoin → List SqlToken
  | [] => []
  | j :: js => emitJoin j ++ emitJoins js

def emitOrder (o : RawOrder) : List SqlToken :=
  let dirKw := match o.dir with | .asc => Kw.asc | .desc => Kw.desc
  emitExpr o.expr ++ [.lex (.kw dirKw)]

def emitOrderList : List RawOrder → List SqlToken
  | [] => []
  | [o] => emitOrder o
  | o :: os => emitOrder o ++ [.lex (.sym .comma)] ++ emitOrderList os

def emitIdentList : List String → List SqlToken
  | [] => []
  | [c] => [.lex (.ident c)]
  | c :: cs => .lex (.ident c) :: .lex (.sym .comma) :: emitIdentList cs

def emitExprList : List RawExpr → List SqlToken
  | [] => []
  | [e] => emitExpr e
  | e :: es => emitExpr e ++ [.lex (.sym .comma)] ++ emitExprList es

def emitAssign (a : RawAssign) : List SqlToken :=
  [.lex (.ident a.column), .lex (.sym .eq)] ++ emitExpr a.value

def emitAssignList : List RawAssign → List SqlToken
  | [] => []
  | [a] => emitAssign a
  | a :: as => emitAssign a ++ [.lex (.sym .comma)] ++ emitAssignList as

def emitReturning : List RawProj → List SqlToken
  | [] => []
  | ps => [.lex (.kw .returning)] ++ emitProjList ps

def emitWhere : Option RawExpr → List SqlToken
  | none => []
  | some w => [.lex (.kw .where)] ++ emitExpr w

def emitGroupBy : List RawExpr → List SqlToken
  | [] => []
  | es => [.lex (.kw .group), .lex (.kw .by)] ++ emitExprList es

def emitHaving : Option RawExpr → List SqlToken
  | none => []
  | some h => [.lex (.kw .having)] ++ emitExpr h

def emitConflict : Option RawConflict → List SqlToken
  | none => []
  | some (.doNothing []) =>
    [.lex (.kw .on), .lex (.kw .conflict), .lex (.kw .do), .lex (.kw .nothing)]
  | some (.doNothing cols) =>
    [.lex (.kw .on), .lex (.kw .conflict), .lex (.sym .lparen)] ++ emitIdentList cols ++
      [.lex (.sym .rparen), .lex (.kw .do), .lex (.kw .nothing)]
  | some (.doUpdate cols sets) =>
    [.lex (.kw .on), .lex (.kw .conflict), .lex (.sym .lparen)] ++ emitIdentList cols ++
      [.lex (.sym .rparen), .lex (.kw .do), .lex (.kw .update), .lex (.kw .set)] ++ emitAssignList sets

def emitOrderClause : List RawOrder → List SqlToken
  | [] => []
  | os => [.lex (.kw .order), .lex (.kw .by)] ++ emitOrderList os

def emitLimitClause : Option LimitOffset → List SqlToken
  | none => []
  | some lo =>
    [.lex (.kw .limit), .lex (.nat lo.limit)] ++
    match lo.offset with
    | none => []
    | some off => [.lex (.kw .offset), .lex (.nat off)]

def emitSelect (q : RawSelect) : List SqlToken :=
  [.lex (.kw .select)] ++ emitProjList q.projections ++
  [.lex (.kw .from), .lex (.ident q.fromTable), .lex (.kw .as), .lex (.ident q.fromAlias)] ++
  emitJoins q.joins ++
  emitWhere q.whereCond ++
  emitGroupBy q.groupBy ++
  emitHaving q.havingCond ++
  emitOrderClause q.orderBy ++
  emitLimitClause q.limitOffset

def emitInsert (q : RawInsert) : List SqlToken :=
  [.lex (.kw .insert), .lex (.kw .into), .lex (.ident q.tableName), .lex (.sym .lparen)] ++
    emitIdentList q.columns ++
    [.lex (.sym .rparen), .lex (.kw .values), .lex (.sym .lparen)] ++
    emitExprList q.values ++
    [.lex (.sym .rparen)] ++
    emitConflict q.conflict ++
    emitReturning q.returning

def emitUpdate (q : RawUpdate) : List SqlToken :=
  [.lex (.kw .update), .lex (.ident q.tableName), .lex (.kw .set)] ++
    emitAssignList q.sets ++
    emitWhere q.whereCond ++
    emitReturning q.returning

def emitDelete (q : RawDelete) : List SqlToken :=
  [.lex (.kw .delete), .lex (.kw .from), .lex (.ident q.tableName)] ++
    emitWhere q.whereCond ++
    emitReturning q.returning

/-- Column type keyword per dialect. SQLite `STRICT` tables store `Bool` as `INTEGER`. -/
def Dialect.typeKw : Dialect → SqlPrim → Kw
  | .sqlite, .int => .integer
  | .sqlite, .text => .text
  | .sqlite, .bool => .integer
  | .postgres, .int => .bigint
  | .postgres, .text => .text
  | .postgres, .bool => .boolean

/-- Tokens after the closing parenthesis of `CREATE TABLE`: `STRICT` for SQLite only. -/
def Dialect.tableSuffix : Dialect → List SqlToken
  | .sqlite => [.lex (.kw .strict)]
  | .postgres => []

def emitOnDelete : Option FkAction → List SqlToken
  | none => []
  | some .cascade => [.lex (.kw .on), .lex (.kw .delete), .lex (.kw .cascade)]
  | some .setNull => [.lex (.kw .on), .lex (.kw .delete), .lex (.kw .set), .lex (.kw .null)]
  | some .restrict => [.lex (.kw .on), .lex (.kw .delete), .lex (.kw .restrict)]

def emitReferences : Option ForeignKey → List SqlToken
  | none => []
  | some fk =>
    [.lex (.kw .references), .lex (.ident fk.table), .lex (.sym .lparen), .lex (.ident fk.column),
      .lex (.sym .rparen)] ++ emitOnDelete fk.onDelete

def emitColumnDefFor (d : Dialect) (c : ColumnDef) : List SqlToken :=
  let constr :=
    match c.constraint with
    | .none => []
    | .primaryKey => [.lex (.kw .primary), .lex (.kw .key)]
    | .unique => [.lex (.kw .unique)]
  let nn := if c.sqlType.nullable then [] else [.lex (.kw .not), .lex (.kw .null)]
  [.lex (.ident c.name), .lex (.kw (d.typeKw c.sqlType.prim))] ++ constr ++ nn ++
    emitReferences c.references

def emitColumnDef : ColumnDef → List SqlToken :=
  emitColumnDefFor .sqlite

def emitColumnDefListFor (d : Dialect) : List ColumnDef → List SqlToken
  | [] => []
  | [c] => emitColumnDefFor d c
  | c :: cs => emitColumnDefFor d c ++ [.lex (.sym .comma)] ++ emitColumnDefListFor d cs

def emitColumnDefList : List ColumnDef → List SqlToken :=
  emitColumnDefListFor .sqlite

def emitCreateTableFor (d : Dialect) (q : RawCreateTable) : List SqlToken :=
  let ine := if q.ifNotExists then [.lex (.kw .if), .lex (.kw .not), .lex (.kw .exists)] else []
  [.lex (.kw .create), .lex (.kw .table)] ++ ine ++
    [.lex (.ident q.tableName), .lex (.sym .lparen)] ++
    emitColumnDefListFor d q.columns ++
    [.lex (.sym .rparen)] ++ d.tableSuffix

def emitCreateTable : RawCreateTable → List SqlToken :=
  emitCreateTableFor .sqlite

def emitCreateIndex (q : RawCreateIndex) : List SqlToken :=
  let uniq := if q.unique then [.lex (.kw .unique)] else []
  let ine := if q.ifNotExists then [.lex (.kw .if), .lex (.kw .not), .lex (.kw .exists)] else []
  [.lex (.kw .create)] ++ uniq ++ [.lex (.kw .index)] ++ ine ++
    [.lex (.ident q.indexName), .lex (.kw .on), .lex (.ident q.tableName), .lex (.sym .lparen)] ++
    emitIdentList q.columns ++ [.lex (.sym .rparen)]

def emitDropIndex (q : RawDropIndex) : List SqlToken :=
  let ie := if q.ifExists then [.lex (.kw .if), .lex (.kw .exists)] else []
  [.lex (.kw .drop), .lex (.kw .index)] ++ ie ++ [.lex (.ident q.indexName)]

/-- Comma-separated columns qualified by `tableAlias`. -/
def emitQcolList (tableAlias : String) : List String → List SqlToken
  | [] => []
  | [c] => [.lex (.qcol tableAlias c)]
  | c :: cs => .lex (.qcol tableAlias c) :: .lex (.sym .comma) :: emitQcolList tableAlias cs

/-- `INSERT INTO target (cols) SELECT source.cols FROM source`, used by table rebuilds. The selected
columns are qualified, so SQLite rejects a missing column instead of copying its name as text. -/
def emitCopyRows (source target : String) (cols : List String) : List SqlToken :=
  [.lex (.kw .insert), .lex (.kw .into), .lex (.ident target), .lex (.sym .lparen)] ++
    emitIdentList cols ++ [.lex (.sym .rparen), .lex (.kw .select)] ++
    emitQcolList source cols ++ [.lex (.kw .from), .lex (.ident source)]

/-- Emit any `RawStmt` into a `List SqlToken` for dialect `d`.
Only `CREATE TABLE` depends on the dialect. -/
def emitStmtFor (d : Dialect) : RawStmt → List SqlToken
  | .select q => emitSelect q
  | .insert q => emitInsert q
  | .update q => emitUpdate q
  | .delete q => emitDelete q
  | .createTable q => emitCreateTableFor d q
  | .createIndex q => emitCreateIndex q
  | .dropIndex q => emitDropIndex q

/-- Emit any `RawStmt` into a SQLite `List SqlToken`. -/
def emitStmt : RawStmt → List SqlToken :=
  emitStmtFor .sqlite

/-- Compilation error reported when a raw statement violates validity or the parameter limit. -/
inductive CompileError where
  | invalidStatement
  | tooManyParams (count limit : Nat)
  deriving DecidableEq, Repr

/-- Compile a `RawStmt` into parameterized SQL for dialect `d` with an explicit maximum parameter bound. -/
def compileRawWithLimitFor (d : Dialect) (limit : Nat) (stmt : RawStmt) :
    Except CompileError CompiledSql :=
  if !validRawStmt stmt then
    .error .invalidStatement
  else
    let assigned := assignSlots (emitStmtFor d stmt)
    if assigned.2.length > limit then
      .error (.tooManyParams assigned.2.length limit)
    else
      .ok ⟨renderPiecesWith d assigned.1, assigned.2⟩

/-- Compile a `RawStmt` into SQLite parameterized SQL with an explicit maximum parameter bound. -/
def compileRawWithLimit : Nat → RawStmt → Except CompileError CompiledSql :=
  compileRawWithLimitFor .sqlite

/-- Compile a `RawStmt` for dialect `d`, enforcing validity and the dialect's parameter limit. -/
def compileRawFor (d : Dialect) (stmt : RawStmt) : Except CompileError CompiledSql :=
  compileRawWithLimitFor d d.maxParams stmt

/-- Compile a `RawStmt` into SQLite parameterized SQL, enforcing validity and the 32,766 parameter limit. -/
def compileRaw : RawStmt → Except CompileError CompiledSql :=
  compileRawFor .sqlite

/-! ## Parameter order and erasure invariance theorems -/

private theorem tokenParams_append (a b : List SqlToken) :
    tokenParams (a ++ b) = tokenParams a ++ tokenParams b := by
  induction a with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp [tokenParams, ih]

private theorem emitParamList_params (ps : List TypedParam) :
    tokenParams (emitParamList ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons p2 rest2 =>
      simpa [emitParamList, tokenParams] using ih

theorem emitExpr_params (e : RawExpr) :
    tokenParams (emitExpr e) = collectExprParams e := by
  induction e with
  | col a n => rfl
  | param p => rfl
  | bin op l r ihl ihr =>
    cases op <;> simp [emitExpr, BinOp.toTokens, collectExprParams, tokenParams_append, tokenParams, ihl, ihr]
  | not e ih =>
    simp [emitExpr, collectExprParams, tokenParams_append, tokenParams, ih]
  | isNull e ih =>
    simp [emitExpr, collectExprParams, tokenParams_append, tokenParams, ih]
  | isNotNull e ih =>
    simp [emitExpr, collectExprParams, tokenParams_append, tokenParams, ih]
  | coalesce l r ihl ihr =>
    simp [emitExpr, collectExprParams, tokenParams_append, tokenParams, ihl, ihr]
  | inList e hd tl ih =>
    simp [emitExpr, collectExprParams, tokenParams_append, tokenParams, ih, emitParamList_params]
  | boolLit b =>
    cases b <;> rfl
  | countAll => rfl
  | agg op e ih =>
    simp [emitExpr, collectExprParams, tokenParams_append, tokenParams, ih]

private theorem emitProjList_params (ps : List RawProj) :
    tokenParams (emitProjList ps) = collectProjsParams ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => simp [emitProjList, emitProj, collectProjsParams, tokenParams_append, tokenParams, emitExpr_params]
    | cons p2 rest2 =>
      simp only [emitProjList, emitProj, collectProjsParams, List.flatMap_cons, tokenParams_append,
        tokenParams, emitExpr_params, List.append_nil]
      simpa [collectProjsParams] using congrArg (collectExprParams p.expr ++ ·) ih

private theorem emitJoins_params (js : List RawJoin) :
    tokenParams (emitJoins js) = collectJoinsParams js := by
  induction js with
  | nil => rfl
  | cons j rest ih =>
    cases j.kind <;>
      simp [emitJoins, emitJoin, collectJoinsParams, tokenParams_append, tokenParams, emitExpr_params, ih]

private theorem emitOrderList_params (os : List RawOrder) :
    tokenParams (emitOrderList os) = collectOrdersParams os := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    cases rest with
    | nil => cases o.dir <;> simp [emitOrderList, emitOrder, collectOrdersParams, tokenParams_append, tokenParams, emitExpr_params]
    | cons o2 rest2 =>
      cases o.dir <;>
        simpa [emitOrderList, emitOrder, collectOrdersParams, tokenParams_append, tokenParams, emitExpr_params] using
          congrArg (collectExprParams o.expr ++ ·) ih

private theorem emitIdentList_params (cs : List String) :
    tokenParams (emitIdentList cs) = [] := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => rfl
    | cons c2 rest2 => simpa [emitIdentList, tokenParams] using ih

private theorem emitExprList_params (es : List RawExpr) :
    tokenParams (emitExprList es) = es.flatMap collectExprParams := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases rest with
    | nil => simp [emitExprList, emitExpr_params]
    | cons e2 rest2 =>
      simpa [emitExprList, tokenParams_append, tokenParams, emitExpr_params] using
        congrArg (collectExprParams e ++ ·) ih

private theorem emitAssignList_params (as : List RawAssign) :
    tokenParams (emitAssignList as) = collectAssignsParams as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp [emitAssignList, emitAssign, collectAssignsParams, tokenParams, emitExpr_params]
    | cons a2 rest2 =>
      simp only [emitAssignList, emitAssign, collectAssignsParams, List.flatMap_cons,
        tokenParams_append, tokenParams, emitExpr_params, List.nil_append, List.append_assoc]
      rw [ih]
      rfl

private theorem emitWhere_params (w : Option RawExpr) :
    tokenParams (emitWhere w) = (w.map collectExprParams).getD [] := by
  cases w with
  | none => rfl
  | some e => simp [emitWhere, tokenParams, emitExpr_params]

private theorem emitGroupBy_params (es : List RawExpr) :
    tokenParams (emitGroupBy es) = es.flatMap collectExprParams := by
  cases es with
  | nil => rfl
  | cons e rest => simp [emitGroupBy, tokenParams, emitExprList_params]

private theorem emitHaving_params (h : Option RawExpr) :
    tokenParams (emitHaving h) = (h.map collectExprParams).getD [] := by
  cases h with
  | none => rfl
  | some e => simp [emitHaving, tokenParams, emitExpr_params]

private theorem emitReturning_params (ps : List RawProj) :
    tokenParams (emitReturning ps) = collectProjsParams ps := by
  cases ps with
  | nil => rfl
  | cons p rest => simp [emitReturning, tokenParams, emitProjList_params]

private theorem emitConflict_params (c : Option RawConflict) :
    tokenParams (emitConflict c) = collectConflictParams c := by
  cases c with
  | none => rfl
  | some conf =>
    cases conf with
    | doNothing cols =>
      cases cols with
      | nil => rfl
      | cons c cs => simp [emitConflict, collectConflictParams, tokenParams_append, tokenParams, emitIdentList_params]
    | doUpdate cols sets =>
      simp [emitConflict, collectConflictParams, tokenParams_append, tokenParams, emitIdentList_params, emitAssignList_params]

private theorem emitOrderClause_params (os : List RawOrder) :
    tokenParams (emitOrderClause os) = collectOrdersParams os := by
  cases os with
  | nil => rfl
  | cons o rest => simp [emitOrderClause, tokenParams, emitOrderList_params]

private theorem emitLimitClause_params (lo : Option LimitOffset) :
    tokenParams (emitLimitClause lo) = [] := by
  cases lo with
  | none => rfl
  | some l =>
    cases h : l.offset with
    | none => simp [emitLimitClause, h, tokenParams]
    | some _ => simp [emitLimitClause, h, tokenParams]

private theorem emitReferences_params (fk : Option ForeignKey) :
    tokenParams (emitReferences fk) = [] := by
  match fk with
  | none => rfl
  | some ⟨_, _, none⟩ => rfl
  | some ⟨_, _, some a⟩ => cases a <;> rfl

theorem emitColumnDefFor_params (d : Dialect) (c : ColumnDef) :
    tokenParams (emitColumnDefFor d c) = [] := by
  unfold emitColumnDefFor
  cases c.constraint <;> cases c.sqlType.nullable <;>
    simp [tokenParams, emitReferences_params]

private theorem emitColumnDefListFor_params (d : Dialect) (cs : List ColumnDef) :
    tokenParams (emitColumnDefListFor d cs) = [] := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hc := emitColumnDefFor_params d c
    cases rest with
    | nil => exact hc
    | cons c2 rest2 =>
      simp [emitColumnDefListFor, tokenParams_append, tokenParams, hc, ih]

theorem emitCreateTableFor_params (d : Dialect) (q : RawCreateTable) :
    tokenParams (emitCreateTableFor d q) = [] := by
  cases h : q.ifNotExists <;> cases d <;>
    simp [emitCreateTableFor, h, Dialect.tableSuffix, tokenParams_append, tokenParams,
      emitColumnDefListFor_params]

private theorem emitCreateIndex_params (q : RawCreateIndex) :
    tokenParams (emitCreateIndex q) = [] := by
  cases hu : q.unique <;> cases hi : q.ifNotExists <;>
    simp [emitCreateIndex, hu, hi, tokenParams_append, tokenParams, emitIdentList_params]

private theorem emitDropIndex_params (q : RawDropIndex) :
    tokenParams (emitDropIndex q) = [] := by
  cases hi : q.ifExists <;> simp [emitDropIndex, hi, tokenParams]

private theorem emitQcolList_params (a : String) (cs : List String) :
    tokenParams (emitQcolList a cs) = [] := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => rfl
    | cons c2 rest2 => simpa [emitQcolList, tokenParams] using ih

theorem emitCopyRows_params (source target : String) (cols : List String) :
    tokenParams (emitCopyRows source target cols) = [] := by
  simp [emitCopyRows, tokenParams_append, tokenParams, emitIdentList_params, emitQcolList_params]

/-- Emitted parameter tokens appear in `collectStmtParams` order in every dialect. -/
theorem emitStmtFor_params (d : Dialect) (stmt : RawStmt) :
    tokenParams (emitStmtFor d stmt) = collectStmtParams stmt := by
  cases stmt with
  | select q =>
    simp [emitStmtFor, emitSelect, collectStmtParams, collectSelectParams, tokenParams_append, tokenParams,
      emitProjList_params, emitJoins_params, emitWhere_params, emitGroupBy_params,
      emitHaving_params, emitOrderClause_params, emitLimitClause_params]
  | insert q =>
    simp [emitStmtFor, emitInsert, collectStmtParams, collectInsertParams, tokenParams_append, tokenParams,
      emitIdentList_params, emitExprList_params, emitConflict_params, emitReturning_params]
  | update q =>
    simp [emitStmtFor, emitUpdate, collectStmtParams, collectUpdateParams, tokenParams_append, tokenParams,
      emitAssignList_params, emitWhere_params, emitReturning_params]
  | delete q =>
    simp [emitStmtFor, emitDelete, collectStmtParams, collectDeleteParams, tokenParams_append, tokenParams,
      emitWhere_params, emitReturning_params]
  | createTable q => exact emitCreateTableFor_params d q
  | createIndex q => exact emitCreateIndex_params q
  | dropIndex q => exact emitDropIndex_params q

theorem emitStmt_params (stmt : RawStmt) :
    tokenParams (emitStmt stmt) = collectStmtParams stmt :=
  emitStmtFor_params .sqlite stmt

private theorem emitParamList_erase (ps : List TypedParam) :
    emitParamList (ps.map TypedParam.erase) = (emitParamList ps).map eraseToken := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons p2 rest2 => simpa [emitParamList, eraseToken] using ih

theorem emitExpr_erase (e : RawExpr) :
    emitExpr (eraseRawExpr e) = (emitExpr e).map eraseToken := by
  induction e with
  | col a n => rfl
  | param p => rfl
  | bin op l r ihl ihr =>
    cases op <;> simp [eraseRawExpr, emitExpr, BinOp.toTokens, eraseToken, List.map_append, ihl, ihr]
  | not e ih => simp [eraseRawExpr, emitExpr, eraseToken, List.map_append, ih]
  | isNull e ih => simp [eraseRawExpr, emitExpr, eraseToken, List.map_append, ih]
  | isNotNull e ih => simp [eraseRawExpr, emitExpr, eraseToken, List.map_append, ih]
  | coalesce l r ihl ihr => simp [eraseRawExpr, emitExpr, eraseToken, List.map_append, ihl, ihr]
  | inList e hd tl ih =>
    have hpl := emitParamList_erase (hd :: tl)
    simpa [eraseRawExpr, emitExpr, eraseToken, List.map_append, ih] using hpl
  | boolLit b => cases b <;> rfl
  | countAll => rfl
  | agg op e ih => simp [eraseRawExpr, emitExpr, eraseToken, List.map_append, ih]

private theorem emitIdentList_map_erase (cs : List String) :
    (emitIdentList cs).map eraseToken = emitIdentList cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => rfl
    | cons c2 rest2 => simpa [emitIdentList, eraseToken] using ih

private theorem emitProjList_erase (ps : List RawProj) :
    emitProjList (ps.map eraseRawProj) = (emitProjList ps).map eraseToken := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => simp [emitProjList, emitProj, eraseRawProj, eraseToken, List.map_append, emitExpr_erase]
    | cons p2 rest2 =>
      change emitProj (eraseRawProj p) ++ [SqlToken.lex (.sym .comma)] ++ emitProjList ((p2 :: rest2).map eraseRawProj) =
        (emitProj p ++ [SqlToken.lex (.sym .comma)] ++ emitProjList (p2 :: rest2)).map eraseToken
      rw [ih]
      simp [emitProj, eraseRawProj, eraseToken, List.map_append, emitExpr_erase]

private theorem emitJoins_erase (js : List RawJoin) :
    emitJoins (js.map eraseRawJoin) = (emitJoins js).map eraseToken := by
  induction js with
  | nil => rfl
  | cons j rest ih =>
    cases j.kind <;>
      simp [emitJoins, emitJoin, eraseRawJoin, eraseToken, List.map_append, emitExpr_erase, ih]

private theorem emitOrderList_erase (os : List RawOrder) :
    emitOrderList (os.map eraseRawOrder) = (emitOrderList os).map eraseToken := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    cases rest with
    | nil => cases o.dir <;> simp [emitOrderList, emitOrder, eraseRawOrder, eraseToken, List.map_append, emitExpr_erase]
    | cons o2 rest2 =>
      change emitOrder (eraseRawOrder o) ++ [SqlToken.lex (.sym .comma)] ++ emitOrderList ((o2 :: rest2).map eraseRawOrder) =
        (emitOrder o ++ [SqlToken.lex (.sym .comma)] ++ emitOrderList (o2 :: rest2)).map eraseToken
      rw [ih]
      cases o.dir <;> simp [emitOrder, eraseRawOrder, eraseToken, List.map_append, emitExpr_erase]

private theorem emitExprList_erase (es : List RawExpr) :
    emitExprList (es.map eraseRawExpr) = (emitExprList es).map eraseToken := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases rest with
    | nil => simp [emitExprList, emitExpr_erase]
    | cons e2 rest2 =>
      change emitExpr (eraseRawExpr e) ++ [SqlToken.lex (.sym .comma)] ++ emitExprList ((e2 :: rest2).map eraseRawExpr) =
        (emitExpr e ++ [SqlToken.lex (.sym .comma)] ++ emitExprList (e2 :: rest2)).map eraseToken
      rw [ih]
      simp [eraseToken, List.map_append, emitExpr_erase]

private theorem emitAssignList_erase (as : List RawAssign) :
    emitAssignList (as.map eraseRawAssign) = (emitAssignList as).map eraseToken := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp [emitAssignList, emitAssign, eraseRawAssign, eraseToken, emitExpr_erase]
    | cons a2 rest2 =>
      change emitAssign (eraseRawAssign a) ++ [SqlToken.lex (.sym .comma)] ++ emitAssignList ((a2 :: rest2).map eraseRawAssign) =
        (emitAssign a ++ [SqlToken.lex (.sym .comma)] ++ emitAssignList (a2 :: rest2)).map eraseToken
      rw [ih]
      simp [emitAssign, eraseRawAssign, eraseToken, List.map_append, emitExpr_erase]

private theorem emitWhere_erase (w : Option RawExpr) :
    emitWhere (w.map eraseRawExpr) = (emitWhere w).map eraseToken := by
  cases w with
  | none => rfl
  | some e => simp [emitWhere, eraseToken, emitExpr_erase]

private theorem emitGroupBy_erase (es : List RawExpr) :
    emitGroupBy (es.map eraseRawExpr) = (emitGroupBy es).map eraseToken := by
  cases es with
  | nil => rfl
  | cons e rest =>
    change [SqlToken.lex (.kw .group), SqlToken.lex (.kw .by)] ++ emitExprList ((e :: rest).map eraseRawExpr) =
      ([SqlToken.lex (.kw .group), SqlToken.lex (.kw .by)] ++ emitExprList (e :: rest)).map eraseToken
    rw [emitExprList_erase]
    simp [eraseToken]

private theorem emitHaving_erase (h : Option RawExpr) :
    emitHaving (h.map eraseRawExpr) = (emitHaving h).map eraseToken := by
  cases h with
  | none => rfl
  | some e => simp [emitHaving, eraseToken, emitExpr_erase]

private theorem emitReturning_erase (ps : List RawProj) :
    emitReturning (ps.map eraseRawProj) = (emitReturning ps).map eraseToken := by
  cases ps with
  | nil => rfl
  | cons p rest =>
    change [SqlToken.lex (.kw .returning)] ++ emitProjList ((p :: rest).map eraseRawProj) =
      ([SqlToken.lex (.kw .returning)] ++ emitProjList (p :: rest)).map eraseToken
    rw [emitProjList_erase]
    simp [eraseToken]

private theorem emitConflict_erase (c : Option RawConflict) :
    emitConflict (c.map eraseRawConflict) = (emitConflict c).map eraseToken := by
  cases c with
  | none => rfl
  | some conf =>
    cases conf with
    | doNothing cols =>
      cases cols with
      | nil => rfl
      | cons c cs => simp [emitConflict, eraseRawConflict, eraseToken, List.map_append, emitIdentList_map_erase]
    | doUpdate cols sets =>
      simp [emitConflict, eraseRawConflict, eraseToken, List.map_append, emitIdentList_map_erase, emitAssignList_erase]

private theorem emitOrderClause_erase (os : List RawOrder) :
    emitOrderClause (os.map eraseRawOrder) = (emitOrderClause os).map eraseToken := by
  cases os with
  | nil => rfl
  | cons o rest =>
    change [SqlToken.lex (.kw .order), SqlToken.lex (.kw .by)] ++ emitOrderList ((o :: rest).map eraseRawOrder) =
      ([SqlToken.lex (.kw .order), SqlToken.lex (.kw .by)] ++ emitOrderList (o :: rest)).map eraseToken
    rw [emitOrderList_erase]
    simp [eraseToken]

private theorem emitLimitClause_map_erase (lo : Option LimitOffset) :
    (emitLimitClause lo).map eraseToken = emitLimitClause lo := by
  cases lo with
  | none => rfl
  | some l =>
    cases h : l.offset with
    | none => simp [emitLimitClause, h, eraseToken]
    | some _ => simp [emitLimitClause, h, eraseToken]

private theorem map_eraseToken_of_no_params (toks : List SqlToken) (h : tokenParams toks = []) :
    toks.map eraseToken = toks := by
  induction toks with
  | nil => rfl
  | cons t rest ih =>
    cases t with
    | lex l => simp [eraseToken, ih h]
    | param p => simp [tokenParams] at h

theorem emitStmtFor_erase (d : Dialect) (stmt : RawStmt) :
    emitStmtFor d (eraseRawStmt stmt) = (emitStmtFor d stmt).map eraseToken := by
  cases stmt with
  | select q =>
    simp [emitStmtFor, eraseRawStmt, eraseRawSelect, emitSelect, eraseToken, List.map_append,
      emitProjList_erase, emitJoins_erase, emitWhere_erase, emitGroupBy_erase,
      emitHaving_erase, emitOrderClause_erase, emitLimitClause_map_erase]
  | insert q =>
    simp [emitStmtFor, eraseRawStmt, eraseRawInsert, emitInsert, eraseToken, List.map_append,
      emitIdentList_map_erase, emitExprList_erase, emitConflict_erase, emitReturning_erase]
  | update q =>
    simp [emitStmtFor, eraseRawStmt, eraseRawUpdate, emitUpdate, eraseToken, List.map_append,
      emitAssignList_erase, emitWhere_erase, emitReturning_erase]
  | delete q =>
    simp [emitStmtFor, eraseRawStmt, eraseRawDelete, emitDelete, eraseToken, List.map_append,
      emitWhere_erase, emitReturning_erase]
  | createTable q =>
    exact (map_eraseToken_of_no_params _ (emitCreateTableFor_params d q)).symm
  | createIndex q =>
    exact (map_eraseToken_of_no_params _ (emitCreateIndex_params q)).symm
  | dropIndex q =>
    exact (map_eraseToken_of_no_params _ (emitDropIndex_params q)).symm

theorem emitStmt_erase (stmt : RawStmt) :
    emitStmt (eraseRawStmt stmt) = (emitStmt stmt).map eraseToken :=
  emitStmtFor_erase .sqlite stmt

private theorem tokenParams_map_erase (toks : List SqlToken) :
    tokenParams (toks.map eraseToken) = (tokenParams toks).map TypedParam.erase := by
  induction toks with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [eraseToken, tokenParams, ih]

/-- Non-interference in every dialect: replacing all bound parameter values never changes the
emitted SQL string or compilation outcome. Directly justifies prepared-statement caching keyed by `sql`. -/
theorem compileRawWithLimitFor_erase_sql (d : Dialect) (limit : Nat) (stmt : RawStmt) :
    (compileRawWithLimitFor d limit (eraseRawStmt stmt)).map (·.sql) =
      (compileRawWithLimitFor d limit stmt).map (·.sql) := by
  unfold compileRawWithLimitFor
  rw [validRawStmt_erase, emitStmtFor_erase]
  have hp : (assignSlots ((emitStmtFor d stmt).map eraseToken)).1 = (assignSlots (emitStmtFor d stmt)).1 :=
    assignSlots_pieces_erase (emitStmtFor d stmt)
  have hlen : (assignSlots ((emitStmtFor d stmt).map eraseToken)).2.length =
      (assignSlots (emitStmtFor d stmt)).2.length := by
    rw [assignSlots_params, assignSlots_params, tokenParams_map_erase, List.length_map]
  cases hv : validRawStmt stmt
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlen, hp]
    split <;> rfl

theorem compileRawFor_erase_sql (d : Dialect) (stmt : RawStmt) :
    (compileRawFor d (eraseRawStmt stmt)).map (·.sql) = (compileRawFor d stmt).map (·.sql) :=
  compileRawWithLimitFor_erase_sql d d.maxParams stmt

theorem compileRawWithLimit_erase_sql (limit : Nat) (stmt : RawStmt) :
    (compileRawWithLimit limit (eraseRawStmt stmt)).map (·.sql) =
      (compileRawWithLimit limit stmt).map (·.sql) :=
  compileRawWithLimitFor_erase_sql .sqlite limit stmt

theorem compileRaw_erase_sql (stmt : RawStmt) :
    (compileRaw (eraseRawStmt stmt)).map (·.sql) = (compileRaw stmt).map (·.sql) :=
  compileRawFor_erase_sql .sqlite stmt

/-- Emitted parameters match `collectStmtParams` in exact left-to-right order (option-mapped form). -/
theorem compileRawWithLimitFor_params_map (d : Dialect) (limit : Nat) (stmt : RawStmt) :
    (compileRawWithLimitFor d limit stmt).toOption.map (·.params) =
      if validRawStmt stmt && (collectStmtParams stmt).length ≤ limit then
        some (collectStmtParams stmt)
      else
        none := by
  unfold compileRawWithLimitFor
  cases hv : validRawStmt stmt
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      assignSlots_params, emitStmtFor_params]
    by_cases hgt : (collectStmtParams stmt).length > limit
    · have hle : ¬((collectStmtParams stmt).length ≤ limit) := by omega
      simp [hgt, hle, Except.toOption]
    · have hle : (collectStmtParams stmt).length ≤ limit := by omega
      simp [hgt, hle, Except.toOption]

theorem compileRawWithLimit_params_map (limit : Nat) (stmt : RawStmt) :
    (compileRawWithLimit limit stmt).toOption.map (·.params) =
      if validRawStmt stmt && (collectStmtParams stmt).length ≤ limit then
        some (collectStmtParams stmt)
      else
        none :=
  compileRawWithLimitFor_params_map .sqlite limit stmt

/-- Emitted parameters match `collectStmtParams` in exact left-to-right order in every dialect. -/
theorem compileRawFor_params (d : Dialect) (stmt : RawStmt) (c : CompiledSql)
    (h : compileRawFor d stmt = .ok c) :
    c.params = collectStmtParams stmt := by
  have hm := compileRawWithLimitFor_params_map d d.maxParams stmt
  unfold compileRawFor at h
  rw [h] at hm
  simp only [Except.toOption, Option.map_some] at hm
  split at hm
  · exact Option.some.inj hm
  · cases hm

theorem compileRaw_params (stmt : RawStmt) (c : CompiledSql)
    (h : compileRaw stmt = .ok c) :
    c.params = collectStmtParams stmt :=
  compileRawFor_params .sqlite stmt c h

/-- Biconditional acceptance criterion for `compileRawWithLimitFor`. -/
theorem compileRawWithLimitFor_isOk_iff (d : Dialect) (limit : Nat) (stmt : RawStmt) :
    (compileRawWithLimitFor d limit stmt).isOk = true ↔
      validRawStmt stmt = true ∧ (collectStmtParams stmt).length ≤ limit := by
  unfold compileRawWithLimitFor
  cases hv : validRawStmt stmt
  · simp [Except.isOk, Except.toBool]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and,
      assignSlots_params, emitStmtFor_params]
    by_cases hgt : (collectStmtParams stmt).length > limit
    · simp only [hgt, ↓reduceIte, Except.isOk, Except.toBool, Bool.false_eq_true, false_iff]
      omega
    · simp only [hgt, ↓reduceIte, Except.isOk, Except.toBool, true_iff]
      omega

theorem compileRawWithLimit_isOk_iff (limit : Nat) (stmt : RawStmt) :
    (compileRawWithLimit limit stmt).isOk = true ↔
      validRawStmt stmt = true ∧ (collectStmtParams stmt).length ≤ limit :=
  compileRawWithLimitFor_isOk_iff .sqlite limit stmt

/-- Biconditional acceptance criterion for `compileRawFor` with the dialect's parameter limit. -/
theorem compileRawFor_isOk_iff (d : Dialect) (stmt : RawStmt) :
    (compileRawFor d stmt).isOk = true ↔
      validRawStmt stmt = true ∧ (collectStmtParams stmt).length ≤ d.maxParams :=
  compileRawWithLimitFor_isOk_iff d d.maxParams stmt

/-- Biconditional acceptance criterion for `compileRaw`. -/
theorem compileRaw_isOk_iff (stmt : RawStmt) :
    (compileRaw stmt).isOk = true ↔
      validRawStmt stmt = true ∧ (collectStmtParams stmt).length ≤ maxSqliteParams :=
  compileRawFor_isOk_iff .sqlite stmt

end Leanquill
