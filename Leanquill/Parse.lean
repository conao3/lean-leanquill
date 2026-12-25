import Leanquill.Compile

namespace Leanquill

/-! ## Independent recursive-descent parser for emitted SQL token streams

This parser enforces qualified column references (`"alias"."col"`) in all expressions
(unqualified `.ident` tokens are rejected in expression position) and recovers the
exact `RawStmt` from `emitStmtFor d` in each dialect (modulo SQLite's `INTEGER` storage class
for `Bool` columns in `CREATE TABLE ... STRICT`; PostgreSQL has a distinct `BOOLEAN` type). -/

def parseBinOp : SqlToken → Option BinOp
  | .lex (.sym .eq) => some .eq
  | .lex (.sym .ne) => some .ne
  | .lex (.sym .lt) => some .lt
  | .lex (.sym .le) => some .le
  | .lex (.sym .gt) => some .gt
  | .lex (.sym .ge) => some .ge
  | .lex (.kw .and) => some .and
  | .lex (.kw .or) => some .or
  | .lex (.sym .plus) => some .add
  | .lex (.sym .minus) => some .sub
  | .lex (.sym .star) => some .mul
  | .lex (.kw .like) => some .like
  | _ => none

def parseParamListAux : Nat → List SqlToken → Option (TypedParam × List TypedParam × List SqlToken)
  | 0, _ => none
  | fuel + 1, .param hd :: rest =>
    match rest with
    | tok :: rest' =>
      if tok == .lex (.sym .comma) then
        match parseParamListAux fuel rest' with
        | some (p2, ps, rem) => some (hd, p2 :: ps, rem)
        | none => none
      else
        some (hd, [], tok :: rest')
    | [] => some (hd, [], [])
  | _ + 1, _ => none

/-- Finish an aggregate call after its argument by consuming the closing parenthesis. -/
def closeAgg (op : AggOp) : Option (RawExpr × List SqlToken) → Option (RawExpr × List SqlToken)
  | some (e, .lex (.sym .rparen) :: rem) => some (.agg op e, rem)
  | _ => none

def parseExprAux : Nat → List SqlToken → Option (RawExpr × List SqlToken)
  | 0, _ => none
  | _ + 1, .lex (.qcol a n) :: rest =>
    if validIdent a && validIdent n then some (.col a n, rest) else none
  | _ + 1, .param p :: rest => some (.param p, rest)
  | _ + 1, .lex (.kw .true) :: rest => some (.boolLit true, rest)
  | _ + 1, .lex (.kw .false) :: rest => some (.boolLit false, rest)
  | fuel + 1, .lex (.kw .coalesce) :: .lex (.sym .lparen) :: rest =>
    match parseExprAux fuel rest with
    | some (l, .lex (.sym .comma) :: rest2) =>
      match parseExprAux fuel rest2 with
      | some (r, .lex (.sym .rparen) :: rem) => some (.coalesce l r, rem)
      | _ => none
    | _ => none
  | fuel + 1, .lex (.kw .count) :: .lex (.sym .lparen) :: tok :: rest =>
    if tok == .lex (.sym .star) then
      match rest with
      | .lex (.sym .rparen) :: rem => some (.countAll, rem)
      | _ => none
    else
      closeAgg .count (parseExprAux fuel (tok :: rest))
  | fuel + 1, .lex (.kw .sum) :: .lex (.sym .lparen) :: rest =>
    closeAgg .sum (parseExprAux fuel rest)
  | fuel + 1, .lex (.kw .min) :: .lex (.sym .lparen) :: rest =>
    closeAgg .min (parseExprAux fuel rest)
  | fuel + 1, .lex (.kw .max) :: .lex (.sym .lparen) :: rest =>
    closeAgg .max (parseExprAux fuel rest)
  | fuel + 1, .lex (.sym .lparen) :: tok :: rest =>
    if tok == .lex (.kw .not) then
      match parseExprAux fuel rest with
      | some (e, .lex (.sym .rparen) :: rem) => some (.not e, rem)
      | _ => none
    else
      match parseExprAux fuel (tok :: rest) with
      | none => none
      | some (lhs, afterLhs) =>
        match afterLhs with
        | .lex (.kw .is) :: .lex (.kw .null) :: .lex (.sym .rparen) :: rem =>
          some (.isNull lhs, rem)
        | .lex (.kw .is) :: .lex (.kw .not) :: .lex (.kw .null) :: .lex (.sym .rparen) :: rem =>
          some (.isNotNull lhs, rem)
        | .lex (.kw .in) :: .lex (.sym .lparen) :: rest2 =>
          match parseParamListAux fuel rest2 with
          | some (hd, tl, .lex (.sym .rparen) :: .lex (.sym .rparen) :: rem) =>
            some (.inList lhs hd tl, rem)
          | _ => none
        | opTok :: rest2 =>
          match parseBinOp opTok with
          | none => none
          | some op =>
            match parseExprAux fuel rest2 with
            | some (rhs, .lex (.sym .rparen) :: rem) => some (.bin op lhs rhs, rem)
            | _ => none
        | [] => none
  | _ + 1, _ => none

def parseProjAux (fuel : Nat) (toks : List SqlToken) : Option (RawProj × List SqlToken) :=
  match parseExprAux fuel toks with
  | some (e, .lex (.kw .as) :: .lex (.ident a) :: rem) =>
    if validIdent a then some (⟨e, a⟩, rem) else none
  | _ => none

def parseProjListAux : Nat → List SqlToken → Option (List RawProj × List SqlToken)
  | 0, _ => none
  | fuel + 1, toks =>
    match parseProjAux fuel toks with
    | none => none
    | some (p, rest) =>
      match rest with
      | tok :: rest' =>
        if tok == .lex (.sym .comma) then
          match parseProjListAux fuel rest' with
          | some (ps, rem) => some (p :: ps, rem)
          | none => none
        else
          some ([p], tok :: rest')
      | [] => some ([p], [])

def parseJoinsAux : Nat → List SqlToken → Option (List RawJoin × List SqlToken)
  | 0, toks => some ([], toks)
  | fuel + 1, toks =>
    match toks with
    | tok :: rest0 =>
      if tok == .lex (.kw .inner) then
        match rest0 with
        | .lex (.kw .join) :: .lex (.ident t) :: .lex (.kw .as) ::
            .lex (.ident a) :: .lex (.kw .on) :: rest =>
          if validIdent t && validIdent a then
            match parseExprAux fuel rest with
            | some (cond, rest2) =>
              match parseJoinsAux fuel rest2 with
              | some (js, rem) => some (⟨.inner, t, a, cond⟩ :: js, rem)
              | none => none
            | none => none
          else none
        | _ => none
      else if tok == .lex (.kw .left) then
        match rest0 with
        | .lex (.kw .join) :: .lex (.ident t) :: .lex (.kw .as) ::
            .lex (.ident a) :: .lex (.kw .on) :: rest =>
          if validIdent t && validIdent a then
            match parseExprAux fuel rest with
            | some (cond, rest2) =>
              match parseJoinsAux fuel rest2 with
              | some (js, rem) => some (⟨.left, t, a, cond⟩ :: js, rem)
              | none => none
            | none => none
          else none
        | _ => none
      else
        some ([], tok :: rest0)
    | [] => some ([], [])

def parseOrderListAux : Nat → List SqlToken → Option (List RawOrder × List SqlToken)
  | 0, _ => none
  | fuel + 1, toks =>
    match parseExprAux fuel toks with
    | some (e, dirTok :: rest) =>
      let dir? := if dirTok == .lex (.kw .asc) then some SortDir.asc
        else if dirTok == .lex (.kw .desc) then some SortDir.desc
        else none
      match dir? with
      | none => none
      | some dir =>
        match rest with
        | tok :: rest' =>
          if tok == .lex (.sym .comma) then
            match parseOrderListAux fuel rest' with
            | some (os, rem) => some (⟨e, dir⟩ :: os, rem)
            | none => none
          else
            some ([⟨e, dir⟩], tok :: rest')
        | [] => some ([⟨e, dir⟩], [])
    | _ => none

def parseIdentListAux : Nat → List SqlToken → Option (List String × List SqlToken)
  | 0, _ => none
  | fuel + 1, .lex (.ident c) :: rest =>
    if !validIdent c then none
    else
      match rest with
      | tok :: rest' =>
        if tok == .lex (.sym .comma) then
          match parseIdentListAux fuel rest' with
          | some (cs, rem) => some (c :: cs, rem)
          | none => none
        else
          some ([c], tok :: rest')
      | [] => some ([c], [])
  | _ + 1, _ => none

def parseExprListAux : Nat → List SqlToken → Option (List RawExpr × List SqlToken)
  | 0, _ => none
  | fuel + 1, toks =>
    match parseExprAux fuel toks with
    | none => none
    | some (e, rest) =>
      match rest with
      | tok :: rest' =>
        if tok == .lex (.sym .comma) then
          match parseExprListAux fuel rest' with
          | some (es, rem) => some (e :: es, rem)
          | none => none
        else
          some ([e], tok :: rest')
      | [] => some ([e], [])

def parseAssignListAux : Nat → List SqlToken → Option (List RawAssign × List SqlToken)
  | 0, _ => none
  | fuel + 1, .lex (.ident c) :: .lex (.sym .eq) :: rest =>
    if !validIdent c then none
    else
      match parseExprAux fuel rest with
      | none => none
      | some (e, rest1) =>
        match rest1 with
        | tok :: rest' =>
          if tok == .lex (.sym .comma) then
            match parseAssignListAux fuel rest' with
            | some (as, rem) => some (⟨c, e⟩ :: as, rem)
            | none => none
          else
            some ([⟨c, e⟩], tok :: rest')
        | [] => some ([⟨c, e⟩], [])
  | _ + 1, _ => none

def parseWhereAux (fuel : Nat) : List SqlToken → Option (Option RawExpr × List SqlToken)
  | [] => some (none, [])
  | tok :: rest =>
    if tok == .lex (.kw .where) then
      match parseExprAux fuel rest with
      | some (w, rem) => some (some w, rem)
      | none => none
    else
      some (none, tok :: rest)

def parseGroupByAux (fuel : Nat) : List SqlToken → Option (List RawExpr × List SqlToken)
  | [] => some ([], [])
  | tok :: rest =>
    if tok == .lex (.kw .group) then
      match rest with
      | .lex (.kw .by) :: r => parseExprListAux fuel r
      | _ => none
    else
      some ([], tok :: rest)

def parseHavingAux (fuel : Nat) : List SqlToken → Option (Option RawExpr × List SqlToken)
  | [] => some (none, [])
  | tok :: rest =>
    if tok == .lex (.kw .having) then
      match parseExprAux fuel rest with
      | some (h, rem) => some (some h, rem)
      | none => none
    else
      some (none, tok :: rest)

def parseReturningAux (fuel : Nat) : List SqlToken → Option (List RawProj × List SqlToken)
  | [] => some ([], [])
  | tok :: rest =>
    if tok == .lex (.kw .returning) then
      parseProjListAux fuel rest
    else
      some ([], tok :: rest)

def parseConflictAux (fuel : Nat) : List SqlToken → Option (Option RawConflict × List SqlToken)
  | [] => some (none, [])
  | tok :: rest0 =>
    if tok == .lex (.kw .on) then
      match rest0 with
      | .lex (.kw .conflict) :: .lex (.kw .do) :: .lex (.kw .nothing) :: rem =>
        some (some (.doNothing []), rem)
      | .lex (.kw .conflict) :: .lex (.sym .lparen) :: rest =>
        match parseIdentListAux fuel rest with
        | some (cols, .lex (.sym .rparen) :: .lex (.kw .do) :: .lex (.kw .nothing) :: rem) =>
          some (some (.doNothing cols), rem)
        | some (cols, .lex (.sym .rparen) :: .lex (.kw .do) :: .lex (.kw .update) ::
            .lex (.kw .set) :: rest2) =>
          match parseAssignListAux fuel rest2 with
          | some (sets, rem) => some (some (.doUpdate cols sets), rem)
          | none => none
        | _ => none
      | _ => none
    else
      some (none, tok :: rest0)

/-- Column type denoted by a type keyword in dialect `d`. -/
def Dialect.parseTypeKw : Dialect → Kw → Option SqlPrim
  | .sqlite, .integer => some .int
  | .sqlite, .text => some .text
  | .postgres, .bigint => some .int
  | .postgres, .text => some .text
  | .postgres, .boolean => some .bool
  | _, _ => none

/-- Parse an optional `ON DELETE` action after a `REFERENCES` clause. -/
def parseOnDelete : List SqlToken → Option (Option FkAction × List SqlToken)
  | [] => some (none, [])
  | tok :: rest =>
    if tok == .lex (.kw .on) then
      match rest with
      | .lex (.kw .delete) :: .lex (.kw .cascade) :: rem => some (some .cascade, rem)
      | .lex (.kw .delete) :: .lex (.kw .set) :: .lex (.kw .null) :: rem => some (some .setNull, rem)
      | .lex (.kw .delete) :: .lex (.kw .restrict) :: rem => some (some .restrict, rem)
      | _ => none
    else
      some (none, tok :: rest)

/-- Parse an optional column-level `REFERENCES` clause. -/
def parseReferences : List SqlToken → Option (Option ForeignKey × List SqlToken)
  | [] => some (none, [])
  | tok :: rest =>
    if tok == .lex (.kw .references) then
      match rest with
      | .lex (.ident t) :: .lex (.sym .lparen) :: .lex (.ident c) :: .lex (.sym .rparen) :: rest1 =>
        if validIdent t && validIdent c then
          match parseOnDelete rest1 with
          | some (action, rem) => some (some ⟨t, c, action⟩, rem)
          | none => none
        else none
      | _ => none
    else
      some (none, tok :: rest)

def parseColumnDefFor (d : Dialect) : List SqlToken → Option (ColumnDef × List SqlToken)
  | .lex (.ident name) :: .lex (.kw tyKw) :: rest =>
    if !validIdent name then none
    else
      match d.parseTypeKw tyKw with
      | none => none
      | some prim =>
        let (constr, rest1) :=
          match rest with
          | t1 :: r1 =>
            if t1 == SqlToken.lex (.kw .primary) then
              match r1 with
              | t2 :: r2 =>
                if t2 == SqlToken.lex (.kw .key) then (ColumnConstraint.primaryKey, r2)
                else (ColumnConstraint.none, t1 :: t2 :: r2)
              | [] => (ColumnConstraint.none, [t1])
            else if t1 == SqlToken.lex (.kw .unique) then (ColumnConstraint.unique, r1)
            else (ColumnConstraint.none, t1 :: r1)
          | [] => (ColumnConstraint.none, [])
        let (nullable, rest2) :=
          match rest1 with
          | t1 :: r1 =>
            if t1 == SqlToken.lex (.kw .not) then
              match r1 with
              | t2 :: r2 =>
                if t2 == SqlToken.lex (.kw .null) then (false, r2)
                else (true, t1 :: t2 :: r2)
              | [] => (true, [t1])
            else (true, t1 :: r1)
          | [] => (true, [])
        match parseReferences rest2 with
        | some (fk, rest3) => some (⟨name, ⟨prim, nullable⟩, constr, fk⟩, rest3)
        | none => none
  | _ => none

/-- SQLite specialization of `parseColumnDefFor`. -/
def parseColumnDef : List SqlToken → Option (ColumnDef × List SqlToken) :=
  parseColumnDefFor .sqlite

def parseColumnDefListAux (d : Dialect) : Nat → List SqlToken → Option (List ColumnDef × List SqlToken)
  | 0, _ => none
  | fuel + 1, toks =>
    match parseColumnDefFor d toks with
    | none => none
    | some (c, rest) =>
      match rest with
      | tok :: rest' =>
        if tok == .lex (.sym .comma) then
          match parseColumnDefListAux d fuel rest' with
          | some (cs, rem) => some (c :: cs, rem)
          | none => none
        else
          some ([c], tok :: rest')
      | [] => some ([c], [])

def parseOrderClauseAux (fuel : Nat) : List SqlToken → Option (List RawOrder × List SqlToken)
  | [] => some ([], [])
  | tok :: rest =>
    if tok == .lex (.kw .order) then
      match rest with
      | .lex (.kw .by) :: r => parseOrderListAux fuel r
      | _ => none
    else
      some ([], tok :: rest)

def parseLimitClauseAux : List SqlToken → Option LimitOffset × List SqlToken
  | .lex (.kw .limit) :: .lex (.nat lim) :: .lex (.kw .offset) :: .lex (.nat off) :: r =>
    (some (LimitOffset.mk lim (some off)), r)
  | .lex (.kw .limit) :: .lex (.nat lim) :: r =>
    (some (LimitOffset.mk lim none), r)
  | r => (none, r)

def parseQcolListAux : Nat → List SqlToken → Option (List (String × String) × List SqlToken)
  | 0, _ => none
  | fuel + 1, .lex (.qcol a c) :: rest =>
    if !(validIdent a && validIdent c) then none
    else
      match rest with
      | tok :: rest' =>
        if tok == .lex (.sym .comma) then
          match parseQcolListAux fuel rest' with
          | some (cs, rem) => some ((a, c) :: cs, rem)
          | none => none
        else
          some ([(a, c)], tok :: rest')
      | [] => some ([(a, c)], [])
  | _ + 1, _ => none

/-- Independent parser for `INSERT INTO target (cols) SELECT source.cols FROM source`, returning
`(source, target, cols)`. The selected columns must equal the inserted columns in order. -/
def parseCopyRows (toks : List SqlToken) : Option (String × String × List String) :=
  let fuel := toks.length + 1
  match toks with
  | .lex (.kw .insert) :: .lex (.kw .into) :: .lex (.ident target) :: .lex (.sym .lparen) :: rest =>
    match parseIdentListAux fuel rest with
    | some (cols, .lex (.sym .rparen) :: .lex (.kw .select) :: rest1) =>
      match parseQcolListAux fuel rest1 with
      | some (sel, [.lex (.kw .from), .lex (.ident source)]) =>
        if validIdent target && validIdent source && sel == cols.map (fun c => (source, c)) then
          some (source, target, cols)
        else none
      | _ => none
    | _ => none
  | _ => none

/-- Parse `CREATE [UNIQUE] INDEX` after the `INDEX` keyword. -/
def parseCreateIndexAux (fuel : Nat) (unique : Bool) (toks : List SqlToken) : Option RawStmt :=
  let (ine, rest) := match toks with
    | .lex (.kw .if) :: .lex (.kw .not) :: .lex (.kw .exists) :: r => (true, r)
    | r => (false, r)
  match rest with
  | .lex (.ident i) :: .lex (.kw .on) :: .lex (.ident t) :: .lex (.sym .lparen) :: rest1 =>
    if !(validIdent i && validIdent t) then none
    else
      match parseIdentListAux fuel rest1 with
      | some (cols, [.lex (.sym .rparen)]) => some (.createIndex ⟨i, t, cols, unique, ine⟩)
      | _ => none
  | _ => none

/-- Independent SQL token-stream parser recovering `RawStmt` from tokens emitted for dialect `d`. -/
def parseStmtFor (d : Dialect) (toks : List SqlToken) : Option RawStmt :=
  let fuel := toks.length + 1
  match toks with
  | .lex (.kw .select) :: rest =>
    match parseProjListAux fuel rest with
    | some (projs, .lex (.kw .from) :: .lex (.ident ft) :: .lex (.kw .as) :: .lex (.ident fa) :: rest1) =>
      if !(validIdent ft && validIdent fa) then none
      else
        match parseJoinsAux fuel rest1 with
        | none => none
        | some (joins, rest2) =>
          match parseWhereAux fuel rest2 with
          | none => none
          | some (whereCond, rest3) =>
            match parseGroupByAux fuel rest3 with
            | none => none
            | some (groups, rest4) =>
              match parseHavingAux fuel rest4 with
              | none => none
              | some (having, rest5) =>
                match parseOrderClauseAux fuel rest5 with
                | none => none
                | some (orders, rest6) =>
                  let (limOff, rest7) := parseLimitClauseAux rest6
                  match rest7 with
                  | [] => some (.select ⟨ft, fa, joins, whereCond, groups, having, projs, orders, limOff⟩)
                  | _ => none
    | _ => none
  | .lex (.kw .insert) :: .lex (.kw .into) :: .lex (.ident t) :: .lex (.sym .lparen) :: rest =>
    if !validIdent t then none
    else
      match parseIdentListAux fuel rest with
      | some (cols, .lex (.sym .rparen) :: .lex (.kw .values) :: .lex (.sym .lparen) :: rest1) =>
        match parseExprListAux fuel rest1 with
        | some (vals, .lex (.sym .rparen) :: rest2) =>
          match parseConflictAux fuel rest2 with
          | none => none
          | some (conf, rest3) =>
            match parseReturningAux fuel rest3 with
            | some (ret, []) => some (.insert ⟨t, cols, vals, conf, ret⟩)
            | _ => none
        | _ => none
      | _ => none
  | .lex (.kw .update) :: .lex (.ident t) :: .lex (.kw .set) :: rest =>
    if !validIdent t then none
    else
      match parseAssignListAux fuel rest with
      | some (sets, rest1) =>
        match parseWhereAux fuel rest1 with
        | some (whereCond, rest2) =>
          match parseReturningAux fuel rest2 with
          | some (ret, []) => some (.update ⟨t, sets, whereCond, ret⟩)
          | _ => none
        | none => none
      | none => none
  | .lex (.kw .delete) :: .lex (.kw .from) :: .lex (.ident t) :: rest =>
    if !validIdent t then none
    else
      match parseWhereAux fuel rest with
      | some (whereCond, rest1) =>
        match parseReturningAux fuel rest1 with
        | some (ret, []) => some (.delete ⟨t, whereCond, ret⟩)
        | _ => none
      | none => none
  | .lex (.kw .create) :: .lex (.kw .table) :: rest =>
    let (ine, rest1) := match rest with
      | .lex (.kw .if) :: .lex (.kw .not) :: .lex (.kw .exists) :: r => (true, r)
      | r => (false, r)
    match rest1 with
    | .lex (.ident t) :: .lex (.sym .lparen) :: rest2 =>
      if !validIdent t then none
      else
        match parseColumnDefListAux d fuel rest2 with
        | some (cols, .lex (.sym .rparen) :: suffix) =>
          if suffix = d.tableSuffix then some (.createTable ⟨t, ine, cols⟩) else none
        | _ => none
    | _ => none
  | .lex (.kw .create) :: .lex (.kw .unique) :: .lex (.kw .index) :: rest =>
    parseCreateIndexAux fuel true rest
  | .lex (.kw .create) :: .lex (.kw .index) :: rest => parseCreateIndexAux fuel false rest
  | [.lex (.kw .drop), .lex (.kw .index), .lex (.ident i)] =>
    if validIdent i then some (.dropIndex ⟨i, false⟩) else none
  | [.lex (.kw .drop), .lex (.kw .index), .lex (.kw .if), .lex (.kw .exists), .lex (.ident i)] =>
    if validIdent i then some (.dropIndex ⟨i, true⟩) else none
  | _ => none

/-- Independent parser for SQLite token streams. -/
def parseStmt : List SqlToken → Option RawStmt :=
  parseStmtFor .sqlite

/-- Normalize `CREATE TABLE` `Bool` column types to their SQLite STRICT storage class (`INTEGER`). -/
def ColumnDef.sqliteDdlNorm (c : ColumnDef) : ColumnDef :=
  match c.sqlType.prim with
  | .bool => { c with sqlType := ⟨.int, c.sqlType.nullable⟩ }
  | _ => c

/-- The column definition denoted by the DDL emitted for `c` in dialect `d`.
Identity for PostgreSQL. -/
def ColumnDef.ddlNormFor : Dialect → ColumnDef → ColumnDef
  | .sqlite, c => c.sqliteDdlNorm
  | .postgres, c => c

/-- Normalize `CREATE TABLE` column types to the types denoted by the emitted DDL.
Identity on all other statements. -/
def RawStmt.ddlNormFor (d : Dialect) : RawStmt → RawStmt
  | .createTable q => .createTable { q with columns := q.columns.map (ColumnDef.ddlNormFor d) }
  | stmt => stmt

/-- SQLite specialization of `RawStmt.ddlNormFor`. -/
def RawStmt.sqliteDdlNorm : RawStmt → RawStmt :=
  RawStmt.ddlNormFor .sqlite

/-- PostgreSQL DDL distinguishes every column type, so normalization is the identity. -/
theorem RawStmt.ddlNormFor_postgres (stmt : RawStmt) : stmt.ddlNormFor .postgres = stmt := by
  cases stmt with
  | createTable q =>
    have h : ColumnDef.ddlNormFor .postgres = id := rfl
    simp [RawStmt.ddlNormFor, h]
  | _ => rfl

/-! ## Parse-back round-trip proofs -/

private theorem parseParamListAux_emit (hd : TypedParam) (tl : List TypedParam)
    (rest : List SqlToken) (fuel : Nat)
    (hnext : rest.head? ≠ some (.lex (.sym .comma)))
    (hfuel : (emitParamList (hd :: tl)).length ≤ fuel) :
    parseParamListAux fuel (emitParamList (hd :: tl) ++ rest) = some (hd, tl, rest) := by
  induction tl generalizing hd fuel with
  | nil =>
    cases fuel with
    | zero => simp [emitParamList] at hfuel
    | succ f =>
      cases rest with
      | nil => rfl
      | cons r rs =>
        have hnc : (r == .lex (.sym .comma)) = false := beq_false_of_ne (fun h => hnext (by simp [h]))
        simp [emitParamList, parseParamListAux, hnc]
  | cons p ps ih =>
    cases fuel with
    | zero => simp [emitParamList] at hfuel
    | succ f =>
      simp only [emitParamList, List.cons_append, parseParamListAux, beq_self_eq_true, ↓reduceIte]
      have hlen : (emitParamList (p :: ps)).length ≤ f := by
        simp only [emitParamList, List.length_cons] at hfuel
        omega
      rw [ih p f hlen]

theorem emitExpr_length_pos (e : RawExpr) : 1 ≤ (emitExpr e).length := by
  cases e with
  | col _ _ => simp [emitExpr]
  | param _ => simp [emitExpr]
  | bin op _ _ => cases op <;> simp [emitExpr, BinOp.toTokens]
  | not _ => simp [emitExpr]
  | isNull _ => simp [emitExpr]
  | isNotNull _ => simp [emitExpr]
  | coalesce _ _ => simp [emitExpr]
  | inList _ _ _ => simp [emitExpr]
  | boolLit b => cases b <;> simp [emitExpr]
  | countAll => simp [emitExpr]
  | agg _ _ => simp [emitExpr]

/-- No emitted expression starts with `*` or `NOT`, so `COUNT(*)` and `COUNT(e)` are distinguishable,
and so are `(NOT e)` and the other parenthesized forms. -/
private theorem emitExpr_head (e : RawExpr) (rest : List SqlToken) :
    ∃ tok toks, emitExpr e ++ rest = tok :: toks ∧ (tok == .lex (.sym .star)) = false ∧
      (tok == .lex (.kw .not)) = false := by
  cases e with
  | boolLit b => cases b <;> exact ⟨_, _, rfl, rfl, rfl⟩
  | agg op _ => cases op <;> exact ⟨_, _, rfl, rfl, rfl⟩
  | _ => exact ⟨_, _, rfl, rfl, rfl⟩

/-- An opening parenthesis before an emitted expression starts a postfix or binary form. -/
private theorem parseExprAux_lparen (e : RawExpr) (rest : List SqlToken) (fuel : Nat) :
    parseExprAux (fuel + 1) (.lex (.sym .lparen) :: (emitExpr e ++ rest)) =
    match parseExprAux fuel (emitExpr e ++ rest) with
    | none => none
    | some (lhs, afterLhs) =>
      match afterLhs with
      | .lex (.kw .is) :: .lex (.kw .null) :: .lex (.sym .rparen) :: rem =>
        some (.isNull lhs, rem)
      | .lex (.kw .is) :: .lex (.kw .not) :: .lex (.kw .null) :: .lex (.sym .rparen) :: rem =>
        some (.isNotNull lhs, rem)
      | .lex (.kw .in) :: .lex (.sym .lparen) :: rest2 =>
        match parseParamListAux fuel rest2 with
        | some (hd, tl, .lex (.sym .rparen) :: .lex (.sym .rparen) :: rem) =>
          some (.inList lhs hd tl, rem)
        | _ => none
      | opTok :: rest2 =>
        match parseBinOp opTok with
        | none => none
        | some op =>
          match parseExprAux fuel rest2 with
          | some (rhs, .lex (.sym .rparen) :: rem) => some (.bin op lhs rhs, rem)
          | _ => none
      | [] => none := by
  rcases emitExpr_head e rest with ⟨tok, toks, heq, _, hne⟩
  rw [heq]
  simp only [parseExprAux, hne, Bool.false_eq_true, ↓reduceIte]

theorem parseExprAux_emit (e : RawExpr) (rest : List SqlToken) (fuel : Nat)
    (hv : validRawExpr e = true)
    (hfuel : (emitExpr e).length ≤ fuel) :
    parseExprAux fuel (emitExpr e ++ rest) = some (e, rest) := by
  induction e generalizing rest fuel with
  | col a n =>
    cases fuel with
    | zero => simp [emitExpr] at hfuel
    | succ f =>
      simp only [validRawExpr, Bool.and_eq_true] at hv
      simp [emitExpr, parseExprAux, hv.1, hv.2]
  | param p =>
    cases fuel with
    | zero => simp [emitExpr] at hfuel
    | succ f => rfl
  | boolLit b =>
    cases fuel with
    | zero => cases b <;> simp [emitExpr] at hfuel
    | succ f => cases b <;> rfl
  | not e ih =>
    cases fuel with
    | zero => simp [emitExpr] at hfuel
    | succ f =>
      have hle : (emitExpr e).length ≤ f := by
        simp only [emitExpr, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprAux,
        beq_self_eq_true, ↓reduceIte]
      rw [ih (.lex (.sym .rparen) :: rest) f hv hle]
  | coalesce l r ihl ihr =>
    cases fuel with
    | zero => simp [emitExpr] at hfuel
    | succ f =>
      simp only [validRawExpr, Bool.and_eq_true] at hv
      have hll : (emitExpr l).length ≤ f := by
        simp only [emitExpr, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      have hlr : (emitExpr r).length ≤ f := by
        simp only [emitExpr, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprAux]
      rw [ihl (.lex (.sym .comma) :: (emitExpr r ++ .lex (.sym .rparen) :: rest)) f hv.1 hll]
      simp only [ihr (.lex (.sym .rparen) :: rest) f hv.2 hlr]
  | isNull e ih =>
    cases fuel with
    | zero => simp [emitExpr] at hfuel
    | succ f =>
      have hle : (emitExpr e).length ≤ f := by
        simp only [emitExpr, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append]
      rw [parseExprAux_lparen]
      rw [ih (.lex (.kw .is) :: .lex (.kw .null) :: .lex (.sym .rparen) :: rest) f hv hle]
  | isNotNull e ih =>
    cases fuel with
    | zero => simp [emitExpr] at hfuel
    | succ f =>
      have hle : (emitExpr e).length ≤ f := by
        simp only [emitExpr, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append]
      rw [parseExprAux_lparen]
      rw [ih (.lex (.kw .is) :: .lex (.kw .not) :: .lex (.kw .null) :: .lex (.sym .rparen) :: rest) f hv hle]
  | inList e hd tl ih =>
    cases fuel with
    | zero => simp [emitExpr] at hfuel
    | succ f =>
      have hle : (emitExpr e).length ≤ f := by
        simp only [emitExpr, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      have hlp : (emitParamList (hd :: tl)).length ≤ f := by
        simp only [emitExpr, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append]
      rw [parseExprAux_lparen]
      rw [ih (.lex (.kw .in) :: .lex (.sym .lparen) :: (emitParamList (hd :: tl) ++ .lex (.sym .rparen) :: .lex (.sym .rparen) :: rest)) f hv hle]
      simp only [parseParamListAux_emit hd tl (.lex (.sym .rparen) :: .lex (.sym .rparen) :: rest) f (by simp) hlp]
  | bin op l r ihl ihr =>
    cases fuel with
    | zero => cases op <;> simp [emitExpr, BinOp.toTokens] at hfuel
    | succ f =>
      simp only [validRawExpr, Bool.and_eq_true] at hv
      have hll : (emitExpr l).length ≤ f := by
        cases op <;> simp only [emitExpr, BinOp.toTokens, List.length_append, List.length_cons, List.length_nil] at hfuel <;> omega
      have hlr : (emitExpr r).length ≤ f := by
        cases op <;> simp only [emitExpr, BinOp.toTokens, List.length_append, List.length_cons, List.length_nil] at hfuel <;> omega
      cases op <;>
        (simp only [emitExpr, BinOp.toTokens, List.append_assoc, List.cons_append, List.nil_append];
         rw [parseExprAux_lparen];
         rw [ihl _ f hv.1 hll];
         simp only [parseBinOp, ihr _ f hv.2 hlr])

  | countAll =>
    cases fuel with
    | zero => simp [emitExpr] at hfuel
    | succ f => rfl
  | agg op e ih =>
    cases fuel with
    | zero => simp [emitExpr] at hfuel
    | succ f =>
      simp only [validRawExpr, Bool.and_eq_true] at hv
      have hle : (emitExpr e).length ≤ f := by
        simp only [emitExpr, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      have hih := ih (.lex (.sym .rparen) :: rest) f hv.1 hle
      cases op with
      | count =>
        rcases emitExpr_head e (.lex (.sym .rparen) :: rest) with ⟨tok, toks, heq, hne, _⟩
        simp only [emitExpr, AggOp.toKw, List.append_assoc, List.cons_append, List.nil_append]
        rw [heq] at hih ⊢
        simp only [parseExprAux, hne, Bool.false_eq_true, ↓reduceIte, hih, closeAgg]
      | _ =>
        simp only [emitExpr, AggOp.toKw, List.append_assoc, List.cons_append, List.nil_append,
          parseExprAux, hih, closeAgg]

private theorem all_validRawExpr_of_scalar {es : List RawExpr}
    (h : es.all validScalarExpr = true) : es.all validRawExpr = true :=
  List.all_eq_true.mpr fun e hm => validRawExpr_of_scalar (List.all_eq_true.mp h e hm)

private theorem opt_validRawExpr_of_scalar {w : Option RawExpr}
    (h : w.all validScalarExpr = true) : w.all validRawExpr = true := by
  cases w with
  | none => rfl
  | some e => exact validRawExpr_of_scalar (by simpa using h)

private theorem all_validRawProj_of_returning {ps : List RawProj}
    (h : ps.all validRawReturning = true) : ps.all validRawProj = true :=
  List.all_eq_true.mpr fun p hm => validRawProj_of_returning (List.all_eq_true.mp h p hm)

private theorem parseProjListAux_emit (ps : List RawProj) (rest : List SqlToken) (fuel : Nat)
    (hne : ps ≠ [])
    (hv : ps.all validRawProj = true)
    (hnext : rest.head? ≠ some (.lex (.sym .comma)))
    (hfuel : (emitProjList ps).length + 1 ≤ fuel) :
    parseProjListAux fuel (emitProjList ps ++ rest) = some (ps, rest) := by
  induction ps generalizing fuel with
  | nil => exact absurd rfl hne
  | cons p tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      rcases hv with ⟨hvp, hvtail⟩
      simp only [validRawProj, Bool.and_eq_true] at hvp
      cases tail with
      | nil =>
        have hle : (emitExpr p.expr).length ≤ f := by
          simp only [emitProjList, emitProj, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        simp only [emitProjList, emitProj, List.append_assoc, List.cons_append, List.nil_append,
          parseProjListAux, parseProjAux]
        rw [parseExprAux_emit p.expr (.lex (.kw .as) :: .lex (.ident p.alias) :: rest) f hvp.2 hle]
        simp only [hvp.1, ↓reduceIte]
        cases rest with
        | nil => rfl
        | cons r rs =>
          have hnc : (r == .lex (.sym .comma)) = false := beq_false_of_ne (fun h => hnext (by simp [h]))
          simp [hnc]
      | cons p2 ps2 =>
        have hle : (emitExpr p.expr).length ≤ f := by
          simp only [emitProjList, emitProj, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        have hlt : (emitProjList (p2 :: ps2)).length + 1 ≤ f := by
          have hpos := emitExpr_length_pos p.expr
          simp only [emitProjList, emitProj, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        simp only [emitProjList, emitProj, List.append_assoc, List.cons_append, List.nil_append,
          parseProjListAux, parseProjAux]
        rw [parseExprAux_emit p.expr (.lex (.kw .as) :: .lex (.ident p.alias) :: .lex (.sym .comma) :: (emitProjList (p2 :: ps2) ++ rest)) f hvp.2 hle]
        simp only [hvp.1, ↓reduceIte, beq_self_eq_true, ih f (by simp) hvtail hlt]

private theorem parseJoinsAux_emit (js : List RawJoin) (rest : List SqlToken) (fuel : Nat)
    (hv : js.all validRawJoin = true)
    (hnext : rest.head? ≠ some (.lex (.kw .inner)) ∧ rest.head? ≠ some (.lex (.kw .left)))
    (hfuel : (emitJoins js).length + 1 ≤ fuel) :
    parseJoinsAux fuel (emitJoins js ++ rest) = some (js, rest) := by
  induction js generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      cases rest with
      | nil => rfl
      | cons r rs =>
        have h1 : (r == .lex (.kw .inner)) = false := beq_false_of_ne (fun h => hnext.1 (by simp [h]))
        have h2 : (r == .lex (.kw .left)) = false := beq_false_of_ne (fun h => hnext.2 (by simp [h]))
        simp [emitJoins, parseJoinsAux, h1, h2]
  | cons j tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      rcases hv with ⟨hvj, hvtail⟩
      simp only [validRawJoin, Bool.and_eq_true] at hvj
      have hle : (emitExpr j.onCond).length ≤ f := by
        cases j.kind <;>
          (simp only [emitJoins, emitJoin, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)
      have hlt : (emitJoins tail).length + 1 ≤ f := by
        cases j.kind <;>
          (simp only [emitJoins, emitJoin, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)
      cases hk : j.kind with
      | inner =>
        simp only [emitJoins, emitJoin, hk, List.append_assoc, List.cons_append, List.nil_append,
          parseJoinsAux, beq_self_eq_true, ↓reduceIte, hvj.1.1, hvj.1.2, Bool.and_self]
        rw [parseExprAux_emit j.onCond (emitJoins tail ++ rest) f (validRawExpr_of_scalar hvj.2) hle]
        simp only [ih f hvtail hlt]
        cases j; cases hk; rfl
      | left =>
        have hneIL : (SqlToken.lex (.kw .left) == .lex (.kw .inner)) = false := rfl
        simp only [emitJoins, emitJoin, hk, List.append_assoc, List.cons_append, List.nil_append,
          parseJoinsAux, hneIL, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hvj.1.1, hvj.1.2,
          Bool.and_self]
        rw [parseExprAux_emit j.onCond (emitJoins tail ++ rest) f (validRawExpr_of_scalar hvj.2) hle]
        simp only [ih f hvtail hlt]
        cases j; cases hk; rfl

private theorem parseWhereAux_emit (w : Option RawExpr) (rest : List SqlToken) (fuel : Nat)
    (hv : w.all validRawExpr = true)
    (hnext : rest.head? ≠ some (.lex (.kw .where)))
    (hfuel : (emitWhere w).length ≤ fuel) :
    parseWhereAux fuel (emitWhere w ++ rest) = some (w, rest) := by
  cases w with
  | none =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      have hnw : (r == .lex (.kw .where)) = false := beq_false_of_ne (fun h => hnext (by simp [h]))
      simp [emitWhere, parseWhereAux, hnw]
  | some e =>
    have hve : validRawExpr e = true := by simpa using hv
    have hle : (emitExpr e).length ≤ fuel := by
      simp only [emitWhere, List.length_append, List.length_cons, List.length_nil] at hfuel
      omega
    simp only [emitWhere, List.cons_append, List.nil_append, parseWhereAux, beq_self_eq_true, ↓reduceIte]
    rw [parseExprAux_emit e rest fuel hve hle]

private theorem parseOrderListAux_emit (os : List RawOrder) (rest : List SqlToken) (fuel : Nat)
    (hne : os ≠ [])
    (hv : os.all validRawOrder = true)
    (hnext : rest.head? ≠ some (.lex (.sym .comma)))
    (hfuel : (emitOrderList os).length + 1 ≤ fuel) :
    parseOrderListAux fuel (emitOrderList os ++ rest) = some (os, rest) := by
  induction os generalizing fuel with
  | nil => exact absurd rfl hne
  | cons o tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      rcases hv with ⟨hvo, hvtail⟩
      cases tail with
      | nil =>
        have hle : (emitExpr o.expr).length ≤ f := by
          cases o.dir <;>
            (simp only [emitOrderList, emitOrder, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)
        cases hd : o.dir with
        | asc =>
          simp only [emitOrderList, emitOrder, hd, List.append_assoc, List.cons_append, List.nil_append,
            parseOrderListAux]
          rw [parseExprAux_emit o.expr (.lex (.kw .asc) :: rest) f hvo hle]
          simp only [beq_self_eq_true, ↓reduceIte]
          cases rest with
          | nil => cases o; cases hd; rfl
          | cons r rs =>
            have hnc : (r == .lex (.sym .comma)) = false := beq_false_of_ne (fun h => hnext (by simp [h]))
            cases o; cases hd; simp [hnc]
        | desc =>
          have hneDA : (SqlToken.lex (.kw .desc) == .lex (.kw .asc)) = false := rfl
          simp only [emitOrderList, emitOrder, hd, List.append_assoc, List.cons_append, List.nil_append,
            parseOrderListAux]
          rw [parseExprAux_emit o.expr (.lex (.kw .desc) :: rest) f hvo hle]
          simp only [hneDA, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
          cases rest with
          | nil => cases o; cases hd; rfl
          | cons r rs =>
            have hnc : (r == .lex (.sym .comma)) = false := beq_false_of_ne (fun h => hnext (by simp [h]))
            cases o; cases hd; simp [hnc]
      | cons o2 os2 =>
        have hle : (emitExpr o.expr).length ≤ f := by
          cases o.dir <;>
            (simp only [emitOrderList, emitOrder, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)
        have hlt : (emitOrderList (o2 :: os2)).length + 1 ≤ f := by
          have hpos := emitExpr_length_pos o.expr
          cases o.dir <;>
            (simp only [emitOrderList, emitOrder, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)
        cases hd : o.dir with
        | asc =>
          simp only [emitOrderList, emitOrder, hd, List.append_assoc, List.cons_append, List.nil_append,
            parseOrderListAux]
          rw [parseExprAux_emit o.expr (.lex (.kw .asc) :: .lex (.sym .comma) :: (emitOrderList (o2 :: os2) ++ rest)) f hvo hle]
          simp only [beq_self_eq_true, ↓reduceIte, ih f (by simp) hvtail hlt]
          cases o; cases hd; rfl
        | desc =>
          have hneDA : (SqlToken.lex (.kw .desc) == .lex (.kw .asc)) = false := rfl
          simp only [emitOrderList, emitOrder, hd, List.append_assoc, List.cons_append, List.nil_append,
            parseOrderListAux]
          rw [parseExprAux_emit o.expr (.lex (.kw .desc) :: .lex (.sym .comma) :: (emitOrderList (o2 :: os2) ++ rest)) f hvo hle]
          simp only [hneDA, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, ih f (by simp) hvtail hlt]
          cases o; cases hd; rfl

private theorem parseOrderClauseAux_emit (os : List RawOrder) (rest : List SqlToken) (fuel : Nat)
    (hv : os.all validRawOrder = true)
    (hnextOrd : rest.head? ≠ some (.lex (.kw .order)))
    (hnextComma : rest.head? ≠ some (.lex (.sym .comma)))
    (hfuel : (emitOrderClause os).length + 1 ≤ fuel) :
    parseOrderClauseAux fuel (emitOrderClause os ++ rest) = some (os, rest) := by
  cases os with
  | nil =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      have hno : (r == .lex (.kw .order)) = false := beq_false_of_ne (fun h => hnextOrd (by simp [h]))
      simp [emitOrderClause, parseOrderClauseAux, hno]
  | cons o tail =>
    have hlt : (emitOrderList (o :: tail)).length + 1 ≤ fuel := by
      simp only [emitOrderClause, List.length_append, List.length_cons, List.length_nil] at hfuel
      omega
    simp only [emitOrderClause, List.cons_append, List.nil_append, parseOrderClauseAux,
      beq_self_eq_true, ↓reduceIte]
    exact parseOrderListAux_emit (o :: tail) rest fuel (by simp) hv hnextComma hlt

private theorem parseLimitClauseAux_emit (lo : Option LimitOffset) :
    parseLimitClauseAux (emitLimitClause lo) = (lo, []) := by
  cases lo with
  | none => rfl
  | some l =>
    cases h : l.offset with
    | none => cases l; cases h; rfl
    | some off => cases l; cases h; rfl

private theorem parseIdentListAux_emit (cs : List String) (rest : List SqlToken) (fuel : Nat)
    (hne : cs ≠ [])
    (hv : cs.all validIdent = true)
    (hnext : rest.head? ≠ some (.lex (.sym .comma)))
    (hfuel : (emitIdentList cs).length + 1 ≤ fuel) :
    parseIdentListAux fuel (emitIdentList cs ++ rest) = some (cs, rest) := by
  induction cs generalizing fuel with
  | nil => exact absurd rfl hne
  | cons c tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      cases tail with
      | nil =>
        cases rest with
        | nil => simp [emitIdentList, parseIdentListAux, hv.1]
        | cons r rs =>
          have hnc : (r == .lex (.sym .comma)) = false := beq_false_of_ne (fun h => hnext (by simp [h]))
          simp [emitIdentList, parseIdentListAux, hv.1, hnc]
      | cons c2 cs2 =>
        have hlt : (emitIdentList (c2 :: cs2)).length + 1 ≤ f := by
          simp only [emitIdentList, List.length_cons] at hfuel
          omega
        simp only [emitIdentList, List.cons_append, parseIdentListAux, hv.1, Bool.not_true,
          Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, ih f (by simp) hv.2 hlt]

private theorem parseQcolListAux_emit (a : String) (cs : List String) (rest : List SqlToken)
    (fuel : Nat) (hne : cs ≠ [])
    (ha : validIdent a = true) (hv : cs.all validIdent = true)
    (hnext : rest.head? ≠ some (.lex (.sym .comma)))
    (hfuel : (emitQcolList a cs).length + 1 ≤ fuel) :
    parseQcolListAux fuel (emitQcolList a cs ++ rest) = some (cs.map (fun c => (a, c)), rest) := by
  induction cs generalizing fuel with
  | nil => exact absurd rfl hne
  | cons c tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      cases tail with
      | nil =>
        cases rest with
        | nil => simp [emitQcolList, parseQcolListAux, ha, hv.1]
        | cons r rs =>
          have hnc : (r == .lex (.sym .comma)) = false := beq_false_of_ne (fun h => hnext (by simp [h]))
          simp [emitQcolList, parseQcolListAux, ha, hv.1, hnc]
      | cons c2 cs2 =>
        have hlt : (emitQcolList a (c2 :: cs2)).length + 1 ≤ f := by
          simp only [emitQcolList, List.length_cons] at hfuel
          omega
        simp only [emitQcolList, List.cons_append, parseQcolListAux, ha, hv.1, Bool.and_self,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, ih f (by simp) hv.2 hlt,
          List.map_cons]

/-- Parse-back round-trip for the row copy statement of a table rebuild. -/
theorem parseCopyRows_emitCopyRows (source target : String) (cols : List String)
    (hs : validIdent source = true) (ht : validIdent target = true)
    (hne : cols.isEmpty = false) (hv : cols.all validIdent = true) :
    parseCopyRows (emitCopyRows source target cols) = some (source, target, cols) := by
  have hne' : cols ≠ [] := by
    intro h
    simp [h] at hne
  simp only [emitCopyRows, List.append_assoc, List.cons_append, List.nil_append, parseCopyRows]
  rw [parseIdentListAux_emit cols _ _ hne' hv (by simp)
    (by simp only [List.length_append, List.length_cons]; omega)]
  dsimp only
  rw [parseQcolListAux_emit source cols _ _ hne' hs hv (by simp)
    (by simp only [List.length_append, List.length_cons]; omega)]
  simp only [hs, ht, beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem parseExprListAux_emit (es : List RawExpr) (rest : List SqlToken) (fuel : Nat)
    (hne : es ≠ [])
    (hv : es.all validRawExpr = true)
    (hnext : rest.head? ≠ some (.lex (.sym .comma)))
    (hfuel : (emitExprList es).length + 1 ≤ fuel) :
    parseExprListAux fuel (emitExprList es ++ rest) = some (es, rest) := by
  induction es generalizing fuel with
  | nil => exact absurd rfl hne
  | cons e tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      cases tail with
      | nil =>
        have hle : (emitExpr e).length ≤ f := by
          simp only [emitExprList] at hfuel
          omega
        simp only [emitExprList, parseExprListAux]
        rw [parseExprAux_emit e rest f hv.1 hle]
        cases rest with
        | nil => rfl
        | cons r rs =>
          have hnc : (r == .lex (.sym .comma)) = false := beq_false_of_ne (fun h => hnext (by simp [h]))
          simp [hnc]
      | cons e2 es2 =>
        have hle : (emitExpr e).length ≤ f := by
          simp only [emitExprList, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        have hlt : (emitExprList (e2 :: es2)).length + 1 ≤ f := by
          have hpos := emitExpr_length_pos e
          simp only [emitExprList, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        simp only [emitExprList, List.append_assoc, List.cons_append, List.nil_append, parseExprListAux]
        rw [parseExprAux_emit e (.lex (.sym .comma) :: (emitExprList (e2 :: es2) ++ rest)) f hv.1 hle]
        simp only [beq_self_eq_true, ↓reduceIte, ih f (by simp) hv.2 hlt]

private theorem parseGroupByAux_emit (es : List RawExpr) (rest : List SqlToken) (fuel : Nat)
    (hv : es.all validRawExpr = true)
    (hnextGroup : rest.head? ≠ some (.lex (.kw .group)))
    (hnextComma : rest.head? ≠ some (.lex (.sym .comma)))
    (hfuel : (emitGroupBy es).length + 1 ≤ fuel) :
    parseGroupByAux fuel (emitGroupBy es ++ rest) = some (es, rest) := by
  cases es with
  | nil =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      have hno : (r == .lex (.kw .group)) = false := beq_false_of_ne (fun h => hnextGroup (by simp [h]))
      simp [emitGroupBy, parseGroupByAux, hno]
  | cons e tail =>
    have hlt : (emitExprList (e :: tail)).length + 1 ≤ fuel := by
      simp only [emitGroupBy, List.length_append, List.length_cons, List.length_nil] at hfuel
      omega
    simp only [emitGroupBy, List.cons_append, List.nil_append, parseGroupByAux,
      beq_self_eq_true, ↓reduceIte]
    exact parseExprListAux_emit (e :: tail) rest fuel (by simp) hv hnextComma hlt

private theorem parseHavingAux_emit (h : Option RawExpr) (rest : List SqlToken) (fuel : Nat)
    (hv : h.all validRawExpr = true)
    (hnext : rest.head? ≠ some (.lex (.kw .having)))
    (hfuel : (emitHaving h).length ≤ fuel) :
    parseHavingAux fuel (emitHaving h ++ rest) = some (h, rest) := by
  cases h with
  | none =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      have hnw : (r == .lex (.kw .having)) = false := beq_false_of_ne (fun h => hnext (by simp [h]))
      simp [emitHaving, parseHavingAux, hnw]
  | some e =>
    have hve : validRawExpr e = true := by simpa using hv
    have hle : (emitExpr e).length ≤ fuel := by
      simp only [emitHaving, List.length_append, List.length_cons, List.length_nil] at hfuel
      omega
    simp only [emitHaving, List.cons_append, List.nil_append, parseHavingAux, beq_self_eq_true, ↓reduceIte]
    rw [parseExprAux_emit e rest fuel hve hle]

private theorem parseAssignListAux_emit (as : List RawAssign) (rest : List SqlToken) (fuel : Nat)
    (hne : as ≠ [])
    (hv : as.all validRawAssign = true)
    (hnext : rest.head? ≠ some (.lex (.sym .comma)))
    (hfuel : (emitAssignList as).length + 1 ≤ fuel) :
    parseAssignListAux fuel (emitAssignList as ++ rest) = some (as, rest) := by
  induction as generalizing fuel with
  | nil => exact absurd rfl hne
  | cons a tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      rcases hv with ⟨hva, hvtail⟩
      simp only [validRawAssign, Bool.and_eq_true] at hva
      cases tail with
      | nil =>
        have hle : (emitExpr a.value).length ≤ f := by
          simp only [emitAssignList, emitAssign, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        simp only [emitAssignList, emitAssign, List.cons_append, List.nil_append,
          parseAssignListAux, hva.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [parseExprAux_emit a.value rest f (validRawExpr_of_scalar hva.2) hle]
        cases rest with
        | nil => cases a; rfl
        | cons r rs =>
          have hnc : (r == .lex (.sym .comma)) = false := beq_false_of_ne (fun h => hnext (by simp [h]))
          cases a; simp [hnc]
      | cons a2 as2 =>
        have hle : (emitExpr a.value).length ≤ f := by
          simp only [emitAssignList, emitAssign, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        have hlt : (emitAssignList (a2 :: as2)).length + 1 ≤ f := by
          have hpos := emitExpr_length_pos a.value
          simp only [emitAssignList, emitAssign, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        simp only [emitAssignList, emitAssign, List.append_assoc, List.cons_append, List.nil_append,
          parseAssignListAux, hva.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [parseExprAux_emit a.value (.lex (.sym .comma) :: (emitAssignList (a2 :: as2) ++ rest)) f (validRawExpr_of_scalar hva.2) hle]
        simp only [beq_self_eq_true, ↓reduceIte, ih f (by simp) hvtail hlt]

private theorem parseReturningAux_emit (ps : List RawProj) (fuel : Nat)
    (hv : ps.all validRawProj = true)
    (hfuel : (emitReturning ps).length + 1 ≤ fuel) :
    parseReturningAux fuel (emitReturning ps) = some (ps, []) := by
  cases ps with
  | nil => rfl
  | cons p rest =>
    have hlt : (emitProjList (p :: rest)).length + 1 ≤ fuel := by
      simp only [emitReturning, List.length_append, List.length_cons, List.length_nil] at hfuel
      omega
    simp only [emitReturning, List.cons_append, List.nil_append, parseReturningAux,
      beq_self_eq_true, ↓reduceIte]
    have h := parseProjListAux_emit (p :: rest) [] fuel (by simp) hv (by simp) hlt
    simpa using h

private theorem parseConflictAux_emit (c : Option RawConflict) (rest : List SqlToken) (fuel : Nat)
    (hv : c.all validRawConflict = true)
    (hnext : rest.head? ≠ some (.lex (.kw .on)))
    (hnextComma : rest.head? ≠ some (.lex (.sym .comma)))
    (hfuel : (emitConflict c).length + 1 ≤ fuel) :
    parseConflictAux fuel (emitConflict c ++ rest) = some (c, rest) := by
  cases c with
  | none =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      have hno : (r == .lex (.kw .on)) = false := beq_false_of_ne (fun h => hnext (by simp [h]))
      simp [emitConflict, parseConflictAux, hno]
  | some conf =>
    cases conf with
    | doNothing cols =>
      cases cols with
      | nil => rfl
      | cons c1 cs =>
        have hvc : (c1 :: cs).all validIdent = true := by simpa [validRawConflict] using hv
        have hlc : (emitIdentList (c1 :: cs)).length + 1 ≤ fuel := by
          simp only [emitConflict, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        simp only [emitConflict, List.append_assoc, List.cons_append, List.nil_append, parseConflictAux,
          beq_self_eq_true, ↓reduceIte]
        rw [parseIdentListAux_emit (c1 :: cs) (.lex (.sym .rparen) :: .lex (.kw .do) :: .lex (.kw .nothing) :: rest) fuel (by simp) hvc (by simp) hlc]
    | doUpdate cols sets =>
      simp only [Option.all_some, validRawConflict, Bool.and_eq_true, Bool.not_eq_true'] at hv
      have hneC : cols ≠ [] := by cases cols <;> simp_all
      have hneS : sets ≠ [] := by cases sets <;> simp_all
      have hlc : (emitIdentList cols).length + 1 ≤ fuel := by
        simp only [emitConflict, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      have hls : (emitAssignList sets).length + 1 ≤ fuel := by
        simp only [emitConflict, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      simp only [emitConflict, List.append_assoc, List.cons_append, List.nil_append, parseConflictAux,
        beq_self_eq_true, ↓reduceIte]
      rw [parseIdentListAux_emit cols (.lex (.sym .rparen) :: .lex (.kw .do) :: .lex (.kw .update) :: .lex (.kw .set) :: (emitAssignList sets ++ rest)) fuel hneC hv.1.1.2 (by simp) hlc]
      simp only [parseAssignListAux_emit sets rest fuel hneS hv.2 hnextComma hls]

private theorem parseReferences_emit (fk : Option ForeignKey) (rest : List SqlToken)
    (hv : fk.all (fun f => validIdent f.table && validIdent f.column) = true)
    (href : rest.head? ≠ some (.lex (.kw .references)))
    (hon : rest.head? ≠ some (.lex (.kw .on))) :
    parseReferences (emitReferences fk ++ rest) = some (fk, rest) := by
  have hone : parseOnDelete rest = some (none, rest) := by
    cases rest with
    | nil => rfl
    | cons r rs =>
      have hno : (r == .lex (.kw .on)) = false := beq_false_of_ne (fun h => hon (by simp [h]))
      simp [parseOnDelete, hno]
  match fk with
  | none =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      have hno : (r == .lex (.kw .references)) = false :=
        beq_false_of_ne (fun h => href (by simp [h]))
      simp [emitReferences, parseReferences, hno]
  | some ⟨t, c, none⟩ =>
    simp only [Option.all_some] at hv
    simp only [emitReferences, emitOnDelete, List.cons_append, List.nil_append,
      parseReferences, beq_self_eq_true, ↓reduceIte, hv, hone]
  | some ⟨t, c, some a⟩ =>
    simp only [Option.all_some] at hv
    cases a <;>
      simp only [emitReferences, emitOnDelete, List.cons_append, List.nil_append,
        parseReferences, parseOnDelete, beq_self_eq_true, ↓reduceIte, hv]

private theorem emitReferences_head (fk : Option ForeignKey) (rest : List SqlToken) (kw : Kw)
    (hkw : kw ≠ .references) (hnext : rest.head? ≠ some (.lex (.kw kw))) :
    (emitReferences fk ++ rest).head? ≠ some (.lex (.kw kw)) := by
  cases fk with
  | none => exact hnext
  | some _ => simpa [emitReferences] using Ne.symm hkw

/-- Keywords that could continue a column definition do not follow it. -/
def noColumnSuffix (rest : List SqlToken) : Prop :=
  rest.head? ≠ some (.lex (.kw .primary)) ∧
  rest.head? ≠ some (.lex (.kw .unique)) ∧
  rest.head? ≠ some (.lex (.kw .not)) ∧
  rest.head? ≠ some (.lex (.kw .references)) ∧
  rest.head? ≠ some (.lex (.kw .on))

theorem parseColumnDefFor_emit (d : Dialect) (c : ColumnDef) (rest : List SqlToken)
    (hv : validColumnDef c = true) (hnext : noColumnSuffix rest) :
    parseColumnDefFor d (emitColumnDefFor d c ++ rest) = some (c.ddlNormFor d, rest) := by
  rcases hnext with ⟨hprim, huniq, hnot, href, hon⟩
  cases c with
  | mk nm st ct fk =>
    cases st with
    | mk pr nb =>
      simp only [validColumnDef, validReferences, Bool.and_eq_true] at hv
      have hfk := parseReferences_emit fk rest hv.2 href hon
      have hp := emitReferences_head fk rest .primary (by decide) hprim
      have hu := emitReferences_head fk rest .unique (by decide) huniq
      have hn := emitReferences_head fk rest .not (by decide) hnot
      simp only [emitColumnDefFor, List.append_assoc]
      generalize emitReferences fk ++ rest = suffix at hfk hp hu hn
      cases suffix with
      | nil =>
        cases d <;> cases pr <;> cases ct <;> cases nb <;>
          simp [parseColumnDefFor, Dialect.typeKw, Dialect.parseTypeKw,
            ColumnDef.ddlNormFor, ColumnDef.sqliteDdlNorm, hv.1, hfk]
      | cons r rs =>
        have h1 : (r == .lex (.kw .primary)) = false := beq_false_of_ne (fun h => hp (by simp [h]))
        have h2 : (r == .lex (.kw .unique)) = false := beq_false_of_ne (fun h => hu (by simp [h]))
        have h3 : (r == .lex (.kw .not)) = false := beq_false_of_ne (fun h => hn (by simp [h]))
        cases d <;> cases pr <;> cases ct <;> cases nb <;>
          simp [parseColumnDefFor, Dialect.typeKw, Dialect.parseTypeKw,
            ColumnDef.ddlNormFor, ColumnDef.sqliteDdlNorm, hv.1, h1, h2, h3, hfk]

private theorem parseColumnDefListAux_emit (d : Dialect) (cs : List ColumnDef) (rest : List SqlToken) (fuel : Nat)
    (hne : cs ≠ [])
    (hv : cs.all validColumnDef = true)
    (hcomma : rest.head? ≠ some (.lex (.sym .comma)))
    (hnext : noColumnSuffix rest)
    (hfuel : (emitColumnDefListFor d cs).length + 1 ≤ fuel) :
    parseColumnDefListAux d fuel (emitColumnDefListFor d cs ++ rest) =
      some (cs.map (ColumnDef.ddlNormFor d), rest) := by
  induction cs generalizing fuel with
  | nil => exact absurd rfl hne
  | cons c tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      cases tail with
      | nil =>
        simp only [emitColumnDefListFor, parseColumnDefListAux, List.map_cons, List.map_nil]
        rw [parseColumnDefFor_emit d c rest hv.1 hnext]
        cases rest with
        | nil => rfl
        | cons r rs =>
          have hnc : (r == .lex (.sym .comma)) = false := beq_false_of_ne (fun h => hcomma (by simp [h]))
          simp [hnc]
      | cons c2 cs2 =>
        have hlt : (emitColumnDefListFor d (c2 :: cs2)).length + 1 ≤ f := by
          have hcpos : 1 ≤ (emitColumnDefFor d c).length := by
            unfold emitColumnDefFor
            cases c.constraint <;> cases c.sqlType.nullable <;> simp
          simp only [emitColumnDefListFor, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        simp only [emitColumnDefListFor, List.append_assoc, List.cons_append, List.nil_append,
          parseColumnDefListAux, List.map_cons]
        rw [parseColumnDefFor_emit d c (.lex (.sym .comma) :: (emitColumnDefListFor d (c2 :: cs2) ++ rest)) hv.1
          (by simp [noColumnSuffix])]
        simp only [beq_self_eq_true, ↓reduceIte, ih f (by simp) hv.2 hlt]
        rfl

private theorem emitReturning_head_not_on_comma_where (ps : List RawProj) :
    (emitReturning ps).head? ≠ some (.lex (.kw .on)) ∧
    (emitReturning ps).head? ≠ some (.lex (.sym .comma)) ∧
    (emitReturning ps).head? ≠ some (.lex (.kw .where)) := by
  cases ps with
  | nil => simp [emitReturning]
  | cons _ _ => simp [emitReturning]

/-- Syntactic parse-back round-trip theorem: in every dialect, every valid emitted statement
parses back to itself via the independent SQL token parser (requiring qualified column references
in all expressions). -/
theorem parseStmtFor_emitStmtFor (d : Dialect) (stmt : RawStmt) (hv : validRawStmt stmt = true) :
    parseStmtFor d (emitStmtFor d stmt) = some (stmt.ddlNormFor d) := by
  cases stmt with
  | select q =>
    simp only [validRawStmt, validRawSelect, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hvft, hvfa⟩, hneP⟩, hallP⟩, hallJ⟩, hallW⟩, hallG⟩, hallH⟩, hallO⟩
    have hneP' : q.projections ≠ [] := by
      cases hp : q.projections with
      | nil => rw [hp] at hneP; simp at hneP
      | cons _ _ => simp
    have hlimHead : ∀ kw : Kw, kw ≠ .limit →
        (emitLimitClause q.limitOffset).head? ≠ some (.lex (.kw kw)) := by
      intro kw hkw
      cases q.limitOffset with
      | none => simp [emitLimitClause]
      | some _ => simpa [emitLimitClause] using Ne.symm hkw
    have hlimComma : (emitLimitClause q.limitOffset).head? ≠ some (.lex (.sym .comma)) := by
      cases q.limitOffset <;> simp [emitLimitClause]
    have hordHead : ∀ kw : Kw, kw ≠ .limit → kw ≠ .order →
        (emitOrderClause q.orderBy ++ emitLimitClause q.limitOffset).head? ≠ some (.lex (.kw kw)) := by
      intro kw hl ho
      cases q.orderBy with
      | nil => exact hlimHead kw hl
      | cons _ _ => simpa [emitOrderClause] using Ne.symm ho
    have hordComma : (emitOrderClause q.orderBy ++ emitLimitClause q.limitOffset).head? ≠
        some (.lex (.sym .comma)) := by
      cases q.orderBy with
      | nil => exact hlimComma
      | cons _ _ => simp [emitOrderClause]
    have hhavHead : ∀ kw : Kw, kw ≠ .limit → kw ≠ .order → kw ≠ .having →
        (emitHaving q.havingCond ++ (emitOrderClause q.orderBy ++ emitLimitClause q.limitOffset)).head? ≠
          some (.lex (.kw kw)) := by
      intro kw hl ho hh
      cases q.havingCond with
      | none => exact hordHead kw hl ho
      | some _ => simpa [emitHaving] using Ne.symm hh
    have hhavComma : (emitHaving q.havingCond ++
        (emitOrderClause q.orderBy ++ emitLimitClause q.limitOffset)).head? ≠ some (.lex (.sym .comma)) := by
      cases q.havingCond with
      | none => exact hordComma
      | some _ => simp [emitHaving]
    have hgrpHead : ∀ kw : Kw, kw ≠ .limit → kw ≠ .order → kw ≠ .having → kw ≠ .group →
        (emitGroupBy q.groupBy ++ (emitHaving q.havingCond ++
          (emitOrderClause q.orderBy ++ emitLimitClause q.limitOffset))).head? ≠ some (.lex (.kw kw)) := by
      intro kw hl ho hh hg
      cases q.groupBy with
      | nil => exact hhavHead kw hl ho hh
      | cons _ _ => simpa [emitGroupBy] using Ne.symm hg
    have hwhrHead : ∀ kw : Kw, kw ≠ .limit → kw ≠ .order → kw ≠ .having → kw ≠ .group → kw ≠ .where →
        (emitWhere q.whereCond ++ (emitGroupBy q.groupBy ++ (emitHaving q.havingCond ++
          (emitOrderClause q.orderBy ++ emitLimitClause q.limitOffset)))).head? ≠ some (.lex (.kw kw)) := by
      intro kw hl ho hh hg hw
      cases q.whereCond with
      | none => exact hgrpHead kw hl ho hh hg
      | some _ => simpa [emitWhere] using Ne.symm hw
    simp only [emitStmtFor, emitSelect, parseStmtFor, RawStmt.ddlNormFor]
    generalize hfuel : (([SqlToken.lex (.kw .select)] ++ emitProjList q.projections ++
      [SqlToken.lex (.kw .from), SqlToken.lex (.ident q.fromTable), SqlToken.lex (.kw .as),
       SqlToken.lex (.ident q.fromAlias)] ++
      emitJoins q.joins ++ emitWhere q.whereCond ++ emitGroupBy q.groupBy ++ emitHaving q.havingCond ++
      emitOrderClause q.orderBy ++ emitLimitClause q.limitOffset)).length + 1 = fuel
    have hfP : (emitProjList q.projections).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfJ : (emitJoins q.joins).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfW : (emitWhere q.whereCond).length ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfG : (emitGroupBy q.groupBy).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfH : (emitHaving q.havingCond).length ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfO : (emitOrderClause q.orderBy).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [parseProjListAux_emit q.projections _ fuel hneP' hallP (by simp) hfP]
    simp only [hvft, hvfa, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [parseJoinsAux_emit q.joins _ fuel hallJ
      ⟨hwhrHead .inner (by decide) (by decide) (by decide) (by decide) (by decide),
        hwhrHead .left (by decide) (by decide) (by decide) (by decide) (by decide)⟩ hfJ]
    dsimp only
    rw [parseWhereAux_emit q.whereCond _ fuel (opt_validRawExpr_of_scalar hallW)
      (hgrpHead .where (by decide) (by decide) (by decide) (by decide)) hfW]
    dsimp only
    rw [parseGroupByAux_emit q.groupBy _ fuel (all_validRawExpr_of_scalar hallG)
      (hhavHead .group (by decide) (by decide) (by decide)) hhavComma hfG]
    dsimp only
    rw [parseHavingAux_emit q.havingCond _ fuel hallH (hordHead .having (by decide) (by decide)) hfH]
    dsimp only
    rw [parseOrderClauseAux_emit q.orderBy _ fuel hallO (hlimHead .order (by decide)) hlimComma hfO]
    dsimp only
    rw [parseLimitClauseAux_emit q.limitOffset]
  | insert q =>
    simp only [validRawStmt, validRawInsert, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨hvt, hneC⟩, hallC⟩, hlenEq⟩, hallV⟩, hallConf⟩, hallRet⟩
    have hneC' : q.columns ≠ [] := by
      cases hc : q.columns with
      | nil => rw [hc] at hneC; simp at hneC
      | cons _ _ => simp
    have hneV' : q.values ≠ [] := by
      have hlen : q.columns.length = q.values.length := beq_iff_eq.mp hlenEq
      cases hv' : q.values with
      | nil =>
        rw [hv'] at hlen
        cases hc : q.columns with
        | nil => exact absurd hc hneC'
        | cons _ _ => rw [hc] at hlen; simp at hlen
      | cons _ _ => simp
    simp only [emitStmtFor, emitInsert, parseStmtFor, RawStmt.ddlNormFor]
    generalize hfuel : ([SqlToken.lex (.kw .insert), SqlToken.lex (.kw .into), SqlToken.lex (.ident q.tableName),
      SqlToken.lex (.sym .lparen)] ++ emitIdentList q.columns ++
      [SqlToken.lex (.sym .rparen), SqlToken.lex (.kw .values), SqlToken.lex (.sym .lparen)] ++
      emitExprList q.values ++ [SqlToken.lex (.sym .rparen)] ++
      emitConflict q.conflict ++ emitReturning q.returning).length + 1 = fuel
    have hfC : (emitIdentList q.columns).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfV : (emitExprList q.values).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfConf : (emitConflict q.conflict).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfRet : (emitReturning q.returning).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    simp only [List.append_assoc, List.cons_append, List.nil_append, hvt, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [parseIdentListAux_emit q.columns _ fuel hneC' hallC (by simp) hfC]
    dsimp only
    rw [parseExprListAux_emit q.values _ fuel hneV' (all_validRawExpr_of_scalar hallV) (by simp) hfV]
    dsimp only
    have hretH := emitReturning_head_not_on_comma_where q.returning
    rw [parseConflictAux_emit q.conflict (emitReturning q.returning) fuel hallConf hretH.1 hretH.2.1 hfConf]
    dsimp only
    rw [parseReturningAux_emit q.returning fuel (all_validRawProj_of_returning hallRet) hfRet]
  | update q =>
    simp only [validRawStmt, validRawUpdate, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases hv with ⟨⟨⟨⟨hvt, hneS⟩, hallS⟩, hallW⟩, hallRet⟩
    have hneS' : q.sets ≠ [] := by
      cases hs : q.sets with
      | nil => rw [hs] at hneS; simp at hneS
      | cons _ _ => simp
    simp only [emitStmtFor, emitUpdate, parseStmtFor, RawStmt.ddlNormFor]
    generalize hfuel : ([SqlToken.lex (.kw .update), SqlToken.lex (.ident q.tableName), SqlToken.lex (.kw .set)] ++
      emitAssignList q.sets ++ emitWhere q.whereCond ++ emitReturning q.returning).length + 1 = fuel
    have hfS : (emitAssignList q.sets).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfW : (emitWhere q.whereCond).length ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfRet : (emitReturning q.returning).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hwrNotComma : (emitWhere q.whereCond ++ emitReturning q.returning).head? ≠ some (.lex (.sym .comma)) := by
      cases q.whereCond with
      | some _ => simp [emitWhere]
      | none => exact (emitReturning_head_not_on_comma_where q.returning).2.1
    simp only [List.append_assoc, List.cons_append, List.nil_append, hvt, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [parseAssignListAux_emit q.sets (emitWhere q.whereCond ++ emitReturning q.returning) fuel hneS' hallS hwrNotComma hfS]
    dsimp only
    rw [parseWhereAux_emit q.whereCond (emitReturning q.returning) fuel (opt_validRawExpr_of_scalar hallW) (emitReturning_head_not_on_comma_where q.returning).2.2 hfW]
    dsimp only
    rw [parseReturningAux_emit q.returning fuel (all_validRawProj_of_returning hallRet) hfRet]
  | delete q =>
    simp only [validRawStmt, validRawDelete, Bool.and_eq_true] at hv
    rcases hv with ⟨⟨hvt, hallW⟩, hallRet⟩
    simp only [emitStmtFor, emitDelete, parseStmtFor, RawStmt.ddlNormFor]
    generalize hfuel : ([SqlToken.lex (.kw .delete), SqlToken.lex (.kw .from), SqlToken.lex (.ident q.tableName)] ++
      emitWhere q.whereCond ++ emitReturning q.returning).length + 1 = fuel
    have hfW : (emitWhere q.whereCond).length ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfRet : (emitReturning q.returning).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    simp only [List.cons_append, List.nil_append, hvt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [parseWhereAux_emit q.whereCond (emitReturning q.returning) fuel (opt_validRawExpr_of_scalar hallW) (emitReturning_head_not_on_comma_where q.returning).2.2 hfW]
    dsimp only
    rw [parseReturningAux_emit q.returning fuel (all_validRawProj_of_returning hallRet) hfRet]
  | createTable q =>
    simp only [validRawStmt, validRawCreateTable, validSchema, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases hv with ⟨hvt, ⟨⟨hneC, hallC⟩, _⟩⟩
    have hneC' : q.columns ≠ [] := by
      cases hc : q.columns with
      | nil => rw [hc] at hneC; simp at hneC
      | cons _ _ => simp
    simp only [emitStmtFor, emitCreateTableFor, parseStmtFor, RawStmt.ddlNormFor]
    cases hine : q.ifNotExists with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
        hvt, Bool.not_true]
      rw [parseColumnDefListAux_emit d q.columns (.lex (.sym .rparen) :: d.tableSuffix) _ hneC' hallC
        (by simp) (by simp [noColumnSuffix])
        (by simp only [List.length_append, List.length_cons]; omega)]
      simp only [↓reduceIte]
    | true =>
      simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
        hvt, Bool.not_true, Bool.false_eq_true]
      rw [parseColumnDefListAux_emit d q.columns (.lex (.sym .rparen) :: d.tableSuffix) _ hneC' hallC
        (by simp) (by simp [noColumnSuffix])
        (by simp only [List.length_append, List.length_cons]; omega)]
      simp only [↓reduceIte]
  | createIndex q =>
    simp only [validRawStmt, validRawCreateIndex, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases hv with ⟨⟨⟨⟨hvi, hvt⟩, hneC⟩, hallC⟩, _⟩
    have hneC' : q.columns ≠ [] := by
      cases hc : q.columns with
      | nil => rw [hc] at hneC; simp at hneC
      | cons _ _ => simp
    rcases q with ⟨i, t, cols, uniq, ine⟩
    cases uniq <;> cases ine <;>
      (simp only [emitStmtFor, emitCreateIndex, parseStmtFor, parseCreateIndexAux, RawStmt.ddlNormFor,
        Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        hvi, hvt, Bool.and_self, Bool.not_true]
       rw [parseIdentListAux_emit cols [.lex (.sym .rparen)] _ hneC' hallC (by simp)
        (by simp only [List.length_append, List.length_cons]; omega)])
  | dropIndex q =>
    simp only [validRawStmt, validRawDropIndex] at hv
    rcases q with ⟨i, ie⟩
    cases ie <;> simp [emitStmtFor, emitDropIndex, parseStmtFor, RawStmt.ddlNormFor, hv]

/-- SQLite specialization of `parseStmtFor_emitStmtFor`. -/
theorem parseStmt_emitStmt (stmt : RawStmt) (hv : validRawStmt stmt = true) :
    parseStmt (emitStmt stmt) = some stmt.sqliteDdlNorm :=
  parseStmtFor_emitStmtFor .sqlite stmt hv

end Leanquill
