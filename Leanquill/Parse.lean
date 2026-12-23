import Leanquill.Compile

namespace Leanquill

/-! ## Independent recursive-descent parser for emitted SQL token streams

This parser enforces qualified column references (`"alias"."col"`) in all expressions
(unqualified `.ident` tokens are rejected in expression position) and recovers the
exact `RawStmt` from `emitStmt` (modulo SQLite's `INTEGER` storage class for `Bool`
columns in `CREATE TABLE ... STRICT`). -/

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

def parseExprAux : Nat → List SqlToken → Option (RawExpr × List SqlToken)
  | 0, _ => none
  | _ + 1, .lex (.qcol a n) :: rest =>
    if validIdent a && validIdent n then some (.col a n, rest) else none
  | _ + 1, .param p :: rest => some (.param p, rest)
  | _ + 1, .lex (.kw .true) :: rest => some (.boolLit true, rest)
  | _ + 1, .lex (.kw .false) :: rest => some (.boolLit false, rest)
  | fuel + 1, .lex (.kw .not) :: .lex (.sym .lparen) :: rest =>
    match parseExprAux fuel rest with
    | some (e, .lex (.sym .rparen) :: rem) => some (.not e, rem)
    | _ => none
  | fuel + 1, .lex (.kw .coalesce) :: .lex (.sym .lparen) :: rest =>
    match parseExprAux fuel rest with
    | some (l, .lex (.sym .comma) :: rest2) =>
      match parseExprAux fuel rest2 with
      | some (r, .lex (.sym .rparen) :: rem) => some (.coalesce l r, rem)
      | _ => none
    | _ => none
  | fuel + 1, .lex (.sym .lparen) :: rest =>
    match parseExprAux fuel rest with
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

def parseColumnDef : List SqlToken → Option (ColumnDef × List SqlToken)
  | .lex (.ident name) :: .lex (.kw tyKw) :: rest =>
    if !validIdent name then none
    else
      let prim? := match tyKw with
        | .integer => some SqlPrim.int
        | .text => some SqlPrim.text
        | _ => none
      match prim? with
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
        some (⟨name, ⟨prim, nullable⟩, constr⟩, rest2)
  | _ => none

def parseColumnDefListAux : Nat → List SqlToken → Option (List ColumnDef × List SqlToken)
  | 0, _ => none
  | fuel + 1, toks =>
    match parseColumnDef toks with
    | none => none
    | some (c, rest) =>
      match rest with
      | tok :: rest' =>
        if tok == .lex (.sym .comma) then
          match parseColumnDefListAux fuel rest' with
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

/-- Independent SQL token-stream parser recovering `RawStmt` from emitted tokens. -/
def parseStmt (toks : List SqlToken) : Option RawStmt :=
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
            match parseOrderClauseAux fuel rest3 with
            | none => none
            | some (orders, rest4) =>
              let (limOff, rest5) := parseLimitClauseAux rest4
              match rest5 with
              | [] => some (.select ⟨ft, fa, joins, whereCond, projs, orders, limOff⟩)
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
        match parseColumnDefListAux fuel rest2 with
        | some (cols, [.lex (.sym .rparen), .lex (.kw .strict)]) =>
          some (.createTable ⟨t, ine, cols⟩)
        | _ => none
    | _ => none
  | _ => none

/-- Normalize `CREATE TABLE` `Bool` column types to their SQLite STRICT storage class (`INTEGER`).
Identity on all `SELECT`, `INSERT`, `UPDATE`, and `DELETE` statements. -/
def ColumnDef.sqliteDdlNorm (c : ColumnDef) : ColumnDef :=
  match c.sqlType.prim with
  | .bool => { c with sqlType := ⟨.int, c.sqlType.nullable⟩ }
  | _ => c

def RawStmt.sqliteDdlNorm : RawStmt → RawStmt
  | .createTable q => .createTable { q with columns := q.columns.map ColumnDef.sqliteDdlNorm }
  | stmt => stmt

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
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprAux]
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
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprAux]
      rw [ih (.lex (.kw .is) :: .lex (.kw .null) :: .lex (.sym .rparen) :: rest) f hv hle]
  | isNotNull e ih =>
    cases fuel with
    | zero => simp [emitExpr] at hfuel
    | succ f =>
      have hle : (emitExpr e).length ≤ f := by
        simp only [emitExpr, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprAux]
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
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprAux]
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
        (simp only [emitExpr, BinOp.toTokens, List.append_assoc, List.cons_append, List.nil_append, parseExprAux];
         rw [ihl _ f hv.1 hll];
         simp only [parseBinOp, ihr _ f hv.2 hlr])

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
        rw [parseExprAux_emit j.onCond (emitJoins tail ++ rest) f hvj.2 hle]
        simp only [ih f hvtail hlt]
        cases j; cases hk; rfl
      | left =>
        have hneIL : (SqlToken.lex (.kw .left) == .lex (.kw .inner)) = false := rfl
        simp only [emitJoins, emitJoin, hk, List.append_assoc, List.cons_append, List.nil_append,
          parseJoinsAux, hneIL, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hvj.1.1, hvj.1.2,
          Bool.and_self]
        rw [parseExprAux_emit j.onCond (emitJoins tail ++ rest) f hvj.2 hle]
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
        rw [parseExprAux_emit a.value rest f hva.2 hle]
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
        rw [parseExprAux_emit a.value (.lex (.sym .comma) :: (emitAssignList (a2 :: as2) ++ rest)) f hva.2 hle]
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

private theorem parseColumnDef_emit (c : ColumnDef) (rest : List SqlToken)
    (hv : validIdent c.name = true)
    (hnext : rest.head? ≠ some (.lex (.kw .primary)) ∧
             rest.head? ≠ some (.lex (.kw .unique)) ∧
             rest.head? ≠ some (.lex (.kw .not))) :
    parseColumnDef (emitColumnDef c ++ rest) = some (c.sqliteDdlNorm, rest) := by
  cases c with
  | mk nm st ct =>
    cases st with
    | mk pr nb =>
      cases rest with
      | nil =>
        cases pr <;> cases ct <;> cases nb <;>
          simp [emitColumnDef, parseColumnDef, ColumnDef.sqliteDdlNorm, hv]
      | cons r rs =>
        have h1 : (r == .lex (.kw .primary)) = false := beq_false_of_ne (fun h => hnext.1 (by simp [h]))
        have h2 : (r == .lex (.kw .unique)) = false := beq_false_of_ne (fun h => hnext.2.1 (by simp [h]))
        have h3 : (r == .lex (.kw .not)) = false := beq_false_of_ne (fun h => hnext.2.2 (by simp [h]))
        cases pr <;> cases ct <;> cases nb <;>
          simp [emitColumnDef, parseColumnDef, ColumnDef.sqliteDdlNorm, hv, h1, h2, h3]

private theorem parseColumnDefListAux_emit (cs : List ColumnDef) (rest : List SqlToken) (fuel : Nat)
    (hne : cs ≠ [])
    (hv : cs.all (fun c => validIdent c.name) = true)
    (hnext : rest.head? ≠ some (.lex (.sym .comma)) ∧
             rest.head? ≠ some (.lex (.kw .primary)) ∧
             rest.head? ≠ some (.lex (.kw .unique)) ∧
             rest.head? ≠ some (.lex (.kw .not)))
    (hfuel : (emitColumnDefList cs).length + 1 ≤ fuel) :
    parseColumnDefListAux fuel (emitColumnDefList cs ++ rest) =
      some (cs.map ColumnDef.sqliteDdlNorm, rest) := by
  induction cs generalizing fuel with
  | nil => exact absurd rfl hne
  | cons c tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      cases tail with
      | nil =>
        simp only [emitColumnDefList, parseColumnDefListAux, List.map_cons, List.map_nil]
        rw [parseColumnDef_emit c rest hv.1 ⟨hnext.2.1, hnext.2.2.1, hnext.2.2.2⟩]
        cases rest with
        | nil => rfl
        | cons r rs =>
          have hnc : (r == .lex (.sym .comma)) = false := beq_false_of_ne (fun h => hnext.1 (by simp [h]))
          simp [hnc]
      | cons c2 cs2 =>
        have hlt : (emitColumnDefList (c2 :: cs2)).length + 1 ≤ f := by
          have hcpos : 1 ≤ (emitColumnDef c).length := by
            unfold emitColumnDef
            cases c.sqlType.prim <;> cases c.constraint <;> cases c.sqlType.nullable <;> simp
          simp only [emitColumnDefList, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        simp only [emitColumnDefList, List.append_assoc, List.cons_append, List.nil_append,
          parseColumnDefListAux, List.map_cons]
        rw [parseColumnDef_emit c (.lex (.sym .comma) :: (emitColumnDefList (c2 :: cs2) ++ rest)) hv.1
          ⟨by simp, by simp, by simp⟩]
        simp only [beq_self_eq_true, ↓reduceIte, ih f (by simp) hv.2 hlt]
        rfl

private theorem emitReturning_head_not_on_comma_where (ps : List RawProj) :
    (emitReturning ps).head? ≠ some (.lex (.kw .on)) ∧
    (emitReturning ps).head? ≠ some (.lex (.sym .comma)) ∧
    (emitReturning ps).head? ≠ some (.lex (.kw .where)) := by
  cases ps with
  | nil => simp [emitReturning]
  | cons _ _ => simp [emitReturning]

/-- Syntactic parse-back round-trip theorem: every valid emitted statement parses back to
itself via the independent SQL token parser (requiring qualified column references in all expressions). -/
theorem parseStmt_emitStmt (stmt : RawStmt) (hv : validRawStmt stmt = true) :
    parseStmt (emitStmt stmt) = some stmt.sqliteDdlNorm := by
  cases stmt with
  | select q =>
    simp only [validRawStmt, validRawSelect, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨hvft, hvfa⟩, hneP⟩, hallP⟩, hallJ⟩, hallW⟩, hallO⟩
    have hneP' : q.projections ≠ [] := by
      cases hp : q.projections with
      | nil => rw [hp] at hneP; simp at hneP
      | cons _ _ => simp
    have htailNotInnerLeft :
        (emitWhere q.whereCond ++ (emitOrderClause q.orderBy ++ emitLimitClause q.limitOffset)).head? ≠
          some (.lex (.kw .inner)) ∧
        (emitWhere q.whereCond ++ (emitOrderClause q.orderBy ++ emitLimitClause q.limitOffset)).head? ≠
          some (.lex (.kw .left)) := by
      cases q.whereCond with
      | some _ => simp [emitWhere]
      | none =>
        cases q.orderBy with
        | cons _ _ => simp [emitWhere, emitOrderClause]
        | nil =>
          cases q.limitOffset with
          | some _ => simp [emitWhere, emitOrderClause, emitLimitClause]
          | none => simp [emitWhere, emitOrderClause, emitLimitClause]
    have htailNotWhere :
        (emitOrderClause q.orderBy ++ emitLimitClause q.limitOffset).head? ≠ some (.lex (.kw .where)) := by
      cases q.orderBy with
      | cons _ _ => simp [emitOrderClause]
      | nil =>
        cases q.limitOffset with
        | some _ => simp [emitOrderClause, emitLimitClause]
        | none => simp [emitOrderClause, emitLimitClause]
    have hlimNotOrdComma :
        (emitLimitClause q.limitOffset).head? ≠ some (.lex (.kw .order)) ∧
        (emitLimitClause q.limitOffset).head? ≠ some (.lex (.sym .comma)) := by
      cases q.limitOffset with
      | some _ => simp [emitLimitClause]
      | none => simp [emitLimitClause]
    simp only [emitStmt, emitSelect, parseStmt, RawStmt.sqliteDdlNorm]
    generalize hfuel : (([SqlToken.lex (.kw .select)] ++ emitProjList q.projections ++
      [SqlToken.lex (.kw .from), SqlToken.lex (.ident q.fromTable), SqlToken.lex (.kw .as),
       SqlToken.lex (.ident q.fromAlias)] ++
      emitJoins q.joins ++ emitWhere q.whereCond ++
      emitOrderClause q.orderBy ++ emitLimitClause q.limitOffset)).length + 1 = fuel
    have hfP : (emitProjList q.projections).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfJ : (emitJoins q.joins).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfW : (emitWhere q.whereCond).length ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfO : (emitOrderClause q.orderBy).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [parseProjListAux_emit q.projections _ fuel hneP' hallP (by simp) hfP]
    simp only [hvft, hvfa, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [parseJoinsAux_emit q.joins _ fuel hallJ htailNotInnerLeft hfJ]
    dsimp only
    rw [parseWhereAux_emit q.whereCond _ fuel hallW htailNotWhere hfW]
    dsimp only
    rw [parseOrderClauseAux_emit q.orderBy _ fuel hallO hlimNotOrdComma.1 hlimNotOrdComma.2 hfO]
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
    simp only [emitStmt, emitInsert, parseStmt, RawStmt.sqliteDdlNorm]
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
    rw [parseExprListAux_emit q.values _ fuel hneV' hallV (by simp) hfV]
    dsimp only
    have hretH := emitReturning_head_not_on_comma_where q.returning
    rw [parseConflictAux_emit q.conflict (emitReturning q.returning) fuel hallConf hretH.1 hretH.2.1 hfConf]
    dsimp only
    rw [parseReturningAux_emit q.returning fuel hallRet hfRet]
  | update q =>
    simp only [validRawStmt, validRawUpdate, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases hv with ⟨⟨⟨⟨hvt, hneS⟩, hallS⟩, hallW⟩, hallRet⟩
    have hneS' : q.sets ≠ [] := by
      cases hs : q.sets with
      | nil => rw [hs] at hneS; simp at hneS
      | cons _ _ => simp
    simp only [emitStmt, emitUpdate, parseStmt, RawStmt.sqliteDdlNorm]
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
    rw [parseWhereAux_emit q.whereCond (emitReturning q.returning) fuel hallW (emitReturning_head_not_on_comma_where q.returning).2.2 hfW]
    dsimp only
    rw [parseReturningAux_emit q.returning fuel hallRet hfRet]
  | delete q =>
    simp only [validRawStmt, validRawDelete, Bool.and_eq_true] at hv
    rcases hv with ⟨⟨hvt, hallW⟩, hallRet⟩
    simp only [emitStmt, emitDelete, parseStmt, RawStmt.sqliteDdlNorm]
    generalize hfuel : ([SqlToken.lex (.kw .delete), SqlToken.lex (.kw .from), SqlToken.lex (.ident q.tableName)] ++
      emitWhere q.whereCond ++ emitReturning q.returning).length + 1 = fuel
    have hfW : (emitWhere q.whereCond).length ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    have hfRet : (emitReturning q.returning).length + 1 ≤ fuel := by
      simp only [← hfuel, List.length_append, List.length_cons, List.length_nil]; omega
    simp only [List.cons_append, List.nil_append, hvt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [parseWhereAux_emit q.whereCond (emitReturning q.returning) fuel hallW (emitReturning_head_not_on_comma_where q.returning).2.2 hfW]
    dsimp only
    rw [parseReturningAux_emit q.returning fuel hallRet hfRet]
  | createTable q =>
    simp only [validRawStmt, validRawCreateTable, validSchema, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases hv with ⟨hvt, ⟨⟨hneC, hallC⟩, _⟩⟩
    have hneC' : q.columns ≠ [] := by
      cases hc : q.columns with
      | nil => rw [hc] at hneC; simp at hneC
      | cons _ _ => simp
    simp only [emitStmt, emitCreateTable, parseStmt, RawStmt.sqliteDdlNorm]
    cases hine : q.ifNotExists with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        hvt, Bool.not_true]
      rw [parseColumnDefListAux_emit q.columns [.lex (.sym .rparen), .lex (.kw .strict)] _ hneC' hallC
        ⟨by simp, by simp, by simp, by simp⟩
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    | true =>
      simp only [↓reduceIte, List.cons_append, List.nil_append,
        hvt, Bool.not_true, Bool.false_eq_true]
      rw [parseColumnDefListAux_emit q.columns [.lex (.sym .rparen), .lex (.kw .strict)] _ hneC' hallC
        ⟨by simp, by simp, by simp, by simp⟩
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]

end Leanquill
