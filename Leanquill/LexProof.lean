import Leanquill.Token

namespace Leanquill

/-! ## Lexical round-trip proof: `lexPieces (renderPieces ps) = some ps` -/

private theorem kw_render_chars_upper (k : Kw) :
    k.render.toList.all isAsciiUpper = true := by
  cases k <;> decide

private theorem kw_render_nonempty (k : Kw) :
    k.render.toList ≠ [] := by
  cases k <;> decide

/-- Characters that cleanly terminate any preceding piece without merging. -/
def isBoundaryNext : List Char → Prop
  | [] => True
  | c :: _ => c = ' ' ∨ c = ')' ∨ c = ','

private theorem boundary_not_quote {rest : List Char} (hb : isBoundaryNext rest) :
    rest.head? ≠ some '"' := by
  cases rest with
  | nil => simp
  | cons c cs =>
    rcases hb with rfl | rfl | rfl <;> simp

private theorem boundary_not_upper {rest : List Char} (hb : isBoundaryNext rest) :
    ∀ c, rest.head? = some c → isAsciiUpper c = false := by
  cases rest with
  | nil => intro c h; cases h
  | cons r rs =>
    intro c h
    cases h
    rcases hb with rfl | rfl | rfl <;> rfl

private theorem boundary_not_digit {rest : List Char} (hb : isBoundaryNext rest) :
    ∀ c, rest.head? = some c → isAsciiDigit c = false := by
  cases rest with
  | nil => intro c h; cases h
  | cons r rs =>
    intro c h
    cases h
    rcases hb with rfl | rfl | rfl <;> rfl

private theorem lexOne_lt_boundary (rest : List Char) (hb : isBoundaryNext rest) :
    lexOne ('<' :: rest) = some (.lex (.sym .lt), rest) := by
  cases rest with
  | nil => rfl
  | cons r rs =>
    rcases hb with rfl | rfl | rfl <;> rfl

private theorem lexOne_gt_boundary (rest : List Char) (hb : isBoundaryNext rest) :
    lexOne ('>' :: rest) = some (.lex (.sym .gt), rest) := by
  cases rest with
  | nil => rfl
  | cons r rs =>
    rcases hb with rfl | rfl | rfl <;> rfl

private theorem lexOne_digit_head (c : Char) (cs : List Char) (hdig : isAsciiDigit c = true) :
    lexOne (c :: cs) =
      let (ds, rem) := takeWhileSplit isAsciiDigit (c :: cs)
      some (.lex (.nat (evalDigits 0 ds)), rem) := by
  unfold isAsciiDigit at hdig
  split at hdig <;> try cases hdig
  all_goals rfl

private theorem lexOne_upper_head (c : Char) (cs : List Char) (hup : isAsciiUpper c = true) :
    lexOne (c :: cs) =
      let (ws, rem) := takeWhileSplit isAsciiUpper (c :: cs)
      match Kw.parse? (String.ofList ws) with
      | some k => some (.lex (.kw k), rem)
      | none => none := by
  unfold isAsciiUpper at hup
  split at hup <;> try cases hup
  all_goals rfl

theorem lexOne_render (p : SqlPiece) (rest : List Char)
    (hv : validPiece p = true)
    (hb : p = .lex (.sym .lparen) ∨ isBoundaryNext rest) :
    lexOne (p.render.toList ++ rest) = some (p, rest) := by
  cases p with
  | slot idx =>
    have hpos : idx ≥ 1 := by simpa [validPiece] using hv
    have hb' : isBoundaryNext rest := hb.resolve_left (by intro h; cases h)
    have hall : (natToChars idx).all isAsciiDigit = true := natToChars_all_digit idx
    have hne : (natToChars idx).isEmpty = false := by
      cases h : natToChars idx with
      | nil => exact absurd h (natToChars_nonempty idx)
      | cons _ _ => rfl
    simp only [SqlPiece.render, natToString, String.toList_append, String.toList_ofList]
    change lexOne ('?' :: (natToChars idx ++ rest)) = some (.slot idx, rest)
    simp only [lexOne]
    rw [takeWhileSplit_append isAsciiDigit (natToChars idx) rest hall (boundary_not_digit hb')]
    simp [hne, evalDigits_natToChars, hpos]
  | lex l =>
    cases l with
    | sym s =>
      cases s with
      | lparen => rfl
      | rparen => rfl
      | comma => rfl
      | plus => rfl
      | minus => rfl
      | star => rfl
      | eq => rfl
      | ne => rfl
      | le => rfl
      | ge => rfl
      | lt =>
        have hb' : isBoundaryNext rest := hb.resolve_left (by intro h; cases h)
        exact lexOne_lt_boundary rest hb'
      | gt =>
        have hb' : isBoundaryNext rest := hb.resolve_left (by intro h; cases h)
        exact lexOne_gt_boundary rest hb'
    | kw k =>
      have hb' : isBoundaryNext rest := hb.resolve_left (by intro h; cases h)
      have hall := kw_render_chars_upper k
      have hne := kw_render_nonempty k
      cases hk : k.render.toList with
      | nil => exact absurd hk hne
      | cons c cs =>
        rw [hk] at hall
        simp only [List.all_cons, Bool.and_eq_true] at hall
        have htw : takeWhileSplit isAsciiUpper ((c :: cs) ++ rest) = (c :: cs, rest) :=
          takeWhileSplit_append isAsciiUpper (c :: cs) rest (by simp [hall.1, hall.2])
            (boundary_not_upper hb')
        have hof : String.ofList (c :: cs) = k.render := by
          rw [← hk, String.ofList_toList]
        simp only [SqlPiece.render, SqlLex.render, hk, List.cons_append]
        rw [lexOne_upper_head c (cs ++ rest) hall.1]
        change (let (ws, rem) := takeWhileSplit isAsciiUpper ((c :: cs) ++ rest)
          match Kw.parse? (String.ofList ws) with
          | some k' => some (SqlPiece.lex (.kw k'), rem)
          | none => none) = some (SqlPiece.lex (.kw k), rest)
        rw [htw]
        dsimp only
        rw [hof, Kw.parse?_render]
    | nat n =>
      have hb' : isBoundaryNext rest := hb.resolve_left (by intro h; cases h)
      have hall : (natToChars n).all isAsciiDigit = true := natToChars_all_digit n
      have hne := natToChars_nonempty n
      cases hn : natToChars n with
      | nil => exact absurd hn hne
      | cons c cs =>
        rw [hn] at hall
        simp only [List.all_cons, Bool.and_eq_true] at hall
        have htw : takeWhileSplit isAsciiDigit ((c :: cs) ++ rest) = (c :: cs, rest) :=
          takeWhileSplit_append isAsciiDigit (c :: cs) rest (by simp [hall.1, hall.2])
            (boundary_not_digit hb')
        have heval : evalDigits 0 (c :: cs) = n := by
          rw [← hn, evalDigits_natToChars]
        simp only [SqlPiece.render, SqlLex.render, natToString, String.toList_ofList, hn, List.cons_append]
        rw [lexOne_digit_head c (cs ++ rest) hall.1]
        change (let (ds, rem) := takeWhileSplit isAsciiDigit ((c :: cs) ++ rest)
          some (SqlPiece.lex (.nat (evalDigits 0 ds)), rem)) = some (SqlPiece.lex (.nat n), rest)
        rw [htw]
        dsimp only
        rw [heval]
    | ident name =>
      have hb' : isBoundaryNext rest := hb.resolve_left (by intro h; cases h)
      have hvn : validIdent name = true := by simpa [validPiece] using hv
      simp only [SqlPiece.render, SqlLex.render, quoteIdent, String.toList_ofList, List.cons_append, lexOne]
      rw [unquoteIdentChars_quoteIdentChars name.toList rest (boundary_not_quote hb')]
      cases rest with
      | nil => simp [hvn]
      | cons r rs =>
        rcases hb' with rfl | rfl | rfl <;> simp [hvn]
    | qcol a c =>
      have hb' : isBoundaryNext rest := hb.resolve_left (by intro h; cases h)
      simp only [validPiece, Bool.and_eq_true] at hv
      have hdot : ".".toList = ['.'] := rfl
      simp only [SqlPiece.render, SqlLex.render, quoteIdent, String.toList_append, String.toList_ofList,
        hdot, List.append_assoc, List.cons_append, List.nil_append, lexOne]
      have hstep1 := unquoteIdentChars_quoteIdentChars a.toList
        ('.' :: '"' :: (quoteIdentChars c.toList ++ rest)) (by simp)
      rw [hstep1]
      have hstep2 := unquoteIdentChars_quoteIdentChars c.toList rest (boundary_not_quote hb')
      simp only [hstep2, String.ofList_toList, hv.1, hv.2, Bool.and_self, ↓reduceIte]

private theorem piece_render_head_not_space (p : SqlPiece) :
    (p.render.toList).head? ≠ some ' ' := by
  cases p with
  | slot _ => simp [SqlPiece.render, natToString]
  | lex l =>
    cases l with
    | sym s => cases s <;> decide
    | kw k => cases k <;> decide
    | ident _ => simp [SqlPiece.render, SqlLex.render, quoteIdent]
    | qcol _ _ => simp [SqlPiece.render, SqlLex.render, quoteIdent]
    | nat n =>
      have hall := natToChars_all_digit n
      have hne := natToChars_nonempty n
      cases hn : natToChars n with
      | nil => exact absurd hn hne
      | cons c cs =>
        rw [hn] at hall
        simp only [List.all_cons, Bool.and_eq_true] at hall
        have hc : isAsciiDigit c = true := hall.1
        simp only [SqlPiece.render, SqlLex.render, natToString, String.toList_ofList, hn, List.head?_cons]
        intro heq
        cases heq
        cases hc

private theorem piece_render_nonempty (p : SqlPiece) :
    p.render.toList ≠ [] := by
  cases p with
  | slot _ => simp [SqlPiece.render, natToString]
  | lex l =>
    cases l with
    | sym s => cases s <;> decide
    | kw k => cases k <;> decide
    | ident _ => simp [SqlPiece.render, SqlLex.render, quoteIdent]
    | qcol _ _ => simp [SqlPiece.render, SqlLex.render, quoteIdent]
    | nat n => simpa [SqlPiece.render, SqlLex.render, natToString] using natToChars_nonempty n

private theorem skipSpaces_of_head_ne_space {cs : List Char} (h : cs.head? ≠ some ' ') :
    skipSpaces cs = cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    have hne : c ≠ ' ' := fun heq => h (by simp [heq])
    unfold skipSpaces
    split
    · next h' => cases h'; exact absurd rfl hne
    · rfl

private theorem renderPieces_head_not_space (p : SqlPiece) (ps : List SqlPiece) :
    (renderPieces (p :: ps)).toList.head? ≠ some ' ' := by
  cases ps with
  | nil => exact piece_render_head_not_space p
  | cons q rest =>
    simp only [renderPieces, String.toList_append]
    cases hp : p.render.toList with
    | nil => exact absurd hp (piece_render_nonempty p)
    | cons c cs =>
      have hne := piece_render_head_not_space p
      rw [hp] at hne
      simpa using hne

private theorem lexCharsAux_step (f : Nat) (cs : List Char)
    (hne : cs ≠ []) (hskip : skipSpaces cs = cs) :
    lexCharsAux (f + 1) cs =
      match lexOne cs with
      | none => none
      | some (p, rem) =>
        match lexCharsAux f rem with
        | none => none
        | some ps => some (p :: ps) := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c rest =>
    simp only [lexCharsAux, hskip]
    rfl

private theorem lexCharsAux_renderPieces (ps : List SqlPiece) (fuel : Nat)
    (hfuel : ps.length ≤ fuel) (hv : validPieces ps = true) :
    lexCharsAux fuel (renderPieces ps).toList = some ps := by
  induction ps generalizing fuel with
  | nil =>
    cases fuel <;> rfl
  | cons p rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      simp only [validPieces, List.all_cons, Bool.and_eq_true] at hv
      have hskip : skipSpaces (renderPieces (p :: rest)).toList = (renderPieces (p :: rest)).toList :=
        skipSpaces_of_head_ne_space (renderPieces_head_not_space p rest)
      have hneFull : (renderPieces (p :: rest)).toList ≠ [] := by
        cases rest with
        | nil => exact piece_render_nonempty p
        | cons q qs =>
          simp only [renderPieces, String.toList_append]
          intro h
          have := List.append_eq_nil_iff.mp h
          exact piece_render_nonempty p (List.append_eq_nil_iff.mp this.1).1
      rw [lexCharsAux_step f (renderPieces (p :: rest)).toList hneFull hskip]
      cases rest with
      | nil =>
        have hlex : lexOne p.render.toList = some (p, []) := by
          simpa using lexOne_render p [] hv.1 (Or.inr trivial)
        simp only [renderPieces, hlex]
        have hnil : lexCharsAux f [] = some [] := by cases f <;> rfl
        simp [hnil]
      | cons q qs =>
        simp only [renderPieces, String.toList_append, List.append_assoc]
        cases hsp : needsSpace p q with
        | true =>
          have hspStr : " ".toList = [' '] := rfl
          simp only [↓reduceIte, hspStr, List.singleton_append]
          rw [lexOne_render p (' ' :: (renderPieces (q :: qs)).toList) hv.1 (Or.inr (Or.inl rfl))]
          dsimp only
          have ih' := ih f (by simp at hfuel; omega) hv.2
          have hstep : lexCharsAux f (' ' :: (renderPieces (q :: qs)).toList) =
              lexCharsAux f (renderPieces (q :: qs)).toList := by
            cases f <;> simp [lexCharsAux, skipSpaces]
          rw [hstep, ih']
        | false =>
          have hempStr : "".toList = [] := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, hempStr, List.nil_append]
          have hbound : p = .lex (.sym .lparen) ∨ isBoundaryNext (renderPieces (q :: qs)).toList := by
            unfold needsSpace at hsp
            split at hsp
            · exact Or.inl rfl
            · right
              cases qs <;> simp [renderPieces, SqlPiece.render, SqlLex.render, Sym.render, isBoundaryNext]
            · right
              cases qs <;> simp [renderPieces, SqlPiece.render, SqlLex.render, Sym.render, isBoundaryNext]
            · cases hsp
          rw [lexOne_render p (renderPieces (q :: qs)).toList hv.1 hbound]
          have ih' := ih f (by simp at hfuel; omega) hv.2
          simp [ih']

private theorem renderPieces_length_ge (ps : List SqlPiece) :
    ps.length ≤ (renderPieces ps).toList.length := by
  induction ps with
  | nil => simp [renderPieces]
  | cons p rest ih =>
    cases rest with
    | nil =>
      have hne := piece_render_nonempty p
      cases h : p.render.toList with
      | nil => exact absurd h hne
      | cons _ _ => simp [renderPieces, h]
    | cons q qs =>
      have hne := piece_render_nonempty p
      have hpos : 1 ≤ p.render.toList.length := by
        cases h : p.render.toList with
        | nil => exact absurd h hne
        | cons _ _ => simp
      simp only [renderPieces, String.toList_append, List.length_append, List.length_cons] at ih ⊢
      omega

/-- Lexical round-trip theorem: every valid piece stream survives rendering and independent lexing intact. -/
theorem lexPieces_renderPieces (ps : List SqlPiece) (hv : validPieces ps = true) :
    lexPieces (renderPieces ps) = some ps := by
  unfold lexPieces
  exact lexCharsAux_renderPieces ps (renderPieces ps).toList.length (renderPieces_length_ge ps) hv

/-- Corollary: `renderPieces` is injective on valid piece lists. -/
theorem renderPieces_injective {a b : List SqlPiece}
    (ha : validPieces a = true) (hb : validPieces b = true)
    (heq : renderPieces a = renderPieces b) : a = b := by
  have h1 := lexPieces_renderPieces a ha
  have h2 := lexPieces_renderPieces b hb
  rw [heq] at h1
  rw [h1] at h2
  cases h2
  rfl

/-- No valid rendered piece contains a NUL byte (`\x00`). -/
theorem validPiece_render_no_nul (p : SqlPiece) (hv : validPiece p = true) :
    !(p.render.toList.contains (Char.ofNat 0)) := by
  cases p with
  | slot idx =>
    have hall := natToChars_all_digit idx
    have hno : !(natToChars idx).contains (Char.ofNat 0) := by
      cases hc : (natToChars idx).contains (Char.ofNat 0)
      · rfl
      · exfalso
        have hm := List.contains_iff_mem.mp hc
        have hd := List.all_eq_true.mp hall (Char.ofNat 0) hm
        cases hd
    simp only [SqlPiece.render, natToString, String.toList_append, String.toList_ofList,
      List.contains_append, Bool.not_or, Bool.and_eq_true]
    exact ⟨by decide, hno⟩
  | lex l =>
    cases l with
    | sym s => cases s <;> decide
    | kw k => cases k <;> decide
    | nat n =>
      have hall := natToChars_all_digit n
      simp only [SqlPiece.render, SqlLex.render, natToString, String.toList_ofList]
      cases hc : (natToChars n).contains (Char.ofNat 0)
      · rfl
      · exfalso
        have hm := List.contains_iff_mem.mp hc
        have hd := List.all_eq_true.mp hall (Char.ofNat 0) hm
        cases hd
    | ident name =>
      have hvn : validIdent name = true := by simpa [validPiece] using hv
      have hno : !name.toList.contains (Char.ofNat 0) := by
        have hmem : Char.ofNat 0 ∉ name.toList := ((validIdent_iff name).mp hvn).2
        cases hc : name.toList.contains (Char.ofNat 0)
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hmem
      have hq := quoteIdentChars_no_nul name.toList hno
      simp only [SqlPiece.render, SqlLex.render, quoteIdent, String.toList_ofList,
        List.contains_cons, Bool.not_or, Bool.and_eq_true]
      exact ⟨by decide, hq⟩
    | qcol a c =>
      simp only [validPiece, Bool.and_eq_true] at hv
      have hnoA : !a.toList.contains (Char.ofNat 0) := by
        have hmem := ((validIdent_iff a).mp hv.1).2
        cases hc : a.toList.contains (Char.ofNat 0)
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hmem
      have hnoC : !c.toList.contains (Char.ofNat 0) := by
        have hmem := ((validIdent_iff c).mp hv.2).2
        cases hc : c.toList.contains (Char.ofNat 0)
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hmem
      have hqA := quoteIdentChars_no_nul a.toList hnoA
      have hqC := quoteIdentChars_no_nul c.toList hnoC
      simp only [SqlPiece.render, SqlLex.render, quoteIdent, String.toList_append,
        String.toList_ofList, List.contains_append, List.contains_cons, Bool.not_or,
        Bool.and_eq_true]
      exact ⟨⟨⟨by decide, hqA⟩, by decide⟩, ⟨by decide, hqC⟩⟩

/-- Rendered SQL from valid pieces never contains a NUL byte (`\x00`). -/
theorem renderPieces_no_nul (ps : List SqlPiece) (hv : validPieces ps = true) :
    !((renderPieces ps).toList.contains (Char.ofNat 0)) := by
  induction ps with
  | nil => decide
  | cons p rest ih =>
    simp only [validPieces, List.all_cons, Bool.and_eq_true] at hv
    cases rest with
    | nil => exact validPiece_render_no_nul p hv.1
    | cons q qs =>
      have hp := validPiece_render_no_nul p hv.1
      have hrest := ih hv.2
      simp only [renderPieces, String.toList_append, List.contains_append, Bool.not_or,
        Bool.and_eq_true]
      refine ⟨⟨hp, ?_⟩, hrest⟩
      split <;> decide

end Leanquill
