import Leanquill.Types

namespace Leanquill

/-- Check whether an identifier is non-empty and free of NUL bytes. -/
def validIdent (s : String) : Bool :=
  s != "" && !s.toList.contains (Char.ofNat 0)

theorem validIdent_iff (s : String) :
    validIdent s = true ↔ s ≠ "" ∧ Char.ofNat 0 ∉ s.toList := by
  simp [validIdent]

/-- Check whether a list of strings has no duplicate entries. -/
def uniqueNames : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && uniqueNames xs

theorem uniqueNames_iff_nodup (xs : List String) :
    uniqueNames xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [uniqueNames]
  | cons x xs ih =>
    simp only [uniqueNames, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
    constructor
    · intro ⟨hnot, hnd⟩
      refine ⟨?_, hnd⟩
      intro hmem
      have : xs.contains x = true := List.contains_iff_mem.mpr hmem
      rw [this] at hnot
      cases hnot
    · intro ⟨hnot, hnd⟩
      refine ⟨?_, hnd⟩
      cases hc : xs.contains x
      · rfl
      · exfalso
        exact hnot (List.contains_iff_mem.mp hc)

/-- Check whether a table schema is non-empty, has valid identifiers, and has unique column names. -/
def validSchema (s : Schema) : Bool :=
  !s.isEmpty && s.all (fun c => validIdent c.name) && uniqueNames (s.map (·.name))

/-- Look up a column's `SqlType` by name in a `Schema`. -/
def Schema.lookupType : Schema → String → Option SqlType
  | [], _ => none
  | c :: cs, n => if c.name == n then some c.sqlType else Schema.lookupType cs n

theorem Schema.lookupType_of_mem_nodup {s : Schema} {c : ColumnDef}
    (hnd : (s.map (·.name)).Nodup) (hmem : c ∈ s) :
    Schema.lookupType s c.name = some c.sqlType := by
  induction s with
  | nil => cases hmem
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnot, hnd'⟩
    simp only [Schema.lookupType]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp
    · have hne : d.name ≠ c.name := by
        intro heq
        apply hnot
        rw [heq]
        exact List.mem_map_of_mem htail
      have hbeq : (d.name == c.name) = false := beq_false_of_ne hne
      rw [hbeq]
      exact ih hnd' htail

/-- Look up a qualified column `(alias, colName)` in a `Scope`, applying LEFT JOIN nullability. -/
def Scope.lookupCol : Scope → String → String → Option SqlType
  | [], _, _ => none
  | (a, isNull, s) :: rest, alias, colName =>
    if a == alias then
      (Schema.lookupType s colName).map (fun t => ⟨t.prim, isNull || t.nullable⟩)
    else
      Scope.lookupCol rest alias colName

/-- Check that an alias is not already present in a `Scope`. -/
def Scope.fresh (sc : Scope) (alias : String) : Bool :=
  !(sc.map (·.1)).contains alias

/-- Check that every alias in a `Scope` is unique and every schema has unique column names. -/
def Scope.wellFormed (sc : Scope) : Bool :=
  uniqueNames (sc.map (·.1)) && sc.all (fun e => validIdent e.1 && validSchema e.2.2)

theorem Scope.lookupCol_of_mem_nodup {sc : Scope} {alias colName : String}
    {isNull : Bool} {s : Schema} {c : ColumnDef}
    (hndSc : (sc.map (·.1)).Nodup)
    (hmemSc : (alias, isNull, s) ∈ sc)
    (hndS : (s.map (·.name)).Nodup)
    (hmemS : c ∈ s) :
    Scope.lookupCol sc alias colName =
      if c.name = colName then some ⟨c.sqlType.prim, isNull || c.sqlType.nullable⟩ else Scope.lookupCol sc alias colName := by
  split
  · next heq =>
    subst heq
    induction sc with
    | nil => cases hmemSc
    | cons entry rest ih =>
      rcases entry with ⟨a', l', s'⟩
      simp only [List.map_cons, List.nodup_cons] at hndSc
      rcases hndSc with ⟨hnot, hndRest⟩
      simp only [Scope.lookupCol]
      rcases List.mem_cons.mp hmemSc with hhead | htail
      · cases hhead
        simp [Schema.lookupType_of_mem_nodup hndS hmemS]
      · have hne : a' ≠ alias := by
          intro h
          apply hnot
          rw [h]
          exact List.mem_map_of_mem htail
        have hbeq : (a' == alias) = false := beq_false_of_ne hne
        rw [hbeq]
        exact ih hndRest htail
  · rfl

theorem Scope.lookupCol_eq_of_mem_nodup {sc : Scope} {alias : String}
    {isNull : Bool} {s : Schema} {c : ColumnDef}
    (hndSc : (sc.map (·.1)).Nodup)
    (hmemSc : (alias, isNull, s) ∈ sc)
    (hndS : (s.map (·.name)).Nodup)
    (hmemS : c ∈ s) :
    Scope.lookupCol sc alias c.name = some ⟨c.sqlType.prim, isNull || c.sqlType.nullable⟩ := by
  have h := Scope.lookupCol_of_mem_nodup (colName := c.name) hndSc hmemSc hndS hmemS
  simpa using h

/-- Typeclass proof that column `name` exists in `Schema` `s` with type `⟨p, nb⟩`. -/
class HasCol (s : Schema) (name : String) (p : outParam SqlPrim) (nb : outParam Bool) : Prop where
  mem : ∃ c, c ∈ s ∧ c.name = name ∧ c.sqlType = ⟨p, nb⟩

instance (priority := high) {n : String} {p : SqlPrim} {nb : Bool} {ct : ColumnConstraint} {s : Schema} :
    HasCol (⟨n, ⟨p, nb⟩, ct⟩ :: s) n p nb where
  mem := ⟨⟨n, ⟨p, nb⟩, ct⟩, List.mem_cons_self, rfl, rfl⟩

instance {n : String} {d : ColumnDef} {p : SqlPrim} {nb : Bool} {s : Schema} [h : HasCol s n p nb] :
    HasCol (d :: s) n p nb where
  mem :=
    let ⟨c, hm, hn, ht⟩ := h.mem
    ⟨c, List.mem_cons_of_mem _ hm, hn, ht⟩

/-- Typeclass proof that qualified column `(alias, name)` exists in `Scope` `sc` with type `t`.
`LEFT JOIN` entries (`isNull = true`) automatically lift column nullability to `true`. -/
class HasScopedCol (sc : Scope) (alias name : String) (t : outParam SqlType) : Prop where
  mem : ∃ isNull s, (alias, isNull, s) ∈ sc ∧
    ∃ c, c ∈ s ∧ c.name = name ∧ t = ⟨c.sqlType.prim, isNull || c.sqlType.nullable⟩

instance (priority := high) {a n : String} {p : SqlPrim} {nb : Bool} {s : Schema} {sc : Scope}
    [h : HasCol s n p nb] :
    HasScopedCol ((a, false, s) :: sc) a n ⟨p, nb⟩ where
  mem :=
    let ⟨c, hm, hn, ht⟩ := h.mem
    ⟨false, s, List.mem_cons_self, c, hm, hn, by simp [ht]⟩

instance (priority := high) {a n : String} {p : SqlPrim} {nb : Bool} {s : Schema} {sc : Scope}
    [h : HasCol s n p nb] :
    HasScopedCol ((a, true, s) :: sc) a n ⟨p, true⟩ where
  mem :=
    let ⟨c, hm, hn, ht⟩ := h.mem
    ⟨true, s, List.mem_cons_self, c, hm, hn, by simp [ht]⟩

instance {a a' n : String} {l : Bool} {t : SqlType} {s : Schema} {sc : Scope}
    [h : HasScopedCol sc a n t] :
    HasScopedCol ((a', l, s) :: sc) a n t where
  mem :=
    let ⟨isNull, s0, hmSc, c, hmS, hn, ht⟩ := h.mem
    ⟨isNull, s0, List.mem_cons_of_mem _ hmSc, c, hmS, hn, ht⟩

theorem HasScopedCol.lookup_eq {sc : Scope} {a n : String} {t : SqlType}
    (h : HasScopedCol sc a n t) (hwf : Scope.wellFormed sc = true) :
    Scope.lookupCol sc a n = some t := by
  rcases h.mem with ⟨isNull, s, hmSc, c, hmS, hn, ht⟩
  simp only [Scope.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwf
  rcases hwf with ⟨huniq, hall⟩
  have hndSc : (sc.map (·.1)).Nodup := (uniqueNames_iff_nodup _).mp huniq
  have hentry := hall (a, isNull, s) hmSc
  simp only [Bool.and_eq_true, validSchema] at hentry
  have hndS : (s.map (·.name)).Nodup := (uniqueNames_iff_nodup _).mp hentry.2.2
  rw [← hn, ht]
  exact Scope.lookupCol_eq_of_mem_nodup hndSc hmSc hndS hmS

/-- Phantom typed handle for a declared SQL table, carrying validity proofs. -/
structure Table (name : String) (schema : Schema) : Type where
  validName : validIdent name = true := by decide
  validCols : validSchema schema = true := by decide

end Leanquill
