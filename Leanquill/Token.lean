import Leanquill.Raw

namespace Leanquill

/-- SQLite maximum bound parameter count (`SQLITE_MAX_VARIABLE_NUMBER` default = 32766). -/
def maxSqliteParams : Nat := 32766

/-- PostgreSQL maximum bound parameter count (16-bit parameter count in the wire protocol). -/
def maxPostgresParams : Nat := 65535

/-- Target SQL dialect. DML and `SELECT` tokens are shared; dialects differ in parameter
placeholders, `CREATE TABLE` column types, the `STRICT` suffix, and the parameter limit. -/
inductive Dialect where
  | sqlite
  | postgres
  deriving DecidableEq, Repr, Inhabited

namespace Dialect

/-- Character introducing a numbered parameter placeholder (`?1` or `$1`). -/
def placeholder : Dialect → Char
  | .sqlite => '?'
  | .postgres => '$'

/-- Maximum number of bound parameters accepted in one statement. -/
def maxParams : Dialect → Nat
  | .sqlite => maxSqliteParams
  | .postgres => maxPostgresParams

end Dialect

/-- SQL keywords emitted by the compiler. All are distinct uppercase ASCII words. -/
inductive Kw where
  | select
  | from
  | as
  | inner
  | left
  | join
  | on
  | where
  | order
  | by
  | asc
  | desc
  | limit
  | offset
  | insert
  | into
  | values
  | conflict
  | do
  | nothing
  | update
  | set
  | returning
  | delete
  | create
  | table
  | if
  | not
  | exists
  | strict
  | primary
  | key
  | unique
  | null
  | integer
  | text
  | is
  | and
  | or
  | in
  | like
  | coalesce
  | true
  | false
  | group
  | having
  | count
  | sum
  | min
  | max
  | alter
  | add
  | column
  | drop
  | bigint
  | boolean
  | references
  | cascade
  | restrict
  | index
  | rename
  | to
  deriving DecidableEq, Repr, Inhabited

def Kw.render : Kw → String
  | .select => "SELECT"
  | .from => "FROM"
  | .as => "AS"
  | .inner => "INNER"
  | .left => "LEFT"
  | .join => "JOIN"
  | .on => "ON"
  | .where => "WHERE"
  | .order => "ORDER"
  | .by => "BY"
  | .asc => "ASC"
  | .desc => "DESC"
  | .limit => "LIMIT"
  | .offset => "OFFSET"
  | .insert => "INSERT"
  | .into => "INTO"
  | .values => "VALUES"
  | .conflict => "CONFLICT"
  | .do => "DO"
  | .nothing => "NOTHING"
  | .update => "UPDATE"
  | .set => "SET"
  | .returning => "RETURNING"
  | .delete => "DELETE"
  | .create => "CREATE"
  | .table => "TABLE"
  | .if => "IF"
  | .not => "NOT"
  | .exists => "EXISTS"
  | .strict => "STRICT"
  | .primary => "PRIMARY"
  | .key => "KEY"
  | .unique => "UNIQUE"
  | .null => "NULL"
  | .integer => "INTEGER"
  | .text => "TEXT"
  | .is => "IS"
  | .and => "AND"
  | .or => "OR"
  | .in => "IN"
  | .like => "LIKE"
  | .coalesce => "COALESCE"
  | .true => "TRUE"
  | .false => "FALSE"
  | .group => "GROUP"
  | .having => "HAVING"
  | .count => "COUNT"
  | .sum => "SUM"
  | .min => "MIN"
  | .max => "MAX"
  | .alter => "ALTER"
  | .add => "ADD"
  | .column => "COLUMN"
  | .drop => "DROP"
  | .bigint => "BIGINT"
  | .boolean => "BOOLEAN"
  | .references => "REFERENCES"
  | .cascade => "CASCADE"
  | .restrict => "RESTRICT"
  | .index => "INDEX"
  | .rename => "RENAME"
  | .to => "TO"

def Kw.parse? (s : String) : Option Kw :=
  match s.toList with
  | 'A' :: rest =>
    match rest with
    | ['S'] => some .as
    | ['S', 'C'] => some .asc
    | ['N', 'D'] => some .and
    | ['L', 'T', 'E', 'R'] => some .alter
    | ['D', 'D'] => some .add
    | _ => none
  | 'B' :: rest =>
    match rest with
    | ['Y'] => some .by
    | ['I', 'G', 'I', 'N', 'T'] => some .bigint
    | ['O', 'O', 'L', 'E', 'A', 'N'] => some .boolean
    | _ => none
  | 'C' :: rest =>
    match rest with
    | ['O', 'N', 'F', 'L', 'I', 'C', 'T'] => some .conflict
    | ['R', 'E', 'A', 'T', 'E'] => some .create
    | ['O', 'A', 'L', 'E', 'S', 'C', 'E'] => some .coalesce
    | ['O', 'U', 'N', 'T'] => some .count
    | ['O', 'L', 'U', 'M', 'N'] => some .column
    | ['A', 'S', 'C', 'A', 'D', 'E'] => some .cascade
    | _ => none
  | 'D' :: rest =>
    match rest with
    | ['E', 'S', 'C'] => some .desc
    | ['O'] => some .do
    | ['E', 'L', 'E', 'T', 'E'] => some .delete
    | ['R', 'O', 'P'] => some .drop
    | _ => none
  | 'E' :: ['X', 'I', 'S', 'T', 'S'] => some .exists
  | 'F' :: rest =>
    match rest with
    | ['R', 'O', 'M'] => some .from
    | ['A', 'L', 'S', 'E'] => some .false
    | _ => none
  | 'G' :: ['R', 'O', 'U', 'P'] => some .group
  | 'H' :: ['A', 'V', 'I', 'N', 'G'] => some .having
  | 'I' :: rest =>
    match rest with
    | ['N', 'N', 'E', 'R'] => some .inner
    | ['N', 'S', 'E', 'R', 'T'] => some .insert
    | ['N', 'T', 'O'] => some .into
    | ['F'] => some .if
    | ['N', 'T', 'E', 'G', 'E', 'R'] => some .integer
    | ['S'] => some .is
    | ['N'] => some .in
    | ['N', 'D', 'E', 'X'] => some .index
    | _ => none
  | 'J' :: ['O', 'I', 'N'] => some .join
  | 'K' :: ['E', 'Y'] => some .key
  | 'L' :: rest =>
    match rest with
    | ['E', 'F', 'T'] => some .left
    | ['I', 'M', 'I', 'T'] => some .limit
    | ['I', 'K', 'E'] => some .like
    | _ => none
  | 'M' :: rest =>
    match rest with
    | ['I', 'N'] => some .min
    | ['A', 'X'] => some .max
    | _ => none
  | 'N' :: rest =>
    match rest with
    | ['O', 'T', 'H', 'I', 'N', 'G'] => some .nothing
    | ['O', 'T'] => some .not
    | ['U', 'L', 'L'] => some .null
    | _ => none
  | 'O' :: rest =>
    match rest with
    | ['N'] => some .on
    | ['R', 'D', 'E', 'R'] => some .order
    | ['F', 'F', 'S', 'E', 'T'] => some .offset
    | ['R'] => some .or
    | _ => none
  | 'P' :: ['R', 'I', 'M', 'A', 'R', 'Y'] => some .primary
  | 'R' :: rest =>
    match rest with
    | ['E', 'T', 'U', 'R', 'N', 'I', 'N', 'G'] => some .returning
    | ['E', 'F', 'E', 'R', 'E', 'N', 'C', 'E', 'S'] => some .references
    | ['E', 'S', 'T', 'R', 'I', 'C', 'T'] => some .restrict
    | ['E', 'N', 'A', 'M', 'E'] => some .rename
    | _ => none
  | 'S' :: rest =>
    match rest with
    | ['E', 'L', 'E', 'C', 'T'] => some .select
    | ['E', 'T'] => some .set
    | ['T', 'R', 'I', 'C', 'T'] => some .strict
    | ['U', 'M'] => some .sum
    | _ => none
  | 'T' :: rest =>
    match rest with
    | ['A', 'B', 'L', 'E'] => some .table
    | ['E', 'X', 'T'] => some .text
    | ['R', 'U', 'E'] => some .true
    | ['O'] => some .to
    | _ => none
  | 'U' :: rest =>
    match rest with
    | ['P', 'D', 'A', 'T', 'E'] => some .update
    | ['N', 'I', 'Q', 'U', 'E'] => some .unique
    | _ => none
  | 'V' :: ['A', 'L', 'U', 'E', 'S'] => some .values
  | 'W' :: ['H', 'E', 'R', 'E'] => some .where
  | _ => none

theorem Kw.parse?_render (k : Kw) : Kw.parse? k.render = some k := by
  cases k <;> rfl

/-- Punctuation and operator symbols (no standalone dot; dots only appear inside `qcol`). -/
inductive Sym where
  | lparen
  | rparen
  | comma
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  | plus
  | minus
  | star
  deriving DecidableEq, Repr, Inhabited

def Sym.render : Sym → String
  | .lparen => "("
  | .rparen => ")"
  | .comma => ","
  | .eq => "="
  | .ne => "<>"
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .plus => "+"
  | .minus => "-"
  | .star => "*"

/-- Non-parameter SQL lexical items. -/
inductive SqlLex where
  | kw (k : Kw)
  | sym (s : Sym)
  | ident (name : String)
  | qcol (tableAlias colName : String)
  | nat (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Token stream separating SQL structure (`lex`) from bound user values (`param`). -/
inductive SqlToken where
  | lex (l : SqlLex)
  | param (p : TypedParam)
  deriving DecidableEq, Repr, Inhabited

/-- Slot-assigned fragment stream: every parameter becomes a 1-based numbered slot. -/
inductive SqlPiece where
  | lex (l : SqlLex)
  | slot (index : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Compiled SQL statement paired with its static-typed bound parameter list. -/
structure CompiledSql where
  sql : String
  params : List TypedParam
  deriving DecidableEq, Repr

/-! ## Double-quoted SQL identifier escaping and lexer inverse -/

def quoteIdentChars : List Char → List Char
  | [] => ['"']
  | c :: rest =>
    if c == '"' then '"' :: '"' :: quoteIdentChars rest
    else c :: quoteIdentChars rest

def quoteIdent (s : String) : String :=
  String.ofList ('"' :: quoteIdentChars s.toList)

def unquoteIdentChars : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if c == '"' then
      match rest with
      | c2 :: rest2 =>
        if c2 == '"' then
          match unquoteIdentChars rest2 with
          | some (cs, rem) => some ('"' :: cs, rem)
          | none => none
        else
          some ([], c2 :: rest2)
      | [] => some ([], [])
    else
      match unquoteIdentChars rest with
      | some (cs, rem) => some (c :: cs, rem)
      | none => none

def unquoteIdent (cs : List Char) : Option (String × List Char) :=
  match cs with
  | c :: rest =>
    if c == '"' then
      match unquoteIdentChars rest with
      | some (identChars, rem) => some (String.ofList identChars, rem)
      | none => none
    else none
  | [] => none

theorem unquoteIdentChars_quoteIdentChars (cs rest : List Char)
    (hnext : rest.head? ≠ some '"') :
    unquoteIdentChars (quoteIdentChars cs ++ rest) = some (cs, rest) := by
  induction cs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      have hne : (r == '"') = false := beq_false_of_ne (fun h => hnext (by simp [h]))
      simp [quoteIdentChars, unquoteIdentChars, hne]
  | cons c tail ih =>
    by_cases hc : c = '"'
    · subst hc
      simp [quoteIdentChars, unquoteIdentChars, ih]
    · have hne : (c == '"') = false := beq_false_of_ne hc
      simp only [quoteIdentChars, hne, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      unfold unquoteIdentChars
      simp [hne, ih]

theorem unquoteIdent_quoteIdent (s : String) (rest : List Char)
    (hnext : rest.head? ≠ some '"') :
    unquoteIdent ((quoteIdent s).toList ++ rest) = some (s, rest) := by
  simp only [quoteIdent, String.toList_ofList, List.cons_append, unquoteIdent, beq_self_eq_true,
    ↓reduceIte]
  rw [unquoteIdentChars_quoteIdentChars s.toList rest hnext]
  simp

theorem quoteIdent_injective {a b : String} (h : quoteIdent a = quoteIdent b) : a = b := by
  have h1 := unquoteIdent_quoteIdent a [] (by simp)
  have h2 := unquoteIdent_quoteIdent b [] (by simp)
  rw [h] at h1
  rw [h1] at h2
  cases h2
  rfl

theorem quoteIdentChars_no_nul (cs : List Char) (h : !cs.contains (Char.ofNat 0)) :
    !(quoteIdentChars cs).contains (Char.ofNat 0) := by
  induction cs with
  | nil => decide
  | cons c rest ih =>
    simp only [List.contains_cons, Bool.not_or, Bool.and_eq_true] at h
    rcases h with ⟨hneq, hrest⟩
    have ih' := ih hrest
    by_cases hc : c = '"'
    · subst hc
      simp only [quoteIdentChars, beq_self_eq_true, ↓reduceIte, List.contains_cons, Bool.not_or,
        Bool.and_eq_true]
      exact ⟨by decide, by decide, ih'⟩
    · have hne : (c == '"') = false := beq_false_of_ne hc
      simp only [quoteIdentChars, hne, Bool.false_eq_true, ↓reduceIte, List.contains_cons,
        Bool.not_or, Bool.and_eq_true]
      exact ⟨hneq, ih'⟩

/-! ## Decimal digit formatting and parsing with kernel round-trip -/

def isAsciiUpper : Char → Bool
  | 'A' | 'B' | 'C' | 'D' | 'E' | 'F' | 'G' | 'H' | 'I' | 'J' | 'K' | 'L' | 'M'
  | 'N' | 'O' | 'P' | 'Q' | 'R' | 'S' | 'T' | 'U' | 'V' | 'W' | 'X' | 'Y' | 'Z' => true
  | _ => false

def isAsciiDigit : Char → Bool
  | '0' | '1' | '2' | '3' | '4' | '5' | '6' | '7' | '8' | '9' => true
  | _ => false

def digitChar : Nat → Char
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | _ => '9'

def digitVal : Char → Nat
  | '0' => 0
  | '1' => 1
  | '2' => 2
  | '3' => 3
  | '4' => 4
  | '5' => 5
  | '6' => 6
  | '7' => 7
  | '8' => 8
  | '9' => 9
  | _ => 0

def natToCharsFuel : Nat → Nat → List Char → List Char
  | 0, n, acc => digitChar (n % 10) :: acc
  | fuel + 1, n, acc =>
    if n < 10 then
      digitChar n :: acc
    else
      natToCharsFuel fuel (n / 10) (digitChar (n % 10) :: acc)

def natToChars (n : Nat) : List Char :=
  natToCharsFuel n n []

def natToString (n : Nat) : String :=
  String.ofList (natToChars n)

def evalDigits : Nat → List Char → Nat
  | acc, [] => acc
  | acc, c :: cs => evalDigits (acc * 10 + digitVal c) cs

theorem digitVal_digitChar {d : Nat} (h : d < 10) : digitVal (digitChar d) = d := by
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl

theorem digitChar_isAsciiDigit {d : Nat} (h : d < 10) : isAsciiDigit (digitChar d) = true := by
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl

theorem natToCharsFuel_nonempty (fuel n : Nat) (acc : List Char) :
    natToCharsFuel fuel n acc ≠ [] := by
  induction fuel generalizing n acc with
  | zero => simp [natToCharsFuel]
  | succ f ih =>
    unfold natToCharsFuel
    split
    · simp
    · exact ih (n / 10) _

theorem natToChars_nonempty (n : Nat) : natToChars n ≠ [] :=
  natToCharsFuel_nonempty n n []

theorem natToCharsFuel_all_digit (fuel n : Nat) (acc : List Char)
    (hacc : acc.all isAsciiDigit = true) :
    (natToCharsFuel fuel n acc).all isAsciiDigit = true := by
  induction fuel generalizing n acc with
  | zero =>
    simp [natToCharsFuel, digitChar_isAsciiDigit (Nat.mod_lt n (by omega)), hacc]
  | succ f ih =>
    unfold natToCharsFuel
    split
    · next h => simp [digitChar_isAsciiDigit h, hacc]
    · next h =>
      exact ih (n / 10) _ (by simp [digitChar_isAsciiDigit (Nat.mod_lt n (by omega)), hacc])

theorem natToChars_all_digit (n : Nat) : (natToChars n).all isAsciiDigit = true :=
  natToCharsFuel_all_digit n n [] (by rfl)

theorem evalDigits_natToCharsFuel (fuel n : Nat) (ds : List Char) (hfuel : n ≤ fuel) :
    evalDigits 0 (natToCharsFuel fuel n ds) = evalDigits n ds := by
  induction fuel generalizing n ds with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    rfl
  | succ f ih =>
    unfold natToCharsFuel
    split
    · next h =>
      simp only [evalDigits, digitVal_digitChar h, Nat.zero_mul, Nat.zero_add]
    · next h =>
      have hdiv_le : n / 10 ≤ f := by omega
      rw [ih (n / 10) (digitChar (n % 10) :: ds) hdiv_le]
      simp only [evalDigits, digitVal_digitChar (Nat.mod_lt n (by omega))]
      have hdiv : n / 10 * 10 + n % 10 = n := by omega
      rw [hdiv]

theorem evalDigits_natToChars (n : Nat) : evalDigits 0 (natToChars n) = n :=
  evalDigits_natToCharsFuel n n [] (Nat.le_refl n)

def takeWhileSplit (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if p c then
      let (ys, rest) := takeWhileSplit p cs
      (c :: ys, rest)
    else
      ([], c :: cs)

theorem takeWhileSplit_append (p : Char → Bool) (xs rest : List Char)
    (hxs : xs.all p = true)
    (hnext : ∀ c, rest.head? = some c → p c = false) :
    takeWhileSplit p (xs ++ rest) = (xs, rest) := by
  induction xs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      have hp : p r = false := hnext r rfl
      simp [takeWhileSplit, hp]
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hxs
    simp only [List.cons_append, takeWhileSplit, hxs.1, ↓reduceIte]
    rw [ih hxs.2]

/-! ## Piece rendering and lexical round-trip -/

def SqlLex.render : SqlLex → String
  | .kw k => k.render
  | .sym s => s.render
  | .ident name => quoteIdent name
  | .qcol a c => quoteIdent a ++ "." ++ quoteIdent c
  | .nat n => natToString n

/-- Render one piece, numbering parameter slots as `?n` (SQLite) or `$n` (PostgreSQL). -/
def SqlPiece.renderWith (d : Dialect) : SqlPiece → String
  | .lex l => l.render
  | .slot idx => String.ofList (d.placeholder :: natToChars idx)

def SqlPiece.render : SqlPiece → String :=
  SqlPiece.renderWith .sqlite

/-- Whether a separating space goes between two pieces. Aggregate function names attach
directly to their opening parenthesis (`COUNT(*)`). -/
def needsSpace (p q : SqlPiece) : Bool :=
  match p, q with
  | .lex (.kw .count), .lex (.sym .lparen) => false
  | .lex (.kw .sum), .lex (.sym .lparen) => false
  | .lex (.kw .min), .lex (.sym .lparen) => false
  | .lex (.kw .max), .lex (.sym .lparen) => false
  | .lex (.sym .lparen), _ => false
  | _, .lex (.sym .rparen) => false
  | _, .lex (.sym .comma) => false
  | _, _ => true

/-- Render a piece list to SQL text for the given dialect. -/
def renderPiecesWith (d : Dialect) : List SqlPiece → String
  | [] => ""
  | [p] => p.renderWith d
  | p :: q :: rest =>
    p.renderWith d ++ (if needsSpace p q then " " else "") ++ renderPiecesWith d (q :: rest)

-- Grow a single prefix instead of copying the rendered suffix at each step.
private def renderInto (d : Dialect) (acc : String) : List SqlPiece → String
  | [] => acc
  | [p] => acc ++ p.renderWith d
  | p :: q :: rest =>
    renderInto d (acc ++ p.renderWith d ++ (if needsSpace p q then " " else "")) (q :: rest)

private theorem renderInto_eq (d : Dialect) (acc : String) (ps : List SqlPiece) :
    renderInto d acc ps = acc ++ renderPiecesWith d ps := by
  induction ps generalizing acc with
  | nil => simp [renderInto, renderPiecesWith]
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q rest =>
      rw [renderInto, ih, renderPiecesWith]
      simp only [String.append_assoc]

private def renderForward (d : Dialect) := renderInto d ""

@[csimp] private theorem renderPiecesWith_eq : @renderPiecesWith = @renderForward := by
  funext d ps
  simp [renderForward, renderInto_eq]

/-- Render a piece list to SQLite SQL text. -/
def renderPieces : List SqlPiece → String :=
  renderPiecesWith .sqlite

def validPiece : SqlPiece → Bool
  | .lex (.ident name) => validIdent name
  | .lex (.qcol a c) => validIdent a && validIdent c
  | .slot idx => idx ≥ 1
  | _ => true

def validPieces (ps : List SqlPiece) : Bool :=
  ps.all validPiece

/-- Lex the decimal index following a parameter placeholder character. -/
def lexSlotIndex (rest : List Char) : Option (SqlPiece × List Char) :=
  let (ds, rem) := takeWhileSplit isAsciiDigit rest
  if ds.isEmpty then none
  else
    let n := evalDigits 0 ds
    if n ≥ 1 then some (.slot n, rem) else none

/-- Lex a single `SqlPiece` from the front of a character list.
Each dialect accepts only its own parameter placeholder character. -/
def lexOneWith (d : Dialect) : List Char → Option (SqlPiece × List Char)
  | [] => none
  | '(' :: rest => some (.lex (.sym .lparen), rest)
  | ')' :: rest => some (.lex (.sym .rparen), rest)
  | ',' :: rest => some (.lex (.sym .comma), rest)
  | '+' :: rest => some (.lex (.sym .plus), rest)
  | '-' :: rest => some (.lex (.sym .minus), rest)
  | '*' :: rest => some (.lex (.sym .star), rest)
  | '=' :: rest => some (.lex (.sym .eq), rest)
  | '<' :: '>' :: rest => some (.lex (.sym .ne), rest)
  | '<' :: '=' :: rest => some (.lex (.sym .le), rest)
  | '<' :: rest => some (.lex (.sym .lt), rest)
  | '>' :: '=' :: rest => some (.lex (.sym .ge), rest)
  | '>' :: rest => some (.lex (.sym .gt), rest)
  | '"' :: rest =>
    match unquoteIdentChars rest with
    | none => none
    | some (cs1, '.' :: '"' :: rest2) =>
      match unquoteIdentChars rest2 with
      | none => none
      | some (cs2, rem) =>
        let a := String.ofList cs1
        let c := String.ofList cs2
        if validIdent a && validIdent c then
          some (.lex (.qcol a c), rem)
        else none
    | some (cs1, rem) =>
      let a := String.ofList cs1
      if validIdent a then some (.lex (.ident a), rem) else none
  | '?' :: rest => if d = .sqlite then lexSlotIndex rest else none
  | '$' :: rest => if d = .postgres then lexSlotIndex rest else none
  | c :: rest =>
    if isAsciiDigit c then
      let (ds, rem) := takeWhileSplit isAsciiDigit (c :: rest)
      some (.lex (.nat (evalDigits 0 ds)), rem)
    else if isAsciiUpper c then
      let (ws, rem) := takeWhileSplit isAsciiUpper (c :: rest)
      match Kw.parse? (String.ofList ws) with
      | some k => some (.lex (.kw k), rem)
      | none => none
    else
      none

/-- SQLite specialization of `lexOneWith`. -/
def lexOne : List Char → Option (SqlPiece × List Char) :=
  lexOneWith .sqlite

def skipSpaces : List Char → List Char
  | ' ' :: rest => skipSpaces rest
  | cs => cs

def lexCharsAux (d : Dialect) : Nat → List Char → Option (List SqlPiece)
  | 0, cs =>
    match skipSpaces cs with
    | [] => some []
    | _ => none
  | fuel + 1, cs =>
    match skipSpaces cs with
    | [] => some []
    | cs' =>
      match lexOneWith d cs' with
      | none => none
      | some (p, rem) =>
        match lexCharsAux d fuel rem with
        | none => none
        | some ps => some (p :: ps)

/-- Independent SQL lexer recovering `List SqlPiece` from SQL text rendered for dialect `d`. -/
def lexPiecesWith (d : Dialect) (sql : String) : Option (List SqlPiece) :=
  let cs := sql.toList
  lexCharsAux d cs.length cs

/-- Independent SQL lexer recovering `List SqlPiece` from rendered SQLite SQL text. -/
def lexPieces : String → Option (List SqlPiece) :=
  lexPiecesWith .sqlite

/-! ## Slot assignment (1..N contiguous numbering) -/

def assignSlotsStep (state : Nat × List SqlPiece × List TypedParam) (tok : SqlToken) :
    Nat × List SqlPiece × List TypedParam :=
  let (nextIdx, revPieces, revParams) := state
  match tok with
  | .lex l => (nextIdx, .lex l :: revPieces, revParams)
  | .param p => (nextIdx + 1, .slot nextIdx :: revPieces, p :: revParams)

/-- Assign 1-based contiguous slots (`?1, ?2, ...` or `$1, $2, ...`) to every parameter token. -/
def assignSlots (toks : List SqlToken) : List SqlPiece × List TypedParam :=
  let (_, revPieces, revParams) := toks.foldl assignSlotsStep (1, [], [])
  (revPieces.reverse, revParams.reverse)

/-- Extract the list of slot indices from a piece list. -/
def pieceSlots : List SqlPiece → List Nat
  | [] => []
  | .lex _ :: rest => pieceSlots rest
  | .slot n :: rest => n :: pieceSlots rest

/-- Extract the list of bound parameters directly from a token list. -/
def tokenParams : List SqlToken → List TypedParam
  | [] => []
  | .lex _ :: rest => tokenParams rest
  | .param p :: rest => p :: tokenParams rest

private theorem pieceSlots_append (a b : List SqlPiece) :
    pieceSlots (a ++ b) = pieceSlots a ++ pieceSlots b := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp [pieceSlots, ih]

private theorem assignSlots_foldl (toks : List SqlToken)
    (idx : Nat) (accP : List SqlPiece) (accV : List TypedParam) :
    let res := toks.foldl assignSlotsStep (idx, accP, accV)
    res.1 = idx + (tokenParams toks).length ∧
    pieceSlots res.2.1.reverse = pieceSlots accP.reverse ++ List.range' idx (tokenParams toks).length ∧
    res.2.2.reverse = accV.reverse ++ tokenParams toks := by
  induction toks generalizing idx accP accV with
  | nil =>
    simp [tokenParams]
  | cons tok rest ih =>
    cases tok with
    | lex l =>
      simpa [assignSlotsStep, tokenParams, pieceSlots_append, pieceSlots] using
        ih idx (.lex l :: accP) accV
    | param p =>
      have h := ih (idx + 1) (.slot idx :: accP) (p :: accV)
      refine ⟨?_, ?_, ?_⟩
      · have h1 := h.1
        simp only [List.foldl_cons, assignSlotsStep, tokenParams, List.length_cons]
        omega
      · have h2 := h.2.1
        simp only [List.reverse_cons, pieceSlots_append, pieceSlots, List.append_assoc,
          List.singleton_append] at h2
        simpa [List.foldl_cons, assignSlotsStep, tokenParams, List.range'_succ] using h2
      · have h3 := h.2.2
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h3
        simpa [List.foldl_cons, assignSlotsStep, tokenParams] using h3

/-- Every assigned slot is numbered contiguously `1, 2, ..., params.length`. -/
theorem assignSlots_slots_numbered (toks : List SqlToken) :
    pieceSlots (assignSlots toks).1 = List.range' 1 (assignSlots toks).2.length := by
  have h := assignSlots_foldl toks 1 [] []
  simp only [assignSlots, List.reverse_nil, pieceSlots, List.nil_append] at h ⊢
  rw [h.2.1, h.2.2]

/-- Assigned parameters equal `tokenParams toks` in exact left-to-right order. -/
theorem assignSlots_params (toks : List SqlToken) :
    (assignSlots toks).2 = tokenParams toks := by
  have h := assignSlots_foldl toks 1 [] []
  simpa [assignSlots] using h.2.2

/-- Erasing parameter values in tokens leaves the slot-assigned pieces unchanged. -/
def eraseToken : SqlToken → SqlToken
  | .lex l => .lex l
  | .param p => .param p.erase

private theorem assignSlots_foldl_erase (toks : List SqlToken)
    (idx : Nat) (accP : List SqlPiece) (accV1 accV2 : List TypedParam) :
    ((toks.map eraseToken).foldl assignSlotsStep (idx, accP, accV1)).2.1 =
      (toks.foldl assignSlotsStep (idx, accP, accV2)).2.1 := by
  induction toks generalizing idx accP accV1 accV2 with
  | nil => rfl
  | cons tok rest ih =>
    cases tok with
    | lex l => exact ih idx (.lex l :: accP) accV1 accV2
    | param p => exact ih (idx + 1) (.slot idx :: accP) (p.erase :: accV1) (p :: accV2)

theorem assignSlots_pieces_erase (toks : List SqlToken) :
    (assignSlots (toks.map eraseToken)).1 = (assignSlots toks).1 := by
  simp only [assignSlots]
  congr 1
  exact assignSlots_foldl_erase toks 1 [] [] []

theorem assignSlots_slots_pos (toks : List SqlToken) :
    ∀ p ∈ (assignSlots toks).1, match p with | .slot n => n ≥ 1 | _ => True := by
  have hfold : ∀ (ts : List SqlToken) (idx : Nat) (accP : List SqlPiece) (accV : List TypedParam),
      idx ≥ 1 →
      (∀ p ∈ accP, match p with | .slot n => n ≥ 1 | _ => True) →
      ∀ p ∈ (ts.foldl assignSlotsStep (idx, accP, accV)).2.1,
        match p with | .slot n => n ≥ 1 | _ => True := by
    intro ts
    induction ts with
    | nil =>
      intro idx accP accV _ hacc p hp
      exact hacc p hp
    | cons t rest ih =>
      intro idx accP accV hidx hacc
      cases t with
      | lex l =>
        apply ih idx (.lex l :: accP) accV hidx
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htail
        · trivial
        · exact hacc p htail
      | param v =>
        apply ih (idx + 1) (.slot idx :: accP) (v :: accV) (by omega)
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htail
        · exact hidx
        · exact hacc p htail
  intro p hp
  have h := hfold toks 1 [] [] (by omega) (by intro _ hm; cases hm) p (List.mem_reverse.mp hp)
  exact h

end Leanquill
