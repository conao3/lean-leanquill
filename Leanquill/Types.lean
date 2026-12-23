namespace Leanquill

/-- Primitive SQLite STRICT column types supported by the builder. -/
inductive SqlPrim where
  | int
  | text
  | bool
  deriving DecidableEq, Repr, Inhabited

/-- SQL column or expression type: primitive type plus explicit nullability.
Defaults to NOT NULL (`nullable := false`). -/
structure SqlType where
  prim : SqlPrim
  nullable : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace SqlType

@[reducible] def int : SqlType := ⟨.int, false⟩
@[reducible] def text : SqlType := ⟨.text, false⟩
@[reducible] def bool : SqlType := ⟨.bool, false⟩
@[reducible] def opt (p : SqlPrim) : SqlType := ⟨p, true⟩
@[reducible] def nullableInt : SqlType := ⟨.int, true⟩
@[reducible] def nullableText : SqlType := ⟨.text, true⟩
@[reducible] def nullableBool : SqlType := ⟨.bool, true⟩

end SqlType

/-- Runtime SQL parameter and result cell values.
Integers use `Int64` to match SQLite's 64-bit signed integer storage without silent wrapping. -/
inductive SqlValue where
  | int (v : Int64)
  | text (v : String)
  | bool (v : Bool)
  | null
  deriving DecidableEq, Repr, Inhabited

namespace SqlPrim

/-- Non-null sentinel value of a primitive type, used for parameter erasure. -/
def sentinel : SqlPrim → SqlValue
  | .int => .int 0
  | .text => .text ""
  | .bool => .bool false

/-- SQLite STRICT column type keyword for DDL emission. -/
def sqliteTypeName : SqlPrim → String
  | .int => "INTEGER"
  | .text => "TEXT"
  | .bool => "INTEGER"

end SqlPrim

namespace SqlValue

/-- Check whether a runtime value conforms to a `SqlType`. -/
def matchesType : SqlValue → SqlType → Bool
  | .int _, ⟨.int, _⟩ => true
  | .text _, ⟨.text, _⟩ => true
  | .bool _, ⟨.bool, _⟩ => true
  | .null, ⟨_, true⟩ => true
  | _, _ => false

/-- Check whether a value contains a NUL byte (`\x00`), which C string APIs truncate. -/
def hasNul : SqlValue → Bool
  | .text s => s.toList.contains (Char.ofNat 0)
  | _ => false

end SqlValue

/-- A bound parameter pairing its static `SqlType` with its runtime `SqlValue`. -/
structure TypedParam where
  sqlType : SqlType
  value : SqlValue
  deriving DecidableEq, Repr, Inhabited

namespace TypedParam

/-- Replace the dynamic value with a fixed sentinel determined solely by `sqlType`. -/
def erase (p : TypedParam) : TypedParam :=
  ⟨p.sqlType, p.sqlType.prim.sentinel⟩

def wellTyped (p : TypedParam) : Bool :=
  p.value.matchesType p.sqlType

end TypedParam

/-- Column-level DDL constraint. -/
inductive ColumnConstraint where
  | none
  | primaryKey
  | unique
  deriving DecidableEq, Repr, Inhabited

/-- Action on referencing rows when the referenced row is deleted. -/
inductive FkAction where
  | cascade
  | setNull
  | restrict
  deriving DecidableEq, Repr, Inhabited

/-- Column-level foreign key `REFERENCES "table" ("column") [ON DELETE ...]`.
The referenced table and column are names only: SQL requires the referenced column to be a
`PRIMARY KEY` or `UNIQUE` column of an existing table. `onDelete := none` is `NO ACTION`. -/
structure ForeignKey where
  table : String
  column : String
  onDelete : Option FkAction := none
  deriving DecidableEq, Repr, Inhabited

/-- Single column definition in a table or result schema. -/
structure ColumnDef where
  name : String
  sqlType : SqlType
  constraint : ColumnConstraint := .none
  references : Option ForeignKey := none
  deriving DecidableEq, Repr, Inhabited

namespace ColumnDef

@[reducible] def int (name : String) (c : ColumnConstraint := .none)
    (references : Option ForeignKey := none) : ColumnDef :=
  ⟨name, .int, c, references⟩

@[reducible] def text (name : String) (c : ColumnConstraint := .none)
    (references : Option ForeignKey := none) : ColumnDef :=
  ⟨name, .text, c, references⟩

@[reducible] def bool (name : String) (c : ColumnConstraint := .none)
    (references : Option ForeignKey := none) : ColumnDef :=
  ⟨name, .bool, c, references⟩

@[reducible] def nullInt (name : String) (c : ColumnConstraint := .none)
    (references : Option ForeignKey := none) : ColumnDef :=
  ⟨name, .opt .int, c, references⟩

@[reducible] def nullText (name : String) (c : ColumnConstraint := .none)
    (references : Option ForeignKey := none) : ColumnDef :=
  ⟨name, .opt .text, c, references⟩

@[reducible] def nullBool (name : String) (c : ColumnConstraint := .none)
    (references : Option ForeignKey := none) : ColumnDef :=
  ⟨name, .opt .bool, c, references⟩

end ColumnDef

/-- Ordered list of column definitions. Concrete schemas should be declared with `abbrev`. -/
abbrev Schema := List ColumnDef

/-- Query scope: list of `(alias, isNullable, schema)` entries in scope.
`isNullable = true` marks a table introduced by `LEFT JOIN`. -/
abbrev Scope := List (String × Bool × Schema)

/-- Explicit escape hatch for raw SQL outside the compiler proof boundary. -/
structure RawSql where
  sql : String
  params : List SqlValue := []
  deriving DecidableEq, Repr

end Leanquill
