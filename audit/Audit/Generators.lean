import Leanassay
import Leanquill

open Leanquill Plausible

namespace LeanquillAudit

def smallIdents : List String :=
  ["users", "orders", "id", "name", "qty", "a\"b", "t1", "c_2"]

def maybeBadIdents : List String :=
  ["", String.ofList ['a', Char.ofNat 0, 'b'], "users", "id", "a\"b", "x y"]

def genValidIdent : Gen String :=
  Gen.elements smallIdents (by decide)

def genMaybeBadIdent : Gen String :=
  Gen.elements maybeBadIdents (by decide)

instance : Arbitrary Dialect where
  arbitrary := Gen.elements [.sqlite, .postgres] (by decide)

instance : Arbitrary SqlPrim where
  arbitrary := Gen.elements [.int, .text, .bool] (by decide)

instance : Arbitrary SqlType where
  arbitrary := do
    let p ← (Arbitrary.arbitrary : Gen SqlPrim)
    let nb ← (Arbitrary.arbitrary : Gen Bool)
    pure ⟨p, nb⟩

instance : Arbitrary SqlValue where
  arbitrary := Gen.oneOf #[
    pure .null,
    (fun n : Int => SqlValue.int (Int64.ofInt n)) <$> Arbitrary.arbitrary,
    SqlValue.text <$> genMaybeBadIdent,
    SqlValue.bool <$> Arbitrary.arbitrary]

instance : Arbitrary TypedParam where
  arbitrary := do
    let t ← (Arbitrary.arbitrary : Gen SqlType)
    let v ← (Arbitrary.arbitrary : Gen SqlValue)
    pure ⟨t, v⟩

instance : Arbitrary ColumnConstraint where
  arbitrary := Gen.elements [.none, .primaryKey, .unique] (by decide)

instance : Arbitrary FkAction where
  arbitrary := Gen.elements [.cascade, .setNull, .restrict] (by decide)

instance : Arbitrary ForeignKey where
  arbitrary := do
    let t ← genValidIdent
    let c ← genValidIdent
    let a ← (Arbitrary.arbitrary : Gen (Option FkAction))
    pure ⟨t, c, a⟩

instance : Arbitrary ColumnDef where
  arbitrary := do
    let nm ← genValidIdent
    let t ← (Arbitrary.arbitrary : Gen SqlType)
    let c ← (Arbitrary.arbitrary : Gen ColumnConstraint)
    let fk ← (Arbitrary.arbitrary : Gen (Option ForeignKey))
    pure ⟨nm, t, c, fk⟩

def genPrim : (p : SqlPrim) → Gen (PrimType p)
  | .int => (fun n : Int => Int64.ofInt n) <$> (Arbitrary.arbitrary : Gen Int)
  | .text => genValidIdent
  | .bool => (Arbitrary.arbitrary : Gen Bool)

def genValueOf : (t : SqlType) → Gen (ValueOf t)
  | ⟨p, false⟩ => genPrim p
  | ⟨p, true⟩ => do
    if ← (Arbitrary.arbitrary : Gen Bool) then some <$> genPrim p else pure none

def genRow : (s : Schema) → Gen (Row s)
  | [] => pure ()
  | c :: cs => do
    let hd ← genValueOf c.sqlType
    let tl ← genRow cs
    pure (hd, tl)

instance (s : Schema) : Arbitrary (Row s) := ⟨genRow s⟩
instance (s : Schema) : Repr (Row s) := ⟨fun r _ => repr (encodeRow s r)⟩

instance : Arbitrary Kw where
  arbitrary := Gen.elements
    [.select, .from, .as, .inner, .left, .join, .on, .where, .order, .by,
     .asc, .desc, .limit, .offset, .insert, .into, .values, .conflict, .do,
     .nothing, .update, .set, .returning, .delete, .create, .table, .if, .not,
     .exists, .strict, .primary, .key, .unique, .null, .integer, .text, .is,
     .and, .or, .in, .like, .coalesce, .true, .false, .group, .having, .count,
     .sum, .min, .max, .alter, .add, .column, .drop, .bigint, .boolean,
     .references, .cascade, .restrict, .index, .rename, .to]
    (by decide)

instance : Arbitrary Sym where
  arbitrary := Gen.elements
    [.lparen, .rparen, .comma, .eq, .ne, .lt, .le, .gt, .ge, .plus, .minus, .star]
    (by decide)

instance : Arbitrary SqlLex where
  arbitrary := Gen.oneOf #[
    SqlLex.kw <$> Arbitrary.arbitrary,
    SqlLex.sym <$> Arbitrary.arbitrary,
    SqlLex.ident <$> genValidIdent,
    (fun a c => SqlLex.qcol a c) <$> genValidIdent <*> genValidIdent,
    SqlLex.nat <$> Arbitrary.arbitrary]

instance : Arbitrary SqlToken where
  arbitrary := Gen.oneOf #[
    SqlToken.lex <$> Arbitrary.arbitrary,
    SqlToken.param <$> Arbitrary.arbitrary]

instance : Arbitrary SqlPiece where
  arbitrary := Gen.oneOf #[
    SqlPiece.lex <$> Arbitrary.arbitrary,
    (fun n : Nat => SqlPiece.slot (n + 1)) <$> Arbitrary.arbitrary]

instance : Arbitrary BinOp where
  arbitrary := Gen.elements
    [.eq, .ne, .lt, .le, .gt, .ge, .and, .or, .add, .sub, .mul, .like]
    (by decide)

instance : Arbitrary AggOp where
  arbitrary := Gen.elements [.count, .sum, .min, .max] (by decide)

/-- Aggregate-free expressions, valid in every clause. -/
def genRawExpr : Nat → Gen RawExpr
  | 0 => Gen.oneOf #[
      (fun a c => RawExpr.col a c) <$> genValidIdent <*> genValidIdent,
      RawExpr.param <$> Arbitrary.arbitrary,
      RawExpr.boolLit <$> Arbitrary.arbitrary]
  | n + 1 => Gen.oneOf #[
      (fun a c => RawExpr.col a c) <$> genValidIdent <*> genValidIdent,
      RawExpr.param <$> Arbitrary.arbitrary,
      RawExpr.boolLit <$> Arbitrary.arbitrary,
      (fun op l r => RawExpr.bin op l r) <$> Arbitrary.arbitrary <*> genRawExpr n <*> genRawExpr n,
      RawExpr.not <$> genRawExpr n,
      RawExpr.isNull <$> genRawExpr n,
      RawExpr.isNotNull <$> genRawExpr n,
      (fun l r => RawExpr.coalesce l r) <$> genRawExpr n <*> genRawExpr n,
      (fun e hd tl => RawExpr.inList e hd tl) <$> genRawExpr n <*> Arbitrary.arbitrary <*> Gen.listOf Arbitrary.arbitrary] (by simp)

/-- Expressions valid in `SELECT` projections, `HAVING`, and `ORDER BY`. -/
def genAggRawExpr : Nat → Gen RawExpr
  | 0 => Gen.oneOf #[
      genRawExpr 0,
      pure .countAll,
      (fun op e => RawExpr.agg op e) <$> Arbitrary.arbitrary <*> genRawExpr 1]
  | n + 1 => Gen.oneOf #[
      genRawExpr (n + 1),
      pure .countAll,
      (fun op e => RawExpr.agg op e) <$> Arbitrary.arbitrary <*> genRawExpr n,
      (fun op l r => RawExpr.bin op l r) <$> Arbitrary.arbitrary <*> genAggRawExpr n <*> genAggRawExpr n,
      RawExpr.not <$> genAggRawExpr n,
      RawExpr.isNull <$> genAggRawExpr n,
      (fun l r => RawExpr.coalesce l r) <$> genAggRawExpr n <*> genAggRawExpr n] (by simp)

instance : Arbitrary RawExpr where
  arbitrary := genAggRawExpr 2

instance : Arbitrary JoinKind where
  arbitrary := Gen.elements [.inner, .left] (by decide)

instance : Arbitrary SortDir where
  arbitrary := Gen.elements [.asc, .desc] (by decide)

instance : Arbitrary RawJoin where
  arbitrary := do
    let k ← Arbitrary.arbitrary
    let t ← genValidIdent
    let a ← genValidIdent
    let cond ← genRawExpr 1
    pure ⟨k, t, a, cond⟩

instance : Arbitrary RawProj where
  arbitrary := do
    let e ← genRawExpr 1
    let a ← genValidIdent
    pure ⟨e, a⟩

instance : Arbitrary RawOrder where
  arbitrary := do
    let e ← genAggRawExpr 1
    let d ← Arbitrary.arbitrary
    pure ⟨e, d⟩

instance : Arbitrary LimitOffset where
  arbitrary := do
    let l ← Arbitrary.arbitrary
    let o ← Arbitrary.arbitrary
    pure ⟨l, o⟩

instance : Arbitrary RawAssign where
  arbitrary := do
    let c ← genValidIdent
    let v ← genRawExpr 1
    pure ⟨c, v⟩

def genNonEmptyList (g : Gen α) (maxExtra : Nat := 2) : Gen (List α) := do
  let hd ← g
  let k ← Gen.chooseNatLt 0 (maxExtra + 1) (by omega)
  let rec go : Nat → Gen (List α)
    | 0 => pure []
    | m + 1 => do
      let x ← g
      let xs ← go m
      pure (x :: xs)
  let tl ← go k.val
  pure (hd :: tl)

instance : Arbitrary RawConflict where
  arbitrary := Gen.oneOf #[
    RawConflict.doNothing <$> Gen.listOf genValidIdent,
    (fun cs ss => RawConflict.doUpdate cs ss) <$> genNonEmptyList genValidIdent 1 <*> genNonEmptyList Arbitrary.arbitrary 1]

/-- `SELECT` projection, which may contain aggregates unlike a `RETURNING` item. -/
def genSelectProj : Gen RawProj := do
  let e ← genAggRawExpr 1
  let a ← genValidIdent
  pure ⟨e, a⟩

instance : Arbitrary RawSelect where
  arbitrary := do
    let ft ← genValidIdent
    let fa ← genValidIdent
    let js ← Gen.oneOf #[pure [], (fun j => [j]) <$> Arbitrary.arbitrary]
    let wc ← Gen.oneOf #[pure none, some <$> genRawExpr 1]
    let gs ← Gen.oneOf #[pure [], genNonEmptyList (genRawExpr 1) 1]
    let hc ← Gen.oneOf #[pure none, some <$> genAggRawExpr 1]
    let ps ← genNonEmptyList genSelectProj 1
    let os ← Gen.oneOf #[pure [], (fun o => [o]) <$> Arbitrary.arbitrary]
    let lo ← Arbitrary.arbitrary
    pure ⟨ft, fa, js, wc, gs, hc, ps, os, lo⟩

instance : Arbitrary RawInsert where
  arbitrary := do
    let t ← genValidIdent
    let c1 ← genValidIdent
    let v1 ← genRawExpr 1
    let extra ← (Arbitrary.arbitrary : Gen Bool)
    let (cols, vals) ← if extra then do
      let c2 ← genValidIdent
      let v2 ← genRawExpr 1
      pure ([c1, c2], [v1, v2])
    else
      pure ([c1], [v1])
    let conf ← Gen.oneOf #[pure none, some <$> Arbitrary.arbitrary]
    let ret ← Gen.oneOf #[pure [], genNonEmptyList Arbitrary.arbitrary 1]
    pure ⟨t, cols, vals, conf, ret⟩

instance : Arbitrary RawUpdate where
  arbitrary := do
    let t ← genValidIdent
    let sets ← genNonEmptyList Arbitrary.arbitrary 1
    let wc ← Gen.oneOf #[pure none, some <$> genRawExpr 1]
    let ret ← Gen.oneOf #[pure [], genNonEmptyList Arbitrary.arbitrary 1]
    pure ⟨t, sets, wc, ret⟩

instance : Arbitrary RawDelete where
  arbitrary := do
    let t ← genValidIdent
    let wc ← Gen.oneOf #[pure none, some <$> genRawExpr 1]
    let ret ← Gen.oneOf #[pure [], genNonEmptyList Arbitrary.arbitrary 1]
    pure ⟨t, wc, ret⟩

instance : Arbitrary RawCreateTable where
  arbitrary := do
    let t ← genValidIdent
    let ine ← Arbitrary.arbitrary
    let fk ← (Arbitrary.arbitrary : Gen (Option ForeignKey))
    let c1 : ColumnDef := ⟨"id", .int, .primaryKey, none⟩
    let c2 : ColumnDef := ⟨"name", .text, .none, fk⟩
    let c3 : ColumnDef := ⟨"active", .nullableBool, .unique, none⟩
    let cols ← Gen.oneOf #[pure [c1], pure [c1, c2], pure [c1, c2, c3]] (by simp)
    pure ⟨t, ine, cols⟩

instance : Arbitrary RawCreateIndex where
  arbitrary := do
    let i ← genValidIdent
    let t ← genValidIdent
    let cols ← Gen.elements [["id"], ["name", "id"], ["a\"b", "qty", "name"]] (by decide)
    let uniq ← Arbitrary.arbitrary
    let ine ← Arbitrary.arbitrary
    pure ⟨i, t, cols, uniq, ine⟩

instance : Arbitrary RawDropIndex where
  arbitrary := do
    let i ← genValidIdent
    let ie ← Arbitrary.arbitrary
    pure ⟨i, ie⟩

instance : Arbitrary RawStmt where
  arbitrary := Gen.oneOf #[
    RawStmt.select <$> Arbitrary.arbitrary,
    RawStmt.insert <$> Arbitrary.arbitrary,
    RawStmt.update <$> Arbitrary.arbitrary,
    RawStmt.delete <$> Arbitrary.arbitrary,
    RawStmt.createTable <$> Arbitrary.arbitrary,
    RawStmt.createIndex <$> Arbitrary.arbitrary,
    RawStmt.dropIndex <$> Arbitrary.arbitrary]

end LeanquillAudit
