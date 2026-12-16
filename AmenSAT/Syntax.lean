module

public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Literals, clauses and Horn clauses

Boolean assignments, signed literals and clauses of one or two literals. A clause is a
pair of literals, and a unit clause is written with the same literal twice. A clause is
Horn when it has at most one distinct positive literal.
-/

namespace AmenSAT

/-- A truth assignment of `n` Boolean variables. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-- A signed literal: the variable `var`, positive when `positive = true`. -/
structure Literal (α : Type) where
  var : α
  positive : Bool

/-- A literal is true when its variable takes the value of its sign. -/
def Literal.eval {α : Type} (l : Literal α) (a : α → Bool) : Bool :=
  a l.var == l.positive

/-- A clause of two literals. A repeated literal represents a unit clause. -/
abbrev Clause (n : ℕ) := Literal (Fin n) × Literal (Fin n)

/-- A formula with `m` clauses over `n` variables. -/
abbrev Formula (n m : ℕ) := Fin m → Clause n

/-- A clause is satisfied when one of its two literals is true. -/
def Clause.eval {n : ℕ} (c : Clause n) (a : Assignment n) : Bool :=
  c.1.eval a || c.2.eval a

/-- A repeated literal represents a unit. There is at most one distinct
positive literal. -/
def Clause.IsHorn {n : ℕ} (c : Clause n) : Prop :=
  c.1.positive = true → c.2.positive = true → c.1.var = c.2.var

end AmenSAT
