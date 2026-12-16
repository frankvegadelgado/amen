module

public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace AmenSAT

abbrev Assignment (n : ℕ) := Fin n → Bool

structure Literal (α : Type) where
  var : α
  positive : Bool

def Literal.eval (l : Literal α) (a : α → Bool) : Bool :=
  a l.var == l.positive

abbrev Clause (n : ℕ) := Literal (Fin n) × Literal (Fin n)
abbrev Formula (n m : ℕ) := Fin m → Clause n

def Clause.eval (c : Clause n) (a : Assignment n) : Bool :=
  c.1.eval a || c.2.eval a

/-- A repeated literal represents a unit. There is at most one distinct
positive literal. -/
def Clause.IsHorn (c : Clause n) : Prop :=
  c.1.positive = true → c.2.positive = true → c.1.var = c.2.var

end AmenSAT
