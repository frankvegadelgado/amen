module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import AmenSAT.Syntax

@[expose] public section

/-!
# Weighted MAX {1,2}-HORN-SAT

An instance is a list of Horn clauses of one or two literals with a weight on every
clause. The value of an assignment is the total weight of the clauses it satisfies.
-/

namespace AmenSAT

/-- Weights are nonnegative integers. Rational weights can be scaled by a
common denominator without changing any approximation ratio. -/
structure WeightedHorn where
  variableCount : ℕ
  clauseCount : ℕ
  formula : Formula variableCount clauseCount
  weight : Fin clauseCount → ℕ
  horn : ∀ i, (formula i).IsHorn

/-- The total weight of the clauses satisfied by the assignment `a`. -/
def WeightedHorn.value (F : WeightedHorn) (a : Assignment F.variableCount) : ℕ :=
  ∑ i, if (F.formula i).eval a then F.weight i else 0

end AmenSAT
