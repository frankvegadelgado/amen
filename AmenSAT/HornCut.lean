module

public import Mathlib.Algebra.BigOperators.Fin
public import AmenSAT.WeightedHorn

@[expose] public section

/-!
# Weighted Horn formulas from Max-Cut

For a graph `G` with weighted edge list, the formula `F_G` has one variable for every
vertex. An edge `uv` of weight `w` contributes four clauses of weight `w`: the units
`(x_u)` and `(x_v)` and two copies of `(¬x_u ∨ ¬x_v)`.

This module proves the statements of Theorem `thm:horn-cut` of the paper that do not
depend on a cited result:

* `value_eq`: every assignment has value `2W + C`, where `W` is the total edge weight and
  `C` is the weight of the cut induced by the assignment (Lemma `lem:score`);
* `cutWeight_le`: `C ≤ W`;
* `decision_iff`: `G` has a cut of weight at least `k` exactly when `F_G` has an
  assignment of value at least `2W + k` (Corollary `cor:decision`).
-/

namespace AmenSAT.HornCut

/-- A graph on `n` vertices given by the endpoints and the weights of its `m` edges. -/
structure WeightedGraph (n m : ℕ) where
  endpoints : Fin m → Fin n × Fin n
  weight : Fin m → ℕ

/-- The total edge weight `W`. -/
def totalWeight {n m : ℕ} (G : WeightedGraph n m) : ℕ :=
  ∑ i, G.weight i

/-- The weight of the cut induced by `a`: the edges whose endpoints receive different
values. -/
def cutWeight {n m : ℕ} (G : WeightedGraph n m) (a : Assignment n) : ℕ :=
  ∑ i, if a (G.endpoints i).1 != a (G.endpoints i).2 then G.weight i else 0

/-- An edge contributes two positive units and two copies of its negative binary clause. -/
def edgeClause {n : ℕ} (e : Fin n × Fin n) (i : Fin 4) : Clause n :=
  if i.val = 0 then (⟨e.1, true⟩, ⟨e.1, true⟩)
  else if i.val = 1 then (⟨e.2, true⟩, ⟨e.2, true⟩)
  else (⟨e.1, false⟩, ⟨e.2, false⟩)

/-- The weighted Horn formula `F_G`: four clauses for every edge, each with the weight of
the edge. -/
def formula {n m : ℕ} (G : WeightedGraph n m) : WeightedHorn where
  variableCount := n
  clauseCount := m * 4
  formula := fun i =>
    let p := finProdFinEquiv.symm i
    edgeClause (G.endpoints p.1) p.2
  weight := fun i => G.weight (finProdFinEquiv.symm i).1
  horn := by
    intro i
    dsimp only
    unfold edgeClause
    split
    · simp [Clause.IsHorn]
    · split <;> simp [Clause.IsHorn]

/-- The four clauses of an edge of weight `w` have value `2w` when the endpoints agree
and `3w` when they differ. -/
theorem edge_value {n : ℕ} (e : Fin n × Fin n) (w : ℕ) (a : Assignment n) :
    (∑ i : Fin 4, if (edgeClause e i).eval a then w else 0) =
      2 * w + (if a e.1 != a e.2 then w else 0) := by
  rw [Fin.sum_univ_four]
  cases hx : a e.1 <;> cases hy : a e.2 <;>
    simp [edgeClause, Clause.eval, Literal.eval, hx, hy] <;> omega

/-- Lemma `lem:score`: the value of `a` on `F_G` is `2W + C`. -/
theorem value_eq {n m : ℕ} (G : WeightedGraph n m) (a : Assignment n) :
    (formula G).value a = 2 * totalWeight G + cutWeight G a := by
  unfold WeightedHorn.value
  calc
    _ = ∑ p : Fin m × Fin 4,
        if (edgeClause (G.endpoints p.1) p.2).eval a then G.weight p.1 else 0 := by
      apply Fintype.sum_equiv finProdFinEquiv.symm
      intro i
      rfl
    _ = ∑ j : Fin m, (2 * G.weight j +
        (if a (G.endpoints j).1 != a (G.endpoints j).2 then G.weight j else 0)) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ => edge_value (G.endpoints j) (G.weight j) a
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, totalWeight, cutWeight]

/-- A cut weighs at most the total edge weight. -/
theorem cutWeight_le {n m : ℕ} (G : WeightedGraph n m) (a : Assignment n) :
    cutWeight G a ≤ totalWeight G := by
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

/-- Corollary `cor:decision`: a cut of weight at least `k` exists exactly when `F_G` has
an assignment of value at least `2W + k`. -/
theorem decision_iff {n m : ℕ} (G : WeightedGraph n m) (k : ℕ) :
    (∃ a : Assignment n, k ≤ cutWeight G a) ↔
      ∃ a : Assignment n, 2 * totalWeight G + k ≤ (formula G).value a := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [value_eq G a]; omega⟩
  · rintro ⟨a, ha⟩
    rw [value_eq G a] at ha
    exact ⟨a, by omega⟩

end AmenSAT.HornCut
