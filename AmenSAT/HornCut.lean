module

public import AmenSAT.CitedResults
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace AmenSAT.HornCut

structure WeightedGraph (n m : ℕ) where
  endpoints : Fin m → Fin n × Fin n
  weight : Fin m → ℕ

def totalWeight (G : WeightedGraph n m) : ℕ :=
  ∑ i, G.weight i

def cutWeight (G : WeightedGraph n m) (a : Assignment n) : ℕ :=
  ∑ i, if a (G.endpoints i).1 != a (G.endpoints i).2 then G.weight i else 0

/-- An edge contributes two positive units and two copies of its negative binary clause. -/
def edgeClause (e : Fin n × Fin n) (i : Fin 4) : Clause n :=
  if i.val = 0 then (⟨e.1, true⟩, ⟨e.1, true⟩)
  else if i.val = 1 then (⟨e.2, true⟩, ⟨e.2, true⟩)
  else (⟨e.1, false⟩, ⟨e.2, false⟩)

def formula (G : WeightedGraph n m) : CitedResults.WeightedHorn where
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

theorem edge_value (e : Fin n × Fin n) (w : ℕ) (a : Assignment n) :
    (∑ i : Fin 4, if (edgeClause e i).eval a then w else 0) =
      2 * w + (if a e.1 != a e.2 then w else 0) := by
  rw [Fin.sum_univ_four]
  cases hx : a e.1 <;> cases hy : a e.2 <;>
    simp [edgeClause, Clause.eval, Literal.eval, hx, hy] <;> omega

theorem value_eq (G : WeightedGraph n m) (a : Assignment n) :
    (formula G).value a = 2 * totalWeight G + cutWeight G a := by
  unfold CitedResults.WeightedHorn.value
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

theorem cutWeight_le (G : WeightedGraph n m) (a : Assignment n) :
    cutWeight G a ≤ totalWeight G := by
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

theorem decision_iff (G : WeightedGraph n m) (k : ℕ) :
    (∃ a : Assignment n, k ≤ cutWeight G a) ↔
      ∃ a : Assignment n, 2 * totalWeight G + k ≤ (formula G).value a := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [value_eq G a]; omega⟩
  · rintro ⟨a, ha⟩
    rw [value_eq G a] at ha
    exact ⟨a, by omega⟩

/-- The cut guarantee supplied by Goemans–Williamson with
Mahajan–Ramesh derandomization and fixed precision slack. -/
def IsGWCut (G : WeightedGraph n m) (a : Assignment n) : Prop :=
  ∀ other, 1757 * cutWeight G other ≤ 2000 * cutWeight G a

theorem transfer (G : WeightedGraph n m) (a other : Assignment n)
    (h : IsGWCut G a) : 1919 * (formula G).value other ≤ 2000 * (formula G).value a := by
  rw [value_eq, value_eq]
  have ha := h other
  have hm := cutWeight_le G other
  omega

end AmenSAT.HornCut
