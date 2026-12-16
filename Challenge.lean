module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Standalone canonical Max-Cut transfer and unrestricted Horn gap consequence. -/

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

namespace AmenSAT.CitedResults

/-- Weights are nonnegative integers. Rational weights can be scaled by a
common denominator without changing any approximation ratio. -/
structure WeightedHorn where
  variableCount : ℕ
  clauseCount : ℕ
  formula : Formula variableCount clauseCount
  weight : Fin clauseCount → ℕ
  horn : ∀ i, (formula i).IsHorn

def WeightedHorn.value (F : WeightedHorn) (a : Assignment F.variableCount) : ℕ :=
  ∑ i, if (F.formula i).eval a then F.weight i else 0

abbrev HornSolver := (F : WeightedHorn) → Assignment F.variableCount
abbrev HornGapDecider := WeightedHorn → ℕ → Bool

def UnrestrictedApproximation (solve : HornSolver) : Prop :=
  ∀ (F : WeightedHorn) a, 1919 * F.value a ≤ 2000 * F.value (solve F)

def DecidesHornGap (decideGap : HornGapDecider) : Prop :=
  ∀ F k, ((∃ a, k ≤ F.value a) → decideGap F k = true) ∧
    ((∀ a, 20 * F.value a < 19 * k) → decideGap F k = false)

/-- Cited hardness premise: Brakensiek–Huang–Zwick, Theorem 5.12
(https://arxiv.org/abs/2310.12911), gives UG-hardness past the Horn threshold
near 0.94615981. Here the gap cutoff is 19/20. The usual complexity
interpretation says that a polynomial-time decider for this gap implies P = NP
under UGC. OpenAI, The Unique Games Theorem, Theorem 1.1
(https://github.com/openai/math/tree/main/preprints/The-Unique-Games-Theorem-September-23-2026),
supplies the Unique Games gap theorem in the manuscript's application.
The complexity propositions and the hardness reduction are explicit inputs. -/
def HornGapHardness (UGC PEqualsNP : Prop) (PolynomialTime : HornGapDecider → Prop) : Prop :=
  UGC → ∀ decideGap, PolynomialTime decideGap → DecidesHornGap decideGap → PEqualsNP

def gapClassifier (solve : HornSolver) : HornGapDecider := fun F k =>
  decide (19 * k ≤ 20 * F.value (solve F))

private theorem gapClassifier_correct (solve : HornSolver) (hApprox : UnrestrictedApproximation solve) :
    DecidesHornGap (gapClassifier solve) := by
  intro F k
  constructor
  · rintro ⟨a, ha⟩
    have hs := hApprox F a
    unfold gapClassifier
    exact decide_eq_true (by omega)
  · intro hno
    have hs := hno (solve F)
    unfold gapClassifier
    apply Bool.eq_false_iff.mpr
    intro he
    have hle := of_decide_eq_true he
    omega

/-- Evaluation and comparison take polynomial time on the output of a
polynomial-time solver. The polynomial-time claim about that composition
is supplied as a premise, along with the cited hardness statement. -/
private theorem collapse_of_unrestricted_approximation
    (UGC PEqualsNP : Prop) (PolynomialTime : HornGapDecider → Prop)
    (hardness : HornGapHardness UGC PEqualsNP PolynomialTime)
    (solve : HornSolver) (hApprox : UnrestrictedApproximation solve)
    (hTime : PolynomialTime (gapClassifier solve)) : UGC → PEqualsNP := by
  intro hUGC
  exact hardness hUGC (gapClassifier solve) hTime (gapClassifier_correct solve hApprox)

end AmenSAT.CitedResults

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

private theorem edge_value (e : Fin n × Fin n) (w : ℕ) (a : Assignment n) :
    (∑ i : Fin 4, if (edgeClause e i).eval a then w else 0) =
      2 * w + (if a e.1 != a e.2 then w else 0) := by
  rw [Fin.sum_univ_four]
  cases hx : a e.1 <;> cases hy : a e.2 <;>
    simp [edgeClause, Clause.eval, Literal.eval, hx, hy] <;> omega

private theorem value_eq (G : WeightedGraph n m) (a : Assignment n) :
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

private theorem cutWeight_le (G : WeightedGraph n m) (a : Assignment n) :
    cutWeight G a ≤ totalWeight G := by
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

private theorem decision_iff (G : WeightedGraph n m) (k : ℕ) :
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

private theorem transfer (G : WeightedGraph n m) (a other : Assignment n)
    (h : IsGWCut G a) : 1919 * (formula G).value other ≤ 2000 * (formula G).value a := by
  rw [value_eq, value_eq]
  have ha := h other
  have hm := cutWeight_le G other
  omega

end AmenSAT.HornCut

namespace AmenSAT.Public

open CitedResults

/-- The Max-Cut image has a 1919/2000 approximation given the cited cut guarantee. -/
theorem horn_cut_reduction (G : HornCut.WeightedGraph n m) :
    (∀ a, (HornCut.formula G).value a = 2 * HornCut.totalWeight G + HornCut.cutWeight G a) ∧
    (∀ k, (∃ a : Assignment n, k ≤ HornCut.cutWeight G a) ↔
      ∃ a : Assignment n, 2 * HornCut.totalWeight G + k ≤ (HornCut.formula G).value a) ∧
    ((∃ a, HornCut.IsGWCut G a) →
      ∃ a, ∀ other, 1919 * (HornCut.formula G).value other ≤ 2000 * (HornCut.formula G).value a) := by
  refine ⟨HornCut.value_eq G, HornCut.decision_iff G, ?_⟩
  rintro ⟨a, ha⟩
  exact ⟨a, fun other => HornCut.transfer G a other ha⟩

/-- Under the cited Horn gap hardness, a polynomial-time unrestricted
approximation at 1919/2000 implies P = NP under UGC. -/
theorem ugc_implies_p_eq_np_of_unrestricted_approximation
    (UGC PEqualsNP : Prop) (PolynomialTime : HornGapDecider → Prop)
    (hardness : HornGapHardness UGC PEqualsNP PolynomialTime)
    (solve : HornSolver) (hApprox : UnrestrictedApproximation solve)
    (hTime : PolynomialTime (gapClassifier solve)) : UGC → PEqualsNP :=
  collapse_of_unrestricted_approximation UGC PEqualsNP PolynomialTime hardness solve hApprox hTime

end AmenSAT.Public
