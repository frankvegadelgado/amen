module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Canonical standalone challenge

This file intentionally imports only Mathlib so Palomar can compile it in an
isolated canonical environment. It repeats the definitions of the project modules
and states the compared theorems in the namespace `AmenSAT.Public`. The
implementation lives in the project modules imported by `Solution.lean`.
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
private theorem edge_value {n : ℕ} (e : Fin n × Fin n) (w : ℕ) (a : Assignment n) :
    (∑ i : Fin 4, if (edgeClause e i).eval a then w else 0) =
      2 * w + (if a e.1 != a e.2 then w else 0) := by
  rw [Fin.sum_univ_four]
  cases hx : a e.1 <;> cases hy : a e.2 <;>
    simp [edgeClause, Clause.eval, Literal.eval, hx, hy] <;> omega

/-- Lemma `lem:score`: the value of `a` on `F_G` is `2W + C`. -/
private theorem value_eq {n m : ℕ} (G : WeightedGraph n m) (a : Assignment n) :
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
private theorem cutWeight_le {n m : ℕ} (G : WeightedGraph n m) (a : Assignment n) :
    cutWeight G a ≤ totalWeight G := by
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

/-- Corollary `cor:decision`: a cut of weight at least `k` exists exactly when `F_G` has
an assignment of value at least `2W + k`. -/
private theorem decision_iff {n m : ℕ} (G : WeightedGraph n m) (k : ℕ) :
    (∃ a : Assignment n, k ≤ cutWeight G a) ↔
      ∃ a : Assignment n, 2 * totalWeight G + k ≤ (formula G).value a := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [value_eq G a]; omega⟩
  · rintro ⟨a, ha⟩
    rw [value_eq G a] at ha
    exact ⟨a, by omega⟩

end AmenSAT.HornCut

namespace AmenSAT.PromiseGap

/-- An algorithm that returns an assignment for every weighted Horn instance. -/
abbrev HornSolver := (F : WeightedHorn) → Assignment F.variableCount

/-- An algorithm that answers yes or no on an instance with a threshold. -/
abbrev HornGapDecider := WeightedHorn → ℕ → Bool

/-- The solver has approximation ratio `1919/2000` on all weighted Horn instances. -/
def UnrestrictedApproximation (solve : HornSolver) : Prop :=
  ∀ (F : WeightedHorn) (a : Assignment F.variableCount),
    1919 * F.value a ≤ 2000 * F.value (solve F)

/-- The decider accepts every instance of optimum at least `k` and rejects every instance
of optimum below `19k/20`. -/
def DecidesHornGap (decideGap : HornGapDecider) : Prop :=
  ∀ (F : WeightedHorn) (k : ℕ),
    ((∃ a, k ≤ F.value a) → decideGap F k = true) ∧
      ((∀ a, 20 * F.value a < 19 * k) → decideGap F k = false)

/-- Accept when the assignment returned by the solver has value at least `19k/20`. -/
def gapClassifier (solve : HornSolver) : HornGapDecider := fun F k =>
  decide (19 * k ≤ 20 * F.value (solve F))

/-- A `1919/2000` solver for all weighted Horn instances turns into a decider of the
`19/20` promise gap. -/
private theorem gapClassifier_correct (solve : HornSolver)
    (hApprox : UnrestrictedApproximation solve) :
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

/-- `0.94615981 < 19/20` and `19/20 ≤ 1919/2000`, without divisions. -/
private theorem threshold_arithmetic :
    94615981 * 20 < 19 * 100000000 ∧ 19 * 2000 ≤ 1919 * 20 := by
  constructor <;> omega

end AmenSAT.PromiseGap

namespace AmenSAT.CitedResults

open AmenSAT.HornCut AmenSAT.PromiseGap

/-- The cut guarantee supplied by Goemans–Williamson with
Mahajan–Ramesh derandomization and fixed precision slack. -/
def IsGWCut {n m : ℕ} (G : WeightedGraph n m) (a : Assignment n) : Prop :=
  ∀ other, 1757 * cutWeight G other ≤ 2000 * cutWeight G a

/-- Theorem `thm:horn-cut`: a cut with the cited guarantee is a `1919/2000`
approximation on `F_G`. -/
private theorem transfer {n m : ℕ} (G : WeightedGraph n m) (a other : Assignment n)
    (h : IsGWCut G a) : 1919 * (formula G).value other ≤ 2000 * (formula G).value a := by
  rw [value_eq, value_eq]
  have ha := h other
  have hm := cutWeight_le G other
  omega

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

namespace AmenSAT.Public

open AmenSAT.HornCut AmenSAT.PromiseGap AmenSAT.CitedResults

/-- Every clause of `F_G` is a Horn clause. -/
theorem graph_formula_horn {n m : ℕ} (G : WeightedGraph n m)
    (i : Fin (formula G).clauseCount) : ((formula G).formula i).IsHorn :=
  (formula G).horn i

/-- Lemma `lem:score`: every assignment has value `2W + C` on `F_G`. -/
theorem horn_cut_score {n m : ℕ} (G : WeightedGraph n m) (a : Assignment n) :
    (formula G).value a = 2 * totalWeight G + cutWeight G a :=
  value_eq G a

/-- Corollary `cor:decision`: a cut of weight at least `k` exists exactly when `F_G` has
an assignment of value at least `2W + k`. -/
theorem horn_cut_decision {n m : ℕ} (G : WeightedGraph n m) (k : ℕ) :
    (∃ a : Assignment n, k ≤ cutWeight G a) ↔
      ∃ a : Assignment n, 2 * totalWeight G + k ≤ (formula G).value a :=
  decision_iff G k

/-- Theorem `thm:horn-cut`, approximation: a cut with the cited Goemans–Williamson
guarantee is a `1919/2000` approximation on `F_G`. -/
theorem horn_cut_approx {n m : ℕ} (G : WeightedGraph n m) (a : Assignment n)
    (h : IsGWCut G a) (other : Assignment n) :
    1919 * (formula G).value other ≤ 2000 * (formula G).value a :=
  transfer G a other h

/-- The Max-Cut image has a 1919/2000 approximation given the cited cut guarantee. -/
theorem horn_cut_reduction {n m : ℕ} (G : WeightedGraph n m) :
    (∀ a, (formula G).value a = 2 * totalWeight G + cutWeight G a) ∧
    (∀ k, (∃ a : Assignment n, k ≤ cutWeight G a) ↔
      ∃ a : Assignment n, 2 * totalWeight G + k ≤ (formula G).value a) ∧
    ((∃ a, IsGWCut G a) →
      ∃ a, ∀ other, 1919 * (formula G).value other ≤ 2000 * (formula G).value a) := by
  refine ⟨value_eq G, decision_iff G, ?_⟩
  rintro ⟨a, ha⟩
  exact ⟨a, fun other => transfer G a other ha⟩

/-- `0.94615981 < 19/20 ≤ 1919/2000`, without divisions. -/
theorem gap_threshold_arithmetic :
    94615981 * 20 < 19 * 100000000 ∧ 19 * 2000 ≤ 1919 * 20 :=
  threshold_arithmetic

/-- The decision rule of Theorem `thm:ugc-collapse`: a `1919/2000` solver for all
weighted Horn instances decides the `19/20` promise gap. -/
theorem gap_classifier_correct (solve : HornSolver)
    (hApprox : UnrestrictedApproximation solve) :
    DecidesHornGap (gapClassifier solve) :=
  gapClassifier_correct solve hApprox

/-- Under the cited Horn gap hardness, a polynomial-time unrestricted
approximation at 1919/2000 implies P = NP under UGC. -/
theorem ugc_implies_p_eq_np_of_unrestricted_approximation
    (UGC PEqualsNP : Prop) (PolynomialTime : HornGapDecider → Prop)
    (hardness : HornGapHardness UGC PEqualsNP PolynomialTime)
    (solve : HornSolver) (hApprox : UnrestrictedApproximation solve)
    (hTime : PolynomialTime (gapClassifier solve)) : UGC → PEqualsNP :=
  collapse_of_unrestricted_approximation UGC PEqualsNP PolynomialTime hardness solve hApprox hTime

end AmenSAT.Public
