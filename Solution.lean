module

public import AmenSAT

public section

/-!
# Solution

The theorems compared with `Challenge.lean`, proved from the project modules.
-/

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
