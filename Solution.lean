module

public import AmenSAT.HornCut

public section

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
