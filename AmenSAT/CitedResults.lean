module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import AmenSAT.Syntax

@[expose] public section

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

theorem gapClassifier_correct (solve : HornSolver) (hApprox : UnrestrictedApproximation solve) :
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
theorem collapse_of_unrestricted_approximation
    (UGC PEqualsNP : Prop) (PolynomialTime : HornGapDecider → Prop)
    (hardness : HornGapHardness UGC PEqualsNP PolynomialTime)
    (solve : HornSolver) (hApprox : UnrestrictedApproximation solve)
    (hTime : PolynomialTime (gapClassifier solve)) : UGC → PEqualsNP := by
  intro hUGC
  exact hardness hUGC (gapClassifier solve) hTime (gapClassifier_correct solve hApprox)

end AmenSAT.CitedResults
