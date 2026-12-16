module

public import AmenSAT.WeightedHorn

@[expose] public section

/-!
# The 19/20 promise gap and its classifier

The promise problem of Section `sec:gap` of the paper: given a weighted Horn instance `F`
and a threshold `k`, accept when some assignment has value at least `k` and reject when
every assignment has value below `19k/20`.

`gapClassifier solve` runs a solver and accepts when the returned assignment has value at
least `19k/20`. `gapClassifier_correct` proves that it decides the promise problem when
the solver has ratio `1919/2000` on every weighted Horn instance (the decision rule in
the proof of Theorem `thm:ugc-collapse`). `threshold_arithmetic` holds the two numerical
comparisons of that proof, `0.94615981 < 19/20 ≤ 1919/2000`, in division-free form.
-/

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
theorem gapClassifier_correct (solve : HornSolver)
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
theorem threshold_arithmetic :
    94615981 * 20 < 19 * 100000000 ∧ 19 * 2000 ≤ 1919 * 20 := by
  constructor <;> omega

end AmenSAT.PromiseGap
