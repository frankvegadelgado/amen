module

public import AmenSAT.HornCut
public import AmenSAT.PromiseGap

@[expose] public section

/-!
# Published results used as explicit hypotheses

Two steps of the paper rest on published theorems whose proofs are not formalized here.
This module states exactly what the paper uses from them, as hypotheses with references,
and proves what follows from them.

* `IsGWCut`: the cut returned by the Goemans--Williamson semidefinite rounding
  [Goemans and Williamson, J. ACM 42 (1995)] with the derandomization of Mahajan and
  Ramesh [SIAM J. Comput. 28 (1999)] and a fixed precision allowance:
  `cut ≥ (1757/2000) · maxcut`. `transfer` proves that such a cut is a `1919/2000`
  approximation on `F_G` (Theorem `thm:horn-cut`).
* `HornGapHardness`: the hardness of the `19/20` promise gap obtained from
  Brakensiek--Huang--Zwick, Theorem 5.12 (https://arxiv.org/abs/2310.12911).
  `collapse_of_unrestricted_approximation` proves the implication of Theorem
  `thm:ugc-collapse` from it.

The Unique Games Conjecture, the class equality `P = NP` and polynomial running time are
not modelled: they enter as two propositions and one predicate.
-/

namespace AmenSAT.CitedResults

open AmenSAT.HornCut AmenSAT.PromiseGap

/-- The cut guarantee supplied by Goemans–Williamson with
Mahajan–Ramesh derandomization and fixed precision slack. -/
def IsGWCut {n m : ℕ} (G : WeightedGraph n m) (a : Assignment n) : Prop :=
  ∀ other, 1757 * cutWeight G other ≤ 2000 * cutWeight G a

/-- Theorem `thm:horn-cut`: a cut with the cited guarantee is a `1919/2000`
approximation on `F_G`. -/
theorem transfer {n m : ℕ} (G : WeightedGraph n m) (a other : Assignment n)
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
theorem collapse_of_unrestricted_approximation
    (UGC PEqualsNP : Prop) (PolynomialTime : HornGapDecider → Prop)
    (hardness : HornGapHardness UGC PEqualsNP PolynomialTime)
    (solve : HornSolver) (hApprox : UnrestrictedApproximation solve)
    (hTime : PolynomialTime (gapClassifier solve)) : UGC → PEqualsNP := by
  intro hUGC
  exact hardness hUGC (gapClassifier solve) hTime (gapClassifier_correct solve hApprox)

end AmenSAT.CitedResults
