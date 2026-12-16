# Formalization notes

This document states what the Lean development proves, what it takes from the
literature as explicit hypotheses, and what it does not touch.

## Main result: a 1919/2000 approximation on the Max-Cut image

Theorem `thm:horn-cut` of the paper: the family `{F_G}` of weighted MAX {1,2}-HORN-SAT instances obtained from weighted Max-Cut has a deterministic polynomial-time `1919/2000` approximation, and exact optimization on it is NP-hard. The main theorem in Lean is `AmenSAT.Public.horn_cut_reduction`, a conjunction of: every assignment has value `2W + C` on `F_G` (Lemma `lem:score`); a cut of weight at least `k` exists exactly when `F_G` has an assignment of value at least `2W + k` (Corollary `cor:decision`); and if some cut `C` satisfies `1757 C' <= 2000 C` for every cut `C'`, then some assignment `a` satisfies `1919 val(b) <= 2000 val(a)` for every assignment `b`. The cut guarantee is the cited hypothesis `IsGWCut`.

The second theorem, `AmenSAT.Public.ugc_implies_p_eq_np_of_unrestricted_approximation`, is Theorem `thm:ugc-collapse`: from the cited gap hardness, a solver of ratio `1919/2000` on all weighted Horn instances and the polynomial running time of the classifier built from it, the Unique Games Conjecture implies `P = NP`.

## Toolchain

The development builds with Lean `v4.35.0-rc2` and the Mathlib tag `v4.35.0-rc2`, as the Palomar comparator requires.

## Proved in Lean

* `Syntax`: Boolean assignments, signed literals and clauses of one or two literals. A clause is a pair of literals and a doubled literal represents a unit. `Clause.IsHorn` says that a clause has at most one distinct positive literal.
* `WeightedHorn`: a weighted instance (`WeightedHorn`: clauses, natural-number weights, and a proof that every clause is Horn) and the total weight of the satisfied clauses (`WeightedHorn.value`).
* `HornCut`: a graph is a list of `m` weighted edges given by their endpoints (`WeightedGraph`). `formula` is `F_G` with `4m` clauses, each carrying the weight of its edge; its field `horn` proves that every clause is Horn. `edge_value` proves that the four clauses of an edge of weight `w` have value `2w` or `3w`, `value_eq` that every assignment has value `2W + C` (Lemma `lem:score`), `cutWeight_le` that `C <= W`, and `decision_iff` the decision equivalence (Corollary `cor:decision`).
* `PromiseGap`: `UnrestrictedApproximation solve` says that the solver has ratio `1919/2000` on every weighted Horn instance; `DecidesHornGap` is the `19/20` promise gap of Section `sec:gap`; `gapClassifier solve` accepts when `19 k <= 20 val(solve F)`. `gapClassifier_correct` proves that the classifier accepts every instance of optimum at least `k` and rejects every instance of optimum below `19k/20` (the decision rule in the proof of Theorem `thm:ugc-collapse`). `threshold_arithmetic` proves `0.94615981 < 19/20 <= 1919/2000` without divisions.
* `CitedResults`: `transfer` proves that a cut with the guarantee `IsGWCut` is a `1919/2000` approximation on `F_G` (the inequality `2000(2W + C) - 1919(2W + C*) >= 162(W - C*) >= 0` of Theorem `thm:horn-cut`, from `value_eq` and `cutWeight_le`). `collapse_of_unrestricted_approximation` proves the implication of Theorem `thm:ugc-collapse` from the hypothesis `HornGapHardness` and `gapClassifier_correct`.
* `Challenge.lean` repeats the definitions and states the eight compared theorems in the namespace `AmenSAT.Public`; `Solution.lean` proves them from the modules. `scripts/Smoke.lean` evaluates the classifier and `F_G` on two small instances.

## Taken from the literature (hypotheses, not proved)

| Result | Reference | Lean form |
| --- | --- | --- |
| Semidefinite rounding of Max-Cut with ratio above `0.8785` | Goemans and Williamson, J. ACM 42 (1995) | `IsGWCut` |
| Derandomization of the rounding in polynomial time | Mahajan and Ramesh, SIAM J. Comput. 28 (1999) | `IsGWCut` |
| NP-completeness of Simple Max-Cut | Garey, Johnson and Stockmeyer, Theoret. Comput. Sci. 1 (1976) | text only |
| UG-hardness of weighted MAX {1,2}-HORN-SAT above `0.94615981`, giving the `19/20` promise gap | Brakensiek, Huang and Zwick (SODA 2024), Theorem 5.12 | `HornGapHardness` |
| The Unique Games gap theorem | OpenAI, The Unique Games Theorem (preprint, 2026), Theorem 1.1 | the proposition `UGC` |

Lean states the existence of the cut; the algorithm, its running time and its analysis are in the references and are not formalized. The theorems `horn_cut_approx` and `horn_cut_reduction` therefore say: if the cited guarantee holds for a cut, the corresponding assignment has the stated ratio on `F_G`.

## Not formalized

* The Unique Games Conjecture and the class equality `P = NP`. They are the propositions `UGC` and `PEqualsNP` of the second theorem, and polynomial running time is the predicate `PolynomialTime` on deciders. The polynomial running time of the classifier built from a polynomial-time solver is the hypothesis `hTime`.
* The gap reduction behind `HornGapHardness` and the complementary Horn convention of Brakensiek, Huang and Zwick.
* Statements of the paper that are not stated in Lean:
  - Theorem `thm:horn-cut`: the polynomial-time algorithm and the NP-hardness of exact optimization; Lean has the ratio of a given cut and the decision equivalence.
  - Remark `rem:family`: the merged weights and the recovery of the graph from the formula.
  - Rational weights: Lean uses natural-number weights, as in the scaling step of Section `sec:gap`.
