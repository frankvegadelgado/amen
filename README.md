# AmenSAT: weighted Max-Horn-SAT approximation and a conditional P = NP consequence

Lean 4 formalization for *Weighted Max-Horn-SAT approximation and a conditional P = NP consequence* (`doc/paper.tex`). `formalization.yaml` is the machine-readable inventory; this file explains it.

## Main result: a 1919/2000 approximation on the Max-Cut image

For a graph `G` with edge weights, the formula `F_G` has one variable per vertex and, for every edge `uv` of weight `w`, the units `(x_u)` and `(x_v)` and two copies of `(¬x_u ∨ ¬x_v)`, all of weight `w`. Every assignment has value `2W + C`, where `W` is the total edge weight and `C` is the weight of the cut induced by the assignment. Hence a cut of weight at least `k` exists exactly when `F_G` has an assignment of value at least `2W + k`, and a cut with the Goemans–Williamson guarantee `2000 C ≥ 1757 C*` is a `1919/2000` approximation on `F_G` (Theorem `thm:horn-cut`). Exact optimization on this family is NP-hard. The main theorem in Lean is `AmenSAT.Public.horn_cut_reduction`, the conjunction of the score identity, the decision equivalence and the approximation transfer.

## Second result: the conditional consequence

Under the Unique Games Conjecture, a deterministic polynomial-time `1919/2000` approximation for unrestricted weighted MAX {1,2}-HORN-SAT would imply `P = NP` (Theorem `thm:ugc-collapse`). Lean checks the decision rule for the `19/20` promise gap (`gap_classifier_correct`) and derives the implication from the cited hardness and runtime hypotheses (`ugc_implies_p_eq_np_of_unrestricted_approximation`).

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves, what is cited, what is not formalized. |
| `formalization.yaml` | Module inventory with the status of each module. |
| `AmenSAT/` | Lean 4 modules (table below). |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | The compared statements, their proofs from the modules, and the Comparator configuration. |
| `scripts/` | `check-lean-sources.py`, `verify-comparator.sh`, `Smoke.lean`. |

## Lean modules

| Module | Status | What it contains |
| --- | --- | --- |
| `Syntax` | formalized | Boolean assignments, signed literals, clauses of one or two literals, the Horn property. |
| `WeightedHorn` | formalized | Weighted MAX {1,2}-HORN-SAT instances and the value of an assignment. |
| `HornCut` | formalized | The formula `F_G`, the score identity `2W + C` (`value_eq`), `C ≤ W` (`cutWeight_le`), the decision equivalence (`decision_iff`). |
| `PromiseGap` | formalized | Solvers, deciders, the `19/20` promise gap, the classifier and its correctness (`gapClassifier_correct`), `0.94615981 < 19/20 ≤ 1919/2000` (`threshold_arithmetic`). |
| `CitedResults` | hypotheses | The Goemans–Williamson/Mahajan–Ramesh cut guarantee (`IsGWCut`) and the Brakensiek–Huang–Zwick gap hardness (`HornGapHardness`) as explicit hypotheses, with the `1919/2000` transfer (`transfer`) and the conditional implication (`collapse_of_unrestricted_approximation`) proved from them. |

## Compared theorems

All in the namespace `AmenSAT.Public` (`Challenge.lean`, `Solution.lean`, `comparator.json`).

| Theorem | Paper |
| --- | --- |
| `graph_formula_horn` | `F_G` is a Horn formula (Definition `def:formula`). |
| `horn_cut_score` | Lemma `lem:score`. |
| `horn_cut_decision` | Corollary `cor:decision`. |
| `horn_cut_approx` | Theorem `thm:horn-cut`, from `2000 C ≥ 1757 C*` to the ratio `1919/2000`. |
| `horn_cut_reduction` | Main theorem: Lemma `lem:score`, Corollary `cor:decision` and Theorem `thm:horn-cut` together. |
| `gap_threshold_arithmetic` | `0.94615981 < 19/20 ≤ 1919/2000`. |
| `gap_classifier_correct` | Decision rule in the proof of Theorem `thm:ugc-collapse`. |
| `ugc_implies_p_eq_np_of_unrestricted_approximation` | Theorem `thm:ugc-collapse`. |

## Cited, not proved

- Goemans–Williamson rounding and Mahajan–Ramesh derandomization (cut `≥ 0.8785 · maxcut`).
- Garey–Johnson–Stockmeyer, NP-completeness of Simple Max-Cut.
- Brakensiek–Huang–Zwick, *Tight approximability of MAX 2-SAT and relatives, under UGC*, Theorem 5.12.
- OpenAI, *The Unique Games Theorem*, Theorem 1.1. The Unique Games Conjecture is not formalized.

## Not formalized in Lean

- The weighted Max-Cut solver and its running time: Lean proves the ratio of a given cut with the cited guarantee, not that an algorithm produces it.
- The NP-hardness of exact optimization on `{F_G}`: Lean proves the decision equivalence; the NP-completeness of Simple Max-Cut is cited.
- Remark `rem:family` (merged weights and the recovery of the graph from the formula).
- The Unique Games Conjecture, `P = NP` and polynomial running time: they are two propositions and one predicate in the Lean statements, and the gap hardness is a hypothesis.

## Toolchain

Lean `v4.35.0-rc2` with Mathlib tag `v4.35.0-rc2` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`). The Palomar comparator requires this toolchain or later.

## Building and verifying

```bash
lake build
lake env lean scripts/Smoke.lean
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```

`scripts/verify-comparator.sh` runs the Comparator check used in CI; it needs Linux with Bubblewrap.
