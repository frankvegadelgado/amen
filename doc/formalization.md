# Formalization notes

`AmenSAT.Syntax` defines Boolean assignments and one- or two-literal Horn clauses. A doubled literal represents a unit. `AmenSAT.CitedResults` defines weighted instances and the `19/20` promise gap. It proves that comparing the returned weight with the gap cutoff correctly classifies the promised cases when the solver guarantees ratio `1919/2000` over all weighted Horn instances.

`AmenSAT.HornCut` constructs the weighted graph-derived family and proves that every assignment has value twice the total edge weight plus the weight of its cut. The weighted Max-Cut approximation guarantee appears as an explicit premise in the proof of the `1919/2000` transfer.

The second theorem in `Challenge.lean` derives `P = NP` under UGC, using the classifier, a polynomial-time hypothesis, and the hardness premise obtained from Brakensiek–Huang–Zwick, Theorem 5.12. The complexity propositions and the polynomial-time predicate are parameters. The manuscript cites OpenAI's Theorem 1.1 for the Unique Games gap theorem. `Solution.lean` proves the challenge using the modular proof in `AmenSAT.CitedResults`.
