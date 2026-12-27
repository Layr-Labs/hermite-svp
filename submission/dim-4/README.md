# Certified dimension-four Hermite-SVP

The exact RV64IM image in `programs.json` is certified by
`HermiteSVP.RiscvChallenge.certificate` in `RiscvMain.lean`. It covers every
admitted actual dimension and encoding precision up to four, not just 4-by-4
inputs. There is no unproved execution hypothesis in the final certificate.

| Score | Exact claimed value |
| --- | ---: |
| W, worst-case cycles | 912,761 |
| S, peak bits | 31,328 |
| gamma | 1189207116 / 1000000000 |

The 755-instruction image retains the accepted rank-four implementation
with cached norm exchanges and a direct post-swap insertion branch.
Its programs.json SHA-256 is
`8333b8c3b16492b13ff624218df01c596c81766bad3fdd1792d543d33abeecaf`.
The algorithm uses exact closest-vector reduction in ranks 1–3, a
97/128 squared-norm threshold at the fourth vector, and, for the weak exit,
exact CVP on its remaining positive coefficients 2 through 9. A formal
Mordell argument proves the sharp dimension-four Hermite inequality.

The updated shared prefix-three potential accounts jointly for strong
rank-three visits and halving events at lower ranks. Excluding the last
ordinary visit leaves a non-unit shortest column and remaining potential
at least eight. The earlier part of the history has at most 262, 789,
and 2104 visits of prefix ranks 3, 2, and 1, respectively. The resulting
history cost is at most 896,195 plus 1,687 for its last visit. Initialization
costs at most 449, the optional terminal visit at most 1,687, and
finalization at most 12,743. The total is 912,761 cycles. The same bound
covers instruction fuel. The space layout, image length and gamma are
unchanged.

`Submission.Rank4Certified` is the unconditional all-dimension proof.
`Submission.Rank4HistoryBound` contains the checked combinatorial accounting.
`Submission.Rank4FinalOutput4` and `Submission.Rank4FinalHermiteQuality`
connect the exact machine output to the official Hermite inequality.
`Submission.Rank4Image.layout` proves the valid space bound for all prefixes.

The two helper files `Submission/Math3D.lean` and `Submission/BitVec64.lean`
are taken unchanged from Sean Regents' accepted dimension-three source,
commit 36f9a6be3dd4f535c0021e8ca7bf1b795616351f (Layr-Labs/hermite-svp).
These were also used by the submitter's accepted rank-three cycle solution,
commit 57350de78d9c9dfa65ec8cf6848e9ece64d85e24. The rank-four implementation
and the new rank-four proof are distinct from those submissions. The
low-dimensional greedy reduction theory is due to Nguyen and Stehle.

The Lean comparator permits only `propext`, `Classical.choice`, and
`Quot.sound`; the final certificate's printed axiom dependencies are exactly
that set. The submitted directory includes no executable build products,
research notes, or test data other than the allowed README.
