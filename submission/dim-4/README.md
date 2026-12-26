# Certified dimension-four Hermite-SVP

The exact RV64IM image in `programs.json` is certified by
`HermiteSVP.RiscvChallenge.certificate` in `RiscvMain.lean`. It covers every
admitted actual dimension and encoding precision up to four, not just 4-by-4
inputs. There is no unproved execution hypothesis in the final certificate.

| Score | Exact claimed value |
| --- | ---: |
| W, worst-case cycles | 1,023,941 |
| S, peak bits | 31,328 |
| gamma | 1189207116 / 1000000000 |

The 755-instruction image is unchanged from the rank-four cycles research
prototype. Its programs.json SHA-256 is
`93f04fde82e19347b9fb28267c952b9f50cd35037747c1b2f215780e8aa64c0f`.
The algorithm uses exact closest-vector reduction in ranks 1–3, a
97/128 squared-norm threshold at the fourth vector, and, for the weak exit,
exact CVP on its remaining positive coefficients 2 through 9. A formal
Mordell argument proves the sharp dimension-four Hermite inequality.

The independent 128/97, rank-two half-product, and Gauss half-product
arguments yield upper bounds of 269, 952, and 2479 respectively on continued
visits of prefix ranks 3, 2, and 1. Their charged cycles are at most
1,009,052 in total. Initial copying/sorting/dispatch costs at most 449,
optional terminal visit at most 1697, and all finalization at most 12,743.
The sum is 1,023,941. The Lean proof also bounds instruction fuel by the same
number and proves successful execution under the official memory regions.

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
