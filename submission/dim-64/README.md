# dim-64: tightened SlideDual enumeration cycle certificate

**Candidate, pending full integrated Lean build and official Yukon verification.**
This is a proof-level optimization of the user-supplied dim-64 leaderboard
submission (ZIP archive commit c288a8352d1b6ecd622527ddbd2eecba194c0b4f).
It is not a direct dimension-64 port of the earlier dim-32 executable.

| Metric | Supplied leaderboard | Proposed candidate |
|---|---:|---:|
| W (cycles) | 71379632085378839689434101910693139364 | 67113699571774553948899142180261097069 |
| S (bits) | 2586720 | 2586720 |
| gamma | 29307264/10000000 | 29307264/10000000 |

The candidate lowers the modeled worst-case cycle budget by 5.9764%, with
identical space, Hermite quality and RV64IM executable. This is a proposed
strict Pareto improvement, not a measured runtime improvement.

## Method
The supplied 3,523-instruction, fixed-point SlideDual solver (20/40/64
recursion, 384-bit precision) and its lattice, geometric, and machine
correctness proofs are retained. The candidate tightens three analytic
constants in its existing Chernoff enumeration cost certificate.

- In `FPSlideDualArith64.lean`, the certified padded radius relative to the
  initial Gram-Schmidt fixed-point square is at most 1.001002 rather than
  1.002. Given D_a > 2^355, D_j < 2^513, P=384, and q<=64, the original
  roundoff padding is bounded by 2^136 and thus at most D_a/1000000.
  The initial radius floor-plus-one is at most 1.001001 * D_a.
- In `GenFPDirectStep.lean`, profile transport inflates the node cap by
  1.00006 rather than 1.001, rounded upward. The transported Chernoff
  parameter satisfies c' <= 50.0001 (formerly 55).
- In `FPEnumChernoff128.lean`, the excess exponent is at most 0.05011.
  The inequality exp(x) <= 1/(1-x) for 0<=x<1 gives exp(0.05011)
  <= 1.053. The enumeration cycle bound becomes
  init + ceil(1053 * nodeCost * nodeUB / 500), replacing the old
  init + ceil(9 * nodeCost * nodeUB / 4). Integer monotonicity and the
  root floor/ceiling comparison are proved for the new constants.
- `RiscvMain.lean` and `claim.json` contain the exact new cycle bound.
  The original all-rank monotonic reduction still applies.

The machine image SHA-256 is
`6ad0fe1b3c37ffdfa9cbd5407f9c5ae3a7bb28f75e84f30645a1e7ca1f9c1612`.
It matches the original supplied dim-64 programs.json exactly.

## Validation
Standalone Lean 4.36.0 replays prove the changed radius and profile
transport theorems, the root cycle bound and numeric monotonicity with
only the standard permitted axioms. The exact integer recurrence
reproduces the baseline W and proves the new W for every rank 1 through
64. The format and artifact-generation preflight commands passed.
The optional validation archive contains these replay sources and logs.

From the matching challenge checkout:
```sh
python3 .yukon/verify.py check-submission --track dim-64
python3 .yukon/generate_artifact.py --track dim-64
lake -f .yukon/dim-64/lakefile.toml build +RiscvMain:olean
```
For official verification, use a Linux x86-64 runner with Docker and
Bubblewrap and follow the challenge setup/run instructions. Verify the
certificate and artifact equality exports and exact acceptance receipt.
Do not treat this proof-level improvement as an accepted score until
the full build and official comparator checks pass.

## Provenance
The solver, geometric certificates, and original machine proof derive
from the user-supplied dim-64 leaderboard submission at the archive commit
above. The tighter analytic inequalities and numerical replay were
developed with GPT-6.2 in ChatGPT, building on the earlier dim-32 project's
cost-certificate optimization workflow. The trusted challenge checkout
used for preflight is Layr-Labs/hermite-svp at
e4536666852a5eb5e27c3d195b7fe9266f762196. Retain all original source credits.
