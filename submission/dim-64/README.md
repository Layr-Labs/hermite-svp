# 2-Stage Progressive Fixed-Point Cholesky LLL (`dim-64`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-64`
covering every dimension `1 <= k <= p <= 64` and every eligible basis
`RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `64` | Certified for all `1 <= k <= p <= 64` |
| Worst-case cycles (`W`) | `277,653,334,218,691` (`2.7765e14`) | Tightened restoring-division / Cholesky cycle accounting |
| Peak space (`S`, bits) | `1,486,944` (`185,868` bytes) | Compact 320-bit fixed-point layout |
| Certified length multiplier (`gamma`) | `120 / 1` (`120`) | `alpha_2 = 500000/368999`, `alpha_2^(63/4) <= 120` |
| RV64IM image size | `1,413` instructions (`5,652` bytes) | 2-stage progressive LLL program |

## Algorithm & Key Ideas

1. **2-Stage Progressive LLL Schedule (Dynamic `delta` via `sb + 240`):**
   The RV64IM binary runs the same fixed-point Cholesky LLL loop twice in sequence:
   - **Stage 1 (`delta_1 = 883/1000`, `alpha_1 = 500000/315999`, `d_swap = 883001/1000000`):**
     Starts from the raw input basis and contracts the LLL potential from its Hadamard
     bound using `2^70 * 883001^390 < 1000000^390`, requiring at most
     `maxSwaps1 = 390 * k*(k-1)/2` swaps (`786,240` at `k = 64`).
     The layer-cake cycle budget uses the block certificate `2^40 * 883001^223 < 1000000^223`
     with `cycSwaps1 = 223 * 2804 = 625,292`.
   - **Stage 2 (`delta_2 = 989/1000`, `alpha_2 = 500000/368999`, `d_swap = 989001/1000000`):**
     Tightens the already `alpha_1`-Lovasz-reduced basis to `gamma <= 120` using the
     formal potential-ratio theorem
     `lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz` (in `Submission/Bound.lean`), bounding
     Stage 2 swaps by
     `maxSwaps2Of k = 63 * 69 * ceil(k*(k^2-1)/(6*104))` (`1,825,740` at `k = 64`)
     via `alpha_1^104 <= 2^69` and `2 * 989001^63 < 1000000^63`.

2. **Compact 320-Bit Fixed-Point Cholesky Precision (`P = 320`, `L_MU = 6`, `L_W = 9`):**
   `Submission/FPCholeskyMath.lean` certifies fixed-point Cholesky stability inside
   `P = 320` bits (`12^64 * 10^4 <= 2^320`, `7000 * 18^64 * 2^39 <= 2^320`) with
   `L_MU = 6`, `L_W = 9`, `L_B = 1`, `L_BTMP = 3`.

3. **Cycle Accounting (`W`):**
   - `run_fp_chol_row`'s outer `fc_j` loop charges the exact triangular inner-loop sum
     `Σ_{t<j} t` via `cyFCTri` / `cyFCBudget`.
   - `bi_div_u` skips the leading zero bits of the restoring-division dividend, and
     `du_cmp_branch` / `du_bit_loop` charge every division bit at the exact
     `66 + 36*L` instruction count.

## File Map

- `programs.json`, `claim.json`: 1,413-instruction RV64IM artifact and `(W, S, gamma)` claim.
- `Submission/Bound.lean`: Elementary unimodular GCD + Schur-complement Gram determinant
  proof of `bD_le_alpha_pow_mul_bD_of_lovasz` and
  `lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz` (the progressive-LLL potential-ratio theorem).
- `Submission/FPCholeskyMath.lean`: `P = 320` fixed-point Cholesky soundness and geometric
  error bounds.
- `Submission/GenFPChol.lean`, `Submission/GenFPLLLSteps.lean`, `Submission/GenFPLLL.lean`:
  parameterized `FPParams`, verified Cholesky row/size-reduction loops, dynamic `sb + 240`
  threshold load, generalized `phiMin` potential loop, and 2-stage `run_fplll_main`.
- `RiscvMain.lean`: Top-level `HermiteSVP.RiscvChallenge.certificate` combining the Stage 1
  Hadamard bound, Stage 2 progressive LLL bound, and Hermite factor certification (`120/1`).

## Proof and verification

The certificate uses only standard Lean foundations and contains no `sorry`, `admit`,
`axiom`, `native_decide`, `implemented_by`, or `unsafe`. It has been built and checked in
the challenge's detached Colab Lean workspace via `nanoclimb-eval`, with the artifact
regenerated from `programs.json` and every claimed bound matching `claim.json` exactly.
