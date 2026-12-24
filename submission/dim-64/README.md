# 2-Stage Progressive Fixed-Point Cholesky LLL (`dim-64`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-64`
covering every dimension `1 <= k <= p <= 64` and every eligible basis
`RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `64` | Certified for all `1 <= k <= p <= 64` |
| Worst-case cycles (`W`) | `145,054,028,752,979` (`1.4505e14`) | 256-bit dividend high-limb skip in `bi_div_u` plus tightened bit-loop/cmp-branch cycle accounting |
| Peak space (`S`, bits) | `1,486,944` (`185,868` bytes) | Compact 320-bit fixed-point layout |
| Certified length multiplier (`gamma`) | `226 / 1` (`226`) | `alpha_2 = 141045/100000`, `alpha_2^(63/4) <= 226` |
| RV64IM image size | `1,413` instructions (`5,652` bytes) | 2-stage progressive LLL program |

## Algorithm & Key Ideas

1. **2-Stage Progressive LLL Schedule (Dynamic `delta` via `sb + 240`):**
   The RV64IM binary runs the same fixed-point Cholesky LLL loop twice in sequence:
   - **Stage 1 (`delta_1 = 800/1000`, `alpha_1 = 182151/100000`, `d_swap = 4001/5000`):**
     Starts from the raw input basis and contracts the LLL potential from its Hadamard
     bound using the direct pow certificate `2^70 * 4001^218 < 5000^218`, requiring at
     most `maxSwaps1 = 218 * k*(k-1)/2` swaps (`439,488` at `k = 64`).
   - **Stage 2 (`delta_2 = 960/1000`, `alpha_2 = 141045/100000`, `d_swap = 96001/100000`):**
     Tightens the already `182151/100000`-Lovasz-reduced basis to `gamma <= 226` using the
     formal potential-ratio theorem
     `lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz` (in `Submission/Bound.lean`), bounding
     Stage 2 swaps by `maxSwaps2Of k = 17 * 45 * ceil(k*(k^3-1)/(6*52))` (`642,600` at
     `k = 64`) via `(182151/100000)^52 <= 2^45` and `2 * 96001^17 < 100000^17`.

2. **Compact 320-Bit Fixed-Point Cholesky Precision (`P = 320`, `L_MU = 6`, `L_W = 9`):**
   `Submission/FPCholeskyMath.lean` certifies the generalized `alpha <= 183/100`
   fixed-point Cholesky stability inside `P = 320` bits (`12^64 * 10^4 <= 2^320`,
   `7000 * 18^64 * 2^39 <= 2^320`), and sharpens the Lovasz/swap error budget from
   `1/1000` to `1/1000000` using `12^64 * 2^88 <= 2^320`, with `L_MU = 6`, `L_W = 9`,
   `L_B = 1`, `L_BTMP = 3`.

3. **Tightened Cycle Accounting (`W` cut at unchanged `S`, `gamma`, and program):**
   - `run_fp_chol_row`'s outer `fc_j` loop charges the exact triangular inner-loop
     sum `Σ_{t<j} t` via `cyFCTri` / `cyFCBudget`.
   - `bi_div_u` starts its restoring bit loop at bit `64*M - 257` (`ADDI x16,x16,-257`
     at PC 352), skipping the 256 always-zero leading bits of the `R_row * 2^P` dividend.
   - `du_cmp_branch` and `du_bit_loop` cycle bounds are tightened to the exact
     branch budgets (`39 + 25*L` and `3 + rem*(66 + 36*L)`), charging every division
     bit at the real 66+36*L instruction count.
   All cuts are proof-only apart from the single PC-352 immediate patch, and
   `RiscvMain.cycleBound` is updated to the exact recomputed value.

## File Map

- `programs.json`, `claim.json`: 1,413-instruction RV64IM artifact and `(W, S, gamma)` claim.
- `Submission/Bound.lean`: Elementary unimodular GCD + Schur-complement Gram determinant
  proof of `bD_le_alpha_pow_mul_bD_of_lovasz` and
  `lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz` (the progressive-LLL potential-ratio theorem).
- `Submission/FPCholeskyMath.lean`: `P = 320` fixed-point Cholesky soundness and geometric
  error bounds for `alpha <= 183/100`.
- `Submission/GenFPChol.lean`, `Submission/GenFPLLLSteps.lean`, `Submission/GenFPLLL.lean`:
  parameterized `FPParams`, verified Cholesky row/size-reduction loops, dynamic `sb + 240`
  threshold load, generalized `phiMin` potential loop, and 2-stage `run_fplll_main`.
- `RiscvMain.lean`: Top-level `HermiteSVP.RiscvChallenge.certificate` combining the Stage 1
  Hadamard bound, Stage 2 progressive LLL bound, and Hermite factor certification (`226/1`).

## Proof and verification

The certificate uses only standard Lean foundations and contains no `sorry`, `admit`,
`axiom`, `native_decide`, `implemented_by`, or `unsafe`. It has been built and checked in
the challenge's detached Colab Lean workspace via `python3 eval.py` and
`nanoclimb-eval`, with the artifact regenerated from `programs.json` and every claimed
bound matching `claim.json` exactly.
