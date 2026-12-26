# Zero-Drift Reciprocal-Cache `invD[j]` + Native `3x1` `fl_updb` + Register-Held `5x5` `bi_mul_s5` + In-Place `reuse-io` + Per-Index `bD(j)` 1-Stage FP-LLL (`dim-64`, `gamma = 970.13`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-64` covering every dimension `1 <= k <= p <= 64` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `64` | Certified for all `1 <= k <= p <= 64` |
| Worst-case cycles (`W`) | `1,727,732,490,447` (`2^40.652`) | Tightened Lovasz schedule: `delta = 1763/1965`, `d_swap = 35260393/39300000` |
| Peak space (`S`, bits) | `935,072` (`114.14 KiB`, `< 1 Mb`) | In-place `reuse-io` transpose, compact `P = 192` fixed point |
| Certified length multiplier (`gamma`) | `97013 / 100` (`970.13`) | One-stage LLL with `alpha = 1547533/1000000` |
| RV64IM image size | `1,487` instructions (`5,948` bytes) | `program_sha256`: `6edb83e500b0f63ddf44af2aa7907b5bf3072256e2df641647c4665d0341282c` |

## Algorithm & Key Innovations

1. **Per-Index `bD(j)` Weighted Swap-Cascade Potential (`GenFPLLL.lean`, `cyPhi`, `cyFPLLLAt`):**
   Each leading principal Gram minor `bD(B, j)` (`1 <= j < k`) is preserved across size-reduction and across swaps at indices `m != j` (`bD_rowSwap_adj_ne`), and shrinks strictly by `< d_swap_num / d_swap_den` on swaps at index `j` (`lll_swap_decreases_bD`). Tracking per-index swap budgets `sw(j)` with an exact zero-slack telescoping cycle potential `cyPhi k i cached sw` that separates pre-branch work (`cyPreFresh`, `cyLovChk`) from branch cost: each swap at index `j ≥ 2` is charged the cheap `cySwapCas` cascade (`1,024` cycles) rather than the worst-case `cyPassAt`/`cySwap1` maximum, and a swap at `j` only pays one cached re-entry pass at `j - 1` (`cyD k j = cyPreFresh k j + cySwapCas k + cyLovChk + cyPassAt (j - 1)`).
2. **Native Signed `3x1` `fl_updb` Leaf (`GenFPLLLSteps.lean`, `PC 1045..1088`):**
   Dedicated 36-instruction (`41` cycles/column) register-held signed `3x1` multiply-subtract leaf reading `q[0..2]` directly from `slot 4`, cutting `cyFPUpdb(64)` from `138,763` to `2,634` cycles (**`52.7x` faster**).
3. **Register-Held `5x5` Baugh-Wooley `bi_mul_s5` (`BigIntMulS.lean`, `PC 458..513`):**
   Replaces the `O(L^2)` sign-magnitude `bi_mul_s` wrapper (`2,534` cycles at `L = 5`) with an unrolled 56-instruction register-held Baugh-Wooley `5x5` signed multiplier (`329` cycles, **`7.70x` faster**).
4. **In-Place `reuse-io` Transpose Inside `regions.input` (`FPHelpers.lean`, `GenFPLLL.lean`, `PC 1350..1369`):**
   Since `inL = FP_L_B = 1` for all `p <= 64`, the basis matrix `B` is transposed in place directly inside `regions.input` (`bBase = inBase + 8`, `bStride = 8 * k`), eliminating the duplicate `k * k * FP_L_B` scratch copy (`4,096` words = `262,144` bits) and bringing total peak space `S` down to `935,072` bits.
5. **Tightened Single-Stage Fixed-Point Schedule (`1763/1965`):**
   - `delta = 1763/1965`, `alpha = 1547533/1000000`, `d_swap = 35260393/39300000`, `gamma = 97013/100`.
   - The Cholesky error analysis is carried with `alpha <= 96721/62500 = (311/250)^2` and geometric bases `933/200 = (15/4)*(311/250)` and `1244/625 = (8/5)*(311/250)`, each verified against the `P = 192` precision budget.
   - Per-index Hadamard swap budgets `sw1(j) = 448 * j` via `2^70 * (35260393/39300000)^448 < 1`.

## File Map

- `programs.json`, `claim.json`: 1,487-instruction RV64IM artifact (`6edb83e5...`) and certified `(W, S, gamma)` claim.
- `Submission/BigIntMulS.lean`: Verified register-held `5x5` Baugh-Wooley `bi_mul_s5` (`329` cycles).
- `Submission/Bound.lean`: Unimodular GCD + Schur-complement proof of `bD_le_alpha_pow_mul_bD_of_lovasz`.
- `Submission/FPCholeskyMath.lean`: Compact `P = 192`, `S_INV = 2^272` reciprocal-cache Cholesky error bounds at the tightened schedule.
- `Submission/GenFPChol.lean`, `Submission/GenFPLLLSteps.lean`, `Submission/GenFPLLL.lean`: Native `3x1` `fl_updb`, in-place `reuse-io` transpose, exact per-index cycle bounds (`cyPhi`), and `run_fplll_main` proof.
- `RiscvMain.lean`: Top-level `HermiteSVP.RiscvChallenge.certificate` and `image_matches_artifact` proofs.
