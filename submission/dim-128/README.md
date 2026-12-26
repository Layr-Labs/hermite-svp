# `2^49.31`-Cycle, `4.033 Mb` Ultra-Compact 1-Limb FP-LLL: `P = 320`, 1-Bit Shifted `MU` (`L_MU = 5`), Register-Held `8x8` Baugh-Wooley `bi_mul_s8`, In-Place `reuse-io`, and 2-Stage Progressive Schedule (`976 -> 997`, `dim-128`, `gamma = 10986`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-128` covering every dimension `1 <= k <= p <= 128` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `128` | Certified for all `1 <= k <= p <= 128` |
| Worst-case cycles (`W`) | `698,679,719,784,872` (`2^49.312`) | **`18.03x` faster** than `30786948` (`2^53.484`, `gamma = 13,744`) and faster than `31225220` (`700.733T`) |
| Peak space (`S`, bits) | `4,032,992` (`492.31 KiB`, `4.033 Mb`) | **`426,624` bits smaller** (`-9.57%`) than `30786948` (`4,459,616`) and **`1,108,416` bits smaller** (`-21.56%`) than `31225220` (`5,141,408`) |
| Certified length multiplier (`gamma`) | `10986 / 1` (`10,986`) | Strictly tighter than `30786948` (`13,744`), matching `31225220` (`10,986`) |
| RV64IM image size | `1,787` instructions (`7,148` bytes) | `program_sha256`: `9407fd20744c3fa24c2c4da3f1fd8bfdc790c54c506b13da302141f9ca61e8c3` |

## Algorithm & Key Innovations

1. **1-Bit Shifted `MU` Storage (`P = 320`, `FP_L_B = 1`, `FP_L_BTMP = 4`, `FP_L_MU = 5`, `FP_L_W = 8`):**
   Stores `MU_stored[i, j] = floor(MU[i, j] / 2)` in 5 signed 64-bit limbs (`[-2^319, 2^319 - 1]`), packing the entire `8,128`-entry lower triangle into `40,640` words (`-1.040 Mb` vs `L_MU = 7`) with verified 28-cycle `mu_load_shl1` and 27-cycle `mu_store_shr1` leaf helpers (`Submission/MuShift.lean`).
2. **Register-Held `8x8` Baugh-Wooley `bi_mul_s8` (`Submission/BigIntMulS.lean`):**
   Unrolled register-held `8x8` signed multiplier keeping all 8 upper accumulator limbs in RV64IM registers, completing signed `L = 8` multiplication in `835` cycles (`1.51x` faster than `L = 10` `1,265` cycles).
3. **Native Signed `4x1` `fl_updb` Leaf & `1x1` Leaf Gram (`Submission/GenFPGram.lean`, `Submission/GenFPLLLSteps.lean`):**
   Exact 28-instruction `1x1` Gram inner product (`21 + 15*k` cycles) and unrolled `4x1` multiply-subtract leaf (`8,076` cycles at `k = 128`).
4. **In-Place `reuse-io` Transpose Inside `regions.input` (`Submission/FPHelpers.lean`, `Submission/GenFPLLL.lean`):**
   Transposes the `128 x 128` 1-limb basis in place inside `regions.input`, eliminating `16,384` words (`1.049 Mb`) of duplicate scratch space for `S = 4,032,992` bits total.
5. **Zero-Drift Reciprocal Cache `invD[j]` (`S_INV = 2^448`) + Exact Swap-Cascade + 2-Stage Progressive Schedule (`976 -> 997`):**
   Per-index `bD(j)` weighted Swap-Cascade potential (`N1 = 2941`, `D2 = 16`, `N2 = 1719`) certifying `W = 698,679,719,784,872` cycles and `gamma = 10986/1`.

## File Map

- `programs.json`, `claim.json`: 1,787-instruction RV64IM artifact (`9407fd20...`) and certified `(W, S, gamma)` claim.
- `Submission/BigIntMulS.lean`: Verified register-held `8x8` Baugh-Wooley `bi_mul_s8` (`835` cycles).
- `Submission/MuShift.lean`: Verified `mu_load_shl1` (`28` cycles) and `mu_store_shr1` (`27` cycles).
- `Submission/ProgLLLMath.lean`: Unimodular GCD + Schur-complement proof of `bD_le_alpha_pow_mul_bD_of_lovasz`.
- `Submission/FPCholeskyMath.lean`: Compact `P = 320`, `S_INV = 2^448` reciprocal-cache Cholesky error bounds.
- `Submission/GenFPChol.lean`, `Submission/GenFPLLLSteps.lean`, `Submission/GenFPLLL.lean`: Native `4x1` `fl_updb`, in-place `reuse-io` transpose, exact per-index cycle bounds (`cyPhi`), and 2-stage `run_fplll_main` proof.
- `RiscvMain.lean`: Top-level `HermiteSVP.RiscvChallenge.certificate` and `image_matches_artifact` proofs.
