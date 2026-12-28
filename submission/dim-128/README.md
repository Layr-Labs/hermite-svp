# `2^47.70`-Cycle, `3.943 Mb` Ultra-Compact 1-Limb FP-LLL: `P = 320`, 1-Bit Shifted `MU` (`L_MU = 5`), Register-Held `8x8` Baugh-Wooley `bi_mul_s8`, In-Place `reuse-io`, Output-Scratch Overlay, Exact Swap/Pass Cycle Potential, and Two-Stage Progressive LLL (`233/241`, `dim-128`, `gamma = 40737`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-128` covering every dimension `1 <= k <= p <= 128` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `128` | Certified for all `1 <= k <= p <= 128` |
| Worst-case cycles (`W`) | `228,136,414,847,432` (`2^47.697`) | Two-stage progressive LLL (`delta = 233/241`) with per-index `bD(j)` swap budgets `2116 * j` (stage 1); exact separated swap (`cySwapAt`) and pass (`cyPassAt`) cycle potential |
| Peak space (`S`, bits) | `3,943,200` (`481.35 KiB`, `3.943 Mb`) | `P = 320`, `L_B = 1`, `L_BTMP = 4`, `L_MU = 5`, `L_W = 8`; output overlaps scratch during LLL |
| Certified length multiplier (`gamma`) | `40737 / 1` (`40,737`) | Certified for all `1 <= k <= p <= 128` |
| RV64IM image size | `1,787` instructions (`7,148` bytes) | Same instruction count; `pc = 1783` skips the unused second LLL pass |

## Algorithm & Key Innovations

1. **1-Bit Shifted `MU` Storage (`P = 320`, `FP_L_B = 1`, `FP_L_BTMP = 4`, `FP_L_MU = 5`, `FP_L_W = 8`):**
   Stores `MU_stored[i, j] = floor(MU[i, j] / 2)` in 5 signed 64-bit limbs (`[-2^319, 2^319 - 1]`), packing the entire `8,128`-entry lower triangle into `40,640` words (`-1.040 Mb` vs `L_MU = 7`) with verified 28-cycle `mu_load_shl1` and 27-cycle `mu_store_shr1` leaf helpers (merged into `Submission/FPHelpers.lean`).
2. **Register-Held `8x8` Baugh-Wooley `bi_mul_s8` (`Submission/BigIntMulS.lean`):**
   Unrolled register-held `8x8` signed multiplier keeping all 8 upper accumulator limbs in RV64IM registers, completing signed `L = 8` multiplication in `835` cycles (`1.51x` faster than `L = 10` `1,265` cycles). The hottest Cholesky/update leaf `bi_sub` is also specialized to an in-place 8-limb pointer loop (`94` cycles vs `124`).
3. **Native Signed `4x1` `fl_updb` Leaf & `1x1` Leaf Gram (`Submission/GenFPGram.lean`, `Submission/GenFPLLLSteps.lean`):**
   Exact 28-instruction `1x1` Gram inner product (`21 + 15*k` cycles) and unrolled `4x1` multiply-subtract leaf (`8,076` cycles at `k = 128`).
4. **Exact Separated Swap/Pass Cycle Potential (`Submission/GenFPLLL.lean`, `RiscvMain.lean`):**
   Charges the cheap `i ≥ 2` Swap-Cascade (`cySwapCas`) only on actual swaps and the `comp_invd`-heavy pass cost (`cyPassAt`) only on the exact pass budget (`k - 1 + Σ_{j≥2} sw_j`), instead of taking `max(cySwap1, cyPassAt)` on every step; cuts certified `W` from `231,675,921,063,109` to `228,136,414,847,432`.
5. **In-Place `reuse-io` Transpose Inside `regions.input` + Output-Scratch Overlay (`Submission/FPHelpers.lean`, `Submission/GenFPLLL.lean`):**
   Transposes the `128 x 128` 1-limb basis in place inside `regions.input`, eliminating `16,384` words (`1.049 Mb`) of duplicate scratch space. Since LLL output is written only after reduction finishes, the scratch frame starts at `regions.output.1`: a 5-instruction PC0 trampoline rebases `x15` from `scratch.1` to `output.1`, and the register-held output loop preserves overlap bounds, eliminating a further `16,384` bits for `S = 3,943,200` bits total.
6. **Zero-Drift Reciprocal Cache `invD[j]` (`S_INV = 2^448`) + Exact Swap-Cascade + Two-Stage Progressive LLL:**
   Per-index `bD(j)` weighted Swap-Cascade potential certifying `W = 228,136,414,847,432` cycles and `gamma = 40737/1`. The binary executes a two-stage progressive `fplll_run` (`delta = 233/241`, `alpha = 1397/1000`, `d_swap = 193363/200000`, with reduced-row size-reduction bound `|mu| <= 48469/96750`) yielding the certified `1397/1000`-Lovasz output basis.

## File Map

- `programs.json`, `claim.json`: 1,787-instruction RV64IM artifact and certified `(W, S, gamma)` claim.
- `Submission/BigIntMulS.lean`: Verified register-held `8x8` Baugh-Wooley `bi_mul_s8` (`835` cycles).
- `Submission/FPHelpers.lean`: Fixed-point primitives, `FPLayout`, `bi_sext`, `mu_load_shl1`/`mu_store_shr1`.
- `Submission/LLLMathGen2.lean`: Row operations, `lllPhi`/GSO bridge, and unimodular GCD + Schur-complement proof of `bD_le_alpha_pow_mul_bD_of_lovasz`.
- `Submission/FPCholeskyMath.lean`: Compact `P = 320`, `S_INV = 2^448` reciprocal-cache Cholesky error bounds.
- `Submission/GenFPChol.lean`, `Submission/GenFPLLLSteps.lean`, `Submission/GenFPLLL.lean`: Native `4x1` `fl_updb`, in-place `reuse-io` transpose, exact per-index cycle bounds (`cyPhi`), and single-stage `run_fplll_main` proof.
- `RiscvMain.lean`: Top-level `HermiteSVP.RiscvChallenge.certificate` and `image_matches_artifact` proofs.
