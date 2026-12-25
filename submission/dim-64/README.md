# Zero-Drift Reciprocal-Cache `invD[j]` + Swap-Cascade 192-Bit Progressive FP-LLL (`dim-64`, Ultra-Fast Corner)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-64` covering every dimension `1 <= k <= p <= 64` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `64` | Certified for all `1 <= k <= p <= 64` |
| Worst-case cycles (`W`) | `22,572,786,212,665` (`2^44.360`) | **`8.36x` faster** than `79c06c0d` (`2^47.422`), **`2.72x` faster** than Binary A (`2^45.806`), and **`72x` faster** than `5e388447` |
| Peak space (`S`, bits) | `1,197,216` (`146.14 KiB`) | `289,728` bits smaller than `79c06c0d` (`1,486,944`) and `160,704` bits smaller than `5e388447` (`1,357,920`) |
| Certified length multiplier (`gamma`) | `2203 / 10` (`220.3`) | Tighter than `79c06c0d` (`226`), `b5285972` (`477`), and `cef897a6` (`13,603`) |
| RV64IM image size | `1,487` instructions (`5,948` bytes) | `program_sha256`: `29480d2deee833df995f0ace0cc4845d47a06ecd003bb8b61636108c19dfa56f` |

## Algorithm & Key Innovations

1. **Zero-Drift Reciprocal Cache `invD[j]` (`S_INV = 2^272`, 5-limb Barrett-Style Quotient Multiplication):**
   Classical fixed-point Cholesky spends ~70% of its inner-loop cycles running multi-word restoring binary division (`bi_div_u`) on every `(i, j)` pair to compute `MU[i, j] = round(R * 2^192 / D[j])`. Instead, we cache `invD[j] = floor(2^272 / D[j])` once whenever `D[j]` is computed (`O(k)` divisions per outer refresh, `1` division per row). Every `MU[i, j]` entry is then computed via a single 5×5 fixed-point multiply + right-shift by 80 bits (`fp_mul_invD`), eliminating `O(k^2)` long divisions per Cholesky update while preserving a provable `< 2^(-P)` rounding bound (`hInvD_gt144`, `hInvD_lt319`, `hS1_shr`).
2. **Swap-Cascade Cached Re-Entry (Lazy Prefix Preservation):**
   When Lovasz passes at index `i`, rows `0..i-1` already have valid Cholesky factors `MU`, `D`, and `invD`; when a swap happens at `(i-1, i)`, prefix `0..i-2` remains exact and only rows from `i-1` onward need refresh. Explicitly tracking the cached prefix frontier (`cyFresh`, `cyCached`, `cySwap`, `cyPass`) eliminates redundant prefix recomputation without changing worst-case soundness.
3. **Fast-Gram Inner Product (`cyFPGram k = 18 + 15 * k`) + 192-Bit Compact Precision (`P = 192`, `L_MU = 4`, `L_W = 5`):**
   Using 2-limb signed Gram accumulation (`hGram_fit_sum`: `64 * (33 * 2^32)^2 < 2^127`) paired with tightened `U = 93/20` Cholesky stability keeps working space at `1,197,216` bits (`146.14 KiB`, only `+22.5 KiB` above Binary A for the `k * 5` word `invD` cache).
4. **2-Stage Progressive-`delta` Schedule (`909 -> 961`):**
   - **Stage 1 (`delta_1 = 909/1000`, `alpha_1 = 38/25`):** Drops raw basis potential in at most `509 * k*(k-1)/2` swaps.
   - **Stage 2 (`delta_2 = 961/1000`, `alpha_2 = 14085/10000`):** Tightens to `gamma = 2203/10` (`220.3`) in at most `337 * ceil(k*(k^2-1)/(6*32))` swaps.

## File Map

- `programs.json`, `claim.json`: 1,487-instruction RV64IM artifact and `(W, S, gamma)` claim.
- `Submission/ProgLLLMath.lean`: Unimodular GCD + Schur-complement Gram determinant proof of `lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz`.
- `Submission/FPCholeskyMath.lean`: Tightened `P = 192`, `U = 93/20`, `S_INV = 2^272` reciprocal-cache Cholesky error bounds.
- `Submission/BigIntDiv.lean`, `Submission/BigIntOps2.lean`, `Submission/GenFPChol.lean`, `Submission/GenFPLLLSteps.lean`, `Submission/GenFPLLL.lean`: Full RV64IM symbolic execution proof for `invD[j]` multiplication, swap-cascade prefix reuse, and 2-stage progressive LLL.
- `RiscvMain.lean`: Top-level `HermiteSVP.RiscvChallenge.certificate` certifying `W = 22,572,786,212,665`, `S = 1,197,216`, `gamma = 2203/10`.
