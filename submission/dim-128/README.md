# `2^49.32`-Cycle, `5.141 Mb` Zero-Drift 1-Limb FP-LLL: Native `4x1` `fl_updb` + Register-Held `10x10` Baugh-Wooley `bi_mul_s10` + In-Place `reuse-io` + Per-Index `bD(j)` 3-Stage FP-LLL (`dim-128`, `gamma = 10986`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-128` covering every dimension `1 <= k <= p <= 128` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `128` | Certified for all `1 <= k <= p <= 128` |
| Worst-case cycles (`W`) | `700,732,547,910,184` (`2^49.316`) | **`64.85x` faster** than `1f382822` (`2^55.335`, `gamma = 11,010`) and **`4.55x` faster** than `739217a5` (`2^51.501`, `gamma = 2.152e8`) |
| Peak space (`S`, bits) | `5,141,408` (`627.61 KiB`, `5.141 Mb`) | **`2,021,184` bits smaller** (`-28.2%`) than `1f382822` (`7,162,592`) and **`3,147,296` bits smaller** (`-38.0%`) than `739217a5` (`8,288,704`) |
| Certified length multiplier (`gamma`) | `10986 / 1` (`10,986`) | Strictly tighter than both `1f382822` (`11,010`) and `739217a5` (`215,200,000`) |
| RV64IM image size | `1,781` instructions (`7,124` bytes) | `program_sha256`: `47d9e399371c44da0559fec3f8698d013474d834f0f15bbafebf73f367200aa7` |

## Algorithm & Key Innovations

1. **1-Limb Basis Exploitation on `dim-128` (`FP_L_B = 1`, `P = 384`, `L_BTMP = 4`, `L_MU = 7`, `L_W = 10`):**
   On `dim-128`, `entryBits <= 48`, `S1 = 65 * 2^48 < 2^55 < 2^63`, and `128 * S1^2 < 2^117 < 2^127`, so the entire basis stays in 1-limb signed 64-bit words and the exact 28-instruction `1x1` `MUL/MULH` leaf Gram inner product (`23 + 15*k` cycles) holds verbatim with zero multi-limb overhead.
2. **Per-Index `bD(j)` Weighted Swap-Cascade Potential (`GenFPLLL.lean`, `cyPhi`, `cyFPLLLAt`):**
   Tracks independent per-index swap budgets `sw(j)` for every leading principal Gram minor `bD(B, j)` (`1 <= j < k`) with an exact zero-slack telescoping potential `cyPhi k i cached sw`, charging each swap at index `j` only its true local cost `cyFreshAt k j + cyCachedAt k (j - 1)`.
3. **Register-Held `10x10` Baugh-Wooley `bi_mul_s10` (`BigIntMulS.lean`, `PC 1473..1698`):**
   Replaces the generic `bi_mul_s` loop with an unrolled register-held `10x10` signed multiplier keeping all 10 upper accumulator limbs in `x2..x7, x14..x17`, cutting `L = 10` signed multiplication to `1,265` cycles.
4. **Native Signed `4x1` `fl_updb` Leaf (`GenFPLLLSteps.lean`, `PC 1699..1763`):**
   Unrolled register-held signed `4x1` multiply-subtract leaf (`12 + 63*k` cycles) reading `q[0..3]` directly from `slot 4` into registers, cutting `cyFPUpdb(128)` to `8,076` cycles.
5. **In-Place `reuse-io` Transpose Inside `regions.input` (`FPHelpers.lean`, `GenFPLLL.lean`, `PC 1350..1369`):**
   Transposes the column-major `128 x 128` 1-limb input basis in place inside `regions.input` (`bBase = inBase + 8`, `bStride = 8 * k`), saving `16,384` words (`1,048,576` bits = `1.049 Mb`) of scratch RAM.
6. **Zero-Drift Reciprocal Cache `invD[j]` (`S_INV = 2^512`) + Exact Swap-Cascade + 3-Stage Schedule (`909 -> 970 -> 997`):**
   - **Stage 1 (`delta_1 = 909/1000`, `alpha_1 = 38/25`):** `sw1(j) = 749 * j` (`128.543T` cycles).
   - **Stage 2 (`delta_2 = 970/1000`, `alpha_2 = 13909/10000`):** `sw2(k, j) = ceil(j * (k - j) * 289 / 21)` (`63.531T` cycles).
   - **Stage 3 (`delta_3 = 997/1000`, `alpha_3 = 134051/100000`):** `sw3(k, j) = ceil(j * (k - j) * 1763 / 16)` (`508.658T` cycles), certifying `gamma = 10986/1`.

## File Map

- `programs.json`, `claim.json`: 1,781-instruction RV64IM artifact (`47d9e399...`) and certified `(W, S, gamma)` claim.
- `Submission/BigIntMulS.lean`: Verified register-held `10x10` Baugh-Wooley `bi_mul_s10` (`1,265` cycles).
- `Submission/ProgLLLMath.lean`: Unimodular GCD + Schur-complement proof of `bD_le_alpha_pow_mul_bD_of_lovasz`.
- `Submission/FPCholeskyMath.lean`: Compact `P = 384`, `U = 93/20`, `S_INV = 2^512` reciprocal-cache Cholesky error bounds.
- `Submission/GenFPChol.lean`, `Submission/GenFPLLLSteps.lean`, `Submission/GenFPLLL.lean`: Native `4x1` `fl_updb`, in-place `reuse-io` transpose, exact per-index cycle bounds (`cyPhi`), and 3-stage `run_fplll_main` proof.
- `RiscvMain.lean`: Top-level `HermiteSVP.RiscvChallenge.certificate` and `image_matches_artifact` proofs.
