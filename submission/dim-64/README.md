# Zero-Drift Reciprocal-Cache `invD[j]` + Native `3x1` `fl_updb` + Register-Held `5x5` `bi_mul_s5` + In-Place `reuse-io` + Per-Index `bD(j)` 2-Stage FP-LLL (`dim-64`, `gamma = 220.3`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-64` covering every dimension `1 <= k <= p <= 64` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `64` | Certified for all `1 <= k <= p <= 64` |
| Worst-case cycles (`W`) | `2,668,637,228,745` (`2^41.279`) | **`8.46x` faster** than `5e4e17c0` (`2^44.360`, `gamma = 220.3`) and **`85.1x` faster** than `8f568713` (`2^47.691`, `gamma = 120`) |
| Peak space (`S`, bits) | `935,072` (`114.14 KiB`, `< 1 Mb`) | **`262,144` bits smaller** than `5e4e17c0` (`1,197,216`) and `551,872` bits smaller than `8f568713` (`1,486,944`) |
| Certified length multiplier (`gamma`) | `2203 / 10` (`220.3`) | Matches `5e4e17c0` (`220.3`) while strictly improving `W` (`8.46x`) and `S` (`-21.9%`) |
| RV64IM image size | `1,487` instructions (`5,948` bytes) | `program_sha256`: `3e6b2671831ee1819d7891ded6fb4eeaf1b464787fa6da992805815abc9799e5` |

## Algorithm & Key Innovations

1. **Per-Index `bD(j)` Weighted Swap-Cascade Potential (`GenFPLLL.lean`, `cyPhi`, `cyFPLLLAt`):**
   Each leading principal Gram minor `bD(B, j)` (`1 <= j < k`) is preserved across size-reduction and across swaps at indices `m != j` (`bD_rowSwap_adj_ne`), and shrinks strictly by `< d_swap_num / d_swap_den` on swaps at index `j` (`lll_swap_decreases_bD`). Tracking per-index swap budgets `sw(j)` with an exact zero-slack telescoping cycle potential `cyPhi k i cached sw` charges each swap at index `j` only its true local cost `cyFreshAt k j` + `cyCachedAt k (j - 1)` instead of the worst-case `j = k - 1` cost.
2. **Native Signed `3x1` `fl_updb` Leaf (`GenFPLLLSteps.lean`, `PC 1045..1088`):**
   Replaces the generic `bi_mul_s` + `bi_sub` loop inside size-reduction basis updates with a dedicated 36-instruction (`41` cycles/column) register-held signed `3x1` multiply-subtract leaf reading `q[0..2]` directly from `slot 4`, cutting `cyFPUpdb(64)` from `138,763` to `2,634` cycles (**`52.7x` faster**).
3. **Register-Held `5x5` Baugh-Wooley `bi_mul_s5` (`BigIntMulS.lean`, `PC 458..513`):**
   Replaces the `O(L^2)` sign-magnitude `bi_mul_s` wrapper (`2,534` cycles at `L = 5`) with an unrolled 56-instruction register-held Baugh-Wooley `5x5` signed multiplier (`329` cycles, **`7.70x` faster**), accelerating every Cholesky inner product, reciprocal scaling multiply, `fl_updm` step, and Lovasz check.
4. **In-Place `reuse-io` Transpose Inside `regions.input` (`FPHelpers.lean`, `GenFPLLL.lean`, `PC 1350..1369`):**
   Since `inL = FP_L_B = 1` for all `p <= 64` and `MemoryRegions.permits` grants read-write access to `regions.input`, the basis matrix `B` is transposed in place directly inside `regions.input` (`bBase = inBase + 8`, `bStride = 8 * k`), eliminating the duplicate `k * k * FP_L_B` scratch copy (`4,096` words = `262,144` bits) and bringing total peak space `S` down to `935,072` bits (`< 1 Mb`).
5. **Zero-Drift Reciprocal Cache `invD[j]` + Exact Swap-Cascade + Native `1x1` Leaf Gram + 2-Stage Schedule (`909 -> 961`):**
   - **Stage 1 (`delta_1 = 909/1000`, `alpha_1 = 38/25`):** `sw1(j) = 509 * j` via Hadamard bound on `bD(B0, j)`.
   - **Stage 2 (`delta_2 = 961/1000`, `alpha_2 = 14085/10000`):** `sw2(k, j) = ceil(j * (k - j) * 337 / 32)` via `bD_le_alpha_pow_mul_bD_of_lovasz`, certifying `gamma = 2203/10 = 220.3`.

## File Map

- `programs.json`, `claim.json`: 1,487-instruction RV64IM artifact (`3e6b2671...`) and certified `(W, S, gamma)` claim.
- `Submission/BigIntMulS.lean`: Verified register-held `5x5` Baugh-Wooley `bi_mul_s5` (`329` cycles).
- `Submission/ProgLLLMath.lean`: Unimodular GCD + Schur-complement proof of `bD_le_alpha_pow_mul_bD_of_lovasz`.
- `Submission/FPCholeskyMath.lean`: Compact `P = 192`, `U = 93/20`, `S_INV = 2^272` reciprocal-cache Cholesky error bounds.
- `Submission/GenFPChol.lean`, `Submission/GenFPLLLSteps.lean`, `Submission/GenFPLLL.lean`: Native `3x1` `fl_updb`, in-place `reuse-io` transpose, exact per-index cycle bounds (`cyPhi`), and 2-stage `run_fplll_main` proof.
- `RiscvMain.lean`: Top-level `HermiteSVP.RiscvChallenge.certificate` and `image_matches_artifact` proofs.
