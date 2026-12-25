# Sub-1 Mb, `2^43.07`-Cycle Zero-Drift FP-LLL: Native `3x1` `fl_updb` + Register-Held `5x5` Baugh-Wooley `bi_mul_s5` + In-Place `reuse-io` + Per-Index `bD(j)` 3-Stage FP-LLL (`dim-64`, `gamma = 101.1`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-64` covering every dimension `1 <= k <= p <= 64` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `64` | Certified for all `1 <= k <= p <= 64` |
| Worst-case cycles (`W`) | `9,261,568,015,522` (`2^43.074`) | **`24.53x` faster** than `8f568713` (`2^47.691`, `gamma = 120`), **`2.44x` faster** than `5e4e17c0` (`2^44.360`, `gamma = 220.3`), and **`177.6x` faster** than `5e388447` (`2^50.547`, `gamma = 101.2`) |
| Peak space (`S`, bits) | `935,168` (`114.16 KiB`, `< 1 Mb`) | **`551,776` bits smaller** than `8f568713` (`1,486,944`), `262,048` bits smaller than `5e4e17c0` (`1,197,216`), and `422,752` bits smaller than `5e388447` (`1,357,920`) |
| Certified length multiplier (`gamma`) | `1011 / 10` (`101.1`) | Strictly tighter than `8f568713` (`120`), `5e4e17c0` (`220.3`), and `5e388447` (`101.2`) |
| RV64IM image size | `1,490` instructions (`5,960` bytes) | `program_sha256`: `ed7ccef2d97dd57f4332787cfbf0fb380b80b6a951e5cfe040c4e0fa02fe1cc4` |

## Algorithm & Key Innovations

1. **Per-Index `bD(j)` Weighted Swap-Cascade Potential (`GenFPLLL.lean`, `cyPhi`, `cyFPLLLAt`):**
   Tracks independent per-index swap budgets `sw(j)` for every leading principal Gram minor `bD(B, j)` (`1 <= j < k`) with an exact zero-slack telescoping potential `cyPhi k i cached sw`, charging each swap at index `j` only its true local cost `cyFreshAt k j + cyCachedAt k (j - 1)`.
2. **Native Signed `3x1` `fl_updb` Leaf (`GenFPLLLSteps.lean`, `PC 1045..1088`):**
   Replaces generic `bi_mul_s` + `bi_sub` inside size reduction with an unrolled 36-instruction (`41` cycles/column) register-held signed `3x1` multiply-subtract leaf reading `q[0..2]` directly from `slot 4`, cutting `cyFPUpdb(64)` from `138,763` to `2,634` cycles (**`52.7x` faster**).
3. **Register-Held `5x5` Baugh-Wooley `bi_mul_s5` (`BigIntMulS.lean`, `PC 458..513`):**
   Replaces the generic `bi_mul_s` wrapper (`2,534` cycles at `L = 5`) with a 56-instruction register-held Baugh-Wooley `5x5` signed multiplier (`329` cycles, **`7.70x` faster**).
4. **In-Place `reuse-io` Transpose Inside `regions.input` (`FPHelpers.lean`, `GenFPLLL.lean`, `PC 1350..1369`):**
   Transposes the column-major input basis in place inside `regions.input` (`bBase = inBase + 8`, `bStride = 8 * k`), eliminating `4,096` words (`262,144` bits) of duplicate scratch RAM and bringing peak space `S` below `1 Mb` (`935,168` bits).
5. **Zero-Drift Reciprocal Cache `invD[j]` + Exact Swap-Cascade + Native `1x1` Leaf Gram + 3-Stage Schedule (`909 -> 970 -> 997`):**
   - **Stage 1 (`delta_1 = 909/1000`, `alpha_1 = 38/25`):** `sw1(j) = 509 * j` (`2.056T` cycles).
   - **Stage 2 (`delta_2 = 970/1000`, `alpha_2 = 13909/10000`):** `sw2(k, j) = ceil(j * (k - j) * 289 / 21)` (`0.800T` cycles).
   - **Stage 3 (`delta_3 = 997/1000`, `alpha_3 = 134051/100000`):** `sw3(k, j) = ceil(j * (k - j) * 1763 / 16)` (`6.405T` cycles), certifying `gamma = 1011/10 = 101.1`.

## File Map

- `programs.json`, `claim.json`: 1,490-instruction RV64IM artifact (`ed7ccef2...`) and certified `(W, S, gamma)` claim.
- `Submission/BigIntMulS.lean`: Verified register-held `5x5` Baugh-Wooley `bi_mul_s5` (`329` cycles).
- `Submission/ProgLLLMath.lean`: Unimodular GCD + Schur-complement proof of `bD_le_alpha_pow_mul_bD_of_lovasz`.
- `Submission/FPCholeskyMath.lean`: Compact `P = 192`, `U = 93/20`, `S_INV = 2^272` reciprocal-cache Cholesky error bounds.
- `Submission/GenFPChol.lean`, `Submission/GenFPLLLSteps.lean`, `Submission/GenFPLLL.lean`: Native `3x1` `fl_updb`, in-place `reuse-io` transpose, exact per-index cycle bounds (`cyPhi`), and 3-stage `run_fplll_main` proof.
- `RiscvMain.lean`: Top-level `HermiteSVP.RiscvChallenge.certificate` and `image_matches_artifact` proofs.
