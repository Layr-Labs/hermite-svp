# 2-Stage Progressive Fixed-Point Cholesky LLL (`dim-64`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-64` covering every dimension `1 <= k <= p <= 64` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `64` | Certified for all `1 <= k <= p <= 64` |
| Worst-case cycles (`W`) | `1,645,228,254,415,751` (`1.6452e15`) | `12.64x` fewer cycles than prior `dim-64` LLL frontier point `9ea0a45c` (`2.0800e16`) |
| Peak space (`S`, bits) | `1,357,920` (`165.76 KiB`) | `128,800` bits smaller than `9ea0a45c` (`1,486,720`) |
| Certified length multiplier (`gamma`) | `1012 / 10` (`101.2`) | Tighter than `9ea0a45c` (`101.7`) |
| RV64IM image size | `1,413` instructions (`5,652` bytes) | `program_sha256`: `ce130eec1cfaec20426d3fe58d509cac02a5082d0fb0012dcb3886b015f7f196` |

## Algorithm & Key Ideas

1. **2-Stage Progressive LLL Schedule (Dynamic `delta` via `sb + 240`):**
   Inspired by Noah Stephens-Davidowitz's Progressive LLL observation, the binary runs the same fixed-point Cholesky LLL loop (`fplll_run`) twice in sequence with only `+7` extra RV64IM instructions:
   - **Stage 1 (`delta_1 = 966/1000`, `alpha_1 = 7/5`, `d_swap = 96601/100000`):** Starts from the raw input basis and drops the LLL potential using a loose threshold (`2^10 * 96601^201 < 100000^201`), terminating in at most `maxSwaps1 = 201 * 7 * k*(k-1)/2 = 2,836,512` swaps at `k = 64`.
   - **Stage 2 (`delta_2 = 997/1000`, `alpha_2 = 13406/10000`, `d_swap = 99701/100000`):** Tightens the already `7/5`-Lovasz-reduced basis `B1` to `gamma <= 101.2` (`1.3406^(63/4) = 101.1492 <= 101.2`). By the formally verified potential-ratio theorem (`Submission/ProgLLLMath.lean:lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz`), every basis `B'` spanning the same lattice satisfies
     $$\Phi(B_1) \le \alpha_1^{k(k^2 - 1)/6} \, \Phi(B'),$$
     bounding Stage 2 swaps by `maxSwaps2 = 232 * 17 * ceil(k*(k^2-1)/(6*35)) = 4,922,112` at `k = 64` (using `(7/5)^35 <= 2^17` and `2 * 99701^232 < 100000^232`).

2. **Compact 256-Bit Fixed-Point Cholesky Precision (`P = 256`, `L_MU = 5`, `L_W = 9`):**
   Tightening the geometric Cholesky error propagation bounds (`K = 7`, `U = 9`, `42/5`) and Lovasz tolerance (`1/100000`) in `Submission/FPCholeskyMath.lean` reduces precision from `P = 320` (`L_MU = 6, L_W = 10`) to word-aligned `P = 256` (`L_MU = 5, L_W = 9`), eliminating `2,016` `MU` words and `64` words across `D/R/muRow/temps` while preserving exact zero-overflow invariants (`7^64 * 10^6 <= 2^256`, `7000 * 9^64 * 2^39 <= 2^256`).

## File Map

- `programs.json`, `claim.json`: 1,413-instruction RV64IM artifact and `(W, S, gamma)` claim.
- `Submission/ProgLLLMath.lean`: Elementary unimodular GCD + Schur-complement Gram determinant proof of `bD_le_alpha_pow_mul_bD_of_lovasz` and `lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz`.
- `Submission/FPCholeskyMath.lean`: Tightened `P = 256` fixed-point Cholesky soundness, geometric error bounds, and `1/100000`-slack Lovasz certification.
- `Submission/GenFPLLLSteps.lean`, `Submission/GenFPLLL.lean`: Parameterized `FPParams` (`delta_num`), dynamic `sb + 240` threshold load, generalized `phiMin` potential loop, and 2-stage `run_fplll_main` symbolic execution proof.
- `RiscvMain.lean`: Top-level `HermiteSVP.RiscvChallenge.certificate` combining Stage 1 Hadamard bound, Stage 2 Progressive LLL bound, and Hermite factor certification (`1012/10`).
