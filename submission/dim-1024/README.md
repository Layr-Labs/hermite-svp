# 2-Stage Progressive Fixed-Point Cholesky LLL (`dim-1024`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-1024` covering every dimension `1 <= k <= p <= 1024` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `1024` | Certified for all `1 <= k <= p <= 1024` |
| Worst-case cycles (`W`) | `25,306,550,883,131,406,853,332` (`2.5307e+22`) | 2-stage progressive schedule (`966/1000 -> 997/1000`) |
| Peak space (`S`, bits) | `2,598,948,896` | Word-aligned `P = 3584` (`pw = 56, L_B = 5, L_BTMP = 24, L_MU = 57, L_W = 76`) |
| Certified length multiplier (`gamma`) | `360400000000000000000000000000000/1` (`3.604e+32`) | Tight `1/100000` Lovasz slack (`alpha_2 = 13406/10000`) |
| RV64IM image size | `1,413` instructions (`5,652` bytes) | `program_sha256`: `9b6dff023805ab7dd1c991843237433358c0f780a534a054692e0a7fbdc75d2f` |

## Key Technical Ideas

1. **2-Stage Progressive LLL Schedule (`966/1000 -> 997/1000`):**
   Inspired by Noah Stephens-Davidowitz's Progressive LLL observation, the entry driver runs the same fixed-point Cholesky LLL loop twice in sequence (`+7` instructions) using header slot `sb + 240` for the active Lovasz numerator. Stage 1 collapses the initial Hadamard potential (`M_sq_0 = 2^554`) in at most `5,816,532,480` swaps (`e_pair = 11105`). Stage 2 starts from the `7/5`-Lovasz-reduced basis `B_1`, whose potential satisfies `Phi(B_1) <= (7/5)^(k(k^2-1)/6) * Phi(B')` for every same-lattice basis `B'` (`Submission/ProgLLLMath.lean`), terminating in at most `20,165,877,088` swaps.

2. **Tightened Fixed-Point Cholesky Error Propagation (`K = 7, U = 9, slack = 1/100000`):**
   In `Submission/FPCholeskyMath.lean`, tightening the reduced/unreduced geometric error constants (`K: 8 -> 7`, `U: 10 -> 9`, `48/5 -> 42/5`, Lovasz slack `1/1000 -> 1/100000`) shrinks required fixed-point precision to `P = 3584` bits (`7^1024 * 10^6 <= 2^3584`, `7000 * 9^1024 * 2^283 <= 2^3584`), reducing both peak memory `S` and per-iteration cycle cost while tightening `gamma` to `360400000000000000000000000000000/1`.
