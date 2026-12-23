# 2-Stage Progressive Fixed-Point Cholesky LLL (`dim-128`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-128` covering every dimension `1 <= k <= p <= 128` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `128` | Certified for all `1 <= k <= p <= 128` |
| Worst-case cycles (`W`) | `45,440,020,877,968,364` (`4.5440e+16`) | 2-stage progressive schedule (`966/1000 -> 997/1000`) |
| Peak space (`S`, bits) | `7,162,592` | Word-aligned `P = 512` (`pw = 8, L_B = 1, L_BTMP = 4, L_MU = 9, L_W = 11`) |
| Certified length multiplier (`gamma`) | `11010/1` (`1.101e+04`) | Tight `1/100000` Lovasz slack (`alpha_2 = 13406/10000`) |
| RV64IM image size | `1,413` instructions (`5,652` bytes) | `program_sha256`: `70ce19483e8454c1bec56db07670aa424e26e9bae2df831ec3fb006f2ef6397e` |

## Key Technical Ideas

1. **2-Stage Progressive LLL Schedule (`966/1000 -> 997/1000`):**
   Inspired by Noah Stephens-Davidowitz's Progressive LLL observation, the entry driver runs the same fixed-point Cholesky LLL loop twice in sequence (`+7` instructions) using header slot `sb + 240` for the active Lovasz numerator. Stage 1 collapses the initial Hadamard potential (`M_sq_0 = 2^103`) in at most `16,784,320` swaps (`e_pair = 2065`). Stage 2 starts from the `7/5`-Lovasz-reduced basis `B_1`, whose potential satisfies `Phi(B_1) <= (7/5)^(k(k^2-1)/6) * Phi(B')` for every same-lattice basis `B'` (`Submission/ProgLLLMath.lean`), terminating in at most `39,384,784` swaps.

2. **Tightened Fixed-Point Cholesky Error Propagation (`K = 7, U = 9, slack = 1/100000`):**
   In `Submission/FPCholeskyMath.lean`, tightening the reduced/unreduced geometric error constants (`K: 8 -> 7`, `U: 10 -> 9`, `48/5 -> 42/5`, Lovasz slack `1/1000 -> 1/100000`) shrinks required fixed-point precision to `P = 512` bits (`7^128 * 10^6 <= 2^512`, `7000 * 9^128 * 2^56 <= 2^512`), reducing both peak memory `S` and per-iteration cycle cost while tightening `gamma` to `11010/1`.
