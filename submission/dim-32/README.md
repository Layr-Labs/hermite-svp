# 2-Stage Progressive Fixed-Point Cholesky LLL (`dim-32`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-32` covering every dimension `1 <= k <= p <= 32` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `32` | Certified for all `1 <= k <= p <= 32` |
| Worst-case cycles (`W`) | `50,780,128,216,856` (`5.0780e+13`) | 2-stage progressive schedule (`966/1000 -> 997/1000`) |
| Peak space (`S`, bits) | `358,560` | Word-aligned `P = 192` (`pw = 3, L_B = 1, L_BTMP = 2, L_MU = 4, L_W = 6`) |
| Certified length multiplier (`gamma`) | `97/10` (`9.7`) | Tight `1/100000` Lovasz slack (`alpha_2 = 13406/10000`) |
| RV64IM image size | `1,413` instructions (`5,652` bytes) | `program_sha256`: `f7c149e1d1503df57e38066d15fc165221392be942e60acec43ddc63543f0389` |

## Key Technical Ideas

1. **2-Stage Progressive LLL Schedule (`966/1000 -> 997/1000`):**
   Inspired by Noah Stephens-Davidowitz's Progressive LLL observation, the entry driver runs the same fixed-point Cholesky LLL loop twice in sequence (`+7` instructions) using header slot `sb + 240` for the active Lovasz numerator. Stage 1 collapses the initial Hadamard potential (`M_sq_0 = 2^53`) in at most `527,248` swaps (`e_pair = 1063`). Stage 2 starts from the `7/5`-Lovasz-reduced basis `B_1`, whose potential satisfies `Phi(B_1) <= (7/5)^(k(k^2-1)/6) * Phi(B')` for every same-lattice basis `B'` (`Submission/ProgLLLMath.lean`), terminating in at most `615,264` swaps.

2. **Tightened Fixed-Point Cholesky Error Propagation (`K = 7, U = 9, slack = 1/100000`):**
   In `Submission/FPCholeskyMath.lean`, tightening the reduced/unreduced geometric error constants (`K: 8 -> 7`, `U: 10 -> 9`, `48/5 -> 42/5`, Lovasz slack `1/1000 -> 1/100000`) shrinks required fixed-point precision to `P = 192` bits (`7^32 * 10^6 <= 2^192`, `7000 * 9^32 * 2^30 <= 2^192`), reducing both peak memory `S` and per-iteration cycle cost while tightening `gamma` to `97/10`.
