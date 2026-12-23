# 2-Stage Progressive Fixed-Point Cholesky LLL (`dim-48`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-48` covering every dimension `1 <= k <= p <= 48` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `48` | Certified for all `1 <= k <= p <= 48` |
| Worst-case cycles (`W`) | `261,370,328,289,540` (`2.6137e+14`) | 2-stage progressive schedule (`966/1000 -> 997/1000`) |
| Peak space (`S`, bits) | `777,888` | Word-aligned `P = 256` (`pw = 4, L_B = 1, L_BTMP = 2, L_MU = 5, L_W = 6`) |
| Certified length multiplier (`gamma`) | `314/10` (`31.4`) | Tight `1/100000` Lovasz slack (`alpha_2 = 13406/10000`) |
| RV64IM image size | `1,413` instructions (`5,652` bytes) | `program_sha256`: `0152984bb706f465fc1c09acfefbf8d4f3810ee0abeb69155119b579945d5e6d` |

## Key Technical Ideas

1. **2-Stage Progressive LLL Schedule (`966/1000 -> 997/1000`):**
   Inspired by Noah Stephens-Davidowitz's Progressive LLL observation, the entry driver runs the same fixed-point Cholesky LLL loop twice in sequence (`+7` instructions) using header slot `sb + 240` for the active Lovasz numerator. Stage 1 collapses the initial Hadamard potential (`M_sq_0 = 2^62`) in at most `1,402,104` swaps (`e_pair = 1243`). Stage 2 starts from the `7/5`-Lovasz-reduced basis `B_1`, whose potential satisfies `Phi(B_1) <= (7/5)^(k(k^2-1)/6) * Phi(B')` for every same-lattice basis `B'` (`Submission/ProgLLLMath.lean`), terminating in at most `2,078,488` swaps.

2. **Tightened Fixed-Point Cholesky Error Propagation (`K = 7, U = 9, slack = 1/100000`):**
   In `Submission/FPCholeskyMath.lean`, tightening the reduced/unreduced geometric error constants (`K: 8 -> 7`, `U: 10 -> 9`, `48/5 -> 42/5`, Lovasz slack `1/1000 -> 1/100000`) shrinks required fixed-point precision to `P = 256` bits (`7^48 * 10^6 <= 2^256`, `7000 * 9^48 * 2^34 <= 2^256`), reducing both peak memory `S` and per-iteration cycle cost while tightening `gamma` to `314/10`.
