# 2-Stage Progressive Fixed-Point Cholesky LLL (`dim-96`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-96` covering every dimension `1 <= k <= p <= 96` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `96` | Certified for all `1 <= k <= p <= 96` |
| Worst-case cycles (`W`) | `9,262,537,171,910,388` (`9.2625e+15`) | 2-stage progressive schedule (`966/1000 -> 997/1000`) |
| Peak space (`S`, bits) | `3,474,528` | Word-aligned `P = 384` (`pw = 6, L_B = 1, L_BTMP = 3, L_MU = 7, L_W = 9`) |
| Certified length multiplier (`gamma`) | `1056/1` (`1056`) | Tight `1/100000` Lovasz slack (`alpha_2 = 13406/10000`) |
| RV64IM image size | `1,413` instructions (`5,652` bytes) | `program_sha256`: `cae0a92d241f9eb530b55eb871cbfba898a6927768d2f0b416584e36835d55e0` |

## Key Technical Ideas

1. **2-Stage Progressive LLL Schedule (`966/1000 -> 997/1000`):**
   Inspired by Noah Stephens-Davidowitz's Progressive LLL observation, the entry driver runs the same fixed-point Cholesky LLL loop twice in sequence (`+7` instructions) using header slot `sb + 240` for the active Lovasz numerator. Stage 1 collapses the initial Hadamard potential (`M_sq_0 = 2^87`) in at most `7,952,640` swaps (`e_pair = 1744`). Stage 2 starts from the `7/5`-Lovasz-reduced basis `B_1`, whose potential satisfies `Phi(B_1) <= (7/5)^(k(k^2-1)/6) * Phi(B')` for every same-lattice basis `B'` (`Submission/ProgLLLMath.lean`), terminating in at most `16,616,072` swaps.

2. **Tightened Fixed-Point Cholesky Error Propagation (`K = 7, U = 9, slack = 1/100000`):**
   In `Submission/FPCholeskyMath.lean`, tightening the reduced/unreduced geometric error constants (`K: 8 -> 7`, `U: 10 -> 9`, `48/5 -> 42/5`, Lovasz slack `1/1000 -> 1/100000`) shrinks required fixed-point precision to `P = 384` bits (`7^96 * 10^6 <= 2^384`, `7000 * 9^96 * 2^47 <= 2^384`), reducing both peak memory `S` and per-iteration cycle cost while tightening `gamma` to `1056/1`.
