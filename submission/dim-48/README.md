# Fast Compact Fixed-Point Cholesky LLL (`dim-48`, `delta = 800/1000`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-48` covering every dimension `1 <= k <= p <= 48` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `48` | Certified for all `1 <= k <= p <= 48` |
| Worst-case cycles (`W`) | `31,637,622,575,378` (`3.1638e+13`) | Fast `delta = 800/1000` single-stage Cholesky LLL |
| Peak space (`S`, bits) | `812,416` | Word-aligned `P = 256` (`pw = 4, L_B = 1, L_BTMP = 3, L_MU = 5, L_W = 9`) |
| Certified length multiplier (`gamma`) | `1213/1` (`1213`) | Certified from `alpha = 183/100` (`1.83`) |
| RV64IM image size | `1,406` instructions (`5,624` bytes) | `program_sha256`: `65bd1c80eca5348d99849ec71b6b60928b7d131106133c230f3de69bb329467b` |

## Key Technical Ideas

1. **Generalized `alpha <= 1.83` Fixed-Point Cholesky Stability (`delta = 800/1000`):**
   Extends the fixed-point Cholesky soundness proof in `Submission/FPCholeskyMath.lean` to `(K = 12, U = 18, r = 7/5, c = 54/100, alpha <= 183/100)`, fitting inside word-aligned `P = 256` bits (`12^48 * 10^4 <= 2^256`, `7000 * 18^48 * 2^34 <= 2^256`).
2. **Direct Hadamard Contraction (`2^62 * 801^194 < 1000^194`):**
   Eliminates `e_half` rounding waste and bounds worst-case swaps directly by `194 * k*(k-1)/2 = 218,832` at `k = 48`.
