# Fast Compact Fixed-Point Cholesky LLL (`dim-32`, `delta = 800/1000`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-32` covering every dimension `1 <= k <= p <= 32` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `32` | Certified for all `1 <= k <= p <= 32` |
| Worst-case cycles (`W`) | `3,660,117,406,047` (`3.6601e+12`) | Fast `delta = 800/1000` single-stage Cholesky LLL |
| Peak space (`S`, bits) | `358,336` | Word-aligned `P = 192` (`pw = 3, L_B = 1, L_BTMP = 2, L_MU = 4, L_W = 6`) |
| Certified length multiplier (`gamma`) | `1082/10` (`108.2`) | Certified from `alpha = 183/100` (`1.83`) |
| RV64IM image size | `1,406` instructions (`5,624` bytes) | `program_sha256`: `b4e4f8a31bec3910730deb7628841faf23facec7104fe41d1b78b75176a32b42` |

## Key Technical Ideas

1. **Generalized `alpha <= 1.83` Fixed-Point Cholesky Stability (`delta = 800/1000`):**
   Extends the fixed-point Cholesky soundness proof in `Submission/FPCholeskyMath.lean` to `(K = 12, U = 18, r = 7/5, c = 54/100, alpha <= 183/100)`, fitting inside word-aligned `P = 192` bits (`12^32 * 10^4 <= 2^192`, `7000 * 18^32 * 2^30 <= 2^192`).
2. **Direct Hadamard Contraction (`2^53 * 801^166 < 1000^166`):**
   Eliminates `e_half` rounding waste and bounds worst-case swaps directly by `166 * k*(k-1)/2 = 82,336` at `k = 32`.
