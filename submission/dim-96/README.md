# Fast Compact Fixed-Point Cholesky LLL (`dim-96`, `delta = 800/1000`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-96` covering every dimension `1 <= k <= p <= 96` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `96` | Certified for all `1 <= k <= p <= 96` |
| Worst-case cycles (`W`) | `653,415,783,632,488` (`6.5342e+14`) | Fast `delta = 800/1000` single-stage Cholesky LLL |
| Peak space (`S`, bits) | `4,109,824` | Word-aligned `P = 512` (`pw = 8, L_B = 1, L_BTMP = 4, L_MU = 9, L_W = 11`) |
| Certified length multiplier (`gamma`) | `1711027/1` (`1.711e+06`) | Certified from `alpha = 183/100` (`1.83`) |
| RV64IM image size | `1,406` instructions (`5,624` bytes) | `program_sha256`: `eecb296d0738d9db9d1ce66169fb082af7957c1819463ddc689a114bab49b097` |

## Key Technical Ideas

1. **Generalized `alpha <= 1.83` Fixed-Point Cholesky Stability (`delta = 800/1000`):**
   Extends the fixed-point Cholesky soundness proof in `Submission/FPCholeskyMath.lean` to `(K = 12, U = 18, r = 7/5, c = 54/100, alpha <= 183/100)`, fitting inside word-aligned `P = 512` bits (`12^96 * 10^4 <= 2^512`, `7000 * 18^96 * 2^47 <= 2^512`).
2. **Direct Hadamard Contraction (`2^87 * 801^272 < 1000^272`):**
   Eliminates `e_half` rounding waste and bounds worst-case swaps directly by `272 * k*(k-1)/2 = 1,240,320` at `k = 96`.
