# Fast Compact Fixed-Point Cholesky LLL (`dim-1024`, `delta = 800/1000`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-1024` covering every dimension `1 <= k <= p <= 1024` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `1024` | Certified for all `1 <= k <= p <= 1024` |
| Worst-case cycles (`W`) | `1,382,227,736,163,099,344,123` (`1.3822e+21`) | Fast `delta = 800/1000` single-stage Cholesky LLL |
| Peak space (`S`, bits) | `3,139,582,016` | Word-aligned `P = 4608` (`pw = 72, L_B = 5, L_BTMP = 28, L_MU = 73, L_W = 96`) |
| Certified length multiplier (`gamma`) | `13240000000000000000000000000000000000000000000000000000000000000000/1` (`1.324e+67`) | Certified from `alpha = 183/100` (`1.83`) |
| RV64IM image size | `1,406` instructions (`5,624` bytes) | `program_sha256`: `1abdc4449e3d64af4fd59e802420ba21f897fea507596ab745705ffbd58a66db` |

## Key Technical Ideas

1. **Generalized `alpha <= 1.83` Fixed-Point Cholesky Stability (`delta = 800/1000`):**
   Extends the fixed-point Cholesky soundness proof in `Submission/FPCholeskyMath.lean` to `(K = 12, U = 18, r = 7/5, c = 54/100, alpha <= 183/100)`, fitting inside word-aligned `P = 4608` bits (`12^1024 * 10^4 <= 2^4608`, `7000 * 18^1024 * 2^283 <= 2^4608`).
2. **Direct Hadamard Contraction (`2^554 * 801^1731 < 1000^1731`):**
   Eliminates `e_half` rounding waste and bounds worst-case swaps directly by `1731 * k*(k-1)/2 = 906,656,256` at `k = 1024`.
