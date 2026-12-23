# Fast Compact Fixed-Point Cholesky LLL (`dim-128`, `delta = 800/1000`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-128` covering every dimension `1 <= k <= p <= 128` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `128` | Certified for all `1 <= k <= p <= 128` |
| Worst-case cycles (`W`) | `3,186,896,900,116,201` (`3.1869e+15`) | Fast `delta = 800/1000` single-stage Cholesky LLL |
| Peak space (`S`, bits) | `8,288,704` | Word-aligned `P = 640` (`pw = 10, L_B = 1, L_BTMP = 5, L_MU = 11, L_W = 14`) |
| Certified length multiplier (`gamma`) | `215200000/1` (`2.152e+08`) | Certified from `alpha = 183/100` (`1.83`) |
| RV64IM image size | `1,406` instructions (`5,624` bytes) | `program_sha256`: `9f8ab45d05d9f7497cf5f72027cad98a32a9c54679c36368554f35c03e98a80c` |

## Key Technical Ideas

1. **Generalized `alpha <= 1.83` Fixed-Point Cholesky Stability (`delta = 800/1000`):**
   Extends the fixed-point Cholesky soundness proof in `Submission/FPCholeskyMath.lean` to `(K = 12, U = 18, r = 7/5, c = 54/100, alpha <= 183/100)`, fitting inside word-aligned `P = 640` bits (`12^128 * 10^4 <= 2^640`, `7000 * 18^128 * 2^56 <= 2^640`).
2. **Direct Hadamard Contraction (`2^103 * 801^322 < 1000^322`):**
   Eliminates `e_half` rounding waste and bounds worst-case swaps directly by `322 * k*(k-1)/2 = 2,617,216` at `k = 128`.
