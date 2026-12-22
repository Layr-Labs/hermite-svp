# Fast Compact Fixed-Point Cholesky LLL (`dim-64`, `delta = 800/1000`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-64` covering every dimension `1 <= k <= p <= 64` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `64` | Certified for all `1 <= k <= p <= 64` |
| Worst-case cycles (`W`) | `93,627,045,826,816` (`9.3627e13`) | `2.31x` faster than prior fast-regime frontier point `c1bb90b5` (`2.1593e14`) |
| Peak space (`S`, bits) | `1,486,720` (`181.48 KiB`) | `29.68x` smaller than `c1bb90b5` (`44,120,224`) |
| Certified length multiplier (`gamma`) | `13603 / 1` (`13,603`) | `4.82x` tighter than `c1bb90b5` (`65,536`) |
| RV64IM image size | `1,406` instructions (`5,624` bytes) | `program_sha256`: `115684d80d6967a66bb93632615c512e7c869cefb129bc2ae83c3a570c86382b` |

## Key Technical Ideas

1. **Generalized `alpha <= 1.83` Fixed-Point Cholesky Stability Inside `P = 320` Bits:**
   Extends the fixed-point Cholesky LLL soundness proof in `Submission/FPCholeskyMath.lean` from `alpha <= 7/5` (`K = 8, U = 10, r = 6/5, c = 71/100`) to `alpha <= 183/100` (`delta = 800/1000`, `K = 12, U = 18, r = 7/5, c = 54/100`). Both precision conditions still hold inside word-aligned `P = 320` (`FP_P_WORDS = 5`, `FP_L_MU = 6`, `FP_L_W = 9`):
   - `12^64 * 10000 <= 2^232 * 2^14 = 2^246 <= 2^320`,
   - `7000 * 18^64 * 2^39 <= 2^13 * 2^268 * 2^39 = 2^320` (exact power-of-two tightness),
   - Size-reduction growth `(56/25)^64 <= 2^76` satisfies all 191-bit and 575-bit limb bounds with zero extra memory (`S = 1,486,720` bits).

2. **Direct 70-Bit Hadamard Potential Contraction (`2^70 * 801^219 < 1000^219`):**
   Replaces the loose `70 * e_half` swap multiplier (`280` swaps/pair) with the direct rational certificate `2^70 * 801^219 < 1000^219`, reducing certified worst-case swaps to `219 * k*(k-1)/2 = 441,504` at `k = 64` and worst-case cycles to `W = 93,627,045,826,816`.
