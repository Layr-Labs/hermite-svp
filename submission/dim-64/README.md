# Certified Fixed-Point LLL Solver (`dim-64`, `gamma = 98.988`)

Certified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-64` covering every dimension `1 <= k <= p <= 64` and every eligible basis `RiscvDimensionInput p basis`.

## Certified Claim (`claim.json`)

| Metric | Value | Notes |
| --- | ---: | --- |
| Dimension (`n`) | `64` | Certified for all `1 <= k <= p <= 64` |
| Worst-case cycles (`W`) | `72,530,786,130,497` | Per-index `bD(j)` swap-cascade potential; `delta = 2041/2047`, `d_swap = 99708/100000` |
| Peak space (`S`, bits) | `778,368` (`95.02 KiB`) | 1000-instruction image with half-scale `MU` table (`L_MU = 3`, last-row storage omitted), compact `P = 192` fixed point |
| Certified length multiplier (`gamma`) | `98988 / 1000` (`98.988`) | One-stage LLL with `alpha = 1338762/1000000` |
| RV64IM image size | `1000` instructions (`4,000` bytes) | Appended half-scale `MU` read-double / write-halve tails plus `24 * ((k-1)*(k-2)/2)` stride trampoline |

## Algorithm & Key Innovations

1. **Per-Index `bD(j)` Weighted Swap-Cascade Potential (`GenFPLLL.lean`, `cyPhi`, `cyFPLLLAt`):**
   Each leading principal Gram minor `bD(B, j)` (`1 <= j < k`) is preserved across size-reduction and across swaps at indices `m != j` (`bD_rowSwap_adj_ne`), and shrinks strictly by `< d_swap_num / d_swap_den` on swaps at index `j` (`lll_swap_decreases_bD`). Per-index swap budgets `sw(j)` are tracked by a zero-slack telescoping cycle potential separating pre-branch work from branch cost, with the cheap swap-cascade branch for `j >= 2`.
2. **Tighter Certified Fixed-Point Error Analysis (`FPCholeskyMath.lean`, `FPParams`):**
   - Error analysis constants: `alpha <= 67/50` with `sqrt(alpha) <= 579/500`, Cholesky geometric bases `15/4` and `1737/400 = (15/4)*(579/500)`, and size-reduction base `1158/625 = (8/5)*(579/500)`.
   - Reduced precision budget `1530000 * (1737/400)^(k-2) * S1 <= 2^P` at `P = 192` yields certified row size-reduction coefficient bound `|gsMuQ| <= 5001/10000`.
   - Half-scale `MU` table (`L_MU = 3`): stored entries are `MU_row / 2`, doubled at read sites and halved at pass-write sites; the Cholesky row error bound is `47`, and parity loss at pass-write is absorbed by the `48`-coefficient stored-table bound.
   - **Last-row `MU` table trimming (space optimization):** the `MU` table allocation covers only the `(k-1)*(k-2)/2` entries needed by rows `< k-1`. The final row `i = k-1` is never read again, so its pass-write entries spill into the leading dead portion of the `invD` buffer (strictly before the slot for `invD[k-1]`), saving `(k-1)*FP_L_MU` words (`12,064` net bits at `k = 64`); the `fl_lp` loop exits directly after that final pass, so no persistent state is affected.
   - `delta = 2041/2047`, `alpha = 1338762/1000000`, `d_swap = 99708/100000`, `gamma = 98988/1000`, with `alpha^63 <= gamma^4`.
   - Per-index Hadamard swap budgets `sw1(j) = 16640 * j` via `2^70 * (99708/100000)^16640 < 1`.
3. **Certified Local Lemmas (`GenFPLLLSteps.lean`, `GenFPLLL.lean`):**
   Exact cycle accounting (`cyMain1`), fixed-point Cholesky/Lovasz soundness, and a fully verified RV64IM main loop (`run_fplll_main`) for all `1 <= k <= p <= 64`.

## File Map

- `programs.json`, `claim.json`: 1000-instruction RV64IM artifact and certified `(W, S, gamma)` claim.
- `Submission/FPCholeskyMath.lean`: Fixed-point `P = 192` Cholesky error bounds and LLL Hermite-factor bridge.
- `Submission/GenFPChol.lean`, `Submission/GenFPLLLSteps.lean`, `Submission/GenFPLLL.lean`, `Submission/BigIntOps3.lean`: Verified sub-loops, half-scale MU read/write tails, exact cycle bounds, and `run_fplll_main` proof.
- `Submission/Bound.lean`: Unimodular GCD + Schur-complement proof of `bD_le_alpha_pow_mul_bD_of_lovasz`.
- `RiscvMain.lean`: Top-level `HermiteSVP.RiscvChallenge.certificate` and `image_matches_artifact` proofs.
