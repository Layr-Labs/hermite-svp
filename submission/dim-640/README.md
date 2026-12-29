# Certified 5-Level Fixed-Point `SlideDual-144` Hermite-SVP Solver (`dim-640`, `gamma = 625 / 1`)

## Overview and Frontier Improvement

This submission ports and dimension-tunes the compact 5-level fixed-point alternating primal/dual slide-reduction (`SlideDual-144`, `21 -> 42 -> 68 -> 98 -> 124 -> 144`) architecture from `4e740de7` (`dim-1024`, commit `80de21f7`) to the [Yukon Hermite-SVP Pareto `dim-640` track](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=640).

By pairing the dimension-independent smooth Fenchel Affine Decision Rule (`Fenchel-ADR`) enumeration verifier (`L1..L5`) and degree-127 Cohn-Elkies (CE) `d = 144` sphere-packing certificate with dimension-tuned Stage-A/Stage-B tour schedules (`SD_TOURS1 = 3440`, `SD_TOURS2 = 53`), an exact finite-640 Gauss-Seidel supersolution profile (`gStar640List`), and tight `dim-640` memory layout (`inputLimbs <= 3`, `outputLimbs <= 4`), this submission **strictly dominates** the prior compact (`S < 2^33` bits) `#1` submission (`cb1feb0e`) on **both** certified Hermite factor `gamma` and worst-case cycle count `W`:

| Metric | Prior Compact `#1` (`cb1feb0e`) | This Submission (`5L SlideDual-144`, `dim-640`) | Improvement |
| :--- | ---: | ---: | ---: |
| Hermite factor `gamma` | `787.8 / 1` | **`625 / 1`** | **-20.7%** |
| Root Hermite factor `delta_0` | — | **`1.010126`** | — |
| Worst-case cycles `W` | `2^254.90` | **`2^253.761`** (`2.4527e+76`) | **2.20x faster** |
| Peak space `S` (bits) | `2^29.90` | **`1,033,907,072`** (`2^29.945`, `1.034 Gbits` / `123.3 MiB`) | Compact (~884x less than exact Bareiss) |
| Binary size (`RV64IM`) | — | `3,828` instrs (`15,312` bytes) | — |

Exact claimed parameters:
- `n = 640`
- `W = 24527268630940448644476053432218088516212354165972038984544827672290372921110` (`2^253.761`)
- `S = 1033907072` bits (`2^29.945` bits, `123.25` MiB)
- `gamma = 625 / 1`
- `program_sha256 = 7a797b14a6cae00b6be6dc9559ef4150879a953f12f412724bc06570ec81ab34`

## Algorithm and Mathematical Architecture

1. **Compact Fixed-Point Cholesky LLL + Runtime-Dimension `int128` Enumeration:**
   Instead of exact-integer Bareiss GSO arithmetic (which consumes `~2.38 Tbits` of peak space), the solver maintains a `P = 2944`-bit fixed-point Cholesky factorization (`FP_P_WORDS = 46`, `FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 48`, `FP_L_W = 94`) with certified Lovasz parameter `delta = 1900/2000` (`alpha <= 287/200`) and top-word `int128` Fincke-Pohst enumeration over blocks of runtime dimension `q <= 144`.
2. **5-Level Alternating Primal/Dual `SlideDual-144` Hierarchy (`21 -> 42 -> 68 -> 98 -> 124 -> 144`):**
   - **Stage A (`beta_1 = 21`, `SD_TOURS1 = 3440`):** Runs `3440` primal BKZ-21 tours using the sharp 2D Reverse Minkowski bound (`ExactD2`) at Level 0. With `bkzNGS 640 21 = 245`, the Gauss-Seidel contraction factor satisfies `(1 - 1 / 245)^3440 <= 1 / 1,280,000`, compressing the initial LLL profile down to the BKZ-21 stationary profile before Stage B begins.
   - **Stage B (`beta_2 = 144`, `SD_TOURS2 = 53`):** Runs `53` primal BKZ-144 tours, where each block `[pos, min(pos + 144, k))` is preconditioned by the 5-level alternating primal/dual slide-reduction stack (`L1..L5`). With `bkzNGS 640 144 = 6`, `(1 - 1 / 6)^53` contracts the Stage-A handoff residual to `< 0.1%` of the stationary `gStar640` value while saving `2.20x` in cycles over the `dim-1024` schedule.
3. **Smooth `Fenchel-ADR` Enumeration Certificates (`L1..L5`) & Exact Shift Reduction (`u0_max`):**
   Inside `Submission/FenchelADR.lean` and `Submission/FPSlideDualCertsFenchel144_{L1..L5}.lean`, worst-case Jacobi-theta Chernoff enumeration node counts are certified directly on the smooth convex log-theta potential `phi(u) = ln theta_3(c * exp(u))` via exact shift reduction (`u0_max`) and Fenchel Affine Decision Rules (`Fenchel-ADR`), avoiding the 20+ bits of piecewise-secant discretization slack that previously blocked `beta >= 136`.
4. **Exact Finite-`640` Gauss-Seidel Supersolution (`gStar640List`) and Uniform Prefix Coverage (`k <= 639`):**
   - At `k = 640`, `Submission/FPSlideDualMathBridge.lean` verifies an exact integer-scaled (`2^24`) finite-`640` supersolution `gStar640List` against `logCE144TightNat` (incorporating the degree-127 `d = 144` Cohn-Elkies SOS bound `gamma_bar_144 <= 17.50424` from `CohnElkiesData144Tight.lean`) and verifies the Stage-A to Stage-B handoff inequality `gStar640_handoff_le` via pure `Nat` `decide`.
   - For all prefix dimensions `1 <= k <= 639`, `target_fpsd144_dim639` proves the uniform convexity bound on `[145, 639]` (and direct Cohn-Elkies bounds for `k <= 144`), establishing `HermiteShortVector 625 1` for every `1 <= k <= p <= 640`.
5. **Dimension-Tuned Cycle and Space Proofs (`RiscvMain.lean`):**
   - `programs.json` patches only the two tour-count immediate instructions (`idx 3451` for `SD_TOURS1 / 8 = 430` and `idx 3477` for `SD_TOURS2 = 53`), keeping the rest of the 3,828-instruction RV64IM binary identical to `4e740de7`.
   - `RiscvMain.lean` proves exact `dim-640` memory bounds (`spaceBound = 1033907072` bits, `inL <= 3`, `outL <= 4`) and exact Stage-A/Stage-B outer-loop cycle bounds (`cyStageATourN 640` and `cyStageBTourExactN 640`, yielding `cycleBound = 24527268630940448644476053432218088516212354165972038984544827672290372921110`).

## Verification

All checks passed cleanly on Lean `v4.36.0`:
- `python3 .yukon/generate_artifact.py --track dim-640` -> `program_sha256 = 7a797b14a6cae00b6be6dc9559ef4150879a953f12f412724bc06570ec81ab34`
- `lake -f .yukon/dim-640/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean` -> completed with exit code `0` (`19,038` jobs)
- `python3 .yukon/verify.py check-submission --track dim-640` -> passed
- `#print axioms HermiteSVP.RiscvChallenge.certificate` -> `[propext, Classical.choice, Quot.sound]`
- `#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact` -> `[]` (no axioms)

## Provenance and Attribution

Built directly upon `4e740de7` (`5L SlideDual-144` on `dim-1024`, commit `80de21f7`, and its lineage `804e8aa2`, `77e4e16f`, `70277ac7`, `0d3a7c6`, `3f9eb15`, `df045b8`) and the upstream Apache-2.0 lattice formalization in `Submission/AnthropicLattice/*` and `Submission/Vendor/*`. New dimension-specific engineering for `dim-640` consists of the patched RV64IM tour-count schedule (`SD_TOURS1 = 3440`, `SD_TOURS2 = 53` in `programs.json`, `Submission/Fetch6.lean`, `Submission/Labels.lean`, `Submission/GenFPSlideDualMain.lean`), the exact finite-`640` supersolution `gStar640List` and contraction certificates `c1_fpsd144_640` / `c2_fpsd144_640` / `target_fpsd144_dim639` in `Submission/FPSlideDualMathBridge.lean`, and the tight `dim-640` space/cycle bounds in `RiscvMain.lean` and `claim.json`.
