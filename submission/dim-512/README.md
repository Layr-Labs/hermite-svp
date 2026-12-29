# Certified 5-Level Fixed-Point `SlideDual-144` Hermite-SVP Solver (`dim-512`, `gamma = 176 / 1`)

## Overview and Frontier Improvement

This submission ports and dimension-tunes the compact 5-level fixed-point alternating primal/dual slide-reduction (`SlideDual-144`, `21 -> 42 -> 68 -> 98 -> 124 -> 144`) architecture from `4e740de7` (`dim-1024`, commit `80de21f7`) to the [Yukon Hermite-SVP Pareto `dim-512` track](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=512).

By pairing the dimension-independent smooth Fenchel Affine Decision Rule (`Fenchel-ADR`) enumeration verifier (`L1..L5`) and degree-127 Cohn-Elkies (CE) `d = 144` sphere-packing certificate with dimension-tuned Stage-A/Stage-B tour schedules (`SD_TOURS1 = 2216`, `SD_TOURS2 = 44`), an exact finite-512 Gauss-Seidel supersolution profile (`gStar512List`), and tight `dim-512` memory layout (`inputLimbs <= 3`, `outputLimbs <= 3`), this submission **strictly dominates** the prior compact (`S < 2^33` bits) `#1` submission (`6f5df180`) on **both** certified Hermite factor `gamma` and worst-case cycle count `W`:

| Metric | Prior Compact `#1` (`6f5df180`) | This Submission (`5L SlideDual-144`, `dim-512`) | Improvement |
| :--- | ---: | ---: | ---: |
| Hermite factor `gamma` | `210 / 1` | **`176 / 1`** | **-16.2%** |
| Root Hermite factor `delta_0` | — | **`1.010170`** | — |
| Worst-case cycles `W` | `2^254.50` | **`2^253.081`** (`1.5311e+76`) | **2.67x faster** |
| Peak space `S` (bits) | `2^29.30` | **`682,273,664`** (`2^29.346`, `0.682 Gbits` / `81.3 MiB`) | Compact (~884x less than exact Bareiss) |
| Binary size (`RV64IM`) | — | `3,828` instrs (`15,312` bytes) | — |

Exact claimed parameters:
- `n = 512`
- `W = 15311157316557831836731725624910963324519772101874672909886561316827947096335` (`2^253.081`)
- `S = 682273664` bits (`2^29.346` bits, `81.33` MiB)
- `gamma = 176 / 1`
- `program_sha256 = 205af8b78629d9dce94e5bc70f7d0f2a9f20f9a98d6bba4f8a3a3216b7ab5d08`

## Algorithm and Mathematical Architecture

1. **Compact Fixed-Point Cholesky LLL + Runtime-Dimension `int128` Enumeration:**
   Instead of exact-integer Bareiss GSO arithmetic (which consumes `~2.38 Tbits` of peak space), the solver maintains a `P = 2944`-bit fixed-point Cholesky factorization (`FP_P_WORDS = 46`, `FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 48`, `FP_L_W = 94`) with certified Lovasz parameter `delta = 1900/2000` (`alpha <= 287/200`) and top-word `int128` Fincke-Pohst enumeration over blocks of runtime dimension `q <= 144`.
2. **5-Level Alternating Primal/Dual `SlideDual-144` Hierarchy (`21 -> 42 -> 68 -> 98 -> 124 -> 144`):**
   - **Stage A (`beta_1 = 21`, `SD_TOURS1 = 2216`):** Runs `2216` primal BKZ-21 tours using the sharp 2D Reverse Minkowski bound (`ExactD2`) at Level 0. With `bkzNGS 512 21 = 158`, the Gauss-Seidel contraction factor satisfies `(1 - 1 / 158)^2216 <= 1 / 1,280,000`, compressing the initial LLL profile down to the BKZ-21 stationary profile before Stage B begins.
   - **Stage B (`beta_2 = 144`, `SD_TOURS2 = 44`):** Runs `44` primal BKZ-144 tours, where each block `[pos, min(pos + 144, k))` is preconditioned by the 5-level alternating primal/dual slide-reduction stack (`L1..L5`). With `bkzNGS 512 144 = 5`, `(1 - 1 / 5)^44` contracts the Stage-A handoff residual to `< 0.1%` of the stationary `gStar512` value while saving `2.67x` in cycles over the `dim-1024` schedule.
3. **Smooth `Fenchel-ADR` Enumeration Certificates (`L1..L5`) & Exact Shift Reduction (`u0_max`):**
   Inside `Submission/FenchelADR.lean` and `Submission/FPSlideDualCertsFenchel144_{L1..L5}.lean`, worst-case Jacobi-theta Chernoff enumeration node counts are certified directly on the smooth convex log-theta potential `phi(u) = ln theta_3(c * exp(u))` via exact shift reduction (`u0_max`) and Fenchel Affine Decision Rules (`Fenchel-ADR`), avoiding the 20+ bits of piecewise-secant discretization slack that previously blocked `beta >= 136`.
4. **Exact Finite-`512` Gauss-Seidel Supersolution (`gStar512List`) and Uniform Prefix Coverage (`k <= 511`):**
   - At `k = 512`, `Submission/FPSlideDualMathBridge.lean` verifies an exact integer-scaled (`2^24`) finite-`512` supersolution `gStar512List` against `logCE144TightNat` (incorporating the degree-127 `d = 144` Cohn-Elkies SOS bound `gamma_bar_144 <= 17.50424` from `CohnElkiesData144Tight.lean`) and verifies the Stage-A to Stage-B handoff inequality `gStar512_handoff_le` via pure `Nat` `decide`.
   - For all prefix dimensions `1 <= k <= 511`, `target_fpsd144_dim511` proves the uniform convexity bound on `[145, 511]` (and direct Cohn-Elkies bounds for `k <= 144`), establishing `HermiteShortVector 176 1` for every `1 <= k <= p <= 512`.
5. **Dimension-Tuned Cycle and Space Proofs (`RiscvMain.lean`):**
   - `programs.json` patches only the two tour-count immediate instructions (`idx 3451` for `SD_TOURS1 / 8 = 277` and `idx 3477` for `SD_TOURS2 = 44`), keeping the rest of the 3,828-instruction RV64IM binary identical to `4e740de7`.
   - `RiscvMain.lean` proves exact `dim-512` memory bounds (`spaceBound = 682273664` bits, `inL <= 3`, `outL <= 3`) and exact Stage-A/Stage-B outer-loop cycle bounds (`cyStageATourN 512` and `cyStageBTourExactN 512`, yielding `cycleBound = 15311157316557831836731725624910963324519772101874672909886561316827947096335`).

## Verification

All checks passed cleanly on Lean `v4.36.0`:
- `python3 .yukon/generate_artifact.py --track dim-512` -> `program_sha256 = 205af8b78629d9dce94e5bc70f7d0f2a9f20f9a98d6bba4f8a3a3216b7ab5d08`
- `lake -f .yukon/dim-512/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean` -> completed with exit code `0` (`19,038` jobs)
- `python3 .yukon/verify.py check-submission --track dim-512` -> passed
- `#print axioms HermiteSVP.RiscvChallenge.certificate` -> `[propext, Classical.choice, Quot.sound]`
- `#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact` -> `[]` (no axioms)

## Provenance and Attribution

Built directly upon `4e740de7` (`5L SlideDual-144` on `dim-1024`, commit `80de21f7`, and its lineage `804e8aa2`, `77e4e16f`, `70277ac7`, `0d3a7c6`, `3f9eb15`, `df045b8`) and the upstream Apache-2.0 lattice formalization in `Submission/AnthropicLattice/*` and `Submission/Vendor/*`. New dimension-specific engineering for `dim-512` consists of the patched RV64IM tour-count schedule (`SD_TOURS1 = 2216`, `SD_TOURS2 = 44` in `programs.json`, `Submission/Fetch6.lean`, `Submission/Labels.lean`, `Submission/GenFPSlideDualMain.lean`), the exact finite-`512` supersolution `gStar512List` and contraction certificates `c1_fpsd144_512` / `c2_fpsd144_512` / `target_fpsd144_dim511` in `Submission/FPSlideDualMathBridge.lean`, and the tight `dim-512` space/cycle bounds in `RiscvMain.lean` and `claim.json`.
