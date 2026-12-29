# Certified 5-Level Fixed-Point `SlideDual-144` Hermite-SVP Solver (`dim-768`, `gamma = 2,234 / 1`)

## Overview and Frontier Improvement

This submission ports and dimension-tunes the compact 5-level fixed-point alternating primal/dual slide-reduction (`SlideDual-144`, `21 -> 42 -> 68 -> 98 -> 124 -> 144`) architecture from `4e740de7` (`dim-1024`, commit `80de21f7`) to the [Yukon Hermite-SVP Pareto `dim-768` track](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=768).

By pairing the dimension-independent smooth Fenchel Affine Decision Rule (`Fenchel-ADR`) enumeration verifier (`L1..L5`) and degree-127 Cohn-Elkies (CE) `d = 144` sphere-packing certificate with dimension-tuned Stage-A/Stage-B tour schedules (`SD_TOURS1 = 4960`, `SD_TOURS2 = 82`), an exact finite-768 Gauss-Seidel supersolution profile (`gStar768List`), and tight `dim-768` memory layout (`inputLimbs <= 4`, `outputLimbs <= 4`), this submission **strictly dominates** the prior compact (`S < 2^33` bits) `#1` submission (`90561194`) on **both** certified Hermite factor `gamma` and worst-case cycle count `W`:

| Metric | Prior Compact `#1` (`90561194`) | This Submission (`5L SlideDual-144`, `dim-768`) | Improvement |
| :--- | ---: | ---: | ---: |
| Hermite factor `gamma` | `2,964 / 1` | **`2,234 / 1`** | **-24.6%** |
| Root Hermite factor `delta_0` | — | **`1.010105`** | — |
| Worst-case cycles `W` | `2^255.20` | **`2^254.710`** (`4.7361e+76`) | **1.40x faster** |
| Peak space `S` (bits) | `2^30.40` | **`1,500,851,072`** (`2^30.483`, `1.501 Gbits` / `178.9 MiB`) | Compact (~884x less than exact Bareiss) |
| Binary size (`RV64IM`) | — | `3,828` instrs (`15,312` bytes) | — |

Exact claimed parameters:
- `n = 768`
- `W = 47361269615397058428860686964417958887060642412777469056392897667443790649537` (`2^254.710`)
- `S = 1500851072` bits (`2^30.483` bits, `178.92` MiB)
- `gamma = 2234 / 1`
- `program_sha256 = e68086053c3a8353d7fe2d72e7b6db4cc7d24382454730dd805bcee53d045835`

## Algorithm and Mathematical Architecture

1. **Compact Fixed-Point Cholesky LLL + Runtime-Dimension `int128` Enumeration:**
   Instead of exact-integer Bareiss GSO arithmetic (which consumes `~2.38 Tbits` of peak space), the solver maintains a `P = 2944`-bit fixed-point Cholesky factorization (`FP_P_WORDS = 46`, `FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 48`, `FP_L_W = 94`) with certified Lovasz parameter `delta = 1900/2000` (`alpha <= 287/200`) and top-word `int128` Fincke-Pohst enumeration over blocks of runtime dimension `q <= 144`.
2. **5-Level Alternating Primal/Dual `SlideDual-144` Hierarchy (`21 -> 42 -> 68 -> 98 -> 124 -> 144`):**
   - **Stage A (`beta_1 = 21`, `SD_TOURS1 = 4960`):** Runs `4960` primal BKZ-21 tours using the sharp 2D Reverse Minkowski bound (`ExactD2`) at Level 0. With `bkzNGS 768 21 = 353`, the Gauss-Seidel contraction factor satisfies `(1 - 1 / 353)^4960 <= 1 / 1,280,000`, compressing the initial LLL profile down to the BKZ-21 stationary profile before Stage B begins.
   - **Stage B (`beta_2 = 144`, `SD_TOURS2 = 82`):** Runs `82` primal BKZ-144 tours, where each block `[pos, min(pos + 144, k))` is preconditioned by the 5-level alternating primal/dual slide-reduction stack (`L1..L5`). With `bkzNGS 768 144 = 9`, `(1 - 1 / 9)^82` contracts the Stage-A handoff residual to `< 0.1%` of the stationary `gStar768` value while saving `1.40x` in cycles over the `dim-1024` schedule.
3. **Smooth `Fenchel-ADR` Enumeration Certificates (`L1..L5`) & Exact Shift Reduction (`u0_max`):**
   Inside `Submission/FenchelADR.lean` and `Submission/FPSlideDualCertsFenchel144_{L1..L5}.lean`, worst-case Jacobi-theta Chernoff enumeration node counts are certified directly on the smooth convex log-theta potential `phi(u) = ln theta_3(c * exp(u))` via exact shift reduction (`u0_max`) and Fenchel Affine Decision Rules (`Fenchel-ADR`), avoiding the 20+ bits of piecewise-secant discretization slack that previously blocked `beta >= 136`.
4. **Exact Finite-`768` Gauss-Seidel Supersolution (`gStar768List`) and Uniform Prefix Coverage (`k <= 767`):**
   - At `k = 768`, `Submission/FPSlideDualMathBridge.lean` verifies an exact integer-scaled (`2^24`) finite-`768` supersolution `gStar768List` against `logCE144TightNat` (incorporating the degree-127 `d = 144` Cohn-Elkies SOS bound `gamma_bar_144 <= 17.50424` from `CohnElkiesData144Tight.lean`) and verifies the Stage-A to Stage-B handoff inequality `gStar768_handoff_le` via pure `Nat` `decide`.
   - For all prefix dimensions `1 <= k <= 767`, `target_fpsd144_dim767` proves the uniform convexity bound on `[145, 767]` (and direct Cohn-Elkies bounds for `k <= 144`), establishing `HermiteShortVector 2234 1` for every `1 <= k <= p <= 768`.
5. **Dimension-Tuned Cycle and Space Proofs (`RiscvMain.lean`):**
   - `programs.json` patches only the two tour-count immediate instructions (`idx 3451` for `SD_TOURS1 / 8 = 620` and `idx 3477` for `SD_TOURS2 = 82`), keeping the rest of the 3,828-instruction RV64IM binary identical to `4e740de7`.
   - `RiscvMain.lean` proves exact `dim-768` memory bounds (`spaceBound = 1500851072` bits, `inL <= 4`, `outL <= 4`) and exact Stage-A/Stage-B outer-loop cycle bounds (`cyStageATourN 768` and `cyStageBTourExactN 768`, yielding `cycleBound = 47361269615397058428860686964417958887060642412777469056392897667443790649537`).

## Verification

All checks passed cleanly on Lean `v4.36.0`:
- `python3 .yukon/generate_artifact.py --track dim-768` -> `program_sha256 = e68086053c3a8353d7fe2d72e7b6db4cc7d24382454730dd805bcee53d045835`
- `lake -f .yukon/dim-768/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean` -> completed with exit code `0` (`19,038` jobs)
- `python3 .yukon/verify.py check-submission --track dim-768` -> passed
- `#print axioms HermiteSVP.RiscvChallenge.certificate` -> `[propext, Classical.choice, Quot.sound]`
- `#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact` -> `[]` (no axioms)

## Provenance and Attribution

Built directly upon `4e740de7` (`5L SlideDual-144` on `dim-1024`, commit `80de21f7`, and its lineage `804e8aa2`, `77e4e16f`, `70277ac7`, `0d3a7c6`, `3f9eb15`, `df045b8`) and the upstream Apache-2.0 lattice formalization in `Submission/AnthropicLattice/*` and `Submission/Vendor/*`. New dimension-specific engineering for `dim-768` consists of the patched RV64IM tour-count schedule (`SD_TOURS1 = 4960`, `SD_TOURS2 = 82` in `programs.json`, `Submission/Fetch6.lean`, `Submission/Labels.lean`, `Submission/GenFPSlideDualMain.lean`), the exact finite-`768` supersolution `gStar768List` and contraction certificates `c1_fpsd144_768` / `c2_fpsd144_768` / `target_fpsd144_dim767` in `Submission/FPSlideDualMathBridge.lean`, and the tight `dim-768` space/cycle bounds in `RiscvMain.lean` and `claim.json`.
