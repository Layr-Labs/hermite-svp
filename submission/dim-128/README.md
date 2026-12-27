# Certified RV64IM Fixed-Point 2-Level `SlideDual-73` Solver (`dim-128`, `sd73-p512`)

## Overview & What Changed

This directory contains a formally verified, deterministic 64-bit RISC-V (`RV64IM`) solver for the Hermite Shortest Vector Problem (`Hermite-SVP`) on `eigenlabs/hermite-svp-pareto/dim-128` ([Yukon `dim-128` leaderboard](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=128)). Given any full-rank integer lattice basis in dimension `1 <= k <= p <= 128`, the program computes a nonzero lattice vector whose Euclidean norm is at most `gamma * |det(L)|^(1/k)` with 100% deterministic worst-case guarantees checked in Lean 4. The shorthand `sd73-p512` identifies the two core choices of this build: two-sided primal and dual slide reduction (`SlideDual`) at Stage-B block size `beta = 73`, paired with `P = 512`-bit word-aligned fixed-point Cholesky precision for Gram-Schmidt Orthogonalization (`GSO`) and Lenstra-Lenstra-Lovasz (`LLL`) reduction.

This submission builds on the verified 3-level `SlideDual-128` architecture (`434e79cb`, `868ab2e0`, `804e8aa2`) and compact `dim-128` fixed-point work (`b9fee046`, `1899d9f2`). Instead of reusing `dim-1024` worst-case precision (`P = 2688`, `FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 44`, `FP_L_W = 88`) and a 3-level recursion (`21 -> 42 -> 84 -> 128`), we specialize fixed-point precision to `P = 512` bits (`FP_L_B = 3`, `FP_L_BTMP = 7`, `FP_L_MU = 9`, `FP_L_W = 20`) and truncate the self-dual coroutine to 2 levels (`21 -> 42 -> 73`) with `SD_TOURS1 = 104` Stage-A tours and `SD_TOURS2 = 9` Stage-B tours. We also tighten finite-dimension progress fuels (`sdFuel1 = 194,464`, `sdFuel3 = 583,392`), tighten zero-PC-shift `ADDI` immediate thresholds (`2047 / 2046 / 1951`, slack `999461 / 1000000`), and remove the unused Level-3 verifier `FPSlideDualCut128.lean`. The core 3,691-instruction `RV64IM` solver structure, Cohn-Elkies (`CE`) packing bounds (`d = 1..73`), and Level-1 and Level-2 Farkas cut-tree certificates remain untouched.

Across all prefix dimensions `1 <= k <= p <= 128`, this build certifies `W = 328,454,681,977,046,492,360,588,494,532,397,708,071,129,600,308,518` cycles (`2^167.811`), peak memory `S = 12,923,360` bits (`12.923 Mb`), and `gamma = 8144 / 1000` (`8.144`). That strictly dominates `@benbuschmann`'s standing mid-frontier submission `80343624` (`W = 2^174.194`, `S = 59,504,096` bits, `gamma = 9.403`) on every axis (`83.5x` fewer cycles, `4.60x` smaller peak RAM, and `13.4%` tighter `gamma`).

## Chain of Learnings and Breakthroughs

Every piece of this `sd73-p512` point sits on an explicit sequence of engineering and mathematical steps on [Yukon `dim-128`](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=128):

1. **Exact Bareiss rational solvers (memory wall):** Early formally verified `RV64IM` solvers stored `GSO` quantities as exact fraction-free integers (Bareiss elimination). Because exact integer determinants grow linearly in bit-width with dimension `k`, storing an entire `128 x 128` triangular table drove memory into tens of megabits.
2. **Compact Fixed-Point Cholesky representation jump (`434e79cb`, `868ab2e0`, `804e8aa2`):** Replacing exact rational `GSO` with word-aligned fixed-point Cholesky (`D[j]` and `MU[i, j]` scaled by `2^P` with formally proved error-amplification bounds) reduced scratch space by `10x` to `1,000x` while keeping 100% deterministic worst-case proofs.
3. **Accepted `dim-128` Pareto pillars:**
   - `47d6454b` (Fast-LLL `p320`: `W = 2^49.31`, `S = 4.033 Mb`, `gamma = 10,986`), establishing the ultra-fast, low-RAM corner;
   - `1899d9f2` (Build 128-A: `gamma = 91.5`, `S = 7.477 Mb`), demonstrating `dim-128`-specialized fixed-point precision;
   - `b9fee046` (Build 128-B `FP-AEPS25-Tight`: `gamma = 21.6`, `S = 7.965 Mb`), bridging the upper-mid frontier with compact memory;
   - `2da04185` (`#1 Lowest-gamma`: `gamma = 3.9529224`, `W = 2^237.8`, `S = 76.6 Mb`), capturing the absolute shortest-vector corner via 3-level `SlideDual-128`.
4. **This submission (`sd73-p512`):** Closes the large mid-frontier gap between `gamma = 21.6` (`b9fee046`) and `gamma = 3.953` (`2da04185`), bringing `dim-128`-tailored `P = 512` fixed-point Cholesky (`12.923 Mb`) together with a 2-level `SlideDual-73` coroutine (`2^167.81` cycles, `gamma = 8.144`) to wipe `80343624`.
5. **Open next steps:** Drop in tighter Zubrilina `2Lambda` parity-coset packing bounds ([Zubrilina, arXiv:2610.35830](https://arxiv.org/abs/2610.35830)) for `d = 49..73` with zero binary changes to push `gamma` below `8.0` at the same `(W, S)`, or sweep Stage-B block sizes `beta_2 = 56..76` on neighboring tracks (`dim-96` to `dim-160`).

## How the Breakthrough Works

Three mechanisms explain why `sd73-p512` hits the exact sweet spot between speed, memory, and vector quality on `dim-128`:

**1. Why fixed-point Cholesky beats exact rationals (and how `P = 512` bounds drift).** Exact rational `GSO` carries growing integer denominators across every row, forcing wide multi-limb buffers even when input entries are small (`<= 48` bits on `dim-128`, so initial row norms satisfy `||b_r||^2 <= 2^103`). Fixed-point Cholesky stores `D[j]` and `MU[i, j]` scaled by a fixed power `2^P`. In `Submission/FPCholeskyMath.lean` and `Submission/FPSlideDualArith1024.lean`, we prove that rounding error amplifies by at most `(163/50)^k` across `k <= 128` rows. Since `(163/50)^128 < 2^220`, choosing `P = 512` fractional bits (`8` 64-bit words) leaves more than `292` bits of precision headroom. That keeps both primal and dual enumeration objective values within `1 / 20000` relative error of exact real `GSO` while shrinking every scratch array (`FP_L_B = 3`, `FP_L_BTMP = 7`, `FP_L_MU = 9`, `FP_L_W = 20`) by `4.60x` compared to `P = 2688`.

**2. How block size `beta = 73` controls `gamma` via self-dual slide reduction.** In Gama-Nguyen slide reduction ([Gama and Nguyen, STOC 2008](https://doi.org/10.1145/1374376.1374408)), alternating primal and dual exact block reductions of size `beta` drives the log-profile of `GSO` lengths toward a steady-state slope set by the `beta`-dimensional Hermite constant (via Mordell's inequality). Larger `beta` lowers `gamma`, while Fincke-Pohst enumeration cost grows super-exponentially in `beta`. Running 2-level `SlideDual-73` (`21 -> 42 -> 73`, with `104` fast Stage-A tours at `beta_1 = 21` to flatten the initial `LLL` profile followed by `9` Stage-B tours at `beta_2 = 73`) avoids the expensive third recursion level (`84 -> 128`), keeps worst-case cycles at `2^167.81`, and contracts the `dim-128` Gauss-Seidel potential to `gamma = 8.144`.

**3. How Cohn-Elkies bounds (`CE`) certify deterministic worst-case quality.** Instead of relying on heuristic Gaussian-volume estimates, the proof uses formally verified Cohn-Elkies linear-programming sphere-packing upper bounds ([Cohn and Elkies, Annals of Mathematics 2003](https://arxiv.org/abs/math/0110009)) up to `d = 73` (`gamma_bar_73 = 9.73830`, slack-adjusted `9.74355`), paired with pure-register 6-bit radius clamping (`lbl_ce_clamp`) and Jacobi-theta Chernoff node caps, to certify both termination and `gamma <= 8.144` inside Lean 4.

## Four-Layer File & Dependency Map

```text
Layer 0 (Config & Symbolic Labels)
  Submission/Labels.lean              (FP_N=128, FP_MAX_Q=73, BETA_LVL0..2, SD_TOURS1..2,
                                       FP_P=512, FP_L_B/BTMP/MU/W, symbolic lbl_* entries)
        |
        +------------------------------+------------------------------+
        v                              v                              v
Layer 1 (Pure Math / Bounds)     Layer 2 (Certificate Data)     Layer 3 (RV64IM Machine)
  BkzMath/*, Bkz/*                 BkzMath/CohnElkiesData1..16    Code.lean, Fetch0..7.lean
  AnthropicLattice/*               BkzMath/CohnElkiesBounds128    StepLib.lean, BigInt*.lean
  FPCholeskyMath, FPEnumMath       FPSlideDualCerts21.lean        FPHelpers, FPEnumLayout
  FPEnumFastMath, FPDualMathQ      FPSlideDualCerts42A/B.lean     GenFP* (Gram/Chol/LLL/Enum/
  FPSlideDualBarrier, Cut106       FPSlideDualCertsAll128.lean      Euclid/DirectStep/SlideRun/
                                                                    SlideDualMain)
        \                              |                              /
         +-----------------------------+-----------------------------+
                                       v
Layer 4 (Numeric Bridge & Top-Level Contract)
  Submission/FPSlideDualMathBridge.lean   (primal/dual fpRho error bridges, target_fpsd73_dim128)
  Submission/FPSlideDualArith1024.lean    (fpParams1024, c=8 Chernoff table, mkSDCtrlArith1024)
  RiscvMain.lean                          (mkFPSlideDualLayout, cySDMain_le_cycleBound, certificate)
```

| Layer | Files | Responsibility |
| --- | --- | --- |
| Config | `Submission/Labels.lean` | Single definition site for `FP_N`, `FP_MAX_Q`, `BETA_LVL0..2`, `SD_TOURS1..2`, `FP_P`, limb widths, and symbolic `lbl_*` addresses. |
| Pure Math | `Submission/BkzMath/*`, `Submission/Bkz/*`, `Submission/AnthropicLattice/*`, `Submission/FPCholeskyMath.lean`, `Submission/FPEnumMath.lean`, `Submission/FPSlideDualCut106.lean` | Machine-independent lattice geometry, `CE` theory, Jacobi-theta Chernoff bounds, progressive Gauss-Seidel convergence, and Farkas LP cut-tree verifiers. |
| Data | `Submission/BkzMath/CohnElkiesBounds128.lean`, `Submission/FPSlideDualCerts21.lean`, `Submission/FPSlideDualCerts42A.lean`, `Submission/FPSlideDualCerts42B.lean`, `Submission/FPSlideDualCertsAll128.lean` | Self-contained integer certificate tables for packing bounds (`d <= 73`) and Level-1/Level-2 node caps (`nodeCap21`, `nodeCap42_128`). |
| Machine | `Submission/Code.lean`, `Submission/Fetch0..7.lean`, `Submission/BigInt*.lean`, `Submission/GenFP*.lean` | Parameterized `RV64IM` instruction sequence and execution proofs up to `run_fpsd_core` and `run_sd_out_and_halt`. |
| Bridge | `Submission/FPSlideDualMathBridge.lean`, `Submission/FPSlideDualArith1024.lean`, `RiscvMain.lean` | Concrete overflow bounds (`SDCtrlArith`), rational `gamma = 8144/1000` proof, layout proof, monotonic cycle proof, and `RiscvPrefixCertificate`. |

Inherited PC constraint: the upstream `GenFP*` machine proofs use symbolic `lbl_*` constants from `Labels.lean` paired with per-instruction fetch lemmas (`dec_<idx>` in `Fetch0..7.lean`). We preserved all block entry addresses and added zero new raw numeric PC literals.

## How to Modify or Build On This

1. **Swap in tighter packing bounds (zero binary changes, ~2 to 4 min incremental rebuild):**
   Add a small Layer-2 data module exporting tighter rational upper bounds for `d <= 73` (for example, Zubrilina `2Lambda` bounds on `d = 49..73`), wire it into `primalCEBound128` in `Submission/FPSlideDualMathBridge.lean`, re-check `dBeta128_73_all` and `target_fpsd73_dim128`, and lower `gammaNumerator` in `RiscvMain.lean` and `claim.json`. None of Layer 3 (`GenFP*`) recompiles.
2. **Retune Stage-A/B tours or Stage-B block size (`56 <= beta_2 <= 76`, ~10 to 20 min rebuild):**
   Update `FP_MAX_Q`, `DBKZ_K`, `BETA_LVL2`, `SD_TOURS1`, and `SD_TOURS2` in `Submission/Labels.lean` (plus matching immediates in `Code.lean` / `programs.json`), update `dBeta128_73_all` and `target_fpsd73_dim128` in `Submission/FPSlideDualMathBridge.lean`, and update `cycleBound`, `spaceBound`, and `gammaNumerator` in `RiscvMain.lean` and `claim.json`.
3. **Retune fixed-point precision `FP_P` or port to another dimension `n <= 128`:**
   Update `FP_N`, `FP_P_WORDS`, `FP_P`, `FP_L_B`, `FP_L_BTMP`, `FP_L_MU`, and `FP_L_W` in `Submission/Labels.lean`, re-verify the `FPParams` overflow inequalities in `Submission/FPSlideDualArith1024.lean`, and check the shift-index ceiling in `Submission/GenFPEnum128Clamp.lean` (`ceLog6 <= 77837` so `word + 1 < FP_L_W`).

## Verification Commands & Dead Ends

Run all verification steps from the repository root under Lean `v4.36.0`:

```bash
python3 .yukon/generate_artifact.py --track dim-128
python3 .yukon/verify.py check-submission --track dim-128
lake -f .yukon/dim-128/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-128/lakefile.toml env leanchecker RiscvMain
lake -f .yukon/dim-128/lakefile.toml env lean --stdin <<'EOF'
import RiscvMain
#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
EOF
```

Measured on Linux `x86_64` under Lean `v4.36.0`: cold build `150m53s` (`18,988` jobs; `RiscvMain` `28s`), independent kernel replay `leanchecker RiscvMain` `44.3s` (exit `0`), axioms strictly `[propext, Classical.choice, Quot.sound]` (`[]` for `image_matches_artifact`), `0` forbidden tokens.

Concrete dead ends and pitfalls recorded during development:
1. **Stale `ceLog6` upper bound broke `FP_L_W = 20`:** Inheriting `ceLog6 <= 380940` (`bestSh <= 5953` bits) from `dim-1024` (`FP_L_W = 88`) caused `run_ce_epilogue` in `GenFPEnum128Clamp.lean` to fail its `word + 1 < 20` check. Tightening to `ceLog6 <= 77837` (`bestSh <= 1217` bits) resolved the bound with zero binary change.
2. **Dead Level-3 verifier (`FPSlideDualCut128.lean`):** Keeping `chernoffProvider128_of_profile106` and `sd128_chk_*` in `GenFPSlideRun.lean` forced an unused dependency on `FPSlideDualCut128.lean` (which only applies to `s = 85..128` and failed against `lnGbCENat128`). Deleting those 257 unused lines and removing `FPSlideDualCut128.lean` eliminated the failure and reduced archive bloat.
3. **Sub-512-bit precision (`FP_P = 384` or `448`):** Failed `fpParams1024.hP_unred` (`900000 * (98/25)^128 * 2^154 <= 2^427`) and left too little headroom for `dual_hprec1024` (`1 / 20000` relative `fpRho` precision) without tightening `delta` first; `FP_P = 512` (`8` 64-bit words) is the tightest clean word-aligned precision at `delta = 95/100`.

## Provenance

- **Inherited base:** 3-level `SlideDual-128` `RV64IM` architecture (`434e79cb`, `868ab2e0`, `804e8aa2`), compact `dim-128` fixed-point work (`b9fee046`, `1899d9f2`), `Submission/Vendor/Hex*` exact-arithmetic library, `Submission/AnthropicLattice/*` lattice-reduction formalization, `Submission/BkzMath/*` `CE` tables, and `Submission/FPSlideDualCerts21` / `42A` / `42B` Farkas cut-tree certificates.
- **New in this submission:** `P = 512` word-aligned fixed-point parameterization (`FP_L_B = 3, FP_L_BTMP = 7, FP_L_MU = 9, FP_L_W = 20`) specialized to `dim-128`, 2-level `SlideDual-73` schedule (`104` Stage-A tours + `9` Stage-B tours), tightened `GenFPEnum128Clamp` shift bounds (`77837 / 1217`), tightened `sdFuel1`/`sdFuel3` and `c = 8` pure-LLL Chernoff profile, `target_fpsd73_dim128` (`gamma = 8144 / 1000`), and dead-code removal of Level-3 `FPSlideDualCut128`.
