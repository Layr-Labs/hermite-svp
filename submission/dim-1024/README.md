# Certified 5-Level Fixed-Point `SlideDual-144` Hermite-SVP Solver (`dim-1024`, `gamma = 28,704 / 1`)

## Overview and What Changed

This submission builds directly on our prior compact fixed-point 3-level alternating primal/dual slide reduction (`SlideDual-132`) solver (`804e8aa2`, `gamma = 52,347 / 1`, `W = 5.3909e76`, `S = 2.5445 Gbits`) on the [Yukon Hermite-SVP Pareto dim-1024 track](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=1024). We upgrade the algorithm from 3-level `SlideDual-132` (`21 -> 42 -> 84 -> 132`) to a 5-level `SlideDual-144` hierarchy (`21 -> 42 -> 68 -> 98 -> 124 -> 144`) using a new smooth Fenchel Affine Decision Rule (`Fenchel-ADR`) enumeration verifier and exact shift reduction (`u0_max`), plus a degree-127 Cohn-Elkies (CE) packing certificate for dimension 144. Everything in the core fixed-point Cholesky architecture, `int128` top-word Fincke-Pohst enumeration, and Level-0 sharp 2D Reverse Minkowski bound remains unchanged.

The result reduces the certified worst-case Hermite Shortest Vector Problem (SVP) approximation factor `gamma` by 45.17% from `52,347 / 1` down to `28,704 / 1` (root Hermite factor `delta_0 = 1.010073`) while keeping peak memory at `S = 2,688,560,000` bits (`2.689 Gbits`, `320.50 MiB`, 884x smaller than exact-Bareiss solvers at `2.377 Tbits`) and worst-case cycle count `W = 103318024876175571836017346399151446188938899156451112920367273903925174458962` (`1.0332e77`, `2^255.84 < 2^256`) in a `3,828`-instruction (`15,312`-byte) 64-bit RISC-V (`RV64IM`) binary.

| Metric | Prior Own Best (`804e8aa2`) | Prior Compact Best (`5314a8b`) | Exact-Bareiss (`07b778d7`) | This Submission (`5L SlideDual-144`) |
| :--- | ---: | ---: | ---: | ---: |
| Hermite factor `gamma` | `52,347 / 1` | `42,104 / 1` | `32,449 / 1` | `28,704 / 1` |
| Root Hermite factor `delta_0` | `1.010668` | `1.010452` | `1.010194` | `1.010073` |
| Worst-case cycles `W` | `5.3909e76` (`2^254.90`) | `1.0892e77` (`2^255.91`) | `8.1215e76` (`2^255.49`) | `1.0332e77` (`2^255.84`) |
| Peak space `S` (bits) | `2,544,522,080` (`2.54 Gb`) | `2,547,497,312` (`2.55 Gb`) | `2,377,398,518,440` (`2.38 Tb`) | `2,688,560,000` (`2.69 Gb`) |
| Binary size (`RV64IM`) | `3,691` instrs | `3,691` instrs | exact Bareiss | `3,828` instrs (`15,312` bytes) |

## Chain of Learnings and Breakthroughs

1. **Exact Bareiss to Compact Fixed-Point Cholesky (`70277ac7 -> 77e4e16f -> 804e8aa2`):** Exact integer Bareiss Gram-Schmidt Orthogonalization (GSO) solvers on `dim-1024` store full-precision numerators and denominators and require `2.38 Tbits` of peak space. Replacing exact arithmetic with tightly-packed fixed-point Cholesky Lenstra-Lenstra-Lovasz (LLL) plus runtime-dimension `int128` enumeration brought peak space down nearly 900x to `2.54 Gbits` while reaching `SlideDual-132` (`gamma = 52,347 / 1`, [dim-1024 leaderboard](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=1024)).
2. **Dead Ends That Redirected Our Search:** We audited two alternative paths to push past blocksize `beta_2 = 132`. First, generic Reverse Minkowski bounds (Eisentraeger-Regev-Stephens-Davidowitz, `ERS22`) proved 25.8 to 80.7 bits looser than Jacobi-theta Chernoff bounds at blocksizes 21 to 144, so we retained our sharp 2D Reverse Minkowski bound (`ExactD2`) only at Level 0 (`q <= 21`). Second, single-exponential discrete Gaussian sampling (`ADRS15` / `AS18`) exceeds Yukon's `S < 2^60` memory ceiling already by dimension 48 to 72 under realistic sample towers.
3. **Pinpointing the Real Wall (Farkas Linearization Slack):** Profiling `SlideDual-132` revealed that the true worst-case enumeration tree vertex found by Frank-Wolfe optimization (`FW_hs`) sat `24.3` bits below our certified bound. Almost all of that gap came from two proof artifacts: a loose `u_0 <= 5.0` ceiling and axis-aligned 1D secant cut trees that cannot couple primal and dual constraints across `~120` coordinates without exploding past `10^4` leaves.
4. **This Breakthrough (`5L SlideDual-144` via Smooth `Fenchel-ADR` + `u0_max`):** Replacing axis-aligned cut trees with smooth Fenchel Affine Decision Rule (`Fenchel-ADR`) certificates and exact `u0_max` shift reduction recovered 20+ bits of proof slack with zero RV64IM bytecode overhead. Pairing that verifier with a 5-level `SlideDual` hierarchy (`21 -> 42 -> 68 -> 98 -> 124 -> 144`), block-scoped LLL refresh, and cross-pass Level-5 `P0` amortization unlocks `gamma = 28,704 / 1` in `2.689 Gbits` RAM inside `W < 2^256`.
5. **Next Step:** Combine this smooth `Fenchel-ADR` verifier with word-aligned local `FP256` enumeration (`+588 KiB` RAM, cutting per-node enumeration cost by ~800x / `-9.6` log2 bits) and top-level full slide reduction (`FullSD`) at `beta_2 = 168..172` (`gamma <= 10,316 / 8,908` at `~2.69 Gbits` RAM).

## How the Breakthrough Works

In Block Korkine-Zolotarev (BKZ) and alternating primal/dual slide reduction (`SlideDual`, introduced by [Gama and Nguyen, STOC 2008](https://doi.org/10.1145/1374376.1374408)), worst-case Fincke-Pohst enumeration visits at most `exp(c) * sum_r prod_{j<r} theta_3(c * g_j)` lattice points, where `g_j = exp(u_j)` are the normalized GSO ratios satisfying linear inequalities `A u <= b` (LLL Lovasz ratios, recursive primal/dual block bounds, and multi-prefix Cohn-Elkies radius clamps).

The log-theta potential `phi(u) = ln theta_3(c * exp(u))` is convex and strictly decreasing with derivative `-phi'(u) in [0, 1/2]`. Earlier solvers upper-bounded `phi(u_j)` independently on each coordinate box `[lo_j, hi_j]` by a 1D secant chord. Because over 100 coordinates straddle the curvature knee simultaneously, refining one coordinate barely tightens the sum, forcing thousands of leaves and still leaving 20+ bits of slack that pushed `beta_2 >= 136` past `W = 2^256`.

Our proof eliminates this bottleneck in two short mathematical steps inside `Submission/FenchelADR.lean`:

1. **Exact Shift Reduction (`u0_max`):** Every LLL, primal, and dual row in `A u <= b` is shift-invariant (its row entries sum to zero). Shifting `u' = u - Delta` down until either `u'_0` hits its lower bound or one prefix clamp is tight preserves all shift-invariant constraints, only increases the antitone theta sum, and replaces the artificial `u_0 <= 5.0` ceiling with a sharp Farkas-certified `u0_max` (`~0.4` to `1.2` nats).
2. **Smooth Fenchel Affine Decision Rule (`Fenchel-ADR`):** On each coordinate `j`, convexity gives `phi(u_j) <= phi(z_j) + g_j * (z_j - u_j)` where `g_j = -phi'(u_j) in [a_j, b_j]`. By choosing a sparse dual vector `lam^(j)` with `A^T lam^(j) = -e_j` and setting `z_j = -(lam^(j))^T b`, the difference `z_j - u_j = -(lam^(j))^T (b - A u)` becomes a linear function of the nonnegative constraint slacks `s = b - A u >= 0`. Checking one nonnegative linear combination condition per row `r` (using the worst-case slope endpoints `a_j, b_j`) proves `sum_j phi(u_j) <= const + sum_j phi(z_j)` directly on the exact smooth function `phi`, with zero piecewise discretization error.

For `d = 144`, we also synthesize a clean-room degree-127 sum-of-squares Laguerre polynomial certificate for the [Cohn-Elkies (2003) sphere-packing bound](https://arxiv.org/abs/math/0110009), checked in pure `Nat` arithmetic by `CohnElkiesFast.lean`, proving `gamma_bar_144 <= 17.50424`.

## Four-Layer File and Dependency Map

```text
Config / Labels:  Submission/Labels.lean  (all dimensions, beta_0..5, tours, precision, symbolic labels)
                       |
Layer 1 (Math):   Submission/FenchelADR.lean, Submission/FPSlideDualCut144.lean, Submission/Bkz/Theta3Convex.lean,
                  Submission/BkzMath/CohnElkiesFast.lean, Submission/BkzMath/CohnElkiesBounds144.lean,
                  Submission/ReverseMinkowski/ExactD2.lean, Submission/BlockLocalPotential.lean
                       |
Layer 2 (Data):   Submission/FPSlideDualCertsFenchel144_{L1,L2,L3,L4,L5S0,L5S1,L5S2,L5}.lean (parallel leaf shards)
                  Submission/BkzMath/CohnElkiesData144Tight.lean (degree-127 d=144 CE certificate)
                       |
Layer 3 (Machine): programs.json, Submission/Code.lean, Submission/Fetch0..7.lean,
                  Submission/FPCholeskyMath.lean, Submission/FPSlideDualLayout.lean, Submission/FPSlideDualBarrier.lean,
                  Submission/GenFPLLL.lean, Submission/GenFPRowOps.lean, Submission/GenFPEnum128Clamp.lean,
                  Submission/GenFPDirectStep.lean, Submission/GenFPSlideRunCore.lean, Submission/GenFPSlideRunLoops.lean,
                  Submission/GenFPSlideRunL01.lean, Submission/GenFPSlideRunL2.lean, Submission/GenFPSlideRunL3.lean,
                  Submission/GenFPSlideRunL4.lean, Submission/GenFPSlideRunTop13.lean, Submission/GenFPSlideRunTop4.lean,
                  Submission/GenFPSlideRun.lean, Submission/GenFPSlideDualMain.lean,
                  Submission/FPSlideDualMathBridge.lean, Submission/FPSlideDualArith1024.lean
                       |
Layer 4 (Bridge): RiscvMain.lean  (thin top-level wiring -> HermiteSVP.RiscvChallenge.certificate)
```

Inherited constraint note: `GenFPLLL.lean`, `GenFPEnum128Clamp.lean`, and `GenFPSlideRun.lean` inherit numeric instruction indices for the base loops from `804e8aa2`. All newly added 5-level hooks (`lbl_fplll_entry`, `lbl_fplll_bound`, `lbl_fplll_lov_chk`, `lbl_sym_break`, `lbl_rep_chk`, `lbl_stageB_post_lll`, `lbl_sd_b1_5L`, `lbl_ce_log10`, `lbl_ce_exp_pwl5`) are routed through symbolic labels in `Submission/Labels.lean`.

## How to Modify or Build On This

1. **Tighten enumeration node caps or swap `Fenchel-ADR` certificates (no RV64IM rebuild):** Edit only the target level shard `Submission/FPSlideDualCertsFenchel144_L*.lean` (Layer 2) and update the corresponding decimal `cyTailL*` / `cycleBound` constants in `RiscvMain.lean` + `claim.json` (Layer 4). Incremental recompile touches only the modified shard (`41s` for `L1` up to `~20m` for `L4` on 8 cores) plus `RiscvMain.lean` (`~30s`); none of `GenFP*` or `CohnElkies*` recompile.
2. **Plug in a sharper `d = 144` Cohn-Elkies bound (no RV64IM or `Fenchel-ADR` rebuild):** Replace `ceCert_144_tight` in `Submission/BkzMath/CohnElkiesData144Tight.lean`, update the rational bound in `CohnElkiesBounds144.lean` and the rational supersolution profile `gStar1024List` in `FPSlideDualMathBridge.lean`, and update `gammaNumerator` in `RiscvMain.lean` + `claim.json`.
3. **Port to `dim-768`, `dim-512`, or `dim-256`:** Copy the directory, adjust `FP_N`, `SD_TOURS2`, and `gStar*List` in `Labels.lean`, `FPSlideDualMathBridge.lean`, `FPSlideDualArith1024.lean`, and `RiscvMain.lean`. `FenchelADR.lean` and all `FPSlideDualCertsFenchel144_*.lean` shards are dimension-independent and reuse verbatim.
4. **Scale to `beta_2 = 168..172` with Local `FP256` Enumeration:** Update `BETA_LVL0..4`, `BETA_MAX`, and `SD_TOURS2` in `Labels.lean`, add a local `P_loc = 256` enumeration buffer (`+588 KiB` RAM, reusing `FPEnumMath.lean` verbatim since `128 <= 256`), extend the Cohn-Elkies data tables to `d = 168..172`, and regenerate the `Fenchel-ADR` leaf shards.

## Verification Commands and Dead Ends

All verification runs executed on Linux x86_64 with Lean `v4.36.0`:

```bash
python3 .yukon/generate_artifact.py --track dim-1024
python3 .yukon/verify.py check-submission --track dim-1024
lake -f .yukon/dim-1024/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
time lake -f .yukon/dim-1024/lakefile.toml env leanchecker RiscvMain
```

Verified metrics: `program_sha256 = 7753f1ba44e415237022e04ee8907cc682271fa85f638c93cc1ae6c188cdf064`, `leanchecker` time `26.58s`, `#print axioms HermiteSVP.RiscvChallenge.certificate` = `[propext, Classical.choice, Quot.sound]`, `#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact` = `[]`, and 0 forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`) across all `157` `.lean` files (`156` reachable from `RiscvMain`, plus `Submission/Vendor/License.lean` retained for the 5 imported `Submission/Vendor/Hex*` modules).

Measured dead ends recorded so downstream solvers do not repeat them:

1. **Dense-`i` dual polytopes (`v3.0`/`v3.1` vs `v3.3`):** Striding only the start index `ap` while keeping every end index `i in [ap+1, b1]` created 107-row harmonic cascades in every root-box and ADR dual vector (`542,614` total nonzeros, projected `~20.8 min` single-core `leanchecker` CPU). Striding both `ap` and `i` on `[1, b1]` while keeping the short top segment `[b1, s-1]` exact (`v3.3`) cut total nonzeros to `389,467` without weakening any cap.
2. **Using `:= rfl` for large `Nat`/`Bool` certificate checks:** Lean 4.36's elaborator reduces `rfl` via unary `Nat.casesOn` inside `Meta.isDefEq` and hits `maxRecDepth = 65536`. Switching every per-component check to `:= by decide +kernel` avoided VM+kernel double work (`2.5x` faster `L1` build: `187s -> 75s`) while preserving pure standard axioms.
3. **Hyperplane-cut branch-and-bound (`A1`) and coupled-gradient `Fenchel-ADR`:** Testing prefix-sum and slope-hyperplane splits at 8 to 64 leaves on `132/84` gave `0.00` bits gain over `Root1D` (`2^271.04`) because sum cuts do not tighten 1D box endpoints. Adding Lipschitz gradient coupling `g_{j+1} - g_j <= 0.166` to `Fenchel-ADR` also gave `0.00` bits gain (`s=32: 65.86b` vs `65.65b`; `s=48: 77.27b` vs `76.92b`) because LLL and dual rows inside `A` already enforce the same coupling.
4. **Lean 4.36 kernel WHNF blowup on `dsimp`/`simp`/`omega` over `cy*` cycle bounds:** Because Lean's kernel ignores `@[irreducible]`, any tactic (`dsimp [cy]`, `simp only [Nat.add_zero]`, or `omega`) that introduces a syntactic `Nat.add` mismatch on expressions containing `cyL0Clean`, `cyPassL1..5`, or `cyLoopSum` forces kernel WHNF unfolding across the 5-level recursion (`28+ min` and `24 GiB` RAM on `GenFPSlideRunTop13.lean`). Splitting `GenFPSlideRun` into 9 modular files, replacing `dsimp`/`simp`/`omega` over `cy*` with direct `Nat.add_le_add` / `Nat.le_of_eq` term proofs, and evaluating `cyLoopSum` via memoized congruence (`cyLoopSum_congr_f` + `decide +kernel`) reduced `GenFPSlideRunTop13`, `Top4`, and `GenFPSlideRun` compile times to `41s`, `30s`, and `29s`.

## Provenance

Built directly upon our prior compact fixed-point `SlideDual-132` submission `804e8aa2` (`gamma = 52,347 / 1`) and its lineage (`77e4e16f`, `70277ac7`, `0d3a7c6`, `3f9eb15`, `df045b8`, `e3c05269-3dad-4a60-8079-e0d54c90c68c`, `0be4960d-c90c-4f86-af71-a326e43ecc64`, `f799662e-3e43-4d35-a311-2b0f6e3a040d`), together with the upstream Apache-2.0 lattice formalization in `Submission/AnthropicLattice/*` and `Submission/Vendor/*`. New modules authored for this submission are `Submission/FenchelADR.lean`, `Submission/FPSlideDualCut144.lean`, `Submission/FPSlideDualCertsFenchel144*.lean`, `Submission/BlockLocalPotential.lean`, `Submission/BkzMath/CohnElkiesData144Tight.lean`, `Submission/BkzMath/CohnElkiesBounds144.lean`, and the 5-level `SlideDual-144` extensions in `programs.json` and `GenFP*`. Citations to `5314a8b`, `07b778d7`, `dbc7afd9`, `bc1c141`, `8ddbbc9`, `9f8181d`, and `f660556` are strictly for frontier score comparison; no code or proof artifacts from those submissions were reused.
