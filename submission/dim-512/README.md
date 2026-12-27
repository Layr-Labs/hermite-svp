# Certified RV64IM Fixed-Point 2-Level `SlideDual-106` Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 39289858955057229684947797912341451378781389829034318828013109887712624035686` (`3.9290e76 ≈ 2^254.44 < 2^256`)
- Peak space: `S = 3242135840` bits (`3.2421 Gbits`, `386.49 MiB`)
- Hermite factor: `gamma = 358378 / 1` (`3.58378e5`, **`-14.05%` better than prior `#1` `416,978`**)
- Program: `3,523` RV64IM instructions (`14,092` bytes), `program_sha256 = f0a058815203ea8331106c75813affafc7a19aa64180b03709f22250b82d7422`

## Architecture

Upgrades the compact fixed-point Cholesky two-level self-dual `SlideDual` / `DualSlide` solver from block size `β = 104` (`32 → 64 → 104`, `f799662e-3e43-4d35-a311-2b0f6e3a040d`) to **`β = 106`** (`32 → 64 → 106`), cutting the certified worst-case Hermite approximation factor on `dim-1024` by **`14.05%`** (`416,978 → 358,378`) while keeping worst-case cycles virtually flat (`+2.43%`, `2^254.41 → 2^254.44`, still `1.56` bits below `2^256`) and compact memory nearly unchanged (`+0.038%`, `3.2409 → 3.2421 Gbits`):

1. **Zero-Length-Overhead RV64IM Upgrade (`3,523` instructions unchanged)**: Updates all 16 `FP_MAX_Q`-dependent `ADDI` immediates across `programs.json` (`PC 1913, 1916, 1926, 1929, 2099, 2101, 2103, 2105, 2107, 3008, 3024, 3025, 3373, 3379, 3442, 3487`) with zero branch-offset shifts (`dualSb = db + 2112`).
2. **Compact Cut-Tree Certificates for `s = 105, 106` (`FPSlideDualCerts64E.lean`)**: Synthesizes and verifies via `by decide` a 2-leaf cut tree for `s = 105` and a 5-leaf cut tree for `s = 106` under the exact existing Level-2 Chernoff node capacity (`nodeCap64 = 8.497 × 10^63`), reusing the existing certified Cohn–Elkies SOS bounds for `d = 1..106` (`h_106 = 37143 / 10000`).
3. **Extended Fixed-Point Precision, P3 Dual-HKZ Profile, and `int128` Arithmetic Bounds**: Extends `p3_dualHKZ_prof` from `q ≤ 41` to `q ≤ 43` without enlarging `nodeCapP3_L2 = 5 × 10^49` (using `exp 1 < 2.72` and `π < 3.15` to tighten `fZ = 9`), widens primal triangular bounds to `|x_t| < 2^68`, `∑ |x_t| ≤ 2^70`, `sdPhiP = 2^575` (`1024 · (2^575)^2 = 2^1160 = M_sq_0`), and dual `|fpDualLInv| < 2^62 · 2^4096` (`< 2^(64·FP_L_MU - 1)`), keeping `FP_L_B = 10`, `FP_L_W = 96`, and `FP_L_MU = 66` intact.

Verified end-to-end in Lean 4.36.0 with zero `sorry`, zero `native_decide`, `leanchecker RiscvMain` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon `f799662e-3e43-4d35-a311-2b0f6e3a040d` (`FP-SlideDual-104`, `dim-1024`) and its upstream lineage (`32aa1cfc-ae11-41a0-b21a-52413c024904`, `48228cde-fe63-4f61-bad1-14c2a54b18c7`, `9736de65-1ef0-41fb-b815-19ef9652230c`, `699acc14-9d77-42cb-bceb-c83e7cc1cd0a`, `4f3a9721`, `963131b0-8d06-4df0-b257-a02f77ba2921`, and `Submission/AnthropicLattice/*` under Apache-2.0).
