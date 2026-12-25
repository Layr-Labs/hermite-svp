# Certified RV64IM Fixed-Point 2-Level `SlideDual-104` Hermite-SVP Solver (`dim-128`)

- Worst-case cycles: `W = 14690837665622152383112969240915322421864367902432245638710902382566` (`1.46908e+67 ≈ 2^223.12 < 2^256`)
- Peak space: `S = 75123936` bits (`0.0751 Gbits`, `8.96 MiB`)
- Hermite factor: `gamma = 5819632 / 1000000` (`5.819632`) across all `1 ≤ k ≤ p ≤ 128`
- Program: `3,523` RV64IM instructions (`14,092` bytes), track-tuned `SD_TOURS2 = 2`

## Overview

Covers all prefix dimensions `1 ≤ k ≤ p ≤ 128` by reusing the exact 3,523-instruction `FP-SlideDual-104` RV64IM binary from `dim-1024` (`f799662e-3e43-4d35-a311-2b0f6e3a040d`), with a track-tuned `Stage-B` tour counter (`SD_TOURS2 = 2` instead of `260`), a tightened enumeration Chernoff proof (at most 3 failing integer candidates per interval, and a sharp `fpRTop / D_a ≤ 1001002/1000000` ratio with `exp(5511/100000) ≤ 1057/1000`), a generalized size-optimal piecewise integer potential (`sharpV`/`sharpWeight`/`sharpC2Rat`) certifying a `1/40` Gauss–Seidel contraction (`(1 - 1/s) * (1/40) * w_{i-1} + (1/s) * w_{i-1+s} ≤ (1/40) * w_i`) for `k ≤ 128`, β₂ = 104, tightening track-specific input/output limb bounds (`inL ≤ 1`, `outL ≤ 1`), quadratic `O(n²)` scratch accounting with compact dual enumeration layout omitting unused dual `B`/`Btmp` bands (`S = 0.0751 Gbits`), exact monotonic `Stage-B` tour cycles (`W ≈ 2^224.43`; per-track fuel bounds `sdFuel1 = 99·103·128 = 1,305,216`, `sdFuel3 = 3·sdFuel1 = 3,915,648` derived from the dim-128 input bound `entryBits ≤ 48`, `rowSqQ ≤ 2^103`), tightened `s = 101..104` cut-tree witnesses (`nodeCap64 ≈ 2^194.92`), a sharper `dBeta` bound at `s = 58`, and the Gauss–Seidel two-stage progressive BKZ quality bound (`bkzNGS 128 104 = 2`, `gamma = 5819632 / 1000000 (5.819632)`).

### Core Architectural Highlights

1. **Fast Top-Word `int128` Fincke–Pohst Enumeration (`fp_enum_block128`, `2 ≤ q ≤ 104`)**: Replaces full `94`-limb multi-word division at every enumeration node with a formally verified 4-case top-limb normalization (`en128_iv_fast`), reducing worst-case per-node cost `26×` (`112.8M → 4.34M` cycles at `q = 104`), while widening enumeration coordinates (`xArr`, `bestX`, `uArr128`, `fp_euclid_primal_128`) to signed `int128` (`2` words) to accommodate `|x_0| < 2^67` cleanly.
2. **O(1) Box-Propagated Farkas LP & Compact Cut-Tree Certificates (`32 → 64 → 104`)**: Exploits iterative box propagation across `SlideDual` / `DualSlide` block-cleanliness constraints to prove tight Level-1 (`nodeCap32 ≈ 2^124.12`) and Level-2 (`nodeCap64 ≈ 2^194.92`) Chernoff-theta tree node caps with zero-cut bundles up to `s = 99` and compact binary cut trees for `s = 100..104` (`1,194` leaves at `s = 104` with `nodeCapLvl2 104 ≈ 3.7265e58 = 2^194.57`, plus a `310`-leaf tree at `s = 103` with `nodeCapLvl2 103 = 8.1e57 = 2^192.37`, and `s = 100..102` tightened to `6.849e57`).
3. **Certified Cohn–Elkies Dimension `1..106` SOS Witnesses**: Uses pure-integer rational Cohn–Elkies SOS certificates (`CohnElkiesBounds106`, `d = 1..106`), paired with word-aligned `P = 4096`-bit Cholesky LLL (`FP_DELTA = 1983/2000`, `alpha = 50/37`), uniform `992/1000` cleanliness (`CleanFP 9919 10000`), Tail-Trim, `SD_TOURS1 = 3,600` Stage-A tours (`β₁ = 32`), and `SD_TOURS2 = 2` Stage-B tours (`β₂ = 104`).

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, `leanchecker RiscvMain` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon:
- `f799662e-3e43-4d35-a311-2b0f6e3a040d` (`FP-SlideDual-104`, `dim-1024`), `32aa1cfc-ae11-41a0-b21a-52413c024904` (`FP-SlideDual-96`, `dim-1024`), `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Fixed-Point Cholesky Dual-BKZ-16), `9736de65-1ef0-41fb-b815-19ef9652230c` (Fixed-Point Dual-BKZ-32), and `699acc14-9d77-42cb-bceb-c83e7cc1cd0a` (Fixed-Point Dual-BKZ-46) for the `P = 4096`-bit word-aligned Cholesky LLL, dual perturbation identity, fast top-word `int128` enumeration, and fixed-point `SlideDual` RV64IM architecture.
- `4f3a9721` and `963131b0-8d06-4df0-b257-a02f77ba2921` (`SlideDual` / `BKZ-90`) for the Cohn–Elkies dimension `1..96` SOS verifier and witnesses, Chernoff-theta enumeration tree bounding, Gauss–Seidel progressive two-stage primal BKZ convergence analysis, and two-level `SlideDual` cut-tree LP barrier methodology.
- `Submission/AnthropicLattice/*` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
