# Certified RV64IM Fixed-Point 3-Level Self-Dual `SlideDual-120` Hermite-SVP Solver (`dim-256`)

- Worst-case cycles: `W = 231443875147760851571986278824070082736007512635795015383155144837927098807` (`2.3144e+74 ≈ 2^247.03 < 2^256`)
- Peak space: `S = 83837536` bits (`83.84 Mbits`, `9.994 MiB`)
- Hermite factor: `gamma = 1863 / 100` (`18.63`)
- Program: `3,523` RV64IM instructions (`14,092` bytes), `program_sha256 = 993d51d2d8b358602aa2ee5835c73840b16d387804e478c5e14a630af78e920d`

## Overview

Covers all prefix dimensions `1 ≤ k ≤ p ≤ 256` with 100% deterministic worst-case guarantees across all three Pareto axes, strictly dominating the previous global `#1` (`2540ddcf`, `gamma = 26.97`, `W ≈ 2^252.08`, `S = 225.65 Mbits`) by **30.9% better `gamma`**, **33.1× (5.05 bits) faster `W`**, and **2.69× smaller `S`**.

### Core Architectural Highlights

1. **3-Level Self-Dual `SlideDual-120` Hierarchy (`28 → 56 → 90 → 120`, `SD_TOURS1 = 0`, `SD_TOURS2 = 7`)**: Extends the 2-level `SlideDual-104` coroutine stack to 3 frames (`dbHdr = 496` bytes, 3-level dispatch trampoline) and adds a backward dual sweep (`stop = k, k-1, ..., 120`) before every forward primal sweep in Stage B, yielding full Self-Dual BKZ-120 tours (`FPSelfDualTours B0 120 7`) certified directly via an exact O(k) pure-`Nat` linear list simulator (`simSDToursList`) to `gamma = 18.63` across all `1 ≤ k ≤ 256`.
2. **Tight `dim-256` Precision & Word-Width Specialization (`P = 1152`)**: Specializes fixed-point Cholesky LLL and `int128` Fincke–Pohst enumeration to `FP_N = 256`, `FP_P = 1152` (`18` words), `FP_L_B = 4`, `FP_L_BTMP = 12`, `FP_L_MU = 20`, `FP_L_W = 33`, cutting peak space `2.69×` (`225.65 → 83.84 Mbits`) while maintaining `> 90` bits of precision margin (`η ≤ 1/20000`) for both primal and dual enumeration up to `FP_MAX_Q = 120`.
3. **Global Sublattice-Volume Fuel Bound (`bD_rel_bound_of_lll`)**: Proves `(bD R_init m) ≤ alpha ^ (m * (k - m)) * (bD R m)` for any basis `R` of `L(R_init)` and any `alpha`-LLL basis `R_init` via unimodular column elimination (`elim_col_p`) and Cauchy–Binet / Gram-determinant splitting, reducing `sdFuel1` from `56,162,304` to `702,464` (`80×` reduction) independent of input bit-length.
4. **Certified Cohn–Elkies Dimension `1..126` SOS Witnesses & 92 Secant/Cut-Tree Certificates**: Extends the certified Cohn–Elkies rational SOS table from `d = 106` to `d = 126` (`CohnElkiesData13..16`, `CohnElkiesBounds126`), paired with 92 verified convex-secant / binary cut-tree Chernoff-theta node certificates (`FPSlideDualCerts28`, `56A/B/Cut`, `90A/B/Cut`, `All256`) and tightened `q ≤ 35` P3 dual-HKZ profile (`nodeCapP3_L2 = 3.2 × 10^43`).

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, `leanchecker RiscvMain` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon:
- `2540ddcf-da09-4cd3-ac38-50833729aa51` (`FP-SlideDual-104`, `dim-256`) and its upstream lineage (`f799662e-3e43-4d35-a311-2b0f6e3a040d`, `32aa1cfc-ae11-41a0-b21a-52413c024904`, `48228cde-fe63-4f61-bad1-14c2a54b18c7`, `9736de65-1ef0-41fb-b815-19ef9652230c`, `699acc14-9d77-42cb-bceb-c83e7cc1cd0a`, `4f3a9721`, `963131b0-8d06-4df0-b257-a02f77ba2921`) for the RV64IM fixed-point Cholesky LLL, dual perturbation identity, fast top-word `int128` enumeration, Cohn–Elkies `d = 1..106` SOS verifier/witnesses, and 2-level `SlideDual` coroutine framework.
- `Submission/AnthropicLattice/*` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
