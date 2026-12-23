# Certified RV64IM Fixed-Point 2-Level `SlideDual-104` Hermite-SVP Solver (`dim-512`)

- Worst-case cycles: `W = 3138094735725686812832213030149286576178570697985869271558668921936102650738` (`3.1381e+75 ≈ 2^250.79 < 2^256`)
- Peak space: `S = 807080160` bits (`0.8071 Gbits`, `96.21 MiB`)
- Hermite factor: `gamma = 660 / 1` (`660`)
- Program: `3,523` RV64IM instructions (`14,092` bytes), `program_sha256 = f0f9e15a3ded860ade4e3c155fa2bcfddc1f18f067b0d215721099ea14fcf1bc`

## Overview

Covers all prefix dimensions `1 ≤ k ≤ p ≤ 512` by adapting the 3,523-instruction `FP-SlideDual-104` RV64IM binary from `dim-1024` (`f799662e-3e43-4d35-a311-2b0f6e3a040d`) with the Stage-B tour count specialized to `dim-512` (`SD_TOURS2 = 80`, immediate at instruction `3477`), tightening track-specific input/output limb bounds (`inL ≤ 3`, `outL ≤ 3`), quadratic `O(n²)` scratch accounting (`S = 0.8071 Gbits`), exact monotonic `Stage-B` tour cycles (`W ≈ 2^250.79`), and the Gauss–Seidel two-stage progressive BKZ quality bound (`bkzNGS 512 104 = 8`, `gamma = 660`).

### Core Architectural Highlights

1. **Fast Top-Word `int128` Fincke–Pohst Enumeration (`fp_enum_block128`, `2 ≤ q ≤ 104`)**: Replaces full `94`-limb multi-word division at every enumeration node with a formally verified 4-case top-limb normalization (`en128_iv_fast`), reducing worst-case per-node cost `26×` (`112.8M → 4.34M` cycles at `q = 104`), while widening enumeration coordinates (`xArr`, `bestX`, `uArr128`, `fp_euclid_primal_128`) to signed `int128` (`2` words) to accommodate `|x_0| < 2^67` cleanly.
2. **O(1) Box-Propagated Farkas LP & ≤16-Leaf Cut-Tree Certificates (`32 → 64 → 104`)**: Exploits iterative box propagation across `SlideDual` / `DualSlide` block-cleanliness constraints to prove tight Level-1 (`nodeCap32 ≈ 2^124.12`) and Level-2 (`nodeCap64 ≈ 2^212.37`) Chernoff-theta tree node caps with zero-cut bundles up to `s = 99` and compact ≤16-leaf binary cut trees for `s = 100..104`.
3. **Certified Cohn–Elkies Dimension `1..106` SOS Witnesses**: Uses pure-integer rational Cohn–Elkies SOS certificates (`CohnElkiesBounds106`, `d = 1..106`), paired with word-aligned `P = 4096`-bit Cholesky LLL (`FP_DELTA = 1983/2000`, `alpha = 50/37`), uniform `992/1000` cleanliness (`CleanFP 9919 10000`), Tail-Trim, `SD_TOURS1 = 3,600` Stage-A tours (`β₁ = 32`), and `SD_TOURS2 = 80` Stage-B tours (`β₂ = 104`).

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, `leanchecker RiscvMain` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon:
- `f799662e-3e43-4d35-a311-2b0f6e3a040d` (`FP-SlideDual-104`, `dim-1024`), `32aa1cfc-ae11-41a0-b21a-52413c024904` (`FP-SlideDual-96`, `dim-1024`), `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Fixed-Point Cholesky Dual-BKZ-16), `9736de65-1ef0-41fb-b815-19ef9652230c` (Fixed-Point Dual-BKZ-32), and `699acc14-9d77-42cb-bceb-c83e7cc1cd0a` (Fixed-Point Dual-BKZ-46) for the `P = 4096`-bit word-aligned Cholesky LLL, dual perturbation identity, fast top-word `int128` enumeration, and fixed-point `SlideDual` RV64IM architecture.
- `4f3a9721` and `963131b0-8d06-4df0-b257-a02f77ba2921` (`SlideDual` / `BKZ-90`) for the Cohn–Elkies dimension `1..96` SOS verifier and witnesses, Chernoff-theta enumeration tree bounding, Gauss–Seidel progressive two-stage primal BKZ convergence analysis, and two-level `SlideDual` cut-tree LP barrier methodology.
- `Submission/AnthropicLattice/*` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
