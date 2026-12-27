# Certified RV64IM Fixed-Point 2-Level `SlideDual-97` Hermite-SVP Solver (`dim-128`)

- Worst-case cycles: `W = 34235400000000000000000000000000000000000000000000000000000000` (`≈ 2^204.78 < 2^256`)
- Peak space: `S = 15468256` bits (`0.0155 Gbits`, `1.84 MiB`) with per-cutoff widths `P = 640`,
  `FP_L_B = 3`, `FP_L_BTMP = 7`, `FP_L_MU = 11`, `FP_L_W = 20`
- Hermite factor: `gamma = 5952373 / 1000000` (`5.952373`) across all `1 ≤ k ≤ p ≤ 128`
- Program: `3,523` RV64IM instructions (`14,092` bytes), track-tuned `SD_TOURS2 = 3`, `β₂ = 97`, `FP_MAX_Q = 104`

## Overview

Covers all prefix dimensions `1 ≤ k ≤ p ≤ 128` by reusing the 3,523-instruction `FP-SlideDual` RV64IM binary from `dim-1024` (`f799662e-3e43-4d35-a311-2b0f6e3a040d`), retuned for `n = 128` with a track-specific `Stage-B` block length `β₂ = 97` (instructions `ADDI x12,x11,97` at PC `3487` and `ADDI x6,x0,3` at PC `3477`), a `Stage-B` tour counter `SD_TOURS2 = 3`, a tightened enumeration Chernoff proof, LP-optimal integer tour potentials (`optPot` for `β = 32` and `β = 97`, `optCTransNum`) for `104 ≤ k ≤ 128`, and a table-certified sharp integer potential (`sharpWeightTable` for the `R = 23` contraction, `sharpC2Rat`), minimizing the real-reduction `(W, S, γ)` frontier tradeoff while keeping `S` unchanged.

### Core Architectural Highlights

1. **Fast Top-Word `int128` Fincke–Pohst Enumeration (`fp_enum_block128`, `2 ≤ q ≤ 104`)**: Replaces full multi-word division at every enumeration node with a formally verified 4-case top-limb normalization (`en128_iv_fast`), while widening enumeration coordinates (`xArr`, `bestX`, `uArr128`, `fp_euclid_primal_128`) to signed `int128` (`2` words) to accommodate `|x_0| < 2^67` cleanly.
2. **O(1) Box-Propagated Farkas LP & Tightened Cut-Tree Certificates (`32 → 64 → 104`)**: Exploits iterative box propagation across `SlideDual` / `DualSlide` block-cleanliness constraints to prove tight Level-1 (`nodeCap32 ≈ 2^124.12`) and Level-2 (`nodeCap64`) Chernoff-theta tree node caps, with compact cut-tree bundles tightening `nodeCapLvl2` at wide Stage-B windows.
3. **Per-cutoff fixed-point width specialization (`n = 128, q = 104`):** arithmetic widths are specialized to `P = 640` bits, `FP_P_WORDS = 10`, `FP_L_B = 3`, `FP_L_BTMP = 7`, `FP_L_MU = 11`, `FP_L_W = 20`, with `M_sq_0 = 2^311`, `S1 = 2^160`, `α = 50/37`, and `FP_DELTA = 1983/2000`. All `FPParams`, Cholesky/SR/Lovász fit, Gram/`D` range, dual-quotient, and LLL potential-drop bounds are reproved for these widths, and every width-dependent ADDI immediate plus its `Fetch*` decoding is re-encoded against the specialized layout. This cuts the certified peak space to `S = 15,468,256` bits (`1.84 MiB`) and the worst-case cycle bound to `W ≈ 2^204.78`.
4. **Relative LLL potential-drop fuel (`99205/100000`):** the LLL fuel certificate is strengthened to `99205/100000` per drop, cutting `sdFuel1` to `154624` and `sdFuel3` to `463872`.
5. **Certified Cohn–Elkies Dimension `1..106` SOS Witnesses**: Uses pure-integer rational Cohn–Elkies SOS certificates (`CohnElkiesBounds106`, `d = 1..106`), paired with word-aligned `P = 640`-bit Cholesky LLL (`FP_DELTA = 1983/2000`, `alpha = 50/37`), uniform `992/1000` cleanliness (`CleanFP 9919 10000`), Tail-Trim, `SD_TOURS1 = 3,600` Stage-A tours (`β₁ = 32`), and `SD_TOURS2 = 3` Stage-B tours (`β₂ = 97`).

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, `leanchecker RiscvMain` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon:
- `f799662e-3e43-4d35-a311-2b0f6e3a040d` (`FP-SlideDual-104`, `dim-1024`), `32aa1cfc-ae11-41a0-b21a-52413c024904` (`FP-SlideDual-96`, `dim-1024`), `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Fixed-Point Cholesky Dual-BKZ-16), `9736de65-1ef0-41fb-b815-19ef9652230c` (Fixed-Point Dual-BKZ-32), and `699acc14-9d77-42cb-bceb-c83e7cc1cd0a` (Fixed-Point Dual-BKZ-46) for the `P = 4096`-bit word-aligned Cholesky LLL, dual perturbation identity, fast top-word `int128` enumeration, and fixed-point `SlideDual` RV64IM architecture.
- `4f3a9721` and `963131b0-8d06-4df0-b257-a02f77ba2921` (`SlideDual` / `BKZ-90`) for the Cohn–Elkies dimension `1..96` SOS verifier and witnesses, Chernoff-theta enumeration tree bounding, Gauss–Seidel progressive two-stage primal BKZ convergence analysis, and two-level `SlideDual` cut-tree LP barrier methodology.
- `Submission/AnthropicLattice/*` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
