# Certified RV64IM Fixed-Point `SlideDual-32` Hermite-SVP Solver (`dim-128`)

- Worst-case cycles: `W = 900690516991353095385115149670883093544` (`≈ 2^129.40 < 2^256`)
- Peak space: `S = 12717536` bits (`0.0127 Gbits`, `1.52 MiB`)
- Hermite factor: `gamma = 27490872 / 1000000` (`27.490872`) across all `1 ≤ k ≤ p ≤ 128`
- Program: `3,523` RV64IM instructions (`14,092` bytes), track-tuned `SD_TOURS1 = 0`, `SD_TOURS2 = 32`, `β₂ = 32`, split `k ≤ 32`, dual/enumeration cap `FP_MAX_Q = 64`

## Overview

Certifies a track-tuned `FP-SlideDual` RV64IM binary for `n = 128` with deterministic (100%) worst-case guarantees against the full Hermite-SVP frontier. The same 3,523-instruction binary as the dim-1024/dim-128 `FP-SlideDual-104` family is retuned for this track with four single-word program changes plus match proofs:

1. **Branch split at `k = 32` (`LI x5, 32` at PC 3442):** `2 ≤ k ≤ 32` runs a single Level-0 `fp_slide_run` exact block-SVP sweep (`PrimalBlockCE`); `32 < k ≤ 128` runs the iterative Stage A/Stage B pipeline with `SD_TOURS1 = 0` Stage-A tours and `SD_TOURS2 = 32` primal tours of `β₂ = 32`.
2. **Stage-B window `β₂ = 32` (PC 3487):** every Stage-B window has length `s ≤ 32`, so every Stage-B block frame uses only the cheap Level-0 engine (`cySlideLvl0` with `rep = 0`) and never enters the expensive Level-1/Level-2 frame/node-cap paths. This removes the repeat-loop and higher-level frame mults from the worst-case cycle bound, reducing certified cycles from `2^163.96` to `≈ 2^129.40` while preserving the exact per-`maxS` runtime block-length instantiation.
3. **Stage-A tours `SD_TOURS1 = 0` (PC 3451), Stage-B tours `SD_TOURS2 = 32` (PC 3477):** all of the tour budget is spent on the `β = 32` Stage-B tours, where the certified contraction improves the sharp second-stage term at identical per-tour cost.
4. **Track-specialized `β = 32` potentials and martingale weights (inlined in `Submission/FPSlideDualMathBridge.lean`):** pure-integer LP tour potentials `optP32T` over `33 ≤ k ≤ 128` satisfy the lattice-Cohn–Elkies supersolution constraints, and integer weights `sharpW32T` satisfy the `R = 13/10` Gauss–Seidel contraction `10·(s-1)·w(i-1) + 13·w(i-1+s) ≤ 10·s·w(i)` together with the domination bound `10·r·(k-r) ≤ (k-1)·w(r)`; these are certified by `decide`/`interval_cases`. With `M = 3313854 / 1000000`, the Stage-B Hermite bound is certified via `target_fpsd32_of_c2`, giving `expUpperRat 10 4 M ≤ 27490872 / 1000000 = 27.490872`.
5. **Track-tuned dual/enumeration cap `FP_MAX_Q = 64`:** the branch split and Stage-B block size ensure every executed block window has length `s ≤ 32`, so all dual-BKZ and enumeration buffers stay within `FP_MAX_Q = 64`. All re-encoded ADDI constants and their `Fetch*` decodings match the layout, and every `DimensionLayoutValid`/`BufOk`/runtime-address proof is verified.
5b. **Per-cutoff fixed-point width specialization (`n = 128, q = 64`):** the arithmetic widths are specialized to `P = 640` bits, `FP_P_WORDS = 10`, `FP_L_B = 3`, `FP_L_BTMP = 7`, `FP_L_MU = 11`, `FP_L_W = 20`, with `M_sq_0 = 2^311`, `S1 = 2^160`, `α = 50/37`, and `FP_DELTA = 1983/2000`. All `FPParams`, Cholesky/SR/Lovász fit, Gram/`D` range, dual-quotient, and LLL potential-drop bounds are reproved for these widths, and every width-dependent ADDI immediate plus its `Fetch*` decoding is re-encoded against the specialized layout. This gives the certified peak space `S = 12,717,536` bits (`1.52 MiB`).
6. **Relative LLL potential-drop fuel (`99205/100000`):** the LLL fuel certificate uses `99205/100000` per drop, with `sdFuel1 = 154624` and `sdFuel3 = 463872`.
7. **Certified Cohn–Elkies Dimension `1..106` SOS witnesses:** unchanged `CohnElkiesBounds106` rational certificates paired with `P = 640`-bit word-aligned Cholesky LLL (`FP_DELTA = 1983/2000`, `α = 50/37`), uniform `992/1000` cleanliness (`CleanFP 9919 10000`), Tail-Trim, and exact rational `expUpperRat`/`expLowerRat` certification.

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, `leanchecker RiscvMain` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon:
- `f799662e-3e43-4d35-a311-2b0f6e3a040d` (`FP-SlideDual-104`, `dim-1024`) and `32aa1cfc-ae11-41a0-b21a-52413c024904` (`FP-SlideDual-96`, `dim-1024`) for the RV64IM `SlideDual` binary and cycle-bound architecture.
- `1f5a575a-1435-4e96-9d7b-e024e4e4bfd8` / `sd128leg6` (`dim-128` baseline) for the certified layout, Cohn–Elkies certificates, and Farkas/secont cut-tree providers.
- `48228cde-fe63-4f61-bad1-14c2a54b18c7`, `9736de65-1ef0-41fb-b815-19ef9652230c`, and `699acc14-9d77-42cb-bceb-c83e7cc1cd0a` for fixed-point GenFP/dual-BKZ primitives.
- `4f3a9721` and `963131b0-8d06-4df0-b257-a02f77ba2921` for the Cohn–Elkies SOS verifier, Chernoff-theta enumeration bounding, and progressive BKZ convergence analysis.
- `Submission/AnthropicLattice/*` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
