# Certified RV64IM Fixed-Point `SlideDual-64` Hermite-SVP Solver (`dim-128`)

- Worst-case cycles: `W = 22745000000000000000000000000000000000000000000000` (`≈ 2^163.96 < 2^256`)
- Peak space: `S = 12717536` bits (`0.0127 Gbits`, `1.52 MiB`)
- Hermite factor: `gamma = 9562000 / 1000000` (`9.562`) across all `1 ≤ k ≤ p ≤ 128`
- Program: `3,523` RV64IM instructions (`14,092` bytes), track-tuned `SD_TOURS2 = 4`, `β₂ = 64`, split `k ≤ 64`, dual/enumeration cap `FP_MAX_Q = 64`

## Overview

Certifies a track-tuned `FP-SlideDual` RV64IM binary for `n = 128` with deterministic (100%) worst-case guarantees against the full Hermite-SVP frontier. The same 3,523-instruction binary as the dim-1024/dim-128 `FP-SlideDual-104` family is retuned for this track with three single-word program changes plus match proofs:

1. **Branch split at `k = 64` (`LI x5, 64` at PC 3442):** `2 ≤ k ≤ 64` runs a single Level-0/Level-1 `fp_slide_run` exact block-SVP sweep (`PrimalBlockCE`); `64 < k ≤ 128` runs Stage A (`3600` primal tours of `β₁ = 32`) followed by Stage B (`4` primal tours of `β₂ = 64`).
2. **`β₂ = 64` (PC 3487):** every Stage-B window has length `s ≤ 64`, so Stage-B block frames stay entirely within the Level-1 engine (`cySlideLvl1`) and never enter the expensive Level-2 frame/node-cap path (`nodeCapLvl2`/`nodeCap64`). This removes the Level-2 bottleneck from the worst-case cycle bound and reduces `W` by `≈ 2^29.35` (`2^224.01 → 2^194.66`). A further certificate-only refinement uses the exact `rep = 0` level-1 frame bound for the top-level `fp_slide_run` calls in both branches, cutting the repeat-loop factor, and instantiates each Stage-B window with its runtime block length `maxS = min(pos+64,k)-pos` (via `fpCertProvider32_le` and the monotone frame bounds) rather than the uniform `64`, tightening `W` to `≈ 2^167.72` without changing the binary.
3. **`SD_TOURS2 = 4` (PC 3477):** trades linear tour cost for a sharper second-stage contraction term while retaining the same LP tour potential.
4. **LP-optimal `β = 32/64` tour potentials (`Opt64Data`):** pure-integer potentials `optP32N`, `optP64N` over `65 ≤ k ≤ 128`, plus transition constants `optCTrans64`, certified by `decide`; together with table-driven integer martingale weights `sharpW64` satisfying the `R = 3` Gauss–Seidel contraction `(s-1)·w(i-1) + 3·w(i-1+s) ≤ s·w(i)` and the domination bound, the Stage-A + Stage-B Hermite bound is certified at `M = 225775/100000`, giving `expUpperRat 10 4 M ≤ 9562/1000 = 9.562`.
5. **Track-tuned dual/enumeration cap `FP_MAX_Q = 64`:** the branch split ensures every executed block window has length `s ≤ 64`, so all dual-BKZ and enumeration buffers only need `FP_MAX_Q = 64`. The re-encoded ADDI constants (`PC 1913/1916/1926/1929`, `2099–2107`, `3008`, `3024–3025`, `3373/3379`) and their `Fetch*` decodings match the smaller layout: the peak space bound shrinks from `75,123,936` to `59,504,096` bits, and every `DimensionLayoutValid`/`BufOk`/runtime-address proof is verified for `q ≤ 64`.
5b. **Per-cutoff fixed-point width specialization (`n = 128, q = 64`):** with the largest reachable dimension and block length fixed at `128` and `64`, the arithmetic widths are specialized to `P = 640` bits, `FP_P_WORDS = 10`, `FP_L_B = 3`, `FP_L_BTMP = 7`, `FP_L_MU = 11`, `FP_L_W = 20`, with `M_sq_0 = 2^311`, `S1 = 2^160`, `α = 50/37`, and `FP_DELTA = 1983/2000`. All `FPParams`, Cholesky/SR/Lovász fit, Gram/`D` range, dual-quotient, and LLL potential-drop bounds are reproved for these widths, and every width-dependent ADDI immediate plus its `Fetch*` decoding is re-encoded against the specialized layout. This cuts the certified peak space to `S = 12,717,536` bits (`1.52 MiB`) and simultaneously shrinks the certified cycle bound to `W ≈ 2^163.96` (all cycle budgets are re-evaluated at the specialized widths) while preserving `gamma = 9.562`.
6. **Relative LLL potential-drop fuel (`99205/100000`):** the LLL fuel certificate is strengthened to `99205/100000` per drop, cutting `sdFuel1` to `154624` and `sdFuel3` to `463872`, and reducing `W` by `≈ 2^6.16` (`2^174.19 → 2^168.03`). With `SD_TOURS2 = 4` and the `P = 640` width specialization (every cycle formula is evaluated at `FP_L_W = 20`, `FP_L_B = 3`, `FP_L_BTMP = 7`, `FP_L_MU = 11`), the exact worst-case cycle bound is `W ≈ 2^163.96`.
7. **Certified Cohn–Elkies Dimension `1..106` SOS witnesses:** unchanged `CohnElkiesBounds106` rational certificates paired with `P = 640`-bit word-aligned Cholesky LLL (`FP_DELTA = 1983/2000`, `α = 50/37`), uniform `992/1000` cleanliness (`CleanFP 9919 10000`), Tail-Trim, and exact rational `expUpperRat`/`expLowerRat` certification.

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, `leanchecker RiscvMain` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon:
- `f799662e-3e43-4d35-a311-2b0f6e3a040d` (`FP-SlideDual-104`, `dim-1024`) and `32aa1cfc-ae11-41a0-b21a-52413c024904` (`FP-SlideDual-96`, `dim-1024`) for the RV64IM `SlideDual` binary and cycle-bound architecture.
- `1f5a575a-1435-4e96-9d7b-e024e4e4bfd8` / `sd128leg6` (`dim-128` baseline) for the certified layout, Cohn–Elkies certificates, and Farkas/secont cut-tree providers.
- `48228cde-fe63-4f61-bad1-14c2a54b18c7`, `9736de65-1ef0-41fb-b815-19ef9652230c`, and `699acc14-9d77-42cb-bceb-c83e7cc1cd0a` for fixed-point GenFP/dual-BKZ primitives.
- `4f3a9721` and `963131b0-8d06-4df0-b257-a02f77ba2921` for the Cohn–Elkies SOS verifier, Chernoff-theta enumeration bounding, and progressive BKZ convergence analysis.
- `Submission/AnthropicLattice/*` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
