# Certified RV64IM Tightly-Packed Fixed-Point 3-Level `SlideDual-137` Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 108924157850638201946640290359010068980775449906982073640428985465939712038544` (`1.0892e77 ≈ 2^255.91 < 2^256`, `94.07%` of `2^256`)
- Peak space: `S = 2547497312` bits (`2.5475 Gbits`, `303.69 MiB`, `+0.117%` over Wave 6)
- Hermite factor: `gamma = 48438 / 1` (`4.8438e4`, **`-22.36%` / `1.288×` tighter than Wave 6 `62,386 / 1`**)
- Program: `3,727` RV64IM instructions (`14,908` bytes), `program_sha256 = 312915164112093f7b2e82bd16999bebdb2bd693b31dfc7f6511d663debf675d`

## Architecture

Upgrades the tightly-packed `P = 2688` fixed-point self-dual `SlideDual` / `DualSlide` solver from 3-level `21 → 42 → 84 → 132` (`β₂ = 132`) to **3-level `21 → 42 → 84 → 137`** (`β₂ = 137`, `SD_TOURS2 = 110`) with sharpened 8-bit multi-prefix Cohn–Elkies cut-tree certificates, prefix-dependent LLL Gram-determinant fuel accounting, and tight DFS edge-step partitioning, cutting `gamma` by `22.36%` while keeping certified `W` strictly below `2^256`:

1. **Certified Cohn–Elkies Bounds for `d = 133..137` (`CohnElkiesData18.lean`, `CohnElkiesBounds137.lean`, `RankinAndClamp.lean`)**: Formal pure-integer odd+even SOS-polynomial Cohn–Elkies magic-function certificates extending the certified table through `d = 137`, with `gammaBarCENum137 137 = 1725229` (`γ̄_137 = 17.25229`), certified `Real.log` upper bounds `lnGbCENat137`, and uniform two-stage Gauss–Seidel convergence (`SD_TOURS1 = 8800` at `β₁ = 21`, `SD_TOURS2 = 110` at `β₂ = 137`) certifying `gamma = 48,438 / 1` across all `1 ≤ k ≤ p ≤ 1024`.
2. **Pure-Register Multi-Prefix Cohn–Elkies Radius Clamp (`lbl_ce_clamp`, `GenFPEnum128Clamp.lean`)**:
   - Before Fincke–Pohst enumeration (`fp_enum_block128`), scans every prefix length `m ∈ [2, q]` in pure RV64IM registers using a 15-bit binary-log estimator and 1-bit-exact `R_cand = min(D[a], min_{2 ≤ m ≤ q} CE_m · (∏_{j < m} D[a+j])^{1/m})`.
   - Enforces the multi-prefix geometric-mean invariant `∑_{j < m} u_j ≥ -m · lnClamp137(m)` directly inside `SlideDualProfile137` (`FPSlideDualCut137.lean`).
3. **3-Level Self-Dual Recursive Coroutine (`21 → 42 → 84 → 137`) & Sharp Prefix Fuel Accounting**:
   - Extends the coroutine stack to `q ≤ 21` direct, `22..42` Level-1, `43..84` Level-2, `85..137` Level-3 backed by sharpened 8-bit box-propagated Farkas LP & convex-secant cut-tree certificates (`FPSlideDualCut137`, `FPSlideDualCerts21_512`, `FPSlideDualCerts84D137..84I137`, `FPSlideDualCertsAll137`, `nodeCap21_512 = 1.846e28`, `nodeCap42_137 = 1.265e45`, `nodeCap84_137 = 8.790e64`).
   - Uses an exact prefix-dependent LLL Gram-determinant bound (`bD_sq_le_pow_init_of_lll` in `FPSlideDualMathBridge.lean`, `sdBitsFn` in `FPSlideDualArith1024.lean`) so early-prefix Stage-B blocks pay proportional fuel instead of the worst-case `m = 1024` fuel, paired with a `3,727`-instruction (`14,908`-byte) binary and `P = 2688` fixed-point layout (`S = 2.5475 Gbits`).
4. **Sharp Reverse Minkowski (`ExactD2` + `PoissonLaguerre`) & Disjoint DFS Edge Accounting (`Submission/ReverseMinkowski/*`, `Submission/FPEnumChernoff128.lean`, `Submission/FPEnumRM128.lean`)**:
   - Integrates the formally verified sharp Reverse Minkowski theorem in dimension 2 (`ReverseMinkowski.ExactD2.exact_rm_d2` via Poisson summation + Laguerre positivity in `PoissonLaguerre.lean` and the 2-level enumeration bridge `EnumPairBridge.lean`) directly into `run_fp_enum_block128_rm`.
   - Partitions each DFS child range `Finset.Icc lo hi` into passing (`S_pass`) and failing (`¬ S_pass`) candidates (`Finset.sum_filter_add_sum_filter_not`) to eliminate double-counting of `cyEn128TryFailCost` inside `cyEn128EdgeStep`, reducing per-node enumeration cycle cost by `8.5%` (`4,602,570 → 4,210,580` at `q = 137`) and keeping end-to-end certified `W = 1.0892e77` strictly below `2^256`.

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon `e9bcfc3` / `77e4e16f-3038-482e-970a-7284ef3e7045` (`FP-SlideDual-132`, `dim-1024`), `0d3a7c6` (`FP-SlideDual-128`, `dim-1024`), `3f9eb15` (`FP-SlideDual-112`, `dim-1024`), `df045b8` (`FP-SlideDual-108`, `dim-1024`), `e3c05269-3dad-4a60-8079-e0d54c90c68c` (`FP-SlideDual-106`, `dim-1024`), `0be4960d-c90c-4f86-af71-a326e43ecc64`, and `f799662e-3e43-4d35-a311-2b0f6e3a040d` and their upstream lineage (`Submission/AnthropicLattice/*` under Apache-2.0).
