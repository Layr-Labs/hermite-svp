# Certified RV64IM Tightly-Packed Fixed-Point 3-Level `SlideDual-132` Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 53908787006108376720484784061205854098817459305619553892795753610402002534894` (`5.3909e76 ≈ 2^254.90 < 2^256`, **`-1.50%` faster than Wave 6 `5.4727e76`** and **`-28.25%` faster than Wave 5 `7.5136e76`**)
- Peak space: `S = 2544522080` bits (`2.5445 Gbits`, `303.33 MiB`, `+0.091%` over Wave 5)
- Hermite factor: `gamma = 62386 / 1` (`6.2386e4`, **`-20.08%` / `1.251×` tighter than Wave 5 `78,064 / 1`**)
- Program: `3,691` RV64IM instructions (`14,764` bytes), `program_sha256 = 29856b98b9891f6792f8bd33349918798a14f287a898c37c7915bd3b7aa0af20`

## Architecture

Upgrades the tightly-packed `P = 2688` fixed-point self-dual `SlideDual` / `DualSlide` solver from 3-level `21 → 42 → 84 → 128` (`β₂ = 128`) to **3-level `21 → 42 → 84 → 132`** (`β₂ = 132`) using sharpened 8-bit multi-prefix Cohn–Elkies cut-tree certificates and formalized Rankin/CE-clamp bounds, improving both `gamma` (`-20.08%`) and worst-case `W` (`-27.16%`) simultaneously:

1. **Certified Cohn–Elkies Bounds for `d = 129..132` & Rankin/Clamp Framework (`CohnElkiesData17.lean`, `CohnElkiesBounds132.lean`, `RankinAndClamp.lean`)**: Formal pure-integer odd+even SOS-polynomial Cohn–Elkies magic-function certificates extending the certified table through `d = 132`, with `gammaBarCENum132 132 = 1643359` (`γ̄_132 = 16.43359`), certified `Real.log` upper bounds `lnGbCENat132`, non-asymptotic Rankin/Minkowski clamp lemmas (`RankinAndClamp.lean`), and uniform two-stage Gauss–Seidel convergence (`SD_TOURS1 = 8800` at `β₁ = 21`, `SD_TOURS2 = 200` at `β₂ = 132`) certifying `gamma = 62,386 / 1` across all `1 ≤ k ≤ p ≤ 1024`.
2. **Pure-Register 6-Bit Fixed-Point Multi-Prefix Cohn–Elkies Radius Clamp (`lbl_ce_clamp`, `GenFPEnum128Clamp.lean`)**:
   - Before Fincke–Pohst enumeration (`fp_enum_block128`), scans every prefix length `m ∈ [2, q]` in pure RV64IM registers (zero extra memory words) using a 15-bit binary-log estimator and 1-bit-exact `R_cand = min(D[a], min_{2 ≤ m ≤ q} CE_m · (∏_{j < m} D[a+j])^{1/m})`.
   - Enforces the multi-prefix geometric-mean invariant `∑_{j < m} u_j ≥ -m · lnClamp132(m)` directly inside `SlideDualProfile132` (`FPSlideDualCut132.lean`), tightening Level-3 enumeration tree volume at `β = 132` (`nodeCap84_132 = 5.593e63`, `3.24×` smaller than Wave 5's `1.813e64` at `β = 128`).
3. **3-Level Self-Dual Recursive Coroutine (`21 → 42 → 84 → 132`)**:
   - Extends the coroutine stack to `q ≤ 21` direct, `22..42` Level-1, `43..84` Level-2, `85..132` Level-3 backed by sharpened 8-bit box-propagated Farkas LP & convex-secant cut-tree certificates (`FPSlideDualCut132`, `FPSlideDualCerts84D132..84J132`, `FPSlideDualCertsAll132`, `nodeCap42_132 = 1.265e45`, `nodeCap84_132 = 5.593e63`).
   - Retains the exact 3,691-instruction binary footprint (`14,764` bytes), two-tier progress threshold (`lbl_thresh`: `992/1000` top-level / Stage-A / Level-3 final; `953/1000` recursive), and `P = 2688` (`FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 44`, `FP_L_W = 94`), achieving `W = 5.3909e76 ≈ 2^254.90 < 2^256` and `S = 2.5445 Gbits`.
4. **Sharp Reverse Minkowski (`ExactD2` + `PoissonLaguerre`) Fincke–Pohst Enumeration Bounds (`Submission/ReverseMinkowski/*`, `Submission/FPEnumRM128.lean`, `Submission/FPSlideDualArith1024.lean`)**:
   - Integrates the formally verified sharp Reverse Minkowski theorem in dimension 2 (`ReverseMinkowski.ExactD2.exact_rm_d2` via Poisson summation + Laguerre positivity in `PoissonLaguerre.lean` and the 2-level enumeration bridge `EnumPairBridge.lean`) directly into the `fp_enum_block128` DFS node-count proof (`run_fp_enum_block128_rm`), pairing consecutive LLL-reduced coordinates `(j, j+1)` in the transition zone `u ∈ {1..5}` using the exact 2D Lovász invariant `hlov_mu` threaded through `FPCholeskyInv` and both primal/dual enumeration calls.
   - Replaces the 1D `c = 8` pure-LLL Chernoff product (`nodeCapLLL21 = 3.322e16`, global 1D `θ₃` lower bound `3.2824e16` over all `c > 0`) with a `c = 17/2` sharp Reverse Minkowski profile achieving `nodeCapLLL21 = 3.257e16` (`-1.96%`, strictly below the 1D global optimum) and `nodeCapLLL22 = 8.781e17` (`-4.97%`), strictly reducing the end-to-end certified `W` from `5.4727e76` to `5.3909e76` with zero binary or space overhead.

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon `0d3a7c6` (`FP-SlideDual-128`, `dim-1024`), `3f9eb15` (`FP-SlideDual-112`, `dim-1024`), `df045b8` (`FP-SlideDual-108`, `dim-1024`), `e3c05269-3dad-4a60-8079-e0d54c90c68c` (`FP-SlideDual-106`, `dim-1024`), `0be4960d-c90c-4f86-af71-a326e43ecc64`, and `f799662e-3e43-4d35-a311-2b0f6e3a040d` and their upstream lineage (`Submission/AnthropicLattice/*` under Apache-2.0).
