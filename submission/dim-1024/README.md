# Certified RV64IM Tightly-Packed Fixed-Point 3-Level `SlideDual-128` Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 75135696975578843259064871580318644581270176856168536043467190352578943574894` (`7.5136e76 ≈ 2^255.38 < 2^256`, **`-14.09%` faster than Wave 4 `8.7458e76`**)
- Peak space: `S = 2542216544` bits (`2.5422 Gbits`, `303.05 MiB`, `+0.30%` over Wave 4)
- Hermite factor: `gamma = 78064 / 1` (`7.8064e4`, **`2.811×` better than Wave 4 `219,470 / 1`**)
- Program: `3,691` RV64IM instructions (`14,764` bytes), `program_sha256 = 0ab7ed1ecdf5831d65162b37f59c0c42da1d4f53b3a60b042ce4c3d142bf8f5f`

## Architecture

Upgrades the tightly-packed `P = 2688` fixed-point self-dual `SlideDual` / `DualSlide` solver from 3-level `21 → 42 → 76 → 112` (`β₂ = 112`) to **3-level `21 → 42 → 84 → 128`** (`β₂ = 128`) with a pure-register multi-prefix Cohn–Elkies enumeration radius clamp (`lbl_ce_clamp`):

1. **Certified Cohn–Elkies Bounds for `d = 115..128` (`CohnElkiesData15.lean`, `CohnElkiesData16.lean`, `CohnElkiesBounds128.lean`)**: Formal pure-integer odd+even SOS-polynomial Cohn–Elkies magic-function certificates extending the certified table through `d = 128`, with `gammaBarCENum128 128 = 1601755` (`γ̄_128 = 16.01755`), certified `Real.log` upper bounds `lnGbCENat128`, and uniform two-stage Gauss–Seidel convergence (`SD_TOURS1 = 8800` at `β₁ = 21`, `SD_TOURS2 = 200` at `β₂ = 128`) certifying `gamma = 78,064 / 1` across all `1 ≤ k ≤ p ≤ 1024`.
2. **Pure-Register 6-Bit Fixed-Point Multi-Prefix Cohn–Elkies Radius Clamp (`lbl_ce_clamp`, `GenFPEnum128Clamp.lean`)**:
   - Before Fincke–Pohst enumeration (`fp_enum_block128`), scans every prefix length `m ∈ [2, q]` in pure RV64IM registers (zero extra memory words) using a 15-bit binary-log estimator and 1-bit-exact `R_cand = min(D[a], min_{2 ≤ m ≤ q} CE_m · (∏_{j < m} D[a+j])^{1/m})`.
   - Enforces the multi-prefix geometric-mean invariant `∑_{j < m} u_j ≥ -m · lnClamp(m)` directly inside `SlideDualProfile128` (`FPSlideDualCut128.lean`), slashing worst-case Level-3 enumeration tree volume at `β = 128` by orders of magnitude while guaranteeing every shortest block vector still lies strictly inside the clamped ball.
3. **3-Level Self-Dual Recursive Coroutine (`21 → 42 → 84 → 128`)**:
   - Extends the coroutine stack to `q ≤ 21` direct, `22..42` Level-1, `43..84` Level-2, `85..128` Level-3 backed by 52 new box-propagated Farkas LP & convex-secant cut-tree certificates (`FPSlideDualCerts42C`, `FPSlideDualCerts84A..F`, `FPSlideDualCertsAll128`, `nodeCap42_128 = 1.265e45`, `nodeCap84_128 = 1.813e64`).
   - Retains the two-tier progress threshold (`lbl_thresh`: `992/1000` top-level / Stage-A / Level-3 final; `953/1000` recursive), optimal `c = 8` pure-LLL base Chernoff profile (`nodeCapLLL21 = 3.322e16`), and `P = 2688` (`FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 44`, `FP_L_W = 88`), achieving `W = 7.5136e76 ≈ 2^255.38 < 2^256` and `S = 2.5422 Gbits`.

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, `leanchecker` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon `3f9eb15` (`FP-SlideDual-112`, `dim-1024`), `df045b8` (`FP-SlideDual-108`, `dim-1024`), `e3c05269-3dad-4a60-8079-e0d54c90c68c` (`FP-SlideDual-106`, `dim-1024`), `0be4960d-c90c-4f86-af71-a326e43ecc64`, and `f799662e-3e43-4d35-a311-2b0f6e3a040d` and their upstream lineage (`Submission/AnthropicLattice/*` under Apache-2.0).
