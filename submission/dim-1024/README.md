# Certified RV64IM Tightly-Packed Fixed-Point 3-Level `SlideDual-112` Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 87457656821271389980747751347881417527467621907758254254533473363229169491344` (`8.7458e76 ≈ 2^255.60 < 2^256`)
- Peak space: `S = 2534658432` bits (`2.5347 Gbits`, `302.15 MiB`)
- Hermite factor: `gamma = 219470 / 1` (`2.19470e5`, **`-28.54%` below Wave 3 `#1` at `307,143 / 1`**)
- Program: `3,540` RV64IM instructions (`14,160` bytes), `program_sha256 = c5bfcd73505e6040dc670b418a4a61f895fb3589c6d2e7e1d4e03fe5a2e4f61c`

## Architecture

Upgrades the tightly-packed `P = 2688` fixed-point self-dual `SlideDual` / `DualSlide` solver from 2-level `32 → 64 → 108` (`β₂ = 108`) to **3-level `21 → 42 → 76 → 112`** (`β₂ = 112`) with a two-tier progress threshold and optimal `c = 8` base-level Chernoff profiling:

1. **Certified Cohn–Elkies Bounds for `d = 109..114` (`CohnElkiesData14.lean`, `CohnElkiesBounds114.lean`)**: Formal pure-integer odd+even SOS-polynomial Cohn–Elkies magic-function certificates extending the certified table through `d = 114`, with `gammaBarCENum114 112 = 1424341` (`γ̄_112 = 14.24341`), certified `Real.log` upper bounds `lnGbCENat114`, and uniform two-stage Gauss–Seidel convergence (`SD_TOURS1 = 8800` at `β₁ = 21`, `SD_TOURS2 = 250` at `β₂ = 112`) certifying `gamma = 219,470 / 1` across all `1 ≤ k ≤ p ≤ 1024`.
2. **3-Level Self-Dual Recursive Coroutine (`21 → 42 → 76 → 112`) with Two-Tier Progress Threshold (`lbl_thresh`)**:
   - Extends the coroutine stack to depth 3 (`q ≤ 21` direct, `22..42` Level-1, `43..76` Level-2, `77..112` Level-3) with box-propagated Farkas LP & convex-secant cut-tree certificates (`FPSlideDualCerts21`, `FPSlideDualCerts42A/B`, `FPSlideDualCerts76A/B/C/D`, `FPSlideDualCertsAll114`, `nodeCap76 = 2.348e64`).
   - Introduces a 17-instruction `lbl_thresh` subroutine returning `992` for top-level / Stage-A / Level-3 final calls (preserving the tight `10000 / 9919` Cohn–Elkies slack in `PrimalBlockCE`) and `953` for recursive sub-calls (cutting recursive progress fuel by `6.7×`, from `56.16M` to `8.37M` via `16 · 954^59 < 1000^59`), while preserving `W < 2^256`.
   - Tightens the pure-LLL base Chernoff profile (`q = 21`, `α = 287/200`) from `c = 13` to the optimal `c = 8` (`exp(8) ≤ 2981`), cutting `nodeCapLLL21` by `2.85×` (`9.45e16 → 3.322e16`) and bringing the worst-case cycle bound to `W = 8.7458e76 ≈ 2^255.60 < 2^256`.
3. **Compact Space Footprint (`S = 2.5347 Gbits`)**: Retains `P = 2688`, `FP_L_B = 10`, `FP_L_MU = 43`, `FP_L_W = 88`, and `FP_L_BTMP = 34` (`+1.54%` total space over `SlideDual-108`) with only 17 additional RV64IM instructions (`3,523 → 3,540`).

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, `leanchecker` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon `df045b8` (`FP-SlideDual-108`, `dim-1024`), `e3c05269-3dad-4a60-8079-e0d54c90c68c` (`FP-SlideDual-106`, `dim-1024`), `0be4960d-c90c-4f86-af71-a326e43ecc64`, and `f799662e-3e43-4d35-a311-2b0f6e3a040d` and their upstream lineage (`Submission/AnthropicLattice/*` under Apache-2.0).
