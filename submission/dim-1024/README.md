# Certified RV64IM Tightly-Packed Fixed-Point 2-Level `SlideDual-108` Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 62310299437348959589842500756967737018026961603420203361012671041240235888988` (`6.2310e76 ≈ 2^255.11 < 2^256`)
- Peak space: `S = 2496141152` bits (`2.4961 Gbits`, `297.56 MiB`)
- Hermite factor: `gamma = 307143 / 1` (`3.07143e5`, **`-14.30%` below Wave 2 `e3c05269` at `358,378`** and **`-26.34%` below prior `#1` `f799662` at `416,978`**)
- Program: `3,523` RV64IM instructions (`14,092` bytes), `program_sha256 = 8653c7a35da2c300ac4b4e084bd01b15b2ebf2d26262bc73388cbee925337524`

## Architecture

Extends the tightly-packed `P = 2688` two-level self-dual `SlideDual` / `DualSlide` solver (`e3c05269-3dad-4a60-8079-e0d54c90c68c`) from `β₂ = 106` to **`β₂ = 108`** (`32 → 64 → 108`) with zero binary-size overhead (`3,523` instructions unchanged) and only `+0.945 Mbits` (`+0.038%`) peak space overhead:

1. **Certified Cohn–Elkies Bounds for `d = 107, 108` (`CohnElkiesData13.lean`, `CohnElkiesBounds108.lean`)**: Formal SOS-polynomial Cohn–Elkies magic-function certificates for dimensions `107` and `108`, yielding `gammaBarCENum108 107 = 37317`, `gammaBarCENum108 108 = 37490` (`h_108 = 3.7490`), and certified `ln(gammaBar)` rational upper bounds `lnGbCENat108`.
2. **Tightened Inverse-Cholesky & Primal Norm Bounds (`FPDualMathQ.lean`, `FPSlideDualMathBridge.lean`, `FPSlideDualArith1024.lean`)**:
   - Tightens the inductive inverse-Cholesky growth base from `301/200` (`1.505`) to **`1503/1000`** (`1.503`) under `|μ| ≤ 502/1000` and `1000 · q ≤ 2^P`, giving `(1503/1000)^{107} < 2^{63}` so `|fpDualLInv| < 2^{63} · 2^{2688} = 2^{2751} = 2^{64 · FP_L_MU - 1}` — preserving `FP_L_MU = 43` with zero `μ`-table expansion.
   - Tightens the LLL row-max bound from `2^{505}` to `3 · 2^{503}` (`1 + k ≤ 9 · 2^7`) and primal coefficient sum bound to `5 · 2^{68}` (`BuP = 69`), preserving `primalPhi ≤ 15 · 2^{571} ≤ 2^{575} = sdPhiP` and `FP_L_B = 10` unchanged.
3. **2-Level `SlideDual-108` (`32 → 64 → 108`) with Compact Cut-Tree Certificates (`FPSlideDualCerts64F.lean`, `FPSlideDualCertsAll104.lean`)**: Adds verified 16-leaf convex-secant cut-tree certificates for `s = 107, 108` (`nodeCap64F ≈ 2.060e64 ≈ 2^{213.65}`), extends the `P3` dual-HKZ profile to `q ≤ 45` (`nodeCapP3_L2 = 5 · 10^{51}`), and patches all 16 `FP_MAX_Q` (`106 → 108`) `ADDI` immediates in `programs.json`, certifying `gamma = 307,143 / 1` across all `1 ≤ k ≤ p ≤ 1024`.

Verified end-to-end in Lean 4.36.0 with zero `sorry`, zero `native_decide`, `leanchecker RiscvMain` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon `e3c05269-3dad-4a60-8079-e0d54c90c68c` (tightly-packed `FP-SlideDual-106`, `dim-1024`), `0be4960d-c90c-4f86-af71-a326e43ecc64` (`FP-SlideDual-106`, `dim-1024`), and `f799662e-3e43-4d35-a311-2b0f6e3a040d` (`FP-SlideDual-104`, `dim-1024`) and their upstream lineage (`32aa1cfc-ae11-41a0-b21a-52413c024904`, `48228cde-fe63-4f61-bad1-14c2a54b18c7`, `9736de65-1ef0-41fb-b815-19ef9652230c`, `699acc14-9d77-42cb-bceb-c83e7cc1cd0a`, `4f3a9721`, `963131b0-8d06-4df0-b257-a02f77ba2921`, and `Submission/AnthropicLattice/*` under Apache-2.0).
