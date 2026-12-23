# Certified RV64IM Tightly-Packed Fixed-Point 2-Level `SlideDual-106` Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 34912162834879434224731537471457122023743532850945895215252835854867806500188` (`3.4912e76 ≈ 2^254.27 < 2^256`)
- Peak space: `S = 2495196064` bits (`2.4952 Gbits`, `297.45 MiB`)
- Hermite factor: `gamma = 358378 / 1` (`3.58378e5`, **`-14.05%` better than prior `#1` `f799662` at `416,978`**)
- Program: `3,523` RV64IM instructions (`14,092` bytes), `program_sha256 = 7e39b20745cd4051cb5eaee5cf98bfbcbb96242506397516cdef4ff2a951c9eb`

## Architecture

Combines the `β = 106` two-level self-dual `SlideDual` / `DualSlide` (`32 → 64 → 106`) architecture (`0be4960d-c90c-4f86-af71-a326e43ecc64`) with a full **fixed-point precision & word-width compression** (`P = 4096 → 2688` bits, `FP_P_WORDS = 64 → 42`, `FP_L_MU = 66 → 43`, `FP_L_BTMP = 48 → 32`, `FP_L_W = 96 → 88`), cutting peak memory by **`-23.04%`** (`3.2421 → 2.4952 Gbits` — the lowest peak space of any LLL/BKZ/Slide solver on `dim-1024`, beating `fc14895` by `205 Mbits`) and cutting worst-case cycles by **`-11.14%`** (`3.9290e76 → 3.4912e76`) while preserving `gamma = 358,378`:

1. **Tightened Cholesky & Size-Reduction Error Bounds (`FPCholeskyMath.lean`)**: Tightens the three inductive growth bases in the fixed-point Cholesky and size-reduction error analysis:
   - Reduced Cholesky: growth base `9/2 → 13/4`, constants `C_D = 100`, `C_MU = 152` under `alpha = 50/37 ≤ 34/25`, requiring `(13/4)^k · 10^8 ≤ 2^P` (`(13/4)^{1024} · 10^8 < 2^{1769} ≪ 2^{2688}`).
   - Unreduced Cholesky: growth base `6 → 4`, constants `C_UR = 500`, `C_UMU = 603`, requiring `900000 · 4^k · S₁ ≤ 2^P` (`900000 · 4^{1024} · 2^{558} < 2^{2626} < 2^{2688}`).
   - Size-Reduction: growth factor `G = 151/100`, `√α ≤ 7/6` (`G · 7/6 = 1057/600`), bounding unreduced `B_next` by `7 · (1057/600)^i · S₁² < 2^{1956} < 2^{64·32 - 1}` (`FP_L_BTMP = 32` words).
2. **Compressed Word-Width ABI & Zero-Length-Overhead RV64IM Binary (`3,523` instructions unchanged)**: Updates `FP_P_WORDS = 42` (`P = 2688`), `FP_L_BTMP = 32`, `FP_L_MU = 43`, `FP_L_W = 88` (`FP_L_B = 10` unchanged) and patches all 73 corresponding `ADDI` immediate constants in `programs.json` with zero branch-offset changes. Because the `μ`-matrix (`523,776` entries) dominates memory, shrinking `FP_L_MU` from `66` to `43` words eliminates `12,046,848` 64-bit words (`771 Mbits`), and shrinking `FP_L_W`, `FP_L_MU`, `FP_L_BTMP`, and `FP_P_WORDS` speeds up every BigInt inner loop, reducing total worst-case cycles by `11.14%`.
3. **2-Level `SlideDual-106` (`32 → 64 → 106`) with Compact Cut-Tree Certificates (`FPSlideDualCerts64E.lean`)**: Retains the exact `β = 106` certified Cohn–Elkies bound (`h_106 = 37143 / 10000`), `int128` Fincke-Pohst enumeration, and `P3` dual-HKZ profile (`q ≤ 43`), certifying `gamma = 358,378 / 1` across all `1 ≤ k ≤ p ≤ 1024`.

Verified end-to-end in Lean 4.36.0 with zero `sorry`, zero `native_decide`, `leanchecker RiscvMain` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon `0be4960d-c90c-4f86-af71-a326e43ecc64` (`FP-SlideDual-106`, `dim-1024`) and `f799662e-3e43-4d35-a311-2b0f6e3a040d` (`FP-SlideDual-104`, `dim-1024`) and their upstream lineage (`32aa1cfc-ae11-41a0-b21a-52413c024904`, `48228cde-fe63-4f61-bad1-14c2a54b18c7`, `9736de65-1ef0-41fb-b815-19ef9652230c`, `699acc14-9d77-42cb-bceb-c83e7cc1cd0a`, `4f3a9721`, `963131b0-8d06-4df0-b257-a02f77ba2921`, and `Submission/AnthropicLattice/*` under Apache-2.0).
