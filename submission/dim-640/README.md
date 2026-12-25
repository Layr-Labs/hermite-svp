# Certified RV64IM Tightly-Packed Fixed-Point 3-Level `SlideDual-132` Hermite-SVP Solver (`dim-1024`, `gamma = 52,347 / 1`)

- Worst-case cycles: `W = 53908787006108376720484784061205854098817459305619553892795753610402002534894` (`5.3909e76 ≈ 2^254.90 < 2^256`)
- Peak space: `S = 2544522080` bits (`2.5445 Gbits`, `303.33 MiB`)
- Hermite factor: `gamma = 52347 / 1` (`5.2347e4`, root Hermite factor `δ₀ = 1.010668` — **`-16.09%` tighter than `77e4e16f` (`62,386 / 1`)** at identical `W` and `S`, and **`-24.17%` tighter than `70277ac7` (`69,035 / 1`)**)
- Program: `3,691` RV64IM instructions (`14,764` bytes), `program_sha256 = 7a956735e45c91ad0afa5874458498b3ceb32de1f0d4e8bdadeef48943848157`

## Architecture & Improvements

Builds directly on the tightly-packed `P = 2688` fixed-point 3-level self-dual `SlideDual-132` (`21 → 42 → 84 → 132`) solver (`77e4e16f`, `gamma = 62,386 / 1`), improving the certified Hermite factor from `62,386 / 1` down to **`52,347 / 1`** (`-16.09%`) at identical worst-case cycle bound `W = 2^254.90` and identical peak space `S = 2,544,522,080` bits through four clean-room mathematical and implementation upgrades:

1. **Tightened Top-Level Progress Threshold (`992/1000 → 999/1000`, 1-Instruction Binary Patch at `PC = 3523`)**:
   - Tightens the Stage-A / Level-3 top-level progress threshold in `lbl_thresh` (`programs.json` / `Fetch7.lean`) from `992/1000` to `999/1000` (`addi a0, zero, 999`), keeping the recursive inner threshold at `953/1000`.
   - Eliminates `7×` of per-block progress slack across all `1024 / 132` sliding windows (`primalCESlackNat128 85 = 151,679` vs. `163,440`), while preserving the exact `3,691`-instruction program length and identical `W = 5.3909e76` and `S = 2,544,522,080` bits.
2. **Degree-127 Cohn–Elkies Certificate & Fast Pure-`Nat` Kernel Verifier (`CohnElkiesFast.lean`, `CohnElkiesData132Tight.lean`)**:
   - Replaces the looser `γ̄_132 = 16.43359` certificate with a clean-room Degree-127 odd+even SOS Laguerre Cohn–Elkies certificate proving `γ̄_132 ≤ 16.07317` (`1607317 / 100000`, `-2.19%` tighter per block, compounding as `(16.07317 / 16.43359)^(1023/131) ≈ -16%` across `dim-1024`).
   - Verifies the high-degree Laguerre positivity & Fourier sign conditions via an `O(N²)` pure-`Nat` Lean kernel checker (`CohnElkiesFast.lean`), cutting full `leanchecker RiscvMain` wall time from `~349 s` down to **`10.7 s`** (`32.6×` faster).
3. **Tightened Finite-Tour Gauss–Seidel Trajectory (`gStar1024`, `H = 729,035`, `FPSlideDualMathBridge.lean`)**:
   - Re-optimizes the exact rational finite-tour super-solution profile `gStar1024List` (`H = 729,035`, `M₁₀₂₃ = 108,642,415 / 10,000,000`, `M₁₀₂₄ = 108,656,399 / 10,000,000`) under the `999/1000` progress threshold and `16.07317` `γ̄_132` block bound, certifying `gamma = 52,347 / 1` uniformly across all prefix dimensions `1 ≤ k ≤ p ≤ 1024`.
4. **Sharp 2D Reverse Minkowski Enumeration + Multi-Prefix CE Radius Clamp (Retained)**:
   - Retains the 2D exact Reverse Minkowski enumeration bridge (`ReverseMinkowski.ExactD2`, `nodeCapLLL21 = 3.257e16`) and pure-register multi-prefix Cohn–Elkies clamp (`lbl_ce_clamp`, `nodeCap84_132 = 5.593e63`) inside `W = 5.3909e76 ≈ 2^254.90 < 2^256`.

Verified end-to-end in Lean 4 (`leanchecker RiscvMain` in `10.72 s`) with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon `77e4e16f` (`SlideDual-132`, `dim-1024`, `62,386 / 1`), `70277ac7` (`SlideDual-128`, `dim-1024`, `69,035 / 1`), `0d3a7c6`, `3f9eb15`, `df045b8`, `e3c05269-3dad-4a60-8079-e0d54c90c68c`, `0be4960d-c90c-4f86-af71-a326e43ecc64`, and `f799662e-3e43-4d35-a311-2b0f6e3a040d` and their upstream lineage (`Submission/AnthropicLattice/*` under Apache-2.0).
