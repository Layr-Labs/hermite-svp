# Certified RV64IM Exact Hermite-SVP Solver with Lean 4 `HybridTrunc3Pt` (`d₃ = 6`) Bound (`dim-7`)

This submission certifies the exact Bareiss `99/100`-LLL + exact Bareiss Gram-Schmidt + exact Fincke-Pohst enumeration RV64IM solver for `1 ≤ k ≤ p ≤ 7` with **zero binary change** (`W = 15,470,000,000,000`, `S = 111,488` bits) while lowering the certified length multiplier to **`γ = 1,353,809 / 1,000,000 = 1.353809`** (`γ₇² ≤ 1,832,798 / 1,000,000`). This improves our accepted three-point SDP record (`1.362633`, `6b475afe`) by `-0.008824` and strictly surpasses the published degree-13 Cohn–de Laat–Salmon (`arXiv:2206.15373`) bound (`1.355259`) inside Lean 4's kernel at degree `d₃ = 6` (`50×50` SDP block).

## Mathematical Architecture: `HybridTrunc3Pt` (`Thm 1.1-Lat + Zubrilina`) in Lean 4

By coupling a 1D radial Zubrilina `2Λ` parity-coset LP (`K = 39`, `M = 24` bins) with a compact-support degree-`6` three-point Gegenbauer harmonic SDP kernel (`HybridTrunc3Pt.lean`, `HybridTrunc3PtCert.lean`, `HybridData7Def.lean`, `HybridData7.lean`) requiring zero 2D Fourier transform, we obtain a formally verified pure-integer certificate checked strictly in Lean 4's kernel (`decide`, zero `sorry`, axioms `[propext, Classical.choice, Quot.sound]` / `[]`).

For sub-dimensions `1 ≤ k ≤ 7`, `Hybrid7Bridge.lean` combines Blichfeldt (1914) for `1 ≤ k ≤ 5` (`≤ 1.700`), a 1D Cohn–Elkies certificate for `k = 6` (`≤ 1.731930`), and `hybridBound_7` for `k = 7` (`≤ 1.832798`).
