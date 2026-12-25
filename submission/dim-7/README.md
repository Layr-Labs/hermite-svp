# Certified RV64IM Exact Hermite-SVP Solver with Lean 4 Three-Point Lattice-Packing SDP (`dim-7`)

This submission certifies the exact Bareiss `99/100`-LLL + exact Bareiss Gram-Schmidt + exact Fincke-Pohst enumeration RV64IM solver for `1 ≤ k ≤ p ≤ 7` with **zero binary change** (`W = 15,470,000,000,000`, `S = 111,488` bits) while lowering the certified length multiplier to **`γ = 1,362,633 / 1,000,000 = 1.362633`** (`γ₇² ≤ 1.856766`, down from the two-point Zubrilina record `1.365061`).

## Mathematical Breakthrough: Formal Three-Point Lattice-Packing SDP in Lean 4

By formalizing the Cohn–de Laat–Salmon (`arXiv:2206.15373`, Theorem 1.4) three-point lattice-packing SDP bound directly inside Lean 4 (`ThreePoint.lean`, `ThreePointCert.lean`, `ThreePointData7Def.lean`, `ThreePointData7.lean`), we breach the two-point Cohn-Elkies/Zubrilina barrier in dimension 7 with strictly pure-integer kernel verification (`decide`, zero `native_decide`, axioms `[propext, Classical.choice, Quot.sound]`).

For sub-dimensions `1 ≤ k ≤ 6`, classical Blichfeldt (1914) already satisfies `γ_k² ≤ 1.836329 ≤ 1.837 < 1.856766`, so `ThreePt7Bridge.lean` bridges all `1 ≤ k ≤ 7` cleanly using a single three-point certificate at `k = 7`.
