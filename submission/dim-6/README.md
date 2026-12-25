# Certified RV64IM Exact Hermite-SVP Solver with Lean 4 Three-Point Lattice-Packing SDP (`dim-6`)

This submission certifies the exact Bareiss `99/100`-LLL + exact Bareiss Gram-Schmidt + exact Fincke-Pohst enumeration RV64IM solver for `1 ≤ k ≤ p ≤ 6` with **zero binary change** (`W = 8,351,319,220,570`, `S = 105,984` bits) while lowering the certified length multiplier to **`γ = 1,305,888 / 1,000,000 = 1.305888`** (`γ₆² ≤ 1.705341`, down from the two-point Zubrilina record `1.311401`).

## Mathematical Breakthrough: Formal Three-Point Lattice-Packing SDP in Lean 4

By formalizing the Cohn–de Laat–Salmon (`arXiv:2206.15373`, Theorem 1.4) three-point lattice-packing SDP bound directly inside Lean 4 (`ThreePoint.lean`, `ThreePointCert.lean`, `ThreePointData6Def.lean`, `ThreePointData6.lean`), we breach the two-point Cohn-Elkies/Zubrilina barrier in dimension 6 with strictly pure-integer kernel verification (`decide`, zero `native_decide`, axioms `[propext, Classical.choice, Quot.sound]`).

For sub-dimensions `1 ≤ k ≤ 5`, classical Blichfeldt (1914) already satisfies `γ_k² ≤ 1.698783 ≤ 1.700 < 1.705341`, so `ThreePt6Bridge.lean` bridges all `1 ≤ k ≤ 6` cleanly using a single three-point certificate at `k = 6`.
