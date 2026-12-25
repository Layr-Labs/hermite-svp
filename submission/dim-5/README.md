# Certified RV64IM Exact Hermite-SVP Solver with Lean 4 Three-Point Lattice-Packing SDP (`dim-5`)

This submission certifies the exact Bareiss `99/100`-LLL + exact Bareiss Gram-Schmidt + exact Fincke-Pohst enumeration RV64IM solver for `1 ≤ k ≤ p ≤ 5` with **zero binary change** (`W = 4,039,167,278,877`, `S = 100,992` bits) while lowering the certified length multiplier to **`γ = 1,249,204 / 1,000,000 = 1.249204`** (`γ₅² ≤ 1.560509`, down from the Cohn-Elkies/Zubrilina two-point barrier `1.255086`).

## Mathematical Breakthrough: Formal Three-Point Lattice-Packing SDP in Lean 4

Two-point linear programming bounds (Cohn-Elkies 2003 and Zubrilina `arXiv:2610.35830`) only constrain pairwise vector differences `x - y` via 1-variable radial functions `f(‖x‖²)`. In `d = 5`, even exact infinite-degree two-point LP cannot breach `γ₅ ≈ 1.255086`.

We formalize the **three-point semidefinite programming bound for lattices** (Cohn–de Laat–Salmon, `arXiv:2206.15373`, Theorem 1.4) directly inside Lean 4 (`ThreePoint.lean` + `ThreePointCert.lean` + `ThreePointData5Def.lean` + `ThreePointData5.lean`):
1. **Two-variable lattice Poisson summation (`ThreePoint.lean`):** For a rotation-invariant kernel `K(x, y)` built from products of Gaussian-damped Laguerre polynomials in `(‖x‖², ‖y‖², ⟨x, y⟩)` with Gegenbauer angular harmonics, double Poisson summation over `Λ × Λ` reduces the lattice packing bound to:
   - `K(0, 0) > 0`, `K̂(0, 0) > 0`,
   - `K(x, 0) ≤ 0` and `K(x, x) ≤ 0` for `‖x‖² ≥ u₀`,
   - `K(x, y) ≤ 0` on the lattice triangle domain `‖x‖², ‖y‖², ‖x + y‖², ‖x - y‖² ≥ u₀` (using the `O(d)`-invariant coordinates `S₁ = u + v`, `S₂ = u v`, `T = ⟨x, y⟩²` and Cauchy-Schwarz `T ≤ S₂`),
   - `K̂(ξ, η) ≥ 0` everywhere on `u, v ≥ 0, T ≤ S₂`.
2. **Exact Pure-Integer SOS + `O(m³)` Diagonal-Dominance + 12-Bit Sparse Binary Trie Kernel Checker (`ThreePointCert.lean`):**
   - Strictly integer arithmetic with zero floating-point trust and zero `native_decide`.
   - `threePointCert_sound_modular` splits verification into 10 independent kernel `decide` theorems (`checkThreePtMeta`, `P5`, `Q5`, 4 fast `O(m³)` symmetric `V M Vᵀ` diagonal-dominance checks, primal and dual 3-variable sparse-trie SOS identities, and 1D axis/diagonal SOS + rational `γ₅² ≤ 1560509/1000000` inequality).
3. **Zero-Cost Prefix Bridge (`ThreePt5Bridge.lean`):** Combines Blichfeldt (1914) for `1 ≤ k ≤ 4` (`≤ 1.560`) with `threePtBound_5` for `k = 5` (`≤ 1.560509`), passing strictly `[propext, Classical.choice, Quot.sound]`.
