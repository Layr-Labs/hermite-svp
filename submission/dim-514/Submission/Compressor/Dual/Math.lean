module

public import Submission.Compressor.Dual.MathCore
public import Submission.Compressor.Dual.MathSuffix
public import Submission.Compressor.Dual.MathModeB
public import Submission.Compressor.Dual.MathSharp

import Mathlib.Tactic.Positivity

/-!
# Project 2: Dual Basis Compression — Pure-Mathlib Mathematical Core (`Compressor.Dual.Math`)

Top-level entry point re-exporting:
- `Compressor.Dual.MathCore`: core linear algebra, perturbation theory, upper-triangular
  inversion bounds, dual lattice characterization, orthogonal lifting, and tightened
  upper-triangular compensated rounding.
- `Compressor.Dual.MathSuffix`: max-covolume suffix spread (`max_suffix_spread_of_isMax`,
  `exists_max_suffix_spread`), exact dual-sublattice embedding (`embed_suffix_dual_vector`),
  Mode A simultaneous dual transfer (`dual_norm_two_sided_bounds`, `modeA_dual_hsvp_transfer`),
  and dual diagonal capping (`dualCap_norm_soundness`, `dualCap_spread_reduction`,
  `modeA_capped_dual_hsvp_transfer`).
- `Compressor.Dual.MathModeB`: Mode B on-the-fly size-reduced reversed dual
  (`reversedDual`, `onTheFlySizeReducedDual`, `onTheFlySizeReducedU`,
  `onTheFlySizeReducedU_entry_bound`, `modeB_dual_to_primal_hsvp_transfer`,
  `modeB_full_dual_hsvp_transfer`) and fixed-point perturbation transfers
  (`left_residual_dual_perturbation`, `right_residual_onTheFly_perturbation`).
-/

open Matrix
open scoped Matrix RealInnerProductSpace

namespace Compressor.Dual

@[expose] public section

/-- **End-to-End Mode A + Dual Diagonal Capping + Fixed-Point Composition + QR/LLL Factorization Bridge:**
Given `B * castBasis U_lll = Q * A` (`Qᵀ * Q = 1`, `|U_lll.det| = 1`), upper-triangular `A`,
suffix `s₀ < t` satisfying the dual covolume bound, capping weights `0 < d_i ≤ 1`,
fixed-point approximation `A_approx = (1 + E_fp) * dualCapMatrix d A_suf`, and compensated
rounding `Z = (1 + F_round) * (s • A_approx)` with `η_tot = η_round + η_fp + η_round * η_fp < 1`,
ANY nonzero dual vector `y` for `Z` lifts to `w_B ∈ dualLattice (realColumnLattice B) \ {0}` with
`‖w_B‖ ≤ ((1 + η_tot)/(1 - η_tot)) * (∏ d_i⁻¹)^(1/k) * γ * det(L(B)^*)^(1/t)`. -/
theorem modeA_full_dual_hsvp_transfer {t : ℕ} (ht : 0 < t)
    (B Q A : Square t) (U_lll : IntMat t)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    {s₀ : ℕ} (hs₀ : s₀ < t)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (t - s₀) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    (A_approx Z E_fp F_round : Square (t - s₀)) {s η_fp η_round γ : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hApprox : A_approx = (1 + E_fp) * dualCapMatrix d (suffixBlock A s₀ hs₀.le))
    (hZ : Z = (1 + F_round) * (s • A_approx))
    (hEfp : ‖action E_fp‖ ≤ η_fp) (hFround : ‖action F_round‖ ≤ η_round)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    (y : IntVec (t - s₀)) (hy : y ≠ 0)
    (hshort : ‖action (Z⁻¹)ᵀ (intCoords y)‖ ≤ γ * rootDet |(Z⁻¹)ᵀ.det| (t - s₀)) :
    let η_tot := η_round + η_fp + η_round * η_fp
    let w_B := action Q (action (A⁻¹)ᵀ (intCoords (padSuffixInt s₀ hs₀.le y)))
    w_B ∈ dualLattice (realColumnLattice B) ∧
    w_B ≠ 0 ∧
    ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
      rootDet |(B⁻¹)ᵀ.det| t := by
  intro η_tot w_B
  obtain ⟨hwA_mem, hwA_nz, hwA_len⟩ :=
    modeA_capped_dual_hsvp_transfer ht A htri hpos hs₀ hcovol d hd_pos hd_le
      A_approx Z E_fp F_round hs hγ hApprox hZ hEfp hFround hη_tot y hy hshort
  obtain ⟨hwB_mem, hwB_norm, hdet_BA⟩ :=
    orthogonal_dualLattice_lift B Q A U_lll hQ hUlll hfac hwA_mem
  refine ⟨hwB_mem, ?_, ?_⟩
  · intro hwB0
    have hwA0 : action (A⁻¹)ᵀ (intCoords (padSuffixInt s₀ hs₀.le y)) = 0 := by
      apply norm_eq_zero.mp
      rw [← hwB_norm]
      change ‖w_B‖ = 0
      rw [hwB0, norm_zero]
    exact hwA_nz hwA0
  · rw [hwB_norm, hdet_BA]
    exact hwA_len

end

end Compressor.Dual
