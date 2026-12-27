import Submission.CohnElkiesCertsBase
import Submission.CohnElkiesCertsA
import Submission.CohnElkiesCertsB
import Submission.CohnElkiesCertsC
import Submission.CohnElkiesCertsD
import Submission.CohnElkiesCertsE
import Submission.CohnElkiesCertsF

/-!
# Certified Pure-Gaussian Cohn–Elkies Bounds

Thin aggregator assembling the parallel `decide +kernel` segment proofs from
`Submission.CohnElkiesCertsA..F` into `cert_dim16_1761_1000` and
`exists_short_vector_dim16_1761_1000` (using floor-scaled 55..59-bit integer
lower-bound exponential sums and adaptive `(P, D)` covers for fast kernel replay).

### Attribution
- Mathematical method: Henry Cohn and Noam Elkies, *"New upper bounds on sphere packings I"*,
  Annals of Mathematics **157** (2003), 689–714.
- 1D Gaussian Poisson summation engine: David Loeffler (`Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation`).
-/

set_option autoImplicit false

namespace HermiteSVP.CohnElkies.Certs

open HermiteSVP.CohnElkies HermiteSVP.CohnElkies.Enclosure

private def scaledLeList (S : Int) : List (Frac × Int) → List (Frac × Int) → Bool
  | [], [] => true
  | ((dn1, dd1), b) :: bs, ((dn2, dd2), a) :: as =>
      decide (dn1 = dn2) && decide (dd1 = dd2) && decide (S * b ≤ a) && scaledLeList S bs as
  | _, _ => false

private theorem evalFactoredExpSumInt_scaled_le (S : Int) :
    ∀ (bs as : List (Frac × Int)),
      scaledLeList S bs as = true →
      ∀ t : ℝ, (S : ℝ) * evalFactoredExpSumInt bs t ≤ evalFactoredExpSumInt as t
  | [], [], _, _ => by simp [evalFactoredExpSumInt]
  | _ :: _, [], h, _ => by simp [scaledLeList] at h
  | [], _ :: _, h, _ => by simp [scaledLeList] at h
  | ((dn1, dd1), b) :: bs, ((dn2, dd2), a) :: as, h, t => by
      simp only [scaledLeList, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨hdn, hdd⟩, hle⟩, htl⟩
      subst hdn; subst hdd
      have ih := evalFactoredExpSumInt_scaled_le S bs as htl t
      have hleR : (S : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
      have hexp : 0 ≤ Real.exp (-Real.pi * fracVal (dn1, dd1) * t) := (Real.exp_pos _).le
      have hterm : (S : ℝ) * ((b : ℝ) * Real.exp (-Real.pi * fracVal (dn1, dd1) * t)) ≤
          (a : ℝ) * Real.exp (-Real.pi * fracVal (dn1, dd1) * t) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hleR hexp
      simp only [evalFactoredExpSumInt, List.map_cons, List.sum_cons, mul_add] at ih ⊢
      linarith

private theorem primalApprox_scaled_le :
    scaledLeList primalScale_dim16_1761_1000 primalApprox_dim16_1761_1000 primalFactoredInt_dim16_1761_1000 = true := by
  decide +kernel

private theorem dualApprox_scaled_le :
    scaledLeList dualScale_dim16_1761_1000 dualApprox_dim16_1761_1000 dualFactoredInt_dim16_1761_1000 = true := by
  decide +kernel

private theorem primal_dim16_1761_1000_halfline :
    ∀ t : ℝ, fracVal ((72 : Int), (25 : Int)) ≤ t → 0 ≤ evalFactoredExpSumInt primalFactoredInt_dim16_1761_1000 t := by
  intro t ht
  have happrox : 0 ≤ evalFactoredExpSumInt primalApprox_dim16_1761_1000 t :=
    (cover_segment_chain primal_dim16_1761_1000_seg_0
      (cover_segment_chain primal_dim16_1761_1000_seg_1
        (cover_segment_chain primal_dim16_1761_1000_seg_2
          (cover_segment_chain primal_dim16_1761_1000_seg_3
            (cover_segment_chain primal_dim16_1761_1000_seg_4
              (cover_segment_chain primal_dim16_1761_1000_seg_5
                (fun s hs => checkFactoredTailInt_sound primal_dim16_1761_1000_tail hs))))))) t ht
  have hS : (0 : ℝ) ≤ (primalScale_dim16_1761_1000 : ℝ) := by
    exact_mod_cast (by decide : (0 : Int) ≤ primalScale_dim16_1761_1000)
  have hle := evalFactoredExpSumInt_scaled_le primalScale_dim16_1761_1000
    primalApprox_dim16_1761_1000 primalFactoredInt_dim16_1761_1000 primalApprox_scaled_le t
  exact le_trans (mul_nonneg hS happrox) hle

private theorem dual_dim16_1761_1000_halfline :
    ∀ t : ℝ, fracVal ((0 : Int), (1 : Int)) ≤ t → 0 ≤ evalFactoredExpSumInt dualFactoredInt_dim16_1761_1000 t := by
  intro t ht
  have happrox : 0 ≤ evalFactoredExpSumInt dualApprox_dim16_1761_1000 t :=
    (cover_segment_chain dual_dim16_1761_1000_seg_0
      (cover_segment_chain dual_dim16_1761_1000_seg_1
        (cover_segment_chain dual_dim16_1761_1000_seg_2
          (cover_segment_chain dual_dim16_1761_1000_seg_3
            (cover_segment_chain dual_dim16_1761_1000_seg_4
              (cover_segment_chain dual_dim16_1761_1000_seg_5
                (fun s hs => checkFactoredTailInt_sound dual_dim16_1761_1000_tail hs))))))) t ht
  have hS : (0 : ℝ) ≤ (dualScale_dim16_1761_1000 : ℝ) := by
    exact_mod_cast (by decide : (0 : Int) ≤ dualScale_dim16_1761_1000)
  have hle := evalFactoredExpSumInt_scaled_le dualScale_dim16_1761_1000
    dualApprox_dim16_1761_1000 dualFactoredInt_dim16_1761_1000 dualApprox_scaled_le t
  exact le_trans (mul_nonneg hS happrox) hle

def cert_dim16_1761_1000 : GaussianHermiteCert 16 1761 1000 :=
  mkGaussianHermiteCertBatched alg_ok_dim16_1761_1000 primal_dim16_1761_1000_halfline dual_dim16_1761_1000_halfline

theorem exists_short_vector_dim16_1761_1000 (B : Matrix (Fin 16) (Fin 16) ℝ) (hdet : B.det ≠ 0) :
    ∃ c : Fin 16 → ℤ, c ≠ 0 ∧
      vecSqNorm (B.mulVec fun j => (c j : ℝ)) ≤
        ((1761 : ℝ) / (1000 : ℝ)) ^ 2 * |B.det| ^ ((2 : ℝ) / (16 : ℝ)) :=
  exists_short_vector_of_cert (by decide) (by decide) (by decide) cert_dim16_1761_1000 B hdet

end HermiteSVP.CohnElkies.Certs
