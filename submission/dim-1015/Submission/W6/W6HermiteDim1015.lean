import Submission.W6.W8Poly180

/-!
# Parallel Leaf: Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 66`) All-`k <= 1015` Hermite Multiplier (`gamma = 91418449/10000`)

Depends ONLY on `W8Poly180` (zero Bellman/execution/coroutine deps!), compiling in parallel at `t = 0`.
-/

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.HermiteDim1015

open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W8.Poly180

private theorem gs_hermite_sq_bound_local {n β T gammaNum gammaDen : Nat}
    (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180) (_hden : 0 < gammaDen)
    (hchk : expMulCheckNat 1 ((gsIterUQ24_180 n β T).getD 1 0) D24 (gammaNum * gammaNum) (gammaDen * gammaDen) = true) :
    ∀ k, 2 ≤ k → k ≤ n →
      Real.exp (((gsIterUQ24_180 k β T).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
  intro k hk hkn
  have hmono : (gsIterUQ24_180 k β T).getD 1 0 ≤ (gsIterUQ24_180 n β T).getD 1 0 :=
    gsIterUQ24_180_mono_k hk hkn hβ2 hβ180 1 (by omega)
  have hexp_le : Real.exp (((gsIterUQ24_180 k β T).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
      Real.exp (((gsIterUQ24_180 n β T).getD 1 0 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hmono) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound hchk).2.2
  simp only [Nat.cast_one, one_mul, Nat.cast_mul] at hmain
  have hsq : ((gammaNum : ℝ) * (gammaNum : ℝ)) / ((gammaDen : ℝ) * (gammaDen : ℝ)) =
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by ring
  rw [hsq] at hmain
  exact hexp_le.trans hmain

theorem hermite_dim1015_all_k :
    ∀ k, 2 ≤ k → k ≤ 1015 →
      Real.exp (((gsIterUQ24_180 k 168 66).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((91418449 : ℝ) / (10000 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound_local (by decide) (by decide) (by decide) (by decide +kernel)

end HermiteSVP.W6.HermiteDim1015
