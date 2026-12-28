import Submission.W6.W6MathBase

/-!
# Parallel Leaf: Wave-9 v4 (`TOP158`) + `K = 367` CE-128 All-`k <= 128` Hermite Multiplier (`beta = 128`, `T = 2`, `gamma = 3951716/1000000`)

Depends ONLY on `W6MathBase` (zero Farkas / execution / coroutine deps!), so it compiles at `t = 0`
in parallel with Farkas shards, `W6Exec*`, and `W6Coroutine*`.
-/

set_option autoImplicit false
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.HermiteDim128

open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase

private theorem gs_hermite_sq_bound_local {n β T gammaNum gammaDen : Nat}
    (hβ2 : 2 ≤ β) (hβ160 : β ≤ 160) (_hden : 0 < gammaDen)
    (hchk : expMulCheckNat 1 ((gsIterUQ24 n β T).getD 1 0) D24 (gammaNum * gammaNum) (gammaDen * gammaDen) = true) :
    ∀ k, 2 ≤ k → k ≤ n →
      Real.exp (((gsIterUQ24 k β T).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
  intro k hk hkn
  have hmono : (gsIterUQ24 k β T).getD 1 0 ≤ (gsIterUQ24 n β T).getD 1 0 :=
    gsIterUQ24_mono_k hk hkn hβ2 hβ160 1 (by omega)
  have hexp_le : Real.exp (((gsIterUQ24 k β T).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
      Real.exp (((gsIterUQ24 n β T).getD 1 0 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hmono) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound hchk).2.2
  simp only [Nat.cast_one, one_mul, Nat.cast_mul] at hmain
  have hsq : ((gammaNum : ℝ) * (gammaNum : ℝ)) / ((gammaDen : ℝ) * (gammaDen : ℝ)) =
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by ring
  rw [hsq] at hmain
  exact hexp_le.trans hmain

theorem hermite_dim128_all_k :
    ∀ k, 2 ≤ k → k ≤ 128 →
      Real.exp (((gsIterUQ24 k 128 2).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((3951716 : ℝ) / (1000000 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound_local (by decide) (by decide) (by decide) (by decide)

end HermiteSVP.W6.HermiteDim128
