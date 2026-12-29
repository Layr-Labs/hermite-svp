import Submission.Math.SuperlatticeStep1

/-!
# Last-Row Superlattice Generator `zOfPsi` Markov & Anti-Concentration (`FullProgramProbSuper`)

Pure-math Step-1 superlattice lemmas for `z(ψ) = (ψ_0, ..., ψ_{m-2}, 1)` (`#282`):
1. `pow_1251_1250_le_10`, `anticonc_dim_r1251_le_1e17`, `step1_abort_r0_sq_le` (`r_min = 1251/10000`).
2. `zOfPsi`, `card_zOfPsi_le_of_scale_inv`, `superlattice_anticoncentration_zOfPsi`.
3. `card_orth_zOfPsi_le`, `superlattice_dual_markov_zOfPsi` (zero `1/p` loss!).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators
open Matrix Submission.Math.ProthPrimes Submission.Math.SuperlatticeStep1 Submission.Math.GaussianPoisson

-- Section 1: Step-1 Abort Anti-Concentration (`r_min = 1251 / 10000`)
-- =====================================================================

/-- Exact ratio bound `(1251 / 1250)^k ≤ 10` for all `k ≤ 65` (in fact `≤ 1.0534`). -/
theorem pow_1251_1250_le_10 {k : Nat} (hk : k ≤ 65) :
    ((1251 : ℝ) / 1250) ^ k ≤ 10 := by
  have h1 : ((1251 : ℝ) / 1250) ^ k ≤ ((1251 : ℝ) / 1250) ^ 65 :=
    pow_le_pow_right₀ (by norm_num) hk
  have h2 : ((1251 : ℝ) / 1250) ^ 2 ≤ 1002 / 1000 := by norm_num
  have h4 : ((1251 : ℝ) / 1250) ^ 4 ≤ 1005 / 1000 := by
    rw [show ((1251 : ℝ) / 1250) ^ 4 = (((1251 : ℝ) / 1250) ^ 2) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h2 2).trans (by norm_num)
  have h8 : ((1251 : ℝ) / 1250) ^ 8 ≤ 1011 / 1000 := by
    rw [show ((1251 : ℝ) / 1250) ^ 8 = (((1251 : ℝ) / 1250) ^ 4) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h4 2).trans (by norm_num)
  have h16 : ((1251 : ℝ) / 1250) ^ 16 ≤ 1023 / 1000 := by
    rw [show ((1251 : ℝ) / 1250) ^ 16 = (((1251 : ℝ) / 1250) ^ 8) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h8 2).trans (by norm_num)
  have h32 : ((1251 : ℝ) / 1250) ^ 32 ≤ 1050 / 1000 := by
    rw [show ((1251 : ℝ) / 1250) ^ 32 = (((1251 : ℝ) / 1250) ^ 16) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h16 2).trans (by norm_num)
  have h64 : ((1251 : ℝ) / 1250) ^ 64 ≤ 1110 / 1000 := by
    rw [show ((1251 : ℝ) / 1250) ^ 64 = (((1251 : ℝ) / 1250) ^ 32) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h32 2).trans (by norm_num)
  have h65 : ((1251 : ℝ) / 1250) ^ 65 ≤ 10 := by
    rw [pow_succ]; exact (mul_le_mul_of_nonneg_right h64 (by positivity)).trans (by norm_num)
  exact h1.trans h65

/-- Certified 26-dimension (`40 ≤ k ≤ 65`) anti-concentration bound at `r_min = 1251/10000`,
covering `FullStep1Bridge.lean:697`'s `detSqFp32 + 1` and `2^{-192}` FP error margin (`≤ 10^{-17}`). -/
theorem anticonc_dim_r1251_le_1e17 {k p : Nat} (h40 : 40 ≤ k) (h65 : k ≤ 65)
    (hp_lo : 257 ≤ p) (hp_hi : p ≤ 2 ^ (dimEntry k).pLog2H) :
    let e := dimEntry k
    let s : ℝ := ((1251 : ℝ) / 10000) * Real.sqrt (2 * Real.pi / (k : ℝ))
    (p : ℝ) * (1 + ((e.bNum : ℝ) / 10000) / ((p : ℝ) * s)) ^ k *
      (Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * ((1251 : ℝ) / 10000)) ^ k ≤
      (10 : ℝ) ^ (-17 : ℤ) := by
  intro e s
  have h18 := anticonc_dim_le_1e18 h40 h65 hp_lo hp_hi
  dsimp only at h18
  set s0 : ℝ := (1 / 8 : ℝ) * Real.sqrt (2 * Real.pi / (k : ℝ))
  have hs0_pos : 0 < s0 := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hs_ge : s0 ≤ s := by
    dsimp only [s0, s]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hfac1 : 1 + ((e.bNum : ℝ) / 10000) / ((p : ℝ) * s) ≤
      1 + ((e.bNum : ℝ) / 10000) / ((p : ℝ) * s0) := by
    refine add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (mul_pos hp_pos hs0_pos) ?_)
    exact mul_le_mul_of_nonneg_left hs_ge hp_pos.le
  have hfac2 : (Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * ((1251 : ℝ) / 10000)) ^ k =
      ((1251 : ℝ) / 1250) ^ k *
      (Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * (1 / 8 : ℝ)) ^ k := by
    rw [← mul_pow]; congr 1; ring
  rw [hfac2]
  have hstep1 : (p : ℝ) * (1 + ((e.bNum : ℝ) / 10000) / ((p : ℝ) * s)) ^ k *
      (((1251 : ℝ) / 1250) ^ k * (Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * (1 / 8 : ℝ)) ^ k) ≤
      ((1251 : ℝ) / 1250) ^ k *
      ((p : ℝ) * (1 + ((e.bNum : ℝ) / 10000) / ((p : ℝ) * s0)) ^ k *
        (Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * (1 / 8 : ℝ)) ^ k) := by
    have hpow := pow_le_pow_left₀ (by positivity) hfac1 k
    have hmul := mul_le_mul_of_nonneg_left hpow hp_pos.le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ ((1251 : ℝ) / 1250) ^ k *
      (Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * (1 / 8 : ℝ)) ^ k)
    linarith only [hmul2]
  refine hstep1.trans ((mul_le_mul (pow_1251_1250_le_10 h65) h18 (by positivity) (by norm_num)).trans ?_)
  norm_num

/-- Direct `FullStep1Bridge.lean:697` abort implication: `r_0^2 ≤ (1251 / 10000)^2`! -/
theorem step1_abort_r0_sq_le {det2m gs0 : ℝ} {eVal detSqFp32 sp D0 : Nat}
    (hdet2m : 0 < det2m) (hePos : 0 < eVal) (hgs0 : 0 < gs0)
    (hdet_ub : (detSqFp32 : ℝ) ≤ (10001 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32)
    (hdet_lo : 2 ^ 32 ≤ detSqFp32)
    (hD0_lo : (1 - (2 : ℝ) ^ (-192 : ℤ)) * (gs0 / (2 : ℝ) ^ (2 * sp)) ≤ (D0 : ℝ) / (2 : ℝ) ^ 384)
    (habort : D0 ≤ ((eVal * eVal * (detSqFp32 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)) :
    gs0 / ((eVal : ℝ) ^ 2 * det2m) ≤ ((1251 : ℝ) / 10000) ^ 2 := by
  have h2sp_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * sp) := by positivity
  have h2384_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have h232_pos : (0 : ℝ) < (2 : ℝ) ^ 32 := by positivity
  have hnat_mul : D0 * 2 ^ (2 * sp + 38) ≤ eVal * eVal * (detSqFp32 + 1) * 2 ^ 384 := by
    calc D0 * 2 ^ (2 * sp + 38)
        ≤ (((eVal * eVal * (detSqFp32 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)) * 2 ^ (2 * sp + 38) :=
          Nat.mul_le_mul_right _ habort
      _ ≤ (eVal * eVal * (detSqFp32 + 1)) * 2 ^ 384 := Nat.div_mul_le_self _ _
  have hR_mul : (D0 : ℝ) * (2 : ℝ) ^ (2 * sp + 38) ≤
      (eVal : ℝ) ^ 2 * ((detSqFp32 : ℝ) + 1) * (2 : ℝ) ^ 384 := by
    have : ((D0 * 2 ^ (2 * sp + 38) : Nat) : ℝ) ≤ ((eVal * eVal * (detSqFp32 + 1) * 2 ^ 384 : Nat) : ℝ) := by
      exact_mod_cast hnat_mul
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, sq] using this
  have hdiv : ((D0 : ℝ) / (2 : ℝ) ^ 384) * (2 : ℝ) ^ (2 * sp + 38) ≤
      (eVal : ℝ) ^ 2 * ((detSqFp32 : ℝ) + 1) := by
    have h1 := div_le_div_of_nonneg_right hR_mul h2384_pos.le
    rw [show (eVal : ℝ) ^ 2 * ((detSqFp32 : ℝ) + 1) * (2 : ℝ) ^ 384 / (2 : ℝ) ^ 384 =
        (eVal : ℝ) ^ 2 * ((detSqFp32 : ℝ) + 1) by field_simp [h2384_pos.ne'],
        mul_div_right_comm] at h1
    exact h1
  have hpow : (2 : ℝ) ^ (2 * sp + 38) = (2 : ℝ) ^ (2 * sp) * (64 * (2 : ℝ) ^ 32) := by
    rw [pow_add, show (2 : ℝ) ^ 38 = 64 * (2 : ℝ) ^ 32 by
      rw [show (38 : Nat) = 6 + 32 by decide, pow_add]; norm_num]
  have hlo_mul := mul_le_mul_of_nonneg_right hD0_lo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * sp + 38))
  have hsimp : (1 - (2 : ℝ) ^ (-192 : ℤ)) * (gs0 / (2 : ℝ) ^ (2 * sp)) * (2 : ℝ) ^ (2 * sp + 38) =
      (1 - (2 : ℝ) ^ (-192 : ℤ)) * gs0 * 64 * (2 : ℝ) ^ 32 := by
    rw [hpow]; field_simp [h2sp_pos.ne']
  rw [hsimp] at hlo_mul
  have hchain : (1 - (2 : ℝ) ^ (-192 : ℤ)) * gs0 * 64 * (2 : ℝ) ^ 32 ≤
      (eVal : ℝ) ^ 2 * ((detSqFp32 : ℝ) + 1) := hlo_mul.trans hdiv
  have hdet_p1 : (detSqFp32 : ℝ) + 1 ≤ (10003 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32 := by
    have h1 : (1 : ℝ) ≤ (1 / 10000 : ℝ) * (detSqFp32 : ℝ) := by
      have : ((2 ^ 32 : Nat) : ℝ) ≤ (detSqFp32 : ℝ) := by exact_mod_cast hdet_lo
      have h232 : (10000 : ℝ) ≤ ((2 ^ 32 : Nat) : ℝ) := by norm_num
      linarith only [this, h232]
    have h2 : (detSqFp32 : ℝ) + 1 ≤ (10001 / 10000 : ℝ) * (detSqFp32 : ℝ) := by linarith only [h1]
    have h3 := mul_le_mul_of_nonneg_left hdet_ub (by norm_num : (0 : ℝ) ≤ 10001 / 10000)
    have h4 : (10001 / 10000 : ℝ) * ((10001 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32) ≤
        (10003 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32 := by
      have h10 : (10001 / 10000 : ℝ) * (10001 / 10000 : ℝ) ≤ 10003 / 10000 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right h10 (mul_pos hdet2m h232_pos).le
      calc (10001 / 10000 : ℝ) * ((10001 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32)
          = ((10001 / 10000 : ℝ) * (10001 / 10000 : ℝ)) * (det2m * (2 : ℝ) ^ 32) := by ring
        _ ≤ (10003 / 10000 : ℝ) * (det2m * (2 : ℝ) ^ 32) := hmul
        _ = (10003 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32 := by ring
    linarith only [h2, h3, h4]
  have hrhs := mul_le_mul_of_nonneg_left hdet_p1 (by positivity : (0 : ℝ) ≤ (eVal : ℝ) ^ 2)
  have hcomb : (1 - (2 : ℝ) ^ (-192 : ℤ)) * 64 * gs0 * (2 : ℝ) ^ 32 ≤
      (10003 / 10000 : ℝ) * ((eVal : ℝ) ^ 2 * det2m) * (2 : ℝ) ^ 32 := by
    have hlhs' : (1 - (2 : ℝ) ^ (-192 : ℤ)) * 64 * gs0 * (2 : ℝ) ^ 32 =
        (1 - (2 : ℝ) ^ (-192 : ℤ)) * gs0 * 64 * (2 : ℝ) ^ 32 := by ring
    have hrhs' : (eVal : ℝ) ^ 2 * ((10003 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32) =
        (10003 / 10000 : ℝ) * ((eVal : ℝ) ^ 2 * det2m) * (2 : ℝ) ^ 32 := by ring
    rw [hlhs']; rw [hrhs'] at hrhs; exact hchain.trans hrhs
  have hcancel : (1 - (2 : ℝ) ^ (-192 : ℤ)) * 64 * gs0 ≤
      (10003 / 10000 : ℝ) * ((eVal : ℝ) ^ 2 * det2m) :=
    le_of_mul_le_mul_right hcomb h232_pos
  have h192 : (2 : ℝ) ^ (-192 : ℤ) ≤ 1 / 10 ^ 6 := by
    rw [_root_.zpow_neg, show ((2 : ℝ) ^ (192 : ℤ)) = (2 : ℝ) ^ (192 : Nat) from rfl, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num : (10 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 20)
      (pow_le_pow_right₀ (by norm_num) (by decide : 20 ≤ 192)))
  have h64 : (10003 / 10000 : ℝ) ≤ ((1251 : ℝ) / 10000) ^ 2 * (64 * (1 - (2 : ℝ) ^ (-192 : ℤ))) := by
    nlinarith only [h192]
  have hpos_den : 0 < (eVal : ℝ) ^ 2 * det2m := by positivity
  rw [div_le_iff₀ hpos_den]
  have hcoef : (10003 / 10000 : ℝ) * ((eVal : ℝ) ^ 2 * det2m) ≤
      ((1251 : ℝ) / 10000) ^ 2 * ((1 - (2 : ℝ) ^ (-192 : ℤ)) * 64 * ((eVal : ℝ) ^ 2 * det2m)) := by
    have := mul_le_mul_of_nonneg_right h64 hpos_den.le
    linarith only [this]
  have hlin : (1 - (2 : ℝ) ^ (-192 : ℤ)) * 64 * gs0 ≤
      ((1251 : ℝ) / 10000) ^ 2 * ((1 - (2 : ℝ) ^ (-192 : ℤ)) * 64 * ((eVal : ℝ) ^ 2 * det2m)) :=
    hcancel.trans hcoef
  have hpos64 : 0 < (1 - (2 : ℝ) ^ (-192 : ℤ)) * 64 := by
    have h192_lt1 : (2 : ℝ) ^ (-192 : ℤ) < 1 := h192.trans_lt (by norm_num)
    linarith only [h192_lt1]
  have hfin : (1 - (2 : ℝ) ^ (-192 : ℤ)) * 64 * gs0 ≤
      (1 - (2 : ℝ) ^ (-192 : ℤ)) * 64 * (((1251 : ℝ) / 10000) ^ 2 * ((eVal : ℝ) ^ 2 * det2m)) := by
    linarith only [hlin]
  exact le_of_mul_le_mul_left hfin hpos64

-- =====================================================================
-- Section 1b: Last-Row Superlattice Generator `zOfPsi` Markov & Anti-Concentration
-- =====================================================================

/-- Last-row superlattice generator `z(ψ) = (ψ_0, ..., ψ_{m-2}, 1)` used by
`injectSuperRowLastCode` in Step 1 (`#282`). -/
def zOfPsi {p m : Nat} (ψ : Fin m → ZMod p) : Fin m → ZMod p :=
  fun i => if i.val + 1 = m then 1 else ψ i

/-- Projective transfer from uniform `z ∈ (ZMod p)^m \ {0}` to `zOfPsi ψ`:
for any scale-invariant predicate `P`,
`(p - 1) * #{ψ ≠ 0 | P (zOfPsi ψ)} ≤ p * #{z ≠ 0 | P z}`. -/
theorem card_zOfPsi_le_of_scale_inv {p m : Nat} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (P : (Fin m → ZMod p) → Prop) [DecidablePred P]
    (hscale : ∀ c : ZMod p, c ≠ 0 → ∀ z, P (c • z) ↔ P z) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (p - 1) * ((nonzeroZMod p m).filter fun ψ => P (zOfPsi ψ)).card ≤
      p * ((nonzeroZMod p m).filter P).card := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  have hlast_eq : lastIdx.val + 1 = m := by dsimp only [lastIdx]; omega
  let A : Finset (Fin m → ZMod p) := Finset.univ.filter fun z => z lastIdx = 1 ∧ P z
  have hS1_le : ((nonzeroZMod p m).filter fun ψ => P (zOfPsi ψ)).card ≤ p * A.card := by
    let f : (Fin m → ZMod p) → (Fin m → ZMod p) × ZMod p := fun ψ => (zOfPsi ψ, ψ lastIdx)
    have hcard_le : ((nonzeroZMod p m).filter fun ψ => P (zOfPsi ψ)).card ≤
        (A ×ˢ (Finset.univ : Finset (ZMod p))).card := by
      refine Finset.card_le_card_of_injOn f (fun ψ hψ => ?_) (fun ψ1 _ ψ2 _ hEq => ?_)
      · have hP : P (zOfPsi ψ) := (Finset.mem_filter.mp hψ).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hP⟩, Finset.mem_univ _⟩
        dsimp only [f, zOfPsi]; rw [ite_eq_left hlast_eq]
      · have hz := congrArg Prod.fst hEq
        have ht := congrArg Prod.snd hEq
        funext i
        by_cases hi : i.val + 1 = m
        · have hi_eq : i = lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
          rw [hi_eq]; exact ht
        · have hzi := congrFun hz i
          dsimp only [f, zOfPsi] at hzi
          rwa [ite_eq_right hi, ite_eq_right hi] at hzi
    rw [Finset.card_product, Finset.card_univ, ZMod.card p, Nat.mul_comm] at hcard_le
    exact hcard_le
  have hS2_ge : (p - 1) * A.card ≤ ((nonzeroZMod p m).filter P).card := by
    let U : Finset (ZMod p) := Finset.univ.erase 0
    let g : ZMod p × (Fin m → ZMod p) → (Fin m → ZMod p) := fun x => x.1 • x.2
    have hcard_le : (U ×ˢ A).card ≤ ((nonzeroZMod p m).filter P).card := by
      refine Finset.card_le_card_of_injOn g (fun x hx => ?_) (fun x1 hx1 x2 hx2 hEq => ?_)
      · rcases Finset.mem_product.mp hx with ⟨hc, hz⟩
        have hc0 : x.1 ≠ 0 := (Finset.mem_erase.mp hc).1
        have hz1 : x.2 lastIdx = 1 := (Finset.mem_filter.mp hz).2.1
        have hzP : P x.2 := (Finset.mem_filter.mp hz).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (hscale x.1 hc0 x.2).mpr hzP⟩
        intro h0
        have hlast := congrFun h0 lastIdx
        simp only [g, Pi.smul_apply, smul_eq_mul, hz1, mul_one, Pi.zero_apply] at hlast
        exact hc0 hlast
      · rcases Finset.mem_product.mp hx1 with ⟨hc1, hz1⟩
        rcases Finset.mem_product.mp hx2 with ⟨hc2, hz2⟩
        have hc1_0 : x1.1 ≠ 0 := (Finset.mem_erase.mp hc1).1
        have hz1_1 : x1.2 lastIdx = 1 := (Finset.mem_filter.mp hz1).2.1
        have hz2_1 : x2.2 lastIdx = 1 := (Finset.mem_filter.mp hz2).2.1
        have hclast := congrFun hEq lastIdx
        simp only [g, Pi.smul_apply, smul_eq_mul, hz1_1, hz2_1, mul_one] at hclast
        have hzEq : x1.2 = x2.2 := by
          funext i
          have hi := congrFun hEq i
          simp only [g, Pi.smul_apply, smul_eq_mul, hclast] at hi
          exact mul_left_cancel₀ (hclast ▸ hc1_0) hi
        exact Prod.ext hclast hzEq
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p] at hcard_le
    exact hcard_le
  calc (p - 1) * ((nonzeroZMod p m).filter fun ψ => P (zOfPsi ψ)).card
      ≤ (p - 1) * (p * A.card) := Nat.mul_le_mul_left _ hS1_le
    _ = p * ((p - 1) * A.card) := by ring
    _ ≤ p * ((nonzeroZMod p m).filter P).card := Nat.mul_le_mul_left _ hS2_ge

open scoped Classical in
/-- Primal anti-concentration for the last-row superlattice generator `zOfPsi ψ` (`#282`):
inherits `SuperlatticeStep1.superlattice_anticoncentration` with at most a `p / (p - 1)` factor. -/
theorem superlattice_anticoncentration_zOfPsi {p m : Nat} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0) {r_min : ℝ} (hr : 0 < r_min) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    let s : ℝ := r_min * Real.sqrt (2 * Real.pi / (m : ℝ))
    (((nonzeroZMod p m).filter fun ψ =>
        ∃ y : Fin m → ℤ, primalSuperlatticeMem p (zOfPsi ψ) y ∧
          vecSqNorm (((1 : ℝ) / (p : ℝ)) • (B.mulVec (liftZ y))) ≤ r_min ^ 2).card : ℝ) /
        ((p ^ m - 1 : ℕ) : ℝ) ≤
      ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
        (((p : ℝ) / |B.det|) * latticeGaussianMass (B⁻¹)ᵀ (1 / ((p : ℝ) * s)) 0 *
          (Real.sqrt (2 * Real.pi * Real.exp 1 / (m : ℝ)) * r_min) ^ m) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  intro s
  classical
  let P : (Fin m → ZMod p) → Prop := fun z =>
    ∃ y : Fin m → ℤ, primalSuperlatticeMem p z y ∧
      vecSqNorm (((1 : ℝ) / (p : ℝ)) • (B.mulVec (liftZ y))) ≤ r_min ^ 2
  have hscale : ∀ c : ZMod p, c ≠ 0 → ∀ z, P (c • z) ↔ P z := fun c hc z => by
    constructor
    · rintro ⟨y, ⟨t, ht0, hyt⟩, hnorm⟩
      refine ⟨y, ⟨t * c, mul_ne_zero ht0 hc, ?_⟩, hnorm⟩
      funext i; have hi := congrFun hyt i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢; rw [hi]; ring
    · rintro ⟨y, ⟨t, ht0, hyt⟩, hnorm⟩
      refine ⟨y, ⟨t * c⁻¹, mul_ne_zero ht0 (inv_ne_zero hc), ?_⟩, hnorm⟩
      funext i; have hi := congrFun hyt i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [hi]; calc t * z i = t * (1 * z i) := by ring
        _ = t * ((c⁻¹ * c) * z i) := by rw [inv_mul_cancel₀ hc]
        _ = t * c⁻¹ * (c * z i) := by ring
  have hcard := card_zOfPsi_le_of_scale_inv hp hm P hscale
  have hcardR : (((p - 1 : Nat) : ℝ) * (((nonzeroZMod p m).filter fun ψ => P (zOfPsi ψ)).card : ℝ)) ≤
      (p : ℝ) * (((nonzeroZMod p m).filter P).card : ℝ) := by exact_mod_cast hcard
  have hpm1_pos : (0 : ℝ) < ((p - 1 : Nat) : ℝ) := by
    have := hp.two_le; exact_mod_cast (show 0 < p - 1 by omega)
  have hden_pos : (0 : ℝ) < ((p ^ m - 1 : Nat) : ℝ) := by
    have h2 : 2 ≤ p ^ m := le_trans hp.two_le (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm)
    exact_mod_cast (show 0 < p ^ m - 1 by omega)
  have hratio : (((nonzeroZMod p m).filter fun ψ => P (zOfPsi ψ)).card : ℝ) / ((p ^ m - 1 : Nat) : ℝ) ≤
      ((p : ℝ) / ((p - 1 : Nat) : ℝ)) * ((((nonzeroZMod p m).filter P).card : ℝ) / ((p ^ m - 1 : Nat) : ℝ)) := by
    rw [div_le_iff₀ hden_pos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    have h1 := (le_div_iff₀' hpm1_pos).mpr hcardR
    have h2 := mul_le_mul_of_nonneg_right h1 hden_pos.le
    calc (((nonzeroZMod p m).filter fun ψ => P (zOfPsi ψ)).card : ℝ) * ((p ^ m - 1 : Nat) : ℝ)
        ≤ (p : ℝ) * (((nonzeroZMod p m).filter P).card : ℝ) / ((p - 1 : Nat) : ℝ) * ((p ^ m - 1 : Nat) : ℝ) := h2
      _ = (p : ℝ) / ((p - 1 : Nat) : ℝ) * (((nonzeroZMod p m).filter P).card : ℝ) * ((p ^ m - 1 : Nat) : ℝ) := by
          ring
  exact hratio.trans (mul_le_mul_of_nonneg_left (superlattice_anticoncentration hp hm B hdet hr) (by positivity))

/-- Exact hyperplane upper bound for `zOfPsi ψ` (`#282`):
for any prime `p`, `1 ≤ m`, and `u ≠ 0` in `(ZMod p)^m`,
`#{ψ ≠ 0 | ⟨u, zOfPsi ψ⟩ = 0} ≤ p^(m - 1)`. -/
theorem card_orth_zOfPsi_le {p m : Nat} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (u : Fin m → ZMod p) (hu : u ≠ 0) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    ((nonzeroZMod p m).filter fun ψ => (∑ i : Fin m, u i * zOfPsi ψ i) = 0).card ≤ p ^ (m - 1) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hex : ∃ i0 : Fin m, i0.val + 1 < m ∧ u i0 ≠ 0
  · obtain ⟨i0, hi0_lt, hi0_ne⟩ := hex
    let proj : (Fin m → ZMod p) → ({i : Fin m // i ≠ i0} → ZMod p) := fun ψ j => ψ j.val
    have hle : ((nonzeroZMod p m).filter fun ψ => (∑ i : Fin m, u i * zOfPsi ψ i) = 0).card ≤
        (Finset.univ : Finset ({i : Fin m // i ≠ i0} → ZMod p)).card := by
      refine Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) fun ψ1 h1 ψ2 h2 hEq => ?_
      have hs1 : (∑ i : Fin m, u i * zOfPsi ψ1 i) = 0 := (Finset.mem_filter.mp h1).2
      have hs2 : (∑ i : Fin m, u i * zOfPsi ψ2 i) = 0 := (Finset.mem_filter.mp h2).2
      have hrest : ∀ i ∈ Finset.univ.erase i0, u i * zOfPsi ψ1 i = u i * zOfPsi ψ2 i := fun i hi => by
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        congr 1; dsimp only [zOfPsi]
        split_ifs with hlast
        · rfl
        · exact congrFun hEq ⟨i, hne⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hs1 hs2
      have hsum_eq : (∑ i ∈ Finset.univ.erase i0, u i * zOfPsi ψ1 i) =
          ∑ i ∈ Finset.univ.erase i0, u i * zOfPsi ψ2 i := Finset.sum_congr rfl hrest
      have hu_eq : u i0 * zOfPsi ψ1 i0 = u i0 * zOfPsi ψ2 i0 := by
        rw [hsum_eq] at hs1
        exact add_right_cancel (hs1.trans hs2.symm)
      have hz_eq : zOfPsi ψ1 i0 = zOfPsi ψ2 i0 := mul_left_cancel₀ hi0_ne hu_eq
      dsimp only [zOfPsi] at hz_eq
      rw [ite_eq_right (by omega : ¬(i0.val + 1 = m)), ite_eq_right (by omega : ¬(i0.val + 1 = m))] at hz_eq
      funext i
      by_cases hi : i = i0
      · rw [hi]; exact hz_eq
      · exact congrFun hEq ⟨i, hi⟩
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card p, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique] at hle
    exact hle
  · have hzero : ∀ i : Fin m, i.val + 1 < m → u i = 0 := by
      intro i hi; by_contra hne; exact hex ⟨i, hi, hne⟩
    let lastIdx : Fin m := ⟨m - 1, by omega⟩
    have hlast_ne : u lastIdx ≠ 0 := by
      intro h0; apply hu; funext i
      by_cases hi : i.val + 1 < m
      · exact hzero i hi
      · have heq : i = lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
        rw [heq]; exact h0
    have hempty : ((nonzeroZMod p m).filter fun ψ => (∑ i : Fin m, u i * zOfPsi ψ i) = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ψ _ hsum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)] at hsum
      have hrest0 : (∑ i ∈ Finset.univ.erase lastIdx, u i * zOfPsi ψ i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
          have hlt : i.val + 1 < m := by
            by_contra hge
            exact hne (Fin.ext (by dsimp only [lastIdx]; omega))
          rw [hzero i hlt, zero_mul]
      rw [hrest0, add_zero] at hsum
      dsimp only [zOfPsi] at hsum
      rw [ite_eq_left (by dsimp only [lastIdx]; omega), mul_one] at hsum
      exact hlast_ne hsum
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _

/-- Exact dual-smoothing Markov bound for the last-row superlattice generator `zOfPsi ψ` (`#282`),
with ZERO `1/p` loss (only the `p^(m-1)/(p^m - 1)` denominator factor!). -/
theorem superlattice_dual_markov_zOfPsi {p m : Nat} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (f : (Fin m → ℤ) → ℝ) (hf_nn : ∀ w, 0 ≤ f w) (hf_sum : Summable f)
    {e0 δ0 : ℝ} (he0 : 0 < e0)
    (hE : (∑' u : Fin m → ℤ, f (fun i => (p : ℤ) * u i)) +
        (((p ^ (m - 1) : Nat) : ℝ) / ((p ^ m - 1 : Nat) : ℝ)) * (∑' w : Fin m → ℤ, f w) ≤ δ0 * e0) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (((nonzeroZMod p m).filter fun ψ =>
        e0 < ∑' w : Fin m → ℤ, if dualSuperlatticePred p (zOfPsi ψ) w then f w else 0).card : ℝ) /
      ((p ^ m - 1 : Nat) : ℝ) ≤ δ0 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpm_ge : 2 ≤ p ^ m := le_trans hp.two_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm)
  have hden_pos : (0 : ℝ) < ((p ^ m - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < p ^ m - 1 by omega)
  have hsum_ψ : ∀ ψ : Fin m → ZMod p,
      Summable (fun w : Fin m → ℤ => if dualSuperlatticePred p (zOfPsi ψ) w then f w else 0) := fun ψ =>
    Summable.of_nonneg_of_le (fun w => by split_ifs <;> [exact hf_nn w; exact le_rfl])
      (fun w => by split_ifs <;> [exact le_rfl; exact hf_nn w]) hf_sum
  have hswap : (∑ ψ ∈ nonzeroZMod p m,
        ∑' w : Fin m → ℤ, if dualSuperlatticePred p (zOfPsi ψ) w then f w else 0) =
      ∑' w : Fin m → ℤ, (((nonzeroZMod p m).filter fun ψ => dualSuperlatticePred p (zOfPsi ψ) w).card : ℝ) * f w := by
    rw [← Summable.tsum_finsetSum (fun ψ _ => hsum_ψ ψ)]
    refine tsum_congr fun w => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let g1 : (Fin m → ℤ) → ℝ := fun w => if (fun i => (w i : ZMod p)) = 0 then f w else 0
  have hg1_sum : Summable g1 :=
    Summable.of_nonneg_of_le (fun w => by dsimp only [g1]; split_ifs <;> [exact hf_nn w; exact le_rfl])
      (fun w => by dsimp only [g1]; split_ifs <;> [exact le_rfl; exact hf_nn w]) hf_sum
  have hpt_le : ∀ w : Fin m → ℤ,
      (((nonzeroZMod p m).filter fun ψ => dualSuperlatticePred p (zOfPsi ψ) w).card : ℝ) * f w ≤
        ((p ^ m - 1 : Nat) : ℝ) * g1 w + ((p ^ (m - 1) : Nat) : ℝ) * f w := fun w => by
    by_cases h0 : (fun i => (w i : ZMod p)) = 0
    · dsimp only [g1]; rw [ite_eq_left h0]
      have hc : ((nonzeroZMod p m).filter fun ψ => dualSuperlatticePred p (zOfPsi ψ) w).card ≤ p ^ m - 1 :=
        (Finset.card_filter_le _ _).trans (le_of_eq (card_nonzeroZMod (p := p) (k := m)))
      have hcR : (((nonzeroZMod p m).filter fun ψ => dualSuperlatticePred p (zOfPsi ψ) w).card : ℝ) ≤
          ((p ^ m - 1 : Nat) : ℝ) := by exact_mod_cast hc
      have h1 := mul_le_mul_of_nonneg_right hcR (hf_nn w)
      have h2 : 0 ≤ ((p ^ (m - 1) : Nat) : ℝ) * f w := mul_nonneg (Nat.cast_nonneg _) (hf_nn w)
      linarith only [h1, h2]
    · dsimp only [g1]; rw [ite_eq_right h0, mul_zero, zero_add]
      have hc := card_orth_zOfPsi_le hp hm (fun i => (w i : ZMod p)) h0
      have hcR : (((nonzeroZMod p m).filter fun ψ => dualSuperlatticePred p (zOfPsi ψ) w).card : ℝ) ≤
          ((p ^ (m - 1) : Nat) : ℝ) := by exact_mod_cast hc
      exact mul_le_mul_of_nonneg_right hcR (hf_nn w)
  have hsum_lhs : Summable (fun w : Fin m → ℤ =>
      (((nonzeroZMod p m).filter fun ψ => dualSuperlatticePred p (zOfPsi ψ) w).card : ℝ) * f w) :=
    Summable.of_nonneg_of_le (fun w => mul_nonneg (Nat.cast_nonneg _) (hf_nn w)) hpt_le
      ((hg1_sum.mul_left _).add (hf_sum.mul_left _))
  have hg1_eq : (∑' w : Fin m → ℤ, g1 w) = ∑' u : Fin m → ℤ, f (fun i => (p : ℤ) * u i) := by
    let φ : (Fin m → ℤ) → (Fin m → ℤ) := fun u i => (p : ℤ) * u i
    have hφ_inj : Function.Injective φ := fun u1 u2 hEq => funext fun i =>
      mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (congrFun hEq i)
    have hsupp : ∀ w, w ∉ Set.range φ → g1 w = 0 := fun w hw => by
      dsimp only [g1]; rw [ite_eq_right]; intro h0; apply hw
      have hdvd : ∀ i, (p : ℤ) ∣ w i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd (w i) p).mp (congrFun h0 i)
      choose u hu using hdvd
      exact ⟨u, funext fun i => (hu i).symm⟩
    refine tsum_eq_tsum_of_ne_zero_bij (fun x : Function.support (fun u => f (φ u)) => φ x.val)
      (fun _ _ h => Subtype.ext (hφ_inj h)) (fun w hw => ?_) (fun x => ?_)
    · have hmem : w ∈ Set.range φ := by
        by_contra hnr; exact hw (hsupp w hnr)
      rcases hmem with ⟨u, rfl⟩
      have hfu : f (φ u) ≠ 0 := by
        intro h0; apply hw; dsimp only [g1]; split_ifs <;> [exact h0; rfl]
      exact ⟨⟨u, hfu⟩, rfl⟩
    · dsimp only [g1]; rw [ite_eq_left]
      funext i; dsimp only [φ]
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]; rfl
  have hexp : (∑ ψ ∈ nonzeroZMod p m,
        ∑' w : Fin m → ℤ, if dualSuperlatticePred p (zOfPsi ψ) w then f w else 0) / ((p ^ m - 1 : Nat) : ℝ) ≤
      (∑' u : Fin m → ℤ, f (fun i => (p : ℤ) * u i)) +
      (((p ^ (m - 1) : Nat) : ℝ) / ((p ^ m - 1 : Nat) : ℝ)) * (∑' w : Fin m → ℤ, f w) := by
    rw [hswap]
    have hle := hsum_lhs.tsum_le_tsum hpt_le ((hg1_sum.mul_left _).add (hf_sum.mul_left _))
    rw [(hg1_sum.mul_left _).tsum_add (hf_sum.mul_left _), tsum_mul_left, tsum_mul_left, hg1_eq] at hle
    have hdiv := div_le_div_of_nonneg_right hle hden_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hden_pos.ne', mul_div_right_comm] at hdiv
    exact hdiv
  let S := (nonzeroZMod p m).filter fun ψ =>
    e0 < ∑' w : Fin m → ℤ, if dualSuperlatticePred p (zOfPsi ψ) w then f w else 0
  have hS_le : (S.card : ℝ) * e0 ≤
      ∑ ψ ∈ nonzeroZMod p m, ∑' w : Fin m → ℤ, if dualSuperlatticePred p (zOfPsi ψ) w then f w else 0 := by
    calc (S.card : ℝ) * e0
        = ∑ _ψ ∈ S, e0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ψ ∈ S, ∑' w : Fin m → ℤ, if dualSuperlatticePred p (zOfPsi ψ) w then f w else 0 :=
          Finset.sum_le_sum fun ψ hψ => (Finset.mem_filter.mp hψ).2.le
      _ ≤ ∑ ψ ∈ nonzeroZMod p m,
            ∑' w : Fin m → ℤ, if dualSuperlatticePred p (zOfPsi ψ) w then f w else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ψ _ _ =>
            tsum_nonneg fun w => by split_ifs <;> [exact hf_nn w; exact le_rfl]
  have h1 : (S.card : ℝ) * e0 / ((p ^ m - 1 : Nat) : ℝ) ≤ δ0 * e0 :=
    (div_le_div_of_nonneg_right hS_le hden_pos.le).trans (hexp.trans hE)
  rw [mul_div_right_comm] at h1
  exact le_of_mul_le_mul_right h1 he0


end Submission.Tower
