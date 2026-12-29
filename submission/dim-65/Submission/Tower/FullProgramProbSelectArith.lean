import Submission.Tower.FullProgramProbSelect

/-!
# Tight Short-Vector, Free Win A, `uf2` Ceiling & `100k`-Scale Selection Arithmetic (`FullProgramProbSelectArith`)

Supporting arithmetic, short-vector, `uf2` ceiling, and `PrimeTrialSpec` definitions for
`FullProgramProbSelectGrid.lean`:
1. `exists_short_vec_tight_40_63`: per-dim Blichfeldt (`40..60`) + Cohn–Elkies (`61..63`).
2. `rhoSv_div_s0m_anti`: Free Win A (`s ↦ exp(-π R² / s²) / s^m` antitone on `[s_lo, ∞)`).
3. `lamPowUp30` / `uf2Nat100k` (`10^30`-scaled ceiling for `uf2Bound`).
4. `expNeg1000Ub100k` (7-term Taylor), `expo1000Nat`, `miss100kOf` (`100k`-scale).
5. `PrimeTrialSpec`, `evalTower1FifoNatParam_ok_fields`, `single_prime_miss_le_one_hundredth`,
   and `two_prime_miss_le_one_hundredth`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators
open Matrix Real
open Submission.Math.ProthPrimes Submission.Math.GaussianPoisson Submission.Math.TowerDistortion
open Submission.Math.Existence65

-- =====================================================================
-- Section 1: Per-Dim Tight Short-Vector Bound (`40 ≤ m ≤ 63`)
-- =====================================================================

/-- Per-dim squared short-vector upper bound `R_sv(m)^2 * 100000` for `40 ≤ m ≤ 63`:
Blichfeldt for `40..60`, Cohn–Elkies tight for `61..63`. -/
def rsvSq100kTable : List Nat :=
  [ 615601, 627894, 640176, 652447, 664709, 676961, 689203, 701436, 713661, 725877
  , 738085, 750285, 762478, 774663, 786841, 799012, 811176, 823334, 835485, 847630
  , 859770, 826153, 837359, 848560 ]

private def doubleFactG : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 2) * doubleFactG n

private theorem gamma_even_add_two_g (n : Nat) :
    Real.Gamma (((2 * n : Nat) : ℝ) / 2 + 2) = ((n + 1).factorial : ℝ) := by
  have harg : ((2 * n : Nat) : ℝ) / 2 + 2 = ((n + 1 : Nat) : ℝ) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_nat_eq_factorial]

private theorem gamma_odd_add_two_g (n : Nat) :
    Real.Gamma (((2 * n + 1 : Nat) : ℝ) / 2 + 2) =
      (doubleFactG (2 * n + 3) : ℝ) / (2 : ℝ) ^ (n + 2) * Real.sqrt Real.pi := by
  induction n with
  | zero =>
    have harg : ((2 * 0 + 1 : Nat) : ℝ) / 2 + 2 = (1 / 2 : ℝ) + 1 + 1 := by norm_num
    rw [harg, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hdf : doubleFactG 3 = 3 := rfl
    rw [hdf]; push_cast; ring
  | succ n ih =>
    have harg : ((2 * (n + 1) + 1 : Nat) : ℝ) / 2 + 2 = (((2 * n + 1 : Nat) : ℝ) / 2 + 2) + 1 := by
      push_cast; ring
    rw [harg, Real.Gamma_add_one (by positivity), ih]
    have hdf : doubleFactG (2 * (n + 1) + 3) = (2 * n + 5) * doubleFactG (2 * n + 3) := by
      change doubleFactG ((2 * n + 3) + 2) = _; simp only [doubleFactG]
    rw [hdf, pow_succ]; push_cast; ring

private def checkBlicTightOne (idx : Fin 21) : Bool :=
  let k := 40 + idx.val
  let c := rsvSq100kTable.getD idx.val 0
  if k % 2 == 0 then
    let n := k / 2
    decide (2 ^ k * (n + 1).factorial ^ 2 * (10 ^ 7) ^ k * 100000 ^ k ≤ 31415926 ^ k * c ^ k)
  else
    let n := (k - 1) / 2
    decide (doubleFactG (2 * n + 3) ^ 2 * (10 ^ 7) ^ (2 * n) * 100000 ^ k ≤ 8 * 31415926 ^ (2 * n) * c ^ k)

private theorem checkBlicTight_all : ∀ idx : Fin 21, checkBlicTightOne idx = true := by
  intro idx; fin_cases idx <;> decide

private theorem blichfeldt_tight_const_le {m : Nat} (hm40 : 40 ≤ m) (hm60 : m ≤ 60) :
    (2 / Real.pi) * (Real.Gamma ((m : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (m : ℝ)) ≤
      ((rsvSq100kTable.getD (m - 40) 0 : Nat) : ℝ) / 100000 := by
  have hchk := checkBlicTight_all ⟨m - 40, by omega⟩
  set c : Nat := rsvSq100kTable.getD (m - 40) 0
  have hm_eq : 40 + (m - 40) = m := by omega
  have hgam_pos : 0 < Real.Gamma ((m : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpi_lb : (31415926 : ℝ) / 10 ^ 7 < Real.pi := by have := Real.pi_gt_d20; linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpow_le : ((2 / Real.pi) * (Real.Gamma ((m : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (m : ℝ))) ^ m ≤
      ((c : ℝ) / 100000) ^ m := by
    rw [mul_pow, ← Real.rpow_natCast ((Real.Gamma ((m : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (m : ℝ))) m,
        ← Real.rpow_mul hgam_pos.le, div_mul_cancel₀ 2 hm_pos.ne', Real.rpow_two, div_pow,
        div_mul_eq_mul_div, div_le_iff₀ (pow_pos hpi_pos m)]
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · have hmod : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      unfold checkBlicTightOne at hchk
      simp only [hm_eq, hmod, beq_self_eq_true, ↓reduceIte, hdiv, decide_eq_true_eq] at hchk
      rw [gamma_even_add_two_g n]
      have hnatR : ((2 ^ (2 * n) * (n + 1).factorial ^ 2 * (10 ^ 7) ^ (2 * n) * 100000 ^ (2 * n) : Nat) : ℝ) ≤
          ((31415926 ^ (2 * n) * c ^ (2 * n) : Nat) : ℝ) := by exact_mod_cast hchk
      push_cast at hnatR
      have hpi_pow : ((31415926 : ℝ) / 10 ^ 7) ^ (2 * n) ≤ Real.pi ^ (2 * n) :=
        pow_le_pow_left₀ (by norm_num) hpi_lb.le (2 * n)
      have hstep : (2 : ℝ) ^ (2 * n) * ((n + 1).factorial : ℝ) ^ 2 ≤
          ((c : ℝ) / 100000) ^ (2 * n) * ((31415926 : ℝ) / 10 ^ 7) ^ (2 * n) := by
        rw [div_pow, div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
        exact (le_of_eq (by ring)).trans (hnatR.trans (le_of_eq (by ring)))
      exact hstep.trans (mul_le_mul_of_nonneg_left hpi_pow (by positivity))
    · have hbeq : ((2 * n + 1) % 2 == 0) = false := by
        have : (2 * n + 1) % 2 = 1 := by omega
        simp only [this]; decide
      have hdiv : (2 * n + 1 - 1) / 2 = n := by omega
      unfold checkBlicTightOne at hchk
      simp only [hm_eq, hbeq, Bool.false_eq_true, ↓reduceIte, hdiv, decide_eq_true_eq] at hchk
      rw [gamma_odd_add_two_g n, mul_pow, div_pow, Real.sq_sqrt hpi_pos.le]
      have hnatR : ((doubleFactG (2 * n + 3) ^ 2 * (10 ^ 7) ^ (2 * n) * 100000 ^ (2 * n + 1) : Nat) : ℝ) ≤
          ((8 * 31415926 ^ (2 * n) * c ^ (2 * n + 1) : Nat) : ℝ) := by exact_mod_cast hchk
      push_cast at hnatR
      have hpi_pow : ((31415926 : ℝ) / 10 ^ 7) ^ (2 * n) ≤ Real.pi ^ (2 * n) :=
        pow_le_pow_left₀ (by norm_num) hpi_lb.le (2 * n)
      have h4pow : ((2 : ℝ) ^ (n + 2)) ^ 2 = (2 : ℝ) ^ (2 * n + 1) * 8 := by rw [← pow_mul]; ring_nf
      have hstep : (doubleFactG (2 * n + 3) : ℝ) ^ 2 / 8 ≤
          ((c : ℝ) / 100000) ^ (2 * n + 1) * ((31415926 : ℝ) / 10 ^ 7) ^ (2 * n) := by
        rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
        exact (le_of_eq (by ring)).trans (hnatR.trans (le_of_eq (by ring)))
      have hstep2 := hstep.trans (mul_le_mul_of_nonneg_left hpi_pow (by positivity))
      have hsimp : (2 : ℝ) ^ (2 * n + 1) * ((doubleFactG (2 * n + 3) : ℝ) ^ 2 / ((2 : ℝ) ^ (n + 2)) ^ 2 * Real.pi) =
          ((doubleFactG (2 * n + 3) : ℝ) ^ 2 / 8) * Real.pi := by
        rw [h4pow]; field_simp [(by positivity : (2 : ℝ) ^ (2 * n + 1) ≠ 0)]
      rw [hsimp, pow_succ Real.pi (2 * n)]
      exact (mul_le_mul_of_nonneg_right hstep2 hpi_pos.le).trans (le_of_eq (by ring))
  by_contra hgt
  push Not at hgt
  have hstrict := pow_lt_pow_left₀ hgt (by positivity) (show m ≠ 0 by omega)
  linarith only [hpow_le, hstrict]

/-- Tight per-dim short-vector existence for all `40 ≤ m ≤ 63` and unit-determinant `B_norm`. -/
theorem exists_short_vec_tight_40_63 {m : Nat} (hm40 : 40 ≤ m) (hm63 : m ≤ 63)
    (B_norm : Matrix (Fin m) (Fin m) ℝ) (hdet1 : |B_norm.det| = 1) :
    ∃ z : Fin m → ℤ, z ≠ 0 ∧
      vecSqNorm (B_norm.mulVec (liftZ z)) ≤ ((rsvSq100kTable.getD (m - 40) 0 : Nat) : ℝ) / 100000 := by
  have hdet : B_norm.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet1; norm_num at hdet1
  by_cases hm60 : m ≤ 60
  · obtain ⟨c, hc, hle⟩ := HermiteSVP.Blichfeldt.blichfeldt_svp_sq (by omega) B_norm hdet
    rw [hdet1, Real.one_rpow, mul_one] at hle
    exact ⟨c, hc, hle.trans (blichfeldt_tight_const_le hm40 hm60)⟩
  · have hcase : m = 61 ∨ m = 62 ∨ m = 63 := by omega
    rcases hcase with rfl | rfl | rfl
    · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
        HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_61_tight B_norm hdet
      rw [hdet1, Real.one_rpow, mul_one] at hle
      refine ⟨c, hc, hle.trans (le_of_eq ?_)⟩
      have hv : rsvSq100kTable.getD (61 - 40) 0 = 826153 := by decide
      rw [hv]; norm_num
    · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
        HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_62_tight B_norm hdet
      rw [hdet1, Real.one_rpow, mul_one] at hle
      refine ⟨c, hc, hle.trans (le_of_eq ?_)⟩
      have hv : rsvSq100kTable.getD (62 - 40) 0 = 837359 := by decide
      rw [hv]; norm_num
    · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
        HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_63_tight B_norm hdet
      rw [hdet1, Real.one_rpow, mul_one] at hle
      refine ⟨c, hc, hle.trans (le_of_eq ?_)⟩
      have hv : rsvSq100kTable.getD (63 - 40) 0 = 848560 := by decide
      rw [hv]; norm_num

-- =====================================================================
-- Section 2: Free Win A, `uf2` Ceiling (`10^30`), & `100k`-Scale Arithmetic
-- =====================================================================

/-- Free Win A: when `2 π R² ≤ m s_lo²`, `s ↦ exp(-π R² / s²) / s^m` is antitone on `[s_lo, ∞)`. -/
theorem rhoSv_div_s0m_anti {m : Nat} {R2 s_lo s s_hi : ℝ}
    (hsLo : 0 < s_lo) (hcond : 2 * Real.pi * R2 ≤ (m : ℝ) * s_lo ^ 2)
    (hs1 : s_lo ≤ s) (hs2 : s ≤ s_hi) :
    Real.exp (-Real.pi * R2 / s_hi ^ 2) / s_hi ^ m ≤ Real.exp (-Real.pi * R2 / s ^ 2) / s ^ m := by
  let f : ℝ → ℝ := fun x => Real.exp (-Real.pi * R2 / x ^ 2) / x ^ m
  have hderiv : ∀ x ∈ Set.Ici s_lo, HasDerivAt f
      (((2 * Real.pi * R2 - (m : ℝ) * x ^ 2) * Real.exp (-Real.pi * R2 / x ^ 2)) / x ^ (m + 3)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hsLo hx
    have hxne : x ≠ 0 := hxpos.ne'
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 x
    have harg : HasDerivAt (fun y : ℝ => (-Real.pi * R2) / y ^ 2) (2 * Real.pi * R2 / x ^ 3) x := by
      have h := (hasDerivAt_const x (-Real.pi * R2)).div hsq (pow_ne_zero 2 hxne)
      refine h.congr_deriv ?_; field_simp [hxne]; ring
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-Real.pi * R2 / y ^ 2))
        (Real.exp (-Real.pi * R2 / x ^ 2) * (2 * Real.pi * R2 / x ^ 3)) x :=
      (Real.hasDerivAt_exp _).comp x harg
    have hxm : HasDerivAt (fun y : ℝ => y ^ m) ((m : ℝ) * x ^ (m - 1)) x := hasDerivAt_pow m x
    have hq := hexp.div hxm (pow_ne_zero m hxne)
    refine hq.congr_deriv ?_
    cases m with
    | zero => field_simp [hxne]; ring
    | succ k =>
      have hk : k + 1 - 1 = k := rfl
      rw [hk]; field_simp [hxne]; ring
  have hanti : AntitoneOn f (Set.Ici s_lo) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici s_lo)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx_mem : x ∈ Set.Ici s_lo := interior_subset hx
    have hxpos : 0 < x := lt_of_lt_of_le hsLo hx_mem
    rw [(hderiv x hx_mem).deriv]
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le) (by positivity)
    have hsq : s_lo ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hsLo.le hx_mem 2
    have hmul : (m : ℝ) * s_lo ^ 2 ≤ (m : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m)
    linarith only [hcond, hmul]
  exact hanti hs1 (hs1.trans hs2) hs2

def S30 : Nat := 10 ^ 30

private def mulUp30 (a b : Nat) : Nat := (a * b + S30 - 1) / S30

private def powUp30Aux : Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _ => acc
  | fuel + 1, acc, b, n =>
    if n == 0 then acc
    else if n % 2 == 1 then powUp30Aux fuel (mulUp30 acc b) (mulUp30 b b) (n / 2)
    else powUp30Aux fuel acc (mulUp30 b b) (n / 2)

/-- Sound ceiling `10^30`-scaled upper bound for `((K2_e9 / FP_SCALE)^2 / 2)^fifoCap` (`fifoCap < 256`). -/
def lamPowUp30 (K2_e9 fifoCap : Nat) : Nat :=
  let lam30 := (K2_e9 * K2_e9 * 10 ^ 12 + 1) / 2
  powUp30Aux 8 S30 lam30 fifoCap

private theorem mulUp30_sound (a b : Nat) :
    ((a : ℝ) / (S30 : ℝ)) * ((b : ℝ) / (S30 : ℝ)) ≤ (mulUp30 a b : ℝ) / (S30 : ℝ) := by
  have hS : 0 < S30 := by unfold S30; positivity
  have hSR : (0 : ℝ) < (S30 : ℝ) := by exact_mod_cast hS
  have hceil : a * b ≤ mulUp30 a b * S30 := by
    unfold mulUp30; have hdm := Nat.div_add_mod (a * b + S30 - 1) S30
    have hml := Nat.mod_lt (a * b + S30 - 1) hS; rw [Nat.mul_comm] at hdm; omega
  have hR : (a : ℝ) * (b : ℝ) ≤ (mulUp30 a b : ℝ) * (S30 : ℝ) := by exact_mod_cast hceil
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSR hSR) hSR]; nlinarith only [hR, hSR]

private theorem powUp30Aux_sound : ∀ (fuel acc b n : Nat), n < 2 ^ fuel →
    ((acc : ℝ) / (S30 : ℝ)) * ((b : ℝ) / (S30 : ℝ)) ^ n ≤ (powUp30Aux fuel acc b n : ℝ) / (S30 : ℝ) := by
  intro fuel; induction fuel with
  | zero =>
    intro acc b n hn
    have hn0 : n = 0 := by omega
    subst hn0; simp only [powUp30Aux, pow_zero, mul_one, le_refl]
  | succ f ih =>
    intro acc b n hn
    unfold powUp30Aux
    by_cases h0 : n = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte, pow_zero, mul_one, le_refl]
    · have h0b : (n == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : n / 2 < 2 ^ f := by rw [pow_succ'] at hn; omega
      have hsq : ((b : ℝ) / (S30 : ℝ)) ^ 2 ≤ (mulUp30 b b : ℝ) / (S30 : ℝ) := by
        rw [sq]; exact mulUp30_sound b b
      by_cases hodd : n % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        have hn_eq : n = 1 + 2 * (n / 2) := by omega
        calc ((acc : ℝ) / (S30 : ℝ)) * ((b : ℝ) / (S30 : ℝ)) ^ n
            = (((acc : ℝ) / (S30 : ℝ)) * ((b : ℝ) / (S30 : ℝ))) * (((b : ℝ) / (S30 : ℝ)) ^ 2) ^ (n / 2) := by
                conv_lhs => rw [hn_eq]
                rw [pow_add, pow_one, pow_mul]; ring
          _ ≤ ((mulUp30 acc b : ℝ) / (S30 : ℝ)) * ((mulUp30 b b : ℝ) / (S30 : ℝ)) ^ (n / 2) :=
                mul_le_mul (mulUp30_sound acc b) (pow_le_pow_left₀ (by positivity) hsq (n / 2)) (by positivity) (by positivity)
          _ ≤ _ := ih (mulUp30 acc b) (mulUp30 b b) (n / 2) hdiv_lt
      · have hob : (n % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hob, Bool.false_eq_true, ↓reduceIte]
        have hn_eq : n = 2 * (n / 2) := by omega
        calc ((acc : ℝ) / (S30 : ℝ)) * ((b : ℝ) / (S30 : ℝ)) ^ n
            = ((acc : ℝ) / (S30 : ℝ)) * (((b : ℝ) / (S30 : ℝ)) ^ 2) ^ (n / 2) := by
                conv_lhs => rw [hn_eq]
                rw [pow_mul]
          _ ≤ ((acc : ℝ) / (S30 : ℝ)) * ((mulUp30 b b : ℝ) / (S30 : ℝ)) ^ (n / 2) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq (n / 2)) (by positivity)
          _ ≤ _ := ih acc (mulUp30 b b) (n / 2) hdiv_lt

theorem lamPowUp30_sound {K2_e9 fifoCap : Nat} (hcap : fifoCap < 256) :
    (((K2_e9 : ℝ) / (FP_SCALE : ℝ)) ^ 2 / 2) ^ fifoCap ≤ (lamPowUp30 K2_e9 fifoCap : ℝ) / (S30 : ℝ) := by
  set lam30 := (K2_e9 * K2_e9 * 10 ^ 12 + 1) / 2
  have hbase : ((K2_e9 : ℝ) / (FP_SCALE : ℝ)) ^ 2 / 2 ≤ (lam30 : ℝ) / (S30 : ℝ) := by
    have hnat : K2_e9 * K2_e9 * 10 ^ 12 ≤ 2 * lam30 := by dsimp only [lam30]; omega
    have hR : (K2_e9 : ℝ) * (K2_e9 : ℝ) * 10 ^ 12 ≤ 2 * (lam30 : ℝ) := by exact_mod_cast hnat
    unfold FP_SCALE S30; push_cast
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hR]
  have h1 := powUp30Aux_sound 8 S30 lam30 fifoCap (by omega)
  have hS1 : (S30 : ℝ) / (S30 : ℝ) = 1 := div_self (by unfold S30; positivity)
  rw [hS1, one_mul] at h1
  exact (pow_le_pow_left₀ (by positivity) hbase fifoCap).trans h1

/-- Sound `100k`-scaled upper bound for `(D2 + 4 * 2^a2) * lam2^fifoCap + 1/100000`. -/
def uf2Nat100k (K2_e9 a2 D2 fifoCap : Nat) : Nat :=
  let lp := lamPowUp30 K2_e9 fifoCap
  ((D2 + 4 * 2 ^ a2) * lp * 100000 + S30 - 1) / S30 + 1

theorem uf2Nat100k_sound {K2_e9 a2 D2 fifoCap : Nat} (hcap : fifoCap < 256) :
    ((D2 + 4 * 2 ^ a2 : Nat) : ℝ) * (((K2_e9 : ℝ) / (FP_SCALE : ℝ)) ^ 2 / 2) ^ fifoCap + 1 / 100000 ≤
      (uf2Nat100k K2_e9 a2 D2 fifoCap : ℝ) / 100000 := by
  have hS : 0 < S30 := by unfold S30; positivity
  have hSR : (0 : ℝ) < (S30 : ℝ) := by exact_mod_cast hS
  set lp := lamPowUp30 K2_e9 fifoCap
  set q := ((D2 + 4 * 2 ^ a2) * lp * 100000 + S30 - 1) / S30
  have hceil : (D2 + 4 * 2 ^ a2) * lp * 100000 ≤ q * S30 := by
    dsimp only [q]; have hdm := Nat.div_add_mod ((D2 + 4 * 2 ^ a2) * lp * 100000 + S30 - 1) S30
    have hml := Nat.mod_lt ((D2 + 4 * 2 ^ a2) * lp * 100000 + S30 - 1) hS; rw [Nat.mul_comm] at hdm; omega
  have hR : ((D2 + 4 * 2 ^ a2 : Nat) : ℝ) * (lp : ℝ) * 100000 ≤ (q : ℝ) * (S30 : ℝ) := by exact_mod_cast hceil
  have hterm : ((D2 + 4 * 2 ^ a2 : Nat) : ℝ) * ((lp : ℝ) / (S30 : ℝ)) ≤ (q : ℝ) / 100000 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hSR (by norm_num)]; linarith only [hR]
  have h1 := mul_le_mul_of_nonneg_left (lamPowUp30_sound (K2_e9 := K2_e9) hcap) (Nat.cast_nonneg (D2 + 4 * 2 ^ a2))
  have huf_eq : uf2Nat100k K2_e9 a2 D2 fifoCap = q + 1 := rfl
  rw [huf_eq]
  have hq1 : ((q + 1 : Nat) : ℝ) / 100000 = (q : ℝ) / 100000 + 1 / 100000 := by push_cast; ring
  rw [hq1]
  linarith only [h1, hterm]

/-- 7-term Taylor `100k`-scaled upper bound for `exp(-E1000 / 1000)`. -/
def expNeg1000Ub100k (E1000 : Nat) : Nat :=
  let x := E1000
  let den := 720 * 10 ^ 18 + 720 * x * 10 ^ 15 + 360 * x ^ 2 * 10 ^ 12 +
    120 * x ^ 3 * 10 ^ 9 + 30 * x ^ 4 * 10 ^ 6 + 6 * x ^ 5 * 10 ^ 3 + x ^ 6
  (720 * 10 ^ 23 + den - 1) / den

theorem exp_neg_div1000_le (E1000 : Nat) :
    Real.exp (-((E1000 : ℝ) / 1000)) ≤ (expNeg1000Ub100k E1000 : ℝ) / 100000 := by
  set xR : ℝ := (E1000 : ℝ) / 1000
  have hx0 : 0 ≤ xR := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx0 7
  set den : Nat := 720 * 10 ^ 18 + 720 * E1000 * 10 ^ 15 + 360 * E1000 ^ 2 * 10 ^ 12 +
    120 * E1000 ^ 3 * 10 ^ 9 + 30 * E1000 ^ 4 * 10 ^ 6 + 6 * E1000 ^ 5 * 10 ^ 3 + E1000 ^ 6
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hsum_eq : ∑ i ∈ Finset.range 7, xR ^ i / (i.factorial : ℝ) = (den : ℝ) / (720 * 10 ^ 18 : ℝ) := by
    dsimp only [xR, den]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hsum_eq] at hsum
  have hdenR : (0 : ℝ) < (den : ℝ) / (720 * 10 ^ 18 : ℝ) := div_pos (by exact_mod_cast hden_pos) (by positivity)
  have hexp : Real.exp (-xR) ≤ (720 * 10 ^ 18 : ℝ) / (den : ℝ) := by
    rw [Real.exp_neg]
    exact (inv_anti₀ hdenR hsum).trans_eq (inv_div _ _)
  have hceil : 720 * 10 ^ 23 ≤ expNeg1000Ub100k E1000 * den := by
    have hq_def : expNeg1000Ub100k E1000 = (720 * 10 ^ 23 + den - 1) / den := rfl
    rw [hq_def]
    have hdm := Nat.div_add_mod (720 * 10 ^ 23 + den - 1) den
    have hml := Nat.mod_lt (720 * 10 ^ 23 + den - 1) hden_pos
    rw [Nat.mul_comm] at hdm; omega
  have hR : (720 : ℝ) * 10 ^ 23 ≤ (expNeg1000Ub100k E1000 : ℝ) * (den : ℝ) := by exact_mod_cast hceil
  refine hexp.trans ?_
  rw [div_le_div_iff₀ (by exact_mod_cast hden_pos) (by norm_num)]
  nlinarith only [hR]

/-- Floor integer `E1000` (clamped at 4000) for Level-1 exponent. -/
def expo1000Nat (cert : Tower1FifoCert) (a1 N rho15 s0mUp pv : Nat) : Nat :=
  if cert.K1_e9 == 0 || cert.alpha_e9 == 0 || FP_SCALE ≤ cert.eden1_e9 || N == 0 || s0mUp == 0 || pv == 0 then 0
  else
    let cNUp := divUp (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9) cert.K1_e9
    let cAUp := mulUp (4 * divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9)
      (divUp (FP_SCALE + cert.em1s1_e9) (FP_SCALE - cert.eden1_e9))
    let num := 1000 * cert.L0Eff_e9 * FP_SCALE * rho15 * (N - 1) * (N - 1) * 100000
    let den := S15 * s0mUp * pv * (cNUp * (N - 1) + cAUp * (2 ^ a1)) * 100001
    if den == 0 then 0 else min 4000 (num / den)

/-- Direct ratio soundness of `expo1000Nat` (supports Free Win A directly!). -/
theorem expo1000Nat_real_sound {cert : Tower1FifoCert} {a1 N rho15 s0mUp pv : Nat}
    {rhoG s0m : ℝ}
    (hpv : 0 < pv) (hs0mUp : 0 < s0mUp) (hs0m_pos : 0 < s0m) (hrhoG_nn : 0 ≤ rhoG)
    (hrat : ((rho15 : ℝ) / (S15 : ℝ)) / ((s0mUp : ℝ) / (FP_SCALE : ℝ)) ≤ rhoG / s0m)
    (hK1 : 0 < cert.K1_e9) (halpha : 0 < cert.alpha_e9) (hed : cert.eden1_e9 < FP_SCALE) :
    let E1000 := expo1000Nat cert a1 N rho15 s0mUp pv
    let K1 := (cert.K1_e9 : ℝ) / (FP_SCALE : ℝ)
    let alpha := (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)
    let L0 := (cert.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ)
    let A0 := ((2 ^ a1 : Nat) : ℝ) * ((1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) /
      (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)))
    ((E1000 : ℝ) / 1000) * (100001 / 100000 : ℝ) ≤
      (L0 * (rhoG / (s0m * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) /
        (((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0) := by
  intro E1000 K1 alpha L0 A0
  have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
  have hS15 : (0 : ℝ) < (S15 : ℝ) := by unfold S15; positivity
  have h1m : 0 < 1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ) := by rw [sub_pos, div_lt_one hFP]; exact_mod_cast hed
  have hK1R : 0 < K1 := div_pos (by exact_mod_cast hK1) hFP
  have halphaR : 0 < alpha := div_pos (by exact_mod_cast halpha) hFP
  have hE_def : E1000 = expo1000Nat cert a1 N rho15 s0mUp pv := rfl
  unfold expo1000Nat at hE_def
  by_cases hbad : (cert.K1_e9 == 0 || cert.alpha_e9 == 0 || decide (FP_SCALE ≤ cert.eden1_e9) || N == 0 || s0mUp == 0 || pv == 0) = true
  · have hE0 : E1000 = 0 := by rw [hE_def, hbad]; rfl
    rw [hE0]; simp only [Nat.cast_zero, zero_div, zero_mul]; dsimp only [L0, A0]; positivity
  · have hbf : (cert.K1_e9 == 0 || cert.alpha_e9 == 0 || decide (FP_SCALE ≤ cert.eden1_e9) || N == 0 || s0mUp == 0 || pv == 0) = false :=
      Bool.eq_false_iff.mpr hbad
    set cNUp := divUp (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9) cert.K1_e9
    set cAUp := mulUp (4 * divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9)
      (divUp (FP_SCALE + cert.em1s1_e9) (FP_SCALE - cert.eden1_e9))
    set num := 1000 * cert.L0Eff_e9 * FP_SCALE * rho15 * (N - 1) * (N - 1) * 100000
    set den := S15 * s0mUp * pv * (cNUp * (N - 1) + cAUp * (2 ^ a1)) * 100001
    have hE_if : E1000 = if den == 0 then 0 else min 4000 (num / den) := by
      rw [hE_def]; simp only [hbf, Bool.false_eq_true, ↓reduceIte]; rfl
    by_cases hden0 : den = 0
    · have hE0 : E1000 = 0 := by rw [hE_if, hden0]; rfl
      rw [hE0]; simp only [Nat.cast_zero, zero_div, zero_mul]; dsimp only [L0, A0]; positivity
    · have hE_le : E1000 ≤ num / den := by
        rw [hE_if, beq_false_of_ne hden0]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.min_le_right 4000 (num / den)
      have hnat : E1000 * den ≤ num := (Nat.mul_le_mul_right den hE_le).trans (Nat.div_mul_le_self num den)
      have hcN_le : (1 + K1) * alpha / K1 ≤ (cNUp : ℝ) / (FP_SCALE : ℝ) := by
        have h1 : (1 + K1) * alpha ≤ (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ) := by
          have hrew : (1 + K1) * alpha = (((FP_SCALE + cert.K1_e9 : Nat) : ℝ) / (FP_SCALE : ℝ)) *
              ((cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) := by
            dsimp only [K1, alpha]; push_cast; field_simp [hFP.ne']
          rw [hrew]; exact mulUp_sound _ _
        calc (1 + K1) * alpha / K1
            ≤ ((mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) / K1 :=
                div_le_div_of_nonneg_right h1 hK1R.le
          _ = (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9 : ℝ) / (cert.K1_e9 : ℝ) := by
                dsimp only [K1]; field_simp [hFP.ne', (by exact_mod_cast hK1.ne' : (cert.K1_e9 : ℝ) ≠ 0)]
          _ ≤ _ := divUp_sound hK1
      have hcA_le : 4 * (alpha ^ 2 / K1) * ((1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) /
            (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ))) ≤ (cAUp : ℝ) / (FP_SCALE : ℝ) := by
        have h1 : alpha ^ 2 ≤ (mulUp cert.alpha_e9 cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ) := by
          rw [sq]; exact mulUp_sound _ _
        have h2 : 4 * (alpha ^ 2 / K1) ≤ ((4 * divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) := by
          have hd : alpha ^ 2 / K1 ≤ (divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9 : ℝ) / (FP_SCALE : ℝ) := by
            calc alpha ^ 2 / K1 ≤ ((mulUp cert.alpha_e9 cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) / K1 :=
                  div_le_div_of_nonneg_right h1 hK1R.le
              _ = (mulUp cert.alpha_e9 cert.alpha_e9 : ℝ) / (cert.K1_e9 : ℝ) := by
                  dsimp only [K1]; field_simp [hFP.ne', (by exact_mod_cast hK1.ne' : (cert.K1_e9 : ℝ) ≠ 0)]
              _ ≤ _ := divUp_sound hK1
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; linarith only [hd]
        have h3 : (1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) / (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)) ≤
            (divUp (FP_SCALE + cert.em1s1_e9) (FP_SCALE - cert.eden1_e9) : ℝ) / (FP_SCALE : ℝ) := by
          have hrew : (1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) / (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)) =
              ((FP_SCALE + cert.em1s1_e9 : Nat) : ℝ) / ((FP_SCALE - cert.eden1_e9 : Nat) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_sub hed.le]
            have hne : (FP_SCALE : ℝ) - (cert.eden1_e9 : ℝ) ≠ 0 := by
              have : (cert.eden1_e9 : ℝ) < (FP_SCALE : ℝ) := by exact_mod_cast hed
              linarith only [this]
            field_simp [hFP.ne', hne]
          rw [hrew]; exact divUp_sound (by omega : 0 < FP_SCALE - cert.eden1_e9)
        exact (mul_le_mul h2 h3 (by positivity) (by positivity)).trans (mulUp_sound _ _)
      have hden_le : ((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0 ≤
          ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hcN_le (Nat.cast_nonneg (N - 1))
        have h2 : 4 * (alpha ^ 2 / K1) * A0 ≤ ((cAUp : ℝ) / (FP_SCALE : ℝ)) * ((2 ^ a1 : Nat) : ℝ) := by
          dsimp only [A0]; have h := mul_le_mul_of_nonneg_left hcA_le (Nat.cast_nonneg (2 ^ a1)); linarith only [h]
        have heq : ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ) =
            ((cNUp : ℝ) / (FP_SCALE : ℝ)) * ((N - 1 : Nat) : ℝ) + ((cAUp : ℝ) / (FP_SCALE : ℝ)) * ((2 ^ a1 : Nat) : ℝ) := by
          push_cast; ring
        rw [heq]; linarith only [h1, h2]
      have hden_pos : 0 < ((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0 := by
        dsimp only [A0]; positivity
      have hpv_pos : (0 : ℝ) < (pv : ℝ) := by exact_mod_cast hpv
      have hs0U_pos : (0 : ℝ) < (s0mUp : ℝ) := by exact_mod_cast hs0mUp
      have hrat_p : ((rho15 : ℝ) / (S15 : ℝ)) / (((s0mUp : ℝ) / (FP_SCALE : ℝ)) * (pv : ℝ)) ≤
          rhoG / (s0m * (pv : ℝ)) := by
        rw [← div_div, ← div_div]; exact div_le_div_of_nonneg_right hrat hpv_pos.le
      have hnatR : (E1000 : ℝ) * (S15 : ℝ) * (s0mUp : ℝ) * (pv : ℝ) *
          ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) * 100001 ≤
          1000 * (cert.L0Eff_e9 : ℝ) * (FP_SCALE : ℝ) * (rho15 : ℝ) * ((N - 1 : Nat) : ℝ) ^ 2 * 100000 := by
        have h : ((E1000 * (S15 * s0mUp * pv * (cNUp * (N - 1) + cAUp * (2 ^ a1)) * 100001) : Nat) : ℝ) ≤
            ((1000 * cert.L0Eff_e9 * FP_SCALE * rho15 * (N - 1) * (N - 1) * 100000 : Nat) : ℝ) := by exact_mod_cast hnat
        simp only [Nat.cast_mul, Nat.cast_ofNat] at h
        have hL : (E1000 : ℝ) * ((S15 : ℝ) * (s0mUp : ℝ) * (pv : ℝ) * ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) * 100001) =
            (E1000 : ℝ) * (S15 : ℝ) * (s0mUp : ℝ) * (pv : ℝ) * ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) * 100001 := by ring
        have hR : 1000 * (cert.L0Eff_e9 : ℝ) * (FP_SCALE : ℝ) * (rho15 : ℝ) * ((N - 1 : Nat) : ℝ) * ((N - 1 : Nat) : ℝ) * 100000 =
            1000 * (cert.L0Eff_e9 : ℝ) * (FP_SCALE : ℝ) * (rho15 : ℝ) * ((N - 1 : Nat) : ℝ) ^ 2 * 100000 := by ring
        linarith only [h, hL, hR]
      have hstep1 : (((E1000 : ℝ) / 1000) * (100001 / 100000 : ℝ)) *
            (((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ)) ≤
          (L0 * (((rho15 : ℝ) / (S15 : ℝ)) / (((s0mUp : ℝ) / (FP_SCALE : ℝ)) * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) := by
        dsimp only [L0]
        rw [show (cert.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ) * ((rho15 : ℝ) / (S15 : ℝ) / ((s0mUp : ℝ) / (FP_SCALE : ℝ) * (pv : ℝ))) *
              ((N - 1 : Nat) : ℝ) ^ 2 =
            ((cert.L0Eff_e9 : ℝ) * (rho15 : ℝ) * ((N - 1 : Nat) : ℝ) ^ 2) / ((S15 : ℝ) * (s0mUp : ℝ) * (pv : ℝ)) by
          field_simp [hFP.ne', hS15.ne', hs0U_pos.ne', hpv_pos.ne']]
        rw [show ((E1000 : ℝ) / 1000) * (100001 / 100000 : ℝ) * (((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ)) =
            ((E1000 : ℝ) * 100001 * ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ)) / (1000 * 100000 * (FP_SCALE : ℝ)) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hnatR]
      rw [le_div_iff₀ hden_pos]
      calc (((E1000 : ℝ) / 1000) * (100001 / 100000 : ℝ)) * (((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0)
          ≤ (((E1000 : ℝ) / 1000) * (100001 / 100000 : ℝ)) * (((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ ≤ (L0 * (((rho15 : ℝ) / (S15 : ℝ)) / (((s0mUp : ℝ) / (FP_SCALE : ℝ)) * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) := hstep1
        _ ≤ (L0 * (rhoG / (s0m * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_p (by dsimp only [L0]; positivity)) (sq_nonneg _)

/-- Sound ceiling `100k`-scaled single-trial miss probability for `(cDual_e9, e0_e9, d2_e9, E1000, u100k)`. -/
def miss100kOf (cDual_e9 e0_e9 d2_e9 E1000 u100k : Nat) : Nat :=
  if e0_e9 == 0 then 100000
  else
    let ppsi := (cDual_e9 * 100000 + e0_e9 - 1) / e0_e9 + 10
    if 100000 ≤ ppsi then 100000
    else
      let palpha := (d2_e9 * 100000 + FP_SCALE - 1) / FP_SCALE + 451
      if 100000 ≤ palpha then 100000
      else
        let pcond := min 100000 (expNeg1000Ub100k E1000 + u100k)
        let pin := (palpha * 100000 + (100000 - palpha) * pcond + 99999) / 100000
        min 100000 ((ppsi * 100000 + (100000 - ppsi) * pin + 99999) / 100000)

/-- Soundness of `miss100kOf` against the exact independent-conditioning real formula! -/
theorem miss100kOf_sound {cDual_e9 e0_e9 d2_e9 E1000 u100k : Nat} (he0 : 0 < e0_e9) :
    let ppsi := ((cDual_e9 : ℝ) / (e0_e9 : ℝ)) + 1 / 10000
    let palpha := ((d2_e9 : ℝ) / (FP_SCALE : ℝ)) + 451 / 100000
    let pcond := Real.exp (-((E1000 : ℝ) / 1000)) + (u100k : ℝ) / 100000
    min 1 (ppsi + (1 - min 1 ppsi) * min 1 (palpha + (1 - min 1 palpha) * min 1 pcond)) ≤
      (miss100kOf cDual_e9 e0_e9 d2_e9 E1000 u100k : ℝ) / 100000 := by
  intro ppsi palpha pcond
  have hcomb : ∀ a a' b b' : ℝ, 0 ≤ a → a ≤ a' → a' ≤ 1 → 0 ≤ b → b ≤ b' → b' ≤ 1 →
      a + (1 - a) * b ≤ a' + (1 - a') * b' := fun a a' b b' ha haa ha1 hb hbb hb1 => by
    nlinarith only [ha, haa, ha1, hb, hbb, hb1]
  unfold miss100kOf
  have he0_ne : (e0_e9 == 0) = false := beq_false_of_ne he0.ne'
  simp only [he0_ne, Bool.false_eq_true, ↓reduceIte]
  set ppsiN := (cDual_e9 * 100000 + e0_e9 - 1) / e0_e9 + 10
  by_cases hpsi1 : 100000 ≤ ppsiN
  · simp only [hpsi1, ↓reduceIte]; rw [show ((100000 : Nat) : ℝ) / 100000 = 1 by norm_num]; exact min_le_left _ _
  · simp only [hpsi1, ↓reduceIte]
    set palphaN := (d2_e9 * 100000 + FP_SCALE - 1) / FP_SCALE + 451
    by_cases hal1 : 100000 ≤ palphaN
    · simp only [hal1, ↓reduceIte]; rw [show ((100000 : Nat) : ℝ) / 100000 = 1 by norm_num]; exact min_le_left _ _
    · simp only [hal1, ↓reduceIte]
      set pcondN := min 100000 (expNeg1000Ub100k E1000 + u100k)
      set pinN := (palphaN * 100000 + (100000 - palphaN) * pcondN + 99999) / 100000
      set pmN := (ppsiN * 100000 + (100000 - ppsiN) * pinN + 99999) / 100000
      by_cases hpm1 : 100000 ≤ pmN
      · rw [Nat.min_eq_left hpm1, show ((100000 : Nat) : ℝ) / 100000 = 1 by norm_num]; exact min_le_left _ _
      · rw [Nat.min_eq_right (le_of_not_ge hpm1)]
        have hppsi_le : min 1 ppsi ≤ (ppsiN : ℝ) / 100000 := by
          refine (min_le_right _ _).trans ?_
          have hceil : cDual_e9 * 100000 ≤ ((cDual_e9 * 100000 + e0_e9 - 1) / e0_e9) * e0_e9 := by
            have hdm := Nat.div_add_mod (cDual_e9 * 100000 + e0_e9 - 1) e0_e9
            have hml := Nat.mod_lt (cDual_e9 * 100000 + e0_e9 - 1) he0
            rw [Nat.mul_comm] at hdm; omega
          have hR : (cDual_e9 : ℝ) * 100000 ≤ (((cDual_e9 * 100000 + e0_e9 - 1) / e0_e9 : Nat) : ℝ) * (e0_e9 : ℝ) := by
            exact_mod_cast hceil
          have h1 : (cDual_e9 : ℝ) / (e0_e9 : ℝ) ≤ (((cDual_e9 * 100000 + e0_e9 - 1) / e0_e9 : Nat) : ℝ) / 100000 := by
            rw [div_le_div_iff₀ (by exact_mod_cast he0) (by norm_num)]; linarith only [hR]
          dsimp only [ppsi, ppsiN]; push_cast; linarith only [h1]
        have hpalpha_le : min 1 palpha ≤ (palphaN : ℝ) / 100000 := by
          refine (min_le_right _ _).trans ?_
          have hFP : 0 < FP_SCALE := by unfold FP_SCALE; decide
          have hceil : d2_e9 * 100000 ≤ ((d2_e9 * 100000 + FP_SCALE - 1) / FP_SCALE) * FP_SCALE := by
            have hdm := Nat.div_add_mod (d2_e9 * 100000 + FP_SCALE - 1) FP_SCALE
            have hml := Nat.mod_lt (d2_e9 * 100000 + FP_SCALE - 1) hFP
            rw [Nat.mul_comm] at hdm; omega
          have hR : (d2_e9 : ℝ) * 100000 ≤ (((d2_e9 * 100000 + FP_SCALE - 1) / FP_SCALE : Nat) : ℝ) * (FP_SCALE : ℝ) := by
            exact_mod_cast hceil
          have h1 : (d2_e9 : ℝ) / (FP_SCALE : ℝ) ≤ (((d2_e9 * 100000 + FP_SCALE - 1) / FP_SCALE : Nat) : ℝ) / 100000 := by
            rw [div_le_div_iff₀ (by exact_mod_cast hFP) (by norm_num)]; linarith only [hR]
          dsimp only [palpha, palphaN]; push_cast; linarith only [h1]
        have hpcond_le : min 1 pcond ≤ (pcondN : ℝ) / 100000 := by
          by_cases hc1 : 100000 ≤ expNeg1000Ub100k E1000 + u100k
          · dsimp only [pcondN]; rw [Nat.min_eq_left hc1, show ((100000 : Nat) : ℝ) / 100000 = 1 by norm_num]; exact min_le_left _ _
          · dsimp only [pcondN]; rw [Nat.min_eq_right (le_of_not_ge hc1)]
            refine (min_le_right _ _).trans ?_
            have hexp := exp_neg_div1000_le E1000
            dsimp only [pcond]; push_cast; linarith only [hexp]
        have hppsi_le1 : (ppsiN : ℝ) / 100000 ≤ 1 := by
          have : (ppsiN : ℝ) ≤ 100000 := by exact_mod_cast (show ppsiN ≤ 100000 by omega)
          linarith only [this]
        have hpalpha_le1 : (palphaN : ℝ) / 100000 ≤ 1 := by
          have : (palphaN : ℝ) ≤ 100000 := by exact_mod_cast (show palphaN ≤ 100000 by omega)
          linarith only [this]
        have hpcond_le1 : (pcondN : ℝ) / 100000 ≤ 1 := by
          have : (pcondN : ℝ) ≤ 100000 := by exact_mod_cast (Nat.min_le_left 100000 _)
          linarith only [this]
        have hpin_real : (palphaN : ℝ) / 100000 + (1 - (palphaN : ℝ) / 100000) * ((pcondN : ℝ) / 100000) ≤ (pinN : ℝ) / 100000 := by
          have hsub : ((100000 - palphaN : Nat) : ℝ) = 100000 - (palphaN : ℝ) := by
            rw [Nat.cast_sub (by omega)]; norm_num
          have hceil : palphaN * 100000 + (100000 - palphaN) * pcondN ≤ pinN * 100000 := by dsimp only [pinN]; omega
          have hR : (palphaN : ℝ) * 100000 + ((100000 - palphaN : Nat) : ℝ) * (pcondN : ℝ) ≤ (pinN : ℝ) * 100000 := by
            exact_mod_cast hceil
          rw [hsub] at hR; linarith only [hR]
        have hpin_le1 : (pinN : ℝ) / 100000 ≤ 1 := by
          have hle : palphaN * 100000 + (100000 - palphaN) * pcondN ≤ 100000 * 100000 := by
            have hc : pcondN ≤ 100000 := Nat.min_le_left _ _
            have h1 : (100000 - palphaN) * pcondN ≤ (100000 - palphaN) * 100000 := Nat.mul_le_mul_left _ hc
            omega
          have : pinN ≤ 100000 := by dsimp only [pinN]; omega
          have hR : (pinN : ℝ) ≤ 100000 := by exact_mod_cast this
          linarith only [hR]
        have hpalpha_lt1 : (palphaN : ℝ) / 100000 < 1 := by
          have : (palphaN : ℝ) < 100000 := by exact_mod_cast (show palphaN < 100000 by omega)
          linarith only [this]
        have hpalpha_lt : palpha ≤ 1 := by
          by_contra hgt; push Not at hgt
          rw [min_eq_left hgt.le] at hpalpha_le; linarith only [hpalpha_le, hpalpha_lt1]
        have h1 : min 1 (palpha + (1 - min 1 palpha) * min 1 pcond) ≤ (pinN : ℝ) / 100000 := by
          refine (min_le_right _ _).trans ?_
          rw [min_eq_right hpalpha_lt] at hpalpha_le ⊢
          exact (hcomb palpha ((palphaN : ℝ) / 100000) (min 1 pcond) ((pcondN : ℝ) / 100000)
            (by dsimp only [palpha]; positivity) hpalpha_le hpalpha_le1
            (le_min (by norm_num) (by dsimp only [pcond]; positivity)) hpcond_le hpcond_le1).trans hpin_real
        have hppsi_lt1 : (ppsiN : ℝ) / 100000 < 1 := by
          have : (ppsiN : ℝ) < 100000 := by exact_mod_cast (show ppsiN < 100000 by omega)
          linarith only [this]
        have hpm_real : (ppsiN : ℝ) / 100000 + (1 - (ppsiN : ℝ) / 100000) * ((pinN : ℝ) / 100000) ≤ (pmN : ℝ) / 100000 := by
          have hsub : ((100000 - ppsiN : Nat) : ℝ) = 100000 - (ppsiN : ℝ) := by
            rw [Nat.cast_sub (by omega)]; norm_num
          have hceil : ppsiN * 100000 + (100000 - ppsiN) * pinN ≤ pmN * 100000 := by dsimp only [pmN]; omega
          have hR : (ppsiN : ℝ) * 100000 + ((100000 - ppsiN : Nat) : ℝ) * (pinN : ℝ) ≤ (pmN : ℝ) * 100000 := by
            exact_mod_cast hceil
          rw [hsub] at hR; linarith only [hR]
        have hppsi_lt : ppsi ≤ 1 := by
          by_contra hgt; push Not at hgt
          rw [min_eq_left hgt.le] at hppsi_le; linarith only [hppsi_le, hppsi_lt1]
        refine (min_le_right _ _).trans ?_
        rw [min_eq_right hppsi_lt] at hppsi_le ⊢
        exact (hcomb ppsi ((ppsiN : ℝ) / 100000) _ ((pinN : ℝ) / 100000)
          (by dsimp only [ppsi]; positivity) hppsi_le hppsi_le1
          (le_min (by norm_num) (by
            have h1a : 0 ≤ 1 - min 1 palpha := by linarith only [min_le_left 1 palpha]
            have h1c : 0 ≤ min 1 pcond := le_min (by norm_num) (by dsimp only [pcond]; positivity)
            have h2a : 0 ≤ palpha := by dsimp only [palpha]; positivity
            nlinarith only [h1a, h1c, h2a]))
          h1 hpin_le1).trans hpm_real

-- =====================================================================
-- Section 3: `PrimeTrialSpec` & Amplification Helpers
-- =====================================================================

/-- Unified certified per-prime specification consumed by `FullProgramProbBridge` and `FullProgramProb`. -/
structure PrimeTrialSpec (m : Nat) (B_norm : Matrix (Fin m) (Fin m) ℝ) where
  isHeavy    : Bool
  isScaleA   : Bool
  pIdx       : Nat
  e0_e9      : Nat
  d2_e9      : Nat
  cDual_e9   : Nat
  E1000      : Nat
  u100k      : Nat
  pm100k     : Nat
  hactive    :
    let dp := dimParams m
    (isHeavy = false ∧ isScaleA = true ∧ dp.isTwoScale = true ∧ 7 ≤ pIdx ∧ pIdx < dp.nScaleAPrimes) ∨
    (isHeavy = false ∧ isScaleA = false ∧ pIdx < dp.nLightPrimes) ∨
    (isHeavy = true ∧ isScaleA = false ∧ dp.nLightPrimes ≤ pIdx ∧ pIdx < dp.jMax)
  he0_lo     : 10000000 ≤ e0_e9
  he0_le     : e0_e9 ≤ FP_SCALE
  hcDual_le  : cDual_e9 ≤ FP_SCALE
  hd2_pos    : 0 < d2_e9
  hd2_le     : d2_e9 ≤ FP_SCALE
  hcert_ok   :
    let chiNum := if isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
    (evalTower1FifoNatParam m (if isHeavy then [4, 4, 5] else [5, 6])
      (if isHeavy then [3, 1, 1] else [4, 1])
      (if isHeavy then aHeavy1Fifo m else aLight1Fifo m) chiNum e0_e9 d2_e9).ok = true
  hK2_cap    :
    let chiNum := if isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
    let cert := evalTower1FifoNatParam m (if isHeavy then [4, 4, 5] else [5, 6])
      (if isHeavy then [3, 1, 1] else [4, 1])
      (if isHeavy then aHeavy1Fifo m else aLight1Fifo m) chiNum e0_e9 d2_e9
    cert.K2_e9 ≤ if isHeavy then 1180000000 else 1160500000
  huf2_le    :
    let chiNum := if isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
    let cert := evalTower1FifoNatParam m (if isHeavy then [4, 4, 5] else [5, 6])
      (if isHeavy then [3, 1, 1] else [4, 1])
      (if isHeavy then aHeavy1Fifo m else aLight1Fifo m) chiNum e0_e9 d2_e9
    let D2 := opt5CN1Total m isHeavy isScaleA pIdx
    let a2 := (towerLevelDesc m isHeavy 2).a
    let fifoCap := if isHeavy then 127 else 109
    ((D2 + 4 * 2 ^ a2 : Nat) : ℝ) * (((cert.K2_e9 : ℝ) / (FP_SCALE : ℝ)) ^ 2 / 2) ^ fifoCap + 1 / 100000 ≤
      (u100k : ℝ) / 100000
  hpm_bound  :
    let ppsi := ((cDual_e9 : ℝ) / (e0_e9 : ℝ)) + 1 / 10000
    let palpha := ((d2_e9 : ℝ) / (FP_SCALE : ℝ)) + 451 / 100000
    let pcond := Real.exp (-((E1000 : ℝ) / 1000)) + (u100k : ℝ) / 100000
    min 1 (ppsi + (1 - min 1 ppsi) * min 1 (palpha + (1 - min 1 palpha) * min 1 pcond)) ≤
      (pm100k : ℝ) / 100000
  hscale     :
    let dp := dimParams m
    let s0Fp32 := if isHeavy then dp.s0HeavyFp32 else if isScaleA then dp.s0ScaleAFp32 else dp.s0LightFp32
    let chiNum := if isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
    let pv := (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val
    let N := opt5CN1Total m isHeavy isScaleA pIdx
    let cert := evalTower1FifoNatParam m (if isHeavy then [4, 4, 5] else [5, 6])
      (if isHeavy then [3, 1, 1] else [4, 1])
      (if isHeavy then aHeavy1Fifo m else aLight1Fifo m) chiNum e0_e9 d2_e9
    ∀ s0_real : ℝ,
      Real.sqrt (999 / 1000) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ≤ s0_real →
      s0_real ≤ Real.sqrt (1001 / 1000) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) →
      let t_real := s0_real / ((chiNum : ℝ) / 1000)
      dualGaussianMassNonzero B_norm t_real ≤ ((cDual_e9 : ℝ) / (FP_SCALE : ℝ)) * (pv : ℝ) ∧
      ∀ T_hit : ℝ, (9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2 ≤ T_hit →
        let rhoG := ∑' z : Fin m → ℤ,
          if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0_real (B_norm.mulVec (liftZ z)) else 0
        let K1 := (cert.K1_e9 : ℝ) / (FP_SCALE : ℝ)
        let alpha := (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)
        let L0 := (cert.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ)
        let a1 := (towerLevelDesc m isHeavy 1).a
        let A0 := ((2 ^ a1 : Nat) : ℝ) * ((1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) /
          (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)))
        ((E1000 : ℝ) / 1000) * (100001 / 100000 : ℝ) ≤
          (L0 * (rhoG / (s0_real ^ m * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) /
            (((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0)

private theorem evalTowerLoop1Fifo_ok_pos (eps : Nat → Nat → Nat) :
    ∀ (n : Nat) (ok : Bool) (K : Nat),
      0 < K → (evalTowerLoop1Fifo eps n ok K).1 = true → 0 < (evalTowerLoop1Fifo eps n ok K).2 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ok K hK hok
    match n with
    | 0 => exact hK
    | 1 => exact hK
    | 2 => exact hK
    | m' + 3 =>
      unfold evalTowerLoop1Fifo at hok ⊢; dsimp only at hok ⊢
      have hok_false : ∀ (n2 : Nat) (K2 : Nat), (evalTowerLoop1Fifo eps n2 false K2).1 = false := by
        intro n2; induction n2 using Nat.strong_induction_on with
        | ind n2 ih2 =>
          intro K2; match n2 with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | r + 3 => unfold evalTowerLoop1Fifo; dsimp only; simp only [Bool.false_and]; exact ih2 (r + 2) (by omega) _
      have hok' : (ok && decide (eps (m' + 2) (2 ^ m') < 450000000)) = true := by
        by_contra hne
        have hf : (ok && decide (eps (m' + 2) (2 ^ m') < 450000000)) = false := Bool.eq_false_iff.mpr hne
        rw [hf, hok_false] at hok; cases hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
      apply ih (m' + 2) (by omega) _ _ _ hok
      unfold divUp mulUp FP_SCALE
      have h1 : 0 < (K * K + 10 ^ 9 - 1) / 10 ^ 9 := by have := Nat.mul_pos hK hK; omega
      have h2 : 0 < ((K * K + 10 ^ 9 - 1) / 10 ^ 9 * (10 ^ 9 + eps (m' + 2) (2 ^ m')) + 10 ^ 9 - 1) / 10 ^ 9 := by
        have := Nat.mul_pos h1 (show 0 < 10 ^ 9 + eps (m' + 2) (2 ^ m') by omega); omega
      have hden : 0 < 10 ^ 9 - eps (m' + 2) (2 ^ m') := by omega
      have hnum : 10 ^ 9 - eps (m' + 2) (2 ^ m') ≤
          ((K * K + 10 ^ 9 - 1) / 10 ^ 9 * (10 ^ 9 + eps (m' + 2) (2 ^ m')) + 10 ^ 9 - 1) / 10 ^ 9 * 10 ^ 9 := by
        have : 1 * 10 ^ 9 ≤ ((K * K + 10 ^ 9 - 1) / 10 ^ 9 * (10 ^ 9 + eps (m' + 2) (2 ^ m')) + 10 ^ 9 - 1) / 10 ^ 9 * 10 ^ 9 :=
          Nat.mul_le_mul_right (10 ^ 9) h2
        omega
      exact Nat.div_pos (by omega) hden

theorem evalTower1FifoNatParam_ok_fields {k : Nat} {cycLens rRands aList : List Nat}
    {chiNum e0_e9 d2_e9 : Nat}
    (hok : (evalTower1FifoNatParam k cycLens rRands aList chiNum e0_e9 d2_e9).ok = true) :
    let cert := evalTower1FifoNatParam k cycLens rRands aList chiNum e0_e9 d2_e9
    0 < cert.K1_e9 ∧ 0 < cert.alpha_e9 ∧ cert.eden1_e9 < FP_SCALE := by
  unfold evalTower1FifoNatParam at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hokL, _⟩, hden2⟩, hnum2⟩, hden1⟩, _⟩
  have hmul_pos : ∀ a b, 0 < a → 0 < b → 0 < mulUp a b := fun a b ha hb => by
    unfold mulUp FP_SCALE; have := Nat.mul_pos ha hb; omega
  have hdiv_pos : ∀ a b, 0 < a → 0 < b → b ≤ FP_SCALE → 0 < divUp a b := fun a b ha hb hle => by
    unfold FP_SCALE at hle; unfold divUp FP_SCALE
    have : 1 * 10 ^ 9 ≤ a * 10 ^ 9 := Nat.mul_le_mul_right _ ha
    exact Nat.div_pos (by omega) hb
  have haux_pos : ∀ (fuel acc b n : Nat), 0 < acc → 0 < b → 0 < powUpAux fuel acc b n := by
    intro fuel; induction fuel with
    | zero => intro acc _ _ ha _; exact ha
    | succ f ih =>
      intro acc b n ha hb; unfold powUpAux
      split_ifs with h0 hodd
      · exact ha
      · exact ih (mulUp acc b) (mulUp b b) (n / 2) (hmul_pos acc b ha hb) (hmul_pos b b hb hb)
      · exact ih acc (mulUp b b) (n / 2) ha (hmul_pos b b hb hb)
  have hK0_pos : 0 < powUp (divUp (FP_SCALE + 210) (FP_SCALE - 210)) k :=
    haux_pos 12 FP_SCALE (divUp (FP_SCALE + 210) (FP_SCALE - 210)) k (by unfold FP_SCALE; decide) (by unfold divUp FP_SCALE; decide)
  set epsFn := eps1FifoParam cycLens rRands (buildCLists k cycLens aList)
    ((([(1, 1), (2, 1), (3, 2)] ++ if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
      if 1 ≤ rRands.getD 1 0 then [(cycLens.getD 0 0 + 1, 2 ^ (cycLens.getD 0 0 - 1))] else []) ++
      if 1 ≤ rRands.getD 2 0 then [(cycLens.getD 0 0 + cycLens.getD 1 0 + 1, 2 ^ (cycLens.getD 0 0 + cycLens.getD 1 0 - 1))] else [])
    k chiNum e0_e9 d2_e9
  have hK2_pos : 0 < (evalTowerLoop1Fifo epsFn cycLens.sum true (powUp (divUp (FP_SCALE + 210) (FP_SCALE - 210)) k)).2 :=
    evalTowerLoop1Fifo_ok_pos epsFn cycLens.sum true _ hK0_pos hokL
  have hf2_pos : 0 < mulUp (divUp (FP_SCALE + epsFn 2 2) (FP_SCALE - epsFn 2 2))
      (divUp (FP_SCALE + epsFn 1 1) (FP_SCALE - epsFn 1 1)) := by
    apply hmul_pos
    · exact hdiv_pos _ _ (by unfold FP_SCALE; omega) (by unfold FP_SCALE; omega) (by unfold FP_SCALE; omega)
    · exact hdiv_pos _ _ (by unfold FP_SCALE; omega) (by unfold FP_SCALE; omega) (by unfold FP_SCALE; omega)
  refine ⟨hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ hK2_pos hK2_pos) hf2_pos) hK2_pos,
    hmul_pos _ _ (hmul_pos _ _ hK2_pos hK2_pos) hf2_pos, ?_⟩
  unfold FP_SCALE; omega

/-- Single-prime 18-trial amplification: `pm100k ≤ 77420` yields
`(pm100k / 100000)^18 + 3000 * 3e-12 ≤ 1 / 100`! -/
theorem single_prime_miss_le_one_hundredth {pm100k : Nat} (hle : pm100k ≤ 77420) :
    (ENNReal.ofReal ((pm100k : ℝ) / 100000)) ^ 18 +
      (3000 : ENNReal) * ENNReal.ofReal (3 / 10 ^ 12 : ℝ) ≤ 1 / 100 := by
  have h1 : (ENNReal.ofReal ((pm100k : ℝ) / 100000)) ^ 18 =
      ENNReal.ofReal (((pm100k : ℝ) / 100000) ^ 18) := by
    rw [← ENNReal.ofReal_pow (by positivity)]
  have h2 : (3000 : ENNReal) * ENNReal.ofReal (3 / 10 ^ 12 : ℝ) = ENNReal.ofReal (3000 * (3 / 10 ^ 12 : ℝ)) := by
    rw [show (3000 : ENNReal) = ENNReal.ofReal 3000 by norm_num, ENNReal.ofReal_mul (by norm_num)]
  have h3 : (1 / 100 : ENNReal) = ENNReal.ofReal (1 / 100 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [h1, h2, h3, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp : ((pm100k : ℝ) / 100000) ^ 18 ≤ ((77420 : ℝ) / 100000) ^ 18 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)) 18
  have hnum : ((77420 : ℝ) / 100000) ^ 18 + 3000 * (3 / 10 ^ 12 : ℝ) ≤ 1 / 100 := by norm_num
  linarith only [hp, hnum]

/-- Two-prime 36-trial amplification: `pm1 * pm2 ≤ 7742000000` yields
`(pm1 / 100000)^18 * (pm2 / 100000)^18 + 40 * 3e-12 ≤ 1 / 100`! -/
theorem two_prime_miss_le_one_hundredth {pm1 pm2 : Nat} (hprod : pm1 * pm2 ≤ 7742000000) :
    (ENNReal.ofReal ((pm1 : ℝ) / 100000)) ^ 18 * (ENNReal.ofReal ((pm2 : ℝ) / 100000)) ^ 18 +
      (40 : ENNReal) * ENNReal.ofReal (3 / 10 ^ 12 : ℝ) ≤ 1 / 100 := by
  have h1 : (ENNReal.ofReal ((pm1 : ℝ) / 100000)) ^ 18 * (ENNReal.ofReal ((pm2 : ℝ) / 100000)) ^ 18 =
      ENNReal.ofReal ((((pm1 * pm2 : Nat) : ℝ) / 10000000000) ^ 18) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 1; push_cast; ring
  have h2 : (40 : ENNReal) * ENNReal.ofReal (3 / 10 ^ 12 : ℝ) = ENNReal.ofReal (40 * (3 / 10 ^ 12 : ℝ)) := by
    rw [show (40 : ENNReal) = ENNReal.ofReal 40 by norm_num, ENNReal.ofReal_mul (by norm_num)]
  have h3 : (1 / 100 : ENNReal) = ENNReal.ofReal (1 / 100 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [h1, h2, h3, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : (((pm1 * pm2 : Nat) : ℝ) / 10000000000) ^ 18 ≤ ((7742000000 : ℝ) / 10000000000) ^ 18 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hprod) (by norm_num)) 18
  have hnum : ((7742000000 : ℝ) / 10000000000) ^ 18 + 40 * (3 / 10 ^ 12 : ℝ) ≤ 1 / 100 := by norm_num
  linarith only [hle, hnum]

end Submission.Tower
