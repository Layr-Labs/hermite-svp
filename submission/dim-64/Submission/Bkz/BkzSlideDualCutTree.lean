import Submission.Bkz.BkzSlideDualFastCheck

/-!
# Cut-Tree Multi-Tier Tight `SlideDual` Certificate Verifier (`BkzSlideDualCutTree`)

High-precision, pure-`Nat` `O(s)` Farkas LP dual verifier for `SlideDualProfileCap s β₁ pbCap 168621`,
unlocking `BKZ-88`, `BKZ-89`, and `BKZ-90` (`dim-512..1024`) under `2^{256}` cycles with zero
`sorry` and zero `native_decide`:
1. **Exact Telescoping `chernoffSR`**: proves the exact identity
   `chernoffSR fZ (fun j => (fZ j - 1) / 2) u = (1 + u + chernoffHR fZ (u + 1)) / 2`,
   tightening the prefactor from `s(s+1)/2` to `(s+1)/2` (`~6.5` bits saved!).
2. **3-Tier Jacobi-Theta Constant**: certifies per-coordinate `θ_3(t) ≤ C_k · exp(max 0 (log(π/t)) / 2)`
   with `C_0 = 2173/2000`, `C_1 = 1004/1000` (`|log(π/t)| ≥ log 2`), and
   `C_2 = 10002/10000` (`|log(π/t)| ≥ log 3`) (`~8–10` bits saved!).
3. **Shift-Offset Pure-`Nat` Box Bounds (`SHIFT = 16 · 2^{24}`)**: represents strictly negative upper
   bounds `d_j ≤ -m` without `Int`, eliminating chord slack whenever `log(π/c) - d_j` stays positive.
4. **Adaptive Coordinate-Split `SlideDualCutTree`**: binary decision tree splitting on scalar
   coordinates `d_j ≤ t` vs. `t ≤ d_j`, with pure-`Nat` `O(s)` dual verification at every leaf
   (including automatic `1 / 64^2 ≤ gsRatio j` verification for primal `Y = 64` coordinate bounds).

Strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

namespace HermiteSVP.Bkz.SlideDualCutTree

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.SlideDualFastCheck

/-- Shift offset `32 · 2^{24}` allowing pure-`Nat` representation of values in `[-32, +32]`. -/
def CUT_SHIFT : Nat := 536870912

/-- Exact `2^{24}` upper bounds for `log 2`, `log 3`, `log(2173/2000)`, `log(1004/1000)`, `log(10002/10000)`. -/
def LOG2_HI24 : Nat := 11629080
def LOG3_HI24 : Nat := 18431657
def LNC0_HI24 : Nat := 1391864
def LNC1_HI24 : Nat := 66976
def LNC2_HI24 : Nat := 3356

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl

private lemma nat_beq_false' {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma nat_blt_true' {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

private lemma nat_blt_false' {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · have : a < b := Nat.le_of_ble_eq_true hb; omega

private lemma nat_ble_false' {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · have : a ≤ b := Nat.le_of_ble_eq_true hb; omega

/-! ## Section 1: Exact Telescoping `chernoffSR` & 3-Tier `θ_3` Bounds -/

/-- **Exact Telescoping Identity**: for `fP j = (fZ j - 1) / 2`,
`chernoffSR fZ fP u = (1 + u + chernoffHR fZ (u + 1)) / 2`! -/
theorem chernoffSR_eq_half_H (fZ : Nat → ℝ) :
    ∀ u, chernoffSR fZ (fun j => (fZ j - 1) / 2) u = (1 + (u : ℝ) + chernoffHR fZ (u + 1)) / 2
  | 0 => by simp [chernoffSR, chernoffHR]
  | u + 1 => by
      unfold chernoffSR
      rw [chernoffSR_eq_half_H fZ u]
      have hH : chernoffHR fZ (u + 2) = 1 + fZ (u + 1) * chernoffHR fZ (u + 1) := rfl
      rw [hH]
      push_cast
      ring

private theorem exp_5_ge_148 : (148 : ℝ) ≤ Real.exp 5 := by
  have hy : (0 : Rat) ≤ (5 : Rat) / 4 := by norm_num
  have hlow := expLowerRat_le_exp hy 8
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 8 ((5 : Rat) / 4) : ℝ) := by
    have hq : (0 : Rat) ≤ expLowerRat 8 ((5 : Rat) / 4) := by
      norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
    exact_mod_cast hq
  have hpow := pow_le_pow_left₀ hlow_nn hlow 4
  have hrat : (148 : Rat) ≤ (expLowerRat 8 ((5 : Rat) / 4)) ^ 4 := by
    norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have hratR : (148 : ℝ) ≤ ((expLowerRat 8 ((5 : Rat) / 4) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hrat
    simpa only [Rat.cast_pow, Rat.cast_ofNat] using hc
  have hexp4 : (Real.exp (((5 : Rat) / 4 : Rat) : ℝ)) ^ 4 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  exact hratR.trans (hpow.trans_eq hexp4)

/-- Tight telescoping bound: if `exp c * ∏_{j=1}^{s-1} fZ j ≤ exp x`, `c + 5 ≤ x`, and `1 ≤ s ≤ 148`,
then `exp c * chernoffSR fZ (fun j => (fZ j - 1) / 2) (s - 1) ≤ ((s + 1) / 2) * exp x`! -/
theorem exp_mul_chernoffSR_le_half_succ {s : Nat} {c x : ℝ} {fZ : Nat → ℝ}
    (hs1 : 1 ≤ s) (hs148 : s ≤ 148) (hcx : c + 5 ≤ x)
    (hf : ∀ j, 1 ≤ fZ j)
    (hprod : Real.exp c * ∏ j ∈ Finset.Ico 1 s, fZ j ≤ Real.exp x) :
    Real.exp c * chernoffSR fZ (fun j => (fZ j - 1) / 2) (s - 1) ≤
      (((s + 1 : Nat) : ℝ) / 2) * Real.exp x := by
  rw [chernoffSR_eq_half_H]
  have hs_sub : s - 1 + 1 = s := by omega
  have hH := chernoffHR_le_mul_prod fZ hf (s - 1)
  rw [hs_sub] at hH
  have hcast_s : 1 + ((s - 1 : Nat) : ℝ) = (s : ℝ) := by
    have : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs1]; simp
    linarith
  rw [hcast_s]
  have hS_le : (s : ℝ) + chernoffHR fZ s ≤ (s : ℝ) + (s : ℝ) * ∏ j ∈ Finset.Ico 1 s, fZ j := by
    linarith
  have hexp_pos : 0 ≤ Real.exp c := (Real.exp_pos c).le
  have h1 : Real.exp c * (((s : ℝ) + chernoffHR fZ s) / 2) ≤
      ((s : ℝ) * Real.exp c + (s : ℝ) * (Real.exp c * ∏ j ∈ Finset.Ico 1 s, fZ j)) / 2 := by
    have hm := mul_le_mul_of_nonneg_left hS_le hexp_pos
    linarith
  have hs_exp : (s : ℝ) * Real.exp c ≤ Real.exp x := by
    have hsR : (s : ℝ) ≤ 148 := by exact_mod_cast hs148
    calc (s : ℝ) * Real.exp c ≤ 148 * Real.exp c := mul_le_mul_of_nonneg_right hsR hexp_pos
      _ ≤ Real.exp 5 * Real.exp c := mul_le_mul_of_nonneg_right exp_5_ge_148 hexp_pos
      _ = Real.exp (c + 5) := by rw [← Real.exp_add, add_comm]
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hcx
  have h2 : (s : ℝ) * (Real.exp c * ∏ j ∈ Finset.Ico 1 s, fZ j) ≤ (s : ℝ) * Real.exp x :=
    mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg s)
  rw [hs_sub]
  push_cast
  linarith

/-- Keep the cheap suffixes separate instead of bounding all s suffixes by
the full product. This is purely a proof-side improvement. -/
theorem chernoffHR_le_split (fZ : Nat → ℝ) (hf : ∀ j, 1 ≤ fZ j)
    {t s : Nat} (ht : 1 ≤ t) (hts : t ≤ s) :
    chernoffHR fZ s ≤ (t : ℝ) * (∏ j ∈ Finset.Ico 1 s, fZ j) +
      ((s-t : Nat) : ℝ) * (∏ j ∈ Finset.Ico t s, fZ j) := by
  have H : ∀ n : Nat, chernoffHR fZ (t+n) ≤
      (t : ℝ) * (∏ j ∈ Finset.Ico 1 (t+n), fZ j) +
      (n : ℝ) * (∏ j ∈ Finset.Ico t (t+n), fZ j) := by
    intro n
    induction n with
    | zero =>
      have h := chernoffHR_le_mul_prod fZ hf (t-1)
      rw [show t-1+1=t by omega] at h
      simpa using h
    | succ n ih =>
      have hm : 1 ≤ t+n := by omega
      have hrec : chernoffHR fZ (t+n+1) =
          1 + fZ (t+n) * chernoffHR fZ (t+n) := by
        obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (show t+n ≠ 0 by omega)
        rw [hz]; rfl
      have hprod : 1 ≤ ∏ j ∈ Finset.Ico t (t+n+1), fZ j :=
        Finset.one_le_prod₀ (fun j _ => hf j)
      have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ fZ (t+n) from (zero_le_one.trans (hf _)))
      rw [Nat.add_succ, hrec, Finset.prod_Ico_succ_top hm,
        Finset.prod_Ico_succ_top (show t ≤ t+n by omega)]
      push_cast
      rw [Finset.prod_Ico_succ_top (show t ≤ t+n by omega)] at hprod
      nlinarith only [hmul,hprod]
  have h := H (s-t)
  rwa [Nat.add_sub_of_le hts] at h

theorem exp_mul_chernoffSR_le_split {s t : Nat} {c x : ℝ} {fZ : Nat → ℝ}
    (ht : 1 ≤ t) (hts : t ≤ s) (hcx : c+5 ≤ x)
    (hf : ∀ j, 1 ≤ fZ j)
    (hprod : Real.exp c * ∏ j ∈ Finset.Ico 1 s, fZ j ≤ Real.exp x)
    (hsuf : Real.exp c * ∏ j ∈ Finset.Ico t s, fZ j ≤ Real.exp (x-5)) :
    Real.exp c * chernoffSR fZ (fun j => (fZ j-1)/2) (s-1) ≤
      ((148*t + (s-t) + s : Nat) : ℝ) / 296 * Real.exp x := by
  have hs : 1 ≤ s := ht.trans hts
  rw [chernoffSR_eq_half_H, show s-1+1=s by omega]
  have hcast : 1 + ((s-1 : Nat) : ℝ) = (s : ℝ) := by
    rw [Nat.cast_sub hs]; simp
  rw [hcast]
  have hH := chernoffHR_le_split fZ hf ht hts
  have hHm := mul_le_mul_of_nonneg_left hH (Real.exp_pos c).le
  have hsmall : 148 * Real.exp (x-5) ≤ Real.exp x := by
    calc 148 * Real.exp (x-5) ≤ Real.exp 5 * Real.exp (x-5) :=
            mul_le_mul_of_nonneg_right exp_5_ge_148 (Real.exp_pos _).le
      _ = Real.exp x := by rw [← Real.exp_add]; congr 1; ring
  have hc : 148 * Real.exp c ≤ Real.exp x :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show c ≤ x-5 by linarith)) (by norm_num)).trans hsmall
  have hh := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg t)
  have hh' := mul_le_mul_of_nonneg_left hsuf (Nat.cast_nonneg (s-t))
  have hs' := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg s)
  have hsuf' := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (s-t))
  push_cast
  nlinarith only [hHm,hh,hh',hs',hsuf']

private theorem exp_pi_ge_2313' : ((2313 : ℝ) / 100) ≤ Real.exp Real.pi := by
  have hpi : ((314159 : Rat) / 100000 : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hy : (0 : Rat) ≤ (314159 : Rat) / 400000 := by norm_num
  have hlow := expLowerRat_le_exp hy 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((314159 : Rat) / 400000) : ℝ) := by
    have hq : (0 : Rat) ≤ expLowerRat 7 ((314159 : Rat) / 400000) := by
      norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
    exact_mod_cast hq
  have hpow := pow_le_pow_left₀ hlow_nn hlow 4
  have hrat : (2313 : Rat) / 100 ≤ (expLowerRat 7 ((314159 : Rat) / 400000)) ^ 4 := by
    norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have hratR : ((2313 : ℝ) / 100) ≤ ((expLowerRat 7 ((314159 : Rat) / 400000) : ℝ)) ^ 4 := by
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat
  have hexp4 : (Real.exp (((314159 : Rat) / 400000 : Rat) : ℝ)) ^ 4 =
      Real.exp (((314159 : Rat) / 100000 : Rat) : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  exact hratR.trans (hpow.trans (hexp4.le.trans (Real.exp_le_exp.mpr (by simpa [Rat.cast_div, Rat.cast_ofNat] using hpi))))

theorem theta3_two_pi_le : theta3 (2 * Real.pi) ≤ (1004 : ℝ) / 1000 := by
  have hexp2 : (534 : ℝ) ≤ Real.exp (2 * Real.pi) := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2313 / 100) exp_pi_ge_2313' 2
    rw [← Real.exp_nat_mul] at hsq
    have hnum : (534 : ℝ) ≤ ((2313 : ℝ) / 100) ^ 2 := by norm_num
    have heq : ((2 : Nat) : ℝ) * Real.pi = 2 * Real.pi := by norm_num
    rw [heq] at hsq; exact hnum.trans hsq
  have h := theta3_le_of_exp_lower (by positivity : (0 : ℝ) < 2 * Real.pi) (by norm_num : (1 : ℝ) < 534) hexp2
  have hnum : (1 : ℝ) + 2 * (534 : ℝ) ^ 2 / ((534 : ℝ) ^ 3 - 1) ≤ (1004 : ℝ) / 1000 := by norm_num
  exact h.trans hnum

theorem theta3_three_pi_le : theta3 (3 * Real.pi) ≤ (10002 : ℝ) / 10000 := by
  have hexp3 : (12374 : ℝ) ≤ Real.exp (3 * Real.pi) := by
    have hcu := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2313 / 100) exp_pi_ge_2313' 3
    rw [← Real.exp_nat_mul] at hcu
    have hnum : (12374 : ℝ) ≤ ((2313 : ℝ) / 100) ^ 3 := by norm_num
    have heq : ((3 : Nat) : ℝ) * Real.pi = 3 * Real.pi := by norm_num
    rw [heq] at hcu; exact hnum.trans hcu
  have h := theta3_le_of_exp_lower (by positivity : (0 : ℝ) < 3 * Real.pi) (by norm_num : (1 : ℝ) < 12374) hexp3
  have hnum : (1 : ℝ) + 2 * (12374 : ℝ) ^ 2 / ((12374 : ℝ) ^ 3 - 1) ≤ (10002 : ℝ) / 10000 := by norm_num
  exact h.trans hnum

theorem log_2_le_hi24 : Real.log 2 ≤ (LOG2_HI24 : ℝ) / 16777216 := by
  unfold LOG2_HI24
  have hy : (0 : Rat) ≤ (11629080 : Rat) / 16777216 := by norm_num
  have hlow := expLowerRat_le_exp hy 11
  have hrat : (2 : Rat) ≤ expLowerRat 11 ((11629080 : Rat) / 16777216) := by
    norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have hratR : (2 : ℝ) ≤ (expLowerRat 11 ((11629080 : Rat) / 16777216) : ℝ) := by
    simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat
  have hle : (2 : ℝ) ≤ Real.exp ((11629080 : ℝ) / 16777216) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using hratR.trans hlow
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hle

theorem log_3_le_hi24 : Real.log 3 ≤ (LOG3_HI24 : ℝ) / 16777216 := by
  unfold LOG3_HI24
  have hy : (0 : Rat) ≤ (18431657 : Rat) / 33554432 := by norm_num
  have hlow := expLowerRat_le_exp hy 9
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 9 ((18431657 : Rat) / 33554432) : ℝ) := by
    have hq : (0 : Rat) ≤ expLowerRat 9 ((18431657 : Rat) / 33554432) := by
      norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
    exact_mod_cast hq
  have hpow := pow_le_pow_left₀ hlow_nn hlow 2
  have hrat : (3 : Rat) ≤ (expLowerRat 9 ((18431657 : Rat) / 33554432)) ^ 2 := by
    norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have hratR : (3 : ℝ) ≤ ((expLowerRat 9 ((18431657 : Rat) / 33554432) : ℝ)) ^ 2 := by
    simpa only [Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat
  have hexp2 : (Real.exp (((18431657 : Rat) / 33554432 : Rat) : ℝ)) ^ 2 =
      Real.exp ((18431657 : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (hratR.trans (hpow.trans_eq hexp2))

theorem log_1004_div_1000_le : Real.log ((1004 : ℝ) / 1000) ≤ (LNC1_HI24 : ℝ) / 16777216 := by
  unfold LNC1_HI24
  have hy : (0 : Rat) ≤ (66976 : Rat) / 16777216 := by norm_num
  have hlow := expLowerRat_le_exp hy 4
  have hrat : (1004 : Rat) / 1000 ≤ expLowerRat 4 ((66976 : Rat) / 16777216) := by
    norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have hratR : ((1004 : ℝ) / 1000) ≤ (expLowerRat 4 ((66976 : Rat) / 16777216) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by simpa [Rat.cast_div, Rat.cast_ofNat] using hratR.trans hlow)

theorem log_10002_div_10000_le : Real.log ((10002 : ℝ) / 10000) ≤ (LNC2_HI24 : ℝ) / 16777216 := by
  unfold LNC2_HI24
  have hy : (0 : Rat) ≤ (3356 : Rat) / 16777216 := by norm_num
  have hlow := expLowerRat_le_exp hy 4
  have hrat : (10002 : Rat) / 10000 ≤ expLowerRat 4 ((3356 : Rat) / 16777216) := by
    norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have hratR : ((10002 : ℝ) / 10000) ≤ (expLowerRat 4 ((3356 : Rat) / 16777216) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by simpa [Rat.cast_div, Rat.cast_ofNat] using hratR.trans hlow)

/-- Generic symmetric far-field `θ_3` bound: for `k ≥ 1`, if `|log(π/t)| ≥ log k` and `θ_3(k·π) ≤ C`,
then `θ_3(t) ≤ C · exp(max 0 (log(π/t)) / 2)`. -/
private theorem theta3_le_far_mul_exp_half_posPart {t k C : ℝ} (ht : 0 < t) (hk : 1 ≤ k)
    (hC : theta3 (k * Real.pi) ≤ C)
    (hfar : Real.log (Real.pi / t) ≤ -Real.log k ∨ Real.log k ≤ Real.log (Real.pi / t)) :
    theta3 t ≤ C * Real.exp (max 0 (Real.log (Real.pi / t)) / 2) := by
  have hk_pos : 0 < k := by linarith
  rcases hfar with hle | hge
  · have hlog_np : Real.log (Real.pi / t) ≤ 0 := by
      have : 0 ≤ Real.log k := Real.log_nonneg hk
      linarith
    have hdiv : Real.pi / t ≤ k⁻¹ := by
      have h1 := Real.exp_le_exp.mpr hle
      rw [Real.exp_log (div_pos Real.pi_pos ht), Real.exp_neg, Real.exp_log hk_pos] at h1
      exact h1
    have ht_ge : k * Real.pi ≤ t := by
      have h1 : Real.pi / t ≤ 1 / k := by simpa [one_div] using hdiv
      rw [div_le_div_iff₀ ht hk_pos] at h1
      linarith
    rw [max_eq_left hlog_np, zero_div, Real.exp_zero, mul_one]
    exact (theta3_antitone (mul_pos hk_pos Real.pi_pos) ht_ge).trans hC
  · have hlog_nn : 0 ≤ Real.log (Real.pi / t) := (Real.log_nonneg hk).trans hge
    have hdiv : k ≤ Real.pi / t := by
      have h1 := Real.exp_le_exp.mpr hge
      rw [Real.exp_log hk_pos, Real.exp_log (div_pos Real.pi_pos ht)] at h1
      exact h1
    have hdual_ge : k * Real.pi ≤ Real.pi ^ 2 / t := by
      have hmul := mul_le_mul_of_nonneg_right hdiv Real.pi_pos.le
      have heq : Real.pi / t * Real.pi = Real.pi ^ 2 / t := by ring
      rwa [heq] at hmul
    have hsqrt_eq : Real.sqrt (Real.pi / t) = Real.exp (Real.log (Real.pi / t) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos Real.pi_pos ht)]; ring_nf
    rw [max_eq_right hlog_nn, theta3_eq_dual ht, hsqrt_eq, mul_comm]
    have hth := (theta3_antitone (mul_pos hk_pos Real.pi_pos) hdual_ge).trans hC
    exact mul_le_mul_of_nonneg_right hth (Real.exp_pos _).le

def tierLnC24 (tier : Nat) : Nat :=
  match tier with
  | 2 => LNC2_HI24
  | 1 => LNC1_HI24
  | _ => LNC0_HI24

theorem theta3_le_exp_tier {t : ℝ} (ht : 0 < t) (tier : Nat)
    (hok : match tier with
      | 2 => Real.log (Real.pi / t) ≤ -(LOG3_HI24 : ℝ) / 16777216 ∨ (LOG3_HI24 : ℝ) / 16777216 ≤ Real.log (Real.pi / t)
      | 1 => Real.log (Real.pi / t) ≤ -(LOG2_HI24 : ℝ) / 16777216 ∨ (LOG2_HI24 : ℝ) / 16777216 ≤ Real.log (Real.pi / t)
      | _ => True) :
    theta3 t ≤ Real.exp ((tierLnC24 tier : ℝ) / 16777216) * Real.exp (max 0 (Real.log (Real.pi / t)) / 2) := by
  match tier with
  | 2 =>
    have hfar : Real.log (Real.pi / t) ≤ -Real.log 3 ∨ Real.log 3 ≤ Real.log (Real.pi / t) := by
      rcases hok with h | h
      · left; linarith [log_3_le_hi24]
      · right; linarith [log_3_le_hi24]
    have h1 := theta3_le_far_mul_exp_half_posPart ht (by norm_num : (1 : ℝ) ≤ 3) theta3_three_pi_le hfar
    have hC : ((10002 : ℝ) / 10000) ≤ Real.exp ((LNC2_HI24 : ℝ) / 16777216) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp log_10002_div_10000_le
    exact h1.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  | 1 =>
    have hfar : Real.log (Real.pi / t) ≤ -Real.log 2 ∨ Real.log 2 ≤ Real.log (Real.pi / t) := by
      rcases hok with h | h
      · left; linarith [log_2_le_hi24]
      · right; linarith [log_2_le_hi24]
    have h1 := theta3_le_far_mul_exp_half_posPart ht (by norm_num : (1 : ℝ) ≤ 2) theta3_two_pi_le hfar
    have hC : ((1004 : ℝ) / 1000) ≤ Real.exp ((LNC1_HI24 : ℝ) / 16777216) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp log_1004_div_1000_le
    exact h1.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  | 0 =>
    have h1 := theta3_le_pi_mul_exp_half_posPart ht
    have hC : ((2173 : ℝ) / 2000) ≤ Real.exp ((LNC0_HI24 : ℝ) / 16777216) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp log_2173_div_2000_le
    exact h1.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  | _ + 3 =>
    have h1 := theta3_le_pi_mul_exp_half_posPart ht
    have hC : ((2173 : ℝ) / 2000) ≤ Real.exp ((LNC0_HI24 : ℝ) / 16777216) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp log_2173_div_2000_le
    exact h1.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)

/-! ## Section 2: Pure-`Nat` `O(s)` Cut-Augmented Telescoping Verifier -/

/-- Cut predicate on `d : Nat → ℝ`:
`(idx, true, cutNat)` means `d idx ≤ (cutNat - CUT_SHIFT) / 2^{24}`;
`(idx, false, cutNat)` means `(cutNat - CUT_SHIFT) / 2^{24} ≤ d idx`. -/
def CutsHold (s : Nat) (d : Nat → ℝ) : List (Nat × Bool × Nat) → Prop
  | [] => True
  | (idx, isUpper, cutNat) :: rest =>
      1 ≤ idx ∧ idx < s ∧
      (if isUpper then d idx ≤ ((cutNat : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
       else ((cutNat : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d idx) ∧
      CutsHold s d rest

def cutPosAt (j : Nat) : List (Nat × Bool × Nat) → List Nat → Nat
  | (idx, isUpper, _) :: cs, v :: vs =>
      let cur := match isUpper with
        | true => match Nat.beq idx j with | true => v | false => 0
        | false => 0
      Nat.add cur (cutPosAt j cs vs)
  | _, _ => 0

def cutNegAt (j : Nat) : List (Nat × Bool × Nat) → List Nat → Nat
  | (idx, isUpper, _) :: cs, v :: vs =>
      let cur := match isUpper with
        | false => match Nat.beq idx j with | true => v | false => 0
        | true => 0
      Nat.add cur (cutNegAt j cs vs)
  | _, _ => 0

def cutRhsSum : List (Nat × Bool × Nat) → List Nat → Nat
  | (_, isUpper, cutNat) :: cs, v :: vs =>
      let term := match isUpper with
        | true => Nat.mul v cutNat
        | false => Nat.mul v CUT_SHIFT
      Nat.add term (cutRhsSum cs vs)
  | _, _ => 0

def cutLhsShiftSum : List (Nat × Bool × Nat) → List Nat → Nat
  | (_, isUpper, cutNat) :: cs, v :: vs =>
      let term := match isUpper with
        | true => Nat.mul v CUT_SHIFT
        | false => Nat.mul v cutNat
      Nat.add term (cutLhsShiftSum cs vs)
  | _, _ => 0

private lemma cut_lin_sum_eq (s : Nat) (d : Nat → ℝ) :
    ∀ (cuts : List (Nat × Bool × Nat)) (mC : List Nat),
      CutsHold s d cuts →
      (∑ r ∈ Finset.Ico 1 s, ((cutPosAt r cuts mC : ℝ) - (cutNegAt r cuts mC : ℝ)) * d r) ≤
        ((cutRhsSum cuts mC : ℝ) - (cutLhsShiftSum cuts mC : ℝ)) / 16777216
  | [], _, _ => by simp [cutPosAt, cutNegAt, cutRhsSum, cutLhsShiftSum]
  | _, [], _ => by simp [cutPosAt, cutNegAt, cutRhsSum, cutLhsShiftSum]
  | (idx, isUpper, cutNat) :: cs, v :: vs, ⟨hidx1, hidxs, hbound, hrest⟩ => by
      have ih := cut_lin_sum_eq s d cs vs hrest
      have hsplit :
          (∑ r ∈ Finset.Ico 1 s, ((cutPosAt r ((idx, isUpper, cutNat) :: cs) (v :: vs) : ℝ) -
            (cutNegAt r ((idx, isUpper, cutNat) :: cs) (v :: vs) : ℝ)) * d r) =
          (if isUpper then (v : ℝ) * d idx else -(v : ℝ) * d idx) +
          (∑ r ∈ Finset.Ico 1 s, ((cutPosAt r cs vs : ℝ) - (cutNegAt r cs vs : ℝ)) * d r) := by
        have hterm : ∀ r ∈ Finset.Ico 1 s,
            ((cutPosAt r ((idx, isUpper, cutNat) :: cs) (v :: vs) : ℝ) -
              (cutNegAt r ((idx, isUpper, cutNat) :: cs) (v :: vs) : ℝ)) * d r =
            (if r = idx then (if isUpper then (v : ℝ) * d r else -(v : ℝ) * d r) else 0) +
            ((cutPosAt r cs vs : ℝ) - (cutNegAt r cs vs : ℝ)) * d r := by
          intro r _
          conv_lhs => unfold cutPosAt cutNegAt
          cases isUpper with
          | true =>
            by_cases hri : idx = r
            · subst hri; simp only [Nat.beq_refl, nat_add_eq, ↓reduceIte, Nat.cast_add, Nat.zero_add]; ring
            · simp only [nat_beq_false' hri, Ne.symm hri, nat_add_eq, ↓reduceIte, zero_add]
          | false =>
            by_cases hri : idx = r
            · subst hri; simp only [Nat.beq_refl, nat_add_eq, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.zero_add]; ring
            · simp only [nat_beq_false' hri, Ne.symm hri, nat_add_eq, Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single idx]
        · simp
        · intro r _ hr; simp [hr]
        · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hidx1, hidxs⟩) hnot
      rw [hsplit]
      unfold cutRhsSum cutLhsShiftSum
      cases isUpper with
      | true =>
        simp only [↓reduceIte, nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul] at hbound ⊢
        have hv := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg v)
        linarith [show (v : ℝ) * (((cutNat : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) =
          ((v : ℝ) * (cutNat : ℝ) - (v : ℝ) * (CUT_SHIFT : ℝ)) / 16777216 by ring]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul] at hbound ⊢
        have hv := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg v)
        linarith [show (v : ℝ) * (((cutNat : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) =
          ((v : ℝ) * (cutNat : ℝ) - (v : ℝ) * (CUT_SHIFT : ℝ)) / 16777216 by ring]

/-- Fast pure-`Nat` `O(s)` telescoping loop with arbitrary `stop` (`min pbCap s`) and active cuts. -/
def slideCutTeleLoop (s β₁ stop Lb D vP0 vPb : Nat) (cuts : List (Nat × Bool × Nat)) (mC : List Nat) :
    Nat → Nat → WeightSpec → Nat → Nat → Nat → Nat → List (Nat × Nat) → Option Nat
  | 0, _, _, _, _, _, sumQ, _ => some sumQ
  | Nat.succ rem, j, ws, qCur, winL, winR, sumQ, curD =>
      let (wP, wN, ws') := weightAt ws j
      let (uj, curD') := popAt j curD
      let posC := cutPosAt j cuts mC
      let negC := cutNegAt j cuts mC
      match Nat.ble 2 j with
      | true =>
        match Nat.ble j β₁ with
        | true =>
          match Nat.ble uj winL with
          | true =>
            let winL' := Nat.sub winL uj
            let posPb := match Nat.beq j (Nat.sub β₁ 1) with | true => Nat.mul (Nat.sub Lb 1) vPb | false => 0
            let posD := match Nat.blt j β₁ with | true => winL' | false => winR
            let negP0 := match Nat.blt j β₁ with | true => vP0 | false => 0
            let negPb := match Nat.ble β₁ j with | true => (match Nat.blt j stop with | true => vPb | false => 0) | false => 0
            let negD := Nat.mul (Nat.sub j 1) uj
            let addTerm := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul D wP) negP0) negPb) negD) negC
            let subTerm := Nat.add (Nat.add (Nat.add (Nat.mul D wN) posPb) posD) posC
            match Nat.ble subTerm (Nat.add qCur addTerm) with
            | true =>
              slideCutTeleLoop s β₁ stop Lb D vP0 vPb cuts mC rem (Nat.add j 1) ws'
                (Nat.sub (Nat.add qCur addTerm) subTerm) winL' winR (Nat.add sumQ qCur) curD'
            | false => none
          | false => none
        | false =>
          match Nat.ble uj winR with
          | true =>
            let winR' := Nat.sub winR uj
            let posPb := match Nat.beq j (Nat.sub β₁ 1) with | true => Nat.mul (Nat.sub Lb 1) vPb | false => 0
            let posD := winR'
            let negPb := match Nat.ble β₁ j with | true => (match Nat.blt j stop with | true => vPb | false => 0) | false => 0
            let negD := Nat.mul (Nat.sub j β₁) uj
            let addTerm := Nat.add (Nat.add (Nat.add (Nat.mul D wP) negPb) negD) negC
            let subTerm := Nat.add (Nat.add (Nat.add (Nat.mul D wN) posPb) posD) posC
            match Nat.ble subTerm (Nat.add qCur addTerm) with
            | true =>
              slideCutTeleLoop s β₁ stop Lb D vP0 vPb cuts mC rem (Nat.add j 1) ws'
                (Nat.sub (Nat.add qCur addTerm) subTerm) winL winR' (Nat.add sumQ qCur) curD'
            | false => none
          | false => none
      | false =>
        let posPb := match Nat.beq j (Nat.sub β₁ 1) with | true => Nat.mul (Nat.sub Lb 1) vPb | false => 0
        let posD := winL
        let negP0 := vP0
        let addTerm := Nat.add (Nat.add (Nat.mul D wP) negP0) negC
        let subTerm := Nat.add (Nat.add (Nat.add (Nat.mul D wN) posPb) posD) posC
        match Nat.ble subTerm (Nat.add qCur addTerm) with
        | true =>
          slideCutTeleLoop s β₁ stop Lb D vP0 vPb cuts mC rem (Nat.add j 1) ws'
            (Nat.sub (Nat.add qCur addTerm) subTerm) winL winR (Nat.add sumQ qCur) curD'
        | false => none

/-- Pure-`Nat` check certifying `D * ∑_{j=1}^{s-1} w(j) * d(j) ≤ (rhsPos - rhsNeg) / 2^{24}`
on `SlideDualProfileCap s β₁ pbCap slackNat d` under active `cuts`. -/
def slideCutTeleCheckNat (s β₁ pbCap slackNat D : Nat) (w : WeightSpec)
    (cuts : List (Nat × Bool × Nat)) (t0 vP0 vPb : Nat) (mD : List (Nat × Nat)) (mC : List Nat)
    (rhsPos rhsNeg : Nat) : Bool :=
  match Nat.ble 2 β₁ && Nat.ble β₁ 96 && Nat.blt β₁ pbCap && Nat.ble pbCap (Nat.sub (Nat.mul 2 β₁) 1) &&
      Nat.blt β₁ s && Nat.ble s (Nat.mul 2 β₁) && isSortedBoundFast 2 s mD with
  | false => false
  | true =>
    let stop := match Nat.ble pbCap s with | true => pbCap | false => s
    let Lb := Nat.sub stop (Nat.sub β₁ 1)
    let winL0 := sumLeftFast β₁ mD
    let winR0 := sumRightFast β₁ s mD
    match slideCutTeleLoop s β₁ stop Lb D vP0 vPb cuts mC (Nat.sub s 1) 1 w t0 winL0 winR0 0 mD with
    | some sumQ =>
        let rhsP0 := Nat.mul (Nat.mul vP0 β₁) (Nat.add (lnGbCENat96Fast β₁) slackNat)
        let rhsPb := Nat.mul (Nat.mul vPb Lb) (Nat.add (lnGbCENat96Fast Lb) slackNat)
        let rhsD := rhsDualSlideFast β₁ slackNat mD
        let rhsC := cutRhsSum cuts mC
        let lhsSh := cutLhsShiftSum cuts mC
        Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul sumQ 5051776) rhsP0) rhsPb) rhsD) rhsC) rhsNeg)
          (Nat.add rhsPos lhsSh)
    | none => false

/-! ### Soundness Proof for `slideCutTeleCheckNat` -/

private lemma weightAt_spec'' (ws : WeightSpec) (j : Nat) :
    let (wP, wN, ws') := weightAt ws j
    weightValR ws j j = (wP : ℝ) - (wN : ℝ) ∧
      ∀ r, j < r → weightValR ws' (j + 1) r = weightValR ws j r := by
  cases ws with
  | unitNeg t =>
    refine ⟨?_, fun _ _ => rfl⟩; simp only [weightAt, weightValR]
    by_cases h : j = t
    · subst h; simp [Nat.beq_refl]
    · simp [h, nat_beq_false' h]
  | unitPos t =>
    refine ⟨?_, fun _ _ => rfl⟩; simp only [weightAt, weightValR]
    by_cases h : j = t
    · subst h; simp [Nat.beq_refl]
    · simp [h, nat_beq_false' h]
  | negList alphas =>
    cases alphas with
    | nil => refine ⟨by simp [weightAt, weightValR], fun _ _ => by simp [weightAt, weightValR]⟩
    | cons a rest =>
      refine ⟨by simp [weightAt, weightValR], fun r hr => ?_⟩
      simp only [weightAt, weightValR]
      rw [show r - j = (r - (j + 1)) + 1 by omega]; simp [List.getD]

private lemma isSortedFrom_mono'' {lo₁ lo₂ : Nat} {l : List (Nat × Nat)}
    (hle : lo₁ ≤ lo₂) (hs : isSortedFrom lo₂ l = true) : isSortedFrom lo₁ l = true := by
  cases l with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨i, v⟩
    unfold isSortedFrom at hs ⊢; simp only [Bool.and_eq_true] at hs ⊢
    exact ⟨Nat.ble_eq_true_of_le (hle.trans (Nat.le_of_ble_eq_true hs.1)), hs.2⟩

private lemma lookupNat_eq_zero_of_lt'' {lo k : Nat} {l : List (Nat × Nat)}
    (hs : isSortedFrom lo l = true) (hk : k < lo) : lookupNat k l = 0 := by
  induction l generalizing lo with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, v⟩
    unfold isSortedFrom at hs; simp only [Bool.and_eq_true] at hs
    have hli : lo ≤ i := Nat.le_of_ble_eq_true hs.1
    unfold lookupNat; rw [nat_beq_false' (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih hs.2 (by omega)

private lemma popAt_spec'' {j : Nat} {l : List (Nat × Nat)} (hs : isSortedFrom j l = true) :
    (popAt j l).1 = lookupNat j l ∧
      isSortedFrom (j + 1) (popAt j l).2 = true ∧
      (∀ k, j < k → lookupNat k (popAt j l).2 = lookupNat k l) := by
  cases l with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons p rest =>
    rcases p with ⟨i, v⟩
    unfold isSortedFrom at hs; simp only [Bool.and_eq_true] at hs
    have hji : j ≤ i := Nat.le_of_ble_eq_true hs.1
    by_cases heq : i = j
    · subst heq
      refine ⟨by simp [popAt, lookupNat], by simpa [popAt, Nat.beq_refl] using hs.2, fun k hk => ?_⟩
      simp [popAt, lookupNat, nat_beq_false' (show i ≠ k by omega)]
    · have hbeq : Nat.beq i j = false := nat_beq_false' heq
      refine ⟨?_, ?_, fun k _ => by simp [popAt, hbeq]⟩
      · simp only [popAt, lookupNat, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact (lookupNat_eq_zero_of_lt'' hs.2 (by omega)).symm
      · simp only [popAt, hbeq, Bool.false_eq_true, ↓reduceIte]
        unfold isSortedFrom; simp only [Bool.and_eq_true]
        exact ⟨Nat.ble_eq_true_of_le (by omega), hs.2⟩

private lemma isSortedBoundFast_spec :
    ∀ (lo s : Nat) (mD : List (Nat × Nat)),
      isSortedBoundFast lo s mD = true →
      isSortedFrom lo mD = true ∧ (∀ k, s ≤ k → lookupNat k mD = 0)
  | _, _, [], _ => ⟨rfl, fun _ _ => rfl⟩
  | lo, s, (i, u) :: rest, h => by
      unfold isSortedBoundFast at h
      cases hlo : Nat.ble lo i with
      | false => simp [hlo] at h
      | true =>
        cases his : Nat.blt i s with
        | false => simp [hlo, his] at h
        | true =>
          simp only [hlo, his, nat_add_eq] at h
          have hi_lt : i < s := Nat.le_of_ble_eq_true his
          have ⟨hsort_r, hbound_r⟩ := isSortedBoundFast_spec (i + 1) s rest h
          refine ⟨by unfold isSortedFrom; simp [hlo, hsort_r], fun k hk => ?_⟩
          unfold lookupNat; rw [nat_beq_false' (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact hbound_r k hk

private lemma sumLeftFast_eq_sum {β₁ : Nat} :
    ∀ (l : List (Nat × Nat)) (lo : Nat), isSortedFrom lo l = true →
      sumLeftFast β₁ l = ∑ i ∈ Finset.Icc lo β₁, lookupNat i l
  | [], lo, _ => by simp [sumLeftFast, lookupNat]
  | (i, u) :: rest, lo, hs => by
      unfold isSortedFrom at hs; simp only [Bool.and_eq_true] at hs
      have hloi : lo ≤ i := Nat.le_of_ble_eq_true hs.1
      unfold sumLeftFast; rw [sumLeftFast_eq_sum rest (i + 1) hs.2]
      by_cases hib : i ≤ β₁
      · rw [Nat.ble_eq_true_of_le hib]; simp only [nat_add_eq]
        have hsplit : Finset.Icc lo β₁ = Finset.Ico lo i ∪ insert i (Finset.Icc (i + 1) β₁) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert]; omega
        have hdisj : Disjoint (Finset.Ico lo i) (insert i (Finset.Icc (i + 1) β₁)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_Ico] at hx1; simp only [Finset.mem_insert, Finset.mem_Icc] at hx2; omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
        have hleft0 : ∑ x ∈ Finset.Ico lo i, lookupNat x ((i, u) :: rest) = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          have hsi : isSortedFrom i ((i, u) :: rest) = true := by unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
          exact lookupNat_eq_zero_of_lt'' hsi (Finset.mem_Ico.mp hx).2
        have hmid : lookupNat i ((i, u) :: rest) = u := by simp [lookupNat]
        have hright : ∑ x ∈ Finset.Icc (i + 1) β₁, lookupNat x ((i, u) :: rest) =
            ∑ x ∈ Finset.Icc (i + 1) β₁, lookupNat x rest := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [lookupNat, nat_beq_false' (show i ≠ x by have := (Finset.mem_Icc.mp hx).1; omega)]
        rw [hleft0, hmid, hright]; omega
      · rw [nat_ble_false' (by omega)]
        have hempty : Finset.Icc (i + 1) β₁ = ∅ := by ext x; simp; omega
        rw [hempty, Finset.sum_empty]; symm; apply Finset.sum_eq_zero; intro x hx
        have hsi : isSortedFrom i ((i, u) :: rest) = true := by unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
        exact lookupNat_eq_zero_of_lt'' hsi (by have := (Finset.mem_Icc.mp hx).2; omega)

private lemma sumRightFast_eq_sum {β₁ s : Nat} :
    ∀ (l : List (Nat × Nat)) (lo : Nat), isSortedFrom lo l = true →
      sumRightFast β₁ s l = ∑ i ∈ Finset.Ico (max lo (β₁ + 1)) s, lookupNat i l
  | [], lo, _ => by simp [sumRightFast, lookupNat]
  | (i, u) :: rest, lo, hs => by
      unfold isSortedFrom at hs; simp only [Bool.and_eq_true] at hs
      have hloi : lo ≤ i := Nat.le_of_ble_eq_true hs.1
      unfold sumRightFast; rw [sumRightFast_eq_sum rest (i + 1) hs.2]
      by_cases hi : β₁ < i ∧ i < s
      · rw [nat_blt_true' hi.1, nat_blt_true' hi.2]; simp only [nat_add_eq]
        rw [show max (i + 1) (β₁ + 1) = i + 1 by omega]
        have hsplit : Finset.Ico (max lo (β₁ + 1)) s = Finset.Ico (max lo (β₁ + 1)) i ∪ insert i (Finset.Ico (i + 1) s) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
        have hdisj : Disjoint (Finset.Ico (max lo (β₁ + 1)) i) (insert i (Finset.Ico (i + 1) s)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_Ico] at hx1; simp only [Finset.mem_insert, Finset.mem_Ico] at hx2; omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
        have hleft0 : ∑ x ∈ Finset.Ico (max lo (β₁ + 1)) i, lookupNat x ((i, u) :: rest) = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          have hsi : isSortedFrom i ((i, u) :: rest) = true := by unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
          exact lookupNat_eq_zero_of_lt'' hsi (Finset.mem_Ico.mp hx).2
        have hmid : lookupNat i ((i, u) :: rest) = u := by simp [lookupNat]
        have hright : ∑ x ∈ Finset.Ico (i + 1) s, lookupNat x ((i, u) :: rest) =
            ∑ x ∈ Finset.Ico (i + 1) s, lookupNat x rest := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [lookupNat, nat_beq_false' (show i ≠ x by have := (Finset.mem_Ico.mp hx).1; omega)]
        rw [hleft0, hmid, hright]; omega
      · by_cases hi1 : i ≤ β₁
        · rw [nat_blt_false' hi1, show max lo (β₁ + 1) = β₁ + 1 by omega, show max (i + 1) (β₁ + 1) = β₁ + 1 by omega]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [lookupNat, nat_beq_false' (show i ≠ x by have := (Finset.mem_Ico.mp hx).1; omega)]
        · have his : s ≤ i := by omega
          rw [nat_blt_true' (by omega), nat_blt_false' his]
          have hempty : Finset.Ico (max (i + 1) (β₁ + 1)) s = ∅ := by ext x; simp; omega
          rw [hempty, Finset.sum_empty]; symm; apply Finset.sum_eq_zero; intro x hx
          have hsi : isSortedFrom i ((i, u) :: rest) = true := by unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
          exact lookupNat_eq_zero_of_lt'' hsi (by have := (Finset.mem_Ico.mp hx).2; omega)

private lemma rhsDualSlideFast_eq_sum {β₁ slackNat s : Nat} (hβ96 : β₁ ≤ 96) (hs : s ≤ 2 * β₁) :
    ∀ (l : List (Nat × Nat)) (lo : Nat), isSortedBoundFast lo s l = true →
      rhsDualSlideFast β₁ slackNat l =
        ∑ i ∈ Finset.Ico lo s,
          let L := if i ≤ β₁ then i else i + 1 - β₁
          lookupNat i l * L * (lnGbCENat96 L + slackNat)
  | [], lo, _ => by simp [rhsDualSlideFast, lookupNat]
  | (i, u) :: rest, lo, h => by
      have ⟨hsort_all, _⟩ := isSortedBoundFast_spec lo s ((i, u) :: rest) h
      unfold isSortedBoundFast at h
      cases hlo : Nat.ble lo i with
      | false => simp [hlo] at h
      | true =>
        cases his : Nat.blt i s with
        | false => simp [hlo, his] at h
        | true =>
          simp only [hlo, his, nat_add_eq] at h
          have hloi : lo ≤ i := Nat.le_of_ble_eq_true hlo
          have hilt : i < s := Nat.le_of_ble_eq_true his
          have ih := rhsDualSlideFast_eq_sum (slackNat := slackNat) hβ96 hs rest (i + 1) h
          unfold rhsDualSlideFast
          rw [ih]
          have hterm_eq :
              (u.mul (match i.ble β₁ with | true => i | false => (i.add 1).sub β₁)).mul
                ((lnGbCENat96Fast (match i.ble β₁ with | true => i | false => (i.add 1).sub β₁)).add slackNat) =
              u * (if i ≤ β₁ then i else i + 1 - β₁) *
                (lnGbCENat96 (if i ≤ β₁ then i else i + 1 - β₁) + slackNat) := by
            by_cases hib : i ≤ β₁
            · have hble : i.ble β₁ = true := Nat.ble_eq_true_of_le hib
              simp only [hble, hib, ↓reduceIte, nat_add_eq, nat_mul_eq]
              rw [lnGbCENat96Fast_eq (by omega)]
            · have hble : i.ble β₁ = false := nat_ble_false' (by omega)
              have hL96 : i + 1 - β₁ ≤ 96 := by omega
              simp only [hble, hib, ↓reduceIte, nat_add_eq, nat_sub_eq, nat_mul_eq]
              rw [lnGbCENat96Fast_eq hL96]
          rw [nat_add_eq]
          refine (congrArg (· + _) hterm_eq).trans ?_
          have hsplit : Finset.Ico lo s = Finset.Ico lo i ∪ insert i (Finset.Ico (i + 1) s) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
          have hdisj : Disjoint (Finset.Ico lo i) (insert i (Finset.Ico (i + 1) s)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_Ico] at hx1; simp only [Finset.mem_insert, Finset.mem_Ico] at hx2; omega
          rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
          have hleft0 : ∑ x ∈ Finset.Ico lo i,
              lookupNat x ((i, u) :: rest) * (if x ≤ β₁ then x else x + 1 - β₁) *
                (lnGbCENat96 (if x ≤ β₁ then x else x + 1 - β₁) + slackNat) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hsi : isSortedFrom i ((i, u) :: rest) = true := by
              unfold isSortedFrom at hsort_all ⊢; simp only [Bool.and_eq_true] at hsort_all ⊢
              exact ⟨Nat.ble_eq_true_of_le le_rfl, hsort_all.2⟩
            rw [lookupNat_eq_zero_of_lt'' hsi (Finset.mem_Ico.mp hx).2]; simp
          have hmid : lookupNat i ((i, u) :: rest) = u := by simp [lookupNat]
          have hright : ∑ x ∈ Finset.Ico (i + 1) s,
              lookupNat x ((i, u) :: rest) * (if x ≤ β₁ then x else x + 1 - β₁) *
                (lnGbCENat96 (if x ≤ β₁ then x else x + 1 - β₁) + slackNat) =
              ∑ x ∈ Finset.Ico (i + 1) s,
              lookupNat x rest * (if x ≤ β₁ then x else x + 1 - β₁) *
                (lnGbCENat96 (if x ≤ β₁ then x else x + 1 - β₁) + slackNat) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            simp [lookupNat, nat_beq_false' (show i ≠ x by have := (Finset.mem_Ico.mp hx).1; omega)]
          dsimp only
          rw [hleft0, hmid, hright, zero_add]

private theorem slideCutTeleLoop_sound {s β₁ pbCap D vP0 vPb : Nat}
    {mD : List (Nat × Nat)} {cuts : List (Nat × Bool × Nat)} {mC : List Nat} {d : Nat → ℝ}
    (hβ : 2 ≤ β₁) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁)
    (hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (5051776 : ℝ) / 16777216)
    (htrim : d (s - 1) ≤ 0) :
    let stop := min pbCap s
    let Lb := stop - (β₁ - 1)
    let bkzCoeff : Nat → ℝ := fun j =>
      (if j = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) +
      (if j < β₁ then ((∑ i ∈ Finset.Icc (max 2 (j + 1)) β₁, lookupNat i mD : Nat) : ℝ)
        else ((∑ i ∈ Finset.Ico (j + 1) s, lookupNat i mD : Nat) : ℝ)) +
      (cutPosAt j cuts mC : ℝ) -
      (if j < β₁ then (vP0 : ℝ) else 0) -
      (if β₁ ≤ j ∧ j < stop then (vPb : ℝ) else 0) -
      (if 2 ≤ j then (if j ≤ β₁ then ((j - 1 : Nat) : ℝ) else ((j - β₁ : Nat) : ℝ)) * (lookupNat j mD : ℝ) else 0) -
      (cutNegAt j cuts mC : ℝ)
    ∀ (rem j : Nat) (ws : WeightSpec) (qCur winL winR sumQ : Nat) (curD : List (Nat × Nat)) (sumOut : Nat),
      1 ≤ j → j + rem = s →
      isSortedFrom (max 2 j) curD = true →
      (∀ k, max 2 j ≤ k → lookupNat k curD = lookupNat k mD) →
      winL = ∑ i ∈ Finset.Icc (max 2 j) β₁, lookupNat i mD →
      winR = ∑ i ∈ Finset.Ico (max j (β₁ + 1)) s, lookupNat i mD →
      slideCutTeleLoop s β₁ stop Lb D vP0 vPb cuts mC rem j ws qCur winL winR sumQ curD = some sumOut →
      ((qCur : ℝ) * d (j - 1) +
        ∑ r ∈ Finset.Ico j s, ((D : ℝ) * weightValR ws j r - bkzCoeff r) * d r) ≤
        (((sumOut - sumQ : Nat) : ℝ) * 5051776) / 16777216 ∧ sumQ ≤ sumOut := by
  intro stop Lb bkzCoeff rem
  induction rem with
  | zero =>
    intro j ws qCur winL winR sumQ curD sumOut hj hjs _ _ _ _ hloop
    simp only [slideCutTeleLoop, Option.some.injEq] at hloop; subst hloop
    have hj_eq : j = s := by omega
    rw [hj_eq, Finset.Ico_self, Finset.sum_empty, add_zero, Nat.sub_self, Nat.cast_zero, zero_mul, zero_div]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) htrim, le_rfl⟩
  | succ rem ih =>
    intro j ws qCur winL winR sumQ curD sumOut hj hjs hsort hlook hwinL hwinR hloop
    have hjs_lt : j < s := by omega
    have hw := weightAt_spec'' ws j
    set wP := (weightAt ws j).1; set wN := (weightAt ws j).2.1; set ws' := (weightAt ws j).2.2
    have hw_j : weightValR ws j j = (wP : ℝ) - (wN : ℝ) := hw.1
    have hw_gt : ∀ r, j < r → weightValR ws' (j + 1) r = weightValR ws j r := hw.2
    have hstep_gen : ∀ (qNext winL' winR' : Nat) (curD' : List (Nat × Nat)),
        isSortedFrom (max 2 (j + 1)) curD' = true →
        (∀ k, max 2 (j + 1) ≤ k → lookupNat k curD' = lookupNat k mD) →
        winL' = ∑ i ∈ Finset.Icc (max 2 (j + 1)) β₁, lookupNat i mD →
        winR' = ∑ i ∈ Finset.Ico (max (j + 1) (β₁ + 1)) s, lookupNat i mD →
        ((qNext : ℝ) - (qCur : ℝ) = (D : ℝ) * weightValR ws j j - bkzCoeff j) →
        slideCutTeleLoop s β₁ stop Lb D vP0 vPb cuts mC rem (j + 1) ws' qNext winL' winR' (sumQ + qCur) curD' = some sumOut →
        ((qCur : ℝ) * d (j - 1) +
          ∑ r ∈ Finset.Ico j s, ((D : ℝ) * weightValR ws j r - bkzCoeff r) * d r) ≤
          (((sumOut - sumQ : Nat) : ℝ) * 5051776) / 16777216 ∧ sumQ ≤ sumOut := by
      intro qNext winL' winR' curD' hs' hl' hL' hR' hqEq hrec
      have ⟨hih, hle_sum⟩ := ih (j + 1) ws' qNext winL' winR' (sumQ + qCur) curD' sumOut
        (by omega) (by omega) hs' hl' hL' hR' hrec
      have hsplit : Finset.Ico j s = insert j (Finset.Ico (j + 1) s) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hws_sum : ∑ r ∈ Finset.Ico (j + 1) s, ((D : ℝ) * weightValR ws' (j + 1) r - bkzCoeff r) * d r =
          ∑ r ∈ Finset.Ico (j + 1) s, ((D : ℝ) * weightValR ws j r - bkzCoeff r) * d r :=
        Finset.sum_congr rfl fun r hr => by rw [hw_gt r (by have := (Finset.mem_Ico.mp hr).1; omega)]
      rw [hws_sum, show j + 1 - 1 = j by omega] at hih
      have hlll_j : d (j - 1) - d j ≤ (5051776 : ℝ) / 16777216 := by
        have h := hlll (j - 1) (by omega); rwa [show j - 1 + 1 = j by omega] at h
      have hq_lll : (qCur : ℝ) * (d (j - 1) - d j) ≤ ((qCur : ℝ) * 5051776) / 16777216 := by
        have h1 := mul_le_mul_of_nonneg_left hlll_j (Nat.cast_nonneg qCur)
        linarith [show (qCur : ℝ) * ((5051776 : ℝ) / 16777216) = ((qCur : ℝ) * 5051776) / 16777216 by ring]
      have hsub_R : ((sumOut - sumQ : Nat) : ℝ) = (qCur : ℝ) + ((sumOut - (sumQ + qCur) : Nat) : ℝ) := by
        exact_mod_cast (show sumOut - sumQ = qCur + (sumOut - (sumQ + qCur)) by omega)
      refine ⟨?_, by omega⟩
      rw [hsub_R, ← hqEq]
      have halg : (qCur : ℝ) * d (j - 1) + (((qNext : ℝ) - (qCur : ℝ)) * d j +
          ∑ r ∈ Finset.Ico (j + 1) s, ((D : ℝ) * weightValR ws j r - bkzCoeff r) * d r) =
          (qCur : ℝ) * (d (j - 1) - d j) +
          ((qNext : ℝ) * d j + ∑ r ∈ Finset.Ico (j + 1) s, ((D : ℝ) * weightValR ws j r - bkzCoeff r) * d r) := by ring
      linarith [show (((qCur : ℝ) + ((sumOut - (sumQ + qCur) : Nat) : ℝ)) * 5051776) / 16777216 =
        ((qCur : ℝ) * 5051776) / 16777216 + (((sumOut - (sumQ + qCur) : Nat) : ℝ) * 5051776) / 16777216 by ring]
    unfold slideCutTeleLoop at hloop
    dsimp only [] at hloop
    by_cases hj2 : 2 ≤ j
    · rw [Nat.ble_eq_true_of_le hj2] at hloop; dsimp only [] at hloop
      have hsort_j : isSortedFrom j curD = true := by simpa [show max 2 j = j by omega] using hsort
      have ⟨hpop1, hpop2, hpop3⟩ := popAt_spec'' hsort_j
      have huj_eq : (popAt j curD).1 = lookupNat j mD := by rw [hpop1, hlook j (by omega)]
      have hmax_next : max 2 (j + 1) = j + 1 := by omega
      have hs' : isSortedFrom (max 2 (j + 1)) (popAt j curD).2 = true := by rw [hmax_next]; exact hpop2
      have hl' : ∀ k, max 2 (j + 1) ≤ k → lookupNat k (popAt j curD).2 = lookupNat k mD := fun k hk => by
        rw [hpop3 k (by omega), hlook k (by omega)]
      by_cases hjb : j ≤ β₁
      · rw [Nat.ble_eq_true_of_le hjb] at hloop; dsimp only [] at hloop
        cases hle_win_b : Nat.ble (popAt j curD).1 winL with
        | false => rw [hle_win_b] at hloop; simp at hloop
        | true =>
          rw [hle_win_b] at hloop; dsimp only [] at hloop
          have hle_win : (popAt j curD).1 ≤ winL := Nat.le_of_ble_eq_true hle_win_b
          set posPb := match Nat.beq j (Nat.sub β₁ 1) with | true => Nat.mul (Nat.sub Lb 1) vPb | false => 0
          set posD := match Nat.blt j β₁ with | true => Nat.sub winL (popAt j curD).1 | false => winR
          set negP0 := match Nat.blt j β₁ with | true => vP0 | false => 0
          set negPb := match Nat.ble β₁ j with | true => (match Nat.blt j stop with | true => vPb | false => 0) | false => 0
          set negD := Nat.mul (Nat.sub j 1) (popAt j curD).1
          set addTerm := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul D wP) negP0) negPb) negD) (cutNegAt j cuts mC)
          set subTerm := Nat.add (Nat.add (Nat.add (Nat.mul D wN) posPb) posD) (cutPosAt j cuts mC)
          cases hsub_b : Nat.ble subTerm (Nat.add qCur addTerm) with
          | false => rw [hsub_b] at hloop; simp at hloop
          | true =>
            rw [hsub_b] at hloop; dsimp only [] at hloop
            have hsub_le : subTerm ≤ qCur + addTerm := Nat.le_of_ble_eq_true hsub_b
            have hwinL_split : winL = lookupNat j mD + ∑ i ∈ Finset.Icc (j + 1) β₁, lookupNat i mD := by
              rw [hwinL, show max 2 j = j by omega]
              have hset : Finset.Icc j β₁ = insert j (Finset.Icc (j + 1) β₁) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hset, Finset.sum_insert (by simp)]
            have hL' : winL - (popAt j curD).1 = ∑ i ∈ Finset.Icc (max 2 (j + 1)) β₁, lookupNat i mD := by
              rw [hmax_next, huj_eq]; omega
            have hR' : winR = ∑ i ∈ Finset.Ico (max (j + 1) (β₁ + 1)) s, lookupNat i mD := by
              rw [hwinR, show max j (β₁ + 1) = β₁ + 1 by omega, show max (j + 1) (β₁ + 1) = β₁ + 1 by omega]
            simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hloop ⊢
            refine hstep_gen _ _ _ _ hs' hl' hL' hR' ?_ hloop
            rw [Nat.cast_sub hsub_le, Nat.cast_add]
            have hposPb : (posPb : ℝ) = (if j = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) := by
              dsimp only [posPb]; by_cases h : j = β₁ - 1
              · subst h; simp [Nat.beq_refl, nat_sub_eq, nat_mul_eq]
              · simp [h, nat_beq_false' h, nat_sub_eq]
            have hposD : (posD : ℝ) =
                (if j < β₁ then ((∑ i ∈ Finset.Icc (max 2 (j + 1)) β₁, lookupNat i mD : Nat) : ℝ)
                  else ((∑ i ∈ Finset.Ico (j + 1) s, lookupNat i mD : Nat) : ℝ)) := by
              dsimp only [posD]; by_cases h : j < β₁
              · rw [nat_blt_true' h, ite_eq_left h]; simp only [nat_sub_eq]; rw [hL']
              · rw [nat_blt_false' (by omega), ite_eq_right h, hR', show max (j + 1) (β₁ + 1) = j + 1 by omega]
            have hnegP0 : (negP0 : ℝ) = (if j < β₁ then (vP0 : ℝ) else 0) := by
              dsimp only [negP0]; by_cases h : j < β₁
              · simp [nat_blt_true' h, h]
              · simp [nat_blt_false' (show β₁ ≤ j by omega), h]
            have hnegPb : (negPb : ℝ) = (if β₁ ≤ j ∧ j < stop then (vPb : ℝ) else 0) := by
              dsimp only [negPb]; by_cases h : β₁ ≤ j ∧ j < stop
              · simp [Nat.ble_eq_true_of_le h.1, nat_blt_true' h.2, h]
              · by_cases h1 : β₁ ≤ j
                · simp [Nat.ble_eq_true_of_le h1, nat_blt_false' (by omega : stop ≤ j), h]
                · simp [nat_ble_false' (by omega : j < β₁), h]
            dsimp only [bkzCoeff, addTerm, subTerm, negD]
            rw [ite_eq_left hj2, ite_eq_left hjb, hw_j, huj_eq]
            simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, hposPb, hposD, hnegP0, hnegPb]
            ring
      · rw [nat_ble_false' (by omega : β₁ < j)] at hloop; dsimp only [] at hloop
        cases hle_win_b : Nat.ble (popAt j curD).1 winR with
        | false => rw [hle_win_b] at hloop; simp at hloop
        | true =>
          rw [hle_win_b] at hloop; dsimp only [] at hloop
          have hle_win : (popAt j curD).1 ≤ winR := Nat.le_of_ble_eq_true hle_win_b
          set posPb := match Nat.beq j (Nat.sub β₁ 1) with | true => Nat.mul (Nat.sub Lb 1) vPb | false => 0
          set posD := Nat.sub winR (popAt j curD).1
          set negPb := match Nat.ble β₁ j with | true => (match Nat.blt j stop with | true => vPb | false => 0) | false => 0
          set negD := Nat.mul (Nat.sub j β₁) (popAt j curD).1
          set addTerm := Nat.add (Nat.add (Nat.add (Nat.mul D wP) negPb) negD) (cutNegAt j cuts mC)
          set subTerm := Nat.add (Nat.add (Nat.add (Nat.mul D wN) posPb) posD) (cutPosAt j cuts mC)
          cases hsub_b : Nat.ble subTerm (Nat.add qCur addTerm) with
          | false => rw [hsub_b] at hloop; simp at hloop
          | true =>
            rw [hsub_b] at hloop; dsimp only [] at hloop
            have hsub_le : subTerm ≤ qCur + addTerm := Nat.le_of_ble_eq_true hsub_b
            have hwinR_split : winR = lookupNat j mD + ∑ i ∈ Finset.Ico (j + 1) s, lookupNat i mD := by
              rw [hwinR, show max j (β₁ + 1) = j by omega]
              have hset : Finset.Ico j s = insert j (Finset.Ico (j + 1) s) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hset, Finset.sum_insert (by simp)]
            have hL' : winL = ∑ i ∈ Finset.Icc (max 2 (j + 1)) β₁, lookupNat i mD := by
              rw [hwinL]
              rw [show Finset.Icc (max 2 j) β₁ = ∅ by ext x; simp; omega,
                  show Finset.Icc (max 2 (j + 1)) β₁ = ∅ by ext x; simp; omega]
            have hR' : winR - (popAt j curD).1 = ∑ i ∈ Finset.Ico (max (j + 1) (β₁ + 1)) s, lookupNat i mD := by
              rw [show max (j + 1) (β₁ + 1) = j + 1 by omega, huj_eq]; omega
            simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hloop ⊢
            refine hstep_gen _ _ _ _ hs' hl' hL' hR' ?_ hloop
            rw [Nat.cast_sub hsub_le, Nat.cast_add]
            have hne_pb : j ≠ β₁ - 1 := by omega
            have hnot_lt : ¬ j < β₁ := by omega
            have hposPb : (posPb : ℝ) = 0 := by dsimp only [posPb]; simp [nat_sub_eq, nat_beq_false' hne_pb]
            have hnegPb : (negPb : ℝ) = (if β₁ ≤ j ∧ j < stop then (vPb : ℝ) else 0) := by
              dsimp only [negPb]; by_cases h : β₁ ≤ j ∧ j < stop
              · simp [Nat.ble_eq_true_of_le h.1, nat_blt_true' h.2, h]
              · simp [Nat.ble_eq_true_of_le (show β₁ ≤ j by omega), nat_blt_false' (by omega : stop ≤ j), h]
            dsimp only [bkzCoeff, addTerm, subTerm, posD, negD]
            simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
            rw [hR']
            simp only [hj2, hjb, hne_pb, hnot_lt, ↓reduceIte, hw_j, huj_eq,
              show max (j + 1) (β₁ + 1) = j + 1 by omega, Nat.cast_add, Nat.cast_mul, hposPb, hnegPb]
            ring
    · have hj1 : j = 1 := by omega
      subst hj1
      have hble2 : Nat.ble 2 1 = false := rfl
      rw [hble2] at hloop; dsimp only [] at hloop
      set posPb := match Nat.beq 1 (Nat.sub β₁ 1) with | true => Nat.mul (Nat.sub Lb 1) vPb | false => 0
      set addTerm := Nat.add (Nat.add (Nat.mul D wP) vP0) (cutNegAt 1 cuts mC)
      set subTerm := Nat.add (Nat.add (Nat.add (Nat.mul D wN) posPb) winL) (cutPosAt 1 cuts mC)
      cases hsub_b : Nat.ble subTerm (Nat.add qCur addTerm) with
      | false => rw [hsub_b] at hloop; simp at hloop
      | true =>
        rw [hsub_b] at hloop; dsimp only [] at hloop
        have hsub_le : subTerm ≤ qCur + addTerm := Nat.le_of_ble_eq_true hsub_b
        have hsort_1 : isSortedFrom 1 curD = true := isSortedFrom_mono'' (by decide : 1 ≤ 2) hsort
        have ⟨_, hpop2, hpop3⟩ := popAt_spec'' hsort_1
        have hs' : isSortedFrom (max 2 (1 + 1)) (popAt 1 curD).2 = true := hpop2
        have hl' : ∀ k, max 2 (1 + 1) ≤ k → lookupNat k (popAt 1 curD).2 = lookupNat k mD := fun k hk => by
          rw [hpop3 k (by omega), hlook k (by omega)]
        have hL' : winL = ∑ i ∈ Finset.Icc (max 2 (1 + 1)) β₁, lookupNat i mD := hwinL
        have hR' : winR = ∑ i ∈ Finset.Ico (max (1 + 1) (β₁ + 1)) s, lookupNat i mD := by
          rw [hwinR, show max 1 (β₁ + 1) = β₁ + 1 by omega, show max (1 + 1) (β₁ + 1) = β₁ + 1 by omega]
        simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hloop ⊢
        refine hstep_gen _ _ _ _ hs' hl' hL' hR' ?_ hloop
        rw [Nat.cast_sub hsub_le, Nat.cast_add]
        have hposPb : (posPb : ℝ) = (if 1 = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) := by
          dsimp only [posPb]; by_cases h : 1 = β₁ - 1
          · simp [nat_sub_eq, ← h, Nat.beq_refl, nat_mul_eq]
          · simp [nat_sub_eq, h, nat_beq_false' h]
        dsimp only [bkzCoeff, addTerm, subTerm]
        have h1lt : 1 < β₁ := by omega
        have h1n2 : ¬ 2 ≤ 1 := by omega
        have h1nb : ¬ (β₁ ≤ 1 ∧ 1 < stop) := by omega
        simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, h1lt, h1n2, h1nb, ↓reduceIte, hw_j, hL',
          Nat.cast_add, Nat.cast_mul, hposPb]
        ring

theorem slideCutTeleCheckNat_sound {s β₁ pbCap slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfileCap s β₁ pbCap slackNat d)
    {cuts : List (Nat × Bool × Nat)} (hcuts : CutsHold s d cuts)
    (D : Nat) (w : WeightSpec) (t0 vP0 vPb : Nat) (mD : List (Nat × Nat)) (mC : List Nat)
    (rhsPos rhsNeg : Nat)
    (hchk : slideCutTeleCheckNat s β₁ pbCap slackNat D w cuts t0 vP0 vPb mD mC rhsPos rhsNeg = true) :
    (D : ℝ) * (∑ j ∈ Finset.Ico 1 s, weightValR w 1 j * d j) ≤
      ((rhsPos : ℝ) - (rhsNeg : ℝ)) / 16777216 := by
  unfold slideCutTeleCheckNat at hchk
  cases hcond : (Nat.ble 2 β₁ && Nat.ble β₁ 96 && Nat.blt β₁ pbCap &&
      Nat.ble pbCap (Nat.sub (Nat.mul 2 β₁) 1) && Nat.blt β₁ s &&
      Nat.ble s (Nat.mul 2 β₁) && isSortedBoundFast 2 s mD) with
  | false => rw [hcond] at hchk; simp at hchk
  | true =>
    rw [hcond] at hchk; dsimp only [] at hchk
    simp only [Bool.and_eq_true] at hcond
    have hsb : isSortedBoundFast 2 s mD = true := hcond.2
    have ⟨hsort2, _⟩ := isSortedBoundFast_spec 2 s mD hsb
    have hstop_eq : (match Nat.ble pbCap s with | true => pbCap | false => s) = min pbCap s := by
      by_cases h : pbCap ≤ s
      · rw [Nat.ble_eq_true_of_le h, Nat.min_eq_left h]
      · rw [nat_ble_false' (by omega), Nat.min_eq_right (by omega)]
    rw [hstop_eq] at hchk
    simp only [nat_sub_eq] at hchk
    set stop := min pbCap s
    set Lb := stop - (β₁ - 1)
    cases hloop : slideCutTeleLoop s β₁ stop Lb D vP0 vPb cuts mC (s - 1) 1 w t0
        (sumLeftFast β₁ mD) (sumRightFast β₁ s mD) 0 mD with
    | none => rw [hloop] at hchk; simp at hchk
    | some sumOut =>
      rw [hloop] at hchk; dsimp only [] at hchk
      simp only [nat_add_eq, nat_mul_eq] at hchk
      have hble_rhs :
          sumOut * 5051776 + vP0 * β₁ * (lnGbCENat96Fast β₁ + slackNat) +
          vPb * Lb * (lnGbCENat96Fast Lb + slackNat) + rhsDualSlideFast β₁ slackNat mD +
          cutRhsSum cuts mC + rhsNeg ≤ rhsPos + cutLhsShiftSum cuts mC := Nat.le_of_ble_eq_true hchk
      have hln_b1 : lnGbCENat96Fast β₁ = lnGbCENat96 β₁ := lnGbCENat96Fast_eq hprof.hβ96
      have hLb_le96 : Lb ≤ 96 := by dsimp only [Lb, stop]; have := hprof.hpb_hi; have := hprof.hβ96; omega
      have hln_Lb : lnGbCENat96Fast Lb = lnGbCENat96 Lb := lnGbCENat96Fast_eq hLb_le96
      rw [hln_b1, hln_Lb] at hble_rhs
      have hwinL0 : sumLeftFast β₁ mD = ∑ i ∈ Finset.Icc (max 2 1) β₁, lookupNat i mD := by
        simpa using sumLeftFast_eq_sum (β₁ := β₁) mD 2 hsort2
      have hwinR0 : sumRightFast β₁ s mD = ∑ i ∈ Finset.Ico (max 1 (β₁ + 1)) s, lookupNat i mD := by
        have h := sumRightFast_eq_sum (β₁ := β₁) (s := s) mD 2 hsort2
        have hm1 : max 2 (β₁ + 1) = β₁ + 1 := by have := hprof.hβ; omega
        have hm2 : max 1 (β₁ + 1) = β₁ + 1 := by have := hprof.hβ; omega
        rw [hm1] at h; rw [hm2]; exact h
      have ⟨htele, _⟩ := slideCutTeleLoop_sound hprof.hβ hprof.hpb_lo hprof.hpb_hi hprof.hs_lo hprof.hs_hi
        hprof.hlll hprof.htrim (s - 1) 1 w t0 (sumLeftFast β₁ mD) (sumRightFast β₁ s mD) 0 mD sumOut
        le_rfl (by have := hprof.hs_lo; omega) (by simpa using hsort2) (fun _ _ => rfl) hwinL0 hwinR0 hloop
      simp only [Nat.sub_zero, hprof.hd0, mul_zero, zero_add] at htele
      have hbkz_eq :
          (∑ r ∈ Finset.Ico 1 s,
            ((if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) +
             (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
               else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) +
             (cutPosAt r cuts mC : ℝ) -
             (if r < β₁ then (vP0 : ℝ) else 0) -
             (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) -
             (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0) -
             (cutNegAt r cuts mC : ℝ)) * d r) =
          (vP0 : ℝ) * (-(∑ j ∈ Finset.Ico 1 β₁, d j)) +
          (vPb : ℝ) * (((Lb - 1 : Nat) : ℝ) * d (β₁ - 1) - ∑ j ∈ Finset.Ico β₁ stop, d j) +
          (∑ i ∈ Finset.Ico 2 s,
            (lookupNat i mD : ℝ) *
              ((∑ j ∈ Finset.Ico (if i ≤ β₁ then 1 else β₁) i, d j) -
                ((i + 1 - (if i ≤ β₁ then 1 else β₁) - 1 : Nat) : ℝ) * d i)) +
          (∑ r ∈ Finset.Ico 1 s, ((cutPosAt r cuts mC : ℝ) - (cutNegAt r cuts mC : ℝ)) * d r) := by
        have h1 : ∑ r ∈ Finset.Ico 1 s, (if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) * d r =
            (vPb : ℝ) * (((Lb - 1 : Nat) : ℝ) * d (β₁ - 1)) := by
          rw [Finset.sum_eq_single (β₁ - 1)]
          · simp; ring
          · intro r _ hr; simp [hr]
          · intro h; exfalso; apply h; simp only [Finset.mem_Ico]; have := hprof.hβ; have := hprof.hs_lo; omega
        have h2 : ∑ r ∈ Finset.Ico 1 s, (if r < β₁ then (vP0 : ℝ) else 0) * d r =
            (vP0 : ℝ) * ∑ j ∈ Finset.Ico 1 β₁, d j := by
          rw [Finset.mul_sum]
          have hsub : Finset.Ico 1 β₁ ⊆ Finset.Ico 1 s := by
            intro x hx; simp only [Finset.mem_Ico] at hx ⊢; have := hprof.hs_lo; omega
          rw [← Finset.sum_subset hsub]
          · exact Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (Finset.mem_Ico.mp hr).2]
          · intro r hr hnot; simp only [Finset.mem_Ico] at hr hnot; rw [ite_eq_right (by omega), zero_mul]
        have h3 : ∑ r ∈ Finset.Ico 1 s, (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) * d r =
            (vPb : ℝ) * ∑ j ∈ Finset.Ico β₁ stop, d j := by
          rw [Finset.mul_sum]
          have hsub : Finset.Ico β₁ stop ⊆ Finset.Ico 1 s := by
            intro x hx; simp only [Finset.mem_Ico] at hx ⊢; dsimp only [stop] at hx; have := hprof.hβ; omega
          rw [← Finset.sum_subset hsub]
          · exact Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (Finset.mem_Ico.mp hr)]
          · intro r _ hr; simp only [Finset.mem_Ico] at hr; rw [ite_eq_right hr, zero_mul]
        have h4 : ∑ r ∈ Finset.Ico 1 s,
            (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0) * d r =
            ∑ i ∈ Finset.Ico 2 s, (lookupNat i mD : ℝ) * (((i + 1 - (if i ≤ β₁ then 1 else β₁) - 1 : Nat) : ℝ) * d i) := by
          have hsub : Finset.Ico 2 s ⊆ Finset.Ico 1 s := by intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1; rw [ite_eq_left hi2]
            by_cases hib : i ≤ β₁
            · rw [ite_eq_left hib, ite_eq_left hib, show i + 1 - 1 - 1 = i - 1 by omega]; ring
            · rw [ite_eq_right hib, ite_eq_right hib, show i + 1 - β₁ - 1 = i - β₁ by omega]; ring
          · intro r hr hnot; simp only [Finset.mem_Ico] at hr hnot; rw [ite_eq_right (by omega), zero_mul]
        have h5 : ∑ r ∈ Finset.Ico 1 s,
            (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
              else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) * d r =
            ∑ i ∈ Finset.Ico 2 s, (lookupNat i mD : ℝ) * (∑ j ∈ Finset.Ico (if i ≤ β₁ then 1 else β₁) i, d j) := by
          have hlhs :
              ∑ r ∈ Finset.Ico 1 s,
                (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
                  else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) * d r =
              ∑ r ∈ Finset.Ico 1 s, ∑ i ∈ Finset.Ico 2 s,
                if (if i ≤ β₁ then 1 else β₁) ≤ r ∧ r < i then (lookupNat i mD : ℝ) * d r else 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have ⟨hr1, _⟩ := Finset.mem_Ico.mp hr
            by_cases hrb : r < β₁
            · rw [ite_eq_left hrb, Nat.cast_sum, Finset.sum_mul]
              have hsub : Finset.Icc (max 2 (r + 1)) β₁ ⊆ Finset.Ico 2 s := by
                intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_Ico]; have := hprof.hs_lo; omega
              rw [← Finset.sum_subset hsub]
              · exact Finset.sum_congr rfl fun i hi => by
                  have ⟨h1', h2'⟩ := Finset.mem_Icc.mp hi
                  rw [ite_eq_left ⟨by rw [ite_eq_left h2']; exact hr1, by omega⟩]
              · intro i hi hnot; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc] at hnot
                rw [ite_eq_right]; intro ⟨hl, _⟩
                by_cases hib : i ≤ β₁
                · omega
                · rw [ite_eq_right hib] at hl; omega
            · rw [ite_eq_right hrb, Nat.cast_sum, Finset.sum_mul]
              have hsub : Finset.Ico (r + 1) s ⊆ Finset.Ico 2 s := by
                intro i hi; simp only [Finset.mem_Ico] at hi ⊢; have := hprof.hβ; omega
              rw [← Finset.sum_subset hsub]
              · exact Finset.sum_congr rfl fun i hi => by
                  have ⟨h1', _⟩ := Finset.mem_Ico.mp hi
                  have hnotb : ¬ i ≤ β₁ := by omega
                  rw [ite_eq_left ⟨by rw [ite_eq_right hnotb]; omega, by omega⟩]
              · intro i hi hnot; simp only [Finset.mem_Ico] at hi hnot
                rw [ite_eq_right]; intro ⟨_, _⟩; omega
          rw [hlhs, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mul_sum]
          have hsub : Finset.Ico (if i ≤ β₁ then 1 else β₁) i ⊆ Finset.Ico 1 s := by
            intro r hr; simp only [Finset.mem_Ico] at hr ⊢; have := hprof.hβ; have := (Finset.mem_Ico.mp hi).2; split_ifs at hr <;> omega
          rw [← Finset.sum_subset hsub]
          · exact Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (Finset.mem_Ico.mp hr)]
          · intro r _ hr; simp only [Finset.mem_Ico] at hr; rw [ite_eq_right hr]
        have hlin :
            (∑ r ∈ Finset.Ico 1 s,
              ((if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) +
               (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
                 else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) +
               (cutPosAt r cuts mC : ℝ) -
               (if r < β₁ then (vP0 : ℝ) else 0) -
               (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) -
               (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0) -
               (cutNegAt r cuts mC : ℝ)) * d r) =
            (∑ r ∈ Finset.Ico 1 s, (if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) * d r) +
            (∑ r ∈ Finset.Ico 1 s,
              (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
                else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) * d r) -
            (∑ r ∈ Finset.Ico 1 s, (if r < β₁ then (vP0 : ℝ) else 0) * d r) -
            (∑ r ∈ Finset.Ico 1 s, (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) * d r) -
            (∑ r ∈ Finset.Ico 1 s,
              (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0) * d r) +
            (∑ r ∈ Finset.Ico 1 s, ((cutPosAt r cuts mC : ℝ) - (cutNegAt r cuts mC : ℝ)) * d r) := by
          have hpt : ∀ r ∈ Finset.Ico 1 s,
              ((if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) +
               (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
                 else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) +
               (cutPosAt r cuts mC : ℝ) -
               (if r < β₁ then (vP0 : ℝ) else 0) -
               (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) -
               (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0) -
               (cutNegAt r cuts mC : ℝ)) * d r =
              (if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) * d r +
              (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
                else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) * d r -
              (if r < β₁ then (vP0 : ℝ) else 0) * d r -
              (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) * d r -
              (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0) * d r +
              ((cutPosAt r cuts mC : ℝ) - (cutNegAt r cuts mC : ℝ)) * d r := fun r _ => by ring
          rw [Finset.sum_congr rfl hpt]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hlin, h1, h2, h3, h4, h5]
        simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      have hP0_bound : (vP0 : ℝ) * (-(∑ j ∈ Finset.Ico 1 β₁, d j)) ≤
          ((vP0 * β₁ * (lnGbCENat96 β₁ + slackNat) : Nat) : ℝ) / 16777216 := by
        have h1 := mul_le_mul_of_nonneg_left hprof.hp0 (Nat.cast_nonneg vP0)
        push_cast at h1 ⊢; linarith [show (vP0 : ℝ) * (((β₁ : ℝ) * ((lnGbCENat96 β₁ : ℝ) + (slackNat : ℝ))) / 16777216) =
          ((vP0 : ℝ) * (β₁ : ℝ) * ((lnGbCENat96 β₁ : ℝ) + (slackNat : ℝ))) / 16777216 by ring]
      have hPb_bound : (vPb : ℝ) * (((Lb - 1 : Nat) : ℝ) * d (β₁ - 1) - ∑ j ∈ Finset.Ico β₁ stop, d j) ≤
          ((vPb * Lb * (lnGbCENat96 Lb + slackNat) : Nat) : ℝ) / 16777216 := by
        have h1 := mul_le_mul_of_nonneg_left hprof.hpb (Nat.cast_nonneg vPb)
        push_cast at h1 ⊢; linarith [show (vPb : ℝ) * (((Lb : ℝ) * ((lnGbCENat96 Lb : ℝ) + (slackNat : ℝ))) / 16777216) =
          ((vPb : ℝ) * (Lb : ℝ) * ((lnGbCENat96 Lb : ℝ) + (slackNat : ℝ))) / 16777216 by ring]
      have hD_bound :
          (∑ i ∈ Finset.Ico 2 s,
            (lookupNat i mD : ℝ) *
              ((∑ j ∈ Finset.Ico (if i ≤ β₁ then 1 else β₁) i, d j) -
                ((i + 1 - (if i ≤ β₁ then 1 else β₁) - 1 : Nat) : ℝ) * d i)) ≤
          ((rhsDualSlideFast β₁ slackNat mD : Nat) : ℝ) / 16777216 := by
        rw [rhsDualSlideFast_eq_sum hprof.hβ96 hprof.hs_hi mD 2 hsb, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        have ⟨hi2, his⟩ := Finset.mem_Ico.mp hi
        have hd_i := hprof.hdual i hi2 his
        have h1 := mul_le_mul_of_nonneg_left hd_i (Nat.cast_nonneg (lookupNat i mD))
        have hL_eq : (i + 1 - (if i ≤ β₁ then 1 else β₁)) = (if i ≤ β₁ then i else i + 1 - β₁) := by split_ifs <;> omega
        rw [hL_eq] at h1 ⊢; push_cast at h1 ⊢
        linarith [show (lookupNat i mD : ℝ) *
            ((((if i ≤ β₁ then i else i + 1 - β₁) : Nat) : ℝ) *
              ((lnGbCENat96 (if i ≤ β₁ then i else i + 1 - β₁) : ℝ) + (slackNat : ℝ)) / 16777216) =
          ((lookupNat i mD : ℝ) * (((if i ≤ β₁ then i else i + 1 - β₁) : Nat) : ℝ) *
            ((lnGbCENat96 (if i ≤ β₁ then i else i + 1 - β₁) : ℝ) + (slackNat : ℝ))) / 16777216 by ring]
      have hC_bound := cut_lin_sum_eq s d cuts mC hcuts
      have hsplit_tele :
          (D : ℝ) * (∑ j ∈ Finset.Ico 1 s, weightValR w 1 j * d j) =
          (∑ r ∈ Finset.Ico 1 s, ((D : ℝ) * weightValR w 1 r -
            ((if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) +
             (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
               else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) +
             (cutPosAt r cuts mC : ℝ) -
             (if r < β₁ then (vP0 : ℝ) else 0) -
             (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) -
             (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0) -
             (cutNegAt r cuts mC : ℝ))) * d r) +
          (∑ r ∈ Finset.Ico 1 s,
            ((if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) +
             (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
               else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) +
             (cutPosAt r cuts mC : ℝ) -
             (if r < β₁ then (vP0 : ℝ) else 0) -
             (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) -
             (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0) -
             (cutNegAt r cuts mC : ℝ)) * d r) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      have hble_R :
          ((sumOut : ℝ) * 5051776 + ((vP0 * β₁ * (lnGbCENat96 β₁ + slackNat) : Nat) : ℝ) +
            ((vPb * Lb * (lnGbCENat96 Lb + slackNat) : Nat) : ℝ) +
            ((rhsDualSlideFast β₁ slackNat mD : Nat) : ℝ) + (cutRhsSum cuts mC : ℝ) + (rhsNeg : ℝ)) ≤
          (rhsPos : ℝ) + (cutLhsShiftSum cuts mC : ℝ) := by
        have h : ((sumOut * 5051776 + vP0 * β₁ * (lnGbCENat96 β₁ + slackNat) +
            vPb * Lb * (lnGbCENat96 Lb + slackNat) + rhsDualSlideFast β₁ slackNat mD +
            cutRhsSum cuts mC + rhsNeg : Nat) : ℝ) ≤ ((rhsPos + cutLhsShiftSum cuts mC : Nat) : ℝ) := by
          exact_mod_cast hble_rhs
        push_cast at h ⊢; linarith
      rw [hsplit_tele, hbkz_eq]
      linarith

/-! ## Section 3: Leaf Certificate & Adaptive `SlideDualCutTree` Verifier -/

structure SlideCutCoordCert where
  alphaNum : Nat
  betaNum : Nat
  tier : Nat
  loShift : Nat
  hiShift : Nat
  loT0 : Nat
  loP0 : Nat
  loPb : Nat
  loD : List (Nat × Nat)
  loC : List Nat
  hiT0 : Nat
  hiP0 : Nat
  hiPb : Nat
  hiD : List (Nat × Nat)
  hiC : List Nat

structure SlideDualLeafCert where
  c : Nat
  lnCDivPiLo : Nat
  lnCDivPiHi : Nat
  sAlpha : Nat
  dBox : Nat
  dMain : Nat
  xNum24 : Nat
  nodeUB : Nat
  mainT0 : Nat
  mainP0 : Nat
  mainPb : Nat
  mainD : List (Nat × Nat)
  mainC : List Nat
  coords : List SlideCutCoordCert

inductive SlideDualCutTree where
  | leaf (cert : SlideDualLeafCert)
  | split (j : Nat) (cutNat : Nat) (leTree geTree : SlideDualCutTree)

def cutAlphaList : List SlideCutCoordCert → List Nat
  | [] => []
  | cc :: rest => cc.alphaNum :: cutAlphaList rest

def cutSumAlphas : List SlideCutCoordCert → Nat
  | [] => 0
  | cc :: rest => Nat.add cc.alphaNum (cutSumAlphas rest)

def cutSumBetas : List SlideCutCoordCert → Nat
  | [] => 0
  | cc :: rest => Nat.add cc.betaNum (cutSumBetas rest)

def cutSumLnC : List SlideCutCoordCert → Nat
  | [] => 0
  | cc :: rest => Nat.add (tierLnC24 cc.tier) (cutSumLnC rest)

def checkCutCoordAt (s β₁ pbCap slackNat : Nat) (cuts : List (Nat × Bool × Nat))
    (cert : SlideDualLeafCert) (j : Nat) (cc : SlideCutCoordCert) : Bool :=
  let twoShift := Nat.mul 2 CUT_SHIFT
  let aShift := Nat.sub twoShift (Nat.add cc.hiShift cert.lnCDivPiHi)
  let bShift := Nat.sub twoShift (Nat.add cc.loShift cert.lnCDivPiLo)
  let okAlpha := Nat.ble cc.alphaNum cert.sAlpha
  let okLo64 := Nat.ble 397870912 cc.loShift -- guarantees `loNeg ≤ 139000000` (`gsRatio ≥ 1/64^2`)!
  let okShift := Nat.ble (Nat.add cc.hiShift cert.lnCDivPiHi) twoShift &&
                 Nat.ble (Nat.add cc.loShift cert.lnCDivPiLo) twoShift
  let okLoTele := slideCutTeleCheckNat s β₁ pbCap slackNat cert.dBox (.unitNeg j) cuts
      cc.loT0 cc.loP0 cc.loPb cc.loD cc.loC (Nat.mul cert.dBox CUT_SHIFT) (Nat.mul cert.dBox cc.loShift)
  let okHiTele := slideCutTeleCheckNat s β₁ pbCap slackNat cert.dBox (.unitPos j) cuts
      cc.hiT0 cc.hiP0 cc.hiPb cc.hiD cc.hiC (Nat.mul cert.dBox cc.hiShift) (Nat.mul cert.dBox CUT_SHIFT)
  let okL := match Nat.blt aShift CUT_SHIFT with
    | true => Nat.ble (Nat.mul cc.alphaNum (Nat.sub CUT_SHIFT aShift)) cc.betaNum
    | false => true
  let okR := match Nat.blt CUT_SHIFT bShift with
    | true => Nat.ble (Nat.mul (Nat.sub cert.sAlpha cc.alphaNum) (Nat.sub bShift CUT_SHIFT)) cc.betaNum
    | false => true
  let okTier := match cc.tier with
    | 2 => Nat.ble (Nat.add bShift LOG3_HI24) CUT_SHIFT || Nat.ble (Nat.add CUT_SHIFT LOG3_HI24) aShift
    | 1 => Nat.ble (Nat.add bShift LOG2_HI24) CUT_SHIFT || Nat.ble (Nat.add CUT_SHIFT LOG2_HI24) aShift
    | _ => true
  okAlpha && okLo64 && okShift && okLoTele && okHiTele && okL && okR && okTier

def checkCutCoordsList (s β₁ pbCap slackNat : Nat) (cuts : List (Nat × Bool × Nat))
    (cert : SlideDualLeafCert) : Nat → List SlideCutCoordCert → Bool
  | _, [] => true
  | j, cc :: rest => checkCutCoordAt s β₁ pbCap slackNat cuts cert j cc &&
      checkCutCoordsList s β₁ pbCap slackNat cuts cert (Nat.add j 1) rest

def checkSlideDualLeaf (s β₁ pbCap slackNat nodeCap : Nat) (cuts : List (Nat × Bool × Nat))
    (cert : SlideDualLeafCert) : Bool :=
  let sumA := cutSumAlphas cert.coords
  let sumB := cutSumBetas cert.coords
  let sumLnC := cutSumLnC cert.coords
  let denom := Nat.mul (Nat.mul 2 cert.sAlpha) cert.dMain
  let lhsBase := Nat.add (Nat.add (Nat.mul cert.c (Nat.mul denom 16777216)) (Nat.mul sumLnC denom)) (Nat.mul cert.dMain sumB)
  let rhsBase := Nat.add (Nat.mul cert.xNum24 denom) (Nat.mul (Nat.mul cert.dMain sumA) cert.lnCDivPiLo)
  Nat.ble 1 s && Nat.ble s 148 &&
  Nat.blt 0 cert.dBox && Nat.blt 0 cert.dMain && Nat.blt 0 cert.sAlpha &&
  Nat.ble cert.nodeUB nodeCap &&
  Nat.beq cert.coords.length (Nat.sub s 1) &&
  Nat.ble (Nat.mul (Nat.add cert.c 5) 16777216) cert.xNum24 &&
  lnCDivPiCheck cert.c cert.lnCDivPiLo cert.lnCDivPiHi &&
  checkCutCoordsList s β₁ pbCap slackNat cuts cert 1 cert.coords &&
  slideCutTeleCheckNat s β₁ pbCap slackNat cert.dMain (.negList (cutAlphaList cert.coords)) cuts
    cert.mainT0 cert.mainP0 cert.mainPb cert.mainD cert.mainC rhsBase lhsBase &&
  expMulCheckNat (Nat.add s 1) cert.xNum24 16777216 (Nat.mul 2 cert.nodeUB) 1

def checkSlideDualCutTree (s β₁ pbCap slackNat nodeCap : Nat) (cuts : List (Nat × Bool × Nat)) :
    SlideDualCutTree → Bool
  | .leaf cert => checkSlideDualLeaf s β₁ pbCap slackNat nodeCap cuts cert
  | .split j cutNat leT geT =>
      Nat.ble 1 j && Nat.blt j s &&
      checkSlideDualCutTree s β₁ pbCap slackNat nodeCap ((j, true, cutNat) :: cuts) leT &&
      checkSlideDualCutTree s β₁ pbCap slackNat nodeCap ((j, false, cutNat) :: cuts) geT

/-! ### Soundness Proof for `checkSlideDualLeaf` & `checkSlideDualCutTree` -/

private lemma checkCutCoordsList_getElem {s β₁ pbCap slackNat : Nat} {cuts : List (Nat × Bool × Nat)}
    {cert : SlideDualLeafCert} :
    ∀ (j0 : Nat) (l : List SlideCutCoordCert),
      checkCutCoordsList s β₁ pbCap slackNat cuts cert j0 l = true →
      ∀ (k : Nat) (hk : k < l.length), checkCutCoordAt s β₁ pbCap slackNat cuts cert (j0 + k) l[k] = true
  | _, [], _, _, hk => by simp at hk
  | j0, cc :: rest, h, 0, _ => by
      unfold checkCutCoordsList at h; simp only [Bool.and_eq_true] at h; simpa using h.1
  | j0, _ :: rest, h, k + 1, hk => by
      unfold checkCutCoordsList at h; simp only [Bool.and_eq_true, nat_add_eq] at h
      have ih := checkCutCoordsList_getElem (j0 + 1) rest h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private lemma cutAlphaList_getD :
    ∀ (l : List SlideCutCoordCert) (k : Nat),
      (cutAlphaList l).getD k 0 = (l[k]?.map (fun cc => cc.alphaNum)).getD 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => cutAlphaList_getD rest k

private lemma cutSumAlphas_eq :
    ∀ (l : List SlideCutCoordCert),
      (cutSumAlphas l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ)
  | [] => by simp [cutSumAlphas]
  | cc :: rest => by
      simp only [cutSumAlphas, nat_add_eq, List.length_cons, Finset.sum_range_succ',
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [cutSumAlphas_eq rest]; ring

private lemma cutSumBetas_eq :
    ∀ (l : List SlideCutCoordCert),
      (cutSumBetas l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.betaNum)).getD 0 : ℝ)
  | [] => by simp [cutSumBetas]
  | cc :: rest => by
      simp only [cutSumBetas, nat_add_eq, List.length_cons, Finset.sum_range_succ',
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [cutSumBetas_eq rest]; ring

private lemma cutSumLnC_eq :
    ∀ (l : List SlideCutCoordCert),
      (cutSumLnC l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => tierLnC24 cc.tier)).getD 0 : ℝ)
  | [] => by simp [cutSumLnC]
  | cc :: rest => by
      simp only [cutSumLnC, nat_add_eq, List.length_cons, Finset.sum_range_succ',
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [cutSumLnC_eq rest]; ring

private lemma sum_Ico_eq_range_shift'' (n : Nat) (f : Nat → ℝ) :
    ∑ j ∈ Finset.Ico 1 (n + 1), f j = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ, ih]

private lemma prod_le_prod_nn'' {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s)))

private theorem exp_le_64sq_cut (x : ℝ) (hx : x ≤ (139000000 : ℝ) / 16777216) :
    Real.exp x ≤ 64 ^ 2 := by
  have hx' : x ≤ ((139000000 : Rat) / 16777216 : Rat) := by simpa [Rat.cast_div, Rat.cast_ofNat] using hx
  have h1 : Real.exp x ≤ Real.exp (((139000000 : Rat) / 16777216 : Rat) : ℝ) := Real.exp_le_exp.mpr hx'
  have h2 := exp_le_expUpperRat (by norm_num : (0 : Rat) ≤ (139000000 : Rat) / 16777216) 10 4 (by omega) (by norm_num)
  have h3 : expUpperRat 10 4 ((139000000 : Rat) / 16777216) ≤ (4096 : Rat) := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h3R : (expUpperRat 10 4 ((139000000 : Rat) / 16777216) : ℝ) ≤ (4096 : ℝ) := by exact_mod_cast h3
  have h4 : (4096 : ℝ) = 64 ^ 2 := by norm_num
  linarith

theorem checkSlideDualLeaf_sound {s β₁ pbCap slackNat nodeCap : Nat}
    {cuts : List (Nat × Bool × Nat)} (cert : SlideDualLeafCert)
    (hchk : checkSlideDualLeaf s β₁ pbCap slackNat nodeCap cuts cert = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfileCap s β₁ pbCap slackNat (fun j => Real.log (gsRatio j)))
    (hcuts : CutsHold s (fun j => Real.log (gsRatio j)) cuts) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap) ∧
    (∀ j < s, (1 : ℝ) / 64 ^ 2 ≤ gsRatio j) := by
  unfold checkSlideDualLeaf at hchk
  simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1_b, hs148_b⟩, hdBox_b⟩, hdMain_b⟩, hsAlpha_b⟩, hcap_b⟩, hlen_b⟩, hcx_b⟩, hln_b⟩, hcoords_b⟩, hmain_b⟩, hexp_b⟩
  have hs1 : 1 ≤ s := Nat.le_of_ble_eq_true hs1_b
  have hs148 : s ≤ 148 := Nat.le_of_ble_eq_true hs148_b
  have hdBox : 0 < cert.dBox := Nat.le_of_ble_eq_true hdBox_b
  have hdMain : 0 < cert.dMain := Nat.le_of_ble_eq_true hdMain_b
  have hsAlpha : 0 < cert.sAlpha := Nat.le_of_ble_eq_true hsAlpha_b
  have hcap : cert.nodeUB ≤ nodeCap := Nat.le_of_ble_eq_true hcap_b
  have hlen : cert.coords.length = s - 1 := Nat.eq_of_beq_eq_true hlen_b
  have hcxN : (cert.c + 5) * 16777216 ≤ cert.xNum24 := Nat.le_of_ble_eq_true hcx_b
  have hln := lnCDivPiCheck_sound hln_b
  have hexp := (expMulCheckNat_sound hexp_b).2.2
  have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by exact_mod_cast (by omega : 0 < cert.c)
  have hdBoxR : (0 : ℝ) < (cert.dBox : ℝ) := by exact_mod_cast hdBox
  have hdMainR : (0 : ℝ) < (cert.dMain : ℝ) := by exact_mod_cast hdMain
  have hsAlphaR : (0 : ℝ) < (cert.sAlpha : ℝ) := by exact_mod_cast hsAlpha
  set d : Nat → ℝ := fun j => Real.log (gsRatio j)
  -- Per-coordinate facts (box bounds, `gsRatio ≥ 1/64^2`, chord upper bound, and tier `θ_3` bound):
  have hcoord_all : ∀ j ∈ Finset.Ico 1 s,
      (1 : ℝ) / 64 ^ 2 ≤ gsRatio j ∧
      theta3 ((cert.c : ℝ) * gsRatio j) ≤
        Real.exp (((cert.coords[j - 1]?.map (fun cc => tierLnC24 cc.tier)).getD 0 : ℝ) / 16777216) *
          Real.exp (max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) / 2) ∧
      max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) ≤
        ((cert.coords[j - 1]?.map (fun cc => cc.betaNum)).getD 0 : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
        ((cert.coords[j - 1]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ) * (cert.lnCDivPiLo : ℝ) /
          ((cert.sAlpha : ℝ) * 16777216) +
        (weightValR (.negList (cutAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjs : j < s := (Finset.mem_Ico.mp hj).2
    have hk_lt : j - 1 < cert.coords.length := by omega
    have hget : cert.coords[j - 1]? = some cert.coords[j - 1] := List.getElem?_eq_getElem hk_lt
    set cc := cert.coords[j - 1]
    have hcc := checkCutCoordsList_getElem 1 cert.coords hcoords_b (j - 1) hk_lt
    rw [show 1 + (j - 1) = j by omega] at hcc
    unfold checkCutCoordAt at hcc
    simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hcc
    rcases hcc with ⟨⟨⟨⟨⟨⟨⟨hα_b, hlo64_b⟩, ⟨hshHi_b, hshLo_b⟩⟩, hlo_b⟩, hhi_b⟩, hL_b⟩, hR_b⟩, hT_b⟩
    have hα_le : cc.alphaNum ≤ cert.sAlpha := Nat.le_of_ble_eq_true hα_b
    have hlo64 : 397870912 ≤ cc.loShift := Nat.le_of_ble_eq_true hlo64_b
    have hshHi : cc.hiShift + cert.lnCDivPiHi ≤ 2 * CUT_SHIFT := Nat.le_of_ble_eq_true hshHi_b
    have hshLo : cc.loShift + cert.lnCDivPiLo ≤ 2 * CUT_SHIFT := Nat.le_of_ble_eq_true hshLo_b
    have hlo_tele := slideCutTeleCheckNat_sound hprof hcuts cert.dBox (.unitNeg j)
      cc.loT0 cc.loP0 cc.loPb cc.loD cc.loC (cert.dBox * CUT_SHIFT) (cert.dBox * cc.loShift) hlo_b
    have hsum_lo : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitNeg j) 1 i * d i = -d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd hj hnot
    rw [hsum_lo] at hlo_tele
    have hd_ge : ((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d j := by
      push_cast at hlo_tele
      nlinarith [show ((cert.dBox : ℝ) * (CUT_SHIFT : ℝ) - (cert.dBox : ℝ) * (cc.loShift : ℝ)) / 16777216 =
        (cert.dBox : ℝ) * (((CUT_SHIFT : ℝ) - (cc.loShift : ℝ)) / 16777216) by ring]
    have hhi_tele := slideCutTeleCheckNat_sound hprof hcuts cert.dBox (.unitPos j)
      cc.hiT0 cc.hiP0 cc.hiPb cc.hiD cc.hiC (cert.dBox * cc.hiShift) (cert.dBox * CUT_SHIFT) hhi_b
    have hsum_hi : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitPos j) 1 i * d i = d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd hj hnot
    rw [hsum_hi] at hhi_tele
    have hd_le : d j ≤ ((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
      push_cast at hhi_tele
      nlinarith [show ((cert.dBox : ℝ) * (cc.hiShift : ℝ) - (cert.dBox : ℝ) * (CUT_SHIFT : ℝ)) / 16777216 =
        (cert.dBox : ℝ) * (((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) by ring]
    -- Part 1: `1 / 64^2 ≤ gsRatio j`
    have hgs64 : (1 : ℝ) / 64 ^ 2 ≤ gsRatio j := by
      have hneg_le : -d j ≤ (139000000 : ℝ) / 16777216 := by
        have hlo64R : (397870912 : ℝ) ≤ (cc.loShift : ℝ) := by exact_mod_cast hlo64
        have hshR : (CUT_SHIFT : ℝ) = 536870912 := by unfold CUT_SHIFT; norm_num
        linarith
      have hexp64 := exp_le_64sq_cut (-d j) hneg_le
      dsimp only [d] at hexp64
      rw [Real.exp_neg, Real.exp_log (hpos j hjs)] at hexp64
      have hgpos := hpos j hjs
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 64 ^ 2)]
      have hmul := mul_le_mul_of_nonneg_left hexp64 hgpos.le
      rw [mul_inv_cancel₀ hgpos.ne'] at hmul; linarith
    -- Bounds on `x = log(π / c) - d j`
    set aShift : Nat := 2 * CUT_SHIFT - (cc.hiShift + cert.lnCDivPiHi)
    set bShift : Nat := 2 * CUT_SHIFT - (cc.loShift + cert.lnCDivPiLo)
    set aR : ℝ := ((aShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
    set bR : ℝ := ((bShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
    have haShift_R : (aShift : ℝ) = 2 * (CUT_SHIFT : ℝ) - ((cc.hiShift : ℝ) + (cert.lnCDivPiHi : ℝ)) := by
      dsimp only [aShift]; rw [Nat.cast_sub hshHi]; push_cast; ring
    have hbShift_R : (bShift : ℝ) = 2 * (CUT_SHIFT : ℝ) - ((cc.loShift : ℝ) + (cert.lnCDivPiLo : ℝ)) := by
      dsimp only [bShift]; rw [Nat.cast_sub hshLo]; push_cast; ring
    have ha : aR ≤ Real.log (Real.pi / (cert.c : ℝ)) - d j := by
      dsimp only [aR]; rw [haShift_R]; linarith [hln.2.1]
    have hb : Real.log (Real.pi / (cert.c : ℝ)) - d j ≤ bR := by
      dsimp only [bR]; rw [hbShift_R]; linarith [hln.2.2]
    have hlog_eq : Real.log (Real.pi / ((cert.c : ℝ) * gsRatio j)) = Real.log (Real.pi / (cert.c : ℝ)) - d j := by
      rw [show Real.pi / ((cert.c : ℝ) * gsRatio j) = (Real.pi / (cert.c : ℝ)) / gsRatio j by ring,
        Real.log_div (div_pos Real.pi_pos hc_pos).ne' (hpos j hjs).ne']
    -- Part 2: Tiered `θ_3` bound
    have hth : theta3 ((cert.c : ℝ) * gsRatio j) ≤
        Real.exp ((tierLnC24 cc.tier : ℝ) / 16777216) *
          Real.exp (max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) / 2) := by
      rw [← hlog_eq]
      refine theta3_le_exp_tier (mul_pos hc_pos (hpos j hjs)) cc.tier ?_
      rw [hlog_eq]
      match htier : cc.tier with
      | 2 =>
        rw [htier] at hT_b; simp only [Bool.or_eq_true] at hT_b
        rcases hT_b with h1 | h2
        · left
          have h1R : (bShift : ℝ) + (LOG3_HI24 : ℝ) ≤ (CUT_SHIFT : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h1
          dsimp only [bR] at hb; linarith
        · right
          have h2R : (CUT_SHIFT : ℝ) + (LOG3_HI24 : ℝ) ≤ (aShift : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h2
          dsimp only [aR] at ha; linarith
      | 1 =>
        rw [htier] at hT_b; simp only [Bool.or_eq_true] at hT_b
        rcases hT_b with h1 | h2
        · left
          have h1R : (bShift : ℝ) + (LOG2_HI24 : ℝ) ≤ (CUT_SHIFT : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h1
          dsimp only [bR] at hb; linarith
        · right
          have h2R : (CUT_SHIFT : ℝ) + (LOG2_HI24 : ℝ) ≤ (aShift : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h2
          dsimp only [aR] at ha; linarith
      | 0 => trivial
      | _ + 3 => trivial
    -- Part 3: Linear chord bound
    set αR : ℝ := (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ)
    set βR : ℝ := (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216)
    have hα0 : 0 ≤ αR := by positivity
    have hα1 : αR ≤ 1 := (div_le_one hsAlphaR).mpr (by exact_mod_cast hα_le)
    have hL_real : 0 ≤ αR * aR + βR := by
      by_cases hlt : aShift < CUT_SHIFT
      · rw [nat_blt_true' hlt] at hL_b
        have hLN := Nat.le_of_ble_eq_true hL_b
        have hLR : (cc.alphaNum : ℝ) * ((CUT_SHIFT : ℝ) - (aShift : ℝ)) ≤ (cc.betaNum : ℝ) := by
          have hc : ((cc.alphaNum * (CUT_SHIFT - aShift) : Nat) : ℝ) ≤ (cc.betaNum : ℝ) := by exact_mod_cast hLN
          rw [Nat.cast_mul, Nat.cast_sub hlt.le] at hc; exact hc
        dsimp only [αR, βR, aR]
        have hden : (0 : ℝ) < (cert.sAlpha : ℝ) * 16777216 := by positivity
        rw [show (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (((aShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) +
              (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) =
            ((cc.betaNum : ℝ) - (cc.alphaNum : ℝ) * ((CUT_SHIFT : ℝ) - (aShift : ℝ))) /
              ((cert.sAlpha : ℝ) * 16777216) by ring]
        exact div_nonneg (by linarith) hden.le
      · have ha_nn : 0 ≤ aR := by
          dsimp only [aR]
          have : (CUT_SHIFT : ℝ) ≤ (aShift : ℝ) := by exact_mod_cast (show CUT_SHIFT ≤ aShift by omega)
          linarith
        have hβ_nn : 0 ≤ βR := by dsimp only [βR]; positivity
        nlinarith
    have hR_real : bR ≤ αR * bR + βR := by
      by_cases hgt : CUT_SHIFT < bShift
      · rw [nat_blt_true' hgt] at hR_b
        have hRN := Nat.le_of_ble_eq_true hR_b
        have hRR : ((cert.sAlpha : ℝ) - (cc.alphaNum : ℝ)) * ((bShift : ℝ) - (CUT_SHIFT : ℝ)) ≤ (cc.betaNum : ℝ) := by
          have hc : (((cert.sAlpha - cc.alphaNum) * (bShift - CUT_SHIFT) : Nat) : ℝ) ≤ (cc.betaNum : ℝ) := by exact_mod_cast hRN
          rw [Nat.cast_mul, Nat.cast_sub hα_le, Nat.cast_sub hgt.le] at hc; exact hc
        dsimp only [αR, βR, bR]
        have hden : (0 : ℝ) < (cert.sAlpha : ℝ) * 16777216 := by positivity
        rw [← sub_nonneg,
          show (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (((bShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) +
                (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
                ((bShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 =
              ((cc.betaNum : ℝ) - ((cert.sAlpha : ℝ) - (cc.alphaNum : ℝ)) * ((bShift : ℝ) - (CUT_SHIFT : ℝ))) /
                ((cert.sAlpha : ℝ) * 16777216) by field_simp [hsAlphaR.ne']; ring]
        exact div_nonneg (by linarith) hden.le
      · have hb_np : bR ≤ 0 := by
          dsimp only [bR]
          have : (bShift : ℝ) ≤ (CUT_SHIFT : ℝ) := by exact_mod_cast (show bShift ≤ CUT_SHIFT by omega)
          linarith
        have hβ_nn : 0 ≤ βR := by dsimp only [βR]; positivity
        nlinarith
    have hmax := max_zero_le_linear_of_bounds ha hb hα0 hα1 hL_real hR_real
    have hlog_step := mul_le_mul_of_nonneg_left hln.2.2 hα0
    have hmw : weightValR (.negList (cutAlphaList cert.coords)) 1 j = -(cc.alphaNum : ℝ) := by
      unfold weightValR; dsimp only []; rw [cutAlphaList_getD, hget]; simp
    refine ⟨hgs64, by rw [hget]; simpa using hth, ?_⟩
    rw [hget, hmw]; simp only [Option.map_some, Option.getD_some]
    dsimp only [αR, βR] at hmax hlog_step
    linarith [show (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
        (cc.alphaNum : ℝ) * (cert.lnCDivPiLo : ℝ) / ((cert.sAlpha : ℝ) * 16777216) +
        (-(cc.alphaNum : ℝ) * d j) / (cert.sAlpha : ℝ) =
      (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (-(cert.lnCDivPiLo : ℝ) / 16777216) -
        (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * d j +
        (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) by ring]
  -- Assemble `1/64^2 ≤ gsRatio j` for ALL `j < s` (including `j = 0`, where `gsRatio 0 = 1`)
  have hall_64 : ∀ j < s, (1 : ℝ) / 64 ^ 2 ≤ gsRatio j := fun j hj => by
    by_cases hj0 : j = 0
    · subst hj0
      have hd0 : Real.log (gsRatio 0) = 0 := hprof.hd0
      have hg0 : gsRatio 0 = 1 := by
        have := congrArg Real.exp hd0
        rw [Real.exp_log (hpos 0 hj), Real.exp_zero] at this; exact this
      rw [hg0]; norm_num
    · exact (hcoord_all j (Finset.mem_Ico.mpr ⟨by omega, hj⟩)).1
  -- Assemble `ChernoffProfile s gsRatio` with `nodeUB := cert.nodeUB ≤ nodeCap`!
  let fZ : Nat → ℝ := fun u => if u < s then theta3 ((cert.c : ℝ) * gsRatio u) else 1
  let fP : Nat → ℝ := fun u => (fZ u - 1) / 2
  have hfZ_ge1 : ∀ u, (1 : ℝ) ≤ fZ u := fun u => by
    dsimp only [fZ]; split_ifs with hu
    · exact theta3_ge_one (mul_pos hc_pos (hpos u hu))
    · exact le_rfl
  have hfP_eq : ∀ u < s, (theta3 ((cert.c : ℝ) * gsRatio u) - 1) / 2 ≤ fP u := fun u hu => by
    dsimp only [fP, fZ]; simp [hu]
  have hprod_le :
      (∏ j ∈ Finset.Ico 1 s, fZ j) ≤
        Real.exp ((cutSumLnC cert.coords : ℝ) / 16777216) *
          Real.exp ((∑ j ∈ Finset.Ico 1 s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2) := by
    have hpt : ∀ j ∈ Finset.Ico 1 s, fZ j ≤
        Real.exp (((cert.coords[j - 1]?.map (fun cc => tierLnC24 cc.tier)).getD 0 : ℝ) / 16777216) *
          Real.exp (max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) / 2) := fun j hj => by
      dsimp only [fZ]; rw [ite_eq_left (Finset.mem_Ico.mp hj).2]
      exact (hcoord_all j hj).2.1
    have h1 := prod_le_prod_nn'' (Finset.Ico 1 s) (fun j _ => by linarith [hfZ_ge1 j]) hpt
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_div] at h1
    have hsumC : ∑ j ∈ Finset.Ico 1 s, ((cert.coords[j - 1]?.map (fun cc => tierLnC24 cc.tier)).getD 0 : ℝ) =
        (cutSumLnC cert.coords : ℝ) := by
      rw [show s = (s - 1) + 1 by omega, sum_Ico_eq_range_shift'', ← hlen, cutSumLnC_eq]
      exact Finset.sum_congr rfl fun k _ => by simp
    rwa [hsumC] at h1
  have hmain_tele := slideCutTeleCheckNat_sound hprof hcuts cert.dMain (.negList (cutAlphaList cert.coords))
    cert.mainT0 cert.mainP0 cert.mainPb cert.mainD cert.mainC
    (cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * cutSumAlphas cert.coords * cert.lnCDivPiLo)
    (cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) + cutSumLnC cert.coords * (2 * cert.sAlpha * cert.dMain) +
      cert.dMain * cutSumBetas cert.coords)
    hmain_b
  have hsum_max :
      ∑ j ∈ Finset.Ico 1 s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) ≤
        ((cutSumBetas cert.coords : ℝ) - (cutSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
          ((cert.sAlpha : ℝ) * 16777216) +
        (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * cutSumAlphas cert.coords * cert.lnCDivPiLo : Nat) : ℝ) -
          ((cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) + cutSumLnC cert.coords * (2 * cert.sAlpha * cert.dMain) +
            cert.dMain * cutSumBetas cert.coords : Nat) : ℝ)) /
          ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) := by
    have h1 := Finset.sum_le_sum fun j hj => (hcoord_all j hj).2.2
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.sum_mul] at h1
    have hbeta_eq : ∑ j ∈ Finset.Ico 1 s, ((cert.coords[j - 1]?.map (fun cc => cc.betaNum)).getD 0 : ℝ) =
        (cutSumBetas cert.coords : ℝ) := by
      rw [show s = (s - 1) + 1 by omega, sum_Ico_eq_range_shift'', ← hlen, cutSumBetas_eq]
      exact Finset.sum_congr rfl fun k _ => by simp
    have halpha_eq : ∑ j ∈ Finset.Ico 1 s, ((cert.coords[j - 1]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ) =
        (cutSumAlphas cert.coords : ℝ) := by
      rw [show s = (s - 1) + 1 by omega, sum_Ico_eq_range_shift'', ← hlen, cutSumAlphas_eq]
      exact Finset.sum_congr rfl fun k _ => by simp
    have hmain_div :
        (∑ j ∈ Finset.Ico 1 s, weightValR (.negList (cutAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) ≤
          (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * cutSumAlphas cert.coords * cert.lnCDivPiLo : Nat) : ℝ) -
            ((cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) + cutSumLnC cert.coords * (2 * cert.sAlpha * cert.dMain) +
              cert.dMain * cutSumBetas cert.coords : Nat) : ℝ)) /
            ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) := by
      have hdiv1 := div_le_div_of_nonneg_right hmain_tele (by positivity : (0 : ℝ) ≤ (cert.sAlpha : ℝ) * (cert.dMain : ℝ))
      have hlhs_eq : ((cert.dMain : ℝ) * ∑ j ∈ Finset.Ico 1 s, weightValR (.negList (cutAlphaList cert.coords)) 1 j * d j) /
          ((cert.sAlpha : ℝ) * (cert.dMain : ℝ)) =
        (∑ j ∈ Finset.Ico 1 s, weightValR (.negList (cutAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) := by
        field_simp [hdMainR.ne', hsAlphaR.ne']
      rw [hlhs_eq] at hdiv1; convert hdiv1 using 1; ring
    rw [hbeta_eq, halpha_eq] at h1
    linarith [show ((cutSumBetas cert.coords : ℝ) - (cutSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
        ((cert.sAlpha : ℝ) * 16777216) =
      (cutSumBetas cert.coords : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
        (cutSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ) / ((cert.sAlpha : ℝ) * 16777216) by ring]
  have htot_real :
      (cert.c : ℝ) + (cutSumLnC cert.coords : ℝ) / 16777216 +
        (∑ j ∈ Finset.Ico 1 s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2 ≤
      (cert.xNum24 : ℝ) / 16777216 := by
    push_cast at hsum_max
    have halg :
        (cert.c : ℝ) + (cutSumLnC cert.coords : ℝ) / 16777216 +
          (((cutSumBetas cert.coords : ℝ) - (cutSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
              ((cert.sAlpha : ℝ) * 16777216) +
            (((cert.xNum24 : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
                (cert.dMain : ℝ) * (cutSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) -
              ((cert.c : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) +
                (cutSumLnC cert.coords : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
                (cert.dMain : ℝ) * (cutSumBetas cert.coords : ℝ))) /
              ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216)) / 2 =
        (cert.xNum24 : ℝ) / 16777216 := by
      field_simp [hsAlphaR.ne', hdMainR.ne']; ring
    linarith
  have hprod_exp : Real.exp (cert.c : ℝ) * ∏ j ∈ Finset.Ico 1 s, fZ j ≤
      Real.exp ((cert.xNum24 : ℝ) / 16777216) := by
    calc Real.exp (cert.c : ℝ) * ∏ j ∈ Finset.Ico 1 s, fZ j
        ≤ Real.exp (cert.c : ℝ) * (Real.exp ((cutSumLnC cert.coords : ℝ) / 16777216) *
            Real.exp ((∑ j ∈ Finset.Ico 1 s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2)) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = Real.exp ((cert.c : ℝ) + (cutSumLnC cert.coords : ℝ) / 16777216 +
            (∑ j ∈ Finset.Ico 1 s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2) := by
          rw [Real.exp_add, Real.exp_add, mul_assoc]
      _ ≤ Real.exp ((cert.xNum24 : ℝ) / 16777216) := Real.exp_le_exp.mpr htot_real
  have hcxR : (cert.c : ℝ) + 5 ≤ (cert.xNum24 : ℝ) / 16777216 := by
    have h : (((cert.c + 5) * 16777216 : Nat) : ℝ) ≤ (cert.xNum24 : ℝ) := by exact_mod_cast hcxN
    push_cast at h; linarith
  have hnode_le : Real.exp (cert.c : ℝ) * chernoffSR fZ fP (s - 1) ≤ (cert.nodeUB : ℝ) := by
    have h1 := exp_mul_chernoffSR_le_half_succ hs1 hs148 hcxR hfZ_ge1 hprod_exp
    have h2 : (((s + 1 : Nat) : ℝ) / 2) * Real.exp ((cert.xNum24 : ℝ) / 16777216) ≤ (cert.nodeUB : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp
      push_cast at hexp ⊢; linarith
    exact h1.trans h2
  refine ⟨⟨{
    c := (cert.c : ℝ)
    hc_pos := hc_pos
    fZ := fZ
    fP := fP
    hfZ_nn := fun u => by linarith [hfZ_ge1 u]
    hfP_nn := fun u => by dsimp only [fP]; linarith [hfZ_ge1 u]
    hfZ := fun u hu => by dsimp only [fZ]; simp [hu]
    hfP := hfP_eq
    nodeUB := cert.nodeUB
    hnodeUB := hnode_le
  }, hcap⟩, hall_64⟩

/-- **Master `SlideDualCutTree` Soundness Theorem**:
any passing `checkSlideDualCutTree s β₁ pbCap slackNat nodeCap [] tree = true` certifies BOTH
`∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap` AND `∀ j < s, 1 / 64^2 ≤ gsRatio j`! -/
theorem checkSlideDualCutTree_sound {s β₁ pbCap slackNat nodeCap : Nat}
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfileCap s β₁ pbCap slackNat (fun j => Real.log (gsRatio j))) :
    ∀ (cuts : List (Nat × Bool × Nat)) (tree : SlideDualCutTree),
      CutsHold s (fun j => Real.log (gsRatio j)) cuts →
      checkSlideDualCutTree s β₁ pbCap slackNat nodeCap cuts tree = true →
      (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap) ∧
      (∀ j < s, (1 : ℝ) / 64 ^ 2 ≤ gsRatio j)
  | cuts, .leaf cert, hcuts, hchk =>
      checkSlideDualLeaf_sound cert hchk hpos hprof hcuts
  | cuts, .split j cutNat leT geT, hcuts, hchk => by
      unfold checkSlideDualCutTree at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hj1_b, hjs_b⟩, hle_b⟩, hge_b⟩
      have hj1 : 1 ≤ j := Nat.le_of_ble_eq_true hj1_b
      have hjs : j < s := Nat.le_of_ble_eq_true hjs_b
      rcases le_total (Real.log (gsRatio j)) (((cutNat : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) with hle | hge
      · exact checkSlideDualCutTree_sound hpos hprof ((j, true, cutNat) :: cuts) leT
          ⟨hj1, hjs, by simpa using hle, hcuts⟩ hle_b
      · exact checkSlideDualCutTree_sound hpos hprof ((j, false, cutNat) :: cuts) geT
          ⟨hj1, hjs, by simpa using hge, hcuts⟩ hge_b

#print axioms chernoffSR_eq_half_H
#print axioms exp_mul_chernoffSR_le_half_succ
#print axioms theta3_le_exp_tier
#print axioms slideCutTeleCheckNat_sound
#print axioms checkSlideDualCutTree_sound

end HermiteSVP.Bkz.SlideDualCutTree
