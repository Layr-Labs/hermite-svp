import Submission.W4Math.W4StrassenVerifier
import Submission.W4Math.W4PolyBridge

/-!
# Wave-4 Kernel-Decidable Strassen `Δ_L` & Concave `Δ_X` Certificate Verifiers

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.W4.StrassenCertCheck

open HermiteSVP.W4.BabaiSoundness
open HermiteSVP.W4.PsiFarkas
open HermiteSVP.W4.FarkasVerifier
open HermiteSVP.W4.StrassenVerifier
open HermiteSVP.W4.PolyBridge
open HermiteSVP.Bkz.SlideDualBridge
open HermiteSVP.Bkz.W3Coroutine
open scoped BigOperators

/-! ## Section 1: Fixed-Point Scale `S = 2^24` & Proved Analytic Constants -/

abbrev S_NAT : Nat := 16777216
abbrev S_INT : Int := 16777216
abbrev S_STEP : Nat := 2097152 -- `2^21 = S_NAT / 8`

/-- `23255966 / 2^24 ≤ 2 * log 2 ≤ 23255980 / 2^24`. -/
abbrev TWO_LN2_LO : Int := 23258000
abbrev TWO_LN2_HI : Int := 23258300

/-- `9076645 / 2^24 ≤ 3 / (8 * log 2) ≤ 9076653 / 2^24`. -/
abbrev SLOPE_LO : Int := 9076550
abbrev SLOPE_HI : Int := 9076750

/-- `exp(1/8) ≤ 19011085 / 2^24` and `exp(-1/8) ≤ 14805851 / 2^24`. -/
abbrev E8_HI : Nat := 19011085
abbrev EM8_HI : Nat := 14805851

private theorem exp_le_poly5 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 8) :
    Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 100 := by
  have h := Real.exp_bound (x := r) (n := 5) (by rw [abs_of_nonneg hr0]; linarith) (by decide)
  rw [abs_of_nonneg hr0] at h
  have hsum : (∑ m ∈ Finset.range 5, r ^ m / (m.factorial : ℝ)) =
      1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hle := (abs_sub_le_iff.mp h).1
  have hcoef : r ^ 5 * (((5 : Nat).succ : ℝ) / ((5 : Nat).factorial * 5)) = r ^ 5 / 100 := by
    have : (((5 : Nat).succ : ℝ) / ((5 : Nat).factorial * 5)) = 1 / 100 := by norm_num [Nat.factorial]
    rw [this]; ring
  linarith

private theorem poly4_le_exp {r : ℝ} (hr0 : 0 ≤ r) :
    1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 ≤ Real.exp r := by
  have h := Real.sum_le_exp_of_nonneg hr0 5
  have hsum : (∑ m ∈ Finset.range 5, r ^ m / (m.factorial : ℝ)) =
      1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  linarith

theorem two_log_two_bounds :
    (TWO_LN2_LO : ℝ) / (S_NAT : ℝ) ≤ 2 * Real.log 2 ∧
    2 * Real.log 2 ≤ (TWO_LN2_HI : ℝ) / (S_NAT : ℝ) := by
  have sq_le : ∀ {x a b : ℝ}, 0 ≤ x → x ≤ a → a * a ≤ b → x ^ 2 ≤ b := fun hx hxa hab => by
    rw [sq]; exact (mul_le_mul hxa hxa hx (hx.trans hxa)).trans hab
  have sq_ge : ∀ {x a b : ℝ}, 0 ≤ a → a ≤ x → b ≤ a * a → b ≤ x ^ 2 := fun ha hax hba => by
    rw [sq]; exact hba.trans (mul_le_mul hax hax ha (ha.trans hax))
  constructor
  · set z : ℝ := (TWO_LN2_LO : ℝ) / (16 * (S_NAT : ℝ))
    have hz0 : 0 ≤ z := by dsimp only [z]; norm_num
    have hz1 : z ≤ (866429 : ℝ) / 10000000 := by dsimp only [z]; norm_num
    have hz2 : z ^ 2 ≤ (75070 : ℝ) / 10000000 := sq_le hz0 hz1 (by norm_num)
    have hz3 : z ^ 3 ≤ (6505 : ℝ) / 10000000 := by
      rw [show z ^ 3 = z ^ 2 * z by ring]
      exact (mul_le_mul hz2 hz1 hz0 (by norm_num)).trans (by norm_num)
    have hz4 : z ^ 4 ≤ (564 : ℝ) / 10000000 := by
      rw [show z ^ 4 = z ^ 3 * z by ring]
      exact (mul_le_mul hz3 hz1 hz0 (by norm_num)).trans (by norm_num)
    have hz5 : z ^ 5 ≤ (49 : ℝ) / 10000000 := by
      rw [show z ^ 5 = z ^ 4 * z by ring]
      exact (mul_le_mul hz4 hz1 hz0 (by norm_num)).trans (by norm_num)
    set e1 : ℝ := Real.exp z
    have he1 : 0 ≤ e1 := (Real.exp_pos z).le
    have h1 := exp_le_poly5 hz0 (hz1.trans (by norm_num))
    have hp0 : e1 ≤ (10905077 : ℝ) / 10000000 := by dsimp only [e1]; linarith
    have hp2 : e1 ^ 2 ≤ (11892071 : ℝ) / 10000000 := sq_le he1 hp0 (by norm_num)
    have hp4 : e1 ^ 4 ≤ (141421355 : ℝ) / 100000000 := by
      rw [show e1 ^ 4 = (e1 ^ 2) ^ 2 by ring]; exact sq_le (pow_nonneg he1 2) hp2 (by norm_num)
    have hp8 : e1 ^ 8 ≤ (199999999 : ℝ) / 100000000 := by
      rw [show e1 ^ 8 = (e1 ^ 4) ^ 2 by ring]; exact sq_le (pow_nonneg he1 4) hp4 (by norm_num)
    have hpow : e1 ^ 16 ≤ 4 := by
      rw [show e1 ^ 16 = (e1 ^ 8) ^ 2 by ring]; exact sq_le (pow_nonneg he1 8) hp8 (by norm_num)
    have hpow' : Real.exp ((TWO_LN2_LO : ℝ) / (S_NAT : ℝ)) ≤ 4 := by
      have harg : (16 : Nat) * z = (TWO_LN2_LO : ℝ) / (S_NAT : ℝ) := by dsimp only [z]; ring
      simpa only [e1, ← Real.exp_nat_mul, harg] using hpow
    have hlog := Real.log_le_log (Real.exp_pos _) hpow'
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
    simpa using hlog
  · set z : ℝ := (TWO_LN2_HI : ℝ) / (16 * (S_NAT : ℝ))
    have hz0 : 0 ≤ z := by dsimp only [z]; norm_num
    have hz1 : (866439 : ℝ) / 10000000 ≤ z := by dsimp only [z]; norm_num
    have hz2 : (75071 : ℝ) / 10000000 ≤ z ^ 2 := sq_ge (by norm_num) hz1 (by norm_num)
    have hz3 : (6504 : ℝ) / 10000000 ≤ z ^ 3 := by
      rw [show z ^ 3 = z ^ 2 * z by ring]
      exact (by norm_num : (6504 : ℝ) / 10000000 ≤ (75071 : ℝ) / 10000000 * ((866439 : ℝ) / 10000000)).trans
        (mul_le_mul hz2 hz1 (by norm_num) (pow_nonneg hz0 2))
    have hz4 : (563 : ℝ) / 10000000 ≤ z ^ 4 := by
      rw [show z ^ 4 = z ^ 3 * z by ring]
      exact (by norm_num : (563 : ℝ) / 10000000 ≤ (6504 : ℝ) / 10000000 * ((866439 : ℝ) / 10000000)).trans
        (mul_le_mul hz3 hz1 (by norm_num) (pow_nonneg hz0 3))
    set e1 : ℝ := Real.exp z
    have h1 := poly4_le_exp hz0
    have hp0 : (10905078 : ℝ) / 10000000 ≤ e1 := by dsimp only [e1]; linarith
    have hp2 : (11892072 : ℝ) / 10000000 ≤ e1 ^ 2 := sq_ge (by norm_num) hp0 (by norm_num)
    have hp4 : (14142137 : ℝ) / 10000000 ≤ e1 ^ 4 := by
      rw [show e1 ^ 4 = (e1 ^ 2) ^ 2 by ring]; exact sq_ge (by norm_num) hp2 (by norm_num)
    have hp8 : (20000001 : ℝ) / 10000000 ≤ e1 ^ 8 := by
      rw [show e1 ^ 8 = (e1 ^ 4) ^ 2 by ring]; exact sq_ge (by norm_num) hp4 (by norm_num)
    have hpow : (4 : ℝ) ≤ e1 ^ 16 := by
      rw [show e1 ^ 16 = (e1 ^ 8) ^ 2 by ring]; exact sq_ge (by norm_num) hp8 (by norm_num)
    have hpow' : (4 : ℝ) ≤ Real.exp ((TWO_LN2_HI : ℝ) / (S_NAT : ℝ)) := by
      have harg : (16 : Nat) * z = (TWO_LN2_HI : ℝ) / (S_NAT : ℝ) := by dsimp only [z]; ring
      simpa only [e1, ← Real.exp_nat_mul, harg] using hpow
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hpow'
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
    simpa using hlog

theorem slope_bounds :
    (SLOPE_LO : ℝ) / (S_NAT : ℝ) ≤ 3 / (8 * Real.log 2) ∧
    3 / (8 * Real.log 2) ≤ (SLOPE_HI : ℝ) / (S_NAT : ℝ) := by
  have ⟨hlo, hhi⟩ := two_log_two_bounds
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Real.log 2)]
    have h1 : (SLOPE_LO : ℝ) / (S_NAT : ℝ) * (4 * ((TWO_LN2_HI : ℝ) / (S_NAT : ℝ))) ≤ 3 := by norm_num
    nlinarith
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.log 2)]
    have h1 : (3 : ℝ) ≤ (SLOPE_HI : ℝ) / (S_NAT : ℝ) * (4 * ((TWO_LN2_LO : ℝ) / (S_NAT : ℝ))) := by norm_num
    nlinarith

theorem exp_eighth_le : Real.exp (1 / 8 : ℝ) ≤ (E8_HI : ℝ) / (S_NAT : ℝ) := by
  have h := exp_le_poly5 (r := 1 / 8) (by norm_num) (by norm_num)
  have hnum : (1 : ℝ) + 1 / 8 + (1 / 8) ^ 2 / 2 + (1 / 8) ^ 3 / 6 + (1 / 8) ^ 4 / 24 + (1 / 8) ^ 5 / 100 ≤
      (E8_HI : ℝ) / (S_NAT : ℝ) := by norm_num
  exact h.trans hnum

theorem exp_neg_eighth_le : Real.exp (-(1 / 8 : ℝ)) ≤ (EM8_HI : ℝ) / (S_NAT : ℝ) := by
  have h := poly4_le_exp (r := 1 / 8) (by norm_num)
  rw [Real.exp_neg]
  have hnum : (1 : ℝ) ≤ ((EM8_HI : ℝ) / (S_NAT : ℝ)) *
      (1 + 1 / 8 + (1 / 8) ^ 2 / 2 + (1 / 8) ^ 3 / 6 + (1 / 8) ^ 4 / 24) := by norm_num
  have hmul : (1 : ℝ) ≤ ((EM8_HI : ℝ) / (S_NAT : ℝ)) * Real.exp (1 / 8 : ℝ) := by
    have : 0 ≤ (EM8_HI : ℝ) / (S_NAT : ℝ) := by norm_num
    nlinarith
  rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-! ## Section 2: Pure-`Nat` `O(log y)` Fixed-Point `expNegUpperFp` & `expPosUpperFp` -/

def fpMulUp (a b : Nat) : Nat := (a * b + S_NAT - 1) / S_NAT
def fpMulDn (a b : Nat) : Nat := (a * b) / S_NAT

private theorem nat_le_ceil_div_mul (a k : Nat) (hk : 0 < k) :
    a ≤ ((a + k - 1) / k) * k := by
  have hmod := Nat.div_add_mod (a + k - 1) k
  have hlt := Nat.mod_lt (a + k - 1) hk
  rw [Nat.mul_comm] at hmod
  omega

theorem fpMulUp_sound (a b : Nat) :
    ((a : ℝ) / (S_NAT : ℝ)) * ((b : ℝ) / (S_NAT : ℝ)) ≤ (fpMulUp a b : ℝ) / (S_NAT : ℝ) := by
  unfold fpMulUp
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  have hdiv := nat_le_ceil_div_mul (a * b) S_NAT (by decide)
  have hdivR : (a : ℝ) * (b : ℝ) ≤ (((a * b + S_NAT - 1) / S_NAT : Nat) : ℝ) * (S_NAT : ℝ) := by
    exact_mod_cast hdiv
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
  have h1 := mul_le_mul_of_nonneg_right hdivR hS.le
  linarith

theorem fpMulDn_sound (a b : Nat) :
    (fpMulDn a b : ℝ) / (S_NAT : ℝ) ≤ ((a : ℝ) / (S_NAT : ℝ)) * ((b : ℝ) / (S_NAT : ℝ)) := by
  unfold fpMulDn
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  have hdiv : ((a * b) / S_NAT) * S_NAT ≤ a * b := Nat.div_mul_le_self (a * b) S_NAT
  have hdivR : (((a * b) / S_NAT : Nat) : ℝ) * (S_NAT : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    exact_mod_cast hdiv
  rw [div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hS hS)]
  have h1 := mul_le_mul_of_nonneg_right hdivR hS.le
  linarith

def fpPowUp (base : Nat) : Nat → Nat
  | 0 => S_NAT
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      let h := fpPowUp base ((n + 1) / 2)
      fpMulUp h h
    else
      fpMulUp base (fpPowUp base n)
termination_by n => n

theorem fpPowUp_sound (base : Nat) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ (base : ℝ) / (S_NAT : ℝ)) :
    ∀ n : Nat, x ^ n ≤ (fpPowUp base n : ℝ) / (S_NAT : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [fpPowUp]
    | succ m =>
      rw [fpPowUp]
      split_ifs with heven
      · have hlt : (m + 1) / 2 < m + 1 := by omega
        have hhalf := ih ((m + 1) / 2) hlt
        have hsq : x ^ (m + 1) = (x ^ ((m + 1) / 2)) * (x ^ ((m + 1) / 2)) := by
          rw [← pow_add, show (m + 1) / 2 + (m + 1) / 2 = m + 1 by omega]
        rw [hsq]
        exact (mul_le_mul hhalf hhalf (pow_nonneg hx0 _) (by positivity)).trans (fpMulUp_sound _ _)
      · have hprev := ih m (Nat.lt_succ_self m)
        rw [pow_succ']
        exact (mul_le_mul hx hprev (pow_nonneg hx0 _) (by positivity)).trans (fpMulUp_sound _ _)

def expSmallLoFp (r : Nat) : Nat :=
  let r2 := fpMulDn r r
  let r3 := fpMulDn r2 r
  let r4 := fpMulDn r3 r
  S_NAT + r + r2 / 2 + r3 / 6 + r4 / 24

theorem expSmallLoFp_pos (r : Nat) : 0 < expSmallLoFp r := by
  unfold expSmallLoFp; dsimp only; exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _) _

theorem expSmallLoFp_sound (r : Nat) :
    (expSmallLoFp r : ℝ) / (S_NAT : ℝ) ≤ Real.exp ((r : ℝ) / (S_NAT : ℝ)) := by
  set x : ℝ := (r : ℝ) / (S_NAT : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hr2 : (fpMulDn r r : ℝ) / (S_NAT : ℝ) ≤ x ^ 2 := by rw [sq]; exact fpMulDn_sound r r
  have hr3 : (fpMulDn (fpMulDn r r) r : ℝ) / (S_NAT : ℝ) ≤ x ^ 3 := by
    have h1 : (fpMulDn (fpMulDn r r) r : ℝ) / (S_NAT : ℝ) ≤ ((fpMulDn r r : ℝ) / (S_NAT : ℝ)) * x :=
      fpMulDn_sound (fpMulDn r r) r
    have h2 : ((fpMulDn r r : ℝ) / (S_NAT : ℝ)) * x ≤ x ^ 2 * x := mul_le_mul_of_nonneg_right hr2 hx0
    linarith [show x ^ 2 * x = x ^ 3 by ring]
  have hr4 : (fpMulDn (fpMulDn (fpMulDn r r) r) r : ℝ) / (S_NAT : ℝ) ≤ x ^ 4 := by
    have h1 : (fpMulDn (fpMulDn (fpMulDn r r) r) r : ℝ) / (S_NAT : ℝ) ≤
        ((fpMulDn (fpMulDn r r) r : ℝ) / (S_NAT : ℝ)) * x :=
      fpMulDn_sound (fpMulDn (fpMulDn r r) r) r
    have h2 : ((fpMulDn (fpMulDn r r) r : ℝ) / (S_NAT : ℝ)) * x ≤ x ^ 3 * x := mul_le_mul_of_nonneg_right hr3 hx0
    linarith [show x ^ 3 * x = x ^ 4 by ring]
  have hdiv_le : ∀ (a k : Nat), 0 < k → ((a / k : Nat) : ℝ) ≤ (a : ℝ) / (k : ℝ) := fun a k hk => by
    have hR : ((a / k : Nat) : ℝ) * (k : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.div_mul_le_self a k
    exact (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < (k : ℝ))).mpr hR
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  have hd2 : ((fpMulDn r r / 2 : Nat) : ℝ) / (S_NAT : ℝ) ≤ x ^ 2 / 2 := by
    have h1 : ((fpMulDn r r / 2 : Nat) : ℝ) / (S_NAT : ℝ) ≤ ((fpMulDn r r : ℝ) / (S_NAT : ℝ)) / 2 := by
      rw [div_div, mul_comm (S_NAT : ℝ) 2, ← div_div]
      exact div_le_div_of_nonneg_right (hdiv_le _ 2 (by decide)) hS.le
    linarith
  have hd3 : ((fpMulDn (fpMulDn r r) r / 6 : Nat) : ℝ) / (S_NAT : ℝ) ≤ x ^ 3 / 6 := by
    have h1 : ((fpMulDn (fpMulDn r r) r / 6 : Nat) : ℝ) / (S_NAT : ℝ) ≤
        ((fpMulDn (fpMulDn r r) r : ℝ) / (S_NAT : ℝ)) / 6 := by
      rw [div_div, mul_comm (S_NAT : ℝ) 6, ← div_div]
      exact div_le_div_of_nonneg_right (hdiv_le _ 6 (by decide)) hS.le
    linarith
  have hd4 : ((fpMulDn (fpMulDn (fpMulDn r r) r) r / 24 : Nat) : ℝ) / (S_NAT : ℝ) ≤ x ^ 4 / 24 := by
    have h1 : ((fpMulDn (fpMulDn (fpMulDn r r) r) r / 24 : Nat) : ℝ) / (S_NAT : ℝ) ≤
        ((fpMulDn (fpMulDn (fpMulDn r r) r) r : ℝ) / (S_NAT : ℝ)) / 24 := by
      rw [div_div, mul_comm (S_NAT : ℝ) 24, ← div_div]
      exact div_le_div_of_nonneg_right (hdiv_le _ 24 (by decide)) hS.le
    linarith
  have hexp := poly4_le_exp hx0
  have hsplit : (expSmallLoFp r : ℝ) / (S_NAT : ℝ) =
      1 + x + ((fpMulDn r r / 2 : Nat) : ℝ) / (S_NAT : ℝ) +
      ((fpMulDn (fpMulDn r r) r / 6 : Nat) : ℝ) / (S_NAT : ℝ) +
      ((fpMulDn (fpMulDn (fpMulDn r r) r) r / 24 : Nat) : ℝ) / (S_NAT : ℝ) := by
    set d2 := fpMulDn r r / 2
    set d3 := fpMulDn (fpMulDn r r) r / 6
    set d4 := fpMulDn (fpMulDn (fpMulDn r r) r) r / 24
    have heq : expSmallLoFp r = S_NAT + r + d2 + d3 + d4 := rfl
    rw [heq]; simp only [Nat.cast_add, add_div, x]; rw [div_self hS.ne']
  linarith only [hexp, hd2, hd3, hd4, hsplit]

def expSmallHiFp (r : Nat) : Nat :=
  let r2 := fpMulUp r r
  let r3 := fpMulUp r2 r
  let r4 := fpMulUp r3 r
  let r5 := fpMulUp r4 r
  S_NAT + r + (r2 + 1) / 2 + (r3 + 5) / 6 + (r4 + 23) / 24 + (r5 + 99) / 100

private theorem div_ceil_fp_le (a k : Nat) (hk : 0 < k) (val : ℝ)
    (ha : val ≤ (a : ℝ) / (S_NAT : ℝ)) :
    val / (k : ℝ) ≤ (((a + k - 1) / k : Nat) : ℝ) / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : val / (k : ℝ) ≤ ((a : ℝ) / (S_NAT : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right ha hkR.le
  have h2 : ((a : ℝ) / (S_NAT : ℝ)) / (k : ℝ) = ((a : ℝ) / (k : ℝ)) / (S_NAT : ℝ) := by ring
  have h3 : (a : ℝ) / (k : ℝ) ≤ (((a + k - 1) / k : Nat) : ℝ) := by
    have hR : (a : ℝ) ≤ (((a + k - 1) / k : Nat) : ℝ) * (k : ℝ) := by
      exact_mod_cast nat_le_ceil_div_mul a k hk
    exact (div_le_iff₀ hkR).mpr hR
  exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h3 hS.le)

theorem expSmallHiFp_sound (r : Nat) (hr : r ≤ S_STEP) :
    Real.exp ((r : ℝ) / (S_NAT : ℝ)) ≤ (expSmallHiFp r : ℝ) / (S_NAT : ℝ) := by
  set x : ℝ := (r : ℝ) / (S_NAT : ℝ)
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 8 := by
    have hrR : (r : ℝ) ≤ (S_STEP : ℝ) := by exact_mod_cast hr
    dsimp only [x]; rw [div_le_iff₀ hS]
    have h8 : (1 / 8 : ℝ) * (S_NAT : ℝ) = (S_STEP : ℝ) := by norm_num
    rw [h8]; exact hrR
  generalize hr2_def : fpMulUp r r = r2
  generalize hr3_def : fpMulUp r2 r = r3
  generalize hr4_def : fpMulUp r3 r = r4
  generalize hr5_def : fpMulUp r4 r = r5
  have hr2 : x ^ 2 ≤ (r2 : ℝ) / (S_NAT : ℝ) := by rw [← hr2_def, sq]; exact fpMulUp_sound r r
  have hr3 : x ^ 3 ≤ (r3 : ℝ) / (S_NAT : ℝ) := by
    rw [← hr3_def, show x ^ 3 = x ^ 2 * x by ring]
    exact (mul_le_mul_of_nonneg_right hr2 hx0).trans (fpMulUp_sound r2 r)
  have hr4 : x ^ 4 ≤ (r4 : ℝ) / (S_NAT : ℝ) := by
    rw [← hr4_def, show x ^ 4 = x ^ 3 * x by ring]
    exact (mul_le_mul_of_nonneg_right hr3 hx0).trans (fpMulUp_sound r3 r)
  have hr5 : x ^ 5 ≤ (r5 : ℝ) / (S_NAT : ℝ) := by
    rw [← hr5_def, show x ^ 5 = x ^ 4 * x by ring]
    exact (mul_le_mul_of_nonneg_right hr4 hx0).trans (fpMulUp_sound r4 r)
  have hd2 : x ^ 2 / 2 ≤ (((r2 + 1) / 2 : Nat) : ℝ) / (S_NAT : ℝ) := by
    simpa only [Nat.cast_ofNat, show r2 + 2 - 1 = r2 + 1 by omega] using div_ceil_fp_le r2 2 (by decide) (x ^ 2) hr2
  have hd3 : x ^ 3 / 6 ≤ (((r3 + 5) / 6 : Nat) : ℝ) / (S_NAT : ℝ) := by
    simpa only [Nat.cast_ofNat, show r3 + 6 - 1 = r3 + 5 by omega] using div_ceil_fp_le r3 6 (by decide) (x ^ 3) hr3
  have hd4 : x ^ 4 / 24 ≤ (((r4 + 23) / 24 : Nat) : ℝ) / (S_NAT : ℝ) := by
    simpa only [Nat.cast_ofNat, show r4 + 24 - 1 = r4 + 23 by omega] using div_ceil_fp_le r4 24 (by decide) (x ^ 4) hr4
  have hd5 : x ^ 5 / 100 ≤ (((r5 + 99) / 100 : Nat) : ℝ) / (S_NAT : ℝ) := by
    simpa only [Nat.cast_ofNat, show r5 + 100 - 1 = r5 + 99 by omega] using div_ceil_fp_le r5 100 (by decide) (x ^ 5) hr5
  have hexp := exp_le_poly5 hx0 hx1
  have heq : expSmallHiFp r = S_NAT + r + (r2 + 1) / 2 + (r3 + 5) / 6 + (r4 + 23) / 24 + (r5 + 99) / 100 := by
    unfold expSmallHiFp; dsimp only; rw [hr2_def, hr3_def, hr4_def, hr5_def]
  have hsplit : (expSmallHiFp r : ℝ) / (S_NAT : ℝ) =
      1 + x + (((r2 + 1) / 2 : Nat) : ℝ) / (S_NAT : ℝ) +
      (((r3 + 5) / 6 : Nat) : ℝ) / (S_NAT : ℝ) +
      (((r4 + 23) / 24 : Nat) : ℝ) / (S_NAT : ℝ) +
      (((r5 + 99) / 100 : Nat) : ℝ) / (S_NAT : ℝ) := by
    rw [heq]; simp only [Nat.cast_add, add_div, x]; rw [div_self hS.ne']
  linarith only [hexp, hd2, hd3, hd4, hd5, hsplit]

def expNegUpperFp (y : Nat) : Nat :=
  let q := y / S_STEP
  let r := y % S_STEP
  let a := fpPowUp EM8_HI q
  let b := expSmallLoFp r
  (a * S_NAT + b - 1) / b

theorem expNegUpperFp_sound (y : Nat) :
    Real.exp (-((y : ℝ) / (S_NAT : ℝ))) ≤ (expNegUpperFp y : ℝ) / (S_NAT : ℝ) := by
  set q := y / S_STEP
  set r := y % S_STEP
  have hdecomp : y = q * S_STEP + r := by
    have h := (Nat.div_add_mod y S_STEP).symm; rw [Nat.mul_comm] at h; exact h
  have hy_eq : -((y : ℝ) / (S_NAT : ℝ)) = (q : ℝ) * (-(1 / 8 : ℝ)) + (-((r : ℝ) / (S_NAT : ℝ))) := by
    have hR : (y : ℝ) = (q : ℝ) * (S_STEP : ℝ) + (r : ℝ) := by exact_mod_cast hdecomp
    rw [hR]; norm_num [S_STEP, S_NAT]; ring
  rw [hy_eq, Real.exp_add, Real.exp_nat_mul]
  have hq : (Real.exp (-(1 / 8 : ℝ))) ^ q ≤ (fpPowUp EM8_HI q : ℝ) / (S_NAT : ℝ) :=
    fpPowUp_sound EM8_HI _ (Real.exp_pos _).le exp_neg_eighth_le q
  have hb_pos : (0 : ℝ) < (expSmallLoFp r : ℝ) := by exact_mod_cast expSmallLoFp_pos r
  have hr_le : Real.exp (-((r : ℝ) / (S_NAT : ℝ))) ≤ (S_NAT : ℝ) / (expSmallLoFp r : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hb_pos]
    have hlo := expSmallLoFp_sound r
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
    have := (div_le_iff₀ hS).mp hlo
    linarith
  have hmul : (Real.exp (-(1 / 8 : ℝ))) ^ q * Real.exp (-((r : ℝ) / (S_NAT : ℝ))) ≤
      ((fpPowUp EM8_HI q : ℝ) / (S_NAT : ℝ)) * ((S_NAT : ℝ) / (expSmallLoFp r : ℝ)) :=
    mul_le_mul hq hr_le (Real.exp_pos _).le (by positivity)
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  have hcancel : ((fpPowUp EM8_HI q : ℝ) / (S_NAT : ℝ)) * ((S_NAT : ℝ) / (expSmallLoFp r : ℝ)) =
      (fpPowUp EM8_HI q : ℝ) / (expSmallLoFp r : ℝ) := by field_simp [hS.ne', hb_pos.ne']
  rw [hcancel] at hmul
  have hnat : fpPowUp EM8_HI q * S_NAT ≤ expNegUpperFp y * expSmallLoFp r :=
    nat_le_ceil_div_mul (fpPowUp EM8_HI q * S_NAT) (expSmallLoFp r) (expSmallLoFp_pos r)
  have hR : (fpPowUp EM8_HI q : ℝ) * (S_NAT : ℝ) ≤ (expNegUpperFp y : ℝ) * (expSmallLoFp r : ℝ) := by
    exact_mod_cast hnat
  have hfin : (fpPowUp EM8_HI q : ℝ) / (expSmallLoFp r : ℝ) ≤ (expNegUpperFp y : ℝ) / (S_NAT : ℝ) := by
    rw [div_le_div_iff₀ hb_pos hS]; linarith
  exact hmul.trans hfin

def expPosUpperFp (y : Nat) : Nat :=
  let q := y / S_STEP
  let r := y % S_STEP
  fpMulUp (fpPowUp E8_HI q) (expSmallHiFp r)

theorem expPosUpperFp_sound (y : Nat) :
    Real.exp ((y : ℝ) / (S_NAT : ℝ)) ≤ (expPosUpperFp y : ℝ) / (S_NAT : ℝ) := by
  set q := y / S_STEP
  set r := y % S_STEP
  have hdecomp : y = q * S_STEP + r := by
    have h := (Nat.div_add_mod y S_STEP).symm; rw [Nat.mul_comm] at h; exact h
  have hr_le : r ≤ S_STEP := le_of_lt (Nat.mod_lt y (by decide : 0 < S_STEP))
  have hy_eq : (y : ℝ) / (S_NAT : ℝ) = (q : ℝ) * (1 / 8 : ℝ) + (r : ℝ) / (S_NAT : ℝ) := by
    have hR : (y : ℝ) = (q : ℝ) * (S_STEP : ℝ) + (r : ℝ) := by exact_mod_cast hdecomp
    rw [hR]; norm_num [S_STEP, S_NAT]; ring
  rw [hy_eq, Real.exp_add, Real.exp_nat_mul]
  have hq := fpPowUp_sound E8_HI _ (Real.exp_pos _).le exp_eighth_le q
  have hr := expSmallHiFp_sound r hr_le
  exact (mul_le_mul hq hr (Real.exp_pos _).le (by positivity)).trans (fpMulUp_sound _ _)

def expIntUpperFp (u : Int) : Nat :=
  if u < 0 then expNegUpperFp (-u).toNat else expPosUpperFp u.toNat

theorem expIntUpperFp_sound (u : Int) :
    Real.exp ((u : ℝ) / (S_NAT : ℝ)) ≤ (expIntUpperFp u : ℝ) / (S_NAT : ℝ) := by
  unfold expIntUpperFp
  split_ifs with hlt
  · have hcast : ((-u).toNat : ℝ) = -(u : ℝ) := by
      have h1 : ((-u).toNat : Int) = -u := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    have h := expNegUpperFp_sound (-u).toNat
    rw [hcast, neg_div, neg_neg] at h
    exact h
  · have hcast : (u.toNat : ℝ) = (u : ℝ) := by
      have h1 : (u.toNat : Int) = u := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    have h := expPosUpperFp_sound u.toNat
    rwa [hcast] at h

/-! ## Section 3: Exact Step-Function Evaluators `evalStepLe` & `evalStepLt` -/

def evalStepLe (cur : Int) : List (Int × Int) → Int → Int
  | [], _ => cur
  | (k, v) :: rest, x => if k ≤ x then evalStepLe v rest x else cur

def evalStepLt (cur : Int) : List (Int × Int) → Int → Int
  | [], _ => cur
  | (k, v) :: rest, b => if k < b then evalStepLt v rest b else cur

private theorem stepKnotsValid_tail {cur k v : Int} {rest : List (Int × Int)}
    (h : stepKnotsValid cur ((k, v) :: rest) = true) :
    cur ≤ v ∧ stepKnotsValid v rest = true := by
  unfold stepKnotsValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  cases rest with
  | nil => rfl
  | cons kv2 rest2 =>
    rcases kv2 with ⟨k2, v2⟩
    unfold stepKnotsValid.stepKnotsValidFrom at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    unfold stepKnotsValid
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.2.1.2, h.2.2⟩

private theorem evalStepLt_ge_cur : ∀ (steps : List (Int × Int)) (cur b : Int),
    stepKnotsValid cur steps = true → cur ≤ evalStepLt cur steps b
  | [], cur, _, _ => le_rfl
  | (k, v) :: rest, cur, b, hval => by
    obtain ⟨hcv, hrest⟩ := stepKnotsValid_tail hval
    unfold evalStepLt
    split_ifs
    · exact hcv.trans (evalStepLt_ge_cur rest v b hrest)
    · exact le_rfl

theorem stepFnAux_eq_evalStepLe :
    ∀ (steps : List (Int × Int)) (cur x : Int),
      stepFnAux (S_NAT : ℝ) ((cur : ℝ) / (S_NAT : ℝ)) steps ((x : ℝ) / (S_NAT : ℝ)) =
        (evalStepLe cur steps x : ℝ) / (S_NAT : ℝ)
  | [], _, _ => rfl
  | (k, v) :: rest, cur, x => by
    unfold stepFnAux evalStepLe
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
    have hiff : (k : ℝ) / (S_NAT : ℝ) ≤ (x : ℝ) / (S_NAT : ℝ) ↔ k ≤ x := by
      rw [div_le_div_iff_of_pos_right hS]; exact Int.cast_le
    by_cases hkx : k ≤ x
    · rw [ite_eq_left (hiff.mpr hkx), ite_eq_left hkx]
      exact stepFnAux_eq_evalStepLe rest v x
    · rw [ite_eq_right (fun h => hkx (hiff.mp h)), ite_eq_right hkx]

theorem stepFnAux_le_evalStepLt :
    ∀ (steps : List (Int × Int)) (cur b : Int) (y : ℝ),
      stepKnotsValid cur steps = true →
      y < (b : ℝ) / (S_NAT : ℝ) →
      stepFnAux (S_NAT : ℝ) ((cur : ℝ) / (S_NAT : ℝ)) steps y ≤
        (evalStepLt cur steps b : ℝ) / (S_NAT : ℝ)
  | [], _, _, _, _, _ => le_rfl
  | (k, v) :: rest, cur, b, y, hval, hyb => by
    obtain ⟨hcv, hrest⟩ := stepKnotsValid_tail hval
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
    unfold stepFnAux evalStepLt
    by_cases hkb : k < b
    · rw [ite_eq_left hkb]
      split_ifs with hky
      · exact stepFnAux_le_evalStepLt rest v b y hrest hyb
      · have hle : cur ≤ evalStepLt v rest b := hcv.trans (evalStepLt_ge_cur rest v b hrest)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hS.le
    · rw [ite_eq_right hkb]
      have hbk : (b : ℝ) / (S_NAT : ℝ) ≤ (k : ℝ) / (S_NAT : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show b ≤ k by omega)) hS.le
      rw [ite_eq_right (not_le.mpr (lt_of_lt_of_le hyb hbk))]

/-! ## Section 4: Decidable Strassen Coordinate & Point Checker (`checkStrassenDlCert`) -/

def psiGNormUpperFp (cut x : Int) : Int :=
  if x ≤ cut then
    (expNegUpperFp (cut - x).toNat : Int)
  else
    S_INT + ((SLOPE_HI * (x - cut) + S_INT - 1) / S_INT)

theorem psiGNormUpperFp_sound (cut x : Int) :
    let t := Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))
    psiG t ((x : ℝ) / (S_NAT : ℝ)) / t ^ 2 ≤ (psiGNormUpperFp cut x : ℝ) / (S_NAT : ℝ) := by
  intro t
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  have ht_pos : 0 < t := Real.exp_pos _
  have ht2_eq : t ^ 2 = Real.exp ((cut : ℝ) / (S_NAT : ℝ)) := by
    simp only [t, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2log : 2 * Real.log t = (cut : ℝ) / (S_NAT : ℝ) := by
    simp only [t, Real.log_exp]; ring
  unfold psiGNormUpperFp psiG
  by_cases hxc : x ≤ cut
  · have hxcR : (x : ℝ) / (S_NAT : ℝ) ≤ 2 * Real.log t := by
      rw [h2log]; exact div_le_div_of_nonneg_right (by exact_mod_cast hxc) hS.le
    rw [ite_eq_left hxc, ite_eq_left hxcR, ht2_eq, ← Real.exp_sub]
    have hdiff : (x : ℝ) / (S_NAT : ℝ) - (cut : ℝ) / (S_NAT : ℝ) =
        -(((cut - x).toNat : ℝ) / (S_NAT : ℝ)) := by
      have hcast : (((cut - x).toNat : Int) : ℝ) = ((cut - x : Int) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at hcast ⊢
      rw [hcast]; ring
    rw [hdiff]
    simpa only [Int.cast_natCast] using expNegUpperFp_sound (cut - x).toNat
  · have hcx : cut < x := by omega
    have hxcR : ¬ ((x : ℝ) / (S_NAT : ℝ) ≤ 2 * Real.log t) := by
      rw [h2log]; push Not
      exact div_lt_div_of_pos_right (by exact_mod_cast hcx) hS
    rw [ite_eq_right hxc, ite_eq_right hxcR, mul_div_cancel_left₀ _ (sq_pos_of_pos ht_pos).ne', h2log]
    have hslope := slope_bounds.2
    have hxd_nn : 0 ≤ (x : ℝ) / (S_NAT : ℝ) - (cut : ℝ) / (S_NAT : ℝ) := by
      have : (cut : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_of_lt hcx)
      rw [← sub_div]; exact div_nonneg (by linarith) hS.le
    have hrew : (3 / 4 : ℝ) * ((x : ℝ) / (S_NAT : ℝ) - (cut : ℝ) / (S_NAT : ℝ)) / (2 * Real.log 2) =
        (3 / (8 * Real.log 2)) * (((x - cut : Int) : ℝ) / (S_NAT : ℝ)) := by
      push_cast; ring
    rw [hrew]
    have h1 : (3 / (8 * Real.log 2)) * (((x - cut : Int) : ℝ) / (S_NAT : ℝ)) ≤
        ((SLOPE_HI : ℝ) / (S_NAT : ℝ)) * (((x - cut : Int) : ℝ) / (S_NAT : ℝ)) :=
      mul_le_mul_of_nonneg_right hslope (by push_cast; rw [sub_div]; exact hxd_nn)
    have hceil : SLOPE_HI * (x - cut) ≤ ((SLOPE_HI * (x - cut) + S_INT - 1) / S_INT) * S_INT := by
      have h1 := Int.mul_ediv_add_emod (SLOPE_HI * (x - cut) + S_INT - 1) S_INT
      have h2 := Int.emod_lt_of_pos (SLOPE_HI * (x - cut) + S_INT - 1) (by decide : (0 : Int) < S_INT)
      rw [Int.mul_comm] at h1
      omega
    have hceilR : ((SLOPE_HI : ℝ) / (S_NAT : ℝ)) * (((x - cut : Int) : ℝ) / (S_NAT : ℝ)) ≤
        (((SLOPE_HI * (x - cut) + S_INT - 1) / S_INT : Int) : ℝ) / (S_NAT : ℝ) := by
      have hR : (SLOPE_HI : ℝ) * ((x - cut : Int) : ℝ) ≤
          (((SLOPE_HI * (x - cut) + S_INT - 1) / S_INT : Int) : ℝ) * (S_NAT : ℝ) := by
        exact_mod_cast hceil
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]
      nlinarith
    have hfin : ((S_INT + (SLOPE_HI * (x - cut) + S_INT - 1) / S_INT : Int) : ℝ) / (S_NAT : ℝ) =
        1 + (((SLOPE_HI * (x - cut) + S_INT - 1) / S_INT : Int) : ℝ) / (S_NAT : ℝ) := by
      rw [Int.cast_add, add_div]
      have h1 : (S_INT : ℝ) / (S_NAT : ℝ) = 1 := by norm_num
      rw [h1]
    rw [hfin]; linarith

def checkPtLe (cut w cEff x : Int) : Bool :=
  decide (psiGNormUpperFp cut x * S_INT ≤ w * x + cEff * S_INT)

theorem checkPtLe_sound (cut w cEff x : Int) (h : checkPtLe cut w cEff x = true) :
    let t := Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))
    psiG t ((x : ℝ) / (S_NAT : ℝ)) / t ^ 2 ≤
      ((w : ℝ) / (S_NAT : ℝ)) * ((x : ℝ) / (S_NAT : ℝ)) + (cEff : ℝ) / (S_NAT : ℝ) := by
  intro t
  unfold checkPtLe at h
  simp only [decide_eq_true_eq] at h
  have hR : (psiGNormUpperFp cut x : ℝ) * (S_NAT : ℝ) ≤ (w : ℝ) * (x : ℝ) + (cEff : ℝ) * (S_NAT : ℝ) := by
    exact_mod_cast h
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  have hdiv : (psiGNormUpperFp cut x : ℝ) / (S_NAT : ℝ) ≤
      ((w : ℝ) / (S_NAT : ℝ)) * ((x : ℝ) / (S_NAT : ℝ)) + (cEff : ℝ) / (S_NAT : ℝ) := by
    have h2 : ((w : ℝ) / (S_NAT : ℝ)) * ((x : ℝ) / (S_NAT : ℝ)) + (cEff : ℝ) / (S_NAT : ℝ) =
        ((w : ℝ) * (x : ℝ) + (cEff : ℝ) * (S_NAT : ℝ)) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by
      field_simp [hS.ne']
    rw [h2, div_le_div_iff₀ hS (by positivity)]
    nlinarith
  exact (psiGNormUpperFp_sound cut x).trans hdiv

def checkSubintervals (cut alpha w c : Int) (phiCur phiPrev : List (Int × Int)) : List Int → Bool
  | [] => false
  | [pLast] =>
    let cEff := c + evalStepLe 0 phiCur pLast - evalStepLe 0 phiPrev (pLast + alpha)
    checkPtLe cut w cEff pLast
  | p0 :: p1 :: rest =>
    let noStraddle := decide (p0 ≤ p1 ∧ (p1 ≤ cut ∨ cut ≤ p0))
    let cEff := c + evalStepLe 0 phiCur p0 - evalStepLt 0 phiPrev (p1 + alpha)
    noStraddle && checkPtLe cut w cEff p0 && checkPtLe cut w cEff p1 &&
      checkSubintervals cut alpha w c phiCur phiPrev (p1 :: rest)

private theorem checkSubintervals_sound (cut alpha w c : Int)
    (phiCur phiPrev : List (Int × Int))
    (hcur : stepKnotsValid 0 phiCur = true)
    (hprev : stepKnotsValid 0 phiPrev = true) :
    ∀ (pts : List Int) (hne : pts ≠ []),
      checkSubintervals cut alpha w c phiCur phiPrev pts = true →
      ∀ x : ℝ, (pts.head hne : ℝ) / (S_NAT : ℝ) ≤ x → x ≤ (pts.getLast hne : ℝ) / (S_NAT : ℝ) →
        let t := Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))
        let Φcur := stepFnAux (S_NAT : ℝ) 0 phiCur
        let Φprev := stepFnAux (S_NAT : ℝ) 0 phiPrev
        psiG t x / t ^ 2 ≤
          ((w : ℝ) / (S_NAT : ℝ)) * x + (c : ℝ) / (S_NAT : ℝ) +
          Φcur x - Φprev (x + (alpha : ℝ) / (S_NAT : ℝ)) := by
  intro pts
  induction pts with
  | nil => intro hne; exact absurd rfl hne
  | cons p0 tail ih =>
    intro hne hchk x hlo hhi
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
    have ht_pos : 0 < Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ))) := Real.exp_pos _
    cases tail with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton] at hlo hhi
      have hx : x = (p0 : ℝ) / (S_NAT : ℝ) := le_antisymm hhi hlo
      subst hx
      unfold checkSubintervals at hchk
      dsimp only at hchk
      have hpt := checkPtLe_sound cut w _ p0 hchk
      have h1 : stepFnAux (S_NAT : ℝ) 0 phiCur ((p0 : ℝ) / (S_NAT : ℝ)) =
          (evalStepLe 0 phiCur p0 : ℝ) / (S_NAT : ℝ) := by
        simpa using stepFnAux_eq_evalStepLe phiCur 0 p0
      have h2 : stepFnAux (S_NAT : ℝ) 0 phiPrev ((p0 : ℝ) / (S_NAT : ℝ) + (alpha : ℝ) / (S_NAT : ℝ)) =
          (evalStepLe 0 phiPrev (p0 + alpha) : ℝ) / (S_NAT : ℝ) := by
        rw [← add_div, ← Int.cast_add]
        simpa using stepFnAux_eq_evalStepLe phiPrev 0 (p0 + alpha)
      dsimp only
      rw [h1, h2]
      push_cast at hpt
      have hce : ((c : ℝ) + (evalStepLe 0 phiCur p0 : ℝ) - (evalStepLe 0 phiPrev (p0 + alpha) : ℝ)) / (S_NAT : ℝ) =
          (c : ℝ) / (S_NAT : ℝ) + (evalStepLe 0 phiCur p0 : ℝ) / (S_NAT : ℝ) -
          (evalStepLe 0 phiPrev (p0 + alpha) : ℝ) / (S_NAT : ℝ) := by ring
      linarith
    | cons p1 rest =>
      unfold checkSubintervals at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hp01, hns⟩, hpt0⟩, hpt1⟩, hrest⟩
      by_cases hxp1 : x < (p1 : ℝ) / (S_NAT : ℝ)
      · have hlo' : (p0 : ℝ) / (S_NAT : ℝ) ≤ x := by simpa using hlo
        have hno_strad : (p1 : ℝ) / (S_NAT : ℝ) ≤ 2 * Real.log (Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))) ∨
            2 * Real.log (Real.exp ((cut : ℝ) / (2 * (S_NAT : ℝ)))) ≤ (p0 : ℝ) / (S_NAT : ℝ) := by
          rw [Real.log_exp, show 2 * ((cut : ℝ) / (2 * (S_NAT : ℝ))) = (cut : ℝ) / (S_NAT : ℝ) by ring]
          rcases hns with h1 | h2
          · left; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hS.le
          · right; exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hS.le
        have hlin := psiG_div_sq_le_linear_on_subinterval ht_pos
          (div_le_div_of_nonneg_right (by exact_mod_cast hp01) hS.le) hno_strad
          (checkPtLe_sound cut w _ p0 hpt0) (checkPtLe_sound cut w _ p1 hpt1)
          x hlo' hxp1.le
        have hmono_cur : (evalStepLe 0 phiCur p0 : ℝ) / (S_NAT : ℝ) ≤ stepFnAux (S_NAT : ℝ) 0 phiCur x := by
          have hm := stepFnAux_monotone hS phiCur 0 hcur hlo'
          have heq := stepFnAux_eq_evalStepLe phiCur 0 p0
          simp only [Int.cast_zero, zero_div] at hm heq
          linarith
        have hprev_ub : stepFnAux (S_NAT : ℝ) 0 phiPrev (x + (alpha : ℝ) / (S_NAT : ℝ)) ≤
            (evalStepLt 0 phiPrev (p1 + alpha) : ℝ) / (S_NAT : ℝ) := by
          have hlt : x + (alpha : ℝ) / (S_NAT : ℝ) < ((p1 + alpha : Int) : ℝ) / (S_NAT : ℝ) := by
            push_cast; rw [add_div]; linarith
          simpa using stepFnAux_le_evalStepLt phiPrev 0 (p1 + alpha) _ hprev hlt
        dsimp only
        push_cast at hlin
        have hce : ((c : ℝ) + (evalStepLe 0 phiCur p0 : ℝ) - (evalStepLt 0 phiPrev (p1 + alpha) : ℝ)) / (S_NAT : ℝ) =
            (c : ℝ) / (S_NAT : ℝ) + (evalStepLe 0 phiCur p0 : ℝ) / (S_NAT : ℝ) -
            (evalStepLt 0 phiPrev (p1 + alpha) : ℝ) / (S_NAT : ℝ) := by ring
        linarith
      · have hge : (p1 : ℝ) / (S_NAT : ℝ) ≤ x := le_of_not_gt hxp1
        have hlast' : x ≤ ((p1 :: rest).getLast (by simp) : ℝ) / (S_NAT : ℝ) := by simpa using hhi
        exact ih (by simp) hrest x (by simpa using hge) hlast'

def checkStrassenCoord (cut alpha : Int) (L U w c : Int)
    (phiCur phiPrev : List (Int × Int)) (pts : List Int) : Bool :=
  match pts with
  | [] => false
  | p0 :: rest =>
    let pLast := (p0 :: rest).getLast (by simp)
    decide (p0 ≤ L ∧ U ≤ pLast) && checkSubintervals cut alpha w c phiCur phiPrev (p0 :: rest)

structure StrassenDlCert where
  cut     : Int
  w       : Array Int
  c       : Array Int
  phi     : Array (List (Int × Int))
  pts     : Array (List Int)
  rhsPoly : Int
  lamEq   : Int
  terms   : List (Nat × Nat)
  mBound  : Int

def sumArrayInt (arr : Array Int) : Int :=
  arr.foldl (· + ·) 0

private theorem foldl_add_eq_sum {m : Nat} (arr : Array Int) (hsz : arr.size = m) :
    (sumArrayInt arr : ℝ) = ∑ i : Fin m, (arr.getD i.val 0 : ℝ) := by
  unfold sumArrayInt
  rw [← Array.foldl_toList]
  have hgen : ∀ (l : List Int) (init : Int),
      ((l.foldl (· + ·) init : Int) : ℝ) = (init : ℝ) + (l.map (fun z : Int => (z : ℝ))).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a as ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add]; ring
  rw [hgen, Int.cast_zero, zero_add]
  have hlen : arr.toList.length = m := by simp [hsz]
  rw [← Fin.sum_univ_getElem (l := arr.toList.map (fun z : Int => (z : ℝ)))]
  have hlen2 : (arr.toList.map (fun z : Int => (z : ℝ))).length = m := by simp [hlen]
  refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => by
      have hi : i.val < arr.size := by omega
      simp [Array.getD, hi])

def checkStrassenDlCert (m : Nat) (cs : Array W4Constraint) (L U : Array Int)
    (cert : StrassenDlCert) : Bool :=
  if m == 0 || cert.w.size != m || cert.c.size != m || cert.phi.size != m - 1 ||
     cert.pts.size != m || L.size != m || U.size != m then false
  else
    let phiOk := (List.finRange (m - 1)).all fun j =>
      stepKnotsValid 0 (cert.phi.getD j.val [])
    let coordsOk := (List.finRange m).all fun j =>
      let phiCur := if j.val < m - 1 then cert.phi.getD j.val [] else []
      let phiPrev := if j.val == 0 then [] else cert.phi.getD (j.val - 1) []
      checkStrassenCoord cert.cut W4_LLL_RHS (L.getD j.val 0) (U.getD j.val 0)
        (cert.w.getD j.val 0) (cert.c.getD j.val 0) phiCur phiPrev (cert.pts.getD j.val [])
    let farkasOk := checkFarkasLinear m cs cert.w cert.rhsPoly cert.lamEq cert.terms
    let totalOk := decide (cert.rhsPoly + sumArrayInt cert.c * S_INT ≤ cert.mBound * S_INT)
    phiOk && coordsOk && farkasOk && totalOk

theorem checkStrassenDlCert_sound {m : Nat} (cs : Array W4Constraint) (L U : Array Int)
    (cert : StrassenDlCert) (hchk : checkStrassenDlCert m cs L U cert = true)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ c ∈ cs.toList, c.satisfied (S_NAT : ℝ) d)
    (hL : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j)
    (hU : ∀ j : Fin m, d j ≤ (U.getD j.val 0 : ℝ) / (S_NAT : ℝ))
    (hlll : ∀ j : Nat, (hj : j + 1 < m) → d ⟨j, by omega⟩ ≤ d ⟨j + 1, hj⟩ + (W4_LLL_RHS : ℝ) / (S_NAT : ℝ)) :
    let t := Real.exp ((cert.cut : ℝ) / (2 * (S_NAT : ℝ)))
    (∑ i : Fin m, psiG t (d i) / t ^ 2) ≤ (cert.mBound : ℝ) / (S_NAT : ℝ) := by
  intro t
  unfold checkStrassenDlCert at hchk
  by_cases hbad : (m == 0 || cert.w.size != m || cert.c.size != m || cert.phi.size != m - 1 ||
      cert.pts.size != m || L.size != m || U.size != m) = true
  · rw [ite_eq_left hbad] at hchk; cases hchk
  · rw [ite_eq_right hbad] at hchk
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_ne_iff] at hbad
    rcases hbad with ⟨⟨⟨⟨⟨⟨hm0, hwSz⟩, hcSz⟩, hphiSz⟩, hptsSz⟩, hLSz⟩, hUSz⟩
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hphiOk, hcoordsOk⟩, hfarkasOk⟩, htotOk⟩
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
    let Φ : Nat → ℝ → ℝ := fun j x =>
      if j < m - 1 then stepFnAux (S_NAT : ℝ) 0 (cert.phi.getD j []) x else 0
    have hmono : ∀ j : Nat, j + 1 < m → Monotone (Φ j) := by
      intro j hj
      have hlt : j < m - 1 := by omega
      simp only [Φ, ite_eq_left hlt]
      have hv := hphiOk ⟨j, hlt⟩ (List.mem_finRange _)
      simpa using stepFnAux_monotone hS (cert.phi.getD j []) 0 hv
    have hlast : ∀ x : ℝ, Φ (m - 1) x = 0 := fun x => by simp [Φ]
    have hcoord : ∀ j : Fin m, ∀ x : ℝ,
        (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ x → x ≤ (U.getD j.val 0 : ℝ) / (S_NAT : ℝ) →
        psiG t x / t ^ 2 ≤ ((cert.w.getD j.val 0 : ℝ) / (S_NAT : ℝ)) * x +
          ((cert.c.getD j.val 0 : ℝ) / (S_NAT : ℝ)) +
          Φ j.val x - (if j.val = 0 then 0 else Φ (j.val - 1) (x + (W4_LLL_RHS : ℝ) / (S_NAT : ℝ))) := by
      intro j x hxL hxU
      have hc := hcoordsOk j (List.mem_finRange _)
      unfold checkStrassenCoord at hc
      cases hpts : cert.pts.getD j.val [] with
      | nil => rw [hpts] at hc; cases hc
      | cons p0 rest =>
        rw [hpts] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨hp0L, hUpLast⟩, hsub⟩
        have hcurV : stepKnotsValid 0 (if j.val < m - 1 then cert.phi.getD j.val [] else []) = true := by
          split_ifs with hlt
          · exact hphiOk ⟨j.val, hlt⟩ (List.mem_finRange _)
          · rfl
        have hprevV : stepKnotsValid 0 (if (j.val == 0) = true then [] else cert.phi.getD (j.val - 1) []) = true := by
          split_ifs with hz
          · rfl
          · have hlt : j.val - 1 < m - 1 := by
              have hnz : j.val ≠ 0 := by simpa using hz
              omega
            exact hphiOk ⟨j.val - 1, hlt⟩ (List.mem_finRange _)
        have hlo' : ((p0 :: rest).head (by simp) : ℝ) / (S_NAT : ℝ) ≤ x :=
          (div_le_div_of_nonneg_right (by exact_mod_cast hp0L) hS.le).trans hxL
        have hhi' : x ≤ ((p0 :: rest).getLast (by simp) : ℝ) / (S_NAT : ℝ) :=
          hxU.trans (div_le_div_of_nonneg_right (by exact_mod_cast hUpLast) hS.le)
        have hbound := checkSubintervals_sound cert.cut W4_LLL_RHS
          (cert.w.getD j.val 0) (cert.c.getD j.val 0) _ _ hcurV hprevV
          (p0 :: rest) (by simp) hsub x hlo' hhi'
        have hΦcur : stepFnAux (S_NAT : ℝ) 0 (if j.val < m - 1 then cert.phi.getD j.val [] else []) x = Φ j.val x := by
          dsimp only [Φ]; split_ifs <;> rfl
        have hΦprev : stepFnAux (S_NAT : ℝ) 0 (if (j.val == 0) = true then [] else cert.phi.getD (j.val - 1) [])
            (x + (W4_LLL_RHS : ℝ) / (S_NAT : ℝ)) =
            (if j.val = 0 then 0 else Φ (j.val - 1) (x + (W4_LLL_RHS : ℝ) / (S_NAT : ℝ))) := by
          by_cases hj0 : j.val = 0
          · simp [hj0, stepFnAux]
          · have hlt : j.val - 1 < m - 1 := by omega
            simp [hj0, Φ, hlt]
        dsimp only at hbound; rw [hΦcur, hΦprev] at hbound
        exact hbound
    have hstras := w4_strassen_lll_chain_bound hm_pos d
      (fun j => (L.getD j.val 0 : ℝ) / (S_NAT : ℝ))
      (fun j => (U.getD j.val 0 : ℝ) / (S_NAT : ℝ))
      (fun j => (cert.w.getD j.val 0 : ℝ) / (S_NAT : ℝ))
      (fun j => (cert.c.getD j.val 0 : ℝ) / (S_NAT : ℝ))
      (fun x => psiG t x / t ^ 2) ((W4_LLL_RHS : ℝ) / (S_NAT : ℝ))
      hL hU hlll Φ hmono hlast hcoord
    have hfark := checkFarkasLinear_sound (scale := (S_NAT : ℝ)) hS d hsum0 cs
      (fun k hk => hsat cs[k] (Array.getElem_mem_toList hk))
      cert.w cert.rhsPoly cert.lamEq cert.terms hfarkasOk
    have hsumW : (∑ j : Fin m, ((cert.w.getD j.val 0 : ℝ) / (S_NAT : ℝ)) * d j) ≤
        (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by
      have hrew : (∑ j : Fin m, ((cert.w.getD j.val 0 : ℝ) / (S_NAT : ℝ)) * d j) =
          (∑ j : Fin m, (cert.w.getD j.val 0 : ℝ) * d j) / (S_NAT : ℝ) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hrew]
      have hdiv := div_le_div_of_nonneg_right hfark hS.le
      rwa [div_div] at hdiv
    have hsumC : (∑ j : Fin m, (cert.c.getD j.val 0 : ℝ) / (S_NAT : ℝ)) =
        (sumArrayInt cert.c : ℝ) / (S_NAT : ℝ) := by
      rw [← Finset.sum_div, foldl_add_eq_sum cert.c hcSz]
    have htotR : (cert.rhsPoly : ℝ) + (sumArrayInt cert.c : ℝ) * (S_NAT : ℝ) ≤
        (cert.mBound : ℝ) * (S_NAT : ℝ) := by exact_mod_cast htotOk
    have hfin : (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) +
        (sumArrayInt cert.c : ℝ) / (S_NAT : ℝ) ≤ (cert.mBound : ℝ) / (S_NAT : ℝ) := by
      have hL : (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) +
          (sumArrayInt cert.c : ℝ) / (S_NAT : ℝ) =
          ((cert.rhsPoly : ℝ) + (sumArrayInt cert.c : ℝ) * (S_NAT : ℝ)) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by
        field_simp [hS.ne']
      rw [hL, div_le_div_iff₀ (by positivity) hS]
      nlinarith
    linarith

/-! ## Section 5: Decidable Concave `Δ_X` Interval Checker (`checkDxConcaveCert`) -/

structure DxConcaveCert where
  vLo      : Int
  vHi      : Int
  zeroMask : Array Bool
  w        : Array Int
  rhsPoly  : Int
  lamEq    : Int
  terms    : List (Nat × Nat)
  mBound   : Int

def checkDxConcaveCert (m : Nat) (cs : Array W4Constraint) (L : Array Int)
    (cert : DxConcaveCert) : Bool :=
  if m == 0 || cert.zeroMask.size != m || cert.w.size != m || L.size != m then false
  else
    let coordsOk := (List.finRange m).all fun i =>
      let wi := cert.w.getD i.val 0
      if cert.zeroMask.getD i.val false then
        decide (wi == 0 && cert.vHi - TWO_LN2_LO < L.getD i.val 0)
      else
        decide (0 ≤ wi && wi ≤ SLOPE_LO)
    let activeCnt : Int := (List.finRange m).foldl (fun acc i =>
      if cert.zeroMask.getD i.val false then acc else acc + 1) 0
    let sumW : Int := sumArrayInt cert.w
    let cutShift : Int := TWO_LN2_HI - cert.vLo
    let farkasOk := checkFarkasLinear m cs cert.w cert.rhsPoly cert.lamEq cert.terms
    let totalOk := decide (4 * cert.rhsPoly + activeCnt * S_INT * S_INT + 4 * sumW * cutShift ≤ 4 * cert.mBound * S_INT)
    coordsOk && farkasOk && totalOk

private theorem foldl_activeCnt_eq {m : Nat} (mask : Array Bool) :
    (((List.finRange m).foldl (fun acc i => if mask.getD i.val false then acc else acc + 1) (0 : Int) : Int) : ℝ) =
      ∑ i : Fin m, (if mask.getD i.val false then (0 : ℝ) else 1) := by
  have hgen : ∀ (l : List (Fin m)) (init : Int),
      ((l.foldl (fun acc i => if mask.getD i.val false then acc else acc + 1) init : Int) : ℝ) =
        (init : ℝ) + (l.map (fun i => if mask.getD i.val false then (0 : ℝ) else 1)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      split_ifs <;> push_cast <;> ring
  rw [hgen, Int.cast_zero, zero_add]
  have hfin : (∑ i : Fin m, (if mask.getD i.val false then (0 : ℝ) else 1)) =
      ((List.finRange m).map (fun i => if mask.getD i.val false then (0 : ℝ) else 1)).sum := by
    rw [← Fin.sum_univ_def]
  exact hfin.symm

theorem checkDxConcaveCert_sound {m : Nat} (cs : Array W4Constraint) (L : Array Int)
    (cert : DxConcaveCert) (hchk : checkDxConcaveCert m cs L cert = true)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ c ∈ cs.toList, c.satisfied (S_NAT : ℝ) d)
    (hL : ∀ i : Fin m, (L.getD i.val 0 : ℝ) / (S_NAT : ℝ) ≤ d i)
    (s' : ℝ)
    (hsLo : Real.exp ((cert.vLo : ℝ) / (2 * (S_NAT : ℝ))) ≤ s')
    (hsHi : s' ≤ Real.exp ((cert.vHi : ℝ) / (2 * (S_NAT : ℝ)))) :
    (∑ i : Fin m, psiH s' (d i) / s' ^ 2) ≤ (cert.mBound : ℝ) / (S_NAT : ℝ) := by
  unfold checkDxConcaveCert at hchk
  by_cases hbad : (m == 0 || cert.zeroMask.size != m || cert.w.size != m || L.size != m) = true
  · rw [ite_eq_left hbad] at hchk; cases hchk
  · rw [ite_eq_right hbad] at hchk
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_ne_iff] at hbad
    rcases hbad with ⟨⟨⟨hm0, hmaskSz⟩, hwSz⟩, hLSz⟩
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hcoordsOk, hfarkasOk⟩, htotOk⟩
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
    set sLo : ℝ := Real.exp ((cert.vLo : ℝ) / (2 * (S_NAT : ℝ)))
    set sHi : ℝ := Real.exp ((cert.vHi : ℝ) / (2 * (S_NAT : ℝ)))
    have hsLo_pos : 0 < sLo := Real.exp_pos _
    have hs'_pos : 0 < s' := lt_of_lt_of_le hsLo_pos hsLo
    have h2logLo : 2 * Real.log sLo = (cert.vLo : ℝ) / (S_NAT : ℝ) := by simp [sLo]; ring
    have h2logHi : 2 * Real.log sHi = (cert.vHi : ℝ) / (S_NAT : ℝ) := by simp [sHi]; ring
    have hln2_lo := two_log_two_bounds.1
    have hln2_hi := two_log_two_bounds.2
    have hslope_lo := slope_bounds.1
    have hslope_pos : (0 : ℝ) < 3 / (8 * Real.log 2) := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
    have hcoord : ∀ i : Fin m,
        psiH s' (d i) / s' ^ 2 ≤
          ((cert.w.getD i.val 0 : ℝ) / (S_NAT : ℝ)) * d i +
          (if cert.zeroMask.getD i.val false then (0 : ℝ) else 1 / 4) +
          ((cert.w.getD i.val 0 : ℝ) / (S_NAT : ℝ)) * ((TWO_LN2_HI - cert.vLo : Int) : ℝ) / (S_NAT : ℝ) := by
      intro i
      have hc := hcoordsOk i (List.mem_finRange _)
      split_ifs at hc with hzm
      · simp only [decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hw0, hLgt⟩
        have hgt : 2 * Real.log sHi - 2 * Real.log 2 < d i := by
          have h1 : ((cert.vHi - TWO_LN2_LO : Int) : ℝ) / (S_NAT : ℝ) < (L.getD i.val 0 : ℝ) / (S_NAT : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hLgt) hS
          rw [h2logHi]; push_cast at h1; rw [sub_div] at h1
          linarith [hL i]
        rw [psiH_div_sq_eq_zero_of_gt hs'_pos hsHi hgt, hw0, hzm]
        simp
      · simp only [decide_eq_true_eq] at hc
        rcases hc with ⟨hw_nn, hw_le⟩
        have hw_nnR : (0 : ℝ) ≤ (cert.w.getD i.val 0 : ℝ) / (S_NAT : ℝ) :=
          div_nonneg (by exact_mod_cast hw_nn) hS.le
        have hw_leR : (cert.w.getD i.val 0 : ℝ) / (S_NAT : ℝ) ≤ 3 / (8 * Real.log 2) :=
          (div_le_div_of_nonneg_right (by exact_mod_cast hw_le) hS.le).trans hslope_lo
        set θ : ℝ := ((cert.w.getD i.val 0 : ℝ) / (S_NAT : ℝ)) / (3 / (8 * Real.log 2))
        have hθ0 : 0 ≤ θ := div_nonneg hw_nnR hslope_pos.le
        have hθ1 : θ ≤ 1 := (div_le_one hslope_pos).mpr hw_leR
        have hmix := psiH_div_sq_le_mix hsLo_pos hsLo hθ0 hθ1 (d i)
        have hcancel : θ * ((3 / (8 * Real.log 2)) * (d i - (2 * Real.log sLo - 2 * Real.log 2))) =
            ((cert.w.getD i.val 0 : ℝ) / (S_NAT : ℝ)) * (d i + (2 * Real.log 2 - (cert.vLo : ℝ) / (S_NAT : ℝ))) := by
          simp only [θ, h2logLo]; field_simp [hslope_pos.ne']; ring
        rw [hcancel] at hmix
        have hshift : 2 * Real.log 2 - (cert.vLo : ℝ) / (S_NAT : ℝ) ≤
            ((TWO_LN2_HI - cert.vLo : Int) : ℝ) / (S_NAT : ℝ) := by
          push_cast; rw [sub_div]; linarith
        have hmul := mul_le_mul_of_nonneg_left hshift hw_nnR
        rw [ite_eq_right hzm]
        have hrew : ((cert.w.getD i.val 0 : ℝ) / (S_NAT : ℝ)) * (((TWO_LN2_HI - cert.vLo : Int) : ℝ) / (S_NAT : ℝ)) =
            ((cert.w.getD i.val 0 : ℝ) / (S_NAT : ℝ)) * ((TWO_LN2_HI - cert.vLo : Int) : ℝ) / (S_NAT : ℝ) := by ring
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
    simp only [Finset.sum_add_distrib] at hsum
    have hfark := checkFarkasLinear_sound (scale := (S_NAT : ℝ)) hS d hsum0 cs
      (fun k hk => hsat cs[k] (Array.getElem_mem_toList hk))
      cert.w cert.rhsPoly cert.lamEq cert.terms hfarkasOk
    have hsumW : (∑ i : Fin m, ((cert.w.getD i.val 0 : ℝ) / (S_NAT : ℝ)) * d i) ≤
        (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by
      have hrew : (∑ i : Fin m, ((cert.w.getD i.val 0 : ℝ) / (S_NAT : ℝ)) * d i) =
          (∑ i : Fin m, (cert.w.getD i.val 0 : ℝ) * d i) / (S_NAT : ℝ) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hrew]
      have hdiv := div_le_div_of_nonneg_right hfark hS.le
      rwa [div_div] at hdiv
    have hact : (∑ i : Fin m, if cert.zeroMask.getD i.val false then (0 : ℝ) else 1 / 4) =
        (((List.finRange m).foldl (fun acc i => if cert.zeroMask.getD i.val false then acc else acc + 1) (0 : Int) : Int) : ℝ) / 4 := by
      rw [foldl_activeCnt_eq cert.zeroMask, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
    have hsh : (∑ i : Fin m, ((cert.w.getD i.val 0 : ℝ) / (S_NAT : ℝ)) * ((TWO_LN2_HI - cert.vLo : Int) : ℝ) / (S_NAT : ℝ)) =
        (sumArrayInt cert.w : ℝ) * ((TWO_LN2_HI - cert.vLo : Int) : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by
      rw [foldl_add_eq_sum cert.w hwSz, Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; ring
    have htotR : 4 * (cert.rhsPoly : ℝ) +
        (((List.finRange m).foldl (fun acc i => if cert.zeroMask.getD i.val false then acc else acc + 1) (0 : Int) : Int) : ℝ) *
          (S_NAT : ℝ) * (S_NAT : ℝ) +
        4 * (sumArrayInt cert.w : ℝ) * ((TWO_LN2_HI - cert.vLo : Int) : ℝ) ≤
        4 * (cert.mBound : ℝ) * (S_NAT : ℝ) := by exact_mod_cast htotOk
    have hcomb : (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) +
        (((List.finRange m).foldl (fun acc i => if cert.zeroMask.getD i.val false then acc else acc + 1) (0 : Int) : Int) : ℝ) / 4 +
        (sumArrayInt cert.w : ℝ) * ((TWO_LN2_HI - cert.vLo : Int) : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) ≤
        (cert.mBound : ℝ) / (S_NAT : ℝ) := by
      have hden : (0 : ℝ) < 4 * ((S_NAT : ℝ) * (S_NAT : ℝ)) := by positivity
      have hL : (cert.rhsPoly : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) +
          (((List.finRange m).foldl (fun acc i => if cert.zeroMask.getD i.val false then acc else acc + 1) (0 : Int) : Int) : ℝ) / 4 +
          (sumArrayInt cert.w : ℝ) * ((TWO_LN2_HI - cert.vLo : Int) : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) =
          (4 * (cert.rhsPoly : ℝ) +
            (((List.finRange m).foldl (fun acc i => if cert.zeroMask.getD i.val false then acc else acc + 1) (0 : Int) : Int) : ℝ) *
              (S_NAT : ℝ) * (S_NAT : ℝ) +
            4 * (sumArrayInt cert.w : ℝ) * ((TWO_LN2_HI - cert.vLo : Int) : ℝ)) / (4 * ((S_NAT : ℝ) * (S_NAT : ℝ))) := by
        field_simp [hS.ne']
      rw [hL, div_le_div_iff₀ hden hS]
      nlinarith
    linarith

#print axioms expNegUpperFp_sound
#print axioms expPosUpperFp_sound
#print axioms expIntUpperFp_sound
#print axioms checkStrassenDlCert_sound
#print axioms checkDxConcaveCert_sound

end HermiteSVP.W4.StrassenCertCheck
