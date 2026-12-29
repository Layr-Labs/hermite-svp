import Submission.BKZPrefixMath

/-! Projected block arithmetic for the rank-dependent BKZ driver.
    Reuses the baseline's certified integer range proofs with shifted arrays,
    and proves the missing projected starting-diagonal and ratio estimates. -/
namespace HermiteSVP.Gen
open scoped BigOperators Classical
open HermiteSVP.FP
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem aBound32_sq_ok :
    ∀ r ∈ Finset.range 32, 10015 * 100 * 1341 ^ r ≤ (aBound32 r) ^ 2 * 1000 ^ r := by
  decide

private theorem pow_1341_le_pow2_14 {r : Nat} (hr : r < 32) :
    (1341 / 1000 : ℚ) ^ r ≤ (2 : ℚ) ^ 14 := by
  have h1 : (1341 / 1000 : ℚ) ^ 16 ≤ 110 := by norm_num
  have h32 : (1341 / 1000 : ℚ) ^ 32 ≤ 12100 := by
    calc (1341 / 1000 : ℚ) ^ 32 = ((1341 / 1000 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ 110 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 12100 := by norm_num
  have hle : (1341 / 1000 : ℚ) ^ r ≤ (1341 / 1000 : ℚ) ^ 32 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [show (12100 : ℚ) ≤ (2 : ℚ) ^ 14 by norm_num]

private theorem pow_1502_le_pow2_19 {r : Nat} (hr : r ≤ 32) :
    (1502 / 1000 : ℚ) ^ r ≤ (2 : ℚ) ^ 19 := by
  have h1 : (1502 / 1000 : ℚ) ^ 16 ≤ 672 := by norm_num
  have h32 : (1502 / 1000 : ℚ) ^ 32 ≤ 451584 := by
    calc (1502 / 1000 : ℚ) ^ 32 = ((1502 / 1000 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ 672 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 451584 := by norm_num
  have hle : (1502 / 1000 : ℚ) ^ r ≤ (1502 / 1000 : ℚ) ^ 32 :=
    pow_le_pow_right₀ (by norm_num) hr
  linarith [show (451584 : ℚ) ≤ (2 : ℚ) ^ 19 by norm_num]

private theorem int_abs_lt_of_rat_lt {x : Int} {B : Nat} (h : |(x : ℚ)| < (B : ℚ)) : |x| < (B : Int) := by
  have : (|x| : ℚ) < ((B : Int) : ℚ) := by simpa only [Int.cast_abs, Int.cast_natCast] using h
  exact_mod_cast this

private theorem int_lt_pow2_of_rat_lt {x : Int} {e : Nat} (h : (x : ℚ) < (2 : ℚ) ^ e) : x < (2 : Int) ^ e := by
  have : (x : ℚ) < (((2 : Int) ^ e : Int) : ℚ) := by simpa using h
  exact_mod_cast this

private theorem int_abs_lt_pow2_of_rat_lt {x : Int} {e : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ e) : |x| < (2 : Int) ^ e := by
  have : (|x| : ℚ) < (((2 : Int) ^ e : Int) : ℚ) := by simpa only [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using h
  exact_mod_cast this

private theorem rat_lt_real {x y : ℚ} (h : x < y) : (x : ℝ) < (y : ℝ) := Rat.cast_lt.mpr h

private theorem rat_le_real {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := Rat.cast_le.mpr h

private theorem real_int_div_pow2_lt (a : Int) (e m : Nat) (h : (a : ℚ) / (2 : ℚ) ^ e < (2 : ℚ) ^ m) :
    (a : ℝ) / (2 : ℝ) ^ e < (2 : ℝ) ^ m := by
  have h' := Rat.cast_lt (K := ℝ).mpr h
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_pow, Rat.cast_ofNat] at h'
  exact h'

private theorem real_pow2_le_div10k (m : Nat) (a : Int) (h : (2 : ℚ) ^ m * 10000 < (a : ℚ)) :
    (2 : ℝ) ^ m ≤ (1 / 10000 : ℝ) * (a : ℝ) := by
  have h' := Rat.cast_lt (K := ℝ).mpr h
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_ofNat] at h'
  linarith

private theorem mul_self_lt_of_abs_lt {u b : Int} (h : |u| < b) : u * u < b * b := by
  have hab := abs_lt.mp h
  nlinarith

private theorem pow2_add_lt_pow2_succ {a b : Nat} (h : a < b) :
    (2 : Int) ^ a + (2 : Int) ^ b < (2 : Int) ^ (b + 1) := by
  have hlt : (2 : Int) ^ a < (2 : Int) ^ b := pow_lt_pow_right₀ (by decide) h
  have hsum : (2 : Int) ^ b + (2 : Int) ^ b = (2 : Int) ^ (b + 1) := by rw [← two_mul, ← pow_succ']
  rw [← hsum]; exact add_lt_add_of_lt_of_le hlt le_rfl

private theorem rat_1001_lt_two {x : ℚ} (h : 1000 < x) :
    (1001 / 1000 : ℚ) * x + 1 < 2 * x := by
  linarith

theorem bkz_rtop_bound {P k : Nat} {Df : Nat → Int} (hk1 : 1 ≤ k) (hk32 : k ≤ 32)
    (hP : P = 256)
    (hD_pos : ∀ r < k, 0 < Df r)
    (hD_up : ∀ r < k, (Df r : ℚ) < (2 : ℚ) ^ 310)
    (hD0_lo : (2 : ℚ) ^ 240 < (Df 0 : ℚ)) :
    0 < fpRTop P Df 0 k ∧ fpRTop P Df 0 k ≤ (10012 / 10000 : ℝ) * (Df 0 : ℝ) := by
  unfold fpRTop fpPadRem
  have hrem0_p : (0 : ℝ) < (fpRem0 (Df 0) : ℝ) :=
    (Int.cast_pos (R := ℝ)).mpr (lt_trans (hD_pos 0 (by omega)) (fpRem0_gt (hD_pos 0 (by omega))))
  have hnn : 0 ≤ ∑ j ∈ Finset.range k, fpDelta P (Df (0 + j)) := Finset.sum_nonneg fun j hj => by
    rw [Finset.mem_range] at hj
    unfold fpDelta
    have hDj : (0 : ℝ) < (Df (0 + j) : ℝ) := by
      simpa only [zero_add] using (Int.cast_pos (R := ℝ)).mpr (hD_pos j hj)
    positivity
  have hRtop_pos : 0 < (fpRem0 (Df 0) : ℝ) + ∑ j ∈ Finset.range k, fpDelta P (Df (0 + j)) := by linarith
  have hsum_le : ∑ j ∈ Finset.range k, fpDelta P (Df (0 + j)) ≤ (2 : ℝ) ^ 60 := by
    have hterm : ∀ j ∈ Finset.range k, fpDelta P (Df (0 + j)) ≤ (2 : ℝ) ^ 55 := fun j hj => by
      rw [Finset.mem_range] at hj
      unfold fpDelta
      simp only [zero_add]
      have hdivQ : (Df j : ℚ) / (2 : ℚ) ^ P < (2 : ℚ) ^ 54 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ P)]
        have hpow : (2 : ℚ) ^ 54 * (2 : ℚ) ^ P = (2 : ℚ) ^ 310 := by
          rw [← pow_add, show 54 + P = 310 by omega]
        rw [hpow]; exact hD_up j hj
      have hdiv : (Df j : ℝ) / (2 : ℝ) ^ P < (2 : ℝ) ^ 54 :=
        real_int_div_pow2_lt (Df j) P 54 hdivQ
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 54 := one_le_pow₀ (by norm_num)
      have h55 : (2 : ℝ) ^ 54 + (2 : ℝ) ^ 54 = (2 : ℝ) ^ 55 := by
        rw [← two_mul, ← pow_succ']
      linarith
    calc ∑ j ∈ Finset.range k, fpDelta P (Df (0 + j))
        ≤ ∑ _j ∈ Finset.range k, (2 : ℝ) ^ 55 := Finset.sum_le_sum hterm
      _ = (k : ℝ) * (2 : ℝ) ^ 55 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ 5 * (2 : ℝ) ^ 55 := mul_le_mul_of_nonneg_right (by exact_mod_cast hk32) (by positivity)
      _ = (2 : ℝ) ^ 60 := by rw [← pow_add]
  have hrem0_Q : (fpRem0 (Df 0) : ℚ) ≤ (10011 / 10000 : ℚ) * (Df 0 : ℚ) := by
    have h1 : (fpRem0 (Df 0) : ℚ) ≤ (1001 / 1000 : ℚ) * (Df 0 : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * Df 0) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * Df 0 : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * Df 0) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith
    have h10k : (10000 : ℚ) < (Df 0 : ℚ) :=
      (lt_of_lt_of_le (by norm_num : (10000 : ℚ) < (2 : ℚ) ^ 14) (q_pow2_le (by decide : 14 ≤ 240))).trans hD0_lo
    linarith
  have hrem0_R : (fpRem0 (Df 0) : ℝ) ≤ (10011 / 10000 : ℝ) * (Df 0 : ℝ) := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using rat_le_real hrem0_Q
  have hpad_Q : (2 : ℚ) ^ 60 * 10000 < (Df 0 : ℚ) := by
    have h1 : (2 : ℚ) ^ 60 * 10000 ≤ (2 : ℚ) ^ 240 :=
      calc (2 : ℚ) ^ 60 * 10000 ≤ (2 : ℚ) ^ 60 * (2 : ℚ) ^ 14 :=
            mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ = (2 : ℚ) ^ 74 := by rw [← pow_add]
        _ ≤ (2 : ℚ) ^ 240 := q_pow2_le (by decide)
    exact h1.trans_lt hD0_lo
  have hpad_tiny : (2 : ℝ) ^ 60 ≤ (1 / 10000 : ℝ) * (Df 0 : ℝ) :=
    real_pow2_le_div10k 60 (Df 0) hpad_Q
  exact ⟨hRtop_pos, by linarith⟩

private theorem mkArithOk32_q128 {k r : Nat} {Df : Nat → Int} {rem : Int}
    (hr : r < k) (hk32 : k ≤ 32)
    (hD_pos : ∀ j < k, 0 < Df j)
    (hrem_rat : ∀ j < k, (fpRem0 (Df 0) : ℚ) / (Df j : ℚ) ≤ (10015 / 10000 : ℚ) * (1341 / 1000 : ℚ) ^ j)
    (hrem_pos : 0 < rem) (hrem_le : rem ≤ fpRem0 (Df 0)) :
    fpQ128 rem (Df r) < 2 ^ 144 ∧ fpRad64 rem (Df r) < (2 : Int) ^ 73 := by
  have hDr_pos := hD_pos r hr
  have hDr_Q : (0 : ℚ) < (Df r : ℚ) := by exact_mod_cast hDr_pos
  have hrem_div : (rem : ℚ) / (Df r : ℚ) < (2 : ℚ) ^ 15 := by
    have h1 : (rem : ℚ) / (Df r : ℚ) ≤ (fpRem0 (Df 0) : ℚ) / (Df r : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hrem_le) hDr_Q.le
    have h2 := (hrem_rat r hr).trans (mul_le_mul_of_nonneg_left (pow_1341_le_pow2_14 (by omega)) (by norm_num))
    have h3 : (10015 / 10000 : ℚ) * (2 : ℚ) ^ 14 < (2 : ℚ) ^ 15 := by norm_num
    linarith
  have hq_lt144 : fpQ128 rem (Df r) < 2 ^ 144 := by
    unfold fpQ128
    have hmul : (rem * (2 : Int) ^ 128) / Df r < (2 : Int) ^ 143 := by
      have hdiv_le : (((rem * (2 : Int) ^ 128) / Df r : Int) : ℚ) * (Df r : ℚ) ≤ (rem : ℚ) * (2 : ℚ) ^ 128 := by
        have := Int.ediv_mul_le (rem * (2 : Int) ^ 128) hDr_pos.ne'
        exact_mod_cast this
      have hq_lt : (((rem * (2 : Int) ^ 128) / Df r : Int) : ℚ) < (2 : ℚ) ^ 143 := by
        have hstep : (((rem * (2 : Int) ^ 128) / Df r : Int) : ℚ) ≤ ((rem : ℚ) / (Df r : ℚ)) * (2 : ℚ) ^ 128 := by
          have hle : (((rem * (2 : Int) ^ 128) / Df r : Int) : ℚ) ≤ (rem : ℚ) * (2 : ℚ) ^ 128 / (Df r : ℚ) :=
            (le_div_iff₀ hDr_Q).mpr hdiv_le
          have heq : (rem : ℚ) * (2 : ℚ) ^ 128 / (Df r : ℚ) = ((rem : ℚ) / (Df r : ℚ)) * (2 : ℚ) ^ 128 := by ring
          linarith
        have hlt' : ((rem : ℚ) / (Df r : ℚ)) * (2 : ℚ) ^ 128 < (2 : ℚ) ^ 15 * (2 : ℚ) ^ 128 :=
          mul_lt_mul_of_pos_right hrem_div (by positivity)
        have hpow : (2 : ℚ) ^ 15 * (2 : ℚ) ^ 128 = (2 : ℚ) ^ 143 := by rw [← pow_add]
        exact (hstep.trans_lt hlt').trans_eq hpow
      exact int_lt_pow2_of_rat_lt hq_lt
    have hnn : 0 ≤ (rem * (2 : Int) ^ 128) / Df r :=
      Int.ediv_nonneg (mul_nonneg hrem_pos.le (pow_nonneg (by decide : (0 : Int) ≤ 2) 128)) hDr_pos.le
    have hq_nat : ((rem * (2 : Int) ^ 128) / Df r).toNat < 2 ^ 143 := by
      have hcast : (((rem * (2 : Int) ^ 128) / Df r).toNat : Int) < ((2 ^ 143 : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hnn]; simpa using hmul
      exact Int.ofNat_lt.mp hcast
    have h143_pos : 1 ≤ 2 ^ 143 := Nat.one_le_pow 143 2 (by decide)
    have h144 : 2 ^ 143 + 2 ^ 143 = 2 ^ 144 := by rw [← two_mul, ← pow_succ']
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hq_nat 1) (by rw [← h144]; exact Nat.add_le_add_left h143_pos _)
  refine ⟨hq_lt144, ?_⟩
  unfold fpRad64
  have hsq : Nat.sqrt (fpQ128 rem (Df r)) < 2 ^ 72 := by
    rw [Nat.sqrt_lt']
    calc fpQ128 rem (Df r) < 2 ^ 144 := hq_lt144
      _ = 2 ^ 72 * 2 ^ 72 := by rw [← pow_add]
  have hsqI : (Nat.sqrt (fpQ128 rem (Df r)) : Int) < (2 : Int) ^ 72 := by exact_mod_cast hsq
  have h72_lt : (2 : Int) ^ 72 + 1 < (2 : Int) ^ 73 := by
    rw [show (73 : Nat) = 1 + 72 by decide, pow_add, pow_one]
    have h1 : (1 : Int) < (2 : Int) ^ 72 := one_lt_pow₀ (by decide) (by decide)
    linarith
  linarith

private theorem mkArithOk32_tail {k r : Nat} {MUf : Nat → Nat → Int} {Df : Nat → Int}
    {x : Nat → Int} {rem : Int} (hk2 : 2 ≤ k) (hk32 : k ≤ 32) (hr : r < k)
    (hMu : ∀ i j, i < k → j < i → |(MUf i j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1502 / 1000 - 1)
    (hD_pos : ∀ j < k, 0 < Df j)
    (hD_up_I : ∀ j < k, Df j < (2 : Int) ^ 310)
    (hrem0_lt_311 : fpRem0 (Df 0) < (2 : Int) ^ 311)
    (hrem_rat : ∀ j < k, (fpRem0 (Df 0) : ℚ) / (Df j : ℚ) ≤ (10015 / 10000 : ℚ) * (1341 / 1000 : ℚ) ^ j)
    (hU_sq : ∀ j < k, ((fpRem0 (Df 0) : ℚ) + (Df j : ℚ) / (2 : ℚ) ^ FP_P + 1) / (Df j : ℚ) ≤ ((2 : ℚ) ^ 8) ^ 2)
    (hrem_pos : 0 < rem)
    (hrem_eq : rem + fpTailRho FP_P MUf Df 0 (r + 1) k x = fpRem0 (Df 0)) :
    (∀ t, r < t → t < k → -(2 ^ 62 : Int) ≤ x t ∧ x t < 2 ^ 62) ∧
    (∀ t, r < t → t < k → |x t| * |MUf t r| < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ m, r + 1 ≤ m → m ≤ k → |∑ u ∈ Finset.Ico (r + 1) m, x u * MUf u r| < 2 ^ (64 * FP_L_W - 1)) ∧
    |fpSj64 FP_P (fpSj MUf 0 r k x)| < 2 ^ 125 ∧
    (-(2 ^ 62 : Int) ≤ fpLo FP_P (Df r) rem (fpSj MUf 0 r k x) ∧
     fpHi FP_P (Df r) rem (fpSj MUf 0 r k x) + 1 < 2 ^ 62) ∧
    (∀ xr, fpLo FP_P (Df r) rem (fpSj MUf 0 r k x) ≤ xr → xr ≤ fpHi FP_P (Df r) rem (fpSj MUf 0 r k x) →
      TryArithBounds (fpSj MUf 0 r k x) xr (Df r) rem) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have htail_lt : fpTailRho FP_P MUf Df 0 (r + 1) k x < fpRem0 (Df 0) := by linarith
  have hu_suf : ∀ u, r + 1 ≤ u → u < k →
      |(x u : ℚ) + (fpSj MUf 0 u k x : ℚ) / (2 : ℚ) ^ FP_P| ≤ (2 : ℚ) ^ 8 := fun u hu1 hu2 => by
    have hDu_pos := hD_pos u hu2
    have hDu_Q : (0 : ℚ) < (Df u : ℚ) := by exact_mod_cast hDu_pos
    have hterm_le : fpTerm FP_P (Df u) (fpSj MUf 0 u k x) (x u) ≤ fpTailRho FP_P MUf Df 0 (r + 1) k x := by
      unfold fpTailRho
      have h1 := Finset.single_le_sum
        (f := fun j => fpTerm FP_P (Df (0 + j)) (fpSj MUf 0 j k x) (x j))
        (fun j hj => fpTerm_nonneg (by simpa only [zero_add] using hD_pos j (Finset.mem_Ico.mp hj).2))
        (Finset.mem_Ico.mpr ⟨hu1, hu2⟩)
      simpa only [zero_add] using h1
    have hterm_lt : (fpTerm FP_P (Df u) (fpSj MUf 0 u k x) (x u) : ℚ) < (fpRem0 (Df 0) : ℚ) := by
      exact_mod_cast lt_of_le_of_lt hterm_le htail_lt
    have htb := (fpTerm_div_bounds (P := FP_P) (sj := fpSj MUf 0 u k x) (xr := x u) hDu_pos).1
    set P2 : ℚ := (2 : ℚ) ^ FP_P
    have hP2_pos : (0 : ℚ) < P2 := h2P_pos
    have hsq_le : ((x u : ℚ) + (fpSj MUf 0 u k x : ℚ) / P2) ^ 2 ≤ ((2 : ℚ) ^ 8) ^ 2 := by
      have h1 : ((x u : ℚ) + (fpSj MUf 0 u k x : ℚ) / P2) ^ 2 * ((Df u : ℚ) / P2) <
          ((fpRem0 (Df 0) : ℚ) + (Df u : ℚ) / P2 + 1) / P2 := by
        have hlt : (fpTerm FP_P (Df u) (fpSj MUf 0 u k x) (x u) : ℚ) / P2 < (fpRem0 (Df 0) : ℚ) / P2 :=
          div_lt_div_of_pos_right hterm_lt hP2_pos
        have hsp : ((fpRem0 (Df 0) : ℚ) + (Df u : ℚ) / P2 + 1) / P2 =
            (fpRem0 (Df 0) : ℚ) / P2 + ((Df u : ℚ) / P2 + 1) / P2 := by ring
        linarith
      have h2 : ((x u : ℚ) + (fpSj MUf 0 u k x : ℚ) / P2) ^ 2 * (Df u : ℚ) <
          (fpRem0 (Df 0) : ℚ) + (Df u : ℚ) / P2 + 1 := by
        have hmul := mul_lt_mul_of_pos_right h1 hP2_pos
        rw [mul_assoc, div_mul_cancel₀ _ hP2_pos.ne', div_mul_cancel₀ _ hP2_pos.ne'] at hmul
        exact hmul
      exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (hU_sq u hu2)
    have habs_sq : |(x u : ℚ) + (fpSj MUf 0 u k x : ℚ) / P2| ^ 2 ≤ ((2 : ℚ) ^ 8) ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg ((x u : ℚ) + (fpSj MUf 0 u k x : ℚ) / P2)]
  let q' := k - (r + 1)
  let x' : Nat → Int := fun i => x (r + 1 + i)
  let m' : Nat → Nat → ℚ := fun t i => (MUf (r + 1 + t) (r + 1 + i) : ℚ) / (2 : ℚ) ^ FP_P
  have htri := fp_tri_x_bound (q := q') (x := x') (m := m') (U := (2 : ℚ) ^ 8) (by positivity)
    (fun t i hti htq => by
      simpa only [m', show (1502/1000-1 : ℚ) = 502/1000 by norm_num] using hMu (r+1+t) (r+1+i) (by dsimp [q'] at htq; omega) (by omega))
    (fun i hi => by
      have hu := hu_suf (r + 1 + i) (by omega) (by omega)
      have hsum_eq : (fpSj MUf 0 (r + 1 + i) k x : ℚ) / (2 : ℚ) ^ FP_P =
          ∑ t ∈ Finset.Ico (i + 1) q', (x' t : ℚ) * m' t i := by
        unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_bij (fun u _ => u - (r + 1)) ?_ ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
        · intro u1 hu1 u2 hu2 heq; rw [Finset.mem_Ico] at hu1 hu2; omega
        · intro t ht; rw [Finset.mem_Ico] at ht
          exact ⟨r + 1 + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro u hu; rw [Finset.mem_Ico] at hu
          have hru : r + 1 + (u - (r + 1)) = u := by omega
          simp only [x', m', zero_add, hru, Int.cast_mul, mul_div_assoc]
      simpa only [x', hsum_eq] using hu)
  have hx_le27 : ∀ t, r < t → t < k → |(x t : ℚ)| ≤ (2 : ℚ) ^ 27 := fun t ht1 ht2 => by
    have h1 := htri.1 (t - (r + 1)) (by omega)
    have hru : r + 1 + (t - (r + 1)) = t := by omega
    simp only [x', hru] at h1
    have h2 := pow_1502_le_pow2_19 (r := q' - 1 - (t - (r + 1))) (by omega)
    calc |(x t : ℚ)| ≤ (2 : ℚ) ^ 8 * (1502 / 1000 : ℚ) ^ (q' - 1 - (t - (r + 1))) := h1
      _ ≤ (2 : ℚ) ^ 8 * (2 : ℚ) ^ 19 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 : ℚ) ^ 27 := by rw [← pow_add]
  have hsumX_le29 : ∑ u ∈ Finset.Ico (r + 1) k, |(x u : ℚ)| ≤ (2 : ℚ) ^ 29 := by
    have h1 := htri.2 0 (Nat.zero_le q')
    have hbij : ∑ u ∈ Finset.Ico (r + 1) k, |(x u : ℚ)| = ∑ t ∈ Finset.Ico 0 q', |(x' t : ℚ)| := by
      refine Finset.sum_bij (fun u _ => u - (r + 1)) ?_ ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
      · intro u1 hu1 u2 hu2 heq; rw [Finset.mem_Ico] at hu1 hu2; omega
      · intro t ht; rw [Finset.mem_Ico] at ht
        exact ⟨r + 1 + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu; rw [Finset.mem_Ico] at hu
        simp only [x', show r + 1 + (u - (r + 1)) = u by omega]
    rw [hbij]
    have h2 := pow_1502_le_pow2_19 (r := q' - 0) (by omega)
    calc ∑ t ∈ Finset.Ico 0 q', |(x' t : ℚ)|
        ≤ (2 : ℚ) ^ 8 * ((1502 / 1000 : ℚ) ^ (q' - 0) - 1) / (502 / 1000) := h1
      _ ≤ (2 : ℚ) ^ 8 * ((2 : ℚ) ^ 19) / (502 / 1000) := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 : ℚ) ^ 29 := by norm_num
  have hMU_le2P : ∀ u, r < u → u < k → |(MUf u r : ℚ)| ≤ (2 : ℚ) ^ FP_P := fun u hu1 hu2 => by
    have h1 := hMu u r hu2 hu1
    have h2 : |(MUf u r : ℚ)| / (2 : ℚ) ^ FP_P ≤ 1 := by
      rw [← abs_of_pos h2P_pos, ← abs_div]; linarith
    rwa [div_le_one h2P_pos] at h2
  have hpart_le285 : ∀ m, r + 1 ≤ m → m ≤ k →
      |((∑ u ∈ Finset.Ico (r + 1) m, x u * MUf u r : Int) : ℚ)| ≤ (2 : ℚ) ^ 285 := fun m hm1 hm2 => by
    rw [Int.cast_sum]
    calc |∑ u ∈ Finset.Ico (r + 1) m, ((x u * MUf u r : Int) : ℚ)|
        ≤ ∑ u ∈ Finset.Ico (r + 1) m, |((x u * MUf u r : Int) : ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ Finset.Ico (r + 1) m, |(x u : ℚ)| * (2 : ℚ) ^ FP_P := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.mem_Ico] at hu; push_cast; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hMU_le2P u (by omega) (by omega)) (abs_nonneg _)
      _ = (∑ u ∈ Finset.Ico (r + 1) m, |(x u : ℚ)|) * (2 : ℚ) ^ FP_P := (Finset.sum_mul ..).symm
      _ ≤ (∑ u ∈ Finset.Ico (r + 1) k, |(x u : ℚ)|) * (2 : ℚ) ^ FP_P := by
          apply mul_le_mul_of_nonneg_right _ h2P_pos.le
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun u hu => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hu).1, by have := (Finset.mem_Ico.mp hu).2; omega⟩)
            (fun _ _ _ => abs_nonneg _)
      _ ≤ (2 : ℚ) ^ 29 * (2 : ℚ) ^ 256 := mul_le_mul_of_nonneg_right hsumX_le29 h2P_pos.le
      _ = (2 : ℚ) ^ 285 := by rw [← pow_add]
  have hsj_le285 : |(fpSj MUf 0 r k x : ℚ)| ≤ (2 : ℚ) ^ 285 := by
    simpa [fpSj] using hpart_le285 k (by omega) le_rfl
  have hsjI : |fpSj MUf 0 r k x| ≤ (2 : Int) ^ 285 := by
    have : (|fpSj MUf 0 r k x| : ℚ) ≤ (((2 : Int) ^ 285 : Int) : ℚ) := by
      simpa only [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using hsj_le285
    exact_mod_cast this
  have hsj64_lt94 : |fpSj64 FP_P (fpSj MUf 0 r k x)| < (2 : Int) ^ 94 := by
    unfold fpSj64
    have hP64 : FP_P - 64 = 192 := by decide
    rw [hP64]
    have hdiv_pos : (0 : Int) < (2 : Int) ^ 192 := pow_pos (by decide) 192
    have h285_eq : (2 : Int) ^ 285 = (2 : Int) ^ 93 * (2 : Int) ^ 192 := by rw [← pow_add]
    have hab := abs_le.mp hsjI
    have hup : fpSj MUf 0 r k x / (2 : Int) ^ 192 ≤ (2 : Int) ^ 93 :=
      (Int.ediv_le_iff_le_mul hdiv_pos).mpr (by rw [← h285_eq]; exact lt_of_le_of_lt hab.2 (lt_add_of_pos_right _ hdiv_pos))
    have hlo : -((2 : Int) ^ 93) ≤ fpSj MUf 0 r k x / (2 : Int) ^ 192 :=
      (Int.le_ediv_iff_mul_le hdiv_pos).mpr (by rw [neg_mul, ← h285_eq]; exact hab.1)
    have h93_lt94 : (2 : Int) ^ 93 < (2 : Int) ^ 94 := pow_lt_pow_right₀ (by decide) (by decide)
    exact abs_lt.mpr ⟨by omega, by omega⟩
  have hrem_le_rem0 : rem ≤ fpRem0 (Df 0) := by
    have := fpTailRho_nonneg (P := FP_P) (MU := MUf) (D := Df) (a := 0) (r := r + 1) (q := k)
      (fun j _ hj => by simpa using hD_pos j hj) x
    linarith
  have hrad_lt73 : fpRad64 rem (Df r) < (2 : Int) ^ 73 :=
    (mkArithOk32_q128 hr hk32 hD_pos hrem_rat hrem_pos hrem_le_rem0).2
  have hrad_pos : 0 < fpRad64 rem (Df r) := by unfold fpRad64; omega
  have hiv_bnd : -((2 : Int) ^ 31) ≤ fpLo FP_P (Df r) rem (fpSj MUf 0 r k x) ∧
      fpHi FP_P (Df r) rem (fpSj MUf 0 r k x) + 1 < (2 : Int) ^ 31 := by
    unfold fpLo fpHi
    have h64_pos : (0 : Int) < (2 : Int) ^ 64 := pow_pos (by decide) 64
    have hab := abs_lt.mp hsj64_lt94
    have h95 : (2 : Int) ^ 94 + (2 : Int) ^ 73 + 1 ≤ (2 : Int) ^ 95 := by
      rw [show (95 : Nat) = 1 + 94 by decide, pow_add, pow_one]
      have : (2 : Int) ^ 73 + 1 ≤ (2 : Int) ^ 94 := by
        have h1 : (2 : Int) ^ 73 < (2 : Int) ^ 94 := pow_lt_pow_right₀ (by decide) (by decide)
        omega
      linarith
    have h95_eq : (2 : Int) ^ 95 = (2 : Int) ^ 31 * (2 : Int) ^ 64 := by rw [← pow_add]
    have hlo : -((2 : Int) ^ 31) ≤ (-fpSj64 FP_P (fpSj MUf 0 r k x) - fpRad64 rem (Df r) - 1) / (2 : Int) ^ 64 :=
      (Int.le_ediv_iff_mul_le h64_pos).mpr (by rw [neg_mul, ← h95_eq]; omega)
    have hhi : (-fpSj64 FP_P (fpSj MUf 0 r k x) + fpRad64 rem (Df r)) / (2 : Int) ^ 64 < (2 : Int) ^ 31 - 1 := by
      have hhi_le : (-fpSj64 FP_P (fpSj MUf 0 r k x) + fpRad64 rem (Df r)) / (2 : Int) ^ 64 ≤ (2 : Int) ^ 31 - 2 := by
        have h94_le : (2 : Int) ^ 94 + (2 : Int) ^ 73 ≤ ((2 : Int) ^ 31 - 2) * (2 : Int) ^ 64 := by
          have hmul : ((2 : Int) ^ 31 - 2) * (2 : Int) ^ 64 = (2 : Int) ^ 95 - 2 * (2 : Int) ^ 64 := by
            rw [sub_mul, ← h95_eq]
          rw [hmul, show (95 : Nat) = 1 + 94 by decide, pow_add, pow_one]
          have h73_lt : (2 : Int) ^ 73 + 2 * (2 : Int) ^ 64 ≤ (2 : Int) ^ 94 := by
            have h1 : (2 : Int) ^ 73 ≤ (2 : Int) ^ 93 := pow_le_pow_right₀ (by decide) (by decide)
            have h2 : 2 * (2 : Int) ^ 64 ≤ (2 : Int) ^ 93 := by
              rw [← pow_succ']; exact pow_le_pow_right₀ (by decide) (by decide)
            rw [show (94 : Nat) = 1 + 93 by decide, pow_add, pow_one]; linarith
          linarith
        exact (Int.ediv_le_iff_le_mul h64_pos).mpr (by omega)
      omega
    exact ⟨hlo, by omega⟩
  refine ⟨fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun m hm1 hm2 => ?_, ?_, ?_, fun xr hxr1 hxr2 => ?_⟩
  · have h1 := int_abs_lt_pow2_of_rat_lt (lt_of_le_of_lt (hx_le27 t ht1 ht2) (q_pow2_lt (by decide : 27 < 62)))
    exact ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2⟩
  · have h1 : |(x t : ℚ)| * |(MUf t r : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      calc |(x t : ℚ)| * |(MUf t r : ℚ)|
          ≤ (2 : ℚ) ^ 27 * (2 : ℚ) ^ 256 := mul_le_mul (hx_le27 t ht1 ht2) (hMU_le2P t ht1 ht2) (abs_nonneg _) (by positivity)
        _ = (2 : ℚ) ^ 283 := by rw [← pow_add]
        _ < (2 : ℚ) ^ (64 * FP_L_W - 1) := q_pow2_lt (by decide)
    have h2 : ((|x t| * |MUf t r| : Int) : ℚ) < (((2 : Int) ^ (64 * FP_L_W - 1) : Int) : ℚ) := by
      simpa only [Int.cast_mul, Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using h1
    exact_mod_cast h2
  · exact int_abs_lt_pow2_of_rat_lt (lt_of_le_of_lt (hpart_le285 m hm1 hm2) (q_pow2_lt (by decide : 285 < 64 * FP_L_W - 1)))
  · exact lt_trans hsj64_lt94 (pow_lt_pow_right₀ (by decide) (by decide))
  · have h31_62 : (2 : Int) ^ 31 < (2 : Int) ^ 62 := pow_lt_pow_right₀ (by decide) (by decide)
    exact ⟨by omega, by omega⟩
  · have hxr_abs : |xr| ≤ (2 : Int) ^ 31 := abs_le.mpr ⟨by omega, by omega⟩
    have hu_lt288 : |fpSj MUf 0 r k x + xr * (2 : Int) ^ FP_P| < (2 : Int) ^ 288 := by
      have h1 : |xr * (2 : Int) ^ FP_P| ≤ (2 : Int) ^ 287 := by
        rw [abs_mul, abs_of_pos (pow_pos (by decide : (0 : Int) < 2) FP_P)]
        calc |xr| * (2 : Int) ^ FP_P ≤ (2 : Int) ^ 31 * (2 : Int) ^ 256 :=
              mul_le_mul_of_nonneg_right hxr_abs (pow_nonneg (by decide) 256)
          _ = (2 : Int) ^ 287 := by rw [← pow_add]
      have htri_u := abs_add_le (fpSj MUf 0 r k x) (xr * (2 : Int) ^ FP_P)
      have h285_287 : (2 : Int) ^ 285 + (2 : Int) ^ 287 < (2 : Int) ^ 288 :=
        pow2_add_lt_pow2_succ (by decide : 285 < 287)
      exact lt_of_le_of_lt htri_u (lt_of_le_of_lt (add_le_add hsjI h1) h285_287)
    have hu2_lt320 : ((fpSj MUf 0 r k x + xr * (2 : Int) ^ FP_P) * (fpSj MUf 0 r k x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P < (2 : Int) ^ 320 := by
      have hsq_lt : (fpSj MUf 0 r k x + xr * (2 : Int) ^ FP_P) * (fpSj MUf 0 r k x + xr * (2 : Int) ^ FP_P) < (2 : Int) ^ 576 := by
        have hpow : ((2 : Int) ^ 288) * ((2 : Int) ^ 288) = (2 : Int) ^ 576 := by rw [← pow_add]
        rw [← hpow]
        exact mul_self_lt_of_abs_lt hu_lt288
      have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
      exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
        have hpow : (2 : Int) ^ 320 * (2 : Int) ^ FP_P = (2 : Int) ^ 576 := by
          rw [← pow_add, show 320 + FP_P = 576 by decide]
        rw [hpow]; exact hsq_lt)
    have hterm_lt374 : fpTerm FP_P (Df r) (fpSj MUf 0 r k x) xr < (2 : Int) ^ 374 := by
      unfold fpTerm
      have hDr_pos := hD_pos r hr
      have hDr_lt := hD_up_I r hr
      have hnn : 0 ≤ ((fpSj MUf 0 r k x + xr * (2 : Int) ^ FP_P) * (fpSj MUf 0 r k x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P :=
        Int.ediv_nonneg (mul_self_nonneg _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _)
      have hprod_lt : (((fpSj MUf 0 r k x + xr * (2 : Int) ^ FP_P) * (fpSj MUf 0 r k x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P) * Df r < (2 : Int) ^ 630 := by
        calc _ < (2 : Int) ^ 320 * (2 : Int) ^ 310 :=
              mul_lt_mul'' hu2_lt320 hDr_lt hnn hDr_pos.le
          _ = (2 : Int) ^ 630 := by rw [← pow_add]
      have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
      exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
        have hpow : (2 : Int) ^ 374 * (2 : Int) ^ FP_P = (2 : Int) ^ 630 := by
          rw [← pow_add, show 374 + FP_P = 630 by decide]
        rw [hpow]; exact hprod_lt)
    have hterm_nn : 0 ≤ fpTerm FP_P (Df r) (fpSj MUf 0 r k x) xr := fpTerm_nonneg (hD_pos r hr)
    have hW_447 : (64 * FP_L_W - 1 : Nat) = 447 := by decide
    exact {
      hu_bnd := by rw [hW_447]; exact lt_trans hu_lt288 (pow_lt_pow_right₀ (by decide) (by decide))
      hu2_bnd := by rw [hW_447]; exact lt_trans hu2_lt320 (pow_lt_pow_right₀ (by decide) (by decide))
      hterm_bnd := by rw [hW_447]; exact lt_trans hterm_lt374 (pow_lt_pow_right₀ (by decide) (by decide))
      hrem_lo := by
        rw [hW_447]
        have hlt447 : fpTerm FP_P (Df r) (fpSj MUf 0 r k x) xr < (2 : Int) ^ 447 :=
          lt_trans hterm_lt374 (pow_lt_pow_right₀ (by decide) (by decide))
        exact (Int.neg_lt_neg hlt447).le.trans (by linarith [hrem_pos])
      hrem_hi := by
        rw [hW_447]
        have hrem_lt447 : rem < (2 : Int) ^ 447 :=
          lt_of_le_of_lt hrem_le_rem0 (lt_trans hrem0_lt_311 (pow_lt_pow_right₀ (by decide) (by decide)))
        exact lt_of_le_of_lt (sub_le_self rem hterm_nn) hrem_lt447
    }

private theorem mkArithOk32_shifted {k : Nat} {MUf : Nat → Nat → Int} {Df : Nat → Int}
    (hk2 : 2 ≤ k) (hk32 : k ≤ 32)
    (hMu : ∀ i j, i < k → j < i → |(MUf i j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1502 / 1000 - 1)
    (hD_pos : ∀ r < k, 0 < Df r)
    (hD_up : ∀ r < k, (Df r : ℚ) < (2 : ℚ) ^ 310)
    (hD0_lo : (2 : ℚ) ^ 240 < (Df 0 : ℚ))
    (hratio : ∀ r < k, (Df 0 : ℚ) / (Df r : ℚ) ≤ (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r)
    (hrem_rat : ∀ r < k, (fpRem0 (Df 0) : ℚ) / (Df r : ℚ) ≤ (10015 / 10000 : ℚ) * (1341 / 1000 : ℚ) ^ r)
    (hU_sq : ∀ r < k, ((fpRem0 (Df 0) : ℚ) + (Df r : ℚ) / (2 : ℚ) ^ FP_P + 1) / (Df r : ℚ) ≤ ((2 : ℚ) ^ 8) ^ 2) :
    FPEnumArithOk MUf Df 0 k aBound32 := by
  have hk1 : 1 ≤ k := by omega
  have hD_up_I : ∀ r < k, Df r < (2 : Int) ^ 310 := fun r hr => int_lt_pow2_of_rat_lt (hD_up r hr)
  have hrem0_lt_311 : fpRem0 (Df 0) < (2 : Int) ^ 311 := by
    have h0 := hD_up 0 (by omega)
    have h1 : (fpRem0 (Df 0) : ℚ) ≤ (1001 / 1000 : ℚ) * (Df 0 : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * Df 0) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * Df 0 : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * Df 0) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith
    have h2 : (fpRem0 (Df 0) : ℚ) < (2 : ℚ) ^ 311 := by
      have h1000 : (1000 : ℚ) < (2 : ℚ) ^ 310 :=
        lt_of_lt_of_le (by norm_num : (1000 : ℚ) < (2 : ℚ) ^ 10) (q_pow2_le (by decide))
      have h3 : (1001 / 1000 : ℚ) * (2 : ℚ) ^ 310 + 1 < (2 : ℚ) ^ 311 := by
        rw [show (311 : Nat) = 1 + 310 by decide, pow_add, pow_one]
        exact rat_1001_lt_two h1000
      have h0' : (1001 / 1000 : ℚ) * (Df 0 : ℚ) + 1 < (1001 / 1000 : ℚ) * (2 : ℚ) ^ 310 + 1 :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h0 (by norm_num : (0 : ℚ) < 1001 / 1000)) le_rfl
      exact (h1.trans_lt h0').trans h3
    exact int_lt_pow2_of_rat_lt h2
  obtain ⟨hRtop_pos, hRtop_le⟩ := bkz_rtop_bound (P := FP_P) hk1 hk32 rfl hD_pos hD_up hD0_lo
  refine {
    hq_pos := by omega
    hq_le := by unfold FP_MAX_Q; omega
    hmax_lt := by decide
    hPW_pos := by decide
    hPW_gap := by decide
    hP_eq := by decide
    hLMU_pos := by decide
    hLMU_le_W := by decide
    hLW4 := by decide
    hLW_lt := by decide
    hD_pos := fun r hr => by simpa using hD_pos r (by omega)
    hDa_mul1001_lt := by
      have h0 := hD_up_I 0 (by omega)
      have h1 : (1001 : Int) * (2 : Int) ^ 310 < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := by
        dsimp only [FP_L_W]; rw [show 64 * (2 * 7) - 1 = 895 by decide]
        calc (1001 : Int) * (2 : Int) ^ 310 < (2 : Int) ^ 10 * (2 : Int) ^ 310 :=
              mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) 310)
          _ = (2 : Int) ^ 320 := by rw [← pow_add]
          _ < (2 : Int) ^ 895 := pow_lt_pow_right₀ (by decide) (by decide)
      exact lt_trans (mul_lt_mul_of_pos_left h0 (by decide : (0 : Int) < 1001)) h1
    hrem0_lt := by
      have h1 : (2 : Int) ^ 311 < (2 : Int) ^ (64 * FP_L_W - 1) := by
        dsimp only [FP_L_W]; rw [show 64 * 7 - 1 = 447 by decide]
        exact pow_lt_pow_right₀ (by decide) (by decide)
      exact lt_trans hrem0_lt_311 h1
    hrem0_sh128_lt := by
      have h1 : (2 : Int) ^ 311 * (2 : Int) ^ 128 < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := by
        dsimp only [FP_L_W]; rw [show 64 * (2 * 7) - 1 = 895 by decide, ← pow_add]
        exact pow_lt_pow_right₀ (by decide) (by decide)
      have h2 := mul_lt_mul_of_pos_right hrem0_lt_311 (pow_pos (by decide : (0 : Int) < 2) 128)
      exact lt_trans h2 h1
    hRtop_pos := by simpa using hRtop_pos
    haBound_ok := fun r hr => by
      simp only [Nat.sub_zero] at hr
      simp only [zero_add]
      have hDr_R : (0 : ℝ) < (Df r : ℝ) := (Int.cast_pos (R := ℝ)).mpr (hD_pos r hr)
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hratR : (Df 0 : ℝ) / (Df r : ℝ) ≤ (10001 / 9999 : ℝ) * (1341 / 1000 : ℝ) ^ r := by
        simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using rat_le_real (hratio r hr)
      have h1 : fpRTop FP_P Df 0 k / (Df r : ℝ) ≤ (10015 / 10000 : ℝ) * (1341 / 1000 : ℝ) ^ r := by
        have hdiv_le := div_le_div_of_nonneg_right hRtop_le hDr_R.le
        have hstep2 : (10012 / 10000 : ℝ) * (Df 0 : ℝ) / (Df r : ℝ) = (10012 / 10000 : ℝ) * ((Df 0 : ℝ) / (Df r : ℝ)) := by ring
        have hcoeff : (10012 / 10000 : ℝ) * (10001 / 9999 : ℝ) ≤ 10015 / 10000 := by norm_num
        have hstep3 : (10012 / 10000 : ℝ) * ((10001 / 9999 : ℝ) * (1341 / 1000 : ℝ) ^ r) ≤
            (10015 / 10000 : ℝ) * (1341 / 1000 : ℝ) ^ r := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
        have hstep2b := mul_le_mul_of_nonneg_left hratR (by norm_num : (0 : ℝ) ≤ 10012 / 10000)
        exact (hdiv_le.trans_eq hstep2).trans (hstep2b.trans hstep3)
      have hsq : (10015 / 10000 : ℝ) * (1341 / 1000 : ℝ) ^ r ≤ ((aBound32 r : ℝ) / 1000) ^ 2 := by
        have hnat := aBound32_sq_ok r (Finset.mem_range.mpr (by omega))
        have hR : (10015 * 100 * 1341 ^ r : ℝ) ≤ ((aBound32 r : ℝ) ^ 2 * 1000 ^ r) := by exact_mod_cast hnat
        rw [div_pow, div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 1000 ^ 2)]
        have hden : (0 : ℝ) < (1000 : ℝ) ^ r := by positivity
        rw [show (10015 / 10000 : ℝ) * ((1341 : ℝ) ^ r / (1000 : ℝ) ^ r) * 1000 ^ 2 =
            (10015 * 100 * (1341 : ℝ) ^ r) / (1000 : ℝ) ^ r by ring]
        exact (div_le_iff₀ hden).mpr hR
      exact h1.trans hsq
    hq128_lt := fun r hr rem hrem_pos hrem_le => by
      simp only [Nat.sub_zero] at hr
      simp only [zero_add]
      obtain ⟨hq_lt144, hrad_lt73⟩ := mkArithOk32_q128 hr hk32 hD_pos hrem_rat hrem_pos hrem_le
      exact ⟨lt_trans hq_lt144 (Nat.pow_lt_pow_right (by decide) (by decide)),
             lt_trans hrad_lt73 (pow_lt_pow_right₀ (by decide) (by decide))⟩
    htail_ok := fun r hr x rem hrem_pos hrem_eq => by
      simp only [Nat.sub_zero] at hr hrem_eq ⊢
      simp only [zero_add]
      exact mkArithOk32_tail hk2 hk32 hr hMu hD_pos hD_up_I hrem0_lt_311 hrem_rat hU_sq hrem_pos (by linarith [hrem_eq])
  }

theorem inv_D_bounds_block {k l a q : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D0 : Nat → Int} (hq1 : 1 ≤ q) (hk32 : k ≤ 32) (haq : a + q ≤ l)
    (inv : FPCholeskyInv B MU D0 l FP_P fpParams32.alpha)
    (hgs_le : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0) :
    let D : Nat → Int := fun r => D0 (a+r)
    (∀ r < q, 0 < D r) ∧
    (∀ r < q, (D r : ℚ) < (2 : ℚ) ^ 310) ∧
    (2 : ℚ) ^ 240 < (D 0 : ℚ) ∧
    (∀ r < q, (D 0 : ℚ) / (D r : ℚ) ≤ (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r) ∧
    (∀ r < q, (fpRem0 (D 0) : ℚ) / (D r : ℚ) ≤ (10015 / 10000 : ℚ) * (1341 / 1000 : ℚ) ^ r) ∧
    (∀ r < q, ((fpRem0 (D 0) : ℚ) + (D r : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D r : ℚ) ≤ ((2 : ℚ) ^ 8) ^ 2) := by
  have hlk : l ≤ k := inv.hi
  dsimp only
  let D : Nat → Int := fun r => D0 (a+r)
  change (∀ r < q, 0 < D r) ∧ (∀ r < q, (D r : ℚ) < (2 : ℚ)^310) ∧ (2 : ℚ)^240 < (D 0 : ℚ) ∧ (∀ r < q, (D 0 : ℚ)/(D r : ℚ) ≤ (10001/9999 : ℚ)*(1341/1000 : ℚ)^r) ∧ (∀ r < q, (fpRem0 (D 0) : ℚ)/(D r : ℚ) ≤ (10015/10000 : ℚ)*(1341/1000 : ℚ)^r) ∧ (∀ r < q, ((fpRem0 (D 0) : ℚ)+(D r : ℚ)/(2 : ℚ)^FP_P+1)/(D r : ℚ) ≤ ((2 : ℚ)^8)^2)
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hD_err_1e4 : ∀ r (hr : r < q),
      (9999 / 10000 : ℚ) * gsSqQ B (a+r) (by omega) ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10001 / 10000 : ℚ) * gsSqQ B (a+r) (by omega) := fun r hr => by
    have he := inv.hD_err (a+r) (by omega)
    have hgs_pos := (bStar_props B inv.hdet (a+r) (by omega)).2.1
    have h8 : (8 : ℚ) ^ (a+r) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have heps : (8 : ℚ) ^ (a+r) / (2 : ℚ) ^ FP_P ≤ 1 / 10000 := by
      have hdiv : (8 : ℚ) ^ (a+r) / (2 : ℚ) ^ FP_P ≤ (8 : ℚ) ^ k / (2 : ℚ) ^ FP_P :=
        div_le_div_of_nonneg_right h8 h2P_pos.le
      have hbig : (8 : ℚ) ^ k / (2 : ℚ) ^ FP_P ≤ 1 / 10000 := by
        rw [div_le_div_iff₀ h2P_pos (by norm_num)]; linarith [inv.hP_big]
      linarith
    have hmul : |(D r : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B (a+r) (by omega)| ≤ (1 / 10000 : ℚ) * gsSqQ B (a+r) (by omega) :=
      he.trans (mul_le_mul_of_nonneg_right heps hgs_pos.le)
    have hab := abs_le.mp hmul
    exact ⟨by linarith, by linarith⟩
  have hD_pos : ∀ r < q, 0 < D r := fun r hr => by simpa [D] using (fp_D_pos inv (a := a+r) (by omega)).2
  have hD_up : ∀ r < q, (D r : ℚ) < (2 : ℚ) ^ 310 := fun r hr => by
    have h1 := (hD_err_1e4 r hr).2
    have h2 := hgs_le (a+r) (by omega)
    have h3 : (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10001 / 10000 : ℚ) * (2 : ℚ) ^ 53 := by
      have : fpParams32.M_sq_0 = (2 : ℚ) ^ 53 := rfl
      linarith
    have h4 : (D r : ℚ) ≤ (10001 / 10000 : ℚ) * (2 : ℚ) ^ 53 * (2 : ℚ) ^ 256 := by
      have hmul := mul_le_mul_of_nonneg_right h3 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at hmul
      simpa [FP_P] using hmul
    have h5 : (10001 / 10000 : ℚ) * (2 : ℚ) ^ 53 * (2 : ℚ) ^ 256 < (2 : ℚ) ^ 310 := by
      calc (10001 / 10000 : ℚ) * (2 : ℚ) ^ 53 * (2 : ℚ) ^ 256
          < 2 * (2 : ℚ) ^ 53 * (2 : ℚ) ^ 256 := by
            have : (0 : ℚ) < (2 : ℚ) ^ 53 * (2 : ℚ) ^ 256 := by positivity
            nlinarith
        _ = (2 : ℚ) ^ 310 := by
            rw [show (310 : Nat) = 1 + 53 + 256 by decide, pow_add, pow_add, pow_one]
    exact h4.trans_lt h5
  have hD0_lo : (2 : ℚ) ^ 240 < (D 0 : ℚ) := by
    have ha : a < l := by omega
    have hg := fp_gsSqQ_lower inv ha
    have hgpos := (bStar_props B inv.hdet a (by omega)).2.1
    have hpow := pow_1341_le_pow2_14 (r := a) (by omega)
    change (1 : ℚ) ≤ (1341/1000 : ℚ)^a * gsSqQ B a (by omega) at hg
    have h1 := hg.trans (mul_le_mul_of_nonneg_right hpow hgpos.le)
    have hge : (1/((2 : ℚ)^14)) ≤ gsSqQ B a (by omega) := by
      apply (div_le_iff₀ (by positivity : 0 < (2 : ℚ)^14)).2
      simpa [mul_comm] using h1
    have h2 := (hD_err_1e4 0 (by omega)).1
    simp only [Nat.add_zero] at h2
    have h3 : (9999/10000 : ℚ) * (1/(2 : ℚ)^14) ≤ (D 0 : ℚ)/(2 : ℚ)^FP_P :=
      (mul_le_mul_of_nonneg_left hge (by norm_num)).trans h2
    have h4 : (2 : ℚ)^240 / (2 : ℚ)^FP_P < (9999/10000 : ℚ) * (1/(2 : ℚ)^14) := by norm_num [FP_P]
    exact (div_lt_div_iff_of_pos_right h2P_pos).mp (h4.trans_le h3)
  have hratio : ∀ r < q, (D 0 : ℚ) / (D r : ℚ) ≤ (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D r : ℚ) := by exact_mod_cast hD_pos r hr
    rw [div_le_iff₀ hDr_Q]
    have h0 := (hD_err_1e4 0 hq1).2
    simp only [Nat.add_zero] at h0
    have hr_lo := (hD_err_1e4 r hr).1
    have hgs_rat := fp_gsSqQ_ratio inv (l := a) (j := a+r) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hgs_rat
    have h0' : (D 0 : ℚ) ≤ (10001 / 10000 : ℚ) * gsSqQ B a (by omega) * (2 : ℚ) ^ FP_P := by
      have := mul_le_mul_of_nonneg_right h0 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    have hr' : (9999 / 10000 : ℚ) * gsSqQ B (a+r) (by omega) * (2 : ℚ) ^ FP_P ≤ (D r : ℚ) := by
      have := mul_le_mul_of_nonneg_right hr_lo h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    change gsSqQ B a _ ≤ (1341 / 1000 : ℚ)^r * gsSqQ B (a+r) _ at hgs_rat
    have h1 : (10001 / 10000 : ℚ) * gsSqQ B a (by omega) * (2 : ℚ) ^ FP_P ≤
        (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r * ((9999 / 10000 : ℚ) * gsSqQ B (a+r) (by omega) * (2 : ℚ) ^ FP_P) := by
      have heq : (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r * ((9999 / 10000 : ℚ) * gsSqQ B (a+r) (by omega) * (2 : ℚ) ^ FP_P) =
          (10001 / 10000 : ℚ) * ((1341 / 1000 : ℚ) ^ r * gsSqQ B (a+r) (by omega)) * (2 : ℚ) ^ FP_P := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgs_rat (by norm_num)) h2P_pos.le
    exact h0'.trans (h1.trans (mul_le_mul_of_nonneg_left hr' (by positivity)))
  have hrem0_le_Q : (fpRem0 (D 0) : ℚ) ≤ (10011 / 10000 : ℚ) * (D 0 : ℚ) := by
    have h1 : (fpRem0 (D 0) : ℚ) ≤ (1001 / 1000 : ℚ) * (D 0 : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D 0) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D 0 : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D 0) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith
    have h2 : (1 : ℚ) ≤ (1 / 10000 : ℚ) * (D 0 : ℚ) := by
      have : (10000 : ℚ) ≤ (2 : ℚ) ^ 240 := by
        calc (10000 : ℚ) ≤ (2 : ℚ) ^ 14 := by norm_num
          _ ≤ (2 : ℚ) ^ 240 := q_pow2_le (by decide)
      linarith
    linarith
  have hrem_rat : ∀ r < q, (fpRem0 (D 0) : ℚ) / (D r : ℚ) ≤ (10015 / 10000 : ℚ) * (1341 / 1000 : ℚ) ^ r := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D r : ℚ) := by exact_mod_cast hD_pos r hr
    calc (fpRem0 (D 0) : ℚ) / (D r : ℚ)
        ≤ ((10011 / 10000 : ℚ) * (D 0 : ℚ)) / (D r : ℚ) := div_le_div_of_nonneg_right hrem0_le_Q hDr_Q.le
      _ = (10011 / 10000 : ℚ) * ((D 0 : ℚ) / (D r : ℚ)) := by ring
      _ ≤ (10011 / 10000 : ℚ) * ((10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r) :=
          mul_le_mul_of_nonneg_left (hratio r hr) (by norm_num)
      _ ≤ (10015 / 10000 : ℚ) * (1341 / 1000 : ℚ) ^ r := by
          have : (0 : ℚ) ≤ (1341 / 1000 : ℚ) ^ r := by positivity
          nlinarith
  have hU_sq : ∀ r < q, ((fpRem0 (D 0) : ℚ) + (D r : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D r : ℚ) ≤ ((2 : ℚ) ^ 8) ^ 2 := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D r : ℚ) := by exact_mod_cast hD_pos r hr
    have hDr_ge1 : (1 : ℚ) ≤ (D r : ℚ) := by exact_mod_cast (hD_pos r hr)
    have hsplit : ((fpRem0 (D 0) : ℚ) + (D r : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D r : ℚ) =
        (fpRem0 (D 0) : ℚ) / (D r : ℚ) + 1 / (2 : ℚ) ^ FP_P + 1 / (D r : ℚ) := by
      field_simp [hDr_Q.ne', h2P_pos.ne']
    rw [hsplit]
    have h1 : (fpRem0 (D 0) : ℚ) / (D r : ℚ) ≤ (10015 / 10000 : ℚ) * (2 : ℚ) ^ 14 :=
      (hrem_rat r hr).trans (mul_le_mul_of_nonneg_left (pow_1341_le_pow2_14 (by omega)) (by norm_num))
    have h2 : 1 / (2 : ℚ) ^ FP_P ≤ 1 := by
      rw [div_le_one h2P_pos]; exact one_le_pow₀ (by norm_num)
    have h3 : 1 / (D r : ℚ) ≤ 1 := (div_le_one hDr_Q).mpr hDr_ge1
    have h4 : (10015 / 10000 : ℚ) * (2 : ℚ) ^ 14 + 2 ≤ ((2 : ℚ) ^ 8) ^ 2 := by norm_num
    linarith
  exact ⟨hD_pos, hD_up, hD0_lo, hratio, hrem_rat, hU_sq⟩


/-- The arithmetic preconditions of the existing RV64 block enumerator for
    any projected block [a,b), without constructing a fictitious integer basis. -/
theorem mkArithOk32_projected {k l a b : Nat} {Bf : Fin k → Fin k → Int}
    {MUf : Nat → Nat → Int} {Df : Nat → Int}
    (hab : a+2 ≤ b) (hbk : b ≤ l) (hk32 : k ≤ 32)
    (inv : FPCholeskyInv Bf MUf Df l FP_P fpParams32.alpha)
    (hgs_le : ∀ r (hr : r < k), gsSqQ Bf r hr ≤ fpParams32.M_sq_0) :
    FPEnumArithOk MUf Df a b aBound32 := by
  have hlk : l ≤ k := inv.hi
  let q := b-a
  let D' : Nat → Int := fun r => Df (a+r)
  let MU' : Nat → Nat → Int := fun i j => MUf (a+i) (a+j)
  obtain ⟨hp, hu, hlo, hrat, hrem, hU⟩ := inv_D_bounds_block (a := a) (q := q) (by dsimp [q]; omega) hk32 (by dsimp [q]; omega) inv hgs_le
  have hm : ∀ i j, i < q → j < i → |(MU' i j : ℚ)/(2 : ℚ)^FP_P| ≤ 1502/1000-1 := by
    intro i j hi hj
    exact (prefix_mu_abs_le inv (by dsimp [q] at hi; omega : a+i < l) (by omega : a+j < a+i)).trans (by norm_num)
  have h := mkArithOk32_shifted (MUf := MU') (Df := D') (by dsimp [q]; omega) (by dsimp [q]; omega) hm hp hu hlo hrat hrem hU
  -- Translate the shifted zero-start view back to the physical block indexes.
  have hlen : 0 < b-a := by omega
  refine ⟨hlen, ?_, h.hmax_lt, h.hPW_pos, h.hPW_gap, h.hP_eq, h.hLMU_pos, h.hLMU_le_W,
    h.hLW4, h.hLW_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [q] using h.hq_le
  · intro r hr; simpa [D'] using h.hD_pos r (by dsimp [q]; omega)
  · simpa [D'] using h.hDa_mul1001_lt
  · simpa [D'] using h.hrem0_lt
  · simpa [D'] using h.hrem0_sh128_lt
  · simpa [q, D', fpRTop, fpPadRem] using h.hRtop_pos
  · intro r hr; simpa [q, D', fpRTop, fpPadRem] using h.haBound_ok r (by dsimp [q]; omega)
  · intro r hr rem hp hle; simpa [D'] using h.hq128_lt r (by dsimp [q]; omega) rem hp (by simpa [D'] using hle)
  · intro r hr x rem hrp hre
    have hh := h.htail_ok r (by dsimp [q]; omega) x rem hrp (by simpa [D', MU', q, fpTailRho, fpSj] using hre)
    simpa [D', MU', q, fpSj] using hh

#print axioms mkArithOk32_projected
end HermiteSVP.Gen
