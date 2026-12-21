import Submission.GenFPDBKZMain

/-!
# Concrete `dim-64` Fixed-Point Dual-BKZ-16 Arithmetic & `DBKZMainArith` (`FPDBKZArith64`)

Instantiates the parameter-invariant `FPParams`, `aBound16`, `fpEllipRow` memoized evaluator,
primal & dual `FPEnumArithOk`, `DualSetupArithOk`, exact triangular prefix-inversion dual
coordinate bound (`|z_u| < 256`, `BuD = 9`), and `DBKZMainArith` for track `dim-64`
(`FP_N = 64`, `DBKZ_K = 16`, `DBKZ_L_EXP = 20`, `FP_P = 384`, `FP_L_B = 2`, `FP_L_BTMP = 5`,
`FP_L_MU = 7`, `FP_L_W = 14`, `alpha = 1341 / 1000`, `M_sq_0 = 2^160`, `S1 = 2^84`, `η = 1 / 10000`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open HermiteSVP.FP HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ

-- =====================================================================
-- 1. Elementary Power Bounds & Concrete `dim-64` LLL Parameters (`fpParams64`)
-- =====================================================================

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem int_pow2_lt {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b :=
  pow_lt_pow_right₀ (by decide) h

private theorem rat_cast_pow2 (n : Nat) : (((2 : ℚ) ^ n : ℚ) : ℝ) = (2 : ℝ) ^ n := by
  push_cast; rfl

private theorem pow_48_25_64 : (48 / 25 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 61 := by
  have h16 : (48 / 25 : ℚ) ^ 16 ≤ 34172 := by norm_num
  have h64 : (48 / 25 : ℚ) ^ 64 ≤ (34172 : ℚ) ^ 4 := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h16 4
  exact h64.trans (by norm_num)

private theorem pow_10_64 : (10 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 214 := by
  have h16 : (10 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 53 * (112 / 100) := by norm_num
  have h32 : (10 : ℚ) ^ 32 ≤ (2 : ℚ) ^ 107 := by
    rw [show (32 : Nat) = 16 * 2 by decide, pow_mul]
    have hsq := pow_le_pow_left₀ (by positivity) h16 2
    have hmul : ((2 : ℚ) ^ 53 * (112 / 100)) ^ 2 ≤ (2 : ℚ) ^ 107 := by
      rw [mul_pow, ← pow_mul, show (107 : Nat) = 53 * 2 + 1 by decide, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    exact hsq.trans hmul
  rw [show (64 : Nat) = 32 * 2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h32 2).trans_eq (by rw [← pow_mul])

private theorem pow_1341_16 : (1341 / 1000 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 7 := by norm_num

private theorem pow_1341_le_pow2_7 {r : Nat} (hr : r ≤ 16) : (1341 / 1000 : ℚ) ^ r ≤ (2 : ℚ) ^ 7 :=
  (pow_le_pow_right₀ (by norm_num) hr).trans pow_1341_16

private theorem pow_1341_le_pow2_28 {r : Nat} (hr : r ≤ 64) : (1341 / 1000 : ℚ) ^ r ≤ (2 : ℚ) ^ 28 := by
  have h64 : (1341 / 1000 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 28 := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) pow_1341_16 4).trans_eq (by rw [← pow_mul])
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h64

private theorem pow_1502_le_pow2_10 {r : Nat} (hr : r ≤ 16) : (1502 / 1000 : ℚ) ^ r ≤ (2 : ℚ) ^ 10 := by
  have h16 : (1502 / 1000 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 10 := by norm_num
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h16

private theorem pow_8_5_le_pow2_11_R {r : Nat} (hr : r ≤ 16) : (8 / 5 : ℝ) ^ r ≤ (2 : ℝ) ^ 11 := by
  have h16 : (8 / 5 : ℝ) ^ 16 ≤ (2 : ℝ) ^ 11 := by norm_num
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h16

private theorem pow_half_999_693 : 2 * 999 ^ 693 < 1000 ^ 693 := by
  have h1 : (999 / 1000 : ℚ) ^ 63 ≤ 93892 / 100000 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 11
  have h3 : (2 : ℚ) * (93892 / 100000 : ℚ) ^ 11 < 1 := by norm_num
  have h4 : (2 : ℚ) * (999 / 1000 : ℚ) ^ 693 < 1 := by
    have heq : (999 / 1000 : ℚ) ^ 693 = ((999 / 1000 : ℚ) ^ 63) ^ 11 := by rw [← pow_mul]
    rw [heq]; linarith
  rw [div_pow] at h4
  have hden : (0 : ℚ) < (1000 : ℚ) ^ 693 := by positivity
  have h5 : (2 : ℚ) * (999 : ℚ) ^ 693 < (1000 : ℚ) ^ 693 := by
    rwa [mul_div_assoc', div_lt_one hden] at h4
  exact_mod_cast h5

def fpParams64 : FPParams where
  alpha := 1341 / 1000
  M_sq_0 := (2 : ℚ) ^ 160
  S1_nat := 2 ^ 84
  d_swap_num := 999
  d_swap_den := 1000
  e_half := 693
  hP_eq := by decide
  hP_words_pos := by decide
  hLB_pos := by decide
  hLB_lt_Btmp := by decide
  hLBtmp_le_W := by decide
  h11Btmp_le_4W := by decide
  hLMU_le_W := by decide
  hP_lt_LMU := by decide
  hP_lt_W := by decide
  h2LB1_le_W := by decide
  hN_lt := by decide
  hW_lt := by decide
  hdelta_den_pos := by decide
  hdelta_le := by decide
  halpha_ge := by norm_num
  halpha_le := by norm_num
  hM_pos := by positivity
  hS1_pos := Nat.one_le_pow _ _ (by decide)
  hM_S1 := by
    change (1 + (64 : ℚ)) * (2 : ℚ) ^ 160 ≤ ((2 ^ 84 : Nat) : ℚ) ^ 2
    push_cast
    calc (1 + (64 : ℚ)) * (2 : ℚ) ^ 160
        ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 160 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 167 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 168 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 84) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (8 : ℚ) ^ 64 * 10000 ≤ (2 : ℚ) ^ 384
    calc (8 : ℚ) ^ 64 * 10000
        = ((2 : ℚ) ^ 3) ^ 64 * 10000 := by norm_num
      _ = (2 : ℚ) ^ 192 * 10000 := by rw [← pow_mul]
      _ ≤ (2 : ℚ) ^ 192 * (2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 206 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 384 := q_pow2_le (by decide)
  hP_unred := by
    change 7000 * (10 : ℚ) ^ 64 * ((2 ^ 84 : Nat) : ℚ) ≤ (2 : ℚ) ^ 384
    push_cast
    calc 7000 * (10 : ℚ) ^ 64 * (2 : ℚ) ^ 84
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 214 * (2 : ℚ) ^ 84 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_10_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 311 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 384 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_999_693
  hS1_fit_B := by
    dsimp only [FP_L_B]
    rw [show 64 * 2 - 1 = 127 by decide]
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 84 < 127))
  hGram_fit_sum := by
    have hnat : 64 * (2 ^ 84) ^ 2 < 2 ^ 319 := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 64 := rfl
    have he : 64 * (2 * FP_L_B + 1) - 1 = 319 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hGram_fit_shift := by
    have hnat : 64 * (2 ^ 84) ^ 2 < 2 ^ 511 := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 64 := rfl
    have he : 64 * (FP_L_W - FP_P_WORDS) - 1 = 511 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hChol_R_fit := by
    change (4 * (64 : ℚ) + 2) * ((2 ^ 84 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 895
    push_cast
    calc (4 * (64 : ℚ) + 2) * ((2 : ℚ) ^ 84) ^ 2 * (2 : ℚ) ^ 384
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 168 * (2 : ℚ) ^ 384 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 561 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 84 : Nat) : ℚ) < (2 : ℚ) ^ 319
    push_cast
    calc 3 * (48 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 84
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 84 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 147 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 319 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 6 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 84 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 319
    push_cast
    calc 6 * (48 / 25 : ℚ) ^ 64 * ((2 : ℚ) ^ 84) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 168 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 232 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 319 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 84 : Nat) : ℚ) * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 895
    push_cast
    calc 3 * (48 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 84 * (2 : ℚ) ^ 384
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 84 * (2 : ℚ) ^ 384 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 531 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 84 : Nat) : ℚ) * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 895
    push_cast
    calc 6 * (48 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 84 * (2 : ℚ) ^ 384
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 84 * (2 : ℚ) ^ 384 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 532 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 447
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (64 : ℚ) + 2) * ((2 ^ 84 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 384 * (1000 : ℚ) < (2 : ℚ) ^ 895
    push_cast
    calc (4 * (64 : ℚ) + 2) * ((2 : ℚ) ^ 84) ^ 2 * (2 : ℚ) ^ 384 * (1000 : ℚ)
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 168 * (2 : ℚ) ^ 384 * (2 : ℚ) ^ 10 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 571 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)

-- =====================================================================
-- 2. Block-16 `aBound16` Profile & Memoized `fpEllipRow` Evaluator
-- =====================================================================

def aBound16List : List Nat :=
  [1001, 1159, 1343, 1555, 1800, 2084, 2414, 2795,
   3237, 3748, 4340, 5026, 5820, 6740, 7805, 9038]

def aBound16 (r : Nat) : Nat := aBound16List.getD r 0

private theorem aBound16_sq_ok :
    ∀ r ∈ Finset.range 16, 10015 * 100 * 1341 ^ r ≤ (aBound16 r) ^ 2 * 1000 ^ r := by
  decide

def fpEllipRowStep (aBound : Nat → Nat) (fresh _tryLeaf tryInt tryFail tailUp j : Nat) (prev : List Nat) : List Nat :=
  List.ofFn fun (m : Fin (j + 3)) =>
    let base :=
      if m.val = 0 then fresh + tailUp + 5 * tryFail
      else if m.val = 1 then natCdiv (2 * aBound (j + 1) * tryFail) 1000
      else 0
    let cPrev (t : Nat) : Nat := prev.getD t 0 + if t = 0 then tryInt else 0
    let term0 := if m.val < j + 2 then cPrev m.val else 0
    let term1 := if 1 ≤ m.val ∧ m.val - 1 < j + 2 then
      natCdiv (2 * aBound (j + 1) * wallisNum (m.val - 1) * cPrev (m.val - 1)) (1000 * wallisDen (m.val - 1))
    else 0
    base + term0 + term1

def fpEllipRow (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp : Nat) : Nat → List Nat
  | 0 => [fresh + tailUp + 5 * tryLeaf, natCdiv (2 * aBound 0 * tryLeaf) 1000]
  | j + 1 => fpEllipRowStep aBound fresh tryLeaf tryInt tryFail tailUp j
      (fpEllipRow aBound fresh tryLeaf tryInt tryFail tailUp j)

private theorem getD_ofFn {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (m : Nat) (hm : m < n) (d : α) :
    (List.ofFn f).getD m d = f ⟨m, hm⟩ := by
  simp [List.getD, hm]

private theorem fpEllipCoeff_eq_row (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp : Nat) :
    ∀ (j m : Nat), m < j + 2 →
      fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp j m =
      (fpEllipRow aBound fresh tryLeaf tryInt tryFail tailUp j).getD m 0 := by
  intro j
  induction j with
  | zero => intro m hm; interval_cases m <;> rfl
  | succ j ih =>
    intro m hm
    rw [fpEllipRow, fpEllipRowStep, getD_ofFn _ m hm]
    simp only [fpEllipCoeff]
    congr 1
    · congr 1
      by_cases hlt : m < j + 2
      · simp only [hlt, ite_true, ih m hlt]
      · simp only [hlt, ite_false]
    · by_cases h1 : 1 ≤ m ∧ m - 1 < j + 2
      · simp only [h1, ih (m - 1) h1.2]
      · simp only [h1, ite_false]

private theorem sum_range_getD_eq_list_sum (l : List Nat) :
    ∑ m ∈ Finset.range l.length, l.getD m 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    congr 1

theorem fpEllipTotal_eq_row_sum (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp j : Nat) :
    fpEllipTotal aBound fresh tryLeaf tryInt tryFail tailUp j =
      (fpEllipRow aBound fresh tryLeaf tryInt tryFail tailUp j).sum := by
  unfold fpEllipTotal
  let r := fpEllipRow aBound fresh tryLeaf tryInt tryFail tailUp j
  have hlen : r.length = j + 2 := by
    cases j with
    | zero => rfl
    | succ j' => simp [r, fpEllipRow, fpEllipRowStep]
  have hcongr : ∑ m ∈ Finset.range (j + 2),
      fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp j m =
      ∑ m ∈ Finset.range r.length, r.getD m 0 := by
    rw [hlen]
    exact Finset.sum_congr rfl fun m hm =>
      fpEllipCoeff_eq_row aBound fresh tryLeaf tryInt tryFail tailUp j m (Finset.mem_range.mp hm)
  rw [hcongr]
  exact sum_range_getD_eq_list_sum r

-- =====================================================================
-- 3. Universal Hadamard Potential & LLL GS/Row Bounds (`dim-64`)
-- =====================================================================

private theorem finset_prod_le_prod_q {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a t)).trans (h1 a (Finset.mem_insert_self a t)))

theorem hadamard_lllPhi_bound64 {k : Nat} (R : Fin k → Fin k → Int)
    (hdet : (Matrix.of R).det ≠ 0) (hk2 : 2 ≤ k)
    (hrows : ∀ r (hr : r < k), rowSqQ R r hr ≤ fpParams64.M_sq_0) :
    (fpParams64.d_swap_num : Int) ^ (fpParams64.e_half * (160 * (k * (k - 1) / 2))) * lllPhi (gramMat R) <
      (fpParams64.d_swap_den : Int) ^ (fpParams64.e_half * (160 * (k * (k - 1) / 2))) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat R) m : ℚ) ≤ ((2 : ℚ) ^ 160) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ R hdet hm]
    have hprod : ∏ j : Fin m, gsSqQ R j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 160 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props R hdet j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum R hdet (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ R j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ R l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props R hdet l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ R j.val (by omega) ≤ rowSqQ R j.val (by omega)).trans (hrows j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat R) : ℚ) ≤ (2 : ℚ) ^ (160 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat R) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 160) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos R hdet (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  have hphiI : lllPhi (gramMat R) ≤ (2 : Int) ^ (160 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := 160 * (k * (k - 1) / 2)
  have hE_pos : 1 ≤ E := by
    have htri : 1 ≤ k * (k - 1) / 2 := by
      have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
      omega
    dsimp only [E]; omega
  have hstep : (2 : Int) * (fpParams64.d_swap_num : Int) ^ fpParams64.e_half <
      (fpParams64.d_swap_den : Int) ^ fpParams64.e_half := by exact_mod_cast fpParams64.hpow_half
  have hpow_lt : ((2 : Int) * (fpParams64.d_swap_num : Int) ^ fpParams64.e_half) ^ E <
      ((fpParams64.d_swap_den : Int) ^ fpParams64.e_half) ^ E :=
    pow_lt_pow_left₀ hstep (by positivity) (by omega)
  have hL : (fpParams64.d_swap_num : Int) ^ (fpParams64.e_half * E) * (2 : Int) ^ E =
      ((2 : Int) * (fpParams64.d_swap_num : Int) ^ fpParams64.e_half) ^ E := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have hR : (fpParams64.d_swap_den : Int) ^ (fpParams64.e_half * E) =
      ((fpParams64.d_swap_den : Int) ^ fpParams64.e_half) ^ E := by rw [← pow_mul]
  have hmul : (fpParams64.d_swap_num : Int) ^ (fpParams64.e_half * E) * lllPhi (gramMat R) ≤
      (fpParams64.d_swap_num : Int) ^ (fpParams64.e_half * E) * (2 : Int) ^ E :=
    mul_le_mul_of_nonneg_left hphiI (by positivity)
  rw [hR]; linarith

private theorem lll_bounds64 {k : Nat} {R B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams64.alpha) :
    (∀ r (hr : r < k), gsSqQ R r hr ≤ (2 : ℚ) ^ 98) ∧
    (∀ r (hr : r < k), (1 : ℚ) / (2 : ℚ) ^ 28 ≤ gsSqQ R r hr) ∧
    (∀ r (hr : r < k), rowSqQ R r hr ≤ (2 : ℚ) ^ 105) ∧
    (∀ r < k, rowMax k (fromFinRow k R) r ≤ 2 ^ 53) ∧
    (∀ r (hr : r < k), (999999 / 1000000 : ℚ) * gsSqQ R r hr ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (1000001 / 1000000 : ℚ) * gsSqQ R r hr) ∧
    (∀ r < k, 0 < D r ∧ (2 : ℚ) ^ 355 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 483) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hlll := lll_gsSqQ_and_rowSqQ_le_init (by omega) hdet0 hlat hrows0 (by positivity) inv
  have ha_pow : fpParams64.alpha ^ (k - 1) ≤ (2 : ℚ) ^ 28 := pow_1341_le_pow2_28 (by omega)
  have hM_gs : ∀ r (hr : r < k), gsSqQ R r hr ≤ (2 : ℚ) ^ 98 := fun r hr =>
    (hlll.2.1 r hr).trans ((mul_le_mul_of_nonneg_right ha_pow (by positivity)).trans_eq (by rw [← pow_add]))
  have hm_gs : ∀ r (hr : r < k), (1 : ℚ) / (2 : ℚ) ^ 28 ≤ gsSqQ R r hr := fun r hr => by
    have hlow := fp_gsSqQ_lower inv hr
    have hpow : fpParams64.alpha ^ r ≤ (2 : ℚ) ^ 28 := pow_1341_le_pow2_28 (by omega)
    have hgs_pos := (bStar_props R inv.hdet r hr).2.1
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℚ) ≤ fpParams64.alpha ^ r * gsSqQ R r hr := hlow
      _ ≤ (2 : ℚ) ^ 28 * gsSqQ R r hr := mul_le_mul_of_nonneg_right hpow hgs_pos.le
      _ = gsSqQ R r hr * (2 : ℚ) ^ 28 := mul_comm _ _
  have hrow_le : ∀ r (hr : r < k), rowSqQ R r hr ≤ (2 : ℚ) ^ 105 := fun r hr => by
    have h1 := hlll.2.2 r hr
    have hk_le : (1 + (k : ℚ)) ≤ (2 : ℚ) ^ 7 := by
      have : (k : ℚ) ≤ 64 := by exact_mod_cast hk64
      linarith [show (65 : ℚ) ≤ (2 : ℚ) ^ 7 by norm_num]
    calc rowSqQ R r hr ≤ (1 + (k : ℚ)) * (fpParams64.alpha ^ (k - 1) * (2 : ℚ) ^ 70) := h1
      _ ≤ (2 : ℚ) ^ 7 * ((2 : ℚ) ^ 28 * (2 : ℚ) ^ 70) :=
          mul_le_mul hk_le (mul_le_mul_of_nonneg_right ha_pow (by positivity))
            (mul_nonneg (pow_nonneg (by unfold fpParams64; norm_num) _) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 105 := by rw [← pow_add, ← pow_add]
  have hrmax : ∀ r (hr : r < k), rowMax k (fromFinRow k R) r ≤ 2 ^ 53 := fun r hr => by
    unfold rowMax
    refine Finset.sup_le fun c hc => ?_
    have hck := Finset.mem_range.mp hc
    simp only [fromFinRow, hr, hck, and_self, dite_true]
    have hsq : (R ⟨r, hr⟩ ⟨c, hck⟩ : ℚ) ^ 2 ≤ rowSqQ R r hr := by
      rw [rowSqQ_eq_sum]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (R ⟨r, hr⟩ j : ℚ)) (Finset.mem_univ (⟨c, hck⟩ : Fin k))
    have hle : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 ≤ ((2 ^ 53 : Nat) : ℚ) ^ 2 := by
      have h1 : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 = (R ⟨r, hr⟩ ⟨c, hck⟩ : ℚ) ^ 2 := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
      rw [h1]
      have hrhs : (2 : ℚ) ^ 105 ≤ ((2 ^ 53 : Nat) : ℚ) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]; exact q_pow2_le (by decide)
      exact (hsq.trans (hrow_le r hr)).trans hrhs
    have hq : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ≤ ((2 ^ 53 : Nat) : ℚ) := by
      nlinarith [show (0 : ℚ) ≤ ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) by positivity,
                 show (0 : ℚ) ≤ ((2 ^ 53 : Nat) : ℚ) by positivity]
    exact_mod_cast hq
  have hD_err : ∀ r (hr : r < k), (999999 / 1000000 : ℚ) * gsSqQ R r hr ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (1000001 / 1000000 : ℚ) * gsSqQ R r hr := fun r hr => by
    have he := inv.hD_err r hr
    have hgs_pos := (bStar_props R inv.hdet r hr).2.1
    have h8 : (8 : ℚ) ^ r / (2 : ℚ) ^ FP_P ≤ 1 / 1000000 := by
      rw [div_le_div_iff₀ h2P_pos (by norm_num)]
      calc (8 : ℚ) ^ r * 1000000 ≤ (8 : ℚ) ^ 64 * (2 : ℚ) ^ 20 :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num) (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 212 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℚ) ^ 384 := q_pow2_le (by decide)
        _ = 1 * (2 : ℚ) ^ FP_P := by rw [one_mul]; rfl
    have hab := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right h8 hgs_pos.le))
    exact ⟨by linarith, by linarith⟩
  have hD_rng : ∀ r < k, 0 < D r ∧ (2 : ℚ) ^ 355 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 483 := fun r hr => by
    have hpos := (fp_D_pos inv hr).2
    have hlo1 := (hD_err r hr).1
    have hhi1 := (hD_err r hr).2
    have hlo : (2 : ℚ) ^ 355 < (D r : ℚ) := by
      have h1 : (999999 / 1000000 : ℚ) * (1 / (2 : ℚ) ^ 28) ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P :=
        (mul_le_mul_of_nonneg_left (hm_gs r hr) (by norm_num)).trans hlo1
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (2 : ℚ) ^ 355 < (999999 / 1000000 : ℚ) * (1 / (2 : ℚ) ^ 28) * (2 : ℚ) ^ FP_P := by
        change (2 : ℚ) ^ 355 < (999999 / 1000000 : ℚ) * (1 / (2 : ℚ) ^ 28) * (2 : ℚ) ^ 384
        rw [show (384 : Nat) = 28 + 1 + 355 by decide, pow_add, pow_add, pow_one]
        have h28 : (0 : ℚ) < (2 : ℚ) ^ 28 := by positivity
        have h355 : (0 : ℚ) < (2 : ℚ) ^ 355 := by positivity
        have hcancel : (1 / (2 : ℚ) ^ 28) * ((2 : ℚ) ^ 28 * 2 * (2 : ℚ) ^ 355) = 2 * (2 : ℚ) ^ 355 := by
          field_simp [h28.ne']
        rw [mul_assoc, hcancel]
        calc (2 : ℚ) ^ 355 = 1 * (2 : ℚ) ^ 355 := (one_mul _).symm
          _ < ((999999 / 1000000 : ℚ) * 2) * (2 : ℚ) ^ 355 :=
              mul_lt_mul_of_pos_right (by norm_num) h355
          _ = (999999 / 1000000 : ℚ) * (2 * (2 : ℚ) ^ 355) := mul_assoc _ _ _
      exact h3.trans_le h2
    have hhi : (D r : ℚ) < (2 : ℚ) ^ 483 := by
      have h1 : (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (1000001 / 1000000 : ℚ) * (2 : ℚ) ^ 98 :=
        hhi1.trans (mul_le_mul_of_nonneg_left (hM_gs r hr) (by norm_num))
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (1000001 / 1000000 : ℚ) * (2 : ℚ) ^ 98 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 483 := by
        change (1000001 / 1000000 : ℚ) * (2 : ℚ) ^ 98 * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 483
        rw [show (483 : Nat) = 1 + 98 + 384 by decide, pow_add, pow_add, pow_one]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ 98 * (2 : ℚ) ^ 384 := by positivity
        calc (1000001 / 1000000 : ℚ) * (2 : ℚ) ^ 98 * (2 : ℚ) ^ 384
            = (1000001 / 1000000 : ℚ) * ((2 : ℚ) ^ 98 * (2 : ℚ) ^ 384) := mul_assoc _ _ _
          _ < 2 * ((2 : ℚ) ^ 98 * (2 : ℚ) ^ 384) := mul_lt_mul_of_pos_right (by norm_num) hpos
          _ = 2 * (2 : ℚ) ^ 98 * (2 : ℚ) ^ 384 := (mul_assoc _ _ _).symm
      exact h2.trans_lt h3
    exact ⟨hpos, hlo, hhi⟩
  exact ⟨hM_gs, hm_gs, hrow_le, hrmax, hD_err, hD_rng⟩

-- =====================================================================
-- 4. Shared Block-16 `fpRTop`, `fpQ128`, `TryArithBounds`, & Dual Prefix Inversion
-- =====================================================================

private theorem int_lt_pow2_of_rat_lt {x : Int} {e : Nat} (h : (x : ℚ) < (2 : ℚ) ^ e) : x < (2 : Int) ^ e := by
  have : (x : ℚ) < (((2 : Int) ^ e : Int) : ℚ) := by simpa using h
  exact_mod_cast this

private theorem int_abs_lt_pow2_of_rat_lt {x : Int} {e : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ e) : |x| < (2 : Int) ^ e := by
  have : (|x| : ℚ) < (((2 : Int) ^ e : Int) : ℚ) := by simpa only [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using h
  exact_mod_cast this

private theorem mul_self_lt_of_abs_lt {u b : Int} (h : |u| < b) : u * u < b * b := by
  have hab := abs_lt.mp h; nlinarith

private theorem pow2_add_lt_pow2_succ {a b : Nat} (h : a < b) :
    (2 : Int) ^ a + (2 : Int) ^ b < (2 : Int) ^ (b + 1) := by
  have hlt : (2 : Int) ^ a < (2 : Int) ^ b := pow_lt_pow_right₀ (by decide) h
  have hsum : (2 : Int) ^ b + (2 : Int) ^ b = (2 : Int) ^ (b + 1) := by rw [← two_mul, ← pow_succ']
  rw [← hsum]; exact add_lt_add_of_lt_of_le hlt le_rfl

private theorem mk_fpRTop_pos {P : Nat} {D : Nat → Int} {a q : Nat} (hq1 : 1 ≤ q)
    (hD_pos : ∀ j < q, 0 < D (a + j)) : 0 < fpRTop P D a q := by
  unfold fpRTop fpPadRem
  have hDa_pos : 0 < D a := by simpa using hD_pos 0 hq1
  have h1 : (0 : ℝ) < (fpRem0 (D a) : ℝ) := (Int.cast_pos (R := ℝ)).mpr (lt_trans hDa_pos (fpRem0_gt hDa_pos))
  have h2 : 0 ≤ ∑ j ∈ Finset.range q, fpDelta P (D (a + j)) := Finset.sum_nonneg fun j hj => by
    unfold fpDelta
    have hDj : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD_pos j (Finset.mem_range.mp hj)
    exact add_nonneg (div_nonneg hDj.le (pow_nonneg (by norm_num) P)) zero_le_one
  linarith only [h1, h2]

/-- Shared `fpRTop` & `aBound16` proof for any block `D[a .. a+q)` (`1 ≤ q ≤ 16`) with
`2^355 < D(a)`, `D(a+j) < 2^512`, and `D(a) / D(a+r) ≤ (10001 / 9999) * (1341 / 1000)^r`. -/
private theorem block16_rtop_and_abound {D : Nat → Int} {a q : Nat}
    (hq1 : 1 ≤ q) (hq16 : q ≤ 16)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hDa_lo : (2 : ℚ) ^ 355 < (D a : ℚ))
    (hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 512)
    (hratio : ∀ j < q, (D a : ℚ) / (D (a + j) : ℚ) ≤ (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ j) :
    0 < fpRTop FP_P D a q ∧
    (∀ r < q, Real.sqrt (fpRTop FP_P D a q / (D (a + r) : ℝ)) ≤ (aBound16 r : ℝ) / 1000) ∧
    (∀ r < q, (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) ≤ (10015 / 10000 : ℚ) * (1341 / 1000 : ℚ) ^ r) ∧
    (∀ r < q, ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) ≤ ((2 : ℚ) ^ 4) ^ 2) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hDa_pos : 0 < D a := by simpa using hD_pos 0 hq1
  have hrem0_Q : (fpRem0 (D a) : ℚ) ≤ (10011 / 10000 : ℚ) * (D a : ℚ) := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith
    have h10k : (10000 : ℚ) < (D a : ℚ) :=
      (lt_of_lt_of_le (by norm_num : (10000 : ℚ) < (2 : ℚ) ^ 14) (q_pow2_le (by decide : 14 ≤ 355))).trans hDa_lo
    linarith only [h1, h10k]
  have hRtop_pos : 0 < fpRTop FP_P D a q := by
    unfold fpRTop fpPadRem
    have h1 : (0 : ℝ) < (fpRem0 (D a) : ℝ) := (Int.cast_pos (R := ℝ)).mpr (lt_trans hDa_pos (fpRem0_gt hDa_pos))
    have h2 : 0 ≤ ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) := Finset.sum_nonneg fun j hj => by
      unfold fpDelta
      have hDj : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD_pos j (Finset.mem_range.mp hj)
      have h2P_nn : (0 : ℝ) ≤ (2 : ℝ) ^ FP_P := by
        rw [← rat_cast_pow2 FP_P]; exact Rat.cast_nonneg.mpr (by positivity)
      exact add_nonneg (div_nonneg hDj.le h2P_nn) zero_le_one
    linarith only [h1, h2]
  have hRtop_le : fpRTop FP_P D a q ≤ (10012 / 10000 : ℝ) * (D a : ℝ) := by
    unfold fpRTop fpPadRem
    have hsum_le : ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 133 : ℚ) : ℝ) := by
      have hterm : ∀ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 129 : ℚ) : ℝ) := fun j hj => by
        unfold fpDelta
        have hdivQ : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P + 1 ≤ (2 : ℚ) ^ 129 := by
          have hdiv : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 128 := by
            rw [div_lt_iff₀ h2P_pos]
            have hpow : (2 : ℚ) ^ 128 * (2 : ℚ) ^ FP_P = (2 : ℚ) ^ 512 := by
              change (2 : ℚ) ^ 128 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 512; rw [← pow_add]
            rw [hpow]; exact hD_up j (Finset.mem_range.mp hj)
          have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 128 := one_le_pow₀ (by norm_num)
          have h129 : (2 : ℚ) ^ 128 + (2 : ℚ) ^ 128 = (2 : ℚ) ^ 129 := by rw [← two_mul, ← pow_succ']
          linarith only [hdiv, h1, h129]
        have h' := Rat.cast_le (K := ℝ).mpr hdivQ
        rwa [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, rat_cast_pow2, Rat.cast_one] at h'
      have hq16_Q : (q : ℚ) * (2 : ℚ) ^ 129 ≤ (2 : ℚ) ^ 133 := by
        have hqQ : (q : ℚ) ≤ (2 : ℚ) ^ 4 := by exact_mod_cast hq16
        calc (q : ℚ) * (2 : ℚ) ^ 129 ≤ (2 : ℚ) ^ 4 * (2 : ℚ) ^ 129 :=
              mul_le_mul_of_nonneg_right hqQ (by positivity)
          _ = (2 : ℚ) ^ 133 := by rw [← pow_add]
      calc ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))
          ≤ ∑ _j ∈ Finset.range q, (((2 : ℚ) ^ 129 : ℚ) : ℝ) := Finset.sum_le_sum hterm
        _ = (q : ℝ) * (((2 : ℚ) ^ 129 : ℚ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (((2 : ℚ) ^ 133 : ℚ) : ℝ) := by
            have h' := Rat.cast_le (K := ℝ).mpr hq16_Q
            rwa [Rat.cast_mul, Rat.cast_natCast] at h'
    have hrem0_R : (fpRem0 (D a) : ℝ) ≤ (10011 / 10000 : ℝ) * (D a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hrem0_Q
      rwa [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_intCast] at h'
    have hpad_Q : (2 : ℚ) ^ 133 ≤ (1 / 10000 : ℚ) * (D a : ℚ) := by
      have h1 : (2 : ℚ) ^ 133 * 10000 ≤ (2 : ℚ) ^ 355 :=
        calc (2 : ℚ) ^ 133 * 10000 ≤ (2 : ℚ) ^ 133 * (2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ = (2 : ℚ) ^ 147 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 355 := q_pow2_le (by decide)
      have h2 : (2 : ℚ) ^ 133 * 10000 < (D a : ℚ) := h1.trans_lt hDa_lo
      linarith only [h2]
    have hpad_R : (((2 : ℚ) ^ 133 : ℚ) : ℝ) ≤ (1 / 10000 : ℝ) * (D a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hpad_Q
      rwa [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at h'
    calc (fpRem0 (D a) : ℝ) + ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))
        ≤ (10011 / 10000 : ℝ) * (D a : ℝ) + (1 / 10000 : ℝ) * (D a : ℝ) :=
          add_le_add hrem0_R (hsum_le.trans hpad_R)
      _ = (10012 / 10000 : ℝ) * (D a : ℝ) := by ring
  have hrem_rat : ∀ r < q, (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) ≤ (10015 / 10000 : ℚ) * (1341 / 1000 : ℚ) ^ r := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    calc (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ)
        ≤ ((10011 / 10000 : ℚ) * (D a : ℚ)) / (D (a + r) : ℚ) := div_le_div_of_nonneg_right hrem0_Q hDr_Q.le
      _ = (10011 / 10000 : ℚ) * ((D a : ℚ) / (D (a + r) : ℚ)) := by ring
      _ ≤ (10011 / 10000 : ℚ) * ((10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r) :=
          mul_le_mul_of_nonneg_left (hratio r hr) (by norm_num)
      _ ≤ (10015 / 10000 : ℚ) * (1341 / 1000 : ℚ) ^ r := by
          have : (0 : ℚ) ≤ (1341 / 1000 : ℚ) ^ r := by positivity
          nlinarith
  have habound : ∀ r < q, Real.sqrt (fpRTop FP_P D a q / (D (a + r) : ℝ)) ≤ (aBound16 r : ℝ) / 1000 := fun r hr => by
    have hDr_R : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hr
    rw [Real.sqrt_le_left (by positivity)]
    have hrat_R : (D a : ℝ) / (D (a + r) : ℝ) ≤ (10001 / 9999 : ℝ) * (1341 / 1000 : ℝ) ^ r := by
      have h' := Rat.cast_le (K := ℝ).mpr (hratio r hr)
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using h'
    have h1 : fpRTop FP_P D a q / (D (a + r) : ℝ) ≤ (10015 / 10000 : ℝ) * (1341 / 1000 : ℝ) ^ r := by
      calc fpRTop FP_P D a q / (D (a + r) : ℝ)
          ≤ ((10012 / 10000 : ℝ) * (D a : ℝ)) / (D (a + r) : ℝ) := div_le_div_of_nonneg_right hRtop_le hDr_R.le
        _ = (10012 / 10000 : ℝ) * ((D a : ℝ) / (D (a + r) : ℝ)) := by ring
        _ ≤ (10012 / 10000 : ℝ) * ((10001 / 9999 : ℝ) * (1341 / 1000 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hrat_R (by norm_num)
        _ ≤ (10015 / 10000 : ℝ) * (1341 / 1000 : ℝ) ^ r := by
            have : (0 : ℝ) ≤ (1341 / 1000 : ℝ) ^ r := by positivity
            nlinarith
    have hsq := aBound16_sq_ok r (Finset.mem_range.mpr (by omega))
    have hsq_R : (10015 : ℝ) * 100 * (1341 : ℝ) ^ r ≤ ((aBound16 r : ℝ)) ^ 2 * (1000 : ℝ) ^ r := by
      exact_mod_cast hsq
    have h2 : (10015 / 10000 : ℝ) * (1341 / 1000 : ℝ) ^ r ≤ ((aBound16 r : ℝ) / 1000) ^ 2 := by
      rw [div_pow, div_pow, ← mul_div_mul_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hsq_R]
    exact h1.trans h2
  have hU_sq : ∀ r < q, ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) ≤ ((2 : ℚ) ^ 4) ^ 2 := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hDr_ge1 : (1 : ℚ) ≤ (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hsplit : ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) =
        (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) + 1 / (2 : ℚ) ^ FP_P + 1 / (D (a + r) : ℚ) := by
      field_simp [hDr_Q.ne', h2P_pos.ne']
    rw [hsplit]
    have h1 : (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) ≤ (10015 / 10000 : ℚ) * (2 : ℚ) ^ 7 :=
      (hrem_rat r hr).trans (mul_le_mul_of_nonneg_left (pow_1341_le_pow2_7 (by omega)) (by norm_num))
    have h2 : 1 / (2 : ℚ) ^ FP_P ≤ 1 := (div_le_one h2P_pos).mpr (one_le_pow₀ (by norm_num))
    have h3 : 1 / (D (a + r) : ℚ) ≤ 1 := (div_le_one hDr_Q).mpr hDr_ge1
    have h4 : (10015 / 10000 : ℚ) * (2 : ℚ) ^ 7 + 2 ≤ ((2 : ℚ) ^ 4) ^ 2 := by norm_num
    linarith
  exact ⟨hRtop_pos, habound, hrem_rat, hU_sq⟩

private theorem block16_q128 {D : Nat → Int} {a q r : Nat} {rem : Int}
    (hr : r < q) (hq16 : q ≤ 16)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hrem_rat : ∀ j < q, (fpRem0 (D a) : ℚ) / (D (a + j) : ℚ) ≤ (10015 / 10000 : ℚ) * (1341 / 1000 : ℚ) ^ j)
    (hrem_pos : 0 < rem) (hrem_le : rem ≤ fpRem0 (D a)) :
    fpQ128 rem (D (a + r)) < 2 ^ 137 ∧ fpRad64 rem (D (a + r)) < (2 : Int) ^ 70 := by
  have hDr_pos := hD_pos r hr
  have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hDr_pos
  have hrem_div : (rem : ℚ) / (D (a + r) : ℚ) < (2 : ℚ) ^ 8 := by
    have h1 : (rem : ℚ) / (D (a + r) : ℚ) ≤ (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hrem_le) hDr_Q.le
    have h2 := (hrem_rat r hr).trans (mul_le_mul_of_nonneg_left (pow_1341_le_pow2_7 (by omega)) (by norm_num))
    have h3 : (10015 / 10000 : ℚ) * (2 : ℚ) ^ 7 < (2 : ℚ) ^ 8 := by norm_num
    linarith
  have hq_lt137 : fpQ128 rem (D (a + r)) < 2 ^ 137 := by
    unfold fpQ128
    have hmul : (rem * (2 : Int) ^ 128) / D (a + r) < (2 : Int) ^ 136 := by
      have hdiv_le : (((rem * (2 : Int) ^ 128) / D (a + r) : Int) : ℚ) * (D (a + r) : ℚ) ≤ (rem : ℚ) * (2 : ℚ) ^ 128 := by
        have hI := Int.ediv_mul_le (rem * (2 : Int) ^ 128) hDr_pos.ne'
        have hQ := Int.cast_le (R := ℚ).mpr hI
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hQ
      have hq_lt : (((rem * (2 : Int) ^ 128) / D (a + r) : Int) : ℚ) < (2 : ℚ) ^ 136 := by
        have hstep : (((rem * (2 : Int) ^ 128) / D (a + r) : Int) : ℚ) ≤ ((rem : ℚ) / (D (a + r) : ℚ)) * (2 : ℚ) ^ 128 := by
          have hle := (le_div_iff₀ hDr_Q).mpr hdiv_le
          have heq : (rem : ℚ) * (2 : ℚ) ^ 128 / (D (a + r) : ℚ) = ((rem : ℚ) / (D (a + r) : ℚ)) * (2 : ℚ) ^ 128 := by ring
          linarith
        have hlt' : ((rem : ℚ) / (D (a + r) : ℚ)) * (2 : ℚ) ^ 128 < (2 : ℚ) ^ 8 * (2 : ℚ) ^ 128 :=
          mul_lt_mul_of_pos_right hrem_div (by positivity)
        exact (hstep.trans_lt hlt').trans_eq (by rw [← pow_add])
      exact int_lt_pow2_of_rat_lt hq_lt
    have hnn : 0 ≤ (rem * (2 : Int) ^ 128) / D (a + r) :=
      Int.ediv_nonneg (mul_nonneg hrem_pos.le (pow_nonneg (by decide : (0 : Int) ≤ 2) 128)) hDr_pos.le
    have hq_nat : ((rem * (2 : Int) ^ 128) / D (a + r)).toNat < 2 ^ 136 := by
      have hcast : (((rem * (2 : Int) ^ 128) / D (a + r)).toNat : Int) < ((2 ^ 136 : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hnn]; simpa using hmul
      exact Int.ofNat_lt.mp hcast
    have h136_pos : 1 ≤ 2 ^ 136 := Nat.one_le_pow 136 2 (by decide)
    have h137 : 2 ^ 136 + 2 ^ 136 = 2 ^ 137 := by rw [← two_mul, ← pow_succ']
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hq_nat 1) (by rw [← h137]; exact Nat.add_le_add_left h136_pos _)
  refine ⟨hq_lt137, ?_⟩
  unfold fpRad64
  have hsq : Nat.sqrt (fpQ128 rem (D (a + r))) < 2 ^ 69 := by
    rw [Nat.sqrt_lt']
    calc fpQ128 rem (D (a + r)) < 2 ^ 137 := hq_lt137
      _ ≤ 2 ^ 138 := Nat.pow_le_pow_right (by decide) (by decide)
      _ = 2 ^ 69 * 2 ^ 69 := by rw [← pow_add]
  have hsqI : (Nat.sqrt (fpQ128 rem (D (a + r))) : Int) < (2 : Int) ^ 69 := by exact_mod_cast hsq
  have h69_lt : (2 : Int) ^ 69 + 1 < (2 : Int) ^ 70 := by
    rw [show (70 : Nat) = 1 + 69 by decide, pow_add, pow_one]
    have h1 : (1 : Int) < (2 : Int) ^ 69 := one_lt_pow₀ (by decide) (by decide)
    linarith
  linarith

/-- Shared `TryArithBounds` + `fpLo`/`fpHi`/`fpSj64` tail discharger for ANY block `(MU, D, a, q)`
on `dim-64` (`FP_P = 384`, `FP_L_W = 14`, `64 * FP_L_W - 1 = 895`) whenever:
- `D (a + j) < 2^512`, `fpRem0 (D a) < 2^513`,
- `|x t| ≤ 2^15`, `|MU (a + u) (a + r)| ≤ 2^11 * 2^384`, `|fpSj| ≤ 2^414`. -/
private theorem block16_tail_try_ok {MU : Nat → Nat → Int} {D : Nat → Int} {a q r : Nat}
    {x : Nat → Int} {rem : Int}
    (hr : r < q) (hq16 : q ≤ 16)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_up_I : ∀ j < q, D (a + j) < (2 : Int) ^ 512)
    (hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 513)
    (hrem_rat : ∀ j < q, (fpRem0 (D a) : ℚ) / (D (a + j) : ℚ) ≤ (10015 / 10000 : ℚ) * (1341 / 1000 : ℚ) ^ j)
    (hrem_pos : 0 < rem)
    (hrem_eq : rem + fpTailRho FP_P MU D a (r + 1) q x = fpRem0 (D a))
    (hx_le : ∀ t, r < t → t < q → |(x t : ℚ)| ≤ (2 : ℚ) ^ 15)
    (hMU_le : ∀ u, r < u → u < q → |(MU (a + u) (a + r) : ℚ)| ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ FP_P) :
    (∀ t, r < t → t < q → -(2 ^ 62 : Int) ≤ x t ∧ x t < 2 ^ 62) ∧
    (∀ t, r < t → t < q → |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ m, r + 1 ≤ m → m ≤ q → |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    |fpSj64 FP_P (fpSj MU a r q x)| < 2 ^ 125 ∧
    (-(2 ^ 62 : Int) ≤ fpLo FP_P (D (a + r)) rem (fpSj MU a r q x) ∧
     fpHi FP_P (D (a + r)) rem (fpSj MU a r q x) + 1 < 2 ^ 62) ∧
    (∀ xr, fpLo FP_P (D (a + r)) rem (fpSj MU a r q x) ≤ xr → xr ≤ fpHi FP_P (D (a + r)) rem (fpSj MU a r q x) →
      TryArithBounds (fpSj MU a r q x) xr (D (a + r)) rem) := by
  have hP384 : FP_P = 384 := rfl
  have hpart_le : ∀ m, r + 1 ≤ m → m ≤ q →
      |((∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r) : Int) : ℚ)| ≤ (2 : ℚ) ^ 414 := fun m hm1 hm2 => by
    rw [Int.cast_sum]
    calc |∑ u ∈ Finset.Ico (r + 1) m, ((x u * MU (a + u) (a + r) : Int) : ℚ)|
        ≤ ∑ u ∈ Finset.Ico (r + 1) m, |((x u * MU (a + u) (a + r) : Int) : ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ Finset.Ico (r + 1) m, ((2 : ℚ) ^ 15 * ((2 : ℚ) ^ 11 * (2 : ℚ) ^ 384)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.mem_Ico] at hu; push_cast; rw [abs_mul]
          exact mul_le_mul (hx_le u (by omega) (by omega)) (by simpa only [hP384] using hMU_le u (by omega) (by omega))
            (abs_nonneg _) (by positivity)
      _ = ((Finset.Ico (r + 1) m).card : ℚ) * ((2 : ℚ) ^ 15 * ((2 : ℚ) ^ 11 * (2 : ℚ) ^ 384)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℚ) ^ 4 * ((2 : ℚ) ^ 15 * ((2 : ℚ) ^ 11 * (2 : ℚ) ^ 384)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Nat.card_Ico]; exact_mod_cast (by omega : m - (r + 1) ≤ 2 ^ 4)
      _ = (2 : ℚ) ^ 414 := by rw [← pow_add, ← pow_add, ← pow_add]
  have hsjI : |fpSj MU a r q x| ≤ (2 : Int) ^ 414 := by
    have h1 : (|fpSj MU a r q x| : ℚ) ≤ (((2 : Int) ^ 414 : Int) : ℚ) := by
      simpa only [fpSj, Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using hpart_le q (by omega) le_rfl
    exact_mod_cast h1
  have hsj64_lt95 : |fpSj64 FP_P (fpSj MU a r q x)| < (2 : Int) ^ 95 := by
    unfold fpSj64
    have hP64 : FP_P - 64 = 320 := by decide
    rw [hP64]
    have hdiv_pos : (0 : Int) < (2 : Int) ^ 320 := pow_pos (by decide) 320
    have h414_eq : (2 : Int) ^ 414 = (2 : Int) ^ 94 * (2 : Int) ^ 320 := by rw [← pow_add]
    have hab := abs_le.mp hsjI
    have hup : fpSj MU a r q x / (2 : Int) ^ 320 ≤ (2 : Int) ^ 94 :=
      (Int.ediv_le_iff_le_mul hdiv_pos).mpr (by rw [← h414_eq]; exact lt_of_le_of_lt hab.2 (lt_add_of_pos_right _ hdiv_pos))
    have hlo : -((2 : Int) ^ 94) ≤ fpSj MU a r q x / (2 : Int) ^ 320 :=
      (Int.le_ediv_iff_mul_le hdiv_pos).mpr (by rw [neg_mul, ← h414_eq]; exact hab.1)
    have h94_lt95 : (2 : Int) ^ 94 < (2 : Int) ^ 95 := int_pow2_lt (by decide)
    exact abs_lt.mpr ⟨by linarith only [hlo, h94_lt95], by linarith only [hup, h94_lt95]⟩
  have hrem_le_rem0 : rem ≤ fpRem0 (D a) := by
    have := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := r + 1) (q := q)
      (fun j _ hj => hD_pos j hj) x
    linarith
  have hrad_lt70 : fpRad64 rem (D (a + r)) < (2 : Int) ^ 70 :=
    (block16_q128 hr hq16 hD_pos hrem_rat hrem_pos hrem_le_rem0).2
  have hrad_pos : 0 < fpRad64 rem (D (a + r)) := by unfold fpRad64; omega
  have hiv_bnd : -((2 : Int) ^ 32) ≤ fpLo FP_P (D (a + r)) rem (fpSj MU a r q x) ∧
      fpHi FP_P (D (a + r)) rem (fpSj MU a r q x) + 1 < (2 : Int) ^ 32 := by
    unfold fpLo fpHi
    have h64_pos : (0 : Int) < (2 : Int) ^ 64 := pow_pos (by decide) 64
    have hab := abs_lt.mp hsj64_lt95
    have h96 : (2 : Int) ^ 95 + (2 : Int) ^ 70 + 1 ≤ (2 : Int) ^ 96 := by
      rw [show (96 : Nat) = 1 + 95 by decide, pow_add, pow_one]
      have : (2 : Int) ^ 70 + 1 ≤ (2 : Int) ^ 95 := by
        have h1 : (2 : Int) ^ 70 < (2 : Int) ^ 95 := pow_lt_pow_right₀ (by decide) (by decide)
        omega
      linarith
    have h96_eq : (2 : Int) ^ 96 = (2 : Int) ^ 32 * (2 : Int) ^ 64 := by rw [← pow_add]
    have hlo : -((2 : Int) ^ 32) ≤ (-fpSj64 FP_P (fpSj MU a r q x) - fpRad64 rem (D (a + r)) - 1) / (2 : Int) ^ 64 :=
      (Int.le_ediv_iff_mul_le h64_pos).mpr (by rw [neg_mul, ← h96_eq]; omega)
    have hhi : (-fpSj64 FP_P (fpSj MU a r q x) + fpRad64 rem (D (a + r))) / (2 : Int) ^ 64 < (2 : Int) ^ 32 - 1 := by
      have hhi_le : (-fpSj64 FP_P (fpSj MU a r q x) + fpRad64 rem (D (a + r))) / (2 : Int) ^ 64 ≤ (2 : Int) ^ 32 - 2 := by
        have h95_le : (2 : Int) ^ 95 + (2 : Int) ^ 70 ≤ ((2 : Int) ^ 32 - 2) * (2 : Int) ^ 64 := by
          have hmul : ((2 : Int) ^ 32 - 2) * (2 : Int) ^ 64 = (2 : Int) ^ 96 - 2 * (2 : Int) ^ 64 := by
            rw [sub_mul, ← h96_eq]
          rw [hmul, show (96 : Nat) = 1 + 95 by decide, pow_add, pow_one]
          have h70_lt : (2 : Int) ^ 70 + 2 * (2 : Int) ^ 64 ≤ (2 : Int) ^ 95 := by
            have h1 : (2 : Int) ^ 70 ≤ (2 : Int) ^ 94 := pow_le_pow_right₀ (by decide) (by decide)
            have h2 : 2 * (2 : Int) ^ 64 ≤ (2 : Int) ^ 94 := by
              rw [← pow_succ']; exact pow_le_pow_right₀ (by decide) (by decide)
            rw [show (95 : Nat) = 1 + 94 by decide, pow_add, pow_one]; linarith
          linarith
        exact (Int.ediv_le_iff_le_mul h64_pos).mpr (by omega)
      omega
    exact ⟨hlo, by omega⟩
  refine ⟨fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun m hm1 hm2 => ?_, ?_, ?_, fun xr hxr1 hxr2 => ?_⟩
  · have h1 := int_abs_lt_pow2_of_rat_lt (lt_of_le_of_lt (hx_le t ht1 ht2) (q_pow2_lt (by decide : 15 < 62)))
    exact ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2⟩
  · have h1 : |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      calc |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)|
          ≤ (2 : ℚ) ^ 15 * ((2 : ℚ) ^ 11 * (2 : ℚ) ^ 384) :=
            mul_le_mul (hx_le t ht1 ht2) (by simpa only [hP384] using hMU_le t ht1 ht2) (abs_nonneg _) (by positivity)
        _ = (2 : ℚ) ^ 410 := by rw [← pow_add, ← pow_add]
        _ < (2 : ℚ) ^ (64 * FP_L_W - 1) := q_pow2_lt (by decide)
    have h2 : ((|x t| * |MU (a + t) (a + r)| : Int) : ℚ) < (((2 : Int) ^ (64 * FP_L_W - 1) : Int) : ℚ) := by
      simpa only [Int.cast_mul, Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using h1
    exact_mod_cast h2
  · exact int_abs_lt_pow2_of_rat_lt (lt_of_le_of_lt (hpart_le m hm1 hm2) (q_pow2_lt (by decide : 414 < 64 * FP_L_W - 1)))
  · exact lt_trans hsj64_lt95 (pow_lt_pow_right₀ (by decide) (by decide))
  · have h32_62 : (2 : Int) ^ 32 < (2 : Int) ^ 62 := pow_lt_pow_right₀ (by decide) (by decide)
    exact ⟨by omega, by omega⟩
  · have hxr_abs : |xr| ≤ (2 : Int) ^ 32 := abs_le.mpr ⟨by omega, by omega⟩
    have hu_lt417 : |fpSj MU a r q x + xr * (2 : Int) ^ FP_P| < (2 : Int) ^ 417 := by
      have h1 : |xr * (2 : Int) ^ FP_P| ≤ (2 : Int) ^ 416 := by
        rw [abs_mul, abs_of_pos (pow_pos (by decide : (0 : Int) < 2) FP_P)]
        calc |xr| * (2 : Int) ^ FP_P ≤ (2 : Int) ^ 32 * (2 : Int) ^ 384 :=
              mul_le_mul_of_nonneg_right hxr_abs (pow_nonneg (by decide) 384)
          _ = (2 : Int) ^ 416 := by rw [← pow_add]
      have htri_u := abs_add_le (fpSj MU a r q x) (xr * (2 : Int) ^ FP_P)
      exact lt_of_le_of_lt htri_u (lt_of_le_of_lt (add_le_add hsjI h1) (pow2_add_lt_pow2_succ (by decide : 414 < 416)))
    have hu2_lt450 : ((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P < (2 : Int) ^ 450 := by
      have hsq_lt : (fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P) < (2 : Int) ^ 834 := by
        have hpow : ((2 : Int) ^ 417) * ((2 : Int) ^ 417) = (2 : Int) ^ 834 := by rw [← pow_add]
        rw [← hpow]; exact mul_self_lt_of_abs_lt hu_lt417
      have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
      exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
        have hpow : (2 : Int) ^ 450 * (2 : Int) ^ FP_P = (2 : Int) ^ 834 := by
          rw [← pow_add, show 450 + FP_P = 834 by decide]
        rw [hpow]; exact hsq_lt)
    have hterm_lt578 : fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ 578 := by
      unfold fpTerm
      have hDr_pos := hD_pos r hr
      have hDr_lt := hD_up_I r hr
      have hnn : 0 ≤ ((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P :=
        Int.ediv_nonneg (mul_self_nonneg _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _)
      have hprod_lt : (((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P) * D (a + r) < (2 : Int) ^ 962 := by
        calc _ < (2 : Int) ^ 450 * (2 : Int) ^ 512 :=
              mul_lt_mul'' hu2_lt450 hDr_lt hnn hDr_pos.le
          _ = (2 : Int) ^ 962 := by rw [← pow_add]
      have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
      exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
        have hpow : (2 : Int) ^ 578 * (2 : Int) ^ FP_P = (2 : Int) ^ 962 := by
          rw [← pow_add, show 578 + FP_P = 962 by decide]
        rw [hpow]; exact hprod_lt)
    have hterm_nn : 0 ≤ fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr := fpTerm_nonneg (hD_pos r hr)
    have h578_lt : (2 : Int) ^ 578 < (2 : Int) ^ (64 * FP_L_W - 1) := pow_lt_pow_right₀ (by decide) (by decide)
    have h513_lt : (2 : Int) ^ 513 < (2 : Int) ^ (64 * FP_L_W - 1) := pow_lt_pow_right₀ (by decide) (by decide)
    exact {
      hu_bnd := lt_trans hu_lt417 (pow_lt_pow_right₀ (by decide) (by decide))
      hu2_bnd := lt_trans hu2_lt450 (pow_lt_pow_right₀ (by decide) (by decide))
      hterm_bnd := lt_trans hterm_lt578 h578_lt
      hrem_lo := by omega
      hrem_hi := by omega
    }

/-- Abstract triangular perturbation bound for `M * x = w`, `y = L * w`, `‖M * L - I‖_∞ ≤ eps`:
gives `|x i| ≤ 148 + 2049^i * (256 * eps)` for `i < m ≤ 16`. Factored over opaque `M, L, x, w, eps`
for instant kernel verification. -/
private theorem tri_inv_perturbation {m : Nat} {M L : Nat → Nat → ℝ} {x w : Nat → ℝ} {eps : ℝ}
    (hm16 : m ≤ 16) (heps : 0 ≤ eps)
    (hw_eq : ∀ i < m, w i = x i + ∑ j ∈ Finset.range i, M i j * x j)
    (hw_le : ∀ i < m, |w i| ≤ 16)
    (hL_le : ∀ i < m, ∀ j < i, |L i j| ≤ 11 / 20)
    (hM_le : ∀ i < m, ∀ j < i, |M i j| ≤ 2048)
    (hres : ∀ i < m, ∀ l < i,
      |M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l| ≤ eps) :
    ∀ i < m, |x i| ≤ 148 + (2049 : ℝ) ^ i * (256 * eps) := by
  let y : Nat → ℝ := fun i => w i + ∑ j ∈ Finset.range i, L i j * w j
  have hy_le : ∀ i < m, |y i| ≤ 148 := fun i hi => by
    calc |y i| ≤ |w i| + ∑ j ∈ Finset.range i, |L i j * w j| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ 16 + ∑ _j ∈ Finset.range i, ((11 / 20 : ℝ) * 16) := by
          refine add_le_add (hw_le i hi) (Finset.sum_le_sum fun j hj => ?_)
          rw [abs_mul]
          exact mul_le_mul (hL_le i hi j (Finset.mem_range.mp hj))
            (hw_le j (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _) (by norm_num)
      _ = 16 + (i : ℝ) * ((11 / 20 : ℝ) * 16) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 16 + 15 * ((11 / 20 : ℝ) * 16) := by
          have hi15 : (i : ℝ) ≤ 15 := by exact_mod_cast (show i ≤ 15 by omega)
          nlinarith only [hi15]
      _ = 148 := by norm_num
  let δ : Nat → ℝ := fun i => x i - y i
  have hδ_le : ∀ i < m, |δ i| ≤ (2049 : ℝ) ^ i * (256 * eps) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hMy : y i + ∑ t ∈ Finset.range i, M i t * y t =
          w i + ∑ l ∈ Finset.range i, (L i l + M i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l := by
        have hstep : ∑ t ∈ Finset.range i, M i t * y t =
            (∑ l ∈ Finset.range i, M i l * w l) +
            ∑ t ∈ Finset.range i, ∑ l ∈ Finset.range t, M i t * (L t l * w l) := by
          simp only [y, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        have hswap : ∑ t ∈ Finset.range i, ∑ l ∈ Finset.range t, M i t * (L t l * w l) =
            ∑ l ∈ Finset.range i, (∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l := by
          trans ∑ t ∈ Finset.range i, ∑ l ∈ Finset.range i, if l < t then M i t * (L t l * w l) else 0
          · refine Finset.sum_congr rfl fun t ht => ?_
            have hti := Finset.mem_range.mp ht
            rw [← Finset.sum_filter]
            have hfilt : (Finset.range i).filter (fun l => l < t) = Finset.range t := by
              ext l; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro h <;> omega
            rw [hfilt]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l hl => ?_
            have hli := Finset.mem_range.mp hl
            rw [← Finset.sum_filter, Finset.sum_mul]
            have hfilt : (Finset.range i).filter (fun t => l < t) = Finset.Ico (l + 1) i := by
              ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; constructor <;> intro h <;> omega
            rw [hfilt]
            exact Finset.sum_congr rfl fun t _ => by ring
        rw [hstep, hswap]
        simp only [y, add_mul, Finset.sum_add_distrib]; ring
      have hδ_eq : δ i = -(∑ t ∈ Finset.range i, M i t * δ t) -
          ∑ l ∈ Finset.range i, (M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l := by
        have hw_sub : (x i + ∑ t ∈ Finset.range i, M i t * x t) - (y i + ∑ t ∈ Finset.range i, M i t * y t) =
            δ i + ∑ t ∈ Finset.range i, M i t * δ t := by
          simp only [δ, mul_sub, Finset.sum_sub_distrib]; ring
        rw [← hw_eq i hi, hMy] at hw_sub
        have hcongr : ∑ l ∈ Finset.range i, (L i l + M i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l =
            ∑ l ∈ Finset.range i, (M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l :=
          Finset.sum_congr rfl fun l _ => by ring
        linarith only [hw_sub, hcongr]
      have hres_sum : |∑ l ∈ Finset.range i, (M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l| ≤
          256 * eps := by
        calc _ ≤ ∑ l ∈ Finset.range i, |(M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l ∈ Finset.range i, (eps * 16) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hli : l < i := Finset.mem_range.mp hl
              rw [abs_mul]
              exact mul_le_mul (hres i hi l hli) (hw_le l (by omega)) (abs_nonneg _) heps
          _ = (i : ℝ) * (eps * 16) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ 16 * (eps * 16) := by
              have hi16 : (i : ℝ) ≤ 16 := by exact_mod_cast (show i ≤ 16 by omega)
              exact mul_le_mul_of_nonneg_right hi16 (mul_nonneg heps (by norm_num))
          _ = 256 * eps := by ring
      have hM_sum : |∑ t ∈ Finset.range i, M i t * δ t| ≤
          ((2049 : ℝ) ^ i - 1) * (256 * eps) := by
        calc _ ≤ ∑ t ∈ Finset.range i, |M i t * δ t| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.range i, (2048 * ((2049 : ℝ) ^ t * (256 * eps))) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have hti := Finset.mem_range.mp ht
              rw [abs_mul]
              exact mul_le_mul (hM_le i hi t hti) (ih t hti (by omega)) (abs_nonneg _) (by norm_num)
          _ = (2048 * ∑ t ∈ Finset.range i, (2049 : ℝ) ^ t) * (256 * eps) := by
              rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => by ring
          _ = ((2049 : ℝ) ^ i - 1) * (256 * eps) := by
              rw [geom_sum_eq (by norm_num : (2049 : ℝ) ≠ 1)]; ring
      have htri : |δ i| ≤ |∑ t ∈ Finset.range i, M i t * δ t| +
          |∑ l ∈ Finset.range i, (M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l| := by
        rw [hδ_eq]
        have h1 := abs_sub (-(∑ t ∈ Finset.range i, M i t * δ t))
          (∑ l ∈ Finset.range i, (M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l)
        rwa [abs_neg] at h1
      linarith only [htri, hM_sum, hres_sum]
  intro i hi
  have hx_eq : x i = y i + δ i := by simp [δ]
  rw [hx_eq]
  linarith only [abs_add_le (y i) (δ i), hy_le i hi, hδ_le i hi]

/-- **Exact Triangular Prefix-Inversion Bound on Dual Blocks (`|z_u| ≤ 149 < 256`):**
For any suffix `z_{r+1..15}` whose dual Cholesky coordinates satisfy `|w_u| ≤ 16`,
inverting `M_hat = fpDualLInv / 2^P` via `L_hat = MU / 2^P` (`fpDualLInv_residual`) yields `|z_u| < 256`! -/
private theorem dual_suffix_abs_lt_256 {MU : Nat → Nat → Int} {a s : Nat} {z : Nat → Int}
    (hmu : ∀ i < DBKZ_K, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (11 / 20 : ℝ) * (2 : ℝ) ^ FP_P)
    (hw : ∀ u, s ≤ u → u < DBKZ_K →
      |(z u : ℝ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℝ) / (2 : ℝ) ^ FP_P| ≤ 16) :
    ∀ u, s ≤ u → u < DBKZ_K → |(z u : ℚ)| < 256 := by
  have hK16 : DBKZ_K = 16 := rfl
  obtain ⟨P2I, hP2I_eq⟩ : ∃ x : Int, x = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ FP_P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hPK : (20 * DBKZ_K : ℝ) ≤ (2 : ℝ) ^ FP_P := by
    rw [hP_castR]
    have hI : (20 * (DBKZ_K : Int)) ≤ P2I := by
      rw [hP2I_eq]
      exact (by unfold DBKZ_K; decide : (20 * (DBKZ_K : Int)) ≤ (2 : Int) ^ 9).trans
        (pow_le_pow_right₀ (by decide) (by decide))
    have hR := Int.cast_le (R := ℝ).mpr hI
    rwa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hR
  have hLinv0 := fpDualLInv_abs_le hmu hPK
  have hres0 : ∀ i < DBKZ_K, ∀ l < i,
      |(fpDualLInv MU a i l : ℝ) / (2 : ℝ) ^ FP_P + (MU (a + i) (a + l) : ℝ) / (2 : ℝ) ^ FP_P +
        ∑ t ∈ Finset.Ico (l + 1) i,
          ((fpDualLInv MU a i t : ℝ) / (2 : ℝ) ^ FP_P) * ((MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ FP_P)| ≤
      (DBKZ_K : ℝ) / (2 : ℝ) ^ FP_P := fun i hi l hl => fpDualLInv_residual hi hl
  have hbound0 : (2049 : ℝ) ^ 16 * (256 * ((DBKZ_K : ℝ) / (P2I : ℝ))) < 1 := by
    have hQ : (2049 : ℚ) ^ 16 * (256 * ((DBKZ_K : ℚ) / (P2I : ℚ))) < 1 := by
      rw [← hP_castQ, hK16, Nat.cast_ofNat]
      have h2049 : (2049 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 192 := by
        calc (2049 : ℚ) ^ 16 ≤ ((2 : ℚ) ^ 12) ^ 16 := pow_le_pow_left₀ (by norm_num) (by norm_num) 16
          _ = (2 : ℚ) ^ 192 := by rw [← pow_mul]
      have h4096 : (256 : ℚ) * ((16 : ℚ) / (2 : ℚ) ^ FP_P) = (2 : ℚ) ^ 12 / (2 : ℚ) ^ FP_P := by
        rw [mul_div_assoc']; norm_num
      rw [h4096]
      calc (2049 : ℚ) ^ 16 * ((2 : ℚ) ^ 12 / (2 : ℚ) ^ FP_P)
          ≤ (2 : ℚ) ^ 192 * ((2 : ℚ) ^ 12 / (2 : ℚ) ^ FP_P) :=
            mul_le_mul_of_nonneg_right h2049 (by positivity)
        _ = (2 : ℚ) ^ 204 / (2 : ℚ) ^ FP_P := by rw [mul_div_assoc', ← pow_add]
        _ < 1 := (div_lt_one (by positivity)).mpr (q_pow2_lt (by decide : 204 < FP_P))
    have h' := Rat.cast_lt (K := ℝ).mpr hQ
    rwa [Rat.cast_mul, Rat.cast_pow, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat,
         Rat.cast_natCast, Rat.cast_intCast, Rat.cast_one] at h'
  rw [hP_castR] at hmu hw hLinv0 hres0
  clear hP2I_eq hP_castR hP_castQ hPK
  set m : Nat := DBKZ_K - s
  let x : Nat → ℝ := fun i => (z (DBKZ_K - 1 - i) : ℝ)
  let M : Nat → Nat → ℝ := fun i j =>
    if j < i then (fpDualLInv MU a i j : ℝ) / (P2I : ℝ) else if j = i then 1 else 0
  let L : Nat → Nat → ℝ := fun i j =>
    if j < i then (MU (a + i) (a + j) : ℝ) / (P2I : ℝ) else if j = i then 1 else 0
  let w : Nat → ℝ := fun i => x i + ∑ j ∈ Finset.range i, M i j * x j
  have hpert := tri_inv_perturbation (m := m) (M := M) (L := L) (x := x) (w := w)
    (eps := (DBKZ_K : ℝ) / (P2I : ℝ))
    (by omega) (div_nonneg (Nat.cast_nonneg _) h2P_pos.le)
    (fun _ _ => rfl)
    (fun i hi => by
      have hw_u := hw (DBKZ_K - 1 - i) (by omega) (by omega)
      have hsum_eq : (fpSj (fpDualMU MU a) 0 (DBKZ_K - 1 - i) DBKZ_K z : ℝ) / (P2I : ℝ) =
          ∑ j ∈ Finset.range i, M i j * x j := by
        unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_bij (fun t _ => DBKZ_K - 1 - t) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
        · intro t1 ht1 t2 ht2 h; rw [Finset.mem_Ico] at ht1 ht2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨DBKZ_K - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht; rw [Finset.mem_Ico] at ht
          simp only [M, x, fpDualMU, zero_add, show DBKZ_K - 1 - t < i by omega, ite_true,
            show DBKZ_K - 1 - (DBKZ_K - 1 - i) = i by omega,
            show DBKZ_K - 1 - (DBKZ_K - 1 - t) = t by omega, Int.cast_mul]
          ring
      simpa only [w, x, hsum_eq] using hw_u)
    (fun i hi j hj => by
      simp only [L, hj, ite_true, abs_div, abs_of_pos h2P_pos]
      rw [div_le_iff₀ h2P_pos]
      simpa only [Int.cast_abs] using hmu i (by omega) j hj)
    (fun i hi j hj => by
      simp only [M, hj, ite_true, abs_div, abs_of_pos h2P_pos]
      rw [div_le_iff₀ h2P_pos]
      have h1 := hLinv0 i (by omega) j hj
      have h2 : (8 / 5 : ℝ) ^ (i - j) - 1 ≤ 2048 := by
        have h85 := pow_8_5_le_pow2_11_R (r := i - j) (by omega)
        have h211 : (2 : ℝ) ^ 11 = 2048 := by norm_num
        linarith only [h85, h211]
      have h1' : |(fpDualLInv MU a i j : ℝ)| ≤ ((8 / 5 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) := by
        simpa only [Int.cast_abs] using h1
      exact h1'.trans (mul_le_mul_of_nonneg_right h2 h2P_pos.le))
    (fun i hi l hl => by
      have hres := hres0 i (by omega) l hl
      have heq : M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l =
          (fpDualLInv MU a i l : ℝ) / (P2I : ℝ) + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, ((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)) := by
        simp only [M, L, hl, ite_true]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
        simp only [h2, show l < t by omega, ite_true]
      rw [heq]; exact hres)
  intro u hu1 hu2
  set i := DBKZ_K - 1 - u
  have him : i < m := by omega
  have h1 := hpert i him
  have h2 : (2049 : ℝ) ^ i * (256 * ((DBKZ_K : ℝ) / (P2I : ℝ))) < 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) h2P_pos.le))).trans_lt hbound0
  have hx_lt : |x i| < 256 := by linarith only [h1, h2]
  have hu_eq : DBKZ_K - 1 - i = u := by omega
  have hR : |(z u : ℝ)| < 256 := by simpa only [x, hu_eq] using hx_lt
  exact_mod_cast hR

-- =====================================================================
-- 5. Primal & Dual `FPEnumArithOk`, `DualSetupArithOk`, & `DBKZMainArith` (`dim-64`)
-- =====================================================================

private theorem mkPrimalEnumArith64 {k a q : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hk64 : k ≤ 64) (hq1 : 1 ≤ q) (hqK : q ≤ DBKZ_K) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams64.alpha) :
    FPEnumArithOk MU D a (a + q) aBound16 ∧
    (∀ (x : Nat → Int), fpRho FP_P MU D a q x < fpRem0 (D a) →
      (∀ t < q, |(x t : ℚ)| < (2 : ℚ) ^ 15) ∧ ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 19) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hK16 : DBKZ_K = 16 := rfl
  have hsub : a + q - a = q := by omega
  have hb := lll_bounds64 (by omega) hk64 hdet0 hrows0 hlat inv
  have hD_pos : ∀ j < q, 0 < D (a + j) := fun j hj => (hb.2.2.2.2.2 (a + j) (by omega)).1
  have hDa_lo : (2 : ℚ) ^ 355 < (D a : ℚ) := (hb.2.2.2.2.2 a (by omega)).2.1
  have hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 512 := fun j hj =>
    (hb.2.2.2.2.2 (a + j) (by omega)).2.2.trans (q_pow2_lt (by decide : 483 < 512))
  have hD_up_I : ∀ j < q, D (a + j) < (2 : Int) ^ 512 := fun j hj => int_lt_pow2_of_rat_lt (hD_up j hj)
  have hratio : ∀ j < q, (D a : ℚ) / (D (a + j) : ℚ) ≤ (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ j := fun j hj => by
    have hDj_Q : (0 : ℚ) < (D (a + j) : ℚ) := by exact_mod_cast hD_pos j hj
    rw [div_le_iff₀ hDj_Q]
    have h0 := (hb.2.2.2.2.1 a (by omega)).2
    have hj_lo := (hb.2.2.2.2.1 (a + j) (by omega)).1
    have hgs := fp_gsSqQ_ratio inv (l := a) (j := a + j) (by omega) (by omega)
    rw [show a + j - a = j by omega] at hgs
    have h0' : (D a : ℚ) ≤ (1000001 / 1000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P := by
      have := mul_le_mul_of_nonneg_right h0 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    have hj' : (999999 / 1000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P ≤ (D (a + j) : ℚ) := by
      have := mul_le_mul_of_nonneg_right hj_lo h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    change gsSqQ R a _ ≤ (1341 / 1000 : ℚ) ^ j * gsSqQ R (a + j) _ at hgs
    have hgs_pos := (bStar_props R inv.hdet (a + j) (by omega)).2.1
    have h1 : (1000001 / 1000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P ≤
        (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ j * ((999999 / 1000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P) := by
      have hcoef : (1000001 / 1000000 : ℚ) ≤ (10001 / 9999 : ℚ) * (999999 / 1000000 : ℚ) := by norm_num
      have hmul : (1000001 / 1000000 : ℚ) * gsSqQ R a (by omega) ≤
          ((10001 / 9999 : ℚ) * (999999 / 1000000 : ℚ)) * ((1341 / 1000 : ℚ) ^ j * gsSqQ R (a + j) (by omega)) :=
        mul_le_mul hcoef hgs (bStar_props R inv.hdet a (by omega)).2.1.le (by positivity)
      calc (1000001 / 1000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P
          ≤ ((10001 / 9999 : ℚ) * (999999 / 1000000 : ℚ)) * ((1341 / 1000 : ℚ) ^ j * gsSqQ R (a + j) (by omega)) * (2 : ℚ) ^ FP_P :=
            mul_le_mul_of_nonneg_right hmul h2P_pos.le
        _ = (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ j * ((999999 / 1000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P) := by ring
    exact h0'.trans (h1.trans (mul_le_mul_of_nonneg_left hj' (by positivity)))
  have hrt := block16_rtop_and_abound hq1 (by omega) hD_pos hDa_lo hD_up hratio
  have hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 513 := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith
    have h2 : (D a : ℚ) < (2 : ℚ) ^ 512 := by simpa only [Nat.add_zero] using hD_up 0 hq1
    have h3 : (1001 / 1000 : ℚ) * (D a : ℚ) + 1 < (2 : ℚ) ^ 513 := by
      have h1_lt : (1 : ℚ) < (1 / 2 : ℚ) * (2 : ℚ) ^ 512 := by
        have h2lt : (2 : ℚ) < (2 : ℚ) ^ 512 := by simpa only [pow_one] using q_pow2_lt (by decide : 1 < 512)
        have hm := mul_lt_mul_of_pos_left h2lt (by norm_num : (0 : ℚ) < 1 / 2)
        simpa only [show (1 / 2 : ℚ) * 2 = 1 by norm_num] using hm
      have h2' : (1001 / 1000 : ℚ) * (D a : ℚ) < (1001 / 1000 : ℚ) * (2 : ℚ) ^ 512 :=
        mul_lt_mul_of_pos_left h2 (by norm_num)
      have h3' : (1001 / 1000 : ℚ) * (2 : ℚ) ^ 512 + (1 / 2 : ℚ) * (2 : ℚ) ^ 512 < 2 * (2 : ℚ) ^ 512 := by
        rw [← add_mul]
        exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      rw [show (513 : Nat) = 1 + 512 by decide, pow_add, pow_one]
      exact (add_lt_add h2' h1_lt).trans h3'
    exact int_lt_pow2_of_rat_lt (h1.trans_lt h3)
  -- Helper: suffix coordinate bound `|x t| ≤ 2^14` whenever `fpTailRho s q x < fpRem0 (D a)`
  have hsuf_bnd : ∀ (s : Nat) (x : Nat → Int), s ≤ q → fpTailRho FP_P MU D a s q x < fpRem0 (D a) →
      (∀ t, s ≤ t → t < q → |(x t : ℚ)| ≤ (2 : ℚ) ^ 14) ∧
      ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 19 := fun s x hsq htail => by
    have hu_suf : ∀ u, s ≤ u → u < q → |(x u : ℚ) + (fpSj MU a u q x : ℚ) / (2 : ℚ) ^ FP_P| ≤ (2 : ℚ) ^ 4 := fun u hu1 hu2 => by
      have hDu_pos := hD_pos u hu2
      have hDu_Q : (0 : ℚ) < (D (a + u) : ℚ) := by exact_mod_cast hDu_pos
      have hterm_le : fpTerm FP_P (D (a + u)) (fpSj MU a u q x) (x u) ≤ fpTailRho FP_P MU D a s q x :=
        Finset.single_le_sum (fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)) (Finset.mem_Ico.mpr ⟨hu1, hu2⟩)
      have hterm_lt : (fpTerm FP_P (D (a + u)) (fpSj MU a u q x) (x u) : ℚ) < (fpRem0 (D a) : ℚ) :=
        by exact_mod_cast lt_of_le_of_lt hterm_le htail
      have htb := (fpTerm_div_bounds (P := FP_P) (sj := fpSj MU a u q x) (xr := x u) hDu_pos).1
      set P2 : ℚ := (2 : ℚ) ^ FP_P
      have h1 : ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2) ^ 2 * ((D (a + u) : ℚ) / P2) <
          ((fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1) / P2 := by
        have hlt := div_lt_div_of_pos_right hterm_lt h2P_pos
        have hsp : ((fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1) / P2 =
            (fpRem0 (D a) : ℚ) / P2 + ((D (a + u) : ℚ) / P2 + 1) / P2 := by ring
        linarith
      have h2 : ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2) ^ 2 * (D (a + u) : ℚ) <
          (fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1 := by
        have hmul := mul_lt_mul_of_pos_right h1 h2P_pos
        rw [mul_assoc, div_mul_cancel₀ _ h2P_pos.ne', div_mul_cancel₀ _ h2P_pos.ne'] at hmul; exact hmul
      have hsq : |(x u : ℚ) + (fpSj MU a u q x : ℚ) / P2| ^ 2 ≤ ((2 : ℚ) ^ 4) ^ 2 := by
        rw [sq_abs]; exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (hrt.2.2.2 u hu2)
      nlinarith [abs_nonneg ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2)]
    let q' := q - s
    let x' : Nat → Int := fun i => x (s + i)
    let m' : Nat → Nat → ℚ := fun t i => (MU (a + (s + t)) (a + (s + i)) : ℚ) / (2 : ℚ) ^ FP_P
    have htri := fp_tri_x_bound (q := q') (x := x') (m := m') (U := (2 : ℚ) ^ 4) (by positivity)
      (fun t i hti htq => fp_mu_abs_le inv (by omega) (by omega))
      (fun i hi => by
        have hu := hu_suf (s + i) (by omega) (by omega)
        have hsum_eq : (fpSj MU a (s + i) q x : ℚ) / (2 : ℚ) ^ FP_P =
            ∑ t ∈ Finset.Ico (i + 1) q', (x' t : ℚ) * m' t i := by
          unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_bij (fun u _ => u - s) ?_ ?_ ?_ ?_
          · intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
          · intro u1 hu1 u2 hu2 heq; rw [Finset.mem_Ico] at hu1 hu2; omega
          · intro t ht; rw [Finset.mem_Ico] at ht
            exact ⟨s + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro u hu; rw [Finset.mem_Ico] at hu
            simp only [x', m', show s + (u - s) = u by omega, Int.cast_mul, mul_div_assoc]
        simpa only [x', hsum_eq] using hu)
    have hx_le : ∀ t, s ≤ t → t < q → |(x t : ℚ)| ≤ (2 : ℚ) ^ 14 := fun t ht1 ht2 => by
      have h1 := htri.1 (t - s) (by omega)
      simp only [x', show s + (t - s) = t by omega] at h1
      calc |(x t : ℚ)| ≤ (2 : ℚ) ^ 4 * (1502 / 1000 : ℚ) ^ (q' - 1 - (t - s)) := h1
        _ ≤ (2 : ℚ) ^ 4 * (2 : ℚ) ^ 10 := mul_le_mul_of_nonneg_left (pow_1502_le_pow2_10 (by omega)) (by positivity)
        _ = (2 : ℚ) ^ 14 := by rw [← pow_add]
    refine ⟨hx_le, ?_⟩
    calc ∑ t ∈ Finset.Ico s q, |(x t : ℚ)|
        ≤ ∑ _t ∈ Finset.Ico s q, (2 : ℚ) ^ 14 := Finset.sum_le_sum fun t ht => hx_le t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2
      _ = ((Finset.Ico s q).card : ℚ) * (2 : ℚ) ^ 14 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℚ) ^ 4 * (2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast (by omega : q - s ≤ 16)) (by positivity)
      _ = (2 : ℚ) ^ 18 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 19 := q_pow2_le (by decide)
  refine ⟨{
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
    hD_pos := fun r hr => hD_pos r (by omega)
    hDa_mul1001_lt := by
      have h1 : D a < (2 : Int) ^ 512 := by simpa only [Nat.add_zero] using hD_up_I 0 hq1
      have h0 : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 hq1
      calc 1001 * D a < 1024 * D a := by linarith only [h0]
        _ < 1024 * (2 : Int) ^ 512 := mul_lt_mul_of_pos_left h1 (by decide)
        _ = (2 : Int) ^ 522 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := int_pow2_lt (by decide)
    hrem0_lt := lt_trans hrem0_lt (int_pow2_lt (by decide))
    hrem0_sh128_lt := by
      calc fpRem0 (D a) * (2 : Int) ^ 128 < (2 : Int) ^ 513 * (2 : Int) ^ 128 :=
            mul_lt_mul_of_pos_right hrem0_lt (pow_pos (by decide) 128)
        _ = (2 : Int) ^ 641 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := int_pow2_lt (by decide)
    hRtop_pos := by rw [hsub]; exact hrt.1
    haBound_ok := fun r hr => by rw [hsub]; exact hrt.2.1 r (by omega)
    hq128_lt := fun r hr rem hrem_p hrem_le => by
      have hq := block16_q128 (q := q) (r := r) (by omega) (by omega) hD_pos hrt.2.2.1 hrem_p hrem_le
      exact ⟨lt_trans hq.1 (Nat.pow_lt_pow_right (by decide) (by decide)),
             lt_trans hq.2 (int_pow2_lt (by decide))⟩
    htail_ok := fun r hr x rem hrem_p hrem_eq => by
      rw [hsub] at hrem_eq ⊢
      have htail_lt : fpTailRho FP_P MU D a (r + 1) q x < fpRem0 (D a) := by linarith
      have hs := hsuf_bnd (r + 1) x (by omega) htail_lt
      exact block16_tail_try_ok (by omega) (by omega) hD_pos hD_up_I hrem0_lt hrt.2.2.1 hrem_p (by linarith)
        (fun t ht1 ht2 => (hs.1 t (by omega) ht2).trans (q_pow2_le (by decide)))
        (fun u hu1 hu2 => by
          have h1 := fp_mu_abs_le inv (show a + u < k by omega) (show a + r < a + u by omega)
          have h2 : |(MU (a + u) (a + r) : ℚ)| / (2 : ℚ) ^ FP_P ≤ (2 : ℚ) ^ 11 := by
            rw [← abs_of_pos h2P_pos, ← abs_div]; linarith only [h1, show (1 : ℚ) ≤ (2 : ℚ) ^ 11 by norm_num]
          exact (div_le_iff₀ h2P_pos).mp h2)
  }, fun x hrho => by
    have htail : fpTailRho FP_P MU D a 0 q x < fpRem0 (D a) := by simpa [fpRho] using hrho
    have hs := hsuf_bnd 0 x (Nat.zero_le q) htail
    exact ⟨fun t ht => (hs.1 t (Nat.zero_le t) ht).trans_lt (q_pow2_lt (by decide)),
           by simpa only [Nat.Ico_zero_eq_range] using hs.2⟩⟩

private theorem mkDualSetupAndEnumArith64 {k a : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (_hkGt : DBKZ_K < k) (hk64 : k ≤ 64) (haK : a + DBKZ_K ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams64.alpha) :
    DualSetupArithOk MU D a ∧
    FPEnumArithOk (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K aBound16 ∧
    (∀ z : Nat → Int, fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z < fpRem0 (fpDualD D a 0) →
      ∀ t < DBKZ_K, (z t).natAbs ≤ 256) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hK16 : DBKZ_K = 16 := rfl
  have hP384 : FP_P = 384 := rfl
  -- Abstract `P2I = (2 : Int) ^ FP_P` so ℝ inequalities never touch `(2 : ℝ) ^ 384`
  obtain ⟨P2I, hP2I_eq⟩ : ∃ x : Int, x = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ FP_P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_R : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hb := lll_bounds64 (by omega) hk64 hdet0 hrows0 hlat inv
  have hD_pos : ∀ j < DBKZ_K, 0 < D (a + j) := fun j hj => (hb.2.2.2.2.2 (a + j) (by omega)).1
  have hmu_I : ∀ i < DBKZ_K, ∀ j < i, |MU (a + i) (a + j)| ≤ (2 : Int) ^ FP_P := fun i hi j hj => by
    have h1 := fp_mu_abs_le inv (show a + i < k by omega) (show a + j < a + i by omega)
    have h2 : |(MU (a + i) (a + j) : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
      rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      have hle1 : (502 / 1000 : ℚ) * (2 : ℚ) ^ FP_P ≤ (2 : ℚ) ^ FP_P := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (502 / 1000 : ℚ) ≤ 1) h2P_pos.le
      exact h1.trans hle1
    have h3 : ((|MU (a + i) (a + j)| : Int) : ℚ) ≤ (((2 : Int) ^ FP_P : Int) : ℚ) := by
      rwa [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
    exact Int.cast_le.mp h3
  have hmu_R : ∀ i < DBKZ_K, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (11 / 20 : ℝ) * (2 : ℝ) ^ FP_P := fun i hi j hj => by
    have h1 := fp_mu_abs_le inv (show a + i < k by omega) (show a + j < a + i by omega)
    have h2 : ((|MU (a + i) (a + j)| : Int) : ℚ) ≤ (11 / 20 : ℚ) * (P2I : ℚ) := by
      rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      rw [Int.cast_abs, ← hP_castQ]
      exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) h2P_pos.le)
    rw [hP_castR]
    have h' := Rat.cast_le (K := ℝ).mpr h2
    rwa [Rat.cast_intCast, Int.cast_abs, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_intCast] at h'
  have hPK_R : (20 * DBKZ_K : ℝ) ≤ (2 : ℝ) ^ FP_P := by
    rw [hP_castR]
    have hI : (20 * (DBKZ_K : Int)) ≤ P2I := by
      rw [hP2I_eq]
      exact (by unfold DBKZ_K; decide : (20 * (DBKZ_K : Int)) ≤ (2 : Int) ^ 9).trans
        (pow_le_pow_right₀ (by decide) (by decide))
    have hR := Int.cast_le (R := ℝ).mpr hI
    rwa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hR
  have hLinv_R := fpDualLInv_abs_le hmu_R hPK_R
  have hLinv_le : ∀ i < DBKZ_K, ∀ j < i, |fpDualLInv MU a i j| < (2 : Int) ^ 11 * (2 : Int) ^ FP_P := fun i hi j hj => by
    have h1 := hLinv_R i hi j hj
    rw [hP_castR] at h1
    have hsub_lt : (8 / 5 : ℝ) ^ (i - j) - 1 < (2 : ℝ) ^ 11 := by
      have h85 := pow_8_5_le_pow2_11_R (r := i - j) (by omega)
      linarith only [h85]
    have h2 : ((8 / 5 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) < (2 : ℝ) ^ 11 * (P2I : ℝ) :=
      mul_lt_mul_of_pos_right hsub_lt h2P_R
    have h3 : ((|fpDualLInv MU a i j| : Int) : ℝ) < (((2 : Int) ^ 11 * P2I : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; exact h1.trans_lt h2
    rw [← hP2I_eq]
    exact Int.cast_lt.mp h3
  have hDD0 : fpDualD D a 0 = (2 : Int) ^ FP_P := by
    unfold fpDualD
    have hpos := hD_pos (DBKZ_K - 1) (by omega)
    rw [Nat.sub_zero, Int.mul_ediv_cancel_left _ hpos.ne']
  have hDD_lo_hi : ∀ r < DBKZ_K, 0 < fpDualD D a r ∧
      (fpDualD D a r : ℚ) < (2 : ℚ) ^ 512 ∧
      (fpDualD D a 0 : ℚ) / (fpDualD D a r : ℚ) ≤ (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r := fun r hr => by
    set j := DBKZ_K - 1 - r
    have hj : j < DBKZ_K := by omega
    have hDj_pos := hD_pos j hj
    have hDlast_pos := hD_pos (DBKZ_K - 1) (by omega)
    have hDj_Q : (0 : ℚ) < (D (a + j) : ℚ) := by exact_mod_cast hDj_pos
    have hDlast_Q : (0 : ℚ) < (D (a + (DBKZ_K - 1)) : ℚ) := by exact_mod_cast hDlast_pos
    -- Exact ratio D(a+j) / D(a+15) ≤ (1000001/999999) * alpha^r
    have hrat_D : (D (a + j) : ℚ) / (D (a + (DBKZ_K - 1)) : ℚ) ≤ (1000001 / 999999 : ℚ) * (1341 / 1000 : ℚ) ^ r := by
      rw [div_le_iff₀ hDlast_Q]
      have h1 := (hb.2.2.2.2.1 (a + j) (by omega)).2
      have h2 := (hb.2.2.2.2.1 (a + (DBKZ_K - 1)) (by omega)).1
      have hgs := fp_gsSqQ_ratio inv (l := a + j) (j := a + (DBKZ_K - 1)) (by omega) (by omega)
      rw [show a + (DBKZ_K - 1) - (a + j) = r by omega] at hgs
      have h1' : (D (a + j) : ℚ) ≤ (1000001 / 1000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P := by
        have := mul_le_mul_of_nonneg_right h1 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
      have h2' : (999999 / 1000000 : ℚ) * gsSqQ R (a + (DBKZ_K - 1)) (by omega) * (2 : ℚ) ^ FP_P ≤ (D (a + (DBKZ_K - 1)) : ℚ) := by
        have := mul_le_mul_of_nonneg_right h2 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
      change gsSqQ R (a + j) _ ≤ (1341 / 1000 : ℚ) ^ r * gsSqQ R (a + (DBKZ_K - 1)) _ at hgs
      calc (D (a + j) : ℚ)
          ≤ (1000001 / 1000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P := h1'
        _ ≤ (1000001 / 1000000 : ℚ) * ((1341 / 1000 : ℚ) ^ r * gsSqQ R (a + (DBKZ_K - 1)) (by omega)) * (2 : ℚ) ^ FP_P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgs (by norm_num)) h2P_pos.le
        _ = (1000001 / 999999 : ℚ) * (1341 / 1000 : ℚ) ^ r * ((999999 / 1000000 : ℚ) * gsSqQ R (a + (DBKZ_K - 1)) (by omega) * (2 : ℚ) ^ FP_P) := by ring
        _ ≤ (1000001 / 999999 : ℚ) * (1341 / 1000 : ℚ) ^ r * (D (a + (DBKZ_K - 1)) : ℚ) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
    -- Exact upper bound D(a+15) / D(a+j) < 2^128
    have hD_div_up : (D (a + (DBKZ_K - 1)) : ℚ) / (D (a + j) : ℚ) < (2 : ℚ) ^ 128 := by
      rw [div_lt_iff₀ hDj_Q]
      have h1 := (hb.2.2.2.2.2 (a + (DBKZ_K - 1)) (by omega)).2.2
      have h2 := (hb.2.2.2.2.2 (a + j) (by omega)).2.1
      calc (D (a + (DBKZ_K - 1)) : ℚ) < (2 : ℚ) ^ 483 := h1
        _ = (2 : ℚ) ^ 128 * (2 : ℚ) ^ 355 := by rw [← pow_add]
        _ < (2 : ℚ) ^ 128 * (D (a + j) : ℚ) := mul_lt_mul_of_pos_left h2 (by positivity)
    -- Floor division bounds for `fpDualD D a r = (D(a+15) * 2^P) / D(a+j)`
    have hdd_eq : fpDualD D a r = (D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P) / D (a + j) := rfl
    have hdd_le : (fpDualD D a r : ℚ) ≤ (D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) := by
      rw [hdd_eq, le_div_iff₀ hDj_Q]
      exact_mod_cast Int.ediv_mul_le (D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P) hDj_pos.ne'
    have hdd_ge : (D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) - 1 < (fpDualD D a r : ℚ) := by
      rw [hdd_eq, sub_lt_iff_lt_add, div_lt_iff₀ hDj_Q]
      have hlt := Int.lt_ediv_add_one_mul_self (D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P) hDj_pos
      have hQ : ((D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P : Int) : ℚ) <
          ((((D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P) / D (a + j) + 1) * D (a + j) : Int) : ℚ) := by exact_mod_cast hlt
      push_cast at hQ; linarith
    have hdd_up : (fpDualD D a r : ℚ) < (2 : ℚ) ^ 512 := by
      calc (fpDualD D a r : ℚ)
          ≤ ((D (a + (DBKZ_K - 1)) : ℚ) / (D (a + j) : ℚ)) * (2 : ℚ) ^ FP_P := by linarith [show (D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) = ((D (a + (DBKZ_K - 1)) : ℚ) / (D (a + j) : ℚ)) * (2 : ℚ) ^ FP_P by ring]
        _ < (2 : ℚ) ^ 128 * (2 : ℚ) ^ 384 := mul_lt_mul_of_pos_right hD_div_up h2P_pos
        _ = (2 : ℚ) ^ 512 := by rw [← pow_add]
    have hdd_lo : (2 : ℚ) ^ 375 < (fpDualD D a r : ℚ) := by
      have h1 : (D (a + j) : ℚ) / (D (a + (DBKZ_K - 1)) : ℚ) < (2 : ℚ) ^ 8 :=
        (hrat_D.trans (mul_le_mul_of_nonneg_left (pow_1341_le_pow2_7 (by omega)) (by norm_num))).trans_lt (by norm_num)
      have h2 : (2 : ℚ) ^ 376 < (D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) := by
        rw [lt_div_iff₀ hDj_Q]
        have h3 := mul_lt_mul_of_pos_left h1 hDlast_Q
        rw [mul_div_cancel₀ _ hDlast_Q.ne'] at h3
        have h4 : (2 : ℚ) ^ 376 * (D (a + j) : ℚ) < (2 : ℚ) ^ 376 * ((2 : ℚ) ^ 8 * (D (a + (DBKZ_K - 1)) : ℚ)) :=
          mul_lt_mul_of_pos_left (by linarith only [h3]) (by positivity)
        have h5 : (2 : ℚ) ^ 376 * ((2 : ℚ) ^ 8 * (D (a + (DBKZ_K - 1)) : ℚ)) = (D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ 384 := by
          rw [← mul_assoc, ← pow_add, mul_comm]
        exact h4.trans_eq h5
      have h6 : (2 : ℚ) ^ 375 + 1 ≤ (2 : ℚ) ^ 376 := by
        rw [show (376 : Nat) = 1 + 375 by decide, pow_add, pow_one, two_mul]
        exact add_le_add le_rfl (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
      exact (lt_sub_iff_add_lt.mpr (h6.trans_lt h2)).trans hdd_ge
    have hdd_pos : 0 < fpDualD D a r := by
      have : (0 : ℚ) < (fpDualD D a r : ℚ) := lt_trans (by positivity) hdd_lo
      exact_mod_cast this
    have hdd_rat : (fpDualD D a 0 : ℚ) / (fpDualD D a r : ℚ) ≤ (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r := by
      have hdd_Q : (0 : ℚ) < (fpDualD D a r : ℚ) := by exact_mod_cast hdd_pos
      rw [div_le_iff₀ hdd_Q, hDD0]
      have h1_tiny : (1 : ℚ) ≤ (1 / 1000000 : ℚ) * ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) := by
        have h1 : (1000000 : ℚ) ≤ (2 : ℚ) ^ 375 :=
          (by norm_num : (1000000 : ℚ) ≤ (2 : ℚ) ^ 20).trans (q_pow2_le (by decide))
        have hquot_gt : (1000000 : ℚ) < (D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) :=
          h1.trans_lt (hdd_lo.trans_le hdd_le)
        linarith only [hquot_gt]
      have hdd_lo2 : (999999 / 1000000 : ℚ) * ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) ≤ (fpDualD D a r : ℚ) := by
        linarith only [hdd_ge, h1_tiny]
      have hinv_rat : (2 : ℚ) ^ FP_P ≤ (1000001 / 999999 : ℚ) * (1341 / 1000 : ℚ) ^ r *
          ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) := by
        have hstep := mul_le_mul_of_nonneg_right hrat_D (div_nonneg (mul_nonneg hDlast_Q.le h2P_pos.le) hDj_Q.le)
        have hcancel : (D (a + j) : ℚ) / (D (a + (DBKZ_K - 1)) : ℚ) * ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) =
            (2 : ℚ) ^ FP_P := by field_simp [hDj_Q.ne', hDlast_Q.ne']
        linarith
      have hcoef : (1000001 / 999999 : ℚ) ≤ (10001 / 9999 : ℚ) * (999999 / 1000000 : ℚ) := by norm_num
      have hmul : (1000001 / 999999 : ℚ) * (1341 / 1000 : ℚ) ^ r * ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) ≤
          (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r * (fpDualD D a r : ℚ) := by
        calc _ ≤ ((10001 / 9999 : ℚ) * (999999 / 1000000 : ℚ)) * (1341 / 1000 : ℚ) ^ r *
                ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
          _ = (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r *
                ((999999 / 1000000 : ℚ) * ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ))) := by ring
          _ ≤ (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ r * (fpDualD D a r : ℚ) :=
              mul_le_mul_of_nonneg_left hdd_lo2 (by positivity)
      exact_mod_cast (hinv_rat.trans hmul)
    exact ⟨hdd_pos, hdd_up, hdd_rat⟩
  -- 1. DualSetupArithOk
  have hds_ok : DualSetupArithOk MU D a := {
    hPW_pos := by decide
    hPW_gap := by decide
    hP_eq := by decide
    hLMU_pos := by decide
    hLMU_le_W := by decide
    hLmu_lt := by decide
    hPW_lt := by decide
    hLW_lt := by decide
    hMult_lt := by decide
    hConst_lt := by decide
    hK_lt := by decide
    hD_pos := hD_pos
    hD_last_sh := by
      have h1 : D (a + (DBKZ_K - 1)) < (2 : Int) ^ 483 := int_lt_pow2_of_rat_lt (hb.2.2.2.2.2 (a + (DBKZ_K - 1)) (by omega)).2.2
      calc D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P < (2 : Int) ^ 483 * (2 : Int) ^ 384 :=
            mul_lt_mul_of_pos_right h1 (pow_pos (by decide) 384)
        _ = (2 : Int) ^ 867 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := pow_lt_pow_right₀ (by decide) (by decide)
    hDualD_fit := fun r hr => lt_trans (int_lt_pow2_of_rat_lt (hDD_lo_hi r hr).2.1) (pow_lt_pow_right₀ (by decide) (by decide))
    hLInv_fit_MU := fun i hi j hj =>
      (hLinv_le i hi j hj).trans (by rw [hP384, ← pow_add]; exact pow_lt_pow_right₀ (by decide) (by decide))
    hProd_fit := fun i hi j hj t hjt hti => by
      have hL := hLinv_le i hi t hti
      have hM := hmu_I t (by omega) j (by omega)
      have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
      have hprod : |fpDualLInv MU a i t * MU (a + t) (a + j)| < (2 : Int) ^ 11 * (2 : Int) ^ FP_P * (2 : Int) ^ FP_P := by
        calc |fpDualLInv MU a i t * MU (a + t) (a + j)|
            = |fpDualLInv MU a i t| * |MU (a + t) (a + j)| := abs_mul _ _
          _ ≤ |fpDualLInv MU a i t| * (2 : Int) ^ FP_P := mul_le_mul_of_nonneg_left hM (abs_nonneg _)
          _ < ((2 : Int) ^ 11 * (2 : Int) ^ FP_P) * (2 : Int) ^ FP_P := mul_lt_mul_of_pos_right hL hdiv_pos
      have hquot : |(fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| ≤ (2 : Int) ^ 11 * (2 : Int) ^ FP_P := by
        have hab := abs_lt.mp hprod
        exact abs_le.mpr ⟨(Int.le_ediv_iff_mul_le hdiv_pos).mpr (by rw [neg_mul]; exact hab.1.le),
                          (Int.ediv_le_iff_le_mul hdiv_pos).mpr (by linarith only [hab.2, hdiv_pos])⟩
      exact hquot.trans_lt (by rw [hP384, ← pow_add]; exact int_pow2_lt (by decide))
    hAcc_fit := fun i hi j hj m hm1 hm2 => by
      have hM := hmu_I i hi j hj
      have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
      have hsum : |∑ t ∈ Finset.Ico (j + 1) m, (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| ≤
          (16 : Int) * ((2 : Int) ^ 11 * (2 : Int) ^ FP_P) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _t ∈ Finset.Ico (j + 1) m, ((2 : Int) ^ 11 * (2 : Int) ^ FP_P) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
              have hL := hLinv_le i hi t (by omega)
              have hMt := hmu_I t (by omega) j (by omega)
              have hprod : |fpDualLInv MU a i t * MU (a + t) (a + j)| < (2 : Int) ^ 11 * (2 : Int) ^ FP_P * (2 : Int) ^ FP_P := by
                calc |fpDualLInv MU a i t * MU (a + t) (a + j)|
                    = |fpDualLInv MU a i t| * |MU (a + t) (a + j)| := abs_mul _ _
                  _ ≤ |fpDualLInv MU a i t| * (2 : Int) ^ FP_P := mul_le_mul_of_nonneg_left hMt (abs_nonneg _)
                  _ < ((2 : Int) ^ 11 * (2 : Int) ^ FP_P) * (2 : Int) ^ FP_P := mul_lt_mul_of_pos_right hL hdiv_pos
              have hab := abs_lt.mp hprod
              exact abs_le.mpr ⟨(Int.le_ediv_iff_mul_le hdiv_pos).mpr (by rw [neg_mul]; exact hab.1.le),
                                (Int.ediv_le_iff_le_mul hdiv_pos).mpr (by linarith only [hab.2, hdiv_pos])⟩
          _ = ((Finset.Ico (j + 1) m).card : Int) * ((2 : Int) ^ 11 * (2 : Int) ^ FP_P) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 16 * ((2 : Int) ^ 11 * (2 : Int) ^ FP_P) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [Nat.card_Ico]; exact_mod_cast (by omega : m - (j + 1) ≤ 16)
      have htot : |MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| ≤
          (2 : Int) ^ 400 := by
        have htri := abs_add_le (MU (a + i) (a + j)) (∑ t ∈ Finset.Ico (j + 1) m, (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P)
        have h1 : (2 : Int) ^ FP_P + 16 * ((2 : Int) ^ 11 * (2 : Int) ^ FP_P) ≤ (2 : Int) ^ 400 := by
          rw [hP384]
          have hring : ∀ x : Int, x + 16 * ((2 : Int) ^ 11 * x) = (1 + 16 * 2048) * x := fun x => by ring
          rw [hring ((2 : Int) ^ 384), show (400 : Nat) = 16 + 384 by decide, pow_add]
          exact mul_le_mul_of_nonneg_right (by decide) (pow_nonneg (by decide) 384)
        exact htri.trans ((add_le_add hM hsum).trans h1)
      exact htot.trans_lt (int_pow2_lt (by decide))
  }
  -- 2. FPEnumArithOk on (fpDualMU MU a, fpDualD D a, 0, 16) + |z t| ≤ 256!
  have hDD_pos : ∀ j < DBKZ_K, 0 < fpDualD D a (0 + j) := fun j hj => by simpa using (hDD_lo_hi j hj).1
  have hDD0_lo : (2 : ℚ) ^ 355 < (fpDualD D a 0 : ℚ) := by
    rw [hDD0, Int.cast_pow, Int.cast_ofNat]; exact q_pow2_lt (by decide : 355 < FP_P)
  have hDD_up : ∀ j < DBKZ_K, (fpDualD D a (0 + j) : ℚ) < (2 : ℚ) ^ 512 := fun j hj => by
    simpa only [Nat.zero_add] using (hDD_lo_hi j hj).2.1
  have hDD_up_I : ∀ j < DBKZ_K, fpDualD D a (0 + j) < (2 : Int) ^ 512 := fun j hj => int_lt_pow2_of_rat_lt (hDD_up j hj)
  have hDD_rat : ∀ j < DBKZ_K, (fpDualD D a 0 : ℚ) / (fpDualD D a (0 + j) : ℚ) ≤ (10001 / 9999 : ℚ) * (1341 / 1000 : ℚ) ^ j :=
    fun j hj => by simpa using (hDD_lo_hi j hj).2.2
  have hrt := block16_rtop_and_abound (a := 0) (q := DBKZ_K - 0) (by decide) (by decide)
    (fun j hj => hDD_pos j (by omega)) hDD0_lo (fun j hj => hDD_up j (by omega)) (fun j hj => hDD_rat j (by omega))
  have hrem0_lt : fpRem0 (fpDualD D a 0) < (2 : Int) ^ 513 := by
    rw [hDD0]
    unfold fpRem0
    have h1 : (1001 * (2 : Int) ^ FP_P) / 1000 + 1 < 2 * (2 : Int) ^ FP_P := by
      have hdiv : (1001 * (2 : Int) ^ FP_P) / 1000 ≤ (2 : Int) ^ FP_P + (2 : Int) ^ FP_P / 500 := by
        exact (Int.ediv_le_iff_le_mul (by decide : (0 : Int) < 1000)).mpr (by
          have h384 : (1000 : Int) ≤ (2 : Int) ^ FP_P := by rw [hP384]; exact (by decide : (1000 : Int) ≤ (2 : Int) ^ 10).trans (pow_le_pow_right₀ (by decide) (by decide))
          have h500 : (2 : Int) ^ FP_P - 500 ≤ 500 * ((2 : Int) ^ FP_P / 500) := by
            have := Int.mul_ediv_add_emod ((2 : Int) ^ FP_P) 500
            have := Int.emod_lt_of_pos ((2 : Int) ^ FP_P) (by decide : (0 : Int) < 500)
            linarith
          linarith)
      have h500_lt : (2 : Int) ^ FP_P / 500 + 1 < (2 : Int) ^ FP_P := by
        have h384 : (1000 : Int) < (2 : Int) ^ FP_P := by rw [hP384]; exact (by decide : (1000 : Int) < (2 : Int) ^ 10).trans_le (pow_le_pow_right₀ (by decide) (by decide))
        have := Int.ediv_mul_le ((2 : Int) ^ FP_P) (by decide : (500 : Int) ≠ 0)
        linarith
      linarith
    exact h1.trans (by rw [← pow_succ', hP384]; exact pow_lt_pow_right₀ (by decide) (by decide))
  have hsuf_dual : ∀ (s : Nat) (z : Nat → Int), s ≤ DBKZ_K →
      fpTailRho FP_P (fpDualMU MU a) (fpDualD D a) 0 s DBKZ_K z < fpRem0 (fpDualD D a 0) →
      ∀ u, s ≤ u → u < DBKZ_K → |(z u : ℚ)| < 256 := fun s z hsK htail => by
    have hu_suf : ∀ u, s ≤ u → u < DBKZ_K →
        |(z u : ℝ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℝ) / (2 : ℝ) ^ FP_P| ≤ 16 := fun u hu1 hu2 => by
      have hDu_pos : 0 < fpDualD D a u := by simpa only [Nat.zero_add] using hDD_pos u hu2
      have hDu_Q : (0 : ℚ) < (fpDualD D a u : ℚ) := by exact_mod_cast hDu_pos
      have hterm_le : fpTerm FP_P (fpDualD D a (0 + u)) (fpSj (fpDualMU MU a) 0 u DBKZ_K z) (z u) ≤
          fpTailRho FP_P (fpDualMU MU a) (fpDualD D a) 0 s DBKZ_K z :=
        Finset.single_le_sum (fun j hj => fpTerm_nonneg (hDD_pos j (Finset.mem_Ico.mp hj).2)) (Finset.mem_Ico.mpr ⟨hu1, hu2⟩)
      have hterm_lt : (fpTerm FP_P (fpDualD D a u) (fpSj (fpDualMU MU a) 0 u DBKZ_K z) (z u) : ℚ) < (fpRem0 (fpDualD D a 0) : ℚ) := by
        simpa only [Nat.zero_add] using (show (fpTerm FP_P (fpDualD D a (0 + u)) (fpSj (fpDualMU MU a) 0 u DBKZ_K z) (z u) : ℚ) < (fpRem0 (fpDualD D a 0) : ℚ) from
          by exact_mod_cast lt_of_le_of_lt hterm_le htail)
      have htb := (fpTerm_div_bounds (P := FP_P) (sj := fpSj (fpDualMU MU a) 0 u DBKZ_K z) (xr := z u) hDu_pos).1
      set P2 : ℚ := (2 : ℚ) ^ FP_P
      have h1 : ((z u : ℚ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℚ) / P2) ^ 2 * ((fpDualD D a u : ℚ) / P2) <
          ((fpRem0 (fpDualD D a 0) : ℚ) + (fpDualD D a u : ℚ) / P2 + 1) / P2 := by
        have hlt := div_lt_div_of_pos_right hterm_lt h2P_pos
        have hsp : ((fpRem0 (fpDualD D a 0) : ℚ) + (fpDualD D a u : ℚ) / P2 + 1) / P2 =
            (fpRem0 (fpDualD D a 0) : ℚ) / P2 + ((fpDualD D a u : ℚ) / P2 + 1) / P2 := by ring
        linarith only [htb, hlt, hsp]
      have h2 : ((z u : ℚ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℚ) / P2) ^ 2 * (fpDualD D a u : ℚ) <
          (fpRem0 (fpDualD D a 0) : ℚ) + (fpDualD D a u : ℚ) / P2 + 1 := by
        have hmul := mul_lt_mul_of_pos_right h1 h2P_pos
        rw [mul_assoc, div_mul_cancel₀ _ h2P_pos.ne', div_mul_cancel₀ _ h2P_pos.ne'] at hmul; exact hmul
      have hsq : |(z u : ℚ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℚ) / P2| ^ 2 ≤ ((2 : ℚ) ^ 4) ^ 2 := by
        rw [sq_abs]; exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (by simpa only [Nat.zero_add] using hrt.2.2.2 u hu2)
      have hQ : |(z u : ℚ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℚ) / P2| ≤ 16 := by
        nlinarith only [hsq, abs_nonneg ((z u : ℚ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℚ) / P2)]
      have hR := Rat.cast_le (K := ℝ).mpr hQ
      rwa [Rat.cast_abs, Rat.cast_add, Rat.cast_intCast, Rat.cast_div, Rat.cast_intCast,
           show ((P2 : ℚ) : ℝ) = (2 : ℝ) ^ FP_P from rat_cast_pow2 FP_P, Rat.cast_ofNat] at hR
    exact dual_suffix_abs_lt_256 (s := s) hmu_R hu_suf
  exact ⟨hds_ok, {
    hq_pos := by decide
    hq_le := by decide
    hmax_lt := by decide
    hPW_pos := by decide
    hPW_gap := by decide
    hP_eq := by decide
    hLMU_pos := by decide
    hLMU_le_W := by decide
    hLW4 := by decide
    hLW_lt := by decide
    hD_pos := fun r hr => hDD_pos r (by omega)
    hDa_mul1001_lt := by
      rw [hDD0]
      calc 1001 * (2 : Int) ^ FP_P < (2 : Int) ^ 10 * (2 : Int) ^ 384 :=
            mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) 384)
        _ = (2 : Int) ^ 394 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := pow_lt_pow_right₀ (by decide) (by decide)
    hrem0_lt := lt_trans hrem0_lt (pow_lt_pow_right₀ (by decide) (by decide))
    hrem0_sh128_lt := by
      calc fpRem0 (fpDualD D a 0) * (2 : Int) ^ 128 < (2 : Int) ^ 513 * (2 : Int) ^ 128 :=
            mul_lt_mul_of_pos_right hrem0_lt (pow_pos (by decide) 128)
        _ = (2 : Int) ^ 641 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := pow_lt_pow_right₀ (by decide) (by decide)
    hRtop_pos := by
      generalize FP_P = P
      exact mk_fpRTop_pos (by decide) (fun j hj => hDD_pos j (by omega))
    haBound_ok := hrt.2.1
    hq128_lt := fun r hr rem hrem_p hrem_le => by
      have hq := block16_q128 (q := DBKZ_K - 0) (r := r) hr (by decide)
        (fun j hj => hDD_pos j (by omega)) hrt.2.2.1 hrem_p hrem_le
      exact ⟨lt_trans hq.1 (Nat.pow_lt_pow_right (by decide) (by decide)),
             lt_trans hq.2 (int_pow2_lt (by decide))⟩
    htail_ok := fun r hr z rem hrem_p hrem_eq => by
      simp only [Nat.sub_zero] at hrem_eq ⊢
      have htail_lt : fpTailRho FP_P (fpDualMU MU a) (fpDualD D a) 0 (r + 1) DBKZ_K z < fpRem0 (fpDualD D a 0) := by linarith
      have hs := hsuf_dual (r + 1) z (by omega) htail_lt
      exact block16_tail_try_ok (by omega) le_rfl hDD_pos hDD_up_I hrem0_lt
        (fun j hj => hrt.2.2.1 j (by omega)) hrem_p (by linarith)
        (fun t ht1 ht2 => (hs t (by omega) ht2).le.trans (by norm_num))
        (fun u hu1 hu2 => by
          simp only [Nat.zero_add, fpDualMU]
          have h1 := hLinv_le (DBKZ_K - 1 - r) (by omega) (DBKZ_K - 1 - u) (by omega)
          have h2 : (|fpDualLInv MU a (DBKZ_K - 1 - r) (DBKZ_K - 1 - u)| : ℚ) ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ FP_P := by
            exact_mod_cast h1.le
          simpa only [Int.cast_abs] using h2)
  }, fun z hrho t ht => by
    have htail : fpTailRho FP_P (fpDualMU MU a) (fpDualD D a) 0 0 DBKZ_K z < fpRem0 (fpDualD D a 0) := by
      simpa [fpRho] using hrho
    have h1 := hsuf_dual 0 z (Nat.zero_le _) htail t (Nat.zero_le t) ht
    have h2 : ((z t).natAbs : ℚ) < (256 : ℚ) := by rwa [← Int.cast_abs, ← Int.natCast_natAbs] at h1
    exact (Nat.le_of_lt (by exact_mod_cast h2))⟩

private theorem fpRho_e0_eq {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a q : Nat}
    (hq : 1 ≤ q) :
    fpRho P MU D a q (fun t => if t = 0 then 1 else 0) = D a := by
  let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
  have h2P_ne : (2 : Int) ^ P ≠ 0 := by positivity
  unfold fpRho fpTailRho
  rw [Nat.Ico_zero_eq_range]
  rw [Finset.sum_eq_single 0]
  · have hsj0 : fpSj MU a 0 q e0 = 0 := by
      unfold fpSj
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht1 := (Finset.mem_Ico.mp ht).1
      simp only [e0, show t ≠ 0 by omega, ite_false, zero_mul]
    simp only [Nat.add_zero, hsj0, fpTerm, e0, ite_true, one_mul, zero_add]
    rw [Int.mul_ediv_cancel_left _ h2P_ne, Int.mul_ediv_cancel_left _ h2P_ne]
  · intro r hr hne
    have hsjr : fpSj MU a r q e0 = 0 := by
      unfold fpSj
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht1 := (Finset.mem_Ico.mp ht).1
      simp only [e0, show t ≠ 0 by omega, ite_false, zero_mul]
    simp [fpTerm, hsjr, e0, hne]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private theorem rowSqQ_le_of_rowMax {k : Nat} {R : Fin k → Fin k → Int} {M : Nat}
    (hk64 : k ≤ 64) {r : Nat} (hr : r < k) (hm : rowMax k (fromFinRow k R) r ≤ M) :
    rowSqQ R r hr ≤ (64 : ℚ) * (M : ℚ) ^ 2 := by
  rw [rowSqQ_eq_sum]
  have hsum : ∑ c : Fin k, (R ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, (M : ℚ) ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 : (fromFinRow k R r c.val).natAbs ≤ M := (natAbs_le_rowMax c.isLt).trans hm
    simp only [fromFinRow, hr, c.isLt, and_self, dite_true] at h1
    have h2 : |(R ⟨r, hr⟩ c : ℚ)| ≤ (M : ℚ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h1
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hkQ : (k : ℚ) ≤ 64 := by exact_mod_cast hk64
  exact hsum.trans (mul_le_mul_of_nonneg_right hkQ (by positivity))

private theorem primal_hprec64 {k : Nat} (hk64 : k ≤ 64) :
    let eps8 : ℝ := (8 : ℝ) ^ k / (2 : ℝ) ^ FP_P
    let du : ℝ := 4 * (((2 : ℚ) ^ 19 : ℚ) : ℝ) * eps8
    let rat : ℝ := (((2 : ℚ) ^ 98 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 28 : ℚ) : ℝ)
    (DBKZ_K : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
      (1 + eps8) * rat * du ^ 2 +
      (2 * (((2 : ℚ) ^ 98 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 28 : ℚ) : ℝ))) ≤
      (1 / 10000 : ℝ) := by
  intro eps8 du rat
  -- Prove the entire numeric inequality in `ℚ` so Lean never evaluates `(2 : ℝ) ^ 384` via `npowRec`
  let eps8Q : ℚ := (8 : ℚ) ^ k / (2 : ℚ) ^ FP_P
  let duQ : ℚ := 4 * (2 : ℚ) ^ 19 * eps8Q
  let ratQ : ℚ := (2 : ℚ) ^ 98 / (1 / (2 : ℚ) ^ 28)
  have hP384 : FP_P = 384 := rfl
  have hK16 : DBKZ_K = 16 := rfl
  have hratQ : ratQ = (2 : ℚ) ^ 126 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 192 := by
    dsimp only [eps8Q]; rw [hP384]
    have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 192 := by
      calc (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 64 := pow_le_pow_right₀ (by norm_num) hk64
        _ = ((2 : ℚ) ^ 3) ^ 64 := by norm_num
        _ = (2 : ℚ) ^ 192 := by rw [← pow_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (8 : ℚ) ^ k * (2 : ℚ) ^ 192 ≤ (2 : ℚ) ^ 192 * (2 : ℚ) ^ 192 :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = 1 * (2 : ℚ) ^ 384 := by rw [one_mul, ← pow_add]
  have heps_1 : eps8Q ≤ 1 := heps_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hdu_nn : 0 ≤ duQ := by positivity
  have hdu_le : duQ ≤ 1 / (2 : ℚ) ^ 171 := by
    dsimp only [duQ]
    calc 4 * (2 : ℚ) ^ 19 * eps8Q
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 19 * (1 / (2 : ℚ) ^ 192) := by
          rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num]
          exact mul_le_mul_of_nonneg_left heps_le (by positivity)
      _ = (2 : ℚ) ^ 21 / (2 : ℚ) ^ 192 := by rw [← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 171 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ht1 : eps8Q ≤ 1 / (2 : ℚ) ^ 30 :=
    heps_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide)))
  have ht2 : 2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ ≤ 1 / (2 : ℚ) ^ 30 := by
    calc 2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ
        ≤ 2 * 2 * (2 : ℚ) ^ 63 * (1 / (2 : ℚ) ^ 171) := by
          apply mul_le_mul _ hdu_le hdu_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 65 / (2 : ℚ) ^ 171 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 106 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht3 : (1 + eps8Q) * ratQ * duQ ^ 2 ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ]
    calc (1 + eps8Q) * (2 : ℚ) ^ 126 * duQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 126 * (1 / (2 : ℚ) ^ 171) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hdu_nn hdu_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 127 / (2 : ℚ) ^ 342 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 126 = (2 : ℚ) ^ 127 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 215 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht4 : (2 * (2 : ℚ) ^ 98 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 28)) ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hP384]
    have hden : (2 : ℚ) ^ 384 * (1 / (2 : ℚ) ^ 28) = (2 : ℚ) ^ 356 := by
      rw [show (384 : Nat) = 356 + 28 by decide, pow_add, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
    rw [hden]
    have hnum : 2 * (2 : ℚ) ^ 98 + 1 ≤ (2 : ℚ) ^ 100 := by
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 99 := one_le_pow₀ (by norm_num)
      rw [show (100 : Nat) = 1 + 99 by decide, pow_add, pow_one, show (99 : Nat) = 1 + 98 by decide, pow_add, pow_one]
      linarith only [h1]
    calc (2 * (2 : ℚ) ^ 98 + 1) / (2 : ℚ) ^ 356
        ≤ (2 : ℚ) ^ 100 / (2 : ℚ) ^ 356 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 256 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have hQ : (DBKZ_K : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 98 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 28))) ≤ (1 / 10000 : ℚ) := by
    rw [hK16]
    have hsum : eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ + (1 + eps8Q) * ratQ * duQ ^ 2 +
        (2 * (2 : ℚ) ^ 98 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 28)) ≤ 4 / (2 : ℚ) ^ 30 := by
      linarith only [ht1, ht2, ht3, ht4]
    calc (16 : ℚ) * _ ≤ (16 : ℚ) * (4 / (2 : ℚ) ^ 30) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 10000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by
    dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 63 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 126 = ((2 : ℚ) ^ 63) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]; rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, rat_cast_pow2]
  have hdu_R : (duQ : ℝ) = du := by
    dsimp only [duQ, du]; rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have hdu2_R : (((duQ ^ 2 : ℚ) : ℝ)) = du ^ 2 := by rw [Rat.cast_pow, hdu_R]
  have hterm2_R : (((2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ : ℚ) : ℝ)) =
      2 * (1 + eps8) * Real.sqrt rat * du := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one,
        heps_R, hdu_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + eps8Q) * ratQ * duQ ^ 2 : ℚ) : ℝ)) =
      (1 + eps8) * rat * du ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_add, Rat.cast_one, heps_R, hrat_R, hdu2_R]
  have hterm4_R : ((((2 * (2 : ℚ) ^ 98 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 28)) : ℚ) : ℝ)) =
      (2 * (((2 : ℚ) ^ 98 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 28 : ℚ) : ℝ)) := by
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_mul, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 10000 : ℚ) : ℝ)) = (1 / 10000 : ℝ) := by norm_num
  have hlhs_R : ((((DBKZ_K : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 98 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 28))) : ℚ) : ℝ)) =
      (DBKZ_K : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
        (1 + eps8) * rat * du ^ 2 +
        (2 * (((2 : ℚ) ^ 98 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 28 : ℚ) : ℝ))) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        heps_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

private theorem dual_hprec64 {k : Nat} (hk64 : k ≤ 64) :
    let eps8 : ℝ := (8 : ℝ) ^ k / (2 : ℝ) ^ FP_P
    let rat : ℝ := (((2 : ℚ) ^ 98 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 28 : ℚ) : ℝ)
    let C_d : ℝ := (20000000 : ℝ) * eps8
    (DBKZ_K : ℝ) * (4 * eps8 + 2 / (2 : ℝ) ^ FP_P +
      2 * (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * Real.sqrt rat * C_d +
      (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * rat * C_d ^ 2 +
      (200 : ℝ) * (2 * rat + 2) / (2 : ℝ) ^ FP_P) ≤ (1 / 10000 : ℝ) := by
  intro eps8 rat C_d
  let eps8Q : ℚ := (8 : ℚ) ^ k / (2 : ℚ) ^ FP_P
  let ratQ : ℚ := (2 : ℚ) ^ 98 / (1 / (2 : ℚ) ^ 28)
  let C_dQ : ℚ := (20000000 : ℚ) * eps8Q
  have hP384 : FP_P = 384 := rfl
  have hK16 : DBKZ_K = 16 := rfl
  have hratQ : ratQ = (2 : ℚ) ^ 126 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 192 := by
    dsimp only [eps8Q]; rw [hP384]
    have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 192 := by
      calc (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 64 := pow_le_pow_right₀ (by norm_num) hk64
        _ = ((2 : ℚ) ^ 3) ^ 64 := by norm_num
        _ = (2 : ℚ) ^ 192 := by rw [← pow_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (8 : ℚ) ^ k * (2 : ℚ) ^ 192 ≤ (2 : ℚ) ^ 192 * (2 : ℚ) ^ 192 :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = 1 * (2 : ℚ) ^ 384 := by rw [one_mul, ← pow_add]
  have h2_le : 2 / (2 : ℚ) ^ FP_P ≤ 2 / (2 : ℚ) ^ 192 := by
    rw [hP384]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (q_pow2_le (by decide))
  have hepsD_le : 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 189 := by
    have h1 : 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P ≤ 8 / (2 : ℚ) ^ 192 := by linarith only [heps_le, h2_le]
    have h2 : (8 : ℚ) / (2 : ℚ) ^ 192 = 1 / (2 : ℚ) ^ 189 := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_add]
    exact h1.trans_eq h2
  have hepsD_1 : 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P ≤ 1 :=
    hepsD_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hCd_nn : 0 ≤ C_dQ := by positivity
  have hCd_le : C_dQ ≤ 1 / (2 : ℚ) ^ 167 := by
    dsimp only [C_dQ]
    calc (20000000 : ℚ) * eps8Q
        ≤ (2 : ℚ) ^ 25 * (1 / (2 : ℚ) ^ 192) := mul_le_mul (by norm_num) heps_le (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 25 / (2 : ℚ) ^ 192 := by rw [mul_one_div]
      _ = 1 / (2 : ℚ) ^ 167 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ht1 : 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 30 :=
    hepsD_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide)))
  have ht2 : 2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 63 * C_dQ ≤ 1 / (2 : ℚ) ^ 30 := by
    calc 2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 63 * C_dQ
        ≤ 2 * 2 * (2 : ℚ) ^ 63 * (1 / (2 : ℚ) ^ 167) := by
          apply mul_le_mul _ hCd_le hCd_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 65 / (2 : ℚ) ^ 167 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 102 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht3 : (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * ratQ * C_dQ ^ 2 ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ]
    calc (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 126 * C_dQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 126 * (1 / (2 : ℚ) ^ 167) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hCd_nn hCd_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 127 / (2 : ℚ) ^ 334 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 126 = (2 : ℚ) ^ 127 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 207 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht4 : (200 : ℚ) * (2 * ratQ + 2) / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ, hP384]
    have hnum : (200 : ℚ) * (2 * (2 : ℚ) ^ 126 + 2) ≤ (2 : ℚ) ^ 136 := by
      have h1 : (2 : ℚ) ≤ (2 : ℚ) ^ 127 := by simpa only [pow_one] using q_pow2_le (by decide : 1 ≤ 127)
      have h2 : 2 * (2 : ℚ) ^ 126 + 2 ≤ (2 : ℚ) ^ 128 := by
        rw [show (128 : Nat) = 1 + 127 by decide, pow_add, pow_one, show (127 : Nat) = 1 + 126 by decide, pow_add, pow_one]
        linarith only [h1]
      calc (200 : ℚ) * (2 * (2 : ℚ) ^ 126 + 2)
          ≤ (2 : ℚ) ^ 8 * (2 : ℚ) ^ 128 := mul_le_mul (by norm_num) h2 (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 136 := by rw [← pow_add]
    calc (200 : ℚ) * (2 * (2 : ℚ) ^ 126 + 2) / (2 : ℚ) ^ 384
        ≤ (2 : ℚ) ^ 136 / (2 : ℚ) ^ 384 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 248 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have hQ : (DBKZ_K : ℚ) * (4 * eps8Q + 2 / (2 : ℚ) ^ FP_P +
      2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 63 * C_dQ +
      (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * ratQ * C_dQ ^ 2 +
      (200 : ℚ) * (2 * ratQ + 2) / (2 : ℚ) ^ FP_P) ≤ (1 / 10000 : ℚ) := by
    rw [hK16]
    have hsum : 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P +
        2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 63 * C_dQ +
        (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * ratQ * C_dQ ^ 2 +
        (200 : ℚ) * (2 * ratQ + 2) / (2 : ℚ) ^ FP_P ≤ 4 / (2 : ℚ) ^ 30 := by
      linarith only [ht1, ht2, ht3, ht4]
    calc (16 : ℚ) * _ ≤ (16 : ℚ) * (4 / (2 : ℚ) ^ 30) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 10000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by
    dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 63 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 126 = ((2 : ℚ) ^ 63) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]; rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, rat_cast_pow2]
  have hCd_R : (C_dQ : ℝ) = C_d := by
    dsimp only [C_dQ, C_d]; rw [Rat.cast_mul, Rat.cast_ofNat, heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have h2div_R : (((2 / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) = 2 / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_div, Rat.cast_ofNat, rat_cast_pow2 FP_P]
  have h4eps_R : (((4 * eps8Q + 2 / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) = 4 * eps8 + 2 / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, heps_R, h2div_R]
  have h1p_R : (((1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) = 1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_add, Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, heps_R, h2div_R]
  have hCd2_R : (((C_dQ ^ 2 : ℚ) : ℝ)) = C_d ^ 2 := by rw [Rat.cast_pow, hCd_R]
  have hterm2_R : (((2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 63 * C_dQ : ℚ) : ℝ)) =
      2 * (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * Real.sqrt rat * C_d := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, h1p_R, hCd_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * ratQ * C_dQ ^ 2 : ℚ) : ℝ)) =
      (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * rat * C_d ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, h1p_R, hrat_R, hCd2_R]
  have hterm4_R : ((((200 : ℚ) * (2 * ratQ + 2) / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) =
      (200 : ℝ) * (2 * rat + 2) / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
        hrat_R, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 10000 : ℚ) : ℝ)) = (1 / 10000 : ℝ) := by norm_num
  have hlhs_R : ((((DBKZ_K : ℚ) * (4 * eps8Q + 2 / (2 : ℚ) ^ FP_P +
      2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 63 * C_dQ +
      (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * ratQ * C_dQ ^ 2 +
      (200 : ℚ) * (2 * ratQ + 2) / (2 : ℚ) ^ FP_P) : ℚ) : ℝ)) =
      (DBKZ_K : ℝ) * (4 * eps8 + 2 / (2 : ℝ) ^ FP_P +
        2 * (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * Real.sqrt rat * C_d +
        (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * rat * C_d ^ 2 +
        (200 : ℝ) * (2 * rat + 2) / (2 : ℝ) ^ FP_P) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        h4eps_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

/-- **Master `dim-64` `DBKZMainArith` Constructor:**
Discharges every arithmetic, overflow, precision, and potential-bound obligation for `run_fpdbkz_core`
across all `1 ≤ k ≤ 64` with `PhiP = 2^72`, `UinitD = 256`, `BuP = 15`, `BuD = 9`, `MinitD = 2^53`,
and `η = 1 / 10000`. -/
theorem mkDBKZMainArith64 {k : Nat} (B0 : Fin k → Fin k → Int)
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70) :
    DBKZMainArith fpParams64 B0 aBound16 aBound16
      (693 * (160 * (k * (k - 1) / 2))) 15 9 (2 ^ 72) 256 (2 ^ 53) (1 / 10000) where
  hLB_lt := by decide
  hLBtmp_lt := by decide
  hLmu_lt := by decide
  hLW_lt12 := by decide
  hMult_lt := by decide
  hConst_lt := by decide
  hDualOff_le := by decide
  hK_tri_lt := by decide
  hK_sq_lt := by decide
  hLexp_lt := by decide
  hTours_lt := by
    have hk2 : k * k ≤ 64 * 64 := Nat.mul_le_mul hk64 hk64
    unfold DBKZ_L_EXP DBKZ_K; omega
  hBuP_lt := by decide
  hPhiP_fit := by
    change ((2 ^ 72 : Nat) : Int) < (2 : Int) ^ (64 * 2 - 1)
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact int_pow2_lt (by decide)
  hUD_lt := by decide
  hUD_Bu := by decide
  hPhiD_fit := by
    change ((3 ^ 9 * 256 * 2 ^ 53 : Nat) : Int) < (2 : Int) ^ (64 * 2 - 1)
    have hnat : 3 ^ 9 * 256 * 2 ^ 53 < 2 ^ 127 := by
      calc 3 ^ 9 * 256 * 2 ^ 53 < 2 ^ 23 * 2 ^ 53 :=
            Nat.mul_lt_mul_of_pos_right (by decide : 3 ^ 9 * 256 < 2 ^ 23) (Nat.pow_pos (by decide))
        _ = 2 ^ 76 := by rw [← pow_add]
        _ < 2 ^ 127 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hη0 := by norm_num
  hη1 := by norm_num
  hdet0 := hdet0
  hrows0 := fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide))
  hphi0 := fun hk2 =>
    hadamard_lllPhi_bound64 B0 hdet0 hk2 (fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide)))
  hprimal_enum := fun R MU D a q hk2 hq1 hqK haq hlat inv =>
    (mkPrimalEnumArith64 hk2 hk64 hq1 hqK haq hdet0 hrows0 hlat inv).1
  hprimal_euclid := fun R MU D bestX a q haq hk2 hq1 hqK hlat inv hnz_bx hmin_bx => by
    have hb := lll_bounds64 (by omega) hk64 hdet0 hrows0 hlat inv
    have hpe := mkPrimalEnumArith64 hk2 hk64 hq1 hqK haq hdet0 hrows0 hlat inv
    let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    have he0_nz : ∃ t < q, e0 t ≠ 0 := ⟨0, by omega, by simp [e0]⟩
    have hrho_lt : fpRho FP_P MU D a q bestX < fpRem0 (D a) := by
      have h1 := hmin_bx e0 he0_nz
      have h2 : fpRho FP_P MU D a q e0 = D a := fpRho_e0_eq hq1
      have h3 : D a < fpRem0 (D a) := fpRem0_gt (hb.2.2.2.2.2 a (by omega)).1
      linarith
    have hbx_bnd := hpe.2 bestX hrho_lt
    have hbx_lt : ∀ t < q, (bestX t).natAbs < 2 ^ 15 := fun t ht => by
      have h1 := hbx_bnd.1 t ht
      have h2 : ((bestX t).natAbs : ℚ) < ((2 ^ 15 : Nat) : ℚ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact h1
      exact_mod_cast h2
    have hbx_sum_nat : ∑ t ∈ Finset.range q, (bestX t).natAbs ≤ 2 ^ 19 := by
      have h1 : ((∑ t ∈ Finset.range q, (bestX t).natAbs : Nat) : ℚ) ≤ ((2 ^ 19 : Nat) : ℚ) := by
        push_cast
        have hcongr : ∑ t ∈ Finset.range q, ((bestX t).natAbs : ℚ) = ∑ t ∈ Finset.range q, |(bestX t : ℚ)| :=
          Finset.sum_congr rfl fun t _ => by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [hcongr]; exact hbx_bnd.2
      exact_mod_cast h1
    have hphiP : primalPhi k a q bestX (fromFinRow k R) ≤ 2 ^ 72 := by
      unfold primalPhi
      calc ∑ t ∈ Finset.range q, (bestX t).natAbs * rowMax k (fromFinRow k R) (a + t)
          ≤ ∑ t ∈ Finset.range q, (bestX t).natAbs * 2 ^ 53 :=
            Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _ (hb.2.2.2.1 (a + t) (by have := Finset.mem_range.mp ht; omega))
        _ = (∑ t ∈ Finset.range q, (bestX t).natAbs) * 2 ^ 53 := (Finset.sum_mul ..).symm
        _ ≤ 2 ^ 19 * 2 ^ 53 := Nat.mul_le_mul_right _ hbx_sum_nat
        _ = 2 ^ 72 := by rw [← pow_add]
    have hrm_le : ∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ 2 ^ 72 := fun t ht =>
      (hb.2.2.2.1 (a + t) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by decide))
    have hrel_bx := (primal_fpRho_rel_bounds haq hqK inv hb.1 hb.2.1 (by positivity) hnz_bx hbx_bnd.2 (by positivity)
      (primal_hprec64 hk64)).1
    refine ⟨hbx_lt, hphiP, hrm_le, hrel_bx, fun y hy_nz hy_le => ?_⟩
    -- Bound `∑_{t < q} |y t| ≤ 2^19` from `fpProjQForm R a q haq y ≤ gsSq (rowToCol R) a`
    have hy_leQ : fpProjQForm R a q haq y ≤ gsSqQ R a (by omega) := by
      rw [gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)] at hy_le
      exact_mod_cast hy_le
    have hy_u : ∀ r < q, |(y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        (y t : ℚ) * (if ht : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0)| ≤ 16 := fun r hr => by
      have hterm : gsSqQ R (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
          fpProjQForm R a q haq y := by
        unfold fpProjQForm
        have h := Finset.single_le_sum (s := Finset.range q)
          (f := fun j => if hj : j < q then gsSqQ R (a + j) (by omega) *
            ((y j : ℚ) + ∑ t ∈ Finset.Ico (j + 1) q,
              if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + j) (by omega) (by omega) else 0) ^ 2 else 0)
          (fun j _ => by
            by_cases hj : j < q
            · simp only [hj, dite_true]; exact mul_nonneg (bStar_props R inv.hdet (a + j) (by omega)).2.1.le (sq_nonneg _)
            · simp only [hj, dite_false]; exact le_rfl)
          (Finset.mem_range.mpr hr)
        simpa only [hr, dite_true] using h
      have hgs_pos := (bStar_props R inv.hdet (a + r) (by omega)).2.1
      have hrat : gsSqQ R a (by omega) ≤ (1341 / 1000 : ℚ) ^ r * gsSqQ R (a + r) (by omega) := by
        have h := fp_gsSqQ_ratio inv (l := a) (j := a + r) (by omega) (by omega)
        rw [show a + r - a = r by omega] at h
        exact h
      have h16_sq : gsSqQ R a (by omega) ≤ 16 ^ 2 * gsSqQ R (a + r) (by omega) :=
        hrat.trans (mul_le_mul_of_nonneg_right
          ((pow_1341_le_pow2_7 (by unfold DBKZ_K at hqK; omega)).trans (by norm_num)) hgs_pos.le)
      have hsq_le : ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤ 16 ^ 2 := by
        have hmul : gsSqQ R (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
            gsSqQ R (a + r) (by omega) * 16 ^ 2 := by linarith only [hterm, hy_leQ, h16_sq]
        exact le_of_mul_le_mul_left hmul hgs_pos
      have hcongr : ∑ t ∈ Finset.Ico (r + 1) q,
            (y t : ℚ) * (if ht : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) =
          ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hmem := Finset.mem_Ico.mp ht
        simp only [hmem.2, show r < t by omega, and_self, dite_true]
      rw [hcongr]
      rw [← sq_abs] at hsq_le
      nlinarith only [hsq_le, abs_nonneg ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0)]
    let mY : Nat → Nat → ℚ := fun t r =>
      if h : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0
    have htri := fp_tri_x_bound (q := q) (x := y) (m := mY) (U := 16) (by norm_num)
      (fun t r hrt htq => by
        simp only [mY, htq, hrt, and_self, dite_true]
        exact (inv.hmu (a + t) (a + r) (by omega) (by omega)).trans (by norm_num))
      hy_u
    have hsumY : ∑ t ∈ Finset.range q, |(y t : ℚ)| ≤ (2 : ℚ) ^ 19 := by
      calc ∑ t ∈ Finset.range q, |(y t : ℚ)|
          ≤ ∑ _t ∈ Finset.range q, (2 : ℚ) ^ 14 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have htq := Finset.mem_range.mp ht
            calc |(y t : ℚ)| ≤ 16 * (1502 / 1000 : ℚ) ^ (q - 1 - t) := htri.1 t htq
              _ ≤ (2 : ℚ) ^ 4 * (2 : ℚ) ^ 10 := by
                  rw [show (16 : ℚ) = (2 : ℚ) ^ 4 by norm_num]
                  exact mul_le_mul_of_nonneg_left (pow_1502_le_pow2_10 (by unfold DBKZ_K at hqK; omega)) (by positivity)
              _ = (2 : ℚ) ^ 14 := by rw [← pow_add]
        _ = (q : ℚ) * (2 : ℚ) ^ 14 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 : ℚ) ^ 4 * (2 : ℚ) ^ 14 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show q ≤ 2 ^ 4 by unfold DBKZ_K at hqK; omega)) (by positivity)
        _ = (2 : ℚ) ^ 18 := by rw [← pow_add]
        _ ≤ (2 : ℚ) ^ 19 := q_pow2_le (by decide)
    exact (primal_fpRho_rel_bounds haq hqK inv hb.1 hb.2.1 (by positivity) hy_nz hsumY (by positivity)
      (primal_hprec64 hk64)).2
  hpost_primal_lll := fun R R' MU D a hkGt haK hlat inv hblk hrm' => by
    have hb := lll_bounds64 (by omega) hk64 hdet0 hrows0 hlat inv
    have hdetR' : (Matrix.of R').det ≠ 0 := by
      have h := det_sq_eq_of_sameRowLat hblk.sameLat
      intro h0; rw [h0, zero_pow (by decide)] at h
      exact inv.hdet (sq_eq_zero_iff.mp h)
    have hrows' : ∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams64.M_sq_0 := fun r hr => by
      by_cases hin : a ≤ r ∧ r < a + DBKZ_K
      · have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 72 := by
          have h := hrm' (r - a) (by omega)
          rw [show a + (r - a) = r by omega] at h
          exact h
        have h1 := rowSqQ_le_of_rowMax hk64 hr hrm
        calc rowSqQ R' r hr ≤ (64 : ℚ) * ((2 ^ 72 : Nat) : ℚ) ^ 2 := h1
          _ = (2 : ℚ) ^ 150 := by rw [Nat.cast_pow, Nat.cast_ofNat, show (64 : ℚ) = (2 : ℚ) ^ 6 by norm_num, ← pow_mul, ← pow_add]
          _ ≤ (2 : ℚ) ^ 160 := q_pow2_le (by decide)
      · have hrow_eq : rowSqQ R' r hr = rowSqQ R r hr := by
          rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hlt : r < a
          · rw [hblk.fixLeft ⟨r, hr⟩ hlt]
          · rw [hblk.fixRight ⟨r, hr⟩ (by dsimp; omega)]
        rw [hrow_eq]; exact (hb.2.2.1 r hr).trans (q_pow2_le (by decide))
    exact ⟨hrows', hadamard_lllPhi_bound64 R' hdetR' (by unfold DBKZ_K at hkGt; omega) hrows'⟩
  hdual_setup := fun R MU D a hkGt haK hlat inv => by
    have hb := lll_bounds64 (by omega) hk64 hdet0 hrows0 hlat inv
    have hds := mkDualSetupAndEnumArith64 hkGt hk64 haK hdet0 hrows0 hlat inv
    have hbm : blockMax k a (fromFinRow k R) ≤ 2 ^ 53 := by
      unfold blockMax
      exact Finset.sup_le fun t ht => hb.2.2.2.1 (a + t) (by have := Finset.mem_range.mp ht; omega)
    exact ⟨hds.1, hds.2.1, hbm⟩
  hdual_euclid := fun R MU D bestX a haK hkGt hlat inv hnz_bx hmin_bx => by
    have hb := lll_bounds64 (by omega) hk64 hdet0 hrows0 hlat inv
    have hds := mkDualSetupAndEnumArith64 hkGt hk64 haK hdet0 hrows0 hlat inv
    let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    have he0_nz : ∃ t < DBKZ_K, e0 t ≠ 0 := ⟨0, by decide, by simp [e0]⟩
    have hDD0_pos : 0 < fpDualD D a 0 := by
      unfold fpDualD
      have hpos := (hb.2.2.2.2.2 (a + (DBKZ_K - 1)) (by omega)).1
      rw [Nat.sub_zero, Int.mul_ediv_cancel_left _ hpos.ne']; positivity
    have hrho_lt : fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K bestX < fpRem0 (fpDualD D a 0) := by
      have h1 := hmin_bx e0 he0_nz
      have h2 : fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K e0 = fpDualD D a 0 := fpRho_e0_eq (by decide)
      have h3 : fpDualD D a 0 < fpRem0 (fpDualD D a 0) := fpRem0_gt hDD0_pos
      linarith
    have hbx_le := hds.2.2 bestX hrho_lt
    have hrel_bx := (dual_fpRho_rel_bounds haK inv hb.1 hb.2.1 (by positivity) hnz_bx (dual_hprec64 hk64)).1
    exact ⟨hbx_le, hrel_bx, fun z hz_nz =>
      (dual_fpRho_rel_bounds haK inv hb.1 hb.2.1 (by positivity) hz_nz (dual_hprec64 hk64)).2⟩
  hpost_dual_lll := fun R R' MU D a hkGt haK hlat inv hblk hbm' => by
    have hb := lll_bounds64 (by omega) hk64 hdet0 hrows0 hlat inv
    have hdetR' : (Matrix.of R').det ≠ 0 := by
      have h := det_sq_eq_of_sameRowLat hblk.sameLat
      intro h0; rw [h0, zero_pow (by decide)] at h
      exact inv.hdet (sq_eq_zero_iff.mp h)
    have hbm_le76 : blockMax k a (fromFinRow k R') ≤ 2 ^ 76 := by
      calc blockMax k a (fromFinRow k R') ≤ 3 ^ 9 * 256 * 2 ^ 53 := hbm'
        _ ≤ 2 ^ 23 * 2 ^ 53 := Nat.mul_le_mul_right _ (by decide : 3 ^ 9 * 256 ≤ 2 ^ 23)
        _ = 2 ^ 76 := by rw [← pow_add]
    have hrows' : ∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams64.M_sq_0 := fun r hr => by
      by_cases hin : a ≤ r ∧ r < a + DBKZ_K
      · have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 76 := by
          have h1 := rowMax_le_blockMax (k := k) (a := a) (t := r - a) (B := fromFinRow k R') (by omega)
          rw [show a + (r - a) = r by omega] at h1
          exact h1.trans hbm_le76
        have h2 := rowSqQ_le_of_rowMax hk64 hr hrm
        calc rowSqQ R' r hr ≤ (64 : ℚ) * ((2 ^ 76 : Nat) : ℚ) ^ 2 := h2
          _ = (2 : ℚ) ^ 158 := by rw [Nat.cast_pow, Nat.cast_ofNat, show (64 : ℚ) = (2 : ℚ) ^ 6 by norm_num, ← pow_mul, ← pow_add]
          _ ≤ (2 : ℚ) ^ 160 := q_pow2_le (by decide)
      · have hrow_eq : rowSqQ R' r hr = rowSqQ R r hr := by
          rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hlt : r < a
          · rw [hblk.fixLeft ⟨r, hr⟩ hlt]
          · rw [hblk.fixRight ⟨r, hr⟩ (by dsimp; omega)]
        rw [hrow_eq]; exact (hb.2.2.1 r hr).trans (q_pow2_le (by decide))
    exact ⟨hrows', hadamard_lllPhi_bound64 R' hdetR' (by unfold DBKZ_K at hkGt; omega) hrows'⟩

end HermiteSVP.Gen
