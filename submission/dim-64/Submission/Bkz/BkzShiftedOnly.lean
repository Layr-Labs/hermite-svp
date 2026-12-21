import Submission.Bkz.BkzChernoffPrecond
import Submission.BkzMath.BkzMathBridge

/-!
# Pure-`Nat` `O(s)` Telescoping Farkas LP Dual Verifier & Shifted-Threshold Balanced-LLL

Provides two zero-`sorry`, zero-`native_decide` `ChernoffProfile s gsRatio` engines:

1. **Pure-`Nat` `O(s)` Sliding-Window Telescoping Farkas LP Dual Engine (`mkFarkasProfile`)**:
   Certifies `ChernoffProfile s gsRatio` for any lattice block satisfying `LocalBkzProfile`:
   - `99/100`-LLL (`d_j - d_{j+1} ≤ ln(50/37)`),
   - Tail-Trim (`d_{s-1} ≤ 0`),
   - Optional Local Dual `BKZ-β₁` (`useDual = true`, for Phase 3.3 Self-Dual BKZ up to `s = 96`).
   Every check inside `checkFarkasProfile` uses **strictly pure `Nat` arithmetic**
   (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.ble`, `Nat.beq` — zero `Int`, zero `Rat`, zero `gcd`,
   zero `max`) with strict `O(s)` sliding-window evaluation over sorted sparse `(idx, mult)` lists,
   reducing all 9 Wave-3 certificates (`s = 64..96`) in Lean's kernel in seconds.

2. **Shifted-Threshold Balanced-LLL Engine (`shifted_balanced_lll_prod_le`)**:
   Generalizes `BkzChernoffPrecond.balanced_lll_hermite_trim_prod_le` to shifted threshold
   `τ = ln(c / π) > 0` (`c ≥ 5`), cutting `dim-64` `WindowBkzRunRel` node bounds from `2^{201.4}`
   to `2^{192.8}` (`380×` lower `W`) with zero RV64IM binary changes.

Strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

namespace HermiteSVP.Bkz.ChernoffFarkas

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff

/-! ## Section 1: Elementary `θ₃(π)`, Convex-Secant, and Pure-`Nat` `exp` Upper Bounds -/

private lemma summable_exp_neg_mul_nat_sq' {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases n with _ | m
    · simp
    · have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
  nlinarith

private lemma theta3_eq_one_add_two_tsum_pos' {a : ℝ} (ha : 0 < a) :
    theta3 a = 1 + 2 * ∑' k : ℕ, Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  unfold theta3
  have hnat : Summable (fun k : ℕ => Real.exp (-a * ((k : ℤ) : ℝ) ^ 2)) := by
    simpa only [Int.cast_natCast] using summable_exp_neg_mul_nat_sq' ha
  have hneg_s : Summable (fun k : ℕ => Real.exp (-a * ((-(k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) := by
    have h := (summable_nat_add_iff 1).mpr (summable_exp_neg_mul_nat_sq' ha)
    simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using h
  rw [tsum_of_nat_of_neg_add_one hnat hneg_s, hnat.tsum_eq_zero_add]
  have h0 : Real.exp (-a * (((0 : ℕ) : ℤ) : ℝ) ^ 2) = 1 := by simp
  have hpos : (∑' k : ℕ, Real.exp (-a * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) =
      ∑' k : ℕ, Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    simp only [Int.cast_natCast]
  have hneg : (∑' k : ℕ, Real.exp (-a * ((-(↑k + 1) : ℤ) : ℝ) ^ 2)) =
      ∑' k : ℕ, Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    congr 1; ext k; congr 1; push_cast; ring
  rw [h0, hpos, hneg]
  ring

private theorem theta3_le_direct {a : ℝ} (ha : 0 < a) :
    theta3 a ≤ 1 + 2 * Real.exp (-a) / (1 - Real.exp (-3 * a)) := by
  rw [theta3_eq_one_add_two_tsum_pos' ha]
  have hr_lt : Real.exp (-3 * a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => Real.exp (-a) * (Real.exp (-3 * a)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
  have hpos : Summable (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr (summable_exp_neg_mul_nat_sq' ha)
  have hle : ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      ∑' n : ℕ, Real.exp (-a) * (Real.exp (-3 * a)) ^ n := by
    refine hpos.tsum_le_tsum (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hquad : 3 * (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hnat : 3 * n + 1 ≤ (n + 1) ^ 2 := by cases n <;> nlinarith
      exact_mod_cast hnat
    nlinarith
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt] at hle
  rw [div_eq_mul_inv]
  linarith

private theorem theta3_le_of_exp_lower {a E : ℝ} (ha : 0 < a) (hE1 : 1 < E) (hE : E ≤ Real.exp a) :
    theta3 a ≤ 1 + 2 * E ^ 2 / (E ^ 3 - 1) := by
  refine (theta3_le_direct ha).trans ?_
  have hepos : 0 < Real.exp a := Real.exp_pos a
  have he1 : 1 < Real.exp a := lt_of_lt_of_le hE1 hE
  have h3a : Real.exp (-3 * a) = (Real.exp a ^ 3)⁻¹ := by
    rw [show -3 * a = -((3 : ℕ) * a) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul]
  have h1a : Real.exp (-a) = (Real.exp a)⁻¹ := Real.exp_neg a
  have hsub_e : 0 < Real.exp a ^ 3 - 1 := by nlinarith [sq_nonneg (Real.exp a - 1)]
  have hsub_E : 0 < E ^ 3 - 1 := by nlinarith [sq_nonneg (E - 1)]
  have heq : 2 * Real.exp (-a) / (1 - Real.exp (-3 * a)) =
      2 * Real.exp a ^ 2 / (Real.exp a ^ 3 - 1) := by
    rw [h1a, h3a]
    field_simp [hepos.ne', hsub_e.ne']
  rw [heq]
  have hmono : 2 * Real.exp a ^ 2 / (Real.exp a ^ 3 - 1) ≤ 2 * E ^ 2 / (E ^ 3 - 1) := by
    rw [div_le_div_iff₀ hsub_e hsub_E]
    have hdiff : (E ^ 2 * (Real.exp a ^ 3 - 1)) - (Real.exp a ^ 2 * (E ^ 3 - 1)) =
        (Real.exp a - E) * (E ^ 2 * Real.exp a ^ 2 + E + Real.exp a) := by ring
    have hnn : 0 ≤ (Real.exp a - E) * (E ^ 2 * Real.exp a ^ 2 + E + Real.exp a) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  linarith

private theorem exp_pi_ge_2313 : ((2313 : ℝ) / 100) ≤ Real.exp Real.pi := by
  have hpi : ((314159 : Rat) / 100000 : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d20
    norm_num at this ⊢; linarith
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
    have hc := (Rat.cast_le (K := ℝ)).mpr hrat
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using hc
  have hexp4 : (Real.exp (((314159 : Rat) / 400000 : Rat) : ℝ)) ^ 4 =
      Real.exp (((314159 : Rat) / 100000 : Rat) : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc
    ((2313 : ℝ) / 100) ≤ ((expLowerRat 7 ((314159 : Rat) / 400000) : ℝ)) ^ 4 := hratR
    _ ≤ (Real.exp (((314159 : Rat) / 400000 : Rat) : ℝ)) ^ 4 := hpow
    _ = Real.exp (((314159 : Rat) / 100000 : Rat) : ℝ) := hexp4
    _ ≤ Real.exp Real.pi := Real.exp_le_exp.mpr (by simpa [Rat.cast_div, Rat.cast_ofNat] using hpi)

theorem theta3_pi_le : theta3 Real.pi ≤ (2173 : ℝ) / 2000 := by
  have h := theta3_le_of_exp_lower Real.pi_pos (by norm_num : (1 : ℝ) < (2313 : ℝ) / 100) exp_pi_ge_2313
  have hnum : (1 : ℝ) + 2 * ((2313 : ℝ) / 100) ^ 2 / (((2313 : ℝ) / 100) ^ 3 - 1) ≤ (2173 : ℝ) / 2000 := by
    norm_num
  exact h.trans hnum

theorem theta3_le_pi_mul_exp_half_posPart {t : ℝ} (ht : 0 < t) :
    theta3 t ≤ ((2173 : ℝ) / 2000) * Real.exp (max 0 (Real.log (Real.pi / t)) / 2) := by
  by_cases hpi : Real.pi ≤ t
  · have hdiv : Real.pi / t ≤ 1 := (div_le_one ht).mpr hpi
    have hlog : Real.log (Real.pi / t) ≤ 0 := Real.log_nonpos (div_pos Real.pi_pos ht).le hdiv
    rw [max_eq_left hlog, zero_div, Real.exp_zero, mul_one]
    exact (theta3_antitone Real.pi_pos hpi).trans theta3_pi_le
  · have hlt : t < Real.pi := not_le.mp hpi
    have hdiv : 1 < Real.pi / t := (one_lt_div ht).mpr hlt
    have hlog_pos : 0 < Real.log (Real.pi / t) := Real.log_pos hdiv
    set y : ℝ := Real.log (Real.pi / t)
    have ht_eq : t = Real.pi * Real.exp (-y) := by
      rw [Real.exp_neg, Real.exp_log (div_pos Real.pi_pos ht)]
      field_simp [Real.pi_pos.ne', ht.ne']
    rw [max_eq_right hlog_pos.le]
    calc
      theta3 t = theta3 (Real.pi * Real.exp (-y)) := by rw [ht_eq]
      _ ≤ theta3 Real.pi * Real.exp (y / 2) := theta3_mul_exp_neg_le Real.pi_pos hlog_pos.le
      _ ≤ ((2173 : ℝ) / 2000) * Real.exp (y / 2) :=
        mul_le_mul_of_nonneg_right theta3_pi_le (Real.exp_pos _).le

theorem max_zero_le_linear_of_bounds {z a b α β : ℝ}
    (ha : a ≤ z) (hb : z ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hL : 0 ≤ α * a + β) (hR : b ≤ α * b + β) :
    max 0 z ≤ α * z + β := by
  apply max_le <;> nlinarith

theorem log_2173_div_2000_le : Real.log ((2173 : ℝ) / 2000) ≤ (1391864 : ℝ) / 16777216 := by
  have hy : (0 : Rat) ≤ (1391864 : Rat) / 16777216 := by norm_num
  have hlow := expLowerRat_le_exp hy 5
  have hrat : (2173 : Rat) / 2000 ≤ expLowerRat 5 ((1391864 : Rat) / 16777216) := by
    norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have hratR : ((2173 : ℝ) / 2000) ≤ (expLowerRat 5 ((1391864 : Rat) / 16777216) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat
  have hle : ((2173 : ℝ) / 2000) ≤ Real.exp ((1391864 : ℝ) / 16777216) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using hratR.trans hlow
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hle

theorem log_50_div_37_le : Real.log ((50 : ℝ) / 37) ≤ (5051776 : ℝ) / 16777216 := by
  have hy : (0 : Rat) ≤ (5051776 : Rat) / 16777216 := by norm_num
  have hlow := expLowerRat_le_exp hy 6
  have hrat : (50 : Rat) / 37 ≤ expLowerRat 6 ((5051776 : Rat) / 16777216) := by
    norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have hratR : ((50 : ℝ) / 37) ≤ (expLowerRat 6 ((5051776 : Rat) / 16777216) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat
  have hle : ((50 : ℝ) / 37) ≤ Real.exp ((5051776 : ℝ) / 16777216) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using hratR.trans hlow
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hle

theorem log_100_div_99_le : Real.log ((100 : ℝ) / 99) ≤ (168621 : ℝ) / 16777216 := by
  have hy : (0 : Rat) ≤ (168621 : Rat) / 16777216 := by norm_num
  have hlow := expLowerRat_le_exp hy 4
  have hrat : (100 : Rat) / 99 ≤ expLowerRat 4 ((168621 : Rat) / 16777216) := by
    norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have hratR : ((100 : ℝ) / 99) ≤ (expLowerRat 4 ((168621 : Rat) / 16777216) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat
  have hle : ((100 : ℝ) / 99) ≤ Real.exp ((168621 : ℝ) / 16777216) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using hratR.trans hlow
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hle


private lemma prod_le_prod_nn {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hps_le hps_nn (hfa.trans hga)

/-- Degree-7 exact integer upper bound for `5040 * D^7 * exp(r / D)` when `0 ≤ r ≤ D`. -/
def expRemUpperNum (r D : Nat) : Nat :=
  5040 * D ^ 7 + 5040 * r * D ^ 6 + 2520 * r ^ 2 * D ^ 5 + 840 * r ^ 3 * D ^ 4 +
    210 * r ^ 4 * D ^ 3 + 42 * r ^ 5 * D ^ 2 + 7 * r ^ 6 * D + 2 * r ^ 7

theorem exp_div_le_expRemUpper {r D : Nat} (hD : 0 < D) (hr : r ≤ D) :
    Real.exp ((r : ℝ) / (D : ℝ)) ≤ (expRemUpperNum r D : ℝ) / (5040 * (D : ℝ) ^ 7) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  set u : ℝ := (r : ℝ) / (D : ℝ)
  have hu_nn : 0 ≤ u := by positivity
  have hu_le1 : u ≤ 1 := (div_le_one hDR).mpr (by exact_mod_cast hr)
  have hb := Real.exp_bound' hu_nn hu_le1 (by omega : 0 < 7)
  have hsum_eq :
      (∑ m ∈ Finset.range 7, u ^ m / (m.factorial : ℝ)) +
        u ^ 7 * (((7 : Nat) : ℝ) + 1) / ((Nat.factorial 7 : ℝ) * (7 : ℝ)) ≤
      (expRemUpperNum r D : ℝ) / (5040 * (D : ℝ) ^ 7) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      expRemUpperNum]
    push_cast
    dsimp only [u]
    have hDne : (D : ℝ) ≠ 0 := hDR.ne'
    have hu7 : 0 ≤ ((r : ℝ) / (D : ℝ)) ^ 7 := by positivity
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5040 * (D : ℝ) ^ 7)]
    have hcoef : (((7 : ℝ) + 1) / (5040 * 7)) ≤ (2 : ℝ) / 5040 := by norm_num
    have hstep : ((r : ℝ) / (D : ℝ)) ^ 7 * (((7 : ℝ) + 1) / (5040 * 7)) ≤
        ((r : ℝ) / (D : ℝ)) ^ 7 * ((2 : ℝ) / 5040) :=
      mul_le_mul_of_nonneg_left hcoef hu7
    have hring :
        ((0 + 1 / 1 + (r : ℝ) / (D : ℝ) / 1 + ((r : ℝ) / (D : ℝ)) ^ 2 / 2 +
            ((r : ℝ) / (D : ℝ)) ^ 3 / 6 + ((r : ℝ) / (D : ℝ)) ^ 4 / 24 +
            ((r : ℝ) / (D : ℝ)) ^ 5 / 120 + ((r : ℝ) / (D : ℝ)) ^ 6 / 720 +
            ((r : ℝ) / (D : ℝ)) ^ 7 * ((2 : ℝ) / 5040)) * (5040 * (D : ℝ) ^ 7)) =
        5040 * (D : ℝ) ^ 7 + 5040 * (r : ℝ) * (D : ℝ) ^ 6 + 2520 * (r : ℝ) ^ 2 * (D : ℝ) ^ 5 +
          840 * (r : ℝ) ^ 3 * (D : ℝ) ^ 4 + 210 * (r : ℝ) ^ 4 * (D : ℝ) ^ 3 +
          42 * (r : ℝ) ^ 5 * (D : ℝ) ^ 2 + 7 * (r : ℝ) ^ 6 * (D : ℝ) + 2 * (r : ℝ) ^ 7 := by
      field_simp [hDne]; ring
    have hrew : ((r : ℝ) / (D : ℝ)) ^ 7 * (7 + 1) / (5040 * 7) =
        ((r : ℝ) / (D : ℝ)) ^ 7 * ((7 + 1) / (5040 * 7)) := by ring
    nlinarith [pow_pos hDR 7]
  exact hb.trans hsum_eq

/-- Pure-`Nat` check certifying `mult * Real.exp (xNum / xDen) ≤ ubNum / ubDen`. -/
def expMulCheckNat (mult xNum xDen ubNum ubDen : Nat) : Bool :=
  if Nat.beq xDen 0 || Nat.beq ubDen 0 then false
  else
    let q := xNum / xDen
    let r := xNum % xDen
    Nat.ble (mult * ubDen * 27182818286 ^ q * expRemUpperNum r xDen)
      (ubNum * 10000000000 ^ q * (5040 * xDen ^ 7))

private lemma nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma nat_blt_true {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  simp [Nat.blt, Nat.ble_eq_true_of_le h]

private lemma nat_blt_false {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · have : a < b := Nat.le_of_ble_eq_true hb; omega

theorem expMulCheckNat_sound {mult xNum xDen ubNum ubDen : Nat}
    (hchk : expMulCheckNat mult xNum xDen ubNum ubDen = true) :
    0 < xDen ∧ 0 < ubDen ∧
      (mult : ℝ) * Real.exp ((xNum : ℝ) / (xDen : ℝ)) ≤ (ubNum : ℝ) / (ubDen : ℝ) := by
  unfold expMulCheckNat at hchk
  have hxD : xDen ≠ 0 := by intro h0; subst h0; simp [Nat.beq] at hchk
  have huD : ubDen ≠ 0 := by intro h0; subst h0; simp [Nat.beq] at hchk
  have hcond : (Nat.beq xDen 0 || Nat.beq ubDen 0) = false := by
    rw [nat_beq_false hxD, nat_beq_false huD]; rfl
  rw [hcond] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hnat : mult * ubDen * 27182818286 ^ (xNum / xDen) * expRemUpperNum (xNum % xDen) xDen ≤
      ubNum * 10000000000 ^ (xNum / xDen) * (5040 * xDen ^ 7) := Nat.le_of_ble_eq_true hchk
  refine ⟨Nat.pos_of_ne_zero hxD, Nat.pos_of_ne_zero huD, ?_⟩
  set q := xNum / xDen
  set r := xNum % xDen
  have hxDR : (0 : ℝ) < (xDen : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hxD
  have huDR : (0 : ℝ) < (ubDen : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero huD
  have hdiv_eq : (xNum : ℝ) / (xDen : ℝ) = (q : ℝ) + (r : ℝ) / (xDen : ℝ) := by
    have hq : xNum = xDen * q + r := (Nat.div_add_mod xNum xDen).symm
    have hqR : (xNum : ℝ) = (xDen : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hq
    rw [hqR]; field_simp [hxDR.ne']
  have he1 : Real.exp 1 ≤ (27182818286 : ℝ) / 10000000000 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hexp_q : Real.exp (q : ℝ) ≤ ((27182818286 : ℝ) / 10000000000) ^ q := by
    rw [show Real.exp (q : ℝ) = (Real.exp 1) ^ q by rw [← Real.exp_nat_mul, mul_one]]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 q
  have hexp_r : Real.exp ((r : ℝ) / (xDen : ℝ)) ≤
      (expRemUpperNum r xDen : ℝ) / (5040 * (xDen : ℝ) ^ 7) :=
    exp_div_le_expRemUpper (Nat.pos_of_ne_zero hxD) (Nat.lt_of_lt_of_le (Nat.mod_lt xNum (Nat.pos_of_ne_zero hxD)) le_rfl).le
  have hprod : Real.exp ((xNum : ℝ) / (xDen : ℝ)) ≤
      ((27182818286 : ℝ) ^ q * (expRemUpperNum r xDen : ℝ)) /
        ((10000000000 : ℝ) ^ q * (5040 * (xDen : ℝ) ^ 7)) := by
    rw [hdiv_eq, Real.exp_add]
    have hmul := mul_le_mul hexp_q hexp_r (Real.exp_pos _).le (by positivity)
    rw [div_pow] at hmul
    convert hmul using 1; ring
  have hnatR :
      (mult : ℝ) * (ubDen : ℝ) * (27182818286 : ℝ) ^ q * (expRemUpperNum r xDen : ℝ) ≤
        (ubNum : ℝ) * (10000000000 : ℝ) ^ q * (5040 * (xDen : ℝ) ^ 7) := by
    exact_mod_cast hnat
  have hden_pos : (0 : ℝ) < (10000000000 : ℝ) ^ q * (5040 * (xDen : ℝ) ^ 7) := by positivity
  calc
    (mult : ℝ) * Real.exp ((xNum : ℝ) / (xDen : ℝ))
        ≤ (mult : ℝ) * (((27182818286 : ℝ) ^ q * (expRemUpperNum r xDen : ℝ)) /
            ((10000000000 : ℝ) ^ q * (5040 * (xDen : ℝ) ^ 7))) :=
          mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ ≤ (ubNum : ℝ) / (ubDen : ℝ) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hden_pos huDR]
          linarith

/-- Pure-`Nat` check verifying `Llo / 16777216 ≤ ln(c / π) ≤ Lhi / 16777216` (for `c ≥ 4`). -/
def lnCDivPiCheck (c Llo Lhi : Nat) : Bool :=
  let d := 67108864
  let expLoNum := 720 * d ^ 6 + 720 * Lhi * d ^ 5 + 360 * Lhi ^ 2 * d ^ 4 + 120 * Lhi ^ 3 * d ^ 3 +
    30 * Lhi ^ 4 * d ^ 2 + 6 * Lhi ^ 5 * d + Lhi ^ 6
  let expLoDen := 720 * d ^ 6
  Nat.ble 4 c &&
    expMulCheckNat 1 Llo 16777216 (c * 10000000) 31415927 &&
    Nat.ble (c * 10000000 * expLoDen ^ 4) (31415926 * expLoNum ^ 4)

theorem lnCDivPiCheck_sound {c Llo Lhi : Nat} (hchk : lnCDivPiCheck c Llo Lhi = true) :
    4 ≤ c ∧
      (-(Lhi : ℝ) / 16777216) ≤ Real.log (Real.pi / (c : ℝ)) ∧
      Real.log (Real.pi / (c : ℝ)) ≤ (-(Llo : ℝ) / 16777216) := by
  unfold lnCDivPiCheck at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hc4_b, hlo_b⟩, hhi_b⟩
  have hc4 : 4 ≤ c := Nat.le_of_ble_eq_true hc4_b
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hpi_lo : (31415926 : ℝ) / 10000000 ≤ Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi ≤ (31415927 : ℝ) / 10000000 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hlog_neg : Real.log (Real.pi / (c : ℝ)) = -Real.log ((c : ℝ) / Real.pi) := by
    rw [Real.log_div Real.pi_pos.ne' hc_pos.ne', Real.log_div hc_pos.ne' Real.pi_pos.ne']; ring
  have hlo_exp := (expMulCheckNat_sound hlo_b).2.2
  simp only [Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat] at hlo_exp
  have hc_div_ge : ((c : ℝ) * 10000000) / 31415927 ≤ (c : ℝ) / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; nlinarith
  have hLlo_le : (Llo : ℝ) / 16777216 ≤ Real.log ((c : ℝ) / Real.pi) :=
    (Real.le_log_iff_exp_le (div_pos hc_pos Real.pi_pos)).mpr (hlo_exp.trans hc_div_ge)
  have hhi_nat := Nat.le_of_ble_eq_true hhi_b
  have hEQ : ((720 * 67108864 ^ 6 + 720 * Lhi * 67108864 ^ 5 + 360 * Lhi ^ 2 * 67108864 ^ 4 +
      120 * Lhi ^ 3 * 67108864 ^ 3 + 30 * Lhi ^ 4 * 67108864 ^ 2 + 6 * Lhi ^ 5 * 67108864 + Lhi ^ 6 : Nat) : Rat) /
      ((720 * 67108864 ^ 6 : Nat) : Rat) = expLowerRat 7 ((Lhi : Rat) / 67108864) := by
    unfold expLowerRat
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  have hhi_Q : ((c : Rat) * 10000000) / 31415926 ≤ (expLowerRat 7 ((Lhi : Rat) / 67108864)) ^ 4 := by
    rw [← hEQ, div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hcast : ((c * 10000000 * (720 * 67108864 ^ 6) ^ 4 : Nat) : Rat) ≤
        ((31415926 * (720 * 67108864 ^ 6 + 720 * Lhi * 67108864 ^ 5 + 360 * Lhi ^ 2 * 67108864 ^ 4 +
          120 * Lhi ^ 3 * 67108864 ^ 3 + 30 * Lhi ^ 4 * 67108864 ^ 2 + 6 * Lhi ^ 5 * 67108864 +
          Lhi ^ 6) ^ 4 : Nat) : Rat) := by exact_mod_cast hhi_nat
    push_cast at hcast ⊢; linarith
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((Lhi : Rat) / 67108864) : ℝ) := by
    rw [← hEQ]; positivity
  have hpow := pow_le_pow_left₀ hlow_nn (expLowerRat_le_exp (by positivity : (0 : Rat) ≤ (Lhi : Rat) / 67108864) 7) 4
  have hexp4 : (Real.exp (((Lhi : Rat) / 67108864 : Rat) : ℝ)) ^ 4 = Real.exp ((Lhi : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hc_div_le : (c : ℝ) / Real.pi ≤ ((c : ℝ) * 10000000) / 31415926 := by
    rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; nlinarith
  have hhi_R : ((c : ℝ) * 10000000) / 31415926 ≤ ((expLowerRat 7 ((Lhi : Rat) / 67108864) : ℝ)) ^ 4 := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hhi_Q
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using h'
  have hLhi_ge : Real.log ((c : ℝ) / Real.pi) ≤ (Lhi : ℝ) / 16777216 :=
    (Real.log_le_iff_le_exp (div_pos hc_pos Real.pi_pos)).mpr ((hc_div_le.trans hhi_R).trans (hpow.trans_eq hexp4))
  rw [hlog_neg]
  exact ⟨hc4, by linarith, by linarith⟩



/-! ## Section 5: Shifted-Threshold Balanced-LLL (`shifted_balanced_lll_prod_le`) -/

private noncomputable def posCntW (w : Nat → ℝ) (j : Nat) : Nat :=
  ((Finset.Icc 1 j).filter (fun i => 0 < w i)).card

private lemma posCntW_succ_pos {w : Nat → ℝ} {j : Nat} (hj : 0 < w (j + 1)) :
    posCntW w (j + 1) = posCntW w j + 1 := by
  unfold posCntW
  have hset : (Finset.Icc 1 (j + 1)).filter (fun i => 0 < w i) =
      insert (j + 1) ((Finset.Icc 1 j).filter (fun i => 0 < w i)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; constructor
    · rintro ⟨⟨h1, h2⟩, hw⟩
      by_cases heq : i = j + 1
      · exact Or.inl heq
      · exact Or.inr ⟨⟨h1, by omega⟩, hw⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hw⟩)
      · exact ⟨⟨by omega, le_rfl⟩, hj⟩
      · exact ⟨⟨by omega, by omega⟩, hw⟩
  have hnot : j + 1 ∉ (Finset.Icc 1 j).filter (fun i => 0 < w i) := by
    simp only [Finset.mem_filter, Finset.mem_Icc, not_and]; omega
  rw [hset, Finset.card_insert_of_notMem hnot]

private lemma posCntW_mono {w : Nat → ℝ} {j₁ j₂ : Nat} (h : j₁ ≤ j₂) :
    posCntW w j₁ ≤ posCntW w j₂ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

private lemma posCntW_strict_on_pos {w : Nat → ℝ} {j₁ j₂ : Nat} (h : j₁ < j₂) (hw : 0 < w j₂) :
    posCntW w j₁ < posCntW w j₂ := by
  have h1 := posCntW_mono (w := w) (show j₁ ≤ j₂ - 1 by omega)
  have h2 : posCntW w j₂ = posCntW w (j₂ - 1) + 1 := by
    conv_lhs => rw [show j₂ = (j₂ - 1) + 1 by omega]
    exact posCntW_succ_pos (by simpa [show (j₂ - 1) + 1 = j₂ by omega] using hw)
  omega

private lemma w_le_posCntW_mul {s : Nat} {α : ℝ} (hα : 0 < α) {w : Nat → ℝ}
    (hw0 : w 0 ≤ 0) (hstep : ∀ i < s - 1, w (i + 1) ≤ w i + α) :
    ∀ j < s, w j ≤ (posCntW w j : ℝ) * α
  | 0, _ => by simp [posCntW]; exact hw0
  | j + 1, hj => by
    by_cases hpos : 0 < w (j + 1)
    · rw [posCntW_succ_pos hpos]
      have ih := w_le_posCntW_mul hα hw0 hstep j (by omega)
      have hs := hstep j (by omega)
      push_cast; linarith
    · have hle0 : w (j + 1) ≤ 0 := not_lt.mp hpos
      have hnn : (0 : ℝ) ≤ (posCntW w (j + 1) : ℝ) * α := by positivity
      linarith

private noncomputable def nonposCntW (w : Nat → ℝ) (s j : Nat) : Nat :=
  ((Finset.Ico j s).filter (fun i => w i ≤ 0)).card

private lemma nonposCntW_pred_nonpos {w : Nat → ℝ} {s j : Nat} (hj : j < s) (hw : w j ≤ 0) :
    nonposCntW w s j = nonposCntW w s (j + 1) + 1 := by
  unfold nonposCntW
  have hset : (Finset.Ico j s).filter (fun i => w i ≤ 0) =
      insert j ((Finset.Ico (j + 1) s).filter (fun i => w i ≤ 0)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]; constructor
    · rintro ⟨⟨h1, h2⟩, hwi⟩
      by_cases heq : i = j
      · exact Or.inl heq
      · exact Or.inr ⟨⟨by omega, h2⟩, hwi⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hwi⟩)
      · exact ⟨⟨le_rfl, hj⟩, hw⟩
      · exact ⟨⟨by omega, h2⟩, hwi⟩
  have hnot : j ∉ (Finset.Ico (j + 1) s).filter (fun i => w i ≤ 0) := by
    simp only [Finset.mem_filter, Finset.mem_Ico, not_and]; omega
  rw [hset, Finset.card_insert_of_notMem hnot]

private lemma nonposCntW_anti {w : Nat → ℝ} {s j₁ j₂ : Nat} (h : j₁ ≤ j₂) :
    nonposCntW w s j₂ ≤ nonposCntW w s j₁ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left h))

private lemma nonposCntW_strict_on_nonpos {w : Nat → ℝ} {s j₁ j₂ : Nat}
    (h : j₁ < j₂) (hj₁ : j₁ < s) (hw₁ : w j₁ ≤ 0) :
    nonposCntW w s j₂ < nonposCntW w s j₁ := by
  have h1 := nonposCntW_anti (w := w) (s := s) (show j₁ + 1 ≤ j₂ by omega)
  have h2 := nonposCntW_pred_nonpos hj₁ hw₁
  omega

private lemma neg_w_le_tau_add_nonposCntW {s : Nat} (hs : 1 ≤ s) {α τ : ℝ} (hα : 0 < α) (hατ : α ≤ τ)
    {w : Nat → ℝ} (htrim : -τ ≤ w (s - 1)) (hstep : ∀ i < s - 1, w (i + 1) ≤ w i + α) :
    ∀ k < s, w (s - 1 - k) ≤ 0 → -w (s - 1 - k) ≤ τ + ((nonposCntW w s (s - 1 - k) - 1 : Nat) : ℝ) * α
  | 0, _, _ => by
    simp only [Nat.sub_zero]
    have hnn : (0 : ℝ) ≤ ((nonposCntW w s (s - 1) - 1 : Nat) : ℝ) * α := by positivity
    linarith
  | k + 1, hk, hwnp => by
    let j := s - 1 - (k + 1)
    have hj_succ : j + 1 = s - 1 - k := by omega
    change -w j ≤ τ + ((nonposCntW w s j - 1 : Nat) : ℝ) * α
    have hst := hstep j (by omega)
    rw [hj_succ] at hst
    have hpred := nonposCntW_pred_nonpos (w := w) (s := s) (j := j) (by omega) hwnp
    by_cases hnext : w (s - 1 - k) ≤ 0
    · have ih := neg_w_le_tau_add_nonposCntW hs hα hατ htrim hstep k (by omega) hnext
      have hpos_next : 1 ≤ nonposCntW w s (j + 1) := by
        rw [hj_succ]
        have hmem : s - 1 - k ∈ (Finset.Ico (s - 1 - k) s).filter (fun i => w i ≤ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hnext⟩
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      rw [hpred, Nat.add_sub_cancel, hj_succ]
      have hcast : (nonposCntW w s (s - 1 - k) : ℝ) = ((nonposCntW w s (s - 1 - k) - 1 : Nat) : ℝ) + 1 := by
        rw [← hj_succ]; exact_mod_cast (Nat.sub_add_cancel hpos_next).symm
      nlinarith
    · have hpos_next : 0 < w (s - 1 - k) := not_le.mp hnext
      have hnn : (0 : ℝ) ≤ ((nonposCntW w s j - 1 : Nat) : ℝ) * α := by positivity
      linarith

private lemma sum_Icc_sub_one (n : Nat) :
    (∑ k ∈ Finset.Icc 1 n, ((k - 1 : Nat) : ℝ)) = ((n * (n - 1) : Nat) : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      push_cast; ring

theorem shifted_balanced_lll_prod_le {s c : Nat} (hs : 2 ≤ s) (hc5 : 5 ≤ c)
    {gsRatio : Nat → ℝ} {Γ : ℝ}
    (hpos : ∀ u < s, 0 < gsRatio u)
    (hr0 : gsRatio 0 = 1)
    (hlll : ∀ u < s - 1, ((37 : ℝ) / 50) * gsRatio u ≤ gsRatio (u + 1))
    (htrim : gsRatio (s - 1) ≤ 1)
    (hΓ : 0 < Γ)
    (hherm : (1 : ℝ) ≤ Γ ^ (2 * s) * ∏ u ∈ Finset.range s, gsRatio u) :
    ∃ m < s,
      (∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) ≤
          ((2173 : ℝ) / 2000) ^ (s - 1 - m) *
            ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k)) ∧
      (∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) ≤
          ((2173 : ℝ) / 2000) ^ (s - 1) * Γ ^ s *
            Real.exp ((-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
              (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  set α : ℝ := Real.log ((50 : ℝ) / 37)
  set τ : ℝ := Real.log ((c : ℝ) / Real.pi)
  have hα_pos : 0 < α := Real.log_pos (by norm_num)
  have hατ : α ≤ τ := by
    apply Real.log_le_log (by norm_num)
    have hpi_lt : Real.pi < (3.15 : ℝ) := by have := Real.pi_lt_d20; linarith
    have hc5R : (5 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc5
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    nlinarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le hα_pos hατ
  set y : Nat → ℝ := fun u => -Real.log (gsRatio u)
  set w : Nat → ℝ := fun u => y u - τ
  have hw0 : w 0 ≤ 0 := by simp [w, y, hr0]; linarith
  have hw_step : ∀ i < s - 1, w (i + 1) ≤ w i + α := fun i hi => by
    have h1 := hpos i (by omega)
    have h2 := hpos (i + 1) (by omega)
    have hdiv : gsRatio i / gsRatio (i + 1) ≤ (50 : ℝ) / 37 := by
      rw [div_le_iff₀ h2]; linarith [hlll i hi]
    have hlog := Real.log_le_log (div_pos h1 h2) hdiv
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    dsimp only [w, y, α]; linarith
  have hw_trim : -τ ≤ w (s - 1) := by
    have : Real.log (gsRatio (s - 1)) ≤ 0 := Real.log_nonpos (hpos (s - 1) (by omega)).le htrim
    dsimp only [w, y]; linarith
  set Ipos : Finset Nat := (Finset.Ico 1 s).filter (fun j => 0 < w j)
  set Ineg : Finset Nat := (Finset.Ico 1 s).filter (fun j => ¬ (0 < w j))
  set m : Nat := Ipos.card
  have hm_le : m ≤ s - 1 := by
    have := Finset.card_filter_le (Finset.Ico 1 s) (fun j => 0 < w j)
    simpa [m, Nat.card_Ico] using this
  have hdisj : Disjoint Ipos Ineg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : Ipos ∪ Ineg = Finset.Ico 1 s := Finset.filter_union_filter_not_eq _ _
  have hcard_neg : Ineg.card = s - 1 - m := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Nat.card_Ico] at htot; omega
  have hprod_split :
      ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) =
        (∏ j ∈ Ineg, theta3 ((c : ℝ) * gsRatio j)) * (∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j)) := by
    rw [← hunion, Finset.prod_union hdisj, mul_comm]
  have hneg_le : ∏ j ∈ Ineg, theta3 ((c : ℝ) * gsRatio j) ≤ ((2173 : ℝ) / 2000) ^ (s - 1 - m) := by
    calc
      ∏ j ∈ Ineg, theta3 ((c : ℝ) * gsRatio j)
          ≤ ∏ _j ∈ Ineg, ((2173 : ℝ) / 2000) := by
            refine prod_le_prod_nn _ (fun j hj => ?_) (fun j hj => ?_)
            · have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
              exact (theta3_pos (mul_pos hc_pos (hpos j hjs))).le
            · have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
              have hwnp : w j ≤ 0 := not_lt.mp (Finset.mem_filter.mp hj).2
              have hge_pi : Real.pi ≤ (c : ℝ) * gsRatio j := by
                have h1 : Real.log ((c : ℝ) / Real.pi) + Real.log (gsRatio j) ≥ 0 := by
                  dsimp only [w, y, τ] at hwnp; linarith
                have h2 : 1 ≤ ((c : ℝ) / Real.pi) * gsRatio j := by
                  rw [← Real.log_mul (div_pos hc_pos Real.pi_pos).ne' (hpos j hjs).ne'] at h1
                  exact (Real.log_nonneg_iff (mul_pos (div_pos hc_pos Real.pi_pos) (hpos j hjs))).mp h1
                have h3 := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
                have h4 : Real.pi * (((c : ℝ) / Real.pi) * gsRatio j) = (c : ℝ) * gsRatio j := by
                  field_simp [Real.pi_pos.ne']
                linarith
              exact (theta3_antitone Real.pi_pos hge_pi).trans theta3_pi_le
      _ = ((2173 : ℝ) / 2000) ^ (s - 1 - m) := by rw [Finset.prod_const, hcard_neg]
  refine ⟨m, by omega, ?_, ?_⟩
  · have hbij : ∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j) ≤
        ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) := by
      have hinj : Set.InjOn (posCntW w) (Ipos : Set Nat) := by
        intro j₁ hj₁ j₂ hj₂ heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact (posCntW_strict_on_pos hlt (Finset.mem_filter.mp hj₂).2).ne heq
        · exact (posCntW_strict_on_pos hgt (Finset.mem_filter.mp hj₁).2).ne heq.symm
      have hmaps : Finset.image (posCntW w) Ipos = Finset.Icc 1 m := by
        apply Finset.eq_of_subset_of_card_le
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
          have hpos_j := (Finset.mem_filter.mp hj).2
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjI.1, le_rfl⟩, hpos_j⟩⟩
          · exact Finset.card_le_card (Finset.filter_subset_filter _ fun x hx =>
              Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩)
        · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
      have hstep_pos : ∀ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j) ≤
          theta3 (Real.pi * ((37 : ℝ) / 50) ^ posCntW w j) := by
        intro j hj
        have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
        have hw_le := w_le_posCntW_mul hα_pos hw0 hw_step j hjs
        have harg : Real.pi * ((37 : ℝ) / 50) ^ posCntW w j ≤ (c : ℝ) * gsRatio j := by
          have hexp_eq : ((37 : ℝ) / 50) ^ posCntW w j = Real.exp (-((posCntW w j : ℝ) * α)) := by
            rw [show -((posCntW w j : ℝ) * α) = (posCntW w j : Nat) * (-α) by ring, Real.exp_nat_mul,
              Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < (50 : ℝ) / 37)]
            norm_num
          have hcg : (c : ℝ) * gsRatio j = Real.pi * Real.exp (-w j) := by
            dsimp only [w, y, τ]
            rw [show -(-Real.log (gsRatio j) - Real.log ((c : ℝ) / Real.pi)) =
              Real.log (gsRatio j) + Real.log ((c : ℝ) / Real.pi) by ring,
              Real.exp_add, Real.exp_log (hpos j hjs), Real.exp_log (div_pos hc_pos Real.pi_pos)]
            field_simp [Real.pi_pos.ne']
          rw [hexp_eq, hcg]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) Real.pi_pos.le
        exact theta3_antitone (by positivity) harg
      calc
        ∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j)
            ≤ ∏ j ∈ Ipos, theta3 (Real.pi * ((37 : ℝ) / 50) ^ posCntW w j) :=
              prod_le_prod_nn _ (fun j hj => (theta3_pos (mul_pos hc_pos
                (hpos j (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2))).le) hstep_pos
        _ = ∏ k ∈ Finset.image (posCntW w) Ipos, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) :=
              (Finset.prod_image (f := fun k => theta3 (Real.pi * ((37 : ℝ) / 50) ^ k))
                (fun a ha b hb h => hinj ha hb h)).symm
        _ = ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) := by rw [hmaps]
    rw [hprod_split]
    exact mul_le_mul hneg_le hbij (Finset.prod_nonneg fun j hj => (theta3_pos (mul_pos hc_pos
      (hpos j (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2))).le) (by positivity)
  · have hsum_y_le : ∑ j ∈ Finset.Ico 1 s, y j ≤ 2 * (s : ℝ) * Real.log Γ := by
      have hprod_pos : 0 < ∏ u ∈ Finset.range s, gsRatio u :=
        Finset.prod_pos fun u hu => hpos u (Finset.mem_range.mp hu)
      have hlog := Real.log_le_log zero_lt_one hherm
      rw [Real.log_one, Real.log_mul (pow_pos hΓ (2 * s)).ne' hprod_pos.ne', Real.log_pow,
        Real.log_prod (fun u hu => (hpos u (Finset.mem_range.mp hu)).ne')] at hlog
      have hrange_eq : ∑ u ∈ Finset.range s, Real.log (gsRatio u) =
          ∑ j ∈ Finset.Ico 1 s, Real.log (gsRatio j) := by
        have hsplit : Finset.range s = insert 0 (Finset.Ico 1 s) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp), hr0, Real.log_one, zero_add]
      rw [hrange_eq] at hlog
      have hneg_sum : ∑ j ∈ Finset.Ico 1 s, y j = -(∑ j ∈ Finset.Ico 1 s, Real.log (gsRatio j)) := by
        simp [y, Finset.sum_neg_distrib]
      push_cast at hlog; linarith
    have hsum_neg : ∑ j ∈ Ineg, (-w j) ≤
        ((s - 1 - m : Nat) : ℝ) * τ + (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * α := by
      set nm := s - 1 - m
      have hinj : Set.InjOn (nonposCntW w s) (Ineg : Set Nat) := by
        intro j₁ hj₁ j₂ hj₂ heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact (nonposCntW_strict_on_nonpos hlt (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₁).1).2
            (not_lt.mp (Finset.mem_filter.mp hj₁).2)).ne heq.symm
        · exact (nonposCntW_strict_on_nonpos hgt (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₂).1).2
            (not_lt.mp (Finset.mem_filter.mp hj₂).2)).ne heq
      have hmaps : Finset.image (nonposCntW w s) Ineg = Finset.Icc 1 nm := by
        apply Finset.eq_of_subset_of_card_le
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
          have hnp := not_lt.mp (Finset.mem_filter.mp hj).2
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hjI.2⟩, hnp⟩⟩
          · rw [← hcard_neg]
            exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left hjI.1)
              |>.trans (by intro x hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
                not_lt.mpr (Finset.mem_filter.mp hx).2⟩))
        · rw [Finset.card_image_of_injOn hinj, hcard_neg, Nat.card_Icc]; omega
      calc
        ∑ j ∈ Ineg, (-w j)
            ≤ ∑ j ∈ Ineg, (τ + ((nonposCntW w s j - 1 : Nat) : ℝ) * α) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
              have hnp := not_lt.mp (Finset.mem_filter.mp hj).2
              have hrew : s - 1 - (s - 1 - j) = j := by omega
              have hb := neg_w_le_tau_add_nonposCntW (by omega) hα_pos hατ hw_trim hw_step
                (s - 1 - j) (by omega) (by rwa [hrew])
              rwa [hrew] at hb
        _ = ∑ k ∈ Finset.image (nonposCntW w s) Ineg, (τ + ((k - 1 : Nat) : ℝ) * α) :=
              (Finset.sum_image (f := fun k => τ + ((k - 1 : Nat) : ℝ) * α)
                (fun a ha b hb h => hinj ha hb h)).symm
        _ = ∑ k ∈ Finset.Icc 1 nm, (τ + ((k - 1 : Nat) : ℝ) * α) := by rw [hmaps]
        _ = (nm : ℝ) * τ + ((nm * (nm - 1) : Nat) : ℝ) / 2 * α := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                ← Finset.sum_mul, sum_Icc_sub_one]
              simp only [Nat.add_sub_cancel]
        _ = ((s - 1 - m : Nat) : ℝ) * τ + (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * α := by
              have hnm : nm - 1 = s - 2 - m := by dsimp only [nm]; omega
              rw [hnm]
    have hsum_pos_le : ∑ j ∈ Ipos, w j ≤
        2 * (s : ℝ) * Real.log Γ - (m : ℝ) * τ + (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * α := by
      have htot_w : ∑ j ∈ Finset.Ico 1 s, w j = (∑ j ∈ Ipos, w j) + (∑ j ∈ Ineg, w j) := by
        rw [← hunion, Finset.sum_union hdisj]
      have htot_y : ∑ j ∈ Finset.Ico 1 s, w j = (∑ j ∈ Finset.Ico 1 s, y j) - ((s - 1 : Nat) : ℝ) * τ := by
        simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hneg_eq : ∑ j ∈ Ineg, (-w j) = -(∑ j ∈ Ineg, w j) := Finset.sum_neg_distrib (f := w)
      have hm_cast : ((s - 1 - m : Nat) : ℝ) = ((s - 1 : Nat) : ℝ) - (m : ℝ) := by
        rw [Nat.cast_sub hm_le]
      rw [hm_cast] at hsum_neg
      linarith
    have hpos_prod : ∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j) ≤
        ((2173 : ℝ) / 2000) ^ m * Real.exp ((∑ j ∈ Ipos, w j) / 2) := by
      calc
        ∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j)
            ≤ ∏ j ∈ Ipos, (((2173 : ℝ) / 2000) * Real.exp (w j / 2)) := by
              refine prod_le_prod_nn _ (fun j hj => (theta3_pos (mul_pos hc_pos
                (hpos j (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2))).le) fun j hj => ?_
              have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
              have hw_pos : 0 < w j := (Finset.mem_filter.mp hj).2
              have hcg : (c : ℝ) * gsRatio j = Real.pi * Real.exp (-w j) := by
                dsimp only [w, y, τ]
                rw [show -(-Real.log (gsRatio j) - Real.log ((c : ℝ) / Real.pi)) =
                  Real.log (gsRatio j) + Real.log ((c : ℝ) / Real.pi) by ring,
                  Real.exp_add, Real.exp_log (hpos j hjs), Real.exp_log (div_pos hc_pos Real.pi_pos)]
                field_simp [Real.pi_pos.ne']
              rw [hcg]
              exact (theta3_mul_exp_neg_le Real.pi_pos hw_pos.le).trans
                (mul_le_mul_of_nonneg_right theta3_pi_le (Real.exp_pos _).le)
        _ = ((2173 : ℝ) / 2000) ^ m * Real.exp ((∑ j ∈ Ipos, w j) / 2) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.sum_div]
    have hpow_merge : ((2173 : ℝ) / 2000) ^ (s - 1 - m) * ((2173 : ℝ) / 2000) ^ m =
        ((2173 : ℝ) / 2000) ^ (s - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    have hexp_split :
        Real.exp ((2 * (s : ℝ) * Real.log Γ - (m : ℝ) * τ +
            (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * α) / 2) =
          Γ ^ s * Real.exp ((-(m : ℝ) * τ + (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * α) / 2) := by
      rw [show (2 * (s : ℝ) * Real.log Γ - (m : ℝ) * τ +
          (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * α) / 2 =
        (s : ℝ) * Real.log Γ + (-(m : ℝ) * τ + (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * α) / 2 by ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_log hΓ]
    rw [hprod_split]
    calc
      (∏ j ∈ Ineg, theta3 ((c : ℝ) * gsRatio j)) * (∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j))
          ≤ ((2173 : ℝ) / 2000) ^ (s - 1 - m) * (((2173 : ℝ) / 2000) ^ m * Real.exp ((∑ j ∈ Ipos, w j) / 2)) :=
            mul_le_mul hneg_le hpos_prod (Finset.prod_nonneg fun j hj => (theta3_pos (mul_pos hc_pos
              (hpos j (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2))).le) (by positivity)
      _ = ((2173 : ℝ) / 2000) ^ (s - 1) * Real.exp ((∑ j ∈ Ipos, w j) / 2) := by
            rw [← mul_assoc, hpow_merge]
      _ ≤ ((2173 : ℝ) / 2000) ^ (s - 1) *
            Real.exp ((2 * (s : ℝ) * Real.log Γ - (m : ℝ) * τ +
              (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * α) / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = ((2173 : ℝ) / 2000) ^ (s - 1) * Γ ^ s *
            Real.exp ((-(m : ℝ) * τ + (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * α) / 2) := by
            rw [hexp_split]; ring


private theorem exp_ge_of_nat_frac {x : ℝ} (k : Nat) (r B : ℝ) (hr : 0 ≤ r)
    (hx : (k : ℝ) + r ≤ x)
    (hB : B ≤ ((2718 : ℝ) / 1000) ^ k * (1 + r)) :
    B ≤ Real.exp x := by
  have he : ((2718 : ℝ) / 1000) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have hk : ((2718 : ℝ) / 1000) ^ k ≤ Real.exp (k : ℝ) := by
    rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one]]
    exact pow_le_pow_left₀ (by norm_num) he k
  have h1r : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have hprod : ((2718 : ℝ) / 1000) ^ k * (1 + r) ≤ Real.exp ((k : ℝ) + r) := by
    rw [Real.exp_add]
    exact mul_le_mul hk h1r (by linarith) (Real.exp_pos _).le
  exact (hB.trans hprod).trans (Real.exp_le_exp.mpr hx)

private theorem theta3_pi_alpha_k1 :
    theta3 (Real.pi * ((50 : ℝ) / 37) ^ 1) ≤ (1030 : ℝ) / 1000 := by
  have hpi : (314159 : ℝ) / 100000 ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hexp : (67 : ℝ) ≤ Real.exp (Real.pi * ((50 : ℝ) / 37) ^ 1) := by
    apply exp_ge_of_nat_frac 4 ((24 : ℝ) / 100) 67 (by norm_num)
    · push_cast; linarith
    · norm_num
  have h := theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < (67 : ℝ)) hexp
  have hnum : (1 : ℝ) + 2 * (67 : ℝ) ^ 2 / ((67 : ℝ) ^ 3 - 1) ≤ (1030 : ℝ) / 1000 := by norm_num
  exact h.trans hnum

private theorem theta3_pi_alpha_k2 :
    theta3 (Real.pi * ((50 : ℝ) / 37) ^ 2) ≤ (1008 : ℝ) / 1000 := by
  have hpi : (314159 : ℝ) / 100000 ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hexp : (256 : ℝ) ≤ Real.exp (Real.pi * ((50 : ℝ) / 37) ^ 2) := by
    apply exp_ge_of_nat_frac 5 ((73 : ℝ) / 100) 256 (by norm_num)
    · push_cast; linarith
    · norm_num
  have h := theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < (256 : ℝ)) hexp
  have hnum : (1 : ℝ) + 2 * (256 : ℝ) ^ 2 / ((256 : ℝ) ^ 3 - 1) ≤ (1008 : ℝ) / 1000 := by norm_num
  exact h.trans hnum

private theorem theta3_pi_alpha_k3 :
    theta3 (Real.pi * ((50 : ℝ) / 37) ^ 3) ≤ (10011 : ℝ) / 10000 := by
  have hpi : (314159 : ℝ) / 100000 ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hexp : (1900 : ℝ) ≤ Real.exp (Real.pi * ((50 : ℝ) / 37) ^ 3) := by
    apply exp_ge_of_nat_frac 7 ((75 : ℝ) / 100) 1900 (by norm_num)
    · push_cast; linarith
    · norm_num
  have h := theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < (1900 : ℝ)) hexp
  have hnum : (1 : ℝ) + 2 * (1900 : ℝ) ^ 2 / ((1900 : ℝ) ^ 3 - 1) ≤ (10011 : ℝ) / 10000 := by norm_num
  exact h.trans hnum

private theorem theta3_pi_alpha_k4 :
    theta3 (Real.pi * ((50 : ℝ) / 37) ^ 4) ≤ (100007 : ℝ) / 100000 := by
  have hpi : (314159 : ℝ) / 100000 ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hexp : (32000 : ℝ) ≤ Real.exp (Real.pi * ((50 : ℝ) / 37) ^ 4) := by
    apply exp_ge_of_nat_frac 10 ((47 : ℝ) / 100) 32000 (by norm_num)
    · push_cast; linarith
    · norm_num
  have h := theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < (32000 : ℝ)) hexp
  have hnum : (1 : ℝ) + 2 * (32000 : ℝ) ^ 2 / ((32000 : ℝ) ^ 3 - 1) ≤ (100007 : ℝ) / 100000 := by norm_num
  exact h.trans hnum

private theorem theta3_pi_alpha_ge5 {k : Nat} (hk : 5 ≤ k) :
    theta3 (Real.pi * ((50 : ℝ) / 37) ^ k) ≤ (1000003 : ℝ) / 1000000 := by
  have hpi : (314159 : ℝ) / 100000 ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hpow_ge : ((50 : ℝ) / 37) ^ 5 ≤ ((50 : ℝ) / 37) ^ k :=
    pow_le_pow_right₀ (by norm_num) hk
  have harg_le : Real.pi * ((50 : ℝ) / 37) ^ 5 ≤ Real.pi * ((50 : ℝ) / 37) ^ k :=
    mul_le_mul_of_nonneg_left hpow_ge Real.pi_pos.le
  have hanti := theta3_antitone (by positivity) harg_le
  have hexp : (1000000 : ℝ) ≤ Real.exp (Real.pi * ((50 : ℝ) / 37) ^ 5) := by
    have he2 : ((73 : ℝ) / 10) ≤ Real.exp 2 := by
      have he : ((2718 : ℝ) / 1000) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
      have hsq : ((2718 : ℝ) / 1000) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
      rw [← Real.exp_nat_mul] at hsq
      have h73 : ((73 : ℝ) / 10) ≤ ((2718 : ℝ) / 1000) ^ 2 := by norm_num
      simpa using h73.trans hsq
    have h14 : (1000000 : ℝ) ≤ Real.exp 14 := by
      have hp := pow_le_pow_left₀ (by norm_num) he2 7
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    exact h14.trans (Real.exp_le_exp.mpr (by linarith))
  have h5 := theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < (1000000 : ℝ)) hexp
  have hnum : (1 : ℝ) + 2 * (1000000 : ℝ) ^ 2 / ((1000000 : ℝ) ^ 3 - 1) ≤ (1000003 : ℝ) / 1000000 := by norm_num
  exact (hanti.trans h5).trans hnum

private lemma prod_le_prod_nn_s {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hps_le hps_nn (hfa.trans hga)

private theorem prod_theta3_pi_dual_le {m : Nat} (hm : m ≤ 100) :
    ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((50 : ℝ) / 37) ^ k) ≤ (1040 : ℝ) / 1000 := by
  let ub : Nat → ℝ := fun k =>
    if k = 1 then (1030 : ℝ) / 1000
    else if k = 2 then (1008 : ℝ) / 1000
    else if k = 3 then (10011 : ℝ) / 10000
    else if k = 4 then (100007 : ℝ) / 100000
    else (1000003 : ℝ) / 1000000
  have h1 : ∀ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((50 : ℝ) / 37) ^ k) ≤ ub k := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    dsimp only [ub]
    by_cases h1 : k = 1
    · subst h1; simpa using theta3_pi_alpha_k1
    · by_cases h2 : k = 2
      · subst h2; simpa using theta3_pi_alpha_k2
      · by_cases h3 : k = 3
        · subst h3; simpa using theta3_pi_alpha_k3
        · by_cases h4 : k = 4
          · subst h4; simpa using theta3_pi_alpha_k4
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            exact theta3_pi_alpha_ge5 (by omega)
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 100 := Finset.Icc_subset_Icc_right hm
  have hnn : ∀ k ∈ Finset.Icc 1 m, 0 ≤ theta3 (Real.pi * ((50 : ℝ) / 37) ^ k) :=
    fun k _ => (theta3_pos (by positivity)).le
  have hge1 : ∀ k ∈ Finset.Icc 1 100, (1 : ℝ) ≤ ub k := by
    intro k _; dsimp only [ub]; split_ifs <;> norm_num
  have hprod_le_100 : ∏ k ∈ Finset.Icc 1 m, ub k ≤ ∏ k ∈ Finset.Icc 1 100, ub k := by
    have hunion : Finset.Icc 1 100 = Finset.Icc 1 m ∪ Finset.Icc (m + 1) 100 := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) 100) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hunion, Finset.prod_union hdisj]
    have hp1 : 0 ≤ ∏ k ∈ Finset.Icc 1 m, ub k :=
      Finset.prod_nonneg fun k hk => by linarith [hge1 k (hsub hk)]
    have hp2 : (1 : ℝ) ≤ ∏ k ∈ Finset.Icc (m + 1) 100, ub k := by
      calc
        (1 : ℝ) = ∏ _k ∈ Finset.Icc (m + 1) 100, (1 : ℝ) := by simp
        _ ≤ ∏ k ∈ Finset.Icc (m + 1) 100, ub k :=
          prod_le_prod_nn_s _ (fun _ _ => by norm_num) fun k hk =>
            hge1 k (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)
    nlinarith
  have hsplit : Finset.Icc 1 100 = insert 1 (insert 2 (insert 3 (insert 4 (Finset.Icc 5 100)))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have heval100 : ∏ k ∈ Finset.Icc 1 100, ub k ≤ (1040 : ℝ) / 1000 := by
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have htail : ∏ k ∈ Finset.Icc 5 100, ub k = ((1000003 : ℝ) / 1000000) ^ 96 := by
      have hcongr : ∀ k ∈ Finset.Icc 5 100, ub k = (1000003 : ℝ) / 1000000 := by
        intro k hk; have := (Finset.mem_Icc.mp hk).1
        dsimp only [ub]; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Icc]
    rw [htail]
    have h96 : ((1000003 : ℝ) / 1000000) ^ 96 ≤ (10003 : ℝ) / 10000 := by
      have hbase : ((1000003 : ℝ) / 1000000) ≤ Real.exp ((3 : ℝ) / 1000000) := by
        have := Real.add_one_le_exp ((3 : ℝ) / 1000000); linarith
      have hpow := pow_le_pow_left₀ (by norm_num) hbase 96
      rw [← Real.exp_nat_mul] at hpow
      have hexp96 : Real.exp ((96 : Nat) * ((3 : ℝ) / 1000000)) ≤ (10003 : ℝ) / 10000 := by
        have h1 : (96 : Nat) * ((3 : ℝ) / 1000000) ≤ (288 : ℝ) / 1000000 := by norm_num
        have h2 := Real.exp_bound' (x := (288 : ℝ) / 1000000) (n := 3) (by norm_num) (by norm_num) (by omega)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
        have h3 := (Real.exp_le_exp.mpr h1).trans h2
        norm_num at h3 ⊢; linarith
      exact hpow.trans hexp96
    have hu1 : ub 1 = (1030 : ℝ) / 1000 := by simp [ub]
    have hu2 : ub 2 = (1008 : ℝ) / 1000 := by simp [ub]
    have hu3 : ub 3 = (10011 : ℝ) / 10000 := by simp [ub]
    have hu4 : ub 4 = (100007 : ℝ) / 100000 := by simp [ub]
    rw [hu1, hu2, hu3, hu4]
    linarith
  exact (prod_le_prod_nn_s _ hnn h1).trans (hprod_le_100.trans heval100)

theorem prod_theta3_pi_alpha_le {m : Nat} (hm : m ≤ 100) :
    ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) ≤
      ((1040 : ℝ) / 1000) * Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * ((5051776 : ℝ) / 16777216)) := by
  have hdual : ∀ k ∈ Finset.Icc 1 m,
      theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) =
        Real.exp ((k : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) * theta3 (Real.pi * ((50 : ℝ) / 37) ^ k) := by
    intro k _
    rw [theta3_eq_dual (by positivity : 0 < Real.pi * ((37 : ℝ) / 50) ^ k)]
    have harg1 : Real.pi / (Real.pi * ((37 : ℝ) / 50) ^ k) = ((50 : ℝ) / 37) ^ k := by
      rw [div_pow, div_pow]; field_simp [Real.pi_pos.ne']
    have harg2 : Real.pi ^ 2 / (Real.pi * ((37 : ℝ) / 50) ^ k) = Real.pi * ((50 : ℝ) / 37) ^ k := by
      rw [div_pow, div_pow]; field_simp [Real.pi_pos.ne']
    rw [harg1, harg2]
    congr 1
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((50 : ℝ) / 37) ^ k), Real.sqrt_eq_rpow,
      ← Real.exp_mul, Real.log_pow]
    congr 1; ring
  rw [Finset.prod_congr rfl hdual, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hsum_k : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / 2 * Real.log ((50 : ℝ) / 37) =
      ((m * (m + 1) : Nat) : ℝ) / 4 * Real.log ((50 : ℝ) / 37) := by
    have hsk : ∀ n : Nat, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = ((n * (n + 1) : Nat) : ℝ) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]; push_cast; ring
    rw [show (∑ k ∈ Finset.Icc 1 m, (k : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) =
      (∑ k ∈ Finset.Icc 1 m, (k : ℝ)) * (Real.log ((50 : ℝ) / 37) / 2) by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring]
    rw [hsk m]; ring
  rw [hsum_k]
  have hexp_le : Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * Real.log ((50 : ℝ) / 37)) ≤
      Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * ((5051776 : ℝ) / 16777216)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left log_50_div_37_le (by positivity))
  have hdu := prod_theta3_pi_dual_le hm
  calc
    Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * Real.log ((50 : ℝ) / 37)) *
        ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((50 : ℝ) / 37) ^ k)
        ≤ Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * ((5051776 : ℝ) / 16777216)) * ((1040 : ℝ) / 1000) :=
          mul_le_mul hexp_le hdu (Finset.prod_nonneg fun k _ => (theta3_pos (by positivity)).le) (Real.exp_pos _).le
    _ = ((1040 : ℝ) / 1000) * Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * ((5051776 : ℝ) / 16777216)) := by ring

/-- Pure-`Nat` single-branch check at index `m < s` for Shifted-Threshold Balanced-LLL
given `u1Nat` (with `2 * ln Γ ≤ u1Nat / 16777216`, i.e., `gTildeWin b 1 ≤ u1Nat / 16777216`!). -/
def shiftedBranchCheckNat (s c Llo u1Nat nodeUB m : Nat) : Bool :=
  -- Branch 1 exponent (at scale 16777216):
  -- c * 2^24 + (s - 1 - m) * 1391864 + (m*(m+1)/4) * 5051776 (note 5051776 = 4 * 1262944!)
  let x1 := c * 16777216 + (s - 1 - m) * 1391864 + m * (m + 1) * 1262944
  let ok1 := expMulCheckNat (s * (s + 1) * 1040) x1 16777216 (2000 * nodeUB) 1
  -- Branch 2 exponent (at scale 16777216):
  -- c * 2^24 + (s - 1) * 1391864 + ((s * u1Nat + (s-1-m)*(s-2-m)*1262944) - m * Llo) / 2 (round up!)
  let nm := s - 1 - m
  let posPart := s * u1Nat + nm * (nm - 1) * 2525888
  let negPart := m * Llo
  let halfNet := if Nat.ble negPart posPart then (posPart - negPart + 1) / 2 else 0
  let x2 := c * 16777216 + (s - 1) * 1391864 + halfNet
  let ok2 := expMulCheckNat (s * (s + 1)) x2 16777216 (2 * nodeUB) 1
  ok1 || ok2

def shiftedPrecondCheckNat (s c Llo Lhi u1Nat nodeUB : Nat) : Bool :=
  Nat.ble 2 s && Nat.ble s 100 && Nat.ble 5 c &&
    lnCDivPiCheck c Llo Lhi &&
    (List.range s).all (shiftedBranchCheckNat s c Llo u1Nat nodeUB)

/-- **Zero-Binary-Change Shifted-Threshold `ChernoffProfile` Constructor**:
Takes `u1Nat` directly from `WindowBkzRunRel` (`gTildeWin b 1 ≤ u1Nat / 16777216`)! -/
noncomputable def mkShiftedPrecondProfile {s c Llo Lhi u1Nat nodeUB : Nat}
    (hchk : shiftedPrecondCheckNat s c Llo Lhi u1Nat nodeUB = true)
    {gsRatio : Nat → ℝ}
    (hpos : ∀ u < s, 0 < gsRatio u)
    (hr0 : gsRatio 0 = 1)
    (hlll : ∀ u < s - 1, ((37 : ℝ) / 50) * gsRatio u ≤ gsRatio (u + 1))
    (htrim : gsRatio (s - 1) ≤ 1)
    (hherm : (1 : ℝ) ≤ (Real.exp ((u1Nat : ℝ) / (2 * 16777216))) ^ (2 * s) * ∏ u ∈ Finset.range s, gsRatio u) :
    ChernoffProfile s gsRatio := by
  unfold shiftedPrecondCheckNat at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hs2_b, hs100_b⟩, hc5_b⟩, hln_b⟩, hall_b⟩
  have hs2 : 2 ≤ s := Nat.le_of_ble_eq_true hs2_b
  have hs100 : s ≤ 100 := Nat.le_of_ble_eq_true hs100_b
  have hc5 : 5 ≤ c := Nat.le_of_ble_eq_true hc5_b
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hln := lnCDivPiCheck_sound hln_b
  have htau_ge : (Llo : ℝ) / 16777216 ≤ Real.log ((c : ℝ) / Real.pi) := by
    have hlog_neg : Real.log (Real.pi / (c : ℝ)) = -Real.log ((c : ℝ) / Real.pi) := by
      rw [Real.log_div Real.pi_pos.ne' hc_pos.ne', Real.log_div hc_pos.ne' Real.pi_pos.ne']; ring
    linarith [hln.2.2]
  refine
    { c := (c : ℝ)
      hc_pos := hc_pos
      fZ := fun u => if u < s then theta3 ((c : ℝ) * gsRatio u) else 1
      fP := fun u => if u < s then (theta3 ((c : ℝ) * gsRatio u) - 1) / 2 else 0
      hfZ_nn := fun u => by split_ifs with hu; exact (theta3_pos (mul_pos hc_pos (hpos u hu))).le; norm_num
      hfP_nn := fun u => by
        split_ifs with hu
        · have := theta3_ge_one (mul_pos hc_pos (hpos u hu)); linarith
        · norm_num
      hfZ := fun u hu => by simp [hu]
      hfP := fun u hu => by simp [hu]
      nodeUB := nodeUB
      hnodeUB := ?_ }
  have hfZ_ge1 : ∀ j, (1 : ℝ) ≤ (if j < s then theta3 ((c : ℝ) * gsRatio j) else 1) := fun j => by
    split_ifs with hj; exact theta3_ge_one (mul_pos hc_pos (hpos j hj)); exact le_rfl
  have hfP_le : ∀ j,
      (if j < s then (theta3 ((c : ℝ) * gsRatio j) - 1) / 2 else 0) ≤
      (if j < s then theta3 ((c : ℝ) * gsRatio j) else 1) / 2 := fun j => by split_ifs <;> linarith
  have hSR := chernoffSR_le_sq_prod _ _ hfZ_ge1 hfP_le (s - 1)
  rw [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at hSR
  have hprod_eq :
      ∏ j ∈ Finset.Ico 1 s, (if j < s then theta3 ((c : ℝ) * gsRatio j) else 1) =
      ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) :=
    Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).2]
  rw [hprod_eq] at hSR
  obtain ⟨m, hm_lt, hbr1, hbr2⟩ :=
    shifted_balanced_lll_prod_le hs2 hc5 hpos hr0 hlll htrim (Real.exp_pos _) hherm
  have hbm := List.all_eq_true.mp hall_b m (List.mem_range.mpr hm_lt)
  unfold shiftedBranchCheckNat at hbm
  simp only [Bool.or_eq_true] at hbm
  have h2173 : ∀ n : Nat, ((2173 : ℝ) / 2000) ^ n ≤ Real.exp ((n : ℝ) * ((1391864 : ℝ) / 16777216)) := fun n => by
    have h1 : ((2173 : ℝ) / 2000) ≤ Real.exp ((1391864 : ℝ) / 16777216) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp log_2173_div_2000_le
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) h1 n
  rcases hbm with hok1 | hok2
  · have hexp1 := (expMulCheckNat_sound hok1).2.2
    have hpi_a := prod_theta3_pi_alpha_le (m := m) (by omega)
    have hprod1 : ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) ≤
        ((1040 : ℝ) / 1000) *
          Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) := by
      have hmul := mul_le_mul (h2173 (s - 1 - m)) hpi_a
        (Finset.prod_nonneg fun k _ => (theta3_pos (by positivity)).le) (Real.exp_pos _).le
      have hring : ((s - 1 - m : Nat) : ℝ) * (1391864 / 16777216) +
          ((m * (m + 1) : Nat) : ℝ) / 4 * (5051776 / 16777216) =
          (((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216 := by
        push_cast; ring
      calc
        ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j)
            ≤ ((2173 : ℝ) / 2000) ^ (s - 1 - m) * ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) := hbr1
        _ ≤ Real.exp (((s - 1 - m : Nat) : ℝ) * (1391864 / 16777216)) *
              (((1040 : ℝ) / 1000) * Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * (5051776 / 16777216))) := hmul
        _ = ((1040 : ℝ) / 1000) *
              Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) := by
            rw [← hring, Real.exp_add]; ring
    have hexp_merge :
        Real.exp (c : ℝ) * Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) =
        Real.exp (((c * 16777216 + (s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hfin : (((s * (s + 1) : Nat) : ℝ) / 2) * ((1040 : ℝ) / 1000) *
        Real.exp (((c * 16777216 + (s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) ≤
        (nodeUB : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp1
      push_cast at hexp1 ⊢; linarith
    calc
      Real.exp (c : ℝ) * chernoffSR _ _ (s - 1)
          ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) * ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j)) :=
            mul_le_mul_of_nonneg_left hSR (Real.exp_pos _).le
      _ ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) *
            (((1040 : ℝ) / 1000) * Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod1 (by positivity)) (Real.exp_pos _).le
      _ = (((s * (s + 1) : Nat) : ℝ) / 2) * ((1040 : ℝ) / 1000) *
            Real.exp (((c * 16777216 + (s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) := by
            rw [← hexp_merge]; ring
      _ ≤ (nodeUB : ℝ) := hfin
  · have hexp2 := (expMulCheckNat_sound hok2).2.2
    set nm := s - 1 - m
    set posPart := s * u1Nat + nm * (nm - 1) * 2525888
    set negPart := m * Llo
    set halfNet := if Nat.ble negPart posPart then (posPart - negPart + 1) / 2 else 0
    have hgamma_pow : (Real.exp ((u1Nat : ℝ) / (2 * 16777216))) ^ s =
        Real.exp (((s * u1Nat : Nat) : ℝ) / (2 * 16777216)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hnet_le :
        ((s * u1Nat : Nat) : ℝ) / (2 * 16777216) +
          (-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
            (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2 ≤
        (halfNet : ℝ) / 16777216 := by
      have hnm1 : s - 2 - m = nm - 1 := by dsimp only [nm]; omega
      rw [hnm1]
      have hlog_step :
          -(m : ℝ) * Real.log ((c : ℝ) / Real.pi) ≤ -(m : ℝ) * ((Llo : ℝ) / 16777216) := by
        have := mul_le_mul_of_nonneg_left htau_ge (Nat.cast_nonneg m); linarith
      have hlll_step :
          (((nm * (nm - 1) : Nat) : ℝ) / 2) * Real.log ((50 : ℝ) / 37) ≤
          (((nm * (nm - 1) : Nat) : ℝ) / 2) * ((5051776 : ℝ) / 16777216) :=
        mul_le_mul_of_nonneg_left log_50_div_37_le (by positivity)
      have hcomb :
          ((s * u1Nat : Nat) : ℝ) / (2 * 16777216) +
            (-(m : ℝ) * ((Llo : ℝ) / 16777216) +
              (((nm * (nm - 1) : Nat) : ℝ) / 2) * ((5051776 : ℝ) / 16777216)) / 2 =
          ((posPart : ℝ) - (negPart : ℝ)) / (2 * 16777216) := by
        dsimp only [posPart, negPart]; push_cast; ring
      by_cases hle : negPart ≤ posPart
      · have hhn : halfNet = (posPart - negPart + 1) / 2 := by
          dsimp only [halfNet]; rw [ite_eq_left (Nat.ble_eq_true_of_le hle)]
        rw [hhn]
        have hdiv : posPart - negPart ≤ 2 * ((posPart - negPart + 1) / 2) := by omega
        have hdivR : ((posPart : ℝ) - (negPart : ℝ)) ≤ 2 * (((posPart - negPart + 1) / 2 : Nat) : ℝ) := by
          have hc : ((posPart - negPart : Nat) : ℝ) ≤ ((2 * ((posPart - negPart + 1) / 2) : Nat) : ℝ) := by
            exact_mod_cast hdiv
          rw [Nat.cast_sub hle] at hc; push_cast at hc; exact hc
        linarith
      · have hbf : Nat.ble negPart posPart = false := by
          cases h : Nat.ble negPart posPart
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true h) hle
        have hhn : halfNet = 0 := by dsimp only [halfNet]; rw [ite_eq_right (by simp [hbf])]
        rw [hhn]
        have hltR : (posPart : ℝ) ≤ (negPart : ℝ) := by exact_mod_cast (show posPart ≤ negPart by omega)
        linarith
    have hprod2 : ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) ≤
        Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
      have h1 := hbr2
      rw [hgamma_pow] at h1
      have h2a := mul_le_mul_of_nonneg_right (h2173 (s - 1))
        (Real.exp_pos (((s * u1Nat : Nat) : ℝ) / (2 * 16777216))).le
      have h2 := mul_le_mul_of_nonneg_right h2a
        (Real.exp_pos ((-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
          (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2)).le
      have hmerge :
          Real.exp (((s - 1 : Nat) : ℝ) * (1391864 / 16777216)) *
            Real.exp (((s * u1Nat : Nat) : ℝ) / (2 * 16777216)) *
            Real.exp ((-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
              (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2) =
          Real.exp (((s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
            (((s * u1Nat : Nat) : ℝ) / (2 * 16777216) +
              (-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
                (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2)) := by
        rw [Real.exp_add, Real.exp_add]; ring
      have h3 : Real.exp (((s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
          (((s * u1Nat : Nat) : ℝ) / (2 * 16777216) +
            (-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
              (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2)) ≤
          Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
        apply Real.exp_le_exp.mpr
        push_cast at hnet_le ⊢; linarith
      calc
        ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j)
            ≤ ((2173 : ℝ) / 2000) ^ (s - 1) * Real.exp (((s * u1Nat : Nat) : ℝ) / (2 * 16777216)) *
                Real.exp ((-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
                  (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2) := h1
        _ ≤ Real.exp (((s - 1 : Nat) : ℝ) * (1391864 / 16777216)) *
              Real.exp (((s * u1Nat : Nat) : ℝ) / (2 * 16777216)) *
              Real.exp ((-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
                (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2) := h2
        _ ≤ Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
              rw [hmerge]; exact h3
    have hexp_merge :
        Real.exp (c : ℝ) * Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) =
        Real.exp (((c * 16777216 + (s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hfin : (((s * (s + 1) : Nat) : ℝ) / 2) *
        Real.exp (((c * 16777216 + (s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) ≤ (nodeUB : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp2
      push_cast at hexp2 ⊢; linarith
    calc
      Real.exp (c : ℝ) * chernoffSR _ _ (s - 1)
          ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) * ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j)) :=
            mul_le_mul_of_nonneg_left hSR (Real.exp_pos _).le
      _ ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) *
            Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod2 (by positivity)) (Real.exp_pos _).le
      _ = (((s * (s + 1) : Nat) : ℝ) / 2) *
            Real.exp (((c * 16777216 + (s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
            rw [← hexp_merge]; ring
      _ ≤ (nodeUB : ℝ) := hfin

/-! ## Section 6: `k0`-Shifted-Threshold Balanced-LLL (`shifted_k0_balanced_lll_prod_le`)

Uses BOTH `gTildeWin(1) ≤ u1` AND `gTildeWin(r + 1) ≤ ur1` (where `r * ln(50/37) ≤ ln(c / π)`):
because `gsRatio j ≥ (37/50)^j`, every `j ≤ r` automatically has `w j = -ln(gsRatio j) - τ ≤ 0`,
so `Ipos ⊆ Ico (r + 1) s`, leaving at most `q = s - 1 - r - m` nonpositive tail indices in
`R = (Ico (r + 1) s) \ Ipos`, slashing the quadratic LLL tail term and unlocking `2^{180.3}` at
`s = 64` and `2^{223.6}` at `s = 72` with ZERO bytecode change. -/

private lemma y_le_mul_alpha {s : Nat} {α : ℝ} (hα : 0 < α) {y : Nat → ℝ}
    (hy0 : y 0 = 0) (hstep : ∀ i < s - 1, y (i + 1) ≤ y i + α) :
    ∀ j < s, y j ≤ (j : ℝ) * α
  | 0, _ => by simp [hy0]
  | j + 1, hj => by
    have ih := y_le_mul_alpha hα hy0 hstep j (by omega)
    have hs := hstep j (by omega)
    push_cast; linarith

theorem shifted_k0_balanced_lll_prod_le {s c r : Nat} (hs : 2 ≤ s) (hc5 : 5 ≤ c) (hrs : r + 1 ≤ s)
    {gsRatio : Nat → ℝ} {u1 ur1 : ℝ}
    (hpos : ∀ u < s, 0 < gsRatio u)
    (hr0 : gsRatio 0 = 1)
    (hlll : ∀ u < s - 1, ((37 : ℝ) / 50) * gsRatio u ≤ gsRatio (u + 1))
    (htrim : gsRatio (s - 1) ≤ 1)
    (hr_tau : (r : ℝ) * Real.log ((50 : ℝ) / 37) ≤ Real.log ((c : ℝ) / Real.pi))
    (hu1 : -(∑ j ∈ Finset.range s, Real.log (gsRatio j)) ≤ (s : ℝ) * u1)
    (hur1 : (∑ j ∈ Finset.range (r + 1), Real.log (gsRatio j)) -
      (((r + 1 : Nat) : ℝ) / (s : ℝ)) * (∑ j ∈ Finset.range s, Real.log (gsRatio j)) ≤ ur1) :
    ∃ m ≤ s - 1 - r,
      (∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) ≤
          ((2173 : ℝ) / 2000) ^ (s - 1 - m) *
            ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k)) ∧
      (∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) ≤
          ((2173 : ℝ) / 2000) ^ (s - 1) *
            Real.exp ((((s - 1 - r : Nat) : ℝ) * u1 + ur1 -
              (m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
              (((s - 1 - r - m) * (s - 2 - r - m) : Nat) : ℝ) / 2 *
                Real.log ((50 : ℝ) / 37)) / 2)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  set α : ℝ := Real.log ((50 : ℝ) / 37)
  set τ : ℝ := Real.log ((c : ℝ) / Real.pi)
  have hα_pos : 0 < α := Real.log_pos (by norm_num)
  have hατ : α ≤ τ := by
    apply Real.log_le_log (by norm_num)
    have hpi_lt : Real.pi < (3.15 : ℝ) := by have := Real.pi_lt_d20; linarith
    have hc5R : (5 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc5
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    nlinarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le hα_pos hατ
  set y : Nat → ℝ := fun u => -Real.log (gsRatio u)
  set w : Nat → ℝ := fun u => y u - τ
  have hy0 : y 0 = 0 := by simp [y, hr0]
  have hy_step : ∀ i < s - 1, y (i + 1) ≤ y i + α := fun i hi => by
    have h1 := hpos i (by omega)
    have h2 := hpos (i + 1) (by omega)
    have hdiv : gsRatio i / gsRatio (i + 1) ≤ (50 : ℝ) / 37 := by
      rw [div_le_iff₀ h2]; linarith [hlll i hi]
    have hlog := Real.log_le_log (div_pos h1 h2) hdiv
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    dsimp only [y, α]; linarith
  have hw0 : w 0 ≤ 0 := by simp [w, hy0]; linarith
  have hw_step : ∀ i < s - 1, w (i + 1) ≤ w i + α := fun i hi => by
    have := hy_step i hi; dsimp only [w]; linarith
  have hw_trim : -τ ≤ w (s - 1) := by
    have : Real.log (gsRatio (s - 1)) ≤ 0 := Real.log_nonpos (hpos (s - 1) (by omega)).le htrim
    dsimp only [w, y]; linarith
  have hw_le_zero_r : ∀ j ≤ r, w j ≤ 0 := fun j hj => by
    have hyj := y_le_mul_alpha hα_pos hy0 hy_step j (by omega)
    have hjR : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj
    have hja : (j : ℝ) * α ≤ (r : ℝ) * α := mul_le_mul_of_nonneg_right hjR hα_pos.le
    dsimp only [w]; linarith
  set Ipos : Finset Nat := (Finset.Ico 1 s).filter (fun j => 0 < w j)
  set Ineg : Finset Nat := (Finset.Ico 1 s).filter (fun j => ¬ (0 < w j))
  set m : Nat := Ipos.card
  have hIpos_eq : Ipos = (Finset.Ico (r + 1) s).filter (fun j => 0 < w j) := by
    ext j; simp only [Ipos, Finset.mem_filter, Finset.mem_Ico]; constructor
    · rintro ⟨⟨h1, h2⟩, hw⟩
      refine ⟨⟨?_, h2⟩, hw⟩
      by_contra hlt
      exact not_le.mpr hw (hw_le_zero_r j (by omega))
    · rintro ⟨⟨h1, h2⟩, hw⟩
      exact ⟨⟨by omega, h2⟩, hw⟩
  have hm_le_sr : m ≤ s - 1 - r := by
    have hcard := Finset.card_filter_le (Finset.Ico (r + 1) s) (fun j => 0 < w j)
    rw [← hIpos_eq, Nat.card_Ico] at hcard
    dsimp only [m]; omega
  have hm_le : m ≤ s - 1 := by omega
  have hdisj : Disjoint Ipos Ineg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : Ipos ∪ Ineg = Finset.Ico 1 s := Finset.filter_union_filter_not_eq _ _
  have hcard_neg : Ineg.card = s - 1 - m := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Nat.card_Ico] at htot; omega
  have hprod_split :
      ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) =
        (∏ j ∈ Ineg, theta3 ((c : ℝ) * gsRatio j)) * (∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j)) := by
    rw [← hunion, Finset.prod_union hdisj, mul_comm]
  have hneg_le : ∏ j ∈ Ineg, theta3 ((c : ℝ) * gsRatio j) ≤ ((2173 : ℝ) / 2000) ^ (s - 1 - m) := by
    calc
      ∏ j ∈ Ineg, theta3 ((c : ℝ) * gsRatio j)
          ≤ ∏ _j ∈ Ineg, ((2173 : ℝ) / 2000) := by
            refine prod_le_prod_nn _ (fun j hj => ?_) (fun j hj => ?_)
            · have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
              exact (theta3_pos (mul_pos hc_pos (hpos j hjs))).le
            · have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
              have hwnp : w j ≤ 0 := not_lt.mp (Finset.mem_filter.mp hj).2
              have hge_pi : Real.pi ≤ (c : ℝ) * gsRatio j := by
                have h1 : Real.log ((c : ℝ) / Real.pi) + Real.log (gsRatio j) ≥ 0 := by
                  dsimp only [w, y, τ] at hwnp; linarith
                have h2 : 1 ≤ ((c : ℝ) / Real.pi) * gsRatio j := by
                  rw [← Real.log_mul (div_pos hc_pos Real.pi_pos).ne' (hpos j hjs).ne'] at h1
                  exact (Real.log_nonneg_iff (mul_pos (div_pos hc_pos Real.pi_pos) (hpos j hjs))).mp h1
                have h3 := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
                have h4 : Real.pi * (((c : ℝ) / Real.pi) * gsRatio j) = (c : ℝ) * gsRatio j := by
                  field_simp [Real.pi_pos.ne']
                linarith
              exact (theta3_antitone Real.pi_pos hge_pi).trans theta3_pi_le
      _ = ((2173 : ℝ) / 2000) ^ (s - 1 - m) := by rw [Finset.prod_const, hcard_neg]
  refine ⟨m, hm_le_sr, ?_, ?_⟩
  · have hbij : ∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j) ≤
        ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) := by
      have hinj : Set.InjOn (posCntW w) (Ipos : Set Nat) := by
        intro j₁ hj₁ j₂ hj₂ heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact (posCntW_strict_on_pos hlt (Finset.mem_filter.mp hj₂).2).ne heq
        · exact (posCntW_strict_on_pos hgt (Finset.mem_filter.mp hj₁).2).ne heq.symm
      have hmaps : Finset.image (posCntW w) Ipos = Finset.Icc 1 m := by
        apply Finset.eq_of_subset_of_card_le
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
          have hpos_j := (Finset.mem_filter.mp hj).2
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjI.1, le_rfl⟩, hpos_j⟩⟩
          · exact Finset.card_le_card (Finset.filter_subset_filter _ fun x hx =>
              Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩)
        · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
      have hstep_pos : ∀ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j) ≤
          theta3 (Real.pi * ((37 : ℝ) / 50) ^ posCntW w j) := by
        intro j hj
        have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
        have hw_le := w_le_posCntW_mul hα_pos hw0 hw_step j hjs
        have harg : Real.pi * ((37 : ℝ) / 50) ^ posCntW w j ≤ (c : ℝ) * gsRatio j := by
          have hexp_eq : ((37 : ℝ) / 50) ^ posCntW w j = Real.exp (-((posCntW w j : ℝ) * α)) := by
            rw [show -((posCntW w j : ℝ) * α) = (posCntW w j : Nat) * (-α) by ring, Real.exp_nat_mul,
              Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < (50 : ℝ) / 37)]
            norm_num
          have hcg : (c : ℝ) * gsRatio j = Real.pi * Real.exp (-w j) := by
            dsimp only [w, y, τ]
            rw [show -(-Real.log (gsRatio j) - Real.log ((c : ℝ) / Real.pi)) =
              Real.log (gsRatio j) + Real.log ((c : ℝ) / Real.pi) by ring,
              Real.exp_add, Real.exp_log (hpos j hjs), Real.exp_log (div_pos hc_pos Real.pi_pos)]
            field_simp [Real.pi_pos.ne']
          rw [hexp_eq, hcg]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) Real.pi_pos.le
        exact theta3_antitone (by positivity) harg
      calc
        ∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j)
            ≤ ∏ j ∈ Ipos, theta3 (Real.pi * ((37 : ℝ) / 50) ^ posCntW w j) :=
              prod_le_prod_nn _ (fun j hj => (theta3_pos (mul_pos hc_pos
                (hpos j (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2))).le) hstep_pos
        _ = ∏ k ∈ Finset.image (posCntW w) Ipos, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) :=
              (Finset.prod_image (f := fun k => theta3 (Real.pi * ((37 : ℝ) / 50) ^ k))
                (fun a ha b hb h => hinj ha hb h)).symm
        _ = ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) := by rw [hmaps]
    rw [hprod_split]
    exact mul_le_mul hneg_le hbij (Finset.prod_nonneg fun j hj => (theta3_pos (mul_pos hc_pos
      (hpos j (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2))).le) (by positivity)
  · set R : Finset Nat := (Finset.Ico (r + 1) s).filter (fun j => ¬ (0 < w j))
    set q : Nat := s - 1 - r - m
    have hdisjR : Disjoint Ipos R := by
      rw [hIpos_eq]; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunionR : Ipos ∪ R = Finset.Ico (r + 1) s := by
      rw [hIpos_eq]; exact Finset.filter_union_filter_not_eq _ _
    have hcardR : R.card = q := by
      have htot := Finset.card_union_of_disjoint hdisjR
      rw [hunionR, Nat.card_Ico] at htot; dsimp only [m, q]; omega
    have hsum_R : ∑ j ∈ R, (-w j) ≤ (q : ℝ) * τ + ((q * (q - 1) : Nat) : ℝ) / 2 * α := by
      have hinj : Set.InjOn (nonposCntW w s) (R : Set Nat) := by
        intro j₁ hj₁ j₂ hj₂ heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact (nonposCntW_strict_on_nonpos hlt (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₁).1).2
            (not_lt.mp (Finset.mem_filter.mp hj₁).2)).ne heq.symm
        · exact (nonposCntW_strict_on_nonpos hgt (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₂).1).2
            (not_lt.mp (Finset.mem_filter.mp hj₂).2)).ne heq
      have hmaps : Finset.image (nonposCntW w s) R = Finset.Icc 1 q := by
        apply Finset.eq_of_subset_of_card_le
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
          have hnp := not_lt.mp (Finset.mem_filter.mp hj).2
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hjI.2⟩, hnp⟩⟩
          · rw [← hcardR]
            exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left hjI.1)
              |>.trans (by intro x hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
                not_lt.mpr (Finset.mem_filter.mp hx).2⟩))
        · rw [Finset.card_image_of_injOn hinj, hcardR, Nat.card_Icc]; omega
      calc
        ∑ j ∈ R, (-w j)
            ≤ ∑ j ∈ R, (τ + ((nonposCntW w s j - 1 : Nat) : ℝ) * α) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
              have hnp := not_lt.mp (Finset.mem_filter.mp hj).2
              have hrew : s - 1 - (s - 1 - j) = j := by omega
              have hb := neg_w_le_tau_add_nonposCntW (by omega) hα_pos hατ hw_trim hw_step
                (s - 1 - j) (by omega) (by rwa [hrew])
              rwa [hrew] at hb
        _ = ∑ k ∈ Finset.image (nonposCntW w s) R, (τ + ((k - 1 : Nat) : ℝ) * α) :=
              (Finset.sum_image (f := fun k => τ + ((k - 1 : Nat) : ℝ) * α)
                (fun a ha b hb h => hinj ha hb h)).symm
        _ = ∑ k ∈ Finset.Icc 1 q, (τ + ((k - 1 : Nat) : ℝ) * α) := by rw [hmaps]
        _ = (q : ℝ) * τ + ((q * (q - 1) : Nat) : ℝ) / 2 * α := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                ← Finset.sum_mul, sum_Icc_sub_one]
              simp only [Nat.add_sub_cancel]
    have hsum_y_tail : ∑ j ∈ Finset.Ico (r + 1) s, y j ≤ ((s - 1 - r : Nat) : ℝ) * u1 + ur1 := by
      have hdisj_rng : Disjoint (Finset.range (r + 1)) (Finset.Ico (r + 1) s) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      have hunion_rng : Finset.range (r + 1) ∪ Finset.Ico (r + 1) s = Finset.range s := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hsplit_y : ∑ j ∈ Finset.range s, y j =
          (∑ j ∈ Finset.range (r + 1), y j) + (∑ j ∈ Finset.Ico (r + 1) s, y j) := by
        rw [← hunion_rng, Finset.sum_union hdisj_rng]
      have hsum_s_neg : ∑ j ∈ Finset.range s, y j = -(∑ j ∈ Finset.range s, Real.log (gsRatio j)) := by
        simp [y, Finset.sum_neg_distrib]
      have hsum_r_neg : ∑ j ∈ Finset.range (r + 1), y j =
          -(∑ j ∈ Finset.range (r + 1), Real.log (gsRatio j)) := by
        simp [y, Finset.sum_neg_distrib]
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hsr_cast : ((s - 1 - r : Nat) : ℝ) = (s : ℝ) - ((r + 1 : Nat) : ℝ) := by
        have h1 : s - 1 - r = s - (r + 1) := by omega
        rw [h1, Nat.cast_sub hrs]
      have hhu1 : ∑ j ∈ Finset.range s, y j ≤ (s : ℝ) * u1 := by rwa [hsum_s_neg]
      have hhur1 : -(∑ j ∈ Finset.range (r + 1), y j) +
          (((r + 1 : Nat) : ℝ) / (s : ℝ)) * (∑ j ∈ Finset.range s, y j) ≤ ur1 := by
        rw [hsum_s_neg, hsum_r_neg]; linarith
      have hmul_u1 : (((s - 1 - r : Nat) : ℝ) / (s : ℝ)) * (∑ j ∈ Finset.range s, y j) ≤
          ((s - 1 - r : Nat) : ℝ) * u1 := by
        have h1 := mul_le_mul_of_nonneg_left hhu1 (div_nonneg (Nat.cast_nonneg (s - 1 - r)) hs_pos.le)
        have h2 : (((s - 1 - r : Nat) : ℝ) / (s : ℝ)) * ((s : ℝ) * u1) = ((s - 1 - r : Nat) : ℝ) * u1 := by
          field_simp [hs_pos.ne']
        linarith
      have halg : ∑ j ∈ Finset.Ico (r + 1) s, y j =
          (((s - 1 - r : Nat) : ℝ) / (s : ℝ)) * (∑ j ∈ Finset.range s, y j) +
          (-(∑ j ∈ Finset.range (r + 1), y j) +
            (((r + 1 : Nat) : ℝ) / (s : ℝ)) * (∑ j ∈ Finset.range s, y j)) := by
        rw [hsr_cast, hsplit_y]; field_simp [hs_pos.ne']; ring
      linarith
    have hsum_pos_le : ∑ j ∈ Ipos, w j ≤
        ((s - 1 - r : Nat) : ℝ) * u1 + ur1 - (m : ℝ) * τ + ((q * (q - 1) : Nat) : ℝ) / 2 * α := by
      have htot_w : ∑ j ∈ Finset.Ico (r + 1) s, w j = (∑ j ∈ Ipos, w j) + (∑ j ∈ R, w j) := by
        rw [← hunionR, Finset.sum_union hdisjR]
      have hcard_ico : (Finset.Ico (r + 1) s).card = s - 1 - r := by
        rw [Nat.card_Ico]; omega
      have htot_y : ∑ j ∈ Finset.Ico (r + 1) s, w j =
          (∑ j ∈ Finset.Ico (r + 1) s, y j) - ((s - 1 - r : Nat) : ℝ) * τ := by
        simp only [w, Finset.sum_sub_distrib, Finset.sum_const, hcard_ico, nsmul_eq_mul]
      have hneg_eq : ∑ j ∈ R, (-w j) = -(∑ j ∈ R, w j) := Finset.sum_neg_distrib (f := w)
      have hmq : ((s - 1 - r : Nat) : ℝ) = (m : ℝ) + (q : ℝ) := by
        exact_mod_cast (show s - 1 - r = m + q by dsimp only [q]; omega)
      rw [hmq] at htot_y
      linarith
    have hpos_prod : ∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j) ≤
        ((2173 : ℝ) / 2000) ^ m * Real.exp ((∑ j ∈ Ipos, w j) / 2) := by
      calc
        ∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j)
            ≤ ∏ j ∈ Ipos, (((2173 : ℝ) / 2000) * Real.exp (w j / 2)) := by
              refine prod_le_prod_nn _ (fun j hj => (theta3_pos (mul_pos hc_pos
                (hpos j (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2))).le) fun j hj => ?_
              have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
              have hw_pos : 0 < w j := (Finset.mem_filter.mp hj).2
              have hcg : (c : ℝ) * gsRatio j = Real.pi * Real.exp (-w j) := by
                dsimp only [w, y, τ]
                rw [show -(-Real.log (gsRatio j) - Real.log ((c : ℝ) / Real.pi)) =
                  Real.log (gsRatio j) + Real.log ((c : ℝ) / Real.pi) by ring,
                  Real.exp_add, Real.exp_log (hpos j hjs), Real.exp_log (div_pos hc_pos Real.pi_pos)]
                field_simp [Real.pi_pos.ne']
              rw [hcg]
              exact (theta3_mul_exp_neg_le Real.pi_pos hw_pos.le).trans
                (mul_le_mul_of_nonneg_right theta3_pi_le (Real.exp_pos _).le)
        _ = ((2173 : ℝ) / 2000) ^ m * Real.exp ((∑ j ∈ Ipos, w j) / 2) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.sum_div]
    have hpow_merge : ((2173 : ℝ) / 2000) ^ (s - 1 - m) * ((2173 : ℝ) / 2000) ^ m =
        ((2173 : ℝ) / 2000) ^ (s - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    have hq1 : q - 1 = s - 2 - r - m := by dsimp only [q]; omega
    rw [hprod_split]
    calc
      (∏ j ∈ Ineg, theta3 ((c : ℝ) * gsRatio j)) * (∏ j ∈ Ipos, theta3 ((c : ℝ) * gsRatio j))
          ≤ ((2173 : ℝ) / 2000) ^ (s - 1 - m) * (((2173 : ℝ) / 2000) ^ m * Real.exp ((∑ j ∈ Ipos, w j) / 2)) :=
            mul_le_mul hneg_le hpos_prod (Finset.prod_nonneg fun j hj => (theta3_pos (mul_pos hc_pos
              (hpos j (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2))).le) (by positivity)
      _ = ((2173 : ℝ) / 2000) ^ (s - 1) * Real.exp ((∑ j ∈ Ipos, w j) / 2) := by
            rw [← mul_assoc, hpow_merge]
      _ ≤ ((2173 : ℝ) / 2000) ^ (s - 1) *
            Real.exp ((((s - 1 - r : Nat) : ℝ) * u1 + ur1 - (m : ℝ) * τ +
              (((s - 1 - r - m) * (s - 2 - r - m) : Nat) : ℝ) / 2 * α) / 2) := by
            rw [← hq1]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- Fast short-circuiting pure-`Nat` branch check for `k0`-Shifted-Threshold Balanced-LLL. -/
def shiftedK0BranchCheckNat (s c r Llo u1Nat ur1Nat nodeUB m : Nat) : Bool :=
  let x1 := c * 16777216 + (s - 1 - m) * 1391864 + m * (m + 1) * 1262944
  let q := s - 1 - r - m
  let posPart := (s - 1 - r) * u1Nat + ur1Nat + q * (q - 1) * 2525888
  let negPart := m * Llo
  let halfNet := if Nat.ble negPart posPart then (posPart - negPart + 1) / 2 else 0
  let x2 := c * 16777216 + (s - 1) * 1391864 + halfNet
  if Nat.ble x1 x2 then
    expMulCheckNat (s * (s + 1) * 1040) x1 16777216 (2000 * nodeUB) 1 ||
    expMulCheckNat (s * (s + 1)) x2 16777216 (2 * nodeUB) 1
  else
    expMulCheckNat (s * (s + 1)) x2 16777216 (2 * nodeUB) 1 ||
    expMulCheckNat (s * (s + 1) * 1040) x1 16777216 (2000 * nodeUB) 1

def shiftedK0PrecondCheckNat (s c r Llo Lhi u1Nat ur1Nat nodeUB : Nat) : Bool :=
  Nat.ble 2 s && Nat.ble s 100 && Nat.ble 5 c &&
    Nat.ble (r + 1) s && Nat.ble (r * 5051776) Llo &&
    lnCDivPiCheck c Llo Lhi &&
    (List.range (s - r)).all (shiftedK0BranchCheckNat s c r Llo u1Nat ur1Nat nodeUB)

theorem shiftedK0PrecondCheckNat_r_le {s c r Llo Lhi u1Nat ur1Nat nodeUB : Nat}
    (hchk : shiftedK0PrecondCheckNat s c r Llo Lhi u1Nat ur1Nat nodeUB = true) :
    r + 1 ≤ s := by
  unfold shiftedK0PrecondCheckNat at hchk
  simp only [Bool.and_eq_true] at hchk
  exact Nat.le_of_ble_eq_true hchk.1.1.1.2

/-- **Zero-Binary-Change `k0`-Shifted-Threshold `ChernoffProfile` Constructor**:
Takes BOTH `u1Nat` (`gTildeWin b 1 ≤ u1Nat / 2^24`) AND `ur1Nat` (`gTildeWin b (r+1) ≤ ur1Nat / 2^24`)
directly from `WindowBkzRunRel`! -/
noncomputable def mkShiftedK0PrecondProfile {s c r Llo Lhi u1Nat ur1Nat nodeUB : Nat}
    (hchk : shiftedK0PrecondCheckNat s c r Llo Lhi u1Nat ur1Nat nodeUB = true)
    {gsRatio : Nat → ℝ}
    (hpos : ∀ u < s, 0 < gsRatio u)
    (hr0 : gsRatio 0 = 1)
    (hlll : ∀ u < s - 1, ((37 : ℝ) / 50) * gsRatio u ≤ gsRatio (u + 1))
    (htrim : gsRatio (s - 1) ≤ 1)
    (hu1 : -(∑ j ∈ Finset.range s, Real.log (gsRatio j)) ≤ (s : ℝ) * ((u1Nat : ℝ) / 16777216))
    (hur1 : (∑ j ∈ Finset.range (r + 1), Real.log (gsRatio j)) -
      (((r + 1 : Nat) : ℝ) / (s : ℝ)) * (∑ j ∈ Finset.range s, Real.log (gsRatio j)) ≤
        (ur1Nat : ℝ) / 16777216) :
    ChernoffProfile s gsRatio := by
  unfold shiftedK0PrecondCheckNat at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hs2_b, hs100_b⟩, hc5_b⟩, hrs_b⟩, hrtau_b⟩, hln_b⟩, hall_b⟩
  have hs2 : 2 ≤ s := Nat.le_of_ble_eq_true hs2_b
  have hs100 : s ≤ 100 := Nat.le_of_ble_eq_true hs100_b
  have hc5 : 5 ≤ c := Nat.le_of_ble_eq_true hc5_b
  have hrs : r + 1 ≤ s := Nat.le_of_ble_eq_true hrs_b
  have hrtau_nat : r * 5051776 ≤ Llo := Nat.le_of_ble_eq_true hrtau_b
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hln := lnCDivPiCheck_sound hln_b
  have htau_ge : (Llo : ℝ) / 16777216 ≤ Real.log ((c : ℝ) / Real.pi) := by
    have hlog_neg : Real.log (Real.pi / (c : ℝ)) = -Real.log ((c : ℝ) / Real.pi) := by
      rw [Real.log_div Real.pi_pos.ne' hc_pos.ne', Real.log_div hc_pos.ne' Real.pi_pos.ne']; ring
    linarith [hln.2.2]
  have hr_tau : (r : ℝ) * Real.log ((50 : ℝ) / 37) ≤ Real.log ((c : ℝ) / Real.pi) := by
    have h1 := mul_le_mul_of_nonneg_left log_50_div_37_le (Nat.cast_nonneg r)
    have h2 : (r : ℝ) * ((5051776 : ℝ) / 16777216) ≤ (Llo : ℝ) / 16777216 := by
      have hcast : ((r * 5051776 : Nat) : ℝ) ≤ (Llo : ℝ) := by exact_mod_cast hrtau_nat
      push_cast at hcast; linarith
    exact (h1.trans h2).trans htau_ge
  refine
    { c := (c : ℝ)
      hc_pos := hc_pos
      fZ := fun u => if u < s then theta3 ((c : ℝ) * gsRatio u) else 1
      fP := fun u => if u < s then (theta3 ((c : ℝ) * gsRatio u) - 1) / 2 else 0
      hfZ_nn := fun u => by split_ifs with hu; exact (theta3_pos (mul_pos hc_pos (hpos u hu))).le; norm_num
      hfP_nn := fun u => by
        split_ifs with hu
        · have := theta3_ge_one (mul_pos hc_pos (hpos u hu)); linarith
        · norm_num
      hfZ := fun u hu => by simp [hu]
      hfP := fun u hu => by simp [hu]
      nodeUB := nodeUB
      hnodeUB := ?_ }
  have hfZ_ge1 : ∀ j, (1 : ℝ) ≤ (if j < s then theta3 ((c : ℝ) * gsRatio j) else 1) := fun j => by
    split_ifs with hj; exact theta3_ge_one (mul_pos hc_pos (hpos j hj)); exact le_rfl
  have hfP_le : ∀ j,
      (if j < s then (theta3 ((c : ℝ) * gsRatio j) - 1) / 2 else 0) ≤
      (if j < s then theta3 ((c : ℝ) * gsRatio j) else 1) / 2 := fun j => by split_ifs <;> linarith
  have hSR := chernoffSR_le_sq_prod _ _ hfZ_ge1 hfP_le (s - 1)
  rw [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at hSR
  have hprod_eq :
      ∏ j ∈ Finset.Ico 1 s, (if j < s then theta3 ((c : ℝ) * gsRatio j) else 1) =
      ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) :=
    Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).2]
  rw [hprod_eq] at hSR
  obtain ⟨m, hm_le_sr, hbr1, hbr2⟩ :=
    shifted_k0_balanced_lll_prod_le hs2 hc5 hrs hpos hr0 hlll htrim hr_tau hu1 hur1
  have hbm := List.all_eq_true.mp hall_b m (List.mem_range.mpr (by omega))
  unfold shiftedK0BranchCheckNat at hbm
  set x1 := c * 16777216 + (s - 1 - m) * 1391864 + m * (m + 1) * 1262944
  set q := s - 1 - r - m
  set posPart := (s - 1 - r) * u1Nat + ur1Nat + q * (q - 1) * 2525888
  set negPart := m * Llo
  set halfNet := if Nat.ble negPart posPart then (posPart - negPart + 1) / 2 else 0
  set x2 := c * 16777216 + (s - 1) * 1391864 + halfNet
  have hbm_or :
      expMulCheckNat (s * (s + 1) * 1040) x1 16777216 (2000 * nodeUB) 1 = true ∨
      expMulCheckNat (s * (s + 1)) x2 16777216 (2 * nodeUB) 1 = true := by
    by_cases hcmp : Nat.ble x1 x2 = true
    · rw [ite_eq_left hcmp] at hbm; exact Bool.or_eq_true_iff.mp hbm
    · rw [ite_eq_right hcmp] at hbm; exact (Bool.or_eq_true_iff.mp hbm).symm
  have h2173 : ∀ n : Nat, ((2173 : ℝ) / 2000) ^ n ≤ Real.exp ((n : ℝ) * ((1391864 : ℝ) / 16777216)) := fun n => by
    have h1 : ((2173 : ℝ) / 2000) ≤ Real.exp ((1391864 : ℝ) / 16777216) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp log_2173_div_2000_le
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) h1 n
  rcases hbm_or with hok1 | hok2
  · have hexp1 := (expMulCheckNat_sound hok1).2.2
    have hpi_a := prod_theta3_pi_alpha_le (m := m) (by omega)
    have hprod1 : ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) ≤
        ((1040 : ℝ) / 1000) *
          Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) := by
      have hmul := mul_le_mul (h2173 (s - 1 - m)) hpi_a
        (Finset.prod_nonneg fun k _ => (theta3_pos (by positivity)).le) (Real.exp_pos _).le
      have hring : ((s - 1 - m : Nat) : ℝ) * (1391864 / 16777216) +
          ((m * (m + 1) : Nat) : ℝ) / 4 * (5051776 / 16777216) =
          (((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216 := by
        push_cast; ring
      calc
        ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j)
            ≤ ((2173 : ℝ) / 2000) ^ (s - 1 - m) * ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) := hbr1
        _ ≤ Real.exp (((s - 1 - m : Nat) : ℝ) * (1391864 / 16777216)) *
              (((1040 : ℝ) / 1000) * Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * (5051776 / 16777216))) := hmul
        _ = ((1040 : ℝ) / 1000) *
              Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) := by
            rw [← hring, Real.exp_add]; ring
    have hexp_merge :
        Real.exp (c : ℝ) * Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) =
        Real.exp ((x1 : ℝ) / 16777216) := by
      rw [← Real.exp_add]; congr 1; dsimp only [x1]; push_cast; ring
    have hfin : (((s * (s + 1) : Nat) : ℝ) / 2) * ((1040 : ℝ) / 1000) *
        Real.exp ((x1 : ℝ) / 16777216) ≤ (nodeUB : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp1
      push_cast at hexp1 ⊢; linarith
    calc
      Real.exp (c : ℝ) * chernoffSR _ _ (s - 1)
          ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) * ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j)) :=
            mul_le_mul_of_nonneg_left hSR (Real.exp_pos _).le
      _ ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) *
            (((1040 : ℝ) / 1000) * Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod1 (by positivity)) (Real.exp_pos _).le
      _ = (((s * (s + 1) : Nat) : ℝ) / 2) * ((1040 : ℝ) / 1000) *
            Real.exp ((x1 : ℝ) / 16777216) := by
            rw [← hexp_merge]; ring
      _ ≤ (nodeUB : ℝ) := hfin
  · have hexp2 := (expMulCheckNat_sound hok2).2.2
    have hnet_le :
        (((s - 1 - r : Nat) : ℝ) * ((u1Nat : ℝ) / 16777216) + ((ur1Nat : ℝ) / 16777216) -
          (m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
          (((s - 1 - r - m) * (s - 2 - r - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2 ≤
        (halfNet : ℝ) / 16777216 := by
      have hq1 : s - 2 - r - m = q - 1 := by dsimp only [q]; omega
      rw [hq1]
      have hlog_step :
          -(m : ℝ) * Real.log ((c : ℝ) / Real.pi) ≤ -(m : ℝ) * ((Llo : ℝ) / 16777216) := by
        have := mul_le_mul_of_nonneg_left htau_ge (Nat.cast_nonneg m); linarith
      have hlll_step :
          (((q * (q - 1) : Nat) : ℝ) / 2) * Real.log ((50 : ℝ) / 37) ≤
          (((q * (q - 1) : Nat) : ℝ) / 2) * ((5051776 : ℝ) / 16777216) :=
        mul_le_mul_of_nonneg_left log_50_div_37_le (by positivity)
      have hcomb :
          (((s - 1 - r : Nat) : ℝ) * ((u1Nat : ℝ) / 16777216) + ((ur1Nat : ℝ) / 16777216) -
            (m : ℝ) * ((Llo : ℝ) / 16777216) +
            (((q * (q - 1) : Nat) : ℝ) / 2) * ((5051776 : ℝ) / 16777216)) / 2 =
          ((posPart : ℝ) - (negPart : ℝ)) / (2 * 16777216) := by
        dsimp only [posPart, negPart]; push_cast; ring
      by_cases hle : negPart ≤ posPart
      · have hhn : halfNet = (posPart - negPart + 1) / 2 := by
          dsimp only [halfNet]; rw [ite_eq_left (Nat.ble_eq_true_of_le hle)]
        rw [hhn]
        have hdiv : posPart - negPart ≤ 2 * ((posPart - negPart + 1) / 2) := by omega
        have hdivR : ((posPart : ℝ) - (negPart : ℝ)) ≤ 2 * (((posPart - negPart + 1) / 2 : Nat) : ℝ) := by
          have hc : ((posPart - negPart : Nat) : ℝ) ≤ ((2 * ((posPart - negPart + 1) / 2) : Nat) : ℝ) := by
            exact_mod_cast hdiv
          rw [Nat.cast_sub hle] at hc; push_cast at hc; exact hc
        linarith
      · have hbf : Nat.ble negPart posPart = false := by
          cases h : Nat.ble negPart posPart
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true h) hle
        have hhn : halfNet = 0 := by dsimp only [halfNet]; rw [ite_eq_right (by simp [hbf])]
        rw [hhn]
        have hltR : (posPart : ℝ) ≤ (negPart : ℝ) := by exact_mod_cast (show posPart ≤ negPart by omega)
        linarith
    have hprod2 : ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) ≤
        Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
      have h2 := mul_le_mul_of_nonneg_right (h2173 (s - 1))
        (Real.exp_pos ((((s - 1 - r : Nat) : ℝ) * ((u1Nat : ℝ) / 16777216) + ((ur1Nat : ℝ) / 16777216) -
          (m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
          (((s - 1 - r - m) * (s - 2 - r - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2)).le
      have h3 : Real.exp (((s - 1 : Nat) : ℝ) * ((1391864 : ℝ) / 16777216)) *
          Real.exp ((((s - 1 - r : Nat) : ℝ) * ((u1Nat : ℝ) / 16777216) + ((ur1Nat : ℝ) / 16777216) -
            (m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
            (((s - 1 - r - m) * (s - 2 - r - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2) ≤
          Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast at hnet_le ⊢; linarith
      exact (hbr2.trans h2).trans h3
    have hexp_merge :
        Real.exp (c : ℝ) * Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) =
        Real.exp ((x2 : ℝ) / 16777216) := by
      rw [← Real.exp_add]; congr 1; dsimp only [x2]; push_cast; ring
    have hfin : (((s * (s + 1) : Nat) : ℝ) / 2) *
        Real.exp ((x2 : ℝ) / 16777216) ≤ (nodeUB : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp2
      push_cast at hexp2 ⊢; linarith
    calc
      Real.exp (c : ℝ) * chernoffSR _ _ (s - 1)
          ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) * ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j)) :=
            mul_le_mul_of_nonneg_left hSR (Real.exp_pos _).le
      _ ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) *
            Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod2 (by positivity)) (Real.exp_pos _).le
      _ = (((s * (s + 1) : Nat) : ℝ) / 2) * Real.exp ((x2 : ℝ) / 16777216) := by
            rw [← hexp_merge]; ring
      _ ≤ (nodeUB : ℝ) := hfin

#print axioms prod_theta3_pi_alpha_le
#print axioms mkShiftedPrecondProfile
#print axioms mkShiftedK0PrecondProfile

end HermiteSVP.Bkz.ChernoffFarkas
