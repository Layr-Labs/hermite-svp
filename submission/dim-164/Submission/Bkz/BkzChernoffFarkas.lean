import Submission.Bkz.BkzChernoffPrecond
import Submission.BkzMath.CohnElkiesBounds96

/-!
# Pure-`Nat` `O(s)` Telescoping Farkas LP Dual Verifier & Shifted-Threshold Balanced-LLL

Provides two zero-`sorry`, zero-`native_decide` `ChernoffProfile s gsRatio` engines:

1. **Pure-`Nat` `O(s)` Sliding-Window Telescoping Farkas LP Dual Engine (`mkFarkasProfile`)**:
   Certifies `ChernoffProfile s gsRatio` for any lattice block satisfying `LocalBkzProfile`:
   - `99/100`-LLL (`d_j - d_{j+1} ≤ ln(50/37)`),
   - Tail-Trim (`d_{s-1} ≤ 0`),
   - Local Primal `BKZ-β₁` (exact or `100/99` slack, using `CohnElkiesBounds96`),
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

private lemma nat_add_eq_exp (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_mul_eq_exp (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq_exp (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq_exp (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq_exp (a b : Nat) : Nat.pow a b = a ^ b := rfl

/-- Degree-7 exact integer upper bound for `5040 * D^7 * exp(r / D)` when `0 ≤ r ≤ D`. -/
def expRemUpperNum (r D : Nat) : Nat :=
  let d2 := Nat.mul D D
  let d3 := Nat.mul d2 D
  let d4 := Nat.mul d2 d2
  let d5 := Nat.mul d4 D
  let d6 := Nat.mul d3 d3
  let d7 := Nat.mul d6 D
  let r2 := Nat.mul r r
  let r3 := Nat.mul r2 r
  let r4 := Nat.mul r2 r2
  let r5 := Nat.mul r4 r
  let r6 := Nat.mul r3 r3
  let r7 := Nat.mul r6 r
  Nat.add (Nat.mul 5040 d7)
    (Nat.add (Nat.mul (Nat.mul 5040 r) d6)
      (Nat.add (Nat.mul (Nat.mul 2520 r2) d5)
        (Nat.add (Nat.mul (Nat.mul 840 r3) d4)
          (Nat.add (Nat.mul (Nat.mul 210 r4) d3)
            (Nat.add (Nat.mul (Nat.mul 42 r5) d2)
              (Nat.add (Nat.mul (Nat.mul 7 r6) D) (Nat.mul 2 r7)))))))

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
      expRemUpperNum, nat_add_eq_exp, nat_mul_eq_exp]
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
        5040 * (D : ℝ) * (D : ℝ) * (D : ℝ) * ((D : ℝ) * (D : ℝ) * (D : ℝ)) * (D : ℝ) +
          5040 * (r : ℝ) * ((D : ℝ) * (D : ℝ) * (D : ℝ) * ((D : ℝ) * (D : ℝ) * (D : ℝ))) +
          2520 * ((r : ℝ) * (r : ℝ)) * ((D : ℝ) * (D : ℝ) * ((D : ℝ) * (D : ℝ)) * (D : ℝ)) +
          840 * ((r : ℝ) * (r : ℝ) * (r : ℝ)) * ((D : ℝ) * (D : ℝ) * ((D : ℝ) * (D : ℝ))) +
          210 * ((r : ℝ) * (r : ℝ) * ((r : ℝ) * (r : ℝ))) * ((D : ℝ) * (D : ℝ) * (D : ℝ)) +
          42 * ((r : ℝ) * (r : ℝ) * ((r : ℝ) * (r : ℝ)) * (r : ℝ)) * ((D : ℝ) * (D : ℝ)) +
          7 * ((r : ℝ) * (r : ℝ) * (r : ℝ) * ((r : ℝ) * (r : ℝ) * (r : ℝ))) * (D : ℝ) +
          2 * ((r : ℝ) * (r : ℝ) * (r : ℝ) * ((r : ℝ) * (r : ℝ) * (r : ℝ)) * (r : ℝ)) := by
      field_simp [hDne]; ring
    have hrew : ((r : ℝ) / (D : ℝ)) ^ 7 * (7 + 1) / (5040 * 7) =
        ((r : ℝ) / (D : ℝ)) ^ 7 * ((7 + 1) / (5040 * 7)) := by ring
    nlinarith [pow_pos hDR 7]
  exact hb.trans hsum_eq

/-- Pure-`Nat` check certifying `mult * Real.exp (xNum / xDen) ≤ ubNum / ubDen`. -/
def expMulCheckNat (mult xNum xDen ubNum ubDen : Nat) : Bool :=
  if Nat.beq xDen 0 || Nat.beq ubDen 0 then false
  else
    let q := Nat.div xNum xDen
    let r := Nat.mod xNum xDen
    let d2 := Nat.mul xDen xDen
    let d7 := Nat.mul (Nat.mul d2 d2) (Nat.mul d2 xDen)
    Nat.ble
      (Nat.mul (Nat.mul (Nat.mul mult ubDen) (Nat.pow 27182818286 q)) (expRemUpperNum r xDen))
      (Nat.mul (Nat.mul ubNum (Nat.pow 10000000000 q)) (Nat.mul 5040 d7))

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
  simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_eq_exp, nat_div_eq_exp, nat_mod_eq_exp, nat_pow_eq_exp] at hchk
  have hd7 : xDen * xDen * (xDen * xDen) * (xDen * xDen * xDen) = xDen ^ 7 := by ring
  rw [hd7] at hchk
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

/-! ## Section 2: `LocalBkzProfile` & Pure-`Nat` `O(s)` Sliding-Window Telescoping Verifier -/

/-- Log-Gram–Schmidt polytope satisfied by a `99/100`-LLL-reduced, tail-trimmed, locally
Primal (and optionally Dual) `BKZ-β₁`-reduced block `d j = ln (gsRatio j)`. -/
structure LocalBkzProfile (s β₁ slackNat : Nat) (useDual : Bool) (d : Nat → ℝ) : Prop where
  hs : 2 ≤ s
  hβ : 2 ≤ β₁
  hβ96 : β₁ ≤ 96
  hd0 : d 0 = 0
  hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (5051776 : ℝ) / 16777216
  htrim : d (s - 1) ≤ 0
  hprimal : ∀ i < s - 1,
    let stop := min (i + β₁) s
    let L := stop - i
    ((L - 1 : Nat) : ℝ) * d i - ∑ j ∈ Finset.Ico (i + 1) stop, d j ≤
      ((L * (lnGbCENat96 L + slackNat) : Nat) : ℝ) / 16777216
  hdual : useDual = true → ∀ i, 1 ≤ i → i < s →
    let start := i + 1 - β₁
    let L := i + 1 - start
    (∑ j ∈ Finset.Ico start i, d j) - ((L - 1 : Nat) : ℝ) * d i ≤
      ((L * (lnGbCENat96 L + slackNat) : Nat) : ℝ) / 16777216

def isSortedFrom (lo : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (i, _) :: rest => Nat.ble lo i && isSortedFrom (i + 1) rest

def lookupNat (k : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, v) :: rest => if Nat.beq i k then v else lookupNat k rest

def popAt (j : Nat) : List (Nat × Nat) → Nat × List (Nat × Nat)
  | (i, v) :: rest => if Nat.beq i j then (v, rest) else (0, (i, v) :: rest)
  | [] => (0, [])

def initDualWin (lim acc : Nat) : List (Nat × Nat) → Nat × List (Nat × Nat)
  | (idx, v) :: rest =>
      if Nat.blt idx lim then initDualWin lim (acc + v) rest
      else (acc, (idx, v) :: rest)
  | [] => (acc, [])

private lemma isSortedFrom_mono {lo₁ lo₂ : Nat} {l : List (Nat × Nat)}
    (hle : lo₁ ≤ lo₂) (hs : isSortedFrom lo₂ l = true) : isSortedFrom lo₁ l = true := by
  cases l with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨i, v⟩
    unfold isSortedFrom at hs ⊢
    simp only [Bool.and_eq_true] at hs ⊢
    exact ⟨Nat.ble_eq_true_of_le (hle.trans (Nat.le_of_ble_eq_true hs.1)), hs.2⟩

private lemma lookupNat_eq_zero_of_lt {lo k : Nat} {l : List (Nat × Nat)}
    (hs : isSortedFrom lo l = true) (hk : k < lo) : lookupNat k l = 0 := by
  induction l generalizing lo with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, v⟩
    unfold isSortedFrom at hs
    simp only [Bool.and_eq_true] at hs
    have hli : lo ≤ i := Nat.le_of_ble_eq_true hs.1
    have hne : Nat.beq i k = false := nat_beq_false (by omega)
    unfold lookupNat
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih hs.2 (by omega)

private lemma popAt_spec {j : Nat} {l : List (Nat × Nat)} (hs : isSortedFrom j l = true) :
    (popAt j l).1 = lookupNat j l ∧
      isSortedFrom (j + 1) (popAt j l).2 = true ∧
      (∀ k, j < k → lookupNat k (popAt j l).2 = lookupNat k l) := by
  cases l with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons p rest =>
    rcases p with ⟨i, v⟩
    unfold isSortedFrom at hs
    simp only [Bool.and_eq_true] at hs
    have hji : j ≤ i := Nat.le_of_ble_eq_true hs.1
    by_cases heq : i = j
    · subst heq
      have hbeq : Nat.beq i i = true := Nat.beq_refl i
      refine ⟨by simp [popAt, lookupNat], ?_, ?_⟩
      · simpa [popAt, hbeq] using hs.2
      · intro k hk
        have hne : Nat.beq i k = false := nat_beq_false (by omega)
        simp [popAt, lookupNat, hne]
    · have hbeq : Nat.beq i j = false := nat_beq_false heq
      have hgt : j + 1 ≤ i := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [popAt, lookupNat, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact (lookupNat_eq_zero_of_lt hs.2 (by omega)).symm
      · simp only [popAt, hbeq, Bool.false_eq_true, ↓reduceIte]
        unfold isSortedFrom
        simp only [Bool.and_eq_true]
        exact ⟨Nat.ble_eq_true_of_le hgt, hs.2⟩
      · intro k _; simp [popAt, hbeq]

private lemma initDualWin_spec {lim : Nat} :
    ∀ (l : List (Nat × Nat)) (lo acc : Nat),
      isSortedFrom lo l = true → lo ≤ lim →
      (initDualWin lim acc l).1 = acc + ∑ k ∈ Finset.Ico lo lim, lookupNat k l ∧
        isSortedFrom lim (initDualWin lim acc l).2 = true ∧
        (∀ k, lim ≤ k → lookupNat k (initDualWin lim acc l).2 = lookupNat k l)
  | [], lo, acc, _, _ => by
    refine ⟨?_, rfl, fun _ _ => rfl⟩
    simp [initDualWin, lookupNat]
  | (i, v) :: rest, lo, acc, hs, hle => by
    unfold isSortedFrom at hs
    simp only [Bool.and_eq_true] at hs
    have hloi : lo ≤ i := Nat.le_of_ble_eq_true hs.1
    by_cases hlt : i < lim
    · have hblt : Nat.blt i lim = true := nat_blt_true hlt
      unfold initDualWin; rw [hblt]; simp only [↓reduceIte]
      have ih := initDualWin_spec (lim := lim) rest (i + 1) (acc + v) hs.2 (by omega)
      refine ⟨?_, ih.2.1, ?_⟩
      · rw [ih.1]
        have hsplit1 : Finset.Ico lo lim = Finset.Ico lo i ∪ Finset.Ico i lim :=
          (Finset.Ico_union_Ico_eq_Ico hloi hlt.le).symm
        have hdisj1 : Disjoint (Finset.Ico lo i) (Finset.Ico i lim) :=
          Finset.Ico_disjoint_Ico_consecutive lo i lim
        have hsplit2 : Finset.Ico i lim = insert i (Finset.Ico (i + 1) lim) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_insert (by simp)]
        have hleft0 : ∑ k ∈ Finset.Ico lo i, lookupNat k ((i, v) :: rest) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hs_i : isSortedFrom i ((i, v) :: rest) = true := by
            unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
          exact lookupNat_eq_zero_of_lt hs_i (Finset.mem_Ico.mp hk).2
        have hmid : lookupNat i ((i, v) :: rest) = v := by simp [lookupNat]
        have hright : ∑ k ∈ Finset.Ico (i + 1) lim, lookupNat k ((i, v) :: rest) =
            ∑ k ∈ Finset.Ico (i + 1) lim, lookupNat k rest := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : Nat.beq i k = false := nat_beq_false (by have := (Finset.mem_Ico.mp hk).1; omega)
          simp [lookupNat, hne]
        rw [hleft0, hmid, hright]; omega
      · intro k hk
        rw [ih.2.2 k hk]
        have hne : Nat.beq i k = false := nat_beq_false (by omega)
        simp [lookupNat, hne]
    · have hblt : Nat.blt i lim = false := nat_blt_false (by omega)
      unfold initDualWin; rw [hblt]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hs_lim : isSortedFrom lim ((i, v) :: rest) = true := by
        unfold isSortedFrom; simp only [Bool.and_eq_true]
        exact ⟨Nat.ble_eq_true_of_le (by omega), hs.2⟩
      refine ⟨?_, hs_lim, ?_⟩
      · have h0 : ∑ k ∈ Finset.Ico lo lim, lookupNat k ((i, v) :: rest) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          exact lookupNat_eq_zero_of_lt hs_lim (Finset.mem_Ico.mp hk).2
        rw [h0, Nat.add_zero]
      · intro _ _; trivial

def primalRhsNat (s β₁ slackNat i : Nat) : Nat :=
  if Nat.blt i (s - 1) then
    let L := min (i + β₁) s - i
    L * (lnGbCENat96 L + slackNat)
  else 0

def dualRhsNat (s β₁ slackNat idx : Nat) : Nat :=
  let i := idx + 1
  if Nat.blt i s then
    let L := i + 1 - (i + 1 - β₁)
    L * (lnGbCENat96 L + slackNat)
  else 0

def sumRhsList (f : Nat → Nat) (acc : Nat) : List (Nat × Nat) → Nat
  | [] => acc
  | (i, v) :: rest => sumRhsList f (acc + v * f i) rest

private lemma sumRhsList_shift (f : Nat → Nat) (l : List (Nat × Nat)) (acc : Nat) :
    sumRhsList f acc l = acc + sumRhsList f 0 l := by
  induction l generalizing acc with
  | nil => simp [sumRhsList]
  | cons p rest ih =>
    rcases p with ⟨i, v⟩
    unfold sumRhsList
    rw [ih (acc + v * f i), ih (0 + v * f i)]; omega

private lemma sum_lookup_mul_le_sumRhs (f : Nat → Nat) :
    ∀ (l : List (Nat × Nat)) (lo hi : Nat),
      isSortedFrom lo l = true →
      ∑ i ∈ Finset.Ico lo hi, lookupNat i l * f i ≤ sumRhsList f 0 l
  | [], lo, hi, _ => by simp [lookupNat, sumRhsList]
  | (i, v) :: rest, lo, hi, hs => by
    unfold isSortedFrom at hs
    simp only [Bool.and_eq_true] at hs
    have hloi : lo ≤ i := Nat.le_of_ble_eq_true hs.1
    have hstep : sumRhsList f 0 ((i, v) :: rest) = v * f i + sumRhsList f 0 rest := by
      conv_lhs => unfold sumRhsList
      rw [Nat.zero_add, sumRhsList_shift]
    rw [hstep]
    have hs_i : isSortedFrom i ((i, v) :: rest) = true := by
      unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
    by_cases hlt : i < hi
    · have hsplit1 : Finset.Ico lo hi = Finset.Ico lo i ∪ Finset.Ico i hi :=
        (Finset.Ico_union_Ico_eq_Ico hloi hlt.le).symm
      have hdisj1 : Disjoint (Finset.Ico lo i) (Finset.Ico i hi) :=
        Finset.Ico_disjoint_Ico_consecutive lo i hi
      have hsplit2 : Finset.Ico i hi = insert i (Finset.Ico (i + 1) hi) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_insert (by simp)]
      have hleft0 : ∑ k ∈ Finset.Ico lo i, lookupNat k ((i, v) :: rest) * f k = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have h0 := lookupNat_eq_zero_of_lt hs_i (Finset.mem_Ico.mp hk).2
        simp [h0]
      have hmid : lookupNat i ((i, v) :: rest) * f i = v * f i := by simp [lookupNat]
      have hright : ∑ k ∈ Finset.Ico (i + 1) hi, lookupNat k ((i, v) :: rest) * f k =
          ∑ k ∈ Finset.Ico (i + 1) hi, lookupNat k rest * f k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : Nat.beq i k = false := nat_beq_false (by have := (Finset.mem_Ico.mp hk).1; omega)
        simp [lookupNat, hne]
      rw [hleft0, hmid, hright, Nat.zero_add]
      exact Nat.add_le_add_left (sum_lookup_mul_le_sumRhs f rest (i + 1) hi hs.2) _
    · have h0 : ∑ k ∈ Finset.Ico lo hi, lookupNat k ((i, v) :: rest) * f k = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hlt_i : k < i := by have := (Finset.mem_Ico.mp hk).2; omega
        have hlk := lookupNat_eq_zero_of_lt hs_i hlt_i
        simp [hlk]
      rw [h0]; exact Nat.zero_le _

/-- Primal BKZ column identity: swaps `∑_{j=1}^{s-1}` and `∑_{i=0}^{s-2}` in `O(1)` lines. -/
private lemma primal_bkz_sum_le {s β₁ slackNat : Nat} {useDual : Bool} {d : Nat → ℝ}
    (hp : LocalBkzProfile s β₁ slackNat useDual d)
    (mP : List (Nat × Nat)) (hsP : isSortedFrom 0 mP = true) :
    ∑ j ∈ Finset.Ico 1 s,
        ((((min (j + β₁) s - j - 1) * lookupNat j mP : Nat) : ℝ) -
          ((∑ i ∈ Finset.Ico (j + 1 - β₁) j, lookupNat i mP : Nat) : ℝ)) * d j ≤
      (sumRhsList (primalRhsNat s β₁ slackNat) 0 mP : ℝ) / 16777216 := by
  have hs2 := hp.hs
  have hβ2 := hp.hβ
  have hrew :
      ∑ j ∈ Finset.Ico 1 s,
          ((((min (j + β₁) s - j - 1) * lookupNat j mP : Nat) : ℝ) -
            ((∑ i ∈ Finset.Ico (j + 1 - β₁) j, lookupNat i mP : Nat) : ℝ)) * d j =
      ∑ i ∈ Finset.Ico 0 (s - 1), (lookupNat i mP : ℝ) *
        (((min (i + β₁) s - i - 1 : Nat) : ℝ) * d i - ∑ j ∈ Finset.Ico (i + 1) (min (i + β₁) s), d j) := by
    have hsplit_lhs :
        ∑ j ∈ Finset.Ico 1 s,
            ((((min (j + β₁) s - j - 1) * lookupNat j mP : Nat) : ℝ) -
              ((∑ i ∈ Finset.Ico (j + 1 - β₁) j, lookupNat i mP : Nat) : ℝ)) * d j =
        (∑ j ∈ Finset.Ico 1 s, (((min (j + β₁) s - j - 1) * lookupNat j mP : Nat) : ℝ) * d j) -
        (∑ j ∈ Finset.Ico 1 s, ((∑ i ∈ Finset.Ico (j + 1 - β₁) j, lookupNat i mP : Nat) : ℝ) * d j) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hsplit_rhs :
        ∑ i ∈ Finset.Ico 0 (s - 1), (lookupNat i mP : ℝ) *
          (((min (i + β₁) s - i - 1 : Nat) : ℝ) * d i - ∑ j ∈ Finset.Ico (i + 1) (min (i + β₁) s), d j) =
        (∑ i ∈ Finset.Ico 0 (s - 1), (lookupNat i mP : ℝ) * (((min (i + β₁) s - i - 1 : Nat) : ℝ) * d i)) -
        (∑ i ∈ Finset.Ico 0 (s - 1), (lookupNat i mP : ℝ) * (∑ j ∈ Finset.Ico (i + 1) (min (i + β₁) s), d j)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit_lhs, hsplit_rhs]
    congr 1
    · -- First sums match: j = s - 1 has coeff 0, i = 0 has d 0 = 0
      have hs1 : Finset.Ico 1 s = insert (s - 1) (Finset.Ico 1 (s - 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hs0 : Finset.Ico 0 (s - 1) = insert 0 (Finset.Ico 1 (s - 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hs1, Finset.sum_insert (by simp), hs0, Finset.sum_insert (by simp)]
      have htop0 : min ((s - 1) + β₁) s - (s - 1) - 1 = 0 := by omega
      rw [htop0, hp.hd0]; simp only [Nat.zero_mul, Nat.cast_zero, zero_mul, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    · -- Second sums match by Finset.sum_comm on {(i, j) : 0 ≤ i < j < s ∧ j < i + β₁}
      have hL :
          ∑ j ∈ Finset.Ico 1 s, ((∑ i ∈ Finset.Ico (j + 1 - β₁) j, lookupNat i mP : Nat) : ℝ) * d j =
          ∑ j ∈ Finset.Ico 1 s, ∑ i ∈ Finset.Ico 0 (s - 1),
            if i < j ∧ j < i + β₁ then (lookupNat i mP : ℝ) * d j else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 := (Finset.mem_Ico.mp hj).1
        have hjs := (Finset.mem_Ico.mp hj).2
        rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_filter]
        have hfilt : (Finset.Ico 0 (s - 1)).filter (fun i => i < j ∧ j < i + β₁) = Finset.Ico (j + 1 - β₁) j := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hfilt]
      have hR :
          ∑ i ∈ Finset.Ico 0 (s - 1), (lookupNat i mP : ℝ) * (∑ j ∈ Finset.Ico (i + 1) (min (i + β₁) s), d j) =
          ∑ i ∈ Finset.Ico 0 (s - 1), ∑ j ∈ Finset.Ico 1 s,
            if i < j ∧ j < i + β₁ then (lookupNat i mP : ℝ) * d j else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have his := (Finset.mem_Ico.mp hi).2
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (Finset.Ico 1 s).filter (fun j => i < j ∧ j < i + β₁) = Finset.Ico (i + 1) (min (i + β₁) s) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hfilt]
      rw [hL, hR, Finset.sum_comm]
  rw [hrew]
  have hsum_le :
      ∑ i ∈ Finset.Ico 0 (s - 1), (lookupNat i mP : ℝ) *
          (((min (i + β₁) s - i - 1 : Nat) : ℝ) * d i - ∑ j ∈ Finset.Ico (i + 1) (min (i + β₁) s), d j) ≤
      ∑ i ∈ Finset.Ico 0 (s - 1), (lookupNat i mP : ℝ) * ((primalRhsNat s β₁ slackNat i : ℝ) / 16777216) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have his : i < s - 1 := (Finset.mem_Ico.mp hi).2
    have hblt : Nat.blt i (s - 1) = true := by simp [Nat.blt_eq, his]
    have hpi := hp.hprimal i his
    have hpr : (primalRhsNat s β₁ slackNat i : ℝ) / 16777216 =
        (((min (i + β₁) s - i) * (lnGbCENat96 (min (i + β₁) s - i) + slackNat) : Nat) : ℝ) / 16777216 := by
      unfold primalRhsNat; rw [hblt]; simp
    rw [hpr]
    exact mul_le_mul_of_nonneg_left hpi (Nat.cast_nonneg _)
  have hrhs_le := sum_lookup_mul_le_sumRhs (primalRhsNat s β₁ slackNat) mP 0 (s - 1) hsP
  have hrhs_R : ((∑ i ∈ Finset.Ico 0 (s - 1), lookupNat i mP * primalRhsNat s β₁ slackNat i : Nat) : ℝ) ≤
      (sumRhsList (primalRhsNat s β₁ slackNat) 0 mP : ℝ) := by exact_mod_cast hrhs_le
  have hsum_eq :
      ∑ i ∈ Finset.Ico 0 (s - 1), (lookupNat i mP : ℝ) * ((primalRhsNat s β₁ slackNat i : ℝ) / 16777216) =
      ((∑ i ∈ Finset.Ico 0 (s - 1), lookupNat i mP * primalRhsNat s β₁ slackNat i : Nat) : ℝ) / 16777216 := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  exact hsum_le.trans (by rw [hsum_eq]; exact div_le_div_of_nonneg_right hrhs_R (by norm_num))

/-- Dual BKZ column identity: swaps `∑_{j=1}^{s-1}` and `∑_{idx=0}^{s-2}` (`i = idx + 1`). -/
private lemma dual_bkz_sum_le {s β₁ slackNat : Nat} {d : Nat → ℝ}
    (hp : LocalBkzProfile s β₁ slackNat true d)
    (mD : List (Nat × Nat)) (hsD : isSortedFrom 0 mD = true) :
    ∑ j ∈ Finset.Ico 1 s,
        (((∑ idx ∈ Finset.Ico j (min s (j + β₁) - 1), lookupNat idx mD : Nat) : ℝ) -
          (((j - (j + 1 - β₁)) * lookupNat (j - 1) mD : Nat) : ℝ)) * d j ≤
      (sumRhsList (dualRhsNat s β₁ slackNat) 0 mD : ℝ) / 16777216 := by
  have hs2 := hp.hs
  have hβ2 := hp.hβ
  have hrew :
      ∑ j ∈ Finset.Ico 1 s,
          (((∑ idx ∈ Finset.Ico j (min s (j + β₁) - 1), lookupNat idx mD : Nat) : ℝ) -
            (((j - (j + 1 - β₁)) * lookupNat (j - 1) mD : Nat) : ℝ)) * d j =
      ∑ idx ∈ Finset.Ico 0 (s - 1), (lookupNat idx mD : ℝ) *
        ((∑ j ∈ Finset.Ico (idx + 2 - β₁) (idx + 1), d j) -
          (((idx + 2 - (idx + 2 - β₁) - 1 : Nat) : ℝ) * d (idx + 1))) := by
    have hsplit_lhs :
        ∑ j ∈ Finset.Ico 1 s,
            (((∑ idx ∈ Finset.Ico j (min s (j + β₁) - 1), lookupNat idx mD : Nat) : ℝ) -
              (((j - (j + 1 - β₁)) * lookupNat (j - 1) mD : Nat) : ℝ)) * d j =
        (∑ j ∈ Finset.Ico 1 s, ((∑ idx ∈ Finset.Ico j (min s (j + β₁) - 1), lookupNat idx mD : Nat) : ℝ) * d j) -
        (∑ j ∈ Finset.Ico 1 s, (((j - (j + 1 - β₁)) * lookupNat (j - 1) mD : Nat) : ℝ) * d j) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hsplit_rhs :
        ∑ idx ∈ Finset.Ico 0 (s - 1), (lookupNat idx mD : ℝ) *
          ((∑ j ∈ Finset.Ico (idx + 2 - β₁) (idx + 1), d j) -
            (((idx + 2 - (idx + 2 - β₁) - 1 : Nat) : ℝ) * d (idx + 1))) =
        (∑ idx ∈ Finset.Ico 0 (s - 1), (lookupNat idx mD : ℝ) * (∑ j ∈ Finset.Ico (idx + 2 - β₁) (idx + 1), d j)) -
        (∑ idx ∈ Finset.Ico 0 (s - 1), (lookupNat idx mD : ℝ) * (((idx + 2 - (idx + 2 - β₁) - 1 : Nat) : ℝ) * d (idx + 1))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit_lhs, hsplit_rhs]
    congr 1
    · -- First sums match by Finset.sum_comm on {(idx, j) : 1 ≤ j ≤ idx ∧ idx + 1 < j + β₁}
      have hL :
          ∑ j ∈ Finset.Ico 1 s, ((∑ idx ∈ Finset.Ico j (min s (j + β₁) - 1), lookupNat idx mD : Nat) : ℝ) * d j =
          ∑ j ∈ Finset.Ico 1 s, ∑ idx ∈ Finset.Ico 0 (s - 1),
            if j ≤ idx ∧ idx + 1 < j + β₁ then (lookupNat idx mD : ℝ) * d j else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 := (Finset.mem_Ico.mp hj).1
        have hjs := (Finset.mem_Ico.mp hj).2
        rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_filter]
        have hfilt : (Finset.Ico 0 (s - 1)).filter (fun idx => j ≤ idx ∧ idx + 1 < j + β₁) =
            Finset.Ico j (min s (j + β₁) - 1) := by
          ext idx; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hfilt]
      have hR :
          ∑ idx ∈ Finset.Ico 0 (s - 1), (lookupNat idx mD : ℝ) * (∑ j ∈ Finset.Ico (idx + 2 - β₁) (idx + 1), d j) =
          ∑ idx ∈ Finset.Ico 0 (s - 1), ∑ j ∈ Finset.Ico 1 s,
            if j ≤ idx ∧ idx + 1 < j + β₁ then (lookupNat idx mD : ℝ) * d j else 0 := by
        refine Finset.sum_congr rfl fun idx hidx => ?_
        have hidxs := (Finset.mem_Ico.mp hidx).2
        have hzero_drop : ∑ j ∈ Finset.Ico (idx + 2 - β₁) (idx + 1), d j =
            ∑ j ∈ Finset.Ico (max 1 (idx + 2 - β₁)) (idx + 1), d j := by
          by_cases h0 : idx + 2 - β₁ = 0
          · rw [h0, show max 1 0 = 1 by decide]
            have hsp : Finset.Ico 0 (idx + 1) = insert 0 (Finset.Ico 1 (idx + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), hp.hd0, zero_add]
          · rw [show max 1 (idx + 2 - β₁) = idx + 2 - β₁ by omega]
        rw [hzero_drop, Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (Finset.Ico 1 s).filter (fun j => j ≤ idx ∧ idx + 1 < j + β₁) =
            Finset.Ico (max 1 (idx + 2 - β₁)) (idx + 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hfilt]
      rw [hL, hR, Finset.sum_comm]
    · -- Second sums match by shift j = idx + 1
      have hshift :
          ∑ j ∈ Finset.Ico 1 s, (((j - (j + 1 - β₁)) * lookupNat (j - 1) mD : Nat) : ℝ) * d j =
          ∑ idx ∈ Finset.Ico 0 (s - 1),
            ((((idx + 1) - ((idx + 1) + 1 - β₁)) * lookupNat idx mD : Nat) : ℝ) * d (idx + 1) := by
        have hsn : s = (s - 1) + 1 := by omega
        have h1 : Finset.Ico 1 ((s - 1) + 1) = (Finset.Ico 0 (s - 1)).image (· + 1) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_image]; constructor
          · intro hx; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨y, ⟨_, hy⟩, rfl⟩; omega
        rw [hsn, h1, Finset.sum_image (fun a _ b _ h => by omega)]
        refine Finset.sum_congr rfl fun idx _ => by simp
      rw [hshift]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have heq : (idx + 1) - (idx + 1 + 1 - β₁) = idx + 2 - (idx + 2 - β₁) - 1 := by omega
      rw [heq]; push_cast; ring
  rw [hrew]
  have hsum_le :
      ∑ idx ∈ Finset.Ico 0 (s - 1), (lookupNat idx mD : ℝ) *
          ((∑ j ∈ Finset.Ico (idx + 2 - β₁) (idx + 1), d j) -
            (((idx + 2 - (idx + 2 - β₁) - 1 : Nat) : ℝ) * d (idx + 1))) ≤
      ∑ idx ∈ Finset.Ico 0 (s - 1), (lookupNat idx mD : ℝ) * ((dualRhsNat s β₁ slackNat idx : ℝ) / 16777216) := by
    refine Finset.sum_le_sum fun idx hidx => ?_
    have hidxs : idx < s - 1 := (Finset.mem_Ico.mp hidx).2
    have hblt : Nat.blt (idx + 1) s = true := nat_blt_true (by omega)
    have hdi := hp.hdual rfl (idx + 1) (by omega) (by omega)
    have hdr : (dualRhsNat s β₁ slackNat idx : ℝ) / 16777216 =
        (((idx + 2 - (idx + 2 - β₁)) * (lnGbCENat96 (idx + 2 - (idx + 2 - β₁)) + slackNat) : Nat) : ℝ) / 16777216 := by
      unfold dualRhsNat; dsimp only []; rw [hblt]; simp [Nat.add_assoc]
    rw [hdr]
    exact mul_le_mul_of_nonneg_left hdi (Nat.cast_nonneg _)
  have hrhs_le := sum_lookup_mul_le_sumRhs (dualRhsNat s β₁ slackNat) mD 0 (s - 1) hsD
  have hrhs_R : ((∑ idx ∈ Finset.Ico 0 (s - 1), lookupNat idx mD * dualRhsNat s β₁ slackNat idx : Nat) : ℝ) ≤
      (sumRhsList (dualRhsNat s β₁ slackNat) 0 mD : ℝ) := by exact_mod_cast hrhs_le
  have hsum_eq :
      ∑ idx ∈ Finset.Ico 0 (s - 1), (lookupNat idx mD : ℝ) * ((dualRhsNat s β₁ slackNat idx : ℝ) / 16777216) =
      ((∑ idx ∈ Finset.Ico 0 (s - 1), lookupNat idx mD * dualRhsNat s β₁ slackNat idx : Nat) : ℝ) / 16777216 := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun idx _ => by push_cast; ring
  exact hsum_le.trans (by rw [hsum_eq]; exact div_le_div_of_nonneg_right hrhs_R (by norm_num))

/-- Weight mode for `O(1)` per-step pure-`Nat` weight extraction inside `teleLoopNat`. -/
inductive WeightSpec where
  | unitNeg (j0 : Nat)
  | unitPos (j0 : Nat)
  | negList (alphas : List Nat)

def weightAt (ws : WeightSpec) (j : Nat) : Nat × Nat × WeightSpec :=
  match ws with
  | .unitNeg j0 => (0, if Nat.beq j j0 then 1 else 0, .unitNeg j0)
  | .unitPos j0 => (if Nat.beq j j0 then 1 else 0, 0, .unitPos j0)
  | .negList (a :: rest) => (0, a, .negList rest)
  | .negList [] => (0, 0, .negList [])

def weightValR (ws : WeightSpec) (j0 j : Nat) : ℝ :=
  match ws with
  | .unitNeg t => if j = t then -1 else 0
  | .unitPos t => if j = t then 1 else 0
  | .negList alphas => -((alphas.getD (j - j0) 0 : Nat) : ℝ)

/-- **Pure-`Nat` `O(s)` Sliding-Window Telescoping Loop**:
Computes `some sumQ` iff `q_j ≥ 0` holds at every step `j = 1..s-1` using strictly `Nat` ops! -/
def teleLoopNat (s β₁ : Nat) (useDual : Bool) (D : Nat) :
    Nat → Nat → WeightSpec →
    List (Nat × Nat) → List (Nat × Nat) → Nat →
    List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) → Nat →
    Nat → Nat → Option Nat
  | 0, _, _, _, _, _, _, _, _, _, _, sumQ => some sumQ
  | rem + 1, j, ws, leadP, lagP, winP, leadD, dropD, farD, winD, qCur, sumQ =>
    let (wP, wN, ws') := weightAt ws j
    let (vj, leadP') := popAt j leadP
    let bkzPosP := (min (j + β₁) s - j - 1) * vj
    let bkzNegP := winP
    let (lagP', winP') :=
      if Nat.ble β₁ (j + 1) then
        let (vLag, lNext) := popAt (j + 1 - β₁) lagP
        (lNext, (winP + vj) - vLag)
      else (lagP, winP + vj)
    let (bkzPosD, bkzNegD, leadD', dropD', farD', winD') :=
      if useDual then
        let (uCur, ldNext) := popAt (j - 1) leadD
        let bnd := (j - (j + 1 - β₁)) * uCur
        let bpd := winD
        let (uDrop, drNext) := popAt j dropD
        if Nat.blt (j + β₁) s then
          let (uAdd, frNext) := popAt (j + β₁ - 1) farD
          (bpd, bnd, ldNext, drNext, frNext, (winD + uAdd) - uDrop)
        else
          (bpd, bnd, ldNext, drNext, farD, winD - uDrop)
      else (0, 0, leadD, dropD, farD, winD)
    let addTerm := D * wP + bkzNegP + bkzNegD
    let subTerm := D * wN + bkzPosP + bkzPosD
    if Nat.ble subTerm (qCur + addTerm) then
      teleLoopNat s β₁ useDual D rem (j + 1) ws' leadP' lagP' winP' leadD' dropD' farD' winD'
        ((qCur + addTerm) - subTerm) (sumQ + qCur)
    else none

/-- Pure-`Nat` single-call Farkas bound checker: returns `true` iff `D * ∑ w_j d_j ≤ boundNat / 16777216`. -/
def teleCheckNat (s β₁ slackNat : Nat) (useDual : Bool) (D : Nat) (ws : WeightSpec)
    (t0 : Nat) (mP mD : List (Nat × Nat)) (boundNat : Nat) : Bool :=
  if isSortedFrom 0 mP && (if useDual then isSortedFrom 0 mD else true) then
    let (v0, leadP0) := popAt 0 mP
    let (dropD0, winD0, farD0) :=
      if useDual then
        let (_, dr0) := popAt 0 mD
        let (wd0, fr0) := initDualWin (min s (1 + β₁) - 1) 0 dr0
        (dr0, wd0, fr0)
      else ([], 0, [])
    match teleLoopNat s β₁ useDual D (s - 1) 1 ws leadP0 mP v0 mD dropD0 farD0 winD0 t0 0 with
    | some sumQ =>
      let rhsP := sumRhsList (primalRhsNat s β₁ slackNat) 0 mP
      let rhsD := if useDual then sumRhsList (dualRhsNat s β₁ slackNat) 0 mD else 0
      Nat.ble (sumQ * 5051776 + rhsP + rhsD) boundNat
    | none => false
  else false

private lemma teleLoopNat_sound {s β₁ slackNat : Nat} {useDual : Bool} {d : Nat → ℝ}
    (hp : LocalBkzProfile s β₁ slackNat useDual d)
    (D : Nat) (mP mD : List (Nat × Nat)) :
    ∀ (rem j : Nat) (ws : WeightSpec)
      (leadP lagP : List (Nat × Nat)) (winP : Nat)
      (leadD dropD farD : List (Nat × Nat)) (winD : Nat)
      (qCur sumQ accOut : Nat),
      1 ≤ j → j + rem = s →
      isSortedFrom j leadP = true → (∀ k, j ≤ k → lookupNat k leadP = lookupNat k mP) →
      isSortedFrom (j + 1 - β₁) lagP = true → (∀ k, j + 1 - β₁ ≤ k → lookupNat k lagP = lookupNat k mP) →
      winP = ∑ i ∈ Finset.Ico (j + 1 - β₁) j, lookupNat i mP →
      (useDual = true →
        isSortedFrom (j - 1) leadD = true ∧ (∀ k, j - 1 ≤ k → lookupNat k leadD = lookupNat k mD) ∧
        isSortedFrom j dropD = true ∧ (∀ k, j ≤ k → lookupNat k dropD = lookupNat k mD) ∧
        isSortedFrom (min s (j + β₁) - 1) farD = true ∧
        (∀ k, min s (j + β₁) - 1 ≤ k → lookupNat k farD = lookupNat k mD) ∧
        winD = ∑ idx ∈ Finset.Ico j (min s (j + β₁) - 1), lookupNat idx mD) →
      teleLoopNat s β₁ useDual D rem j ws leadP lagP winP leadD dropD farD winD qCur sumQ = some accOut →
      (sumQ ≤ accOut) ∧
      (∑ k ∈ Finset.Ico j s,
        ((D : ℝ) * weightValR ws j k -
          ((((min (k + β₁) s - k - 1) * lookupNat k mP : Nat) : ℝ) -
            ((∑ i ∈ Finset.Ico (k + 1 - β₁) k, lookupNat i mP : Nat) : ℝ)) -
          (if useDual then
            (((∑ idx ∈ Finset.Ico k (min s (k + β₁) - 1), lookupNat idx mD : Nat) : ℝ) -
              (((k - (k + 1 - β₁)) * lookupNat (k - 1) mD : Nat) : ℝ))
          else 0)) * d k) + (qCur : ℝ) * d (j - 1) ≤
        ((accOut - sumQ : Nat) : ℝ) * ((5051776 : ℝ) / 16777216)
  | 0, j, ws, _, _, _, _, _, _, _, qCur, sumQ, accOut, hj1, hjs, _, _, _, _, _, _, hres => by
    unfold teleLoopNat at hres
    have heq : sumQ = accOut := Option.some.inj hres
    subst heq
    have hjeq : j = s := by omega
    subst hjeq
    refine ⟨le_rfl, ?_⟩
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Nat.sub_self, Nat.cast_zero, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hp.htrim
  | rem + 1, j, ws, leadP, lagP, winP, leadD, dropD, farD, winD, qCur, sumQ, accOut,
      hj1, hjs, hsLeadP, hlLeadP, hsLagP, hlLagP, hWinP, hDualInv, hres => by
    have hβ2 := hp.hβ
    have hj_lt : j < s := by omega
    unfold teleLoopNat at hres
    dsimp only [] at hres
    set wTri := weightAt ws j
    set wP := wTri.1
    set wN := wTri.2.1
    set ws' := wTri.2.2
    have hpPop := popAt_spec hsLeadP
    set vj := (popAt j leadP).1
    set leadP' := (popAt j leadP).2
    have hvj_eq : vj = lookupNat j mP := hpPop.1.trans (hlLeadP j le_rfl)
    have hLeadP'_lk : ∀ k, j + 1 ≤ k → lookupNat k leadP' = lookupNat k mP := fun k hk =>
      (hpPop.2.2 k (by omega)).trans (hlLeadP k (by omega))
    set stepP := (if Nat.ble β₁ (j + 1) then
        let (vLag, lNext) := popAt (j + 1 - β₁) lagP
        (lNext, (winP + vj) - vLag)
      else (lagP, winP + vj))
    set stepD := (if useDual then
        let (uCur, ldNext) := popAt (j - 1) leadD
        let bnd := (j - (j + 1 - β₁)) * uCur
        let bpd := winD
        let (uDrop, drNext) := popAt j dropD
        if Nat.blt (j + β₁) s then
          let (uAdd, frNext) := popAt (j + β₁ - 1) farD
          (bpd, bnd, ldNext, drNext, frNext, (winD + uAdd) - uDrop)
        else
          (bpd, bnd, ldNext, drNext, farD, winD - uDrop)
      else (0, 0, leadD, dropD, farD, winD))
    -- Primal sliding window maintenance
    have hPrimalStep :
        isSortedFrom (j + 2 - β₁) stepP.1 = true ∧
        (∀ k, j + 2 - β₁ ≤ k → lookupNat k stepP.1 = lookupNat k mP) ∧
        stepP.2 = ∑ i ∈ Finset.Ico (j + 2 - β₁) (j + 1), lookupNat i mP := by
      dsimp only [stepP]
      by_cases hble : β₁ ≤ j + 1
      · rw [ite_eq_left (Nat.ble_eq_true_of_le hble)]
        have hpopL := popAt_spec hsLagP
        have hidx_eq : (j + 1 - β₁) + 1 = j + 2 - β₁ := by omega
        refine ⟨hidx_eq ▸ hpopL.2.1, fun k hk => (hpopL.2.2 k (by omega)).trans (hlLagP k (by omega)), ?_⟩
        dsimp only []
        rw [hWinP, hvj_eq, hpopL.1, hlLagP (j + 1 - β₁) le_rfl]
        have hadd_top : (∑ i ∈ Finset.Ico (j + 1 - β₁) j, lookupNat i mP) + lookupNat j mP =
            ∑ i ∈ Finset.Ico (j + 1 - β₁) (j + 1), lookupNat i mP :=
          (Finset.sum_Ico_succ_top (by omega) _).symm
        have hsplit_bot : Finset.Ico (j + 1 - β₁) (j + 1) =
            insert (j + 1 - β₁) (Finset.Ico (j + 2 - β₁) (j + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hadd_top, hsplit_bot, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
        omega
      · have hbf : Nat.ble β₁ (j + 1) = false := by
          cases h : Nat.ble β₁ (j + 1)
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true h) hble
        rw [ite_eq_right (by simp [hbf])]
        have h01 : j + 1 - β₁ = 0 := by omega
        have h02 : j + 2 - β₁ = 0 := by omega
        rw [h02]
        refine ⟨h01 ▸ hsLagP, fun k hk => hlLagP k (by omega), ?_⟩
        dsimp only []
        rw [hWinP, hvj_eq, h01]
        exact (Finset.sum_Ico_succ_top (by omega) _).symm
    -- Dual sliding window maintenance (when useDual = true)
    have hDualStep :
        (if useDual then
          ((stepD.1 : ℝ) - (stepD.2.1 : ℝ)) =
            ((∑ idx ∈ Finset.Ico j (min s (j + β₁) - 1), lookupNat idx mD : Nat) : ℝ) -
            (((j - (j + 1 - β₁)) * lookupNat (j - 1) mD : Nat) : ℝ)
        else (stepD.1 = 0 ∧ stepD.2.1 = 0)) ∧
        (useDual = true →
          isSortedFrom j stepD.2.2.1 = true ∧ (∀ k, j ≤ k → lookupNat k stepD.2.2.1 = lookupNat k mD) ∧
          isSortedFrom (j + 1) stepD.2.2.2.1 = true ∧ (∀ k, j + 1 ≤ k → lookupNat k stepD.2.2.2.1 = lookupNat k mD) ∧
          isSortedFrom (min s (j + 1 + β₁) - 1) stepD.2.2.2.2.1 = true ∧
          (∀ k, min s (j + 1 + β₁) - 1 ≤ k → lookupNat k stepD.2.2.2.2.1 = lookupNat k mD) ∧
          stepD.2.2.2.2.2 = ∑ idx ∈ Finset.Ico (j + 1) (min s (j + 1 + β₁) - 1), lookupNat idx mD) := by
      cases useDual with
      | false =>
        exact ⟨⟨rfl, rfl⟩, fun h => by cases h⟩
      | true =>
        rcases hDualInv rfl with ⟨hsLD, hlLD, hsDD, hlDD, hsFD, hlFD, hWD⟩
        have hpopLD := popAt_spec hsLD
        have hpopDD := popAt_spec hsDD
        have hj1_add : (j - 1) + 1 = j := by omega
        have huCur : (popAt (j - 1) leadD).1 = lookupNat (j - 1) mD := hpopLD.1.trans (hlLD (j - 1) le_rfl)
        have huDrop : (popAt j dropD).1 = lookupNat j mD := hpopDD.1.trans (hlDD j le_rfl)
        dsimp only [stepD]
        simp only [↓reduceIte]
        by_cases hfar : j + β₁ < s
        · have hblt : Nat.blt (j + β₁) s = true := nat_blt_true hfar
          rw [ite_eq_left hblt]
          have hmin1 : min s (j + β₁) - 1 = j + β₁ - 1 := by omega
          have hmin2 : min s (j + 1 + β₁) - 1 = j + β₁ := by omega
          have hpopFD := popAt_spec (hmin1 ▸ hsFD)
          have huAdd : (popAt (j + β₁ - 1) farD).1 = lookupNat (j + β₁ - 1) mD :=
            hpopFD.1.trans (hlFD (j + β₁ - 1) (by omega))
          have hfd_add : (j + β₁ - 1) + 1 = min s (j + 1 + β₁) - 1 := by omega
          refine ⟨by rw [hWD, huCur], fun _ => ⟨hj1_add ▸ hpopLD.2.1,
            fun k hk => (hpopLD.2.2 k (by omega)).trans (hlLD k (by omega)),
            hpopDD.2.1, fun k hk => (hpopDD.2.2 k (by omega)).trans (hlDD k (by omega)),
            hfd_add ▸ hpopFD.2.1, fun k hk => (hpopFD.2.2 k (by omega)).trans (hlFD k (by omega)), ?_⟩⟩
          dsimp only []
          rw [hWD, huAdd, huDrop, hmin1, hmin2]
          have hadd_top : (∑ idx ∈ Finset.Ico j (j + β₁ - 1), lookupNat idx mD) + lookupNat (j + β₁ - 1) mD =
              ∑ idx ∈ Finset.Ico j (j + β₁), lookupNat idx mD := by
            have hstep := Finset.sum_Ico_succ_top (a := j) (b := j + β₁ - 1) (by omega) (fun idx => lookupNat idx mD)
            rw [show j + β₁ - 1 + 1 = j + β₁ by omega] at hstep
            exact hstep.symm
          have hsplit_bot : Finset.Ico j (j + β₁) = insert j (Finset.Ico (j + 1) (j + β₁)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hadd_top, hsplit_bot, Finset.sum_insert (by simp)]
          omega
        · have hblt : Nat.blt (j + β₁) s = false := nat_blt_false (by omega)
          rw [ite_eq_right (by simp [hblt])]
          have hmin1 : min s (j + β₁) - 1 = s - 1 := by omega
          have hmin2 : min s (j + 1 + β₁) - 1 = s - 1 := by omega
          refine ⟨by rw [hWD, huCur], fun _ => ⟨hj1_add ▸ hpopLD.2.1,
            fun k hk => (hpopLD.2.2 k (by omega)).trans (hlLD k (by omega)),
            hpopDD.2.1, fun k hk => (hpopDD.2.2 k (by omega)).trans (hlDD k (by omega)),
            by rw [hmin2]; exact hmin1 ▸ hsFD,
            fun k hk => hlFD k (by omega), ?_⟩⟩
          dsimp only []
          rw [hWD, huDrop, hmin1, hmin2]
          by_cases hjlast : j < s - 1
          · have hsplit : Finset.Ico j (s - 1) = insert j (Finset.Ico (j + 1) (s - 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]; omega
          · have hjeq : j = s - 1 := by omega
            have he1 : Finset.Ico j (s - 1) = ∅ := by ext x; simp; omega
            have he2 : Finset.Ico (j + 1) (s - 1) = ∅ := by ext x; simp; omega
            rw [he1, he2, Finset.sum_empty]; omega
    set addTerm := D * wP + winP + stepD.2.1
    set subTerm := D * wN + ((min (j + β₁) s - j - 1) * vj) + stepD.1
    have hres_eq :
        (if Nat.ble subTerm (qCur + addTerm) then
          teleLoopNat s β₁ useDual D rem (j + 1) ws' leadP' stepP.1 stepP.2
            stepD.2.2.1 stepD.2.2.2.1 stepD.2.2.2.2.1 stepD.2.2.2.2.2
            ((qCur + addTerm) - subTerm) (sumQ + qCur)
        else none) = some accOut := hres
    by_cases hble_q : Nat.ble subTerm (qCur + addTerm) = true
    · rw [ite_eq_left hble_q] at hres_eq
      have hsub_le : subTerm ≤ qCur + addTerm := Nat.le_of_ble_eq_true hble_q
      have hih := teleLoopNat_sound hp D mP mD rem (j + 1) ws' leadP' stepP.1 stepP.2
        stepD.2.2.1 stepD.2.2.2.1 stepD.2.2.2.2.1 stepD.2.2.2.2.2
        ((qCur + addTerm) - subTerm) (sumQ + qCur) accOut
        (by omega) (by omega) hpPop.2.1 hLeadP'_lk hPrimalStep.1 hPrimalStep.2.1 hPrimalStep.2.2 hDualStep.2 hres_eq
      have hle_sum : sumQ ≤ accOut := le_trans (Nat.le_add_right sumQ qCur) hih.1
      refine ⟨hle_sum, ?_⟩
      have hw_j : (wP : ℝ) - (wN : ℝ) = weightValR ws j j := by
        cases ws with
        | unitNeg t =>
          dsimp only [wP, wN, wTri, weightAt, weightValR]
          by_cases hjt : j = t
          · subst hjt; simp [Nat.beq_refl]
          · have hbf : Nat.beq j t = false := nat_beq_false hjt
            simp [hjt, hbf]
        | unitPos t =>
          dsimp only [wP, wN, wTri, weightAt, weightValR]
          by_cases hjt : j = t
          · subst hjt; simp [Nat.beq_refl]
          · have hbf : Nat.beq j t = false := nat_beq_false hjt
            simp [hjt, hbf]
        | negList alphas =>
          cases alphas with
          | nil => simp [wP, wN, wTri, weightAt, weightValR]
          | cons a rest => simp [wP, wN, wTri, weightAt, weightValR]
      have hw_rest : ∀ k ∈ Finset.Ico (j + 1) s, weightValR ws' (j + 1) k = weightValR ws j k := by
        intro k hk
        have hkj : j + 1 ≤ k := (Finset.mem_Ico.mp hk).1
        cases ws with
        | unitNeg t => rfl
        | unitPos t => rfl
        | negList alphas =>
          cases alphas with
          | nil => simp [ws', wTri, weightAt, weightValR]
          | cons a rest =>
            simp only [ws', wTri, weightAt, weightValR]
            have hsub : k - j = (k - (j + 1)) + 1 := by omega
            rw [hsub]; simp
      have hsplit_sum : Finset.Ico j s = insert j (Finset.Ico (j + 1) s) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit_sum, Finset.sum_insert (by simp)]
      have htail_eq :
          ∑ k ∈ Finset.Ico (j + 1) s,
            ((D : ℝ) * weightValR ws j k -
              ((((min (k + β₁) s - k - 1) * lookupNat k mP : Nat) : ℝ) -
                ((∑ i ∈ Finset.Ico (k + 1 - β₁) k, lookupNat i mP : Nat) : ℝ)) -
              (if useDual then
                (((∑ idx ∈ Finset.Ico k (min s (k + β₁) - 1), lookupNat idx mD : Nat) : ℝ) -
                  (((k - (k + 1 - β₁)) * lookupNat (k - 1) mD : Nat) : ℝ))
              else 0)) * d k =
          ∑ k ∈ Finset.Ico (j + 1) s,
            ((D : ℝ) * weightValR ws' (j + 1) k -
              ((((min (k + β₁) s - k - 1) * lookupNat k mP : Nat) : ℝ) -
                ((∑ i ∈ Finset.Ico (k + 1 - β₁) k, lookupNat i mP : Nat) : ℝ)) -
              (if useDual then
                (((∑ idx ∈ Finset.Ico k (min s (k + β₁) - 1), lookupNat idx mD : Nat) : ℝ) -
                  (((k - (k + 1 - β₁)) * lookupNat (k - 1) mD : Nat) : ℝ))
              else 0)) * d k :=
        Finset.sum_congr rfl fun k hk => by rw [hw_rest k hk]
      rw [htail_eq]
      have hqNext_R :
          (((qCur + addTerm - subTerm : Nat) : ℝ) - (qCur : ℝ)) =
          ((D : ℝ) * weightValR ws j j -
            ((((min (j + β₁) s - j - 1) * lookupNat j mP : Nat) : ℝ) -
              ((∑ i ∈ Finset.Ico (j + 1 - β₁) j, lookupNat i mP : Nat) : ℝ)) -
            (if useDual then
              (((∑ idx ∈ Finset.Ico j (min s (j + β₁) - 1), lookupNat idx mD : Nat) : ℝ) -
                (((j - (j + 1 - β₁)) * lookupNat (j - 1) mD : Nat) : ℝ))
            else 0)) := by
        rw [Nat.cast_sub hsub_le]
        dsimp only [addTerm, subTerm]
        rw [← hw_j, hvj_eq, hWinP]
        have hdu := hDualStep.1
        cases useDual with
        | false =>
          rcases hdu with ⟨h1, h2⟩
          simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, h1, h2, Nat.add_zero]
          push_cast; ring
        | true =>
          simp only [↓reduceIte] at hdu ⊢
          push_cast at hdu ⊢
          linarith
      have hlll_j : (qCur : ℝ) * (d (j - 1) - d j) ≤ (qCur : ℝ) * ((5051776 : ℝ) / 16777216) :=
        mul_le_mul_of_nonneg_left (by
          have h := hp.hlll (j - 1) (by omega)
          rwa [show j - 1 + 1 = j by omega] at h) (Nat.cast_nonneg _)
      have hih_2 := hih.2
      simp only [Nat.add_sub_cancel] at hih_2
      have hacc_sub : ((accOut - sumQ : Nat) : ℝ) = ((accOut - (sumQ + qCur) : Nat) : ℝ) + (qCur : ℝ) := by
        have h1 : sumQ + qCur ≤ accOut := hih.1
        have h2 : accOut - sumQ = (accOut - (sumQ + qCur)) + qCur := by omega
        exact_mod_cast h2
      rw [hacc_sub, ← hqNext_R]
      linarith
    · rw [ite_eq_right hble_q] at hres_eq; cases hres_eq

/-- **Pure-`Nat` `O(s)` Telescoping Farkas Master Theorem**:
Whenever `teleCheckNat` returns `true`, `D * ∑_{j=1}^{s-1} w_j d_j ≤ boundNat / 16777216`! -/
theorem teleCheckNat_sound {s β₁ slackNat : Nat} {useDual : Bool} {d : Nat → ℝ}
    (hp : LocalBkzProfile s β₁ slackNat useDual d)
    (D : Nat) (ws : WeightSpec) (t0 : Nat) (mP mD : List (Nat × Nat)) (boundNat : Nat)
    (hchk : teleCheckNat s β₁ slackNat useDual D ws t0 mP mD boundNat = true) :
    (D : ℝ) * (∑ j ∈ Finset.Ico 1 s, weightValR ws 1 j * d j) ≤ (boundNat : ℝ) / 16777216 := by
  have hs2 := hp.hs
  have hβ2 := hp.hβ
  unfold teleCheckNat at hchk
  by_cases hsort : (isSortedFrom 0 mP && (if useDual then isSortedFrom 0 mD else true)) = true
  · rw [ite_eq_left hsort] at hchk
    simp only [Bool.and_eq_true] at hsort
    have hsP : isSortedFrom 0 mP = true := hsort.1
    have hp0 := popAt_spec hsP
    dsimp only [] at hchk
    set initD := (if useDual then
        let (_, dr0) := popAt 0 mD
        let (wd0, fr0) := initDualWin (min s (1 + β₁) - 1) 0 dr0
        (dr0, wd0, fr0)
      else ([], 0, []))
    cases hloop : teleLoopNat s β₁ useDual D (s - 1) 1 ws (popAt 0 mP).2 mP (popAt 0 mP).1 mD
        initD.1 initD.2.2 initD.2.1 t0 0 with
    | none => simp [hloop] at hchk
    | some sumQ =>
      simp only [hloop] at hchk
      have hbound := Nat.le_of_ble_eq_true hchk
      have hwinP0 : (popAt 0 mP).1 = ∑ i ∈ Finset.Ico (1 + 1 - β₁) 1, lookupNat i mP := by
        rw [show 1 + 1 - β₁ = 0 by omega, show Finset.Ico 0 1 = {0} by decide, Finset.sum_singleton, hp0.1]
      have hDual0 : useDual = true →
          isSortedFrom (1 - 1) mD = true ∧ (∀ k, 1 - 1 ≤ k → lookupNat k mD = lookupNat k mD) ∧
          isSortedFrom 1 initD.1 = true ∧ (∀ k, 1 ≤ k → lookupNat k initD.1 = lookupNat k mD) ∧
          isSortedFrom (min s (1 + β₁) - 1) initD.2.2 = true ∧
          (∀ k, min s (1 + β₁) - 1 ≤ k → lookupNat k initD.2.2 = lookupNat k mD) ∧
          initD.2.1 = ∑ idx ∈ Finset.Ico 1 (min s (1 + β₁) - 1), lookupNat idx mD := by
        intro hdu
        subst hdu
        dsimp only [initD]
        simp only [↓reduceIte, Nat.sub_self]
        have hsD : isSortedFrom 0 mD = true := by simpa using hsort.2
        have hd0 := popAt_spec hsD
        have hinit := initDualWin_spec (lim := min s (1 + β₁) - 1) (popAt 0 mD).2 1 0 hd0.2.1 (by omega)
        refine ⟨hsD, fun _ _ => trivial, hd0.2.1, fun k hk => hd0.2.2 k (by omega),
          hinit.2.1, fun k hk => (hinit.2.2 k hk).trans (hd0.2.2 k (by omega)), ?_⟩
        rw [hinit.1, Nat.zero_add]
        refine Finset.sum_congr rfl fun k hk => hd0.2.2 k (by have := (Finset.mem_Ico.mp hk).1; omega)
      have htele := (teleLoopNat_sound hp D mP mD (s - 1) 1 ws (popAt 0 mP).2 mP (popAt 0 mP).1 mD
        initD.1 initD.2.2 initD.2.1 t0 0 sumQ
        le_rfl (by omega) hp0.2.1 (fun k hk => hp0.2.2 k (by omega))
        (by rw [show 1 + 1 - β₁ = 0 by omega]; exact hsP) (fun _ _ => rfl) hwinP0 hDual0 hloop).2
      simp only [Nat.sub_self, hp.hd0, mul_zero, add_zero, Nat.sub_zero] at htele
      have hP := primal_bkz_sum_le hp mP hsP
      have hD : (if useDual then
          ∑ j ∈ Finset.Ico 1 s,
            (((∑ idx ∈ Finset.Ico j (min s (j + β₁) - 1), lookupNat idx mD : Nat) : ℝ) -
              (((j - (j + 1 - β₁)) * lookupNat (j - 1) mD : Nat) : ℝ)) * d j
          else 0) ≤
          ((if useDual then sumRhsList (dualRhsNat s β₁ slackNat) 0 mD else 0 : Nat) : ℝ) / 16777216 := by
        cases useDual with
        | false => simp
        | true =>
          have hsD : isSortedFrom 0 mD = true := by simpa using hsort.2
          simpa using dual_bkz_sum_le hp mD hsD
      have hsplit :
          (D : ℝ) * (∑ j ∈ Finset.Ico 1 s, weightValR ws 1 j * d j) =
          (∑ k ∈ Finset.Ico 1 s,
            ((D : ℝ) * weightValR ws 1 k -
              ((((min (k + β₁) s - k - 1) * lookupNat k mP : Nat) : ℝ) -
                ((∑ i ∈ Finset.Ico (k + 1 - β₁) k, lookupNat i mP : Nat) : ℝ)) -
              (if useDual then
                (((∑ idx ∈ Finset.Ico k (min s (k + β₁) - 1), lookupNat idx mD : Nat) : ℝ) -
                  (((k - (k + 1 - β₁)) * lookupNat (k - 1) mD : Nat) : ℝ))
              else 0)) * d k) +
          (∑ j ∈ Finset.Ico 1 s,
            ((((min (j + β₁) s - j - 1) * lookupNat j mP : Nat) : ℝ) -
              ((∑ i ∈ Finset.Ico (j + 1 - β₁) j, lookupNat i mP : Nat) : ℝ)) * d j) +
          (if useDual then
            ∑ j ∈ Finset.Ico 1 s,
              (((∑ idx ∈ Finset.Ico j (min s (j + β₁) - 1), lookupNat idx mD : Nat) : ℝ) -
                (((j - (j + 1 - β₁)) * lookupNat (j - 1) mD : Nat) : ℝ)) * d j
          else 0) := by
        cases useDual with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        | true =>
          simp only [↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      have hboundR : ((sumQ * 5051776 + sumRhsList (primalRhsNat s β₁ slackNat) 0 mP +
          (if useDual then sumRhsList (dualRhsNat s β₁ slackNat) 0 mD else 0) : Nat) : ℝ) ≤ (boundNat : ℝ) := by
        exact_mod_cast hbound
      rw [hsplit]
      cases useDual with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at htele hD hboundR ⊢
        push_cast at hboundR
        linarith
      | true =>
        simp only [↓reduceIte] at htele hD hboundR ⊢
        push_cast at hboundR
        linarith
  · rw [ite_eq_right hsort] at hchk; cases hchk

/-! ## Section 3: Pure-`Nat` `FarkasProfileCert` → `ChernoffProfile s gsRatio` -/

/-- Pure-`Nat` per-coordinate secant certificate for coordinate `j ∈ 1..s-1`. -/
structure CoordCert where
  alphaNum : Nat            -- slope numerator α_j = alphaNum / sAlpha ∈ [0, 1]
  betaNum : Nat             -- intercept numerator β_j = betaNum / (sAlpha * 16777216) ≥ 0
  loNeg : Nat               -- certified lower bound d_j ≥ -(loNeg : ℝ) / 16777216
  hiPos : Nat               -- certified upper bound d_j ≤  (hiPos : ℝ) / 16777216
  loT0 : Nat                -- pure-Nat initial telescoping shift for w = -e_j
  loP : List (Nat × Nat)    -- sorted sparse primal BKZ multipliers for w = -e_j
  loD : List (Nat × Nat)    -- sorted sparse dual BKZ multipliers for w = -e_j
  hiT0 : Nat                -- pure-Nat initial telescoping shift for w = +e_j
  hiP : List (Nat × Nat)    -- sorted sparse primal BKZ multipliers for w = +e_j
  hiD : List (Nat × Nat)    -- sorted sparse dual BKZ multipliers for w = +e_j

/-- Complete pure-`Nat` certificate producing `ChernoffProfile s gsRatio` via `decide`. -/
structure FarkasProfileCert where
  s : Nat
  β₁ : Nat
  slackNat : Nat
  useDual : Bool
  c : Nat
  lnCDivPiLo : Nat          -- Llo / 16777216 ≤ ln(c / π)
  lnCDivPiHi : Nat          -- ln(c / π) ≤ Lhi / 16777216
  dBox : Nat
  dMain : Nat
  sAlpha : Nat
  coords : List CoordCert
  mainT0 : Nat
  mainP : List (Nat × Nat)
  mainD : List (Nat × Nat)
  xNum24 : Nat
  nodeUB : Nat

def checkCoordAt (cert : FarkasProfileCert) (j : Nat) (cc : CoordCert) : Bool :=
  Nat.ble cc.alphaNum cert.sAlpha &&
    teleCheckNat cert.s cert.β₁ cert.slackNat cert.useDual cert.dBox (.unitNeg j) cc.loT0 cc.loP cc.loD
      (cc.loNeg * cert.dBox) &&
    teleCheckNat cert.s cert.β₁ cert.slackNat cert.useDual cert.dBox (.unitPos j) cc.hiT0 cc.hiP cc.hiD
      (cc.hiPos * cert.dBox) &&
    Nat.ble (cc.alphaNum * (cert.lnCDivPiHi + cc.hiPos)) cc.betaNum &&
    (if Nat.blt cert.lnCDivPiLo cc.loNeg then
      Nat.ble ((cert.sAlpha - cc.alphaNum) * (cc.loNeg - cert.lnCDivPiLo)) cc.betaNum
    else true)

def checkCoordsList (cert : FarkasProfileCert) : Nat → List CoordCert → Bool
  | _, [] => true
  | j, cc :: rest => checkCoordAt cert j cc && checkCoordsList cert (j + 1) rest

private lemma checkCoordsList_getElem {cert : FarkasProfileCert} :
    ∀ (j0 : Nat) (l : List CoordCert),
      checkCoordsList cert j0 l = true →
      ∀ (k : Nat) (hk : k < l.length), checkCoordAt cert (j0 + k) l[k] = true
  | _, [], _, _, hk => by simp at hk
  | j0, cc :: rest, hchk, 0, _ => by
    unfold checkCoordsList at hchk; simp only [Bool.and_eq_true] at hchk; simpa using hchk.1
  | j0, cc :: rest, hchk, k + 1, hk => by
    unfold checkCoordsList at hchk; simp only [Bool.and_eq_true] at hchk
    have ih := checkCoordsList_getElem (j0 + 1) rest hchk.2 k (by simp at hk; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih

def sumAlphas : List CoordCert → Nat
  | [] => 0
  | cc :: rest => cc.alphaNum + sumAlphas rest

def sumBetas : List CoordCert → Nat
  | [] => 0
  | cc :: rest => cc.betaNum + sumBetas rest

def alphaList : List CoordCert → List Nat
  | [] => []
  | cc :: rest => cc.alphaNum :: alphaList rest

private lemma alphaList_getD (l : List CoordCert) :
    ∀ k, (alphaList l).getD k 0 = (l[k]?.map (fun cc => cc.alphaNum)).getD 0
  | 0 => by cases l <;> simp [alphaList]
  | k + 1 => by
    cases l with
    | nil => simp [alphaList]
    | cons cc rest =>
      simp only [alphaList, List.getD_cons_succ, List.getElem?_cons_succ]
      exact alphaList_getD rest k

private lemma sumAlphas_eq (l : List CoordCert) :
    (sumAlphas l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ) := by
  induction l with
  | nil => simp [sumAlphas]
  | cons cc rest ih =>
    simp only [sumAlphas, List.length_cons, Finset.sum_range_succ']
    push_cast; rw [ih]; simp [add_comm]

private lemma sumBetas_eq (l : List CoordCert) :
    (sumBetas l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.betaNum)).getD 0 : ℝ) := by
  induction l with
  | nil => simp [sumBetas]
  | cons cc rest ih =>
    simp only [sumBetas, List.length_cons, Finset.sum_range_succ']
    push_cast; rw [ih]; simp [add_comm]

/-- Pure-`Nat` single-shot verifier for `FarkasProfileCert` (100% native GMP `Nat` in `decide`). -/
def checkFarkasProfile (cert : FarkasProfileCert) : Bool :=
  let sA := sumAlphas cert.coords
  let sB := sumBetas cert.coords
  let lhsBase :=
    cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
    (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
    cert.dMain * sB
  let rhsTot := cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * sA * cert.lnCDivPiLo
  Nat.ble 2 cert.s &&
    Nat.blt 0 cert.dBox &&
    Nat.blt 0 cert.dMain &&
    Nat.blt 0 cert.sAlpha &&
    Nat.beq cert.coords.length (cert.s - 1) &&
    lnCDivPiCheck cert.c cert.lnCDivPiLo cert.lnCDivPiHi &&
    checkCoordsList cert 1 cert.coords &&
    Nat.ble lhsBase rhsTot &&
    teleCheckNat cert.s cert.β₁ cert.slackNat cert.useDual cert.dMain
      (.negList (alphaList cert.coords)) cert.mainT0 cert.mainP cert.mainD (rhsTot - lhsBase) &&
    expMulCheckNat (cert.s * (cert.s + 1)) cert.xNum24 16777216 (2 * cert.nodeUB) 1

private lemma sum_Ico_eq_range_shift (f : Nat → ℝ) (n : Nat) :
    ∑ j ∈ Finset.Ico 1 (n + 1), f j = ∑ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), Finset.sum_range_succ, ih]

/-- **Main Pure-`Nat` Farkas `ChernoffProfile` Constructor**:
Turns any `decide`-verified `FarkasProfileCert` and `LocalBkzProfile` proof into a full
`ChernoffProfile cert.s gsRatio` plugging directly into `bkz_enum_at_profile`! -/
noncomputable def mkFarkasProfile (cert : FarkasProfileCert)
    (hchk : checkFarkasProfile cert = true)
    {gsRatio : Nat → ℝ}
    (hpos : ∀ u < cert.s, 0 < gsRatio u)
    (hprof : LocalBkzProfile cert.s cert.β₁ cert.slackNat cert.useDual (fun u => Real.log (gsRatio u))) :
    ChernoffProfile cert.s gsRatio := by
  have hchk' := hchk
  unfold checkFarkasProfile at hchk'
  dsimp only [] at hchk'
  simp only [Bool.and_eq_true] at hchk'
  rcases hchk' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs2_b, hdBox_b⟩, hdMain_b⟩, hsAlpha_b⟩, hlen_b⟩, hln_b⟩, hcoords_b⟩, hbase_b⟩, hmain_b⟩, hexp_b⟩
  have hs2 : 2 ≤ cert.s := Nat.le_of_ble_eq_true hs2_b
  have hdBox : 0 < cert.dBox := by simpa [Nat.blt_eq] using hdBox_b
  have hdMain : 0 < cert.dMain := by simpa [Nat.blt_eq] using hdMain_b
  have hsAlpha : 0 < cert.sAlpha := by simpa [Nat.blt_eq] using hsAlpha_b
  have hlen : cert.coords.length = cert.s - 1 := Nat.eq_of_beq_eq_true hlen_b
  have hln := lnCDivPiCheck_sound hln_b
  have hc4 : 4 ≤ cert.c := hln.1
  have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by exact_mod_cast (by omega : 0 < cert.c)
  have hbase_le :
      cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
        (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
        cert.dMain * sumBetas cert.coords ≤
      cert.xNum24 * (2 * cert.sAlpha * cert.dMain) +
        cert.dMain * sumAlphas cert.coords * cert.lnCDivPiLo := Nat.le_of_ble_eq_true hbase_b
  have hexp := (expMulCheckNat_sound hexp_b).2.2
  refine
    { c := (cert.c : ℝ)
      hc_pos := hc_pos
      fZ := fun u => if u < cert.s then theta3 ((cert.c : ℝ) * gsRatio u) else 1
      fP := fun u => if u < cert.s then (theta3 ((cert.c : ℝ) * gsRatio u) - 1) / 2 else 0
      hfZ_nn := fun u => by
        split_ifs with hu
        · exact (theta3_pos (mul_pos hc_pos (hpos u hu))).le
        · norm_num
      hfP_nn := fun u => by
        split_ifs with hu
        · have hge := theta3_ge_one (mul_pos hc_pos (hpos u hu)); linarith
        · norm_num
      hfZ := fun u hu => by simp [hu]
      hfP := fun u hu => by simp [hu]
      nodeUB := cert.nodeUB
      hnodeUB := ?_ }
  set d : Nat → ℝ := fun u => Real.log (gsRatio u)
  have hfZ_ge1 : ∀ j, (1 : ℝ) ≤ (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1) := fun j => by
    split_ifs with hj
    · exact theta3_ge_one (mul_pos hc_pos (hpos j hj))
    · exact le_rfl
  have hfP_le : ∀ j,
      (if j < cert.s then (theta3 ((cert.c : ℝ) * gsRatio j) - 1) / 2 else 0) ≤
      (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1) / 2 := fun j => by
    split_ifs with hj <;> linarith
  have hSR := chernoffSR_le_sq_prod _ _ hfZ_ge1 hfP_le (cert.s - 1)
  have hs_sub : cert.s - 1 + 1 = cert.s := by omega
  have hs_sub2 : cert.s - 1 + 2 = cert.s + 1 := by omega
  rw [hs_sub, hs_sub2] at hSR
  -- Step 1: Product of theta3 bounded via theta3(pi) and posPart
  have hprod_le :
      ∏ j ∈ Finset.Ico 1 cert.s, (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1) ≤
        ((2173 : ℝ) / 2000) ^ (cert.s - 1) *
          Real.exp ((∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2) := by
    have hpt : ∀ j ∈ Finset.Ico 1 cert.s,
        (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1) ≤
          ((2173 : ℝ) / 2000) * Real.exp (max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) / 2) := by
      intro j hj
      have hj_lt : j < cert.s := (Finset.mem_Ico.mp hj).2
      simp only [hj_lt, ↓reduceIte]
      have hlog_eq : Real.log (Real.pi / ((cert.c : ℝ) * gsRatio j)) =
          Real.log (Real.pi / (cert.c : ℝ)) - d j := by
        rw [show Real.pi / ((cert.c : ℝ) * gsRatio j) = (Real.pi / (cert.c : ℝ)) / gsRatio j by ring,
          Real.log_div (div_pos Real.pi_pos hc_pos).ne' (hpos j hj_lt).ne']
      rw [← hlog_eq]
      exact theta3_le_pi_mul_exp_half_posPart (mul_pos hc_pos (hpos j hj_lt))
    have hnn : ∀ j ∈ Finset.Ico 1 cert.s,
        0 ≤ (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1) := fun j _ => by
      linarith [hfZ_ge1 j]
    calc
      ∏ j ∈ Finset.Ico 1 cert.s, (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1)
          ≤ ∏ j ∈ Finset.Ico 1 cert.s,
              (((2173 : ℝ) / 2000) * Real.exp (max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) / 2)) :=
            prod_le_prod_nn _ hnn hpt
      _ = (∏ _j ∈ Finset.Ico 1 cert.s, ((2173 : ℝ) / 2000)) *
            (∏ j ∈ Finset.Ico 1 cert.s, Real.exp (max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) / 2)) :=
            Finset.prod_mul_distrib
      _ = ((2173 : ℝ) / 2000) ^ (cert.s - 1) *
            Real.exp ((∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2) := by
            rw [Finset.prod_const, Nat.card_Ico, ← Real.exp_sum, ← Finset.sum_div]
  -- Step 2: Pointwise convex secant bound on each coordinate j ∈ 1..s-1
  have hdBoxR : (0 : ℝ) < (cert.dBox : ℝ) := by exact_mod_cast hdBox
  have hdMainR : (0 : ℝ) < (cert.dMain : ℝ) := by exact_mod_cast hdMain
  have hsAlphaR : (0 : ℝ) < (cert.sAlpha : ℝ) := by exact_mod_cast hsAlpha
  have hcoord_pt : ∀ j ∈ Finset.Ico 1 cert.s,
      max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) ≤
        ((cert.coords[j - 1]?.map (fun cc => cc.betaNum)).getD 0 : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
        ((cert.coords[j - 1]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ) * (cert.lnCDivPiLo : ℝ) /
          ((cert.sAlpha : ℝ) * 16777216) +
        (weightValR (.negList (alphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjs : j < cert.s := (Finset.mem_Ico.mp hj).2
    have hk_lt : j - 1 < cert.coords.length := by omega
    have hget : cert.coords[j - 1]? = some cert.coords[j - 1] := List.getElem?_eq_getElem hk_lt
    set cc := cert.coords[j - 1]
    have hcc := checkCoordsList_getElem 1 cert.coords hcoords_b (j - 1) hk_lt
    rw [show 1 + (j - 1) = j by omega] at hcc
    unfold checkCoordAt at hcc
    simp only [Bool.and_eq_true] at hcc
    rcases hcc with ⟨⟨⟨⟨hα_b, hlo_b⟩, hhi_b⟩, hL_b⟩, hR_b⟩
    have hα_le : cc.alphaNum ≤ cert.sAlpha := Nat.le_of_ble_eq_true hα_b
    have hlo_tele := teleCheckNat_sound hprof cert.dBox (.unitNeg j) cc.loT0 cc.loP cc.loD (cc.loNeg * cert.dBox) hlo_b
    have hsum_lo : ∑ i ∈ Finset.Ico 1 cert.s, weightValR (.unitNeg j) 1 i * d i = -d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd hj hnot
    rw [hsum_lo] at hlo_tele
    have hd_ge : -(cc.loNeg : ℝ) / 16777216 ≤ d j := by
      push_cast at hlo_tele
      nlinarith [show ((cc.loNeg : ℝ) * (cert.dBox : ℝ)) / 16777216 =
        (cert.dBox : ℝ) * ((cc.loNeg : ℝ) / 16777216) by ring]
    have hhi_tele := teleCheckNat_sound hprof cert.dBox (.unitPos j) cc.hiT0 cc.hiP cc.hiD (cc.hiPos * cert.dBox) hhi_b
    have hsum_hi : ∑ i ∈ Finset.Ico 1 cert.s, weightValR (.unitPos j) 1 i * d i = d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd hj hnot
    rw [hsum_hi] at hhi_tele
    have hd_le : d j ≤ (cc.hiPos : ℝ) / 16777216 := by
      push_cast at hhi_tele
      nlinarith [show ((cc.hiPos : ℝ) * (cert.dBox : ℝ)) / 16777216 =
        (cert.dBox : ℝ) * ((cc.hiPos : ℝ) / 16777216) by ring]
    set αR : ℝ := (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ)
    set βR : ℝ := (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216)
    have hα0 : 0 ≤ αR := by positivity
    have hα1 : αR ≤ 1 := (div_le_one hsAlphaR).mpr (by exact_mod_cast hα_le)
    set aR : ℝ := -((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ)) / 16777216
    set bR : ℝ := ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) / 16777216
    have ha : aR ≤ Real.log (Real.pi / (cert.c : ℝ)) - d j := by
      dsimp only [aR]; linarith [hln.2.1]
    have hb : Real.log (Real.pi / (cert.c : ℝ)) - d j ≤ bR := by
      dsimp only [bR]; linarith [hln.2.2]
    have hLR : (cc.alphaNum : ℝ) * ((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ)) ≤ (cc.betaNum : ℝ) := by
      have := Nat.le_of_ble_eq_true hL_b; exact_mod_cast this
    have hL_real : 0 ≤ αR * aR + βR := by
      dsimp only [αR, βR, aR]
      have hden : (0 : ℝ) < (cert.sAlpha : ℝ) * 16777216 := by positivity
      rw [show (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (-((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ)) / 16777216) +
            (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) =
          ((cc.betaNum : ℝ) - (cc.alphaNum : ℝ) * ((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ))) /
            ((cert.sAlpha : ℝ) * 16777216) by ring]
      exact div_nonneg (by linarith) hden.le
    have hR_real : bR ≤ αR * bR + βR := by
      by_cases hgt : cert.lnCDivPiLo < cc.loNeg
      · have hblt : Nat.blt cert.lnCDivPiLo cc.loNeg = true := by simp [Nat.blt_eq, hgt]
        rw [ite_eq_left hblt] at hR_b
        have hRN := Nat.le_of_ble_eq_true hR_b
        have hRR : ((cert.sAlpha : ℝ) - (cc.alphaNum : ℝ)) * ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) ≤ (cc.betaNum : ℝ) := by
          have hc : (((cert.sAlpha - cc.alphaNum) * (cc.loNeg - cert.lnCDivPiLo) : Nat) : ℝ) ≤ (cc.betaNum : ℝ) := by
            exact_mod_cast hRN
          rw [Nat.cast_mul, Nat.cast_sub hα_le, Nat.cast_sub hgt.le] at hc
          exact hc
        dsimp only [αR, βR, bR]
        have hden : (0 : ℝ) < (cert.sAlpha : ℝ) * 16777216 := by positivity
        rw [← sub_nonneg,
          show (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) / 16777216) +
                (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
                ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) / 16777216 =
              ((cc.betaNum : ℝ) - ((cert.sAlpha : ℝ) - (cc.alphaNum : ℝ)) * ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ))) /
                ((cert.sAlpha : ℝ) * 16777216) by field_simp [hsAlphaR.ne']; ring]
        exact div_nonneg (by linarith) hden.le
      · have hb_np : bR ≤ 0 := by
          dsimp only [bR]
          have : (cc.loNeg : ℝ) ≤ (cert.lnCDivPiLo : ℝ) := by exact_mod_cast (show cc.loNeg ≤ cert.lnCDivPiLo by omega)
          linarith
        have hβ_nn : 0 ≤ βR := by dsimp only [βR]; positivity
        nlinarith
    have hmax := max_zero_le_linear_of_bounds ha hb hα0 hα1 hL_real hR_real
    have hlog_step : αR * Real.log (Real.pi / (cert.c : ℝ)) ≤ αR * (-(cert.lnCDivPiLo : ℝ) / 16777216) :=
      mul_le_mul_of_nonneg_left hln.2.2 hα0
    have hmw : weightValR (.negList (alphaList cert.coords)) 1 j = -(cc.alphaNum : ℝ) := by
      unfold weightValR; dsimp only []
      rw [alphaList_getD, hget]; simp
    rw [hget, hmw]
    simp only [Option.map_some, Option.getD_some]
    dsimp only [αR, βR] at hmax hlog_step
    linarith [show (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
        (cc.alphaNum : ℝ) * (cert.lnCDivPiLo : ℝ) / ((cert.sAlpha : ℝ) * 16777216) +
        (-(cc.alphaNum : ℝ) * d j) / (cert.sAlpha : ℝ) =
      (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (-(cert.lnCDivPiLo : ℝ) / 16777216) -
        (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * d j +
        (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) by ring]
  -- Step 3: Sum pointwise secant bounds and plug in main teleCheckNat
  have hsum_max :
      ∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) ≤
        ((sumBetas cert.coords : ℝ) - (sumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
          ((cert.sAlpha : ℝ) * 16777216) +
        (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * sumAlphas cert.coords * cert.lnCDivPiLo) -
            (cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
              (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
              cert.dMain * sumBetas cert.coords) : Nat) : ℝ) /
          ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) := by
    have h1 := Finset.sum_le_sum hcoord_pt
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.sum_mul] at h1
    have hbeta_eq :
        ∑ j ∈ Finset.Ico 1 cert.s, ((cert.coords[j - 1]?.map (fun cc => cc.betaNum)).getD 0 : ℝ) =
          (sumBetas cert.coords : ℝ) := by
      rw [show cert.s = (cert.s - 1) + 1 by omega, sum_Ico_eq_range_shift, ← hlen, sumBetas_eq]
      refine Finset.sum_congr rfl fun k _ => by simp
    have halpha_eq :
        ∑ j ∈ Finset.Ico 1 cert.s, ((cert.coords[j - 1]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ) =
          (sumAlphas cert.coords : ℝ) := by
      rw [show cert.s = (cert.s - 1) + 1 by omega, sum_Ico_eq_range_shift, ← hlen, sumAlphas_eq]
      refine Finset.sum_congr rfl fun k _ => by simp
    have hmain_tele := teleCheckNat_sound hprof cert.dMain (.negList (alphaList cert.coords))
      cert.mainT0 cert.mainP cert.mainD _ hmain_b
    have hmain_div :
        (∑ j ∈ Finset.Ico 1 cert.s, weightValR (.negList (alphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) ≤
          (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * sumAlphas cert.coords * cert.lnCDivPiLo) -
              (cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
                (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
                cert.dMain * sumBetas cert.coords) : Nat) : ℝ) /
            ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) := by
      have hdiv1 := div_le_div_of_nonneg_right hmain_tele (by positivity : (0 : ℝ) ≤ (cert.sAlpha : ℝ) * (cert.dMain : ℝ))
      have hlhs_eq : ((cert.dMain : ℝ) * ∑ j ∈ Finset.Ico 1 cert.s, weightValR (.negList (alphaList cert.coords)) 1 j * d j) /
          ((cert.sAlpha : ℝ) * (cert.dMain : ℝ)) =
        (∑ j ∈ Finset.Ico 1 cert.s, weightValR (.negList (alphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) := by
        field_simp [hdMainR.ne', hsAlphaR.ne']
      rw [hlhs_eq] at hdiv1
      convert hdiv1 using 1; ring
    rw [hbeta_eq, halpha_eq] at h1
    linarith [show ((sumBetas cert.coords : ℝ) - (sumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
        ((cert.sAlpha : ℝ) * 16777216) =
      (sumBetas cert.coords : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
        (sumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ) / ((cert.sAlpha : ℝ) * 16777216) by ring]
  -- Step 4: Combine into exp(xNum24 / 16777216) and conclude via expMulCheckNat
  have h2173_pow :
      ((2173 : ℝ) / 2000) ^ (cert.s - 1) ≤ Real.exp (((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216)) := by
    have h1 : ((2173 : ℝ) / 2000) ≤ Real.exp ((1391864 : ℝ) / 16777216) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp log_2173_div_2000_le
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h1 (cert.s - 1)
  have htot_real :
      (cert.c : ℝ) + ((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
        (∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2 ≤
      (cert.xNum24 : ℝ) / 16777216 := by
    have hsub_cast :
        (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * sumAlphas cert.coords * cert.lnCDivPiLo) -
            (cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
              (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
              cert.dMain * sumBetas cert.coords) : Nat) : ℝ) =
        ((cert.xNum24 : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
          (cert.dMain : ℝ) * (sumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) -
        ((cert.c : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) +
          ((cert.s - 1 : Nat) : ℝ) * 1391864 * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
          (cert.dMain : ℝ) * (sumBetas cert.coords : ℝ)) := by
      rw [Nat.cast_sub hbase_le]; push_cast; ring
    rw [hsub_cast] at hsum_max
    have halg :
        (cert.c : ℝ) + ((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
          (((sumBetas cert.coords : ℝ) - (sumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
              ((cert.sAlpha : ℝ) * 16777216) +
            (((cert.xNum24 : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
                (cert.dMain : ℝ) * (sumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) -
              ((cert.c : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) +
                ((cert.s - 1 : Nat) : ℝ) * 1391864 * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
                (cert.dMain : ℝ) * (sumBetas cert.coords : ℝ))) /
              ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216)) / 2 =
        (cert.xNum24 : ℝ) / 16777216 := by
      field_simp [hsAlphaR.ne', hdMainR.ne']; ring
    linarith
  have hhexp : ((cert.s * (cert.s + 1) : Nat) : ℝ) / 2 * Real.exp ((cert.xNum24 : ℝ) / 16777216) ≤
      (cert.nodeUB : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp
    push_cast at hexp ⊢
    linarith
  calc
    Real.exp (cert.c : ℝ) * chernoffSR _ _ (cert.s - 1)
        ≤ Real.exp (cert.c : ℝ) *
            ((((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
              ∏ j ∈ Finset.Ico 1 cert.s, (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1)) :=
          mul_le_mul_of_nonneg_left hSR (Real.exp_pos _).le
    _ ≤ Real.exp (cert.c : ℝ) *
          ((((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
            (((2173 : ℝ) / 2000) ^ (cert.s - 1) *
              Real.exp ((∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (Real.exp_pos _).le
    _ ≤ Real.exp (cert.c : ℝ) *
          ((((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
            (Real.exp (((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216)) *
              Real.exp ((∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2173_pow (Real.exp_pos _).le) (by positivity))
            (Real.exp_pos _).le
    _ = (((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
          Real.exp ((cert.c : ℝ) + ((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
            (∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2) := by
          rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ (((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) * Real.exp ((cert.xNum24 : ℝ) / 16777216) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htot_real) (by positivity)
    _ ≤ (cert.nodeUB : ℝ) := hhexp

/-! ## Section 4: Lattice Bridges into `LocalBkzProfile` -/

theorem localBkzProfile_of_gsRatio {s β₁ slackNat : Nat} {useDual : Bool}
    {gsRatio : Nat → ℝ} {slackR : ℝ}
    (hs : 2 ≤ s) (hβ : 2 ≤ β₁) (hβ96 : β₁ ≤ 96)
    (hslack_pos : 0 < slackR) (hslack_log : Real.log slackR ≤ (slackNat : ℝ) / 16777216)
    (hpos : ∀ u < s, 0 < gsRatio u)
    (hr0 : gsRatio 0 = 1)
    (hlll : ∀ u < s - 1, ((37 : ℝ) / 50) * gsRatio u ≤ gsRatio (u + 1))
    (htrim : gsRatio (s - 1) ≤ 1)
    (hprimal : ∀ i < s - 1,
      let stop := min (i + β₁) s
      let L := stop - i
      (gsRatio i) ^ L ≤ (slackR * (gammaBarRatCE96 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico i stop, gsRatio j)
    (hdual : useDual = true → ∀ i, 1 ≤ i → i < s →
      let start := i + 1 - β₁
      let L := i + 1 - start
      ∏ j ∈ Finset.Ico start (i + 1), gsRatio j ≤ (slackR * (gammaBarRatCE96 L : ℝ)) ^ L * (gsRatio i) ^ L) :
    LocalBkzProfile s β₁ slackNat useDual (fun u => Real.log (gsRatio u)) := by
  refine ⟨hs, hβ, hβ96, by simp [hr0], ?_, ?_, ?_, ?_⟩
  · intro j hj
    have h1 := hpos j (by omega)
    have h2 := hpos (j + 1) (by omega)
    have hstep := hlll j hj
    have hdiv : gsRatio j / gsRatio (j + 1) ≤ (50 : ℝ) / 37 := by
      rw [div_le_iff₀ h2]; linarith
    have hlog := Real.log_le_log (div_pos h1 h2) hdiv
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    exact hlog.trans log_50_div_37_le
  · exact Real.log_nonpos (hpos (s - 1) (by omega)).le htrim
  · intro i hi
    let stop := min (i + β₁) s
    let L := stop - i
    have hL2 : 2 ≤ L := by dsimp only [L, stop]; omega
    have hL96 : L ≤ 96 := by dsimp only [L, stop]; omega
    have hgi : 0 < gsRatio i := hpos i (by omega)
    have hgb : 0 < (gammaBarRatCE96 L : ℝ) := gammaBarRatCE96_pos_real (by omega) hL96
    have hprod_pos : 0 < ∏ j ∈ Finset.Ico (i + 1) stop, gsRatio j :=
      Finset.prod_pos fun j hj => hpos j (by have := (Finset.mem_Ico.mp hj).2; dsimp only [stop] at this; omega)
    have hsplit_prod : ∏ j ∈ Finset.Ico i stop, gsRatio j =
        gsRatio i * ∏ j ∈ Finset.Ico (i + 1) stop, gsRatio j := by
      have hset : Finset.Ico i stop = insert i (Finset.Ico (i + 1) stop) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; dsimp only [stop]; omega
      rw [hset, Finset.prod_insert (by simp)]
    have hpow_split : (gsRatio i) ^ L = gsRatio i * (gsRatio i) ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    have hineq := hprimal i hi
    dsimp only [] at hineq
    rw [hsplit_prod, hpow_split] at hineq
    have hcancel : (gsRatio i) ^ (L - 1) ≤
        (slackR * (gammaBarRatCE96 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico (i + 1) stop, gsRatio j :=
      le_of_mul_le_mul_left (by linarith) hgi
    have hlog := Real.log_le_log (pow_pos hgi (L - 1)) hcancel
    rw [Real.log_pow, Real.log_mul (pow_pos (mul_pos hslack_pos hgb) L).ne' hprod_pos.ne',
      Real.log_pow, Real.log_mul hslack_pos.ne' hgb.ne',
      Real.log_prod (fun j hj => (hpos j (by have := (Finset.mem_Ico.mp hj).2; dsimp only [stop] at this; omega)).ne')] at hlog
    have hln := lnGbCENat96_spec hL2 hL96
    push_cast
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith [show ((L : ℝ) * ((lnGbCENat96 L : ℝ) + (slackNat : ℝ))) / 16777216 =
      (L : ℝ) * ((lnGbCENat96 L : ℝ) / 16777216 + (slackNat : ℝ) / 16777216) by ring]
  · intro hdu i hi1 his
    let start := i + 1 - β₁
    let L := i + 1 - start
    have hL2 : 2 ≤ L := by dsimp only [L, start]; omega
    have hL96 : L ≤ 96 := by dsimp only [L, start]; omega
    have hgi : 0 < gsRatio i := hpos i his
    have hgb : 0 < (gammaBarRatCE96 L : ℝ) := gammaBarRatCE96_pos_real (by omega) hL96
    have hprod_pos : 0 < ∏ j ∈ Finset.Ico start i, gsRatio j :=
      Finset.prod_pos fun j hj => hpos j (by have := (Finset.mem_Ico.mp hj).2; omega)
    have hsplit_prod : ∏ j ∈ Finset.Ico start (i + 1), gsRatio j =
        (∏ j ∈ Finset.Ico start i, gsRatio j) * gsRatio i := by
      have hle : start ≤ i := by dsimp only [start]; omega
      exact Finset.prod_Ico_succ_top hle gsRatio
    have hpow_split : (gsRatio i) ^ L = (gsRatio i) ^ (L - 1) * gsRatio i := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
    have hineq := hdual hdu i hi1 his
    dsimp only [] at hineq
    rw [hsplit_prod, hpow_split] at hineq
    have hcancel : ∏ j ∈ Finset.Ico start i, gsRatio j ≤
        (slackR * (gammaBarRatCE96 L : ℝ)) ^ L * (gsRatio i) ^ (L - 1) :=
      le_of_mul_le_mul_right (by linarith) hgi
    have hlog := Real.log_le_log hprod_pos hcancel
    rw [Real.log_prod (fun j hj => (hpos j (by have := (Finset.mem_Ico.mp hj).2; omega)).ne'),
      Real.log_mul (pow_pos (mul_pos hslack_pos hgb) L).ne' (pow_pos hgi (L - 1)).ne',
      Real.log_pow, Real.log_pow, Real.log_mul hslack_pos.ne' hgb.ne'] at hlog
    have hln := lnGbCENat96_spec hL2 hL96
    push_cast
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith [show ((L : ℝ) * ((lnGbCENat96 L : ℝ) + (slackNat : ℝ))) / 16777216 =
      (L : ℝ) * ((lnGbCENat96 L : ℝ) / 16777216 + (slackNat : ℝ) / 16777216) by ring]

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

#print axioms theta3_pi_le
#print axioms theta3_le_pi_mul_exp_half_posPart
#print axioms teleCheckNat_sound
#print axioms mkFarkasProfile
#print axioms localBkzProfile_of_gsRatio
#print axioms shifted_balanced_lll_prod_le

end HermiteSVP.Bkz.ChernoffFarkas
