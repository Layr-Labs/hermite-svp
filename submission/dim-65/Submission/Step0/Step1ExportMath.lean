import Submission.Step0.Step0Layout
import Submission.Klein.KleinSpec
import Submission.Math.KleinND
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Step 1 Metadata Export Mathematics (`Step1ExportMath`)

Pure mathematical foundation for `Step1Export.lean` (`#152`, `#158`, `#159`, `#164`, `#168`),
connecting the exact integer outputs of `fpCholExportCode` to `KleinSpec`, `Math.KleinND`,
and `Babai.Init`:
1. **Verified Constants (`PI_136`, `LN2_SQ_128_CEIL`):**
   - `pi_136_approx`: `|PI_136 / 2^136 - Real.pi| < 10^{-20} < 2^{-66}` (via `Real.pi_{gt,lt}_d20`).
   - `ln2_sq_128_ceil_bounds`: `(Real.log 2)^2 * 2^128 < LN2_SQ_128_CEIL < (Real.log 2)^2 * 2^128 + 1`
     (exact `n = 35` Taylor certificate on `LN2_130`).
2. **Exact Bit-Extraction & Rounding Identities:**
   - `mKlein_top3_eq`: `(-x + 2^257) / 2^258` equals top 3-limb extraction `(x_hi + 2) / 4`,
     and `mKlein_center_error_le` proves `Math.KleinND.gpvKlein_quant_K_bounds`'s `hcenter`
     (`≤ 65 * 2^{-65} + 2^{-46}`) INCLUDING `P = 384` Cholesky error!
   - `muBabai_top2_eq`: `(x + 2^320) / 2^321` equals top 2-limb extraction `(x_hi + 1) / 2`!
3. **Exact `kleinParams` Soundness (`step1_kleinParam_sound`):**
   For ANY `N = invSig2 ∈ [2^76, 2^104)`, `m_j = (103 - Nat.log2 N) / 2`,
   `cMaxFp = (LN2_SQ_128_CEIL * 2^38) / (N * 2^(2 * m_j)) + 3`, and
   `σ_eff := Real.sqrt (Real.pi * 2^104 / N)`:
   - `m_j ≤ 13`, `cMaxFp < 2^64`,
   - `N = Nat.floor ((Real.pi / σ_eff^2) * 2^104)` (exact equality for `KleinSpec.lean:301`!),
   - `1 / Real.sqrt 2 ≤ alphaOf σ_eff m_j ∧ alphaOf σ_eff m_j ≤ Real.sqrt 2`,
   - `Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * 2^64) + 2 ≤ cMaxFp ≤ Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * 2^64) + 3`
     (exact match to BOTH `KleinSpec.lean:302` AND `Math.KleinND.lean:757` `#168`!).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Submission.Step0

open scoped BigOperators
open Real Submission.Math.Klein1D Submission.Math.KleinND Submission.Klein

-- =====================================================================
-- Section 1: Verified Constants `PI_136` and `LN2_SQ_128_CEIL`
-- =====================================================================

/-- `⌊π · 2^136⌋` (`3` 64-bit limbs: `0x198a2e03707344a4`, `0x3f6a8885a308d313`, `0x324`). -/
def PI_136 : Nat := 273671317520631487452078175529438920524964

/-- `⌈(ln 2)^2 · 2^128⌉` (`#164`, exact `128`-bit upper bracket). -/
def LN2_SQ_128_CEIL : Nat := 163489688770384171654468164494102986539

/-- `⌊ln 2 · 2^130⌋` (helper constant for Taylor proof of `LN2_SQ_128_CEIL`). -/
private def LN2_130_LO : Nat := 943463052902053176551776571056617937597

theorem PI_136_limbs :
    PI_136 = 0x198a2e03707344a4 + 0x3f6a8885a308d313 * 2 ^ 64 + 0x324 * 2 ^ 128 := by decide

theorem LN2_SQ_128_CEIL_sh38_limbs :
    LN2_SQ_128_CEIL * 2 ^ 38 =
      0x735fcac000000000 + 0xc58ea86f16b06ec9 * 2 ^ 64 + 0x1ebfbdff82 * 2 ^ 128 := by decide

/-- `|PI_136 / 2^136 - π| < 10^{-20} < 2^{-66}` directly from Mathlib's `Real.pi_{gt,lt}_d20`. -/
theorem pi_136_approx :
    |(PI_136 : ℝ) / (2 : ℝ) ^ 136 - Real.pi| < (2 : ℝ) ^ (-66 : ℤ) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  have h2136 : (0 : ℝ) < (2 : ℝ) ^ 136 := by positivity
  have h1 : (3.14159265358979323846 : ℝ) ≤ (PI_136 : ℝ) / (2 : ℝ) ^ 136 := by
    rw [le_div_iff₀ h2136]; unfold PI_136; norm_num
  have h2 : (PI_136 : ℝ) / (2 : ℝ) ^ 136 ≤ (3.14159265358979323847 : ℝ) := by
    rw [div_le_iff₀ h2136]; unfold PI_136; norm_num
  have h10 : (1e-20 : ℝ) < (2 : ℝ) ^ (-66 : ℤ) := by norm_num
  rw [abs_lt]; constructor <;> linarith

/-- Exact Taylor helper (same recurrence as `KleinSpec.lean`) for `LN2_130_LO`. -/
private def expTaylor130 (p q fn1 : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, n1 => expTaylor130 p q fn1 j n1 + p ^ j * q ^ (n1 - j) * (fn1 / Nat.factorial j)

private theorem expTaylor130_eq_sum (p q : Nat) (hq : 0 < q) (n1 : Nat) :
    ∀ k ≤ n1 + 1,
      ((expTaylor130 p q (Nat.factorial n1) k n1 : Nat) : ℝ) /
        (((q : ℝ) ^ n1) * (Nat.factorial n1 : ℝ)) =
      ∑ j ∈ Finset.range k, (((p : ℝ) / (q : ℝ)) ^ j / (Nat.factorial j : ℝ)) := by
  intro k
  induction k with
  | zero => intro _; simp only [expTaylor130, Nat.cast_zero, zero_div, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    intro hkn
    rw [Finset.sum_range_succ, ← ih (by omega)]
    simp only [expTaylor130]
    rw [Nat.cast_add, add_div]
    congr 1
    have hle : k ≤ n1 := by omega
    have hdvd : Nat.factorial k ∣ Nat.factorial n1 := Nat.factorial_dvd_factorial hle
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfn_ne : (Nat.factorial n1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n1)
    have hdiv_cast : ((Nat.factorial n1 / Nat.factorial k : Nat) : ℝ) =
        (Nat.factorial n1 : ℝ) / (Nat.factorial k : ℝ) := Nat.cast_div hdvd hfk_ne
    have hqpow : (q : ℝ) ^ n1 = (q : ℝ) ^ k * (q : ℝ) ^ (n1 - k) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    push_cast
    rw [hdiv_cast, div_pow, hqpow]
    field_simp [hq_ne, hfk_ne, hfn_ne]

/-- Exact 130-bit bracket on `Real.log 2`: `LN2_130_LO / 2^130 ≤ ln 2 < (LN2_130_LO + 1) / 2^130`. -/
private theorem ln2_130_bounds :
    (LN2_130_LO : ℝ) / (2 : ℝ) ^ 130 ≤ Real.log 2 ∧
    Real.log 2 < ((LN2_130_LO + 1 : Nat) : ℝ) / (2 : ℝ) ^ 130 := by
  have h2130_pos : (0 : ℝ) < (2 : ℝ) ^ 130 := by positivity
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
    set x : ℝ := (LN2_130_LO : ℝ) / ((2 ^ 130 : Nat) : ℝ)
    have hx_eq : (LN2_130_LO : ℝ) / (2 : ℝ) ^ 130 = x := by dsimp only [x]; norm_num
    rw [hx_eq]
    have hx0 : 0 ≤ x := by dsimp only [x]; positivity
    have hx1 : x ≤ 1 := by dsimp only [x]; rw [div_le_one (by positivity)]; unfold LN2_130_LO; norm_num
    have hb := Real.exp_bound' hx0 hx1 (n := 35) (by decide)
    have hsum := expTaylor130_eq_sum LN2_130_LO (2 ^ 130) (by decide) 34 35 le_rfl
    have hnat : expTaylor130 LN2_130_LO (2 ^ 130) (Nat.factorial 34) 35 34 * 2 ^ 130 * 35 * 35 +
        LN2_130_LO ^ 35 * 36 < 2 * (2 ^ 130) ^ 35 * Nat.factorial 35 * 35 := by decide
    have hreal : ((expTaylor130 LN2_130_LO (2 ^ 130) (Nat.factorial 34) 35 34 : Nat) : ℝ) *
        ((2 ^ 130 : Nat) : ℝ) * 35 * 35 + (LN2_130_LO : ℝ) ^ 35 * 36 <
        2 * ((2 ^ 130 : Nat) : ℝ) ^ 35 * (Nat.factorial 35 : ℝ) * 35 := by exact_mod_cast hnat
    have hcomb : ∑ j ∈ Finset.range 35, x ^ j / (Nat.factorial j : ℝ) +
        x ^ 35 * ((35 : ℝ) + 1) / ((Nat.factorial 35 : ℝ) * (35 : ℝ)) < 2 := by
      rw [← hsum]; dsimp only [x]
      have hfac35 : (Nat.factorial 35 : ℝ) = 35 * (Nat.factorial 34 : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow35 : ((2 ^ 130 : Nat) : ℝ) ^ 35 = ((2 ^ 130 : Nat) : ℝ) ^ 34 * ((2 ^ 130 : Nat) : ℝ) := by
        rw [pow_succ]
      rw [div_pow, show ((35 : ℝ) + 1) = 36 by norm_num]
      have hden_pos : (0 : ℝ) < ((2 ^ 130 : Nat) : ℝ) ^ 35 * (Nat.factorial 35 : ℝ) * 35 := by positivity
      rw [← sub_pos]
      have hrew : 2 - ((expTaylor130 LN2_130_LO (2 ^ 130) (Nat.factorial 34) 35 34 : ℝ) /
            (((2 ^ 130 : Nat) : ℝ) ^ 34 * (Nat.factorial 34 : ℝ)) +
            (LN2_130_LO : ℝ) ^ 35 / ((2 ^ 130 : Nat) : ℝ) ^ 35 * 36 / ((Nat.factorial 35 : ℝ) * 35)) =
          (2 * ((2 ^ 130 : Nat) : ℝ) ^ 35 * (Nat.factorial 35 : ℝ) * 35 -
            ((expTaylor130 LN2_130_LO (2 ^ 130) (Nat.factorial 34) 35 34 : ℝ) * ((2 ^ 130 : Nat) : ℝ) * 35 * 35 +
              (LN2_130_LO : ℝ) ^ 35 * 36)) /
          (((2 ^ 130 : Nat) : ℝ) ^ 35 * (Nat.factorial 35 : ℝ) * 35) := by
        rw [hfac35, hpow35]; field_simp [(by positivity : ((2 ^ 130 : Nat) : ℝ) ≠ 0),
          (by positivity : (Nat.factorial 34 : ℝ) ≠ 0)]
      rw [hrew]; exact div_pos (by linarith) hden_pos
    exact le_trans hb hcomb.le
  · rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    set x : ℝ := ((LN2_130_LO + 1 : Nat) : ℝ) / ((2 ^ 130 : Nat) : ℝ)
    have hx_eq : ((LN2_130_LO + 1 : Nat) : ℝ) / (2 : ℝ) ^ 130 = x := by dsimp only [x]; norm_num
    rw [hx_eq]
    have hs := Real.sum_le_exp_of_nonneg (x := x) (by dsimp only [x]; positivity) 35
    have hsum := expTaylor130_eq_sum (LN2_130_LO + 1) (2 ^ 130) (by decide) 34 35 le_rfl
    have hnat : 2 * (2 ^ 130) ^ 34 * Nat.factorial 34 <
        expTaylor130 (LN2_130_LO + 1) (2 ^ 130) (Nat.factorial 34) 35 34 := by decide
    have hreal : 2 * ((2 ^ 130 : Nat) : ℝ) ^ 34 * (Nat.factorial 34 : ℝ) <
        ((expTaylor130 (LN2_130_LO + 1) (2 ^ 130) (Nat.factorial 34) 35 34 : Nat) : ℝ) := by
      exact_mod_cast hnat
    have h2lt : (2 : ℝ) < ∑ j ∈ Finset.range 35, x ^ j / (Nat.factorial j : ℝ) := by
      rw [← hsum, lt_div_iff₀ (by positivity)]; linarith
    exact lt_of_lt_of_le h2lt hs

/-- Exact 128-bit ceiling verification:
`(Real.log 2)^2 * 2^128 < LN2_SQ_128_CEIL < (Real.log 2)^2 * 2^128 + 1`! -/
theorem ln2_sq_128_ceil_bounds :
    (Real.log 2) ^ 2 * (2 : ℝ) ^ 128 < (LN2_SQ_128_CEIL : ℝ) ∧
    (LN2_SQ_128_CEIL : ℝ) < (Real.log 2) ^ 2 * (2 : ℝ) ^ 128 + 1 := by
  obtain ⟨hlo, hhi⟩ := ln2_130_bounds
  have hln2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsq_lo : ((LN2_130_LO : ℝ) / (2 : ℝ) ^ 130) ^ 2 ≤ (Real.log 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlo 2
  have hsq_hi : (Real.log 2) ^ 2 < (((LN2_130_LO + 1 : Nat) : ℝ) / (2 : ℝ) ^ 130) ^ 2 :=
    pow_lt_pow_left₀ hhi hln2_nn (by decide)
  have hnat_hi : (LN2_130_LO + 1) ^ 2 < LN2_SQ_128_CEIL * 2 ^ 132 := by decide
  have hnat_lo : (LN2_SQ_128_CEIL - 1) * 2 ^ 132 < LN2_130_LO ^ 2 := by decide
  have hreal_hi : ((LN2_130_LO + 1 : Nat) : ℝ) ^ 2 < (LN2_SQ_128_CEIL : ℝ) * (2 : ℝ) ^ 132 := by
    exact_mod_cast hnat_hi
  have hreal_lo : ((LN2_SQ_128_CEIL : ℝ) - 1) * (2 : ℝ) ^ 132 < (LN2_130_LO : ℝ) ^ 2 := by
    have h1 : ((LN2_SQ_128_CEIL - 1 : Nat) : ℝ) * (2 : ℝ) ^ 132 < (LN2_130_LO : ℝ) ^ 2 := by
      exact_mod_cast hnat_lo
    have hge1 : 1 ≤ LN2_SQ_128_CEIL := by unfold LN2_SQ_128_CEIL; decide
    rwa [Nat.cast_sub hge1, Nat.cast_one] at h1
  have h260 : ((2 : ℝ) ^ 130) ^ 2 = (2 : ℝ) ^ 128 * (2 : ℝ) ^ 132 := by norm_num
  constructor
  · calc (Real.log 2) ^ 2 * (2 : ℝ) ^ 128
        < (((LN2_130_LO + 1 : Nat) : ℝ) / (2 : ℝ) ^ 130) ^ 2 * (2 : ℝ) ^ 128 :=
          mul_lt_mul_of_pos_right hsq_hi (by positivity)
      _ = ((LN2_130_LO + 1 : Nat) : ℝ) ^ 2 / (2 : ℝ) ^ 132 := by
          rw [div_pow, h260]; field_simp [(by positivity : (2 : ℝ) ^ 128 ≠ 0), (by positivity : (2 : ℝ) ^ 132 ≠ 0)]
      _ < (LN2_SQ_128_CEIL : ℝ) := (div_lt_iff₀ (by positivity)).mpr hreal_hi
  · have hlt : (LN2_SQ_128_CEIL : ℝ) - 1 < (Real.log 2) ^ 2 * (2 : ℝ) ^ 128 := by
      calc (LN2_SQ_128_CEIL : ℝ) - 1
          < (LN2_130_LO : ℝ) ^ 2 / (2 : ℝ) ^ 132 := (lt_div_iff₀ (by positivity)).mpr hreal_lo
        _ = ((LN2_130_LO : ℝ) / (2 : ℝ) ^ 130) ^ 2 * (2 : ℝ) ^ 128 := by
            rw [div_pow, h260]; field_simp [(by positivity : (2 : ℝ) ^ 128 ≠ 0), (by positivity : (2 : ℝ) ^ 132 ≠ 0)]
        _ ≤ (Real.log 2) ^ 2 * (2 : ℝ) ^ 128 := mul_le_mul_of_nonneg_right hsq_lo (by positivity)
    linarith

-- =====================================================================
-- Section 2: Exact Top-Limb Rounding Identities & `M_Klein` Center Error
-- =====================================================================

/-- Exact top-limb rounding lemma for `M_Klein` (`P = 384 → 126`, shift `258 = 4*64 + 2`):
for any `x = x_lo + x_hi * 2^256` (`0 ≤ x_lo < 2^256`), `(x + 2^257) / 2^258 = (x_hi + 2) / 4`. -/
theorem mKlein_top3_eq (x_lo x_hi : Int) (hlo0 : 0 ≤ x_lo) (hlo1 : x_lo < (2 : Int) ^ 256) :
    ((x_lo + x_hi * (2 : Int) ^ 256) + (2 : Int) ^ 257) / (2 : Int) ^ 258 = (x_hi + 2) / 4 := by
  have h256 : (0 : Int) < (2 : Int) ^ 256 := pow_pos (by decide) 256
  have h257 : (2 : Int) ^ 257 = 2 * (2 : Int) ^ 256 := by rw [pow_succ, mul_comm]
  have h258 : (2 : Int) ^ 258 = (2 : Int) ^ 256 * 4 := by
    rw [show (258 : Nat) = 256 + 2 by decide, pow_add]; norm_num
  have hrew : (x_lo + x_hi * (2 : Int) ^ 256) + (2 : Int) ^ 257 =
      x_lo + (x_hi + 2) * (2 : Int) ^ 256 := by rw [h257]; ring
  rw [hrew, h258, ← Int.ediv_ediv_of_nonneg h256.le,
      Int.add_mul_ediv_right _ _ h256.ne', Int.ediv_eq_zero_of_lt hlo0 hlo1, zero_add]

/-- Exact top-limb rounding lemma for `MU_BABAI` (`P = 384 → 63`, shift `321 = 5*64 + 1`):
for any `x = x_lo + x_hi * 2^320` (`0 ≤ x_lo < 2^320`), `(x + 2^320) / 2^321 = (x_hi + 1) / 2`. -/
theorem muBabai_top2_eq (x_lo x_hi : Int) (hlo0 : 0 ≤ x_lo) (hlo1 : x_lo < (2 : Int) ^ 320) :
    ((x_lo + x_hi * (2 : Int) ^ 320) + (2 : Int) ^ 320) / (2 : Int) ^ 321 = (x_hi + 1) / 2 := by
  have h320 : (0 : Int) < (2 : Int) ^ 320 := pow_pos (by decide) 320
  have h321 : (2 : Int) ^ 321 = (2 : Int) ^ 320 * 2 := by rw [pow_succ]
  have hrew : (x_lo + x_hi * (2 : Int) ^ 320) + (2 : Int) ^ 320 =
      x_lo + (x_hi + 1) * (2 : Int) ^ 320 := by ring
  rw [hrew, h321, ← Int.ediv_ediv_of_nonneg h320.le,
      Int.add_mul_ediv_right _ _ h320.ne', Int.ediv_eq_zero_of_lt hlo0 hlo1, zero_add]

/-- Negated `M_Klein[i, j] = round(-MU[i, j] / 2^258)` satisfies `|M_Klein| ≤ 2^126` and
approximates `-μ_{i, j}` to `≤ 2^{-127} + 2^{-187}` whenever `|μ_{i,j}| ≤ 501/1000` and
`|MU[i,j]/2^384 - μ_{i,j}| ≤ 2^{-187}`. -/
theorem mKlein_round_bounds {MU : Int} {mu : ℝ}
    (hmu : |mu| ≤ 501 / 1000)
    (herr : |(MU : ℝ) / (2 : ℝ) ^ 384 - mu| ≤ (2 : ℝ) ^ (-187 : ℤ)) :
    let M : Int := (-MU + (2 : Int) ^ 257) / (2 : Int) ^ 258;
    -(2 ^ 126 : Int) ≤ M ∧ M ≤ (2 ^ 126 : Int) ∧
    |(M : ℝ) / (2 : ℝ) ^ 126 - (-mu)| ≤ (2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ) := by
  intro M
  have h258_pos : (0 : Int) < (2 : Int) ^ 258 := pow_pos (by decide) 258
  have h258_r : (0 : ℝ) < (2 : ℝ) ^ 258 := by positivity
  have h126_r : (0 : ℝ) < (2 : ℝ) ^ 126 := by positivity
  have h384_r : (2 : ℝ) ^ 384 = (2 : ℝ) ^ 126 * (2 : ℝ) ^ 258 := by rw [← pow_add]
  have hdm : M * (2 : Int) ^ 258 + (-MU + (2 : Int) ^ 257) % (2 : Int) ^ 258 = -MU + (2 : Int) ^ 257 := by
    rw [mul_comm]; exact Int.mul_ediv_add_emod (-MU + (2 : Int) ^ 257) ((2 : Int) ^ 258)
  have hmod_nn := Int.emod_nonneg (-MU + (2 : Int) ^ 257) h258_pos.ne'
  have hmod_lt := Int.emod_lt_of_pos (-MU + (2 : Int) ^ 257) h258_pos
  have h257_2 : (2 : Int) ^ 258 = 2 * (2 : Int) ^ 257 := by rw [pow_succ, mul_comm]
  have hdiff_eq : -MU - M * (2 : Int) ^ 258 = (-MU + (2 : Int) ^ 257) % (2 : Int) ^ 258 - (2 : Int) ^ 257 := by linarith
  have hdiff_i : |2 * (-MU - M * (2 : Int) ^ 258)| ≤ (2 : Int) ^ 258 := by
    rw [hdiff_eq, mul_sub, ← h257_2, abs_le]
    set r := (-MU + (2 : Int) ^ 257) % (2 : Int) ^ 258
    set P := (2 : Int) ^ 258
    constructor <;> linarith
  have hdiff_r : |(M : ℝ) / (2 : ℝ) ^ 126 - (-(MU : ℝ) / (2 : ℝ) ^ 384)| ≤ (2 : ℝ) ^ (-127 : ℤ) := by
    have hcast : |(2 : ℝ) * (-(MU : ℝ) - (M : ℝ) * (2 : ℝ) ^ 258)| ≤ (2 : ℝ) ^ 258 := by exact_mod_cast hdiff_i
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hcast
    have hrew : (M : ℝ) / (2 : ℝ) ^ 126 - (-(MU : ℝ) / (2 : ℝ) ^ 384) =
        -((-(MU : ℝ) - (M : ℝ) * (2 : ℝ) ^ 258)) / (2 : ℝ) ^ 384 := by
      rw [h384_r]; field_simp [h126_r.ne', h258_r.ne']; ring
    rw [hrew, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 384),
        div_le_iff₀ (by positivity)]
    have h127 : (2 : ℝ) ^ (-127 : ℤ) * (2 : ℝ) ^ 384 = (2 : ℝ) ^ 258 / 2 := by
      have h1 : (2 : ℝ) ^ (-127 : ℤ) * (2 : ℝ) ^ 384 = (2 : ℝ) ^ (257 : ℕ) := by
        rw [← zpow_natCast (2 : ℝ) 384, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            show (-127 : ℤ) + (384 : ℕ) = (257 : ℕ) by decide, zpow_natCast]
      have h2 : (2 : ℝ) ^ 258 = (2 : ℝ) ^ 257 * 2 := pow_succ (2 : ℝ) 257
      rw [h1, h2]; ring
    rw [h127]; linarith
  have htot : |(M : ℝ) / (2 : ℝ) ^ 126 - (-mu)| ≤ (2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ) := by
    have htri := abs_add_le ((M : ℝ) / (2 : ℝ) ^ 126 - (-(MU : ℝ) / (2 : ℝ) ^ 384))
      ((-(MU : ℝ) / (2 : ℝ) ^ 384) - (-mu))
    have hneg : |(-(MU : ℝ) / (2 : ℝ) ^ 384) - (-mu)| = |(MU : ℝ) / (2 : ℝ) ^ 384 - mu| := by
      rw [show -(MU : ℝ) / (2 : ℝ) ^ 384 - -mu = -((MU : ℝ) / (2 : ℝ) ^ 384 - mu) by ring, abs_neg]
    rw [sub_add_sub_cancel, hneg] at htri
    linarith
  have hM_abs : |(M : ℝ) / (2 : ℝ) ^ 126| ≤ 1 := by
    have htri := abs_add_le ((M : ℝ) / (2 : ℝ) ^ 126 - (-mu)) (-mu)
    rw [sub_add_cancel, abs_neg] at htri
    have hsm : (2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ) < 1 / 10 := by norm_num
    linarith
  rw [abs_div, abs_of_pos h126_r, div_le_one h126_r] at hM_abs
  have hbounds := abs_le.mp hM_abs
  exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2, htot⟩

/-- **Exact `Math.KleinND.gpvKlein_quant_K_bounds` Center Error (`≤ 65 * 2^{-65} + 2^{-46}`):**
Proves that our negated `M_Klein[i, j]` exported from `P = 384` Cholesky satisfies the EXACT
`hcenter` hypothesis of `Math.KleinND.gpvKlein_quant_K_bounds` (with `+ ∑ M i j * z_i` matching
`KleinDefs.lean:521` and `S.card ≤ 64` absorbing `64 * 2^{-125} < 2^{-65}`!!). -/
theorem mKlein_center_error_le {d : ℕ} (hd : d ≤ 65) (j : Fin d)
    (M_col : Fin d → ℤ) (mu_col : Fin d → ℝ) (z : Fin d → ℤ)
    (hM : ∀ i : Fin d, j < i →
      |(M_col i : ℝ) / (2 : ℝ) ^ 126 - (-mu_col i)| ≤ (2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ))
    (hz : ∀ i : Fin d, j < i → |(z i : ℝ)| ≤ (2 : ℝ) ^ 62) :
    let S := Finset.univ.filter (fun i : Fin d => j < i)
    let acc : ℤ := ∑ i ∈ S, M_col i * z i
    let z_base : ℤ := acc / (2 : ℤ) ^ 126
    let rem : ℤ := acc % (2 : ℤ) ^ 126
    let c_fp : ℤ := rem / (2 : ℤ) ^ 80
    0 ≤ c_fp ∧ c_fp < 2 ^ 46 ∧
      |((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (-(∑ i ∈ S, mu_col i * (z i : ℝ)))| ≤
        65 * (2 : ℝ) ^ (-65 : ℤ) + (2 : ℝ) ^ (-46 : ℤ) := by
  intro S acc z_base rem c_fp
  have h126_pos : (0 : ℤ) < (2 : ℤ) ^ 126 := by positivity
  have h80_pos : (0 : ℤ) < (2 : ℤ) ^ 80 := by positivity
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg acc h126_pos.ne'
  have hrem_lt : rem < (2 : ℤ) ^ 126 := Int.emod_lt_of_pos acc h126_pos
  have hc_nn : 0 ≤ c_fp := Int.ediv_nonneg hrem_nn h80_pos.le
  have hc_lt : c_fp < 2 ^ 46 := by
    have hmul : (2 : ℤ) ^ 80 * (2 : ℤ) ^ 46 = (2 : ℤ) ^ 126 := by norm_num
    exact (Int.ediv_lt_iff_lt_mul h80_pos).mpr (by rw [mul_comm, hmul]; exact hrem_lt)
  refine ⟨hc_nn, hc_lt, ?_⟩
  have hacc_split : acc = (2 : ℤ) ^ 126 * z_base + rem := (Int.mul_ediv_add_emod acc _).symm
  have hrem_split : rem = (2 : ℤ) ^ 80 * c_fp + rem % (2 : ℤ) ^ 80 := (Int.mul_ediv_add_emod rem _).symm
  have hlow_nn : 0 ≤ rem % (2 : ℤ) ^ 80 := Int.emod_nonneg rem h80_pos.ne'
  have hlow_lt : rem % (2 : ℤ) ^ 80 < (2 : ℤ) ^ 80 := Int.emod_lt_of_pos rem h80_pos
  have htrunc : |((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (acc : ℝ) / (2 : ℝ) ^ 126| ≤
      (2 : ℝ) ^ (-46 : ℤ) := by
    have hdiff : ((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (acc : ℝ) / (2 : ℝ) ^ 126 =
        -((rem % (2 : ℤ) ^ 80 : ℤ) : ℝ) / (2 : ℝ) ^ 126 := by
      have hcast : (acc : ℝ) = (2 : ℝ) ^ 126 * (z_base : ℝ) +
          (2 : ℝ) ^ 80 * (c_fp : ℝ) + ((rem % (2 : ℤ) ^ 80 : ℤ) : ℝ) := by
        have h1 : acc = (2 : ℤ) ^ 126 * z_base + (2 : ℤ) ^ 80 * c_fp + rem % (2 : ℤ) ^ 80 := by linarith
        exact_mod_cast h1
      rw [hcast]; field_simp [(by positivity : (2 : ℝ) ^ 126 ≠ 0), (by positivity : (2 : ℝ) ^ 46 ≠ 0)]; norm_num
    rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by exact_mod_cast hlow_nn), abs_of_pos (by positivity)]
    have hlow_r : ((rem % (2 : ℤ) ^ 80 : ℤ) : ℝ) ≤ (2 : ℝ) ^ 80 := by exact_mod_cast hlow_lt.le
    calc ((rem % (2 : ℤ) ^ 80 : ℤ) : ℝ) / (2 : ℝ) ^ 126 ≤ (2 : ℝ) ^ 80 / (2 : ℝ) ^ 126 :=
          div_le_div_of_nonneg_right hlow_r (by positivity)
      _ = (2 : ℝ) ^ (-46 : ℤ) := by norm_num
  have hcard : (S.card : ℝ) ≤ 64 := by
    have hnotmem : j ∉ S := fun h => lt_irrefl j (Finset.mem_filter.mp h).2
    have hsub : S ⊆ Finset.univ.erase j := fun x hx =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.ne', Finset.mem_univ x⟩
    have hc : S.card ≤ d - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at h1; exact h1
    exact_mod_cast (by omega : S.card ≤ 64)
  have hmat : |(acc : ℝ) / (2 : ℝ) ^ 126 - (-(∑ i ∈ S, mu_col i * (z i : ℝ)))| ≤
      65 * (2 : ℝ) ^ (-65 : ℤ) := by
    have hrew : (acc : ℝ) / (2 : ℝ) ^ 126 - (-(∑ i ∈ S, mu_col i * (z i : ℝ))) =
        ∑ i ∈ S, (((M_col i : ℝ) / (2 : ℝ) ^ 126 - (-mu_col i)) * (z i : ℝ)) := by
      have hcast : (acc : ℝ) = ∑ i ∈ S, (M_col i : ℝ) * (z i : ℝ) := by dsimp only [acc]; push_cast; rfl
      rw [hcast, Finset.sum_div, sub_neg_eq_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    calc |∑ i ∈ S, _| ≤ ∑ i ∈ S, |((M_col i : ℝ) / (2 : ℝ) ^ 126 - (-mu_col i)) * (z i : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (((2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ)) * (2 : ℝ) ^ 62) :=
          Finset.sum_le_sum fun i hi => by
            rw [abs_mul]
            exact mul_le_mul (hM i (Finset.mem_filter.mp hi).2) (hz i (Finset.mem_filter.mp hi).2)
              (abs_nonneg _) (by positivity)
      _ = (S.card : ℝ) * (((2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ)) * (2 : ℝ) ^ 62) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 64 * (((2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ)) * (2 : ℝ) ^ 62) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 65 * (2 : ℝ) ^ (-65 : ℤ) := by norm_num
  have htri := abs_add_le (((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (acc : ℝ) / (2 : ℝ) ^ 126)
    ((acc : ℝ) / (2 : ℝ) ^ 126 - (-(∑ i ∈ S, mu_col i * (z i : ℝ))))
  rw [sub_add_sub_cancel] at htri
  linarith

-- =====================================================================
-- Section 3: Exact `kleinParams` (`invSig2, m_j, cMaxFp`) Soundness (`#164/#168`)
-- =====================================================================

/-- **Exact `Step1Export` → `KleinSpec` + `Math.KleinND` Coordinate Parameter Theorem (`#164/#168`):**
For ANY `N = invSig2 ∈ [2^76, 2^104)`, `m_j = (103 - Nat.log2 N) / 2`,
`cMaxFp = (LN2_SQ_128_CEIL * 2^38) / (N * 2^(2 * m_j)) + 3`, and
`σ_eff := Real.sqrt (Real.pi * 2^104 / N)`:
1. `m_j ≤ 13` and `cMaxFp < 2^64` (fits in ONE `uint64`),
2. `N = Nat.floor ((Real.pi / σ_eff^2) * 2^104)` (EXACT equality for `KleinSpec.lean:301`!),
3. `1 / Real.sqrt 2 ≤ alphaOf σ_eff m_j ∧ alphaOf σ_eff m_j ≤ Real.sqrt 2`,
4. `Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * 2^64) + 2 ≤ cMaxFp ≤ Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * 2^64) + 3`
   (EXACT match to BOTH `KleinSpec.lean:302` AND widened `Math.KleinND.lean:757` `#168`!). -/
theorem step1_kleinParam_sound {N : Nat} (hN_lo : 2 ^ 76 ≤ N) (hN_hi : N < 2 ^ 104) :
    let m_j : Nat := (103 - Nat.log2 N) / 2
    let cMaxFp : Nat := (LN2_SQ_128_CEIL * 2 ^ 38) / (N * 2 ^ (2 * m_j)) + 3
    let σ_eff : ℝ := Real.sqrt (Real.pi * (2 : ℝ) ^ 104 / (N : ℝ))
    m_j ≤ 13 ∧
    cMaxFp < 2 ^ 64 ∧
    0 < σ_eff ∧
    N = Nat.floor ((Real.pi / σ_eff ^ 2) * (2 : ℝ) ^ 104) ∧
    1 / Real.sqrt 2 ≤ alphaOf σ_eff m_j ∧
    alphaOf σ_eff m_j ≤ Real.sqrt 2 ∧
    Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64) + 2 ≤ cMaxFp ∧
    cMaxFp ≤ Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64) + 3 := by
  intro m_j cMaxFp σ_eff
  have hN_pos : 0 < N := by omega
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hb_lo : 76 ≤ Nat.log2 N := (Nat.le_log2 (by omega)).mpr hN_lo
  have hb_hi : Nat.log2 N ≤ 103 := by
    have hlt := (Nat.log2_lt (by omega : N ≠ 0)).mpr hN_hi; omega
  have hm_le : m_j ≤ 13 := by dsimp only [m_j]; omega
  -- `2^102 ≤ N * 2^(2*m_j) < 2^104`
  have hN_pow_lo : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le (by omega)
  have hN_pow_hi : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
  have hprod_lo : 2 ^ 102 ≤ N * 2 ^ (2 * m_j) := by
    have h1 : 102 ≤ Nat.log2 N + 2 * m_j := by dsimp only [m_j]; omega
    calc 2 ^ 102 ≤ 2 ^ (Nat.log2 N + 2 * m_j) := Nat.pow_le_pow_right (by decide) h1
      _ = 2 ^ Nat.log2 N * 2 ^ (2 * m_j) := Nat.pow_add 2 _ _
      _ ≤ N * 2 ^ (2 * m_j) := Nat.mul_le_mul_right _ hN_pow_lo
  have hprod_hi : N * 2 ^ (2 * m_j) < 2 ^ 104 := by
    have h1 : Nat.log2 N + 1 + 2 * m_j ≤ 104 := by dsimp only [m_j]; omega
    calc N * 2 ^ (2 * m_j) < 2 ^ (Nat.log2 N + 1) * 2 ^ (2 * m_j) :=
          Nat.mul_lt_mul_of_pos_right hN_pow_hi (Nat.pow_pos (by decide))
      _ = 2 ^ (Nat.log2 N + 1 + 2 * m_j) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ 104 := Nat.pow_le_pow_right (by decide) h1
  -- `σ_eff > 0` and `σ_eff^2 = π * 2^104 / N`
  have hsig_pos : 0 < σ_eff := Real.sqrt_pos.mpr (by positivity)
  have hsig_sq : σ_eff ^ 2 = Real.pi * (2 : ℝ) ^ 104 / (N : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hinv_eq : (Real.pi / σ_eff ^ 2) * (2 : ℝ) ^ 104 = (N : ℝ) := by
    rw [hsig_sq]; field_simp [Real.pi_pos.ne', hN_r.ne']
  have hN_floor : N = Nat.floor ((Real.pi / σ_eff ^ 2) * (2 : ℝ) ^ 104) := by
    rw [hinv_eq, Nat.floor_natCast]
  -- `alphaOf σ_eff m_j` squared = `2 * (N * 2^(2*m_j)) / 2^104 ∈ [1/2, 2)`
  have hα_pos : 0 < alphaOf σ_eff m_j := alphaOf_pos hsig_pos m_j
  have hα_sq : (alphaOf σ_eff m_j) ^ 2 = 2 * ((N : ℝ) * (2 : ℝ) ^ (2 * m_j)) / (2 : ℝ) ^ 104 := by
    unfold alphaOf tauOfSigma
    rw [div_pow, div_pow, hsig_sq, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m_j 2]
    field_simp [Real.pi_pos.ne', hN_r.ne', (by positivity : (2 : ℝ) ^ 104 ≠ 0)]
  have hprod_lo_r : (2 : ℝ) ^ 102 ≤ (N : ℝ) * (2 : ℝ) ^ (2 * m_j) := by exact_mod_cast hprod_lo
  have hprod_hi_r : (N : ℝ) * (2 : ℝ) ^ (2 * m_j) < (2 : ℝ) ^ 104 := by exact_mod_cast hprod_hi
  have hα_sq_lo : (1 / 2 : ℝ) ≤ (alphaOf σ_eff m_j) ^ 2 := by
    rw [hα_sq, le_div_iff₀ (by positivity)]
    have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ 104 = 2 * (2 : ℝ) ^ 102 := by norm_num
    linarith
  have hα_sq_hi : (alphaOf σ_eff m_j) ^ 2 < 2 := by
    rw [hα_sq, div_lt_iff₀ (by positivity)]; linarith
  have hα_lo : 1 / Real.sqrt 2 ≤ alphaOf σ_eff m_j := by
    have h1 : (1 / Real.sqrt 2) ^ 2 ≤ (alphaOf σ_eff m_j) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; exact hα_sq_lo
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hα_hi : alphaOf σ_eff m_j ≤ Real.sqrt 2 := by
    have h1 : (alphaOf σ_eff m_j) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; exact hα_sq_hi.le
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  -- Exact identity `cMaxOf (alphaOf σ_eff m_j) * 2^64 = ((ln 2)^2 * 2^128) * 2^38 / (N * 2^(2*m_j))`
  have hcMax_eq : cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64 =
      ((Real.log 2) ^ 2 * (2 : ℝ) ^ 128) * (2 : ℝ) ^ 38 / ((N : ℝ) * (2 : ℝ) ^ (2 * m_j)) := by
    unfold cMaxOf; rw [hα_sq]
    have hD_pos : (0 : ℝ) < (N : ℝ) * (2 : ℝ) ^ (2 * m_j) := by positivity
    field_simp [hD_pos.ne', (by positivity : (2 : ℝ) ^ 104 ≠ 0)]
  set D : Nat := N * 2 ^ (2 * m_j)
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hD_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hD_cast : (N : ℝ) * (2 : ℝ) ^ (2 * m_j) = (D : ℝ) := by dsimp only [D]; push_cast; rfl
  rw [hD_cast] at hcMax_eq
  set q : Nat := (LN2_SQ_128_CEIL * 2 ^ 38) / D
  obtain ⟨hln_lo, hln_hi⟩ := ln2_sq_128_ceil_bounds
  -- Bound `q` vs `cMax_val := cMaxOf (alphaOf σ_eff m_j) * 2^64`:
  -- `cMax_val < (LN2_SQ_128_CEIL * 2^38) / D < q + 1`, so `⌈cMax_val⌉ ≤ q + 1`, hence `⌈cMax_val⌉ + 2 ≤ q + 3`!
  have hcMax_lt_q1 : cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64 < (q : ℝ) + 1 := by
    have hdm := Nat.div_add_mod (LN2_SQ_128_CEIL * 2 ^ 38) D
    have hrm := Nat.mod_lt (LN2_SQ_128_CEIL * 2 ^ 38) hD_pos
    have hlt_nat : LN2_SQ_128_CEIL * 2 ^ 38 < (q + 1) * D := by
      have : LN2_SQ_128_CEIL * 2 ^ 38 = D * q + (LN2_SQ_128_CEIL * 2 ^ 38) % D := hdm.symm
      nlinarith
    have hlt_r : (LN2_SQ_128_CEIL : ℝ) * (2 : ℝ) ^ 38 < ((q : ℝ) + 1) * (D : ℝ) := by exact_mod_cast hlt_nat
    rw [hcMax_eq, div_lt_iff₀ hD_r]
    have hmul : ((Real.log 2) ^ 2 * (2 : ℝ) ^ 128) * (2 : ℝ) ^ 38 < (LN2_SQ_128_CEIL : ℝ) * (2 : ℝ) ^ 38 :=
      mul_lt_mul_of_pos_right hln_lo (by positivity)
    exact hmul.trans hlt_r
  have hceil_le : Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64) ≤ q + 1 :=
    Nat.ceil_le.mpr (by push_cast; exact hcMax_lt_q1.le)
  -- Reverse direction: `q ≤ (LN2_SQ_128_CEIL * 2^38) / D < cMax_val + 2^38 / D ≤ cMax_val + 2^{-64} < cMax_val + 1`,
  -- so `q ≤ ⌈cMax_val⌉`, hence `cMaxFp = q + 3 ≤ ⌈cMax_val⌉ + 3`!
  have hq_le_ceil : q ≤ Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64) := by
    have hq_mul : q * D ≤ LN2_SQ_128_CEIL * 2 ^ 38 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    have hq_r : (q : ℝ) * (D : ℝ) ≤ (LN2_SQ_128_CEIL : ℝ) * (2 : ℝ) ^ 38 := by exact_mod_cast hq_mul
    have hq_div : (q : ℝ) ≤ (LN2_SQ_128_CEIL : ℝ) * (2 : ℝ) ^ 38 / (D : ℝ) := (le_div_iff₀ hD_r).mpr hq_r
    have hgap : (LN2_SQ_128_CEIL : ℝ) * (2 : ℝ) ^ 38 / (D : ℝ) <
        cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64 + 1 := by
      have h38_lt_D : (2 : ℝ) ^ 38 < (D : ℝ) := by
        have h1 : (2 : ℝ) ^ 38 < (2 : ℝ) ^ 102 := by norm_num
        exact lt_of_lt_of_le h1 (by exact_mod_cast hprod_lo)
      have hnum : (LN2_SQ_128_CEIL : ℝ) * (2 : ℝ) ^ 38 <
          ((Real.log 2) ^ 2 * (2 : ℝ) ^ 128) * (2 : ℝ) ^ 38 + (D : ℝ) := by
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 38 by positivity]
      rw [div_lt_iff₀ hD_r, add_mul, one_mul, hcMax_eq, div_mul_cancel₀ _ hD_r.ne']
      exact hnum
    have hq_lt : (q : ℝ) < (Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64) : ℝ) + 1 :=
      lt_of_le_of_lt hq_div (lt_of_lt_of_le hgap (add_le_add (Nat.le_ceil _) le_rfl))
    have hq_nat : q < Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64) + 1 := by exact_mod_cast hq_lt
    exact Nat.lt_succ_iff.mp hq_nat
  have hcMax_lt64 : cMaxFp < 2 ^ 64 := by
    have hq_lt : q < 2 ^ 63 := by
      dsimp only [q]
      have hnum : LN2_SQ_128_CEIL * 2 ^ 38 < 2 ^ 63 * 2 ^ 102 := by
        have hlt127 : LN2_SQ_128_CEIL < 2 ^ 127 := by unfold LN2_SQ_128_CEIL; norm_num
        calc LN2_SQ_128_CEIL * 2 ^ 38 < 2 ^ 127 * 2 ^ 38 := Nat.mul_lt_mul_of_pos_right hlt127 (by positivity)
          _ = 2 ^ 63 * 2 ^ 102 := by rw [← Nat.pow_add, ← Nat.pow_add]
      have hden : 2 ^ 63 * 2 ^ 102 ≤ 2 ^ 63 * D := Nat.mul_le_mul_left _ hprod_lo
      exact (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [Nat.mul_comm]; exact lt_of_lt_of_le hnum hden)
    change q + 3 < 2 ^ 64; omega
  exact ⟨hm_le, hcMax_lt64, hsig_pos, hN_floor, hα_lo, hα_hi,
    by
      show Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64) + 2 ≤ q + 3
      exact Nat.add_le_add_right hceil_le 2,
    by
      show q + 3 ≤ Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64) + 3
      exact Nat.add_le_add_right hq_le_ceil 3⟩

end Submission.Step0
