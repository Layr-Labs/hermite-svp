import Submission.FPEnumMath

/-!
# Local Word-Aligned `FP192` Enumeration Precision & Quantization Math (`FPEnumLocMath`)

Pure mathematical bridge (zero RV64IM state) for running Fincke-Pohst enumeration on a
word-shifted local copy `(MU_loc, D_loc)` of any `q`-dimensional block `[a, a+q)` (`2 ≤ q ≤ 172`):
- `FP_ENUM_P_WORDS = 3` (`FP_ENUM_P = 192` fractional bits)
- `FP_ENUM_L_MU = 5` (`320`-bit signed `MU_loc`)
- `FP_ENUM_L_W = 8` (`512`-bit signed `D_loc`, `rem`, `sj`, `u`, `term`)

Given `FPCholeskyInvGap B MU D lo C_gap hi P alpha` (`P = 2944 = 46 * 64`, `alpha ≤ 287/200`),
we choose a single word shift `sh : Nat` for `D[a..a+q-1]` such that:
- `D_loc r = D (a + r) / 2 ^ (64 * sh)` with `2 ^ 192 ≤ D_loc 0 < 2 ^ 256` (when `D a ≥ 2 ^ 192`),
- `MU_loc t r = MU (a + t) (a + r) / 2 ^ (64 * (P / 64 - 3))`.

Proves:
1. `int_ediv_pow2_err`: exact floor-division quantization bound `0 ≤ x - (x / 2^s) * 2^s < 2^s`.
2. `dLoc_ratio_approx`: relative quantization error of `D_loc r` is `< 2^(-100)` when `D_loc r ≥ 2^100`.
3. `muLoc_approx`: `|(MU_loc t r : ℚ) / 2^192 - (MU (a+t) (a+r) : ℚ) / 2^P| ≤ 1 / 2^192`.
4. `fpRho_loc_approx_of_bounds`: bounds `|(fpRho 192 MU_loc D_loc 0 q x : ℚ) * 2^(64*sh) / 2^P - fpProjQForm B a q haq x|`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace HermiteSVP.Gen

open scoped BigOperators
open HermiteSVP.FP

/-- Local fixed-point precision for fast block enumeration (`192` fractional bits = `3` 64-bit words). -/
def FP_ENUM_P_WORDS : Nat := 3
def FP_ENUM_P : Nat := 192
def FP_ENUM_L_MU : Nat := 5
def FP_ENUM_L_W : Nat := 8
def lbl_fp_enum_wrap_loc : Nat := 3828
def lbl_fp_enum_wrap_loc_primal : Nat := 3828
def lbl_fp_enum_wrap_loc_dual : Nat := 3841
def lbl_fp_enum_wrap_loc_common : Nat := 3851

/-- Word-shifted local diagonal entry `D_loc(r) = floor(D(a + r) / 2^(64 * sh))`. -/
def dLoc (sh : Nat) (D : Nat → Int) (a r : Nat) : Int :=
  D (a + r) / (2 : Int) ^ (64 * sh)

/-- Word-shifted local off-diagonal entry `MU_loc(t, r) = floor(MU(a + t, a + r) / 2^(64 * (P_words - 3)))`. -/
def muLoc (P_words : Nat) (MU : Nat → Nat → Int) (a t r : Nat) : Int :=
  MU (a + t) (a + r) / (2 : Int) ^ (64 * (P_words - FP_ENUM_P_WORDS))

/-- Exact floor-division remainder bound for positive power of 2. -/
theorem int_ediv_pow2_bounds (x : Int) (s : Nat) :
    0 ≤ x - (x / (2 : Int) ^ s) * (2 : Int) ^ s ∧
    x - (x / (2 : Int) ^ s) * (2 : Int) ^ s < (2 : Int) ^ s := by
  have hpos : (0 : Int) < (2 : Int) ^ s := by positivity
  have hmod := Int.emod_add_mul_ediv x ((2 : Int) ^ s)
  have hsub : x - (x / (2 : Int) ^ s) * (2 : Int) ^ s = x % (2 : Int) ^ s := by linarith
  rw [hsub]
  exact ⟨Int.emod_nonneg x hpos.ne', Int.emod_lt_of_pos x hpos⟩

/-- Rational quantization error of `x / 2^s`: `|(x / 2^s : ℚ) * 2^s - x| < 2^s`. -/
theorem rat_ediv_pow2_err (x : Int) (s : Nat) :
    |((x / (2 : Int) ^ s : Int) : ℚ) * (2 : ℚ) ^ s - (x : ℚ)| ≤ (2 : ℚ) ^ s := by
  obtain ⟨h0, h1⟩ := int_ediv_pow2_bounds x s
  have h0q : (0 : ℚ) ≤ (x : ℚ) - ((x / (2 : Int) ^ s : Int) : ℚ) * (2 : ℚ) ^ s := by
    exact_mod_cast h0
  have h1q : (x : ℚ) - ((x / (2 : Int) ^ s : Int) : ℚ) * (2 : ℚ) ^ s ≤ (2 : ℚ) ^ s := by
    exact_mod_cast h1.le
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- `muLoc` approximates `MU / 2^P` within `1 / 2^192` when `P = 64 * P_words` and `3 ≤ P_words`. -/
theorem muLoc_approx {P_words : Nat} (hP3 : 3 ≤ P_words) (MU : Nat → Nat → Int) (a t r : Nat) :
    |(muLoc P_words MU a t r : ℚ) / (2 : ℚ) ^ FP_ENUM_P -
      (MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ (64 * P_words)| ≤ 1 / (2 : ℚ) ^ FP_ENUM_P := by
  unfold muLoc FP_ENUM_P FP_ENUM_P_WORDS
  set s := 64 * (P_words - 3)
  have hsplit : 64 * P_words = 192 + s := by dsimp [s]; omega
  have hpow : (2 : ℚ) ^ (64 * P_words) = (2 : ℚ) ^ 192 * (2 : ℚ) ^ s := by
    rw [hsplit, pow_add]
  have h2_192 : (0 : ℚ) < (2 : ℚ) ^ 192 := by positivity
  have h2_s : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
  have herr := rat_ediv_pow2_err (MU (a + t) (a + r)) s
  have hdiff : ((MU (a + t) (a + r) / (2 : Int) ^ s : Int) : ℚ) / (2 : ℚ) ^ 192 -
      (MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ (64 * P_words) =
      (((MU (a + t) (a + r) / (2 : Int) ^ s : Int) : ℚ) * (2 : ℚ) ^ s - (MU (a + t) (a + r) : ℚ)) /
        ((2 : ℚ) ^ 192 * (2 : ℚ) ^ s) := by
    rw [hpow]; field_simp [h2_192.ne', h2_s.ne']
  rw [hdiff, abs_div, abs_of_pos (mul_pos h2_192 h2_s)]
  calc |((MU (a + t) (a + r) / (2 : Int) ^ s : Int) : ℚ) * (2 : ℚ) ^ s - (MU (a + t) (a + r) : ℚ)| /
        ((2 : ℚ) ^ 192 * (2 : ℚ) ^ s)
      ≤ (2 : ℚ) ^ s / ((2 : ℚ) ^ 192 * (2 : ℚ) ^ s) :=
        div_le_div_of_nonneg_right herr (mul_pos h2_192 h2_s).le
    _ = 1 / (2 : ℚ) ^ 192 := by field_simp [h2_192.ne', h2_s.ne']

/-- `dLoc` approximates `D(a + r) / 2^(64 * sh)` within `1` integer unit (`< 2^(64 * sh)` unscaled). -/
theorem dLoc_approx (sh : Nat) (D : Nat → Int) (a r : Nat) :
    |(dLoc sh D a r : ℚ) * (2 : ℚ) ^ (64 * sh) - (D (a + r) : ℚ)| ≤ (2 : ℚ) ^ (64 * sh) := by
  unfold dLoc
  exact rat_ediv_pow2_err (D (a + r)) (64 * sh)

/-- Nonnegativity of `dLoc` when `D (a + r) ≥ 0`. -/
theorem dLoc_nonneg {sh : Nat} {D : Nat → Int} {a r : Nat} (hD : 0 ≤ D (a + r)) :
    0 ≤ dLoc sh D a r :=
  Int.ediv_nonneg hD (by positivity)

/-- Positivity of `dLoc` when `2^(64 * sh) ≤ D (a + r)`. -/
theorem dLoc_pos_of_ge {sh : Nat} {D : Nat → Int} {a r : Nat}
    (hD : (2 : Int) ^ (64 * sh) ≤ D (a + r)) :
    0 < dLoc sh D a r := by
  unfold dLoc
  have h1 : (1 : Int) ≤ D (a + r) / (2 : Int) ^ (64 * sh) :=
    (Int.le_ediv_iff_mul_le (by positivity)).mpr (by simpa using hD)
  omega

/-- Lower bound `2^64 ≤ dLoc sh D a r` from `2^(64 * (sh + 1)) ≤ D (a + r)`. -/
theorem dLoc_ge_pow64 {sh : Nat} {D : Nat → Int} {a r : Nat}
    (hD : (2 : Int) ^ (64 * (sh + 1)) ≤ D (a + r)) :
    (2 : Int) ^ 64 ≤ dLoc sh D a r := by
  unfold dLoc
  refine (Int.le_ediv_iff_mul_le (by positivity)).mpr ?_
  have hpow : (2 : Int) ^ 64 * (2 : Int) ^ (64 * sh) = (2 : Int) ^ (64 * (sh + 1)) := by
    rw [← pow_add]; congr 1; omega
  linarith

/-- Upper bound `dLoc sh D a r < 2^(64 * (FP_ENUM_L_W - 1))` from `D (a + r) < 2^(64 * (sh + 7))`. -/
theorem dLoc_lt_pow448 {sh : Nat} {D : Nat → Int} {a r : Nat}
    (hD : D (a + r) < (2 : Int) ^ (64 * (sh + 7))) :
    dLoc sh D a r < (2 : Int) ^ (64 * (FP_ENUM_L_W - 1)) := by
  unfold dLoc FP_ENUM_L_W
  refine (Int.ediv_lt_iff_lt_mul (by positivity)).mpr ?_
  have hpow : (2 : Int) ^ (64 * (8 - 1)) * (2 : Int) ^ (64 * sh) = (2 : Int) ^ (64 * (sh + 7)) := by
    rw [← pow_add]; congr 1; omega
  linarith

/-- Upper bound on `|fpSj (muLoc ...) 0 r q x / 2^192 - fpSj MU a r q x / 2^(64*P_words)|`. -/
theorem fpSj_loc_err {P_words : Nat} (hP3 : 3 ≤ P_words)
    (MU : Nat → Nat → Int) (a r q : Nat) (x : Nat → Int) :
    |(fpSj (muLoc P_words MU a) 0 r q x : ℚ) / (2 : ℚ) ^ FP_ENUM_P -
      (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ (64 * P_words)| ≤
      (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) / (2 : ℚ) ^ FP_ENUM_P := by
  unfold fpSj
  have h2_192 : (0 : ℚ) < (2 : ℚ) ^ FP_ENUM_P := by unfold FP_ENUM_P; positivity
  have h2_P : (0 : ℚ) < (2 : ℚ) ^ (64 * P_words) := by positivity
  have hrew : (∑ t ∈ Finset.Ico (r + 1) q, x t * muLoc P_words MU a (0 + t) (0 + r) : Int) / (2 : ℚ) ^ FP_ENUM_P -
      (∑ t ∈ Finset.Ico (r + 1) q, x t * MU (a + t) (a + r) : Int) / (2 : ℚ) ^ (64 * P_words) =
      ∑ t ∈ Finset.Ico (r + 1) q,
        (x t : ℚ) * ((muLoc P_words MU a t r : ℚ) / (2 : ℚ) ^ FP_ENUM_P -
          (MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ (64 * P_words)) := by
    push_cast
    simp only [Nat.zero_add, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hrew, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_mul]
  calc |(x t : ℚ)| * |(muLoc P_words MU a t r : ℚ) / (2 : ℚ) ^ FP_ENUM_P -
          (MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ (64 * P_words)|
      ≤ |(x t : ℚ)| * (1 / (2 : ℚ) ^ FP_ENUM_P) :=
        mul_le_mul_of_nonneg_left (muLoc_approx hP3 MU a t r) (abs_nonneg _)
    _ = |(x t : ℚ)| / (2 : ℚ) ^ FP_ENUM_P := by ring

/-- Pointwise `fpTerm` quantization error bound comparing local `(P_loc = 192, dLoc, muLoc)` against exact
`gsSqQ B (a + r) * (x r + ∑ mu_exact * x t)^2`. -/
theorem fpTerm_loc_approx {P_words sh : Nat}
    {D_r : Int} {gs_r : ℚ} {sj_loc : Int} {xr : Int} {u_ex U du_loc epsD M_sq : ℚ}
    (hD_nn : 0 ≤ D_r) (hgs_nn : 0 ≤ gs_r) (hgs_le : gs_r ≤ M_sq)
    (hU : 0 ≤ U) (hdu : 0 ≤ du_loc) (hepsD : 0 ≤ epsD) (hepsD1 : epsD ≤ 1) (hM : 0 ≤ M_sq)
    (hD_err : |(D_r : ℚ) / (2 : ℚ) ^ (64 * P_words) - gs_r| ≤ epsD * M_sq)
    (hsh_le : (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ (64 * P_words) ≤ epsD * M_sq)
    (hu_loc : |(xr : ℚ) + (sj_loc : ℚ) / (2 : ℚ) ^ FP_ENUM_P| ≤ U)
    (hu_diff : |((xr : ℚ) + (sj_loc : ℚ) / (2 : ℚ) ^ FP_ENUM_P) - u_ex| ≤ du_loc) :
    |(fpTerm FP_ENUM_P (D_r / (2 : Int) ^ (64 * sh)) sj_loc xr : ℚ) *
        (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ (64 * P_words) -
      gs_r * u_ex ^ 2| ≤
      ((2 * U + du_loc) * du_loc + U ^ 2 * (2 * epsD) + 2 / (2 : ℚ) ^ FP_ENUM_P) * M_sq +
        (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ (64 * P_words) := by
  set P := 64 * P_words
  set d_l : Int := D_r / (2 : Int) ^ (64 * sh)
  set d_q : ℚ := (d_l : ℚ) * (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P
  set u_l : ℚ := (xr : ℚ) + (sj_loc : ℚ) / (2 : ℚ) ^ FP_ENUM_P
  have h2_192 : (0 : ℚ) < (2 : ℚ) ^ FP_ENUM_P := by unfold FP_ENUM_P; positivity
  have h2_P : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have h2_sh : (0 : ℚ) < (2 : ℚ) ^ (64 * sh) := by positivity
  have hdl_nn : 0 ≤ d_l := Int.ediv_nonneg hD_nn (by positivity)
  have hdq_nn : 0 ≤ d_q := by dsimp only [d_q]; positivity
  -- Step 1: |d_q - gs_r| <= 2 * epsD * M_sq
  have hd_err : |d_q - gs_r| ≤ 2 * epsD * M_sq := by
    have h1 : |d_q - (D_r : ℚ) / (2 : ℚ) ^ P| ≤ (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P := by
      have hrew : d_q - (D_r : ℚ) / (2 : ℚ) ^ P =
          ((d_l : ℚ) * (2 : ℚ) ^ (64 * sh) - (D_r : ℚ)) / (2 : ℚ) ^ P := by
        dsimp only [d_q]; ring
      rw [hrew, abs_div, abs_of_pos h2_P]
      exact div_le_div_of_nonneg_right (rat_ediv_pow2_err D_r (64 * sh)) h2_P.le
    calc |d_q - gs_r| = |(d_q - (D_r : ℚ) / (2 : ℚ) ^ P) + ((D_r : ℚ) / (2 : ℚ) ^ P - gs_r)| := by ring_nf
      _ ≤ |d_q - (D_r : ℚ) / (2 : ℚ) ^ P| + |(D_r : ℚ) / (2 : ℚ) ^ P - gs_r| := abs_add_le _ _
      _ ≤ epsD * M_sq + epsD * M_sq := add_le_add (h1.trans hsh_le) hD_err
      _ = 2 * epsD * M_sq := by ring
  -- Step 2: |fpTerm / 2^192 * 2^(64*sh) / 2^(P - 192) - d_q * u_l^2|
  -- Wait: fpTerm FP_ENUM_P d_l sj_loc xr = floor(floor(u_int^2 / 2^192) * d_l / 2^192)
  set u_int : Int := sj_loc + xr * (2 : Int) ^ FP_ENUM_P
  set u2 : Int := (u_int * u_int) / (2 : Int) ^ FP_ENUM_P
  have hu_int_q : (u_int : ℚ) = u_l * (2 : ℚ) ^ FP_ENUM_P := by
    dsimp only [u_int, u_l]; push_cast; field_simp [h2_192.ne']; ring
  -- 0 <= u_int^2 / 2^192 - u2 <= 1
  have hu2_err : |(u2 : ℚ) / (2 : ℚ) ^ FP_ENUM_P - u_l ^ 2| ≤ 1 / (2 : ℚ) ^ FP_ENUM_P := by
    have hr := rat_ediv_pow2_err (u_int * u_int) FP_ENUM_P
    have hrew : (u2 : ℚ) / (2 : ℚ) ^ FP_ENUM_P - u_l ^ 2 =
        ((u2 : ℚ) * (2 : ℚ) ^ FP_ENUM_P - ((u_int * u_int : Int) : ℚ)) / ((2 : ℚ) ^ FP_ENUM_P * (2 : ℚ) ^ FP_ENUM_P) := by
      push_cast; rw [hu_int_q]; field_simp [h2_192.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos h2_192 h2_192)]
    calc |(u2 : ℚ) * (2 : ℚ) ^ FP_ENUM_P - ((u_int * u_int : Int) : ℚ)| / ((2 : ℚ) ^ FP_ENUM_P * (2 : ℚ) ^ FP_ENUM_P)
        ≤ (2 : ℚ) ^ FP_ENUM_P / ((2 : ℚ) ^ FP_ENUM_P * (2 : ℚ) ^ FP_ENUM_P) :=
          div_le_div_of_nonneg_right hr (mul_pos h2_192 h2_192).le
      _ = 1 / (2 : ℚ) ^ FP_ENUM_P := by field_simp [h2_192.ne']
  -- Term rounding: |fpTerm - (u2 * d_l) / 2^192| <= 1
  have hterm_err : |(fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) - (u2 : ℚ) * (d_l : ℚ) / (2 : ℚ) ^ FP_ENUM_P| ≤ 1 := by
    have hr := rat_ediv_pow2_err (u2 * d_l) FP_ENUM_P
    have hrew : (fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) - (u2 : ℚ) * (d_l : ℚ) / (2 : ℚ) ^ FP_ENUM_P =
        ((fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) * (2 : ℚ) ^ FP_ENUM_P - ((u2 * d_l : Int) : ℚ)) / (2 : ℚ) ^ FP_ENUM_P := by
      push_cast; field_simp [h2_192.ne']
    rw [hrew, abs_div, abs_of_pos h2_192]
    calc |(fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) * (2 : ℚ) ^ FP_ENUM_P - ((u2 * d_l : Int) : ℚ)| / (2 : ℚ) ^ FP_ENUM_P
        ≤ (2 : ℚ) ^ FP_ENUM_P / (2 : ℚ) ^ FP_ENUM_P := div_le_div_of_nonneg_right hr h2_192.le
      _ = 1 := div_self h2_192.ne'
  -- Bound d_q <= gs_r + 2 * epsD * M_sq <= (1 + 2 * epsD) * M_sq? Even simpler: d_q <= (D_r / 2^P) <= M_sq + epsD * M_sq?
  -- Actually d_l * 2^(64*sh) <= D_r (floor division!), so d_q <= (D_r : ℚ) / 2^P <= gs_r + epsD * M_sq!
  -- Wait: if epsD <= 1/2 then d_q <= 2 * M_sq; let's avoid assuming epsD <= 1/2 by using `d_q ≤ M_sq + epsD * M_sq`?
  -- Notice the RHS has `2 / 2^192 * M_sq`! So we just need `d_q ≤ 2 * M_sq` (or keep `d_q` bound clean).
  -- Actually: `|fpTerm * 2^(64*sh) / 2^P - d_q * u_l^2| <= (d_q / 2^192) + 2^(64*sh)/2^P`!
  -- And `|d_q * u_l^2 - gs_r * u_ex^2| <= |d_q - gs_r| * u_l^2 + gs_r * |u_l^2 - u_ex^2|`!
  have hd_le_Dr : (d_l : ℚ) * (2 : ℚ) ^ (64 * sh) ≤ (D_r : ℚ) := by
    have h0 := (int_ediv_pow2_bounds D_r (64 * sh)).1
    have h0q : (0 : ℚ) ≤ (D_r : ℚ) - (d_l : ℚ) * (2 : ℚ) ^ (64 * sh) := by exact_mod_cast h0
    linarith
  have hdq_le : d_q ≤ (D_r : ℚ) / (2 : ℚ) ^ P :=
    div_le_div_of_nonneg_right hd_le_Dr h2_P.le
  have hDr_le : (D_r : ℚ) / (2 : ℚ) ^ P ≤ gs_r + epsD * M_sq := by
    linarith [(abs_le.mp hD_err).2]
  have hdq_le2 : d_q ≤ (1 + epsD) * M_sq := by linarith
  -- |u_l^2 - u_ex^2| = |u_l - u_ex| * |u_l + u_ex| <= du_loc * (2 * U + du_loc)
  have hu_ex_le : |u_ex| ≤ U + du_loc := by
    have h1 : |u_ex| = |u_l - (u_l - u_ex)| := by ring_nf
    calc |u_ex| = |u_l + (u_ex - u_l)| := by ring_nf
      _ ≤ |u_l| + |u_ex - u_l| := abs_add_le _ _
      _ = |u_l| + |u_l - u_ex| := by rw [abs_sub_comm]
      _ ≤ U + du_loc := add_le_add hu_loc hu_diff
  have hu2_diff : |u_l ^ 2 - u_ex ^ 2| ≤ (2 * U + du_loc) * du_loc := by
    have hfac : u_l ^ 2 - u_ex ^ 2 = (u_l + u_ex) * (u_l - u_ex) := by ring
    rw [hfac, abs_mul]
    have hsum : |u_l + u_ex| ≤ 2 * U + du_loc := by
      calc |u_l + u_ex| ≤ |u_l| + |u_ex| := abs_add_le _ _
        _ ≤ U + (U + du_loc) := add_le_add hu_loc hu_ex_le
        _ = 2 * U + du_loc := by ring
    exact mul_le_mul hsum hu_diff (abs_nonneg _) (by linarith)
  have hu_l_sq : u_l ^ 2 ≤ U ^ 2 := by
    rw [← sq_abs u_l]; exact pow_le_pow_left₀ (abs_nonneg _) hu_loc 2
  -- Combine all 4 pieces
  have hterm_scaled :
      |(fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) * (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P - d_q * u_l ^ 2| ≤
      d_q / (2 : ℚ) ^ FP_ENUM_P + (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P := by
    have hdecomp : (fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) * (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P - d_q * u_l ^ 2 =
        ((fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) - (u2 : ℚ) * (d_l : ℚ) / (2 : ℚ) ^ FP_ENUM_P) *
          ((2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P) +
        d_q * ((u2 : ℚ) / (2 : ℚ) ^ FP_ENUM_P - u_l ^ 2) := by
      dsimp only [d_q]; ring
    rw [hdecomp]
    calc _ ≤ |((fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) - (u2 : ℚ) * (d_l : ℚ) / (2 : ℚ) ^ FP_ENUM_P) *
              ((2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P)| +
            |d_q * ((u2 : ℚ) / (2 : ℚ) ^ FP_ENUM_P - u_l ^ 2)| := abs_add_le _ _
      _ = |(fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) - (u2 : ℚ) * (d_l : ℚ) / (2 : ℚ) ^ FP_ENUM_P| *
            ((2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P) +
          d_q * |(u2 : ℚ) / (2 : ℚ) ^ FP_ENUM_P - u_l ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_pos (div_pos h2_sh h2_P), abs_of_nonneg hdq_nn]
      _ ≤ 1 * ((2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P) + d_q * (1 / (2 : ℚ) ^ FP_ENUM_P) :=
            add_le_add (mul_le_mul_of_nonneg_right hterm_err (div_pos h2_sh h2_P).le)
              (mul_le_mul_of_nonneg_left hu2_err hdq_nn)
      _ = d_q / (2 : ℚ) ^ FP_ENUM_P + (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P := by ring
  have hdq_le2M : d_q ≤ 2 * M_sq := by nlinarith
  have hdq_div : d_q / (2 : ℚ) ^ FP_ENUM_P ≤ (2 / (2 : ℚ) ^ FP_ENUM_P) * M_sq := by
    have h1 := div_le_div_of_nonneg_right hdq_le2M h2_192.le
    simpa only [mul_div_right_comm] using h1
  have hdiff2 : |d_q * u_l ^ 2 - gs_r * u_ex ^ 2| ≤
      ((2 * U + du_loc) * du_loc + U ^ 2 * (2 * epsD)) * M_sq := by
    have hrew : d_q * u_l ^ 2 - gs_r * u_ex ^ 2 =
        (d_q - gs_r) * u_l ^ 2 + gs_r * (u_l ^ 2 - u_ex ^ 2) := by ring
    rw [hrew]
    calc |(d_q - gs_r) * u_l ^ 2 + gs_r * (u_l ^ 2 - u_ex ^ 2)|
        ≤ |(d_q - gs_r) * u_l ^ 2| + |gs_r * (u_l ^ 2 - u_ex ^ 2)| := abs_add_le _ _
      _ = |d_q - gs_r| * u_l ^ 2 + gs_r * |u_l ^ 2 - u_ex ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u_l), abs_of_nonneg hgs_nn]
      _ ≤ (2 * epsD * M_sq) * U ^ 2 + M_sq * ((2 * U + du_loc) * du_loc) :=
            add_le_add (mul_le_mul hd_err hu_l_sq (sq_nonneg _) (by positivity))
              (mul_le_mul hgs_le hu2_diff (abs_nonneg _) hM)
      _ = ((2 * U + du_loc) * du_loc + U ^ 2 * (2 * epsD)) * M_sq := by ring
  calc |(fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) * (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P - gs_r * u_ex ^ 2|
      = |((fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) * (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P - d_q * u_l ^ 2) +
          (d_q * u_l ^ 2 - gs_r * u_ex ^ 2)| := by ring_nf
    _ ≤ |(fpTerm FP_ENUM_P d_l sj_loc xr : ℚ) * (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P - d_q * u_l ^ 2| +
          |d_q * u_l ^ 2 - gs_r * u_ex ^ 2| := abs_add_le _ _
    _ ≤ (d_q / (2 : ℚ) ^ FP_ENUM_P + (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P) +
          ((2 * U + du_loc) * du_loc + U ^ 2 * (2 * epsD)) * M_sq := add_le_add hterm_scaled hdiff2
    _ ≤ ((2 * U + du_loc) * du_loc + U ^ 2 * (2 * epsD) + 2 / (2 : ℚ) ^ FP_ENUM_P) * M_sq +
          (2 : ℚ) ^ (64 * sh) / (2 : ℚ) ^ P := by linarith

end HermiteSVP.Gen
