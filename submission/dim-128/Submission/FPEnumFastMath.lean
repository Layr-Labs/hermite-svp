import Submission.FPEnumMath

/-!
# Fast Top-Word Radius Mathematics (`FPEnumFastMath`)

Exact functional specification and soundness/tightness proofs for `en128_iv_fast`:
- Unifies all 4 normalized shifts of the top nonzero 64-bit limb of `D_r` into a single
  bit-shift `K = 64 * w + 16 * caseIdx - 16`.
- Proves `fp_interval_sound_fast`: `fpTerm P D_r sj xr < rem → fpLoFast ≤ xr ≤ fpHiFast`.
- Proves `fpRad64Fast_real_le`: when `0 < rem < 2^14 * D_r` and `2^64 ≤ D_r`,
  `(fpRad64Fast rem D_r : ℝ) / 2^64 ≤ √(rem / D_r) + 1/100`.
- Proves `fp_card_Icc_le_pass_add_three_fast`: `(Finset.Icc loFast hiFast).card ≤ S_pass.card + 3`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 800000

namespace HermiteSVP.Gen

open scoped BigOperators Classical

/-! ## Section 1: Unified Fast Top-Word Radius Definitions -/

/-- Top nonzero 64-bit limb index `w` of positive integer `D_r` (`2^(64*w) ≤ D_r < 2^(64*(w+1))`). -/
def fpTopLimb (D_r : Int) : Nat := Nat.log 2 D_r.toNat / 64

/-- 4-case sub-limb normalization index (`0, 1, 2, 3`) of `Dw = D_r / 2^(64*w)`. -/
def fpNormCase (D_r : Int) : Nat :=
  let Dw := D_r.toNat / 2 ^ (64 * fpTopLimb D_r)
  if 2 ^ 48 ≤ Dw then 3
  else if 2 ^ 32 ≤ Dw then 2
  else if 2 ^ 16 ≤ Dw then 1
  else 0

/-- Unified bit-shift `K = 64 * w + 16 * caseIdx - 16`. -/
def fpNormShift (D_r : Int) : Nat :=
  64 * fpTopLimb D_r + 16 * fpNormCase D_r - 16

def fpDLoFast (D_r : Int) : Nat := D_r.toNat / 2 ^ fpNormShift D_r
def fpRHiFast (rem D_r : Int) : Nat := rem.toNat / 2 ^ fpNormShift D_r + 1
def fpQ16Fast (rem D_r : Int) : Nat := (fpRHiFast rem D_r * 2 ^ 16) / fpDLoFast D_r + 1
def fpQ32Fast (rem D_r : Int) : Nat := fpQ16Fast rem D_r * 2 ^ 16
def fpRad16Fast (rem D_r : Int) : Nat := Nat.sqrt (fpQ32Fast rem D_r) + 1
def fpRad64Fast (rem D_r : Int) : Int := (fpRad16Fast rem D_r : Int) * (2 : Int) ^ 48

def fpLoFast (P : Nat) (D_r rem sj : Int) : Int :=
  (-fpSj64 P sj - fpRad64Fast rem D_r - 1) / (2 : Int) ^ 64

def fpHiFast (P : Nat) (D_r rem sj : Int) : Int :=
  (-fpSj64 P sj + fpRad64Fast rem D_r) / (2 : Int) ^ 64

theorem fpLoFast_le_fpHiFast {P : Nat} {D_r rem sj : Int} :
    fpLoFast P D_r rem sj ≤ fpHiFast P D_r rem sj := by
  unfold fpLoFast fpHiFast fpRad64Fast fpRad16Fast
  have hrad : (0 : Int) < ((Nat.sqrt (fpQ32Fast rem D_r) + 1 : Nat) : Int) * (2 : Int) ^ 48 := by positivity
  exact Int.ediv_le_ediv (by positivity) (by omega)

/-! ## Section 2: Top-Limb & Normalization Bounds -/

theorem fpTopLimb_spec {D_r : Int} (hD_ge : (2 : Int) ^ 64 ≤ D_r) :
    let w := fpTopLimb D_r
    1 ≤ w ∧ 2 ^ (64 * w) ≤ D_r.toNat ∧ D_r.toNat < 2 ^ (64 * (w + 1)) := by
  have hDn_ge : 2 ^ 64 ≤ D_r.toNat := by omega
  have hDn_ne : D_r.toNat ≠ 0 := by omega
  have hlog_ge : 64 ≤ Nat.log 2 D_r.toNat :=
    (Nat.le_log_iff_pow_le (by decide) hDn_ne).mpr hDn_ge
  have hw1 : 1 ≤ fpTopLimb D_r := by unfold fpTopLimb; omega
  have hlo_exp : 64 * fpTopLimb D_r ≤ Nat.log 2 D_r.toNat := by unfold fpTopLimb; omega
  have hhi_exp : Nat.log 2 D_r.toNat < 64 * (fpTopLimb D_r + 1) := by unfold fpTopLimb; omega
  refine ⟨hw1, ?_, ?_⟩
  · exact le_trans (Nat.pow_le_pow_right (by decide) hlo_exp) (Nat.pow_log_le_self 2 hDn_ne)
  · exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) D_r.toNat)
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem fpTopLimb_lt {D_r : Int} {L : Nat} (hD_ge : (2 : Int) ^ 64 ≤ D_r)
    (hD_lt : D_r < (2 : Int) ^ (64 * (L - 1))) :
    fpTopLimb D_r ≤ L - 2 := by
  have hspec := fpTopLimb_spec hD_ge
  have hDn_lt : D_r.toNat < 2 ^ (64 * (L - 1)) := by
    have h1 : (D_r.toNat : Int) = D_r := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (h1.symm ▸ hD_lt)
  by_contra hgt
  have hge : 64 * (L - 1) ≤ 64 * fpTopLimb D_r := by omega
  have hpow : 2 ^ (64 * (L - 1)) ≤ 2 ^ (64 * fpTopLimb D_r) := Nat.pow_le_pow_right (by decide) hge
  omega

theorem fpDLoFast_bounds {D_r : Int} (hD_ge : (2 : Int) ^ 64 ≤ D_r) :
    2 ^ 16 ≤ fpDLoFast D_r ∧ fpDLoFast D_r < 2 ^ 32 := by
  have hspec := fpTopLimb_spec hD_ge
  set w := fpTopLimb D_r
  set Dw := D_r.toNat / 2 ^ (64 * w)
  have hDw_pos : 1 ≤ Dw := Nat.div_pos hspec.2.1 (by positivity)
  have hDw_lt : Dw < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2 ^ (64 * (w + 1)) = 2 ^ 64 * 2 ^ (64 * w) := by rw [← Nat.pow_add]; congr 1; ring
    linarith [hspec.2.2]
  have hw1 : 1 ≤ w := hspec.1
  unfold fpDLoFast fpNormShift fpNormCase
  change 2 ^ 16 ≤ D_r.toNat / 2 ^ (64 * w + 16 * (if 2 ^ 48 ≤ Dw then 3 else if 2 ^ 32 ≤ Dw then 2 else if 2 ^ 16 ≤ Dw then 1 else 0) - 16) ∧
    D_r.toNat / 2 ^ (64 * w + 16 * (if 2 ^ 48 ≤ Dw then 3 else if 2 ^ 32 ≤ Dw then 2 else if 2 ^ 16 ≤ Dw then 1 else 0) - 16) < 2 ^ 32
  split_ifs with h48 h32 h16
  · have hexp : 64 * w + 16 * 3 - 16 = 64 * w + 32 := by omega
    rw [hexp, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    exact ⟨(Nat.le_div_iff_mul_le (by decide)).mpr (by omega), (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
  · have hexp : 64 * w + 16 * 2 - 16 = 64 * w + 16 := by omega
    rw [hexp, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    exact ⟨(Nat.le_div_iff_mul_le (by decide)).mpr (by omega), (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
  · have hexp : 64 * w + 16 * 1 - 16 = 64 * w := by omega
    rw [hexp]
    exact ⟨h16, by omega⟩
  · have hexp : 64 * w + 16 * 0 - 16 = 64 * w - 16 := by omega
    rw [hexp]
    have hsplit : 2 ^ (64 * w) = 2 ^ (64 * w - 16) * 2 ^ 16 := by rw [← Nat.pow_add]; congr 1; omega
    have hge1 : 2 ^ 16 ≤ D_r.toNat / 2 ^ (64 * w - 16) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]; rw [mul_comm, ← hsplit]; exact hspec.2.1
    have hlt1 : D_r.toNat / 2 ^ (64 * w - 16) < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have hDn_lt : D_r.toNat < 2 ^ 16 * 2 ^ (64 * w) := by
        have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (64 * w))).mp (by omega : Dw < 2 ^ 16)
        exact this
      have hpow : 2 ^ 32 * 2 ^ (64 * w - 16) = 2 ^ 16 * 2 ^ (64 * w) := by
        rw [hsplit]; ring
      linarith
    exact ⟨hge1, hlt1⟩

theorem fpFast_range_bounds {rem D_r : Int}
    (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hrem_pos : 0 < rem) (hrem_lt : rem < 2 ^ 14 * D_r) :
    fpRHiFast rem D_r ≤ 2 ^ 46 ∧ fpQ16Fast rem D_r < 2 ^ 31 ∧
    fpQ32Fast rem D_r < 2 ^ 47 ∧ fpRad16Fast rem D_r ≤ 2 ^ 24 ∧
    fpRad64Fast rem D_r < 2 ^ 73 := by
  have hd := fpDLoFast_bounds hD_ge
  set K := fpNormShift D_r
  have h2K_pos : 0 < 2 ^ K := by positivity
  have hD_lt_mul : D_r.toNat < (fpDLoFast D_r + 1) * 2 ^ K := by
    have := Nat.div_add_mod D_r.toNat (2 ^ K)
    have := Nat.mod_lt D_r.toNat h2K_pos
    unfold fpDLoFast; nlinarith
  have hD_le_mul : fpDLoFast D_r * 2 ^ K ≤ D_r.toNat := by
    rw [mul_comm]; exact Nat.mul_div_le _ _
  have hrem_nat_lt : rem.toNat < 2 ^ 14 * D_r.toNat := by omega
  have hrhi_le : fpRHiFast rem D_r ≤ 2 ^ 46 := by
    have h1 : rem.toNat < 2 ^ 14 * (2 ^ 32 * 2 ^ K) := by
      have : D_r.toNat < 2 ^ 32 * 2 ^ K := lt_of_lt_of_le hD_lt_mul (Nat.mul_le_mul_right _ hd.2)
      nlinarith
    have h2 : rem.toNat / 2 ^ K < 2 ^ 46 := by
      rw [Nat.div_lt_iff_lt_mul h2K_pos]; nlinarith
    unfold fpRHiFast; dsimp only [K] at h2; omega
  have hq16_lt : fpQ16Fast rem D_r < 2 ^ 31 := by
    have hrem_div : rem.toNat / 2 ^ K < 2 ^ 14 * (fpDLoFast D_r + 1) := by
      rw [Nat.div_lt_iff_lt_mul h2K_pos]; nlinarith
    have hrhi_le' : fpRHiFast rem D_r ≤ 2 ^ 14 * (fpDLoFast D_r + 1) := by unfold fpRHiFast; dsimp only [K] at hrem_div; omega
    have hdiv_lt : (fpRHiFast rem D_r * 2 ^ 16) / fpDLoFast D_r < 2 ^ 31 - 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hmul : fpRHiFast rem D_r * 2 ^ 16 ≤ 2 ^ 30 * (fpDLoFast D_r + 1) := by omega
      have hd1 := hd.1
      omega
    unfold fpQ16Fast; omega
  have hq32_lt : fpQ32Fast rem D_r < 2 ^ 47 := by
    unfold fpQ32Fast; omega
  have hrad16_le : fpRad16Fast rem D_r ≤ 2 ^ 24 := by
    unfold fpRad16Fast
    have hsq : Nat.sqrt (fpQ32Fast rem D_r) < 2 ^ 24 := by
      rw [Nat.sqrt_lt]; omega
    omega
  have hrad64_lt : fpRad64Fast rem D_r < 2 ^ 73 := by
    unfold fpRad64Fast
    have h1 : (fpRad16Fast rem D_r : Int) ≤ 2 ^ 24 := by exact_mod_cast hrad16_le
    nlinarith
  exact ⟨hrhi_le, hq16_lt, hq32_lt, hrad16_le, hrad64_lt⟩

/-! ## Section 3: Exact Soundness & Tightness (`fp_interval_sound_fast`, `fp_card_Icc_le_pass_add_three_fast`) -/

/-- Exact integer soundness: `fpRad64Fast^2 * D_r > rem * 2^128 + D_r`! -/
theorem fpRad64Fast_sq_gt {rem D_r : Int} (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hrem_pos : 0 < rem) :
    rem * (2 : Int) ^ 128 + D_r < fpRad64Fast rem D_r * fpRad64Fast rem D_r * D_r := by
  have hd := fpDLoFast_bounds hD_ge
  set K := fpNormShift D_r
  have h2K_pos : 0 < 2 ^ K := by positivity
  have hD_le : fpDLoFast D_r * 2 ^ K ≤ D_r.toNat := by rw [mul_comm]; exact Nat.mul_div_le _ _
  have hr_gt : rem.toNat < fpRHiFast rem D_r * 2 ^ K := by
    have hdm := Nat.div_add_mod rem.toNat (2 ^ K)
    have hml := Nat.mod_lt rem.toNat h2K_pos
    unfold fpRHiFast; nlinarith
  have hq16_gt : fpRHiFast rem D_r * 2 ^ 16 < fpQ16Fast rem D_r * fpDLoFast D_r := by
    have hdm := Nat.div_add_mod (fpRHiFast rem D_r * 2 ^ 16) (fpDLoFast D_r)
    have hml := Nat.mod_lt (fpRHiFast rem D_r * 2 ^ 16) (by omega : 0 < fpDLoFast D_r)
    unfold fpQ16Fast; nlinarith
  have hrem_q16 : rem.toNat * 2 ^ 16 < fpQ16Fast rem D_r * D_r.toNat := by
    have h1 : rem.toNat * 2 ^ 16 < (fpRHiFast rem D_r * 2 ^ 16) * 2 ^ K := by nlinarith
    have h2 : (fpRHiFast rem D_r * 2 ^ 16) * 2 ^ K < (fpQ16Fast rem D_r * fpDLoFast D_r) * 2 ^ K :=
      Nat.mul_lt_mul_of_pos_right hq16_gt h2K_pos
    have h3 : (fpQ16Fast rem D_r * fpDLoFast D_r) * 2 ^ K ≤ fpQ16Fast rem D_r * D_r.toNat := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hD_le
    exact lt_of_lt_of_le (lt_trans h1 h2) h3
  have hrad_sq : fpQ32Fast rem D_r + 1 ≤ fpRad16Fast rem D_r * fpRad16Fast rem D_r := by
    unfold fpRad16Fast
    have := Nat.lt_succ_sqrt (fpQ32Fast rem D_r)
    simpa [Nat.succ_eq_add_one, Nat.pow_two] using Nat.succ_le_of_lt this
  have hrem_I : (rem.toNat : Int) = rem := Int.toNat_of_nonneg hrem_pos.le
  have hD_I : (D_r.toNat : Int) = D_r := Int.toNat_of_nonneg (by omega)
  have h1_I : rem * (2 : Int) ^ 16 < (fpQ16Fast rem D_r : Int) * D_r := by
    rw [← hrem_I, ← hD_I]; exact_mod_cast hrem_q16
  have h2_I : (fpQ32Fast rem D_r : Int) + 1 ≤ (fpRad16Fast rem D_r : Int) * (fpRad16Fast rem D_r : Int) := by
    exact_mod_cast hrad_sq
  have hq32_I : (fpQ32Fast rem D_r : Int) = (fpQ16Fast rem D_r : Int) * (2 : Int) ^ 16 := by
    unfold fpQ32Fast; push_cast; rfl
  have hD_pos : 0 < D_r := by omega
  have h3_I : rem * (2 : Int) ^ 128 + D_r < ((fpQ32Fast rem D_r : Int) + 1) * (2 : Int) ^ 96 * D_r := by
    rw [hq32_I]
    have hmul : rem * (2 : Int) ^ 128 < (fpQ16Fast rem D_r : Int) * (2 : Int) ^ 112 * D_r := by
      have := mul_lt_mul_of_pos_right h1_I (by positivity : (0 : Int) < (2 : Int) ^ 112)
      linarith
    have h96 : D_r < (2 : Int) ^ 96 * D_r := by nlinarith
    linarith
  have h4_I : ((fpQ32Fast rem D_r : Int) + 1) * (2 : Int) ^ 96 * D_r ≤
      fpRad64Fast rem D_r * fpRad64Fast rem D_r * D_r := by
    unfold fpRad64Fast
    have h96_eq : ((fpRad16Fast rem D_r : Int) * (2 : Int) ^ 48) * ((fpRad16Fast rem D_r : Int) * (2 : Int) ^ 48) =
        ((fpRad16Fast rem D_r : Int) * (fpRad16Fast rem D_r : Int)) * (2 : Int) ^ 96 := by ring
    rw [h96_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_I (by positivity)) hD_pos.le
  linarith

/-- Soundness of `[fpLoFast, fpHiFast]`: every `xr` with `fpTerm < rem` lies in `[fpLoFast, fpHiFast]`! -/
theorem fp_interval_sound_fast {P : Nat} {D_r rem sj xr : Int}
    (hP : 128 ≤ P) (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hrem : 0 < rem)
    (hlt : fpTerm P D_r sj xr < rem) :
    fpLoFast P D_r rem sj ≤ xr ∧ xr ≤ fpHiFast P D_r rem sj := by
  have hD : 0 < D_r := by omega
  have h2P : (0 : Int) < (2 : Int) ^ P := by positivity
  have h264 : (0 : Int) < (2 : Int) ^ 64 := by positivity
  have h2Pm64 : (0 : Int) < (2 : Int) ^ (P - 64) := by positivity
  have h2P_split : (2 : Int) ^ P = (2 : Int) ^ 64 * (2 : Int) ^ (P - 64) := by
    rw [← pow_add, show 64 + (P - 64) = P by omega]
  let u : Int := sj + xr * (2 : Int) ^ P
  let u2 : Int := (u * u) / (2 : Int) ^ P
  have hu2D_lt : u2 * D_r < rem * (2 : Int) ^ P := by
    have hmod := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ P)
    have hrem_lt_P : (u2 * D_r) % (2 : Int) ^ P < (2 : Int) ^ P := Int.emod_lt_of_pos _ h2P
    have hterm_eq : (u2 * D_r) / (2 : Int) ^ P + 1 ≤ rem := by
      have : (u2 * D_r) / (2 : Int) ^ P < rem := by simpa [fpTerm, u2, u] using hlt
      omega
    nlinarith
  have huu_lt : u * u < (u2 + 1) * (2 : Int) ^ P := by
    have hmod := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ P)
    have hrem_lt : (u * u) % (2 : Int) ^ P < (2 : Int) ^ P := Int.emod_lt_of_pos _ h2P
    dsimp only [u2] at hmod ⊢; nlinarith
  have huuD_lt : u * u * D_r < rem * (2 : Int) ^ (2 * P) + D_r * (2 : Int) ^ P := by
    have h1 : u * u * D_r < (u2 + 1) * (2 : Int) ^ P * D_r := mul_lt_mul_of_pos_right huu_lt hD
    have h2 : (u2 + 1) * (2 : Int) ^ P * D_r = (u2 * D_r) * (2 : Int) ^ P + D_r * (2 : Int) ^ P := by ring
    have h3 : (u2 * D_r) * (2 : Int) ^ P < (rem * (2 : Int) ^ P) * (2 : Int) ^ P := mul_lt_mul_of_pos_right hu2D_lt h2P
    have h4 : (rem * (2 : Int) ^ P) * (2 : Int) ^ P = rem * (2 : Int) ^ (2 * P) := by
      rw [mul_assoc, ← pow_add, show P + P = 2 * P by omega]
    linarith
  have hpow_ge : (2 : Int) ^ P ≤ (2 : Int) ^ (2 * P - 128) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_eq1 : (2 : Int) ^ 128 * (2 : Int) ^ (2 * P - 128) = (2 : Int) ^ (2 * P) := by
    rw [← pow_add, show 128 + (2 * P - 128) = 2 * P by omega]
  have hpow_eq2 : (2 : Int) ^ (P - 64) * (2 : Int) ^ (P - 64) = (2 : Int) ^ (2 * P - 128) := by
    rw [← pow_add, show (P - 64) + (P - 64) = 2 * P - 128 by omega]
  have hrad_sq := fpRad64Fast_sq_gt hD_ge hrem
  have h2m_pos : (0 : Int) < (2 : Int) ^ (2 * P - 128) := by positivity
  have hrad_D_gt : u * u * D_r < (fpRad64Fast rem D_r * (2 : Int) ^ (P - 64)) * (fpRad64Fast rem D_r * (2 : Int) ^ (P - 64)) * D_r := by
    have hA : rem * (2 : Int) ^ (2 * P) + D_r * (2 : Int) ^ P ≤ (rem * (2 : Int) ^ 128 + D_r) * (2 : Int) ^ (2 * P - 128) := by
      rw [add_mul, mul_assoc, hpow_eq1]; nlinarith
    have hB : (rem * (2 : Int) ^ 128 + D_r) * (2 : Int) ^ (2 * P - 128) <
        (fpRad64Fast rem D_r * fpRad64Fast rem D_r * D_r) * (2 : Int) ^ (2 * P - 128) :=
      mul_lt_mul_of_pos_right hrad_sq h2m_pos
    have hC : (fpRad64Fast rem D_r * fpRad64Fast rem D_r * D_r) * (2 : Int) ^ (2 * P - 128) =
        (fpRad64Fast rem D_r * (2 : Int) ^ (P - 64)) * (fpRad64Fast rem D_r * (2 : Int) ^ (P - 64)) * D_r := by
      rw [← hpow_eq2]; ring
    linarith
  have hu_sq_lt : u * u < (fpRad64Fast rem D_r * (2 : Int) ^ (P - 64)) * (fpRad64Fast rem D_r * (2 : Int) ^ (P - 64)) :=
    lt_of_mul_lt_mul_right hrad_D_gt hD.le
  have hrad_pos : 0 < fpRad64Fast rem D_r * (2 : Int) ^ (P - 64) := by
    have : 0 < fpRad64Fast rem D_r := by unfold fpRad64Fast fpRad16Fast; positivity
    positivity
  have hu_lt : u < fpRad64Fast rem D_r * (2 : Int) ^ (P - 64) := by nlinarith
  have hu_gt : -(fpRad64Fast rem D_r * (2 : Int) ^ (P - 64)) < u := by nlinarith
  have hsj_mod := Int.mul_ediv_add_emod sj ((2 : Int) ^ (P - 64))
  have hrsj_nn : 0 ≤ sj % (2 : Int) ^ (P - 64) := Int.emod_nonneg _ h2Pm64.ne'
  have hrsj_lt : sj % (2 : Int) ^ (P - 64) < (2 : Int) ^ (P - 64) := Int.emod_lt_of_pos _ h2Pm64
  have hu_eq : u = (fpSj64 P sj + xr * (2 : Int) ^ 64) * (2 : Int) ^ (P - 64) + sj % (2 : Int) ^ (P - 64) := by
    dsimp only [u, fpSj64]; rw [h2P_split]; linarith [hsj_mod]
  set M64 : Int := (2 : Int) ^ 64 with hM64_def
  constructor
  · have h1 : -(fpRad64Fast rem D_r) * (2 : Int) ^ (P - 64) < (fpSj64 P sj + xr * M64 + 1) * (2 : Int) ^ (P - 64) := by linarith
    have h2 : -(fpRad64Fast rem D_r) < fpSj64 P sj + xr * M64 + 1 := lt_of_mul_lt_mul_right h1 h2Pm64.le
    have h3 : -fpSj64 P sj - fpRad64Fast rem D_r - 1 < xr * M64 := by linarith
    unfold fpLoFast; rw [← hM64_def]
    have hdiv_le : (-fpSj64 P sj - fpRad64Fast rem D_r - 1) / M64 * M64 ≤ -fpSj64 P sj - fpRad64Fast rem D_r - 1 := by
      have hm := Int.mul_ediv_add_emod (-fpSj64 P sj - fpRad64Fast rem D_r - 1) M64
      have hnn := Int.emod_nonneg (-fpSj64 P sj - fpRad64Fast rem D_r - 1) h264.ne'
      have hcomm : M64 * ((-fpSj64 P sj - fpRad64Fast rem D_r - 1) / M64) =
          (-fpSj64 P sj - fpRad64Fast rem D_r - 1) / M64 * M64 := mul_comm _ _
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right (lt_of_le_of_lt hdiv_le h3) h264.le)
  · have h1 : (fpSj64 P sj + xr * M64) * (2 : Int) ^ (P - 64) < fpRad64Fast rem D_r * (2 : Int) ^ (P - 64) := by linarith
    have h2 : fpSj64 P sj + xr * M64 < fpRad64Fast rem D_r := lt_of_mul_lt_mul_right h1 h2Pm64.le
    have h3 : xr * M64 ≤ -fpSj64 P sj + fpRad64Fast rem D_r := by linarith
    unfold fpHiFast; rw [← hM64_def]
    have hmod := Int.mul_ediv_add_emod (-fpSj64 P sj + fpRad64Fast rem D_r) M64
    have hlt_m := Int.emod_lt_of_pos (-fpSj64 P sj + fpRad64Fast rem D_r) h264
    have hadd : M64 * ((-fpSj64 P sj + fpRad64Fast rem D_r) / M64) + M64 =
        ((-fpSj64 P sj + fpRad64Fast rem D_r) / M64 + 1) * M64 := by ring
    have hlt_x : xr < (-fpSj64 P sj + fpRad64Fast rem D_r) / M64 + 1 :=
      lt_of_mul_lt_mul_right (by linarith) h264.le
    omega

/-- Real tightness bound: `(fpRad64Fast rem D_r : ℝ) / 2^64 ≤ √(rem / D_r) + 1/100` whenever `rem < 2^14 * D_r`! -/
theorem fpRad64Fast_real_le {rem D_r : Int}
    (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hrem_pos : 0 < rem) (hrem_lt : rem < 2 ^ 14 * D_r) :
    (fpRad64Fast rem D_r : ℝ) / (2 : ℝ) ^ 64 ≤ Real.sqrt ((rem : ℝ) / (D_r : ℝ)) + 1 / 100 := by
  have hd := fpDLoFast_bounds hD_ge
  have hDR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast (by omega : 0 < D_r)
  have hremR : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast hrem_pos
  set K := fpNormShift D_r
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hD_lt : (D_r : ℝ) < ((fpDLoFast D_r : ℝ) + 1) * (2 : ℝ) ^ K := by
    have hnat : D_r.toNat < (fpDLoFast D_r + 1) * 2 ^ K := by
      have := Nat.div_add_mod D_r.toNat (2 ^ K)
      have := Nat.mod_lt D_r.toNat (by positivity : 0 < 2 ^ K)
      unfold fpDLoFast; nlinarith
    have h1 : (D_r.toNat : ℝ) < (((fpDLoFast D_r + 1) * 2 ^ K : Nat) : ℝ) := by exact_mod_cast hnat
    have hDI : (D_r.toNat : Int) = D_r := Int.toNat_of_nonneg (by omega)
    have hDR' : (D_r.toNat : ℝ) = (D_r : ℝ) := by exact_mod_cast hDI
    push_cast at h1; linarith
  have hrhi_le : ((fpRHiFast rem D_r : ℝ) - 1) * (2 : ℝ) ^ K ≤ (rem : ℝ) := by
    have hnat : (rem.toNat / 2 ^ K) * 2 ^ K ≤ rem.toNat := by rw [mul_comm]; exact Nat.mul_div_le _ _
    have h1 : (((rem.toNat / 2 ^ K) * 2 ^ K : Nat) : ℝ) ≤ (rem.toNat : ℝ) := by exact_mod_cast hnat
    have hremI : (rem.toNat : Int) = rem := Int.toNat_of_nonneg hrem_pos.le
    have hremR' : (rem.toNat : ℝ) = (rem : ℝ) := by exact_mod_cast hremI
    have hr_cast : (fpRHiFast rem D_r : ℝ) = (rem.toNat / 2 ^ K : Nat) + 1 := by unfold fpRHiFast; dsimp only [K]; push_cast; rfl
    push_cast at h1; rw [hr_cast, add_sub_cancel_right]; linarith
  have hd_geR : (2 : ℝ) ^ 16 ≤ (fpDLoFast D_r : ℝ) := by exact_mod_cast hd.1
  have hratio_le : (fpRHiFast rem D_r : ℝ) / (fpDLoFast D_r : ℝ) ≤
      ((rem : ℝ) / (D_r : ℝ)) * (1 + 1 / (2 : ℝ) ^ 16) + 1 / (2 : ℝ) ^ 16 := by
    have h1 : (fpRHiFast rem D_r : ℝ) * (2 : ℝ) ^ K ≤ (rem : ℝ) + (2 : ℝ) ^ K := by linarith
    have h2 : (D_r : ℝ) / ((fpDLoFast D_r : ℝ) * (2 : ℝ) ^ K) ≤ 1 + 1 / (2 : ℝ) ^ 16 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 + 1 / (2 : ℝ) ^ 16) * ((fpDLoFast D_r : ℝ) * (2 : ℝ) ^ K) =
          (fpDLoFast D_r : ℝ) * (2 : ℝ) ^ K + ((fpDLoFast D_r : ℝ) / (2 : ℝ) ^ 16) * (2 : ℝ) ^ K := by ring
      have hge1 : (1 : ℝ) ≤ (fpDLoFast D_r : ℝ) / (2 : ℝ) ^ 16 := by rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith
    have h3 : (fpRHiFast rem D_r : ℝ) / (fpDLoFast D_r : ℝ) =
        ((fpRHiFast rem D_r : ℝ) * (2 : ℝ) ^ K) / ((fpDLoFast D_r : ℝ) * (2 : ℝ) ^ K) := by
      field_simp [h2K_pos.ne']
    rw [h3]
    have h4 : ((fpRHiFast rem D_r : ℝ) * (2 : ℝ) ^ K) / ((fpDLoFast D_r : ℝ) * (2 : ℝ) ^ K) ≤
        ((rem : ℝ) + (2 : ℝ) ^ K) / ((fpDLoFast D_r : ℝ) * (2 : ℝ) ^ K) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h5 : ((rem : ℝ) + (2 : ℝ) ^ K) / ((fpDLoFast D_r : ℝ) * (2 : ℝ) ^ K) =
        ((rem : ℝ) / (D_r : ℝ)) * ((D_r : ℝ) / ((fpDLoFast D_r : ℝ) * (2 : ℝ) ^ K)) + 1 / (fpDLoFast D_r : ℝ) := by
      field_simp [hDR.ne', h2K_pos.ne']
    have h6 : 1 / (fpDLoFast D_r : ℝ) ≤ 1 / (2 : ℝ) ^ 16 := one_div_le_one_div_of_le (by positivity) hd_geR
    have h7 : ((rem : ℝ) / (D_r : ℝ)) * ((D_r : ℝ) / ((fpDLoFast D_r : ℝ) * (2 : ℝ) ^ K)) ≤
        ((rem : ℝ) / (D_r : ℝ)) * (1 + 1 / (2 : ℝ) ^ 16) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hq16_le : (fpQ16Fast rem D_r : ℝ) ≤ ((rem : ℝ) / (D_r : ℝ)) * ((2 : ℝ) ^ 16 + 1) + 2 := by
    have hdiv_le : ((fpRHiFast rem D_r * 2 ^ 16) / fpDLoFast D_r : Nat) * (fpDLoFast D_r : ℝ) ≤
        (fpRHiFast rem D_r : ℝ) * (2 : ℝ) ^ 16 := by
      have hnat : ((fpRHiFast rem D_r * 2 ^ 16) / fpDLoFast D_r) * fpDLoFast D_r ≤ fpRHiFast rem D_r * 2 ^ 16 := by
        rw [mul_comm]; exact Nat.mul_div_le _ _
      exact_mod_cast hnat
    have hdiv_R : (((fpRHiFast rem D_r * 2 ^ 16) / fpDLoFast D_r : Nat) : ℝ) ≤
        (fpRHiFast rem D_r : ℝ) / (fpDLoFast D_r : ℝ) * (2 : ℝ) ^ 16 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact hdiv_le
    have hq_cast : (fpQ16Fast rem D_r : ℝ) = (((fpRHiFast rem D_r * 2 ^ 16) / fpDLoFast D_r : Nat) : ℝ) + 1 := by
      unfold fpQ16Fast; push_cast; rfl
    have hm := mul_le_mul_of_nonneg_right hratio_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 16)
    have hring : (((rem : ℝ) / (D_r : ℝ)) * (1 + 1 / (2 : ℝ) ^ 16) + 1 / (2 : ℝ) ^ 16) * (2 : ℝ) ^ 16 =
        ((rem : ℝ) / (D_r : ℝ)) * ((2 : ℝ) ^ 16 + 1) + 1 := by ring
    linarith
  set R : ℝ := Real.sqrt ((rem : ℝ) / (D_r : ℝ))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (rem : ℝ) / (D_r : ℝ) := Real.sq_sqrt (by positivity)
  have hR_le : R ≤ 128 := by
    have hrem_div : (rem : ℝ) / (D_r : ℝ) < 128 ^ 2 := by
      rw [div_lt_iff₀ hDR]
      have : (rem : ℝ) < (2 : ℝ) ^ 14 * (D_r : ℝ) := by exact_mod_cast hrem_lt
      nlinarith
    nlinarith
  set S : ℝ := (Nat.sqrt (fpQ32Fast rem D_r) : ℝ)
  have hS_nn : 0 ≤ S := Nat.cast_nonneg _
  have hS_sq : S ^ 2 ≤ (fpQ32Fast rem D_r : ℝ) := by
    have hnat := Nat.sqrt_le (fpQ32Fast rem D_r)
    have h1 : ((Nat.sqrt (fpQ32Fast rem D_r) * Nat.sqrt (fpQ32Fast rem D_r) : Nat) : ℝ) ≤ (fpQ32Fast rem D_r : ℝ) := by
      exact_mod_cast hnat
    dsimp only [S]; rw [sq]; simpa [Nat.cast_mul] using h1
  have hq32_cast : (fpQ32Fast rem D_r : ℝ) = (fpQ16Fast rem D_r : ℝ) * (2 : ℝ) ^ 16 := by
    unfold fpQ32Fast; push_cast; ring
  have hS_le : S ≤ (R + 1 / 100) * (2 : ℝ) ^ 16 - 1 := by
    have h1 : S ^ 2 ≤ (R ^ 2 * ((2 : ℝ) ^ 16 + 1) + 2) * (2 : ℝ) ^ 16 := by
      rw [hq32_cast] at hS_sq; rw [← hR_sq] at hq16_le; nlinarith
    have h2 : (R ^ 2 * ((2 : ℝ) ^ 16 + 1) + 2) * (2 : ℝ) ^ 16 ≤ ((R + 1 / 100) * (2 : ℝ) ^ 16 - 1) ^ 2 := by
      nlinarith
    nlinarith
  have hrad_eq : (fpRad64Fast rem D_r : ℝ) / (2 : ℝ) ^ 64 = (S + 1) / (2 : ℝ) ^ 16 := by
    unfold fpRad64Fast fpRad16Fast; dsimp only [S]; push_cast; ring
  rw [hrad_eq, div_le_iff₀ (by positivity)]
  linarith

/-- At most 3 candidate integers in `[fpLoFast, fpHiFast]` can fail the `1 ≤ rem - fpTerm` check! -/
theorem fp_card_Icc_le_pass_add_three_fast {P : Nat} {D_r rem sj : Int}
    (hP : 128 ≤ P) (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hrem : 0 < rem) (hrem_lt : rem < 2 ^ 14 * D_r) :
    let lo := fpLoFast P D_r rem sj
    let hi := fpHiFast P D_r rem sj
    let S_pass := (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm P D_r sj t)
    (Finset.Icc lo hi).card ≤ S_pass.card + 3 := by
  intro lo hi S_pass
  have hD : 0 < D_r := by omega
  have hDR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast hD
  have h264_I : (0 : Int) < (2 : Int) ^ 64 := by positivity
  have h264_R : (0 : ℝ) < (2 : ℝ) ^ 64 := by positivity
  have h2Pm64_I : (0 : Int) < (2 : Int) ^ (P - 64) := by positivity
  have h2P_split : (2 : ℝ) ^ P = (2 : ℝ) ^ 64 * (2 : ℝ) ^ (P - 64) := by
    rw [← pow_add, show 64 + (P - 64) = P by omega]
  set sj64 : Int := fpSj64 P sj
  set rad64 : Int := fpRad64Fast rem D_r
  have hsj_mod := Int.mul_ediv_add_emod sj ((2 : Int) ^ (P - 64))
  have hrsj_nn : 0 ≤ sj % (2 : Int) ^ (P - 64) := Int.emod_nonneg _ h2Pm64_I.ne'
  have hrsj_lt : sj % (2 : Int) ^ (P - 64) < (2 : Int) ^ (P - 64) := Int.emod_lt_of_pos _ h2Pm64_I
  have hsj_eqR : (sj : ℝ) = (sj64 : ℝ) * (2 : ℝ) ^ (P - 64) + ((sj % (2 : Int) ^ (P - 64) : Int) : ℝ) := by
    have hI : sj = sj64 * (2 : Int) ^ (P - 64) + sj % (2 : Int) ^ (P - 64) := by dsimp only [sj64, fpSj64]; linarith
    exact_mod_cast hI
  have hrsj_nnR : (0 : ℝ) ≤ ((sj % (2 : Int) ^ (P - 64) : Int) : ℝ) := by exact_mod_cast hrsj_nn
  have hrsj_ltR : ((sj % (2 : Int) ^ (P - 64) : Int) : ℝ) < (2 : ℝ) ^ (P - 64) := by exact_mod_cast hrsj_lt
  have hsj_div_lo : (sj64 : ℝ) / (2 : ℝ) ^ 64 ≤ (sj : ℝ) / (2 : ℝ) ^ P := by
    rw [h2P_split, hsj_eqR, add_div]
    have h1 : (sj64 : ℝ) * (2 : ℝ) ^ (P - 64) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (P - 64)) = (sj64 : ℝ) / (2 : ℝ) ^ 64 := by field_simp
    have h2 : 0 ≤ ((sj % (2 : Int) ^ (P - 64) : Int) : ℝ) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (P - 64)) := by positivity
    linarith
  have hsj_div_hi : (sj : ℝ) / (2 : ℝ) ^ P < (sj64 : ℝ) / (2 : ℝ) ^ 64 + 1 / (2 : ℝ) ^ 64 := by
    rw [h2P_split, hsj_eqR, add_div]
    have h1 : (sj64 : ℝ) * (2 : ℝ) ^ (P - 64) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (P - 64)) = (sj64 : ℝ) / (2 : ℝ) ^ 64 := by field_simp
    have h2 : ((sj % (2 : Int) ^ (P - 64) : Int) : ℝ) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (P - 64)) < 1 / (2 : ℝ) ^ 64 := by
      rw [div_lt_div_iff₀ (by positivity) h264_R]; nlinarith
    linarith
  have hrad_div := fpRad64Fast_real_le hD_ge hrem hrem_lt
  have hhi_le : (hi : ℝ) ≤ (-(sj64 : ℝ) + (rad64 : ℝ)) / (2 : ℝ) ^ 64 := by
    have hm := Int.mul_ediv_add_emod (-sj64 + rad64) ((2 : Int) ^ 64)
    have hnn := Int.emod_nonneg (-sj64 + rad64) h264_I.ne'
    have hI : (2 : Int) ^ 64 * hi ≤ -sj64 + rad64 := by dsimp only [hi, fpHiFast, sj64, rad64] at hm ⊢; linarith
    have hR : (2 : ℝ) ^ 64 * (hi : ℝ) ≤ -(sj64 : ℝ) + (rad64 : ℝ) := by
      have := (Int.cast_le (R := ℝ)).mpr hI; push_cast at this; linarith
    rw [le_div_iff₀ h264_R]; linarith
  have hlo_gt : (-(sj64 : ℝ) - (rad64 : ℝ) - 1) / (2 : ℝ) ^ 64 - 1 < (lo : ℝ) := by
    have hm := Int.mul_ediv_add_emod (-sj64 - rad64 - 1) ((2 : Int) ^ 64)
    have hlt := Int.emod_lt_of_pos (-sj64 - rad64 - 1) h264_I
    have hI : -sj64 - rad64 - 1 < (2 : Int) ^ 64 * (lo + 1) := by dsimp only [lo, fpLoFast, sj64, rad64] at hm ⊢; nlinarith
    have hR : -(sj64 : ℝ) - (rad64 : ℝ) - 1 < (2 : ℝ) ^ 64 * ((lo : ℝ) + 1) := by
      have := (Int.cast_lt (R := ℝ)).mpr hI; push_cast at this; linarith
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h264_R]; linarith
  set cR : ℝ := -((sj : ℝ) / (2 : ℝ) ^ P)
  set R : ℝ := Real.sqrt ((rem : ℝ) / (D_r : ℝ))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (rem : ℝ) / (D_r : ℝ) := Real.sq_sqrt (by positivity)
  have hsmall : (2 : ℝ) / (2 : ℝ) ^ 64 + 1 / 100 < 1 := by norm_num
  have hbd_lo : cR - R - 2 < (lo : ℝ) := by
    have h1 : (-(sj64 : ℝ) - (rad64 : ℝ) - 1) / (2 : ℝ) ^ 64 =
        -(sj64 : ℝ) / (2 : ℝ) ^ 64 - (rad64 : ℝ) / (2 : ℝ) ^ 64 - 1 / (2 : ℝ) ^ 64 := by ring
    dsimp only [cR, R]; linarith
  have hbd_hi : (hi : ℝ) < cR + R + 1 := by
    have h1 : (-(sj64 : ℝ) + (rad64 : ℝ)) / (2 : ℝ) ^ 64 =
        -(sj64 : ℝ) / (2 : ℝ) ^ 64 + (rad64 : ℝ) / (2 : ℝ) ^ 64 := by ring
    dsimp only [cR, R]; linarith
  set S_fail : Finset ℤ := (Finset.Icc lo hi).filter (fun t => ¬(1 ≤ rem - fpTerm P D_r sj t))
  have hsplit : (Finset.Icc lo hi).card = S_pass.card + S_fail.card := by
    simpa [S_pass, S_fail] using (Finset.card_filter_add_card_filter_not
      (s := Finset.Icc lo hi) (p := fun t => 1 ≤ rem - fpTerm P D_r sj t)).symm
  rw [hsplit]
  apply Nat.add_le_add_left
  set A : ℝ := cR - R
  set B : ℝ := cR + R
  set Wl : Finset ℤ := Finset.Icc (⌊A⌋ - 1) ⌊A⌋
  set Wr : Finset ℤ := (Finset.Icc ⌊B⌋ (⌊B⌋ + 1)).filter (fun t => B ≤ (t : ℝ) ∧ (t : ℝ) < B + 1)
  have hsub : S_fail ⊆ Wl ∪ Wr := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have hrem_le_term : rem ≤ fpTerm P D_r sj t := by omega
    have hterm_le : (fpTerm P D_r sj t : ℝ) ≤ ((t : ℝ) - cR) ^ 2 * (D_r : ℝ) := by
      have h2P_I : (0 : Int) < (2 : Int) ^ P := by positivity
      have h2P_R : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
      let u : Int := sj + t * (2 : Int) ^ P
      let u2 : Int := (u * u) / (2 : Int) ^ P
      have hu2_le : (u2 : ℝ) ≤ (u : ℝ) ^ 2 / (2 : ℝ) ^ P := by
        have hm := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ P)
        have hnn := Int.emod_nonneg (u * u) h2P_I.ne'
        have hI : (2 : Int) ^ P * u2 ≤ u * u := by dsimp only [u2] at hm ⊢; linarith
        have hR' : ((2 : ℝ) ^ P) * (u2 : ℝ) ≤ (u : ℝ) ^ 2 := by
          have := (Int.cast_le (R := ℝ)).mpr hI; push_cast at this; linarith [sq (u : ℝ)]
        rw [le_div_iff₀ h2P_R]; linarith
      have ht_le : (fpTerm P D_r sj t : ℝ) ≤ (u2 : ℝ) * (D_r : ℝ) / (2 : ℝ) ^ P := by
        have hm := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ P)
        have hnn := Int.emod_nonneg (u2 * D_r) h2P_I.ne'
        have hI : (2 : Int) ^ P * fpTerm P D_r sj t ≤ u2 * D_r := by unfold fpTerm; dsimp only [u2, u] at hm ⊢; linarith
        have hR' : ((2 : ℝ) ^ P) * (fpTerm P D_r sj t : ℝ) ≤ (u2 : ℝ) * (D_r : ℝ) := by
          have := (Int.cast_le (R := ℝ)).mpr hI; push_cast at this; linarith
        rw [le_div_iff₀ h2P_R]; linarith
      have hu_eq : ((t : ℝ) - cR) ^ 2 = (u : ℝ) ^ 2 / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) := by
        have huR : (u : ℝ) = (sj : ℝ) + (t : ℝ) * (2 : ℝ) ^ P := by dsimp only [u]; push_cast; ring
        dsimp only [cR]; rw [huR]; field_simp; ring
      rw [hu_eq]
      have h1 : (u2 : ℝ) * (D_r : ℝ) / (2 : ℝ) ^ P ≤ ((u : ℝ) ^ 2 / (2 : ℝ) ^ P) * (D_r : ℝ) / (2 : ℝ) ^ P :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu2_le hDR.le) h2P_R.le
      have h2 : ((u : ℝ) ^ 2 / (2 : ℝ) ^ P) * (D_r : ℝ) / (2 : ℝ) ^ P =
          (u : ℝ) ^ 2 / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) * (D_r : ℝ) := by field_simp
      linarith
    have hR2_le : R ^ 2 ≤ ((t : ℝ) - cR) ^ 2 := by
      rw [hR_sq, div_le_iff₀ hDR]
      have : (rem : ℝ) ≤ (fpTerm P D_r sj t : ℝ) := by exact_mod_cast hrem_le_term
      linarith
    have hlo_t : A - 2 < (t : ℝ) := by
      have : (lo : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1.1
      dsimp only [A]; linarith
    have hhi_t : (t : ℝ) < B + 1 := by
      have : (t : ℝ) ≤ (hi : ℝ) := by exact_mod_cast ht.1.2
      dsimp only [B]; linarith
    have hcase : (t : ℝ) ≤ A ∨ B ≤ (t : ℝ) := by
      by_contra hnot; push_neg at hnot; dsimp only [A, B] at hnot
      have hsq : ((t : ℝ) - cR) ^ 2 < R ^ 2 := by nlinarith
      linarith
    rw [Finset.mem_union]
    rcases hcase with hA | hB
    · left
      simp only [Wl, Finset.mem_Icc]
      refine ⟨?_, Int.le_floor.mpr hA⟩
      have hfl : (⌊A⌋ : ℝ) ≤ A := Int.floor_le A
      by_contra hlt; push_neg at hlt
      have hI : t ≤ ⌊A⌋ - 2 := by omega
      have hR' : (t : ℝ) ≤ (⌊A⌋ : ℝ) - 2 := by exact_mod_cast hI
      linarith
    · right
      simp only [Wr, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hB, hhi_t⟩
      · have hfl : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
        exact_mod_cast (by linarith : (⌊B⌋ : ℝ) ≤ (t : ℝ))
      · have hlt_fl : B < (⌊B⌋ : ℝ) + 1 := Int.lt_floor_add_one B
        have hlt2 : (t : ℝ) < ((⌊B⌋ + 2 : Int) : ℝ) := by push_cast; linarith
        have hI : t < ⌊B⌋ + 2 := by exact_mod_cast hlt2
        omega
  have hW_card : (Wl ∪ Wr).card ≤ 3 := by
    have h1 := Finset.card_union_le Wl Wr
    have hc1 : Wl.card = 2 := by simp only [Wl]; rw [Int.card_Icc]; omega
    have hc2 : Wr.card ≤ 1 := by
      have hmem : ∀ t ∈ Wr, t = ⌊B⌋ ∨ t = ⌊B⌋ + 1 := by
        intro t ht
        have htI := (Finset.mem_filter.mp ht).1
        rw [Finset.mem_Icc] at htI
        omega
      by_cases hBi : B = (⌊B⌋ : ℝ)
      · have hsubWr : Wr ⊆ {⌊B⌋} := by
          intro t ht
          have ht2 : (t : ℝ) < B + 1 := (Finset.mem_filter.mp ht).2.2
          have hlt : t < ⌊B⌋ + 1 := by
            have hR : (t : ℝ) < (⌊B⌋ : ℝ) + 1 := by linarith
            exact_mod_cast hR
          rcases hmem t ht with h | h
          · simp [h]
          · omega
        exact (Finset.card_le_card hsubWr).trans (by simp)
      · have hltB : (⌊B⌋ : ℝ) < B := lt_of_le_of_ne (Int.floor_le B) (Ne.symm hBi)
        have hsubWr : Wr ⊆ {⌊B⌋ + 1} := by
          intro t ht
          have htB : B ≤ (t : ℝ) := (Finset.mem_filter.mp ht).2.1
          have hI : ⌊B⌋ < t := by
            have hR : (⌊B⌋ : ℝ) < (t : ℝ) := by linarith
            exact_mod_cast hR
          rcases hmem t ht with h | h
          · omega
          · simp [h]
        exact (Finset.card_le_card hsubWr).trans (by simp)
    omega
  exact (Finset.card_le_card hsub).trans hW_card

end HermiteSVP.Gen
