import Submission.GenFPEnumLocPack
import Submission.BkzMath.CohnElkiesBounds160

/-!
# Pure-Math Bridge for Local `FP192` Enumeration (`FPEnumLocBridge`)

Connects global `FP_P = 2944` `(MU, D)` data to the local word-shifted `FP_ENUM_P = 192`
clamped `(muLoc 46 MU a, dLocClamp sh_D D a)` preconditions required by
`run_fp_enum_wrap_loc_primal_rm` and `run_fp_enum_wrap_loc_dual_rm`:

1. `dLocClamp` basic bounds: `2^192 ≤ dLocClamp 0 < 2^256`, `2^176 ≤ dLocClamp r ≤ 2^352`,
   `fpRem0 (dLocClamp 0) < 2^14 * dLocClamp r`, `∑ fpDelta ≤ 10^-6 * dLocClamp 0`,
   unclamped `10^-8` ratio preservation, and clamped LLL tail `≥ 2^20 * dLocClamp 0`.
2. `mkLocalLLL2Ok`: transports 2D LLL invariant across all 4 clamped/unclamped adjacent cases.
3. `clamped_m0_impossible`: proves no `j < m0` is clamped whenever `R0` is CE-clamped at `m0`.
4. `rmChernoffProfile_transport_clamped` & `build_enum_hch_loc`: transports `ChernoffProfileProvider`
   to `dLocClamp` (even when tail entries are clamped at `2^352`) within `fpNodeUB nodeCap`.
5. `fpRho_loc_vs_glob`: proves `|fpRho_loc * 2^(64*sh_D) - fpRho_glob| ≤ (1 / 10^12) * D a`
   using LLL cancellation of `√(D(a+r))` for primal and small `|z|` for dual.
6. `mkLocalArithOk`: constructs `FPEnum128ArithOk (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open HermiteSVP.FP HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff

/-! ## Section 1: `dLocClamp` Basic & Tail Bounds -/

theorem dLocClamp_eq_pow352 {sh_D a r : Nat} {D : Nat → Int}
    (h : (2 : Int) ^ 352 ≤ dLoc sh_D D a r) :
    dLocClamp sh_D D a r = (2 : Int) ^ 352 :=
  min_eq_right h

theorem dLocClamp_zero_bounds {sh_D : Nat} {D : Nat → Int} {a : Nat}
    (hDa_ge256 : (2 : Int) ^ 256 ≤ D a)
    (hdiv_lb : sh_D = 0 ∨ (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hdiv_ub : dLoc sh_D D a 0 < (2 : Int) ^ 256) :
    sh_D ≠ 0 ∧
    (2 : Int) ^ 192 ≤ dLoc sh_D D a 0 ∧
    dLocClamp sh_D D a 0 = dLoc sh_D D a 0 := by
  have hsh_ne : sh_D ≠ 0 := by
    intro h0; subst h0
    unfold dLoc at hdiv_ub
    simp only [Nat.add_zero, Nat.mul_zero, pow_zero, Int.ediv_one] at hdiv_ub
    omega
  have hlb : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0 := hdiv_lb.resolve_left hsh_ne
  have heq : dLocClamp sh_D D a 0 = dLoc sh_D D a 0 :=
    dLocClamp_eq_dLoc (lt_trans hdiv_ub (pow_lt_pow_right₀ (by norm_num) (by decide)))
  exact ⟨hsh_ne, hlb, heq⟩

theorem dLoc_real_bounds {sh_D : Nat} {D : Nat → Int} {a r : Nat} :
    (D (a + r) : ℝ) / (2 : ℝ) ^ (64 * sh_D) - 1 < (dLoc sh_D D a r : ℝ) ∧
    (dLoc sh_D D a r : ℝ) ≤ (D (a + r) : ℝ) / (2 : ℝ) ^ (64 * sh_D) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
  obtain ⟨h0, h1⟩ := int_ediv_pow2_bounds (D (a + r)) (64 * sh_D)
  have h0R : (0 : ℝ) ≤ (D (a + r) : ℝ) - (dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) := by
    unfold dLoc; exact_mod_cast h0
  have h1R : (D (a + r) : ℝ) - (dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) < (2 : ℝ) ^ (64 * sh_D) := by
    unfold dLoc; exact_mod_cast h1
  constructor
  · have h2 : (D (a + r) : ℝ) - (2 : ℝ) ^ (64 * sh_D) < (dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) := by linarith
    have h3 := (div_lt_iff₀ hpos).mpr h2
    rwa [sub_div, div_self hpos.ne'] at h3
  · exact (le_div_iff₀ hpos).mpr (by linarith)

theorem dLocClamp_ge_pow176 {sh_D a r : Nat} {D : Nat → Int}
    (hDa_pos : 0 < D a)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hD_lo : (D a : ℝ) ≤ 14885 * (D (a + r) : ℝ)) :
    (2 : Int) ^ 176 ≤ dLocClamp sh_D D a r := by
  have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
  have h0R : (2 : ℝ) ^ 192 ≤ (dLoc sh_D D a 0 : ℝ) := by exact_mod_cast hlb0
  have hDa_ge : (2 : ℝ) ^ 192 * (2 : ℝ) ^ (64 * sh_D) ≤ (D a : ℝ) := by
    have h := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := 0)).2
    rw [Nat.add_zero] at h
    have h1 := (le_div_iff₀ h2sh).mp (h0R.trans h)
    exact h1
  have hDr_ge : ((2 : ℝ) ^ 192 / 14885) ≤ (D (a + r) : ℝ) / (2 : ℝ) ^ (64 * sh_D) := by
    rw [div_le_div_iff₀ (by norm_num) h2sh]; linarith
  have hdl_ge : (2 : ℝ) ^ 176 ≤ (dLoc sh_D D a r : ℝ) := by
    have h1 := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := r)).1
    have h2 : (2 : ℝ) ^ 176 + 1 ≤ (2 : ℝ) ^ 192 / 14885 := by norm_num
    linarith
  have hdl_I : (2 : Int) ^ 176 ≤ dLoc sh_D D a r := by
    have h' : (((2 : Int) ^ 176 : Int) : ℝ) ≤ (dLoc sh_D D a r : ℝ) := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using hdl_ge
    exact Int.cast_le.mp h'
  exact le_min hdl_I (pow_le_pow_right₀ (by decide) (by decide))

theorem dLocClamp_rem0_ratio {sh_D a r : Nat} {D : Nat → Int}
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hD_lo : (D a : ℝ) ≤ 14885 * (D (a + r) : ℝ)) :
    fpRem0 (dLocClamp sh_D D a 0) < (2 : Int) ^ 14 * dLocClamp sh_D D a r := by
  have h0_eq : dLocClamp sh_D D a 0 = dLoc sh_D D a 0 :=
    dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
  rw [h0_eq]
  have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
  have h0R : (2 : ℝ) ^ 192 ≤ (dLoc sh_D D a 0 : ℝ) := by exact_mod_cast hlb0
  have h0_ub : (dLoc sh_D D a 0 : ℝ) ≤ (D a : ℝ) / (2 : ℝ) ^ (64 * sh_D) := by
    simpa [Nat.add_zero] using (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := 0)).2
  have hrem_le : (fpRem0 (dLoc sh_D D a 0) : ℝ) ≤ (10011 / 10000 : ℝ) * (dLoc sh_D D a 0 : ℝ) := by
    unfold fpRem0
    have hI : 1000 * ((1001 * dLoc sh_D D a 0) / 1000) ≤ 1001 * dLoc sh_D D a 0 := by
      have hm := Int.mul_ediv_add_emod (1001 * dLoc sh_D D a 0) 1000
      have hnn := Int.emod_nonneg (1001 * dLoc sh_D D a 0) (by decide : (1000 : Int) ≠ 0)
      linarith
    have hR : (1000 : ℝ) * (((1001 * dLoc sh_D D a 0) / 1000 : Int) : ℝ) ≤ 1001 * (dLoc sh_D D a 0 : ℝ) := by
      exact_mod_cast hI
    have hbig : (10000 : ℝ) ≤ (dLoc sh_D D a 0 : ℝ) := by linarith [show (10000 : ℝ) ≤ (2 : ℝ) ^ 192 by norm_num]
    push_cast; linarith
  by_cases hcl : dLoc sh_D D a r < (2 : Int) ^ 352
  · rw [dLocClamp_eq_dLoc hcl]
    have hr_lb := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := r)).1
    have hdiv_lo : (dLoc sh_D D a 0 : ℝ) ≤ 14885 * ((D (a + r) : ℝ) / (2 : ℝ) ^ (64 * sh_D)) := by
      have h1 := div_le_div_of_nonneg_right hD_lo h2sh.le
      rw [mul_div_assoc] at h1; linarith
    have hltR : (fpRem0 (dLoc sh_D D a 0) : ℝ) < (2 : ℝ) ^ 14 * (dLoc sh_D D a r : ℝ) := by
      have hbig : (14885 : ℝ) * 1000 ≤ (dLoc sh_D D a 0 : ℝ) := by
        linarith [show (14885 : ℝ) * 1000 ≤ (2 : ℝ) ^ 192 by norm_num]
      nlinarith
    have hlt' : (fpRem0 (dLoc sh_D D a 0) : ℝ) < (((2 : Int) ^ 14 * dLoc sh_D D a r : Int) : ℝ) := by
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hltR
    exact Int.cast_lt.mp hlt'
  · rw [dLocClamp_eq_pow352 (not_lt.mp hcl)]
    have hrem_lt : fpRem0 (dLoc sh_D D a 0) < (2 : Int) ^ 260 := by
      unfold fpRem0
      have h1 : (1001 * dLoc sh_D D a 0) / 1000 ≤ 2 * dLoc sh_D D a 0 :=
        (Int.ediv_le_iff_le_mul (by decide)).mpr (by omega)
      have h2 : (2 : Int) * (2 : Int) ^ 256 + 1 < (2 : Int) ^ 260 := by
        have h2a : (2 : Int) ^ 260 = 16 * (2 : Int) ^ 256 := by
          rw [show (260 : Nat) = 4 + 256 by rfl, pow_add, show (2 : Int) ^ 4 = 16 by decide]
        have h2b : (1 : Int) < (2 : Int) ^ 256 := one_lt_pow₀ (by decide) (by decide)
        rw [h2a]; linarith
      omega
    have hpow : (2 : Int) ^ 260 < (2 : Int) ^ 14 * (2 : Int) ^ 352 := by
      rw [← pow_add]; exact pow_lt_pow_right₀ (by decide) (by decide)
    exact lt_trans hrem_lt hpow

theorem dLocClamp_sum_delta {sh_D a q : Nat} {D : Nat → Int}
    (hq : q ≤ FP_MAX_Q)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256) :
    (∑ j ∈ Finset.range q, fpDelta FP_ENUM_P (dLocClamp sh_D D a j)) ≤
      (1 / 1000000 : ℝ) * (dLocClamp sh_D D a 0 : ℝ) := by
  have h0_eq : dLocClamp sh_D D a 0 = dLoc sh_D D a 0 :=
    dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
  rw [h0_eq]
  have hterm : ∀ j ∈ Finset.range q, fpDelta FP_ENUM_P (dLocClamp sh_D D a j) ≤ (2 : ℝ) ^ 160 + 1 := fun j _ => by
    unfold fpDelta FP_ENUM_P
    have hle : (dLocClamp sh_D D a j : ℝ) ≤ (2 : ℝ) ^ 352 := by
      have hI : dLocClamp sh_D D a j ≤ (2 : Int) ^ 352 := min_le_right _ _
      exact_mod_cast hI
    have hdiv : (dLocClamp sh_D D a j : ℝ) / (2 : ℝ) ^ 192 ≤ (2 : ℝ) ^ 160 := by
      rw [div_le_iff₀ (by positivity)]
      calc (dLocClamp sh_D D a j : ℝ) ≤ (2 : ℝ) ^ 352 := hle
        _ = (2 : ℝ) ^ 160 * (2 : ℝ) ^ 192 := by rw [← pow_add]
    exact add_le_add hdiv le_rfl
  have hsum : ∑ j ∈ Finset.range q, fpDelta FP_ENUM_P (dLocClamp sh_D D a j) ≤
      (q : ℝ) * ((2 : ℝ) ^ 160 + 1) := by
    calc ∑ j ∈ Finset.range q, fpDelta FP_ENUM_P (dLocClamp sh_D D a j)
        ≤ ∑ _j ∈ Finset.range q, ((2 : ℝ) ^ 160 + 1) := Finset.sum_le_sum hterm
      _ = (q : ℝ) * ((2 : ℝ) ^ 160 + 1) := by simp; ring
  have hqR : (q : ℝ) ≤ 160 := by unfold FP_MAX_Q at hq; exact_mod_cast hq
  have h0R : (2 : ℝ) ^ 192 ≤ (dLoc sh_D D a 0 : ℝ) := by exact_mod_cast hlb0
  have hnum : (160 : ℝ) * ((2 : ℝ) ^ 160 + 1) ≤ (1 / 1000000 : ℝ) * (2 : ℝ) ^ 192 := by
    have h1 : (2 : ℝ) ^ 192 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 160 := by rw [← pow_add]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 160 := one_le_pow₀ (by norm_num)
    have h3 : (160 : ℝ) * 2 ≤ (1 / 1000000 : ℝ) * (2 : ℝ) ^ 32 := by norm_num
    have h4 : (160 : ℝ) * ((2 : ℝ) ^ 160 + 1) ≤ (160 : ℝ) * (2 * (2 : ℝ) ^ 160) := by linarith
    have h5 : (160 : ℝ) * (2 * (2 : ℝ) ^ 160) = ((160 : ℝ) * 2) * (2 : ℝ) ^ 160 := by ring
    have h6 : ((160 : ℝ) * 2) * (2 : ℝ) ^ 160 ≤ ((1 / 1000000 : ℝ) * (2 : ℝ) ^ 32) * (2 : ℝ) ^ 160 :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    rw [h1, ← mul_assoc]; exact (h4.trans_eq h5).trans h6
  have hq_mul : (q : ℝ) * ((2 : ℝ) ^ 160 + 1) ≤ (160 : ℝ) * ((2 : ℝ) ^ 160 + 1) :=
    mul_le_mul_of_nonneg_right hqR (by positivity)
  exact (hsum.trans (hq_mul.trans hnum)).trans (mul_le_mul_of_nonneg_left h0R (by norm_num))

theorem dLocClamp_unclamped_ratio {sh_D a r : Nat} {D : Nat → Int}
    (hDa_pos : 0 < D a)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hD_lo : (D a : ℝ) ≤ 14885 * (D (a + r) : ℝ))
    (huncl : dLoc sh_D D a r < (2 : Int) ^ 352) :
    (99999999 / 100000000 : ℝ) * ((D (a + r) : ℝ) / (D a : ℝ)) ≤
      (dLocClamp sh_D D a r : ℝ) / (dLocClamp sh_D D a 0 : ℝ) ∧
    (dLocClamp sh_D D a r : ℝ) / (dLocClamp sh_D D a 0 : ℝ) ≤
      (100000001 / 100000000 : ℝ) * ((D (a + r) : ℝ) / (D a : ℝ)) := by
  have h0_eq : dLocClamp sh_D D a 0 = dLoc sh_D D a 0 :=
    dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
  rw [h0_eq, dLocClamp_eq_dLoc huncl]
  have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
  have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast hDa_pos
  have h0R : (2 : ℝ) ^ 192 ≤ (dLoc sh_D D a 0 : ℝ) := by exact_mod_cast hlb0
  have hdl0_pos : (0 : ℝ) < (dLoc sh_D D a 0 : ℝ) := lt_of_lt_of_le (by positivity) h0R
  have hdlr_ge : (2 : ℝ) ^ 176 ≤ (dLoc sh_D D a r : ℝ) := by
    have hI := dLocClamp_ge_pow176 hDa_pos hlb0 hD_lo
    rw [dLocClamp_eq_dLoc huncl] at hI; exact_mod_cast hI
  have h0b := dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := 0)
  rw [Nat.add_zero] at h0b
  have hrb := dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := r)
  set A : ℝ := (D a : ℝ) / (2 : ℝ) ^ (64 * sh_D)
  set B : ℝ := (D (a + r) : ℝ) / (2 : ℝ) ^ (64 * sh_D)
  have hA_pos : 0 < A := div_pos hDaR h2sh
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (hdlr_ge.trans hrb.2)
  have hratio_eq : (D (a + r) : ℝ) / (D a : ℝ) = B / A := by
    dsimp [A, B]; field_simp [h2sh.ne', hDaR.ne']
  rw [hratio_eq]
  have h1_le_A : 1 ≤ (1 / 1000000000 : ℝ) * A := by
    have : (2 : ℝ) ^ 192 ≤ A := h0R.trans h0b.2
    linarith [show (1000000000 : ℝ) ≤ (2 : ℝ) ^ 192 by norm_num]
  have h1_le_B : 1 ≤ (1 / 1000000000 : ℝ) * B := by
    have : (2 : ℝ) ^ 176 ≤ B := hdlr_ge.trans hrb.2
    linarith [show (1000000000 : ℝ) ≤ (2 : ℝ) ^ 176 by norm_num]
  constructor
  · rw [mul_div_assoc', div_le_div_iff₀ hA_pos hdl0_pos]
    have hBl : (99999999 / 100000000 : ℝ) * B ≤ (dLoc sh_D D a r : ℝ) := by linarith
    have hAu : (dLoc sh_D D a 0 : ℝ) ≤ A := h0b.2
    nlinarith
  · rw [mul_div_assoc', div_le_div_iff₀ hdl0_pos hA_pos]
    have hBu : (dLoc sh_D D a r : ℝ) ≤ B := hrb.2
    have hAl : (999999999 / 1000000000 : ℝ) * A ≤ (dLoc sh_D D a 0 : ℝ) := by linarith
    nlinarith

private theorem pow_144_100_159_lt : ((144 / 100 : ℝ) ^ 159) < (2 : ℝ) ^ 84 := by norm_num

private theorem lll_chain_D {a q : Nat} {D : Nat → Int}
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ)) :
    ∀ r t, r ≤ t → t < q → (D (a + r) : ℝ) ≤ (144 / 100 : ℝ) ^ (t - r) * (D (a + t) : ℝ) := by
  intro r t hrt htq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrt
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ m ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hD_lll (r + m) (by omega)
    rw [show a + (r + (m + 1)) = a + (r + m) + 1 by omega]
    have h2' : (D (a + (r + m)) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + (r + m) + 1) : ℝ) := by
      convert h2 using 2 <;> omega
    calc (D (a + r) : ℝ)
        ≤ (144 / 100 : ℝ) ^ m * (D (a + (r + m)) : ℝ) := h1
      _ ≤ (144 / 100 : ℝ) ^ m * ((144 / 100 : ℝ) * (D (a + (r + m) + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = (144 / 100 : ℝ) ^ (m + 1) * (D (a + (r + m) + 1) : ℝ) := by ring

theorem dLocClamp_clamped_tail {sh_D a q r0 t : Nat} {D : Nat → Int}
    (hq : q ≤ FP_MAX_Q) (hr0t : r0 ≤ t) (htq : t < q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ))
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hcl : (2 : Int) ^ 352 ≤ dLoc sh_D D a r0) :
    (2 : ℝ) ^ 12 * (dLocClamp sh_D D a 0 : ℝ) ≤ (dLocClamp sh_D D a t : ℝ) ∧
    (2 : ℝ) ^ 12 * (D a : ℝ) ≤ (D (a + t) : ℝ) := by
  have h0_eq : dLocClamp sh_D D a 0 = dLoc sh_D D a 0 :=
    dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
  rw [h0_eq]
  have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
  have h0_lt : (dLoc sh_D D a 0 : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast hub0
  have hDa_lt : (D a : ℝ) < (2 : ℝ) ^ 256 * (2 : ℝ) ^ (64 * sh_D) := by
    have h1 := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := 0)).1
    rw [Nat.add_zero] at h1
    have h2 : (D a : ℝ) / (2 : ℝ) ^ (64 * sh_D) < (2 : ℝ) ^ 256 := by
      have hI : dLoc sh_D D a 0 + 1 ≤ (2 : Int) ^ 256 := by omega
      have hR : (dLoc sh_D D a 0 : ℝ) + 1 ≤ (2 : ℝ) ^ 256 := by exact_mod_cast hI
      linarith
    exact (div_lt_iff₀ h2sh).mp h2
  have hDr0_ge : (2 : ℝ) ^ 352 * (2 : ℝ) ^ (64 * sh_D) ≤ (D (a + r0) : ℝ) := by
    have h1 : (2 : ℝ) ^ 352 ≤ (dLoc sh_D D a r0 : ℝ) := by exact_mod_cast hcl
    have h2 := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := r0)).2
    exact (le_div_iff₀ h2sh).mp (h1.trans h2)
  have hch := lll_chain_D hD_pos hD_lll r0 t hr0t htq
  have hpow_le : (144 / 100 : ℝ) ^ (t - r0) ≤ (2 : ℝ) ^ 84 := by
    have htr : t - r0 ≤ 159 := by unfold FP_MAX_Q at hq; omega
    exact (pow_le_pow_right₀ (by norm_num) htr).trans pow_144_100_159_lt.le
  have hDt_pos : (0 : ℝ) < (D (a + t) : ℝ) := by exact_mod_cast hD_pos t htq
  have hDr0_le : (D (a + r0) : ℝ) ≤ (2 : ℝ) ^ 84 * (D (a + t) : ℝ) :=
    hch.trans (mul_le_mul_of_nonneg_right hpow_le hDt_pos.le)
  have hDt_ge_268 : (2 : ℝ) ^ 268 * (2 : ℝ) ^ (64 * sh_D) ≤ (D (a + t) : ℝ) := by
    have h1 : (2 : ℝ) ^ 352 * (2 : ℝ) ^ (64 * sh_D) ≤ (2 : ℝ) ^ 84 * (D (a + t) : ℝ) := hDr0_ge.trans hDr0_le
    have h2 : (2 : ℝ) ^ 352 = (2 : ℝ) ^ 84 * (2 : ℝ) ^ 268 := by rw [← pow_add]
    rw [h2, mul_assoc] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hDt_ge_Da : (2 : ℝ) ^ 12 * (D a : ℝ) ≤ (D (a + t) : ℝ) := by
    have h1 : (2 : ℝ) ^ 12 * (D a : ℝ) < (2 : ℝ) ^ 12 * ((2 : ℝ) ^ 256 * (2 : ℝ) ^ (64 * sh_D)) :=
      mul_lt_mul_of_pos_left hDa_lt (by positivity)
    have h2 : (2 : ℝ) ^ 12 * ((2 : ℝ) ^ 256 * (2 : ℝ) ^ (64 * sh_D)) = (2 : ℝ) ^ 268 * (2 : ℝ) ^ (64 * sh_D) := by
      rw [← mul_assoc, ← pow_add]
    exact (h1.trans_eq h2).le.trans hDt_ge_268
  refine ⟨?_, hDt_ge_Da⟩
  by_cases hclt : dLoc sh_D D a t < (2 : Int) ^ 352
  · rw [dLocClamp_eq_dLoc hclt]
    have h1 := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := t)).1
    have h2 : (2 : ℝ) ^ 268 ≤ (D (a + t) : ℝ) / (2 : ℝ) ^ (64 * sh_D) := (le_div_iff₀ h2sh).mpr hDt_ge_268
    have h3 : (2 : ℝ) ^ 12 * (2 : ℝ) ^ 256 = (2 : ℝ) ^ 268 := by rw [← pow_add]
    have h0I : (dLoc sh_D D a 0 : ℝ) + 1 ≤ (2 : ℝ) ^ 256 := by
      have : dLoc sh_D D a 0 + 1 ≤ (2 : Int) ^ 256 := by omega
      exact_mod_cast this
    have h4 : (2 : ℝ) ^ 12 * (dLoc sh_D D a 0 : ℝ) + (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 268 := by
      have ha : (2 : ℝ) ^ 12 * ((dLoc sh_D D a 0 : ℝ) + 1) ≤ (2 : ℝ) ^ 268 := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left h0I (by positivity)
      rwa [mul_add, mul_one] at ha
    have h5 : (1 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
    linarith only [h1, h2, h4, h5]
  · rw [dLocClamp_eq_pow352 (not_lt.mp hclt)]
    have h3 : (2 : ℝ) ^ 12 * (2 : ℝ) ^ 256 ≤ (2 : ℝ) ^ 352 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
    have hcast : (((2 : Int) ^ 352 : Int) : ℝ) = (2 : ℝ) ^ 352 := by push_cast; rfl
    have h4 : (2 : ℝ) ^ 12 * (dLoc sh_D D a 0 : ℝ) < (2 : ℝ) ^ 12 * (2 : ℝ) ^ 256 :=
      mul_lt_mul_of_pos_left h0_lt (by positivity)
    rw [hcast]; exact h4.le.trans h3

/-! ## Section 2: Local 2D LLL Transport (`mkLocalLLL2Ok`) -/

theorem mkLocalLLL2Ok {sh_D a q : Nat} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hDa_pos : 0 < D a)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hD_lo : ∀ r < q, (D a : ℝ) ≤ 14885 * (D (a + r) : ℝ))
    (hmu : ∀ j, j + 1 < q → |(MU (a + j + 1) (a + j) : ℝ) / (2 : ℝ) ^ FP_P| ≤ 5015 / 10000)
    (hlov : ∀ j, j + 1 < q →
      (946 / 1000 : ℝ) * (D (a + j) : ℝ) ≤
        ((MU (a + j + 1) (a + j) : ℝ) / (2 : ℝ) ^ FP_P) ^ 2 * (D (a + j) : ℝ) + (D (a + j + 1) : ℝ))
    (halpha : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (1439 / 1000 : ℝ) * (D (a + j + 1) : ℝ)) :
    FPEnum128LLL2Ok (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q := by
  have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
  have hmu_diff : ∀ j, j + 1 < q →
      |(muLoc 46 MU a (j + 1) j : ℝ) / (2 : ℝ) ^ FP_ENUM_P -
        (MU (a + j + 1) (a + j) : ℝ) / (2 : ℝ) ^ FP_P| ≤ 1 / (2 : ℝ) ^ 192 := fun j hj => by
    have hq := muLoc_approx (P_words := 46) (by decide) MU a (j + 1) j
    have hqR : (((|(muLoc 46 MU a (j + 1) j : ℚ) / (2 : ℚ) ^ FP_ENUM_P -
        (MU (a + (j + 1)) (a + j) : ℚ) / (2 : ℚ) ^ (64 * 46)| : ℚ) : ℝ)) ≤
        ((1 / (2 : ℚ) ^ FP_ENUM_P : ℚ) : ℝ) := by exact_mod_cast hq
    have hFP_eq : 64 * 46 = FP_P := rfl
    have hidx : a + (j + 1) = a + j + 1 := by omega
    rw [hFP_eq, hidx] at hqR
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat, FP_ENUM_P] using hqR
  have hmu_loc : ∀ j, j + 1 < q →
      |(muLoc 46 MU a (j + 1) j : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ 502 / 1000 := fun j hj => by
    have h1 := hmu_diff j hj
    have h2 := hmu j hj
    have htri := abs_sub_abs_le_abs_sub ((muLoc 46 MU a (j + 1) j : ℝ) / (2 : ℝ) ^ FP_ENUM_P)
      ((MU (a + j + 1) (a + j) : ℝ) / (2 : ℝ) ^ FP_P)
    have hsmall : (1 : ℝ) / (2 : ℝ) ^ 192 ≤ 5 / 10000 := by norm_num
    linarith
  have hd_ge176 : ∀ r < q, (2 : ℝ) ^ 176 ≤ (dLocClamp sh_D D a r : ℝ) := fun r hr => by
    exact_mod_cast dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo r hr)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    simp only [Nat.zero_add, Nat.sub_zero] at hj ⊢
    exact hmu_loc j hj
  · intro j hj
    simp only [Nat.zero_add, Nat.sub_zero] at hj ⊢
    set mu_l : ℝ := (muLoc 46 MU a (j + 1) j : ℝ) / (2 : ℝ) ^ FP_ENUM_P
    set mu_g : ℝ := (MU (a + j + 1) (a + j) : ℝ) / (2 : ℝ) ^ FP_P
    have hml_b := hmu_loc j hj
    have hmg_b := hmu j hj
    have hmd := hmu_diff j hj
    have hmu_sq : mu_g ^ 2 ≤ mu_l ^ 2 + 1 / 10000 := by
      have h1 := (abs_le.mp hmd).1; have h2 := (abs_le.mp hmd).2
      have h3 := (abs_le.mp hml_b).1; have h4 := (abs_le.mp hml_b).2
      have h5 := (abs_le.mp hmg_b).1; have h6 := (abs_le.mp hmg_b).2
      have hsmall : (1 : ℝ) / (2 : ℝ) ^ 192 ≤ 1 / 100000 := by norm_num
      nlinarith
    have hcoeff_pos : (0 : ℝ) < 945 / 1000 - mu_l ^ 2 := by
      have h1 := (abs_le.mp hml_b).1; have h2 := (abs_le.mp hml_b).2; nlinarith
    by_cases hcl1 : dLoc sh_D D a (j + 1) < (2 : Int) ^ 352
    · -- j+1 is unclamped
      have hd1_eq : dLocClamp sh_D D a (j + 1) = dLoc sh_D D a (j + 1) := dLocClamp_eq_dLoc hcl1
      rw [hd1_eq]
      have hd0_le : (dLocClamp sh_D D a j : ℝ) ≤ (D (a + j) : ℝ) / (2 : ℝ) ^ (64 * sh_D) := by
        have hI : dLocClamp sh_D D a j ≤ dLoc sh_D D a j := min_le_left _ _
        have hR : (dLocClamp sh_D D a j : ℝ) ≤ (dLoc sh_D D a j : ℝ) := by exact_mod_cast hI
        exact hR.trans (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := j)).2
      have hd1_lb : (D (a + j + 1) : ℝ) / (2 : ℝ) ^ (64 * sh_D) - 1 < (dLoc sh_D D a (j + 1) : ℝ) := by
        have h := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := j + 1)).1
        rwa [show a + (j + 1) = a + j + 1 by omega] at h
      have hlov_div : (946 / 1000 : ℝ) * ((D (a + j) : ℝ) / (2 : ℝ) ^ (64 * sh_D)) ≤
          mu_g ^ 2 * ((D (a + j) : ℝ) / (2 : ℝ) ^ (64 * sh_D)) +
            (D (a + j + 1) : ℝ) / (2 : ℝ) ^ (64 * sh_D) := by
        have h1 := div_le_div_of_nonneg_right (hlov j hj) h2sh.le
        rw [add_div, mul_div_assoc, mul_div_assoc] at h1; exact h1
      have hDj_big : (10000 : ℝ) ≤ (D (a + j) : ℝ) / (2 : ℝ) ^ (64 * sh_D) := by
        have h1 := hd_ge176 j (by omega)
        have h2 : (10000 : ℝ) ≤ (2 : ℝ) ^ 176 := by norm_num
        linarith
      have hstep : (945 / 1000 - mu_l ^ 2) * ((D (a + j) : ℝ) / (2 : ℝ) ^ (64 * sh_D)) ≤
          (dLoc sh_D D a (j + 1) : ℝ) := by nlinarith
      have hstep2 : (945 / 1000 - mu_l ^ 2) * (dLocClamp sh_D D a j : ℝ) ≤
          (945 / 1000 - mu_l ^ 2) * ((D (a + j) : ℝ) / (2 : ℝ) ^ (64 * sh_D)) :=
        mul_le_mul_of_nonneg_left hd0_le hcoeff_pos.le
      linarith
    · -- j+1 is clamped -> dLocClamp (j+1) = 2^352 >= dLocClamp j
      have hd1_eq : dLocClamp sh_D D a (j + 1) = (2 : Int) ^ 352 := min_eq_right (not_lt.mp hcl1)
      have hd0_le : (dLocClamp sh_D D a j : ℝ) ≤ (dLocClamp sh_D D a (j + 1) : ℝ) := by
        rw [hd1_eq]
        have hI : dLocClamp sh_D D a j ≤ (2 : Int) ^ 352 := min_le_right _ _
        exact_mod_cast hI
      have hd0_nn : (0 : ℝ) ≤ (dLocClamp sh_D D a j : ℝ) := le_trans (by positivity) (hd_ge176 j (by omega))
      nlinarith [sq_nonneg mu_l]
  · intro j hj
    simp only [Nat.zero_add, Nat.sub_zero] at hj ⊢
    by_cases hcl1 : dLoc sh_D D a (j + 1) < (2 : Int) ^ 352
    · rw [dLocClamp_eq_dLoc hcl1]
      have hd0_le : (dLocClamp sh_D D a j : ℝ) ≤ (D (a + j) : ℝ) / (2 : ℝ) ^ (64 * sh_D) := by
        have hI : dLocClamp sh_D D a j ≤ dLoc sh_D D a j := min_le_left _ _
        have hR : (dLocClamp sh_D D a j : ℝ) ≤ (dLoc sh_D D a j : ℝ) := by exact_mod_cast hI
        exact hR.trans (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := j)).2
      have hd1_lb : (D (a + j + 1) : ℝ) / (2 : ℝ) ^ (64 * sh_D) - 1 < (dLoc sh_D D a (j + 1) : ℝ) := by
        have h := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := j + 1)).1
        rwa [show a + (j + 1) = a + j + 1 by omega] at h
      have ha_div : (D (a + j) : ℝ) / (2 : ℝ) ^ (64 * sh_D) ≤
          (1439 / 1000 : ℝ) * ((D (a + j + 1) : ℝ) / (2 : ℝ) ^ (64 * sh_D)) := by
        have h1 := div_le_div_of_nonneg_right (halpha j hj) h2sh.le
        rw [mul_div_assoc] at h1; exact h1
      have hd1_big : (10000 : ℝ) ≤ (dLoc sh_D D a (j + 1) : ℝ) := by
        have h1 := hd_ge176 (j + 1) hj
        rw [dLocClamp_eq_dLoc hcl1] at h1
        have h2 : (10000 : ℝ) ≤ (2 : ℝ) ^ 176 := by norm_num
        linarith
      linarith
    · have hd1_eq : dLocClamp sh_D D a (j + 1) = (2 : Int) ^ 352 := min_eq_right (not_lt.mp hcl1)
      have hd0_le : (dLocClamp sh_D D a j : ℝ) ≤ (dLocClamp sh_D D a (j + 1) : ℝ) := by
        rw [hd1_eq]
        have hI : dLocClamp sh_D D a j ≤ (2 : Int) ^ 352 := min_le_right _ _
        exact_mod_cast hI
      have hd0_nn : (0 : ℝ) ≤ (dLocClamp sh_D D a j : ℝ) := le_trans (by positivity) (hd_ge176 j (by omega))
      linarith

/-! ## Section 3: No Clamped Index Before CE-Clamp Prefix `m0` (`clamped_m0_impossible`) -/

private theorem ceGamma_le_gammaBar_160 {r0 : Nat} (hr2 : 2 ≤ r0) (hr160 : r0 ≤ 160) :
    ceGammaNum144 r0 * 10049 * 100000 <
      1024 * 10000 * 1012 * gammaBarCENum160 r0 * 110 / 100000 := by
  have hall : (List.range 161).all (fun r => decide (r < 2 ∨
      ceGammaNum144 r * 10049 * 100000 < 1024 * 10000 * 1012 * gammaBarCENum160 r * 110 / 100000)) = true := by decide
  have h1 := of_decide_eq_true (List.all_eq_true.mp hall r0 (List.mem_range.mpr (by omega)))
  omega

private theorem gammaBarCENum160_mono {r0 m0 : Nat} (hr2 : 2 ≤ r0) (hrm : r0 ≤ m0) (hm160 : m0 ≤ 160) :
    gammaBarCENum160 r0 ≤ gammaBarCENum160 m0 := by
  have hstep : ∀ m, 2 ≤ m → m < 160 → gammaBarCENum160 m ≤ gammaBarCENum160 (m + 1) := by
    have hall : (List.range 160).all (fun m => decide (m < 2 ∨ gammaBarCENum160 m ≤ gammaBarCENum160 (m + 1))) = true := by decide
    intro m hm2 hm160
    have h1 := of_decide_eq_true (List.all_eq_true.mp hall m (List.mem_range.mpr hm160))
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrm
  induction d with
  | zero => exact le_rfl
  | succ k ih =>
    have h1 := hstep (r0 + k) (by omega) (by omega)
    have h2 : r0 + k + 1 = r0 + (k + 1) := by omega
    rw [h2] at h1
    exact le_trans (ih (by omega) (by omega)) h1

private theorem ce_gap_lt {m0 r0 : Nat} (hm0 : m0 ≤ 160) (hr2 : 2 ≤ r0) (hrm : r0 < m0) :
    ((ceGammaNum144 r0 : ℝ) / 1024) * (10049 / 10000 : ℝ) <
      (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) * (110 / 100 : ℝ) := by
  have hN := ceGamma_le_gammaBar_160 hr2 (by omega)
  have hmono := gammaBarCENum160_mono hr2 (by omega) hm0
  have hN2 : ceGammaNum144 r0 * 10049 * 100000 * 100000 <
      1024 * 10000 * 1012 * gammaBarCENum160 m0 * 110 := by
    have hm1 : 1024 * 10000 * 1012 * gammaBarCENum160 r0 ≤ 1024 * 10000 * 1012 * gammaBarCENum160 m0 :=
      Nat.mul_le_mul_left (1024 * 10000 * 1012) hmono
    have hm2 : 1024 * 10000 * 1012 * gammaBarCENum160 r0 * 110 ≤
        1024 * 10000 * 1012 * gammaBarCENum160 m0 * 110 := Nat.mul_le_mul_right 110 hm1
    have hlt1 : ceGammaNum144 r0 * 10049 * 100000 * 100000 <
        (1024 * 10000 * 1012 * gammaBarCENum160 r0 * 110 / 100000) * 100000 :=
      Nat.mul_lt_mul_of_pos_right hN (by decide)
    have hle2 : (1024 * 10000 * 1012 * gammaBarCENum160 r0 * 110 / 100000) * 100000 ≤
        1024 * 10000 * 1012 * gammaBarCENum160 r0 * 110 := Nat.div_mul_le_self _ _
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt1 hle2) hm2
  have hR : ((ceGammaNum144 r0 : ℝ) * 10049 * 100000 * 100000) <
      1024 * 10000 * 1012 * (gammaBarCENum160 m0 : ℝ) * 110 := by
    have h := Nat.cast_lt (α := ℝ).mpr hN2
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h; exact h
  unfold gammaBarRatCE160
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
  have hpos : (0 : ℝ) < 1024 * 10000 * 100000 * 100000 := by norm_num
  have h1 := div_lt_div_of_pos_right hR hpos
  have hl : ((ceGammaNum144 r0 : ℝ) * 10049 * 100000 * 100000) / (1024 * 10000 * 100000 * 100000) =
      ((ceGammaNum144 r0 : ℝ) / 1024) * (10049 / 10000 : ℝ) := by ring
  have hr : (1024 * 10000 * 1012 * (gammaBarCENum160 m0 : ℝ) * 110) / (1024 * 10000 * 100000 * 100000) =
      (1012 / 1000 : ℝ) * ((gammaBarCENum160 m0 : ℝ) / 100000) * (110 / 100 : ℝ) := by ring
  rwa [hl, hr] at h1

private theorem gammaBarRatCE160_ge_one {m0 : Nat} (hm2 : 2 ≤ m0) (hm160 : m0 ≤ 160) :
    (1 : ℝ) ≤ (gammaBarRatCE160 m0 : ℝ) := by
  have hN : ∀ m ≤ 160, 2 ≤ m → 100000 ≤ gammaBarCENum160 m := by
    have hall : (List.range 161).all (fun m => decide (m < 2 ∨ 100000 ≤ gammaBarCENum160 m)) = true := by decide
    intro m hm hm2
    have hmem : m ∈ List.range 161 := List.mem_range.mpr (by omega)
    have h1 := of_decide_eq_true (List.all_eq_true.mp hall m hmem)
    omega
  have hR : (100000 : ℝ) ≤ (gammaBarCENum160 m0 : ℝ) := by exact_mod_cast hN m0 hm160 hm2
  unfold gammaBarRatCE160; push_cast; linarith

private theorem rpow_96_div_160_ge : (110 / 100 : ℝ) ≤ ((2 : ℝ) ^ 96) ^ ((1 : ℝ) / (160 : ℝ)) := by
  have hpow : (110 / 100 : ℝ) ^ 160 ≤ (2 : ℝ) ^ 96 := by norm_num
  have h1 := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (160 : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 110 / 100),
      show ((160 : ℕ) : ℝ) * ((1 : ℝ) / 160) = 1 by norm_num, Real.rpow_one] at h1
  exact h1

private theorem prod_rpow_div_const_loc {m : Nat} {f : Nat → ℝ} {c : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hf : ∀ j < m, 0 < f j) :
    (∏ j ∈ Finset.range m, f j) ^ ((1 : ℝ) / (m : ℝ)) / c =
      (∏ j ∈ Finset.range m, (f j / c)) ^ ((1 : ℝ) / (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, f j :=
    Finset.prod_nonneg fun j hj => (hf j (Finset.mem_range.mp hj)).le
  have hc_rpow : c = (c ^ m) ^ ((1 : ℝ) / (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_one_div_cancel hm_ne, Real.rpow_one]
  conv_lhs => rw [hc_rpow]
  rw [← Real.div_rpow hprod_nn (pow_nonneg hc.le m)]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]

theorem clamped_m0_impossible {sh_D a q m0 : Nat} {D : Nat → Int} {R0 : Int}
    (hq : q ≤ FP_MAX_Q) (hm2 : 2 ≤ m0) (hmq : m0 ≤ q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lo : ∀ j < q, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ))
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hR0_le : R0 ≤ fpRem0 (dLocClamp sh_D D a 0))
    (hR0_ub : ∀ m, 2 ≤ m → m ≤ q →
      (R0 : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
        (∏ j ∈ Finset.range m, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))
    (hR0_m0 : (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
      (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) :
    ∀ j < m0, dLoc sh_D D a j < (2 : Int) ^ 352 := by
  have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
  have h0_eq : dLocClamp sh_D D a 0 = dLoc sh_D D a 0 :=
    dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
  have hd_pos : ∀ j < q, (0 : ℝ) < (dLocClamp sh_D D a j : ℝ) := fun j hj => by
    have hI := dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo j hj)
    have hR : (2 : ℝ) ^ 176 ≤ (dLocClamp sh_D D a j : ℝ) := by exact_mod_cast hI
    linarith [show (0 : ℝ) < (2 : ℝ) ^ 176 by positivity]
  have hd0_pos : (0 : ℝ) < (dLocClamp sh_D D a 0 : ℝ) := hd_pos 0 (by omega)
  have hR0_div_le : (R0 : ℝ) / (dLocClamp sh_D D a 0 : ℝ) ≤ 10011 / 10000 := by
    have hrem : (fpRem0 (dLocClamp sh_D D a 0) : ℝ) ≤ (10011 / 10000 : ℝ) * (dLocClamp sh_D D a 0 : ℝ) := by
      unfold fpRem0
      have hI : 1000 * ((1001 * dLocClamp sh_D D a 0) / 1000) ≤ 1001 * dLocClamp sh_D D a 0 := by
        have hm := Int.mul_ediv_add_emod (1001 * dLocClamp sh_D D a 0) 1000
        have hnn := Int.emod_nonneg (1001 * dLocClamp sh_D D a 0) (by decide : (1000 : Int) ≠ 0)
        linarith
      have hR : (1000 : ℝ) * (((1001 * dLocClamp sh_D D a 0) / 1000 : Int) : ℝ) ≤
          1001 * (dLocClamp sh_D D a 0 : ℝ) := by exact_mod_cast hI
      have hbig : (10000 : ℝ) ≤ (dLocClamp sh_D D a 0 : ℝ) := by
        rw [h0_eq]; have : (2 : ℝ) ^ 192 ≤ (dLoc sh_D D a 0 : ℝ) := by exact_mod_cast hlb0
        linarith [show (10000 : ℝ) ≤ (2 : ℝ) ^ 192 by norm_num]
      push_cast; linarith
    have h1 : (R0 : ℝ) ≤ (10011 / 10000 : ℝ) * (dLocClamp sh_D D a 0 : ℝ) :=
      (Int.cast_le.mpr hR0_le).trans hrem
    exact (div_le_iff₀ hd0_pos).mpr h1
  by_contra hnot
  push_neg at hnot
  let S : Finset ℕ := (Finset.range m0).filter (fun j => (2 : Int) ^ 352 ≤ dLoc sh_D D a j)
  have hSne : S.Nonempty := by
    rcases hnot with ⟨j, hjm, hge⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hge⟩⟩
  let r0 := S.min' hSne
  have hr0_mem := S.min'_mem hSne
  have hr0_lt : r0 < m0 := Finset.mem_range.mp (Finset.mem_filter.mp hr0_mem).1
  have hr0_cl : (2 : Int) ^ 352 ≤ dLoc sh_D D a r0 := (Finset.mem_filter.mp hr0_mem).2
  have hr0_ne0 : r0 ≠ 0 := by
    intro h0; rw [h0] at hr0_cl
    have : (2 : Int) ^ 352 < (2 : Int) ^ 256 := lt_of_le_of_lt hr0_cl hub0
    omega
  set f : Nat → ℝ := fun j => (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ)
  have hf_pos : ∀ j < q, 0 < f j := fun j hj => div_pos (hd_pos j hj) hd0_pos
  have hf_tail : ∀ t, r0 ≤ t → t < m0 → (2 : ℝ) ^ 12 ≤ f t := fun t ht1 ht2 => by
    have h := (dLocClamp_clamped_tail hq ht1 (by omega) hD_pos hD_lll hlb0 hub0 hr0_cl).1
    dsimp [f]; exact (le_div_iff₀ hd0_pos).mpr h
  have hQ_lb : (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
      (∏ j ∈ Finset.range m0, f j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hR0_m0 hd0_pos.le
    rwa [mul_div_assoc, prod_rpow_div_const_loc (by omega) hd0_pos (fun j hj => hd_pos j (by omega))] at h1
  have hgb1 : (1 : ℝ) ≤ (gammaBarRatCE160 m0 : ℝ) :=
    gammaBarRatCE160_ge_one hm2 (by unfold FP_MAX_Q at hq; omega)
  have hsplit : ∏ j ∈ Finset.range m0, f j =
      (∏ j ∈ Finset.range r0, f j) * (∏ j ∈ Finset.Ico r0 m0, f j) := by
    have h1 : Finset.range m0 = Finset.range r0 ∪ Finset.Ico r0 m0 := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [h1, Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  have htail_ge : (2 : ℝ) ^ 96 ≤ ∏ j ∈ Finset.Ico r0 m0, f j := by
    have hfr0 : (2 : ℝ) ^ 96 ≤ f r0 := by
      dsimp [f]
      rw [dLocClamp_eq_pow352 hr0_cl, h0_eq, le_div_iff₀ (by rwa [← h0_eq])]
      have h0_lt : (dLoc sh_D D a 0 : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast hub0
      have hcast : (((2 : Int) ^ 352 : Int) : ℝ) = (2 : ℝ) ^ 352 := by push_cast; rfl
      rw [hcast, show (2 : ℝ) ^ 352 = (2 : ℝ) ^ 96 * (2 : ℝ) ^ 256 by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_left h0_lt.le (by positivity)
    have hmem : r0 ∈ Finset.Ico r0 m0 := Finset.mem_Ico.mpr ⟨le_rfl, hr0_lt⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    have hrest : (1 : ℝ) ≤ ∏ j ∈ (Finset.Ico r0 m0).erase r0, f j := by
      have h1 : ∏ _j ∈ (Finset.Ico r0 m0).erase r0, (1 : ℝ) ≤ ∏ j ∈ (Finset.Ico r0 m0).erase r0, f j :=
        Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun j hj => by
          have hj' := Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)
          exact (show (1 : ℝ) ≤ (2 : ℝ) ^ 12 by norm_num).trans (hf_tail j hj'.1 hj'.2)
      simpa using h1
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 96 by positivity]
  have h96_rpow : (110 / 100 : ℝ) ≤ ((2 : ℝ) ^ 96) ^ ((1 : ℝ) / (m0 : ℝ)) := by
    have hexp : (1 : ℝ) / (160 : ℝ) ≤ (1 : ℝ) / (m0 : ℝ) := by
      have hmR : (m0 : ℝ) ≤ 160 := by unfold FP_MAX_Q at hq; exact_mod_cast (le_trans hmq hq)
      exact one_div_le_one_div_of_le (by positivity) hmR
    exact rpow_96_div_160_ge.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  set P : ℝ := ∏ j ∈ Finset.range r0, f j
  have hP_pos : 0 < P := Finset.prod_pos fun j hj => hf_pos j (by have := Finset.mem_range.mp hj; omega)
  by_cases hP1 : 1 ≤ P
  · have hQ_ge : (2 : ℝ) ^ 96 ≤ ∏ j ∈ Finset.range m0, f j := by
      rw [hsplit]; nlinarith
    have hQr_ge : (110 / 100 : ℝ) ≤ (∏ j ∈ Finset.range m0, f j) ^ ((1 : ℝ) / (m0 : ℝ)) :=
      h96_rpow.trans (Real.rpow_le_rpow (by positivity) hQ_ge (by positivity))
    have hcontra : (1012 / 1000 : ℝ) * 1 * (110 / 100 : ℝ) ≤ (R0 : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := by
      have h1 : (1012 / 1000 : ℝ) * 1 * (110 / 100 : ℝ) ≤
          (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) * (∏ j ∈ Finset.range m0, f j) ^ ((1 : ℝ) / (m0 : ℝ)) := by
        nlinarith
      exact h1.trans hQ_lb
    linarith
  · push_neg at hP1
    have hr0_ge2 : 2 ≤ r0 := by
      by_contra hlt2
      have hr0_eq1 : r0 = 1 := by omega
      have hP_eq1 : P = 1 := by
        dsimp [P, f]; rw [hr0_eq1, Finset.prod_range_one, div_self hd0_pos.ne']
      linarith
    have hP_rpow : P ^ ((1 : ℝ) / (r0 : ℝ)) ≤ P ^ ((1 : ℝ) / (m0 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_ge hP_pos hP1.le
      have hrmR : (r0 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hr0_lt.le
      exact one_div_le_one_div_of_le (by positivity) hrmR
    have hQ_ge : P * (2 : ℝ) ^ 96 ≤ ∏ j ∈ Finset.range m0, f j := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left htail_ge hP_pos.le
    have hQr_ge : P ^ ((1 : ℝ) / (r0 : ℝ)) * (110 / 100 : ℝ) ≤
        (∏ j ∈ Finset.range m0, f j) ^ ((1 : ℝ) / (m0 : ℝ)) := by
      calc P ^ ((1 : ℝ) / (r0 : ℝ)) * (110 / 100 : ℝ)
          ≤ P ^ ((1 : ℝ) / (m0 : ℝ)) * ((2 : ℝ) ^ 96) ^ ((1 : ℝ) / (m0 : ℝ)) :=
            mul_le_mul hP_rpow h96_rpow (by positivity) (Real.rpow_nonneg hP_pos.le _)
        _ = (P * (2 : ℝ) ^ 96) ^ ((1 : ℝ) / (m0 : ℝ)) :=
            (Real.mul_rpow hP_pos.le (by positivity)).symm
        _ ≤ (∏ j ∈ Finset.range m0, f j) ^ ((1 : ℝ) / (m0 : ℝ)) :=
            Real.rpow_le_rpow (mul_nonneg hP_pos.le (by positivity)) hQ_ge (by positivity)
    have hR0_r0 : (R0 : ℝ) / (dLocClamp sh_D D a 0 : ℝ) ≤
        ((ceGammaNum144 r0 : ℝ) / 1024) * (10049 / 10000 : ℝ) * P ^ ((1 : ℝ) / (r0 : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right (hR0_ub r0 hr0_ge2 (by omega)) hd0_pos.le
      rwa [mul_div_assoc, prod_rpow_div_const_loc (by omega) hd0_pos (fun j hj => hd_pos j (by omega))] at h1
    have hgap := ce_gap_lt (by unfold FP_MAX_Q at hq; omega) hr0_ge2 hr0_lt
    have hPr_pos : 0 < P ^ ((1 : ℝ) / (r0 : ℝ)) := Real.rpow_pos_of_pos hP_pos _
    have hstrict : ((ceGammaNum144 r0 : ℝ) / 1024) * (10049 / 10000 : ℝ) * P ^ ((1 : ℝ) / (r0 : ℝ)) <
        (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) * (110 / 100 : ℝ) * P ^ ((1 : ℝ) / (r0 : ℝ)) :=
      mul_lt_mul_of_pos_right hgap hPr_pos
    have hle2 : (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) * (110 / 100 : ℝ) * P ^ ((1 : ℝ) / (r0 : ℝ)) ≤
        (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) * (∏ j ∈ Finset.range m0, f j) ^ ((1 : ℝ) / (m0 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hQr_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1012 / 1000) (by linarith : (0 : ℝ) ≤ (gammaBarRatCE160 m0 : ℝ)))
      linarith
    linarith

/-! ## Section 4: Clamped `RMChernoffProfile` Transport (`build_enum_hch_loc`) -/

private theorem theta3_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hlt)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n ≤ n * n := Nat.le_mul_self n
      exact_mod_cast (by simpa [pow_two] using this)
    nlinarith
  refine Summable.of_nat_of_neg_add_one hnat ?_
  exact (hnat.comp_injective Nat.succ_injective).congr fun n => by
    dsimp only [Function.comp_apply]; push_cast; ring_nf

private theorem theta3_anti_loc {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (hle : a₁ ≤ a₂) :
    theta3 a₂ ≤ theta3 a₁ := by
  unfold theta3
  exact Summable.tsum_le_tsum (fun n => Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (n : ℝ)]))
    (theta3_summable (lt_of_lt_of_le ha₁ hle)) (theta3_summable ha₁)

private theorem theta3_sub_one_le {a : ℝ} (ha : 1 ≤ a) :
    theta3 a - 1 ≤ 4 * Real.exp (-a) := by
  have ha0 : 0 < a := by linarith
  have hnat : Summable (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hlt)
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have hsq : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    nlinarith
  have hgeom : ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * Real.exp (-a) := by
    have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hle1 : ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        ∑' n : ℕ, Real.exp (-a) * (Real.exp (-a)) ^ n := by
      refine Summable.tsum_le_tsum (fun n => ?_) hnat
        ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left _)
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      push_cast at hsq ⊢; nlinarith
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt] at hle1
    have he1 : Real.exp (-a) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos a) (by norm_num)).mpr (by linarith)
    have hden : (1 / 2 : ℝ) ≤ 1 - Real.exp (-a) := by linarith
    have hinv : (1 - Real.exp (-a))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [Real.exp_pos (-a)]
  have hsplit : theta3 a = 1 + 2 * ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    unfold theta3
    have hnat0 : Summable (fun n : ℕ => Real.exp (-a * ((n : ℤ) : ℝ) ^ 2)) :=
      (theta3_summable ha0).comp_injective Int.ofNat_injective
    have hneg0 : Summable (fun n : ℕ => Real.exp (-a * ((-(n + 1 : ℤ)) : ℝ) ^ 2)) :=
      (theta3_summable ha0).comp_injective (fun x y h => by omega)
    rw [tsum_of_nat_of_neg_add_one hnat0 hneg0, hnat0.tsum_eq_zero_add]
    have h0v : Real.exp (-a * (((0 : ℕ) : ℤ) : ℝ) ^ 2) = 1 := by simp
    have hpos_eq : (∑' n : ℕ, Real.exp (-a * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2)) =
        ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      simp only [Int.cast_natCast]
    have hneg_eq : (∑' n : ℕ, Real.exp (-a * (((-(↑n + 1) : ℤ) : ℝ) ^ 2))) =
        ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      congr 1; funext n; congr 1; push_cast; ring
    rw [h0v, hpos_eq, hneg_eq]; ring
  linarith

private theorem theta3_le_16000 {a : ℝ} (ha : 1 / 12000000 ≤ a) : theta3 a ≤ 16000 := by
  have hanti := theta3_anti_loc (a₁ := 1 / 12000000) (a₂ := a) (by norm_num) ha
  suffices h1 : theta3 (1 / 12000000) ≤ 16000 from hanti.trans h1
  set c : ℝ := 1 / 12000000
  have hc0 : 0 < c := by norm_num
  have hnat0 : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    have h := (theta3_summable hc0).comp_injective Int.ofNat_injective
    exact h.congr fun n => by simp [Function.comp_def]
  have hnat0Z : Summable (fun n : ℕ => Real.exp (-c * ((n : ℤ) : ℝ) ^ 2)) :=
    (theta3_summable hc0).comp_injective Int.ofNat_injective
  have hneg0 : Summable (fun n : ℕ => Real.exp (-c * ((-(n + 1 : ℤ)) : ℝ) ^ 2)) :=
    (theta3_summable hc0).comp_injective (fun x y h => by omega)
  have hsplit : theta3 c = 1 + 2 * ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    unfold theta3
    rw [tsum_of_nat_of_neg_add_one hnat0Z hneg0, hnat0Z.tsum_eq_zero_add]
    have h0v : Real.exp (-c * (((0 : ℕ) : ℤ) : ℝ) ^ 2) = 1 := by simp
    have hpos_eq : (∑' n : ℕ, Real.exp (-c * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2)) =
        ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      simp only [Int.cast_natCast]
    have hneg_eq : (∑' n : ℕ, Real.exp (-c * (((-(↑n + 1) : ℤ) : ℝ) ^ 2))) =
        ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      congr 1; funext n; congr 1; push_cast; ring
    rw [h0v, hpos_eq, hneg_eq]; ring
  rw [hsplit]
  have hnat1 : Summable (fun n : ℕ => Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr hnat0
  rw [← hnat1.sum_add_tsum_nat_add 7000]
  have hhead : ∑ n ∈ Finset.range 7000, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 7000 := by
    calc ∑ n ∈ Finset.range 7000, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ _n ∈ Finset.range 7000, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => Real.exp_le_one_iff.mpr (by nlinarith)
      _ = 7000 := by simp
  have hlt_r : Real.exp (-(1 / 1800 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have htail_le : ∑' n : ℕ, Real.exp (-c * ((n + 7000 + 1 : ℕ) : ℝ) ^ 2) ≤
      ∑' n : ℕ, Real.exp (-4) * (Real.exp (-(1 / 1800 : ℝ))) ^ n := by
    refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff 7000).mpr hnat1)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt_r).mul_left _)
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [c]; push_cast; nlinarith
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt_r] at htail_le
  have hexp1 : Real.exp (-4) ≤ 1 / 5 := by
    have h : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hexp2 : Real.exp (-(1 / 1800 : ℝ)) ≤ 1800 / 1801 := by
    have h : (1801 / 1800 : ℝ) ≤ Real.exp (1 / 1800 : ℝ) := by linarith [Real.add_one_le_exp (1 / 1800 : ℝ)]
    rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hinv2 : (1 - Real.exp (-(1 / 1800 : ℝ)))⁻¹ ≤ 1801 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have htail_num : ∑' n : ℕ, Real.exp (-c * ((n + 7000 + 1 : ℕ) : ℝ) ^ 2) ≤ 400 := by
    have h1 : Real.exp (-4) * (1 - Real.exp (-(1 / 1800 : ℝ)))⁻¹ ≤ (1 / 5) * 1801 :=
      mul_le_mul hexp1 hinv2 (by positivity) (by norm_num)
    linarith
  linarith

private theorem c_ge_quarter_of_fZ0 {a : ℝ} (ha : 0 < a) (h3 : theta3 a ≤ 3) :
    (1 / 4 : ℝ) ≤ a := by
  by_contra hlt; push_neg at hlt
  have hanti := theta3_anti_loc ha hlt.le
  -- `theta3 (1/4) ≥ 1 + 2 * exp(-1/4) + 2 * exp(-1) > 1 + 2*(3/4) + 2*(1/3) = 19/6 > 3`
  have hsub : ({(-2 : ℤ), -1, 0, 1, 2} : Finset ℤ).sum (fun n => Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ 2)) ≤
      theta3 (1 / 4) := by
    unfold theta3
    exact Summable.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le) (theta3_summable (by norm_num))
  have hsum_eq : ({(-2 : ℤ), -1, 0, 1, 2} : Finset ℤ).sum (fun n => Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ 2)) =
      1 + 2 * Real.exp (-(1 / 4 : ℝ)) + 2 * Real.exp (-1) := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, OfNat.ofNat_ne_zero,
      reduceCtorEq, or_self, not_false_eq_true, Int.reduceNeg, Int.reduceEq]
    have h0 : -(1 / 4 : ℝ) * 0 ^ 2 = 0 := by norm_num
    have h1 : -(1 / 4 : ℝ) * (-1) ^ 2 = -(1 / 4) := by norm_num
    have h2 : -(1 / 4 : ℝ) * 1 ^ 2 = -(1 / 4) := by norm_num
    have h3 : -(1 / 4 : ℝ) * (-2) ^ 2 = -1 := by norm_num
    have h4 : -(1 / 4 : ℝ) * 2 ^ 2 = -1 := by norm_num
    rw [h0, h1, h2, h3, h4, Real.exp_zero]; ring
  have he1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have he2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have h1 : Real.exp 1 ≤ 3 := by
      have h := Real.exp_one_lt_d9; linarith
    rw [Real.exp_neg]; exact (le_inv_comm₀ (by norm_num) (Real.exp_pos 1)).mpr (by linarith)
  linarith

private theorem exp_neg_pow_le {x : ℝ} {n : Nat} (hx : (n : ℝ) ≤ x) :
    Real.exp (-x) ≤ (1 / 2 : ℝ) ^ n := by
  have h1 : Real.exp (-x) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
  rw [h2] at h1
  exact h1.trans (pow_le_pow_left₀ (Real.exp_pos _).le h3 n)

private theorem rmChernoffHR_le_pow {fZ fPair : Nat → ℝ} {usePair : Nat → Bool}
    (hfZ_nn : ∀ u, 0 ≤ fZ u) (hfPair_nn : ∀ u, 0 ≤ fPair u)
    (hfZ_ub : ∀ u, fZ u ≤ 16000) (hfPair_ub : ∀ u, fPair u ≤ 16000 ^ 2) :
    ∀ u, rmChernoffHR fZ fPair usePair u ≤ (2 : ℝ) ^ (29 * u) := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    match u with
    | 0 => simp [rmChernoffHR]
    | 1 => simp [rmChernoffHR]; norm_num
    | 2 =>
      change 1 + fZ 1 ≤ (2 : ℝ) ^ 58
      linarith [hfZ_ub 1, show (16001 : ℝ) ≤ (2 : ℝ) ^ 58 by norm_num]
    | u + 3 =>
      unfold rmChernoffHR
      split_ifs
      · have ih1 := ih (u + 1) (by omega)
        have h1 : fPair (u + 1) * rmChernoffHR fZ fPair usePair (u + 1) ≤ (16000 : ℝ) ^ 2 * (2 : ℝ) ^ (29 * (u + 1)) :=
          mul_le_mul (hfPair_ub (u + 1)) ih1
            (le_trans zero_le_one (rmChernoffHR_ge_one fZ fPair usePair hfZ_nn hfPair_nn _)) (by norm_num)
        have h2 : (2 : ℝ) ^ (29 * (u + 3)) = (2 : ℝ) ^ 58 * (2 : ℝ) ^ (29 * (u + 1)) := by
          rw [← pow_add]; congr 1; omega
        have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (29 * (u + 1)) := one_le_pow₀ (by norm_num)
        rw [h2]; linarith [hfZ_ub (u + 2), show (1 + 16000 + (16000 : ℝ) ^ 2) ≤ (2 : ℝ) ^ 58 by norm_num]
      · have ih2 := ih (u + 2) (by omega)
        have h1 : fZ (u + 2) * rmChernoffHR fZ fPair usePair (u + 2) ≤ 16000 * (2 : ℝ) ^ (29 * (u + 2)) :=
          mul_le_mul (hfZ_ub (u + 2)) ih2
            (le_trans zero_le_one (rmChernoffHR_ge_one fZ fPair usePair hfZ_nn hfPair_nn _)) (by norm_num)
        have h2 : (2 : ℝ) ^ (29 * (u + 3)) = (2 : ℝ) ^ 29 * (2 : ℝ) ^ (29 * (u + 2)) := by
          rw [← pow_add]; congr 1; omega
        have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (29 * (u + 2)) := one_le_pow₀ (by norm_num)
        rw [h2]; linarith [show (16001 : ℝ) ≤ (2 : ℝ) ^ 29 by norm_num]

private theorem rmChernoffHR_scale {fZ1 fZ2 fPair1 fPair2 : Nat → ℝ} {usePair : Nat → Bool} {α : ℝ}
    (hα : 1 ≤ α)
    (hfZ1 : ∀ u, 0 ≤ fZ1 u) (hfPair1 : ∀ u, 0 ≤ fPair1 u)
    (hZ : ∀ u, fZ1 u ≤ α * fZ2 u) (hPair : ∀ u, fPair1 u ≤ α * fPair2 u) :
    ∀ u, rmChernoffHR fZ1 fPair1 usePair u ≤ α ^ u * rmChernoffHR fZ2 fPair2 usePair u := by
  have hfZ2 : ∀ u, 0 ≤ fZ2 u := fun u => by nlinarith [hfZ1 u, hZ u]
  have hfPair2 : ∀ u, 0 ≤ fPair2 u := fun u => by nlinarith [hfPair1 u, hPair u]
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    match u with
    | 0 => simp [rmChernoffHR]
    | 1 => simp [rmChernoffHR]; linarith
    | 2 =>
      change 1 + fZ1 1 ≤ α ^ 2 * (1 + fZ2 1)
      have h1 : α ≤ α ^ 2 := by nlinarith
      nlinarith [hZ 1, hfZ2 1]
    | u + 3 =>
      unfold rmChernoffHR
      have hα_pos : 0 < α := by linarith
      have hpow_ge1 : 1 ≤ α ^ (u + 3) := one_le_pow₀ hα
      have hpow_ge_a : α ≤ α ^ (u + 3) := by
        calc α = α ^ 1 := (pow_one α).symm
          _ ≤ α ^ (u + 3) := pow_le_pow_right₀ hα (by omega)
      have hpow_split2 : α * α ^ (u + 1) ≤ α ^ (u + 3) := by
        calc α * α ^ (u + 1) = α ^ (u + 2) := by ring
          _ ≤ α ^ (u + 3) := pow_le_pow_right₀ hα (by omega)
      have hpow_split1 : α * α ^ (u + 2) = α ^ (u + 3) := by ring
      split_ifs
      · have ih1 := ih (u + 1) (by omega)
        have hH2_nn : 0 ≤ rmChernoffHR fZ2 fPair2 usePair (u + 1) :=
          le_trans zero_le_one (rmChernoffHR_ge_one fZ2 fPair2 usePair hfZ2 hfPair2 _)
        have h1 : fPair1 (u + 1) * rmChernoffHR fZ1 fPair1 usePair (u + 1) ≤
            (α * fPair2 (u + 1)) * (α ^ (u + 1) * rmChernoffHR fZ2 fPair2 usePair (u + 1)) :=
          mul_le_mul (hPair (u + 1)) ih1
            (le_trans zero_le_one (rmChernoffHR_ge_one fZ1 fPair1 usePair hfZ1 hfPair1 _))
            (mul_nonneg hα_pos.le (hfPair2 (u + 1)))
        have h2 : (α * fPair2 (u + 1)) * (α ^ (u + 1) * rmChernoffHR fZ2 fPair2 usePair (u + 1)) =
            (α * α ^ (u + 1)) * (fPair2 (u + 1) * rmChernoffHR fZ2 fPair2 usePair (u + 1)) := by ring
        have h3 : (α * α ^ (u + 1)) * (fPair2 (u + 1) * rmChernoffHR fZ2 fPair2 usePair (u + 1)) ≤
            α ^ (u + 3) * (fPair2 (u + 1) * rmChernoffHR fZ2 fPair2 usePair (u + 1)) :=
          mul_le_mul_of_nonneg_right hpow_split2 (mul_nonneg (hfPair2 (u + 1)) hH2_nn)
        have h4 : fZ1 (u + 2) ≤ α ^ (u + 3) * fZ2 (u + 2) :=
          (hZ (u + 2)).trans (mul_le_mul_of_nonneg_right hpow_ge_a (hfZ2 (u + 2)))
        linarith
      · have ih2 := ih (u + 2) (by omega)
        have hH2_nn : 0 ≤ rmChernoffHR fZ2 fPair2 usePair (u + 2) :=
          le_trans zero_le_one (rmChernoffHR_ge_one fZ2 fPair2 usePair hfZ2 hfPair2 _)
        have h1 : fZ1 (u + 2) * rmChernoffHR fZ1 fPair1 usePair (u + 2) ≤
            (α * fZ2 (u + 2)) * (α ^ (u + 2) * rmChernoffHR fZ2 fPair2 usePair (u + 2)) :=
          mul_le_mul (hZ (u + 2)) ih2
            (le_trans zero_le_one (rmChernoffHR_ge_one fZ1 fPair1 usePair hfZ1 hfPair1 _))
            (mul_nonneg hα_pos.le (hfZ2 (u + 2)))
        have h2 : (α * fZ2 (u + 2)) * (α ^ (u + 2) * rmChernoffHR fZ2 fPair2 usePair (u + 2)) =
            α ^ (u + 3) * (fZ2 (u + 2) * rmChernoffHR fZ2 fPair2 usePair (u + 2)) := by
          rw [← hpow_split1]; ring
        linarith

private theorem rmChernoffSR_scale_add {fZ1 fZ2 fP1 fP2 fPair1 fPair2 : Nat → ℝ}
    {usePair : Nat → Bool} {α eps : ℝ}
    (hα : 1 ≤ α) (heps : 0 ≤ eps)
    (hfZ2 : ∀ u, 0 ≤ fZ2 u) (hfP2 : ∀ u, 0 ≤ fP2 u) (hfPair2 : ∀ u, 0 ≤ fPair2 u)
    (hP_add : ∀ u, fP1 (u + 1) * rmChernoffHR fZ1 fPair1 usePair (u + 1) ≤
      α ^ (u + 1) * (fP2 (u + 1) * rmChernoffHR fZ2 fPair2 usePair (u + 1)) + eps) :
    ∀ u, rmChernoffSR fZ1 fP1 fPair1 usePair u ≤
      α ^ (u + 1) * rmChernoffSR fZ2 fP2 fPair2 usePair u + (u : ℝ) * eps := by
  intro u
  induction u with
  | zero => simp [rmChernoffSR]; linarith
  | succ m ih =>
    unfold rmChernoffSR
    have hpow_ge1 : 1 ≤ α ^ (m + 2) := one_le_pow₀ hα
    have hpow_mono : α ^ (m + 1) ≤ α ^ (m + 2) := pow_le_pow_right₀ hα (by omega)
    have hS2_nn : 0 ≤ rmChernoffSR fZ2 fP2 fPair2 usePair m :=
      le_trans zero_le_one (rmChernoffSR_ge_one fZ2 fP2 fPair2 usePair hfZ2 hfP2 hfPair2 m)
    have hH2_nn : 0 ≤ rmChernoffHR fZ2 fPair2 usePair (m + 1) :=
      le_trans zero_le_one (rmChernoffHR_ge_one fZ2 fPair2 usePair hfZ2 hfPair2 (m + 1))
    have hterm_nn : 0 ≤ fP2 (m + 1) * rmChernoffHR fZ2 fPair2 usePair (m + 1) :=
      mul_nonneg (hfP2 (m + 1)) hH2_nn
    have h1 := hP_add m
    have h2 : α ^ (m + 1) * rmChernoffSR fZ2 fP2 fPair2 usePair m ≤
        α ^ (m + 2) * rmChernoffSR fZ2 fP2 fPair2 usePair m :=
      mul_le_mul_of_nonneg_right hpow_mono hS2_nn
    have h3 : α ^ (m + 1) * (fP2 (m + 1) * rmChernoffHR fZ2 fPair2 usePair (m + 1)) ≤
        α ^ (m + 2) * (fP2 (m + 1) * rmChernoffHR fZ2 fPair2 usePair (m + 1)) :=
      mul_le_mul_of_nonneg_right hpow_mono hterm_nn
    push_cast
    linarith

/-- Transport `RMChernoffProfile q gsRatio` (`ch.c ≤ 50`, `ch.fZ 0 ≤ 3`, `q ≤ 144`) to `fpRatio`
where `gsRatio 0 ≤ 150`, each index `j < q` is EITHER unclamped (`(999999/1000000) * gsRatio j ≤ fpRatio j`)
OR clamped (`2^90 ≤ fpRatio j`), and every index satisfies `1 / 15000 ≤ fpRatio j`. -/
theorem rmChernoffProfile_transport_clamped {q : Nat} {gsRatio fpRatio : Nat → ℝ}
    (hq : q ≤ FP_MAX_Q) (hq1 : 1 ≤ q)
    (ch : RMChernoffProfile q gsRatio) (hc50 : ch.c ≤ 50) (hfZ0 : ch.fZ 0 ≤ 3)
    (hgs0_ub : gsRatio 0 ≤ 150)
    (hpos : ∀ j < q, 0 < gsRatio j)
    (hfp_lo : ∀ j < q, (1 / 15000 : ℝ) ≤ fpRatio j)
    (hpert_or_cl : ∀ j < q,
      (999998 / 1000000 : ℝ) * gsRatio j ≤ fpRatio j ∨ (2 : ℝ) ^ 90 ≤ fpRatio j)
    (hpair_cl : ∀ j, j + 1 < q →
      ((2 : ℝ) ^ 90 ≤ fpRatio j ∨ (2 : ℝ) ^ 90 ≤ fpRatio (j + 1)) →
      (2 : ℝ) ^ 35 ≤ Real.sqrt (fpRatio j * fpRatio (j + 1))) :
    ∃ ch' : RMChernoffProfile q fpRatio,
      ch'.c ≤ 55 ∧ ch'.fZ 0 ≤ 3 ∧ ch'.nodeUB ≤ ((1001 * ch.nodeUB + 999) / 1000) := by
  let c' : ℝ := ch.c * (1000000 / 999998 : ℝ)
  have hc'_pos : 0 < c' := mul_pos ch.hc_pos (by norm_num)
  have hc'_le55 : c' ≤ 55 := by dsimp only [c']; linarith
  have hc_ge : (1 / 600 : ℝ) ≤ ch.c := by
    have h0 := (ch.hfZ 0 (by omega)).trans hfZ0
    have h1 := c_ge_quarter_of_fZ0 (mul_pos ch.hc_pos (hpos 0 (by omega))) h0
    nlinarith [ch.hc_pos]
  have hc'_ge : (1 / 600 : ℝ) ≤ c' := by dsimp only [c']; linarith
  have hfp_pos : ∀ j < q, 0 < fpRatio j := fun j hj => lt_of_lt_of_le (by norm_num) (hfp_lo j hj)
  let fZ' : Nat → ℝ := fun u => if u < q then theta3 (c' * fpRatio u) else 0
  let fP' : Nat → ℝ := fun u => if u < q then (theta3 (c' * fpRatio u) - 1) / 2 else 0
  let fPair' : Nat → ℝ := fun u =>
    if u + 1 < q then
      max ((theta3 (c' * Real.sqrt (fpRatio u * fpRatio (u + 1)))) ^ 2)
          (theta3 (c' * fpRatio u) * theta3 (c' * (((945 : ℝ) / 1000) ^ 2 * fpRatio u)))
    else 0
  have hfZ'_nn : ∀ u, 0 ≤ fZ' u := fun u => by
    dsimp only [fZ']; split_ifs with h
    · exact le_trans zero_le_one (theta3_ge_one (mul_pos hc'_pos (hfp_pos u h)))
    · exact le_rfl
  have hfP'_nn : ∀ u, 0 ≤ fP' u := fun u => by
    dsimp only [fP']; split_ifs with h
    · have := theta3_ge_one (mul_pos hc'_pos (hfp_pos u h)); linarith
    · exact le_rfl
  have hfPair'_nn : ∀ u, 0 ≤ fPair' u := fun u => by
    dsimp only [fPair']; split_ifs with h
    · exact le_trans (sq_nonneg _) (le_max_left _ _)
    · exact le_rfl
  -- Upper bounds on fZ', fPair' -> H'(u) ≤ 2^(29*u)
  have hfZ'_ub : ∀ u, fZ' u ≤ 16000 := fun u => by
    dsimp only [fZ']; split_ifs with h
    · refine theta3_le_16000 ?_
      have := mul_le_mul hc'_ge (hfp_lo u h) (by norm_num) hc'_pos.le
      linarith
    · norm_num
  have hfPair'_ub : ∀ u, fPair' u ≤ 16000 ^ 2 := fun u => by
    dsimp only [fPair']; split_ifs with h
    · apply max_le
      · have hprod : (1 / 15000 : ℝ) ^ 2 ≤ fpRatio u * fpRatio (u + 1) := by
          have h1 := hfp_lo u (by omega); have h2 := hfp_lo (u + 1) h; nlinarith
        have hsq : (1 / 15000 : ℝ) ≤ Real.sqrt (fpRatio u * fpRatio (u + 1)) := by
          have := Real.sqrt_le_sqrt hprod
          rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 15000)] at this
        have hth : theta3 (c' * Real.sqrt (fpRatio u * fpRatio (u + 1))) ≤ 16000 :=
          theta3_le_16000 (by have := mul_le_mul hc'_ge hsq (by norm_num) hc'_pos.le; linarith)
        have hth_nn : 0 ≤ theta3 (c' * Real.sqrt (fpRatio u * fpRatio (u + 1))) :=
          le_trans zero_le_one (theta3_ge_one (mul_pos hc'_pos (Real.sqrt_pos.mpr (mul_pos (hfp_pos u (by omega)) (hfp_pos (u + 1) h)))))
        nlinarith
      · have h1 : theta3 (c' * fpRatio u) ≤ 16000 :=
          theta3_le_16000 (by have := mul_le_mul hc'_ge (hfp_lo u (by omega)) (by norm_num) hc'_pos.le; linarith)
        have h2 : theta3 (c' * (((945 : ℝ) / 1000) ^ 2 * fpRatio u)) ≤ 16000 := by
          refine theta3_le_16000 ?_
          have hfp := hfp_lo u (by omega)
          have hmul := mul_le_mul hc'_ge (mul_le_mul_of_nonneg_left hfp (by norm_num : (0 : ℝ) ≤ ((945 : ℝ) / 1000) ^ 2)) (by norm_num) hc'_pos.le
          linarith
        have h1_nn : 0 ≤ theta3 (c' * fpRatio u) :=
          le_trans zero_le_one (theta3_ge_one (mul_pos hc'_pos (hfp_pos u (by omega))))
        have h2_nn : 0 ≤ theta3 (c' * (((945 : ℝ) / 1000) ^ 2 * fpRatio u)) :=
          le_trans zero_le_one (theta3_ge_one (mul_pos hc'_pos (mul_pos (by norm_num) (hfp_pos u (by omega)))))
        nlinarith
    · norm_num
  have hH'_ub : ∀ u, rmChernoffHR fZ' fPair' ch.usePair u ≤ (2 : ℝ) ^ (29 * u) :=
    rmChernoffHR_le_pow hfZ'_nn hfPair'_nn hfZ'_ub hfPair'_ub
  -- Unclamped theta3 comparison
  have hth_uncl : ∀ u < q, (999998 / 1000000 : ℝ) * gsRatio u ≤ fpRatio u →
      theta3 (c' * fpRatio u) ≤ theta3 (ch.c * gsRatio u) := fun u hu hpert => by
    have hle : ch.c * gsRatio u ≤ c' * fpRatio u := by
      have hp := mul_le_mul_of_nonneg_left hpert hc'_pos.le
      have heq : c' * ((999998 / 1000000 : ℝ) * gsRatio u) = ch.c * gsRatio u := by dsimp [c']; ring
      linarith
    exact theta3_anti_loc (mul_pos ch.hc_pos (hpos u hu)) hle
  -- Clamped theta3 bound: `theta3 (x) ≤ 1 + (1/2)^4998` for `x ≥ 5000`
  have hth_big : ∀ x : ℝ, 5000 ≤ x → theta3 x - 1 ≤ 4 * (1 / 2 : ℝ) ^ 5000 := fun x hx =>
    (theta3_sub_one_le (by linarith)).trans (mul_le_mul_of_nonneg_left (exp_neg_pow_le hx) (by norm_num))
  set α : ℝ := 1 + 32 * (1 / 2 : ℝ) ^ 5000
  have hα_ge1 : 1 ≤ α := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 5000 := by positivity
    dsimp [α]; linarith
  have hfZ'_le : ∀ u, fZ' u ≤ α * ch.fZ u := fun u => by
    dsimp only [fZ']; split_ifs with hu
    · rcases hpert_or_cl u hu with hpert | hcl
      · have h1 := (hth_uncl u hu hpert).trans (ch.hfZ u hu)
        nlinarith [ch.hfZ_nn u]
      · have hbig : (5000 : ℝ) ≤ c' * fpRatio u := by
          have h1 := mul_le_mul hc'_ge hcl (by positivity) hc'_pos.le
          have h2 : (5000 : ℝ) ≤ (1 / 600 : ℝ) * (2 : ℝ) ^ 90 := by norm_num
          linarith
        have hth := hth_big (c' * fpRatio u) hbig
        have hch1 : (1 : ℝ) ≤ ch.fZ u :=
          (theta3_ge_one (mul_pos ch.hc_pos (hpos u hu))).trans (ch.hfZ u hu)
        dsimp [α]; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 5000 by positivity]
    · exact mul_nonneg (by linarith) (ch.hfZ_nn u)
  have hfPair'_le : ∀ u, ch.usePair u = true → fPair' u ≤ α * ch.fPair u := fun u huse => by
    dsimp only [fPair']; split_ifs with hu
    · have hch_ge1 : (1 : ℝ) ≤ ch.fPair u := by
        have h1 := ch.hfPair u hu huse
        have h2 : (1 : ℝ) ≤ theta3 (ch.c * Real.sqrt (gsRatio u * gsRatio (u + 1))) ^ 2 := by
          have := theta3_ge_one (mul_pos ch.hc_pos (Real.sqrt_pos.mpr (mul_pos (hpos u (by omega)) (hpos (u + 1) hu))))
          nlinarith
        exact h2.trans ((le_max_left _ _).trans h1)
      apply max_le
      · by_cases hcl : (2 : ℝ) ^ 90 ≤ fpRatio u ∨ (2 : ℝ) ^ 90 ≤ fpRatio (u + 1)
        · have hsq := hpair_cl u hu hcl
          have hbig : (5000 : ℝ) ≤ c' * Real.sqrt (fpRatio u * fpRatio (u + 1)) := by
            have h1 := mul_le_mul hc'_ge hsq (by positivity) hc'_pos.le
            have h2 : (5000 : ℝ) ≤ (1 / 600 : ℝ) * (2 : ℝ) ^ 35 := by norm_num
            linarith
          have hth := hth_big _ hbig
          have hth1 := theta3_ge_one (by linarith : 0 < c' * Real.sqrt (fpRatio u * fpRatio (u + 1)))
          have hp5000 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 5000 := by positivity
          have hp_le1 : (1 / 2 : ℝ) ^ 5000 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have hsq_le : theta3 (c' * Real.sqrt (fpRatio u * fpRatio (u + 1))) ^ 2 ≤ α := by
            have hth_le : theta3 (c' * Real.sqrt (fpRatio u * fpRatio (u + 1))) ≤ 1 + 4 * (1 / 2 : ℝ) ^ 5000 := by linarith
            have hsq1 : theta3 (c' * Real.sqrt (fpRatio u * fpRatio (u + 1))) ^ 2 ≤
                (1 + 4 * (1 / 2 : ℝ) ^ 5000) ^ 2 := pow_le_pow_left₀ (by linarith) hth_le 2
            have hp_sq : ((1 / 2 : ℝ) ^ 5000) ^ 2 ≤ (1 / 2 : ℝ) ^ 5000 := by nlinarith
            dsimp [α]; nlinarith
          nlinarith
        · push_neg at hcl
          have hp0 : (999998 / 1000000 : ℝ) * gsRatio u ≤ fpRatio u :=
            (hpert_or_cl u (by omega)).resolve_right (not_le.mpr hcl.1)
          have hp1 : (999998 / 1000000 : ℝ) * gsRatio (u + 1) ≤ fpRatio (u + 1) :=
            (hpert_or_cl (u + 1) hu).resolve_right (not_le.mpr hcl.2)
          have hprod_le : ((999998 / 1000000 : ℝ) ^ 2) * (gsRatio u * gsRatio (u + 1)) ≤
              fpRatio u * fpRatio (u + 1) := by
            have hmul := mul_le_mul hp0 hp1 (mul_nonneg (by norm_num) (hpos (u + 1) hu).le) (hfp_pos u (by omega)).le
            linarith only [hmul, show ((999998 / 1000000 : ℝ) * gsRatio u) * ((999998 / 1000000 : ℝ) * gsRatio (u + 1)) =
              ((999998 / 1000000 : ℝ) ^ 2) * (gsRatio u * gsRatio (u + 1)) by ring]
          have hsqrt_le : (999998 / 1000000 : ℝ) * Real.sqrt (gsRatio u * gsRatio (u + 1)) ≤
              Real.sqrt (fpRatio u * fpRatio (u + 1)) := by
            have hs := Real.sqrt_le_sqrt hprod_le
            rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 999998 / 1000000)] at hs
          have hgm_le : ch.c * Real.sqrt (gsRatio u * gsRatio (u + 1)) ≤
              c' * Real.sqrt (fpRatio u * fpRatio (u + 1)) := by
            have hm := mul_le_mul_of_nonneg_left hsqrt_le hc'_pos.le
            have heq : c' * ((999998 / 1000000 : ℝ) * Real.sqrt (gsRatio u * gsRatio (u + 1))) =
                ch.c * Real.sqrt (gsRatio u * gsRatio (u + 1)) := by dsimp [c']; ring
            linarith
          have hth_gm := theta3_anti_loc (mul_pos ch.hc_pos (Real.sqrt_pos.mpr (mul_pos (hpos u (by omega)) (hpos (u + 1) hu)))) hgm_le
          have hth_gm_sq : theta3 (c' * Real.sqrt (fpRatio u * fpRatio (u + 1))) ^ 2 ≤
              theta3 (ch.c * Real.sqrt (gsRatio u * gsRatio (u + 1))) ^ 2 :=
            pow_le_pow_left₀ (le_trans zero_le_one (theta3_ge_one (mul_pos hc'_pos (Real.sqrt_pos.mpr (mul_pos (hfp_pos u (by omega)) (hfp_pos (u + 1) hu)))))) hth_gm 2
          have h1 := hth_gm_sq.trans ((le_max_left _ _).trans (ch.hfPair u hu huse))
          nlinarith [ch.hfPair_nn u]
      · rcases hpert_or_cl u (by omega) with hp0 | hcl0
        · have h945_le : ch.c * (((945 : ℝ) / 1000) ^ 2 * gsRatio u) ≤
              c' * (((945 : ℝ) / 1000) ^ 2 * fpRatio u) := by
            have hp := mul_le_mul_of_nonneg_left hp0 (mul_nonneg hc'_pos.le (sq_nonneg ((945 : ℝ) / 1000)))
            have heq : c' * ((945 : ℝ) / 1000) ^ 2 * ((999998 / 1000000 : ℝ) * gsRatio u) =
                ch.c * (((945 : ℝ) / 1000) ^ 2 * gsRatio u) := by dsimp [c']; ring
            linarith
          have hth1 := hth_uncl u (by omega) hp0
          have hth2 := theta3_anti_loc (mul_pos ch.hc_pos (mul_pos (by norm_num) (hpos u (by omega)))) h945_le
          have hprod := mul_le_mul hth1 hth2
            (le_trans zero_le_one (theta3_ge_one (mul_pos hc'_pos (mul_pos (by norm_num) (hfp_pos u (by omega))))))
            (le_trans zero_le_one (theta3_ge_one (mul_pos ch.hc_pos (hpos u (by omega)))))
          have h1 := hprod.trans ((le_max_right _ _).trans (ch.hfPair u hu huse))
          nlinarith [ch.hfPair_nn u]
        · have hbig1 : (5000 : ℝ) ≤ c' * fpRatio u := by
            have h1 := mul_le_mul hc'_ge hcl0 (by positivity) hc'_pos.le
            have h2 : (5000 : ℝ) ≤ (1 / 600 : ℝ) * (2 : ℝ) ^ 90 := by norm_num
            linarith
          have hbig2 : (5000 : ℝ) ≤ c' * (((945 : ℝ) / 1000) ^ 2 * fpRatio u) := by
            have h1 := mul_le_mul hc'_ge (mul_le_mul_of_nonneg_left hcl0 (by norm_num : (0 : ℝ) ≤ (945 / 1000 : ℝ) ^ 2)) (by positivity) hc'_pos.le
            have h2 : (5000 : ℝ) ≤ (1 / 600 : ℝ) * ((945 / 1000 : ℝ) ^ 2 * (2 : ℝ) ^ 90) := by norm_num
            linarith
          have hth1 := hth_big _ hbig1
          have hth2 := hth_big _ hbig2
          have hp5000 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 5000 := by positivity
          have hp_le1 : (1 / 2 : ℝ) ^ 5000 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have hprod_le : theta3 (c' * fpRatio u) * theta3 (c' * (((945 : ℝ) / 1000) ^ 2 * fpRatio u)) ≤ α := by
            have ha := theta3_ge_one (by linarith : 0 < c' * fpRatio u)
            have hb := theta3_ge_one (by linarith : 0 < c' * (((945 : ℝ) / 1000) ^ 2 * fpRatio u))
            have h1 : theta3 (c' * fpRatio u) * theta3 (c' * (((945 : ℝ) / 1000) ^ 2 * fpRatio u)) ≤
                (1 + 4 * (1 / 2 : ℝ) ^ 5000) * (1 + 4 * (1 / 2 : ℝ) ^ 5000) :=
              mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
            have hp_sq : ((1 / 2 : ℝ) ^ 5000) ^ 2 ≤ (1 / 2 : ℝ) ^ 5000 := by nlinarith
            dsimp [α]; nlinarith
          nlinarith
    · exact mul_nonneg (by linarith) (ch.hfPair_nn u)
  -- Define `fPair''` so `rmChernoffHR_scale` doesn't need `usePair u = true` outside used slots
  let fPair'' : Nat → ℝ := fun u => if ch.usePair u = true then fPair' u else 0
  have hHR_eq : ∀ u, rmChernoffHR fZ' fPair' ch.usePair u = rmChernoffHR fZ' fPair'' ch.usePair u := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      match u with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | u + 3 =>
        unfold rmChernoffHR
        split_ifs with huse
        · rw [ih (u + 1) (by omega)]; simp [fPair'', huse]
        · rw [ih (u + 2) (by omega)]
  have hHR_sc : ∀ u, rmChernoffHR fZ' fPair' ch.usePair u ≤ α ^ u * rmChernoffHR ch.fZ ch.fPair ch.usePair u := fun u => by
    rw [hHR_eq u]
    exact rmChernoffHR_scale hα_ge1 hfZ'_nn (fun v => by dsimp [fPair'']; split_ifs; exact hfPair'_nn v; exact le_rfl)
      hfZ'_le (fun v => by dsimp [fPair'']; split_ifs with hv; exact hfPair'_le v hv; exact mul_nonneg (by linarith) (ch.hfPair_nn v)) u
  set eps : ℝ := (2 : ℝ) * (1 / 2 : ℝ) ^ 360
  have heps_nn : 0 ≤ eps := by dsimp [eps]; positivity
  have hSR_sc : rmChernoffSR fZ' fP' fPair' ch.usePair (q - 1) ≤
      α ^ q * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1) + ((q - 1 : Nat) : ℝ) * eps := by
    have h := rmChernoffSR_scale_add (fZ1 := fZ') (fZ2 := ch.fZ) (fP1 := fP') (fP2 := ch.fP)
      (fPair1 := fPair') (fPair2 := ch.fPair) (usePair := ch.usePair) hα_ge1 heps_nn
      ch.hfZ_nn ch.hfP_nn ch.hfPair_nn (fun u => ?_) (q - 1)
    · rwa [Nat.sub_add_cancel hq1] at h
    · dsimp only [fP']; split_ifs with hu
      · rcases hpert_or_cl (u + 1) hu with hp | hcl
        · have hth := hth_uncl (u + 1) hu hp
          have hP1 : (theta3 (c' * fpRatio (u + 1)) - 1) / 2 ≤ ch.fP (u + 1) := by
            have := ch.hfP (u + 1) hu; linarith
          have hP1_nn : 0 ≤ (theta3 (c' * fpRatio (u + 1)) - 1) / 2 := by
            have := theta3_ge_one (mul_pos hc'_pos (hfp_pos (u + 1) hu)); linarith
          have hH1 := hHR_sc (u + 1)
          have hmul := mul_le_mul hP1 hH1
            (le_trans zero_le_one (rmChernoffHR_ge_one fZ' fPair' ch.usePair hfZ'_nn hfPair'_nn _))
            (ch.hfP_nn (u + 1))
          linarith
        · have hbig : (5000 : ℝ) ≤ c' * fpRatio (u + 1) := by
            have h1 := mul_le_mul hc'_ge hcl (by positivity) hc'_pos.le
            have h2 : (5000 : ℝ) ≤ (1 / 600 : ℝ) * (2 : ℝ) ^ 90 := by norm_num
            linarith
          have hth := hth_big _ hbig
          have hP_tiny : (theta3 (c' * fpRatio (u + 1)) - 1) / 2 ≤ 2 * (1 / 2 : ℝ) ^ 5000 := by
            have := div_le_div_of_nonneg_right hth (by norm_num : (0 : ℝ) ≤ 2)
            have heq : 4 * (1 / 2 : ℝ) ^ 5000 / 2 = 2 * (1 / 2 : ℝ) ^ 5000 := by ring
            exact this.trans_eq heq
          have hH_le : rmChernoffHR fZ' fPair' ch.usePair (u + 1) ≤ (2 : ℝ) ^ 4640 := by
            have h1 := hH'_ub (u + 1)
            have h2 : 29 * (u + 1) ≤ 4640 := by unfold FP_MAX_Q at hq; omega
            exact h1.trans (pow_le_pow_right₀ (by norm_num) h2)
          have hprod_le : ((theta3 (c' * fpRatio (u + 1)) - 1) / 2) * rmChernoffHR fZ' fPair' ch.usePair (u + 1) ≤ eps := by
            have h1 := mul_le_mul hP_tiny hH_le
              (le_trans zero_le_one (rmChernoffHR_ge_one fZ' fPair' ch.usePair hfZ'_nn hfPair'_nn _))
              (by positivity)
            have h2 : (2 : ℝ) * (1 / 2 : ℝ) ^ 5000 * (2 : ℝ) ^ 4640 = eps := by
              dsimp [eps]
              rw [show (1 / 2 : ℝ) ^ 5000 = (1 / 2 : ℝ) ^ 360 * (1 / 2 : ℝ) ^ 4640 by rw [← pow_add]]
              rw [mul_assoc, mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
            exact h1.trans_eq h2
          have hrhs_nn : 0 ≤ α ^ (u + 1) * (ch.fP (u + 1) * rmChernoffHR ch.fZ ch.fPair ch.usePair (u + 1)) :=
            mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg (ch.hfP_nn _)
              (le_trans zero_le_one (rmChernoffHR_ge_one ch.fZ ch.fPair ch.usePair ch.hfZ_nn ch.hfPair_nn _)))
          linarith only [hprod_le, hrhs_nn]
      · rw [zero_mul]
        have hrhs_nn : 0 ≤ α ^ (u + 1) * (ch.fP (u + 1) * rmChernoffHR ch.fZ ch.fPair ch.usePair (u + 1)) :=
          mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg (ch.hfP_nn _)
            (le_trans zero_le_one (rmChernoffHR_ge_one ch.fZ ch.fPair ch.usePair ch.hfZ_nn ch.hfPair_nn _)))
        linarith only [hrhs_nn, heps_nn]
  -- Combine `exp(c') * S'(q - 1) ≤ (1001/1000) * exp(ch.c) * S(q - 1) ≤ fpNodeUB ch.nodeUB`
  have hexp_fac : Real.exp (2 * ch.c / 999998) ≤ (10002 / 10000 : ℝ) := by
    have hneg_pos : 0 < 1 - 2 * ch.c / 999998 := by linarith
    have h1 : 1 - 2 * ch.c / 999998 ≤ Real.exp (-(2 * ch.c / 999998)) := by
      linarith [Real.add_one_le_exp (-(2 * ch.c / 999998))]
    have hmul : (1 - 2 * ch.c / 999998) * Real.exp (2 * ch.c / 999998) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * ch.c / 999998)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    have hdiv : Real.exp (2 * ch.c / 999998) ≤ 1 / (1 - 2 * ch.c / 999998) := (le_div_iff₀' hneg_pos).mpr hmul
    have hnum : (1 : ℝ) / (1 - 2 * ch.c / 999998) ≤ 10002 / 10000 := by
      rw [div_le_div_iff₀ hneg_pos (by norm_num)]; linarith
    exact hdiv.trans hnum
  have hαq_le : α ^ q ≤ 1 + 1 / 100000 := by
    have h1 : α ≤ 1 + 1 / 1000000000 := by
      dsimp [α]
      have h1a : (1 / 2 : ℝ) ^ 5000 ≤ (1 / 2 : ℝ) ^ 40 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
      have h1a' := mul_le_mul_of_nonneg_left h1a (by norm_num : (0 : ℝ) ≤ 32)
      have h1b : (32 : ℝ) * (1 / 2 : ℝ) ^ 40 ≤ 1 / 1000000000 := by norm_num
      exact add_le_add_right (h1a'.trans h1b) 1
    have h2 : α ^ q ≤ (1 + 1 / 1000000000 : ℝ) ^ 160 :=
      (pow_le_pow_left₀ (by linarith) h1 q).trans (pow_le_pow_right₀ (by norm_num) (by unfold FP_MAX_Q at hq; exact hq))
    have h3 : (1 + 1 / 1000000000 : ℝ) ^ 160 ≤ 1 + 1 / 100000 := by norm_num
    exact h2.trans h3
  have hqeps_le : ((q - 1 : Nat) : ℝ) * eps ≤ 1 / 100000 := by
    have hqR : ((q - 1 : Nat) : ℝ) ≤ 160 := by unfold FP_MAX_Q at hq; exact_mod_cast (by omega : q - 1 ≤ 160)
    have he : eps ≤ (2 : ℝ) * (1 / 2 : ℝ) ^ 40 := by
      dsimp [eps]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)) (by norm_num)
    have hnum : (160 : ℝ) * ((2 : ℝ) * (1 / 2 : ℝ) ^ 40) ≤ 1 / 100000 := by norm_num
    have hmul := mul_le_mul hqR he heps_nn (by norm_num)
    linarith
  have hS_ge1 : (1 : ℝ) ≤ rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1) :=
    rmChernoffSR_ge_one ch.fZ ch.fP ch.fPair ch.usePair ch.hfZ_nn ch.hfP_nn ch.hfPair_nn (q - 1)
  have hSR_le : rmChernoffSR fZ' fP' fPair' ch.usePair (q - 1) ≤
      (10001 / 10000 : ℝ) * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hαq_le (by linarith : 0 ≤ rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1))
    linarith
  have hexp_eq : Real.exp c' = Real.exp ch.c * Real.exp (2 * ch.c / 999998) := by
    rw [← Real.exp_add]; congr 1; dsimp [c']; ring
  have hnodeUB' : Real.exp c' * rmChernoffSR fZ' fP' fPair' ch.usePair (q - 1) ≤
      (((1001 * ch.nodeUB + 999) / 1000 : Nat) : ℝ) := by
    have h1 : Real.exp c' * rmChernoffSR fZ' fP' fPair' ch.usePair (q - 1) ≤
        (1001 / 1000 : ℝ) * (Real.exp ch.c * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1)) := by
      rw [hexp_eq]
      have ha : Real.exp (2 * ch.c / 999998) * (10001 / 10000 : ℝ) ≤ 1001 / 1000 := by nlinarith
      have hb : Real.exp (2 * ch.c / 999998) * rmChernoffSR fZ' fP' fPair' ch.usePair (q - 1) ≤
          (1001 / 1000 : ℝ) * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1) := by
        have h1a := mul_le_mul_of_nonneg_left hSR_le (Real.exp_pos (2 * ch.c / 999998)).le
        have h1b := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1))
        linarith
      have hc := mul_le_mul_of_nonneg_left hb (Real.exp_pos ch.c).le
      linarith
    have h2 : (1001 / 1000 : ℝ) * (Real.exp ch.c * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1)) ≤
        (1001 / 1000 : ℝ) * (ch.nodeUB : ℝ) :=
      mul_le_mul_of_nonneg_left ch.hnodeUB (by norm_num)
    have h3 : (1001 / 1000 : ℝ) * (ch.nodeUB : ℝ) ≤ (((1001 * ch.nodeUB + 999) / 1000 : Nat) : ℝ) := by
      have hN : 1001 * ch.nodeUB ≤ 1000 * ((1001 * ch.nodeUB + 999) / 1000) := by omega
      have hR : (1001 : ℝ) * (ch.nodeUB : ℝ) ≤ 1000 * (((1001 * ch.nodeUB + 999) / 1000 : Nat) : ℝ) := by
        exact_mod_cast hN
      linarith
    exact (h1.trans h2).trans h3
  have hfZ'_0 : fZ' 0 ≤ 3 := by
    dsimp only [fZ']; rw [if_pos (by omega : 0 < q)]
    rcases hpert_or_cl 0 (by omega) with hp | hcl
    · exact ((hth_uncl 0 (by omega) hp).trans (ch.hfZ 0 (by omega))).trans hfZ0
    · have hbig : (5000 : ℝ) ≤ c' * fpRatio 0 := by
        have h1 := mul_le_mul hc'_ge hcl (by positivity) hc'_pos.le
        have h2 : (5000 : ℝ) ≤ (1 / 600 : ℝ) * (2 : ℝ) ^ 90 := by norm_num
        linarith
      have hth := hth_big _ hbig
      have hp_le1 : (1 / 2 : ℝ) ^ 5000 ≤ 1 / 4 := by
        calc (1 / 2 : ℝ) ^ 5000 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
          _ = 1 / 4 := by norm_num
      have h4p : 4 * (1 / 2 : ℝ) ^ 5000 ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hp_le1 (by norm_num : (0 : ℝ) ≤ 4)
        exact this.trans_eq (by norm_num)
      linarith only [hth, h4p]
  refine ⟨{
    c := c'
    hc_pos := hc'_pos
    fZ := fZ'
    fP := fP'
    fPair := fPair'
    usePair := ch.usePair
    hfZ_nn := hfZ'_nn
    hfP_nn := hfP'_nn
    hfPair_nn := hfPair'_nn
    hfZ := fun u hu => by dsimp only [fZ']; rw [if_pos hu]
    hfP := fun u hu => by dsimp only [fP']; rw [if_pos hu]
    hfPair := fun u hu _ => by dsimp only [fPair']; rw [if_pos hu]
    nodeUB := (1001 * ch.nodeUB + 999) / 1000
    hnodeUB := hnodeUB'
  }, hc'_le55, hfZ'_0, le_rfl⟩

/-- Unified local `build_enum_hch_loc`: builds the 3rd conjunct of `hloc_cond` in
`run_fp_enum_wrap_loc_{primal,dual}_rm` from `ChernoffProfileProvider q nodeCap gsRatio`! -/
theorem build_enum_hch_loc {sh_D a q nodeCap : Nat} {D : Nat → Int} {gsRatio : Nat → ℝ}
    (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hgs0 : gsRatio 0 = 1)
    (hgs_pos : ∀ j < q, 0 < gsRatio j)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lo : ∀ j < q, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ))
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hpert_lb : ∀ j < q, (999999 / 1000000 : ℝ) * gsRatio j ≤ (D (a + j) : ℝ) / (D a : ℝ))
    (hpert_ub : ∀ j < q, (D (a + j) : ℝ) / (D a : ℝ) ≤ (1000001 / 1000000 : ℝ) * gsRatio j)
    (hch : ∀ (scale : ℝ),
      (10000 / 10011 : ℝ) ≤ scale →
      (∀ m, 2 ≤ m → m ≤ q →
        1 / scale ≤ ((ceGammaNum144 m : ℝ) / 1024) * (1005 / 1000 : ℝ) *
          (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ))) →
      (scale ≤ 1 ∨
        ∃ m0, 2 ≤ m0 ∧ m0 ≤ q ∧
          (1010 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
            (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ 1 / scale) →
      ∃ (s_ref : ℝ) (ch : RMChernoffProfile q (fun j => gsRatio j * s_ref)),
        (s_ref = 1 ∨ (s_ref = scale ∧ scale ≤ 150)) ∧
        ch.nodeUB ≤ nodeCap ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) :
    ∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D D a 0) →
      (∀ m, 2 ≤ m → m ≤ q →
        (R0 : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
          (∏ j ∈ Finset.range m, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) →
      (R0 = fpRem0 (dLocClamp sh_D D a 0) ∨
        ∃ m0, 2 ≤ m0 ∧ m0 ≤ q ∧
          (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
            (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
      ∃ (R_ref : ℝ) (ch : RMChernoffProfile q (fun j => (dLocClamp sh_D D a j : ℝ) / R_ref)),
        0 < R_ref ∧ ch.nodeUB ≤ (1001 * nodeCap + 999) / 1000 ∧ ch.c ≤ 55 ∧ ch.fZ 0 ≤ 3 ∧
        fpPadRem FP_ENUM_P (dLocClamp sh_D D a) 0 q R0 ≤ (1002 / 1000 : ℝ) * R_ref := by
  intro R0 hR0_pos hR0_le hR0_ub hR0_lb
  have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
  have h0_eq : dLocClamp sh_D D a 0 = dLoc sh_D D a 0 :=
    dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
  have hd_pos : ∀ j < q, (0 : ℝ) < (dLocClamp sh_D D a j : ℝ) := fun j hj => by
    have hI := dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo j hj)
    have hR : (2 : ℝ) ^ 176 ≤ (dLocClamp sh_D D a j : ℝ) := by exact_mod_cast hI
    linarith [show (0 : ℝ) < (2 : ℝ) ^ 176 by positivity]
  have hd0_pos : (0 : ℝ) < (dLocClamp sh_D D a 0 : ℝ) := hd_pos 0 (by omega)
  have hR0R : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast hR0_pos
  have hrem0_le : (fpRem0 (dLocClamp sh_D D a 0) : ℝ) ≤ (10011 / 10000 : ℝ) * (dLocClamp sh_D D a 0 : ℝ) := by
    unfold fpRem0
    have hI : 1000 * ((1001 * dLocClamp sh_D D a 0) / 1000) ≤ 1001 * dLocClamp sh_D D a 0 := by
      have hm := Int.mul_ediv_add_emod (1001 * dLocClamp sh_D D a 0) 1000
      have hnn := Int.emod_nonneg (1001 * dLocClamp sh_D D a 0) (by decide : (1000 : Int) ≠ 0)
      linarith
    have hR : (1000 : ℝ) * (((1001 * dLocClamp sh_D D a 0) / 1000 : Int) : ℝ) ≤
        1001 * (dLocClamp sh_D D a 0 : ℝ) := by exact_mod_cast hI
    have hbig : (10000 : ℝ) ≤ (dLocClamp sh_D D a 0 : ℝ) := by
      rw [h0_eq]; have : (2 : ℝ) ^ 192 ≤ (dLoc sh_D D a 0 : ℝ) := by exact_mod_cast hlb0
      linarith [show (10000 : ℝ) ≤ (2 : ℝ) ^ 192 by norm_num]
    push_cast; linarith
  have hR0_le_R : (R0 : ℝ) ≤ (10011 / 10000 : ℝ) * (dLocClamp sh_D D a 0 : ℝ) :=
    (Int.cast_le.mpr hR0_le).trans hrem0_le
  set scale : ℝ := (dLocClamp sh_D D a 0 : ℝ) / (R0 : ℝ)
  have hscale_pos : 0 < scale := div_pos hd0_pos hR0R
  have hscale_inv : 1 / scale = (R0 : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := by
    dsimp [scale]; field_simp [hd0_pos.ne', hR0R.ne']
  have hscale_lb : (10000 / 10011 : ℝ) ≤ scale := by
    dsimp [scale]; rw [div_le_div_iff₀ (by norm_num) hR0R]; linarith
  -- Upper bound on `dLocClamp j / dLocClamp 0 ≤ (1000002 / 1000000) * gsRatio j` (for BOTH clamped and unclamped!)
  have hloc_ub : ∀ j < q, (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ) ≤
      (1000002 / 1000000 : ℝ) * gsRatio j := fun j hj => by
    have hd_le : (dLocClamp sh_D D a j : ℝ) ≤ (D (a + j) : ℝ) / (2 : ℝ) ^ (64 * sh_D) := by
      have hI : dLocClamp sh_D D a j ≤ dLoc sh_D D a j := min_le_left _ _
      exact (Int.cast_le.mpr hI).trans (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := j)).2
    have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
    have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast hDa_pos
    have h0b := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := 0)).1
    rw [Nat.add_zero] at h0b
    have h0R : (2 : ℝ) ^ 192 ≤ (dLocClamp sh_D D a 0 : ℝ) := by rw [h0_eq]; exact_mod_cast hlb0
    have hA_le : (D a : ℝ) / (2 : ℝ) ^ (64 * sh_D) ≤ (1000000001 / 1000000000 : ℝ) * (dLocClamp sh_D D a 0 : ℝ) := by
      rw [h0_eq] at h0R ⊢
      have hbig : (1000000000 : ℝ) ≤ (dLoc sh_D D a 0 : ℝ) := by
        linarith [show (1000000000 : ℝ) ≤ (2 : ℝ) ^ 192 by norm_num]
      linarith
    have hdiv_le : (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ) ≤
        (1000000001 / 1000000000 : ℝ) * ((D (a + j) : ℝ) / (D a : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hd0_pos hDaR]
      have h1 := mul_le_mul hd_le hA_le (div_nonneg hDaR.le h2sh.le) (div_nonneg (by exact_mod_cast (hD_pos j hj).le) h2sh.le)
      have h2 := mul_le_mul_of_nonneg_right h1 h2sh.le
      have h2' : (dLocClamp sh_D D a j : ℝ) * ((D a : ℝ) / (2 : ℝ) ^ (64 * sh_D)) * (2 : ℝ) ^ (64 * sh_D) =
          (dLocClamp sh_D D a j : ℝ) * (D a : ℝ) := by field_simp [h2sh.ne']
      have h3' : (D (a + j) : ℝ) / (2 : ℝ) ^ (64 * sh_D) * ((1000000001 / 1000000000 : ℝ) * (dLocClamp sh_D D a 0 : ℝ)) * (2 : ℝ) ^ (64 * sh_D) =
          (1000000001 / 1000000000 : ℝ) * (D (a + j) : ℝ) * (dLocClamp sh_D D a 0 : ℝ) := by field_simp [h2sh.ne']
      linarith
    have h3 := hpert_ub j hj
    have hgs_nn := (hgs_pos j hj).le
    have hnum : (1000000001 / 1000000000 : ℝ) * (1000001 / 1000000 : ℝ) ≤ 1000002 / 1000000 := by norm_num
    calc (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ)
        ≤ (1000000001 / 1000000000 : ℝ) * ((D (a + j) : ℝ) / (D a : ℝ)) := hdiv_le
      _ ≤ (1000000001 / 1000000000 : ℝ) * ((1000001 / 1000000 : ℝ) * gsRatio j) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = ((1000000001 / 1000000000 : ℝ) * (1000001 / 1000000 : ℝ)) * gsRatio j := by ring
      _ ≤ (1000002 / 1000000 : ℝ) * gsRatio j := mul_le_mul_of_nonneg_right hnum hgs_nn
  have hprod_mul : ∀ {m : Nat} {f g : Nat → ℝ} {α : ℝ}, 0 < m → 0 < α →
      (∀ j < m, 0 ≤ f j) → (∀ j < m, f j ≤ α * g j) →
      (∏ j ∈ Finset.range m, f j) ^ ((1 : ℝ) / (m : ℝ)) ≤
        α * (∏ j ∈ Finset.range m, g j) ^ ((1 : ℝ) / (m : ℝ)) := by
    intro m f g α hm hα hf hle
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hprod_le : ∏ j ∈ Finset.range m, f j ≤ α ^ m * ∏ j ∈ Finset.range m, g j := by
      have h1 : ∏ j ∈ Finset.range m, f j ≤ ∏ j ∈ Finset.range m, (α * g j) :=
        Finset.prod_le_prod₀ (fun j hj => hf j (Finset.mem_range.mp hj)) (fun j hj => hle j (Finset.mem_range.mp hj))
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at h1
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, f j := Finset.prod_nonneg fun j hj => hf j (Finset.mem_range.mp hj)
    have hprod_g_nn : 0 ≤ ∏ j ∈ Finset.range m, g j :=
      Finset.prod_nonneg fun j hj => by have := (hf j (Finset.mem_range.mp hj)).trans (hle j (Finset.mem_range.mp hj)); nlinarith
    have h1 := Real.rpow_le_rpow hprod_nn hprod_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ))
    rw [Real.mul_rpow (pow_nonneg hα.le m) hprod_g_nn, ← Real.rpow_natCast,
      ← Real.rpow_mul hα.le, mul_one_div_cancel hm_ne, Real.rpow_one] at h1
    exact h1
  have hscale_ub : ∀ m, 2 ≤ m → m ≤ q →
      1 / scale ≤ ((ceGammaNum144 m : ℝ) / 1024) * (1005 / 1000 : ℝ) *
        (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ)) := fun m hm2 hmq => by
    rw [hscale_inv]
    have h1 := div_le_div_of_nonneg_right (hR0_ub m hm2 hmq) hd0_pos.le
    rw [mul_div_assoc, prod_rpow_div_const_loc (by omega) hd0_pos (fun j hj => hd_pos j (by omega))] at h1
    have h2 := hprod_mul (m := m) (f := fun j => (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ))
      (g := gsRatio) (α := (1000002 / 1000000 : ℝ)) (by omega) (by norm_num)
      (fun j hj => div_nonneg (hd_pos j (by omega)).le hd0_pos.le)
      (fun j hj => hloc_ub j (by omega))
    have hprod_nn : 0 ≤ (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.rpow_nonneg (Finset.prod_nonneg fun j hj => (hgs_pos j (lt_of_lt_of_le (Finset.mem_range.mp hj) hmq)).le) _
    have hconst : (10049 / 10000 : ℝ) * (1000002 / 1000000 : ℝ) ≤ 1005 / 1000 := by norm_num
    calc (R0 : ℝ) / (dLocClamp sh_D D a 0 : ℝ)
        ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
            (∏ j ∈ Finset.range m, ((dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ))) ^ ((1 : ℝ) / (m : ℝ)) := h1
      _ ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
            ((1000002 / 1000000 : ℝ) * (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((ceGammaNum144 m : ℝ) / 1024) * ((10049 / 10000 : ℝ) * (1000002 / 1000000 : ℝ)) *
            (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ)) := by ring
      _ ≤ ((ceGammaNum144 m : ℝ) / 1024) * (1005 / 1000 : ℝ) *
            (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst (by positivity)) hprod_nn
  have hscale_lb2 : scale ≤ 1 ∨
      ∃ m0, 2 ≤ m0 ∧ m0 ≤ q ∧
        (1010 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
          (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ 1 / scale := by
    rcases hR0_lb with rfl | ⟨m0, hm2, hmq, hge⟩
    · left; dsimp [scale]; rw [div_le_one hR0R]
      have hd0I : 0 < dLocClamp sh_D D a 0 := Int.cast_pos.mp hd0_pos
      exact_mod_cast (fpRem0_gt hd0I).le
    · right; refine ⟨m0, hm2, hmq, ?_⟩
      have huncl := clamped_m0_impossible hqK hm2 hmq hD_pos hD_lo hD_lll hlb0 hub0 hR0_le hR0_ub hge
      rw [hscale_inv]
      have h1 := div_le_div_of_nonneg_right hge hd0_pos.le
      rw [mul_div_assoc, prod_rpow_div_const_loc (by omega) hd0_pos (fun j hj => hd_pos j (by omega))] at h1
      have h2 := hprod_mul (m := m0) (f := gsRatio)
        (g := fun j => (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ))
        (α := (1000000 / 999998 : ℝ)) (by omega) (by norm_num)
        (fun j hj => (hgs_pos j (by omega)).le)
        (fun j hj => by
          have ha := (dLocClamp_unclamped_ratio hDa_pos hlb0 hub0 (hD_lo j (by omega)) (huncl j hj)).1
          have hb := hpert_lb j (by omega)
          have hgs_nn := (hgs_pos j (by omega)).le
          have hmul : (999998 / 1000000 : ℝ) * gsRatio j ≤ (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := by
            have h1a := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 99999999 / 100000000)
            have h1b : (999998 / 1000000 : ℝ) ≤ (99999999 / 100000000 : ℝ) * (999999 / 1000000 : ℝ) := by norm_num
            nlinarith
          linarith)
      have h2' : (999998 / 1000000 : ℝ) * (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤
          (∏ j ∈ Finset.range m0, ((dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ))) ^ ((1 : ℝ) / (m0 : ℝ)) := by linarith
      have hgb_nn : (0 : ℝ) ≤ (gammaBarRatCE160 m0 : ℝ) := by unfold gammaBarRatCE160; positivity
      have hprod_nn : 0 ≤ (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) :=
        Real.rpow_nonneg (Finset.prod_nonneg fun j hj => (hgs_pos j (lt_of_lt_of_le (Finset.mem_range.mp hj) hmq)).le) _
      calc (1010 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ))
          ≤ ((1012 / 1000 : ℝ) * (999998 / 1000000 : ℝ)) * (gammaBarRatCE160 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hgb_nn) hprod_nn
        _ = (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
              ((999998 / 1000000 : ℝ) * (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ))) := by ring
        _ ≤ (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, ((dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ))) ^ ((1 : ℝ) / (m0 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ ≤ (R0 : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := h1
  -- Common `dLocClamp j / dLocClamp 0` lower bound `≥ 1 / 14900` and clamped `≥ 2^96`
  have hratio_lo : ∀ j < q, (1 / 14900 : ℝ) ≤ (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := fun j hj => by
    by_cases hcl : dLoc sh_D D a j < (2 : Int) ^ 352
    · have ha := (dLocClamp_unclamped_ratio hDa_pos hlb0 hub0 (hD_lo j hj) hcl).1
      have hDj_pos : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD_pos j hj
      have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast hDa_pos
      have hlo : (1 / 14885 : ℝ) ≤ (D (a + j) : ℝ) / (D a : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hDaR]; linarith [hD_lo j hj]
      linarith
    · rw [dLocClamp_eq_pow352 (not_lt.mp hcl), h0_eq]
      have h0_lt : (dLoc sh_D D a 0 : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast hub0
      have h0_pos : (0 : ℝ) < (dLoc sh_D D a 0 : ℝ) := by rw [← h0_eq]; exact hd0_pos
      rw [div_le_div_iff₀ (by norm_num) h0_pos]
      have hcast : (((2 : Int) ^ 352 : Int) : ℝ) = (2 : ℝ) ^ 352 := by push_cast; rfl
      have hpow : (2 : ℝ) ^ 256 ≤ (2 : ℝ) ^ 352 := pow_le_pow_right₀ (by norm_num) (by decide)
      rw [hcast]
      have h1 : (1 : ℝ) * (dLoc sh_D D a 0 : ℝ) ≤ (2 : ℝ) ^ 352 := by rw [one_mul]; exact h0_lt.le.trans hpow
      have h2 : (2 : ℝ) ^ 352 ≤ (2 : ℝ) ^ 352 * 14900 := le_mul_of_one_le_right (by positivity) (by norm_num)
      exact h1.trans h2
  have hcl_ge96 : ∀ j < q, ¬ (dLoc sh_D D a j < (2 : Int) ^ 352) →
      (2 : ℝ) ^ 96 ≤ (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := fun j hj hcl => by
    rw [dLocClamp_eq_pow352 (not_lt.mp hcl), h0_eq]
    have h0_lt : (dLoc sh_D D a 0 : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast hub0
    have h0_pos : (0 : ℝ) < (dLoc sh_D D a 0 : ℝ) := by rw [← h0_eq]; exact hd0_pos
    rw [le_div_iff₀ h0_pos]
    have hcast : (((2 : Int) ^ 352 : Int) : ℝ) = (2 : ℝ) ^ 352 := by push_cast; rfl
    have hpow : (2 : ℝ) ^ 96 * (2 : ℝ) ^ 256 = (2 : ℝ) ^ 352 := by rw [← pow_add]
    have hmul : (2 : ℝ) ^ 96 * (dLoc sh_D D a 0 : ℝ) < (2 : ℝ) ^ 96 * (2 : ℝ) ^ 256 :=
      mul_lt_mul_of_pos_left h0_lt (by positivity)
    rw [hcast]; exact hmul.le.trans_eq hpow
  have hsum_d := dLocClamp_sum_delta hqK hlb0 hub0
  obtain ⟨s_ref, ch0, hsref, hch0_ub, hch0_c, hch0_f0⟩ := hch scale hscale_lb hscale_ub hscale_lb2
  rcases hsref with rfl | ⟨rfl, hscale_150⟩
  · -- Unclamped `R_ref = dLocClamp 0`
    obtain ⟨chP, hchP_c55, hchP_f0, hchP_ub⟩ :=
      rmChernoffProfile_transport_clamped (fpRatio := fun j => (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ))
      hqK (by omega) ch0 hch0_c hch0_f0 (by rw [hgs0]; norm_num)
      (fun j hj => by rw [mul_one]; exact hgs_pos j hj)
      (fun j hj => (by norm_num : (1 / 15000 : ℝ) ≤ 1 / 14900).trans (hratio_lo j hj))
      (fun j hj => by
        by_cases hcl : dLoc sh_D D a j < (2 : Int) ^ 352
        · left; rw [mul_one]
          have ha := (dLocClamp_unclamped_ratio hDa_pos hlb0 hub0 (hD_lo j hj) hcl).1
          have hb := hpert_lb j hj
          have h1 : (999998 / 1000000 : ℝ) * gsRatio j ≤ (99999999 / 100000000 : ℝ) * ((D (a + j) : ℝ) / (D a : ℝ)) := by
            have h1a := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 99999999 / 100000000)
            have h1b : (999998 / 1000000 : ℝ) ≤ (99999999 / 100000000 : ℝ) * (999999 / 1000000 : ℝ) := by norm_num
            nlinarith [hgs_pos j hj]
          exact h1.trans ha
        · right; exact (by norm_num : (2 : ℝ) ^ 90 ≤ (2 : ℝ) ^ 96).trans (hcl_ge96 j hj hcl))
      (fun j hj hcl => by
        have hprod : (2 : ℝ) ^ 70 ≤ ((dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ)) *
            ((dLocClamp sh_D D a (j + 1) : ℝ) / (dLocClamp sh_D D a 0 : ℝ)) := by
          rcases hcl with h1 | h2
          · have hlo := hratio_lo (j + 1) hj
            have hnum : (2 : ℝ) ^ 70 ≤ (2 : ℝ) ^ 90 * (1 / 14900 : ℝ) := by norm_num
            nlinarith
          · have hlo := hratio_lo j (by omega)
            have hnum : (2 : ℝ) ^ 70 ≤ (1 / 14900 : ℝ) * (2 : ℝ) ^ 90 := by norm_num
            nlinarith
        have hsq := Real.sqrt_le_sqrt hprod
        have h235 : Real.sqrt ((2 : ℝ) ^ 70) = (2 : ℝ) ^ 35 := by
          rw [show (2 : ℝ) ^ 70 = ((2 : ℝ) ^ 35) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
        rwa [h235] at hsq)
    refine ⟨(dLocClamp sh_D D a 0 : ℝ), chP, hd0_pos,
      hchP_ub.trans (Nat.div_le_div_right (by omega)), hchP_c55, hchP_f0, ?_⟩
    simp only [fpPadRem, Nat.zero_add]; linarith only [hR0_le_R, hsum_d, hd0_pos]
  · -- Clamped `R_ref = R0`
    obtain ⟨chP, hchP_c55, hchP_f0, hchP_ub⟩ :=
      rmChernoffProfile_transport_clamped (fpRatio := fun j => (dLocClamp sh_D D a j : ℝ) / (R0 : ℝ))
      hqK (by omega) ch0 hch0_c hch0_f0 (by rw [hgs0, one_mul]; exact hscale_150)
      (fun j hj => mul_pos (hgs_pos j hj) hscale_pos)
      (fun j hj => by
        have h1 := hratio_lo j hj
        have h2 : (dLocClamp sh_D D a j : ℝ) / (R0 : ℝ) =
            ((dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ)) * scale := by
          dsimp [scale]; field_simp [hd0_pos.ne', hR0R.ne']
        rw [h2]
        have h3 := mul_le_mul h1 hscale_lb (by norm_num) (by positivity)
        have h4 : (1 / 15000 : ℝ) ≤ (1 / 14900 : ℝ) * (10000 / 10011 : ℝ) := by norm_num
        linarith)
      (fun j hj => by
        have hrew : (dLocClamp sh_D D a j : ℝ) / (R0 : ℝ) =
            ((dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ)) * scale := by
          dsimp [scale]; field_simp [hd0_pos.ne', hR0R.ne']
        rw [hrew]
        by_cases hcl : dLoc sh_D D a j < (2 : Int) ^ 352
        · left
          have ha := (dLocClamp_unclamped_ratio hDa_pos hlb0 hub0 (hD_lo j hj) hcl).1
          have hb := hpert_lb j hj
          have h1 : (999998 / 1000000 : ℝ) * gsRatio j ≤ (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := by
            have h1a := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 99999999 / 100000000)
            have h1b : (999998 / 1000000 : ℝ) ≤ (99999999 / 100000000 : ℝ) * (999999 / 1000000 : ℝ) := by norm_num
            nlinarith [hgs_pos j hj]
          have h2 := mul_le_mul_of_nonneg_right h1 hscale_pos.le
          linarith
        · right
          have h1 := hcl_ge96 j hj hcl
          have h2 := mul_le_mul h1 hscale_lb (by norm_num) (by positivity)
          have h3 : (2 : ℝ) ^ 90 ≤ (2 : ℝ) ^ 96 * (10000 / 10011 : ℝ) := by norm_num
          linarith)
      (fun j hj hcl => by
        have hlo_sc : ∀ i < q, (1 / 15000 : ℝ) ≤ (dLocClamp sh_D D a i : ℝ) / (R0 : ℝ) := fun i hi => by
          have h1 := hratio_lo i hi
          have h2 : (dLocClamp sh_D D a i : ℝ) / (R0 : ℝ) =
              ((dLocClamp sh_D D a i : ℝ) / (dLocClamp sh_D D a 0 : ℝ)) * scale := by
            dsimp [scale]; field_simp [hd0_pos.ne', hR0R.ne']
          rw [h2]
          have h3 := mul_le_mul h1 hscale_lb (by norm_num) (by positivity)
          linarith [show (1 / 15000 : ℝ) ≤ (1 / 14900 : ℝ) * (10000 / 10011 : ℝ) by norm_num]
        have hprod : (2 : ℝ) ^ 70 ≤ ((dLocClamp sh_D D a j : ℝ) / (R0 : ℝ)) *
            ((dLocClamp sh_D D a (j + 1) : ℝ) / (R0 : ℝ)) := by
          rcases hcl with h1 | h2
          · have hlo := hlo_sc (j + 1) hj
            have hnum : (2 : ℝ) ^ 70 ≤ (2 : ℝ) ^ 90 * (1 / 15000 : ℝ) := by norm_num
            nlinarith
          · have hlo := hlo_sc j (by omega)
            have hnum : (2 : ℝ) ^ 70 ≤ (1 / 15000 : ℝ) * (2 : ℝ) ^ 90 := by norm_num
            nlinarith
        have hsq := Real.sqrt_le_sqrt hprod
        have h235 : Real.sqrt ((2 : ℝ) ^ 70) = (2 : ℝ) ^ 35 := by
          rw [show (2 : ℝ) ^ 70 = ((2 : ℝ) ^ 35) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
        rwa [h235] at hsq)
    have hd0_le_R0 : (dLocClamp sh_D D a 0 : ℝ) ≤ 150 * (R0 : ℝ) := by
      dsimp [scale] at hscale_150; rwa [div_le_iff₀ hR0R] at hscale_150
    refine ⟨(R0 : ℝ), chP, hR0R,
      hchP_ub.trans (Nat.div_le_div_right (by omega)), hchP_c55, hchP_f0, ?_⟩
    simp only [fpPadRem, Nat.zero_add]; linarith only [hsum_d, hd0_le_R0, hR0R]

/-! ## Section 5: Local vs Global `fpRho` Comparison (`fpRho_loc_vs_glob`) -/

private theorem fpTerm_zero_sj (P : Nat) (D_r x : Int) :
    fpTerm P D_r 0 x = x * x * D_r := by
  unfold fpTerm
  dsimp only
  rw [zero_add]
  have hpow_pos : (0 : Int) < (2 : Int) ^ P := by positivity
  have h1 : (x * (2 : Int) ^ P * (x * (2 : Int) ^ P)) / (2 : Int) ^ P = x * x * (2 : Int) ^ P := by
    rw [show x * (2 : Int) ^ P * (x * (2 : Int) ^ P) = (x * x * (2 : Int) ^ P) * (2 : Int) ^ P by ring]
    exact Int.mul_ediv_cancel _ hpow_pos.ne'
  rw [h1, show x * x * (2 : Int) ^ P * D_r = (x * x * D_r) * (2 : Int) ^ P by ring]
  exact Int.mul_ediv_cancel _ hpow_pos.ne'

theorem clamped_tail_zero_of_fpRho_loc {sh_D a q : Nat} {MU : Nat → Nat → Int} {D : Nat → Int}
    {x : Nat → Int} (hq : q ≤ FP_MAX_Q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lo : ∀ j < q, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ))
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hrho : fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q x < 2 * dLocClamp sh_D D a 0) :
    ∀ r0 < q, (2 : Int) ^ 352 ≤ dLoc sh_D D a r0 → ∀ t, r0 ≤ t → t < q → x t = 0 := by
  intro r0 hr0q hcl
  have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
  have hd_pos : ∀ j < q, 0 < dLocClamp sh_D D a j := fun j hj =>
    lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo j hj))
  -- Downward induction on `d = q - 1 - t`
  suffices hall : ∀ d, ∀ t, r0 ≤ t → t < q → q - 1 - t = d → x t = 0 from fun t h1 h2 => hall (q - 1 - t) t h1 h2 rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro t ht1 ht2 hd
    have hgt0 : ∀ u, t < u → u < q → x u = 0 := fun u hu1 hu2 =>
      ih (q - 1 - u) (by omega) u (by omega) hu2 rfl
    have hsj0 : fpSj (muLoc 46 MU a) 0 t q x = 0 := by
      unfold fpSj
      exact Finset.sum_eq_zero fun u hu => by
        rw [Finset.mem_Ico] at hu; rw [hgt0 u (by omega) hu.2, zero_mul]
    by_contra hne
    have hsq1 : (1 : Int) ≤ x t * x t := by
      have : x t < 0 ∨ 0 < x t := lt_or_gt_of_ne hne
      rcases this with h | h <;> nlinarith
    have hterm_ge : dLocClamp sh_D D a t ≤
        fpTerm FP_ENUM_P (dLocClamp sh_D D a t) (fpSj (muLoc 46 MU a) 0 t q x) (x t) := by
      rw [hsj0, fpTerm_zero_sj]
      have := hd_pos t ht2; nlinarith
    have hsingle : fpTerm FP_ENUM_P (dLocClamp sh_D D a t) (fpSj (muLoc 46 MU a) 0 t q x) (x t) ≤
        fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q x := by
      unfold fpRho fpTailRho
      have hle := Finset.single_le_sum
        (f := fun j => fpTerm FP_ENUM_P (dLocClamp sh_D D a (0 + j)) (fpSj (muLoc 46 MU a) 0 j q x) (x j))
        (fun j hj => fpTerm_nonneg (by simpa only [Nat.zero_add] using hd_pos j (Finset.mem_Ico.mp hj).2))
        (Finset.mem_Ico.mpr ⟨Nat.zero_le t, ht2⟩)
      simpa only [Nat.zero_add] using hle
    have htail := (dLocClamp_clamped_tail hq ht1 ht2 hD_pos hD_lll hlb0 hub0 hcl).1
    have hleR : (dLocClamp sh_D D a t : ℝ) < 2 * (dLocClamp sh_D D a 0 : ℝ) := by
      have hI : dLocClamp sh_D D a t < 2 * dLocClamp sh_D D a 0 := lt_of_le_of_lt (hterm_ge.trans hsingle) hrho
      exact_mod_cast hI
    have hd0_pos : (0 : ℝ) < (dLocClamp sh_D D a 0 : ℝ) := by exact_mod_cast hd_pos 0 (by omega)
    nlinarith [show (2 : ℝ) < (2 : ℝ) ^ 12 by norm_num]

theorem clamped_tail_zero_of_fpRho_glob {sh_D a q : Nat} {MU : Nat → Nat → Int} {D : Nat → Int}
    {x : Nat → Int} (hq : q ≤ FP_MAX_Q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ))
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hrho : fpRho FP_P MU D a q x < 2 * D a) :
    ∀ r0 < q, (2 : Int) ^ 352 ≤ dLoc sh_D D a r0 → ∀ t, r0 ≤ t → t < q → x t = 0 := by
  intro r0 hr0q hcl
  suffices hall : ∀ d, ∀ t, r0 ≤ t → t < q → q - 1 - t = d → x t = 0 from fun t h1 h2 => hall (q - 1 - t) t h1 h2 rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro t ht1 ht2 hd
    have hgt0 : ∀ u, t < u → u < q → x u = 0 := fun u hu1 hu2 =>
      ih (q - 1 - u) (by omega) u (by omega) hu2 rfl
    have hsj0 : fpSj MU a t q x = 0 := by
      unfold fpSj
      exact Finset.sum_eq_zero fun u hu => by
        rw [Finset.mem_Ico] at hu; rw [hgt0 u (by omega) hu.2, zero_mul]
    by_contra hne
    have hsq1 : (1 : Int) ≤ x t * x t := by
      have : x t < 0 ∨ 0 < x t := lt_or_gt_of_ne hne
      rcases this with h | h <;> nlinarith
    have hterm_ge : D (a + t) ≤ fpTerm FP_P (D (a + t)) (fpSj MU a t q x) (x t) := by
      rw [hsj0, fpTerm_zero_sj]
      have := hD_pos t ht2; nlinarith
    have hsingle : fpTerm FP_P (D (a + t)) (fpSj MU a t q x) (x t) ≤ fpRho FP_P MU D a q x := by
      unfold fpRho
      exact Finset.single_le_sum
        (fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)) (Finset.mem_Ico.mpr ⟨Nat.zero_le t, ht2⟩)
    have htail := (dLocClamp_clamped_tail hq ht1 ht2 hD_pos hD_lll hlb0 hub0 hcl).2
    have hleR : (D (a + t) : ℝ) < 2 * (D a : ℝ) := by
      have hI : D (a + t) < 2 * D a := lt_of_le_of_lt (hterm_ge.trans hsingle) hrho
      exact_mod_cast hI
    have hDa_pos : (0 : ℝ) < (D a : ℝ) := by simpa only [Nat.add_zero] using (Int.cast_pos.mpr (hD_pos 0 (by omega)))
    nlinarith [show (2 : ℝ) < (2 : ℝ) ^ 12 by norm_num]

/-- Pointwise `fpTerm` real approximation: `|fpTerm P D_r sj xr - D_r * u^2| ≤ D_r / 2^P + 1`. -/
private theorem fpTerm_real_err {P : Nat} {D_r sj xr : Int} (hD : 0 < D_r) :
    |(fpTerm P D_r sj xr : ℝ) - (D_r : ℝ) * ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2| ≤
      (D_r : ℝ) / (2 : ℝ) ^ P + 1 := by
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hDR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast hD
  set u_int : Int := sj + xr * (2 : Int) ^ P
  set u : ℝ := (xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P
  set u2 : Int := (u_int * u_int) / (2 : Int) ^ P
  have hu_eq : (u_int : ℝ) = u * (2 : ℝ) ^ P := by
    dsimp only [u_int, u]; push_cast; field_simp [h2P.ne']; ring
  obtain ⟨h0a, h1a⟩ := int_ediv_pow2_bounds (u_int * u_int) P
  have ha_lo : (0 : ℝ) ≤ (u_int : ℝ) * (u_int : ℝ) - (u2 : ℝ) * (2 : ℝ) ^ P := by exact_mod_cast h0a
  have ha_hi : (u_int : ℝ) * (u_int : ℝ) - (u2 : ℝ) * (2 : ℝ) ^ P < (2 : ℝ) ^ P := by exact_mod_cast h1a
  have hu2_diff : |(u2 : ℝ) / (2 : ℝ) ^ P - u ^ 2| ≤ 1 / (2 : ℝ) ^ P := by
    rw [abs_le]
    have hsq : (u_int : ℝ) * (u_int : ℝ) = u ^ 2 * ((2 : ℝ) ^ P * (2 : ℝ) ^ P) := by rw [hu_eq]; ring
    rw [hsq] at ha_lo ha_hi
    have h1 : (0 : ℝ) ≤ u ^ 2 - (u2 : ℝ) / (2 : ℝ) ^ P := by
      have := div_nonneg ha_lo (mul_pos h2P h2P).le
      have heq : (u ^ 2 * ((2 : ℝ) ^ P * (2 : ℝ) ^ P) - (u2 : ℝ) * (2 : ℝ) ^ P) / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) =
          u ^ 2 - (u2 : ℝ) / (2 : ℝ) ^ P := by field_simp [h2P.ne']
      linarith
    have h2 : u ^ 2 - (u2 : ℝ) / (2 : ℝ) ^ P ≤ 1 / (2 : ℝ) ^ P := by
      have := div_le_div_of_nonneg_right ha_hi.le (mul_pos h2P h2P).le
      have heq : (u ^ 2 * ((2 : ℝ) ^ P * (2 : ℝ) ^ P) - (u2 : ℝ) * (2 : ℝ) ^ P) / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) =
          u ^ 2 - (u2 : ℝ) / (2 : ℝ) ^ P := by field_simp [h2P.ne']
      have heq2 : (2 : ℝ) ^ P / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) = 1 / (2 : ℝ) ^ P := by field_simp [h2P.ne']
      linarith
    exact ⟨by linarith, by linarith⟩
  obtain ⟨h0b, h1b⟩ := int_ediv_pow2_bounds (u2 * D_r) P
  have hb_lo : (0 : ℝ) ≤ (u2 : ℝ) * (D_r : ℝ) - (fpTerm P D_r sj xr : ℝ) * (2 : ℝ) ^ P := by
    unfold fpTerm; exact_mod_cast h0b
  have hb_hi : (u2 : ℝ) * (D_r : ℝ) - (fpTerm P D_r sj xr : ℝ) * (2 : ℝ) ^ P < (2 : ℝ) ^ P := by
    unfold fpTerm; exact_mod_cast h1b
  have htb : |(fpTerm P D_r sj xr : ℝ) - (D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P)| ≤ 1 := by
    rw [abs_le]
    have h1 : (0 : ℝ) ≤ (D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P) - (fpTerm P D_r sj xr : ℝ) := by
      have := div_nonneg hb_lo h2P.le
      have heq : ((u2 : ℝ) * (D_r : ℝ) - (fpTerm P D_r sj xr : ℝ) * (2 : ℝ) ^ P) / (2 : ℝ) ^ P =
          (D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P) - (fpTerm P D_r sj xr : ℝ) := by field_simp [h2P.ne']
      linarith
    have h2 : (D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P) - (fpTerm P D_r sj xr : ℝ) ≤ 1 := by
      have := div_le_div_of_nonneg_right hb_hi.le h2P.le
      have heq : ((u2 : ℝ) * (D_r : ℝ) - (fpTerm P D_r sj xr : ℝ) * (2 : ℝ) ^ P) / (2 : ℝ) ^ P =
          (D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P) - (fpTerm P D_r sj xr : ℝ) := by field_simp [h2P.ne']
      rw [div_self h2P.ne'] at this; linarith
    exact ⟨by linarith, by linarith⟩
  calc |(fpTerm P D_r sj xr : ℝ) - (D_r : ℝ) * u ^ 2|
      = |((fpTerm P D_r sj xr : ℝ) - (D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P)) +
          (D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P - u ^ 2)| := by ring_nf
    _ ≤ |(fpTerm P D_r sj xr : ℝ) - (D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P)| +
          |(D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P - u ^ 2)| := abs_add_le _ _
    _ = |(fpTerm P D_r sj xr : ℝ) - (D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P)| +
          (D_r : ℝ) * |(u2 : ℝ) / (2 : ℝ) ^ P - u ^ 2| := by rw [abs_mul, abs_of_pos hDR]
    _ ≤ 1 + (D_r : ℝ) * (1 / (2 : ℝ) ^ P) := add_le_add htb (mul_le_mul_of_nonneg_left hu2_diff hDR.le)
    _ = (D_r : ℝ) / (2 : ℝ) ^ P + 1 := by ring

/-- Unified `fpRho` comparison: local `FP192` unpacked vs global `FP2944` within `10^-6 * D a`. -/
theorem fpRho_loc_vs_glob {sh_D a q : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {x : Nat → Int}
    (hq1 : 1 ≤ q) (hq : q ≤ FP_MAX_Q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lo : ∀ j < q, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ))
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hzero_cl : ∀ r0 < q, (2 : Int) ^ 352 ≤ dLoc sh_D D a r0 → ∀ t, r0 ≤ t → t < q → x t = 0)
    (hu_bnd : ∀ r < q, dLoc sh_D D a r < (2 : Int) ^ 352 →
      |(x r : ℝ) + (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ FP_P| * Real.sqrt ((D (a + r) : ℝ) / (D a : ℝ)) ≤ 3)
    (htail_bnd : ∀ r < q, dLoc sh_D D a r < (2 : Int) ^ 352 →
      (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)|) * Real.sqrt ((D (a + r) : ℝ) / (D a : ℝ)) ≤ (2 : ℝ) ^ 140) :
    |(fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q x : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
      (fpRho FP_P MU D a q x : ℝ)| ≤ (4 / 100000000 : ℝ) * (D a : ℝ) := by
  have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
  have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast hDa_pos
  have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
  have hDa_ge : (2 : ℝ) ^ 192 * (2 : ℝ) ^ (64 * sh_D) ≤ (D a : ℝ) := by
    have h0R : (2 : ℝ) ^ 192 ≤ (dLoc sh_D D a 0 : ℝ) := by exact_mod_cast hlb0
    have h := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := 0)).2
    rw [Nat.add_zero] at h
    exact (le_div_iff₀ h2sh).mp (h0R.trans h)
  have hrew : (fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q x : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
      (fpRho FP_P MU D a q x : ℝ) =
      ∑ r ∈ Finset.Ico 0 q,
        ((fpTerm FP_ENUM_P (dLocClamp sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
         (fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ)) := by
    unfold fpRho fpTailRho
    rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by simp only [Nat.zero_add]
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ r ∈ Finset.Ico 0 q,
      |(fpTerm FP_ENUM_P (dLocClamp sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
       (fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ)| ≤
      (25 / 100000000000 : ℝ) * (D a : ℝ) := by
    intro r hr
    have hrq : r < q := (Finset.mem_Ico.mp hr).2
    by_cases hcl : dLoc sh_D D a r < (2 : Int) ^ 352
    · rw [dLocClamp_eq_dLoc hcl]
      have hDr_pos : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hrq
      have hdl_pos : 0 < dLoc sh_D D a r := by
        have h1 := dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo r hrq)
        rw [dLocClamp_eq_dLoc hcl] at h1; exact lt_of_lt_of_le (by positivity) h1
      set u_l : ℝ := (x r : ℝ) + (fpSj (muLoc 46 MU a) 0 r q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P
      set u_g : ℝ := (x r : ℝ) + (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ FP_P
      set s_r : ℝ := Real.sqrt ((D (a + r) : ℝ) / (D a : ℝ))
      have hsr_pos : 0 < s_r := Real.sqrt_pos.mpr (div_pos hDr_pos hDaR)
      have hsr_sq : s_r ^ 2 = (D (a + r) : ℝ) / (D a : ℝ) := Real.sq_sqrt (div_pos hDr_pos hDaR).le
      have hDr_eq : (D (a + r) : ℝ) = s_r ^ 2 * (D a : ℝ) := by rw [hsr_sq]; field_simp [hDaR.ne']
      have hDr_ub : (D (a + r) : ℝ) ≤ (2 : ℝ) ^ 160 * (D a : ℝ) := by
        have hdl_lt : (dLoc sh_D D a r : ℝ) + 1 ≤ (2 : ℝ) ^ 352 := by
          have : dLoc sh_D D a r + 1 ≤ (2 : Int) ^ 352 := by omega
          exact_mod_cast this
        have hrb := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := r)).1
        have h1 : (D (a + r) : ℝ) ≤ (2 : ℝ) ^ 352 * (2 : ℝ) ^ (64 * sh_D) := (div_le_iff₀ h2sh).mp (by linarith)
        have h2 : (2 : ℝ) ^ 352 * (2 : ℝ) ^ (64 * sh_D) = (2 : ℝ) ^ 160 * ((2 : ℝ) ^ 192 * (2 : ℝ) ^ (64 * sh_D)) := by
          rw [← mul_assoc, show (2 : ℝ) ^ 352 = (2 : ℝ) ^ 160 * (2 : ℝ) ^ 192 by rw [← pow_add]]
        have h3 := mul_le_mul_of_nonneg_left hDa_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 160)
        exact (h1.trans_eq h2).trans h3
      -- `|u_l - u_g| * s_r ≤ 2^(-62)`
      have hdu_sr : |u_l - u_g| * s_r ≤ (1 / 2 : ℝ) ^ 52 := by
        have hq := fpSj_loc_err (P_words := 46) (by decide) MU a r q x
        have hqR : |(fpSj (muLoc 46 MU a) 0 r q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P -
            (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ FP_P| ≤
            (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)|) / (2 : ℝ) ^ FP_ENUM_P := by
          have hcast : (((|(fpSj (muLoc 46 MU a) 0 r q x : ℚ) / (2 : ℚ) ^ FP_ENUM_P -
              (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ (64 * 46)| : ℚ) : ℝ)) ≤
              (((∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) / (2 : ℚ) ^ FP_ENUM_P : ℚ) : ℝ) := by exact_mod_cast hq
          have hFP_eq : 64 * 46 = FP_P := rfl
          rw [hFP_eq] at hcast
          simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
            Rat.cast_sum, Rat.cast_ofNat] using hcast
        have hrew_u : u_l - u_g = (fpSj (muLoc 46 MU a) 0 r q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P -
            (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ FP_P := by dsimp [u_l, u_g]; ring
        rw [hrew_u]
        have hmul := mul_le_mul_of_nonneg_right hqR hsr_pos.le
        rw [div_mul_eq_mul_div] at hmul
        have htb := htail_bnd r hrq hcl
        have hdiv : (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)|) * s_r / (2 : ℝ) ^ FP_ENUM_P ≤ (1 / 2 : ℝ) ^ 52 := by
          unfold FP_ENUM_P
          rw [div_le_iff₀ (by positivity)]
          have hnum : (2 : ℝ) ^ 140 = (1 / 2 : ℝ) ^ 52 * (2 : ℝ) ^ 192 := by norm_num
          linarith
        exact hmul.trans hdiv
      have hug_sr : |u_g| * s_r ≤ 3 := hu_bnd r hrq hcl
      have hul_sr : |u_l| * s_r ≤ 4 := by
        have htri : |u_l| ≤ |u_g| + |u_l - u_g| := by
          calc |u_l| = |u_g + (u_l - u_g)| := by ring_nf
            _ ≤ |u_g| + |u_l - u_g| := abs_add_le _ _
        have h1 := mul_le_mul_of_nonneg_right htri hsr_pos.le
        rw [add_mul] at h1
        have hsmall : (1 / 2 : ℝ) ^ 52 ≤ 1 := by norm_num
        linarith
      -- Bound the 4 error pieces:
      -- (1) local fpTerm rounding * 2^(64*sh_D)
      have he1 : |(fpTerm FP_ENUM_P (dLoc sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
          (dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) * u_l ^ 2| ≤ (24 / 100000000000 : ℝ) * (D a : ℝ) := by
        have hft := fpTerm_real_err (P := FP_ENUM_P) (D_r := dLoc sh_D D a r) (sj := fpSj (muLoc 46 MU a) 0 r q x) (xr := x r) hdl_pos
        have hm := mul_le_mul_of_nonneg_right hft h2sh.le
        have hrew_l : |(fpTerm FP_ENUM_P (dLoc sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) -
            (dLoc sh_D D a r : ℝ) * u_l ^ 2| * (2 : ℝ) ^ (64 * sh_D) =
            |(fpTerm FP_ENUM_P (dLoc sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
            (dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) * u_l ^ 2| := by
          conv_lhs => rw [← abs_of_pos h2sh]
          rw [← abs_mul]; congr 1; ring
        rw [hrew_l] at hm
        have hdl_le : (dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) ≤ (D (a + r) : ℝ) :=
          (le_div_iff₀ h2sh).mp (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := r)).2
        have hrhs : ((dLoc sh_D D a r : ℝ) / (2 : ℝ) ^ FP_ENUM_P + 1) * (2 : ℝ) ^ (64 * sh_D) ≤
            (24 / 100000000000 : ℝ) * (D a : ℝ) := by
          unfold FP_ENUM_P
          have h1 : (dLoc sh_D D a r : ℝ) / (2 : ℝ) ^ 192 * (2 : ℝ) ^ (64 * sh_D) ≤ (D (a + r) : ℝ) / (2 : ℝ) ^ 192 := by
            rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hdl_le (by positivity)
          have h2 : (D (a + r) : ℝ) / (2 : ℝ) ^ 192 ≤ (2 : ℝ) ^ 160 / (2 : ℝ) ^ 192 * (D a : ℝ) := by
            rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hDr_ub (by positivity)
          have h3 : (2 : ℝ) ^ (64 * sh_D) ≤ (D a : ℝ) / (2 : ℝ) ^ 192 := (le_div_iff₀ (by positivity)).mpr (by linarith)
          have hnum : (2 : ℝ) ^ 160 / (2 : ℝ) ^ 192 + 1 / (2 : ℝ) ^ 192 ≤ 24 / 100000000000 := by norm_num
          nlinarith
        exact hm.trans hrhs
      -- (2) `|(dLoc * 2^(64*sh_D) - D(a+r)) * u_l^2| ≤ 16 * 14885 / 2^192 * D a`
      have he2 : |((dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) - (D (a + r) : ℝ)) * u_l ^ 2| ≤
          (1 / 1000000000000 : ℝ) * (D a : ℝ) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg u_l)]
        have hdd : |(dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) - (D (a + r) : ℝ)| ≤ (2 : ℝ) ^ (64 * sh_D) := by
          have hq := dLoc_approx sh_D D a r
          have hR : (((|(dLoc sh_D D a r : ℚ) * (2 : ℚ) ^ (64 * sh_D) - (D (a + r) : ℚ)| : ℚ) : ℝ)) ≤
              (((2 : ℚ) ^ (64 * sh_D) : ℚ) : ℝ) := by exact_mod_cast hq
          simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hR
        have hul2 : u_l ^ 2 ≤ 16 * ((D a : ℝ) / (D (a + r) : ℝ)) := by
          have hsq : (|u_l| * s_r) ^ 2 ≤ 16 := by nlinarith [mul_nonneg (abs_nonneg u_l) hsr_pos.le]
          rw [mul_pow, sq_abs, hsr_sq] at hsq
          have h1 := mul_le_mul_of_nonneg_right hsq (div_pos hDaR hDr_pos).le
          have heq : u_l ^ 2 * ((D (a + r) : ℝ) / (D a : ℝ)) * ((D a : ℝ) / (D (a + r) : ℝ)) = u_l ^ 2 := by
            field_simp [hDaR.ne', hDr_pos.ne']
          linarith
        have hrat : (D a : ℝ) / (D (a + r) : ℝ) ≤ 14885 := (div_le_iff₀ hDr_pos).mpr (by linarith [hD_lo r hrq])
        have hul2_num : u_l ^ 2 ≤ 16 * 14885 := by linarith
        have h2sh_le : (2 : ℝ) ^ (64 * sh_D) ≤ (1 / (2 : ℝ) ^ 192) * (D a : ℝ) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
        have hprod := mul_le_mul hdd hul2_num (sq_nonneg u_l) (by positivity)
        have hnum : (1 / (2 : ℝ) ^ 192) * (16 * 14885) ≤ 1 / 1000000000000 := by norm_num
        nlinarith
      -- (3) `|D(a+r) * (u_l^2 - u_g^2)| ≤ 7 * 2^(-62) * D a`
      have he3 : |(D (a + r) : ℝ) * (u_l ^ 2 - u_g ^ 2)| ≤ (1 / 1000000000000 : ℝ) * (D a : ℝ) := by
        rw [abs_mul, abs_of_pos hDr_pos, hDr_eq, show u_l ^ 2 - u_g ^ 2 = (u_l + u_g) * (u_l - u_g) by ring, abs_mul]
        have hrew3 : s_r ^ 2 * (D a : ℝ) * (|u_l + u_g| * |u_l - u_g|) =
            (|u_l + u_g| * s_r) * (|u_l - u_g| * s_r) * (D a : ℝ) := by ring
        rw [hrew3]
        have hsum_sr : |u_l + u_g| * s_r ≤ 7 := by
          have htri := mul_le_mul_of_nonneg_right (abs_add_le u_l u_g) hsr_pos.le
          rw [add_mul] at htri; linarith
        have hprod : (|u_l + u_g| * s_r) * (|u_l - u_g| * s_r) ≤ 7 * (1 / 2 : ℝ) ^ 52 :=
          mul_le_mul hsum_sr hdu_sr (mul_nonneg (abs_nonneg _) hsr_pos.le) (by norm_num)
        have hnum : 7 * (1 / 2 : ℝ) ^ 52 ≤ 1 / 1000000000000 := by norm_num
        nlinarith
      -- (4) global fpTerm rounding `≤ D(a+r) / 2^2944 + 1 ≤ 10^-12 * D a`
      have he4 : |(fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) - (D (a + r) : ℝ) * u_g ^ 2| ≤
          (1 / 1000000000000 : ℝ) * (D a : ℝ) := by
        have hft := fpTerm_real_err (P := FP_P) (D_r := D (a + r)) (sj := fpSj MU a r q x) (xr := x r) (hD_pos r hrq)
        have h1 : (D (a + r) : ℝ) / (2 : ℝ) ^ FP_P ≤ (2 : ℝ) ^ 160 / (2 : ℝ) ^ 2944 * (D a : ℝ) := by
          change (D (a + r) : ℝ) / (2 : ℝ) ^ 2944 ≤ _; rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hDr_ub (by positivity)
        have h2 : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ 192) * (D a : ℝ) := by
          have : (2 : ℝ) ^ 192 ≤ (D a : ℝ) := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (64 * sh_D) := one_le_pow₀ (by norm_num)
            nlinarith
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
        have hnum : (2 : ℝ) ^ 160 / (2 : ℝ) ^ 2944 + 1 / (2 : ℝ) ^ 192 ≤ 1 / 1000000000000 := by
          have h1 : (2 : ℝ) ^ 160 / (2 : ℝ) ^ 2944 ≤ 1 / (2 : ℝ) ^ 192 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by decide)
          have h2 : (2 : ℝ) / (2 : ℝ) ^ 192 ≤ 1 / 1000000000000 := by norm_num
          linarith
        nlinarith
      have htri : |(fpTerm FP_ENUM_P (dLoc sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
          (fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ)| ≤
          |(fpTerm FP_ENUM_P (dLoc sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
            (dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) * u_l ^ 2| +
          |((dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) - (D (a + r) : ℝ)) * u_l ^ 2| +
          |(D (a + r) : ℝ) * (u_l ^ 2 - u_g ^ 2)| +
          |(fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) - (D (a + r) : ℝ) * u_g ^ 2| := by
        set A := (fpTerm FP_ENUM_P (dLoc sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D)
        set B := (dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) * u_l ^ 2
        set C := (D (a + r) : ℝ) * u_l ^ 2
        set E := (D (a + r) : ℝ) * u_g ^ 2
        set F := (fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ)
        have hBC : B - C = ((dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) - (D (a + r) : ℝ)) * u_l ^ 2 := by ring
        have hCE : C - E = (D (a + r) : ℝ) * (u_l ^ 2 - u_g ^ 2) := by ring
        rw [← hBC, ← hCE]
        calc |A - F| = |(A - B) + (B - C) + (C - E) + (E - F)| := by ring_nf
          _ ≤ |(A - B) + (B - C) + (C - E)| + |E - F| := abs_add_le _ _
          _ ≤ |(A - B) + (B - C)| + |C - E| + |E - F| := by linarith [abs_add_le ((A - B) + (B - C)) (C - E)]
          _ ≤ |A - B| + |B - C| + |C - E| + |E - F| := by linarith [abs_add_le (A - B) (B - C)]
          _ = |A - B| + |B - C| + |C - E| + |F - E| := by rw [abs_sub_comm E F]
      have hnum : (24 / 100000000000 : ℝ) + 3 * (1 / 1000000000000 : ℝ) ≤ 25 / 100000000000 := by norm_num
      have htot : (24 / 100000000000 : ℝ) * (D a : ℝ) + (1 / 1000000000000 : ℝ) * (D a : ℝ) +
          (1 / 1000000000000 : ℝ) * (D a : ℝ) + (1 / 1000000000000 : ℝ) * (D a : ℝ) ≤
          (25 / 100000000000 : ℝ) * (D a : ℝ) := by nlinarith
      exact htri.trans (by linarith only [he1, he2, he3, he4, htot])
    · -- Clamped `r`: `x t = 0` for all `t ≥ r`, so both `fpTerm`s are 0!
      have hxr0 : x r = 0 := hzero_cl r hrq (not_lt.mp hcl) r le_rfl hrq
      have hsj_l0 : fpSj (muLoc 46 MU a) 0 r q x = 0 := by
        unfold fpSj; exact Finset.sum_eq_zero fun t ht => by
          rw [Finset.mem_Ico] at ht; rw [hzero_cl r hrq (not_lt.mp hcl) t (by omega) ht.2, zero_mul]
      have hsj_g0 : fpSj MU a r q x = 0 := by
        unfold fpSj; exact Finset.sum_eq_zero fun t ht => by
          rw [Finset.mem_Ico] at ht; rw [hzero_cl r hrq (not_lt.mp hcl) t (by omega) ht.2, zero_mul]
      rw [hxr0, hsj_l0, hsj_g0, fpTerm_zero_sj, fpTerm_zero_sj]
      simp; positivity
  calc ∑ r ∈ Finset.Ico 0 q,
        |(fpTerm FP_ENUM_P (dLocClamp sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
         (fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ)|
      ≤ ∑ _r ∈ Finset.Ico 0 q, ((25 / 100000000000 : ℝ) * (D a : ℝ)) := Finset.sum_le_sum hterm
    _ = (q : ℝ) * ((25 / 100000000000 : ℝ) * (D a : ℝ)) := by simp
    _ ≤ (4 / 100000000 : ℝ) * (D a : ℝ) := by
        have hqR : (q : ℝ) ≤ 160 := by unfold FP_MAX_Q at hq; exact_mod_cast hq
        nlinarith

/-- One-sided `fpTerm` upper bound: floor division only rounds down, so `fpTerm P D_r sj xr ≤ D_r * u^2`. -/
private theorem fpTerm_le_real {P : Nat} {D_r sj xr : Int} (hD : 0 < D_r) :
    (fpTerm P D_r sj xr : ℝ) ≤ (D_r : ℝ) * ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 := by
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hDR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast hD
  set u_int : Int := sj + xr * (2 : Int) ^ P
  set u : ℝ := (xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P
  set u2 : Int := (u_int * u_int) / (2 : Int) ^ P
  have hu_eq : (u_int : ℝ) = u * (2 : ℝ) ^ P := by
    dsimp only [u_int, u]; push_cast; field_simp [h2P.ne']; ring
  have ha_lo : (0 : ℝ) ≤ (u_int : ℝ) * (u_int : ℝ) - (u2 : ℝ) * (2 : ℝ) ^ P := by
    exact_mod_cast (int_ediv_pow2_bounds (u_int * u_int) P).1
  have hu2_le : (u2 : ℝ) / (2 : ℝ) ^ P ≤ u ^ 2 := by
    have hsq : (u_int : ℝ) * (u_int : ℝ) = u ^ 2 * ((2 : ℝ) ^ P * (2 : ℝ) ^ P) := by rw [hu_eq]; ring
    rw [hsq] at ha_lo
    have := div_nonneg ha_lo (mul_pos h2P h2P).le
    have heq : (u ^ 2 * ((2 : ℝ) ^ P * (2 : ℝ) ^ P) - (u2 : ℝ) * (2 : ℝ) ^ P) / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) =
        u ^ 2 - (u2 : ℝ) / (2 : ℝ) ^ P := by field_simp [h2P.ne']
    linarith
  have hb_lo : (0 : ℝ) ≤ (u2 : ℝ) * (D_r : ℝ) - (fpTerm P D_r sj xr : ℝ) * (2 : ℝ) ^ P := by
    unfold fpTerm; exact_mod_cast (int_ediv_pow2_bounds (u2 * D_r) P).1
  have hft_le : (fpTerm P D_r sj xr : ℝ) ≤ (D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P) := by
    have := div_nonneg hb_lo h2P.le
    have heq : ((u2 : ℝ) * (D_r : ℝ) - (fpTerm P D_r sj xr : ℝ) * (2 : ℝ) ^ P) / (2 : ℝ) ^ P =
        (D_r : ℝ) * ((u2 : ℝ) / (2 : ℝ) ^ P) - (fpTerm P D_r sj xr : ℝ) := by field_simp [h2P.ne']
    linarith
  exact hft_le.trans (mul_le_mul_of_nonneg_left hu2_le hDR.le)

/-- Sharp one-sided upper bound: `fpRho_loc * 2^(64*sh_D) ≤ fpRho_glob + 10^-9 * D a`
(zero `2^(-32)` rounding penalty in the upper direction because `fpTerm` rounds down!). -/
theorem fpRho_loc_le_glob_add {sh_D a q : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {x : Nat → Int}
    (hq1 : 1 ≤ q) (hq : q ≤ FP_MAX_Q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lo : ∀ j < q, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ))
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hzero_cl : ∀ r0 < q, (2 : Int) ^ 352 ≤ dLoc sh_D D a r0 → ∀ t, r0 ≤ t → t < q → x t = 0)
    (hu_bnd : ∀ r < q, dLoc sh_D D a r < (2 : Int) ^ 352 →
      |(x r : ℝ) + (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ FP_P| * Real.sqrt ((D (a + r) : ℝ) / (D a : ℝ)) ≤ 3)
    (htail_bnd : ∀ r < q, dLoc sh_D D a r < (2 : Int) ^ 352 →
      (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)|) * Real.sqrt ((D (a + r) : ℝ) / (D a : ℝ)) ≤ (2 : ℝ) ^ 140) :
    (fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q x : ℝ) * (2 : ℝ) ^ (64 * sh_D) ≤
      (fpRho FP_P MU D a q x : ℝ) + (1 / 1000000000 : ℝ) * (D a : ℝ) := by
  have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
  have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast hDa_pos
  have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
  have hDa_ge : (2 : ℝ) ^ 192 * (2 : ℝ) ^ (64 * sh_D) ≤ (D a : ℝ) := by
    have h0R : (2 : ℝ) ^ 192 ≤ (dLoc sh_D D a 0 : ℝ) := by exact_mod_cast hlb0
    have h := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := 0)).2
    rw [Nat.add_zero] at h
    exact (le_div_iff₀ h2sh).mp (h0R.trans h)
  have hrew : (fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q x : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
      (fpRho FP_P MU D a q x : ℝ) =
      ∑ r ∈ Finset.Ico 0 q,
        ((fpTerm FP_ENUM_P (dLocClamp sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
         (fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ)) := by
    unfold fpRho fpTailRho
    rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by simp only [Nat.zero_add]
  suffices hsub : (fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q x : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
      (fpRho FP_P MU D a q x : ℝ) ≤ (1 / 1000000000 : ℝ) * (D a : ℝ) by linarith
  rw [hrew]
  have hterm : ∀ r ∈ Finset.Ico 0 q,
      (fpTerm FP_ENUM_P (dLocClamp sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
      (fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) ≤ (3 / 1000000000000 : ℝ) * (D a : ℝ) := by
    intro r hr
    have hrq : r < q := (Finset.mem_Ico.mp hr).2
    by_cases hcl : dLoc sh_D D a r < (2 : Int) ^ 352
    · rw [dLocClamp_eq_dLoc hcl]
      have hDr_pos : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hrq
      have hdl_pos : 0 < dLoc sh_D D a r := by
        have h1 := dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo r hrq)
        rw [dLocClamp_eq_dLoc hcl] at h1; exact lt_of_lt_of_le (by positivity) h1
      set u_l : ℝ := (x r : ℝ) + (fpSj (muLoc 46 MU a) 0 r q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P
      set u_g : ℝ := (x r : ℝ) + (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ FP_P
      set s_r : ℝ := Real.sqrt ((D (a + r) : ℝ) / (D a : ℝ))
      have hsr_pos : 0 < s_r := Real.sqrt_pos.mpr (div_pos hDr_pos hDaR)
      have hsr_sq : s_r ^ 2 = (D (a + r) : ℝ) / (D a : ℝ) := Real.sq_sqrt (div_pos hDr_pos hDaR).le
      have hDr_eq : (D (a + r) : ℝ) = s_r ^ 2 * (D a : ℝ) := by rw [hsr_sq]; field_simp [hDaR.ne']
      have hDr_ub : (D (a + r) : ℝ) ≤ (2 : ℝ) ^ 160 * (D a : ℝ) := by
        have hdl_lt : (dLoc sh_D D a r : ℝ) + 1 ≤ (2 : ℝ) ^ 352 := by
          have : dLoc sh_D D a r + 1 ≤ (2 : Int) ^ 352 := by omega
          exact_mod_cast this
        have hrb := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := r)).1
        have h1 : (D (a + r) : ℝ) ≤ (2 : ℝ) ^ 352 * (2 : ℝ) ^ (64 * sh_D) := (div_le_iff₀ h2sh).mp (by linarith)
        have h2 : (2 : ℝ) ^ 352 * (2 : ℝ) ^ (64 * sh_D) = (2 : ℝ) ^ 160 * ((2 : ℝ) ^ 192 * (2 : ℝ) ^ (64 * sh_D)) := by
          rw [← mul_assoc, show (2 : ℝ) ^ 352 = (2 : ℝ) ^ 160 * (2 : ℝ) ^ 192 by rw [← pow_add]]
        have h3 := mul_le_mul_of_nonneg_left hDa_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 160)
        exact (h1.trans_eq h2).trans h3
      have hdu_sr : |u_l - u_g| * s_r ≤ (1 / 2 : ℝ) ^ 52 := by
        have hq := fpSj_loc_err (P_words := 46) (by decide) MU a r q x
        have hqR : |(fpSj (muLoc 46 MU a) 0 r q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P -
            (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ FP_P| ≤
            (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)|) / (2 : ℝ) ^ FP_ENUM_P := by
          have hcast : (((|(fpSj (muLoc 46 MU a) 0 r q x : ℚ) / (2 : ℚ) ^ FP_ENUM_P -
              (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ (64 * 46)| : ℚ) : ℝ)) ≤
              (((∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) / (2 : ℚ) ^ FP_ENUM_P : ℚ) : ℝ) := by exact_mod_cast hq
          have hFP_eq : 64 * 46 = FP_P := rfl
          rw [hFP_eq] at hcast
          simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
            Rat.cast_sum, Rat.cast_ofNat] using hcast
        have hrew_u : u_l - u_g = (fpSj (muLoc 46 MU a) 0 r q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P -
            (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ FP_P := by dsimp [u_l, u_g]; ring
        rw [hrew_u]
        have hmul := mul_le_mul_of_nonneg_right hqR hsr_pos.le
        rw [div_mul_eq_mul_div] at hmul
        have htb := htail_bnd r hrq hcl
        have hdiv : (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)|) * s_r / (2 : ℝ) ^ FP_ENUM_P ≤ (1 / 2 : ℝ) ^ 52 := by
          unfold FP_ENUM_P; rw [div_le_iff₀ (by positivity)]
          have hnum : (2 : ℝ) ^ 140 = (1 / 2 : ℝ) ^ 52 * (2 : ℝ) ^ 192 := by norm_num
          linarith
        exact hmul.trans hdiv
      have hug_sr : |u_g| * s_r ≤ 3 := hu_bnd r hrq hcl
      have hul_sr : |u_l| * s_r ≤ 4 := by
        have htri : |u_l| ≤ |u_g| + |u_l - u_g| := by
          calc |u_l| = |u_g + (u_l - u_g)| := by ring_nf
            _ ≤ |u_g| + |u_l - u_g| := abs_add_le _ _
        have h1 := mul_le_mul_of_nonneg_right htri hsr_pos.le
        rw [add_mul] at h1
        have hsmall : (1 / 2 : ℝ) ^ 52 ≤ 1 := by norm_num
        linarith
      -- Local term ≤ dLoc * 2^(64*sh_D) * u_l^2 ≤ D(a+r) * u_l^2
      have hloc_le : (fpTerm FP_ENUM_P (dLoc sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D) ≤
          (D (a + r) : ℝ) * u_l ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right (fpTerm_le_real (P := FP_ENUM_P) (D_r := dLoc sh_D D a r)
          (sj := fpSj (muLoc 46 MU a) 0 r q x) (xr := x r) hdl_pos) h2sh.le
        have hdl_le : (dLoc sh_D D a r : ℝ) * (2 : ℝ) ^ (64 * sh_D) ≤ (D (a + r) : ℝ) :=
          (le_div_iff₀ h2sh).mp (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := r)).2
        have h2 := mul_le_mul_of_nonneg_right hdl_le (sq_nonneg u_l)
        linarith
      have he3 : (D (a + r) : ℝ) * (u_l ^ 2 - u_g ^ 2) ≤ (1 / 1000000000000 : ℝ) * (D a : ℝ) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_pos hDr_pos, hDr_eq, show u_l ^ 2 - u_g ^ 2 = (u_l + u_g) * (u_l - u_g) by ring, abs_mul]
        have hrew3 : s_r ^ 2 * (D a : ℝ) * (|u_l + u_g| * |u_l - u_g|) =
            (|u_l + u_g| * s_r) * (|u_l - u_g| * s_r) * (D a : ℝ) := by ring
        rw [hrew3]
        have hsum_sr : |u_l + u_g| * s_r ≤ 7 := by
          have htri := mul_le_mul_of_nonneg_right (abs_add_le u_l u_g) hsr_pos.le
          rw [add_mul] at htri; linarith
        have hprod : (|u_l + u_g| * s_r) * (|u_l - u_g| * s_r) ≤ 7 * (1 / 2 : ℝ) ^ 52 :=
          mul_le_mul hsum_sr hdu_sr (mul_nonneg (abs_nonneg _) hsr_pos.le) (by norm_num)
        have hnum : 7 * (1 / 2 : ℝ) ^ 52 ≤ 1 / 1000000000000 := by norm_num
        nlinarith
      have he4 : (D (a + r) : ℝ) * u_g ^ 2 - (fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) ≤
          (1 / 1000000000000 : ℝ) * (D a : ℝ) := by
        have hft := fpTerm_real_err (P := FP_P) (D_r := D (a + r)) (sj := fpSj MU a r q x) (xr := x r) (hD_pos r hrq)
        have h1 : (D (a + r) : ℝ) / (2 : ℝ) ^ FP_P ≤ (2 : ℝ) ^ 160 / (2 : ℝ) ^ 2944 * (D a : ℝ) := by
          change (D (a + r) : ℝ) / (2 : ℝ) ^ 2944 ≤ _; rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hDr_ub (by positivity)
        have h2 : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ 192) * (D a : ℝ) := by
          have : (2 : ℝ) ^ 192 ≤ (D a : ℝ) := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (64 * sh_D) := one_le_pow₀ (by norm_num)
            nlinarith
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
        have hnum : (2 : ℝ) ^ 160 / (2 : ℝ) ^ 2944 + 1 / (2 : ℝ) ^ 192 ≤ 1 / 1000000000000 := by
          have h1 : (2 : ℝ) ^ 160 / (2 : ℝ) ^ 2944 ≤ 1 / (2 : ℝ) ^ 192 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by decide)
          have h2 : (2 : ℝ) / (2 : ℝ) ^ 192 ≤ 1 / 1000000000000 := by norm_num
          linarith
        have hle_abs : (D (a + r) : ℝ) * u_g ^ 2 - (fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) ≤
            |(fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) - (D (a + r) : ℝ) * u_g ^ 2| := by
          rw [abs_sub_comm]; exact le_abs_self _
        nlinarith
      linarith
    · have hxr0 : x r = 0 := hzero_cl r hrq (not_lt.mp hcl) r le_rfl hrq
      have hsj_l0 : fpSj (muLoc 46 MU a) 0 r q x = 0 := by
        unfold fpSj; exact Finset.sum_eq_zero fun t ht => by
          rw [Finset.mem_Ico] at ht; rw [hzero_cl r hrq (not_lt.mp hcl) t (by omega) ht.2, zero_mul]
      have hsj_g0 : fpSj MU a r q x = 0 := by
        unfold fpSj; exact Finset.sum_eq_zero fun t ht => by
          rw [Finset.mem_Ico] at ht; rw [hzero_cl r hrq (not_lt.mp hcl) t (by omega) ht.2, zero_mul]
      rw [hxr0, hsj_l0, hsj_g0, fpTerm_zero_sj, fpTerm_zero_sj]
      simp; positivity
  calc ∑ r ∈ Finset.Ico 0 q,
        ((fpTerm FP_ENUM_P (dLocClamp sh_D D a r) (fpSj (muLoc 46 MU a) 0 r q x) (x r) : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
         (fpTerm FP_P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ))
      ≤ ∑ _r ∈ Finset.Ico 0 q, ((3 / 1000000000000 : ℝ) * (D a : ℝ)) := Finset.sum_le_sum hterm
    _ = (q : ℝ) * ((3 / 1000000000000 : ℝ) * (D a : ℝ)) := by simp
    _ ≤ (1 / 1000000000 : ℝ) * (D a : ℝ) := by
        have hqR : (q : ℝ) ≤ 160 := by unfold FP_MAX_Q at hq; exact_mod_cast hq
        nlinarith

/-- Primal LLL cancellation: when `|MU / 2^FP_P| ≤ 502/1000`, `hD_lll`, and `|u_t| ≤ √(3 * D a / D(a+t))`
for all `t ∈ (r, q)`, then `(∑_{t > r} |x t|) * √(D(a+r)/D a) ≤ 2^130`! -/
theorem primal_tail_cancel {a q r : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {x : Nat → Int}
    (hq : q ≤ FP_MAX_Q) (hrq : r < q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ))
    (hmu_le : ∀ t u, u < t → t < q → |(MU (a + t) (a + u) : ℝ) / (2 : ℝ) ^ FP_P| ≤ 502 / 1000)
    (hu_le : ∀ t, r < t → t < q →
      |(x t : ℝ) + (fpSj MU a t q x : ℝ) / (2 : ℝ) ^ FP_P| ≤
        Real.sqrt (3 * (D a : ℝ) / (D (a + t) : ℝ))) :
    (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)|) * Real.sqrt ((D (a + r) : ℝ) / (D a : ℝ)) ≤ (2 : ℝ) ^ 140 := by
  have hDa_pos : (0 : ℝ) < (D a : ℝ) := by simpa only [Nat.add_zero] using (Int.cast_pos.mpr (hD_pos 0 (by omega)))
  have hDr_pos : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hrq
  set s_r : ℝ := Real.sqrt ((D (a + r) : ℝ) / (D a : ℝ))
  have hsr_pos : 0 < s_r := Real.sqrt_pos.mpr (div_pos hDr_pos hDa_pos)
  -- For any `t ∈ (r, q)`: `|u_t| * s_r ≤ √3 * (6/5)^(t - r)`
  have hu_sr : ∀ t, r < t → t < q →
      |(x t : ℝ) + (fpSj MU a t q x : ℝ) / (2 : ℝ) ^ FP_P| * s_r ≤ 2 * (6 / 5 : ℝ) ^ (t - r) := fun t ht1 ht2 => by
    have hch := lll_chain_D hD_pos hD_lll r t (by omega) ht2
    have hDt_pos : (0 : ℝ) < (D (a + t) : ℝ) := by exact_mod_cast hD_pos t ht2
    have hprod : (3 * (D a : ℝ) / (D (a + t) : ℝ)) * ((D (a + r) : ℝ) / (D a : ℝ)) ≤
        4 * ((6 / 5 : ℝ) ^ (t - r)) ^ 2 := by
      have hrew : (3 * (D a : ℝ) / (D (a + t) : ℝ)) * ((D (a + r) : ℝ) / (D a : ℝ)) =
          3 * ((D (a + r) : ℝ) / (D (a + t) : ℝ)) := by field_simp [hDa_pos.ne', hDt_pos.ne']
      rw [hrew]
      have hdiv : (D (a + r) : ℝ) / (D (a + t) : ℝ) ≤ (144 / 100 : ℝ) ^ (t - r) :=
        (div_le_iff₀ hDt_pos).mpr hch
      have hsq : ((6 / 5 : ℝ) ^ (t - r)) ^ 2 = (144 / 100 : ℝ) ^ (t - r) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsq]; linarith [show (0 : ℝ) ≤ (144 / 100 : ℝ) ^ (t - r) by positivity]
    have hsq := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_sq (by positivity)] at hsq
    exact (mul_le_mul_of_nonneg_right (hu_le t ht1 ht2) hsr_pos.le).trans hsq
  -- Downward induction on `S(k) = (∑_{t ∈ [k, q)} |x t|) * s_r ≤ 4 * (181/100)^(q - k) * (6/5)^(q - 1 - r)`
  have hS_ind : ∀ d, ∀ k, r + 1 ≤ k → k ≤ q → q - k = d →
      (∑ t ∈ Finset.Ico k q, |(x t : ℝ)|) * s_r ≤ 4 * ((151 / 100 : ℝ) ^ d - 1) * (6 / 5 : ℝ) ^ (q - 1 - r) := by
    intro d
    induction d with
    | zero =>
      intro k _ hkq hd
      have hk_eq : k = q := by omega
      subst hk_eq; simp
    | succ m ih =>
      intro k hk1 hkq hd
      have hk_lt : k < q := by omega
      have hih := ih (k + 1) (by omega) (by omega) (by omega)
      have hsplit : Finset.Ico k q = insert k (Finset.Ico (k + 1) q) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), add_mul]
      have hsj_le : |(fpSj MU a k q x : ℝ) / (2 : ℝ) ^ FP_P| ≤
          (502 / 1000 : ℝ) * ∑ t ∈ Finset.Ico (k + 1) q, |(x t : ℝ)| := by
        unfold fpSj; push_cast; rw [Finset.sum_div]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        rw [mul_div_assoc, abs_mul]
        calc |(x t : ℝ)| * |(MU (a + t) (a + k) : ℝ) / (2 : ℝ) ^ FP_P|
            ≤ |(x t : ℝ)| * (502 / 1000 : ℝ) := mul_le_mul_of_nonneg_left (hmu_le t k (by omega) ht2) (abs_nonneg _)
          _ = (502 / 1000 : ℝ) * |(x t : ℝ)| := by ring
      have hxk : |(x k : ℝ)| ≤ |(x k : ℝ) + (fpSj MU a k q x : ℝ) / (2 : ℝ) ^ FP_P| +
          |(fpSj MU a k q x : ℝ) / (2 : ℝ) ^ FP_P| := by
        calc |(x k : ℝ)| = |((x k : ℝ) + (fpSj MU a k q x : ℝ) / (2 : ℝ) ^ FP_P) -
              (fpSj MU a k q x : ℝ) / (2 : ℝ) ^ FP_P| := by ring_nf
          _ ≤ _ := abs_sub _ _
      have hxk_sr : |(x k : ℝ)| * s_r ≤ 2 * (6 / 5 : ℝ) ^ (q - 1 - r) +
          (502 / 1000 : ℝ) * ((∑ t ∈ Finset.Ico (k + 1) q, |(x t : ℝ)|) * s_r) := by
        have h1 := mul_le_mul_of_nonneg_right hxk hsr_pos.le
        rw [add_mul] at h1
        have h2 := (hu_sr k (by omega) hk_lt).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : k - r ≤ q - 1 - r)) (by norm_num))
        have h3 := mul_le_mul_of_nonneg_right hsj_le hsr_pos.le
        linarith
      have hpow_ge : (1 : ℝ) ≤ (151 / 100 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have h65_nn : (0 : ℝ) ≤ (6 / 5 : ℝ) ^ (q - 1 - r) := by positivity
      have hstep : (1 + 502 / 1000 : ℝ) * (4 * ((151 / 100 : ℝ) ^ m - 1)) + 2 ≤
          4 * ((151 / 100 : ℝ) ^ (m + 1) - 1) := by
        rw [pow_succ]; nlinarith
      have hcomb : |(x k : ℝ)| * s_r + (∑ t ∈ Finset.Ico (k + 1) q, |(x t : ℝ)|) * s_r ≤
          ((1 + 502 / 1000 : ℝ) * (4 * ((151 / 100 : ℝ) ^ m - 1)) + 2) * (6 / 5 : ℝ) ^ (q - 1 - r) := by
        nlinarith
      nlinarith
  have hres := hS_ind (q - (r + 1)) (r + 1) le_rfl (by omega) rfl
  have h1 : (151 / 100 : ℝ) ^ (q - (r + 1)) - 1 ≤ (151 / 100 : ℝ) ^ 159 := by
    have : q - (r + 1) ≤ 159 := by unfold FP_MAX_Q at hq; omega
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 151 / 100) this]
  have h2 : (6 / 5 : ℝ) ^ (q - 1 - r) ≤ (6 / 5 : ℝ) ^ 159 :=
    pow_le_pow_right₀ (by norm_num) (by unfold FP_MAX_Q at hq; omega)
  have hnum : 4 * (151 / 100 : ℝ) ^ 159 * (6 / 5 : ℝ) ^ 159 ≤ (2 : ℝ) ^ 140 := by norm_num
  have hmul : 4 * ((151 / 100 : ℝ) ^ (q - (r + 1)) - 1) * (6 / 5 : ℝ) ^ (q - 1 - r) ≤
      4 * (151 / 100 : ℝ) ^ 159 * (6 / 5 : ℝ) ^ 159 := by
    have hnn1 : (0 : ℝ) ≤ 4 * ((151 / 100 : ℝ) ^ (q - (r + 1)) - 1) := by
      have : (1 : ℝ) ≤ (151 / 100 : ℝ) ^ (q - (r + 1)) := one_le_pow₀ (by norm_num)
      linarith
    exact mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  exact hres.trans (hmul.trans hnum)

/-! ## Section 6: Local `FPEnum128ArithOk` Constructor (`mkLocalArithOk`) -/

/-- Build `FPEnum128ArithOk (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q` from a tail bound
`|x t| < 2^95` and `∑ |x t| * |muLoc| < 2^310`. Works identically for both Primal and Dual! -/
theorem mkLocalArithOk {sh_D a q : Nat} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lo : ∀ j < q, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ))
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (htail_x : ∀ r < q, ∀ x : Nat → Int,
      fpTailRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (r + 1) q x < fpRem0 (dLocClamp sh_D D a 0) →
      (∀ t, r < t → t < q → |x t| < (2 : Int) ^ 102) ∧
      (∑ t ∈ Finset.Ico (r + 1) q, |x t| * |muLoc 46 MU a t r|) < (2 : Int) ^ 310) :
    FPEnum128ArithOk (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q := by
  have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
  have h0_eq : dLocClamp sh_D D a 0 = dLoc sh_D D a 0 :=
    dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
  have hD_ge : ∀ r < q, (2 : Int) ^ 64 ≤ dLocClamp sh_D D a r := fun r hr =>
    (pow_le_pow_right₀ (by decide) (by decide : 64 ≤ 176)).trans (dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo r hr))
  have hD_lt : ∀ r < q, dLocClamp sh_D D a r < (2 : Int) ^ (64 * (FP_ENUM_L_W - 1)) := fun _ _ =>
    dLocClamp_lt_pow448
  have hrem0_lt260 : fpRem0 (dLocClamp sh_D D a 0) < (2 : Int) ^ 260 := by
    rw [h0_eq]; unfold fpRem0
    have h1 : (1001 * dLoc sh_D D a 0) / 1000 ≤ 2 * dLoc sh_D D a 0 :=
      (Int.ediv_le_iff_le_mul (by decide)).mpr (by omega)
    have h2 : (2 : Int) * (2 : Int) ^ 256 + 1 < (2 : Int) ^ 260 := by decide
    omega
  refine {
    hq_pos := by omega
    hq_le := by omega
    hD_ge := fun r hr => by simpa only [Nat.zero_add] using hD_ge r (by omega)
    hD_lt := fun r hr => by simpa only [Nat.zero_add] using hD_lt r (by omega)
    hDa_mul1001_lt := by
      rw [h0_eq]; unfold FP_ENUM_L_W
      have : (1001 : Int) * (2 : Int) ^ 256 < (2 : Int) ^ (64 * 8 - 1) := by decide
      omega
    hrem0_lt := by
      unfold FP_ENUM_L_W
      exact lt_trans hrem0_lt260 (by decide)
    hrem0_ratio := fun r hr => by
      simpa only [Nat.zero_add] using dLocClamp_rem0_ratio hlb0 hub0 (hD_lo r (by omega))
    htail_ok := ?_
  }
  intro r hr x rem hrem_pos hrem_le
  have hrq : r < q := by omega
  have htail_lt : fpTailRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (r + 1) q x <
      fpRem0 (dLocClamp sh_D D a 0) := by
    simp only [Nat.sub_zero] at hrem_le; omega
  obtain ⟨hx_bnd, hsum_bnd⟩ := htail_x r hrq x htail_lt
  have hrem_lt_D : rem < (2 : Int) ^ 14 * dLocClamp sh_D D a r := by
    have hnn := fpTailRho_nonneg (P := FP_ENUM_P) (MU := muLoc 46 MU a) (D := dLocClamp sh_D D a)
      (a := 0) (r := r + 1) (q := q) (fun j _ hj => by simpa only [Nat.zero_add] using lt_of_lt_of_le (by positivity) (hD_ge j hj)) x
    have hrat := dLocClamp_rem0_ratio hlb0 hub0 (hD_lo r hrq)
    simp only [Nat.sub_zero] at hrem_le; omega
  have hsj_abs : |fpSj (muLoc 46 MU a) 0 r q x| < (2 : Int) ^ 310 := by
    unfold fpSj
    calc |∑ t ∈ Finset.Ico (r + 1) q, x t * muLoc 46 MU a (0 + t) (0 + r)|
        ≤ ∑ t ∈ Finset.Ico (r + 1) q, |x t * muLoc 46 MU a (0 + t) (0 + r)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ Finset.Ico (r + 1) q, |x t| * |muLoc 46 MU a t r| := by
            refine Finset.sum_congr rfl fun t _ => by simp [abs_mul]
      _ < (2 : Int) ^ 310 := hsum_bnd
  have hsj64_abs : |fpSj64 FP_ENUM_P (fpSj (muLoc 46 MU a) 0 r q x)| < (2 : Int) ^ 183 := by
    unfold fpSj64 FP_ENUM_P
    rw [abs_lt] at hsj_abs ⊢
    constructor
    · have h1 : -((2 : Int) ^ 183) * (2 : Int) ^ (192 - 64) < fpSj (muLoc 46 MU a) 0 r q x := by
        have : -((2 : Int) ^ 183) * (2 : Int) ^ (192 - 64) = -((2 : Int) ^ 311) := by decide
        have : (2 : Int) ^ 310 < (2 : Int) ^ 311 := by decide
        omega
      have h2 := (Int.le_ediv_iff_mul_le (by positivity : (0 : Int) < (2 : Int) ^ (192 - 64))).mpr h1.le
      have h3 : -((2 : Int) ^ 183) < (fpSj (muLoc 46 MU a) 0 r q x) / (2 : Int) ^ (192 - 64) := by
        have h1' : (-((2 : Int) ^ 183) + 1) * (2 : Int) ^ (192 - 64) ≤ fpSj (muLoc 46 MU a) 0 r q x := by
          have : (-((2 : Int) ^ 183) + 1) * (2 : Int) ^ (192 - 64) ≤ -((2 : Int) ^ 310) := by decide
          omega
        have := (Int.le_ediv_iff_mul_le (by positivity : (0 : Int) < (2 : Int) ^ (192 - 64))).mpr h1'
        omega
      exact h3
    · exact (Int.ediv_lt_iff_lt_mul (by positivity)).mpr (by
        have : (2 : Int) ^ 310 < (2 : Int) ^ 183 * (2 : Int) ^ (192 - 64) := by decide
        omega)
  have hrad_bnd : fpRad64Fast rem (dLocClamp sh_D D a r) < (2 : Int) ^ 72 := by
    have hR := fpRad64Fast_real_le (hD_ge r hrq) hrem_pos hrem_lt_D
    have hDr_pos : (0 : ℝ) < (dLocClamp sh_D D a r : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) (hD_ge r hrq))
    have hdiv_lt : (rem : ℝ) / (dLocClamp sh_D D a r : ℝ) < (2 : ℝ) ^ 14 := by
      rw [div_lt_iff₀ hDr_pos]; exact_mod_cast hrem_lt_D
    have hsq_lt : Real.sqrt ((rem : ℝ) / (dLocClamp sh_D D a r : ℝ)) ≤ (2 : ℝ) ^ 7 := by
      have := Real.sqrt_le_sqrt hdiv_lt.le
      rwa [show (2 : ℝ) ^ 14 = ((2 : ℝ) ^ 7) ^ 2 by norm_num, Real.sqrt_sq (by positivity)] at this
    have hltR : (fpRad64Fast rem (dLocClamp sh_D D a r) : ℝ) < (((2 : Int) ^ 72 : Int) : ℝ) := by
      have h1 : (fpRad64Fast rem (dLocClamp sh_D D a r) : ℝ) / (2 : ℝ) ^ 64 < 256 := by linarith
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)).mp h1
      have h3 : (256 : ℝ) * (2 : ℝ) ^ 64 = (((2 : Int) ^ 72 : Int) : ℝ) := by push_cast; norm_num
      linarith
    exact Int.cast_lt.mp hltR
  have hrad_nn : 0 ≤ fpRad64Fast rem (dLocClamp sh_D D a r) := by
    unfold fpRad64Fast fpRad16Fast; positivity
  set sj := fpSj (muLoc 46 MU a) 0 r q x
  set lo := fpLoFast FP_ENUM_P (dLocClamp sh_D D a r) rem sj
  set hi := fpHiFast FP_ENUM_P (dLocClamp sh_D D a r) rem sj
  have hlo_ge : -(2 ^ 125 : Int) ≤ lo := by
    unfold lo fpLoFast
    refine (Int.le_ediv_iff_mul_le (by positivity)).mpr ?_
    have h1 := (abs_lt.mp hsj64_abs).2
    have : -(2 ^ 125 : Int) * (2 : Int) ^ 64 ≤ -(2 ^ 183 : Int) - (2 : Int) ^ 72 - 1 := by decide
    omega
  have hhi_lt : hi + 1 < 2 ^ 125 := by
    have h1 : hi < 2 ^ 125 - 1 := by
      unfold hi fpHiFast
      refine (Int.ediv_lt_iff_lt_mul (by positivity)).mpr ?_
      have h2 := (abs_lt.mp hsj64_abs).1
      have : (2 : Int) ^ 183 + (2 : Int) ^ 72 < (2 ^ 125 - 1 : Int) * (2 : Int) ^ 64 := by decide
      omega
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht1 ht2
    have h := abs_lt.mp (hx_bnd t ht1 (by omega))
    have : (2 : Int) ^ 102 < (2 : Int) ^ 125 := by decide
    omega
  · intro t ht1 ht2
    have hsum_le : |∑ u ∈ Finset.Ico (r + 1) t, x u * muLoc 46 MU a (0 + u) (0 + r)| +
        |x t| * |muLoc 46 MU a (0 + t) (0 + r)| ≤
        ∑ u ∈ Finset.Ico (r + 1) q, |x u| * |muLoc 46 MU a u r| := by
      have h1 : |∑ u ∈ Finset.Ico (r + 1) t, x u * muLoc 46 MU a (0 + u) (0 + r)| ≤
          ∑ u ∈ Finset.Ico (r + 1) t, |x u| * |muLoc 46 MU a u r| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun u _ => by simp [abs_mul]
      have h2 : ∑ u ∈ Finset.Ico (r + 1) t, |x u| * |muLoc 46 MU a u r| + |x t| * |muLoc 46 MU a t r| =
          ∑ u ∈ Finset.Ico (r + 1) (t + 1), |x u| * |muLoc 46 MU a u r| := by
        have hsp : Finset.Ico (r + 1) (t + 1) = insert t (Finset.Ico (r + 1) t) := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), add_comm]
      have h3 : ∑ u ∈ Finset.Ico (r + 1) (t + 1), |x u| * |muLoc 46 MU a u r| ≤
          ∑ u ∈ Finset.Ico (r + 1) q, |x u| * |muLoc 46 MU a u r| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
          (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hzero : |∑ u ∈ Finset.Ico (r + 1) t, x u * muLoc 46 MU a (0 + u) (0 + r)| +
          |x t| * |muLoc 46 MU a (0 + t) (0 + r)| =
          |∑ u ∈ Finset.Ico (r + 1) t, x u * muLoc 46 MU a (0 + u) (0 + r)| +
          |x t| * |muLoc 46 MU a t r| := by simp only [Nat.zero_add]
      linarith
    have : (2 : Int) ^ 310 < (2 : Int) ^ (64 * FP_ENUM_L_W - 1) := by decide
    omega
  · exact lt_trans hsj64_abs (by decide)
  · exact ⟨by simpa only [Nat.zero_add, Nat.sub_zero] using hlo_ge,
           by simpa only [Nat.zero_add, Nat.sub_zero] using hhi_lt⟩
  · intro xr hxr_lo hxr_hi
    -- Since `lo ≤ xr ≤ hi`, `|sj + xr * 2^192| ≤ (rad64 / 2^64 + 3) * 2^192 < 2^201`!
    have hlo_b : (-fpSj64 FP_ENUM_P sj - fpRad64Fast rem (dLocClamp sh_D D a r) - 1) - (2 : Int) ^ 64 <
        xr * (2 : Int) ^ 64 := by
      have h1 : lo * (2 : Int) ^ 64 ≤ xr * (2 : Int) ^ 64 := mul_le_mul_of_nonneg_right (by simpa only [Nat.zero_add, Nat.sub_zero] using hxr_lo) (by positivity)
      have h2 := (int_ediv_pow2_bounds (-fpSj64 FP_ENUM_P sj - fpRad64Fast rem (dLocClamp sh_D D a r) - 1) 64).2
      unfold lo fpLoFast at h1; omega
    have hhi_b : xr * (2 : Int) ^ 64 ≤ -fpSj64 FP_ENUM_P sj + fpRad64Fast rem (dLocClamp sh_D D a r) := by
      have h1 : xr * (2 : Int) ^ 64 ≤ hi * (2 : Int) ^ 64 := mul_le_mul_of_nonneg_right (by simpa only [Nat.zero_add, Nat.sub_zero] using hxr_hi) (by positivity)
      have h2 := (int_ediv_pow2_bounds (-fpSj64 FP_ENUM_P sj + fpRad64Fast rem (dLocClamp sh_D D a r)) 64).1
      unfold hi fpHiFast at h1; omega
    have hsj_diff := int_ediv_pow2_bounds sj 128
    have hu_small : |sj + xr * (2 : Int) ^ FP_ENUM_P| < (2 : Int) ^ 201 := by
      have hpow : (2 : Int) ^ FP_ENUM_P = (2 : Int) ^ 64 * (2 : Int) ^ 128 := by decide
      rw [hpow, ← mul_assoc]
      have hlo' := mul_lt_mul_of_pos_right hlo_b (by positivity : (0 : Int) < (2 : Int) ^ 128)
      have hhi' := mul_le_mul_of_nonneg_right hhi_b (by positivity : (0 : Int) ≤ (2 : Int) ^ 128)
      have hrad' : fpRad64Fast rem (dLocClamp sh_D D a r) * (2 : Int) ^ 128 < (2 : Int) ^ 200 := by
        have := mul_lt_mul_of_pos_right hrad_bnd (by positivity : (0 : Int) < (2 : Int) ^ 128)
        rwa [show (2 : Int) ^ 72 * (2 : Int) ^ 128 = (2 : Int) ^ 200 by decide] at this
      have hrem128 : (2 : Int) ^ 64 * (2 : Int) ^ 128 + (2 : Int) ^ 128 + (2 : Int) ^ 128 < (2 : Int) ^ 200 := by decide
      have h200 : (2 : Int) ^ 200 + (2 : Int) ^ 200 = (2 : Int) ^ 201 := by decide
      unfold fpSj64 FP_ENUM_P at hlo' hhi'
      rw [abs_lt]; constructor <;> linarith
    set u := sj + xr * (2 : Int) ^ FP_ENUM_P
    have hu2_lt : (u * u) / (2 : Int) ^ FP_ENUM_P < (2 : Int) ^ 210 := by
      refine (Int.ediv_lt_iff_lt_mul (by positivity)).mpr ?_
      have hu_sq : u * u < (2 : Int) ^ 201 * (2 : Int) ^ 201 := by
        have h := abs_lt.mp hu_small; nlinarith
      have hpow : (2 : Int) ^ 201 * (2 : Int) ^ 201 = (2 : Int) ^ 210 * (2 : Int) ^ FP_ENUM_P := by decide
      omega
    have hterm_lt : fpTerm FP_ENUM_P (dLocClamp sh_D D a r) sj xr < (2 : Int) ^ 370 := by
      unfold fpTerm
      refine (Int.ediv_lt_iff_lt_mul (by positivity)).mpr ?_
      have hd_le : dLocClamp sh_D D a r ≤ (2 : Int) ^ 352 := min_le_right _ _
      have hu2_nn : 0 ≤ (u * u) / (2 : Int) ^ FP_ENUM_P := Int.ediv_nonneg (mul_self_nonneg u) (by positivity)
      have h1 : ((u * u) / (2 : Int) ^ FP_ENUM_P) * dLocClamp sh_D D a r < (2 : Int) ^ 210 * (2 : Int) ^ 352 := by
        have hd_pos : 0 < dLocClamp sh_D D a r := lt_of_lt_of_le (by positivity) (hD_ge r hrq)
        have h1a : ((u * u) / (2 : Int) ^ FP_ENUM_P) * dLocClamp sh_D D a r ≤ ((u * u) / (2 : Int) ^ FP_ENUM_P) * (2 : Int) ^ 352 :=
          mul_le_mul_of_nonneg_left hd_le hu2_nn
        have h1b : ((u * u) / (2 : Int) ^ FP_ENUM_P) * (2 : Int) ^ 352 < (2 : Int) ^ 210 * (2 : Int) ^ 352 :=
          mul_lt_mul_of_pos_right hu2_lt (by positivity)
        exact lt_of_le_of_lt h1a h1b
      have hpow : (2 : Int) ^ 210 * (2 : Int) ^ 352 = (2 : Int) ^ 370 * (2 : Int) ^ FP_ENUM_P := by
        unfold FP_ENUM_P; rw [← pow_add, ← pow_add]
      exact hpow ▸ h1
    have hterm_nn : 0 ≤ fpTerm FP_ENUM_P (dLocClamp sh_D D a r) sj xr :=
      fpTerm_nonneg (lt_of_lt_of_le (by positivity) (hD_ge r hrq))
    have hrem_lt260 : rem < (2 : Int) ^ 260 := by
      have hnn := fpTailRho_nonneg (P := FP_ENUM_P) (MU := muLoc 46 MU a) (D := dLocClamp sh_D D a)
        (a := 0) (r := r + 1) (q := q) (fun j _ hj => by simpa only [Nat.zero_add] using lt_of_lt_of_le (by positivity) (hD_ge j hj)) x
      simp only [Nat.sub_zero] at hrem_le; omega
    have h511_1 : (2 : Int) ^ 201 < (2 : Int) ^ (64 * FP_ENUM_L_W - 1) := by decide
    have h511_2 : (2 : Int) ^ 210 < (2 : Int) ^ (64 * FP_ENUM_L_W - 1) := by decide
    have h511_3 : (2 : Int) ^ 370 < (2 : Int) ^ (64 * FP_ENUM_L_W - 1) := by decide
    have h511_4 : (2 : Int) ^ 260 < (2 : Int) ^ (64 * FP_ENUM_L_W - 1) := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.zero_add, Nat.sub_zero] using lt_trans hu_small h511_1
    · simpa only [Nat.zero_add, Nat.sub_zero] using lt_trans hu2_lt h511_2
    · simpa only [Nat.zero_add, Nat.sub_zero] using lt_trans hterm_lt h511_3
    · simp only [Nat.zero_add, Nat.sub_zero]; change -((2 : Int) ^ (64 * FP_ENUM_L_W - 1)) ≤ rem - fpTerm FP_ENUM_P (dLocClamp sh_D D a r) sj xr; omega
    · simp only [Nat.zero_add, Nat.sub_zero]; change rem - fpTerm FP_ENUM_P (dLocClamp sh_D D a r) sj xr < (2 : Int) ^ (64 * FP_ENUM_L_W - 1); omega

end HermiteSVP.Gen
