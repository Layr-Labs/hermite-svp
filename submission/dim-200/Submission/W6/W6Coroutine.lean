import Submission.W6.W6CoroutineA
import Submission.W6.W6CoroutineB

/-!
# Wave-6 4-Level Recursive `fn_solve_block` Certification (`W6Coroutine`)

Certifies the complete 4-level recursive `FP128` `Dm-2HKZ` coroutine `fn_solve_block`
(`LBL_fn_solve_block = 6234`, `6234..6546`):
- **Section 0**: Unimodular symmetry of `BlockSubspaceSpan` (`blockSubspaceSpan_symm`),
  subspace norm-preservation (`projectedNormSq_of_blockSubspaceSpan`), tail-drop shrink
  soundness (`w6_inner_shrink_approxSVP`), TOP shrink log slack (`w6_top_shrink_factor_log`),
  budget helpers, and unified `Dm-2HKZ` stage driver (`w6_sb_dm2_stage_at`).
- **Section 1 (`L0`, `2 ≤ s ≤ 44`)**: `w6_sb_from6250_l0_at` (both `isTop = false` and
  TOP-shrunk `isTop = true`) + `w6_child_l0 : W6ChildSpec ... 44 (fun _ => w6C_L0)`.
- **Section 2 (`L1`, `2 ≤ s ≤ 76`)**: `w6_sb_from6250_l1_inner_at` (strong induction on `s`)
  + `w6_child_l1 : W6ChildSpec ... 76 (fun _ => w6C_L1)`.
- **Section 3 (`L2`, `2 ≤ s ≤ 109`)**: `w6_sb_from6250_l2_inner_at` (strong induction on `s`)
  + `w6_child_l2 : W6ChildSpec ... 109 w6C_Inner`.
- **Section 4 (`TOP`, `2 ≤ s ≤ 146`)**: `w6_sb_from6250_top_at` (strong induction on `s` across
  all 4 regimes `2..44`, `45..76`, `77..109`, `110..146`) + master `w6_solve_block_top_at`
  (`sp = 0 → sp = 0`, exact Hermite log bound & `≤ w6C_TOP s` cycles)!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

namespace HermiteSVP.W6.Coroutine

open scoped BigOperators Matrix
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellReduction64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.ExecLocalSpan
open HermiteSVP.W6.ExecPrep HermiteSVP.W6.ExecEnum
open HermiteSVP.W6.ExecEuclid hiding w6BestXAddr readBestX128
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168
open HermiteSVP.W6.W6FarkasDataTopInner HermiteSVP.W6.BlockMath
open HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB

/-! ## Section 0: Unimodular `BlockSubspaceSpan` Symmetry, Shrink Soundness, & Budget Helpers -/

theorem W6CEValid.mono {s : State} {heap a b : Nat} (h : a ≤ b) (hce : W6CEValid s heap b) :
    W6CEValid s heap a :=
  fun r hr1 hr2 => hce r hr1 (hr2.trans h)

private theorem gammaBarRatCE180_eq_160 {d : Nat} (hd : d ≤ 160) :
    gammaBarRatCE180 d = gammaBarRatCE160 d := by
  unfold gammaBarRatCE180 gammaBarRatCE160 gammaBarCENum180; rw [if_pos hd]

theorem localLLLBudget_le : localLLLBudget ≤ W6_C_LOCAL_LLL :=
  Nat.le_of_ble_eq_true (by decide)

theorem w6EnumCy_mono_s {s1 s2 N : Nat} (h : s1 ≤ s2) :
    w6EnumCy s1 N ≤ w6EnumCy s2 N := by
  unfold w6EnumCy
  have h1 : 25 * s1 * s1 + 350 * s1 + 1500 ≤ 25 * s2 * s2 + 350 * s2 + 1500 := by nlinarith
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) 2000

theorem w6EnumCy_mono_N {s N1 N2 : Nat} (h : N1 ≤ N2) :
    w6EnumCy s N1 ≤ w6EnumCy s N2 := by
  unfold w6EnumCy
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right h) 1)) 2000

private theorem enumEllipsoid_mono_R {s_eff j : Nat} {b_sq : Nat → ℝ} {R1 R2 : ℝ} {μ : Nat → Nat → ℝ}
    {y : Fin (s_eff - j) → ℤ} (hR : R1 ≤ R2) (h : EnumEllipsoid s_eff b_sq R1 μ j y) :
    EnumEllipsoid s_eff b_sq R2 μ j y :=
  h.trans (mul_le_mul_of_nonneg_left hR (add_pos zero_lt_one (enumEllipSlack_pos s_eff)).le)

private theorem enum_card_all_passes_of_top {s_eff N0 : Nat} (hs125 : s_eff ≤ 130) {b_sq : Nat → ℝ} {R0 c avg bound : ℝ}
    {μ : Nat → Nat → ℝ}
    (hb : ∀ u < s_eff, 0 < b_sq u) (hR0 : 0 < R0) (hc : 0 < c)
    (hlog : c + ∑ u ∈ Finset.range s_eff,
      Real.log (theta3 (c * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg))))) ≤ bound)
    (hexp : Real.exp bound ≤ (N0 : ℝ)) :
    ∀ pass ≤ 7, ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ),
      (∀ y ∈ T, EnumEllipsoid s_eff b_sq (R0 / (8 : ℝ) ^ pass) μ j y) →
      T.card ≤ if pass = 0 then (fun _ => N0) j else (fun _ => N0) j := fun pass _ j hj T hT => by
  rw [ite_self]
  have hRle : R0 / (8 : ℝ) ^ pass ≤ R0 := div_le_self hR0.le (one_le_pow₀ (by norm_num))
  rw [← enumEllipSlack_le125 hs125] at hlog
  exact enum_finset_card_le_of_log_bound hb hR0 hc hlog hexp j hj T fun y hy =>
    enumEllipsoid_mono_R hRle (hT y hy)

private theorem enum_card_all_passes_of_inner {s_eff c cMin divFactor N0 : Nat} (hs125 : s_eff ≤ 130)
    {b_sq : Nat → ℝ} {R0 avg bound : ℝ} {μ : Nat → Nat → ℝ}
    (hb : ∀ u < s_eff, 0 < b_sq u) (hR0 : 0 < R0) (hc_pos : 0 < c) (hc : cMin ≤ c)
    (hdiv_pos : 0 < divFactor) (hexp_dec : (divFactor : ℝ) ≤ Real.exp ((7 : ℝ) / 8 * (cMin : ℝ)))
    (hlog : (c : ℝ) + ∑ u ∈ Finset.range s_eff,
      Real.log (theta3 ((c : ℝ) * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg))))) ≤ bound)
    (hexp : Real.exp bound ≤ (N0 : ℝ)) :
    ∀ pass ≤ 7, ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ),
      (∀ y ∈ T, EnumEllipsoid s_eff b_sq (R0 / (8 : ℝ) ^ pass) μ j y) →
      T.card ≤ if pass = 0 then (fun _ => N0) j else (fun _ => N0 / divFactor + 1) j := fun pass _ j hj T hT => by
  have hsl := enumEllipSlack_le125 hs125
  by_cases hp0 : pass = 0
  · subst hp0
    simp only [↓reduceIte, pow_zero, div_one] at hT ⊢
    rw [← hsl] at hlog
    exact enum_finset_card_le_of_log_bound hb hR0 (Nat.cast_pos.mpr hc_pos) hlog hexp j hj T hT
  · rw [if_neg hp0]
    have hdec := shrink_pass_exp_decay (p := pass) (c := c) (cMin := cMin) (divFactor := divFactor)
      (by omega) hc hc_pos hR0 hb hdiv_pos hexp_dec hlog hexp
    exact enum_finset_card_le_of_log_bound hb (div_pos hR0 (by positivity)) hdec.1 (hsl.symm ▸ hdec.2.1) hdec.2.2 j hj T hT

private theorem enum_card_all_passes_of_dw5_top {s_eff : Nat} (hs126 : 131 ≤ s_eff) {caps : DW5Caps}
    {b_sq : Nat → ℝ} {R0 avg : ℝ} {μ : Nat → Nat → ℝ}
    (hb : ∀ u < s_eff, 0 < b_sq u) (hR0 : 0 < R0)
    (hdw : DW5LogBoundsCap s_eff 1 (fun u => Real.log (b_sq u) - avg) (Real.log ((1 + 65 * (2 : ℝ) ^ (-16 : Int)) * R0) - avg) caps) :
    ∀ pass ≤ 7, ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ),
      (∀ y ∈ T, EnumEllipsoid s_eff b_sq (R0 / (8 : ℝ) ^ pass) μ j y) →
      T.card ≤ if pass = 0 then caps.toFn j else caps.toFn j := fun pass _ j hj T hT => by
  rw [ite_self]
  have hsl := enumEllipSlack_gt125 hs126
  have hRle : R0 / (8 : ℝ) ^ pass ≤ R0 := div_le_self hR0.le (one_le_pow₀ (by norm_num))
  have hT0 : ∀ y ∈ T, EnumEllipsoid s_eff b_sq R0 μ j y := fun y hy => enumEllipsoid_mono_R hRle (hT y hy)
  obtain ⟨⟨c0, b0, hc0, hl0, he0⟩, ⟨c16, b16, hc16, hl16, he16⟩, ⟨c24, b24, hc24, hl24, he24⟩,
          ⟨c32, b32, hc32, hl32, he32⟩, ⟨c44, b44, hc44, hl44, he44⟩⟩ := hdw
  rw [← hsl] at hl0 hl16 hl24 hl32 hl44
  unfold DW5Caps.toFn mkDW5Cap
  split_ifs with h16 h24 h32 h44
  · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl0 he0 j (Nat.zero_le _) hj T hT0
  · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl16 he16 j (by omega) hj T hT0
  · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl24 he24 j (by omega) hj T hT0
  · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl32 he32 j (by omega) hj T hT0
  · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl44 he44 j (by omega) hj T hT0

private theorem enum_card_all_passes_of_dw5_inner {s_eff cMin divFactor : Nat} (hs125 : s_eff ≤ 130) {caps : DW5Caps}
    {b_sq : Nat → ℝ} {R0 avg : ℝ} {μ : Nat → Nat → ℝ}
    (hb : ∀ u < s_eff, 0 < b_sq u) (hR0 : 0 < R0)
    (hcMin_pos : 0 < cMin) (hdiv_pos : 0 < divFactor)
    (hexp_dec : (divFactor : ℝ) ≤ Real.exp ((7 : ℝ) / 8 * (cMin : ℝ)))
    (hdw : DW5LogBoundsCap s_eff cMin (fun u => Real.log (b_sq u) - avg) (Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) caps) :
    ∀ pass ≤ 7, ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ),
      (∀ y ∈ T, EnumEllipsoid s_eff b_sq (R0 / (8 : ℝ) ^ pass) μ j y) →
      T.card ≤ if pass = 0 then caps.toFn j else (caps.div divFactor).toFn j := fun pass _ j hj T hT => by
  have hsl := enumEllipSlack_le125 hs125
  obtain ⟨⟨c0, b0, hc0, hl0, he0⟩, ⟨c16, b16, hc16, hl16, he16⟩, ⟨c24, b24, hc24, hl24, he24⟩,
          ⟨c32, b32, hc32, hl32, he32⟩, ⟨c44, b44, hc44, hl44, he44⟩⟩ := hdw
  by_cases hp0 : pass = 0
  · subst hp0
    simp only [↓reduceIte, pow_zero, div_one] at hT ⊢
    rw [← hsl] at hl0 hl16 hl24 hl32 hl44
    unfold DW5Caps.toFn mkDW5Cap
    split_ifs with h16 h24 h32 h44
    · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl0 he0 j (Nat.zero_le _) hj T hT
    · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl16 he16 j (by omega) hj T hT
    · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl24 he24 j (by omega) hj T hT
    · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl32 he32 j (by omega) hj T hT
    · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl44 he44 j (by omega) hj T hT
  · rw [if_neg hp0]
    unfold DW5Caps.div DW5Caps.toFn mkDW5Cap
    split_ifs with h16 h24 h32 h44
    · have hd := shrink_pass_exp_decay_suffix (jStart := 0) (p := pass) (c := c0) (cMin := cMin) (divFactor := divFactor) (by omega) hc0 (by omega) hR0 hb hdiv_pos hexp_dec hl0 he0
      exact enum_finset_card_le_of_suffix_log_bound hb (div_pos hR0 (by positivity)) hd.1 (hsl.symm ▸ hd.2.1) hd.2.2 j (Nat.zero_le _) hj T hT
    · have hd := shrink_pass_exp_decay_suffix (jStart := 16) (p := pass) (c := c16) (cMin := cMin) (divFactor := divFactor) (by omega) hc16 (by omega) hR0 hb hdiv_pos hexp_dec hl16 he16
      exact enum_finset_card_le_of_suffix_log_bound hb (div_pos hR0 (by positivity)) hd.1 (hsl.symm ▸ hd.2.1) hd.2.2 j (by omega) hj T hT
    · have hd := shrink_pass_exp_decay_suffix (jStart := 24) (p := pass) (c := c24) (cMin := cMin) (divFactor := divFactor) (by omega) hc24 (by omega) hR0 hb hdiv_pos hexp_dec hl24 he24
      exact enum_finset_card_le_of_suffix_log_bound hb (div_pos hR0 (by positivity)) hd.1 (hsl.symm ▸ hd.2.1) hd.2.2 j (by omega) hj T hT
    · have hd := shrink_pass_exp_decay_suffix (jStart := 32) (p := pass) (c := c32) (cMin := cMin) (divFactor := divFactor) (by omega) hc32 (by omega) hR0 hb hdiv_pos hexp_dec hl32 he32
      exact enum_finset_card_le_of_suffix_log_bound hb (div_pos hR0 (by positivity)) hd.1 (hsl.symm ▸ hd.2.1) hd.2.2 j (by omega) hj T hT
    · have hd := shrink_pass_exp_decay_suffix (jStart := 44) (p := pass) (c := c44) (cMin := cMin) (divFactor := divFactor) (by omega) hc44 (by omega) hR0 hb hdiv_pos hexp_dec hl44 he44
      exact enum_finset_card_le_of_suffix_log_bound hb (div_pos hR0 (by positivity)) hd.1 (hsl.symm ▸ hd.2.1) hd.2.2 j (by omega) hj T hT

private theorem log_theta_sum_congr {s : Nat} {f g : Nat → ℝ} {c R0 avg bound : ℝ}
    (hfg : ∀ u < s, f u = g u)
    (h : c + ∑ u ∈ Finset.range s,
      Real.log (theta3 (c * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (f u) - avg))))) ≤ bound) :
    c + ∑ u ∈ Finset.range s,
      Real.log (theta3 (c * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (g u) - avg))))) ≤ bound := by
  have heq : ∑ u ∈ Finset.range s,
      Real.log (theta3 (c * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (f u) - avg))))) =
    ∑ u ∈ Finset.range s,
      Real.log (theta3 (c * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (g u) - avg))))) :=
    Finset.sum_congr rfl fun u hu => by rw [hfg u (Finset.mem_range.mp hu)]
  rwa [← heq]

private theorem pre_tour_le {s_len C : Nat} (hs2 : 2 ≤ s_len) :
    25 * ((s_len - 1) * (C + localLLLBudget + 100) + 50) + 20 ≤
    25 * (s_len - 1) * (C + W6_C_LOCAL_LLL + 1000000) := by
  have hLLL := localLLLBudget_le
  have h1 : (s_len - 1) * (C + localLLLBudget + 100) + 51 ≤
      (s_len - 1) * (C + W6_C_LOCAL_LLL + 1000000) := by
    have h2 : C + localLLLBudget + 100 + 51 ≤ C + W6_C_LOCAL_LLL + 1000000 := by omega
    have h3 := Nat.mul_le_mul_left (s_len - 1) h2
    rw [Nat.mul_add] at h3
    have h4 : 51 ≤ (s_len - 1) * 51 := Nat.le_mul_of_pos_left 51 (by omega)
    omega
  have h5 := Nat.mul_le_mul_left 25 h1
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at h5
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

private theorem add16_le_of_sub16 {x c : Nat} (hc : 16 ≤ c) (hx : x ≤ c - 16) : 16 + x ≤ c := by omega
private theorem sub16_mono_le {x a b : Nat} (hx : x ≤ a - 16) (hab : a ≤ b) : x ≤ b - 16 := by omega
private theorem add16_mono_le {x a b : Nat} (hx : x ≤ a - 16) (hab : a ≤ b) (hb : 16 ≤ b) : 16 + x ≤ b := by omega
private theorem l0_done_le {x y a b c d e : Nat} (hx : x ≤ a + 10 + 40) (hy : y ≤ b + c + d + 30000) (ha : a ≤ e) :
    x + y ≤ e + b + c + d + 1000000 - 16 := by omega
private theorem body_add_le {a a' b b' c c' p : Nat} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    (a + 300) + b + c + p + 200 ≤ a' + b' + c' + p + 1000000 := by omega
private theorem body_top_add_le {a a' b b' c c' p : Nat} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    (a + 300) + (b + 20) + c + p + 200 ≤ a' + b' + c' + p + 1000000 - 900000 := by omega
private theorem body_l2_add_le {a a' b b' c c' p : Nat} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    (a + 300) + b + c + p + 200 ≤ a' + b' + c' + p + 1000000 - 900000 := by omega
private theorem dm_inner_le {a b c d e f : Nat} (h : a + b = c) :
    a + b + d + e + f + d + 10000 ≤ c + d + e + f + d + 1000000 := by omega
private theorem dm_top_le {a b c d e : Nat} :
    a + b + c + d + e + c + 10000 ≤ a + b + c + d + e + c + 1000000 := by omega
private theorem l0_le_l1_aux {s e0 em eu lll prep ov : Nat} (h : e0 ≤ em) :
    lll + prep + e0 + eu + ov ≤ s + em + eu + lll + prep + ov := by omega
private theorem add5_le_2nd {a b c d e : Nat} : b ≤ a + b + c + d + e := by omega
private theorem add6_mono_1 {a a' b c d e f : Nat} (h : a ≤ a') :
    a + b + c + d + e + f ≤ a' + b + c + d + e + f := by omega
private theorem l1_sum_l0_le {sum1 sumAll e0 emax lll prep eu ov : Nat} (h1 : sum1 ≤ sumAll) (h2 : e0 ≤ emax) :
    sum1 + (lll + prep + e0 + eu + ov) ≤ sumAll + emax + eu + lll + prep + ov := by omega
private theorem l1_cyc_add_l0 {s1 sum1 emax e0 eu lll prep : Nat} (hmax : e0 ≤ emax) (hmem : s1 ≤ sum1) :
    s1 + (lll + prep + e0 + eu + 1000000 - 16) ≤ sum1 + emax + eu + lll + prep + 1000000 - 16 := by omega
private theorem l1_cyc_add_rec {s1 sumE sumS emax eu lll prep : Nat} (hsum : sumE + s1 ≤ sumS) :
    s1 + (sumE + emax + eu + lll + prep + 1000000 - 16) ≤ sumS + emax + eu + lll + prep + 1000000 - 16 := by omega
private theorem l1_done_le {s1 sum1 e1 emax eu lll prep : Nat} (hmax : e1 ≤ emax) (hmem : s1 ≤ sum1) :
    s1 + e1 + eu + 30000 ≤ sum1 + emax + eu + lll + prep + 1000000 - 16 := by omega
private theorem l2_cyc_add_le {s2 sum2 c0 c1 pm eu : Nat} (h01 : c0 ≤ c1) (hc0 : 16 ≤ c0) (hmem : s2 ≤ sum2) :
    s2 + (c0 - 16) ≤ sum2 + c1 + pm + eu + 1000000 - 16 := by omega
private theorem l2_cyc_add_rec {s2 sumE sumS c1 pmE pmS eu : Nat} (hsum : sumE + s2 ≤ sumS) (hpm : pmE ≤ pmS) :
    s2 + (sumE + c1 + pmE + eu + 1000000 - 16) ≤ sumS + c1 + pmS + eu + 1000000 - 16 := by omega
private theorem l2_done_le {s2 sum2 e2 pm c1 eu : Nat} (hmem : s2 ≤ sum2) (hpm : e2 ≤ pm) :
    s2 + e2 + eu + 30000 ≤ sum2 + c1 + pm + eu + 1000000 - 16 := by omega
private theorem top_l2_add_l1 {s2 sum2 sumE c0 c1 pm eu : Nat} (h1 : sumE + c0 ≤ c1) (hmem : s2 ≤ sum2) :
    s2 + (sumE + c0 + pm + eu + 1000000 - 16) ≤ sum2 + c1 + pm + eu + 1000000 - 16 := by omega
private theorem st_cy_rec_le {x y b0 b1 b2 b3 : Nat} (hx : x ≤ b0) (hb : b0 ≤ b1) (hy : y ≤ b2) (h : b1 + b2 ≤ b3) :
    x + y ≤ b3 := by omega
private theorem st_cy_done_le {x b p b1 e eu b3 : Nat} (hx : x ≤ b + p + e + eu + 30000) (hb : b + p + 200 ≤ b1)
    (hd : b1 + e + eu + 30000 ≤ b3) : x ≤ b3 := by omega
private theorem top_rec_shrink_le {x y b0 s1 e eu p prev t : Nat}
    (hx : x ≤ b0) (hb : b0 ≤ s1 - 900000) (hy : y ≤ p - 16) (hp : p ≤ prev) (h16 : 16 ≤ p)
    (hrec : s1 + max (e + eu + 1000000) prev ≤ t) : x + y ≤ t - 16 := by omega
private theorem top_rec_done_le {x b p s1 e eu prev t : Nat}
    (hx : x ≤ b + p + e + eu + 30000) (hb : b + p + 200 ≤ s1 - 900000)
    (hrec : s1 + max (e + eu + 1000000) prev ≤ t) : x ≤ t - 16 := by omega
private theorem top_l1_ind_le' {sum1 l0 pm eu ov body l1 : Nat} (h : sum1 + l0 ≤ l1) :
    sum1 + l0 + pm + eu + ov ≤ body + l1 + pm + eu + ov := by omega
private theorem top_l2_ind_le' {sum2 body l1 pm eu ov : Nat} (h : sum2 ≤ body) :
    sum2 + l1 + pm + eu + ov ≤ body + l1 + pm + eu + ov := by omega
private theorem body_l3_top_add_le {a a' b b' c c' p : Nat} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    (a + 300) + (b + 20) + c + p + 200 ≤ a' + b' + c' + p + 1000000 := by omega
private theorem l3_cyc_add_l0 {s3 sum3 c0 b2 c1 pm eu : Nat} (h01 : c0 ≤ c1) (hc0 : 16 ≤ c0) (hmem : s3 ≤ sum3) :
    s3 + (c0 - 16) ≤ sum3 + b2 + c1 + pm + eu + 1000000 - 16 := by omega
private theorem top_l3_add_l1 {s3 sum3 sum1 c0 b2 c1 pm eu : Nat} (h1 : sum1 + c0 ≤ c1) (hmem : s3 ≤ sum3) :
    s3 + (sum1 + c0 + pm + eu + 1000000 - 16) ≤ sum3 + b2 + c1 + pm + eu + 1000000 - 16 := by omega
private theorem top_l3_add_l2 {s3 sum3 sum2 b2 c1 pm eu : Nat} (h2 : sum2 ≤ b2) (hmem : s3 ≤ sum3) :
    s3 + (sum2 + c1 + pm + eu + 1000000 - 16) ≤ sum3 + b2 + c1 + pm + eu + 1000000 - 16 := by omega
private theorem top_l3_add_rec {s3 sumE sumS b2 c1 pm eu : Nat} (hsum : sumE + s3 ≤ sumS) :
    s3 + (sumE + b2 + c1 + pm + eu + 1000000 - 16) ≤ sumS + b2 + c1 + pm + eu + 1000000 - 16 := by omega
private theorem l3_done_le {s3 sum3 b2 e3 pm c1 eu : Nat} (hmem : s3 ≤ sum3) (hpm : e3 ≤ pm) :
    s3 + e3 + eu + 30000 ≤ sum3 + b2 + c1 + pm + eu + 1000000 - 16 := by omega
private theorem top_l1_ind_le_l3 {sum1 l0 b3 b2 l1 pm eu ov : Nat} (h : sum1 + l0 ≤ l1) :
    sum1 + l0 + pm + eu + ov ≤ b3 + b2 + l1 + pm + eu + ov := by omega
private theorem top_l2_ind_le_l3 {sum2 b3 b2 l1 pm eu ov : Nat} (h : sum2 ≤ b2) :
    sum2 + l1 + pm + eu + ov ≤ b3 + b2 + l1 + pm + eu + ov := by omega
private theorem top_l3_ind_le' {sum3 b3 b2 l1 pm eu ov : Nat} (h : sum3 ≤ b3) :
    sum3 + b2 + l1 + pm + eu + ov ≤ b3 + b2 + l1 + pm + eu + ov := by omega
private theorem enum7_le_aux {a a' b b' : Nat} (h1 : a ≤ a') (h2 : b ≤ b') : a + 7 * b ≤ a' + 7 * b' := by omega
private theorem enum1_le_aux {a a' b' : Nat} (h1 : a ≤ a') : a ≤ a' + 7 * b' := by omega
private theorem w6EnumCyFn_const_mono {s1 s2 N : Nat} (hs1 : 1 ≤ s1) (h : s1 ≤ s2) :
    w6EnumCyFn s1 (fun _ => N) ≤ w6EnumCy s2 N :=
  (w6EnumCyFn_const_le hs1).trans (w6EnumCy_mono_s h)
private theorem pre_elem_le {c a b : Nat} (h : a ≤ b) : c + a + 100 + 50 ≤ c + b + 1000000 := by omega

private theorem w6C_L0_ge16 : 16 ≤ w6C_L0 := by
  unfold w6C_L0 W6_C_OVERHEAD; exact (by decide : 16 ≤ 1000000).trans (Nat.le_add_left _ _)

private theorem w6C_L1_ge16 : 16 ≤ w6C_L1 := by
  unfold w6C_L1 W6_C_OVERHEAD; exact (by decide : 16 ≤ 1000000).trans (Nat.le_add_left _ _)

/-- Helper: integer Gram determinant equals Mathlib integer matrix determinant of `B * Bᵀ`. -/
private theorem gramDet_int_eq_matrix_det {n m : Nat} {b : Hex.Matrix Int n n}
    (hind : b.independent) (hm : m ≤ n) :
    (Hex.GramSchmidt.Int.gramDet b m hm : Int) =
      ((Matrix.of fun i : Fin m => fun col : Fin n => (b.row ⟨i.1, by omega⟩)[col]) *
       (Matrix.of fun i : Fin m => fun col : Fin n => (b.row ⟨i.1, by omega⟩)[col])ᵀ).det := by
  have h1 : (Hex.GramSchmidt.Int.gramDet b m hm : Int) =
      (HexMatrixTheory.matrixEquiv (Hex.GramSchmidt.leadingGramMatrixInt b m hm)).det := by
    cases m with
    | zero => simp [Hex.GramSchmidt.Int.gramDet_zero]
    | succ m' =>
      rw [← HexMatrixTheory.bareissDet_eq_det]
      have hp := Hex.GramSchmidt.Int.gramDet_pos b hind (m' + 1) hm (Nat.succ_pos _)
      unfold Hex.GramSchmidt.Int.gramDet at hp ⊢; omega
  rw [h1]; congr 1; ext i j
  have hmeq : (HexMatrixTheory.matrixEquiv (Hex.GramSchmidt.leadingGramMatrixInt b m hm)) i j =
      (b.row ⟨i.1, by omega⟩).dotProduct (b.row ⟨j.1, by omega⟩) := by
    simp only [HexMatrixTheory.matrixEquiv, Equiv.coe_fn_mk, Hex.GramSchmidt.leadingGramMatrixInt,
      Hex.GramSchmidt.liftFinLE]
    change (Hex.Matrix.ofFn fun i' j' : Fin m => (b.row ⟨i'.1, by omega⟩).dotProduct (b.row ⟨j'.1, by omega⟩))[(i, j)] = _
    rw [Hex.Matrix.getElem_pair_eq_nested, Hex.Matrix.getElem_ofFn]
  rw [hmeq]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  have hdot : ∀ (u v : _root_.Vector Int n), u.dotProduct v = ∑ c : Fin n, u[c] * v[c] := fun u v => by
    have hfold : ∀ (f : Fin n → ℤ), Fin.foldl n (fun acc i => acc + f i) 0 = ∑ i, f i := fun f => by
      have h := List.sum_ofFn (f := f)
      rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
      simpa only [Fin.foldl_eq_finRange_foldl] using h
    simpa only [_root_.Vector.dotProduct, Fin.foldl_eq_finRange_foldl] using hfold (fun c : Fin n => u[c] * v[c])
  exact hdot (b.row ⟨i.1, by omega⟩) (b.row ⟨j.1, by omega⟩)

/-- **Unimodular Symmetry of `BlockSubspaceSpan`**: if `b0` and `b1` are independent,
`BlockSubspaceSpan b0 b1 pos s`, and `gramDet b1 (pos + s) = gramDet b0 (pos + s)`,
then the transition matrix on `0..pos+s-1` has `det(U) = ±1`, hence `BlockSubspaceSpan b1 b0 pos s`! -/
theorem blockSubspaceSpan_symm {n pos s : Nat} {b0 b1 : Hex.Matrix Int n n}
    (hind0 : b0.independent) (hind1 : b1.independent) (hstop : pos + s ≤ n)
    (hspan : BlockSubspaceSpan b0 b1 pos s)
    (hdet : Hex.GramSchmidt.Int.gramDet b1 (pos + s) hstop = Hex.GramSchmidt.Int.gramDet b0 (pos + s) hstop) :
    BlockSubspaceSpan b1 b0 pos s := by
  let m := pos + s
  have hrow_comb : ∀ r : Fin m, ∃ c : Fin m → Int,
      ∀ col : Fin n, (b1.row ⟨r.1, by omega⟩)[col] = ∑ j : Fin m, c j * (b0.row ⟨j.1, by omega⟩)[col] := fun r =>
    if hr : pos ≤ r.1 then hspan.2 ⟨r.1, by omega⟩ hr r.isLt
    else ⟨fun j => if j = r then 1 else 0, fun col => by
      rw [Finset.sum_eq_single r]
      · simp [hspan.1 ⟨r.1, by omega⟩ (by dsimp; omega)]
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ r) h⟩
  choose cf hcf using hrow_comb
  let U : Matrix (Fin m) (Fin m) Int := Matrix.of fun r j => cf r j
  let B0 : Matrix (Fin m) (Fin n) Int := Matrix.of fun i col => (b0.row ⟨i.1, by omega⟩)[col]
  let B1 : Matrix (Fin m) (Fin n) Int := Matrix.of fun i col => (b1.row ⟨i.1, by omega⟩)[col]
  have hB1 : B1 = U * B0 := by
    ext r col
    simp only [B1, B0, U, Matrix.mul_apply, Matrix.of_apply]
    exact hcf r col
  have hG1 : B1 * B1ᵀ = U * (B0 * B0ᵀ) * Uᵀ := by
    simp only [hB1, Matrix.transpose_mul, Matrix.mul_assoc]
  have hdet_eq : (B1 * B1ᵀ).det = (B0 * B0ᵀ).det := by
    rw [← gramDet_int_eq_matrix_det hind1 hstop, ← gramDet_int_eq_matrix_det hind0 hstop, hdet]
  have hdet0_pos : 0 < (B0 * B0ᵀ).det := by
    rw [← gramDet_int_eq_matrix_det hind0 hstop]
    by_cases hm0 : m = 0
    · have h0 : Hex.GramSchmidt.Int.gramDet b0 m hstop = Hex.GramSchmidt.Int.gramDet b0 0 (Nat.zero_le _) := by
        congr 1
      rw [h0, Hex.GramSchmidt.Int.gramDet_zero]; decide
    · have hp := Hex.GramSchmidt.Int.gramDet_pos b0 hind0 m hstop (Nat.pos_of_ne_zero hm0)
      exact_mod_cast hp
  have hdetU_sq : U.det ^ 2 = 1 := by
    have hd : (B1 * B1ᵀ).det = U.det * (B0 * B0ᵀ).det * U.det := by
      rw [hG1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rw [hdet_eq] at hd
    have hmul : (U.det ^ 2 - 1) * (B0 * B0ᵀ).det = 0 := by nlinarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · omega
  let V : Matrix (Fin m) (Fin m) Int := U.det • U.adjugate
  have hVU : V * U = 1 := by
    dsimp only [V]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ← sq, hdetU_sq, one_smul]
  have hB0 : B0 = V * B1 := by rw [hB1, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  refine ⟨fun r hr => (hspan.1 r hr).symm, fun r hr1 hr2 => ?_⟩
  refine ⟨fun j => V ⟨r.1, hr2⟩ j, fun col => ?_⟩
  have he := congrArg (fun M : Matrix (Fin m) (Fin n) Int => M ⟨r.1, hr2⟩ col) hB0
  simpa only [B0, B1, Matrix.mul_apply, Matrix.of_apply] using he

/-- Tail-coordinate lower bound: if `q` is the highest nonzero coordinate of `w : Fin s → ℤ`,
then `projectedNormSq st.b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) ≥ b^*_{pos + q}^2`! -/
private theorem projectedNormSq_ge_top_bsq {n pos s : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hstop : pos + s ≤ n)
    (w : Fin s → Int) (q : Fin s) (hq_nz : w q ≠ 0) (hq_hi : ∀ u : Fin s, q.1 < u.1 → w u = 0) :
    ((D st ⟨pos + q.1 + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + q.1, by omega⟩ : Int) : ℝ) ≤
      (projectedNormSq st.b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) : ℝ) := by
  have hs1 : 1 ≤ s := by have := q.isLt; omega
  have hmul := enumTruePartial_mul_eq_projectedNormSq (st0 := st) (pos := pos) (s_eff := s)
    hbdry hs1 hstop (by norm_num : (0 : ℝ) < 1) (fun u => if hu : u < s then w ⟨u, hu⟩ else 0)
  have hwe : (fun u : Fin (pos + s - pos) => if hu : u.1 < s then w ⟨u.1, hu⟩ else 0) =
      (fun u : Fin (pos + s - pos) => w ⟨u.1, by omega⟩) := by
    funext u; simp [show u.1 < s by omega]
  dsimp only at hmul; rw [hwe, one_mul] at hmul; rw [← hmul]; unfold enumTruePartial enumTrueResidual; dsimp only
  have hnn : ∀ i ∈ Finset.Ico 0 s,
      (0 : ℝ) ≤ (if hi : pos + i + 1 ≤ n then ((D st ⟨pos + i + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + i, by omega⟩ : Int) : ℝ) else 1) / 1 *
        (Int.cast (R := ℝ) (if hi : i < s then w ⟨i, hi⟩ else 0) + ∑ l ∈ Finset.Ico (i + 1) s,
          (if hl : pos + l < n then if hi' : pos + i < n then
            ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨pos + l, hl⟩ ⟨pos + i, hi'⟩ : Rat) : ℝ) else 0 else 0) *
            Int.cast (R := ℝ) (if hl : l < s then w ⟨l, hl⟩ else 0)) ^ 2 := fun i _ => by
    apply mul_nonneg _ (sq_nonneg _)
    rw [div_one]; split_ifs with hi
    · exact div_nonneg (by exact_mod_cast (hbdry.determinant ⟨pos + i + 1, by omega⟩).1.le)
        (by exact_mod_cast (hbdry.determinant ⟨pos + i, by omega⟩).1.le)
    · norm_num
  have hsingle := Finset.single_le_sum hnn (Finset.mem_Ico.mpr ⟨Nat.zero_le q.1, q.isLt⟩)
  have hsum0 : ∑ l ∈ Finset.Ico (q.1 + 1) s,
      (if hl : pos + l < n then if hi' : pos + q.1 < n then
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨pos + l, hl⟩ ⟨pos + q.1, hi'⟩ : Rat) : ℝ) else 0 else 0) *
        Int.cast (R := ℝ) (if hl : l < s then w ⟨l, hl⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun l hl => by
      have hl' := Finset.mem_Ico.mp hl
      rw [dif_pos hl'.2, hq_hi ⟨l, hl'.2⟩ (by dsimp; omega), Int.cast_zero, mul_zero]
  rw [dif_pos (by omega), div_one, dif_pos q.isLt, hsum0, add_zero] at hsingle
  simp only [Fin.eta] at hsingle
  have hwsq : (1 : ℝ) ≤ (w q : ℝ) ^ 2 := by
    have h1 : (1 : Int) ≤ (w q) ^ 2 := by
      have habs : 1 ≤ |w q| := Int.one_le_abs hq_nz
      have hmul := mul_le_mul habs habs (by decide) (abs_nonneg _)
      rw [one_mul, ← sq, sq_abs] at hmul; exact hmul
    exact_mod_cast h1
  have hb_nn : 0 ≤ ((D st ⟨pos + q.1 + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + q.1, by omega⟩ : Int) : ℝ) :=
    div_nonneg (by exact_mod_cast (hbdry.determinant ⟨pos + q.1 + 1, by omega⟩).1.le)
      (by exact_mod_cast (hbdry.determinant ⟨pos + q.1, by omega⟩).1.le)
  exact (le_mul_of_one_le_right hb_nn hwsq).trans hsingle

/-- **Subspace Norm-Preservation**: under `BlockSubspaceSpan st0.b st1.b pos s`, EVERY nonzero
`w : Fin s → Int` on `st1` maps to a nonzero `v : Fin s → Int` on `st0` with EQUAL `projectedNormSq`! -/
theorem projectedNormSq_of_blockSubspaceSpan {n pos s : Nat} {st0 st1 : Core.State n n}
    (hb0 : TargetBounds.Boundary st0) (hb1 : TargetBounds.Boundary st1) (hstop : pos + s ≤ n)
    (hspan : BlockSubspaceSpan st0.b st1.b pos s)
    (w : Fin s → Int) (hw : ∃ r : Fin s, w r ≠ 0) :
    ∃ v : Fin s → Int, (∃ r : Fin s, v r ≠ 0) ∧
      projectedNormSq st1.b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) =
        projectedNormSq st0.b pos (pos + s) (fun u => v ⟨u.1, by omega⟩) := by
  have hs1 : 1 ≤ s := by obtain ⟨r, _⟩ := hw; have := r.isLt; omega
  choose cf hcf using fun u : Fin s => hspan.2 ⟨pos + u.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  let a : Fin (pos + s) → Int := fun j => ∑ u : Fin s, w u * cf u j
  let v : Fin s → Int := fun t => a ⟨pos + t.1, by omega⟩
  let x1 : _root_.Vector Rat n := _root_.Vector.ofFn fun col : Fin n =>
    ∑ u : Fin s, (w u : Rat) * (Submission.W6.EuclidMath.castRow st1.b ⟨pos + u.1, by omega⟩)[col]
  let x0 : _root_.Vector Rat n := _root_.Vector.ofFn fun col : Fin n =>
    ∑ t : Fin s, (v t : Rat) * (Submission.W6.EuclidMath.castRow st0.b ⟨pos + t.1, by omega⟩)[col]
  have hgsLin : ∀ {ι : Type} (S : Finset ι) (c : ι → Rat) (rows : ι → _root_.Vector Rat n) (j : Fin n),
      Submission.W6.EuclidMath.gsCoord st0.b (_root_.Vector.ofFn fun col : Fin n => ∑ q ∈ S, c q * (rows q)[col]) j =
      ∑ q ∈ S, c q * Submission.W6.EuclidMath.gsCoord st0.b (rows q) j := fun S c rows j => by
    unfold Submission.W6.EuclidMath.gsCoord
    rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum, Finset.sum_div]
    have h1 : ∀ col : Fin n,
        (_root_.Vector.ofFn fun col' : Fin n => ∑ q ∈ S, c q * (rows q)[col'])[col] *
          (Submission.W6.EuclidMath.gsVec st0.b j)[col] / Submission.W6.EuclidMath.gsNormSq st0.b j =
        ∑ q ∈ S, c q * ((rows q)[col] * (Submission.W6.EuclidMath.gsVec st0.b j)[col] / Submission.W6.EuclidMath.gsNormSq st0.b j) := fun col => by
      simp only [Fin.getElem_fin, _root_.Vector.getElem_ofFn, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [Finset.sum_congr rfl (fun col _ => h1 col), Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => by rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum, Finset.sum_div, Finset.mul_sum]
  have hx1_eq : x1 = _root_.Vector.ofFn fun col : Fin n =>
      ∑ q : Fin (pos + s), (a q : Rat) * (Submission.W6.EuclidMath.castRow st0.b ⟨q.1, by omega⟩)[col] := by
    apply _root_.Vector.ext; intro col hcol
    simp only [x1, _root_.Vector.getElem_ofFn, a]
    calc ∑ u : Fin s, (w u : Rat) * (Submission.W6.EuclidMath.castRow st1.b ⟨pos + u.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)]
        = ∑ u : Fin s, ∑ q : Fin (pos + s), ((w u : Rat) * (cf u q : Rat)) *
            (Submission.W6.EuclidMath.castRow st0.b ⟨q.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hc := congrArg (Int.cast (R := Rat)) (hcf u ⟨col, hcol⟩)
          have hcast1 : (Submission.W6.EuclidMath.castRow st1.b ⟨pos + u.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] =
              ∑ q : Fin (pos + s), (cf u q : Rat) * (Submission.W6.EuclidMath.castRow st0.b ⟨q.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] := by
            unfold Submission.W6.EuclidMath.castRow Submission.W6.EuclidMath.castVec
            change (_root_.Vector.map (fun z : Int => (z : Rat)) (st1.b.row ⟨pos + u.1, by omega⟩))[col] = _
            rw [_root_.Vector.getElem_map]; change ((st1.b.row ⟨pos + u.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] : Rat) = _
            rw [hc, Int.cast_sum]; refine Finset.sum_congr rfl fun q _ => ?_
            change ((cf u q * (st0.b.row ⟨q.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] : Int) : Rat) =
              (cf u q : Rat) * (_root_.Vector.map (fun z : Int => (z : Rat)) (st0.b.row ⟨q.1, by omega⟩))[col]
            rw [_root_.Vector.getElem_map, Int.cast_mul]; rfl
          rw [hcast1, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ q : Fin (pos + s), ((∑ u : Fin s, w u * cf u q : Int) : Rat) *
            (Submission.W6.EuclidMath.castRow st0.b ⟨q.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [Int.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by rw [Int.cast_mul]
  have hx_eq : ∀ j : Fin n, pos ≤ j.1 →
      Submission.W6.EuclidMath.gsCoord st0.b x1 j = Submission.W6.EuclidMath.gsCoord st0.b x0 j := by
    intro j hj
    rw [hx1_eq]; dsimp only [x0]
    rw [hgsLin Finset.univ (fun q : Fin (pos + s) => (a q : Rat)) (fun q : Fin (pos + s) => Submission.W6.EuclidMath.castRow st0.b ⟨q.1, by omega⟩) j,
      hgsLin Finset.univ (fun t : Fin s => (v t : Rat)) (fun t : Fin s => Submission.W6.EuclidMath.castRow st0.b ⟨pos + t.1, by omega⟩) j]
    have h1 : ∀ q : Fin (pos + s), Submission.W6.EuclidMath.gsCoord st0.b (Submission.W6.EuclidMath.castRow st0.b ⟨q.1, by omega⟩) j =
        Submission.W6.EuclidMath.gsMu st0.b ⟨q.1, by omega⟩ j := fun q => Submission.W6.EuclidMath.gsCoord_castRow hb0.independent _ _
    have h2 : ∀ t : Fin s, Submission.W6.EuclidMath.gsCoord st0.b (Submission.W6.EuclidMath.castRow st0.b ⟨pos + t.1, by omega⟩) j =
        Submission.W6.EuclidMath.gsMu st0.b ⟨pos + t.1, by omega⟩ j := fun t => Submission.W6.EuclidMath.gsCoord_castRow hb0.independent _ _
    simp only [h1, h2]
    have hsub : Finset.univ.filter (fun q : Fin (pos + s) => pos ≤ q.1) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun q _ => ⟨q.1 - pos, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun q1 hq1 q2 hq2 h => Fin.ext (by have h1 := (Finset.mem_filter.mp hq1).2; have h2 := (Finset.mem_filter.mp hq2).2; have := congrArg Fin.val h; dsimp at this; omega))
        (fun t _ => ⟨⟨pos + t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
        (fun q hq => by
          have h1 := (Finset.mem_filter.mp hq).2
          have hfeq : (⟨pos + (q.1 - pos), by omega⟩ : Fin (pos + s)) = q := Fin.ext (by dsimp; omega)
          have hfeqn : (⟨pos + (q.1 - pos), by omega⟩ : Fin n) = ⟨q.1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [v, hfeq, hfeqn])
    · intro q _ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq
      rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper st0.b q.1 j.1 (by omega) j.isLt (by omega), mul_zero]
  have hp_eq : projectedNormSq st1.b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) =
      projectedNormSq st0.b pos (pos + s) (fun u => v ⟨u.1, by omega⟩) := by
    rw [projectedNormSq_eq_gsProjNormSq hb1.independent hs1 hstop w,
      projectedNormSq_eq_gsProjNormSq hb0.independent hs1 hstop v,
      gsProjNormSq_eq_of_prefix_rows hb0.independent hb1.independent (by omega) hspan.1 x1]
    unfold Submission.W6.EuclidMath.gsProjNormSq
    exact Finset.sum_congr rfl fun j hj => by rw [hx_eq j (Finset.mem_filter.mp hj).2]
  have hv_nz : ∃ t : Fin s, v t ≠ 0 := by
    by_contra hall; push_neg at hall
    have hv0 : (projectedNormSq st0.b pos (pos + s) (fun u => v ⟨u.1, by omega⟩) : ℝ) = 0 := by
      have hm := enumTruePartial_mul_eq_projectedNormSq (st0 := st0) (pos := pos) (s_eff := s)
        hb0 hs1 hstop (by norm_num : (0 : ℝ) < 1) (fun u => if hu : u < s then v ⟨u, hu⟩ else 0)
      have h1 : (fun u : Fin (pos + s - pos) => if hu : u.1 < s then v ⟨u.1, hu⟩ else 0) =
          (fun u : Fin (pos + s - pos) => v ⟨u.1, by omega⟩) := by
        funext u; simp [show u.1 < s by omega]
      dsimp only at hm; rw [h1, one_mul] at hm; rw [← hm]; unfold enumTruePartial enumTrueResidual; dsimp only
      exact Finset.sum_eq_zero fun i hi => by
        have hi' := Finset.mem_Ico.mp hi
        have hs0 : ∑ l ∈ Finset.Ico (i + 1) s,
            (if hl : pos + l < n then if hi' : pos + i < n then
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + l, hl⟩ ⟨pos + i, hi'⟩ : Rat) : ℝ) else 0 else 0) *
              Int.cast (R := ℝ) (if hl : l < s then v ⟨l, hl⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun l hl => by rw [dif_pos (Finset.mem_Ico.mp hl).2, hall _, Int.cast_zero, mul_zero]
        rw [dif_pos hi'.2, hall _, Int.cast_zero, hs0, add_zero, zero_pow (by decide), mul_zero]
    have hpos_w : (0 : ℝ) < (projectedNormSq st1.b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) : ℝ) := by
      obtain ⟨r0, hr0⟩ := hw
      have hne0 : (Finset.univ.filter (fun u : Fin s => w u ≠ 0)).Nonempty :=
        ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩⟩
      let q0 := (Finset.univ.filter (fun u : Fin s => w u ≠ 0)).max' hne0
      have hge := projectedNormSq_ge_top_bsq hb1 hstop w q0
        (Finset.mem_filter.mp (Finset.max'_mem _ hne0)).2
        (fun u hu => by by_contra hnz; have hle : u ≤ q0 := Finset.le_max' (Finset.univ.filter (fun u : Fin s => w u ≠ 0)) u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩); exact Nat.not_lt_of_ge hle hu)
      exact lt_of_lt_of_le (div_pos (by exact_mod_cast (hb1.determinant ⟨pos + q0.1 + 1, by omega⟩).1)
        (by exact_mod_cast (hb1.determinant ⟨pos + q0.1, by omega⟩).1)) hge
    rw [hp_eq] at hpos_w; linarith only [hv0, hpos_w]
  exact ⟨v, hv_nz, hp_eq⟩

/-- Convert `w6_sb_enum_tail_at`'s `Done` (`isTop = false`) bound (against `stPre`) into `W6ApproxSVP stOut pos s`! -/
private theorem w6_approxSVP_of_tail_done {n pos s : Nat} {stPre stOut : Core.State n n}
    (hbPre : TargetBounds.Boundary stPre) (hbOut : TargetBounds.Boundary stOut) (hs1 : 1 ≤ s) (hstop : pos + s ≤ n)
    (hspan : BlockSubspaceSpan stPre.b stOut.b pos s)
    (hbd : ∀ v : Fin s → Int, (∃ r : Fin s, v r ≠ 0) →
      ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
        (1 + (1 : ℝ) / 16384) * (projectedNormSq stPre.b pos (pos + s) (fun u => v ⟨u.1, by omega⟩) : ℝ)) :
    W6ApproxSVP stOut pos s := by
  intro _ w hw
  obtain ⟨v, hv_nz, hv_eq⟩ := projectedNormSq_of_blockSubspaceSpan hbPre hbOut hstop hspan w hw
  rw [hv_eq]; exact hbd v hv_nz

/-- **Tail-Drop Shrink Soundness (`isTop = false`)**:
When `w6_sb_enum_tail_at` shrinks `s_len` to `s_eff < s_len` with tail-drop witness `v0` on `st0`,
and the recursive call on `[pos, pos + s_eff)` produces `stOut` satisfying `W6ApproxSVP stOut pos s_eff`,
then `stOut` satisfies FULL **`W6ApproxSVP stOut pos s_len`** with ZERO extra approximation loss! -/
theorem w6_inner_shrink_approxSVP {n pos s_eff s_len : Nat} {st0 stOut : Core.State n n}
    (hb0 : TargetBounds.Boundary st0) (hbOut : TargetBounds.Boundary stOut)
    (hse2 : 2 ≤ s_eff) (hse_lt : s_eff < s_len) (hstop : pos + s_len ≤ n)
    (hspan_se : BlockSubspaceSpan st0.b stOut.b pos s_eff)
    (hD_out : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_eff ≤ j.1) → D stOut j = D st0 j)
    (hsvp_se : W6ApproxSVP stOut pos s_eff)
    (hv0 : ∃ v0 : Nat → Int, (∃ l < s_eff, v0 l ≠ 0) ∧
      ∀ q (hq1 : s_eff ≤ q) (hq2 : q < s_len),
        (projectedNormSq st0.b pos (pos + s_eff) (fun u => v0 u.1) : ℝ) ≤
          ((D st0 ⟨pos + q + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ)) :
    W6ApproxSVP stOut pos s_len := by
  intro _ w ⟨r_nz, hr_nz⟩
  have hne : (Finset.univ.filter (fun u : Fin s_len => w u ≠ 0)).Nonempty :=
    ⟨r_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_nz⟩⟩
  let qFin : Fin s_len := (Finset.univ.filter (fun u : Fin s_len => w u ≠ 0)).max' hne
  have hq_nz : w qFin ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hq_hi : ∀ u : Fin s_len, qFin.1 < u.1 → w u = 0 := fun u hu => by
    by_contra hnz
    have hle : u ≤ qFin := Finset.le_max' (Finset.univ.filter (fun u : Fin s_len => w u ≠ 0)) u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
    exact Nat.not_lt_of_ge hle hu
  by_cases hq_se : qFin.1 < s_eff
  · let w' : Fin s_eff → Int := fun u => w ⟨u.1, by omega⟩
    have hw'_nz : ∃ u : Fin s_eff, w' u ≠ 0 := ⟨⟨qFin.1, hq_se⟩, hq_nz⟩
    have hproj_eq : (projectedNormSq stOut.b pos (pos + s_eff) (fun u => w' ⟨u.1, by omega⟩) : ℝ) =
        (projectedNormSq stOut.b pos (pos + s_len) (fun u => w ⟨u.1, by omega⟩) : ℝ) := by
      have hm1 := enumTruePartial_mul_eq_projectedNormSq (st0 := stOut) (pos := pos) (s_eff := s_eff)
        hbOut (by omega) (by omega) (by norm_num : (0 : ℝ) < 1) (fun u => if hu : u < s_eff then w' ⟨u, hu⟩ else 0)
      have hm2 := enumTruePartial_mul_eq_projectedNormSq (st0 := stOut) (pos := pos) (s_eff := s_len)
        hbOut (by omega) hstop (by norm_num : (0 : ℝ) < 1) (fun u => if hu : u < s_len then w ⟨u, hu⟩ else 0)
      have h1 : (fun u : Fin (pos + s_eff - pos) => if hu : u.1 < s_eff then w' ⟨u.1, hu⟩ else 0) =
          (fun u : Fin (pos + s_eff - pos) => w' ⟨u.1, by omega⟩) := by
        funext u; simp [show u.1 < s_eff by omega]
      have h2 : (fun u : Fin (pos + s_len - pos) => if hu : u.1 < s_len then w ⟨u.1, hu⟩ else 0) =
          (fun u : Fin (pos + s_len - pos) => w ⟨u.1, by omega⟩) := by
        funext u; simp [show u.1 < s_len by omega]
      dsimp only at hm1 hm2; rw [h1, one_mul] at hm1; rw [h2, one_mul] at hm2
      rw [← hm1, ← hm2]; unfold enumTruePartial enumTrueResidual; dsimp only
      have hsub : Finset.Ico 0 s_eff ⊆ Finset.Ico 0 s_len := Finset.Ico_subset_Ico_right hse_lt.le
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Ico.mp hi
        congr 1; congr 1; congr 1
        · rw [dif_pos hi'.2, dif_pos (by omega)]
        · have hsub2 : Finset.Ico (i + 1) s_eff ⊆ Finset.Ico (i + 1) s_len := Finset.Ico_subset_Ico_right hse_lt.le
          rw [← Finset.sum_subset hsub2]
          · refine Finset.sum_congr rfl fun l hl => ?_
            have hl' := Finset.mem_Ico.mp hl
            congr 1; rw [dif_pos hl'.2, dif_pos (by omega)]
          · intro l hl hnot
            have hl' := Finset.mem_Ico.mp hl
            have hlge : s_eff ≤ l := by by_contra hlt; exact hnot (Finset.mem_Ico.mpr ⟨hl'.1, by omega⟩)
            rw [dif_pos hl'.2, hq_hi ⟨l, hl'.2⟩ (by dsimp; omega), Int.cast_zero, mul_zero]
      · intro i hi hnot
        have hi' := Finset.mem_Ico.mp hi
        have hige : s_eff ≤ i := by by_contra hlt; exact hnot (Finset.mem_Ico.mpr ⟨hi'.1, by omega⟩)
        have hsum0 : ∑ l ∈ Finset.Ico (i + 1) s_len,
            (if hl : pos + l < n then if hi' : pos + i < n then
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs stOut.b) ⟨pos + l, hl⟩ ⟨pos + i, hi'⟩ : Rat) : ℝ) else 0 else 0) *
              Int.cast (R := ℝ) (if hl : l < s_len then w ⟨l, hl⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hl' := Finset.mem_Ico.mp hl
            rw [dif_pos hl'.2, hq_hi ⟨l, hl'.2⟩ (by dsimp; omega), Int.cast_zero, mul_zero]
        rw [dif_pos hi'.2, hq_hi ⟨i, hi'.2⟩ (by dsimp; omega), Int.cast_zero, hsum0, add_zero, zero_pow (by decide), mul_zero]
    rw [← hproj_eq]
    exact hsvp_se (by omega) w' hw'_nz
  · obtain ⟨v0, ⟨l0, hl0, hv0_l⟩, hv0_dom⟩ := hv0
    have hD_se : Hex.GramSchmidt.Int.gramDet stOut.b (pos + s_eff) (by omega) =
        Hex.GramSchmidt.Int.gramDet st0.b (pos + s_eff) (by omega) := by
      have h1 := hD_out ⟨pos + s_eff, by omega⟩ (Or.inr le_rfl)
      have he1 := hbOut.valid.d_eq (pos + s_eff) (by omega)
      have he0 := hb0.valid.d_eq (pos + s_eff) (by omega)
      unfold D at h1; omega
    have hspan_sym := blockSubspaceSpan_symm hb0.independent hbOut.independent (by omega) hspan_se hD_se
    obtain ⟨uOut, hu_nz, hu_eq⟩ :=
      projectedNormSq_of_blockSubspaceSpan hbOut hb0 (by omega) hspan_sym (fun u => v0 u.1) ⟨⟨l0, hl0⟩, hv0_l⟩
    have hv0_bd : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
        (1 + (1 : ℝ) / 16384) * (projectedNormSq st0.b pos (pos + s_eff) (fun u => v0 u.1) : ℝ) := by
      rw [hu_eq]; exact hsvp_se (by omega) uOut hu_nz
    have hq_ge : s_eff ≤ qFin.1 := by omega
    have hproj_ge := projectedNormSq_ge_top_bsq hbOut hstop w qFin hq_nz hq_hi
    have hD_q1 : D stOut ⟨pos + qFin.1 + 1, by omega⟩ = D st0 ⟨pos + qFin.1 + 1, by omega⟩ :=
      hD_out ⟨pos + qFin.1 + 1, by omega⟩ (Or.inr (by dsimp; omega))
    have hD_q0 : D stOut ⟨pos + qFin.1, by omega⟩ = D st0 ⟨pos + qFin.1, by omega⟩ :=
      hD_out ⟨pos + qFin.1, by omega⟩ (Or.inr (by dsimp; omega))
    rw [hD_q1, hD_q0] at hproj_ge
    have hdom := (hv0_dom qFin.1 hq_ge qFin.isLt).trans hproj_ge
    exact hv0_bd.trans (mul_le_mul_of_nonneg_left hdom (by positivity))

/-- Exact log bound for TOP exit after up to `s ≤ 180` prefix-escape shrinks! -/
theorem w6_top_shrink_factor_log {s : Nat} (hs : s ≤ 180) :
    Real.log ((1 + 67 * (2 : ℝ) ^ (-16 : Int)) *
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s *
      ((4097 : ℝ) / 4096) ^ 2) ≤ (EPS_TOP_W8 : ℝ) / (D24 : ℝ) := by
  have h1m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int) := by norm_num
  have hrat_pos : (0 : ℝ) < (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := div_pos (by positivity) h1m
  rw [Real.log_mul (mul_pos (by positivity) (pow_pos hrat_pos s)).ne' (by positivity),
    Real.log_mul (by positivity) (pow_pos hrat_pos s).ne', Real.log_pow]
  have hbase : Real.log (1 + 67 * (2 : ℝ) ^ (-16 : Int)) + Real.log (((4097 : ℝ) / 4096) ^ 2) ≤ (25338 : ℝ) / (D24 : ℝ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    have hnum : (1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
        (expLowerRat 4 ((25338 : Rat) / (D24 : Rat)) : ℝ) := by
      unfold expLowerRat D24
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    have hexp := expLowerRat_le_exp (by unfold D24; norm_num : (0 : Rat) ≤ (25338 : Rat) / (D24 : Rat)) 4
    have hexp' : (expLowerRat 4 ((25338 : Rat) / (D24 : Rat)) : ℝ) ≤ Real.exp ((25338 : ℝ) / (D24 : ℝ)) := by
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hexp
    exact (Real.log_le_iff_le_exp (by positivity)).mpr (le_trans hnum hexp')
  have hlog_step : Real.log ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ≤ (1 : ℝ) / (2 ^ 45 : Nat) := by
    have h1 := Real.log_le_sub_one_of_pos hrat_pos
    have h2 : (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) - 1 ≤ (1 : ℝ) / (2 ^ 45 : Nat) := by norm_num
    linarith only [h1, h2]
  have hlog_nn : 0 ≤ Real.log ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) :=
    Real.log_nonneg ((one_le_div h1m).mpr (by norm_num))
  have hs_le : (s : ℝ) ≤ 180 := by exact_mod_cast hs
  have hshrink : (s : ℝ) * Real.log ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ≤ (2 : ℝ) / (D24 : ℝ) := by
    have h1 := mul_le_mul hs_le hlog_step hlog_nn (by norm_num)
    have h2 : (180 : ℝ) * ((1 : ℝ) / (2 ^ 45 : Nat)) ≤ (2 : ℝ) / (D24 : ℝ) := by unfold D24; norm_num
    exact h1.trans h2
  have hsum : (25338 : ℝ) / (D24 : ℝ) + (2 : ℝ) / (D24 : ℝ) = (EPS_TOP_W8 : ℝ) / (D24 : ℝ) := by
    unfold EPS_TOP_W8; rw [← add_div]; norm_num
  linarith only [hbase, hshrink, hsum]

private theorem pow_top_ratio_mono {a b : Nat} (h : a ≤ b) :
    ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ a ≤
    ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

/-- Convert `b0_sq ≤ (1 + 45 * 2^{-16}) * ((1+2^{-47})/(1-2^{-47}))^s * C(s)` directly to the `EPS_TOP_W8` log bound! -/
theorem top_shrink_to_log_bound {s : Nat} {b0_sq volRatio : ℝ}
    (hs2 : 2 ≤ s) (hs180 : s ≤ 180) (hb0_pos : 0 < b0_sq) (hvol_pos : 0 < volRatio)
    (hle : b0_sq ≤ (1 + 67 * (2 : ℝ) ^ (-16 : Int)) *
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s *
      (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s : ℝ)))) :
    Real.log b0_sq ≤ ((lnGbCENat180 s + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ) +
      (1 : ℝ) / (s : ℝ) * Real.log volRatio := by
  have hg_pos : (0 : ℝ) < ((gammaBarRatCE180 s : Rat) : ℝ) := gammaBarRatCE180_pos_real (by omega) hs180
  have hrat_pos : (0 : ℝ) < (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := by norm_num
  have hfac_pos : (0 : ℝ) < (1 + 67 * (2 : ℝ) ^ (-16 : Int)) *
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s * ((4097 : ℝ) / 4096) ^ 2 := by positivity
  have hrew : (1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s *
      (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s : ℝ))) =
      ((1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s * ((4097 : ℝ) / 4096) ^ 2) *
      ((gammaBarRatCE180 s : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s : ℝ)) := by ring
  rw [hrew] at hle
  have hlog := Real.log_le_log hb0_pos hle
  rw [Real.log_mul (mul_pos hfac_pos hg_pos).ne' (Real.rpow_pos_of_pos hvol_pos _).ne',
      Real.log_mul hfac_pos.ne' hg_pos.ne', Real.log_rpow hvol_pos] at hlog
  have h1 := w6_top_shrink_factor_log hs180
  have h2 := lnGbCENat180_spec hs2 hs180
  have hD24 : (D24 : ℝ) = 16777216 := by unfold D24; norm_num
  rw [← hD24] at h2
  have hrhs : (((lnGbCENat180 s + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) =
      (lnGbCENat180 s : ℝ) / (D24 : ℝ) + (EPS_TOP_W8 : ℝ) / (D24 : ℝ) := by push_cast; rw [add_div]
  rw [hrhs]; linarith only [hlog, h1, h2]

private theorem range'_sum_split (f : Nat → Nat) (a b : Nat) (h : a ≤ b) :
    ((List.range' a (b - a)).map f).sum + f b = ((List.range' a (b + 1 - a)).map f).sum := by
  have h1 : b + 1 - a = (b - a) + 1 := by omega
  rw [h1, List.range'_concat, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  congr 2; omega

private theorem range'_sum_mono (f : Nat → Nat) (a b1 b2 : Nat) (h : b1 ≤ b2) :
    ((List.range' a b1).map f).sum ≤ ((List.range' a b2).map f).sum := by
  have h1 : b2 = b1 + (b2 - b1) := by omega
  rw [h1, ← List.range'_append, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

private theorem range'_sum_add_le (f : Nat → Nat) {a s_eff s : Nat} (ha : a ≤ s_eff) (hlt : s_eff < s) :
    ((List.range' a (s_eff - a + 1)).map f).sum + f s ≤ ((List.range' a (s - a + 1)).map f).sum := by
  have h1 : ((List.range' a (s_eff - a + 1)).map f).sum ≤ ((List.range' a (s - a)).map f).sum :=
    range'_sum_mono f a (s_eff - a + 1) (s - a) (by omega)
  have h2 := range'_sum_split f a s (by omega)
  have h3 : s + 1 - a = s - a + 1 := by omega
  rw [h3] at h2; omega

private theorem range'_l1_sum_add_l0_le {s : Nat} (hs : s ≤ 90) :
    ((List.range' 46 (s - 45)).map w6C_L1_single).sum + w6C_L0 ≤ w6C_L1 := by
  have hm := range'_sum_mono w6C_L1_single 46 (s - 45) 45 (by omega)
  unfold w6C_L1 w6C_L0; exact l1_sum_l0_le hm (le_max_right _ _)

private theorem list_sum_const_map (l : List Nat) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private theorem list_map_sum_le_sub {α : Type*} (l : List α) (f g : α → Nat) (C : Nat)
    (hne : l ≠ []) (hle : ∀ x ∈ l, f x + C ≤ g x) :
    (l.map f).sum + C ≤ (l.map g).sum := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x xs =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hle x (by simp)
    have hle' : ∀ y ∈ xs, f y + C ≤ g y := fun y hy => hle y (by simp [hy])
    have hxs : (xs.map f).sum ≤ (xs.map g).sum := by
      clear hle hx hne x
      induction xs with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons]
        have hy := hle' y (by simp)
        have hrec := ih fun z hz => hle' z (by simp [hz])
        omega
    omega

private theorem w6C_L0_le_L1 : w6C_L0 ≤ w6C_L1 := by
  unfold w6C_L0 w6C_L1; exact l0_le_l1_aux (le_max_right _ _)

private theorem w6_prologue_framePreserved {heap sp : Nat} {s t : State}
    (hsp5 : sp ≤ 5) (hsp_lt : heap + w6TotalScratchBytes ≤ 2 ^ 64)
    (hfw : W6OnlyWrites heap s t (fun off => off = CTRL_SP * 8 ∨
      (W6_STACK_OFF + sp * W6_FRAME_WORDS * 8 ≤ off ∧ off < W6_STACK_OFF + (sp + 1) * W6_FRAME_WORDS * 8))) :
    W6FramePreserved heap sp s t := by
  refine ⟨fun sl hsl => hfw.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
    fun off h1 h2 h3 => hfw.read_w6 h1 h2 (by
      rcases h3 with h3 | ⟨h3a, h3b⟩ | ⟨h3a, _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rintro (h | ⟨ha, _⟩)
        · rcases h3 with rfl|rfl|rfl|rfl|rfl <;>
            (simp only [show CTRL_SP = 5 from rfl, show CTRL_OUTER_T = 3 from rfl, show CTRL_OUTER_I = 4 from rfl,
              show CTRL_N = 6 from rfl, show CTRL_HEAP = 7 from rfl, show CTRL_PHASE = 21 from rfl] at h; omega)
        · rcases h3 with rfl|rfl|rfl|rfl|rfl <;>
            (simp only [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl,
              show CTRL_OUTER_T = 3 from rfl, show CTRL_OUTER_I = 4 from rfl,
              show CTRL_N = 6 from rfl, show CTRL_HEAP = 7 from rfl, show CTRL_PHASE = 21 from rfl] at ha; omega)
      · rintro (h | ⟨ha, _⟩)
        · simp only [show W6_STACK_OFF = 512 from rfl, show CTRL_SP = 5 from rfl] at h h3a; omega
        · omega
      · rintro (h | ⟨_, hb⟩)
        · simp only [show W6_CE_OFF = 9480 from rfl, show CTRL_SP = 5 from rfl] at h h3a; omega
        · simp only [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_CE_OFF = 9480 from rfl] at h3a hb; omega) hsp_lt⟩

/-! ## Section 0B: Unified `Dm-2HKZ` Stage Driver (`lll_and_dispatch → pre_tour → dm2_loop → enum_tail`) -/

/-- Executes ONE complete `Dm-2HKZ` stage from `pcAt 6250` (`45 ≤ s_len ≤ 146`) for ANY level
`(b_prev ∈ {44, 76, 109}, isTop : Bool)`, delegating recursive calls to `hChild`, building `drop_2p19_of_dm2`,
and invoking `w6_sb_enum_tail_at` → returns either `Shrunk` at `pcAt 6250` or `Done` at `retPC`! -/
private theorem w6_sb_dm2_stage_at {maxDim S a b p k n pos s_len b_prev sp : Nat} {cfg : W6Config}
    {cBound : Nat → Nat} (isTop : Bool) (hinner_125 : isTop = false → s_len ≤ 130)
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114) (htIn : cfg.tInner = 25)
    (hn : n ≤ 1024) (hs53 : 46 ≤ s_len) (hs155 : s_len ≤ 170) (hstop : pos + s_len ≤ n)
    (hbp_eq : b_prev = if s_len ≤ 45 then 0 else if s_len ≤ 90 then 45 else if s_len ≤ 114 then 90 else if s_len ≤ 130 then 114 else 130)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hChild : W6ChildSpec cfg maxDim S a b p k n sp b_prev cBound)
    (hdropCap : hkzDropQ24 (s_len - b_prev) + (if isTop then LN_BDRY34_NAT else LN_LLL_NAT) + hkzDropQ24 b_prev ≤ DROP_20_Q24)
    (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt 6250)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_top : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 2) = if isTop then 1#64 else 0#64)
    (hfr_ret : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b pos)
    (hce : W6CEValid s (w6Heap p k a b) s_len)
    (enumBudget : Nat)
    (hEnumCb : ∀ (st3 : Core.State n n) (hb3 : TargetBounds.Boundary st3) (R0 : ℝ) (hR0 : 0 < R0),
      let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
      let C3 (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
        (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))
      (isTop = true → (1 - (2 : ℝ) ^ (-47 : Int)) * C3 s_len ≤ R0) →
      (∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C3 q) →
      (isTop = false → (1 - (2 : ℝ) ^ (-61 : Int)) * (Df s_len / Df (s_len - 1)) ≤ R0) →
      let m := s_len - b_prev
      ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
        ((s_len : Int) * ((gsIterUQ24 s_len b_prev 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) →
      (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
      (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
      (∀ i < m - 1, ∀ k', 2 ≤ k' → i + k' ≤ m →
        ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
          ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
      (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
        ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
          ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
      (isTop = false → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) →
      (isTop = true → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) →
      ∃ N0 N_dec : Nat → Nat,
        (∀ pass ≤ 7, ∀ j ≤ s_len, ∀ T : Finset (Fin (s_len - j) → ℤ),
          (∀ y ∈ T, EnumEllipsoid s_len (caBSq st3 pos) (R0 / (8 : ℝ) ^ pass) (caMu st3 pos) j y) →
          T.card ≤ if pass = 0 then N0 j else N_dec j) ∧
        (if isTop then w6EnumCyFn s_len N0 else w6EnumCyFn s_len N0 + 7 * w6EnumCyFn s_len N_dec) ≤ enumBudget) :
    let heap := w6Heap p k a b
    let m := s_len - b_prev
    let tour1 := ((List.range (s_len - 1)).map fun i => cBound (min b_prev (s_len - i)) + localLLLBudget + 100).sum
    let K_max := if isTop then (67 * (m * b_prev)) / 64 else 30 * (m * b_prev)
    let hkz1Cy := ((List.range' 2 (m - 1)).map cBound).sum
    let hkz2Cy := ((List.range' 2 (b_prev - 1)).map cBound).sum
    let iterCy := hkz1Cy + hkz2Cy + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000
    let bodyCy := (localLLLBudget + 300) + (25 * (tour1 + 50) + 20) + (K_max + 1) * iterCy
    let C (q : Nat) : ℝ := caC st0 pos q
    (∃ t stp cy s_eff vals3 st3,
      2 ≤ s_eff ∧ s_eff < s_len ∧
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = pcAt 6250 ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap vals3 ∧
      Controller64.NativeView (project vals3) st3 ∧
      TargetBounds.Boundary st3 ∧
      CellLovasz64.Constants vals3 ∧
      PrefixSizeReduced st3.b (pos + s_len) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b st3.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet st3.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice st3.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st3 j = D st0 j) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      t.getMem (w6StackAddr heap (sp - 1) 0) = BitVec.ofNat 64 pos ∧
      t.getMem (w6StackAddr heap (sp - 1) 1) = BitVec.ofNat 64 s_eff ∧
      t.getMem (w6StackAddr heap (sp - 1) 2) = (if isTop then 1#64 else 0#64) ∧
      t.getMem (w6StackAddr heap (sp - 1) 8) = retPC ∧
      W6FramePreserved heap (sp - 1) s t ∧
      (isTop = true → caC st3 pos s_eff ≤
          ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len) ∧
      (isTop = false → ∃ v0 : Nat → Int, (∃ l < s_eff, v0 l ≠ 0) ∧
        ∀ q (hq1 : s_eff ≤ q) (hq2 : q < s_len),
          (projectedNormSq st3.b pos (pos + s_eff) (fun u => v0 u.1) : ℝ) ≤
            ((D st3 ⟨pos + q + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ)) ∧
      stp ≤ bodyCy + W6_C_PREP + 200 ∧ cy ≤ bodyCy + W6_C_PREP + 200) ∨
    (∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + 2) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      (isTop = true →
        ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          (1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len) ∧
      (isTop = false → W6ApproxSVP stOut pos s_len) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      W6FramePreserved heap (sp - 1) s t ∧
      stp ≤ bodyCy + W6_C_PREP + enumBudget + W6_C_EUCLID + 30000 ∧
      cy ≤ bodyCy + W6_C_PREP + enumBudget + W6_C_EUCLID + 30000) := by
  intro heap m tour1 K_max hkz1Cy hkz2Cy iterCy bodyCy C
  have hnot45 : ¬ (s_len ≤ 45) := by omega
  have hbp_bounds : 2 ≤ b_prev ∧ b_prev < s_len ∧ 1 ≤ m ∧ m + b_prev = s_len ∧ m ≤ b_prev ∧ b_prev ≤ 130 := by
    dsimp only [m]; rw [hbp_eq]; split_ifs <;> omega
  -- 1. `w6_sb_lll_and_dispatch_at` (`6250 → 6282`)
  obtain ⟨u1, st1, cy1, vals1, stL, c1, hu1_pc, hu1_28, hu1_29, hu1_30, hu1_real, hu1_view, hu1_bdry, hu1_const,
    hu1_red, hu1_lov, hu1_span, hu1_det, hu1_lat, _, hu1_Dout, hu1_sp, hu1_f0, hu1_f1, hu1_f2, hu1_f3, hu1_f46, hu1_f8, hu1_fp, hst1, hcy1⟩ :=
    w6_sb_lll_and_dispatch_at hs hkp hp hb0 hb1 hb2 hn (by omega) hs155 hstop hsp1 (by omega) st0 vals s hpc hx28 hx29
      hslot2 hsp_m hfr_pos hfr_s hreal hview hbdry hconst hred0
  rw [if_neg hnot45] at hu1_pc
  rw [← hbp_eq] at hu1_f3
  obtain ⟨hu1_f4, hu1_f6⟩ := hu1_f46 (by omega)
  rw [← hbp_eq] at hu1_f4
  -- 2. `w6_sb_pre_tour_at` (`6282 → 6336`)
  obtain ⟨u2, st2, cy2, vals2, stP, c2, hu2_pc, hu2_28, hu2_29, hu2_30, hu2_real, hu2_view, hu2_bdry, hu2_const,
    hu2_red, hu2_lov, hu2_span, hu2_det, hu2_lat, hu2_Dout, hu2_pot, hu2_sp, hu2_fr, hu2_fp, hst2, hcy2⟩ :=
    w6_sb_pre_tour_at hs hkp hp htIn hn (by omega) hs155 hstop hbp_bounds.1 hbp_bounds.2.1 (by omega) hsp1 hsp5 hChild
      stL vals1 u1 hu1_pc hu1_28 hu1_29
      ((hu1_fp.1 2 (by simp)).trans hslot2)
      ((hu1_fp.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
      hu1_sp hu1_f0 hu1_f1 hu1_f3 hu1_f6 hu1_real hu1_view hu1_bdry hu1_const hu1_red hu1_lov
      (W6CEValid.mono (by omega) (hu1_fp.ceValid (by omega) hce))
  have hfp12 : W6FramePreserved heap (sp - 1) s u2 := hu1_fp.trans hu2_fp
  -- 3. `w6_sb_dm2_loop_at` (`6336 → 6438`)
  obtain ⟨u3, st3, cy3, vals3, st3, c3, hu3_pc, hu3_28, hu3_29, hu3_30, hu3_real, hu3_view, hu3_bdry, hu3_const,
    hu3_red, hu3_span, hu3_det, hu3_lat, hu3_Dout, hu3_dm2, hu3_sp, hu3_fr, hu3_fp, hst3, hcy3⟩ :=
    w6_sb_dm2_loop_at isTop hs hkp hp hn (by omega) hs155 hstop hbp_bounds.1 hbp_bounds.2.2.1
      hbp_bounds.2.2.2.1 hbp_bounds.2.2.2.2.1 hbp_bounds.2.2.2.2.2 hsp1 hsp5 hChild
      stP vals2 u2 hu2_pc hu2_28 hu2_29
      ((hfp12.1 2 (by simp)).trans hslot2)
      ((hfp12.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
      hu2_sp
      ((hu2_fr 0 (by decide) (by decide) (by decide)).trans hu1_f0)
      ((hu2_fr 1 (by decide) (by decide) (by decide)).trans hu1_f1)
      ((hu2_fr 2 (by decide) (by decide) (by decide)).trans (hu1_f2.trans hfr_top))
      ((hu2_fr 4 (by decide) (by decide) (by decide)).trans hu1_f4)
      hu2_real hu2_view hu2_bdry hu2_const hu2_red hu2_lov (hu2_pot m (by omega))
      (W6CEValid.mono (by omega) (hfp12.ceValid (by omega) hce))
  have hfp123 : W6FramePreserved heap (sp - 1) s u3 := hfp12.trans hu3_fp
  have hspan03 : ∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b st3.b pos (bound - pos) :=
    fun bound hb1' hb2' => ((hu1_span bound hb1' hb2').trans (hu2_span bound hb1' hb2')).trans (hu3_span bound hb1' hb2')
  have hdet03 : Hex.GramSchmidt.Int.gramDet st3.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl :=
    hu3_det.trans (hu2_det.trans hu1_det)
  have hlat03 : ∀ v, Hex.Matrix.memLattice st3.b v ↔ Hex.Matrix.memLattice st0.b v :=
    fun v => (hu3_lat v).trans ((hu2_lat v).trans (hu1_lat v))
  have hDout03 : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st3 j = D st0 j :=
    fun j hj => (hu3_Dout j hj).trans ((hu2_Dout j hj).trans (hu1_Dout j hj))
  -- Build `hdrop19` from `hu3_dm2` + `drop_2p19_of_dm2`!
  let bsq3 := caBSq st3 pos
  have hbsq3_pos : ∀ j < s_len, 0 < bsq3 j := fun j hj => by
    dsimp only [bsq3, caBSq]; rw [dif_pos (by omega)]
    exact div_pos (by exact_mod_cast (hu3_bdry.determinant ⟨pos + j + 1, by omega⟩).1)
      (by exact_mod_cast (hu3_bdry.determinant ⟨pos + j, by omega⟩).1)
  have hDf_bsq : ∀ j < s_len, (if hq : pos + (j + 1) ≤ n then ((D st3 ⟨pos + (j + 1), by omega⟩ : Int) : ℝ) else 1) /
      (if hq : pos + j ≤ n then ((D st3 ⟨pos + j, by omega⟩ : Int) : ℝ) else 1) = bsq3 j := fun j hj => by
    dsimp only [bsq3, caBSq]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
    simp only [show pos + (j + 1) = pos + j + 1 by omega]
  have hdrop19 : ∀ a' b' (hab : a' ≤ b') (hb : b' < s_len),
      ((D st3 ⟨pos + a' + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos + a', by omega⟩ : Int) : ℝ) ≤
      (2 : ℝ) ^ (if s_len ≤ 52 then 23 else 20 : Nat) * (((D st3 ⟨pos + b' + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos + b', by omega⟩ : Int) : ℝ)) := by
    have hd := drop_2p20_of_dm2 (s := s_len) (m := m) (bdryNat := if isTop then LN_BDRY34_NAT else LN_LLL_NAT)
      hbsq3_pos hbp_bounds.2.2.1 (by omega) (by omega) (by omega)
      (by simpa only [show s_len - m = b_prev by omega] using hdropCap)
      (fun i hi k' hk2 hkm => by
        have h := hu3_dm2.2.2.2.1 i hi k' hk2 hkm
        have hsum : ∑ u ∈ Finset.Ico (i + 1) (i + k'),
            Real.log ((if hq : pos + (u + 1) ≤ n then ((D st3 ⟨pos + (u + 1), by omega⟩ : Int) : ℝ) else 1) /
              (if hq : pos + u ≤ n then ((D st3 ⟨pos + u, by omega⟩ : Int) : ℝ) else 1)) =
            ∑ u ∈ Finset.Ico (i + 1) (i + k'), Real.log (bsq3 u) :=
          Finset.sum_congr rfl fun u hu => by rw [hDf_bsq u (by have := (Finset.mem_Ico.mp hu).2; omega)]
        rw [hDf_bsq i (by omega), hsum] at h; exact h)
      (fun i hi1 hi2 k' hk2 hks => by
        have h := hu3_dm2.2.2.2.2.1 i hi1 hi2 k' hk2 hks
        have hsum : ∑ u ∈ Finset.Ico (i + 1) (i + k'),
            Real.log ((if hq : pos + (u + 1) ≤ n then ((D st3 ⟨pos + (u + 1), by omega⟩ : Int) : ℝ) else 1) /
              (if hq : pos + u ≤ n then ((D st3 ⟨pos + u, by omega⟩ : Int) : ℝ) else 1)) =
            ∑ u ∈ Finset.Ico (i + 1) (i + k'), Real.log (bsq3 u) :=
          Finset.sum_congr rfl fun u hu => by rw [hDf_bsq u (by have := (Finset.mem_Ico.mp hu).2; omega)]
        rw [hDf_bsq i (by omega), hsum] at h; exact h)
      (by
        have h1 : (if hq : pos + m ≤ n then ((D st3 ⟨pos + m, by omega⟩ : Int) : ℝ) else 1) /
            (if hq : pos + (m - 1) ≤ n then ((D st3 ⟨pos + (m - 1), by omega⟩ : Int) : ℝ) else 1) = bsq3 (m - 1) := by
          dsimp only [bsq3, caBSq]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
          simp only [show pos + (m - 1) + 1 = pos + m by omega]
        have h2 := hDf_bsq m (by omega)
        rw [← h1, ← h2]
        cases htop : isTop with
        | false =>
          have h := hu3_dm2.2.2.2.2.2.1 htop; simp only [LN_LLL_Q24, Int.cast_natCast] at h; exact h
        | true =>
          have h := hu3_dm2.2.2.2.2.2.2 htop; simp only [LN_BDRY34_Q24, Int.cast_natCast] at h; exact h)
    intro a' b' hab hbs
    have hpow20 : (2 : ℝ) ^ (20 : Nat) ≤ (2 : ℝ) ^ (if s_len ≤ 52 then 23 else 20 : Nat) := by
      split_ifs <;> norm_num
    have h := hd a' b' hab hbs
    dsimp only [bsq3, caBSq] at h; rw [dif_pos (by omega), dif_pos (by omega)] at h
    have hpos : (0 : ℝ) ≤ ((D st3 ⟨pos + b' + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos + b', by omega⟩ : Int) : ℝ) :=
      div_nonneg (by exact_mod_cast (hu3_bdry.determinant ⟨pos + b' + 1, by omega⟩).1.le)
        (by exact_mod_cast (hu3_bdry.determinant ⟨pos + b', by omega⟩).1.le)
    exact h.trans (mul_le_mul_of_nonneg_right hpow20 hpos)
  -- 4. `w6_sb_enum_tail_at` (`6438..6546`)
  have hEnum : ∀ (s_eff : Nat) (R0 : ℝ) (hse2 : 2 ≤ s_eff) (hse_le : s_eff ≤ s_len),
      (b_prev ≠ 0 → s_eff = s_len) → 0 < R0 →
      (let C3 (q : Nat) : ℝ := caC st3 pos q
       (∃ r_best, 1 ≤ r_best ∧ r_best ≤ s_len ∧ (isTop = true → s_eff = r_best) ∧
         (1 - (2 : ℝ) ^ (-47 : Int)) * C3 r_best ≤ R0 ∧ R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C3 r_best) ∧
       (∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C3 q)) →
      (isTop = false → (1 - (2 : ℝ) ^ (-61 : Int)) *
        (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos + s_eff - 1, by omega⟩ : Int) : ℝ)) ≤ R0) →
      ∃ N0 N_dec : Nat → Nat,
        (∀ pass ≤ 7, ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ),
          (∀ y ∈ T, EnumEllipsoid s_eff (caBSq st3 pos) (R0 / (8 : ℝ) ^ pass) (caMu st3 pos) j y) →
          T.card ≤ if pass = 0 then N0 j else N_dec j) ∧
        (if isTop then w6EnumCyFn s_eff N0 else w6EnumCyFn s_eff N0 + 7 * w6EnumCyFn s_eff N_dec) ≤ enumBudget := by
    intro s_eff R0 _ _ hb_eq hR0 ⟨⟨r_best, _, _, htop_rb, hR0_lo, _⟩, hC_all⟩ hlast
    have hse_eq : s_eff = s_len := hb_eq (by omega)
    subst s_eff
    refine hEnumCb st3 hu3_bdry R0 hR0
      (fun htopT => by
        have hrb : s_len = r_best := htop_rb htopT
        rw [← hrb] at hR0_lo; dsimp only [caC] at hR0_lo; rw [dif_pos hstop] at hR0_lo
        dsimp only; rw [dif_pos hstop, dif_pos (by omega : pos + 0 ≤ n)]
        simpa only [Nat.add_zero] using hR0_lo)
      (fun q hq1 hqs => by
        have hq := hC_all q hq1 hqs; dsimp only [caC] at hq; rw [dif_pos (by omega)] at hq
        dsimp only; rw [dif_pos (by omega : pos + q ≤ n), dif_pos (by omega : pos + 0 ≤ n)]
        simpa only [Nat.add_zero] using hq)
      (fun htopF => by
        dsimp only; rw [dif_pos hstop, dif_pos (by omega : pos + (s_len - 1) ≤ n)]
        simpa only [show pos + (s_len - 1) = pos + s_len - 1 by omega] using hlast htopF)
      hu3_dm2.1 hu3_dm2.2.1 hu3_dm2.2.2.1 hu3_dm2.2.2.2.1 hu3_dm2.2.2.2.2.1 hu3_dm2.2.2.2.2.2.1 hu3_dm2.2.2.2.2.2.2
  have htail := w6_sb_enum_tail_at hs hkp hp hn (by omega) hs155 hstop hsp1 (by omega) (by omega) isTop hinner_125
    st3 vals3 u3 retPC hu3_pc hu3_28 hu3_29
    ((hfp123.1 2 (by simp)).trans hslot2)
    ((hfp123.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
    hu3_sp
    ((hu3_fr 0 (by decide) (by decide)).trans ((hu2_fr 0 (by decide) (by decide) (by decide)).trans hu1_f0))
    ((hu3_fr 1 (by decide) (by decide)).trans ((hu2_fr 1 (by decide) (by decide) (by decide)).trans hu1_f1))
    ((hu3_fr 2 (by decide) (by decide)).trans ((hu2_fr 2 (by decide) (by decide) (by decide)).trans (hu1_f2.trans hfr_top)))
    ((hu3_fr 3 (by decide) (by decide)).trans ((hu2_fr 3 (by decide) (by decide) (by decide)).trans hu1_f3))
    ((hu3_fr 8 (by decide) (by decide)).trans ((hu2_fr 8 (by decide) (by decide) (by decide)).trans (hu1_f8.trans hfr_ret)))
    hret_even hu3_real hu3_view hu3_bdry hu3_const hu3_red (hfp123.ceValid (by omega) hce) hdrop19 enumBudget hEnum
  have hC3_eq : caC st3 pos s_len = C s_len := by
    dsimp only [C, caC]; rw [dif_pos hstop, dif_pos hstop, hDout03 ⟨pos + s_len, by omega⟩ (Or.inr le_rfl), hDout03 ⟨pos, by omega⟩ (Or.inl le_rfl)]
  have cPre := (c1.trans c2).trans c3
  rcases htail with ⟨t, st4, cy4, s_eff, _, hse2, hse_lt, c4, ht_pc, ht_28, ht_29, ht_30, ht_real,
      ht_sp, ht_f0, ht_f1, ht_f2, ht_f8, ht_slots, ht_pres, ht_top, ht_in, hst4, hcy4⟩ |
      ⟨t, st4, cy4, valsOut, stOut, c4, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
       ht_red, ht_span, ht_det, ht_lat, ht_Dout, _, ht_top, ht_in, ht_sp, ht_slots, ht_pres, hst4, hcy4⟩
  · left
    refine ⟨t, _, _, s_eff, vals3, st3, hse2, hse_lt, cPre.trans c4, ht_pc, ht_28, ht_29,
      ht_30.trans (hu3_30.trans (hu2_30.trans hu1_30)), ht_real, hu3_view, hu3_bdry, hu3_const, hu3_red,
      hspan03, hdet03, hlat03, hDout03, ht_sp, ht_f0, ht_f1, ht_f2, ht_f8,
      hfp123.trans ⟨ht_slots, fun off h1 h2 h3 => ht_pres off h1 h2 (by
        rcases h3 with h3 | ⟨_, h3b⟩ | ⟨h3a, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl|rfl|rfl|rfl|rfl <;>
            (simp only [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl,
              show CTRL_OUTER_T = 3 from rfl, show CTRL_OUTER_I = 4 from rfl,
              show CTRL_N = 6 from rfl, show CTRL_HEAP = 7 from rfl, show CTRL_PHASE = 21 from rfl]; omega)
        · simp only [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl] at h3b ⊢; omega
        · simp only [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_CE_OFF = 9480 from rfl] at h3a ⊢; omega) (by
        rcases h3 with h3 | ⟨h3a, h3b⟩ | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨h3a, by simp only [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl] at h3b ⊢; omega⟩)
        · exact Or.inr (Or.inr h3))⟩,
      fun htopT => by have h1 := ht_top htopT; dsimp only at h1; rwa [← hC3_eq],
      ht_in,
      by dsimp only [bodyCy, iterCy, tour1, hkz1Cy, hkz2Cy, K_max, m] at hst1 hst2 hst3 hst4 ⊢; omega,
      by dsimp only [bodyCy, iterCy, tour1, hkz1Cy, hkz2Cy, K_max, m] at hcy1 hcy2 hcy3 hcy4 ⊢; omega⟩
  · right
    refine ⟨t, _, _, valsOut, stOut, cPre.trans c4, ht_pc, ht_28, ht_29,
      ht_30.trans (hu3_30.trans (hu2_30.trans hu1_30)), ht_real, ht_view, ht_bdry, ht_const,
      ht_red.mono (by omega),
      fun bound hb1' hb2' => (hspan03 bound hb1' hb2').trans (ht_span bound hb1' hb2'),
      ht_det.trans hdet03, fun v => (ht_lat v).trans (hlat03 v),
      fun j hj => (ht_Dout j hj).trans (hDout03 j hj),
      fun htopT => by have h1 := ht_top htopT; dsimp only at h1; rwa [← hC3_eq],
      fun htopF => w6_approxSVP_of_tail_done hu3_bdry ht_bdry (by omega) hstop
        (by simpa only [Nat.add_sub_cancel_left] using ht_span (pos + s_len) le_rfl hstop) (ht_in htopF),
      ht_sp,
      hfp123.trans ⟨ht_slots, fun off h1 h2 h3 => ht_pres off h1 h2 (by
        rcases h3 with h3 | ⟨h3a, h3b⟩ | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨h3a, by simp only [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl] at h3b ⊢; omega⟩)
        · exact Or.inr (Or.inr h3))⟩,
      by dsimp only [bodyCy, iterCy, tour1, hkz1Cy, hkz2Cy, K_max, m] at hst1 hst2 hst3 hst4 ⊢; omega,
      by dsimp only [bodyCy, iterCy, tour1, hkz1Cy, hkz2Cy, K_max, m] at hcy1 hcy2 hcy3 hcy4 ⊢; omega⟩

/-! ## Section 1: Level 0 (`2 ≤ s ≤ 44`, both `isTop = false` and TOP-shrunk `isTop = true`) -/

/-- Execute `fn_solve_block` from `pcAt 6250` (`sb_local_lll`) for `2 ≤ s_len ≤ 44` (`b_prev = 0`),
handling BOTH `isTop = false` (INNER `W6ApproxSVP`) and `isTop = true` (TOP-shrunk Hermite bound)! -/
theorem w6_sb_from6250_l0_at {maxDim S a b p k n pos s_len sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs52 : s_len ≤ 45) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp6 : sp ≤ 6) (isTop : Bool)
    (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt 6250)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_top : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 2) = if isTop then 1#64 else 0#64)
    (hfr_ret : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b pos)
    (hce : W6CEValid s (w6Heap p k a b) s_len) :
    let heap := w6Heap p k a b
    let C (q : Nat) : ℝ := caC st0 pos q
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + 2) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      (isTop = true →
        ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          (1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len * C s_len) ∧
      (isTop = false → W6ApproxSVP stOut pos s_len) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      W6FramePreserved heap (sp - 1) s t ∧
      stp ≤ w6C_L0 - 16 ∧ cy ≤ w6C_L0 - 16 := by
  intro heap C
  obtain ⟨u1, st1, cy1, vals1, stL, c1, hu1_pc, hu1_28, hu1_29, hu1_30, hu1_real, hu1_view, hu1_bdry, hu1_const,
    hu1_red, hu1_lov, hu1_span, hu1_det, hu1_lat, _, hu1_Dout, hu1_sp, hu1_f0, hu1_f1, hu1_f2, hu1_f3, _, hu1_f8, hu1_fp, hst1, hcy1⟩ :=
    w6_sb_lll_and_dispatch_at hs hkp hp hb0 hb1 hb2 hn hs2 (by omega) hstop hsp1 hsp6 st0 vals s hpc hx28 hx29
      hslot2 hsp_m hfr_pos hfr_s hreal hview hbdry hconst hred0
  rw [if_pos hs52] at hu1_pc
  have hbp0 : (if s_len ≤ 45 then 0 else if s_len ≤ 90 then 45 else if s_len ≤ 114 then 90 else if s_len ≤ 130 then 114 else 130) = 0 := if_pos hs52
  rw [hbp0] at hu1_f3
  let bsqL := caBSq stL pos
  have hbsqL_pos : ∀ j < s_len, 0 < bsqL j := fun j hj => by
    dsimp only [bsqL, caBSq]; rw [dif_pos (by omega)]
    exact div_pos (by exact_mod_cast (hu1_bdry.determinant ⟨pos + j + 1, by omega⟩).1)
      (by exact_mod_cast (hu1_bdry.determinant ⟨pos + j, by omega⟩).1)
  have hlllL : ∀ i < s_len - 1, Real.log (bsqL i) - Real.log (bsqL (i + 1)) ≤ (LN_LLL_NAT : ℝ) / (D24 : ℝ) := fun i hi => by
    have h := (lovasz_to_50_37_and_log hu1_bdry (by omega : 1 ≤ pos + i + 1) (by omega : pos + i + 1 < n)
      (hu1_red.mono (by omega)) (hu1_lov (pos + i + 1) (by omega) (by omega) (by omega))).2
    dsimp only [bsqL, caBSq]; rw [dif_pos (by omega), dif_pos (by omega)]
    simpa only [show pos + i + 1 - 1 = pos + i by omega, show pos + i + 1 + 1 = pos + (i + 1) + 1 by omega,
      show pos + (i + 1) = pos + i + 1 by omega] using h
  have hdrop19 : ∀ a' b' (hab : a' ≤ b') (hb : b' < s_len),
      ((D stL ⟨pos + a' + 1, by omega⟩ : Int) : ℝ) / ((D stL ⟨pos + a', by omega⟩ : Int) : ℝ) ≤
      (2 : ℝ) ^ (if s_len ≤ 52 then 23 else 20 : Nat) * (((D stL ⟨pos + b' + 1, by omega⟩ : Int) : ℝ) / ((D stL ⟨pos + b', by omega⟩ : Int) : ℝ)) := by
    have hd := drop_2p23_of_l0 (by omega : s_len ≤ 52) hbsqL_pos hlllL
    intro a' b' hab hbs
    rw [if_pos (by omega : s_len ≤ 52)]
    have h := hd a' b' hab hbs
    dsimp only [bsqL, caBSq] at h; rw [dif_pos (by omega), dif_pos (by omega)] at h; exact h
  have hEnum : ∀ (s_eff : Nat) (R0 : ℝ) (hse2 : 2 ≤ s_eff) (hse_le : s_eff ≤ s_len),
      ((0 : Nat) ≠ 0 → s_eff = s_len) → 0 < R0 →
      (let CL (q : Nat) : ℝ := caC stL pos q
       (∃ r_best, 1 ≤ r_best ∧ r_best ≤ s_len ∧ (isTop = true → s_eff = r_best) ∧
         (1 - (2 : ℝ) ^ (-47 : Int)) * CL r_best ≤ R0 ∧ R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * CL r_best) ∧
       (∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * CL q)) →
      (isTop = false → (1 - (2 : ℝ) ^ (-61 : Int)) *
        (((D stL ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D stL ⟨pos + s_eff - 1, by omega⟩ : Int) : ℝ)) ≤ R0) →
      ∃ N0 N_dec : Nat → Nat,
        (∀ pass ≤ 7, ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ),
          (∀ y ∈ T, EnumEllipsoid s_eff (caBSq stL pos) (R0 / (8 : ℝ) ^ pass) (caMu stL pos) j y) →
          T.card ≤ if pass = 0 then N0 j else N_dec j) ∧
        (if isTop then w6EnumCyFn s_eff N0 else w6EnumCyFn s_eff N0 + 7 * w6EnumCyFn s_eff N_dec) ≤ w6C_L0_enum7 := by
    intro s_eff R0 hse2 hse_le _ hR0_pos ⟨⟨r_best, _, _, htop_rb, hR0_lo, _⟩, hC_all⟩ hlast
    let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D stL ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
    have hDf_pos : ∀ q ≤ s_eff, 0 < Df q := fun q hq => by
      dsimp only [Df]; rw [dif_pos (by omega)]; exact_mod_cast (hu1_bdry.determinant ⟨pos + q, by omega⟩).1
    have hDf_eq : ∀ u < s_eff, Df (u + 1) / Df u = bsqL u := fun u hu => by
      dsimp only [Df, bsqL, caBSq]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
      simp only [show pos + (u + 1) = pos + u + 1 by omega]
    have hC_df : ∀ q, 1 ≤ q → q ≤ s_eff →
        R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) *
          (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ)) := fun q hq1 hqs => by
      have h := hC_all q hq1 (by omega)
      dsimp only [caC] at h; rw [dif_pos (by omega), gammaBarRatCE180_eq_160 (by omega)] at h
      dsimp only [Df]; rw [dif_pos (by omega), dif_pos (by omega)]; simp only [Nat.add_zero]
      linarith only [h, show (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) *
        (((D stL ⟨pos + q, by omega⟩ : Int) : ℝ) / ((D stL ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (q : ℝ))) =
        (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) *
        (((D stL ⟨pos + q, by omega⟩ : Int) : ℝ) / ((D stL ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) by ring]
    have hlll_df : ∀ i < s_eff - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ) := fun i hi => by
      rw [hDf_eq i (by omega), hDf_eq (i + 1) (by omega)]; simp only [LN_LLL_Q24, Int.cast_natCast]; exact hlllL i (by omega)
    have hcyc_le : (if isTop then w6EnumCyFn s_eff (fun _ => W6_L0_NODE_CAP)
        else w6EnumCyFn s_eff (fun _ => W6_L0_NODE_CAP) + 7 * w6EnumCyFn s_eff (fun _ => W6_L0_NODE_CAP / 32 + 1)) ≤ w6C_L0_enum7 := by
      unfold w6C_L0_enum7
      have h1 := w6EnumCyFn_const_mono (N := W6_L0_NODE_CAP) (by omega : 1 ≤ s_eff) (by omega : s_eff ≤ 45)
      have h2 := w6EnumCyFn_const_mono (N := W6_L0_NODE_CAP / 32 + 1) (by omega : 1 ≤ s_eff) (by omega : s_eff ≤ 45)
      cases isTop
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact enum7_le_aux h1 h2
      · simp only [↓reduceIte]; exact enum1_le_aux h1
    cases htop : isTop with
    | false =>
      have hlast_df : (1 - (2 : ℝ) ^ (-61 : Int)) * (Df s_eff / Df (s_eff - 1)) ≤ R0 := by
        dsimp only [Df]; rw [dif_pos (by omega), dif_pos (by omega)]
        simpa only [show pos + (s_eff - 1) = pos + s_eff - 1 by omega] using hlast htop
      obtain ⟨hyp, hlo, hhi⟩ := inner_build_W6BlockHyp (b_prev := 2) (m_split := 0) hse2 (by omega) hR0_pos hDf_pos
        hC_df hlast_df (fun h => absurd rfl h) (fun _ => hlll_df)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      obtain ⟨c, hc4, hlog⟩ := w6_l0_log_bound hse2 (by omega) hyp hlo hhi
      have hlog' := log_theta_sum_congr hDf_eq hlog
      refine ⟨fun _ => W6_L0_NODE_CAP, fun _ => W6_L0_NODE_CAP / 32 + 1,
        enum_card_all_passes_of_inner (by omega) (fun u hu => hbsqL_pos u (by omega)) hR0_pos (by omega) hc4 (by decide) exp_decay_l0 hlog' (exp_l0Bound_le hse2 (by omega)),
        by simpa only [htop] using hcyc_le⟩
    | true =>
      have hrb : s_eff = r_best := htop_rb htop
      have hR0_lo_df : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ) *
          (Df s_eff / Df 0) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤ R0 := by
        rw [← hrb] at hR0_lo
        dsimp only [caC] at hR0_lo; rw [dif_pos (by omega), gammaBarRatCE180_eq_160 (by omega)] at hR0_lo
        dsimp only [Df]; rw [dif_pos (by omega), dif_pos (by omega)]; simp only [Nat.add_zero]
        linarith only [hR0_lo, show (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ) *
          (((D stL ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D stL ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ))) =
          (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ) *
          (((D stL ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D stL ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ)) by ring]
      obtain ⟨hyp, hlo, hhi⟩ := top_shrunk_l0_W6BlockHyp hse2 (by omega) hR0_pos hDf_pos hR0_lo_df hC_df hlll_df
      obtain ⟨c, hc4, hlog⟩ := w6_l0_log_bound hse2 (by omega) hyp hlo hhi
      have hlog' := log_theta_sum_congr hDf_eq hlog
      refine ⟨fun _ => W6_L0_NODE_CAP, fun _ => W6_L0_NODE_CAP / 32 + 1,
        enum_card_all_passes_of_inner (by omega) (fun u hu => hbsqL_pos u (by omega)) hR0_pos (by omega) hc4 (by decide) exp_decay_l0 hlog' (exp_l0Bound_le hse2 (by omega)),
        by simpa only [htop] using hcyc_le⟩
  have htail := w6_sb_enum_tail_at hs hkp hp hn hs2 (by omega) hstop hsp1 hsp6 (by decide) isTop (fun _ => by omega)
    stL vals1 u1 retPC hu1_pc hu1_28 hu1_29
    ((hu1_fp.1 2 (by simp)).trans hslot2)
    ((hu1_fp.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
    hu1_sp hu1_f0 hu1_f1 (hu1_f2.trans hfr_top) hu1_f3 (hu1_f8.trans hfr_ret) hret_even
    hu1_real hu1_view hu1_bdry hu1_const hu1_red (hu1_fp.ceValid (by omega) hce) hdrop19 w6C_L0_enum7 hEnum
  rcases htail with ⟨_, _, _, _, hne0, _⟩ |
      ⟨t, st2, cy2, valsOut, stOut, c2, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
       ht_red, ht_span, ht_det, ht_lat, ht_Dout, _, ht_top, ht_in, ht_sp, ht_slots, ht_pres, hst2, hcy2⟩
  · exact absurd rfl hne0
  · have hC_eq : caC stL pos s_len = C s_len := by
      dsimp only [C, caC]; rw [dif_pos hstop, dif_pos hstop, hu1_Dout ⟨pos + s_len, by omega⟩ (Or.inr le_rfl), hu1_Dout ⟨pos, by omega⟩ (Or.inl le_rfl)]
    have hLLL := localLLLBudget_le
    refine ⟨t, _, _, valsOut, stOut, c1.trans c2, ht_pc, ht_28, ht_29, ht_30.trans hu1_30,
      ht_real, ht_view, ht_bdry, ht_const, ht_red.mono (by omega),
      fun bound hb1' hb2' => (hu1_span bound hb1' hb2').trans (ht_span bound hb1' hb2'),
      ht_det.trans hu1_det, fun v => (ht_lat v).trans (hu1_lat v),
      fun j hj => (ht_Dout j hj).trans (hu1_Dout j hj),
      fun htopT => by
        have h1 := ht_top htopT; dsimp only at h1; rw [hC_eq] at h1
        have hpow : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ≤
            ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len := by
          simpa only [pow_one] using pow_top_ratio_mono (by omega : 1 ≤ s_len)
        have hC_nn : 0 ≤ C s_len := by
          dsimp only [C, caC]; rw [dif_pos hstop]; have hg := gammaBarRatCE180_pos_real (d := s_len) (by omega) (by omega)
          have hd := div_pos (by exact_mod_cast (hbdry.determinant ⟨pos + s_len, by omega⟩).1 : (0 : ℝ) < ((D st0 ⟨pos + s_len, by omega⟩ : Int) : ℝ))
            (by exact_mod_cast (hbdry.determinant ⟨pos, by omega⟩).1 : (0 : ℝ) < ((D st0 ⟨pos, by omega⟩ : Int) : ℝ))
          exact mul_nonneg (mul_nonneg (by positivity) hg.le) (Real.rpow_nonneg hd.le _)
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hC_nn),
      fun htopF => w6_approxSVP_of_tail_done hu1_bdry ht_bdry (by omega) hstop
        (by simpa only [Nat.add_sub_cancel_left] using ht_span (pos + s_len) le_rfl hstop) (ht_in htopF),
      ht_sp,
      hu1_fp.trans ⟨ht_slots, fun off h1 h2 h3 => ht_pres off h1 h2 (by
        rcases h3 with h3 | ⟨h3a, h3b⟩ | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨h3a, by simp only [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl] at h3b ⊢; omega⟩)
        · exact Or.inr (Or.inr h3))⟩,
      by unfold w6C_L0 W6_C_OVERHEAD; exact l0_done_le hst1 hst2 hLLL,
      by unfold w6C_L0 W6_C_OVERHEAD; exact l0_done_le hcy1 hcy2 hLLL⟩

/-- Level-0 child spec (`sp ≤ 5`, `2 ≤ s_c ≤ 45`, `cBound = fun _ => w6C_L0`). -/
theorem w6_child_l0 {maxDim S a b p k n sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114)
    (hn : n ≤ 1024) (hsp5 : sp ≤ 5) :
    W6ChildSpec cfg maxDim S a b p k n sp 45 (fun _ => w6C_L0) where
  call pos_c s_c hs2 hsMax hstop st0 vals s retPC hpc hx1 hret hx28 hx29 hsl2 hN hsp hpos hs_m htop hreal hview hbdry hconst hred hce := by
    have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
    obtain ⟨u, cPro, hu_pc, hu_28, hu_29, hu_30, hfw, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8⟩ :=
      w6_sb_prologue_at hs hkp hp hs2 (by omega) hsp5 false s retPC hpc hx1 hx28 hx29 hsp hpos hs_m htop
    have hfp0 := w6_prologue_framePreserved hsp5 hsp_lt hfw
    obtain ⟨t, st1, cy1, valsOut, stOut, cBody, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_red, ht_span, ht_det, ht_lat, ht_Dout, _, ht_svp, ht_sp, ht_fp, hst1, hcy1⟩ :=
      w6_sb_from6250_l0_at hs hkp hp hb0 hb1 hb2 hn hs2 hsMax hstop (by omega) (by omega) false
        st0 vals u retPC hu_pc hu_28 hu_29
        ((hfp0.1 2 (by simp)).trans hsl2)
        ((hfp0.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hN)
        hu_sp (by simpa only [Nat.add_sub_cancel] using hu_f0) (by simpa only [Nat.add_sub_cancel] using hu_f1)
        (by simpa only [Nat.add_sub_cancel] using hu_f2) (by simpa only [Nat.add_sub_cancel] using hu_f8) hret
        (hfw.realizes hreal hsp_lt) hview hbdry hconst hred (W6CEValid.mono hsMax (hfp0.ceValid (by decide) hce))
    have hfp := hfp0.trans (by simpa only [Nat.add_sub_cancel] using ht_fp)
    refine ⟨t, _, _, valsOut, stOut, cPro.trans cBody, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
      ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp rfl,
      by simpa only [Nat.add_sub_cancel] using ht_sp, hfp.1, hfp.2,
      by exact add16_le_of_sub16 w6C_L0_ge16 hst1,
      by exact add16_le_of_sub16 w6C_L0_ge16 hcy1⟩

/-! ## Section 2: Level 1 (`2 ≤ s ≤ 90`, `isTop = false`) -/

private theorem w6C_L1_upTo_le {s : Nat} (hs : s ≤ 90) : w6C_L1_upTo s ≤ w6C_L1 := by
  unfold w6C_L1_upTo
  split_ifs with h52
  · exact w6C_L0_le_L1
  · unfold w6C_L1
    have h1 := range'_sum_mono w6C_L1_single 46 (s - 45) 45 (by omega)
    exact add6_mono_1 h1

private theorem w6C_L1_upTo_ge16 (s : Nat) : 16 ≤ w6C_L1_upTo s := by
  unfold w6C_L1_upTo
  split_ifs
  · exact w6C_L0_ge16
  · unfold W6_C_OVERHEAD; exact (by decide : 16 ≤ 1000000).trans (Nat.le_add_left _ _)

theorem w6_sb_from6250_l1_inner_at {maxDim S a b p k n pos s_len sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114) (htIn : cfg.tInner = 25)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs96 : s_len ≤ 90) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt 6250)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_top : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 2) = 0#64)
    (hfr_ret : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b pos)
    (hce : W6CEValid s (w6Heap p k a b) s_len) :
    let heap := w6Heap p k a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + 2) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      W6ApproxSVP stOut pos s_len ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      W6FramePreserved heap (sp - 1) s t ∧
      stp ≤ w6C_L1_upTo s_len - 16 ∧ cy ≤ w6C_L1_upTo s_len - 16 := by
  induction s_len using Nat.strong_induction_on generalizing st0 vals s with
  | ind s_len ih =>
    intro heap
    by_cases hs52 : s_len ≤ 45
    · obtain ⟨t, stp, cy, valsOut, stOut, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h15, h16, h17, h18, h19⟩ :=
        w6_sb_from6250_l0_at hs hkp hp hb0 hb1 hb2 hn hs2 hs52 hstop hsp1 (by omega) false
          st0 vals s retPC hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_ret hret_even
          hreal hview hbdry hconst hred0 hce
      exact ⟨t, stp, cy, valsOut, stOut, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h15 rfl, h16, h17,
        by unfold w6C_L1_upTo; rw [if_pos hs52]; exact h18, by unfold w6C_L1_upTo; rw [if_pos hs52]; exact h19⟩
    · have hs53 : 46 ≤ s_len := by omega
      have hdrop : hkzDropQ24 (s_len - 45) + LN_LLL_NAT + hkzDropQ24 45 ≤ DROP_20_Q24 := by
        have hm := hkzDropQ24_mono (a := s_len - 45) (b := 45) (by omega) (by decide)
        have h1 := drop_l1_inner_le_19; have h2 := drop_19_le_20; omega
      have hEnumCb : ∀ (st3 : Core.State n n) (hb3 : TargetBounds.Boundary st3) (R0 : ℝ) (hR0 : 0 < R0),
          let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
          let C3 (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
            (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))
          (false = true → (1 - (2 : ℝ) ^ (-47 : Int)) * C3 s_len ≤ R0) →
          (∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C3 q) →
          (false = false → (1 - (2 : ℝ) ^ (-61 : Int)) * (Df s_len / Df (s_len - 1)) ≤ R0) →
          let m := s_len - 45
          ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
            ((s_len : Int) * ((gsIterUQ24 s_len 45 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) →
          (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
          (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
          (∀ i < m - 1, ∀ k', 2 ≤ k' → i + k' ≤ m →
            ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
              ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
          (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
            ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
              ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
          (false = false → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) →
          (false = true → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) →
          ∃ N0 N_dec : Nat → Nat,
            (∀ pass ≤ 7, ∀ j ≤ s_len, ∀ T : Finset (Fin (s_len - j) → ℤ),
              (∀ y ∈ T, EnumEllipsoid s_len (caBSq st3 pos) (R0 / (8 : ℝ) ^ pass) (caMu st3 pos) j y) →
              T.card ≤ if pass = 0 then N0 j else N_dec j) ∧
            (if false then w6EnumCyFn s_len N0 else w6EnumCyFn s_len N0 + 7 * w6EnumCyFn s_len N_dec) ≤ w6C_L1_enum7 := by
        intro st3 hb3 R0 hR0 Df C3 _ hC_all hlast m hspU hlo hhi hceL hceH hbd _
        have hDf_pos : ∀ q ≤ s_len, 0 < Df q := fun q hq => by
          dsimp only [Df]; rw [dif_pos (by omega)]; exact_mod_cast (hb3.determinant ⟨pos + q, by omega⟩).1
        have hDf_bsq : ∀ u < s_len, Df (u + 1) / Df u = caBSq st3 pos u := fun u hu => by
          dsimp only [Df, caBSq]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
          simp only [show pos + (u + 1) = pos + u + 1 by omega]
        obtain ⟨hyp, hloR, hhiR⟩ := inner_build_W6BlockHyp (b_prev := 45) (m_split := m) (by omega) (by omega) hR0 hDf_pos
          (fun q hq1 hqs => by
            have h := hC_all q hq1 hqs; dsimp only [C3] at h; rw [gammaBarRatCE180_eq_160 (by omega)] at h; linarith only [h, show (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))) = (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ)) by ring])
          (hlast rfl) (fun _ => ⟨by omega, by omega⟩) (fun h => by omega)
          (fun _ => hspU) (fun _ => hlo) (fun _ => hhi) (fun _ => hceL) (fun _ => hceH) (fun _ => hbd rfl)
        obtain ⟨c, hc13, hlog⟩ := w6_l1_log_bound hs53 hs96 hyp hloR hhiR
        have hlog' := log_theta_sum_congr hDf_bsq hlog
        refine ⟨fun _ => W6_L1_NODE_CAP, fun _ => W6_L1_NODE_CAP / 4096 + 1,
          enum_card_all_passes_of_inner (by omega) (fun u hu => by rw [← hDf_bsq u hu]; exact div_pos (hDf_pos (u + 1) (by omega)) (hDf_pos u (by omega)))
            hR0 (by omega) (by omega : 10 ≤ c) (by decide) exp_decay_l1 hlog' (exp_l1Bound_le hs53 hs96),
          by simp only [Bool.false_eq_true, ↓reduceIte]; unfold w6C_L1_enum7
             have h1 := w6EnumCyFn_const_mono (N := W6_L1_NODE_CAP) (by omega) hs96
             have h2 := w6EnumCyFn_const_mono (N := W6_L1_NODE_CAP / 4096 + 1) (by omega) hs96
             exact enum7_le_aux h1 h2⟩
      have hst := w6_sb_dm2_stage_at (b_prev := 45) false (fun _ => by omega) hs hkp hp hb0 hb1 hb2 htIn hn hs53 (by omega) hstop
        (by rw [if_neg hs52, if_pos hs96]) hsp1 hsp5 (w6_child_l0 hs hkp hp hb0 hb1 hb2 hn hsp5) hdrop
        st0 vals s retPC hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_ret hret_even
        hreal hview hbdry hconst hred0 hce w6C_L1_enum7 hEnumCb
      have hbody_le : (localLLLBudget + 300) + (25 * (((List.range (s_len - 1)).map fun i => w6C_L0 + localLLLBudget + 100).sum + 50) + 20) +
          (30 * ((s_len - 45) * 45) + 1) * (((List.range' 2 (s_len - 45 - 1)).map fun _ => w6C_L0).sum +
            ((List.range' 2 (45 - 1)).map fun _ => w6C_L0).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) +
          W6_C_PREP + 200 ≤ w6C_L1_single s_len := by
        have hLLL := localLLLBudget_le
        rw [list_sum_const_map, List.length_range, list_sum_const_map, List.length_range', list_sum_const_map, List.length_range']
        simp only [show 45 - 1 = 44 from rfl]
        unfold w6C_L1_single W6_C_OVERHEAD; dsimp only
        have hpre := pre_tour_le (C := w6C_L0) (by omega : 2 ≤ s_len)
        have hdm : (30 * ((s_len - 45) * 45) + 1) * ((s_len - 45 - 1) * w6C_L0 + 44 * w6C_L0 + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) ≤
            (30 * ((s_len - 45) * 45) + 1) * ((s_len - 2) * w6C_L0 + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 1000000) := by
          apply Nat.mul_le_mul_left
          exact dm_inner_le (by rw [← Nat.add_mul]; congr 1; omega)
        exact body_add_le hLLL hpre hdm
      rcases hst with ⟨u, st1, cy1, s_eff, vals3, st3, hse2, hse_lt, c1, hu_pc, hu_28, hu_29, hu_30, hu_real, hu_view, hu_bdry, hu_const,
          hu_red, hu_span, hu_det, hu_lat, hu_Dout, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8, hu_fp, _, hu_in, hst1, hcy1⟩ |
          ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
           ht_red, ht_span, ht_det, ht_lat, ht_Dout, _, ht_svp, ht_sp, ht_fp, hst1, hcy1⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hst1 hcy1
        obtain ⟨t, st2, cy2, valsOut, stOut, c2, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
          ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp, ht_sp, ht_fp, hst2, hcy2⟩ :=
          ih s_eff hse_lt hse2 (by omega) (by omega) st3 vals3 u hu_pc hu_28 hu_29
            ((hu_fp.1 2 (by simp)).trans hslot2)
            ((hu_fp.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
            hu_sp hu_f0 hu_f1 (by simpa only [Bool.false_eq_true, ↓reduceIte] using hu_f2) hu_f8 hu_real hu_view hu_bdry hu_const (hu_red.mono (by omega))
            (W6CEValid.mono (by omega) (hu_fp.ceValid (by omega) hce))
        have hcyc_add : w6C_L1_single s_len + (w6C_L1_upTo s_eff - 16) ≤ w6C_L1_upTo s_len - 16 := by
          unfold w6C_L1_upTo; rw [if_neg hs52]
          split_ifs with hse52
          · have hmem : w6C_L1_single s_len ≤ ((List.range' 46 (s_len - 45)).map w6C_L1_single).sum := by
              have hsp := range'_sum_split w6C_L1_single 46 s_len hs53
              rw [show s_len + 1 - 46 = s_len - 45 by omega] at hsp; exact hsp ▸ Nat.le_add_left _ _
            unfold w6C_L0 W6_C_OVERHEAD; exact l1_cyc_add_l0 (le_max_right _ _) hmem
          · have hsum := range'_sum_add_le w6C_L1_single (a := 46) (by omega : 46 ≤ s_eff) hse_lt
            rw [show s_eff - 46 + 1 = s_eff - 45 by omega, show s_len - 46 + 1 = s_len - 45 by omega] at hsum
            unfold W6_C_OVERHEAD; exact l1_cyc_add_rec hsum
        refine ⟨t, _, _, valsOut, stOut, c1.trans c2, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
          ht_real, ht_view, ht_bdry, ht_const, ht_red,
          fun bound hb1' hb2' => (hu_span bound hb1' hb2').trans (ht_span bound (by omega) hb2'),
          ht_det.trans hu_det, fun v => (ht_lat v).trans (hu_lat v),
          fun j hj => (ht_Dout j (by rcases hj with hj | hj <;> omega)).trans (hu_Dout j hj),
          w6_inner_shrink_approxSVP hu_bdry ht_bdry hse2 hse_lt hstop
            (by simpa only [Nat.add_sub_cancel_left] using ht_span (pos + s_eff) le_rfl (by omega))
            ht_Dout ht_svp (hu_in rfl),
          ht_sp, hu_fp.trans ht_fp, st_cy_rec_le hst1 hbody_le hst2 hcyc_add, st_cy_rec_le hcy1 hbody_le hcy2 hcyc_add⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hst1 hcy1
        have hdone_le : w6C_L1_single s_len + w6C_L1_enum7 + W6_C_EUCLID + 30000 ≤ w6C_L1_upTo s_len - 16 := by
          unfold w6C_L1_upTo; rw [if_neg hs52]
          have hmem : w6C_L1_single s_len ≤ ((List.range' 46 (s_len - 45)).map w6C_L1_single).sum := by
            have hsp := range'_sum_split w6C_L1_single 46 s_len hs53
            rw [show s_len + 1 - 46 = s_len - 45 by omega] at hsp; exact hsp ▸ Nat.le_add_left _ _
          unfold W6_C_OVERHEAD; exact l1_done_le (le_max_left _ _) hmem
        refine ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
          ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp rfl, ht_sp, ht_fp,
          st_cy_done_le hst1 hbody_le hdone_le, st_cy_done_le hcy1 hbody_le hdone_le⟩

/-- Level-1 child spec (`sp ≤ 4`, `2 ≤ s_c ≤ 90`, `cBound = w6C_L1_upTo`). -/
theorem w6_child_l1 {maxDim S a b p k n sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114) (htIn : cfg.tInner = 25)
    (hn : n ≤ 1024) (hsp4 : sp ≤ 4) :
    W6ChildSpec cfg maxDim S a b p k n sp 90 w6C_L1_upTo where
  call pos_c s_c hs2 hsMax hstop st0 vals s retPC hpc hx1 hret hx28 hx29 hsl2 hN hsp hpos hs_m htop hreal hview hbdry hconst hred hce := by
    have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
    obtain ⟨u, cPro, hu_pc, hu_28, hu_29, hu_30, hfw, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8⟩ :=
      w6_sb_prologue_at hs hkp hp hs2 (by omega) (by omega) false s retPC hpc hx1 hx28 hx29 hsp hpos hs_m htop
    have hfp0 := w6_prologue_framePreserved (by omega) hsp_lt hfw
    obtain ⟨t, st1, cy1, valsOut, stOut, cBody, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp, ht_sp, ht_fp, hst1, hcy1⟩ :=
      w6_sb_from6250_l1_inner_at hs hkp hp hb0 hb1 hb2 htIn hn hs2 hsMax hstop (by omega) (by omega)
        st0 vals u retPC hu_pc hu_28 hu_29
        ((hfp0.1 2 (by simp)).trans hsl2)
        ((hfp0.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hN)
        hu_sp (by simpa only [Nat.add_sub_cancel] using hu_f0) (by simpa only [Nat.add_sub_cancel] using hu_f1)
        (by simpa only [Nat.add_sub_cancel, Bool.false_eq_true, ↓reduceIte] using hu_f2) (by simpa only [Nat.add_sub_cancel] using hu_f8) hret
        (hfw.realizes hreal hsp_lt) hview hbdry hconst hred (W6CEValid.mono hsMax (hfp0.ceValid (by decide) hce))
    have hfp := hfp0.trans (by simpa only [Nat.add_sub_cancel] using ht_fp)
    have hge16 := w6C_L1_upTo_ge16 s_c
    refine ⟨t, _, _, valsOut, stOut, cPro.trans cBody, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
      ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp,
      by simpa only [Nat.add_sub_cancel] using ht_sp, hfp.1, hfp.2,
      add16_le_of_sub16 hge16 hst1, add16_le_of_sub16 hge16 hcy1⟩

/-! ## Section 3: Level 2 (`2 ≤ s ≤ 114`, `isTop = false`) -/

private theorem w6C_InnerL2_ge16 {s : Nat} (hs : s ≤ 114) : 16 ≤ w6C_InnerL2 s :=
  w6C_L0_ge16.trans (w6C_InnerL2_mono (Nat.zero_le s) hs)

theorem w6_sb_from6250_l2_inner_at {maxDim S a b p k n pos s_len sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114) (htIn : cfg.tInner = 25)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs118 : s_len ≤ 114) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp4 : sp ≤ 4)
    (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt 6250)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_top : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 2) = 0#64)
    (hfr_ret : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b pos)
    (hce : W6CEValid s (w6Heap p k a b) s_len) :
    let heap := w6Heap p k a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + 2) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      W6ApproxSVP stOut pos s_len ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      W6FramePreserved heap (sp - 1) s t ∧
      stp ≤ w6C_InnerL2 s_len - 16 ∧ cy ≤ w6C_InnerL2 s_len - 16 := by
  induction s_len using Nat.strong_induction_on generalizing st0 vals s with
  | ind s_len ih =>
    intro heap
    by_cases hs96 : s_len ≤ 90
    · obtain ⟨t, stp, cy, valsOut, stOut, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ :=
        w6_sb_from6250_l1_inner_at hs hkp hp hb0 hb1 hb2 htIn hn hs2 hs96 hstop hsp1 (by omega)
          st0 vals s retPC hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_ret hret_even
          hreal hview hbdry hconst hred0 hce
      have hle : w6C_L1_upTo s_len ≤ w6C_InnerL2 s_len := by
        unfold w6C_InnerL2
        split_ifs with h52
        · unfold w6C_L1_upTo; rw [if_pos h52]
        · exact w6C_L1_upTo_le hs96
      exact ⟨t, stp, cy, valsOut, stOut, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
        sub16_mono_le h17 hle, sub16_mono_le h18 hle⟩
    · have hs97 : 91 ≤ s_len := by omega
      have hdrop : hkzDropQ24 (s_len - 90) + LN_LLL_NAT + hkzDropQ24 90 ≤ DROP_20_Q24 := by
        have hm := hkzDropQ24_mono (a := s_len - 90) (b := 24) (by omega) (by decide)
        have h1 := drop_l2_inner_le_19; have h2 := drop_19_le_20; omega
      have hEnumCb : ∀ (st3 : Core.State n n) (hb3 : TargetBounds.Boundary st3) (R0 : ℝ) (hR0 : 0 < R0),
          let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
          let C3 (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
            (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))
          (false = true → (1 - (2 : ℝ) ^ (-47 : Int)) * C3 s_len ≤ R0) →
          (∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C3 q) →
          (false = false → (1 - (2 : ℝ) ^ (-61 : Int)) * (Df s_len / Df (s_len - 1)) ≤ R0) →
          let m := s_len - 90
          ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
            ((s_len : Int) * ((gsIterUQ24 s_len 90 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) →
          (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
          (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
          (∀ i < m - 1, ∀ k', 2 ≤ k' → i + k' ≤ m →
            ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
              ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
          (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
            ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
              ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
          (false = false → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) →
          (false = true → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) →
          ∃ N0 N_dec : Nat → Nat,
            (∀ pass ≤ 7, ∀ j ≤ s_len, ∀ T : Finset (Fin (s_len - j) → ℤ),
              (∀ y ∈ T, EnumEllipsoid s_len (caBSq st3 pos) (R0 / (8 : ℝ) ^ pass) (caMu st3 pos) j y) →
              T.card ≤ if pass = 0 then N0 j else N_dec j) ∧
            (if false then w6EnumCyFn s_len N0 else w6EnumCyFn s_len N0 + 7 * w6EnumCyFn s_len N_dec) ≤ w6C_L2_enum7 s_len := by
        intro st3 hb3 R0 hR0 Df C3 _ hC_all hlast m hspU hlo hhi hceL hceH hbd _
        have hDf_pos : ∀ q ≤ s_len, 0 < Df q := fun q hq => by
          dsimp only [Df]; rw [dif_pos (by omega)]; exact_mod_cast (hb3.determinant ⟨pos + q, by omega⟩).1
        have hDf_bsq : ∀ u < s_len, Df (u + 1) / Df u = caBSq st3 pos u := fun u hu => by
          dsimp only [Df, caBSq]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
          simp only [show pos + (u + 1) = pos + u + 1 by omega]
        obtain ⟨hyp, hloR, hhiR⟩ := inner_build_W6BlockHyp (b_prev := 90) (m_split := m) (by omega) (by omega) hR0 hDf_pos
          (fun q hq1 hqs => by
            have h := hC_all q hq1 hqs; dsimp only [C3] at h; rw [gammaBarRatCE180_eq_160 (by omega)] at h; linarith only [h, show (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))) = (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ)) by ring])
          (hlast rfl) (fun _ => ⟨by omega, by omega⟩) (fun h => by omega)
          (fun _ => hspU) (fun _ => hlo) (fun _ => hhi) (fun _ => hceL) (fun _ => hceH) (fun _ => hbd rfl)
        obtain ⟨caps, hdw, hcy_le⟩ := w6_l2_dw5_bound hs97 hs118 hyp hloR hhiR
        have hdw' := hdw.congr hDf_bsq
        refine ⟨caps.toFn, (caps.div 1000000).toFn,
          enum_card_all_passes_of_dw5_inner (by omega) (fun u hu => by rw [← hDf_bsq u hu]; exact div_pos (hDf_pos (u + 1) (by omega)) (hDf_pos u (by omega)))
            hR0 (by decide) (by decide) exp_decay_l2 hdw',
          by simp only [Bool.false_eq_true, ↓reduceIte]; unfold w6C_L2_enum7; exact hcy_le⟩
      have hst := w6_sb_dm2_stage_at (b_prev := 90) false (fun _ => by omega) hs hkp hp hb0 hb1 hb2 htIn hn (by omega) (by omega) hstop
        (by rw [if_neg (by omega), if_neg hs96, if_pos hs118]) hsp1 (by omega)
        (w6_child_l1 hs hkp hp hb0 hb1 hb2 htIn hn hsp4) hdrop
        st0 vals s retPC hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_ret hret_even
        hreal hview hbdry hconst hred0 hce (w6C_L2_enum7 s_len) hEnumCb
      have hbody_le : (localLLLBudget + 300) +
          (25 * (((List.range (s_len - 1)).map fun i => w6C_L1_upTo (min 90 (s_len - i)) + localLLLBudget + 100).sum + 50) + 20) +
          (30 * ((s_len - 90) * 90) + 1) * (((List.range' 2 (s_len - 90 - 1)).map w6C_L1_upTo).sum +
            ((List.range' 2 (90 - 1)).map w6C_L1_upTo).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) +
          W6_C_PREP + 200 ≤ w6C_L2_single s_len - 900000 := by
        have hLLL := localLLLBudget_le
        have hpre1 : ((List.range (s_len - 1)).map fun i => w6C_L1_upTo (min 90 (s_len - i)) + localLLLBudget + 100).sum + 50 ≤
            ((List.range (s_len - 1)).map fun i => w6C_L1_upTo (min 90 (s_len - i)) + W6_C_LOCAL_LLL + W6_C_OVERHEAD).sum :=
          list_map_sum_le_sub (List.range (s_len - 1)) _ _ 50 (by intro h; have := congrArg List.length h; simp at this; omega)
            (fun _ _ => by unfold W6_C_OVERHEAD; exact pre_elem_le hLLL)
        have hpre25 := Nat.mul_le_mul_left 25 hpre1
        have hdm_le : (30 * ((s_len - 90) * 90) + 1) * (((List.range' 2 (s_len - 90 - 1)).map w6C_L1_upTo).sum +
            ((List.range' 2 (90 - 1)).map w6C_L1_upTo).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) ≤
            (30 * ((s_len - 90) * 90) + 1) * (((List.range' 2 (s_len - 90 - 1)).map w6C_L1_upTo).sum +
              w6HKZ2_L2 + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + W6_C_OVERHEAD) := by
          apply Nat.mul_le_mul_left; simp only [show 90 - 1 = 89 from rfl]; unfold w6HKZ2_L2 W6_C_OVERHEAD; exact dm_top_le
        unfold w6C_L2_single W6_C_OVERHEAD at hpre25 hdm_le ⊢; dsimp only at hpre25 hdm_le ⊢
        exact body_top_add_le hLLL hpre25 hdm_le
      have hrec := w6C_L2_rec hs97 hs118
      rcases hst with ⟨u, st1, cy1, s_eff, vals3, st3, hse2, hse_lt, c1, hu_pc, hu_28, hu_29, hu_30, hu_real, hu_view, hu_bdry, hu_const,
          hu_red, hu_span, hu_det, hu_lat, hu_Dout, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8, hu_fp, _, hu_in, hst1, hcy1⟩ |
          ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
           ht_red, ht_span, ht_det, ht_lat, ht_Dout, _, ht_svp, ht_sp, ht_fp, hst1, hcy1⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hst1 hcy1
        obtain ⟨t, st2, cy2, valsOut, stOut, c2, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
          ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp, ht_sp, ht_fp, hst2, hcy2⟩ :=
          ih s_eff hse_lt hse2 (by omega) (by omega) st3 vals3 u hu_pc hu_28 hu_29
            ((hu_fp.1 2 (by simp)).trans hslot2)
            ((hu_fp.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
            hu_sp hu_f0 hu_f1 (by simpa only [Bool.false_eq_true, ↓reduceIte] using hu_f2) hu_f8 hu_real hu_view hu_bdry hu_const (hu_red.mono (by omega))
            (W6CEValid.mono (by omega) (hu_fp.ceValid (by omega) hce))
        have hse_le : w6C_InnerL2 s_eff ≤ w6C_InnerL2 (s_len - 1) := w6C_InnerL2_mono (by omega) (by omega)
        have hge16 : 16 ≤ w6C_InnerL2 s_eff := w6C_InnerL2_ge16 (by omega)
        refine ⟨t, _, _, valsOut, stOut, c1.trans c2, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
          ht_real, ht_view, ht_bdry, ht_const, ht_red,
          fun bound hb1' hb2' => (hu_span bound hb1' hb2').trans (ht_span bound (by omega) hb2'),
          ht_det.trans hu_det, fun v => (ht_lat v).trans (hu_lat v),
          fun j hj => (ht_Dout j (by rcases hj with hj | hj <;> omega)).trans (hu_Dout j hj),
          w6_inner_shrink_approxSVP hu_bdry ht_bdry hse2 hse_lt hstop
            (by simpa only [Nat.add_sub_cancel_left] using ht_span (pos + s_eff) le_rfl (by omega))
            ht_Dout ht_svp (hu_in rfl),
          ht_sp, hu_fp.trans ht_fp,
          by unfold W6_C_OVERHEAD at hrec; exact top_rec_shrink_le hst1 hbody_le hst2 hse_le hge16 hrec,
          by unfold W6_C_OVERHEAD at hrec; exact top_rec_shrink_le hcy1 hbody_le hcy2 hse_le hge16 hrec⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hst1 hcy1
        refine ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
          ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp rfl, ht_sp, ht_fp,
          by unfold W6_C_OVERHEAD at hrec; exact top_rec_done_le hst1 hbody_le hrec,
          by unfold W6_C_OVERHEAD at hrec; exact top_rec_done_le hcy1 hbody_le hrec⟩

/-- Level-2 child spec (`sp ≤ 3`, `2 ≤ s_c ≤ 114`, `cBound = w6C_InnerL2`). -/
theorem w6_child_l2 {maxDim S a b p k n sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114) (htIn : cfg.tInner = 25)
    (hn : n ≤ 1024) (hsp3 : sp ≤ 3) :
    W6ChildSpec cfg maxDim S a b p k n sp 114 w6C_InnerL2 where
  call pos_c s_c hs2 hsMax hstop st0 vals s retPC hpc hx1 hret hx28 hx29 hsl2 hN hsp hpos hs_m htop hreal hview hbdry hconst hred hce := by
    have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
    obtain ⟨u, cPro, hu_pc, hu_28, hu_29, hu_30, hfw, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8⟩ :=
      w6_sb_prologue_at hs hkp hp hs2 (by omega) (by omega) false s retPC hpc hx1 hx28 hx29 hsp hpos hs_m htop
    have hfp0 := w6_prologue_framePreserved (by omega) hsp_lt hfw
    obtain ⟨t, st1, cy1, valsOut, stOut, cBody, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp, ht_sp, ht_fp, hst1, hcy1⟩ :=
      w6_sb_from6250_l2_inner_at hs hkp hp hb0 hb1 hb2 htIn hn hs2 hsMax hstop (by omega) (by omega)
        st0 vals u retPC hu_pc hu_28 hu_29
        ((hfp0.1 2 (by simp)).trans hsl2)
        ((hfp0.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hN)
        hu_sp (by simpa only [Nat.add_sub_cancel] using hu_f0) (by simpa only [Nat.add_sub_cancel] using hu_f1)
        (by simpa only [Nat.add_sub_cancel, Bool.false_eq_true, ↓reduceIte] using hu_f2) (by simpa only [Nat.add_sub_cancel] using hu_f8) hret
        (hfw.realizes hreal hsp_lt) hview hbdry hconst hred (W6CEValid.mono hsMax (hfp0.ceValid (by decide) hce))
    have hfp := hfp0.trans (by simpa only [Nat.add_sub_cancel] using ht_fp)
    have hge16 : 16 ≤ w6C_InnerL2 s_c := w6C_InnerL2_ge16 hsMax
    refine ⟨t, _, _, valsOut, stOut, cPro.trans cBody, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
      ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp,
      by simpa only [Nat.add_sub_cancel] using ht_sp, hfp.1, hfp.2,
      add16_le_of_sub16 hge16 hst1, add16_le_of_sub16 hge16 hcy1⟩

/-! ## Section 3b: Level 3 (`2 ≤ s ≤ 130`, `isTop = false`) -/

private theorem w6C_Inner_ge16 {s : Nat} (hs : s ≤ 130) : 16 ≤ w6C_Inner s :=
  w6C_L0_ge16.trans (w6C_Inner_mono (Nat.zero_le s) hs)

theorem w6_sb_from6250_l3_inner_at {maxDim S a b p k n pos s_len sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114) (htIn : cfg.tInner = 25)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs130 : s_len ≤ 130) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp3 : sp ≤ 3)
    (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt 6250)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_top : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 2) = 0#64)
    (hfr_ret : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b pos)
    (hce : W6CEValid s (w6Heap p k a b) s_len) :
    let heap := w6Heap p k a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + 2) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      W6ApproxSVP stOut pos s_len ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      W6FramePreserved heap (sp - 1) s t ∧
      stp ≤ w6C_Inner s_len - 16 ∧ cy ≤ w6C_Inner s_len - 16 := by
  induction s_len using Nat.strong_induction_on generalizing st0 vals s with
  | ind s_len ih =>
    intro heap
    by_cases hs118 : s_len ≤ 114
    · obtain ⟨t, stp, cy, valsOut, stOut, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ :=
        w6_sb_from6250_l2_inner_at hs hkp hp hb0 hb1 hb2 htIn hn hs2 hs118 hstop hsp1 (by omega)
          st0 vals s retPC hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_ret hret_even
          hreal hview hbdry hconst hred0 hce
      rw [w6C_InnerL2_eq hs118] at h17 h18
      exact ⟨t, stp, cy, valsOut, stOut, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
    · have hs119 : 115 ≤ s_len := by omega
      have hdrop : hkzDropQ24 (s_len - 114) + LN_LLL_NAT + hkzDropQ24 114 ≤ DROP_20_Q24 := by
        have hm := hkzDropQ24_mono (a := s_len - 114) (b := 16) (by omega) (by decide)
        have h1 := drop_l3_inner_le_20; omega
      have hEnumCb : ∀ (st3 : Core.State n n) (hb3 : TargetBounds.Boundary st3) (R0 : ℝ) (hR0 : 0 < R0),
          let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
          let C3 (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
            (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))
          (false = true → (1 - (2 : ℝ) ^ (-47 : Int)) * C3 s_len ≤ R0) →
          (∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C3 q) →
          (false = false → (1 - (2 : ℝ) ^ (-61 : Int)) * (Df s_len / Df (s_len - 1)) ≤ R0) →
          let m := s_len - 114
          ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
            ((s_len : Int) * ((gsIterUQ24 s_len 114 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) →
          (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
          (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
          (∀ i < m - 1, ∀ k', 2 ≤ k' → i + k' ≤ m →
            ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
              ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
          (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
            ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
              ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
          (false = false → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) →
          (false = true → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) →
          ∃ N0 N_dec : Nat → Nat,
            (∀ pass ≤ 7, ∀ j ≤ s_len, ∀ T : Finset (Fin (s_len - j) → ℤ),
              (∀ y ∈ T, EnumEllipsoid s_len (caBSq st3 pos) (R0 / (8 : ℝ) ^ pass) (caMu st3 pos) j y) →
              T.card ≤ if pass = 0 then N0 j else N_dec j) ∧
            (if false then w6EnumCyFn s_len N0 else w6EnumCyFn s_len N0 + 7 * w6EnumCyFn s_len N_dec) ≤ w6C_L3_enum7 s_len := by
        intro st3 hb3 R0 hR0 Df C3 _ hC_all hlast m hspU hlo hhi hceL hceH hbd _
        have hDf_pos : ∀ q ≤ s_len, 0 < Df q := fun q hq => by
          dsimp only [Df]; rw [dif_pos (by omega)]; exact_mod_cast (hb3.determinant ⟨pos + q, by omega⟩).1
        have hDf_bsq : ∀ u < s_len, Df (u + 1) / Df u = caBSq st3 pos u := fun u hu => by
          dsimp only [Df, caBSq]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
          simp only [show pos + (u + 1) = pos + u + 1 by omega]
        obtain ⟨hyp, hloR, hhiR⟩ := inner_build_W6BlockHyp (b_prev := 114) (m_split := m) (by omega) (by omega) hR0 hDf_pos
          (fun q hq1 hqs => by
            have h := hC_all q hq1 hqs; dsimp only [C3] at h; rw [gammaBarRatCE180_eq_160 (by omega)] at h; linarith only [h, show (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))) = (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ)) by ring])
          (hlast rfl) (fun _ => ⟨by omega, by omega⟩) (fun h => by omega)
          (fun _ => hspU) (fun _ => hlo) (fun _ => hhi) (fun _ => hceL) (fun _ => hceH) (fun _ => hbd rfl)
        obtain ⟨caps, hdw, hcy_le⟩ := w6_l3_dw5_bound hs119 hs130 hyp hloR hhiR
        have hdw' := hdw.congr hDf_bsq
        refine ⟨caps.toFn, (caps.div 1000000).toFn,
          enum_card_all_passes_of_dw5_inner hs130 (fun u hu => by rw [← hDf_bsq u hu]; exact div_pos (hDf_pos (u + 1) (by omega)) (hDf_pos u (by omega)))
            hR0 (by decide) (by decide) exp_decay_l2 hdw',
          by simp only [Bool.false_eq_true, ↓reduceIte]; unfold w6C_L3_enum7; exact hcy_le⟩
      have hst := w6_sb_dm2_stage_at (b_prev := 114) false (fun _ => hs130) hs hkp hp hb0 hb1 hb2 htIn hn (by omega) (by omega) hstop
        (by rw [if_neg (by omega), if_neg (by omega), if_neg hs118, if_pos hs130]) hsp1 (by omega)
        (w6_child_l2 hs hkp hp hb0 hb1 hb2 htIn hn hsp3) hdrop
        st0 vals s retPC hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_ret hret_even
        hreal hview hbdry hconst hred0 hce (w6C_L3_enum7 s_len) hEnumCb
      have hbody_le : (localLLLBudget + 300) +
          (25 * (((List.range (s_len - 1)).map fun i => w6C_InnerL2 (min 114 (s_len - i)) + localLLLBudget + 100).sum + 50) + 20) +
          (30 * ((s_len - 114) * 114) + 1) * (((List.range' 2 (s_len - 114 - 1)).map w6C_InnerL2).sum +
            ((List.range' 2 (114 - 1)).map w6C_InnerL2).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) +
          W6_C_PREP + 200 ≤ w6C_L3_single s_len - 900000 := by
        have hLLL := localLLLBudget_le
        have hpre1 : ((List.range (s_len - 1)).map fun i => w6C_InnerL2 (min 114 (s_len - i)) + localLLLBudget + 100).sum + 50 ≤
            ((List.range (s_len - 1)).map fun i => w6C_InnerL2 (min 114 (s_len - i)) + W6_C_LOCAL_LLL + W6_C_OVERHEAD).sum :=
          list_map_sum_le_sub (List.range (s_len - 1)) _ _ 50 (by intro h; have := congrArg List.length h; simp at this; omega)
            (fun _ _ => by unfold W6_C_OVERHEAD; exact pre_elem_le hLLL)
        have hpre25 := Nat.mul_le_mul_left 25 hpre1
        have hdm_le : (30 * ((s_len - 114) * 114) + 1) * (((List.range' 2 (s_len - 114 - 1)).map w6C_InnerL2).sum +
            ((List.range' 2 (114 - 1)).map w6C_InnerL2).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) ≤
            (30 * ((s_len - 114) * 114) + 1) * (((List.range' 2 (s_len - 114 - 1)).map w6C_InnerL2).sum +
              w6HKZ2_L3 + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + W6_C_OVERHEAD) := by
          apply Nat.mul_le_mul_left; simp only [show 114 - 1 = 113 from rfl]; unfold w6HKZ2_L3 W6_C_OVERHEAD; exact dm_top_le
        unfold w6C_L3_single W6_C_OVERHEAD at hpre25 hdm_le ⊢; dsimp only at hpre25 hdm_le ⊢
        exact body_top_add_le hLLL hpre25 hdm_le
      have hrec := w6C_L3_rec hs119 hs130
      rcases hst with ⟨u, st1, cy1, s_eff, vals3, st3, hse2, hse_lt, c1, hu_pc, hu_28, hu_29, hu_30, hu_real, hu_view, hu_bdry, hu_const,
          hu_red, hu_span, hu_det, hu_lat, hu_Dout, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8, hu_fp, _, hu_in, hst1, hcy1⟩ |
          ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
           ht_red, ht_span, ht_det, ht_lat, ht_Dout, _, ht_svp, ht_sp, ht_fp, hst1, hcy1⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hst1 hcy1
        obtain ⟨t, st2, cy2, valsOut, stOut, c2, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
          ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp, ht_sp, ht_fp, hst2, hcy2⟩ :=
          ih s_eff hse_lt hse2 (by omega) (by omega) st3 vals3 u hu_pc hu_28 hu_29
            ((hu_fp.1 2 (by simp)).trans hslot2)
            ((hu_fp.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
            hu_sp hu_f0 hu_f1 (by simpa only [Bool.false_eq_true, ↓reduceIte] using hu_f2) hu_f8 hu_real hu_view hu_bdry hu_const (hu_red.mono (by omega))
            (W6CEValid.mono (by omega) (hu_fp.ceValid (by omega) hce))
        have hse_le : w6C_Inner s_eff ≤ w6C_Inner (s_len - 1) := w6C_Inner_mono (by omega) (by omega)
        have hge16 : 16 ≤ w6C_Inner s_eff := w6C_Inner_ge16 (by omega)
        refine ⟨t, _, _, valsOut, stOut, c1.trans c2, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
          ht_real, ht_view, ht_bdry, ht_const, ht_red,
          fun bound hb1' hb2' => (hu_span bound hb1' hb2').trans (ht_span bound (by omega) hb2'),
          ht_det.trans hu_det, fun v => (ht_lat v).trans (hu_lat v),
          fun j hj => (ht_Dout j (by rcases hj with hj | hj <;> omega)).trans (hu_Dout j hj),
          w6_inner_shrink_approxSVP hu_bdry ht_bdry hse2 hse_lt hstop
            (by simpa only [Nat.add_sub_cancel_left] using ht_span (pos + s_eff) le_rfl (by omega))
            ht_Dout ht_svp (hu_in rfl),
          ht_sp, hu_fp.trans ht_fp,
          by unfold W6_C_OVERHEAD at hrec; exact top_rec_shrink_le hst1 hbody_le hst2 hse_le hge16 hrec,
          by unfold W6_C_OVERHEAD at hrec; exact top_rec_shrink_le hcy1 hbody_le hcy2 hse_le hge16 hrec⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hst1 hcy1
        refine ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
          ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp rfl, ht_sp, ht_fp,
          by unfold W6_C_OVERHEAD at hrec; exact top_rec_done_le hst1 hbody_le hrec,
          by unfold W6_C_OVERHEAD at hrec; exact top_rec_done_le hcy1 hbody_le hrec⟩

/-- Level-3 child spec (`sp ≤ 2`, `2 ≤ s_c ≤ 130`, `cBound = w6C_Inner`). -/
theorem w6_child_l3 {maxDim S a b p k n sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114) (htIn : cfg.tInner = 25)
    (hn : n ≤ 1024) (hsp2 : sp ≤ 2) :
    W6ChildSpec cfg maxDim S a b p k n sp 130 w6C_Inner where
  call pos_c s_c hs2 hsMax hstop st0 vals s retPC hpc hx1 hret hx28 hx29 hsl2 hN hsp hpos hs_m htop hreal hview hbdry hconst hred hce := by
    have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
    obtain ⟨u, cPro, hu_pc, hu_28, hu_29, hu_30, hfw, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8⟩ :=
      w6_sb_prologue_at hs hkp hp hs2 (by omega) (by omega) false s retPC hpc hx1 hx28 hx29 hsp hpos hs_m htop
    have hfp0 := w6_prologue_framePreserved (by omega) hsp_lt hfw
    obtain ⟨t, st1, cy1, valsOut, stOut, cBody, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp, ht_sp, ht_fp, hst1, hcy1⟩ :=
      w6_sb_from6250_l3_inner_at hs hkp hp hb0 hb1 hb2 htIn hn hs2 hsMax hstop (by omega) (by omega)
        st0 vals u retPC hu_pc hu_28 hu_29
        ((hfp0.1 2 (by simp)).trans hsl2)
        ((hfp0.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hN)
        hu_sp (by simpa only [Nat.add_sub_cancel] using hu_f0) (by simpa only [Nat.add_sub_cancel] using hu_f1)
        (by simpa only [Nat.add_sub_cancel, Bool.false_eq_true, ↓reduceIte] using hu_f2) (by simpa only [Nat.add_sub_cancel] using hu_f8) hret
        (hfw.realizes hreal hsp_lt) hview hbdry hconst hred (W6CEValid.mono hsMax (hfp0.ceValid (by decide) hce))
    have hfp := hfp0.trans (by simpa only [Nat.add_sub_cancel] using ht_fp)
    have hge16 : 16 ≤ w6C_Inner s_c := w6C_Inner_ge16 hsMax
    refine ⟨t, _, _, valsOut, stOut, cPro.trans cBody, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
      ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp,
      by simpa only [Nat.add_sub_cancel] using ht_sp, hfp.1, hfp.2,
      add16_le_of_sub16 hge16 hst1, add16_le_of_sub16 hge16 hcy1⟩

/-! ## Section 4: TOP Level (`2 ≤ s ≤ 170`, `isTop = true`, 5 regimes) & Master `w6_solve_block_top_at` -/

private def w6C_TOP_ind (s : Nat) : Nat :=
  if s ≤ 45 then w6C_L0
  else if s ≤ 90 then ((List.range' 46 (s - 45)).map w6C_L1_single).sum + w6C_L0 + w6C_TOP_inner_enum + W6_C_EUCLID + W6_C_OVERHEAD
  else if s ≤ 114 then ((List.range' 91 (s - 90)).map w6C_L2_single).sum + w6C_L1 + w6C_TOP_inner_enum + W6_C_EUCLID + W6_C_OVERHEAD
  else if s ≤ 130 then ((List.range' 115 (s - 114)).map w6C_L3_single).sum + w6C_L2_body_sum + w6C_L1 + w6C_TOP_inner_enum + W6_C_EUCLID + W6_C_OVERHEAD
  else w6C_TOP s

private theorem w6C_TOP_ind_le {s : Nat} (hs : s ≤ 170) : w6C_TOP_ind s ≤ w6C_TOP s := by
  unfold w6C_TOP_ind
  split_ifs with h52 h96 h118 h130
  · unfold w6C_TOP; rw [if_pos (by omega)]
    have h01 := w6C_L0_le_L1
    unfold w6C_TOP_base130; omega
  · unfold w6C_TOP; rw [if_pos (by omega)]; unfold w6C_TOP_base130
    exact top_l1_ind_le_l3 (range'_l1_sum_add_l0_le h96)
  · unfold w6C_TOP; rw [if_pos (by omega)]; unfold w6C_TOP_base130 w6C_L2_body_sum
    exact top_l2_ind_le_l3 (range'_sum_mono w6C_L2_single 91 (s - 90) 24 (by omega))
  · unfold w6C_TOP; rw [if_pos h130]; unfold w6C_TOP_base130 w6C_L3_body_sum
    exact top_l3_ind_le' (range'_sum_mono w6C_L3_single 115 (s - 114) 16 (by omega))
  · exact le_rfl

private theorem w6C_TOP_ind_ge16 (s : Nat) (hs : s ≤ 170) : 16 ≤ w6C_TOP_ind s := by
  unfold w6C_TOP_ind
  split_ifs with h52 h96 h118 h130
  · exact w6C_L0_ge16
  · unfold W6_C_OVERHEAD; exact (by decide : 16 ≤ 1000000).trans (Nat.le_add_left _ _)
  · unfold W6_C_OVERHEAD; exact (by decide : 16 ≤ 1000000).trans (Nat.le_add_left _ _)
  · unfold W6_C_OVERHEAD; exact (by decide : 16 ≤ 1000000).trans (Nat.le_add_left _ _)
  · have h1 := w6C_TOP_mono (by omega : 130 ≤ s) hs
    have h130' : w6C_TOP 130 = w6C_TOP_base130 := by unfold w6C_TOP; simp
    rw [h130'] at h1
    have h2 : 16 ≤ w6C_TOP_base130 := by
      unfold w6C_TOP_base130 W6_C_OVERHEAD; exact (by decide : 16 ≤ 1000000).trans (Nat.le_add_left _ _)
    exact h2.trans h1

/-- Execute `fn_solve_block` from `pcAt 6250` in `isTop = true` mode for ANY `2 ≤ s_len ≤ 170`
(handling arbitrary prefix-escape shrinks across all 5 regimes `131..169 → 119..130 → 97..118 → 53..96 → 2..52`)! -/
theorem w6_sb_from6250_top_at {maxDim S a b p k n pos s_len sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114) (htIn : cfg.tInner = 25)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs155 : s_len ≤ 170) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt 6250)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_top : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 2) = 1#64)
    (hfr_ret : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b pos)
    (hce : W6CEValid s (w6Heap p k a b) s_len) :
    let heap := w6Heap p k a b
    let C (q : Nat) : ℝ := caC st0 pos q
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + 2) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
        (1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len * C s_len ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      W6FramePreserved heap (sp - 1) s t ∧
      stp ≤ w6C_TOP_ind s_len - 16 ∧ cy ≤ w6C_TOP_ind s_len - 16 := by
  induction s_len using Nat.strong_induction_on generalizing st0 vals s with
  | ind s_len ih =>
    intro heap C
    have hC_nn : 0 ≤ C s_len := by
      dsimp only [C, caC]; rw [dif_pos hstop]; have hg := gammaBarRatCE180_pos_real (d := s_len) (by omega) (by omega)
      have hd := div_pos (by exact_mod_cast (hbdry.determinant ⟨pos + s_len, by omega⟩).1 : (0 : ℝ) < ((D st0 ⟨pos + s_len, by omega⟩ : Int) : ℝ))
        (by exact_mod_cast (hbdry.determinant ⟨pos, by omega⟩).1 : (0 : ℝ) < ((D st0 ⟨pos, by omega⟩ : Int) : ℝ))
      exact mul_nonneg (mul_nonneg (by positivity) hg.le) (Real.rpow_nonneg hd.le _)
    have htop_done_pow : ∀ {x : ℝ},
        x ≤ (1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len →
        x ≤ (1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len * C s_len := fun {x} h => by
      have hpow : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ≤
          ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len := by
        simpa only [pow_one] using pow_top_ratio_mono (by omega : 1 ≤ s_len)
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hC_nn)
    have htop_shrink_pow : ∀ {s_eff : Nat} {x y : ℝ}, s_eff < s_len →
        x ≤ (1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_eff * y →
        y ≤ ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len →
        x ≤ (1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len * C s_len := fun {s_eff x y} hlt hx hy => by
      have hrat_pos : (0 : ℝ) < (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := by norm_num
      have h1 := hx.trans (mul_le_mul_of_nonneg_left hy (by positivity))
      have hrew : (1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_eff *
          (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len) =
          (1 + 67 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (s_eff + 1) * C s_len := by
        rw [pow_succ]; ring
      rw [hrew] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_top_ratio_mono (by omega : s_eff + 1 ≤ s_len)) (by positivity)) hC_nn)
    by_cases hs52 : s_len ≤ 45
    · obtain ⟨t, stp, cy, valsOut, stOut, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, h16, h17, h18, h19⟩ :=
        w6_sb_from6250_l0_at hs hkp hp hb0 hb1 hb2 hn hs2 hs52 hstop hsp1 (by omega) true
          st0 vals s retPC hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_ret hret_even
          hreal hview hbdry hconst hred0 hce
      exact ⟨t, stp, cy, valsOut, stOut, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14 rfl, h16, h17,
        by unfold w6C_TOP_ind; rw [if_pos hs52]; exact h18, by unfold w6C_TOP_ind; rw [if_pos hs52]; exact h19⟩
    · by_cases hs96 : s_len ≤ 90
      · -- Regime 2: `46 ≤ s_len ≤ 90`, `isTop = true` (`b_prev = 45`, `w6_top_inner_l1_log_bound`)
        have hs53 : 46 ≤ s_len := by omega
        have hdrop : hkzDropQ24 (s_len - 45) + LN_BDRY34_NAT + hkzDropQ24 45 ≤ DROP_20_Q24 := by
          have hm := hkzDropQ24_mono (a := s_len - 45) (b := 45) (by omega) (by decide)
          have h1 := drop_l1_top_le_19; have h2 := drop_19_le_20; omega
        have hEnumCb : ∀ (st3 : Core.State n n) (hb3 : TargetBounds.Boundary st3) (R0 : ℝ) (hR0 : 0 < R0),
            let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
            let C3 (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
              (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))
            (true = true → (1 - (2 : ℝ) ^ (-47 : Int)) * C3 s_len ≤ R0) →
            (∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C3 q) →
            (true = false → (1 - (2 : ℝ) ^ (-61 : Int)) * (Df s_len / Df (s_len - 1)) ≤ R0) →
            let m := s_len - 45
            ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
              ((s_len : Int) * ((gsIterUQ24 s_len 45 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) →
            (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
            (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
            (∀ i < m - 1, ∀ k', 2 ≤ k' → i + k' ≤ m →
              ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
                ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
            (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
              ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
                ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
            (true = false → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) →
            (true = true → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) →
            ∃ N0 N_dec : Nat → Nat,
              (∀ pass ≤ 7, ∀ j ≤ s_len, ∀ T : Finset (Fin (s_len - j) → ℤ),
                (∀ y ∈ T, EnumEllipsoid s_len (caBSq st3 pos) (R0 / (8 : ℝ) ^ pass) (caMu st3 pos) j y) →
                T.card ≤ if pass = 0 then N0 j else N_dec j) ∧
              (if true then w6EnumCyFn s_len N0 else w6EnumCyFn s_len N0 + 7 * w6EnumCyFn s_len N_dec) ≤ w6C_TOP_inner_enum := by
          intro st3 hb3 R0 hR0 Df C3 hR0_lo hC_all _ m hspU hlo hhi hceL hceH _ hbd
          have hDf_pos : ∀ q ≤ s_len, 0 < Df q := fun q hq => by
            dsimp only [Df]; rw [dif_pos (by omega)]; exact_mod_cast (hb3.determinant ⟨pos + q, by omega⟩).1
          have hDf_bsq : ∀ u < s_len, Df (u + 1) / Df u = caBSq st3 pos u := fun u hu => by
            dsimp only [Df, caBSq]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
            simp only [show pos + (u + 1) = pos + u + 1 by omega]
          obtain ⟨hyp, hloR, hhiR⟩ := top_build_W6Top34BlockHyp (b_prev := 45) (m_split := m) (by omega) (by omega) (by decide)
            ⟨by omega, by omega⟩ hR0 hDf_pos
            (by have h := hR0_lo rfl; dsimp only [C3] at h; rw [gammaBarRatCE180_eq_160 (by omega)] at h; linarith only [h, show (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_len : Rat) : ℝ) * (Df s_len / Df 0) ^ ((1 : ℝ) / (s_len : ℝ))) = (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_len : Rat) : ℝ) * (Df s_len / Df 0) ^ ((1 : ℝ) / (s_len : ℝ)) by ring])
            (fun q hq1 hqs => by
              have h := hC_all q hq1 hqs; dsimp only [C3] at h; rw [gammaBarRatCE180_eq_160 (by omega)] at h; linarith only [h, show (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))) = (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ)) by ring])
            hspU hlo hhi hceL hceH (hbd rfl)
          obtain ⟨c, hc_pos, hlog⟩ := w6_top_inner_l1_log_bound hs53 hs96 hyp hloR hhiR
          have hlog' := log_theta_sum_congr hDf_bsq hlog
          refine ⟨fun _ => W6_TOP_INNER_NODE_CAP, fun _ => W6_TOP_INNER_NODE_CAP,
            enum_card_all_passes_of_top (by omega) (fun u hu => by rw [← hDf_bsq u hu]; exact div_pos (hDf_pos (u + 1) (by omega)) (hDf_pos u (by omega)))
              hR0 (Nat.cast_pos.mpr hc_pos) hlog' exp_topInnerBound_le,
            by simp only [↓reduceIte]
               exact w6TopInner_le_cap (by omega : 1 ≤ s_len) (by omega : s_len ≤ 130)⟩
        have hst := w6_sb_dm2_stage_at (b_prev := 45) true (fun h => Bool.noConfusion h) hs hkp hp hb0 hb1 hb2 htIn hn hs53 (by omega) hstop
          (by rw [if_neg hs52, if_pos hs96]) hsp1 (by omega)
          (w6_child_l0 hs hkp hp hb0 hb1 hb2 hn (by omega)) hdrop
          st0 vals s retPC hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_ret hret_even
          hreal hview hbdry hconst hred0 hce w6C_TOP_inner_enum hEnumCb
        have hbody_le : (localLLLBudget + 300) + (25 * (((List.range (s_len - 1)).map fun i => w6C_L0 + localLLLBudget + 100).sum + 50) + 20) +
            ((67 * ((s_len - 45) * 45)) / 64 + 1) * (((List.range' 2 (s_len - 45 - 1)).map fun _ => w6C_L0).sum +
              ((List.range' 2 (45 - 1)).map fun _ => w6C_L0).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) +
            W6_C_PREP + 200 ≤ w6C_L1_single s_len := by
          have hLLL := localLLLBudget_le
          rw [list_sum_const_map, List.length_range, list_sum_const_map, List.length_range', list_sum_const_map, List.length_range']
          simp only [show 45 - 1 = 44 from rfl]
          unfold w6C_L1_single W6_C_OVERHEAD; dsimp only
          have hpre := pre_tour_le (C := w6C_L0) (by omega : 2 ≤ s_len)
          have hK : (67 * ((s_len - 45) * 45)) / 64 + 1 ≤ 30 * ((s_len - 45) * 45) + 1 := by omega
          have hdm : ((67 * ((s_len - 45) * 45)) / 64 + 1) * ((s_len - 45 - 1) * w6C_L0 + 44 * w6C_L0 + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) ≤
              (30 * ((s_len - 45) * 45) + 1) * ((s_len - 2) * w6C_L0 + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 1000000) :=
            Nat.mul_le_mul hK (dm_inner_le (by rw [← Nat.add_mul]; congr 1; omega))
          exact body_add_le hLLL hpre hdm
        rcases hst with ⟨u, st1, cy1, s_eff, vals3, st3, hse2, hse_lt, c1, hu_pc, hu_28, hu_29, hu_30, hu_real, hu_view, hu_bdry, hu_const,
            hu_red, hu_span, hu_det, hu_lat, hu_Dout, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8, hu_fp, hu_top, _, hst1, hcy1⟩ |
            ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
             ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_top, _, ht_sp, ht_fp, hst1, hcy1⟩
        · simp only [↓reduceIte] at hst1 hcy1
          obtain ⟨t, st2, cy2, valsOut, stOut, c2, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
            ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_top, ht_sp, ht_fp, hst2, hcy2⟩ :=
            ih s_eff hse_lt hse2 (by omega) (by omega) st3 vals3 u hu_pc hu_28 hu_29
              ((hu_fp.1 2 (by simp)).trans hslot2)
              ((hu_fp.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
              hu_sp hu_f0 hu_f1 (by simpa only [↓reduceIte] using hu_f2) hu_f8 hu_real hu_view hu_bdry hu_const (hu_red.mono (by omega))
              (W6CEValid.mono (by omega) (hu_fp.ceValid (by omega) hce))
          have hcyc_add : w6C_L1_single s_len + (w6C_TOP_ind s_eff - 16) ≤ w6C_TOP_ind s_len - 16 := by
            unfold w6C_TOP_ind; rw [if_neg hs52, if_pos hs96]
            by_cases hse52 : s_eff ≤ 45
            · rw [if_pos hse52]
              have hmem : w6C_L1_single s_len ≤ ((List.range' 46 (s_len - 45)).map w6C_L1_single).sum := by
                have hsp := range'_sum_split w6C_L1_single 46 s_len hs53; rw [show s_len + 1 - 46 = s_len - 45 by omega] at hsp; exact hsp ▸ Nat.le_add_left _ _
              unfold W6_C_OVERHEAD; exact l2_cyc_add_le le_rfl w6C_L0_ge16 hmem
            · rw [if_neg hse52, if_pos (by omega : s_eff ≤ 90)]
              have hsum := range'_sum_add_le w6C_L1_single (a := 46) (by omega : 46 ≤ s_eff) hse_lt
              rw [show s_eff - 46 + 1 = s_eff - 45 by omega, show s_len - 46 + 1 = s_len - 45 by omega] at hsum
              unfold W6_C_OVERHEAD; exact l2_cyc_add_rec hsum le_rfl
          refine ⟨t, _, _, valsOut, stOut, c1.trans c2, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
            ht_real, ht_view, ht_bdry, ht_const, ht_red,
            fun bound hb1' hb2' => (hu_span bound hb1' hb2').trans (ht_span bound (by omega) hb2'),
            ht_det.trans hu_det, fun v => (ht_lat v).trans (hu_lat v),
            fun j hj => (ht_Dout j (by rcases hj with hj | hj <;> omega)).trans (hu_Dout j hj),
            htop_shrink_pow hse_lt ht_top (hu_top rfl), ht_sp, hu_fp.trans ht_fp,
            st_cy_rec_le hst1 hbody_le hst2 hcyc_add, st_cy_rec_le hcy1 hbody_le hcy2 hcyc_add⟩
        · simp only [↓reduceIte] at hst1 hcy1
          have hdone_le : w6C_L1_single s_len + w6C_TOP_inner_enum + W6_C_EUCLID + 30000 ≤ w6C_TOP_ind s_len - 16 := by
            unfold w6C_TOP_ind; rw [if_neg hs52, if_pos hs96]
            have hmem : w6C_L1_single s_len ≤ ((List.range' 46 (s_len - 45)).map w6C_L1_single).sum := by
              have hsp := range'_sum_split w6C_L1_single 46 s_len hs53; rw [show s_len + 1 - 46 = s_len - 45 by omega] at hsp; exact hsp ▸ Nat.le_add_left _ _
            unfold W6_C_OVERHEAD; exact l2_done_le hmem le_rfl
          refine ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
            ht_red, ht_span, ht_det, ht_lat, ht_Dout, htop_done_pow (ht_top rfl), ht_sp, ht_fp,
            st_cy_done_le hst1 hbody_le hdone_le, st_cy_done_le hcy1 hbody_le hdone_le⟩
      · by_cases hs118 : s_len ≤ 114
        · -- Regime 3: `91 ≤ s_len ≤ 114`, `isTop = true` (`b_prev = 90`, `w6_top_inner_l2_log_bound`)
          have hs97 : 91 ≤ s_len := by omega
          have hdrop : hkzDropQ24 (s_len - 90) + LN_BDRY34_NAT + hkzDropQ24 90 ≤ DROP_20_Q24 := by
            have hm := hkzDropQ24_mono (a := s_len - 90) (b := 24) (by omega) (by decide)
            have h1 := drop_l2_top_le_19; have h2 := drop_19_le_20; omega
          have hEnumCb : ∀ (st3 : Core.State n n) (hb3 : TargetBounds.Boundary st3) (R0 : ℝ) (hR0 : 0 < R0),
              let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
              let C3 (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
                (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))
              (true = true → (1 - (2 : ℝ) ^ (-47 : Int)) * C3 s_len ≤ R0) →
              (∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C3 q) →
              (true = false → (1 - (2 : ℝ) ^ (-61 : Int)) * (Df s_len / Df (s_len - 1)) ≤ R0) →
              let m := s_len - 90
              ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
                ((s_len : Int) * ((gsIterUQ24 s_len 90 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) →
              (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
              (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
              (∀ i < m - 1, ∀ k', 2 ≤ k' → i + k' ≤ m →
                ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
                  ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
              (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
                ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
                  ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
              (true = false → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) →
              (true = true → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) →
              ∃ N0 N_dec : Nat → Nat,
                (∀ pass ≤ 7, ∀ j ≤ s_len, ∀ T : Finset (Fin (s_len - j) → ℤ),
                  (∀ y ∈ T, EnumEllipsoid s_len (caBSq st3 pos) (R0 / (8 : ℝ) ^ pass) (caMu st3 pos) j y) →
                  T.card ≤ if pass = 0 then N0 j else N_dec j) ∧
                (if true then w6EnumCyFn s_len N0 else w6EnumCyFn s_len N0 + 7 * w6EnumCyFn s_len N_dec) ≤ w6C_TOP_inner_enum := by
            intro st3 hb3 R0 hR0 Df C3 hR0_lo hC_all _ m hspU hlo hhi hceL hceH _ hbd
            have hDf_pos : ∀ q ≤ s_len, 0 < Df q := fun q hq => by
              dsimp only [Df]; rw [dif_pos (by omega)]; exact_mod_cast (hb3.determinant ⟨pos + q, by omega⟩).1
            have hDf_bsq : ∀ u < s_len, Df (u + 1) / Df u = caBSq st3 pos u := fun u hu => by
              dsimp only [Df, caBSq]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
              simp only [show pos + (u + 1) = pos + u + 1 by omega]
            obtain ⟨hyp, hloR, hhiR⟩ := top_build_W6Top34BlockHyp (b_prev := 90) (m_split := m) (by omega) (by omega) (by decide)
              ⟨by omega, by omega⟩ hR0 hDf_pos
              (by have h := hR0_lo rfl; dsimp only [C3] at h; rw [gammaBarRatCE180_eq_160 (by omega)] at h; linarith only [h, show (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_len : Rat) : ℝ) * (Df s_len / Df 0) ^ ((1 : ℝ) / (s_len : ℝ))) = (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_len : Rat) : ℝ) * (Df s_len / Df 0) ^ ((1 : ℝ) / (s_len : ℝ)) by ring])
              (fun q hq1 hqs => by
                have h := hC_all q hq1 hqs; dsimp only [C3] at h; rw [gammaBarRatCE180_eq_160 (by omega)] at h; linarith only [h, show (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))) = (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ)) by ring])
              hspU hlo hhi hceL hceH (hbd rfl)
            obtain ⟨c, hc_pos, hlog⟩ := w6_top_inner_l2_log_bound hs97 hs118 hyp hloR hhiR
            have hlog' := log_theta_sum_congr hDf_bsq hlog
            refine ⟨fun _ => W6_TOP_INNER_NODE_CAP, fun _ => W6_TOP_INNER_NODE_CAP,
              enum_card_all_passes_of_top (by omega) (fun u hu => by rw [← hDf_bsq u hu]; exact div_pos (hDf_pos (u + 1) (by omega)) (hDf_pos u (by omega)))
                hR0 (Nat.cast_pos.mpr hc_pos) hlog' exp_topInnerBound_le,
              by simp only [↓reduceIte]
                 exact w6TopInner_le_cap (by omega : 1 ≤ s_len) (by omega : s_len ≤ 130)⟩
          have hst := w6_sb_dm2_stage_at (b_prev := 90) true (fun h => Bool.noConfusion h) hs hkp hp hb0 hb1 hb2 htIn hn (by omega) (by omega) hstop
            (by rw [if_neg hs52, if_neg hs96, if_pos hs118]) hsp1 (by omega)
            (w6_child_l1 hs hkp hp hb0 hb1 hb2 htIn hn (by omega)) hdrop
            st0 vals s retPC hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_ret hret_even
            hreal hview hbdry hconst hred0 hce w6C_TOP_inner_enum hEnumCb
          have hbody_le : (localLLLBudget + 300) +
              (25 * (((List.range (s_len - 1)).map fun i => w6C_L1_upTo (min 90 (s_len - i)) + localLLLBudget + 100).sum + 50) + 20) +
              ((67 * ((s_len - 90) * 90)) / 64 + 1) * (((List.range' 2 (s_len - 90 - 1)).map w6C_L1_upTo).sum +
                ((List.range' 2 (90 - 1)).map w6C_L1_upTo).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) +
              W6_C_PREP + 200 ≤ w6C_L2_single s_len := by
            have hLLL := localLLLBudget_le
            have hpre1 : ((List.range (s_len - 1)).map fun i => w6C_L1_upTo (min 90 (s_len - i)) + localLLLBudget + 100).sum + 50 ≤
                ((List.range (s_len - 1)).map fun i => w6C_L1_upTo (min 90 (s_len - i)) + W6_C_LOCAL_LLL + W6_C_OVERHEAD).sum :=
              list_map_sum_le_sub (List.range (s_len - 1)) _ _ 50 (by intro h; have := congrArg List.length h; simp at this; omega)
                (fun _ _ => by unfold W6_C_OVERHEAD; exact pre_elem_le hLLL)
            have hpre25 := Nat.mul_le_mul_left 25 hpre1
            have hK : (67 * ((s_len - 90) * 90)) / 64 + 1 ≤ 30 * ((s_len - 90) * 90) + 1 := by omega
            have hdm_le : ((67 * ((s_len - 90) * 90)) / 64 + 1) * (((List.range' 2 (s_len - 90 - 1)).map w6C_L1_upTo).sum +
                ((List.range' 2 (90 - 1)).map w6C_L1_upTo).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) ≤
                (30 * ((s_len - 90) * 90) + 1) * (((List.range' 2 (s_len - 90 - 1)).map w6C_L1_upTo).sum +
                  w6HKZ2_L2 + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + W6_C_OVERHEAD) := by
              apply Nat.mul_le_mul hK; simp only [show 90 - 1 = 89 from rfl]; unfold w6HKZ2_L2 W6_C_OVERHEAD; exact dm_top_le
            unfold w6C_L2_single W6_C_OVERHEAD at hpre25 hdm_le ⊢; dsimp only at hpre25 hdm_le ⊢
            exact body_l3_top_add_le hLLL hpre25 hdm_le
          rcases hst with ⟨u, st1, cy1, s_eff, vals3, st3, hse2, hse_lt, c1, hu_pc, hu_28, hu_29, hu_30, hu_real, hu_view, hu_bdry, hu_const,
              hu_red, hu_span, hu_det, hu_lat, hu_Dout, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8, hu_fp, hu_top, _, hst1, hcy1⟩ |
              ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
               ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_top, _, ht_sp, ht_fp, hst1, hcy1⟩
          · simp only [↓reduceIte] at hst1 hcy1
            obtain ⟨t, st2, cy2, valsOut, stOut, c2, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
              ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_top, ht_sp, ht_fp, hst2, hcy2⟩ :=
              ih s_eff hse_lt hse2 (by omega) (by omega) st3 vals3 u hu_pc hu_28 hu_29
                ((hu_fp.1 2 (by simp)).trans hslot2)
                ((hu_fp.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
                hu_sp hu_f0 hu_f1 (by simpa only [↓reduceIte] using hu_f2) hu_f8 hu_real hu_view hu_bdry hu_const (hu_red.mono (by omega))
                (W6CEValid.mono (by omega) (hu_fp.ceValid (by omega) hce))
            have hcyc_add : w6C_L2_single s_len + (w6C_TOP_ind s_eff - 16) ≤ w6C_TOP_ind s_len - 16 := by
              unfold w6C_TOP_ind; rw [if_neg hs52, if_neg hs96, if_pos hs118]
              have hmem : w6C_L2_single s_len ≤ ((List.range' 91 (s_len - 90)).map w6C_L2_single).sum := by
                have hsp := range'_sum_split w6C_L2_single 91 s_len hs97; rw [show s_len + 1 - 91 = s_len - 90 by omega] at hsp; exact hsp ▸ Nat.le_add_left _ _
              by_cases hse52 : s_eff ≤ 45
              · rw [if_pos hse52]; unfold W6_C_OVERHEAD; exact l2_cyc_add_le w6C_L0_le_L1 w6C_L0_ge16 hmem
              · by_cases hse96 : s_eff ≤ 90
                · rw [if_neg hse52, if_pos hse96]; unfold W6_C_OVERHEAD; exact top_l2_add_l1 (range'_l1_sum_add_l0_le hse96) hmem
                · rw [if_neg hse52, if_neg hse96, if_pos (by omega : s_eff ≤ 114)]
                  have hsum := range'_sum_add_le w6C_L2_single (a := 91) (by omega : 91 ≤ s_eff) hse_lt
                  rw [show s_eff - 91 + 1 = s_eff - 90 by omega, show s_len - 91 + 1 = s_len - 90 by omega] at hsum
                  unfold W6_C_OVERHEAD; exact l2_cyc_add_rec hsum le_rfl
            refine ⟨t, _, _, valsOut, stOut, c1.trans c2, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
              ht_real, ht_view, ht_bdry, ht_const, ht_red,
              fun bound hb1' hb2' => (hu_span bound hb1' hb2').trans (ht_span bound (by omega) hb2'),
              ht_det.trans hu_det, fun v => (ht_lat v).trans (hu_lat v),
              fun j hj => (ht_Dout j (by rcases hj with hj | hj <;> omega)).trans (hu_Dout j hj),
              htop_shrink_pow hse_lt ht_top (hu_top rfl), ht_sp, hu_fp.trans ht_fp,
              st_cy_rec_le hst1 hbody_le hst2 hcyc_add, st_cy_rec_le hcy1 hbody_le hcy2 hcyc_add⟩
          · simp only [↓reduceIte] at hst1 hcy1
            have hdone_le : w6C_L2_single s_len + w6C_TOP_inner_enum + W6_C_EUCLID + 30000 ≤ w6C_TOP_ind s_len - 16 := by
              unfold w6C_TOP_ind; rw [if_neg hs52, if_neg hs96, if_pos hs118]
              have hmem : w6C_L2_single s_len ≤ ((List.range' 91 (s_len - 90)).map w6C_L2_single).sum := by
                have hsp := range'_sum_split w6C_L2_single 91 s_len hs97; rw [show s_len + 1 - 91 = s_len - 90 by omega] at hsp; exact hsp ▸ Nat.le_add_left _ _
              unfold W6_C_OVERHEAD; exact l2_done_le hmem le_rfl
            refine ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
              ht_red, ht_span, ht_det, ht_lat, ht_Dout, htop_done_pow (ht_top rfl), ht_sp, ht_fp,
              st_cy_done_le hst1 hbody_le hdone_le, st_cy_done_le hcy1 hbody_le hdone_le⟩
        · by_cases hs130 : s_len ≤ 130
          · -- Regime 3b: `115 ≤ s_len ≤ 130`, `isTop = true` (`b_prev = 114`, `w6_top_inner_l3_log_bound`)
            have hs119 : 115 ≤ s_len := by omega
            have hdrop : hkzDropQ24 (s_len - 114) + LN_BDRY34_NAT + hkzDropQ24 114 ≤ DROP_20_Q24 := by
              have hm := hkzDropQ24_mono (a := s_len - 114) (b := 16) (by omega) (by decide)
              have h1 := drop_l3_top_le_20; omega
            have hEnumCb : ∀ (st3 : Core.State n n) (hb3 : TargetBounds.Boundary st3) (R0 : ℝ) (hR0 : 0 < R0),
                let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
                let C3 (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
                  (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))
                (true = true → (1 - (2 : ℝ) ^ (-47 : Int)) * C3 s_len ≤ R0) →
                (∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C3 q) →
                (true = false → (1 - (2 : ℝ) ^ (-61 : Int)) * (Df s_len / Df (s_len - 1)) ≤ R0) →
                let m := s_len - 114
                ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
                  ((s_len : Int) * ((gsIterUQ24 s_len 114 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) →
                (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
                (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
                (∀ i < m - 1, ∀ k', 2 ≤ k' → i + k' ≤ m →
                  ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
                    ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
                (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
                  ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
                    ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
                (true = false → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) →
                (true = true → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) →
                ∃ N0 N_dec : Nat → Nat,
                  (∀ pass ≤ 7, ∀ j ≤ s_len, ∀ T : Finset (Fin (s_len - j) → ℤ),
                    (∀ y ∈ T, EnumEllipsoid s_len (caBSq st3 pos) (R0 / (8 : ℝ) ^ pass) (caMu st3 pos) j y) →
                    T.card ≤ if pass = 0 then N0 j else N_dec j) ∧
                  (if true then w6EnumCyFn s_len N0 else w6EnumCyFn s_len N0 + 7 * w6EnumCyFn s_len N_dec) ≤ w6C_TOP_inner_enum := by
              intro st3 hb3 R0 hR0 Df C3 hR0_lo hC_all _ m hspU hlo hhi hceL hceH _ hbd
              have hDf_pos : ∀ q ≤ s_len, 0 < Df q := fun q hq => by
                dsimp only [Df]; rw [dif_pos (by omega)]; exact_mod_cast (hb3.determinant ⟨pos + q, by omega⟩).1
              have hDf_bsq : ∀ u < s_len, Df (u + 1) / Df u = caBSq st3 pos u := fun u hu => by
                dsimp only [Df, caBSq]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
                simp only [show pos + (u + 1) = pos + u + 1 by omega]
              obtain ⟨hyp, hloR, hhiR⟩ := top_build_W6Top34BlockHyp (b_prev := 114) (m_split := m) (by omega) (by omega) (by decide)
                ⟨by omega, by omega⟩ hR0 hDf_pos
                (by have h := hR0_lo rfl; dsimp only [C3] at h; rw [gammaBarRatCE180_eq_160 (by omega)] at h; linarith only [h, show (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_len : Rat) : ℝ) * (Df s_len / Df 0) ^ ((1 : ℝ) / (s_len : ℝ))) = (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_len : Rat) : ℝ) * (Df s_len / Df 0) ^ ((1 : ℝ) / (s_len : ℝ)) by ring])
                (fun q hq1 hqs => by
                  have h := hC_all q hq1 hqs; dsimp only [C3] at h; rw [gammaBarRatCE180_eq_160 (by omega)] at h; linarith only [h, show (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))) = (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ)) by ring])
                hspU hlo hhi hceL hceH (hbd rfl)
              obtain ⟨c, hc_pos, hlog⟩ := w6_top_inner_l3_log_bound hs119 hs130 hyp hloR hhiR
              have hlog' := log_theta_sum_congr hDf_bsq hlog
              refine ⟨fun _ => W6_TOP_INNER_NODE_CAP, fun _ => W6_TOP_INNER_NODE_CAP,
                enum_card_all_passes_of_top hs130 (fun u hu => by rw [← hDf_bsq u hu]; exact div_pos (hDf_pos (u + 1) (by omega)) (hDf_pos u (by omega)))
                  hR0 (Nat.cast_pos.mpr hc_pos) hlog' exp_topInnerBound_le,
                by simp only [↓reduceIte]
                   exact w6TopInner_le_cap (by omega : 1 ≤ s_len) hs130⟩
            have hst := w6_sb_dm2_stage_at (b_prev := 114) true (fun h => Bool.noConfusion h) hs hkp hp hb0 hb1 hb2 htIn hn (by omega) (by omega) hstop
              (by rw [if_neg hs52, if_neg hs96, if_neg hs118, if_pos hs130]) hsp1 (by omega)
              (w6_child_l2 hs hkp hp hb0 hb1 hb2 htIn hn (by omega)) hdrop
              st0 vals s retPC hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_ret hret_even
              hreal hview hbdry hconst hred0 hce w6C_TOP_inner_enum hEnumCb
            have hbody_le : (localLLLBudget + 300) +
                (25 * (((List.range (s_len - 1)).map fun i => w6C_InnerL2 (min 114 (s_len - i)) + localLLLBudget + 100).sum + 50) + 20) +
                ((67 * ((s_len - 114) * 114)) / 64 + 1) * (((List.range' 2 (s_len - 114 - 1)).map w6C_InnerL2).sum +
                  ((List.range' 2 (114 - 1)).map w6C_InnerL2).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) +
                W6_C_PREP + 200 ≤ w6C_L3_single s_len := by
              have hLLL := localLLLBudget_le
              have hpre1 : ((List.range (s_len - 1)).map fun i => w6C_InnerL2 (min 114 (s_len - i)) + localLLLBudget + 100).sum + 50 ≤
                  ((List.range (s_len - 1)).map fun i => w6C_InnerL2 (min 114 (s_len - i)) + W6_C_LOCAL_LLL + W6_C_OVERHEAD).sum :=
                list_map_sum_le_sub (List.range (s_len - 1)) _ _ 50 (by intro h; have := congrArg List.length h; simp at this; omega)
                  (fun _ _ => by unfold W6_C_OVERHEAD; exact pre_elem_le hLLL)
              have hpre25 := Nat.mul_le_mul_left 25 hpre1
              have hK : (67 * ((s_len - 114) * 114)) / 64 + 1 ≤ 30 * ((s_len - 114) * 114) + 1 := by omega
              have hdm_le : ((67 * ((s_len - 114) * 114)) / 64 + 1) * (((List.range' 2 (s_len - 114 - 1)).map w6C_InnerL2).sum +
                  ((List.range' 2 (114 - 1)).map w6C_InnerL2).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) ≤
                  (30 * ((s_len - 114) * 114) + 1) * (((List.range' 2 (s_len - 114 - 1)).map w6C_InnerL2).sum +
                    w6HKZ2_L3 + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + W6_C_OVERHEAD) := by
                apply Nat.mul_le_mul hK; simp only [show 114 - 1 = 113 from rfl]; unfold w6HKZ2_L3 W6_C_OVERHEAD; exact dm_top_le
              unfold w6C_L3_single W6_C_OVERHEAD at hpre25 hdm_le ⊢; dsimp only at hpre25 hdm_le ⊢
              exact body_l3_top_add_le hLLL hpre25 hdm_le
            rcases hst with ⟨u, st1, cy1, s_eff, vals3, st3, hse2, hse_lt, c1, hu_pc, hu_28, hu_29, hu_30, hu_real, hu_view, hu_bdry, hu_const,
                hu_red, hu_span, hu_det, hu_lat, hu_Dout, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8, hu_fp, hu_top, _, hst1, hcy1⟩ |
                ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
                 ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_top, _, ht_sp, ht_fp, hst1, hcy1⟩
            · simp only [↓reduceIte] at hst1 hcy1
              obtain ⟨t, st2, cy2, valsOut, stOut, c2, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
                ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_top, ht_sp, ht_fp, hst2, hcy2⟩ :=
                ih s_eff hse_lt hse2 (by omega) (by omega) st3 vals3 u hu_pc hu_28 hu_29
                  ((hu_fp.1 2 (by simp)).trans hslot2)
                  ((hu_fp.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
                  hu_sp hu_f0 hu_f1 (by simpa only [↓reduceIte] using hu_f2) hu_f8 hu_real hu_view hu_bdry hu_const (hu_red.mono (by omega))
                  (W6CEValid.mono (by omega) (hu_fp.ceValid (by omega) hce))
              have hcyc_add : w6C_L3_single s_len + (w6C_TOP_ind s_eff - 16) ≤ w6C_TOP_ind s_len - 16 := by
                unfold w6C_TOP_ind; rw [if_neg hs52, if_neg hs96, if_neg hs118, if_pos hs130]
                have hmem : w6C_L3_single s_len ≤ ((List.range' 115 (s_len - 114)).map w6C_L3_single).sum := by
                  have hsp := range'_sum_split w6C_L3_single 115 s_len hs119; rw [show s_len + 1 - 115 = s_len - 114 by omega] at hsp; exact hsp ▸ Nat.le_add_left _ _
                by_cases hse52 : s_eff ≤ 45
                · rw [if_pos hse52]; unfold W6_C_OVERHEAD; exact l3_cyc_add_l0 w6C_L0_le_L1 w6C_L0_ge16 hmem
                · by_cases hse96 : s_eff ≤ 90
                  · rw [if_neg hse52, if_pos hse96]; unfold W6_C_OVERHEAD; exact top_l3_add_l1 (range'_l1_sum_add_l0_le hse96) hmem
                  · by_cases hse118 : s_eff ≤ 114
                    · rw [if_neg hse52, if_neg hse96, if_pos hse118]; unfold w6C_L2_body_sum W6_C_OVERHEAD
                      exact top_l3_add_l2 (range'_sum_mono w6C_L2_single 91 (s_eff - 90) 24 (by omega)) hmem
                    · rw [if_neg hse52, if_neg hse96, if_neg hse118, if_pos (by omega : s_eff ≤ 130)]
                      have hsum := range'_sum_add_le w6C_L3_single (a := 115) (by omega : 115 ≤ s_eff) hse_lt
                      rw [show s_eff - 115 + 1 = s_eff - 114 by omega, show s_len - 115 + 1 = s_len - 114 by omega] at hsum
                      unfold W6_C_OVERHEAD; exact top_l3_add_rec hsum
              refine ⟨t, _, _, valsOut, stOut, c1.trans c2, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
                ht_real, ht_view, ht_bdry, ht_const, ht_red,
                fun bound hb1' hb2' => (hu_span bound hb1' hb2').trans (ht_span bound (by omega) hb2'),
                ht_det.trans hu_det, fun v => (ht_lat v).trans (hu_lat v),
                fun j hj => (ht_Dout j (by rcases hj with hj | hj <;> omega)).trans (hu_Dout j hj),
                htop_shrink_pow hse_lt ht_top (hu_top rfl), ht_sp, hu_fp.trans ht_fp,
                st_cy_rec_le hst1 hbody_le hst2 hcyc_add, st_cy_rec_le hcy1 hbody_le hcy2 hcyc_add⟩
            · simp only [↓reduceIte] at hst1 hcy1
              have hdone_le : w6C_L3_single s_len + w6C_TOP_inner_enum + W6_C_EUCLID + 30000 ≤ w6C_TOP_ind s_len - 16 := by
                unfold w6C_TOP_ind; rw [if_neg hs52, if_neg hs96, if_neg hs118, if_pos hs130]
                have hmem : w6C_L3_single s_len ≤ ((List.range' 115 (s_len - 114)).map w6C_L3_single).sum := by
                  have hsp := range'_sum_split w6C_L3_single 115 s_len hs119; rw [show s_len + 1 - 115 = s_len - 114 by omega] at hsp; exact hsp ▸ Nat.le_add_left _ _
                unfold W6_C_OVERHEAD; exact l3_done_le hmem le_rfl
              refine ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
                ht_red, ht_span, ht_det, ht_lat, ht_Dout, htop_done_pow (ht_top rfl), ht_sp, ht_fp,
                st_cy_done_le hst1 hbody_le hdone_le, st_cy_done_le hcy1 hbody_le hdone_le⟩
          · -- Regime 4: `131 ≤ s_len ≤ 170`, `isTop = true` (`b_prev = 130`, `w12_top168_dw5_bound`)
            have hs131 : 131 ≤ s_len := by omega
            have hdrop : hkzDropQ24 (s_len - 130) + LN_BDRY34_NAT + hkzDropQ24 130 ≤ DROP_20_Q24 := by
              have hm := hkzDropQ24_mono (a := s_len - 130) (b := 40) (by omega) (by decide)
              have h1 := drop_top170_le_20; omega
            have hEnumCb : ∀ (st3 : Core.State n n) (hb3 : TargetBounds.Boundary st3) (R0 : ℝ) (hR0 : 0 < R0),
                let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
                let C3 (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
                  (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))
                (true = true → (1 - (2 : ℝ) ^ (-47 : Int)) * C3 s_len ≤ R0) →
                (∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C3 q) →
                (true = false → (1 - (2 : ℝ) ^ (-61 : Int)) * (Df s_len / Df (s_len - 1)) ≤ R0) →
                let m := s_len - 130
                ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
                  ((s_len : Int) * ((gsIterUQ24 s_len 130 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) →
                (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
                (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
                (∀ i < m - 1, ∀ k', 2 ≤ k' → i + k' ≤ m →
                  ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
                    ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
                (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
                  ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
                    ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
                (true = false → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) →
                (true = true → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) →
                ∃ N0 N_dec : Nat → Nat,
                  (∀ pass ≤ 7, ∀ j ≤ s_len, ∀ T : Finset (Fin (s_len - j) → ℤ),
                    (∀ y ∈ T, EnumEllipsoid s_len (caBSq st3 pos) (R0 / (8 : ℝ) ^ pass) (caMu st3 pos) j y) →
                    T.card ≤ if pass = 0 then N0 j else N_dec j) ∧
                  (if true then w6EnumCyFn s_len N0 else w6EnumCyFn s_len N0 + 7 * w6EnumCyFn s_len N_dec) ≤ w12TopEnumCap168 s_len := by
              intro st3 hb3 R0 hR0 Df C3 hR0_lo hC_all _ m hspU hlo hhi hceL hceH _ hbd
              have hDf_pos : ∀ q ≤ s_len, 0 < Df q := fun q hq => by
                dsimp only [Df]; rw [dif_pos (by omega)]; exact_mod_cast (hb3.determinant ⟨pos + q, by omega⟩).1
              have hDf_bsq : ∀ u < s_len, Df (u + 1) / Df u = caBSq st3 pos u := fun u hu => by
                dsimp only [Df, caBSq]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
                simp only [show pos + (u + 1) = pos + u + 1 by omega]
              obtain ⟨hyp, hhiR⟩ := top_build_W8Top34BlockHyp180 (b_prev := 130) (m_split := m) (by omega) (by omega) (by decide)
                ⟨by omega, by omega⟩ hR0 hDf_pos
                (by have h := hR0_lo rfl; dsimp only [C3] at h; linarith only [h, show (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) * (Df s_len / Df 0) ^ ((1 : ℝ) / (s_len : ℝ))) = (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) * (Df s_len / Df 0) ^ ((1 : ℝ) / (s_len : ℝ)) by ring])
                (fun q hq1 hqs => by
                  have h := hC_all q hq1 hqs; dsimp only [C3] at h; linarith only [h, show (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ))) = (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) * (Df q / Df 0) ^ ((1 : ℝ) / (q : ℝ)) by ring])
                hspU hlo hhi
                (fun i hi k' hk2 hik => by rw [lnGbCENat180_eq_160 (by omega)]; exact hceL i hi k' hk2 hik)
                (fun i hi1 hi2 k' hk2 hik => by rw [lnGbCENat180_eq_160 (by omega)]; exact hceH i hi1 hi2 k' hk2 hik)
                (hbd rfl)
              obtain ⟨caps, hdw, hcy_le⟩ := w12_top168_dw5_bound hs131 hs155 hyp hhiR
              have hdw' := hdw.congr hDf_bsq
              exact ⟨caps.toFn, caps.toFn,
                enum_card_all_passes_of_dw5_top hs131 (fun u hu => by rw [← hDf_bsq u hu]; exact div_pos (hDf_pos (u + 1) (by omega)) (hDf_pos u (by omega)))
                  hR0 hdw',
                by simp only [↓reduceIte]; exact hcy_le⟩
            have hst := w6_sb_dm2_stage_at (b_prev := 130) true (fun h => Bool.noConfusion h) hs hkp hp hb0 hb1 hb2 htIn hn (by omega) (by omega) hstop
              (by rw [if_neg hs52, if_neg hs96, if_neg hs118, if_neg hs130]) hsp1 (by omega)
              (w6_child_l3 hs hkp hp hb0 hb1 hb2 htIn hn hsp2) hdrop
              st0 vals s retPC hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_ret hret_even
              hreal hview hbdry hconst hred0 hce (w12TopEnumCap168 s_len) hEnumCb
            have hbody_le : (localLLLBudget + 300) +
                (25 * (((List.range (s_len - 1)).map fun i => w6C_Inner (min 130 (s_len - i)) + localLLLBudget + 100).sum + 50) + 20) +
                ((67 * ((s_len - 130) * 130)) / 64 + 1) * (((List.range' 2 (s_len - 130 - 1)).map w6C_Inner).sum +
                  ((List.range' 2 (130 - 1)).map w6C_Inner).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) +
                W6_C_PREP + 200 ≤ w6C_TOP_single s_len - 900000 := by
              have hLLL := localLLLBudget_le
              have hpre1 : ((List.range (s_len - 1)).map fun i => w6C_Inner (min 130 (s_len - i)) + localLLLBudget + 100).sum + 50 ≤
                  ((List.range (s_len - 1)).map fun i => w6C_Inner (min 130 (s_len - i)) + W6_C_LOCAL_LLL + W6_C_OVERHEAD).sum :=
                list_map_sum_le_sub (List.range (s_len - 1)) _ _ 50 (by intro h; have := congrArg List.length h; simp at this; omega)
                  (fun _ _ => by unfold W6_C_OVERHEAD; exact pre_elem_le hLLL)
              have hpre25 := Nat.mul_le_mul_left 25 hpre1
              have hdm_le : ((67 * ((s_len - 130) * 130)) / 64 + 1) * (((List.range' 2 (s_len - 130 - 1)).map w6C_Inner).sum +
                  ((List.range' 2 (130 - 1)).map w6C_Inner).sum + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000) ≤
                  ((67 * ((s_len - 130) * 130)) / 64 + 1) * (((List.range' 2 (s_len - 130 - 1)).map w6C_Inner).sum +
                    w6HKZ2_TOP + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + W6_C_OVERHEAD) := by
                apply Nat.mul_le_mul_left; simp only [show 130 - 1 = 129 from rfl]; unfold w6HKZ2_TOP W6_C_OVERHEAD; exact dm_top_le
              unfold w6C_TOP_single W6_C_OVERHEAD at hpre25 hdm_le ⊢; dsimp only at hpre25 hdm_le ⊢
              exact body_top_add_le hLLL hpre25 hdm_le
            have hrec := w6C_TOP_rec hs131 hs155
            rcases hst with ⟨u, st1, cy1, s_eff, vals3, st3, hse2, hse_lt, c1, hu_pc, hu_28, hu_29, hu_30, hu_real, hu_view, hu_bdry, hu_const,
                hu_red, hu_span, hu_det, hu_lat, hu_Dout, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8, hu_fp, hu_top, _, hst1, hcy1⟩ |
                ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
                 ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_top, _, ht_sp, ht_fp, hst1, hcy1⟩
            · simp only [↓reduceIte] at hst1 hcy1
              obtain ⟨t, st2, cy2, valsOut, stOut, c2, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
                ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_top, ht_sp, ht_fp, hst2, hcy2⟩ :=
                ih s_eff hse_lt hse2 (by omega) (by omega) st3 vals3 u hu_pc hu_28 hu_29
                  ((hu_fp.1 2 (by simp)).trans hslot2)
                  ((hu_fp.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
                  hu_sp hu_f0 hu_f1 (by simpa only [↓reduceIte] using hu_f2) hu_f8 hu_real hu_view hu_bdry hu_const (hu_red.mono (by omega))
                  (W6CEValid.mono (by omega) (hu_fp.ceValid (by omega) hce))
              have hse_le : w6C_TOP_ind s_eff ≤ w6C_TOP (s_len - 1) :=
                (w6C_TOP_ind_le (by omega)).trans (w6C_TOP_mono (by omega) (by omega))
              have hge16 := w6C_TOP_ind_ge16 s_eff (by omega)
              have hind_eq : w6C_TOP_ind s_len = w6C_TOP s_len := by
                unfold w6C_TOP_ind; rw [if_neg hs52, if_neg hs96, if_neg hs118, if_neg hs130]
              refine ⟨t, _, _, valsOut, stOut, c1.trans c2, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
                ht_real, ht_view, ht_bdry, ht_const, ht_red,
                fun bound hb1' hb2' => (hu_span bound hb1' hb2').trans (ht_span bound (by omega) hb2'),
                ht_det.trans hu_det, fun v => (ht_lat v).trans (hu_lat v),
                fun j hj => (ht_Dout j (by rcases hj with hj | hj <;> omega)).trans (hu_Dout j hj),
                htop_shrink_pow hse_lt ht_top (hu_top rfl), ht_sp, hu_fp.trans ht_fp,
                by rw [hind_eq]; unfold W6_C_OVERHEAD at hrec; exact top_rec_shrink_le hst1 hbody_le hst2 hse_le hge16 hrec,
                by rw [hind_eq]; unfold W6_C_OVERHEAD at hrec; exact top_rec_shrink_le hcy1 hbody_le hcy2 hse_le hge16 hrec⟩
            · simp only [↓reduceIte] at hst1 hcy1
              have hind_eq : w6C_TOP_ind s_len = w6C_TOP s_len := by
                unfold w6C_TOP_ind; rw [if_neg hs52, if_neg hs96, if_neg hs118, if_neg hs130]
              refine ⟨t, st1, cy1, valsOut, stOut, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
                ht_red, ht_span, ht_det, ht_lat, ht_Dout, htop_done_pow (ht_top rfl), ht_sp, ht_fp,
                by rw [hind_eq]; unfold W6_C_OVERHEAD at hrec; exact top_rec_done_le hst1 hbody_le hrec,
                by rw [hind_eq]; unfold W6_C_OVERHEAD at hrec; exact top_rec_done_le hcy1 hbody_le hrec⟩

/-- **Master Top-Level `fn_solve_block` Specification (`sp = 0 → sp = 0`, `2 ≤ s_len ≤ 170`)**:
Called directly by `w6EntryLoop` with `isTop = true` (`CTRL_CUR_IS_TOP = 1`).
Outputs the exact Gauss–Seidel Hermite log bound
`log(D[pos+1]/D[pos]) ≤ (lnGbCENat180 s_len + EPS_TOP_W8) / D24 + (1/s_len) * log(D[pos+s_len]/D[pos])`
in `≤ w6C_TOP s_len` steps and cycles! -/
theorem w6_solve_block_top_at {maxDim S a b p k n pos s_len : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114) (htIn : cfg.tInner = 25)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs155 : s_len ≤ 170) (hstop : pos + s_len ≤ n)
    (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_solve_block)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = 0#64)
    (hpos_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hs_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_CUR_S) = BitVec.ofNat 64 s_len)
    (htop_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_CUR_IS_TOP) = 1#64)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b pos)
    (hce : W6CEValid s (w6Heap p k a b) s_len) :
    let heap := w6Heap p k a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      Real.log (((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ≤
        ((lnGbCENat180 s_len + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ) +
        (1 : ℝ) / (s_len : ℝ) *
          Real.log (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = 0#64 ∧
      W6FramePreserved heap 0 s t ∧
      stp ≤ w6C_TOP s_len ∧ cy ≤ w6C_TOP s_len := by
  intro heap
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  obtain ⟨u, cPro, hu_pc, hu_28, hu_29, hu_30, hfw, hu_sp, hu_f0, hu_f1, hu_f2, hu_f8⟩ :=
    w6_sb_prologue_at hs hkp hp hs2 (by omega) (by decide : 0 ≤ 5) true s retPC hpc hx1 hx28 hx29 hsp_m hpos_m hs_m htop_m
  have hfp0 := w6_prologue_framePreserved (by decide : 0 ≤ 5) hsp_lt hfw
  obtain ⟨t, st1, cy1, valsOut, stOut, cBody, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
    _, _, ht_det, ht_lat, ht_Dout, ht_top, ht_sp, ht_fp, hst1, hcy1⟩ :=
    w6_sb_from6250_top_at hs hkp hp hb0 hb1 hb2 htIn hn hs2 hs155 hstop (by decide) (by decide)
      st0 vals u retPC hu_pc hu_28 hu_29
      ((hfp0.1 2 (by simp)).trans hslot2)
      ((hfp0.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
      hu_sp hu_f0 hu_f1 (by simpa only [↓reduceIte] using hu_f2) hu_f8 hret_even
      (hfw.realizes hreal hsp_lt) hview hbdry hconst hred0 (hfp0.ceValid (by omega) hce)
  have hD0_eq : D stOut ⟨pos, by omega⟩ = D st0 ⟨pos, by omega⟩ := ht_Dout ⟨pos, by omega⟩ (Or.inl le_rfl)
  have hDs_eq : D stOut ⟨pos + s_len, by omega⟩ = D st0 ⟨pos + s_len, by omega⟩ := ht_Dout ⟨pos + s_len, by omega⟩ (Or.inr le_rfl)
  dsimp only [caC] at ht_top; rw [dif_pos hstop, ← hD0_eq, ← hDs_eq] at ht_top
  have hlog := top_shrink_to_log_bound hs2 (by omega)
    (div_pos (by exact_mod_cast (ht_bdry.determinant ⟨pos + 1, by omega⟩).1) (by exact_mod_cast (ht_bdry.determinant ⟨pos, by omega⟩).1))
    (div_pos (by exact_mod_cast (ht_bdry.determinant ⟨pos + s_len, by omega⟩).1) (by exact_mod_cast (ht_bdry.determinant ⟨pos, by omega⟩).1))
    ht_top
  have hle := w6C_TOP_ind_le hs155
  have hge16 : 16 ≤ w6C_TOP s_len := (w6C_TOP_ind_ge16 s_len hs155).trans hle
  refine ⟨t, _, _, valsOut, stOut, cPro.trans cBody, ht_pc, ht_28, ht_29, ht_30.trans hu_30,
    ht_real, ht_view, ht_bdry, ht_const, ht_det, ht_lat, ht_Dout, hlog,
    ht_sp, hfp0.trans ht_fp, add16_mono_le hst1 hle hge16, add16_mono_le hcy1 hle hge16⟩

#print axioms w6_child_l0
#print axioms w6_child_l1
#print axioms w6_child_l2
#print axioms w6_child_l3
#print axioms w6_solve_block_top_at

end HermiteSVP.W6.Coroutine
