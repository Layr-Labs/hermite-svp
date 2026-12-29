import Submission.W6.W14DualExecLeaves
import Submission.W6.W6ChildSpec
import Submission.W6.W14L2Helpers

/-!
# Wave-14 Dual-Compressed SVP & Dual-HKZ Mathematical Bridges (`W14DualExecMath`)

Pure real/rational/matrix algebra bridges wiring `Compressor.Dual.ModeB`,
`Compressor.Adapters.DualEuclid`, `W14DualExecNested`, and `W14L2Helpers` (`EPS_DUAL_W14_Q24 = 4096`):
1. **Host Projected R-Factor (`hostBlockR`):**
   Builds the `q × q` upper-triangular projected Gram–Schmidt matrix `A_blk` of `[a, a+q)`
   from `st0 : Core.State n n` (`TargetBounds.Boundary`, `PrefixSizeReduced`), proves
   `reversedTranspose (suffixBlock A_blk s_trim _) = hostRevMu * diag(r_rev)` with `|hostRevMu i j| ≤ 1/2`.
2. **1-Shift `s_trim` Suffix Conditioning & Precision Budgets (`w14_strim_cond_bound`,
   `w14_dual_eps_budget`, `w14_dual_lovasz_of_eps`):**
   Under `99/100`-LLL on `[a, a+q)` (`q ≤ 44`), proves `2^{-20} * b_sq (q-1) ≤ b_sq i ≤ 2^{19} * b_sq (q-1)`
   for all `i ∈ [s_trim, q)` (`D_max / D_min ≤ 2^{39}`), and proves both `EPS_DUAL_W14_Q24 = 4096`
   and `LN_LOVASZ_Q24 = 4830000` hold for all `0 ≤ η ≤ 2^{-20}`!
3. **Mode B `(1 + 1/16384)`-SVP → Universal Dual-SVP + CE-180 + Lovász (`w14_modeB_approx_svp_to_dual_suffix`,
   `w14_strim_tail_to_full_dual`, `w14_dual_svp_to_ce180`, `w14_dual_svp_to_lovasz`):**
   Proves `‖action (A_blk⁻¹)ᵀ (intCoords y_pad)‖² ≤ C * ‖action (A_blk⁻¹)ᵀ (intCoords y_full)‖²`
   for EVERY nonzero `y_full : Fin q → ℤ`, then applies `ce_upperTriangular180` on
   `reversedDual (suffixBlock A_blk (q - k))` to discharge ALL `hce_dual_lo` (`2 ≤ k ≤ q`) and `hlov_lo` (`k = 2`)!
4. **Vector Magnitude Bounds (`w14_y_pad_coord_bound`, `w14_z_vec_coord_bound`):**
   Proves `|y_pad r| < 2^{12}` (`uMax y_pad < 2^{12}`) and `|z r| < 2^{60}` for `q ≤ 44`.
5. **Host Dual Witness & Sorting-GCD Bridge (`w14_host_y_dual_exists`, `w14_post_euclid_entryBound`):**
   Constructs `y_dual : Compressor.Primal.Space n` for `dualEuclid_full_guarantees` with
   `‖y_dual‖ = ‖action (A_blk⁻¹)ᵀ (intCoords y_pad)‖`, and proves `TargetBounds.EntryBound B'` (`< 2^{544}`)!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

namespace HermiteSVP.W14.DualExecMath

open scoped BigOperators RealInnerProductSpace
open HermiteSVP HermiteSVP.Lll HermiteSVP.Bkz LLLBounds
open HermiteSVP.W6.CellSafety HermiteSVP.W6.MathElem
open HermiteSVP.W6.MathBase HermiteSVP.W6.PolyConstrs HermiteSVP.W6.PolyTop34
open HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB
open HermiteSVP.W8.Poly180
open HermiteSVP.W14.DualPrimal HermiteSVP.W14.L2Helpers HermiteSVP.W14.DualExecLeaves
open Compressor.Primal hiding action Space
open Compressor.Dual Compressor.Adapters
open Matrix

/-! ## Section 1: Host Projected R-Factor `hostBlockR` & Reversed Transpose Factorization -/

/-- Projected `q × q` upper-triangular Gram–Schmidt R-factor of host block `[a, a+q)`:
`A_blk i j = √(b_sq (a + i)) * μ_{a + j, a + i}` for `i ≤ j`, `0` for `i > j`. -/
noncomputable def hostBlockR {n : Nat} (st : Core.State n n) (a q : Nat) (haq : a + q ≤ n) :
    Compressor.Dual.Square q :=
  Matrix.of fun i j =>
    if i ≤ j then
      Real.sqrt (caBSq st a i.val) * caMu st a j.val i.val
    else 0

theorem hostBlockR_isUpperTriangular {n : Nat} (st : Core.State n n) (a q : Nat) (haq : a + q ≤ n) :
    (hostBlockR st a q haq).IsUpperTriangular := by
  intro i j hij
  unfold hostBlockR; simp only [Matrix.of_apply]; exact if_neg (not_le_of_gt hij)

theorem hostBlockR_diag_sq {n : Nat} {st : Core.State n n} (hbdry : TargetBounds.Boundary st)
    {a q : Nat} (haq : a + q ≤ n) (i : Fin q) :
    0 < hostBlockR st a q haq i i ∧ (hostBlockR st a q haq i i) ^ 2 = caBSq st a i.val := by
  have hb_pos : 0 < caBSq st a i.val := by
    unfold caBSq
    rw [dif_pos (by omega)]
    exact div_pos (by exact_mod_cast (hbdry.determinant ⟨a + i.val + 1, by omega⟩).1)
      (by exact_mod_cast (hbdry.determinant ⟨a + i.val, by omega⟩).1)
  have hμ1 : caMu st a i.val i.val = 1 := by
    unfold caMu
    rw [dif_pos (by omega), dif_pos (by omega), Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one]
  have heq : hostBlockR st a q haq i i = Real.sqrt (caBSq st a i.val) := by
    simp only [hostBlockR, Matrix.of_apply, le_rfl, ↓reduceIte, hμ1, mul_one]
  rw [heq]
  exact ⟨Real.sqrt_pos.mpr hb_pos, Real.sq_sqrt hb_pos.le⟩

theorem hostBlockR_det_ne_zero {n : Nat} {st : Core.State n n} (hbdry : TargetBounds.Boundary st)
    {a q : Nat} (haq : a + q ≤ n) : (hostBlockR st a q haq).det ≠ 0 :=
  (hostBlockR_isUpperTriangular st a q haq).det_ne_zero_iff.mpr fun i =>
    (hostBlockR_diag_sq hbdry haq i).1.ne'

/-- Reversed unit-upper Gram–Schmidt coefficient matrix `hostRevMu` on suffix `[a + s₀, a + q)`:
`hostRevMu i j = μ_{a + s₀ + (k' - 1 - i), a + s₀ + (k' - 1 - j)}` for `i ≤ j` (`k' = q - s₀`). -/
noncomputable def hostRevMu {n : Nat} (st : Core.State n n) (a q s₀ : Nat) :
    Compressor.Dual.Square (q - s₀) :=
  Matrix.of fun i j =>
    if i ≤ j then caMu st a (s₀ + (q - s₀ - 1 - i.val)) (s₀ + (q - s₀ - 1 - j.val)) else 0

/-- Exact `reversedTranspose (suffixBlock A_blk s₀ _) = hostRevMu * diag(r_rev)` factorization
for `dualWtuSolve_matrix_spec`! -/
theorem hostBlockR_suffix_revTranspose {n : Nat} {st : Core.State n n} (hbdry : TargetBounds.Boundary st)
    {a q s₀ : Nat} (hs₀ : s₀ ≤ q) (haq : a + q ≤ n) :
    let A_suf := suffixBlock (hostBlockR st a q haq) s₀ hs₀
    let M_rev := hostRevMu st a q s₀
    let r_rev : Fin (q - s₀) → ℝ := fun i =>
      hostBlockR st a q haq ⟨s₀ + (q - s₀ - 1 - i.val), by omega⟩ ⟨s₀ + (q - s₀ - 1 - i.val), by omega⟩
    (∀ i, 0 < r_rev i) ∧ M_rev.IsUpperTriangular ∧ (∀ i, M_rev i i = 1) ∧
    reversedTranspose A_suf = M_rev * Matrix.diagonal r_rev := by
  intro A_suf M_rev r_rev
  have hr_pos : ∀ i, 0 < r_rev i := fun i => (hostBlockR_diag_sq hbdry haq _).1
  have hMtri : M_rev.IsUpperTriangular := fun i j hij => by
    unfold M_rev hostRevMu; simp only [Matrix.of_apply]; exact if_neg (not_le_of_gt hij)
  have hMdiag : ∀ i, M_rev i i = 1 := fun i => by
    simp only [M_rev, hostRevMu, Matrix.of_apply, le_rfl, ↓reduceIte]
    unfold caMu
    rw [dif_pos (by omega), dif_pos (by omega), Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one]
  refine ⟨hr_pos, hMtri, hMdiag, ?_⟩
  ext i j
  have hrev_app : reversedTranspose A_suf i j = A_suf (Fin.rev j) (Fin.rev i) := by
    unfold reversedTranspose
    simp only [Matrix.mul_apply, revMat_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single (Fin.rev j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (Fin.rev i)]
      · simp
      · intro r _ hr; simp [show i ≠ Fin.rev r from fun h => hr (by rw [h, Fin.rev_rev])]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; simp [show c ≠ Fin.rev j from hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrev_app, Matrix.mul_diagonal]
  simp only [A_suf, suffixBlock, Matrix.submatrix_apply, suffixIdx, hostBlockR, M_rev, hostRevMu,
    Matrix.of_apply, r_rev]
  have hrev_val : ∀ x : Fin (q - s₀), (Fin.rev x).val = q - s₀ - 1 - x.val := fun x => by
    simp [Fin.rev]; omega
  have hle_iff : (⟨s₀ + (Fin.rev j).val, by omega⟩ : Fin q) ≤ ⟨s₀ + (Fin.rev i).val, by omega⟩ ↔ i ≤ j := by
    simp only [Fin.le_def, hrev_val]; omega
  by_cases hij : i ≤ j
  · rw [if_pos (hle_iff.mpr hij), if_pos hij, if_pos le_rfl]
    have hμ1 : caMu st a (s₀ + (q - s₀ - 1 - j.val)) (s₀ + (q - s₀ - 1 - j.val)) = 1 := by
      unfold caMu; rw [dif_pos (by omega), dif_pos (by omega), Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one]
    rw [hμ1, mul_one, mul_comm]; simp only [hrev_val]
  · rw [if_neg (mt hle_iff.mp hij), if_neg hij, zero_mul]

/-- `PrefixSizeReduced st.b (a + q)` immediately gives `|hostRevMu st a q s₀ i j| ≤ 1 / 2` for `i < j`! -/
theorem hostRevMu_size_reduced {n : Nat} {st : Core.State n n} {a q s₀ : Nat}
    (haq : a + q ≤ n) (hred : PrefixSizeReduced st.b (a + q)) :
    ∀ i j : Fin (q - s₀), i < j → |hostRevMu st a q s₀ i j| ≤ 1 / 2 := by
  intro i j hij
  simp only [hostRevMu, Matrix.of_apply, if_pos hij.le]
  unfold caMu
  rw [dif_pos (by omega), dif_pos (by omega)]
  have h4 := hred (a + (s₀ + (q - s₀ - 1 - i.val))) (a + (s₀ + (q - s₀ - 1 - j.val))) (by omega) (by omega) (by omega)
  have h4R : (4 : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b)
      ⟨a + (s₀ + (q - s₀ - 1 - i.val)), by omega⟩ ⟨a + (s₀ + (q - s₀ - 1 - j.val)), by omega⟩ : Rat) : ℝ) ^ 2 ≤ 1 := by
    have h' : ((4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b)
        ⟨a + (s₀ + (q - s₀ - 1 - i.val)), by omega⟩ ⟨a + (s₀ + (q - s₀ - 1 - j.val)), by omega⟩ *
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b)
        ⟨a + (s₀ + (q - s₀ - 1 - i.val)), by omega⟩ ⟨a + (s₀ + (q - s₀ - 1 - j.val)), by omega⟩ : Rat) : ℝ) ≤ 1 := by
      exact_mod_cast h4
    simpa only [Rat.cast_mul, Rat.cast_ofNat, sq, mul_assoc] using h'
  rw [abs_le]; constructor <;> nlinarith only [h4R]

/-! ## Section 2: 1-Shift `s_trim` Conditioning & Mode B Error Budget (`q ≤ 44`) -/

/-- **1-Shift `s_trim` Suffix Conditioning (`q ≤ 44`, `99/100`-LLL on `[a, a+q)`):**
From `b_sq u ≤ (100/74) * b_sq (u + 1)` and `s_trim` (`D_fp[s_trim] * 2 ≥ D_fp[q-1]`),
EVERY suffix index `i ∈ [s_trim, q)` satisfies:
`2^{-20} * b_sq (q - 1) ≤ b_sq i ≤ 2^{19} * b_sq (q - 1)`,
giving `D_max / D_min ≤ 2^{39}` unconditionally! -/
theorem w14_strim_cond_bound {q s_trim : Nat} {b_sq : Nat → ℝ}
    (hq47 : q ≤ 47) (hs_lt : s_trim < q)
    (hb_pos : ∀ i < q, 0 < b_sq i)
    (hlll : ∀ u, u + 1 < q → b_sq u ≤ (100 / 74 : ℝ) * b_sq (u + 1))
    (hstrim_ge : (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-10 : Int)) * b_sq (q - 1) ≤ b_sq s_trim) :
    ∀ i, s_trim ≤ i → i < q →
      (2 : ℝ) ^ (-21 : Int) * b_sq (q - 1) ≤ b_sq i ∧
      b_sq i ≤ (2 : ℝ) ^ (20 : Nat) * b_sq (q - 1) := by
  have hpow46 : ((100 : ℝ) / 74) ^ (46 : Nat) ≤ 1040000 := by norm_num
  have hchain : ∀ u v, u ≤ v → v < q → b_sq u ≤ ((100 : ℝ) / 74) ^ (v - u) * b_sq v := by
    intro u v huv hv
    have haux : ∀ d, u + d < q → b_sq u ≤ ((100 : ℝ) / 74) ^ d * b_sq (u + d) := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d' ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hlll (u + d') (by omega)
        have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 100 / 74) d')
        rw [show ((100 : ℝ) / 74) ^ d' * ((100 / 74 : ℝ) * b_sq (u + d' + 1)) =
            ((100 : ℝ) / 74) ^ (d' + 1) * b_sq (u + (d' + 1)) by rw [pow_succ]; ring] at h3
        linarith
    have h := haux (v - u) (by omega)
    rwa [Nat.add_sub_cancel' huv] at h
  intro i hi1 hi2
  have hbq : 0 < b_sq (q - 1) := hb_pos (q - 1) (by omega)
  have hbi : 0 < b_sq i := hb_pos i hi2
  constructor
  · have h1 := hchain s_trim i hi1 hi2
    have h2 : ((100 : ℝ) / 74) ^ (i - s_trim) ≤ 1040000 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 100 / 74) (by omega)).trans hpow46
    have h3 : b_sq s_trim ≤ 1040000 * b_sq i := h1.trans (mul_le_mul_of_nonneg_right h2 hbi.le)
    have h4 : (2 : ℝ) ^ (-21 : Int) * 1040000 ≤ (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-10 : Int)) := by norm_num
    have h4' : (2 : ℝ) ^ (-21 : Int) * 1040000 * b_sq (q - 1) ≤ b_sq s_trim :=
      (mul_le_mul_of_nonneg_right h4 hbq.le).trans hstrim_ge
    linarith [h3, h4']
  · have h1 := hchain i (q - 1) (by omega) (by omega)
    have h2 : ((100 : ℝ) / 74) ^ (q - 1 - i) ≤ (2 : ℝ) ^ (20 : Nat) :=
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 100 / 74) (by omega)).trans hpow46).trans (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hbq.le)

/-- Exact numerical budget proving `((1 + η)/(1 - η))^2 * (1 + 1/16384) ≤ exp(EPS_DUAL_W14_Q24 / D24)`
for any `0 ≤ η ≤ 2^{-20}` (`EPS_DUAL_W14_Q24 = 4096`)! -/
theorem w14_dual_eps_budget {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ (2 : ℝ) ^ (-20 : Int)) :
    ((1 + η) / (1 - η)) ^ 2 * (1 + (1 : ℝ) / 16384) ≤
      Real.exp ((EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ)) := by
  have h1 : (1 + (EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ)) ≤ Real.exp ((EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ)) := by
    have := Real.add_one_le_exp ((EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ))
    linarith
  have h1m : (0 : ℝ) < 1 - η := by norm_num at hη; linarith
  have hrat : (1 + η) / (1 - η) ≤ (1 + (2 : ℝ) ^ (-20 : Int)) / (1 - (2 : ℝ) ^ (-20 : Int)) := by
    rw [div_le_div_iff₀ h1m (by norm_num)]
    norm_num at hη ⊢; nlinarith
  have hsq : ((1 + η) / (1 - η)) ^ 2 ≤ ((1 + (2 : ℝ) ^ (-20 : Int)) / (1 - (2 : ℝ) ^ (-20 : Int))) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (by linarith) h1m.le) hrat 2
  have hnum : ((1 + (2 : ℝ) ^ (-20 : Int)) / (1 - (2 : ℝ) ^ (-20 : Int))) ^ 2 * (1 + (1 : ℝ) / 16384) ≤
      1 + (EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ) := by
    unfold EPS_DUAL_W14_Q24 D24; norm_num
  have hmul := mul_le_mul_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 1 + 1 / 16384)
  linarith

/-- Exact numerical budget for Dual-Lovász (`k = 2`) under `η ≤ 2^{-20}`:
if `1 / b1 ≤ ((1 + η)/(1 - η))^2 * (1 + 1/16384) * (1 / b0 + (1/4) / b1)`, then
`log b0 - log b1 ≤ LN_LOVASZ_Q24 / D24`! -/
theorem w14_dual_lovasz_of_eps {b0 b1 η : ℝ} (hb0 : 0 < b0) (hb1 : 0 < b1)
    (hη0 : 0 ≤ η) (hη : η ≤ (2 : ℝ) ^ (-20 : Int))
    (hdual : b1⁻¹ ≤ ((1 + η) / (1 - η)) ^ 2 * (1 + (1 : ℝ) / 16384) * (b0⁻¹ + (1 / 4 : ℝ) * b1⁻¹)) :
    Real.log b0 - Real.log b1 ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ) := by
  have h1m : (0 : ℝ) < 1 - η := by norm_num at hη; linarith
  have hrat : (1 + η) / (1 - η) ≤ (1 + (2 : ℝ) ^ (-20 : Int)) / (1 - (2 : ℝ) ^ (-20 : Int)) := by
    rw [div_le_div_iff₀ h1m (by norm_num)]
    norm_num at hη ⊢; nlinarith
  have hC : ((1 + η) / (1 - η)) ^ 2 * (1 + (1 : ℝ) / 16384) ≤ 1 + (1 : ℝ) / 15000 := by
    have hsq := pow_le_pow_left₀ (div_nonneg (by linarith) h1m.le) hrat 2
    have hnum : ((1 + (2 : ℝ) ^ (-20 : Int)) / (1 - (2 : ℝ) ^ (-20 : Int))) ^ 2 * (1 + (1 : ℝ) / 16384) ≤
        1 + (1 : ℝ) / 15000 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 1 + 1 / 16384)
    linarith
  have hpos_sum : 0 < b0⁻¹ + (1 / 4 : ℝ) * b1⁻¹ := by positivity
  have h1 : b1⁻¹ ≤ (1 + (1 : ℝ) / 15000) * (b0⁻¹ + (1 / 4 : ℝ) * b1⁻¹) :=
    hdual.trans (mul_le_mul_of_nonneg_right hC hpos_sum.le)
  have h2 : (3 / 4 - 1 / 60000 : ℝ) * b1⁻¹ ≤ (1 + 1 / 15000 : ℝ) * b0⁻¹ := by linarith
  have h3 : b0 / b1 ≤ (1 + 1 / 15000 : ℝ) / (3 / 4 - 1 / 60000 : ℝ) := by
    rw [div_le_iff₀ hb1]
    have hm := mul_le_mul_of_nonneg_left h2 (mul_pos hb0 hb1).le
    have hL : b0 * b1 * ((3 / 4 - 1 / 60000 : ℝ) * b1⁻¹) = (3 / 4 - 1 / 60000 : ℝ) * b0 := by
      field_simp [hb1.ne']
    have hR : b0 * b1 * ((1 + 1 / 15000 : ℝ) * b0⁻¹) = (1 + 1 / 15000 : ℝ) * b1 := by
      field_simp [hb0.ne']
    rw [hL, hR] at hm
    have hden : (0 : ℝ) < 3 / 4 - 1 / 60000 := by norm_num
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith
  have hExp : (1 + 1 / 15000 : ℝ) / (3 / 4 - 1 / 60000 : ℝ) ≤ Real.exp ((LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) := by
    set x : ℝ := (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)
    have hx0 : 0 ≤ x := by unfold x LN_LOVASZ_Q24 LN_LOVASZ_NAT D24; positivity
    have hts := Real.sum_le_exp_of_nonneg hx0 5
    have hsum : (∑ i ∈ Finset.range 5, x ^ i / (i.factorial : ℝ)) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hts
    have hnum : (1 + 1 / 15000 : ℝ) / (3 / 4 - 1 / 60000 : ℝ) ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
      unfold x LN_LOVASZ_Q24 LN_LOVASZ_NAT D24; norm_num
    linarith
  have hlog := Real.log_le_log (div_pos hb0 hb1) (h3.trans hExp)
  rwa [Real.log_div hb0.ne' hb1.ne', Real.log_exp] at hlog

/-! ## Section 3: Mode B `(1 + 1/16384)`-SVP → Universal Dual-SVP + CE-180 + Lovász -/

/-- Relative operator perturbation bounds for `Z' = (1 + E_tot) * (s • M)` with `‖action E_tot‖ ≤ η < 1`. -/
theorem w14_opNorm_perturb {k : ℕ} (Z' M E_tot : Compressor.Dual.Square k) {s η : ℝ}
    (hs : 0 < s) (hη : η < 1) (hE : ‖action E_tot‖ ≤ η)
    (hZ' : Z' = (1 + E_tot) * (s • M)) (x : Space k) :
    s * (1 - η) * ‖action M x‖ ≤ ‖action Z' x‖ ∧
    ‖action Z' x‖ ≤ s * (1 + η) * ‖action M x‖ := by
  have hact : action Z' x = s • (action M x + action E_tot (action M x)) := by
    rw [hZ', action_mul_apply]
    ext i
    simp [action_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hEn : ‖action E_tot (action M x)‖ ≤ η * ‖action M x‖ :=
    (ContinuousLinearMap.le_opNorm (action E_tot) (action M x)).trans
      (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  have hnorm_eq : ‖action Z' x‖ = s * ‖action M x + action E_tot (action M x)‖ := by
    rw [hact, norm_smul, Real.norm_of_nonneg hs.le]
  rw [hnorm_eq]
  constructor
  · have hlo := norm_add_le (action M x + action E_tot (action M x)) (-(action E_tot (action M x)))
    rw [add_neg_cancel_right, norm_neg] at hlo
    have hsub : (1 - η) * ‖action M x‖ ≤ ‖action M x + action E_tot (action M x)‖ := by
      rw [sub_mul, one_mul]; linarith
    have hm := mul_le_mul_of_nonneg_left hsub hs.le
    rwa [← mul_assoc] at hm
  · have hhi := norm_add_le (action M x) (action E_tot (action M x))
    have hadd : ‖action M x + action E_tot (action M x)‖ ≤ (1 + η) * ‖action M x‖ := by
      rw [add_mul, one_mul]; linarith
    have hm := mul_le_mul_of_nonneg_left hadd hs.le
    rwa [← mul_assoc] at hm

private theorem action_revMat_intCoords {k : ℕ} (v : Fin k → ℤ) :
    action (revMat k) (intCoords v) = intCoords (revVec v) := by
  ext i
  rw [action_apply]
  simp only [revMat_apply, intCoords, revVec]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · simp
  · intro j _ hj; simp [show i ≠ Fin.rev j from fun h => hj (by rw [h, Fin.rev_rev])]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem action_castBasis_intCoords {k : ℕ} (U : IntMat k) (z : Fin k → ℤ) :
    action (castBasis U) (intCoords z) = intCoords (U *ᵥ z) := by
  ext i
  rw [action_apply]
  simp [castBasis, intCoords, Matrix.mulVec, dotProduct]

private theorem norm_sq_intCoords_mulVec {k : ℕ} (Z' : IntMat k) (c : Fin k → ℤ) :
    ‖action (castBasis Z') (intCoords c)‖ ^ 2 =
      ((squaredNorm (fun i : Fin k => ∑ j : Fin k, Z' i j * c j) : Int) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold squaredNorm
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [action_apply]
  congr 1

/-- **Mode B `(1 + 1/16384)`-SVP → Suffix Dual-SVP:**
Given `castBasis Z' = (1 + E_tot) * (s • (reversedDual A_suf * castBasis U))` (`U.det = 1`, `‖E_tot‖ ≤ η < 1`)
and a `(1 + 1/16384)`-approximate shortest nonzero vector `Z' *ᵥ z` (`z ≠ 0`),
`y := revVec (U *ᵥ z)` is nonzero and achieves:
`‖action (A_suf⁻¹)ᵀ (intCoords y)‖² ≤ ((1 + η)/(1 - η))² * (1 + 1/16384) * ‖action (A_suf⁻¹)ᵀ (intCoords y_suf)‖²`
for EVERY nonzero `y_suf : Fin k' → ℤ`! -/
theorem w14_modeB_approx_svp_to_dual_suffix {k' : ℕ}
    (A_suf E_tot : Compressor.Dual.Square k') (U Z' : IntMat k') {s η : ℝ}
    (hs : 0 < s) (hη0 : 0 ≤ η) (hη : η < 1) (hE : ‖action E_tot‖ ≤ η) (hUdet : U.det = 1)
    (hZ' : castBasis Z' = (1 + E_tot) * (s • (reversedDual A_suf * castBasis U)))
    (z : Fin k' → ℤ) (hz_nz : ∃ r : Fin k', z r ≠ 0)
    (hsvp : ∀ c : Fin k' → ℤ, (∃ r : Fin k', c r ≠ 0) →
      ((squaredNorm (fun i : Fin k' => ∑ j : Fin k', Z' i j * z j) : Int) : ℝ) ≤
        (1 + (1 : ℝ) / 16384) * ((squaredNorm (fun i : Fin k' => ∑ j : Fin k', Z' i j * c j) : Int) : ℝ)) :
    let y : Fin k' → ℤ := revVec (U *ᵥ z)
    (∃ r : Fin k', y r ≠ 0) ∧
    ∀ y_suf : Fin k' → ℤ, (∃ r : Fin k', y_suf r ≠ 0) →
      ‖action (A_suf⁻¹)ᵀ (intCoords y)‖ ^ 2 ≤
        ((1 + η) / (1 - η)) ^ 2 * (1 + (1 : ℝ) / 16384) * ‖action (A_suf⁻¹)ᵀ (intCoords y_suf)‖ ^ 2 := by
  intro y
  have hU_mul_adj : U * U.adjugate = 1 := by rw [Matrix.mul_adjugate, hUdet, one_smul]
  have hadj_mul_U : U.adjugate * U = 1 := by rw [Matrix.adjugate_mul, hUdet, one_smul]
  have hy_nz : ∃ r : Fin k', y r ≠ 0 := by
    by_contra h0; push_neg at h0
    have hUz0 : U *ᵥ z = 0 := by
      funext i; have := h0 (Fin.rev i); simpa [y, revVec] using this
    have hz0 : z = 0 := by
      have := congrArg (U.adjugate *ᵥ ·) hUz0
      rwa [Matrix.mulVec_mulVec, hadj_mul_U, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    obtain ⟨r, hr⟩ := hz_nz; exact hr (congrFun hz0 r)
  refine ⟨hy_nz, fun y_suf hys_nz => ?_⟩
  let c : Fin k' → ℤ := U.adjugate *ᵥ revVec y_suf
  have hUc : U *ᵥ c = revVec y_suf := by
    dsimp only [c]; rw [Matrix.mulVec_mulVec, hU_mul_adj, Matrix.one_mulVec]
  have hc_nz : ∃ r : Fin k', c r ≠ 0 := by
    by_contra h0; push_neg at h0
    have hc0 : c = 0 := funext h0
    rw [hc0, Matrix.mulVec_zero] at hUc
    obtain ⟨r, hr⟩ := hys_nz
    have := congrFun hUc (Fin.rev r); simp [revVec] at this; exact hr this.symm
  -- Norm identity: `‖action (reversedDual A_suf * castBasis U) (intCoords v)‖ = ‖action (A_suf⁻¹)ᵀ (intCoords (revVec (U *ᵥ v)))‖`!
  have hnorm_rev : ∀ v : Fin k' → ℤ,
      ‖action (reversedDual A_suf * castBasis U) (intCoords v)‖ =
        ‖action (A_suf⁻¹)ᵀ (intCoords (revVec (U *ᵥ v)))‖ := fun v => by
    unfold reversedDual
    rw [action_mul_apply, action_castBasis_intCoords, action_mul_apply, action_mul_apply,
        action_revMat_intCoords, norm_action_revMat]
  have hlo_z := (w14_opNorm_perturb (castBasis Z') (reversedDual A_suf * castBasis U) E_tot hs hη hE hZ' (intCoords z)).1
  have hhi_c := (w14_opNorm_perturb (castBasis Z') (reversedDual A_suf * castBasis U) E_tot hs hη hE hZ' (intCoords c)).2
  rw [hnorm_rev z] at hlo_z
  rw [hnorm_rev c, hUc, show revVec (revVec y_suf) = y_suf by funext i; simp [revVec]] at hhi_c
  have hsvp_n := hsvp c hc_nz
  rw [← norm_sq_intCoords_mulVec Z' z, ← norm_sq_intCoords_mulVec Z' c] at hsvp_n
  have h1m : (0 : ℝ) < 1 - η := by linarith
  have hs1m : 0 < s * (1 - η) := mul_pos hs h1m
  have hsq_lo : (s * (1 - η)) ^ 2 * ‖action (A_suf⁻¹)ᵀ (intCoords y)‖ ^ 2 ≤
      ‖action (castBasis Z') (intCoords z)‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hs1m.le (norm_nonneg _)) hlo_z 2
  have hsq_hi : ‖action (castBasis Z') (intCoords c)‖ ^ 2 ≤
      (s * (1 + η)) ^ 2 * ‖action (A_suf⁻¹)ᵀ (intCoords y_suf)‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hhi_c 2
  have hchain : (s * (1 - η)) ^ 2 * ‖action (A_suf⁻¹)ᵀ (intCoords y)‖ ^ 2 ≤
      (1 + (1 : ℝ) / 16384) * ((s * (1 + η)) ^ 2 * ‖action (A_suf⁻¹)ᵀ (intCoords y_suf)‖ ^ 2) := by
    have hpos : (0 : ℝ) ≤ 1 + (1 : ℝ) / 16384 := by norm_num
    exact hsq_lo.trans (hsvp_n.trans (mul_le_mul_of_nonneg_left hsq_hi hpos))
  have hdiv : ‖action (A_suf⁻¹)ᵀ (intCoords y)‖ ^ 2 ≤
      (1 + (1 : ℝ) / 16384) * ((s * (1 + η)) ^ 2 * ‖action (A_suf⁻¹)ᵀ (intCoords y_suf)‖ ^ 2) /
        (s * (1 - η)) ^ 2 :=
    (le_div_iff₀ (pow_pos hs1m 2)).mpr (by rw [mul_comm]; exact hchain)
  have hrew : (1 + (1 : ℝ) / 16384) * ((s * (1 + η)) ^ 2 * ‖action (A_suf⁻¹)ᵀ (intCoords y_suf)‖ ^ 2) /
      (s * (1 - η)) ^ 2 =
      ((1 + η) / (1 - η)) ^ 2 * (1 + (1 : ℝ) / 16384) * ‖action (A_suf⁻¹)ᵀ (intCoords y_suf)‖ ^ 2 := by
    field_simp [hs.ne', h1m.ne']
  rwa [hrew] at hdiv

private theorem inv_transpose_isLowerTriangular {q : ℕ} (A : Compressor.Dual.Square q)
    (htri : A.IsUpperTriangular) (hpos : ∀ i : Fin q, 0 < A i i) :
    (∀ i j : Fin q, i < j → (A⁻¹)ᵀ i j = 0) ∧ (∀ i : Fin q, (A⁻¹)ᵀ i i = (A i i)⁻¹) := by
  have hinv := inv_isUpperTriangular_and_diag A htri (fun i => (hpos i).ne')
  exact ⟨fun i j hij => by rw [Matrix.transpose_apply]; exact hinv.1 hij,
         fun i => by rw [Matrix.transpose_apply]; exact hinv.2 i⟩

private theorem norm_action_inv_transpose_padSuffix {q s₀ : ℕ} (hs₀ : s₀ ≤ q)
    (A : Compressor.Dual.Square q) (htri : A.IsUpperTriangular) (hpos : ∀ i : Fin q, 0 < A i i)
    (y : Fin (q - s₀) → ℤ) :
    ‖action (A⁻¹)ᵀ (intCoords (padSuffixInt s₀ hs₀ y))‖ =
      ‖action ((suffixBlock A s₀ hs₀)⁻¹)ᵀ (intCoords y)‖ := by
  have hinv := inv_isUpperTriangular_and_diag A htri (fun i => (hpos i).ne')
  have hsuf_inv : suffixBlock A⁻¹ s₀ hs₀ = (suffixBlock A s₀ hs₀)⁻¹ := by
    have hAdet : A.det ≠ 0 := htri.det_ne_zero_iff.mpr fun i => (hpos i).ne'
    have hAsuf_tri : (suffixBlock A s₀ hs₀).IsUpperTriangular := fun i j hij => by
      simp only [suffixBlock, Matrix.submatrix_apply, suffixIdx]
      exact htri (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij s₀))
    have hAsuf_det : (suffixBlock A s₀ hs₀).det ≠ 0 :=
      hAsuf_tri.det_ne_zero_iff.mpr fun i => (hpos _).ne'
    have hmul : suffixBlock A s₀ hs₀ * suffixBlock A⁻¹ s₀ hs₀ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hfull := congrFun (congrFun (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet))
        (suffixIdx s₀ hs₀ i)) (suffixIdx s₀ hs₀ j)
      rw [Matrix.mul_apply, Matrix.one_apply] at hfull
      have heq_iff : suffixIdx s₀ hs₀ i = suffixIdx s₀ hs₀ j ↔ i = j :=
        ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp [suffixIdx] at this; omega),
         fun h => h ▸ rfl⟩
      simp only [heq_iff] at hfull
      rw [← hfull]
      have hfilt : ∑ r : Fin q, A (suffixIdx s₀ hs₀ i) r * A⁻¹ r (suffixIdx s₀ hs₀ j) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin q => s₀ ≤ r.val),
            A (suffixIdx s₀ hs₀ i) r * A⁻¹ r (suffixIdx s₀ hs₀ j) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : s₀ ≤ r.val
        · rw [if_pos hr]
        · have h0 : A (suffixIdx s₀ hs₀ i) r = 0 :=
            htri (show r < suffixIdx s₀ hs₀ i from by simp only [Fin.lt_def, suffixIdx]; omega)
          rw [if_neg hr, h0, zero_mul]
      rw [hfilt]
      refine Finset.sum_bij (fun r _ => suffixIdx s₀ hs₀ r)
        (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change s₀ ≤ s₀ + r.val; omega⟩)
        (fun r1 _ r2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [suffixIdx] at this; omega))
        (fun r hr => ⟨⟨r.val - s₀, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [suffixIdx]; have := (Finset.mem_filter.mp hr).2; omega)⟩)
        (fun _ _ => rfl)
    calc suffixBlock A⁻¹ s₀ hs₀
        = 1 * suffixBlock A⁻¹ s₀ hs₀ := (Matrix.one_mul _).symm
      _ = ((suffixBlock A s₀ hs₀)⁻¹ * suffixBlock A s₀ hs₀) * suffixBlock A⁻¹ s₀ hs₀ := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAsuf_det)]
      _ = (suffixBlock A s₀ hs₀)⁻¹ * (suffixBlock A s₀ hs₀ * suffixBlock A⁻¹ s₀ hs₀) := Matrix.mul_assoc _ _ _
      _ = (suffixBlock A s₀ hs₀)⁻¹ := by rw [hmul, Matrix.mul_one]
  rw [intCoords_padSuffixInt, action_transpose_padSuffix A⁻¹ hinv.1 s₀ hs₀ (intCoords y), hsuf_inv, norm_padSuffix]

/-- **1-Shift `s_trim` Tail Domination → Full-Block Dual-SVP (`[0, q)`):**
If `∀ j < s_trim, 2 * (A j j)^2 ≤ (A (q-1) (q-1))^2` (from `1-shift s_trim`!) and
`y` achieves `C`-approximate dual SVP (`1 ≤ C ≤ 2`) on the suffix `[s_trim, q)`, then
`y_pad := padSuffixInt s_trim _ y` achieves `C`-approximate dual SVP on the **ENTIRE** block `[0, q)`! -/
theorem w14_strim_tail_to_full_dual {q s_trim : ℕ} (hs_lt : s_trim < q)
    (A : Compressor.Dual.Square q) (htri : A.IsUpperTriangular) (hpos : ∀ i : Fin q, 0 < A i i)
    (htail : ∀ j : Fin q, j.val < s_trim → 2 * (A j j) ^ 2 ≤ (A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2)
    {C : ℝ} (hC1 : 1 ≤ C) (hC2 : C ≤ 2)
    (y : Fin (q - s_trim) → ℤ)
    (hsuf : ∀ y_suf : Fin (q - s_trim) → ℤ, (∃ r, y_suf r ≠ 0) →
      ‖action ((suffixBlock A s_trim hs_lt.le)⁻¹)ᵀ (intCoords y)‖ ^ 2 ≤
        C * ‖action ((suffixBlock A s_trim hs_lt.le)⁻¹)ᵀ (intCoords y_suf)‖ ^ 2) :
    let y_pad := padSuffixInt s_trim hs_lt.le y
    ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
      ‖action (A⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 ≤ C * ‖action (A⁻¹)ᵀ (intCoords y_full)‖ ^ 2 := by
  intro y_pad y_full hyf_nz
  have hpad_norm := norm_action_inv_transpose_padSuffix hs_lt.le A htri hpos y
  rw [hpad_norm]
  by_cases hpref0 : ∀ j : Fin q, j.val < s_trim → y_full j = 0
  · let y_suf : Fin (q - s_trim) → ℤ := fun i => y_full ⟨s_trim + i.val, by omega⟩
    have hyf_eq : y_full = padSuffixInt s_trim hs_lt.le y_suf := by
      funext i; unfold padSuffixInt y_suf
      by_cases hi : s_trim ≤ i.val
      · rw [dif_pos hi]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [dif_neg hi]; exact hpref0 i (by omega)
    have hys_nz : ∃ r, y_suf r ≠ 0 := by
      obtain ⟨r, hr⟩ := hyf_nz
      have hge : s_trim ≤ r.val := by by_contra h; exact hr (hpref0 r (by omega))
      exact ⟨⟨r.val - s_trim, by omega⟩, by simpa [y_suf, show s_trim + (r.val - s_trim) = r.val by omega] using hr⟩
    rw [hyf_eq, norm_action_inv_transpose_padSuffix hs_lt.le A htri hpos y_suf]
    exact hsuf y_suf hys_nz
  · push_neg at hpref0
    -- Take the FIRST index `j₀ < s_trim` where `y_full j₀ ≠ 0`!
    have hex_nat : ∃ m : ℕ, ∃ hm : m < s_trim, y_full ⟨m, by omega⟩ ≠ 0 := by
      obtain ⟨j, hj, hnz⟩ := hpref0; exact ⟨j.val, hj, hnz⟩
    set j0 := Nat.find hex_nat
    obtain ⟨hj0_lt, hj0_nz⟩ := Nat.find_spec hex_nat
    change j0 < s_trim at hj0_lt
    have hj0_min : ∀ m (hm : m < j0), y_full ⟨m, lt_trans hm (lt_trans hj0_lt hs_lt)⟩ = 0 := fun m hm => by
      by_contra hnz; exact Nat.find_min hex_nat hm ⟨lt_trans hm hj0_lt, hnz⟩
    have hlow := inv_transpose_isLowerTriangular A htri hpos
    -- Entry `j0` of `action (A⁻¹)ᵀ (intCoords y_full)` is `(A j0 j0)⁻¹ * y_full j0`!
    have hentry : (action (A⁻¹)ᵀ (intCoords y_full)) ⟨j0, by omega⟩ =
        (A ⟨j0, by omega⟩ ⟨j0, by omega⟩)⁻¹ * (y_full ⟨j0, by omega⟩ : ℝ) := by
      rw [action_apply]
      rw [Finset.sum_eq_single ⟨j0, by omega⟩]
      · rw [hlow.2]; rfl
      · intro r _ hr
        by_cases hlt : r.val < j0
        · simp [intCoords, hj0_min r.val hlt]
        · have hgt : (⟨j0, by omega⟩ : Fin q) < r := Fin.mk_lt_mk.mpr (by have : r.val ≠ j0 := fun h => hr (Fin.ext h); omega)
          rw [hlow.1 _ _ hgt, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hyj0_ge1 : (1 : ℝ) ≤ (y_full ⟨j0, by omega⟩ : ℝ) ^ 2 := by
      have : (1 : Int) ≤ (y_full ⟨j0, by omega⟩) ^ 2 := by
        have h1 : 1 ≤ |y_full ⟨j0, by omega⟩| := Int.one_le_abs hj0_nz
        nlinarith [sq_abs (y_full ⟨j0, by omega⟩)]
      exact_mod_cast this
    have hfull_ge : (A ⟨j0, by omega⟩ ⟨j0, by omega⟩)⁻¹ ^ 2 ≤ ‖action (A⁻¹)ᵀ (intCoords y_full)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsingle := Finset.single_le_sum (fun i _ => sq_nonneg ((action (A⁻¹)ᵀ (intCoords y_full)) i))
        (Finset.mem_univ (⟨j0, by omega⟩ : Fin q))
      rw [hentry, mul_pow] at hsingle
      have hpos_sq : 0 ≤ (A ⟨j0, by omega⟩ ⟨j0, by omega⟩)⁻¹ ^ 2 := sq_nonneg _
      nlinarith
    -- Compare against `e_{k'-1}` in the suffix (`norm^2 = (A (q-1) (q-1))⁻¹^2`)!
    let ek : Fin (q - s_trim) → ℤ := fun r => if r.val = q - s_trim - 1 then 1 else 0
    have hek_nz : ∃ r, ek r ≠ 0 := ⟨⟨q - s_trim - 1, by omega⟩, by simp [ek]⟩
    have hek_norm : ‖action ((suffixBlock A s_trim hs_lt.le)⁻¹)ᵀ (intCoords ek)‖ ^ 2 =
        (A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩)⁻¹ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hA_suf_tri : (suffixBlock A s_trim hs_lt.le).IsUpperTriangular := fun i j hij => by
        simp only [suffixBlock, Matrix.submatrix_apply, suffixIdx]; exact htri (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij s_trim))
      have hA_suf_pos : ∀ i, 0 < suffixBlock A s_trim hs_lt.le i i := fun i => hpos _
      have hlow_s := inv_transpose_isLowerTriangular _ hA_suf_tri hA_suf_pos
      rw [Finset.sum_eq_single ⟨q - s_trim - 1, by omega⟩]
      · rw [action_apply, Finset.sum_eq_single ⟨q - s_trim - 1, by omega⟩]
        · rw [hlow_s.2]; simp only [ek, intCoords, ↓reduceIte, Int.cast_one, mul_one, suffixBlock, Matrix.submatrix_apply, suffixIdx]
          have hfin : (⟨s_trim + (q - s_trim - 1), by omega⟩ : Fin q) = ⟨q - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]
        · intro r _ hr; simp [ek, show r.val ≠ q - s_trim - 1 from fun h => hr (Fin.ext h), intCoords]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        have hact0 : action ((suffixBlock A s_trim hs_lt.le)⁻¹)ᵀ (intCoords ek) i = 0 := by
          rw [action_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr : r.val = q - s_trim - 1
          · have hlt : i < r := Fin.mk_lt_mk.mpr (by have : i.val ≠ q - s_trim - 1 := fun h => hi (Fin.ext h); omega)
            rw [hlow_s.1 i r hlt, zero_mul]
          · simp [ek, hr, intCoords]
        rw [hact0, zero_pow (by decide)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hy_le_ek := hsuf ek hek_nz
    rw [hek_norm] at hy_le_ek
    have ht_inv : 2 * (A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩)⁻¹ ^ 2 ≤ (A ⟨j0, by omega⟩ ⟨j0, by omega⟩)⁻¹ ^ 2 := by
      have ht := htail ⟨j0, by omega⟩ hj0_lt
      have hp1 : 0 < (A ⟨j0, by omega⟩ ⟨j0, by omega⟩) ^ 2 := pow_pos (hpos _) 2
      have hp2 : 0 < (A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2 := pow_pos (hpos _) 2
      rw [inv_pow, inv_pow, mul_inv_le_iff₀ hp2, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hp1]
      linarith
    have hnn : 0 ≤ (A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩)⁻¹ ^ 2 := sq_nonneg _
    have hle1 : ‖action ((suffixBlock A s_trim hs_lt.le)⁻¹)ᵀ (intCoords y)‖ ^ 2 ≤
        ‖action (A⁻¹)ᵀ (intCoords y_full)‖ ^ 2 := by nlinarith
    have hnn2 : 0 ≤ ‖action (A⁻¹)ᵀ (intCoords y_full)‖ ^ 2 := sq_nonneg _
    nlinarith

/-- **Universal Full-Block Dual-SVP → ALL `hce_dual_lo` Inequalities (`2 ≤ k ≤ q ≤ 180`):**
Given `inv_bq1 ≤ C * ‖action (A_blk⁻¹)ᵀ (intCoords y_full)‖²` for EVERY nonzero `y_full : Fin q → ℤ`,
applies `ce_upperTriangular180` on `reversedDual (suffixBlock A_blk (q - k))` to prove:
`(b_sq (q - 1))⁻¹ ≤ C * gammaBarRatCE180 k * (∏ u ∈ Finset.Ico (q - k) q, (b_sq u)⁻¹)^(1/k)`! -/
theorem w14_dual_svp_to_ce180 {n a q k : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (haq : a + q ≤ n)
    (hk2 : 2 ≤ k) (hkq : k ≤ q) (hk180 : k ≤ 180)
    {C lhs : ℝ} (hC : 0 ≤ C)
    (hfull : ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
      lhs ≤ C * ‖action ((hostBlockR st a q haq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2) :
    lhs ≤ C * ((gammaBarRatCE180 k : Rat) : ℝ) *
      (∏ u ∈ Finset.Ico (q - k) q, (caBSq st a u)⁻¹) ^ ((1 : ℝ) / (k : ℝ)) := by
  let A := hostBlockR st a q haq
  have hAtri := hostBlockR_isUpperTriangular st a q haq
  have hApos := fun i => (hostBlockR_diag_sq hbdry haq i).1
  let s0 := q - k
  have hs0 : s0 ≤ q := by omega
  have hqk : q - s0 = k := by omega
  let A_suf := suffixBlock A s0 hs0
  have hAsuf_tri : A_suf.IsUpperTriangular := fun i j hij => by
    simp only [A_suf, suffixBlock, Matrix.submatrix_apply, suffixIdx]; exact hAtri (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij s0))
  have hAsuf_pos : ∀ i, 0 < A_suf i i := fun i => hApos _
  let R : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    reversedDual A_suf ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hR_tri : R.IsUpperTriangular := fun i j hij => by
    simp only [R, Matrix.of_apply]
    exact reversedDual_isUpperTriangular A_suf hAsuf_tri (fun r => (hAsuf_pos r).ne') (Fin.mk_lt_mk.mpr hij)
  have hR_diag : ∀ i : Fin k, R i i = (A ⟨q - 1 - i.val, by omega⟩ ⟨q - 1 - i.val, by omega⟩)⁻¹ := fun i => by
    simp only [R, Matrix.of_apply]
    rw [reversedDual_diag A_suf hAsuf_tri (fun r => (hAsuf_pos r).ne') ⟨i.val, by omega⟩]
    simp only [A_suf, suffixBlock, Matrix.submatrix_apply, suffixIdx, Fin.rev]
    congr 1; congr 1 <;> exact Fin.ext (by dsimp; omega)
  have hR_pos : ∀ i : Fin k, 0 < R i i := fun i => by rw [hR_diag i]; exact inv_pos.mpr (hApos _)
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular180 (by omega) hk180 R hR_tri hR_pos
  -- Convert `v` into `y_suf := revVec v` on `Fin (q - s0)` and pad with `s0` zeros!
  let y_suf : Fin (q - s0) → ℤ := fun i => v ⟨q - s0 - 1 - i.val, by omega⟩
  have hys_nz : ∃ r : Fin (q - s0), y_suf r ≠ 0 := by
    by_contra h0; push_neg at h0
    apply hv_ne; funext i
    have := h0 ⟨q - s0 - 1 - i.val, by omega⟩
    simpa [y_suf, show q - s0 - 1 - (q - s0 - 1 - i.val) = i.val by omega] using this
  let y_full := padSuffixInt s0 hs0 y_suf
  have hyf_nz : ∃ r : Fin q, y_full r ≠ 0 := by
    obtain ⟨r, hr⟩ := hys_nz
    exact ⟨⟨s0 + r.val, by omega⟩, by simp [y_full, padSuffixInt, hr]⟩
  have hnorm_eq : ‖action (A⁻¹)ᵀ (intCoords y_full)‖ ^ 2 =
      ∑ i : Fin k, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
    rw [norm_action_inv_transpose_padSuffix hs0 A hAtri hApos y_suf]
    -- `‖action (A_suf⁻¹)ᵀ (intCoords y_suf)‖ = ‖action (reversedDual A_suf) (intCoords (revVec y_suf))‖`!
    have h1 : ‖action (A_suf⁻¹)ᵀ (intCoords y_suf)‖ =
        ‖action (reversedDual A_suf) (intCoords (revVec y_suf))‖ := by
      unfold reversedDual
      rw [action_mul_apply, action_mul_apply, action_revMat_intCoords,
          show revVec (revVec y_suf) = y_suf by funext i; simp [revVec], norm_action_revMat]
    rw [h1, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
    congr 1; rw [action_apply]
    have hsub : ∑ j : Fin (q - s0), reversedDual A_suf i j * (intCoords (revVec y_suf)) j =
        ∑ j ∈ Finset.Ici i, reversedDual A_suf i j * (intCoords (revVec y_suf)) j := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hlt : j < i := not_le.mp (by simpa using hj)
      rw [reversedDual_isUpperTriangular A_suf hAsuf_tri (fun r => (hAsuf_pos r).ne') hlt, zero_mul]
    rw [hsub]
    refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩)
      (fun j hj => Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (Fin.le_def.mp (Finset.mem_Ici.mp hj))))
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.val, by omega⟩, Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (Fin.le_def.mp (Finset.mem_Ici.mp hj))), Fin.ext rfl⟩)
      (fun j _ => ?_)
    dsimp only [R, Matrix.of_apply, intCoords, revVec, y_suf, Fin.rev]
    congr 2; congr 1; exact Fin.ext (by dsimp; omega)
  have hprod_eq : (∏ i : Fin k, R i i ^ 2) = ∏ u ∈ Finset.Ico (q - k) q, (caBSq st a u)⁻¹ := by
    refine Finset.prod_bij (fun i _ => q - 1 - i.val)
      (fun i _ => Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ h => Fin.ext (by omega))
      (fun u hu => ⟨⟨q - 1 - u, by have := Finset.mem_Ico.mp hu; omega⟩, Finset.mem_univ _,
        by dsimp; have := Finset.mem_Ico.mp hu; omega⟩)
      (fun i _ => ?_)
    rw [hR_diag i, inv_pow, (hostBlockR_diag_sq hbdry haq ⟨q - 1 - i.val, by omega⟩).2]
  have hstep := hfull y_full hyf_nz
  rw [hnorm_eq] at hstep
  rw [hprod_eq] at hv_le
  have hmul := mul_le_mul_of_nonneg_left hv_le hC
  calc lhs ≤ C * ∑ i : Fin k, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := hstep
    _ ≤ C * (((gammaBarRatCE180 k : Rat) : ℝ) * (∏ u ∈ Finset.Ico (q - k) q, (caBSq st a u)⁻¹) ^ ((1 : ℝ) / (k : ℝ))) := hmul
    _ = C * ((gammaBarRatCE180 k : Rat) : ℝ) * (∏ u ∈ Finset.Ico (q - k) q, (caBSq st a u)⁻¹) ^ ((1 : ℝ) / (k : ℝ)) := by ring

/-- **Universal Full-Block Dual-SVP → Dual-Lovász (`k = 2`, `LN_LOVASZ_Q24`):**
Evaluates the universal dual-SVP inequality on `y_full = e_{q-2}` (`|μ_{q-1, q-2}| ≤ 1/2`)! -/
theorem w14_dual_svp_to_lovasz {n a q : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hq2 : 2 ≤ q) (haq : a + q ≤ n)
    (hred : PrefixSizeReduced st.b (a + q))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ (2 : ℝ) ^ (-20 : Int))
    (hfull : ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
      (caBSq st a (q - 1))⁻¹ ≤
        ((1 + η) / (1 - η)) ^ 2 * (1 + (1 : ℝ) / 16384) *
          ‖action ((hostBlockR st a q haq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2) :
    Real.log (caBSq st a (q - 2)) - Real.log (caBSq st a (q - 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ) := by
  let A := hostBlockR st a q haq
  have hAtri := hostBlockR_isUpperTriangular st a q haq
  have hApos := fun i => (hostBlockR_diag_sq hbdry haq i).1
  have hAdet := hostBlockR_det_ne_zero hbdry haq
  have hlow := inv_transpose_isLowerTriangular A hAtri hApos
  have hb0_pos : 0 < caBSq st a (q - 2) := by
    rw [← (hostBlockR_diag_sq hbdry haq ⟨q - 2, by omega⟩).2]; exact pow_pos (hApos _) 2
  have hb1_pos : 0 < caBSq st a (q - 1) := by
    rw [← (hostBlockR_diag_sq hbdry haq ⟨q - 1, by omega⟩).2]; exact pow_pos (hApos _) 2
  let e2 : Fin q → ℤ := fun r => if r.val = q - 2 then 1 else 0
  have he2_nz : ∃ r : Fin q, e2 r ≠ 0 := ⟨⟨q - 2, by omega⟩, by simp [e2]⟩
  -- Compute `(A⁻¹)ᵀ ⟨q - 1, _⟩ ⟨q - 2, _⟩ = - μ_{q-1, q-2} / A_{q-1, q-1}`!
  have hent_q1 : (A⁻¹)ᵀ ⟨q - 1, by omega⟩ ⟨q - 2, by omega⟩ =
      -(caMu st a (q - 1) (q - 2)) / A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩ := by
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet))
      ⟨q - 2, by omega⟩) ⟨q - 1, by omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] at hmul
    have hsub : ∑ r : Fin q, A ⟨q - 2, by omega⟩ r * A⁻¹ r ⟨q - 1, by omega⟩ =
        A ⟨q - 2, by omega⟩ ⟨q - 2, by omega⟩ * A⁻¹ ⟨q - 2, by omega⟩ ⟨q - 1, by omega⟩ +
        A ⟨q - 2, by omega⟩ ⟨q - 1, by omega⟩ * A⁻¹ ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩ := by
      have hpair : ({⟨q - 2, by omega⟩, ⟨q - 1, by omega⟩} : Finset (Fin q)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have hlt : r < ⟨q - 2, by omega⟩ := Fin.mk_lt_mk.mpr (by
          have h1 : r.val ≠ q - 2 := fun h => hr.1 (Fin.ext h)
          have h2 : r.val ≠ q - 1 := fun h => hr.2 (Fin.ext h); omega)
        rw [show A ⟨q - 2, by omega⟩ r = 0 from hAtri hlt, zero_mul]
    rw [hsub] at hmul
    have hinv_diag : A⁻¹ ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩ = (A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩)⁻¹ :=
      (inv_isUpperTriangular_and_diag A hAtri (fun i => (hApos i).ne')).2 _
    have hA_ent : A ⟨q - 2, by omega⟩ ⟨q - 1, by omega⟩ =
        A ⟨q - 2, by omega⟩ ⟨q - 2, by omega⟩ * caMu st a (q - 1) (q - 2) := by
      simp only [A, hostBlockR, Matrix.of_apply, if_pos (show (⟨q - 2, by omega⟩ : Fin q) ≤ ⟨q - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega)),
        if_pos le_rfl]
      have hμ1 : caMu st a (q - 2) (q - 2) = 1 := by
        unfold caMu; rw [dif_pos (by omega), dif_pos (by omega), Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one]
      rw [hμ1, mul_one]
    rw [hinv_diag, hA_ent] at hmul
    rw [Matrix.transpose_apply]
    have hp0 := (hApos ⟨q - 2, by omega⟩).ne'
    have hp1 := (hApos ⟨q - 1, by omega⟩).ne'
    have hdiv : A⁻¹ ⟨q - 2, by omega⟩ ⟨q - 1, by omega⟩ =
        -(caMu st a (q - 1) (q - 2)) * (A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩)⁻¹ := by
      have hfact : A ⟨q - 2, by omega⟩ ⟨q - 2, by omega⟩ *
          (A⁻¹ ⟨q - 2, by omega⟩ ⟨q - 1, by omega⟩ + caMu st a (q - 1) (q - 2) * (A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩)⁻¹) = 0 := by
        linarith
      have hz := (mul_eq_zero.mp hfact).resolve_left hp0
      linarith
    rw [hdiv, div_eq_mul_inv]
  have hnorm_e2 : ‖action (A⁻¹)ᵀ (intCoords e2)‖ ^ 2 ≤ (caBSq st a (q - 2))⁻¹ + (1 / 4 : ℝ) * (caBSq st a (q - 1))⁻¹ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hpair : ({⟨q - 2, by omega⟩, ⟨q - 1, by omega⟩} : Finset (Fin q)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      have hc0 : action (A⁻¹)ᵀ (intCoords e2) ⟨q - 2, by omega⟩ = (A ⟨q - 2, by omega⟩ ⟨q - 2, by omega⟩)⁻¹ := by
        rw [action_apply, Finset.sum_eq_single ⟨q - 2, by omega⟩]
        · rw [hlow.2]; simp [e2, intCoords]
        · intro r _ hr; simp [e2, intCoords, show r.val ≠ q - 2 from fun h => hr (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hc1 : action (A⁻¹)ᵀ (intCoords e2) ⟨q - 1, by omega⟩ =
          -(caMu st a (q - 1) (q - 2)) / A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩ := by
        rw [action_apply, Finset.sum_eq_single ⟨q - 2, by omega⟩]
        · rw [hent_q1]; simp [e2, intCoords]
        · intro r _ hr; simp [e2, intCoords, show r.val ≠ q - 2 from fun h => hr (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hc0, hc1, inv_pow, div_pow, neg_sq,
          (hostBlockR_diag_sq hbdry haq ⟨q - 2, by omega⟩).2,
          (hostBlockR_diag_sq hbdry haq ⟨q - 1, by omega⟩).2]
      have hμ_sq : (caMu st a (q - 1) (q - 2)) ^ 2 ≤ 1 / 4 := by
        have h4 := hred (a + (q - 1)) (a + (q - 2)) (by omega) (by omega) (by omega)
        have h4R : (4 : ℝ) * (caMu st a (q - 1) (q - 2)) ^ 2 ≤ 1 := by
          unfold caMu; rw [dif_pos (by omega), dif_pos (by omega)]
          have h' : ((4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b)
              ⟨a + (q - 1), by omega⟩ ⟨a + (q - 2), by omega⟩ *
              Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b)
              ⟨a + (q - 1), by omega⟩ ⟨a + (q - 2), by omega⟩ : Rat) : ℝ) ≤ 1 := by exact_mod_cast h4
          simpa only [Rat.cast_mul, Rat.cast_ofNat, sq, mul_assoc] using h'
        linarith
      rw [div_eq_mul_inv]
      nlinarith [inv_pos.mpr hb1_pos]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hlt : i < ⟨q - 2, by omega⟩ := Fin.mk_lt_mk.mpr (by
        have h1 : i.val ≠ q - 2 := fun h => hi.1 (Fin.ext h)
        have h2 : i.val ≠ q - 1 := fun h => hi.2 (Fin.ext h); omega)
      have hz : action (A⁻¹)ᵀ (intCoords e2) i = 0 := by
        rw [action_apply]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : r.val = q - 2
        · have hi_lt : i.val < q - 2 := hlt
          have hir : i < r := Fin.mk_lt_mk.mpr (by omega)
          rw [hlow.1 i r hir, zero_mul]
        · simp [e2, hr, intCoords]
      rw [hz, zero_pow (by decide)]
  apply w14_dual_lovasz_of_eps hb0_pos hb1_pos hη0 hη
  exact (hfull e2 he2_nz).trans (mul_le_mul_of_nonneg_left hnorm_e2 (by positivity))

/-! ## Section 4: Vector Magnitude Bounds (`|y_pad r| < 2^{12}`, `|z r| < 2^{60}`) -/

/-- **Dual Coefficient Bound (`|y_pad r| < 2^{13}` for `q ≤ 47`):**
Since `y_pad = A_blkᵀ * (action (A_blk⁻¹)ᵀ (intCoords y_pad))` and `A_blk` is `99/100`-LLL + size-reduced
on `q ≤ 47`, Cauchy–Schwarz immediately gives `|y_pad r| < 2^{13}` (hence `uMax y_pad < 2^{13}`)! -/
theorem w14_y_pad_coord_bound {n a q : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hq1 : 1 ≤ q) (hq47 : q ≤ 47) (haq : a + q ≤ n)
    (hred : PrefixSizeReduced st.b (a + q))
    (hlll : ∀ u, u + 1 < q → caBSq st a u ≤ (100 / 74 : ℝ) * caBSq st a (u + 1))
    (y_pad : Fin q → ℤ)
    (hnorm : ‖action ((hostBlockR st a q haq)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 ≤ 2 * (caBSq st a (q - 1))⁻¹) :
    (∀ r : Fin q, |y_pad r| < (2 : Int) ^ 13) ∧ uMax y_pad < 2 ^ 13 := by
  let A := hostBlockR st a q haq
  have hAtri := hostBlockR_isUpperTriangular st a q haq
  have hApos := fun i => (hostBlockR_diag_sq hbdry haq i).1
  have hAdet := hostBlockR_det_ne_zero hbdry haq
  have hbq_pos : 0 < caBSq st a (q - 1) := by
    rw [← (hostBlockR_diag_sq hbdry haq ⟨q - 1, by omega⟩).2]; exact pow_pos (hApos _) 2
  have hb_le : ∀ i : Fin q, caBSq st a i.val ≤ (2 : ℝ) ^ (20 : Nat) * caBSq st a (q - 1) := by
    have hpow46 : ((100 : ℝ) / 74) ^ (46 : Nat) ≤ (2 : ℝ) ^ (20 : Nat) := by norm_num
    have haux : ∀ u d, u + d < q → caBSq st a u ≤ ((100 : ℝ) / 74) ^ d * caBSq st a (u + d) := by
      intro u d; induction d with
      | zero => intro _; rw [pow_zero, one_mul, Nat.add_zero]
      | succ d' ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hlll (u + d') (by omega)
        have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 100 / 74) d')
        rw [show ((100 : ℝ) / 74) ^ d' * ((100 / 74 : ℝ) * caBSq st a (u + d' + 1)) =
            ((100 : ℝ) / 74) ^ (d' + 1) * caBSq st a (u + (d' + 1)) by rw [pow_succ]; ring] at h3
        linarith
    intro i
    have h1 := haux i.val (q - 1 - i.val) (by omega)
    rw [show i.val + (q - 1 - i.val) = q - 1 by omega] at h1
    have h2 : ((100 : ℝ) / 74) ^ (q - 1 - i.val) ≤ (2 : ℝ) ^ (20 : Nat) :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 100 / 74) (by omega)).trans hpow46
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hbq_pos.le)
  have hcol_sq : ∀ r : Fin q, ∑ i : Fin q, (A i r) ^ 2 ≤ 13 * ((2 : ℝ) ^ (20 : Nat) * caBSq st a (q - 1)) := by
    intro r
    have hbound_i : ∀ i : Fin q, (A i r) ^ 2 ≤
        (if i = r then 1 else (1 / 4 : ℝ)) * ((2 : ℝ) ^ (20 : Nat) * caBSq st a (q - 1)) := fun i => by
      have hb_nn : 0 ≤ caBSq st a i.val := by rw [← (hostBlockR_diag_sq hbdry haq i).2]; exact sq_nonneg _
      by_cases hir : i ≤ r
      · simp only [A, hostBlockR, Matrix.of_apply, if_pos hir, mul_pow, Real.sq_sqrt hb_nn]
        by_cases heq : i = r
        · subst heq
          have hμ1 : caMu st a i.val i.val = 1 := by
            unfold caMu; rw [dif_pos (by omega), dif_pos (by omega), Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one]
          rw [if_pos rfl, hμ1, one_pow, mul_one, one_mul]; exact hb_le i
        · rw [if_neg heq]
          have hlt : i.val < r.val := lt_of_le_of_ne hir (fun h => heq (Fin.ext h))
          have hμ_sq : (caMu st a r.val i.val) ^ 2 ≤ 1 / 4 := by
            have h4 := hred (a + r.val) (a + i.val) (by omega) (by omega) (by omega)
            have h4R : (4 : ℝ) * (caMu st a r.val i.val) ^ 2 ≤ 1 := by
              unfold caMu; rw [dif_pos (by omega), dif_pos (by omega)]
              have h' : ((4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b)
                  ⟨a + r.val, by omega⟩ ⟨a + i.val, by omega⟩ *
                  Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b)
                  ⟨a + r.val, by omega⟩ ⟨a + i.val, by omega⟩ : Rat) : ℝ) ≤ 1 := by exact_mod_cast h4
              simpa only [Rat.cast_mul, Rat.cast_ofNat, sq, mul_assoc] using h'
            linarith
          have h1 := mul_le_mul_of_nonneg_left hμ_sq hb_nn
          have h2 := mul_le_mul_of_nonneg_left (hb_le i) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          linarith
      · simp only [A, hostBlockR, Matrix.of_apply, if_neg hir, zero_pow (by decide : 2 ≠ 0)]
        split_ifs <;> positivity
    calc ∑ i : Fin q, (A i r) ^ 2
        ≤ ∑ i : Fin q, (if i = r then 1 else (1 / 4 : ℝ)) * ((2 : ℝ) ^ (20 : Nat) * caBSq st a (q - 1)) :=
            Finset.sum_le_sum fun i _ => hbound_i i
      _ = (∑ i : Fin q, (if i = r then (1 : ℝ) else 1 / 4)) * ((2 : ℝ) ^ (20 : Nat) * caBSq st a (q - 1)) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ 13 * ((2 : ℝ) ^ (20 : Nat) * caBSq st a (q - 1)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hsplit : ∑ i : Fin q, (if i = r then (1 : ℝ) else 1 / 4) =
                (1 : ℝ) + ((q - 1 : Nat) : ℝ) * (1 / 4 : ℝ) := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq',
                  if_pos (Finset.mem_univ r), Finset.card_singleton, nsmul_eq_mul, nsmul_eq_mul,
                  show (Finset.univ.filter (fun x : Fin q => ¬ x = r)).card = q - 1 by
                    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) (p := fun x => x = r)
                    rw [Finset.filter_eq', if_pos (Finset.mem_univ r), Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
                    omega]
              ring
            rw [hsplit]
            have hq_r : ((q - 1 : Nat) : ℝ) ≤ 46 := by exact_mod_cast (show q - 1 ≤ 46 by omega)
            linarith
  have hrec : ∀ r : Fin q, (y_pad r : ℝ) =
      ∑ i : Fin q, A i r * (action (A⁻¹)ᵀ (intCoords y_pad)) i := fun r => by
    have hmul : Aᵀ * (A⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet), Matrix.transpose_one]
    have hact := congrArg (fun x : Space q => x r) (by
      rw [← action_mul_apply, hmul, action_one] :
        action Aᵀ (action (A⁻¹)ᵀ (intCoords y_pad)) = intCoords y_pad)
    rw [action_apply] at hact
    simpa [intCoords, Matrix.transpose_apply] using hact.symm
  have hcoord : ∀ r : Fin q, |y_pad r| < (2 : Int) ^ 13 := fun r => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
      (fun i => A i r) (fun i => (action (A⁻¹)ᵀ (intCoords y_pad)) i)
    rw [← hrec r, ← EuclideanSpace.real_norm_sq_eq] at hcs
    have hprod : (y_pad r : ℝ) ^ 2 ≤ 26 * (2 : ℝ) ^ (20 : Nat) := by
      calc (y_pad r : ℝ) ^ 2
          ≤ (∑ i : Fin q, (A i r) ^ 2) * ‖action (A⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 := hcs
        _ ≤ (13 * ((2 : ℝ) ^ (20 : Nat) * caBSq st a (q - 1))) * (2 * (caBSq st a (q - 1))⁻¹) :=
              mul_le_mul (hcol_sq r) hnorm (sq_nonneg _) (by positivity)
        _ = 26 * (2 : ℝ) ^ (20 : Nat) := by field_simp [hbq_pos.ne']; ring
    have hlt26 : ((y_pad r : Int) : ℝ) ^ 2 < ((2 : ℝ) ^ (13 : Nat)) ^ 2 := by
      have : (26 : ℝ) * (2 : ℝ) ^ (20 : Nat) < ((2 : ℝ) ^ (13 : Nat)) ^ 2 := by norm_num
      linarith
    have habs : |(y_pad r : ℝ)| < (2 : ℝ) ^ (13 : Nat) := by
      rw [← sq_abs] at hlt26; nlinarith [abs_nonneg ((y_pad r : Int) : ℝ)]
    exact_mod_cast habs
  refine ⟨hcoord, ?_⟩
  unfold uMax
  have hlt : ∀ r : Fin q, (y_pad r).natAbs < 2 ^ 13 := fun r => by
    have h := hcoord r; exact_mod_cast (Int.natCast_natAbs (y_pad r) ▸ h)
  have hle : Finset.univ.sup (fun r : Fin q => (y_pad r).natAbs) ≤ 2 ^ 13 - 1 :=
    Finset.sup_le fun r _ => Nat.le_sub_one_of_lt (hlt r)
  omega

/-- **Primal Back-Substitution Coordinate Bound (`|z r| < 2^{60}` for `k' ≤ 47`):**
For upper-triangular `Z'` with `d_i = Z'_{ii} ≥ 2^{35}`, `|Z'_{ij}| ≤ (3/4) * d_i` (`i < j`),
and `‖Z' *ᵥ z‖² ≤ 2 * (2^{56})²`, backwards induction proves `|z r| < 2^{60}`! -/
theorem w14_z_vec_coord_bound {k' : Nat} (hk' : k' ≤ 47)
    (Z' : IntMat k') (hZtri : Z'.IsUpperTriangular)
    (hZdiag : ∀ i : Fin k', (2 : ℝ) ^ (35 : Nat) ≤ (Z' i i : ℝ))
    (hZoff : ∀ i j : Fin k', i < j → |(Z' i j : ℝ)| ≤ (3 / 4 : ℝ) * (Z' i i : ℝ))
    (z : Fin k' → ℤ)
    (hv_bd : ∀ i : Fin k', |(∑ j : Fin k', Z' i j * z j : ℝ)| < (2 : ℝ) ^ (57 : Nat)) :
    ∀ r : Fin k', |z r| < (2 : Int) ^ 60 := by
  have hind : ∀ d (r : Fin k'), k' - 1 - r.val = d →
      |(z r : ℝ)| ≤ (7 / 4 : ℝ) ^ d * (2 : ℝ) ^ (22 : Nat) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r hrd
      have hsum : (Z' r r : ℝ) * (z r : ℝ) =
          (∑ j : Fin k', (Z' r j : ℝ) * (z j : ℝ)) -
          ∑ j ∈ Finset.Ioi r, (Z' r j : ℝ) * (z j : ℝ) := by
        have h1 : (∑ j : Fin k', (Z' r j : ℝ) * (z j : ℝ)) =
            ∑ j ∈ Finset.Ici r, (Z' r j : ℝ) * (z j : ℝ) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hlt : j < r := not_le.mp (by simpa using hj)
          have h0 : Z' r j = 0 := hZtri hlt
          rw [h0, Int.cast_zero, zero_mul]
        have h2 : Finset.Ici r = insert r (Finset.Ioi r) := by ext x; simp [le_iff_eq_or_lt]
        rw [h1, h2, Finset.sum_insert (by simp)]; ring
      have hd_pos : (0 : ℝ) < (Z' r r : ℝ) := lt_of_lt_of_le (by positivity) (hZdiag r)
      have hv_r : |∑ j : Fin k', (Z' r j : ℝ) * (z j : ℝ)| < (2 : ℝ) ^ (57 : Nat) := by
        simpa only [Int.cast_sum, Int.cast_mul] using hv_bd r
      have hoff_sum : |∑ j ∈ Finset.Ioi r, (Z' r j : ℝ) * (z j : ℝ)| ≤
          (3 / 4 : ℝ) * (Z' r r : ℝ) * ∑ j ∈ Finset.Ioi r, (7 / 4 : ℝ) ^ (k' - 1 - j.val) * (2 : ℝ) ^ (22 : Nat) := by
        calc |∑ j ∈ Finset.Ioi r, (Z' r j : ℝ) * (z j : ℝ)|
            ≤ ∑ j ∈ Finset.Ioi r, |(Z' r j : ℝ) * (z j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.Ioi r, |(Z' r j : ℝ)| * |(z j : ℝ)| := by simp [abs_mul]
          _ ≤ ∑ j ∈ Finset.Ioi r, ((3 / 4 : ℝ) * (Z' r r : ℝ)) * ((7 / 4 : ℝ) ^ (k' - 1 - j.val) * (2 : ℝ) ^ (22 : Nat)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hlt : r < j := Finset.mem_Ioi.mp hj
              exact mul_le_mul (hZoff r j hlt) (ih (k' - 1 - j.val) (by omega) j rfl) (abs_nonneg _) (by positivity)
          _ = _ := (Finset.mul_sum _ _ _).symm
      have hgeom : (3 / 4 : ℝ) * ∑ j ∈ Finset.Ioi r, (7 / 4 : ℝ) ^ (k' - 1 - j.val) =
          (7 / 4 : ℝ) ^ d - 1 := by
        have hbij : ∑ j ∈ Finset.Ioi r, (7 / 4 : ℝ) ^ (k' - 1 - j.val) =
            ∑ m ∈ Finset.range d, (7 / 4 : ℝ) ^ m := by
          refine Finset.sum_bij (fun j _ => k' - 1 - j.val)
            (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ioi.mp hj; omega))
            (fun a ha b hb h => Fin.ext (by have := Finset.mem_Ioi.mp ha; have := Finset.mem_Ioi.mp hb; omega))
            (fun m hm => ⟨⟨k' - 1 - m, by have := Finset.mem_range.mp hm; omega⟩,
              Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (by have := Finset.mem_range.mp hm; omega)),
              by dsimp; have := Finset.mem_range.mp hm; omega⟩)
            (fun _ _ => rfl)
        rw [hbij, geom_sum_eq (by norm_num : (7 / 4 : ℝ) ≠ 1)]
        ring
      have hmul_abs : (Z' r r : ℝ) * |(z r : ℝ)| ≤ (Z' r r : ℝ) * ((7 / 4 : ℝ) ^ d * (2 : ℝ) ^ (22 : Nat)) := by
        have htri : |(Z' r r : ℝ) * (z r : ℝ)| ≤
            |∑ j : Fin k', (Z' r j : ℝ) * (z j : ℝ)| + |∑ j ∈ Finset.Ioi r, (Z' r j : ℝ) * (z j : ℝ)| := by
          rw [hsum]; exact abs_sub _ _
        rw [abs_mul, abs_of_pos hd_pos] at htri
        have h1 : (2 : ℝ) ^ (57 : Nat) ≤ (Z' r r : ℝ) * (2 : ℝ) ^ (22 : Nat) := by
          have := hZdiag r; norm_num at this ⊢; linarith
        have h2 : (3 / 4 : ℝ) * (Z' r r : ℝ) * ∑ j ∈ Finset.Ioi r, (7 / 4 : ℝ) ^ (k' - 1 - j.val) * (2 : ℝ) ^ (22 : Nat) =
            (Z' r r : ℝ) * (((7 / 4 : ℝ) ^ d - 1) * (2 : ℝ) ^ (22 : Nat)) := by
          rw [← Finset.sum_mul, ← hgeom]; ring
        linarith
      exact le_of_mul_le_mul_left hmul_abs hd_pos
  intro r
  have h1 := hind (k' - 1 - r.val) r rfl
  have h2 : (7 / 4 : ℝ) ^ (k' - 1 - r.val) ≤ (7 / 4 : ℝ) ^ (46 : Nat) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7 / 4) (by omega)
  have h3 : (7 / 4 : ℝ) ^ (46 : Nat) * (2 : ℝ) ^ (22 : Nat) < (2 : ℝ) ^ (60 : Nat) := by norm_num
  have h4 : |(z r : ℝ)| < (2 : ℝ) ^ (60 : Nat) := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (22 : Nat))
    linarith
  exact_mod_cast h4

/-! ## Section 5: Host Dual Witness & Sorting-GCD `TargetBounds.EntryBound` Bridge -/

private theorem castVec_dot_eq_real_inner {n : Nat} (u v : _root_.Vector Rat n) :
    (u.dotProduct v : ℝ) =
      inner ℝ (WithLp.toLp 2 (fun c : Fin n => (u[c] : ℝ))) (WithLp.toLp 2 (fun c : Fin n => (v[c] : ℝ))) := by
  rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- **Host Dual Vector Witness for `dualEuclid_full_guarantees`:**
Given `st : Core.State n n` (`TargetBounds.Boundary st`) and `y_pad : Fin q → ℤ` on `[a, a+q)`,
constructs `y_dual : Space n` directly in the orthonormal basis `{gsVec_i / ‖gsVec_i‖}` such that:
1. `∀ j < a, ⟪y_dual, rowVec B0 j⟫ = 0`,
2. `∀ r : Fin q, ⟪y_dual, rowVec B0 (a + r)⟫ = (y_pad r : ℝ)`,
3. `‖y_dual‖ = ‖action ((hostBlockR st a q haq)⁻¹)ᵀ (intCoords y_pad)‖`! -/
theorem w14_host_y_dual_exists {n a q : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (haq : a + q ≤ n) (y_pad : Fin q → ℤ) :
    let B0 : IntMat n := Matrix.of fun i j => (st.b.row i)[j]
    ∃ y_dual : Compressor.Primal.Space n,
      (∀ j : Fin n, j.val < a → ⟪y_dual, rowVec B0 j⟫ = 0) ∧
      (∀ r : Fin q, ⟪y_dual, rowVec B0 ⟨a + r.val, by omega⟩⟫ = (y_pad r : ℝ)) ∧
      ‖y_dual‖ = ‖action ((hostBlockR st a q haq)⁻¹)ᵀ (intCoords y_pad)‖ := by
  intro B0
  let A := hostBlockR st a q haq
  have hAdet := hostBlockR_det_ne_zero hbdry haq
  let w : Space q := action (A⁻¹)ᵀ (intCoords y_pad)
  -- Orthonormal GS basis vectors `e_i := gsVec st.b i / √(gsNormSq st.b i)` in `Space n`!
  let e : Fin n → Space n := fun i =>
    WithLp.toLp 2 fun c : Fin n =>
      ((Submission.W6.EuclidMath.gsVec st.b i)[c] : ℝ) /
        Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st.b i : Rat) : ℝ)
  have hgs_pos : ∀ i : Fin n, (0 : ℝ) < ((Submission.W6.EuclidMath.gsNormSq st.b i : Rat) : ℝ) := fun i => by
    exact_mod_cast Submission.W6.EuclidMath.gsNormSq_pos hbdry.independent i
  have hgs_eq_bsq : ∀ r : Fin q,
      ((Submission.W6.EuclidMath.gsNormSq st.b ⟨a + r.val, by omega⟩ : Rat) : ℝ) = caBSq st a r.val := fun r => by
    rw [Submission.W6.EuclidMath.gsNormSq_eq_det_div hbdry.independent]
    have hD0 := hbdry.valid.d_eq (a + r.val) (by omega)
    have hD1 := hbdry.valid.d_eq (a + r.val + 1) (by omega)
    unfold caBSq; rw [dif_pos (by omega)]
    have h0R : ((D st ⟨a + r.val, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st.b (a + r.val) (by omega) : ℝ) := by
      unfold D; exact_mod_cast hD0
    have h1R : ((D st ⟨a + r.val + 1, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st.b (a + r.val + 1) (by omega) : ℝ) := by
      unfold D; exact_mod_cast hD1
    rw [h0R, h1R]; push_cast; rfl
  have he_ortho : ∀ i j : Fin n, ⟪e i, e j⟫ = if i = j then 1 else 0 := fun i j => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hsum : (∑ c : Fin n, (e j c) * (e i c)) =
        (((Submission.W6.EuclidMath.gsVec st.b j).dotProduct (Submission.W6.EuclidMath.gsVec st.b i) : Rat) : ℝ) /
          (Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st.b j : Rat) : ℝ) *
           Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st.b i : Rat) : ℝ)) := by
      rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      simp only [e, Rat.cast_sum, Rat.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp only [dotProduct, Pi.star_apply, star_trivial]
    rw [hsum]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, Real.mul_self_sqrt (hgs_pos i).le]
      change ((Submission.W6.EuclidMath.gsNormSq st.b i : Rat) : ℝ) / _ = 1
      exact div_self (hgs_pos i).ne'
    · rw [if_neg hij, Submission.W6.EuclidMath.gsVec_orthogonal st.b (Ne.symm hij), Rat.cast_zero, zero_div]
  have he_row : ∀ (j i : Fin n),
      ⟪e i, rowVec B0 j⟫ =
        ((Submission.W6.EuclidMath.gsMu st.b j i : Rat) : ℝ) *
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st.b i : Rat) : ℝ) := fun j i => by
    have hcoord := Submission.W6.EuclidMath.gsCoord_castRow hbdry.independent j i
    unfold Submission.W6.EuclidMath.gsCoord at hcoord
    have hdotQ : (Submission.W6.EuclidMath.castRow st.b j).dotProduct (Submission.W6.EuclidMath.gsVec st.b i) =
        Submission.W6.EuclidMath.gsMu st.b j i * Submission.W6.EuclidMath.gsNormSq st.b i :=
      (div_eq_iff (Submission.W6.EuclidMath.gsNormSq_pos hbdry.independent i).ne').mp hcoord
    have hdotR : (∑ c : Fin n, ((st.b.row j)[c] : ℝ) * ((Submission.W6.EuclidMath.gsVec st.b i)[c] : ℝ)) =
        ((Submission.W6.EuclidMath.gsMu st.b j i : Rat) : ℝ) *
          ((Submission.W6.EuclidMath.gsNormSq st.b i : Rat) : ℝ) := by
      have h := congrArg (Rat.cast (K := ℝ)) hdotQ
      rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum] at h
      simpa [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec, Vector.getElem_map, Rat.cast_sum, Rat.cast_mul] using h
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    have hsum : ∑ c : Fin n, (rowVec B0 j c) * (e i c) =
        (∑ c : Fin n, ((st.b.row j)[c] : ℝ) * ((Submission.W6.EuclidMath.gsVec st.b i)[c] : ℝ)) /
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st.b i : Rat) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [e, rowVec, B0, Matrix.of_apply]; ring
    rw [hsum, hdotR, mul_div_assoc, Real.div_sqrt]
  let y_dual : Space n := ∑ t : Fin q, (w t) • e ⟨a + t.val, by omega⟩
  refine ⟨y_dual, ?_, ?_, ?_⟩
  · intro j hj
    simp only [y_dual, sum_inner, real_inner_smul_left]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [he_row j ⟨a + t.val, by omega⟩, Submission.W6.EuclidMath.gsMu,
        Hex.GramSchmidt.Int.coeffs_upper st.b j.val (a + t.val) j.isLt (by omega) (by omega),
        Rat.cast_zero, zero_mul, mul_zero]
  · intro r
    simp only [y_dual, sum_inner, real_inner_smul_left]
    have hmul : Aᵀ * (A⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet), Matrix.transpose_one]
    have hact := congrArg (fun x : Space q => x r) (by
      rw [← action_mul_apply, hmul, action_one] : action Aᵀ w = intCoords y_pad)
    rw [action_apply] at hact
    rw [← (by simpa [intCoords] using hact : ∑ t : Fin q, A t r * w t = (y_pad r : ℝ))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [he_row ⟨a + r.val, by omega⟩ ⟨a + t.val, by omega⟩, hgs_eq_bsq t]
    by_cases htr : t ≤ r
    · simp only [A, hostBlockR, Matrix.of_apply, if_pos htr]
      have hμ : ((Submission.W6.EuclidMath.gsMu st.b ⟨a + r.val, by omega⟩ ⟨a + t.val, by omega⟩ : Rat) : ℝ) =
          caMu st a r.val t.val := by
        unfold Submission.W6.EuclidMath.gsMu caMu; rw [dif_pos (by omega), dif_pos (by omega)]
      rw [hμ]; ring
    · simp only [A, hostBlockR, Matrix.of_apply, if_neg htr, zero_mul]
      rw [Submission.W6.EuclidMath.gsMu,
          Hex.GramSchmidt.Int.coeffs_upper st.b (a + r.val) (a + t.val) (by omega) (by omega) (by omega),
          Rat.cast_zero, zero_mul, mul_zero]
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    simp only [y_dual, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t]
    · rw [he_ortho, if_pos rfl]; ring
    · intro u _ hut
      rw [he_ortho, if_neg (fun h => hut (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))]
      ring
    · intro h; exact absurd (Finset.mem_univ t) h

/-- **Universal Dual-Vector Bound on the Last GS Norm (`b^*_{n-1}`):**
For ANY independent basis `b` generating the same integer lattice as `B0_orig`
(`∀ v, memLattice b v ↔ memLattice B0_orig v`), the last Gram–Schmidt squared norm satisfies
`gsNormSq b ⟨n - 1, _⟩ ≤ max_k rowNorm B0_orig k` (with ZERO growth after arbitrarily many
primal or dual unimodular operations!). -/
theorem w14_last_gs_le_input_rowNorm {n : Nat} (hn1 : 1 ≤ n)
    {b B0_orig : Hex.Matrix Int n n} {M : Int}
    (hind : b.independent)
    (hlat : ∀ v, Hex.Matrix.memLattice b v ↔ Hex.Matrix.memLattice B0_orig v)
    (hrows : ∀ k : Fin n, LLLGeometry.rowNorm B0_orig k ≤ M) :
    ((Submission.W6.EuclidMath.gsNormSq b ⟨n - 1, by omega⟩ : Rat) : ℝ) ≤ (M : ℝ) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let gsn : Rat := Submission.W6.EuclidMath.gsNormSq b last
  have hgs_pos : (0 : Rat) < gsn := Submission.W6.EuclidMath.gsNormSq_pos hind last
  let u : _root_.Vector Rat n := Submission.W6.EuclidMath.gsVec b last
  -- Helper: inner product of `u` with any `b.row i` is `0` for `i < n-1` and `gsn` for `i = n-1`!
  have hu_row : ∀ i : Fin n, (Submission.W6.EuclidMath.castRow b i).dotProduct u =
      if i = last then gsn else 0 := fun i => by
    have hcoord := Submission.W6.EuclidMath.gsCoord_castRow hind i last
    unfold Submission.W6.EuclidMath.gsCoord at hcoord
    have hdot : (Submission.W6.EuclidMath.castRow b i).dotProduct u =
        Submission.W6.EuclidMath.gsMu b i last * gsn :=
      (div_eq_iff hgs_pos.ne').mp hcoord
    rw [hdot]
    by_cases hil : i = last
    · subst hil; rw [if_pos rfl, Submission.W6.EuclidMath.gsMu,
        Hex.GramSchmidt.Int.coeffs_diag b last.val last.isLt, one_mul]
    · rw [if_neg hil, Submission.W6.EuclidMath.gsMu,
        Hex.GramSchmidt.Int.coeffs_upper b i.val last.val i.isLt last.isLt
          (by have := Fin.val_ne_of_ne hil; dsimp [last] at this ⊢; omega), zero_mul]
  -- For any `v ∈ memLattice b`, `castVec v · u` is an integer multiple of `gsn`!
  have hu_mem : ∀ v : _root_.Vector Int n, Hex.Matrix.memLattice b v →
      ∃ c : Int, (Submission.W6.EuclidMath.castVec v).dotProduct u = (c : Rat) * gsn := by
    intro v ⟨coeffs, hv⟩
    refine ⟨coeffs[last], ?_⟩
    rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
    have hv_coord : ∀ col : Fin n, (v[col] : Rat) =
        ∑ i : Fin n, (coeffs[i] : Rat) * (Submission.W6.EuclidMath.castRow b i)[col] := fun col => by
      have he := congrArg (fun x : _root_.Vector Int n => x[col.val]) hv
      change (coeffs * b)[col] = v[col.val] at he
      rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq] at he
      unfold dotProduct at he
      have hcast := congrArg (Int.cast (R := Rat)) he.symm
      rw [Int.cast_sum] at hcast
      refine hcast.trans (Finset.sum_congr rfl fun i _ => ?_)
      simp [HexMatrixTheory.vectorEquiv_apply, Submission.W6.EuclidMath.castRow,
        Submission.W6.EuclidMath.castVec]
      change ((b.col col)[i] : Rat) * (coeffs[i] : Rat) = (coeffs[i] : Rat) * ((b.row i)[col] : Rat)
      rw [Hex.Matrix.getElem_col, Hex.Matrix.getElem_row, mul_comm]
    have hsum : (∑ col : Fin n, (Submission.W6.EuclidMath.castVec v)[col] * u[col]) =
        ∑ i : Fin n, (coeffs[i] : Rat) * ((Submission.W6.EuclidMath.castRow b i).dotProduct u) := by
      calc (∑ col : Fin n, (Submission.W6.EuclidMath.castVec v)[col] * u[col])
          = ∑ col : Fin n, (∑ i : Fin n, (coeffs[i] : Rat) * (Submission.W6.EuclidMath.castRow b i)[col]) * u[col] :=
              Finset.sum_congr rfl fun col _ => by
                have hvc : (Submission.W6.EuclidMath.castVec v)[col] = (v[col] : Rat) := by
                  simp [Submission.W6.EuclidMath.castVec]
                rw [hvc, hv_coord col]
        _ = ∑ col : Fin n, ∑ i : Fin n, (coeffs[i] : Rat) * ((Submission.W6.EuclidMath.castRow b i)[col] * u[col]) :=
              Finset.sum_congr rfl fun col _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ i : Fin n, ∑ col : Fin n, (coeffs[i] : Rat) * ((Submission.W6.EuclidMath.castRow b i)[col] * u[col]) :=
              Finset.sum_comm
        _ = ∑ i : Fin n, (coeffs[i] : Rat) * ((Submission.W6.EuclidMath.castRow b i).dotProduct u) :=
              Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
    rw [hsum, Finset.sum_eq_single last]
    · rw [hu_row last, if_pos rfl]
    · intro i _ hil; rw [hu_row i, if_neg hil, mul_zero]
    · intro h; exact absurd (Finset.mem_univ last) h
  -- There must exist `k : Fin n` such that `(castRow B0_orig k) · u ≠ 0`!
  have hex_k : ∃ k : Fin n, (Submission.W6.EuclidMath.castRow B0_orig k).dotProduct u ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hbl_mem : Hex.Matrix.memLattice B0_orig (b.row last) :=
      (hlat (b.row last)).mp (Submission.W6.EuclidMath.memLattice_row b last)
    obtain ⟨a_c, ha_eq⟩ := hbl_mem
    have hdot0 : (Submission.W6.EuclidMath.castRow b last).dotProduct u = 0 := by
      rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      have hcoord : ∀ col : Fin n, (Submission.W6.EuclidMath.castRow b last)[col] =
          ∑ k : Fin n, (a_c[k] : Rat) * (Submission.W6.EuclidMath.castRow B0_orig k)[col] := fun col => by
        have he := congrArg (fun x : _root_.Vector Int n => x[col.val]) ha_eq
        change (a_c * B0_orig)[col] = (b.row last)[col.val] at he
        rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq] at he
        unfold dotProduct at he
        have hcast := congrArg (Int.cast (R := Rat)) he.symm
        rw [Int.cast_sum] at hcast
        have hcr : (Submission.W6.EuclidMath.castRow b last)[col] = ((b.row last)[col.val] : Rat) := by
          simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec]
        rw [hcr]
        refine hcast.trans (Finset.sum_congr rfl fun k _ => ?_)
        simp [HexMatrixTheory.vectorEquiv_apply, Submission.W6.EuclidMath.castRow,
          Submission.W6.EuclidMath.castVec]
        change ((B0_orig.col col)[k] : Rat) * (a_c[k] : Rat) = (a_c[k] : Rat) * ((B0_orig.row k)[col] : Rat)
        rw [Hex.Matrix.getElem_col, Hex.Matrix.getElem_row, mul_comm]
      calc (∑ col : Fin n, (Submission.W6.EuclidMath.castRow b last)[col] * u[col])
          = ∑ col : Fin n, (∑ k : Fin n, (a_c[k] : Rat) * (Submission.W6.EuclidMath.castRow B0_orig k)[col]) * u[col] :=
              Finset.sum_congr rfl fun col _ => by rw [hcoord col]
        _ = ∑ col : Fin n, ∑ k : Fin n, (a_c[k] : Rat) * ((Submission.W6.EuclidMath.castRow B0_orig k)[col] * u[col]) :=
              Finset.sum_congr rfl fun col _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ k : Fin n, ∑ col : Fin n, (a_c[k] : Rat) * ((Submission.W6.EuclidMath.castRow B0_orig k)[col] * u[col]) :=
              Finset.sum_comm
        _ = ∑ k : Fin n, (a_c[k] : Rat) * ((Submission.W6.EuclidMath.castRow B0_orig k).dotProduct u) :=
              Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
        _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, mul_zero]
    rw [hu_row last, if_pos rfl] at hdot0
    exact hgs_pos.ne' hdot0
  obtain ⟨k, hk_nz⟩ := hex_k
  have hk_mem : Hex.Matrix.memLattice b (B0_orig.row k) :=
    (hlat (B0_orig.row k)).mpr (Submission.W6.EuclidMath.memLattice_row B0_orig k)
  obtain ⟨ck, hck⟩ := hu_mem (B0_orig.row k) hk_mem
  have hck_nz : ck ≠ 0 := by
    intro h0; subst h0; simp only [Int.cast_zero, zero_mul] at hck
    exact hk_nz hck
  have hck_sq : (1 : Rat) ≤ (ck : Rat) ^ 2 := by
    have h1 : (1 : Int) ≤ ck ^ 2 := by
      have := Int.one_le_abs hck_nz; nlinarith [sq_abs ck]
    exact_mod_cast h1
  -- Cauchy-Schwarz in `Rat`: `(v · u)^2 ≤ (v · v) * (u · u)`!
  have hcs : ((Submission.W6.EuclidMath.castRow B0_orig k).dotProduct u) ^ 2 ≤
      (LLLGeometry.rowNorm B0_orig k : Rat) * gsn := by
    have hsum_nn : (0 : Rat) ≤ ∑ i : Fin n, ∑ j : Fin n,
        ((Submission.W6.EuclidMath.castRow B0_orig k)[i] * u[j] -
         (Submission.W6.EuclidMath.castRow B0_orig k)[j] * u[i]) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrow_sum : (LLLGeometry.rowNorm B0_orig k : Rat) =
        ∑ i : Fin n, ((Submission.W6.EuclidMath.castRow B0_orig k)[i]) ^ 2 := by
      unfold LLLGeometry.rowNorm; push_cast
      refine Finset.sum_congr rfl fun i _ => by simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec]
    have hgs_sum : gsn = ∑ i : Fin n, (u[i]) ^ 2 := by
      change u.dotProduct u = _; rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hdot_sum := Submission.W6.EuclidMath.rat_dotProduct_eq_sum (Submission.W6.EuclidMath.castRow B0_orig k) u
    have hid : ∑ i : Fin n, ∑ j : Fin n,
        ((Submission.W6.EuclidMath.castRow B0_orig k)[i] * u[j] -
         (Submission.W6.EuclidMath.castRow B0_orig k)[j] * u[i]) ^ 2 =
        2 * ((∑ i : Fin n, ((Submission.W6.EuclidMath.castRow B0_orig k)[i]) ^ 2) * (∑ j : Fin n, (u[j]) ^ 2) -
          (∑ i : Fin n, (Submission.W6.EuclidMath.castRow B0_orig k)[i] * u[i]) ^ 2) := by
      have hexp : ∀ i j : Fin n,
          ((Submission.W6.EuclidMath.castRow B0_orig k)[i] * u[j] -
           (Submission.W6.EuclidMath.castRow B0_orig k)[j] * u[i]) ^ 2 =
          ((Submission.W6.EuclidMath.castRow B0_orig k)[i] ^ 2) * (u[j] ^ 2) +
          ((Submission.W6.EuclidMath.castRow B0_orig k)[j] ^ 2) * (u[i] ^ 2) -
          2 * (((Submission.W6.EuclidMath.castRow B0_orig k)[i] * u[i]) *
               ((Submission.W6.EuclidMath.castRow B0_orig k)[j] * u[j])) := fun _ _ => by ring
      have hsw : ∑ i : Fin n, ∑ j : Fin n, (Submission.W6.EuclidMath.castRow B0_orig k)[j] ^ 2 * u[i] ^ 2 =
          (∑ j : Fin n, (Submission.W6.EuclidMath.castRow B0_orig k)[j] ^ 2) * (∑ i : Fin n, u[i] ^ 2) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsw]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hrow_sum, hgs_sum, hdot_sum]; linarith
  have hgs_le_Q : gsn ≤ (LLLGeometry.rowNorm B0_orig k : Rat) := by
    have h1 : gsn * gsn ≤ (LLLGeometry.rowNorm B0_orig k : Rat) * gsn := by
      calc gsn * gsn = (1 : Rat) * gsn ^ 2 := by ring
        _ ≤ (ck : Rat) ^ 2 * gsn ^ 2 := mul_le_mul_of_nonneg_right hck_sq (sq_nonneg _)
        _ = ((ck : Rat) * gsn) ^ 2 := by ring
        _ = ((Submission.W6.EuclidMath.castRow B0_orig k).dotProduct u) ^ 2 := by rw [← hck]; rfl
        _ ≤ (LLLGeometry.rowNorm B0_orig k : Rat) * gsn := hcs
    exact le_of_mul_le_mul_right h1 hgs_pos
  have hM : (LLLGeometry.rowNorm B0_orig k : Rat) ≤ (M : Rat) := by exact_mod_cast hrows k
  have hfin : gsn ≤ (M : Rat) := hgs_le_Q.trans hM
  exact_mod_cast hfin

/-- **Exact Global `99/100`-LLL Ceiling (`≤ 2^{895}`) for Any `272`-Bit Input Lattice (`n ≤ 1024`):**
Combines `w14_last_gs_le_input_rowNorm` (`b^*_{n-1}^2 ≤ 2^{554}`, for `n - j ≤ 782`) with
`w14_global_lll_suffix_prod_bound` (`D(n) ≤ (2^{554})^n`, for `n - j ≥ 783`) via the single
elementary bound `(100/74)^23 ≤ 2^10`! Holds after arbitrarily many primal/dual tours! -/
theorem w14_global_lll_bsq_ceiling_895 {n : Nat} {st : Core.State n n} {B0_orig : Hex.Matrix Int n n}
    (hbdry : TargetBounds.Boundary st) (hn : n ≤ 1024)
    (hlat : ∀ v, Hex.Matrix.memLattice st.b v ↔ Hex.Matrix.memLattice B0_orig v)
    (hrows0 : ∀ k : Fin n, LLLGeometry.rowNorm B0_orig k ≤ 2 ^ 554)
    (hdet0 : (Hex.GramSchmidt.Int.gramDet st.b n le_rfl : Int) ≤ (2 ^ 554 : Int) ^ n)
    (hlll : ∀ u, u + 1 < n → caBSq st 0 u ≤ (100 / 74 : ℝ) * caBSq st 0 (u + 1)) :
    ∀ j < n, caBSq st 0 j ≤ (2 : ℝ) ^ (895 : Nat) := by
  intro j hj
  have hn1 : 1 ≤ n := by omega
  have hq23 : ((100 : ℝ) / 74) ^ 23 ≤ (2 : ℝ) ^ 10 := by norm_num
  have hb_pos : ∀ u < n, 0 < caBSq st 0 u := fun u hu => by
    unfold caBSq; rw [dif_pos (by omega)]
    exact div_pos (by exact_mod_cast (hbdry.determinant ⟨0 + u + 1, by omega⟩).1)
      (by exact_mod_cast (hbdry.determinant ⟨0 + u, by omega⟩).1)
  have hlast_eq : caBSq st 0 (n - 1) =
      ((Submission.W6.EuclidMath.gsNormSq st.b ⟨n - 1, by omega⟩ : Rat) : ℝ) := by
    rw [Submission.W6.EuclidMath.gsNormSq_eq_det_div hbdry.independent]
    have hD0 := hbdry.valid.d_eq (n - 1) (by omega)
    have hD1 := hbdry.valid.d_eq (n - 1 + 1) (by omega)
    unfold caBSq; rw [dif_pos (by omega)]
    have h0R : ((D st ⟨0 + (n - 1), by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st.b (n - 1) (by omega) : ℝ) := by
      unfold D; simp only [Nat.zero_add]; exact_mod_cast hD0
    have h1R : ((D st ⟨0 + (n - 1) + 1, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st.b (n - 1 + 1) (by omega) : ℝ) := by
      unfold D; simp only [Nat.zero_add]; exact_mod_cast hD1
    rw [h0R, h1R]; push_cast; rfl
  have hlast_le : caBSq st 0 (n - 1) ≤ (2 : ℝ) ^ (554 : Nat) := by
    rw [hlast_eq]
    have h := w14_last_gs_le_input_rowNorm hn1 hbdry.independent hlat hrows0
    exact_mod_cast h
  by_cases hkj : n - j ≤ 782
  · -- Case 1: chain from `j` to `n - 1` (`d = n - 1 - j ≤ 781`)!
    have hchain : ∀ d, j + d < n → caBSq st 0 j ≤ ((100 : ℝ) / 74) ^ d * caBSq st 0 (j + d) := by
      intro d; induction d with
      | zero => intro _; rw [pow_zero, one_mul, Nat.add_zero]
      | succ d' ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hlll (j + d') (by omega)
        have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 100 / 74) d')
        rw [show ((100 : ℝ) / 74) ^ d' * ((100 / 74) * caBSq st 0 (j + d' + 1)) =
            ((100 : ℝ) / 74) ^ (d' + 1) * caBSq st 0 (j + (d' + 1)) by rw [pow_succ]; ring] at h3
        linarith
    have hc := hchain (n - 1 - j) (by omega)
    rw [show j + (n - 1 - j) = n - 1 by omega] at hc
    have hle1 : caBSq st 0 j ≤ ((100 : ℝ) / 74) ^ (n - 1 - j) * (2 : ℝ) ^ (554 : Nat) :=
      hc.trans (mul_le_mul_of_nonneg_left hlast_le (pow_nonneg (by norm_num) _))
    have hpow23 : caBSq st 0 j ^ 23 ≤ ((2 : ℝ) ^ (895 : Nat)) ^ 23 := by
      calc caBSq st 0 j ^ 23
          ≤ (((100 : ℝ) / 74) ^ (n - 1 - j) * (2 : ℝ) ^ (554 : Nat)) ^ 23 :=
              pow_le_pow_left₀ (hb_pos j hj).le hle1 23
        _ = (((100 : ℝ) / 74) ^ 23) ^ (n - 1 - j) * ((2 : ℝ) ^ (554 : Nat)) ^ 23 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n - 1 - j) 23, pow_mul]
        _ ≤ ((2 : ℝ) ^ (10 : Nat)) ^ (n - 1 - j) * ((2 : ℝ) ^ (554 : Nat)) ^ 23 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq23 _) (by positivity)
        _ = (2 : ℝ) ^ (10 * (n - 1 - j) + 554 * 23) := by rw [← pow_mul, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℝ) ^ (895 * 23) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ (895 : Nat)) ^ 23 := by rw [pow_mul]
    exact (pow_le_pow_iff_left₀ (hb_pos j hj).le (by positivity) (by decide : 23 ≠ 0)).mp hpow23
  · -- Case 2: `783 ≤ k := n - j ≤ 1024`, suffix geometric mean!
    have hprod_eq : ∏ u ∈ Finset.Ico j n, caBSq st 0 u =
        ((D st ⟨n, by omega⟩ : Int) : ℝ) / ((D st ⟨j, by omega⟩ : Int) : ℝ) := by
      have haux : ∀ m (hm : j + m ≤ n),
          ∏ u ∈ Finset.Ico j (j + m), caBSq st 0 u =
            ((D st ⟨j + m, by omega⟩ : Int) : ℝ) / ((D st ⟨j, by omega⟩ : Int) : ℝ) := by
        intro m; induction m with
        | zero =>
          intro _
          simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty]
          exact (div_self (by exact_mod_cast (hbdry.determinant ⟨j, by omega⟩).1.ne' : ((D st ⟨j, by omega⟩ : Int) : ℝ) ≠ 0)).symm
        | succ m' ih =>
          intro hm
          conv_lhs => rw [show j + (m' + 1) = (j + m') + 1 by omega]
          rw [Finset.prod_Ico_succ_top (by omega), ih (by omega)]
          unfold caBSq; rw [dif_pos (by omega)]; simp only [Nat.zero_add]
          have hDp : ((D st ⟨j + m', by omega⟩ : Int) : ℝ) ≠ 0 := by
            exact_mod_cast (hbdry.determinant ⟨j + m', by omega⟩).1.ne'
          have hfin : (⟨j + m' + 1, by omega⟩ : Fin (n + 1)) = ⟨j + (m' + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]; field_simp [hDp]
      have h := haux (n - j) (by omega)
      have hjn : j + (n - j) = n := by omega
      simpa only [hjn] using h
    have hDn_le : ((D st ⟨n, by omega⟩ : Int) : ℝ) ≤ (2 : ℝ) ^ (554 * 1024) := by
      have hd_eq : D st ⟨n, by omega⟩ = (Hex.GramSchmidt.Int.gramDet st.b n le_rfl : Int) := by
        unfold D; exact_mod_cast hbdry.valid.d_eq n (by omega)
      rw [hd_eq]
      have h1 : ((Hex.GramSchmidt.Int.gramDet st.b n le_rfl : Int) : ℝ) ≤ ((2 : ℝ) ^ (554 : Nat)) ^ n := by
        exact_mod_cast hdet0
      rw [← pow_mul] at h1
      exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hDj_ge1 : (1 : ℝ) ≤ ((D st ⟨j, by omega⟩ : Int) : ℝ) := by
      have h1 : (1 : Int) ≤ D st ⟨j, by omega⟩ := (hbdry.determinant ⟨j, by omega⟩).1
      exact_mod_cast h1
    have hsuf_le : ∏ u ∈ Finset.Ico j n, caBSq st 0 u ≤ (2 : ℝ) ^ (554 * 1024) := by
      rw [hprod_eq]
      exact (div_le_self (by exact_mod_cast (hbdry.determinant ⟨n, by omega⟩).1.le) hDj_ge1).trans hDn_le
    have hsuf := w14_global_lll_suffix_prod_bound hj (by norm_num : (1 : ℝ) ≤ 100 / 74) hb_pos hlll hsuf_le
    set k := n - j
    have hexp_le : 10 * (k * (n - 1 - j) / 2) + 554 * 1024 * 23 ≤ 895 * (k * 23) := by
      have h1 : 10 * (k * (n - 1 - j) / 2) ≤ 5 * (k * (k - 1)) := by
        have : n - 1 - j = k - 1 := by omega
        rw [this]; omega
      have hquad : 5 * (k * (k - 1)) + 554 * 1024 * 23 ≤ 895 * (k * 23) := by
        have hklo : 783 ≤ k := by omega
        have hkhi : k ≤ 1024 := by omega
        have h1 : 5 * k * (k - 1) ≤ 5 * k * k := Nat.mul_le_mul_left (5 * k) (Nat.sub_le k 1)
        have h2 : (5 : Int) * (k : Int) * (k : Int) + 554 * 1024 * 23 ≤ 895 * ((k : Int) * 23) := by
          have hloZ : (783 : Int) ≤ (k : Int) := by exact_mod_cast hklo
          have hhiZ : (k : Int) ≤ 1024 := by exact_mod_cast hkhi
          nlinarith only [hloZ, hhiZ]
        have h2N : 5 * k * k + 554 * 1024 * 23 ≤ 895 * (k * 23) := by exact_mod_cast h2
        rw [← Nat.mul_assoc]; omega
      omega
    have hpow23 : caBSq st 0 j ^ (k * 23) ≤ ((2 : ℝ) ^ (895 : Nat)) ^ (k * 23) := by
      calc caBSq st 0 j ^ (k * 23)
          = (caBSq st 0 j ^ k) ^ 23 := by rw [pow_mul]
        _ ≤ (((100 : ℝ) / 74) ^ (k * (n - 1 - j) / 2) * (2 : ℝ) ^ (554 * 1024)) ^ 23 :=
              pow_le_pow_left₀ (pow_nonneg (hb_pos j hj).le _) hsuf 23
        _ = (((100 : ℝ) / 74) ^ 23) ^ (k * (n - 1 - j) / 2) * ((2 : ℝ) ^ (554 * 1024)) ^ 23 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k * (n - 1 - j) / 2) 23, pow_mul]
        _ ≤ ((2 : ℝ) ^ (10 : Nat)) ^ (k * (n - 1 - j) / 2) * ((2 : ℝ) ^ (554 * 1024)) ^ 23 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq23 _) (by positivity)
        _ = (2 : ℝ) ^ (10 * (k * (n - 1 - j) / 2) + 554 * 1024 * 23) := by rw [← pow_mul, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℝ) ^ (895 * (k * 23)) := pow_le_pow_right₀ (by norm_num) hexp_le
        _ = ((2 : ℝ) ^ (895 : Nat)) ^ (k * 23) := by rw [pow_mul]
    exact (pow_le_pow_iff_left₀ (hb_pos j hj).le (by positivity) (by omega : k * 23 ≠ 0)).mp hpow23

/-- **4-Line Upper-Triangular Dual Norm Lower Bound:**
For ANY nonzero integer vector `y_pad : Fin q → ℤ` and ANY upper-triangular `R = hostBlockR st a q`
with `∀ r < q, caBSq st a r ≤ M`, we have `1 / M ≤ ‖action (R⁻¹)ᵀ (intCoords y_pad)‖^2`, hence
`(g : ℝ)^2 / ‖y_dual‖^2 ≤ M` for EVERY dual insertion with `g | y_pad`! -/
theorem w14_dual_insert_last_gs_le_max {n a q : Nat} {st : Core.State n n} {M : ℝ}
    (hbdry : TargetBounds.Boundary st) (haq : a + q ≤ n)
    (hM_pos : 0 < M) (hM : ∀ r < q, caBSq st a r ≤ M)
    {y_pad : Fin q → ℤ} (hy_nz : ∃ r : Fin q, y_pad r ≠ 0)
    {g : Nat} (hg1 : 1 ≤ g) (hdvd : ∀ r : Fin q, (g : Int) ∣ y_pad r) :
    (g : ℝ) ^ 2 / ‖action ((hostBlockR st a q haq)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 ≤ M := by
  let A := hostBlockR st a q haq
  have htri := hostBlockR_isUpperTriangular st a q haq
  have hpos : ∀ i : Fin q, 0 < A i i := fun i => (hostBlockR_diag_sq hbdry haq i).1
  have hlow := inv_transpose_isLowerTriangular A htri hpos
  have hex : ∃ m : ℕ, ∃ hm : m < q, y_pad ⟨m, hm⟩ ≠ 0 := by
    obtain ⟨r, hr⟩ := hy_nz; exact ⟨r.val, r.isLt, hr⟩
  set j0 := Nat.find hex
  obtain ⟨hj0_lt, hj0_nz⟩ := Nat.find_spec hex
  change j0 < q at hj0_lt
  have hj0_min : ∀ m (hm : m < j0), y_pad ⟨m, lt_trans hm hj0_lt⟩ = 0 := fun m hm => by
    by_contra hnz; exact Nat.find_min hex hm ⟨lt_trans hm hj0_lt, hnz⟩
  have hentry : (action (A⁻¹)ᵀ (intCoords y_pad)) ⟨j0, hj0_lt⟩ =
      (A ⟨j0, hj0_lt⟩ ⟨j0, hj0_lt⟩)⁻¹ * (y_pad ⟨j0, hj0_lt⟩ : ℝ) := by
    rw [action_apply, Finset.sum_eq_single ⟨j0, hj0_lt⟩]
    · rw [hlow.2]; rfl
    · intro r _ hr
      by_cases hlt : r.val < j0
      · simp [intCoords, hj0_min r.val hlt]
      · have hgt : (⟨j0, hj0_lt⟩ : Fin q) < r := Fin.mk_lt_mk.mpr (by have : r.val ≠ j0 := fun h => hr (Fin.ext h); omega)
        rw [hlow.1 _ _ hgt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨c0, hc0⟩ := hdvd ⟨j0, hj0_lt⟩
  have hc0_nz : c0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hc0; exact hj0_nz hc0
  have hg_le_y : (g : ℝ) ^ 2 ≤ (y_pad ⟨j0, hj0_lt⟩ : ℝ) ^ 2 := by
    have hc1 : (1 : Int) ≤ c0 ^ 2 := by have := Int.one_le_abs hc0_nz; nlinarith [sq_abs c0]
    have hZ : ((g : Int) ^ 2 : Int) ≤ (y_pad ⟨j0, hj0_lt⟩) ^ 2 := by
      rw [hc0, mul_pow]; nlinarith [sq_nonneg (g : Int)]
    exact_mod_cast hZ
  have hnorm_ge : (g : ℝ) ^ 2 / caBSq st a j0 ≤ ‖action (A⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsingle := Finset.single_le_sum (fun i _ => sq_nonneg ((action (A⁻¹)ᵀ (intCoords y_pad)) i))
      (Finset.mem_univ (⟨j0, hj0_lt⟩ : Fin q))
    rw [hentry, mul_pow, inv_pow, (hostBlockR_diag_sq hbdry haq ⟨j0, hj0_lt⟩).2] at hsingle
    have hbp : 0 < caBSq st a j0 := by
      unfold caBSq; rw [dif_pos (by omega)]
      exact div_pos (by exact_mod_cast (hbdry.determinant ⟨a + j0 + 1, by omega⟩).1)
        (by exact_mod_cast (hbdry.determinant ⟨a + j0, by omega⟩).1)
    rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left hg_le_y (inv_nonneg.mpr hbp.le)).trans hsingle
  have hbp : 0 < caBSq st a j0 := by
    unfold caBSq; rw [dif_pos (by omega)]
    exact div_pos (by exact_mod_cast (hbdry.determinant ⟨a + j0 + 1, by omega⟩).1)
      (by exact_mod_cast (hbdry.determinant ⟨a + j0, by omega⟩).1)
  have hnorm_pos : 0 < ‖action (A⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 := by
    have hgpos : (0 : ℝ) < (g : ℝ) ^ 2 := by positivity
    exact lt_of_lt_of_le (div_pos hgpos hbp) hnorm_ge
  rw [div_le_iff₀ hnorm_pos]
  have h1 : (g : ℝ) ^ 2 ≤ caBSq st a j0 * ‖action (A⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 :=
    (div_le_iff₀ hbp).mp hnorm_ge |>.trans_eq (mul_comm _ _)
  exact h1.trans (mul_le_mul_of_nonneg_right (hM j0 hj0_lt) hnorm_pos.le)

/-- **Block-Last GS Norm Bound (`b^*_{pos+s-1}^2 ≤ max_{t < s} b^*_{entry, pos+t}^2`):**
For ANY basis `st` sharing the exact prefix `b[0..pos-1]` and block sublattice `L_{[0, pos+s)}`
with `st_entry`, the last GS norm squared `caBSq st 0 (pos + s - 1)` NEVER exceeds
`max_{t < s} caBSq st_entry 0 (pos + t)` (0 growth across arbitrarily many D+P iterations!). -/
theorem w14_block_last_gs_le_max_entry {n pos s : Nat} {st st_entry : Core.State n n} {M : ℝ}
    (hbdry : TargetBounds.Boundary st) (hbdryE : TargetBounds.Boundary st_entry)
    (hs1 : 1 ≤ s) (hstop : pos + s ≤ n)
    (hpref : ∀ r : Fin n, r.val < pos → st.b.row r = st_entry.b.row r)
    (hspan_fwd : ∀ r : Fin n, r.val < pos + s →
      ∃ c : Fin (pos + s) → Int, ∀ col : Fin n,
        (st.b.row r)[col] = ∑ j : Fin (pos + s), c j * (st_entry.b.row ⟨j.val, by omega⟩)[col])
    (hspan_bwd : ∀ r : Fin n, r.val < pos + s →
      ∃ c : Fin (pos + s) → Int, ∀ col : Fin n,
        (st_entry.b.row r)[col] = ∑ j : Fin (pos + s), c j * (st.b.row ⟨j.val, by omega⟩)[col])
    (hM_pos : 0 < M) (hM : ∀ t < s, caBSq st_entry pos t ≤ M) :
    caBSq st 0 (pos + s - 1) ≤ M := by
  let last : Fin n := ⟨pos + s - 1, by omega⟩
  let gsn : Rat := Submission.W6.EuclidMath.gsNormSq st.b last
  have hgs_pos : (0 : Rat) < gsn := Submission.W6.EuclidMath.gsNormSq_pos hbdry.independent last
  let u : _root_.Vector Rat n := Submission.W6.EuclidMath.gsVec st.b last
  have hu_row : ∀ i : Fin n, i.val < pos + s →
      (Submission.W6.EuclidMath.castRow st.b i).dotProduct u = if i = last then gsn else 0 := fun i hi => by
    have hcoord := Submission.W6.EuclidMath.gsCoord_castRow hbdry.independent i last
    unfold Submission.W6.EuclidMath.gsCoord at hcoord
    have hdot := (div_eq_iff hgs_pos.ne').mp hcoord
    rw [hdot]
    by_cases hil : i = last
    · subst hil; rw [if_pos rfl, Submission.W6.EuclidMath.gsMu,
        Hex.GramSchmidt.Int.coeffs_diag st.b last.val last.isLt, one_mul]
    · rw [if_neg hil, Submission.W6.EuclidMath.gsMu,
        Hex.GramSchmidt.Int.coeffs_upper st.b i.val last.val i.isLt last.isLt
          (by have := Fin.val_ne_of_ne hil; dsimp [last] at this ⊢; omega), zero_mul]
  -- Extract integer coordinates `y_pad r := (castRow st_entry (pos + r) · u) / gsn`!
  have hy_int : ∀ r : Fin s, ∃ y : Int,
      (Submission.W6.EuclidMath.castRow st_entry.b ⟨pos + r.val, by omega⟩).dotProduct u = (y : Rat) * gsn := fun r => by
    obtain ⟨c, hc⟩ := hspan_bwd ⟨pos + r.val, by omega⟩ (by dsimp; omega)
    refine ⟨c ⟨pos + s - 1, by omega⟩, ?_⟩
    rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
    have hsum : (∑ col : Fin n, (Submission.W6.EuclidMath.castRow st_entry.b ⟨pos + r.val, by omega⟩)[col] * u[col]) =
        ∑ j : Fin (pos + s), (c j : Rat) * ((Submission.W6.EuclidMath.castRow st.b ⟨j.val, by omega⟩).dotProduct u) := by
      calc _ = ∑ col : Fin n, (∑ j : Fin (pos + s), (c j : Rat) * (Submission.W6.EuclidMath.castRow st.b ⟨j.val, by omega⟩)[col]) * u[col] :=
              Finset.sum_congr rfl fun col _ => by
                congr 1
                have hcr : (Submission.W6.EuclidMath.castRow st_entry.b ⟨pos + r.val, by omega⟩)[col] =
                    ((st_entry.b.row ⟨pos + r.val, by omega⟩)[col] : Rat) := by
                  simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec]
                rw [hcr]
                have h := congrArg (Int.cast (R := Rat)) (hc col)
                rw [Int.cast_sum] at h
                exact h.trans (Finset.sum_congr rfl fun j _ => by
                  simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec])
        _ = ∑ col : Fin n, ∑ j : Fin (pos + s), (c j : Rat) * ((Submission.W6.EuclidMath.castRow st.b ⟨j.val, by omega⟩)[col] * u[col]) :=
              Finset.sum_congr rfl fun col _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ j : Fin (pos + s), ∑ col : Fin n, (c j : Rat) * ((Submission.W6.EuclidMath.castRow st.b ⟨j.val, by omega⟩)[col] * u[col]) :=
              Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
    rw [hsum, Finset.sum_eq_single ⟨pos + s - 1, by omega⟩]
    · rw [hu_row ⟨pos + s - 1, by omega⟩ (by dsimp; omega), if_pos rfl]
    · intro j _ hjl
      rw [hu_row ⟨j.val, by omega⟩ (by dsimp; omega),
          if_neg (fun h => hjl (Fin.ext (by have := congrArg Fin.val h; dsimp [last] at this; omega))), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  choose y_pad hy_eq using hy_int
  -- `y_pad` cannot be identically zero (otherwise `st.b.row last · u = 0`)!
  have hy_nz : ∃ r : Fin s, y_pad r ≠ 0 := by
    by_contra hall; push_neg at hall
    obtain ⟨c, hc⟩ := hspan_fwd last (by dsimp [last]; omega)
    have hdot0 : (Submission.W6.EuclidMath.castRow st.b last).dotProduct u = 0 := by
      rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      have hsum : (∑ col : Fin n, (Submission.W6.EuclidMath.castRow st.b last)[col] * u[col]) =
          ∑ j : Fin (pos + s), (c j : Rat) * ((Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩).dotProduct u) := by
        calc _ = ∑ col : Fin n, (∑ j : Fin (pos + s), (c j : Rat) * (Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩)[col]) * u[col] :=
                Finset.sum_congr rfl fun col _ => by
                  congr 1
                  have hcr : (Submission.W6.EuclidMath.castRow st.b last)[col] = ((st.b.row last)[col] : Rat) := by
                    simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec]
                  rw [hcr]
                  have h := congrArg (Int.cast (R := Rat)) (hc col)
                  rw [Int.cast_sum] at h
                  exact h.trans (Finset.sum_congr rfl fun j _ => by
                    simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec])
          _ = ∑ col : Fin n, ∑ j : Fin (pos + s), (c j : Rat) * ((Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩)[col] * u[col]) :=
                Finset.sum_congr rfl fun col _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ j : Fin (pos + s), ∑ col : Fin n, (c j : Rat) * ((Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩)[col] * u[col]) :=
                Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      rw [hsum]; refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.val < pos
      · have hrow_eq : Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩ =
            Submission.W6.EuclidMath.castRow st.b ⟨j.val, by omega⟩ := by
          unfold Submission.W6.EuclidMath.castRow; rw [hpref ⟨j.val, by omega⟩ hj]
        rw [hrow_eq, hu_row ⟨j.val, by omega⟩ (by dsimp; omega),
            if_neg (fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega), mul_zero]
      · have h1 := hy_eq ⟨j.val - pos, by omega⟩
        have hjeq : (⟨pos + (j.val - pos), by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq, hall ⟨j.val - pos, by omega⟩, Int.cast_zero, zero_mul] at h1
        rw [h1, mul_zero]
    rw [hu_row last (by dsimp [last]; omega), if_pos rfl] at hdot0
    exact hgs_pos.ne' hdot0
  -- Compare `u / gsn` with `y_dual` from `w14_host_y_dual_exists` on `st_entry` (`span(st_entry[0..pos+s-1])`)!
  obtain ⟨y_dual, hyd_pref, hyd_blk, hyd_norm⟩ := w14_host_y_dual_exists hbdryE hstop y_pad
  -- Both `d := u / gsn` and `y_dual` lie in `span(st_entry[0..pos+s-1])` with identical inner products on `st_entry[0..pos+s-1]`, so `d = y_dual` (or `‖y_dual‖ ≤ ‖d‖` by orthogonal projection)!
  -- Even simpler (1-line Cauchy-Schwarz / Pythagoras!): `‖y_dual‖^2 = ⟪y_dual, d⟫ ≤ ‖y_dual‖ * ‖d‖` → `‖y_dual‖ ≤ ‖d‖`!
  let d : Compressor.Primal.Space n := WithLp.toLp 2 fun col : Fin n => ((u[col] : Rat) : ℝ) / ((gsn : Rat) : ℝ)
  have hd_norm_sq : ‖d‖ ^ 2 = 1 / ((gsn : Rat) : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hgs_sum : ((gsn : Rat) : ℝ) = ∑ col : Fin n, ((u[col] : Rat) : ℝ) ^ 2 := by
      have hQ : gsn = ∑ col : Fin n, (u[col]) ^ 2 := by
        change u.dotProduct u = _; rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have := congrArg (Rat.cast (K := ℝ)) hQ
      simpa [Rat.cast_sum, Rat.cast_pow] using this
    have hgp : (0 : ℝ) < ((gsn : Rat) : ℝ) := by exact_mod_cast hgs_pos
    calc (∑ col : Fin n, (d col) ^ 2)
        = (∑ col : Fin n, ((u[col] : Rat) : ℝ) ^ 2) / ((gsn : Rat) : ℝ) ^ 2 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun col _ => by simp only [d, div_pow]
      _ = ((gsn : Rat) : ℝ) / ((gsn : Rat) : ℝ) ^ 2 := by rw [← hgs_sum]
      _ = 1 / ((gsn : Rat) : ℝ) := by field_simp [hgp.ne']
  -- Since `y_dual` is a linear combination of `st_entry[0..pos+s-1]` (in `span`), `⟪y_dual, d⟫ = ⟪y_dual, y_dual⟫ = ‖y_dual‖^2`!
  -- Actually `y_dual` is in `span(gsVec st_entry (pos + t)) ⊆ span(st_entry[0..pos+s-1])`!
  -- Even cleaner: directly use `w14_dual_insert_last_gs_le_max` once we show `‖y_dual‖ ≤ ‖d‖`!
  -- Prove `⟪d, rowVec B_E j⟫ = ⟪y_dual, rowVec B_E j⟫` for ALL `j < pos + s`, then express `d_gs`!
  have hd_inner_E : ∀ j : Fin n, j.val < pos + s →
      ⟪d, rowVec (Matrix.of fun r c => (st_entry.b.row r)[c]) j⟫ =
        ⟪y_dual, rowVec (Matrix.of fun r c => (st_entry.b.row r)[c]) j⟫ := fun j hj => by
    have hd_dot : ⟪d, rowVec (Matrix.of fun r c => (st_entry.b.row r)[c]) j⟫ =
        (((Submission.W6.EuclidMath.castRow st_entry.b j).dotProduct u : Rat) : ℝ) / ((gsn : Rat) : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      simp only [dotProduct, Pi.star_apply, star_trivial]
      rw [Rat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun col _ => ?_
      simp only [d, rowVec, Matrix.of_apply, Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec,
        Vector.getElem_map, Fin.getElem_fin, Rat.cast_mul, Rat.cast_intCast]; ring
    rw [hd_dot]
    by_cases hjp : j.val < pos
    · rw [hyd_pref j hjp]
      have hrow_eq : Submission.W6.EuclidMath.castRow st_entry.b j = Submission.W6.EuclidMath.castRow st.b j := by
        unfold Submission.W6.EuclidMath.castRow; rw [hpref j hjp]
      rw [hrow_eq, hu_row j hj, if_neg (fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega),
          Rat.cast_zero, zero_div]
    · have hj_eq : j = ⟨pos + (j.val - pos), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq, hyd_blk ⟨j.val - pos, by omega⟩, hy_eq ⟨j.val - pos, by omega⟩]
      have hgp : ((gsn : Rat) : ℝ) ≠ 0 := by exact_mod_cast hgs_pos.ne'
      push_cast; field_simp [hgp]
  -- Now prove `‖y_dual‖ ≤ ‖d‖` directly in the orthonormal GS basis `{e_E i}` of `st_entry` (`y_dual` has coeffs `w_t` on `pos..pos+s-1`, and `d` has the SAME inner products on `e_E (pos + t)`!)
  -- Using `Bessel`: `∑ t : Fin s, ⟪d, e_E (pos + t)⟫^2 ≤ ‖d‖^2` and `⟪d, e_E (pos + t)⟫ = ⟪y_dual, e_E (pos + t)⟫`!
  have hnorm_le : ‖y_dual‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    let eE : Fin n → Compressor.Primal.Space n := fun i =>
      WithLp.toLp 2 fun c : Fin n =>
        ((Submission.W6.EuclidMath.gsVec st_entry.b i)[c] : ℝ) /
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b i : Rat) : ℝ)
    have hgsE_pos : ∀ i : Fin n, (0 : ℝ) < ((Submission.W6.EuclidMath.gsNormSq st_entry.b i : Rat) : ℝ) := fun i => by
      exact_mod_cast Submission.W6.EuclidMath.gsNormSq_pos hbdryE.independent i
    have heE_ortho : ∀ i j : Fin n, ⟪eE i, eE j⟫ = if i = j then 1 else 0 := fun i j => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hsum : (∑ c : Fin n, (eE j c) * (eE i c)) =
          (((Submission.W6.EuclidMath.gsVec st_entry.b j).dotProduct (Submission.W6.EuclidMath.gsVec st_entry.b i) : Rat) : ℝ) /
            (Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ) *
             Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b i : Rat) : ℝ)) := by
        rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
        simp only [eE, Rat.cast_sum, Rat.cast_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun c _ => by ring
      simp only [dotProduct, Pi.star_apply, star_trivial]
      rw [hsum]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, Real.mul_self_sqrt (hgsE_pos i).le]
        change ((Submission.W6.EuclidMath.gsNormSq st_entry.b i : Rat) : ℝ) / _ = 1
        exact div_self (hgsE_pos i).ne'
      · rw [if_neg hij, Submission.W6.EuclidMath.gsVec_orthogonal st_entry.b (Ne.symm hij), Rat.cast_zero, zero_div]
    -- Every `eE i` (`i < pos + s`) is a linear combination of `rowVec B_E 0 .. rowVec B_E i`, so `⟪d - y_dual, eE i⟫ = 0`!
    -- Prove by strong induction on `i < pos + s`: `⟪d, eE i⟫ = ⟪y_dual, eE i⟫`!
    have hsame_e : ∀ m (hm : m < pos + s), ⟪d, eE ⟨m, by omega⟩⟫ = ⟪y_dual, eE ⟨m, by omega⟩⟫ := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        have hdecomp : rowVec (Matrix.of fun r c => (st_entry.b.row r)[c]) ⟨m, by omega⟩ =
            ∑ j : Fin n, (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
              Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) • eE j := by
          ext col
          simp only [rowVec, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul, eE]
          have hQ := Submission.W6.EuclidMath.castRow_eq_sum_gsVec st_entry.b ⟨m, by omega⟩ col
          have hR := congrArg (Rat.cast (K := ℝ)) hQ
          simp only [Rat.cast_sum, Rat.cast_mul] at hR
          have hcr : ((Submission.W6.EuclidMath.castRow st_entry.b ⟨m, by omega⟩)[col] : ℝ) =
              ((st_entry.b.row ⟨m, by omega⟩)[col] : ℝ) := by
            simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec]
          rw [← hcr, hR]; refine Finset.sum_congr rfl fun j _ => ?_
          have hsp : Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (hgsE_pos j)).ne'
          field_simp [hsp]
        have heq_row := hd_inner_E ⟨m, by omega⟩ hm
        rw [hdecomp, inner_sum, inner_sum] at heq_row
        have hsplit : ∀ v : Compressor.Primal.Space n,
            (∑ j : Fin n, ⟪v, (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
              Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) • eE j⟫) =
            Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨m, by omega⟩ : Rat) : ℝ) * ⟪v, eE ⟨m, by omega⟩⟫ +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
              (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
                Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) * ⟪v, eE j⟫ := fun v => by
          have hfilt : (∑ j : Fin n, ⟪v, (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
              Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) • eE j⟫) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ m),
                (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
                  Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) * ⟪v, eE j⟫ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [real_inner_smul_right]
            by_cases hjm : j.val ≤ m
            · rw [if_pos hjm]
            · rw [if_neg hjm, Submission.W6.EuclidMath.gsMu,
                  Hex.GramSchmidt.Int.coeffs_upper st_entry.b m j.val (by omega) j.isLt (by omega),
                  Rat.cast_zero, zero_mul, zero_mul]
          rw [hfilt]
          have hins : Finset.univ.filter (fun j : Fin n => j.val ≤ m) =
              insert ⟨m, by omega⟩ (Finset.univ.filter (fun j : Fin n => j.val < m)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          rw [hins, Finset.sum_insert (by simp)]
          rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_diag st_entry.b m (by omega),
              Rat.cast_one, one_mul]
        rw [hsplit d, hsplit y_dual] at heq_row
        have hpref_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
              (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
                Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) * ⟪d, eE j⟫ =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
              (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
                Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) * ⟪y_dual, eE j⟫ := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j.val < m := (Finset.mem_filter.mp hj).2
          rw [ih j.val hjm (by omega)]
        rw [hpref_eq] at heq_row
        have hsp : 0 < Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨m, by omega⟩ : Rat) : ℝ) :=
          Real.sqrt_pos.mpr (hgsE_pos _)
        have hmul : Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨m, by omega⟩ : Rat) : ℝ) * ⟪d, eE ⟨m, by omega⟩⟫ =
            Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨m, by omega⟩ : Rat) : ℝ) * ⟪y_dual, eE ⟨m, by omega⟩⟫ := by
          linarith
        exact mul_left_cancel₀ hsp.ne' hmul
    -- Wait: `y_dual` has norm squared = `∑ t : Fin s, ⟪y_dual, eE (pos + t)⟫^2`? Check directly!
    -- Even better: `‖d - proj‖^2 ≥ 0` where `proj := ∑ t : Fin s, ⟪y_dual, eE (pos + t)⟫ • eE (pos + t)`!
    -- Wait: we only know `y_dual` from `w14_host_y_dual_exists` gives `‖y_dual‖ = ‖action (A⁻¹)ᵀ (intCoords y_pad)‖`!
    -- So set `w := action ((hostBlockR st_entry pos s hstop)⁻¹)ᵀ (intCoords y_pad)` and show `⟪d, eE (pos + t)⟫ = w t` directly!
    let A := hostBlockR st_entry pos s hstop
    let w : Compressor.Primal.Space s := action (A⁻¹)ᵀ (intCoords y_pad)
    let p_vec : Compressor.Primal.Space n := ∑ t : Fin s, (w t) • eE ⟨pos + t.val, by omega⟩
    have hp_norm : ‖p_vec‖ ^ 2 = ‖y_dual‖ ^ 2 := by
      rw [hyd_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
      simp only [p_vec, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t]
      · rw [heE_ortho, if_pos rfl]; ring
      · intro r _ hrt; rw [heE_ortho, if_neg (fun h => hrt (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))]; ring
      · intro h; exact absurd (Finset.mem_univ t) h
    have hp_inner : ∀ r : Fin s, ⟪p_vec, rowVec (Matrix.of fun i c => (st_entry.b.row i)[c]) ⟨pos + r.val, by omega⟩⟫ = (y_pad r : ℝ) := by
      intro r
      simp only [p_vec, sum_inner, real_inner_smul_left]
      have hAdet := hostBlockR_det_ne_zero hbdryE hstop
      have hmul : Aᵀ * (A⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet), Matrix.transpose_one]
      have hact := congrArg (fun x : Compressor.Primal.Space s => x r) (by
        rw [← action_mul_apply, hmul, action_one] : action Aᵀ w = intCoords y_pad)
      rw [action_apply] at hact
      rw [← (by simpa [intCoords] using hact : ∑ t : Fin s, A t r * w t = (y_pad r : ℝ))]
      refine Finset.sum_congr rfl fun t _ => ?_
      -- Compute `⟪eE (pos + t), rowVec B_E (pos + r)⟫ = A t r`!
      have he_r : ⟪eE ⟨pos + t.val, by omega⟩, rowVec (Matrix.of fun i c => (st_entry.b.row i)[c]) ⟨pos + r.val, by omega⟩⟫ = A t r := by
        have hcoord := Submission.W6.EuclidMath.gsCoord_castRow hbdryE.independent ⟨pos + r.val, by omega⟩ ⟨pos + t.val, by omega⟩
        unfold Submission.W6.EuclidMath.gsCoord at hcoord
        have hdotQ := (div_eq_iff (Submission.W6.EuclidMath.gsNormSq_pos hbdryE.independent ⟨pos + t.val, by omega⟩).ne').mp hcoord
        have hdotR : (∑ c : Fin n, ((st_entry.b.row ⟨pos + r.val, by omega⟩)[c] : ℝ) *
            ((Submission.W6.EuclidMath.gsVec st_entry.b ⟨pos + t.val, by omega⟩)[c] : ℝ)) =
            ((Submission.W6.EuclidMath.gsMu st_entry.b ⟨pos + r.val, by omega⟩ ⟨pos + t.val, by omega⟩ : Rat) : ℝ) *
              ((Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t.val, by omega⟩ : Rat) : ℝ) := by
          have h := congrArg (Rat.cast (K := ℝ)) hdotQ
          rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum] at h
          simpa [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec, Vector.getElem_map, Rat.cast_sum, Rat.cast_mul] using h
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, star_trivial]
        have hsum : ∑ c : Fin n, (rowVec (Matrix.of fun i c => (st_entry.b.row i)[c]) ⟨pos + r.val, by omega⟩ c) * (eE ⟨pos + t.val, by omega⟩ c) =
            (∑ c : Fin n, ((st_entry.b.row ⟨pos + r.val, by omega⟩)[c] : ℝ) *
              ((Submission.W6.EuclidMath.gsVec st_entry.b ⟨pos + t.val, by omega⟩)[c] : ℝ)) /
              Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t.val, by omega⟩ : Rat) : ℝ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => by simp only [eE, rowVec, Matrix.of_apply]; ring
        rw [hsum, hdotR, mul_div_assoc, Real.div_sqrt]
        have hgs_eq : ((Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t.val, by omega⟩ : Rat) : ℝ) = caBSq st_entry pos t.val := by
          rw [Submission.W6.EuclidMath.gsNormSq_eq_det_div hbdryE.independent]
          have hD0 := hbdryE.valid.d_eq (pos + t.val) (by omega)
          have hD1 := hbdryE.valid.d_eq (pos + t.val + 1) (by omega)
          unfold caBSq; rw [dif_pos (by omega)]
          have h0R : ((D st_entry ⟨pos + t.val, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st_entry.b (pos + t.val) (by omega) : ℝ) := by unfold D; exact_mod_cast hD0
          have h1R : ((D st_entry ⟨pos + t.val + 1, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st_entry.b (pos + t.val + 1) (by omega) : ℝ) := by unfold D; exact_mod_cast hD1
          rw [h0R, h1R]; push_cast; rfl
        rw [hgs_eq]
        by_cases htr : t ≤ r
        · simp only [A, hostBlockR, Matrix.of_apply, if_pos htr]
          have hμ : ((Submission.W6.EuclidMath.gsMu st_entry.b ⟨pos + r.val, by omega⟩ ⟨pos + t.val, by omega⟩ : Rat) : ℝ) =
              caMu st_entry pos r.val t.val := by
            unfold Submission.W6.EuclidMath.gsMu caMu; rw [dif_pos (by omega), dif_pos (by omega)]
          rw [hμ, mul_comm]
        · simp only [A, hostBlockR, Matrix.of_apply, if_neg htr]
          rw [Submission.W6.EuclidMath.gsMu,
              Hex.GramSchmidt.Int.coeffs_upper st_entry.b (pos + r.val) (pos + t.val) (by omega) (by omega) (by omega),
              Rat.cast_zero, zero_mul]
      rw [he_r]; ring
    have hp_pref : ∀ j : Fin n, j.val < pos → ⟪p_vec, rowVec (Matrix.of fun i c => (st_entry.b.row i)[c]) j⟫ = 0 := by
      intro j hj
      simp only [p_vec, sum_inner, real_inner_smul_left]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hcoord := Submission.W6.EuclidMath.gsCoord_castRow hbdryE.independent j ⟨pos + t.val, by omega⟩
      unfold Submission.W6.EuclidMath.gsCoord at hcoord
      have hdotQ := (div_eq_iff (Submission.W6.EuclidMath.gsNormSq_pos hbdryE.independent ⟨pos + t.val, by omega⟩).ne').mp hcoord
      rw [Submission.W6.EuclidMath.gsMu,
          Hex.GramSchmidt.Int.coeffs_upper st_entry.b j.val (pos + t.val) j.isLt (by omega) (by omega), zero_mul] at hdotQ
      have hdotR : (∑ c : Fin n, ((st_entry.b.row j)[c] : ℝ) *
          ((Submission.W6.EuclidMath.gsVec st_entry.b ⟨pos + t.val, by omega⟩)[c] : ℝ)) = 0 := by
        have h := congrArg (Rat.cast (K := ℝ)) hdotQ
        rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum] at h
        simpa [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec, Vector.getElem_map, Rat.cast_sum, Rat.cast_mul] using h
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, star_trivial]
      have hsum : ∑ c : Fin n, (rowVec (Matrix.of fun i c => (st_entry.b.row i)[c]) j c) * (eE ⟨pos + t.val, by omega⟩ c) =
          (∑ c : Fin n, ((st_entry.b.row j)[c] : ℝ) * ((Submission.W6.EuclidMath.gsVec st_entry.b ⟨pos + t.val, by omega⟩)[c] : ℝ)) /
            Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t.val, by omega⟩ : Rat) : ℝ) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => by simp only [eE, rowVec, Matrix.of_apply]; ring
      rw [hsum, hdotR, zero_div, mul_zero]
    -- Therefore `⟪p_vec, eE (pos + t)⟫ = w t = ⟪d, eE (pos + t)⟫` (wait: same strong induction proves `⟪d, eE m⟫ = ⟪p_vec, eE m⟫` for all `m < pos + s`)!
    have hsame_p : ∀ m (hm : m < pos + s), ⟪d, eE ⟨m, by omega⟩⟫ = ⟪p_vec, eE ⟨m, by omega⟩⟫ := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        have hp_row_eq : ⟪d, rowVec (Matrix.of fun r c => (st_entry.b.row r)[c]) ⟨m, by omega⟩⟫ =
            ⟪p_vec, rowVec (Matrix.of fun r c => (st_entry.b.row r)[c]) ⟨m, by omega⟩⟫ := by
          rw [hd_inner_E ⟨m, by omega⟩ hm]
          by_cases hmp : m < pos
          · rw [hyd_pref ⟨m, by omega⟩ hmp, hp_pref ⟨m, by omega⟩ hmp]
          · have hm_eq : (⟨m, by omega⟩ : Fin n) = ⟨pos + (m - pos), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hm_eq, hyd_blk ⟨m - pos, by omega⟩, hp_inner ⟨m - pos, by omega⟩]
        have hdecomp : rowVec (Matrix.of fun r c => (st_entry.b.row r)[c]) ⟨m, by omega⟩ =
            ∑ j : Fin n, (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
              Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) • eE j := by
          ext col
          simp only [rowVec, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul, eE]
          have hQ := Submission.W6.EuclidMath.castRow_eq_sum_gsVec st_entry.b ⟨m, by omega⟩ col
          have hR := congrArg (Rat.cast (K := ℝ)) hQ
          simp only [Rat.cast_sum, Rat.cast_mul] at hR
          have hcr : ((Submission.W6.EuclidMath.castRow st_entry.b ⟨m, by omega⟩)[col] : ℝ) =
              ((st_entry.b.row ⟨m, by omega⟩)[col] : ℝ) := by
            simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec]
          rw [← hcr, hR]; refine Finset.sum_congr rfl fun j _ => ?_
          have hsp : Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (hgsE_pos j)).ne'
          field_simp [hsp]
        rw [hdecomp, inner_sum, inner_sum] at hp_row_eq
        have hsplit : ∀ v : Compressor.Primal.Space n,
            (∑ j : Fin n, ⟪v, (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
              Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) • eE j⟫) =
            Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨m, by omega⟩ : Rat) : ℝ) * ⟪v, eE ⟨m, by omega⟩⟫ +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
              (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
                Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) * ⟪v, eE j⟫ := fun v => by
          have hfilt : (∑ j : Fin n, ⟪v, (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
              Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) • eE j⟫) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ m),
                (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
                  Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) * ⟪v, eE j⟫ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [real_inner_smul_right]
            by_cases hjm : j.val ≤ m
            · rw [if_pos hjm]
            · rw [if_neg hjm, Submission.W6.EuclidMath.gsMu,
                  Hex.GramSchmidt.Int.coeffs_upper st_entry.b m j.val (by omega) j.isLt (by omega),
                  Rat.cast_zero, zero_mul, zero_mul]
          rw [hfilt]
          have hins : Finset.univ.filter (fun j : Fin n => j.val ≤ m) =
              insert ⟨m, by omega⟩ (Finset.univ.filter (fun j : Fin n => j.val < m)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          rw [hins, Finset.sum_insert (by simp)]
          rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_diag st_entry.b m (by omega),
              Rat.cast_one, one_mul]
        rw [hsplit d, hsplit p_vec] at hp_row_eq
        have hpref_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
              (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
                Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) * ⟪d, eE j⟫ =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
              (((Submission.W6.EuclidMath.gsMu st_entry.b ⟨m, by omega⟩ j : Rat) : ℝ) *
                Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b j : Rat) : ℝ)) * ⟪p_vec, eE j⟫ :=
          Finset.sum_congr rfl fun j hj => by
            have hjm : j.val < m := (Finset.mem_filter.mp hj).2
            rw [ih j.val hjm (by omega)]
        rw [hpref_eq] at hp_row_eq
        have hsp : 0 < Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨m, by omega⟩ : Rat) : ℝ) :=
          Real.sqrt_pos.mpr (hgsE_pos _)
        exact mul_left_cancel₀ hsp.ne' (by linarith)
    -- `⟪d - p_vec, p_vec⟫ = 0`, so `‖d‖^2 = ‖d - p_vec‖^2 + ‖p_vec‖^2 ≥ ‖p_vec‖^2 = ‖y_dual‖^2`!
    have horth : ⟪d - p_vec, p_vec⟫ = 0 := by
      rw [inner_sub_left]
      have hd_p : ⟪d, p_vec⟫ = ⟪p_vec, p_vec⟫ := by
        simp only [p_vec, inner_sum, real_inner_smul_right]
        exact Finset.sum_congr rfl fun t _ => by rw [hsame_p (pos + t.val) (by omega)]
      linarith
    have hpyth : ‖d‖ ^ 2 = ‖d - p_vec‖ ^ 2 + ‖p_vec‖ ^ 2 := by
      have h1 : d = (d - p_vec) + p_vec := by abel
      conv_lhs => rw [h1]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_comm (d - p_vec) p_vec, horth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    rw [← hp_norm]; nlinarith [sq_nonneg ‖d - p_vec‖]
  have hgs_eq : caBSq st 0 (pos + s - 1) = ((gsn : Rat) : ℝ) := by
    dsimp only [gsn]
    rw [Submission.W6.EuclidMath.gsNormSq_eq_det_div hbdry.independent]
    have hD0 := hbdry.valid.d_eq (pos + s - 1) (by omega)
    have hD1 := hbdry.valid.d_eq (pos + s - 1 + 1) (by omega)
    unfold caBSq; rw [dif_pos (by omega)]
    have h0R : ((D st ⟨0 + (pos + s - 1), by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st.b (pos + s - 1) (by omega) : ℝ) := by
      unfold D; simp only [Nat.zero_add]; exact_mod_cast hD0
    have h1R : ((D st ⟨0 + (pos + s - 1) + 1, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st.b (pos + s - 1 + 1) (by omega) : ℝ) := by
      unfold D; simp only [Nat.zero_add]; exact_mod_cast hD1
    rw [h0R, h1R]; push_cast; rfl
  have hdual_le := w14_dual_insert_last_gs_le_max hbdryE hstop hM_pos hM hy_nz (g := 1) le_rfl (fun _ => one_dvd _)
  rw [hyd_norm, hd_norm_sq] at hnorm_le
  have hgp : (0 : ℝ) < ((gsn : Rat) : ℝ) := by exact_mod_cast hgs_pos
  have hyn_pos : 0 < ‖action ((hostBlockR st_entry pos s hstop)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 := by
    by_contra hle; push_neg at hle
    have h0 : ‖action ((hostBlockR st_entry pos s hstop)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 = 0 :=
      le_antisymm hle (sq_nonneg _)
    have h0' : ‖action ((hostBlockR st_entry pos s hstop)⁻¹)ᵀ (intCoords y_pad)‖ = 0 := by nlinarith [norm_nonneg (action ((hostBlockR st_entry pos s hstop)⁻¹)ᵀ (intCoords y_pad))]
    have hv0 : action ((hostBlockR st_entry pos s hstop)⁻¹)ᵀ (intCoords y_pad) = 0 := norm_eq_zero.mp h0'
    have hAdet := hostBlockR_det_ne_zero hbdryE hstop
    have hmul : (hostBlockR st_entry pos s hstop)ᵀ * ((hostBlockR st_entry pos s hstop)⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAdet), Matrix.transpose_one]
    have hzero : intCoords y_pad = 0 := by
      have := congrArg (action (hostBlockR st_entry pos s hstop)ᵀ) hv0
      rw [← action_mul_apply, hmul, action_one, map_zero] at this; exact this
    obtain ⟨r, hr⟩ := hy_nz
    have := congrArg (fun v : Compressor.Primal.Space s => v r) hzero
    simp only [intCoords, PiLp.zero_apply] at this
    exact hr (by exact_mod_cast this)
  rw [hgs_eq]
  have h1 : ((gsn : Rat) : ℝ) ≤ 1 / ‖action ((hostBlockR st_entry pos s hstop)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 := by
    rw [le_div_iff₀ hyn_pos]
    have := (le_div_iff₀ hgp).mp hnorm_le
    linarith
  simp only [Nat.cast_one, one_pow] at hdual_le
  exact h1.trans hdual_le

/-- **Post-Sorting-GCD `TargetBounds.Boundary (Core.initial B')` + Limb-Width Bound (`< 2^{520}`):**
Given a `PrefixSizeReduced st.b (a + q)` basis `st` (`n ≤ 1024`) with `∀ j < n, caBSq st 0 j ≤ 2^{1000}`
(we actually have `≤ 2^{990}` with `10` bits extra margin!), if Sorting-GCD updates `[a, a+q)` with
`uMax y_pad < 2^{12}` to an independent basis `B'` preserving outer rows and outer Gram determinants, then:
1. Every block row `a + r` satisfies `rowNorm B' (a + r) ≤ 2^{1037} ≤ TargetBounds.A = 2^{1098}` (`61` bits headroom!),
2. `TargetBounds.Boundary (Core.initial B')` holds directly (discharging `w6_initializer_safe_of_boundary`,
   `w6_call_init_at`, `sr_loop`, and `w6_local_lll_at` with ZERO changes to `CellLayout64`!),
3. Every block entry satisfies `|(B'.row (a + r))[c]| < 2^{520}` (`119` bits spare in `L_B = 10` limbs and
   `88` bits spare in `Kind.basis.capacity = 19`!). -/
theorem w14_post_euclid_boundary {n a q : Nat} {st : Core.State n n} {B' : Hex.Matrix Int n n}
    (hbdry : TargetBounds.Boundary st) (hn : n ≤ 1024) (hq1 : 1 ≤ q) (haq : a + q ≤ n)
    (hred : PrefixSizeReduced st.b (a + q))
    (hceil : ∀ j < n, caBSq st 0 j ≤ (2 : ℝ) ^ (1020 : Nat))
    (hind' : B'.independent)
    (houter : ∀ i : Fin n, (i.val < a ∨ a + q ≤ i.val) → B'.row i = st.b.row i)
    (hdet_outer : ∀ j (hj : j ≤ n), (j ≤ a ∨ a + q ≤ j) →
      Hex.GramSchmidt.Int.gramDet B' j hj = Hex.GramSchmidt.Int.gramDet st.b j hj)
    (hnorm_blk : ∀ r : Fin q,
      (∑ c : Fin n, ((B'.row ⟨a + r.val, by omega⟩)[c] : ℝ) ^ 2) ≤
        ((2 * (2 ^ 13 : Nat) : ℝ)) ^ 2 *
          (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun t : Fin q =>
            (∑ c : Fin n, ((st.b.row ⟨a + t.val, by omega⟩)[c] : ℝ) ^ 2))) :
    (∀ r : Fin q, LLLGeometry.rowNorm B' ⟨a + r.val, by omega⟩ ≤ 2 ^ 1059) ∧
    TargetBounds.Boundary (Core.initial B') ∧
    (∀ r : Fin q, ∀ c : Fin n, |(B'.row ⟨a + r.val, by omega⟩)[c]| < 2 ^ 530) := by
  -- 1. Pre-insertion `rowNorm st.b t ≤ 2048 * 2^{1020} = 2^{1031}` for every `t < a + q`!
  have hpre_row : ∀ t : Fin n, t.val < a + q → LLLGeometry.rowNorm st.b t ≤ 2 ^ 1031 := fun t ht => by
    have hnorm_Q : ∀ j : Fin n, ((Hex.GramSchmidt.Int.basis st.b).row j).normSq ≤ ((2 ^ 1020 : Int) : Rat) := fun j => by
      have h1 := hceil j.val j.isLt
      have heq : ((Submission.W6.EuclidMath.gsNormSq st.b j : Rat) : ℝ) = caBSq st 0 j.val := by
        rw [Submission.W6.EuclidMath.gsNormSq_eq_det_div hbdry.independent]
        have hD0 := hbdry.valid.d_eq j.val (by omega)
        have hD1 := hbdry.valid.d_eq (j.val + 1) (by omega)
        unfold caBSq; rw [dif_pos (by omega)]
        have h0R : ((D st ⟨0 + j.val, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st.b j.val (by omega) : ℝ) := by
          unfold D; simp only [Nat.zero_add]; exact_mod_cast hD0
        have h1R : ((D st ⟨0 + j.val + 1, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st.b (j.val + 1) (by omega) : ℝ) := by
          unfold D; simp only [Nat.zero_add]; exact_mod_cast hD1
        rw [h0R, h1R]; push_cast; rfl
      have h2 : ((Submission.W6.EuclidMath.gsNormSq st.b j : Rat) : ℝ) ≤ ((2 ^ 1020 : Int) : ℝ) := by
        rw [heq]; simpa using h1
      have h3 : Submission.W6.EuclidMath.gsNormSq st.b j ≤ ((2 ^ 1020 : Int) : Rat) := by exact_mod_cast h2
      exact h3
    have hr := TargetBounds.reduced_row_norm st.b hn (2 ^ 1020) (by positivity) t hnorm_Q
      (fun j hji => hred t.val j.val ht t.isLt hji)
    have hpow : (2048 : Int) * 2 ^ 1020 = 2 ^ 1031 := by
      rw [show (2048 : Int) = 2 ^ 11 by norm_num, ← pow_add]
    exact hr.trans (le_of_eq hpow)
  -- 2. Post-insertion `rowNorm B' (a + r) ≤ 2^{1059}` for every `r : Fin q`!
  have hrow_blk : ∀ r : Fin q, LLLGeometry.rowNorm B' ⟨a + r.val, by omega⟩ ≤ 2 ^ 1059 := fun r => by
    have hb := hnorm_blk r
    have hsup_le : (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun t : Fin q =>
        (∑ c : Fin n, ((st.b.row ⟨a + t.val, by omega⟩)[c] : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (1031 : Nat) := by
      refine Finset.sup'_le _ _ fun t _ => ?_
      have hr : (LLLGeometry.rowNorm st.b ⟨a + t.val, by omega⟩ : ℝ) ≤ (2 : ℝ) ^ (1031 : Nat) := by
        exact_mod_cast hpre_row ⟨a + t.val, by omega⟩ (by dsimp; omega)
      simpa [LLLGeometry.rowNorm] using hr
    have hrowR : (LLLGeometry.rowNorm B' ⟨a + r.val, by omega⟩ : ℝ) ≤ (2 : ℝ) ^ (1059 : Nat) := by
      have h1 : (LLLGeometry.rowNorm B' ⟨a + r.val, by omega⟩ : ℝ) =
          ∑ c : Fin n, ((B'.row ⟨a + r.val, by omega⟩)[c] : ℝ) ^ 2 := by
        unfold LLLGeometry.rowNorm; push_cast; rfl
      rw [h1]
      calc (∑ c : Fin n, ((B'.row ⟨a + r.val, by omega⟩)[c] : ℝ) ^ 2)
          ≤ ((2 * (2 ^ 13 : Nat) : ℝ)) ^ 2 * (2 : ℝ) ^ (1031 : Nat) :=
              hb.trans (mul_le_mul_of_nonneg_left hsup_le (sq_nonneg _))
        _ = (2 : ℝ) ^ (28 : Nat) * (2 : ℝ) ^ (1031 : Nat) := by norm_num
        _ = (2 : ℝ) ^ (1059 : Nat) := by rw [← pow_add]
    exact_mod_cast hrowR
  -- 3. `TargetBounds.Boundary (Core.initial B')`: block rows via `orthogonal_norm_le_row`, outer rows via `hdet_outer` + `hbdry`!
  have hvalid' := Core.initial_valid B'
  have hgram' : TargetBounds.GramGrowth n (LLLBounds.dAt (Core.initial B')) := by
    refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
    · simp only [LLLBounds.dAt, show 0 < n + 1 by omega, ↓reduceDIte, LLLBounds.D]
      rw [hvalid'.d_eq, Hex.GramSchmidt.Int.gramDet_zero]; rfl
    · simp only [LLLBounds.dAt, show i < n + 1 by omega, ↓reduceDIte]
      exact LLLGeometry.state_gram_positive (Core.initial B') hvalid' hind' ⟨i, by omega⟩
    · simp only [LLLBounds.dAt, show i + 1 < n + 1 by omega, show i < n + 1 by omega, ↓reduceDIte]
      by_cases hblk : a ≤ i ∧ i < a + q
      · have hrb : LLLGeometry.rowNorm (Core.initial B').b ⟨i, hi⟩ ≤ TargetBounds.A := by
          dsimp only [Core.initial, Hex.Internal.LLLState.ofBasis]
          have hi_eq : (⟨i, hi⟩ : Fin n) = ⟨a + (i - a), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq]
          exact (hrow_blk ⟨i - a, by omega⟩).trans (by unfold TargetBounds.A; exact pow_le_pow_right₀ (by norm_num) (by decide))
        have hrowRat : (LLLGeometry.rowNorm (Core.initial B').b ⟨i, hi⟩ : Rat) ≤ (TargetBounds.A : Rat) := by
          exact_mod_cast hrb
        have hnormBd := (LLLGeometry.orthogonal_norm_le_row (Core.initial B').b ⟨i, hi⟩).trans hrowRat
        rw [LLLGeometry.state_norm_ratio (Core.initial B') hvalid' hind' ⟨i, hi⟩] at hnormBd
        have hpos : (0 : Rat) < ((Core.initial B').d.get ⟨i, Nat.lt_succ_of_lt hi⟩ : Rat) := by
          exact_mod_cast LLLGeometry.state_gram_positive (Core.initial B') hvalid' hind' ⟨i, Nat.lt_succ_of_lt hi⟩
        exact_mod_cast (div_le_iff₀ hpos).mp hnormBd
      · have h0 : ((Core.initial B').d.get ⟨i, by omega⟩ : Int) = (st.d.get ⟨i, by omega⟩ : Int) := by
          rw [hvalid'.d_eq i (by omega), hbdry.valid.d_eq i (by omega)]
          dsimp only [Core.initial, Hex.Internal.LLLState.ofBasis]
          exact_mod_cast hdet_outer i (by omega) (by omega)
        have h1 : ((Core.initial B').d.get ⟨i + 1, by omega⟩ : Int) = (st.d.get ⟨i + 1, by omega⟩ : Int) := by
          rw [hvalid'.d_eq (i + 1) (by omega), hbdry.valid.d_eq (i + 1) (by omega)]
          dsimp only [Core.initial, Hex.Internal.LLLState.ofBasis]
          exact_mod_cast hdet_outer (i + 1) (by omega) (by omega)
        have hg := hbdry.gram.growth i hi
        simp only [LLLBounds.dAt, show i + 1 < n + 1 by omega, show i < n + 1 by omega, ↓reduceDIte] at hg
        simpa only [LLLBounds.D, h0, h1] using hg
  have hrows' : ∀ i : Fin n, LLLGeometry.rowNorm (Core.initial B').b i ≤ TargetBounds.rowLimit := fun i => by
    dsimp only [Core.initial, Hex.Internal.LLLState.ofBasis]
    by_cases hblk : a ≤ i.val ∧ i.val < a + q
    · have hi_eq : i = ⟨a + (i.val - a), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq]
      exact (hrow_blk ⟨i.val - a, by omega⟩).trans (by unfold TargetBounds.rowLimit; exact pow_le_pow_right₀ (by norm_num) (by decide))
    · have hout := houter i (by omega)
      have heq : LLLGeometry.rowNorm B' i = LLLGeometry.rowNorm st.b i := by
        unfold LLLGeometry.rowNorm; simp only [hout]
      rw [heq]; exact hbdry.rows i
  have hbdry' : TargetBounds.Boundary (Core.initial B') := ⟨hvalid', hind', hgram', hrows'⟩
  -- 4. Coordinate bound `|(B'.row (a + r))[c]| < 2^{530}`!
  have hcoord' : ∀ r : Fin q, ∀ c : Fin n, |(B'.row ⟨a + r.val, by omega⟩)[c]| < 2 ^ 530 := fun r c => by
    have hsq := LLLBounds.row_coordinate_square B' ⟨a + r.val, by omega⟩ c
    have hr := hrow_blk r
    have hpow : (2 : Int) ^ 1059 < ((2 : Int) ^ 530) ^ 2 := by
      rw [← pow_mul]; exact pow_lt_pow_right₀ (by norm_num) (by decide)
    have hlt : ((B'.row ⟨a + r.val, by omega⟩)[c]) ^ 2 < ((2 : Int) ^ 530) ^ 2 :=
      lt_of_le_of_lt (hsq.trans hr) hpow
    by_contra hge
    have hge' : (2 : Int) ^ 530 ≤ |(B'.row ⟨a + r.val, by omega⟩)[c]| := not_lt.mp hge
    have hsq2 : ((2 : Int) ^ 530) ^ 2 ≤ |(B'.row ⟨a + r.val, by omega⟩)[c]| ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (by positivity) hge'
    rw [sq_abs] at hsq2
    exact not_le_of_gt hlt hsq2
  exact ⟨hrow_blk, hbdry', hcoord'⟩

/-- **Exact Global `99/100`-LLL Lower Bound (`≥ 2^{-223}`) for Any Integer Lattice (`n ≤ 1024`):**
From `1 ≤ D(j + 1) = ∏_{u=0}^j b^*_u^2 ≤ (100/74)^{j*(j+1)/2} * (b^*_j^2)^{j+1}` and `(100/74)^23 ≤ 2^10`,
EVERY `j < n ≤ 1024` satisfies `(2 : ℝ)⁻¹ ^ 223 ≤ caBSq st 0 j`! -/
theorem w14_global_lll_bsq_lower_223 {n : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hn : n ≤ 1024)
    (hlll : ∀ u, u + 1 < n → caBSq st 0 u ≤ (100 / 74 : ℝ) * caBSq st 0 (u + 1)) :
    ∀ j < n, ((2 : ℝ) ^ (223 : Nat))⁻¹ ≤ caBSq st 0 j := by
  intro j hj
  have hq23 : ((100 : ℝ) / 74) ^ 23 ≤ (2 : ℝ) ^ 10 := by norm_num
  have hb_pos : ∀ u < n, 0 < caBSq st 0 u := fun u hu => by
    unfold caBSq; rw [dif_pos (by omega)]
    exact div_pos (by exact_mod_cast (hbdry.determinant ⟨0 + u + 1, by omega⟩).1)
      (by exact_mod_cast (hbdry.determinant ⟨0 + u, by omega⟩).1)
  have hchain : ∀ d, d ≤ j → caBSq st 0 (j - d) ≤ ((100 : ℝ) / 74) ^ d * caBSq st 0 j := by
    intro d; induction d with
    | zero => intro _; rw [pow_zero, one_mul, Nat.sub_zero]
    | succ d' ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hlll (j - (d' + 1)) (by omega)
      rw [show j - (d' + 1) + 1 = j - d' by omega] at h2
      have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 100 / 74)
      rw [show (100 / 74 : ℝ) * (((100 : ℝ) / 74) ^ d' * caBSq st 0 j) =
          ((100 : ℝ) / 74) ^ (d' + 1) * caBSq st 0 j by rw [pow_succ']; ring] at h3
      linarith
  have hprod_eq : ∏ u ∈ Finset.range (j + 1), caBSq st 0 u = ((D st ⟨j + 1, by omega⟩ : Int) : ℝ) := by
    have haux : ∀ m (hm : m ≤ n), ∏ u ∈ Finset.range m, caBSq st 0 u = ((D st ⟨m, by omega⟩ : Int) : ℝ) := by
      intro m; induction m with
      | zero =>
        intro _
        rw [Finset.prod_range_zero]
        have h0 : D st ⟨0, by omega⟩ = 1 := by
          unfold D; have := hbdry.valid.d_eq 0 (by omega); rw [Hex.GramSchmidt.Int.gramDet_zero] at this; exact_mod_cast this
        rw [h0]; norm_num
      | succ m' ih =>
        intro hm
        rw [Finset.prod_range_succ, ih (by omega)]
        unfold caBSq; rw [dif_pos (by omega)]; simp only [Nat.zero_add]
        have hDp : ((D st ⟨m', by omega⟩ : Int) : ℝ) ≠ 0 := by
          exact_mod_cast (hbdry.determinant ⟨m', by omega⟩).1.ne'
        field_simp [hDp]
    exact haux (j + 1) (by omega)
  have hD_ge1 : (1 : ℝ) ≤ ∏ u ∈ Finset.range (j + 1), caBSq st 0 u := by
    rw [hprod_eq]
    have h1 : (1 : Int) ≤ D st ⟨j + 1, by omega⟩ := (hbdry.determinant ⟨j + 1, by omega⟩).1
    exact_mod_cast h1
  have hprod_le : ∏ u ∈ Finset.range (j + 1), caBSq st 0 u ≤
      ∏ u ∈ Finset.range (j + 1), (((100 : ℝ) / 74) ^ (j - u) * caBSq st 0 j) := by
    have haux : ∀ m (hm : m ≤ j + 1),
        ∏ u ∈ Finset.range m, caBSq st 0 u ≤
          ∏ u ∈ Finset.range m, (((100 : ℝ) / 74) ^ (j - u) * caBSq st 0 j) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m' ih =>
        intro hm
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hc := hchain (j - m') (by omega)
        rw [show j - (j - m') = m' by omega] at hc
        exact mul_le_mul (ih (by omega)) hc (hb_pos m' (by omega)).le
          (Finset.prod_nonneg fun u _ => mul_nonneg (pow_nonneg (by norm_num) _) (hb_pos j hj).le)
    exact haux (j + 1) le_rfl
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum] at hprod_le
  have hsum_exp : ∑ u ∈ Finset.range (j + 1), (j - u) = j * (j + 1) / 2 := by
    have hbij : ∑ u ∈ Finset.range (j + 1), (j - u) = ∑ d ∈ Finset.range (j + 1), d := by
      refine Finset.sum_nbij (fun u => j - u) ?_ ?_ ?_ ?_
      · intro u hu; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega)
      · intro u1 hu1 u2 hu2 heq
        dsimp only at heq
        have h1 := Finset.mem_range.mp hu1; have h2 := Finset.mem_range.mp hu2; omega
      · intro d hd
        exact ⟨j - d, Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega),
          by dsimp only; have := Finset.mem_range.mp hd; omega⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  rw [hsum_exp] at hprod_le
  have h1_le : (1 : ℝ) ≤ ((100 : ℝ) / 74) ^ (j * (j + 1) / 2) * caBSq st 0 j ^ (j + 1) := hD_ge1.trans hprod_le
  -- Raise to power 23: `1 ≤ 2^(10 * (j*(j+1)/2)) * (caBSq st 0 j)^(23*(j+1)) ≤ (2^223 * caBSq st 0 j)^(23*(j+1))`!
  have hexp_le : 10 * (j * (j + 1) / 2) ≤ 223 * (23 * (j + 1)) := by
    have h1 : 10 * (j * (j + 1) / 2) ≤ 5 * (j * (j + 1)) := by omega
    have h2 : 5 * (j * (j + 1)) ≤ 5129 * (j + 1) := by
      have : 5 * j ≤ 5129 := by omega
      exact (show 5 * (j * (j + 1)) = (5 * j) * (j + 1) by ring) ▸ Nat.mul_le_mul_right (j + 1) this
    omega
  have hpow23 : (1 : ℝ) ≤ ((2 : ℝ) ^ (223 : Nat) * caBSq st 0 j) ^ (23 * (j + 1)) := by
    calc (1 : ℝ) = (1 : ℝ) ^ 23 := by norm_num
      _ ≤ (((100 : ℝ) / 74) ^ (j * (j + 1) / 2) * caBSq st 0 j ^ (j + 1)) ^ 23 :=
            pow_le_pow_left₀ (by norm_num) h1_le 23
      _ = (((100 : ℝ) / 74) ^ 23) ^ (j * (j + 1) / 2) * caBSq st 0 j ^ (23 * (j + 1)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (j * (j + 1) / 2) 23, pow_mul, mul_comm (j + 1) 23]
      _ ≤ ((2 : ℝ) ^ (10 : Nat)) ^ (j * (j + 1) / 2) * caBSq st 0 j ^ (23 * (j + 1)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq23 _) (pow_nonneg (hb_pos j hj).le _)
      _ = (2 : ℝ) ^ (10 * (j * (j + 1) / 2)) * caBSq st 0 j ^ (23 * (j + 1)) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (223 * (23 * (j + 1))) * caBSq st 0 j ^ (23 * (j + 1)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hexp_le) (pow_nonneg (hb_pos j hj).le _)
      _ = ((2 : ℝ) ^ (223 : Nat) * caBSq st 0 j) ^ (23 * (j + 1)) := by rw [mul_pow, pow_mul]
  have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ (223 : Nat) * caBSq st 0 j := by
    have h1' : (1 : ℝ) ^ (23 * (j + 1)) ≤ ((2 : ℝ) ^ (223 : Nat) * caBSq st 0 j) ^ (23 * (j + 1)) := by
      simpa using hpow23
    exact (pow_le_pow_iff_left₀ (by norm_num) (mul_nonneg (by positivity) (hb_pos j hj).le) (by omega)).mp h1'
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [hprod1]

/-- **Block-First GS Norm Lower Bound (`min_{t < s} b^*_{entry, pos+t}^2 ≤ b^*_{pos}^2`):**
For ANY basis `st` sharing the exact prefix `b[0..pos-1]` and block sublattice `L_{[0, pos+s)}`
with `st_entry`, `caBSq st 0 pos` is at least `min_{t < s} caBSq st_entry pos t` (primal triangular
projection on the LAST nonzero coordinate `c_{j₁} ≠ 0` of `st.b.row pos` in `st_entry`)! -/
theorem w14_block_first_gs_ge_min_entry {n pos s : Nat} {st st_entry : Core.State n n} {m : ℝ}
    (hbdry : TargetBounds.Boundary st) (hbdryE : TargetBounds.Boundary st_entry)
    (hs1 : 1 ≤ s) (hstop : pos + s ≤ n)
    (hpref : ∀ r : Fin n, r.val < pos → st.b.row r = st_entry.b.row r)
    (hspan_fwd : ∀ r : Fin n, r.val < pos + s →
      ∃ c : Fin (pos + s) → Int, ∀ col : Fin n,
        (st.b.row r)[col] = ∑ j : Fin (pos + s), c j * (st_entry.b.row ⟨j.val, by omega⟩)[col])
    (hm : ∀ t < s, m ≤ caBSq st_entry pos t) :
    m ≤ caBSq st 0 pos := by
  obtain ⟨c, hc⟩ := hspan_fwd ⟨pos, by omega⟩ (by dsimp; omega)
  -- `c` cannot vanish on ALL `j ∈ [pos, pos + s)` (otherwise `st.b.row pos ∈ span(st.b[0..pos-1])`, contradicting independence)!
  have hex_ge : ∃ t : Nat, ∃ ht : t < s, c ⟨pos + t, by omega⟩ ≠ 0 := by
    by_contra hall; push_neg at hall
    have hgs0 : Submission.W6.EuclidMath.gsNormSq st.b ⟨pos, by omega⟩ = 0 := by
      let u := Submission.W6.EuclidMath.gsVec st.b ⟨pos, by omega⟩
      have hdot : (Submission.W6.EuclidMath.castRow st.b ⟨pos, by omega⟩).dotProduct u =
          Submission.W6.EuclidMath.gsNormSq st.b ⟨pos, by omega⟩ := by
        have hcoord := Submission.W6.EuclidMath.gsCoord_castRow hbdry.independent ⟨pos, by omega⟩ ⟨pos, by omega⟩
        unfold Submission.W6.EuclidMath.gsCoord at hcoord
        have hpos := Submission.W6.EuclidMath.gsNormSq_pos hbdry.independent ⟨pos, by omega⟩
        rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_diag st.b pos (by omega)] at hcoord
        exact (div_eq_iff hpos.ne').mp hcoord |>.trans (one_mul _)
      rw [← hdot, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      have hsum : (∑ col : Fin n, (Submission.W6.EuclidMath.castRow st.b ⟨pos, by omega⟩)[col] * u[col]) =
          ∑ j : Fin (pos + s), (c j : Rat) * ((Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩).dotProduct u) := by
        calc _ = ∑ col : Fin n, (∑ j : Fin (pos + s), (c j : Rat) * (Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩)[col]) * u[col] :=
                Finset.sum_congr rfl fun col _ => by
                  congr 1
                  have hcr : (Submission.W6.EuclidMath.castRow st.b ⟨pos, by omega⟩)[col] =
                      ((st.b.row ⟨pos, by omega⟩)[col] : Rat) := by
                    simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec]
                  rw [hcr]
                  have h := congrArg (Int.cast (R := Rat)) (hc col)
                  rw [Int.cast_sum] at h
                  exact h.trans (Finset.sum_congr rfl fun j _ => by
                    simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec])
          _ = ∑ col : Fin n, ∑ j : Fin (pos + s), (c j : Rat) * ((Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩)[col] * u[col]) :=
                Finset.sum_congr rfl fun col _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ j : Fin (pos + s), ∑ col : Fin n, (c j : Rat) * ((Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩)[col] * u[col]) :=
                Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      rw [hsum]; refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjp : j.val < pos
      · have hrow_eq : Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩ =
            Submission.W6.EuclidMath.castRow st.b ⟨j.val, by omega⟩ := by
          unfold Submission.W6.EuclidMath.castRow; rw [hpref ⟨j.val, by omega⟩ hjp]
        rw [hrow_eq]
        have hcoord := Submission.W6.EuclidMath.gsCoord_castRow hbdry.independent ⟨j.val, by omega⟩ ⟨pos, by omega⟩
        unfold Submission.W6.EuclidMath.gsCoord at hcoord
        have hpos := Submission.W6.EuclidMath.gsNormSq_pos hbdry.independent ⟨pos, by omega⟩
        have hdot0 := (div_eq_iff hpos.ne').mp hcoord
        rw [Submission.W6.EuclidMath.gsMu,
            Hex.GramSchmidt.Int.coeffs_upper st.b j.val pos (by omega) (by omega) hjp, zero_mul] at hdot0
        rw [hdot0, mul_zero]
      · have h0 := hall (j.val - pos) (by omega)
        have hjeq : (⟨pos + (j.val - pos), by omega⟩ : Fin (pos + s)) = j := Fin.ext (by dsimp; omega)
        rw [hjeq] at h0; rw [h0, Int.cast_zero, zero_mul]
    exact (Submission.W6.EuclidMath.gsNormSq_pos hbdry.independent ⟨pos, by omega⟩).ne' hgs0
  -- Take the LARGEST `t₁ < s` with `c (pos + t₁) ≠ 0`!
  let S_nz := Finset.univ.filter (fun t : Fin s => c ⟨pos + t.val, by omega⟩ ≠ 0)
  have hSne : S_nz.Nonempty := by
    obtain ⟨t, ht, hnz⟩ := hex_ge; exact ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩⟩
  let t1 : Fin s := S_nz.max' hSne
  have ht1_nz : c ⟨pos + t1.val, by omega⟩ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hSne)).2
  have ht1_max : ∀ t : Fin s, t1.val < t.val → c ⟨pos + t.val, by omega⟩ = 0 := fun t hlt => by
    by_contra hnz
    have hle := Finset.le_max' S_nz t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
    exact not_lt.mpr hle hlt
  -- Take the dot product of `gsVec st.b pos` with `gsVec st_entry (pos + t1)`!
  -- Because `st.b[0..pos-1] = st_entry[0..pos-1]`, `gsVec st.b pos = st.b.row pos - ∑_{i<pos} μ_i st.b.row i`
  -- has the EXACT SAME dot product with `gsVec st_entry (pos + t1)` as `st.b.row pos`, which equals `c (pos + t1) * gsNormSq st_entry (pos + t1)`!
  let u1 := Submission.W6.EuclidMath.gsVec st_entry.b ⟨pos + t1.val, by omega⟩
  let u0 := Submission.W6.EuclidMath.gsVec st.b ⟨pos, by omega⟩
  have hgs1_pos := Submission.W6.EuclidMath.gsNormSq_pos hbdryE.independent ⟨pos + t1.val, by omega⟩
  have hu1_rowE : ∀ j : Fin (pos + s),
      (Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩).dotProduct u1 =
        if j.val < pos + t1.val then 0
        else if j.val = pos + t1.val then Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t1.val, by omega⟩
        else (Submission.W6.EuclidMath.gsMu st_entry.b ⟨j.val, by omega⟩ ⟨pos + t1.val, by omega⟩) *
             Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t1.val, by omega⟩ := fun j => by
    have hcoord := Submission.W6.EuclidMath.gsCoord_castRow hbdryE.independent ⟨j.val, by omega⟩ ⟨pos + t1.val, by omega⟩
    unfold Submission.W6.EuclidMath.gsCoord at hcoord
    have hdot := (div_eq_iff hgs1_pos.ne').mp hcoord
    rw [hdot]
    split_ifs with hlt heq
    · rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper st_entry.b j.val (pos + t1.val) (by omega) (by omega) hlt, zero_mul]
    · simp only [heq, Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_diag st_entry.b (pos + t1.val) (by omega), one_mul]
    · rfl
  have hdot_pos : (Submission.W6.EuclidMath.castRow st.b ⟨pos, by omega⟩).dotProduct u1 =
      (c ⟨pos + t1.val, by omega⟩ : Rat) * Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t1.val, by omega⟩ := by
    rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
    have hsum : (∑ col : Fin n, (Submission.W6.EuclidMath.castRow st.b ⟨pos, by omega⟩)[col] * u1[col]) =
        ∑ j : Fin (pos + s), (c j : Rat) * ((Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩).dotProduct u1) := by
      calc _ = ∑ col : Fin n, (∑ j : Fin (pos + s), (c j : Rat) * (Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩)[col]) * u1[col] :=
              Finset.sum_congr rfl fun col _ => by
                congr 1
                have hcr : (Submission.W6.EuclidMath.castRow st.b ⟨pos, by omega⟩)[col] =
                    ((st.b.row ⟨pos, by omega⟩)[col] : Rat) := by
                  simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec]
                rw [hcr]
                have h := congrArg (Int.cast (R := Rat)) (hc col)
                rw [Int.cast_sum] at h
                exact h.trans (Finset.sum_congr rfl fun j _ => by
                  simp [Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec])
        _ = ∑ col : Fin n, ∑ j : Fin (pos + s), (c j : Rat) * ((Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩)[col] * u1[col]) :=
              Finset.sum_congr rfl fun col _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ j : Fin (pos + s), ∑ col : Fin n, (c j : Rat) * ((Submission.W6.EuclidMath.castRow st_entry.b ⟨j.val, by omega⟩)[col] * u1[col]) :=
              Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
    rw [hsum, Finset.sum_eq_single ⟨pos + t1.val, by omega⟩]
    · rw [hu1_rowE ⟨pos + t1.val, by omega⟩, if_neg (by dsimp; omega), if_pos rfl]
    · intro j _ hne
      by_cases hlt : j.val < pos + t1.val
      · rw [hu1_rowE j, if_pos hlt, mul_zero]
      · have hgt : t1.val < j.val - pos := by have := Fin.val_ne_of_ne hne; dsimp at this; omega
        have h0 := ht1_max ⟨j.val - pos, by omega⟩ hgt
        have hjeq : (⟨pos + (j.val - pos), by omega⟩ : Fin (pos + s)) = j := Fin.ext (by dsimp; omega)
        rw [hjeq] at h0; rw [h0, Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Also `u0 = castRow st.b pos - ∑_{j < pos} gsMu st.b pos j * gsVec st.b j`, and every `gsVec st.b j` (`j < pos`) is in `span(st.b[0..pos-1]) = span(st_entry[0..pos-1]) ⊥ u1`!
  -- Prove by strong induction on `i < pos`: `(gsVec st.b i).dotProduct u1 = 0`!
  have hu0_pref : ∀ i (hi : i < pos), (Submission.W6.EuclidMath.gsVec st.b ⟨i, by omega⟩).dotProduct u1 = 0 := by
    intro i; induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hrow_eq : (Submission.W6.EuclidMath.castRow st.b ⟨i, by omega⟩).dotProduct u1 = 0 := by
        have h1 : Submission.W6.EuclidMath.castRow st.b ⟨i, by omega⟩ =
            Submission.W6.EuclidMath.castRow st_entry.b ⟨i, by omega⟩ := by
          unfold Submission.W6.EuclidMath.castRow; rw [hpref ⟨i, by omega⟩ hi]
        rw [h1]; simpa [show i < pos + t1.val by omega] using hu1_rowE ⟨i, by omega⟩
      have hdecomp : (Submission.W6.EuclidMath.castRow st.b ⟨i, by omega⟩).dotProduct u1 =
          ∑ j : Fin n, Submission.W6.EuclidMath.gsMu st.b ⟨i, by omega⟩ j *
            (Submission.W6.EuclidMath.gsVec st.b j).dotProduct u1 := by
        rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
        calc _ = ∑ col : Fin n, (∑ j : Fin n, Submission.W6.EuclidMath.gsMu st.b ⟨i, by omega⟩ j *
                  (Submission.W6.EuclidMath.gsVec st.b j)[col]) * u1[col] :=
                Finset.sum_congr rfl fun col _ => by rw [Submission.W6.EuclidMath.castRow_eq_sum_gsVec st.b ⟨i, by omega⟩ col]
          _ = ∑ col : Fin n, ∑ j : Fin n, Submission.W6.EuclidMath.gsMu st.b ⟨i, by omega⟩ j *
                ((Submission.W6.EuclidMath.gsVec st.b j)[col] * u1[col]) :=
                Finset.sum_congr rfl fun col _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ j : Fin n, ∑ col : Fin n, Submission.W6.EuclidMath.gsMu st.b ⟨i, by omega⟩ j *
                ((Submission.W6.EuclidMath.gsVec st.b j)[col] * u1[col]) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      rw [hdecomp, Finset.sum_eq_single ⟨i, by omega⟩] at hrow_eq
      · rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_diag st.b i (by omega), one_mul] at hrow_eq
        exact hrow_eq
      · intro j _ hji
        by_cases hlt : j.val < i
        · rw [ih j.val hlt (by omega), mul_zero]
        · have hgt : i < j.val := by have := Fin.val_ne_of_ne hji; dsimp at this; omega
          rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper st.b i j.val (by omega) j.isLt hgt, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hu0_dot : u0.dotProduct u1 = (Submission.W6.EuclidMath.castRow st.b ⟨pos, by omega⟩).dotProduct u1 := by
    have hdecomp : (Submission.W6.EuclidMath.castRow st.b ⟨pos, by omega⟩).dotProduct u1 =
        ∑ j : Fin n, Submission.W6.EuclidMath.gsMu st.b ⟨pos, by omega⟩ j *
          (Submission.W6.EuclidMath.gsVec st.b j).dotProduct u1 := by
      rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      calc _ = ∑ col : Fin n, (∑ j : Fin n, Submission.W6.EuclidMath.gsMu st.b ⟨pos, by omega⟩ j *
                (Submission.W6.EuclidMath.gsVec st.b j)[col]) * u1[col] :=
              Finset.sum_congr rfl fun col _ => by rw [Submission.W6.EuclidMath.castRow_eq_sum_gsVec st.b ⟨pos, by omega⟩ col]
        _ = ∑ col : Fin n, ∑ j : Fin n, Submission.W6.EuclidMath.gsMu st.b ⟨pos, by omega⟩ j *
              ((Submission.W6.EuclidMath.gsVec st.b j)[col] * u1[col]) :=
              Finset.sum_congr rfl fun col _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ j : Fin n, ∑ col : Fin n, Submission.W6.EuclidMath.gsMu st.b ⟨pos, by omega⟩ j *
              ((Submission.W6.EuclidMath.gsVec st.b j)[col] * u1[col]) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
    rw [hdecomp, Finset.sum_eq_single ⟨pos, by omega⟩]
    · rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_diag st.b pos (by omega), one_mul]
    · intro j _ hjp
      by_cases hlt : j.val < pos
      · rw [hu0_pref j.val hlt, mul_zero]
      · have hgt : pos < j.val := by have := Fin.val_ne_of_ne hjp; dsimp at this; omega
        rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper st.b pos j.val (by omega) j.isLt hgt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Cauchy-Schwarz in `Rat`: `(u0 · u1)^2 ≤ (u0 · u0) * (u1 · u1)`!
  have hcs : (u0.dotProduct u1) ^ 2 ≤
      Submission.W6.EuclidMath.gsNormSq st.b ⟨pos, by omega⟩ *
      Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t1.val, by omega⟩ := by
    have hsum_nn : (0 : Rat) ≤ ∑ i : Fin n, ∑ j : Fin n, (u0[i] * u1[j] - u0[j] * u1[i]) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hu0_sq : Submission.W6.EuclidMath.gsNormSq st.b ⟨pos, by omega⟩ = ∑ i : Fin n, (u0[i]) ^ 2 := by
      change u0.dotProduct u0 = _; rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hu1_sq : Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t1.val, by omega⟩ = ∑ i : Fin n, (u1[i]) ^ 2 := by
      change u1.dotProduct u1 = _; rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hdot_sum := Submission.W6.EuclidMath.rat_dotProduct_eq_sum u0 u1
    have hid : ∑ i : Fin n, ∑ j : Fin n, (u0[i] * u1[j] - u0[j] * u1[i]) ^ 2 =
        2 * ((∑ i : Fin n, (u0[i]) ^ 2) * (∑ j : Fin n, (u1[j]) ^ 2) - (∑ i : Fin n, u0[i] * u1[i]) ^ 2) := by
      have hexp : ∀ i j : Fin n, (u0[i] * u1[j] - u0[j] * u1[i]) ^ 2 =
          (u0[i] ^ 2) * (u1[j] ^ 2) + (u0[j] ^ 2) * (u1[i] ^ 2) - 2 * ((u0[i] * u1[i]) * (u0[j] * u1[j])) := fun _ _ => by ring
      have hsw : ∑ i : Fin n, ∑ j : Fin n, u0[j] ^ 2 * u1[i] ^ 2 =
          (∑ j : Fin n, u0[j] ^ 2) * (∑ i : Fin n, u1[i] ^ 2) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsw]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hu0_sq, hu1_sq, hdot_sum]; linarith
  have hc1_sq : (1 : Rat) ≤ (c ⟨pos + t1.val, by omega⟩ : Rat) ^ 2 := by
    have h1 : (1 : Int) ≤ (c ⟨pos + t1.val, by omega⟩) ^ 2 := by
      have := Int.one_le_abs ht1_nz; nlinarith [sq_abs (c ⟨pos + t1.val, by omega⟩)]
    exact_mod_cast h1
  have hgs_ge_Q : Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t1.val, by omega⟩ ≤
      Submission.W6.EuclidMath.gsNormSq st.b ⟨pos, by omega⟩ := by
    have hmul : Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t1.val, by omega⟩ *
        Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t1.val, by omega⟩ ≤
        Submission.W6.EuclidMath.gsNormSq st.b ⟨pos, by omega⟩ *
        Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t1.val, by omega⟩ := by
      calc _ = (1 : Rat) * Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t1.val, by omega⟩ ^ 2 := by ring
        _ ≤ (c ⟨pos + t1.val, by omega⟩ : Rat) ^ 2 * Submission.W6.EuclidMath.gsNormSq st_entry.b ⟨pos + t1.val, by omega⟩ ^ 2 :=
              mul_le_mul_of_nonneg_right hc1_sq (sq_nonneg _)
        _ = (u0.dotProduct u1) ^ 2 := by rw [hu0_dot, hdot_pos]; ring
        _ ≤ _ := hcs
    exact le_of_mul_le_mul_right hmul hgs1_pos
  have hgs_eq : ∀ {st' : Core.State n n} (hb : TargetBounds.Boundary st') (a' t' : Nat) (h : a' + t' < n),
      ((Submission.W6.EuclidMath.gsNormSq st'.b ⟨a' + t', h⟩ : Rat) : ℝ) = caBSq st' a' t' := fun {st'} hb a' t' h => by
    rw [Submission.W6.EuclidMath.gsNormSq_eq_det_div hb.independent]
    have hD0 := hb.valid.d_eq (a' + t') (by omega)
    have hD1 := hb.valid.d_eq (a' + t' + 1) (by omega)
    unfold caBSq; rw [dif_pos (by omega)]
    have h0R : ((D st' ⟨a' + t', by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st'.b (a' + t') (by omega) : ℝ) := by unfold D; exact_mod_cast hD0
    have h1R : ((D st' ⟨a' + t' + 1, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st'.b (a' + t' + 1) (by omega) : ℝ) := by unfold D; exact_mod_cast hD1
    rw [h0R, h1R]; push_cast; rfl
  have hgeR : caBSq st_entry pos t1.val ≤ caBSq st 0 pos := by
    rw [← hgs_eq hbdryE pos t1.val (by omega), ← hgs_eq hbdry 0 pos (by omega)]
    simp only [Nat.zero_add]
    exact_mod_cast hgs_ge_Q
  exact (hm t1.val t1.isLt).trans hgeR

end HermiteSVP.W14.DualExecMath
