import Submission.Bkz.BkzSlideDualBridge
import Submission.Bkz.BkzW3CoroutineBase
import Submission.W4Math.W4FarkasVerifier
import Submission.W4Math.W4RandBkzBridge

/-!
# Wave-4 Lattice-to-Polytope Bridge (`HasW4SlideClean` → `W4Constraint.satisfied`)

Bridges any independent integer basis `B : Hex.Matrix Int k k` and its argmin prefix `m ≤ k`
(from `W4RandBkzBridge.exists_argmin_prefix`) into the fixed-point `scale = 2^24 = 16777216`
Farkas constraint array verified by `W4FarkasVerifier.checkFarkasLinear`:
- `dVec_sum_zero`: `∑ i : Fin m, dVec B m hm i = 0`
- `w4_lllStep_satisfied`: from `Hex.isLLLReduced B (99/100) (1/2)`
- `w4_prefixLB_satisfied`: from `argmin_prefix` (`∀ r ≤ m, det(Λ_m)^{1/m} ≤ det(Λ_r)^{1/r}`)
- `w4_prefixUB_satisfied`: from `gTilde` upper bound at cuts `r = q * β` preserved by Slide
- `w4_primalBlk_satisfied`: from `PrimalClean99 B a (a + L)` (`2 ≤ L ≤ 96`)
- `w4_dualBlk_satisfied`: from `DualClean99 B (j + 1 - L) (j + 1)` (`2 ≤ L ≤ 96`)
- `w4_d0Lower_satisfied`: from `‖b_0‖ > T · det(Λ_m)^{1/m}`
- `HasW4SlideClean`: the exact fixed-point invariant produced by Wave-4 Slide-`β` (using Wave-3's
  existing `w3_frame_pass_at` on disjoint Primal `[qβ, (q+1)β)` and Dual `[qβ+1, (q+1)β+1)` blocks),
  which automatically projects onto ANY argmin prefix `m ≤ k` via `primalClean99_subblock`!
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HermiteSVP.W4.PolyBridge

open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.SlideDualBridge
open HermiteSVP.Bkz.W3MathBridge HermiteSVP.Bkz.W3Coroutine
open HermiteSVP.W4.FarkasVerifier HermiteSVP.W4.RandBkzBridge

/-- Fixed-point scale `2^24 = 16777216` matching `BkzSlideDualBridge` (`lnGbCENat96`). -/
def W4_SCALE : Nat := 16777216

/-- Exact integer ceiling of `2^24 * log(50/37)` (`5050046 / 2^24 = 0.3010050 > 0.30100496 = log(50/37)`). -/
def W4_LLL_RHS : Int := 5051707

/-- Exact integer ceiling of `2^24 * L * (log(gammaBarRatCE96 L) + log(100/99))`. -/
def w4BlockRhs (L : Nat) : Int :=
  ((L * (lnGbCENat96 L + 168621) : Nat) : Int)

/-- Normalized Gram–Schmidt log-length vector `d_j = log(‖b_j*‖² / det(Λ_m)^{2/m})` on `Fin m`. -/
noncomputable def dVec {k : Nat} (B : Hex.Matrix Int k k) (m : Nat) (hm : m ≤ k) (i : Fin m) : ℝ :=
  Real.log (gsoNormR B i.val) -
    (1 / (m : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ)

private theorem gsoNormR_eq_val {k : Nat} (B : Hex.Matrix Int k k) {j : Nat} (hj : j < k) :
    gsoNormR B j = (((Hex.GramSchmidt.Int.basis B).row ⟨j, hj⟩).normSq : ℝ) :=
  dite_eq_left hj

private theorem gsoNormR_pos_of_ind {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {j : Nat} (hj : j < k) : 0 < gsoNormR B j := by
  rw [gsoNormR_eq_val B hj]
  exact (Rat.cast_pos (K := ℝ)).mpr (gso_normSq_pos B hind ⟨j, hj⟩)

private theorem gsoNormR_eq_div {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {j : Nat} (hj : j < k) :
    gsoNormR B j =
      (Hex.GramSchmidt.Int.gramDet B (j + 1) hj : ℝ) /
      (Hex.GramSchmidt.Int.gramDet B j (Nat.le_of_lt hj) : ℝ) := by
  rw [gsoNormR_eq_val B hj]
  simpa using congrArg (fun q : Rat => (q : ℝ)) (Hex.GramSchmidt.Int.basis_normSq B hind j hj)

private theorem prod_gsoNormR_range {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ k) :
    (∏ j ∈ Finset.Ico lo hi, gsoNormR B j) =
      (Hex.GramSchmidt.Int.gramDet B hi hhi : ℝ) / (Hex.GramSchmidt.Int.gramDet B lo (by omega) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
  induction d with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty]
    have hpos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B lo (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all B hind lo (by omega)
    exact (div_self hpos.ne').symm
  | succ d ih =>
    have hsplit : (∏ j ∈ Finset.Ico lo (lo + (d + 1)), gsoNormR B j) =
        (∏ j ∈ Finset.Ico lo (lo + d), gsoNormR B j) * gsoNormR B (lo + d) := by
      rw [show lo + (d + 1) = (lo + d) + 1 by omega, Finset.prod_Ico_succ_top (by omega)]
    rw [hsplit, ih (by omega) (by omega), gsoNormR_eq_div B hind (by omega),
      Hex.GramSchmidt.Int.gramDet_subst_val B (lo + d + 1) (lo + (d + 1)) (by omega) hhi (by omega)]
    have hpos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B (lo + d) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all B hind (lo + d) (by omega)
    field_simp [hpos.ne']

private theorem rangeSum_dVec_eq_Ico {k : Nat} (B : Hex.Matrix Int k k)
    (m : Nat) (hm : m ≤ k) {a b : Nat} (_hab : a ≤ b) (hbm : b ≤ m) :
    rangeSum (dVec B m hm) a b =
      (∑ u ∈ Finset.Ico a b, Real.log (gsoNormR B u)) -
        ((b - a : Nat) : ℝ) / (m : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) := by
  unfold rangeSum
  have hbij : (∑ i : Fin m, if a ≤ i.val ∧ i.val < b then dVec B m hm i else 0) =
      ∑ u ∈ Finset.Ico a b,
        (Real.log (gsoNormR B u) - (1 / (m : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => i.val)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢; exact hi)
      (fun x _ y _ h => Fin.ext h)
      (fun u hu => ⟨⟨u, by simp only [Finset.mem_Ico] at hu; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Finset.mem_Ico.mp hu, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  ring

theorem dVec_sum_zero {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {m : Nat} (hm0 : 0 < m) (hm : m ≤ k) :
    (∑ i : Fin m, dVec B m hm i) = 0 := by
  have hfull : (∑ i : Fin m, dVec B m hm i) = rangeSum (dVec B m hm) 0 m := by
    unfold rangeSum
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  rw [hfull, rangeSum_dVec_eq_Ico B m hm (Nat.zero_le m) le_rfl]
  have hlog : (∑ u ∈ Finset.Ico 0 m, Real.log (gsoNormR B u)) =
      Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) := by
    rw [← Real.log_prod (fun u hu => (gsoNormR_pos_of_ind B hind (by simp only [Finset.mem_Ico] at hu; omega)).ne'),
        prod_gsoNormR_range B hind 0 m (Nat.zero_le m) hm]
    simp [Hex.GramSchmidt.Int.gramDet_zero]
  rw [hlog, Nat.sub_zero]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp [hmR]
  ring

/-- `prefixLB r` holds whenever `m` is an argmin prefix (`det(Λ_m)^r ≤ det(Λ_r)^m`). -/
theorem w4_prefixLB_satisfied {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {m : Nat} (hm0 : 0 < m) (hm : m ≤ k)
    {r : Nat} (hrm : r ≤ m)
    (hmin : (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) ^ r ≤
      (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) ^ m) :
    (W4Constraint.prefixLB r).satisfied (W4_SCALE : ℝ) (dVec B m hm) := by
  unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt
  simp only [Int.cast_zero, zero_div]
  rw [rangeSum_dVec_eq_Ico B m hm (Nat.zero_le r) hrm]
  have hlog : (∑ u ∈ Finset.Ico 0 r, Real.log (gsoNormR B u)) =
      Real.log (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) := by
    rw [← Real.log_prod (fun u hu => (gsoNormR_pos_of_ind B hind (by simp only [Finset.mem_Ico] at hu; omega)).ne'),
        prod_gsoNormR_range B hind 0 r (Nat.zero_le r) (by omega)]
    simp [Hex.GramSchmidt.Int.gramDet_zero]
  rw [hlog, Nat.sub_zero]
  have hDm_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind m hm
  have hDr_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind r (by omega)
  have hl := Real.log_le_log (pow_pos hDm_pos r) hmin
  rw [Real.log_pow, Real.log_pow] at hl
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hdiv : ((r : ℝ) / (m : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) ≤
      Real.log (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
    linarith
  linarith

/-- `prefixLBSlack r rhs` holds whenever `(r/m) * log D[m] - log D[r] ≤ rhs / scale`. -/
theorem w4_prefixLBSlack_satisfied {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {m : Nat} (hm : m ≤ k) {r : Nat} (hrm : r ≤ m) {rhs : Int}
    (hlb : ((r : ℝ) / (m : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) ≤
      (rhs : ℝ) / (W4_SCALE : ℝ)) :
    (W4Constraint.prefixLBSlack r rhs).satisfied (W4_SCALE : ℝ) (dVec B m hm) := by
  unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt
  dsimp only
  rw [rangeSum_dVec_eq_Ico B m hm (Nat.zero_le r) hrm]
  have hlog : (∑ u ∈ Finset.Ico 0 r, Real.log (gsoNormR B u)) =
      Real.log (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) := by
    rw [← Real.log_prod (fun u hu => (gsoNormR_pos_of_ind B hind (by simp only [Finset.mem_Ico] at hu; omega)).ne'),
        prod_gsoNormR_range B hind 0 r (Nat.zero_le r) (by omega)]
    simp [Hex.GramSchmidt.Int.gramDet_zero]
  rw [hlog, Nat.sub_zero]
  linarith

/-- `prefixUB r rhs` holds whenever `log det(Λ_r) - (r/m) log det(Λ_m) ≤ rhs / scale`. -/
theorem w4_prefixUB_satisfied {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {m : Nat} (hm : m ≤ k) {r : Nat} (hrm : r ≤ m) {rhs : Int}
    (hub : Real.log (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) -
        ((r : ℝ) / (m : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) ≤
      (rhs : ℝ) / (W4_SCALE : ℝ)) :
    (W4Constraint.prefixUB r rhs).satisfied (W4_SCALE : ℝ) (dVec B m hm) := by
  unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt
  dsimp only
  rw [rangeSum_dVec_eq_Ico B m hm (Nat.zero_le r) hrm]
  have hlog : (∑ u ∈ Finset.Ico 0 r, Real.log (gsoNormR B u)) =
      Real.log (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) := by
    rw [← Real.log_prod (fun u hu => (gsoNormR_pos_of_ind B hind (by simp only [Finset.mem_Ico] at hu; omega)).ne'),
        prod_gsoNormR_range B hind 0 r (Nat.zero_le r) (by omega)]
    simp [Hex.GramSchmidt.Int.gramDet_zero]
  rw [hlog, Nat.sub_zero]
  simpa only [Int.cast_id] using hub

/-- `lllStep j` holds from `Hex.isLLLReduced B (99/100) (1/2)`. -/
theorem w4_lllStep_satisfied {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (hlll : Hex.isLLLReduced B (99 / 100) (1 / 2))
    {m : Nat} (hm : m ≤ k) {j : Nat} (hj : j + 1 < m) :
    (W4Constraint.lllStep j W4_LLL_RHS).satisfied (W4_SCALE : ℝ) (dVec B m hm) := by
  unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt ptVal
  have hj0 : j < m := by omega
  simp only [hj0, hj, ↓reduceDIte, dVec]
  have hlov := hlll.2 j (by omega)
  have hsize := hlll.1 (j + 1) j (by omega) (by omega)
  dsimp only [Hex.Internal.LLLCore.basisNormSq] at hlov
  have hnorm_nn : (0 : Rat) ≤ ((Hex.GramSchmidt.Int.basis B).row ⟨j, by omega⟩).normSq :=
    (gso_normSq_pos B hind ⟨j, by omega⟩).le
  have hrat : (37 / 50 : Rat) * ((Hex.GramSchmidt.Int.basis B).row ⟨j, by omega⟩).normSq ≤
      ((Hex.GramSchmidt.Int.basis B).row ⟨j + 1, by omega⟩).normSq := by
    dsimp only at hsize
    have h1 := mul_le_mul_of_nonneg_right hsize hnorm_nn
    linarith
  have hratio : ((37 : ℝ) / 50) * gsoNormR B j ≤ gsoNormR B (j + 1) := by
    rw [gsoNormR_eq_val B (by omega), gsoNormR_eq_val B (by omega)]
    have hcast : (((37 / 50 : Rat) * ((Hex.GramSchmidt.Int.basis B).row ⟨j, by omega⟩).normSq : Rat) : ℝ) ≤
        ((((Hex.GramSchmidt.Int.basis B).row ⟨j + 1, by omega⟩).normSq : Rat) : ℝ) := by
      exact_mod_cast hrat
    simpa [Rat.cast_mul] using hcast
  have hpj : 0 < gsoNormR B j := gsoNormR_pos_of_ind B hind (by omega)
  have hpj1 : 0 < gsoNormR B (j + 1) := gsoNormR_pos_of_ind B hind (by omega)
  have hlog : Real.log (gsoNormR B j) - Real.log (gsoNormR B (j + 1)) ≤ Real.log (50 / 37 : ℝ) := by
    have h1 : gsoNormR B j / gsoNormR B (j + 1) ≤ (50 / 37 : ℝ) := by
      rw [div_le_iff₀ hpj1]; linarith
    have h2 := Real.log_le_log (div_pos hpj hpj1) h1
    rw [Real.log_div hpj.ne' hpj1.ne'] at h2
    exact h2
  have h50 : Real.log (50 / 37 : ℝ) ≤ (W4_LLL_RHS : ℝ) / (W4_SCALE : ℝ) := by
    have hx : (0 : ℝ) ≤ (W4_LLL_RHS : ℝ) / (W4_SCALE : ℝ) := by unfold W4_LLL_RHS W4_SCALE; norm_num
    have hexp := Real.sum_le_exp_of_nonneg hx 8
    have hnum : (50 / 37 : ℝ) ≤ ∑ i ∈ Finset.range 8, ((W4_LLL_RHS : ℝ) / (W4_SCALE : ℝ)) ^ i / (i.factorial : ℝ) := by
      unfold W4_LLL_RHS W4_SCALE
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hle : (50 / 37 : ℝ) ≤ Real.exp ((W4_LLL_RHS : ℝ) / (W4_SCALE : ℝ)) := hnum.trans hexp
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 50 / 37) hle
    rwa [Real.log_exp] at this
  linarith

/-- `primalBlk a L (w4BlockRhs L)` holds from `PrimalClean99 B a (a + L)`. -/
theorem w4_primalBlk_satisfied {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {m a L : Nat} (hm : m ≤ k) (hL2 : 2 ≤ L) (hL96 : L ≤ 96) (hab : a + L ≤ m)
    (hclean : PrimalClean99 B a (a + L)) :
    (W4Constraint.primalBlk a L (w4BlockRhs L)).satisfied (W4_SCALE : ℝ) (dVec B m hm) := by
  unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt ptVal
  have ha : a < m := by omega
  simp only [ha, ↓reduceDIte]
  rw [rangeSum_dVec_eq_Ico B m hm (by omega) hab]
  simp only [dVec, show a + L - a = L by omega]
  have hce := primalClean99_gramDet_pow_le_ce96 B hind a (a + L) (by omega) (by omega) (by omega) hclean
  rw [show a + L - a = L by omega,
      ← gsoNormR_eq_div B hind (by omega),
      ← prod_gsoNormR_range B hind a (a + L) (by omega) (by omega)] at hce
  have hpos_a : 0 < gsoNormR B a := gsoNormR_pos_of_ind B hind (by omega)
  have hpos_p : 0 < ∏ j ∈ Finset.Ico a (a + L), gsoNormR B j :=
    Finset.prod_pos fun j hj => gsoNormR_pos_of_ind B hind (by simp only [Finset.mem_Ico] at hj; omega)
  have hgb : 0 < (gammaBarRatCE96 L : ℝ) := gammaBarRatCE96_pos_real (by omega) hL96
  have hlog := Real.log_le_log (pow_pos hpos_a L) hce
  rw [Real.log_pow, Real.log_mul (pow_pos (mul_pos (by norm_num) hgb) L).ne' hpos_p.ne',
      Real.log_pow, Real.log_mul (by norm_num) hgb.ne',
      Real.log_prod (fun j hj => (gsoNormR_pos_of_ind B hind (by simp only [Finset.mem_Ico] at hj; omega)).ne')] at hlog
  have hln := lnGbCENat96_spec hL2 hL96
  have h99 := log_100_div_99_le
  unfold w4BlockRhs W4_SCALE
  push_cast at hlog ⊢
  have hcancel : (L : ℝ) * (Real.log (gsoNormR B a) - 1 / (m : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ)) -
      ((∑ u ∈ Finset.Ico a (a + L), Real.log (gsoNormR B u)) -
        (L : ℝ) / (m : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ)) =
      (L : ℝ) * Real.log (gsoNormR B a) - ∑ u ∈ Finset.Ico a (a + L), Real.log (gsoNormR B u) := by ring
  rw [hcancel]
  nlinarith [show ((L : ℝ) * ((lnGbCENat96 L : ℝ) + 168621)) / 16777216 =
    (L : ℝ) * ((lnGbCENat96 L : ℝ) / 16777216 + (168621 : ℝ) / 16777216) by ring]

/-- `dualBlk j L (w4BlockRhs L)` holds from `DualClean99 B (j + 1 - L) (j + 1) _`. -/
theorem w4_dualBlk_satisfied {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {m j L : Nat} (hm : m ≤ k) (hL2 : 2 ≤ L) (hL96 : L ≤ 96) (hLj : L ≤ j + 1) (hjm : j < m)
    (hclean : DualClean99 B (j + 1 - L) (j + 1) (by omega)) :
    (W4Constraint.dualBlk j L (w4BlockRhs L)).satisfied (W4_SCALE : ℝ) (dVec B m hm) := by
  unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt ptVal
  simp only [hjm, ↓reduceDIte]
  rw [rangeSum_dVec_eq_Ico B m hm (by omega) (by omega)]
  simp only [dVec, show j + 1 - (j + 1 - L) = L by omega]
  have hce := dual_svp_no_improve_ce96 B hind (j + 1 - L) (j + 1) (by omega) (by omega) (by omega) hclean
  rw [show j + 1 - (j + 1 - L) = L by omega,
      Hex.GramSchmidt.Int.gramDet_subst_val B (j + 1 - 1) j (by omega) (by omega) (by omega)] at hce
  have hDa : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B (j + 1 - L) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind (j + 1 - L) (by omega)
  have hDb : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind (j + 1) (by omega)
  have hDj : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B j (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind j (by omega)
  have hprod_le :
      (Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet B (j + 1 - L) (by omega) : ℝ) ≤
      ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L *
        ((Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B j (by omega) : ℝ)) ^ L := by
    have hmul := mul_le_mul_of_nonneg_right hce
      (mul_nonneg (pow_nonneg (div_pos hDb hDj).le L) (div_pos hDb hDa).le)
    have hL : ((Hex.GramSchmidt.Int.gramDet B j (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℝ)) ^ L *
        (((Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B j (by omega) : ℝ)) ^ L *
          ((Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B (j + 1 - L) (by omega) : ℝ))) =
        (Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B (j + 1 - L) (by omega) : ℝ) := by
      rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hDb.ne', div_self hDj.ne', one_pow, one_mul]
    have hR : ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L *
        ((Hex.GramSchmidt.Int.gramDet B (j + 1 - L) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℝ)) *
        (((Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B j (by omega) : ℝ)) ^ L *
          ((Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B (j + 1 - L) (by omega) : ℝ))) =
        ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L *
          ((Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B j (by omega) : ℝ)) ^ L := by
      field_simp [hDa.ne', hDb.ne', hDj.ne']
    linarith
  rw [← prod_gsoNormR_range B hind (j + 1 - L) (j + 1) (by omega) (by omega),
      ← gsoNormR_eq_div B hind (by omega)] at hprod_le
  have hpos_p : 0 < ∏ u ∈ Finset.Ico (j + 1 - L) (j + 1), gsoNormR B u :=
    Finset.prod_pos fun u hu => gsoNormR_pos_of_ind B hind (by simp only [Finset.mem_Ico] at hu; omega)
  have hpos_j : 0 < gsoNormR B j := gsoNormR_pos_of_ind B hind (by omega)
  have hgb : 0 < (gammaBarRatCE96 L : ℝ) := gammaBarRatCE96_pos_real (by omega) hL96
  have hlog := Real.log_le_log hpos_p hprod_le
  rw [Real.log_prod (fun u hu => (gsoNormR_pos_of_ind B hind (by simp only [Finset.mem_Ico] at hu; omega)).ne'),
      Real.log_mul (pow_pos (mul_pos (by norm_num) hgb) L).ne' (pow_pos hpos_j L).ne',
      Real.log_pow, Real.log_mul (by norm_num) hgb.ne', Real.log_pow] at hlog
  have hln := lnGbCENat96_spec hL2 hL96
  have h99 := log_100_div_99_le
  unfold w4BlockRhs W4_SCALE
  push_cast at hlog ⊢
  have hcancel : ((∑ u ∈ Finset.Ico (j + 1 - L) (j + 1), Real.log (gsoNormR B u)) -
        (L : ℝ) / (m : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ)) -
      (L : ℝ) * (Real.log (gsoNormR B j) - 1 / (m : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ)) =
      (∑ u ∈ Finset.Ico (j + 1 - L) (j + 1), Real.log (gsoNormR B u)) - (L : ℝ) * Real.log (gsoNormR B j) := by ring
  rw [hcancel]
  nlinarith [show ((L : ℝ) * ((lnGbCENat96 L : ℝ) + 168621)) / 16777216 =
    (L : ℝ) * ((lnGbCENat96 L : ℝ) / 16777216 + (168621 : ℝ) / 16777216) by ring]

/-- `d0Lower rhs` holds whenever `exp(d_0) ≥ T^2` and `rhs / scale ≤ 2 log T`. -/
theorem w4_d0Lower_satisfied {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {m : Nat} (hm0 : 0 < m) (hm : m ≤ k) {T : ℝ} (hT : 0 < T) {rhs : Int}
    (hrhs : (rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T)
    (hb0 : T ^ 2 * (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ gsoNormR B 0) :
    (W4Constraint.d0Lower rhs).satisfied (W4_SCALE : ℝ) (dVec B m hm) := by
  unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt ptVal
  simp only [hm0, ↓reduceDIte, dVec, Int.cast_neg, neg_div]
  have hDm_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind m hm
  have hlog := Real.log_le_log (mul_pos (pow_pos hT 2) (Real.rpow_pos_of_pos hDm_pos _)) hb0
  rw [Real.log_mul (pow_pos hT 2).ne' (Real.rpow_pos_of_pos hDm_pos _).ne',
      Real.log_pow, Real.log_rpow hDm_pos] at hlog
  push_cast at hlog
  linarith

/-! ## Exact Fixed-Point `HasW4SlideClean` Invariant & Automatic Prefix Projection -/

/-- Exact fixed-point invariant produced by Wave-4 Slide-`β` (using Wave-3's `w3_frame_pass_at`
with `mode = 0` on disjoint Primal blocks `[qβ, min((q+1)β, k))` and `mode = 1` on disjoint
Dual bridges `[qβ+1, min((q+1)β+1, k))`). -/
structure HasW4SlideClean {k : Nat} (B : Hex.Matrix Int k k) (β b1 : Nat) : Prop where
  hb1_pos : 1 ≤ b1
  hβ_le : β ≤ 96
  ind : B.independent
  lll : Hex.isLLLReduced B (99 / 100) (1 / 2)
  primal_blocks : ∀ q, q * β + 1 < k →
    PrimalClean99 B (q * β) (min ((q + 1) * β) k)
  primal_clean : ∀ q, q * β + b1 < min ((q + 1) * β) k →
    W3FrameClean B 0 (q * β) (min ((q + 1) * β) k) b1 hb1_pos (Nat.min_le_right _ _)
  dual_blocks : ∀ q, q * β + 2 < k →
    DualClean99 B (q * β + 1) (min ((q + 1) * β + 1) k) (Nat.min_le_right _ _)
  dual_clean : ∀ q, q * β + 1 + b1 < min ((q + 1) * β + 1) k →
    W3FrameClean B 1 (q * β + 1) (min ((q + 1) * β + 1) k) b1 hb1_pos (Nat.min_le_right _ _)

/-- **Automatic Prefix Projection**: Any Primal block `[a, b)` in `HasW4SlideClean`
restricts cleanly to `[a, min b m)` for ANY argmin prefix `m ≤ k` via `primalClean99_subblock`! -/
theorem HasW4SlideClean.primal_prefix {k m β b1 : Nat} {B : Hex.Matrix Int k k}
    (h : HasW4SlideClean B β b1) (hβ : 2 ≤ β) (hm : m ≤ k) {q : Nat} (hq : q * β + 1 < m) :
    PrimalClean99 B (q * β) (min ((q + 1) * β) m) := by
  have h1 : q * β < min ((q + 1) * β) m := by
    have : q * β + β = (q + 1) * β := by ring
    omega
  have h2 : min ((q + 1) * β) m ≤ min ((q + 1) * β) k := by omega
  exact primalClean99_subblock B h1 h2 (Nat.min_le_right _ _) (h.primal_blocks q (by omega))

end HermiteSVP.W4.PolyBridge

#print axioms HermiteSVP.W4.PolyBridge.dVec_sum_zero
#print axioms HermiteSVP.W4.PolyBridge.w4_prefixLB_satisfied
#print axioms HermiteSVP.W4.PolyBridge.w4_prefixUB_satisfied
#print axioms HermiteSVP.W4.PolyBridge.w4_lllStep_satisfied
#print axioms HermiteSVP.W4.PolyBridge.w4_primalBlk_satisfied
#print axioms HermiteSVP.W4.PolyBridge.w4_dualBlk_satisfied
#print axioms HermiteSVP.W4.PolyBridge.w4_d0Lower_satisfied
#print axioms HermiteSVP.W4.PolyBridge.HasW4SlideClean.primal_prefix
