import Submission.GenFPSlideDualMain
import Submission.BkzMath.Wave7Prog

/-!
# Mathematical Bridges & Progressive Gauss–Seidel Convergence for `FP-SlideDual-104` (`FPSlideDualMathBridge`)

Self-contained mathematical bridge for `dim-1024` (`FP_N = 1024`, `FP_MAX_Q = 104`, `FP_P = 4096`):
1. **Tour-independent LLL bounds**:
   - `det_sq_eq_of_sameRowLat`, `gsSqQ_last_le_of_sameRowLat`, `lll_gsSqQ_and_rowSqQ_le_init`,
   - `bD_le_pow_init_of_lll`: zero-logarithm proof that `bD (gramMat R) m ≤ M_init ^ k` for all `m ≤ k`
     whenever `alpha ^ (k - 1) ≤ M_init`.
2. **Runtime-`q` (`2 ≤ q ≤ 104`) Fixed-Point `fpRho` Relative-Error Bridges**:
   - `primal_fpRho_rel_bounds_q`,
   - `dual_fpRho_rel_bounds_q` (under `gsLoBound q ≥ 1 / 227²`, using `FPDualMathQ.dual_perturbation_identity`
     and valid for ALL `2 ≤ k ≤ 1024`).
3. **Exact Rational Quality Certificates (`gamma = 416978 / 1`)**:
   - `gammaBarRatCE106_9919 s = (gammaBarCENum106 s : Rat) / 99190 = (10000 / 9919) * gammaBarRatCE106 s`,
   - Zero-Taylor `dBeta` certification via `CohnElkiesBounds106.lnGbCENat106_spec` + `log(10000/9919) ≤ 136449 / 2^24`,
   - `target_fpsd104_dim1024`: `progBkzHermiteBound gammaBarRatCE106_9919 (99 / 100) k 32 3600 104 260 ≤ 416978 / 1`
     for all `1 ≤ k ≤ 1024`.
4. **Direct `bD (gramMat R)` Gauss–Seidel Progressive BKZ Convergence (`fpsd_hermiteShortVector_dim1024`)**:
   - Directly maps `run_fpsd_core`'s three regimes (`k = 1`, `2 ≤ k ≤ 104`, `104 < k`) to
     `HermiteShortVector 416978 1 basis (R_out ⟨0, hk⟩)`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen

open scoped BigOperators Matrix
open HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.Bkz HermiteSVP.Gen.FPSlideDualBarrier

-- =====================================================================
-- 1. Universal Tour-Independent LLL `gsSqQ`, `rowSqQ`, and `bD` Bounds
-- =====================================================================

theorem det_sq_eq_of_sameRowLat {k : Nat} {A B : Fin k → Fin k → Int}
    (hlat : SameRowLat A B) : (Matrix.of A).det ^ 2 = (Matrix.of B).det ^ 2 := by
  choose U hU using hlat.1
  choose V hV using hlat.2
  have hB : Matrix.of B = Matrix.of U * Matrix.of A := by
    ext i c; simpa [Matrix.mul_apply] using hU i c
  have hA : Matrix.of A = Matrix.of V * Matrix.of B := by
    ext i c; simpa [Matrix.mul_apply] using hV i c
  have hdB : (Matrix.of B).det = (Matrix.of U).det * (Matrix.of A).det := by rw [hB, Matrix.det_mul]
  have hdA : (Matrix.of A).det = (Matrix.of V).det * (Matrix.of B).det := by rw [hA, Matrix.det_mul]
  by_cases h0 : (Matrix.of A).det = 0
  · rw [h0] at hdB ⊢; simp [hdB]
  · have hUV : (Matrix.of V).det * (Matrix.of U).det = 1 := by
      have h1 : (Matrix.of A).det * 1 = (Matrix.of A).det * ((Matrix.of V).det * (Matrix.of U).det) := by
        calc (Matrix.of A).det * 1 = (Matrix.of A).det := mul_one _
          _ = (Matrix.of V).det * ((Matrix.of U).det * (Matrix.of A).det) := by rw [← hdB, hdA]
          _ = (Matrix.of A).det * ((Matrix.of V).det * (Matrix.of U).det) := by ring
      exact (mul_left_cancel₀ h0 h1).symm
    have hUnz : (Matrix.of U).det ≠ 0 := fun h => by rw [h, mul_zero] at hUV; omega
    have hVnz : (Matrix.of V).det ≠ 0 := fun h => by rw [h, zero_mul] at hUV; omega
    have hU1 : (1 : Int) ≤ (Matrix.of U).det ^ 2 := by rcases lt_or_gt_of_ne hUnz with h | h <;> nlinarith
    have hV1 : (1 : Int) ≤ (Matrix.of V).det ^ 2 := by rcases lt_or_gt_of_ne hVnz with h | h <;> nlinarith
    have hsq1 : (Matrix.of V).det ^ 2 * (Matrix.of U).det ^ 2 = 1 := by rw [← mul_pow, hUV, one_pow]
    have hU_sq : (Matrix.of U).det ^ 2 = 1 := by nlinarith
    rw [hdB, mul_pow, hU_sq, one_mul]

/-- One-line successive-minima bound: `gsSqQ R (k - 1) ≤ max_i ‖B0[i]‖²`. -/
theorem gsSqQ_last_le_of_sameRowLat {k : Nat} {R B0 : Fin k → Fin k → Int} {M_init : ℚ}
    (hk : 0 < k) (hdet0 : (Matrix.of B0).det ≠ 0) (hlat : SameRowLat R B0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ M_init) :
    gsSqQ R (k - 1) (by omega) ≤ M_init := by
  have hdetR : (Matrix.of R).det ≠ 0 := det_ne_zero_of_sameRowLat hlat hdet0
  choose U hU using hlat.1
  let MU : Matrix (Fin k) (Fin k) Int := Matrix.of U
  have hB0_eq : Matrix.of B0 = MU * Matrix.of R := by
    ext i c; simpa [MU, Matrix.mul_apply] using hU i c
  have hdetU : MU.det ≠ 0 := by
    intro h0; apply hdet0; rw [hB0_eq, Matrix.det_mul, h0, zero_mul]
  have hex_i : ∃ i : Fin k, U i ⟨k - 1, by omega⟩ ≠ 0 := by
    by_contra hall; push_neg at hall; apply hdetU
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨k - 1, by omega⟩ fun i => hall i
  obtain ⟨i, hi_nz⟩ := hex_i
  have hlast_lt : k - 1 < k := by omega
  have hgs_pos : 0 < gsSqQ R (k - 1) hlast_lt := (bStar_props R hdetR (k - 1) hlast_lt).2.1
  have hdot_R : ∀ j : Fin k,
      gsDot (fun c => (R j c : ℚ)) (bStar R (k - 1) hlast_lt) =
        if j.val = k - 1 then gsSqQ R (k - 1) hlast_lt else 0 := by
    intro j
    have hdecomp : (fun c => (R j c : ℚ)) = fun c =>
        bStar R j.val j.isLt c +
        ∑ l : Fin j.val, gsMuQ R j.val l.val j.isLt (by omega) * bStar R l.val (by omega) c := by
      funext c
      conv_lhs => rw [show (R j c : ℚ) = bStar R j.val j.isLt c +
        ∑ l : Fin j.val, (gsDot (fun r => (R j r : ℚ)) (bStar R l.val (by omega)) /
          gsDot (bStar R l.val (by omega)) (bStar R l.val (by omega))) * bStar R l.val (by omega) c
        by rw [bStar]; ring]
      rfl
    rw [hdecomp]; unfold gsDot
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have hsum0 : ∑ c : Fin k, ∑ l : Fin j.val,
        gsMuQ R j.val l.val j.isLt (by omega) * bStar R l.val (by omega) c * bStar R (k - 1) hlast_lt c = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hfac : ∑ c : Fin k, gsMuQ R j.val l.val j.isLt (by omega) *
          bStar R l.val (by omega) c * bStar R (k - 1) hlast_lt c =
          gsMuQ R j.val l.val j.isLt (by omega) * gsDot (bStar R (k - 1) hlast_lt) (bStar R l.val (by omega)) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac, (bStar_props R hdetR (k - 1) hlast_lt).1 l.val (by omega), mul_zero]
    rw [hsum0, add_zero]
    by_cases hj : j.val = k - 1
    · rw [ite_eq_left hj]
      have hbe : bStar R j.val j.isLt = bStar R (k - 1) hlast_lt := by
        cases j with | mk jv jlt => dsimp only at hj; subst hj; rfl
      rw [hbe]; rfl
    · rw [ite_eq_right hj]
      have hlt : j.val < k - 1 := by omega
      rw [show (∑ c : Fin k, bStar R j.val j.isLt c * bStar R (k - 1) hlast_lt c) =
            gsDot (bStar R (k - 1) hlast_lt) (bStar R j.val j.isLt) by
              unfold gsDot; exact Finset.sum_congr rfl fun c _ => mul_comm _ _]
      exact (bStar_props R hdetR (k - 1) hlast_lt).1 j.val hlt
  have hdot_B0 : gsDot (fun c => (B0 i c : ℚ)) (bStar R (k - 1) hlast_lt) =
      (U i ⟨k - 1, hlast_lt⟩ : ℚ) * gsSqQ R (k - 1) hlast_lt := by
    unfold gsDot
    have hrow : ∀ c : Fin k, (B0 i c : ℚ) = ∑ j : Fin k, (U i j : ℚ) * (R j c : ℚ) := fun c => by
      have := hU i c; exact_mod_cast this
    simp_rw [hrow, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single ⟨k - 1, hlast_lt⟩]
    · have hfac : ∑ c : Fin k, (U i ⟨k - 1, hlast_lt⟩ : ℚ) * (R ⟨k - 1, hlast_lt⟩ c : ℚ) *
          bStar R (k - 1) hlast_lt c =
          (U i ⟨k - 1, hlast_lt⟩ : ℚ) * gsDot (fun c => (R ⟨k - 1, hlast_lt⟩ c : ℚ)) (bStar R (k - 1) hlast_lt) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac, hdot_R ⟨k - 1, hlast_lt⟩, ite_eq_left rfl]
    · intro j _ hne
      have hfac : ∑ c : Fin k, (U i j : ℚ) * (R j c : ℚ) * bStar R (k - 1) hlast_lt c =
          (U i j : ℚ) * gsDot (fun c => (R j c : ℚ)) (bStar R (k - 1) hlast_lt) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac, hdot_R j, ite_eq_right (fun h => hne (Fin.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun c => (B0 i c : ℚ)) (bStar R (k - 1) hlast_lt)
  have hlhs : (∑ c : Fin k, (B0 i c : ℚ) * bStar R (k - 1) hlast_lt c) ^ 2 =
      (U i ⟨k - 1, hlast_lt⟩ : ℚ) ^ 2 * gsSqQ R (k - 1) hlast_lt ^ 2 := by
    have : (∑ c : Fin k, (B0 i c : ℚ) * bStar R (k - 1) hlast_lt c) =
        (U i ⟨k - 1, hlast_lt⟩ : ℚ) * gsSqQ R (k - 1) hlast_lt := hdot_B0
    rw [this, mul_pow]
  have hrhs1 : ∑ c : Fin k, (B0 i c : ℚ) ^ 2 = rowSqQ B0 i.val i.isLt := by rw [rowSqQ_eq_sum]
  have hrhs2 : ∑ c : Fin k, bStar R (k - 1) hlast_lt c ^ 2 = gsSqQ R (k - 1) hlast_lt := by
    unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun c _ => by ring
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hu2 : (1 : ℚ) ≤ (U i ⟨k - 1, hlast_lt⟩ : ℚ) ^ 2 := by
    have : (1 : Int) ≤ U i ⟨k - 1, hlast_lt⟩ ^ 2 := by rcases lt_or_gt_of_ne hi_nz with h | h <;> nlinarith
    exact_mod_cast this
  have hgs_le_row : gsSqQ R (k - 1) hlast_lt ≤ rowSqQ B0 i.val i.isLt := by
    have h1 : gsSqQ R (k - 1) hlast_lt * gsSqQ R (k - 1) hlast_lt ≤
        rowSqQ B0 i.val i.isLt * gsSqQ R (k - 1) hlast_lt := by nlinarith
    exact le_of_mul_le_mul_right h1 hgs_pos
  exact hgs_le_row.trans (hrows0 i.val i.isLt)

/-- Universal tour-independent upper bound on `gsSqQ` and `rowSqQ` of any `alpha`-LLL basis `R` of `L(B0)`. -/
theorem lll_gsSqQ_and_rowSqQ_le_init {k : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {P : Nat} {alpha M_init : ℚ}
    (hk : 0 < k) (hdet0 : (Matrix.of B0).det ≠ 0) (hlat : SameRowLat R B0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ M_init)
    (hM_nn : 0 ≤ M_init)
    (inv : FPCholeskyInv R MU D k P alpha) :
    (∀ r (hr : r < k), gsSqQ R r hr ≤ alpha ^ (k - 1 - r) * M_init) ∧
    (∀ r (hr : r < k), gsSqQ R r hr ≤ alpha ^ (k - 1) * M_init) ∧
    (∀ r (hr : r < k), rowSqQ R r hr ≤ (1 + (k : ℚ)) * (alpha ^ (k - 1) * M_init)) := by
  have ha1 : 1 ≤ alpha := inv.halpha_ge
  have ha0 : 0 ≤ alpha := by linarith
  have hlast := gsSqQ_last_le_of_sameRowLat hk hdet0 hlat hrows0
  have h1 : ∀ r (hr : r < k), gsSqQ R r hr ≤ alpha ^ (k - 1 - r) * M_init := fun r hr => by
    have hrat := fp_gsSqQ_ratio inv (l := r) (j := k - 1) (by omega) (by omega)
    exact hrat.trans (mul_le_mul_of_nonneg_left hlast (pow_nonneg ha0 _))
  have h2 : ∀ r (hr : r < k), gsSqQ R r hr ≤ alpha ^ (k - 1) * M_init := fun r hr => by
    have hp : alpha ^ (k - 1 - r) ≤ alpha ^ (k - 1) := pow_le_pow_right₀ ha1 (by omega)
    exact (h1 r hr).trans (mul_le_mul_of_nonneg_right hp hM_nn)
  refine ⟨h1, h2, fun r hr => ?_⟩
  rw [rowSqQ_eq_gsSqQ_add_sum R inv.hdet hr]
  have hsum : ∑ l : Fin r, gsMuQ R r l.val hr (by omega) ^ 2 * gsSqQ R l.val (by omega) ≤
      (r : ℚ) * (alpha ^ (k - 1) * M_init) := by
    calc ∑ l : Fin r, gsMuQ R r l.val hr (by omega) ^ 2 * gsSqQ R l.val (by omega)
        ≤ ∑ _l : Fin r, (1 : ℚ) * (alpha ^ (k - 1) * M_init) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hmu := inv.hmu r l.val hr l.isLt
          have hmu2 : gsMuQ R r l.val hr (by omega) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (gsMuQ R r l.val hr (by omega))]
          have hgs_nn : 0 ≤ gsSqQ R l.val (by omega) := (bStar_props R inv.hdet l.val (by omega)).2.1.le
          exact mul_le_mul hmu2 (h2 l.val (by omega)) hgs_nn (by norm_num)
      _ = (r : ℚ) * (alpha ^ (k - 1) * M_init) := by simp
  have hr_le : (r : ℚ) ≤ (k : ℚ) := by exact_mod_cast hr.le
  have hM2_nn : 0 ≤ alpha ^ (k - 1) * M_init := mul_nonneg (pow_nonneg ha0 _) hM_nn
  nlinarith [h2 r hr]

/-- Zero-logarithm prefix Gram-determinant bound: for any `alpha`-LLL basis `R` of `L(B0)` with
`alpha ^ (k - 1) ≤ M_init` and `rowSqQ B0 r ≤ M_init`, EVERY prefix Gram determinant satisfies
`(bD (gramMat R) m : ℚ) ≤ M_init ^ k`! -/
private theorem finset_prod_le_prod_q' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a t)).trans (h1 a (Finset.mem_insert_self a t)))

private theorem sameRowLat_trans' {k : Nat} {A B C : Fin k → Fin k → Int}
    (hAB : SameRowLat A B) (hBC : SameRowLat B C) : SameRowLat A C := by
  have step : ∀ {X Y Z : Fin k → Fin k → Int}, (∀ i, InRowLat X (Y i)) → (∀ i, InRowLat Y (Z i)) →
      ∀ i, InRowLat X (Z i) := by
    intro X Y Z hXY hYZ i
    choose U hU using hXY
    obtain ⟨v, hv⟩ := hYZ i
    refine ⟨fun l => ∑ j, v j * U j l, fun r => ?_⟩
    rw [hv r]
    calc ∑ j, v j * Y j r
        = ∑ j, v j * ∑ l, U j l * X l r := Finset.sum_congr rfl fun j _ => by rw [hU j r]
      _ = ∑ j, ∑ l, v j * (U j l * X l r) := Finset.sum_congr rfl fun j _ => Finset.mul_sum ..
      _ = ∑ l, ∑ j, v j * (U j l * X l r) := Finset.sum_comm
      _ = ∑ l, (∑ j, v j * U j l) * X l r := Finset.sum_congr rfl fun l _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  exact ⟨step hAB.1 hBC.1, step hBC.2 hAB.2⟩

theorem bD_le_pow_init_of_lll {k : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {P : Nat} {alpha M_init : ℚ}
    (hk : 0 < k) (hdet0 : (Matrix.of B0).det ≠ 0) (hlat : SameRowLat R B0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ M_init)
    (hM_ge1 : 1 ≤ M_init) (ha_leM : alpha ^ (k - 1) ≤ M_init)
    (inv : FPCholeskyInv R MU D k P alpha) :
    ∀ m ≤ k, (bD (gramMat R) m : ℚ) ≤ M_init ^ k := by
  have hM_pos : 0 < M_init := lt_of_lt_of_le zero_lt_one hM_ge1
  have ha1 : 1 ≤ alpha := inv.halpha_ge
  have ha0 : 0 ≤ alpha := by linarith
  have hdetR := inv.hdet
  have hbD_k_eq : bD (gramMat R) k = bD (gramMat B0) k := by
    have hR : bD (gramMat R) k = (Matrix.of R).det ^ 2 := by
      have h1 : bD (gramMat R) k = (Matrix.of R * (Matrix.of R)ᵀ).det := by
        unfold bD gramMat; rw [dite_eq_left le_rfl]
        refine congrArg Matrix.det ?_; ext i j; rfl
      rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
    have hB : bD (gramMat B0) k = (Matrix.of B0).det ^ 2 := by
      have h1 : bD (gramMat B0) k = (Matrix.of B0 * (Matrix.of B0)ᵀ).det := by
        unfold bD gramMat; rw [dite_eq_left le_rfl]
        refine congrArg Matrix.det ?_; ext i j; rfl
      rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [hR, hB, det_sq_eq_of_sameRowLat hlat]
  have hbD_k_le : (bD (gramMat R) k : ℚ) ≤ M_init ^ k := by
    rw [hbD_k_eq, bD_eq_prod_gsSqQ B0 hdet0 le_rfl]
    calc ∏ j : Fin k, gsSqQ B0 j.val j.isLt
        ≤ ∏ _j : Fin k, M_init := by
          refine finset_prod_le_prod_q' Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val j.isLt).2.1.le) (fun j _ => ?_)
          have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 j.isLt
          have hsum : 0 ≤ ∑ l : Fin j.val, gsMuQ B0 j.val l.val j.isLt (by omega) ^ 2 * gsSqQ B0 l.val (by omega) :=
            Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
          exact (by linarith : gsSqQ B0 j.val j.isLt ≤ rowSqQ B0 j.val j.isLt).trans (hrows0 j.val j.isLt)
      _ = M_init ^ k := by simp
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [show bD (gramMat R) 0 = 1 by unfold bD; simp]
    exact one_le_pow₀ hM_ge1
  · have hbDm_pos : (0 : ℚ) < (bD (gramMat R) m : ℚ) := by exact_mod_cast bD_gram_pos R hdetR hm
    -- For every `i < m` and `j ∈ Ico m k`, `gsSqQ R i ≤ alpha^(k - 1) * gsSqQ R j ≤ M_init * gsSqQ R j`.
    have hpair : ∀ i (hi : i < m) j (hj : j < k), m ≤ j →
        gsSqQ R i (by omega) ≤ M_init * gsSqQ R j hj := fun i hi j hj hmj => by
      have h1 := fp_gsSqQ_ratio inv (l := i) (j := j) (by omega) hj
      have h2 : alpha ^ (j - i) ≤ alpha ^ (k - 1) := pow_le_pow_right₀ ha1 (by omega)
      exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans ha_leM) (bStar_props R hdetR j hj).2.1.le)
    let P_lo : ℚ := ∏ i ∈ Finset.range m, if hi : i < k then gsSqQ R i hi else 1
    let P_hi : ℚ := ∏ j ∈ Finset.Ico m k, if hj : j < k then gsSqQ R j hj else 1
    have hPlo_eq : P_lo = (bD (gramMat R) m : ℚ) := by
      rw [bD_eq_prod_gsSqQ R hdetR hm]
      dsimp only [P_lo]
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ => dite_eq_left (by omega)
    have hPfull : P_lo * P_hi = (bD (gramMat R) k : ℚ) := by
      rw [bD_eq_prod_gsSqQ R hdetR le_rfl]
      dsimp only [P_lo, P_hi]
      rw [Finset.prod_range_mul_prod_Ico (fun j => if hj : j < k then gsSqQ R j hj else 1) hm,
          ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ => dite_eq_left i.isLt
    have hPlo_nn : 0 ≤ P_lo := hPlo_eq ▸ hbDm_pos.le
    have hPhi_nn : 0 ≤ P_hi := Finset.prod_nonneg fun j hj => by
      have hjk := (Finset.mem_Ico.mp hj).2
      rw [dite_eq_left hjk]; exact (bStar_props R hdetR j hjk).2.1.le
    -- Multiply `hpair` over all `(i, j) ∈ range m × Ico m k`:
    have hcross : P_lo ^ (k - m) ≤ M_init ^ (m * (k - m)) * P_hi ^ m := by
      have h1 : ∀ j ∈ Finset.Ico m k,
          P_lo ≤ (M_init * (if hj : j < k then gsSqQ R j hj else 1)) ^ m := fun j hj => by
        have hjm := (Finset.mem_Ico.mp hj).1
        have hjk := (Finset.mem_Ico.mp hj).2
        dsimp only [P_lo]
        calc ∏ i ∈ Finset.range m, (if hi : i < k then gsSqQ R i hi else 1)
            ≤ ∏ _i ∈ Finset.range m, (M_init * (if hj' : j < k then gsSqQ R j hj' else 1)) := by
              refine finset_prod_le_prod_q' (Finset.range m) _ _ (fun i hi => by
                rw [dite_eq_left (by have := Finset.mem_range.mp hi; omega)]
                exact (bStar_props R hdetR i (by have := Finset.mem_range.mp hi; omega)).2.1.le) (fun i hi => ?_)
              have him := Finset.mem_range.mp hi
              rw [dite_eq_left (by omega), dite_eq_left hjk]
              exact hpair i him j hjk hjm
          _ = (M_init * (if hj' : j < k then gsSqQ R j hj' else 1)) ^ m := by simp
      have h2 := finset_prod_le_prod_q' (Finset.Ico m k) _ _ (fun _ _ => hPlo_nn) h1
      rw [Finset.prod_const, Nat.card_Ico] at h2
      have h3 : ∏ j ∈ Finset.Ico m k, (M_init * (if hj : j < k then gsSqQ R j hj else 1)) ^ m =
          M_init ^ (m * (k - m)) * P_hi ^ m := by
        rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
            mul_pow, ← pow_mul, Nat.mul_comm (k - m) m]
      exact h2.trans_eq h3
    have hpow_k : (bD (gramMat R) m : ℚ) ^ k ≤ (M_init ^ k) ^ k := by
      have hsplit : (bD (gramMat R) m : ℚ) ^ k = P_lo ^ m * P_lo ^ (k - m) := by
        rw [hPlo_eq, ← pow_add, Nat.add_sub_of_le hm]
      rw [hsplit]
      calc P_lo ^ m * P_lo ^ (k - m)
          ≤ P_lo ^ m * (M_init ^ (m * (k - m)) * P_hi ^ m) := mul_le_mul_of_nonneg_left hcross (pow_nonneg hPlo_nn _)
        _ = M_init ^ (m * (k - m)) * (P_lo * P_hi) ^ m := by rw [mul_pow]; ring
        _ = M_init ^ (m * (k - m)) * (bD (gramMat R) k : ℚ) ^ m := by rw [hPfull]
        _ ≤ M_init ^ (m * (k - m)) * (M_init ^ k) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by exact_mod_cast (bD_gram_pos R hdetR le_rfl).le) hbD_k_le m)
              (pow_nonneg hM_pos.le _)
        _ = M_init ^ (m * (k - m) + k * m) := by rw [← pow_mul, ← pow_add]
        _ ≤ M_init ^ (k * k) := pow_le_pow_right₀ hM_ge1 (by
            have h1 : m * (k - m) ≤ k * (k - m) := Nat.mul_le_mul_right _ hm
            have h2 : k * (k - m) + k * m = k * k := by rw [← Nat.mul_add, Nat.sub_add_cancel hm]
            omega)
        _ = (M_init ^ k) ^ k := by rw [← pow_mul]
    exact le_of_pow_le_pow_left₀ (by omega) (pow_nonneg hM_pos.le _) hpow_k

-- =====================================================================
-- 1b. Global `[0, k)` Sublattice-Volume Fuel Bound (`bD_rel_bound_of_lll`)
-- =====================================================================

private def gramQ {n k : Nat} (A : Fin n → Fin k → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => ∑ c : Fin k, A i c * A j c

private theorem gramQ_eq_mul_transpose {n k : Nat} (A : Fin n → Fin k → ℚ) :
    gramQ A = Matrix.of A * (Matrix.of A)ᵀ := by
  ext i j; simp [gramQ, Matrix.mul_apply]

private theorem gramQ_det_mul_left {n k : Nat} (E : Matrix (Fin n) (Fin n) ℚ) (A : Fin n → Fin k → ℚ) :
    (gramQ (fun i c => ∑ j : Fin n, E i j * A j c)).det = E.det ^ 2 * (gramQ A).det := by
  have hB : Matrix.of (fun i c => ∑ j : Fin n, E i j * A j c) = E * Matrix.of A := by
    ext i c; simp [Matrix.mul_apply]
  rw [gramQ_eq_mul_transpose, hB, Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc E (Matrix.of A), ← gramQ_eq_mul_transpose,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

private theorem gramQ_det_nonneg : ∀ {n k : Nat} (A : Fin n → Fin k → ℚ), 0 ≤ (gramQ A).det
  | 0, _, _ => by simp [gramQ]
  | m + 1, k, A => by
    let d0 : ℚ := ∑ c : Fin k, A 0 c * A 0 c
    have hd0_nn : 0 ≤ d0 := Finset.sum_nonneg fun c _ => mul_self_nonneg (A 0 c)
    by_cases hd0 : d0 = 0
    · have hA0 : ∀ c : Fin k, A 0 c = 0 := fun c => by
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (A 0 j))).mp hd0 c (Finset.mem_univ c)
        exact mul_self_eq_zero.mp h
      have hrow0 : ∀ j : Fin (m + 1), gramQ A 0 j = 0 := fun j => by
        simp [gramQ, hA0]
      rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow0]
    · have hd0_pos : 0 < d0 := lt_of_le_of_ne hd0_nn (Ne.symm hd0)
      let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
        Matrix.of fun i j => if i = j then 1 else if j = 0 then -(∑ c : Fin k, A i c * A 0 c) / d0 else 0
      have hET_ut : Eᵀ.BlockTriangular id := by
        intro i j hij
        simp only [Matrix.transpose_apply, E, Matrix.of_apply, id_eq] at hij ⊢
        have hne : j ≠ i := ne_of_lt hij
        have hi0 : i ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero j.val hij
        simp [hne, hi0]
      have hE_det : E.det = 1 := by
        rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hET_ut]
        exact Finset.prod_eq_one fun i _ => by simp [E]
      let B : Fin (m + 1) → Fin k → ℚ := fun i c => ∑ j : Fin (m + 1), E i j * A j c
      have hB0 : ∀ c : Fin k, B 0 c = A 0 c := fun c => by
        dsimp only [B]
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [E]
        · intro j _ hj; simp [E, hj, Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hBsucc : ∀ (t : Fin m) (c : Fin k),
          B t.succ c = A t.succ c - ((∑ c' : Fin k, A t.succ c' * A 0 c') / d0) * A 0 c := fun t c => by
        dsimp only [B]
        rw [Fin.sum_univ_succ, Finset.sum_eq_single t]
        · simp only [E, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]; ring
        · intro j _ hjt
          have hne : t.succ ≠ j.succ := fun h => hjt (Fin.succ_inj.mp h).symm
          simp [E, hne, Fin.succ_ne_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have horth : ∀ t : Fin m, gramQ B 0 t.succ = 0 := fun t => by
        simp only [gramQ, Matrix.of_apply, hB0, hBsucc]
        have h1 : ∑ c : Fin k, A 0 c * (A t.succ c - ((∑ c' : Fin k, A t.succ c' * A 0 c') / d0) * A 0 c) =
            (∑ c : Fin k, A t.succ c * A 0 c) - ((∑ c' : Fin k, A t.succ c' * A 0 c') / d0) * d0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun c _ => mul_comm _ _
          · dsimp only [d0]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [h1, div_mul_cancel₀ _ hd0_pos.ne', sub_self]
      have hG00 : gramQ B 0 0 = d0 := by simp [gramQ, hB0, d0]
      have hdetB : (gramQ B).det = d0 * (gramQ (fun t : Fin m => B t.succ)).det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have hsum0 : ∑ j : Fin m, (-1 : ℚ) ^ (j.succ : Nat) * gramQ B 0 j.succ *
            ((gramQ B).submatrix Fin.succ j.succ.succAbove).det = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [horth j]; ring
        rw [hsum0, add_zero, hG00]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
        rfl
      have hdet_eq : (gramQ B).det = (gramQ A).det := by
        rw [gramQ_det_mul_left E A, hE_det]; ring
      rw [← hdet_eq, hdetB]
      exact mul_nonneg hd0_pos.le (gramQ_det_nonneg (fun t : Fin m => B t.succ))

private theorem gramQ_det_pos_of_succ_pos {m k : Nat} (A : Fin (m + 1) → Fin k → ℚ)
    (hpos : 0 < (gramQ A).det) :
    0 < (gramQ (fun i : Fin m => A i.castSucc)).det := by
  let A0 : Fin m → Fin k → ℚ := fun i => A i.castSucc
  have hnn : 0 ≤ (gramQ A0).det := gramQ_det_nonneg A0
  refine lt_of_le_of_ne hnn fun heq => ?_
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heq.symm
  have hsq_sum : ∑ c : Fin k, (∑ i : Fin m, v i * A0 i c) ^ 2 = 0 := by
    have heq1 : ∑ c : Fin k, (∑ i : Fin m, v i * A0 i c) ^ 2 =
        ∑ i : Fin m, v i * ((gramQ A0).mulVec v i) := by
      simp only [sq, Matrix.mulVec, dotProduct, gramQ, Matrix.of_apply]
      calc ∑ c : Fin k, (∑ i : Fin m, v i * A0 i c) * (∑ j : Fin m, v j * A0 j c)
          = ∑ c : Fin k, ∑ i : Fin m, ∑ j : Fin m, v i * (A0 i c * A0 j c) * v j := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin m, ∑ c : Fin k, ∑ j : Fin m, v i * (A0 i c * A0 j c) * v j := Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin m, ∑ c : Fin k, v i * (A0 i c * A0 j c) * v j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin m, v i * ∑ j : Fin m, (∑ c : Fin k, A0 i c * A0 j c) * v j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [heq1]; exact Finset.sum_eq_zero fun i _ => by rw [congrFun hMv i, Pi.zero_apply, mul_zero]
  have hlin : ∀ c : Fin k, ∑ i : Fin m, v i * A0 i c = 0 := fun c => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => sq_nonneg _)).mp hsq_sum c (Finset.mem_univ c)
    exact sq_eq_zero_iff.mp h
  let v' : Fin (m + 1) → ℚ := Fin.snoc v 0
  have hv'_ne : v' ≠ 0 := fun h0 => hv_ne (funext fun i => by
    have := congrFun h0 i.castSucc; simpa [v'] using this)
  have hMv' : (gramQ A).mulVec v' = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, gramQ, Matrix.of_apply, Pi.zero_apply]
    have hswap : ∑ j : Fin (m + 1), (∑ c : Fin k, A i c * A j c) * v' j =
        ∑ c : Fin k, A i c * ∑ j : Fin (m + 1), v' j * A j c := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hswap]
    refine Finset.sum_eq_zero fun c _ => ?_
    have h0 : ∑ j : Fin (m + 1), v' j * A j c = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [v', Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
      exact hlin c
    rw [h0, mul_zero]
  have hdet0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v', hv'_ne, hMv'⟩
  linarith

private theorem det_update_last_diag {m : Nat} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (α : ℚ) :
    (Matrix.of fun i j => G i j + if i = Fin.last m ∧ j = Fin.last m then α else 0).det =
      G.det + α * (G.submatrix Fin.castSucc Fin.castSucc).det := by
  let eLast : Fin (m + 1) → ℚ := fun j => if j = Fin.last m then α else 0
  have hmat : (Matrix.of fun i j => G i j + if i = Fin.last m ∧ j = Fin.last m then α else 0) =
      G.updateRow (Fin.last m) (G (Fin.last m) + eLast) := by
    ext i j
    by_cases hi : i = Fin.last m
    · subst hi; simp [Matrix.updateRow_self, eLast]
    · simp [Matrix.updateRow_ne hi, hi]
  rw [hmat, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  congr 1
  rw [Matrix.det_succ_row _ (Fin.last m), Finset.sum_eq_single (Fin.last m)]
  · have hsign : (-1 : ℚ) ^ ((Fin.last m : Nat) + (Fin.last m : Nat)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hsub : (G.updateRow (Fin.last m) eLast).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        G.submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i)]
    simp only [Matrix.updateRow_self, eLast, ↓reduceIte, hsign, one_mul, hsub]
  · intro j _ hj; simp [Matrix.updateRow_self, eLast, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private def gramRowsI {m k : Nat} (M : Fin m → Fin k → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => ∑ c : Fin k, M i c * M j c

private theorem gramRowsI_cast_eq_gramQ {m k : Nat} (M : Fin m → Fin k → ℤ) :
    ((gramRowsI M).det : ℚ) = (gramQ (fun i c => (M i c : ℚ))).det := by
  change (Int.castRingHom ℚ) (gramRowsI M).det = (gramQ (fun i c => (M i c : ℚ))).det
  rw [RingHom.map_det]
  congr 1; ext i j; simp [gramRowsI, gramQ]

private theorem elim_col_p {m k : Nat} (R_init : Fin k → Fin k → ℤ) (p : Fin k) :
    ∀ (S : Nat) (M : Fin (m + 1) → Fin k → ℤ) (U : Fin (m + 1) → Fin k → ℤ),
      (∑ i : Fin (m + 1), (U i p).natAbs) = S →
      0 < S →
      (∀ i c, M i c = ∑ j : Fin k, U i j * R_init j c) →
      (∀ i (j : Fin k), p.val < j.val → U i j = 0) →
      ∃ (M' : Fin (m + 1) → Fin k → ℤ) (U' : Fin (m + 1) → Fin k → ℤ),
        (gramRowsI M').det = (gramRowsI M).det ∧
        (∀ i c, M' i c = ∑ j : Fin k, U' i j * R_init j c) ∧
        (∀ i (j : Fin k), p.val < j.val → U' i j = 0) ∧
        U' (Fin.last m) p ≠ 0 ∧
        (∀ i : Fin m, U' i.castSucc p = 0) := by
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro M U hS hSpos hMU hhi
    by_cases htwo : ∃ i j : Fin (m + 1), i ≠ j ∧ U i p ≠ 0 ∧ U j p ≠ 0
    · obtain ⟨i0, j0, hne0, hi0, hj0⟩ := htwo
      have ⟨i, j, hij, hi_nz, hj_nz, hle⟩ :
          ∃ i j : Fin (m + 1), i ≠ j ∧ U i p ≠ 0 ∧ U j p ≠ 0 ∧ (U i p).natAbs ≤ (U j p).natAbs := by
        by_cases h : (U i0 p).natAbs ≤ (U j0 p).natAbs
        · exact ⟨i0, j0, hne0, hi0, hj0, h⟩
        · exact ⟨j0, i0, hne0.symm, hj0, hi0, by omega⟩
      let sgn : ℤ := if 0 < U i p * U j p then -1 else 1
      let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).updateRow j
          ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) j + sgn • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i)
      have hE_det : E.det = 1 := by
        dsimp only [E]
        rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_one,
            Matrix.det_updateRow_smul,
            Matrix.det_zero_of_row_eq hij.symm (by simp [Matrix.updateRow_self, Matrix.updateRow_ne hij])]
        ring
      let U1 : Fin (m + 1) → Fin k → ℤ := fun a col => if a = j then U j col + sgn * U i col else U a col
      let M1 : Fin (m + 1) → Fin k → ℤ := fun a c => if a = j then M j c + sgn * M i c else M a c
      have hM1_eq : Matrix.of M1 = E * Matrix.of M := by
        ext a c
        simp only [M1, E, Matrix.mul_apply, Matrix.of_apply]
        by_cases haj : a = j
        · subst haj
          simp only [↓reduceIte, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_assoc]
          rw [Finset.sum_ite_eq, ← Finset.mul_sum, Finset.sum_ite_eq]; simp
        · simp only [haj, ↓reduceIte, Matrix.updateRow_ne haj, Matrix.one_apply, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_eq]; simp
      have hdet1 : (gramRowsI M1).det = (gramRowsI M).det := by
        have hG1 : gramRowsI M1 = E * gramRowsI M * Eᵀ := by
          have h1 : gramRowsI M1 = Matrix.of M1 * (Matrix.of M1)ᵀ := by ext a b; simp [gramRowsI, Matrix.mul_apply]
          have h2 : gramRowsI M = Matrix.of M * (Matrix.of M)ᵀ := by ext a b; simp [gramRowsI, Matrix.mul_apply]
          rw [h1, hM1_eq, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc E (Matrix.of M), ← h2]
        rw [hG1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE_det]; ring
      have hdec : (U1 j p).natAbs < (U j p).natAbs := by
        simp only [U1, ↓reduceIte, sgn]
        have hi_pos_abs : 0 < (U i p).natAbs := Int.natAbs_pos.mpr hi_nz
        split_ifs with hmul
        · have hsame : (0 < U i p ∧ 0 < U j p) ∨ (U i p < 0 ∧ U j p < 0) := by
            rcases lt_or_gt_of_ne hi_nz with h1 | h1 <;> rcases lt_or_gt_of_ne hj_nz with h2 | h2
            · exact Or.inr ⟨h1, h2⟩
            · nlinarith
            · nlinarith
            · exact Or.inl ⟨h1, h2⟩
          rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · have hopp : (0 < U i p ∧ U j p < 0) ∨ (U i p < 0 ∧ 0 < U j p) := by
            rcases lt_or_gt_of_ne hi_nz with h1 | h1 <;> rcases lt_or_gt_of_ne hj_nz with h2 | h2
            · nlinarith
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · nlinarith
          rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hS1_lt : ∑ a : Fin (m + 1), (U1 a p).natAbs < S := by
        rw [← hS]
        refine Finset.sum_lt_sum (fun a _ => ?_) ⟨j, Finset.mem_univ j, hdec⟩
        by_cases haj : a = j
        · subst haj; exact hdec.le
        · simp [U1, haj]
      have hS1_pos : 0 < ∑ a : Fin (m + 1), (U1 a p).natAbs := by
        have h1 : 0 < (U1 i p).natAbs := by simp [U1, hij, Int.natAbs_pos.mpr hi_nz]
        have h2 := Finset.single_le_sum (f := fun a : Fin (m + 1) => (U1 a p).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hMU1 : ∀ a c, M1 a c = ∑ col : Fin k, U1 a col * R_init col c := fun a c => by
        dsimp only [M1, U1]; split_ifs
        · rw [hMU j c, hMU i c, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun col _ => by ring
        · exact hMU a c
      have hhi1 : ∀ a (col : Fin k), p.val < col.val → U1 a col = 0 := fun a col hcol => by
        dsimp only [U1]; split_ifs
        · rw [hhi j col hcol, hhi i col hcol]; ring
        · exact hhi a col hcol
      obtain ⟨M', U', hd', hMU', hhi', hlast', hzero'⟩ := ih _ hS1_lt M1 U1 rfl hS1_pos hMU1 hhi1
      exact ⟨M', U', hd'.trans hdet1, hMU', hhi', hlast', hzero'⟩
    · push_neg at htwo
      have hex : ∃ i0 : Fin (m + 1), U i0 p ≠ 0 := by
        by_contra hall; push_neg at hall
        have h0 : ∑ i : Fin (m + 1), (U i p).natAbs = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
        omega
      obtain ⟨i0, hi0⟩ := hex
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i0 (Fin.last m)
      let M' : Fin (m + 1) → Fin k → ℤ := fun a => M (σ a)
      let U' : Fin (m + 1) → Fin k → ℤ := fun a => U (σ a)
      have hdet' : (gramRowsI M').det = (gramRowsI M).det := by
        have hsub : gramRowsI M' = (gramRowsI M).submatrix σ σ := by ext a b; rfl
        rw [hsub, Matrix.det_submatrix_equiv_self σ]
      refine ⟨M', U', hdet', fun a c => hMU (σ a) c, fun a col hcol => hhi (σ a) col hcol, ?_, fun i => ?_⟩
      · simp [U', σ, hi0]
      · have hne : σ i.castSucc ≠ i0 := fun heq => by
          have := σ.injective (heq.trans (by simp [σ] : i0 = σ (Fin.last m)))
          exact Fin.castSucc_ne_last i this
        exact htwo i0 (σ i.castSucc) hne.symm hi0

private theorem gsDot_row_bStar_eq_zero {k : Nat} {R_init : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R_init).det ≠ 0) {p j : Nat} (hp : p < k) (hjp : j < p) :
    gsDot (fun c => (R_init ⟨j, by omega⟩ c : ℚ)) (bStar R_init p hp) = 0 := by
  have hdecomp : (fun c => (R_init ⟨j, by omega⟩ c : ℚ)) = fun c =>
      bStar R_init j (by omega) c +
      ∑ l : Fin j, gsMuQ R_init j l.val (by omega) (by omega) * bStar R_init l.val (by omega) c := by
    funext c
    conv_lhs => rw [show (R_init ⟨j, by omega⟩ c : ℚ) = bStar R_init j (by omega) c +
      ∑ l : Fin j, (gsDot (fun r => (R_init ⟨j, by omega⟩ r : ℚ)) (bStar R_init l.val (by omega)) /
        gsDot (bStar R_init l.val (by omega)) (bStar R_init l.val (by omega))) * bStar R_init l.val (by omega) c
      by rw [bStar]; ring]
    rfl
  rw [hdecomp]; unfold gsDot
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have h1 : ∑ c : Fin k, bStar R_init j (by omega) c * bStar R_init p hp c = 0 := by
    rw [show (∑ c : Fin k, bStar R_init j (by omega) c * bStar R_init p hp c) =
          gsDot (bStar R_init p hp) (bStar R_init j (by omega)) by
            unfold gsDot; exact Finset.sum_congr rfl fun c _ => mul_comm _ _]
    exact (bStar_props R_init hdet p hp).1 j hjp
  have h2 : ∑ c : Fin k, ∑ l : Fin j,
      gsMuQ R_init j l.val (by omega) (by omega) * bStar R_init l.val (by omega) c * bStar R_init p hp c = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hfac : ∑ c : Fin k, gsMuQ R_init j l.val (by omega) (by omega) *
        bStar R_init l.val (by omega) c * bStar R_init p hp c =
        gsMuQ R_init j l.val (by omega) (by omega) * gsDot (bStar R_init p hp) (bStar R_init l.val (by omega)) := by
      unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hfac, (bStar_props R_init hdet p hp).1 l.val (by omega), mul_zero]
  rw [h1, h2, add_zero]

private theorem gramRowsI_det_ge_prod {k : Nat} (R_init : Fin k → Fin k → ℤ)
    (hdet0 : (Matrix.of R_init).det ≠ 0) :
    ∀ (m N : Nat) (hNk : N ≤ k) (M : Fin m → Fin k → ℤ) (U : Fin m → Fin k → ℤ),
      (∀ i c, M i c = ∑ j : Fin k, U i j * R_init j c) →
      (∀ i (j : Fin k), N ≤ j.val → U i j = 0) →
      0 < (gramRowsI M).det →
      ∃ r : Fin m → Fin N,
        (∀ a b : Fin m, a < b → (r a).val < (r b).val) ∧
        ∏ t : Fin m, gsSqQ R_init (r t).val (by omega) ≤ ((gramRowsI M).det : ℚ) := by
  intro m
  induction m with
  | zero =>
    intro N _ M _ _ _ _
    exact ⟨Fin.elim0, fun a => Fin.elim0 a, by simp [gramRowsI]⟩
  | succ m ih =>
    intro N hNk M U hMU hhi hpos
    let S := (Finset.range N).filter (fun col => ∃ i : Fin (m + 1), ∃ hc : col < k, U i ⟨col, hc⟩ ≠ 0)
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hU0 : ∀ i (j : Fin k), U i j = 0 := fun i j => by
        by_cases hj : j.val < N
        · by_contra hne
          have hmem : j.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, i, j.isLt, hne⟩
          rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
        · exact hhi i j (by omega)
      have hrow0 : ∀ j : Fin (m + 1), gramRowsI M 0 j = 0 := fun j => by
        simp [gramRowsI, hMU, hU0]
      rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow0] at hpos
      omega
    set pVal := S.max' hSne
    have hp_mem : pVal ∈ S := Finset.max'_mem S hSne
    have hpN : pVal < N := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
    have hpk : pVal < k := by omega
    let p : Fin k := ⟨pVal, hpk⟩
    have hhi_p : ∀ i (j : Fin k), p.val < j.val → U i j = 0 := fun i j hjp => by
      by_cases hjN : j.val < N
      · by_contra hne
        have hle := Finset.le_max' S j.val (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, i, j.isLt, hne⟩)
        dsimp only [p] at hjp; omega
      · exact hhi i j (by omega)
    have hSpos : 0 < ∑ i : Fin (m + 1), (U i p).natAbs := by
      obtain ⟨i0, _, hi0⟩ := (Finset.mem_filter.mp hp_mem).2
      have h1 : 0 < (U i0 p).natAbs := Int.natAbs_pos.mpr hi0
      have h2 := Finset.single_le_sum (f := fun i : Fin (m + 1) => (U i p).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      omega
    obtain ⟨M', U', hdet', hMU', hhi', hlast_nz, hprev_p0⟩ := elim_col_p R_init p _ M U rfl hSpos hMU hhi_p
    let M_prev : Fin m → Fin k → ℤ := fun i => M' i.castSucc
    let U_prev : Fin m → Fin k → ℤ := fun i => U' i.castSucc
    have hpos' : 0 < ((gramRowsI M').det : ℚ) := by rw [hdet']; exact_mod_cast hpos
    rw [gramRowsI_cast_eq_gramQ] at hpos'
    have hprev_posQ : 0 < (gramQ (fun i c => (M_prev i c : ℚ))).det := gramQ_det_pos_of_succ_pos _ hpos'
    have hprev_posI : 0 < (gramRowsI M_prev).det := by
      have : (0 : ℚ) < ((gramRowsI M_prev).det : ℚ) := by rw [gramRowsI_cast_eq_gramQ]; exact hprev_posQ
      exact_mod_cast this
    have hprev_hi : ∀ i (j : Fin k), pVal ≤ j.val → U_prev i j = 0 := fun i j hjp => by
      rcases Nat.eq_or_lt_of_le hjp with heq | hlt
      · have hj : j = p := Fin.ext heq.symm
        rw [hj]; exact hprev_p0 i
      · exact hhi' i.castSucc j hlt
    let u_p : ℚ := (U' (Fin.last m) p : ℚ)
    let w : Fin k → ℚ := fun c =>
      (∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val < pVal), (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ)) +
      u_p * (∑ l : Fin pVal, gsMuQ R_init pVal l.val hpk (by omega) * bStar R_init l.val (by omega) c)
    have hlast_decomp : ∀ c : Fin k, (M' (Fin.last m) c : ℚ) = w c + u_p * bStar R_init pVal hpk c := fun c => by
      have h1 : (M' (Fin.last m) c : ℚ) = ∑ j : Fin k, (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ) := by
        have := hMU' (Fin.last m) c; exact_mod_cast this
      rw [h1]
      have hsplit : ∑ j : Fin k, (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ) =
          (∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val < pVal), (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ)) +
          u_p * (R_init p c : ℚ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (fun j => j.val < pVal)]
        congr 1
        rw [Finset.sum_eq_single p]
        · intro j hj hne
          have hge : pVal ≤ j.val := by have := (Finset.mem_filter.mp hj).2; omega
          have hgt : p.val < j.val := by
            have : j.val ≠ pVal := fun h => hne (Fin.ext h)
            dsimp only [p]; omega
          rw [hhi' (Fin.last m) j hgt]; simp
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by dsimp only [p]; omega⟩) h
      have hbStar_eq : (R_init p c : ℚ) = bStar R_init pVal hpk c +
          ∑ l : Fin pVal, gsMuQ R_init pVal l.val hpk (by omega) * bStar R_init l.val (by omega) c := by
        dsimp only [p]
        conv_lhs => rw [show (R_init ⟨pVal, hpk⟩ c : ℚ) = bStar R_init pVal hpk c +
          ∑ l : Fin pVal, (gsDot (fun r => (R_init ⟨pVal, hpk⟩ r : ℚ)) (bStar R_init l.val (by omega)) /
            gsDot (bStar R_init l.val (by omega)) (bStar R_init l.val (by omega))) * bStar R_init l.val (by omega) c
          by rw [bStar]; ring]
        rfl
      rw [hsplit, hbStar_eq]; dsimp only [w]; ring
    have hw_orth : gsDot w (bStar R_init pVal hpk) = 0 := by
      unfold gsDot; dsimp only [w]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : ∑ c : Fin k, (∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val < pVal),
          (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ)) * bStar R_init pVal hpk c = 0 := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjp : j.val < pVal := (Finset.mem_filter.mp hj).2
        have hfac : ∑ c : Fin k, (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ) * bStar R_init pVal hpk c =
            (U' (Fin.last m) j : ℚ) * gsDot (fun c => (R_init j c : ℚ)) (bStar R_init pVal hpk) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hfac, gsDot_row_bStar_eq_zero hdet0 hpk hjp, mul_zero]
      have h2 : ∑ c : Fin k, u_p * (∑ l : Fin pVal, gsMuQ R_init pVal l.val hpk (by omega) * bStar R_init l.val (by omega) c) *
          bStar R_init pVal hpk c = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun l _ => ?_
        have hfac : ∑ c : Fin k, gsMuQ R_init pVal l.val hpk (by omega) * bStar R_init l.val (by omega) c * bStar R_init pVal hpk c =
            gsMuQ R_init pVal l.val hpk (by omega) * gsDot (bStar R_init pVal hpk) (bStar R_init l.val (by omega)) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hfac, (bStar_props R_init hdet0 pVal hpk).1 l.val l.isLt, mul_zero]
      rw [h1, h2, add_zero]
    have hprev_orth : ∀ i : Fin m, gsDot (fun c => (M_prev i c : ℚ)) (bStar R_init pVal hpk) = 0 := fun i => by
      unfold gsDot
      have hrow : ∀ c : Fin k, (M_prev i c : ℚ) = ∑ j : Fin k, (U_prev i j : ℚ) * (R_init j c : ℚ) := fun c => by
        have := hMU' i.castSucc c; exact_mod_cast this
      simp_rw [hrow, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjp : j.val < pVal
      · have hfac : ∑ c : Fin k, (U_prev i j : ℚ) * (R_init j c : ℚ) * bStar R_init pVal hpk c =
            (U_prev i j : ℚ) * gsDot (fun c => (R_init j c : ℚ)) (bStar R_init pVal hpk) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hfac, gsDot_row_bStar_eq_zero hdet0 hpk hjp, mul_zero]
      · rw [hprev_hi i j (by omega)]; simp
    let A_w : Fin (m + 1) → Fin k → ℚ := Fin.snoc (fun i : Fin m => fun c => (M_prev i c : ℚ)) w
    have hG_eq : gramQ (fun i c => (M' i c : ℚ)) =
        Matrix.of fun i j => gramQ A_w i j + if i = Fin.last m ∧ j = Fin.last m then u_p ^ 2 * gsSqQ R_init pVal hpk else 0 := by
      ext i j
      simp only [gramQ, Matrix.of_apply]
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [A_w, Fin.snoc_last, and_self, ↓reduceIte, hlast_decomp]
        have heq : ∑ c : Fin k, (w c + u_p * bStar R_init pVal hpk c) * (w c + u_p * bStar R_init pVal hpk c) =
            (∑ c : Fin k, w c * w c) + 2 * u_p * gsDot w (bStar R_init pVal hpk) +
            u_p ^ 2 * gsSqQ R_init pVal hpk := by
          unfold gsSqQ gsDot
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [heq, hw_orth]; ring
      · simp only [A_w, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, and_false, ↓reduceIte, add_zero, hlast_decomp]
        have heq : ∑ c : Fin k, (w c + u_p * bStar R_init pVal hpk c) * (M' j'.castSucc c : ℚ) =
            (∑ c : Fin k, w c * (M_prev j' c : ℚ)) + u_p * gsDot (fun c => (M_prev j' c : ℚ)) (bStar R_init pVal hpk) := by
          unfold gsDot; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by dsimp only [M_prev]; ring
        rw [heq, hprev_orth j']; ring
      · simp only [A_w, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, false_and, ↓reduceIte, add_zero, hlast_decomp]
        have heq : ∑ c : Fin k, (M' i'.castSucc c : ℚ) * (w c + u_p * bStar R_init pVal hpk c) =
            (∑ c : Fin k, (M_prev i' c : ℚ) * w c) + u_p * gsDot (fun c => (M_prev i' c : ℚ)) (bStar R_init pVal hpk) := by
          unfold gsDot; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by dsimp only [M_prev]; ring
        rw [heq, hprev_orth i']; ring
      · simp [A_w, M_prev, Fin.castSucc_ne_last]
    have hdet_split : ((gramRowsI M').det : ℚ) =
        (gramQ A_w).det + u_p ^ 2 * gsSqQ R_init pVal hpk * ((gramRowsI M_prev).det : ℚ) := by
      rw [gramRowsI_cast_eq_gramQ, hG_eq, det_update_last_diag, gramRowsI_cast_eq_gramQ]
      congr 3; ext i j; simp [gramQ, A_w]
    have hup_ge1 : (1 : ℚ) ≤ u_p ^ 2 := by
      have : (1 : ℤ) ≤ U' (Fin.last m) p ^ 2 := by rcases lt_or_gt_of_ne hlast_nz with h | h <;> nlinarith
      dsimp only [u_p]; exact_mod_cast this
    have hgs_pos : 0 < gsSqQ R_init pVal hpk := (bStar_props R_init hdet0 pVal hpk).2.1
    have hstep_ge : gsSqQ R_init pVal hpk * ((gramRowsI M_prev).det : ℚ) ≤ ((gramRowsI M).det : ℚ) := by
      rw [← hdet', hdet_split]
      have h1 : 0 ≤ (gramQ A_w).det := gramQ_det_nonneg A_w
      have h2 : gsSqQ R_init pVal hpk * ((gramRowsI M_prev).det : ℚ) ≤
          u_p ^ 2 * gsSqQ R_init pVal hpk * ((gramRowsI M_prev).det : ℚ) := by
        have hpos_p : (0 : ℚ) < ((gramRowsI M_prev).det : ℚ) := by exact_mod_cast hprev_posI
        nlinarith [mul_pos hgs_pos hpos_p]
      linarith
    obtain ⟨r_prev, hr_mono, hr_prod⟩ := ih pVal (by omega) M_prev U_prev (fun i c => hMU' i.castSucc c) hprev_hi hprev_posI
    let r : Fin (m + 1) → Fin N := Fin.snoc (fun i : Fin m => ⟨(r_prev i).val, by have := (r_prev i).isLt; omega⟩) ⟨pVal, hpN⟩
    refine ⟨r, ?_, ?_⟩
    · intro a b hab
      revert hab
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
      · exact absurd hab (lt_irrefl _)
      · exfalso; exact not_lt_of_ge (Fin.le_last _) hab
      · simp only [r, Fin.snoc_castSucc, Fin.snoc_last]; exact (r_prev a').isLt
      · simp only [r, Fin.snoc_castSucc]; exact hr_mono a' b' (Fin.castSucc_lt_castSucc_iff.mp hab)
    · rw [Fin.prod_univ_castSucc]
      have h1 : ∏ i : Fin m, gsSqQ R_init (r i.castSucc).val (by omega) =
          ∏ i : Fin m, gsSqQ R_init (r_prev i).val (by omega) :=
        Finset.prod_congr rfl fun i _ => by simp only [r, Fin.snoc_castSucc]
      have h2 : gsSqQ R_init (r (Fin.last m)).val (by omega) = gsSqQ R_init pVal hpk := by
        simp only [r, Fin.snoc_last]
      rw [h1, h2, mul_comm]
      exact (mul_le_mul_of_nonneg_left hr_prod hgs_pos.le).trans hstep_ge

/-- **Global `[0, k)` Sublattice-Volume Fuel Bound**:
For ANY lattice basis `R` of `L(R_init)` and ANY `alpha`-LLL basis `R_init` (`FPCholeskyInv`),
every prefix Gram determinant satisfies `(bD R_init m) ≤ alpha ^ (m * (k - m)) * (bD R m)`! -/
theorem bD_rel_bound_of_lll {k : Nat} {R_init R : Fin k → Fin k → ℤ}
    {MU : Nat → Nat → ℤ} {D : Nat → ℤ} {P : Nat} {alpha : ℚ}
    (hlat : SameRowLat R R_init)
    (inv : FPCholeskyInv R_init MU D k P alpha)
    (m : Nat) (hm : m ≤ k) :
    (bD (gramMat R_init) m : ℚ) ≤ alpha ^ (m * (k - m)) * (bD (gramMat R) m : ℚ) := by
  have hdet0 := inv.hdet
  have hdetR : (Matrix.of R).det ≠ 0 := det_ne_zero_of_sameRowLat hlat hdet0
  have ha1 : 1 ≤ alpha := inv.halpha_ge
  have ha0 : 0 ≤ alpha := by linarith
  choose Uall hUall using hlat.2
  let M : Fin m → Fin k → ℤ := fun i => R ⟨i.val, by omega⟩
  let U : Fin m → Fin k → ℤ := fun i => Uall ⟨i.val, by omega⟩
  have hbD_eq : bD (gramMat R) m = (gramRowsI M).det := by
    unfold bD gramMat gramRowsI; rw [dite_eq_left hm]; rfl
  have hpos : 0 < (gramRowsI M).det := by rw [← hbD_eq]; exact bD_gram_pos R hdetR hm
  obtain ⟨r, hr_mono, hr_prod⟩ := gramRowsI_det_ge_prod R_init hdet0 m k le_rfl M U
    (fun i c => hUall ⟨i.val, by omega⟩ c) (fun _ j hj => absurd j.isLt (by omega)) hpos
  have hr_ge : ∀ t : Fin m, t.val ≤ (r t).val := by
    intro ⟨tv, htm⟩
    dsimp only
    induction tv with
    | zero => exact Nat.zero_le _
    | succ tv ih =>
      have hprev := ih (by omega)
      have hlt : (r ⟨tv, by omega⟩).val < (r ⟨tv + 1, htm⟩).val :=
        hr_mono ⟨tv, by omega⟩ ⟨tv + 1, htm⟩ (by simp [Fin.lt_def])
      omega
  have hr_le : ∀ t : Fin m, (r t).val ≤ k - m + t.val := by
    intro ⟨tv, htm⟩
    dsimp only
    have hrev : ∀ d (hd : d ≤ m - 1 - tv), (r ⟨m - 1 - d, by omega⟩).val ≤ k - 1 - d := by
      intro d
      induction d with
      | zero => intro _; have := (r ⟨m - 1, by omega⟩).isLt; omega
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hlt : (r ⟨m - 1 - (d + 1), by omega⟩).val < (r ⟨m - 1 - d, by omega⟩).val :=
          hr_mono ⟨m - 1 - (d + 1), by omega⟩ ⟨m - 1 - d, by omega⟩ (by simp [Fin.lt_def]; omega)
        omega
    have hlast := hrev (m - 1 - tv) le_rfl
    have hidx : (⟨m - 1 - (m - 1 - tv), by omega⟩ : Fin m) = ⟨tv, htm⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx] at hlast; omega
  rw [bD_eq_prod_gsSqQ R_init hdet0 hm, hbD_eq]
  calc ∏ t : Fin m, gsSqQ R_init t.val (by omega)
      ≤ ∏ t : Fin m, (alpha ^ (k - m) * gsSqQ R_init (r t).val (r t).isLt) := by
        refine finset_prod_le_prod_q' Finset.univ _ _ (fun t _ => (bStar_props R_init hdet0 t.val (by omega)).2.1.le) (fun t _ => ?_)
        have hrat := fp_gsSqQ_ratio inv (l := t.val) (j := (r t).val) (hr_ge t) (r t).isLt
        have hpow : alpha ^ ((r t).val - t.val) ≤ alpha ^ (k - m) :=
          pow_le_pow_right₀ ha1 (by have := hr_le t; omega)
        exact hrat.trans (mul_le_mul_of_nonneg_right hpow (bStar_props R_init hdet0 (r t).val (r t).isLt).2.1.le)
    _ = alpha ^ (m * (k - m)) * ∏ t : Fin m, gsSqQ R_init (r t).val (r t).isLt := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
    _ ≤ alpha ^ (m * (k - m)) * ((gramRowsI M).det : ℚ) :=
        mul_le_mul_of_nonneg_left hr_prod (pow_nonneg ha0 _)
-- =====================================================================
-- 2. Runtime-`q` (`2 ≤ q ≤ FP_MAX_Q`) Fixed-Point `fpRho` Relative-Error Bridges
-- =====================================================================

theorem fpProjQForm_ge_min_of_nonzero {k a q : Nat} {R : Fin k → Fin k → Int} {m_gs : ℚ}
    (haq : a + q ≤ k) (hdet : (Matrix.of R).det ≠ 0)
    (hm : ∀ r (hr : r < q), m_gs ≤ gsSqQ R (a + r) (by omega))
    {x : Nat → Int} (hnz : ∃ t < q, x t ≠ 0) :
    m_gs ≤ fpProjQForm R a q haq x := by
  let S := (Finset.range q).filter (fun t => x t ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, htnz⟩ := hnz
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, htnz⟩⟩
  set t0 := S.max' hSne
  have ht0_mem : t0 ∈ S := Finset.max'_mem S hSne
  have ht0_q : t0 < q := Finset.mem_range.mp (Finset.mem_filter.mp ht0_mem).1
  have ht0_nz : x t0 ≠ 0 := (Finset.mem_filter.mp ht0_mem).2
  have hhi_zero : ∀ t, t0 < t → t < q → x t = 0 := by
    intro t ht1 ht2; by_contra hne
    have := Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hne⟩); omega
  have hsingle := Finset.single_le_sum (s := Finset.range q)
    (f := fun r => if hr : r < q then gsSqQ R (a + r) (by omega) *
      ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 else 0)
    (fun r _ => by
      by_cases hr : r < q
      · rw [dif_pos hr]; exact mul_nonneg (bStar_props R hdet (a + r) (by omega)).2.1.le (sq_nonneg _)
      · rw [dif_neg hr])
    (Finset.mem_range.mpr ht0_q)
  simp only [dif_pos ht0_q] at hsingle
  have hsum0 : ∑ t ∈ Finset.Ico (t0 + 1) q,
      (if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + t0) (by omega) (by omega) else 0) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have h1 := Finset.mem_Ico.mp ht
    rw [dif_pos h1.2, hhi_zero t (by omega) h1.2]; simp
  rw [hsum0, add_zero] at hsingle
  have hx2 : (1 : ℚ) ≤ (x t0 : ℚ) ^ 2 := by
    have : (1 : Int) ≤ x t0 ^ 2 := by rcases lt_or_gt_of_ne ht0_nz with h | h <;> nlinarith
    exact_mod_cast this
  have hgs_pos : 0 < gsSqQ R (a + t0) (by omega) := (bStar_props R hdet (a + t0) (by omega)).2.1
  calc m_gs ≤ gsSqQ R (a + t0) (by omega) := hm t0 ht0_q
    _ ≤ gsSqQ R (a + t0) (by omega) * (x t0 : ℚ) ^ 2 := le_mul_of_one_le_right hgs_pos.le hx2
    _ ≤ fpProjQForm R a q haq x := hsingle

/-- Runtime-`q` (`q ≤ FP_MAX_Q`) primal `fpRho` relative-error bridge. -/
theorem primal_fpRho_rel_bounds_q {k a q : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha M_gs m_gs : ℚ} {η : ℝ}
    (haq : a + q ≤ k) (hqK : q ≤ FP_MAX_Q)
    (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hM_gs : ∀ r (hr : r < k), gsSqQ R r hr ≤ M_gs)
    (hm_gs : ∀ r (hr : r < k), m_gs ≤ gsSqQ R r hr)
    (hm_pos : 0 < m_gs)
    {x : Nat → Int} {X_sum : ℚ}
    (hnz : ∃ t < q, x t ≠ 0)
    (hsumX : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ X_sum) (hX_nn : 0 ≤ X_sum)
    (hprec : let eps8 : ℝ := (8 : ℝ) ^ k / (2 : ℝ) ^ FP_P
             let du : ℝ := 4 * (X_sum : ℝ) * eps8
             let rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
             (FP_MAX_Q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
               (1 + eps8) * rat * du ^ 2 + (2 * (M_gs : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (m_gs : ℝ))) ≤ η) :
    (1 - η) * (fpProjQForm R a q haq x : ℝ) ≤ (fpRho FP_P MU D a q x : ℝ) / (2 : ℝ) ^ FP_P ∧
    (fpRho FP_P MU D a q x : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + η) * (fpProjQForm R a q haq x : ℝ) := by
  generalize FP_P = P at *
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide : (0 : Int) < 2) P
  have hP_castR : (2 : ℝ) ^ P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have h2P_Q : (0 : ℚ) < (P2I : ℚ) := Int.cast_pos.mpr h2pI
  rw [hP_castR] at hprec ⊢
  have hm_R : (0 : ℝ) < (m_gs : ℝ) := by exact_mod_cast hm_pos
  have hM_ge_m : m_gs ≤ M_gs := by
    obtain ⟨t, ht, _⟩ := hnz; exact (hm_gs (a + t) (by omega)).trans (hM_gs (a + t) (by omega))
  have hM_R : (0 : ℝ) < (M_gs : ℝ) := lt_of_lt_of_le hm_R (by exact_mod_cast hM_ge_m)
  set Q : ℝ := (fpProjQForm R a q haq x : ℝ)
  have hQ_ge_m : (m_gs : ℝ) ≤ Q := by
    dsimp only [Q]
    exact_mod_cast fpProjQForm_ge_min_of_nonzero haq inv.hdet (fun r hr => hm_gs (a + r) (by omega)) hnz
  have hQ_pos : 0 < Q := lt_of_lt_of_le hm_R hQ_ge_m
  set eps8 : ℝ := (8 : ℝ) ^ k / (P2I : ℝ)
  set du : ℝ := 4 * (X_sum : ℝ) * eps8
  set rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
  have heps_nn : 0 ≤ eps8 := by positivity
  have hdu_nn : 0 ≤ du := by positivity
  let term : Nat → ℝ := fun r =>
    (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) / (P2I : ℝ) -
      if hr : r < q then
        (gsSqQ R (a + r) (by omega) : ℝ) *
          ((x r : ℝ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (x t : ℝ) * (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ) else 0) ^ 2
      else 0
  have hrho_diff : (fpRho P MU D a q x : ℝ) / (P2I : ℝ) - Q = ∑ r ∈ Finset.range q, term r := by
    unfold fpRho fpTailRho Q fpProjQForm
    rw [Nat.Ico_zero_eq_range]; push_cast
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrq := Finset.mem_range.mp hr
    dsimp only [term]
    simp only [dif_pos hrq, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_intCast, Rat.cast_sum,
      apply_dite Rat.cast, Rat.cast_zero]
  have hterm_bound : ∀ r ∈ Finset.range q,
      |term r| ≤
      Q * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du + (1 + eps8) * rat * du ^ 2 +
        (2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) := by
    intro r hr_mem
    have hr : r < q := Finset.mem_range.mp hr_mem
    dsimp only [term]; simp only [dif_pos hr]
    set gsr : ℝ := (gsSqQ R (a + r) (by omega) : ℝ)
    set Dr : ℝ := (D (a + r) : ℝ) / (P2I : ℝ)
    set u_fp : ℝ := (x r : ℝ) + (fpSj MU a r q x : ℝ) / (P2I : ℝ)
    set u_ex : ℝ := (x r : ℝ) + ∑ t ∈ Finset.Ico (r + 1) q,
      if ht : t < q then (x t : ℝ) * (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ) else 0
    have hgsr_pos : 0 < gsr := by dsimp only [gsr]; exact_mod_cast (bStar_props R inv.hdet (a + r) (by omega)).2.1
    have hgsr_leM : gsr ≤ (M_gs : ℝ) := by dsimp only [gsr]; exact_mod_cast hM_gs (a + r) (by omega)
    have hD_posI : 0 < D (a + r) := (fp_D_pos inv (by omega)).2
    have hD_err : |Dr - gsr| ≤ eps8 * gsr := by
      have h1 := inv.hD_err (a + r) (by omega); rw [hP_castQ] at h1
      have h8 : (8 : ℚ) ^ (a + r) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : |(D (a + r) : ℚ) / (P2I : ℚ) - gsSqQ R (a + r) (by omega)| ≤
          ((8 : ℚ) ^ k / (P2I : ℚ)) * gsSqQ R (a + r) (by omega) :=
        h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h8 h2P_Q.le)
          (bStar_props R inv.hdet (a + r) (by omega)).2.1.le)
      dsimp only [Dr, gsr, eps8]; exact_mod_cast h2
    have hDr_le : Dr ≤ (1 + eps8) * gsr := by linarith [(abs_le.mp hD_err).2]
    have hDr_nn : 0 ≤ Dr := div_nonneg (by exact_mod_cast hD_posI.le) h2P_pos.le
    have hDr_le2M : Dr ≤ 2 * (M_gs : ℝ) := by
      have he1 : eps8 ≤ 1 := by
        have h1q : (8 : ℚ) ^ k * 10000 ≤ (P2I : ℚ) := by
          have : (0 : ℚ) ≤ (8 : ℚ) ^ k := by positivity
          rw [← hP_castQ]; linarith [inv.hP_big]
        have h1 : (8 : ℝ) ^ k * 10000 ≤ (P2I : ℝ) := by exact_mod_cast h1q
        dsimp only [eps8]; rw [div_le_one h2P_pos]; linarith [pow_pos (by norm_num : (0 : ℝ) < 8) k]
      calc Dr ≤ (1 + eps8) * gsr := hDr_le
        _ ≤ 2 * (M_gs : ℝ) := mul_le_mul (by linarith only [he1]) hgsr_leM hgsr_pos.le (by norm_num)
    have hdu_diff : |u_fp - u_ex| ≤ du := by
      have hdiff_eq : u_fp - u_ex = ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : r < t ∧ t < q then
            (x t : ℝ) * ((MU (a + t) (a + r) : ℝ) / (P2I : ℝ) -
              (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ))
          else 0 := by
        dsimp only [u_fp, u_ex, fpSj]; push_cast
        rw [Finset.sum_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hmem := Finset.mem_Ico.mp ht
        rw [dif_pos hmem.2, dif_pos ⟨by omega, hmem.2⟩]; ring
      rw [hdiff_eq]
      calc |∑ t ∈ Finset.Ico (r + 1) q,
              if ht : r < t ∧ t < q then
                (x t : ℝ) * ((MU (a + t) (a + r) : ℝ) / (P2I : ℝ) -
                  (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ))
              else 0|
          ≤ ∑ t ∈ Finset.Ico (r + 1) q,
              if ht : r < t ∧ t < q then
                |(x t : ℝ)| * |(MU (a + t) (a + r) : ℝ) / (P2I : ℝ) -
                  (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ)|
              else 0 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun t ht => ?_
            have hmem := Finset.mem_Ico.mp ht
            rw [dif_pos ⟨by omega, hmem.2⟩, dif_pos ⟨by omega, hmem.2⟩, abs_mul]
        _ ≤ ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)| * (4 * eps8) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hmem := Finset.mem_Ico.mp ht
            rw [dif_pos ⟨by omega, hmem.2⟩]
            have hmu := inv.hMU_err (a + t) (a + r) (by omega) (by omega); rw [hP_castQ] at hmu
            have h8 : (8 : ℚ) ^ (a + r) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            have hmuR : |(MU (a + t) (a + r) : ℝ) / (P2I : ℝ) -
                (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ)| ≤ 4 * eps8 := by
              have hq1 : |(MU (a + t) (a + r) : ℚ) / (P2I : ℚ) -
                  gsMuQ R (a + t) (a + r) (by omega) (by omega)| ≤ 4 * ((8 : ℚ) ^ k / (P2I : ℚ)) :=
                hmu.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_Q.le) (by norm_num))
              dsimp only [eps8]; exact_mod_cast hq1
            exact mul_le_mul_of_nonneg_left hmuR (abs_nonneg _)
        _ = (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)|) * (4 * eps8) := (Finset.sum_mul _ _ _).symm
        _ ≤ (X_sum : ℝ) * (4 * eps8) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : Finset.Ico (r + 1) q ⊆ Finset.range q := fun t ht =>
              Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans (by exact_mod_cast hsumX)
        _ = du := by dsimp only [du]; ring
    have hterm_le_Q : gsr * u_ex ^ 2 ≤ Q := by
      have hQ_r : gsSqQ R (a + r) (by omega) * ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
          fpProjQForm R a q haq x := by
        unfold fpProjQForm
        have h := Finset.single_le_sum (s := Finset.range q)
          (f := fun j => if hj : j < q then gsSqQ R (a + j) (by omega) *
            ((x j : ℚ) + ∑ t ∈ Finset.Ico (j + 1) q,
              if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + j) (by omega) (by omega) else 0) ^ 2 else 0)
          (fun j _ => by
            by_cases hj : j < q
            · rw [dif_pos hj]; exact mul_nonneg (bStar_props R inv.hdet (a + j) (by omega)).2.1.le (sq_nonneg _)
            · rw [dif_neg hj])
          (Finset.mem_range.mpr hr)
        rwa [dif_pos hr] at h
      have hcast : ((gsSqQ R (a + r) (by omega) * ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 : ℚ) : ℝ) ≤ Q := by
        dsimp only [Q]; exact_mod_cast hQ_r
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_intCast, Rat.cast_sum,
        apply_dite Rat.cast, Rat.cast_zero] using hcast
    have hsqrt_uex : Real.sqrt gsr * |u_ex| ≤ Real.sqrt Q := by
      have hsq : (Real.sqrt gsr * |u_ex|) ^ 2 = gsr * u_ex ^ 2 := by rw [mul_pow, Real.sq_sqrt hgsr_pos.le, sq_abs]
      nlinarith only [hsq, hterm_le_Q, Real.sq_sqrt hQ_pos.le, Real.sqrt_nonneg Q,
        mul_nonneg (Real.sqrt_nonneg gsr) (abs_nonneg u_ex),
        sq_nonneg (Real.sqrt Q - Real.sqrt gsr * |u_ex|)]
    have hgsr_divQ : gsr ≤ Q * rat := by
      dsimp only [rat]; rw [mul_div_assoc', le_div_iff₀ hm_R]
      calc gsr * (m_gs : ℝ) ≤ (M_gs : ℝ) * Q := mul_le_mul hgsr_leM hQ_ge_m hm_R.le hM_R.le
        _ = Q * (M_gs : ℝ) := mul_comm _ _
    have hsqrt_gsr : Real.sqrt gsr ≤ Real.sqrt Q * Real.sqrt rat := by
      rw [← Real.sqrt_mul hQ_pos.le]; exact Real.sqrt_le_sqrt hgsr_divQ
    have hfpT := fpTerm_div_bounds (P := P) (D_r := D (a + r)) (sj := fpSj MU a r q x) (xr := x r) hD_posI
    have hfpT_lo : u_fp ^ 2 * Dr - (Dr + 1) / (P2I : ℝ) <
        (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) / (P2I : ℝ) := by
      have hq := hfpT.1; rw [hP_castQ] at hq; dsimp only [u_fp, Dr]; exact_mod_cast hq
    have hfpT_hi : (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) / (P2I : ℝ) ≤ u_fp ^ 2 * Dr := by
      have hq := hfpT.2; rw [hP_castQ] at hq; dsimp only [u_fp, Dr]; exact_mod_cast hq
    have hu_sq_diff : |u_fp ^ 2 - u_ex ^ 2| ≤ 2 * |u_ex| * du + du ^ 2 := by
      have heq : u_fp ^ 2 - u_ex ^ 2 = 2 * u_ex * (u_fp - u_ex) + (u_fp - u_ex) ^ 2 := by ring
      rw [heq]
      calc |2 * u_ex * (u_fp - u_ex) + (u_fp - u_ex) ^ 2|
          ≤ |2 * u_ex * (u_fp - u_ex)| + |(u_fp - u_ex) ^ 2| := abs_add_le _ _
        _ = 2 * |u_ex| * |u_fp - u_ex| + |u_fp - u_ex| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
        _ ≤ 2 * |u_ex| * du + du ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hdu_diff (mul_nonneg (by norm_num) (abs_nonneg u_ex)))
              (pow_le_pow_left₀ (abs_nonneg _) hdu_diff 2)
    have hmid : |u_fp ^ 2 * Dr - gsr * u_ex ^ 2| ≤
        Q * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du + (1 + eps8) * rat * du ^ 2) := by
      have hdecomp : u_fp ^ 2 * Dr - gsr * u_ex ^ 2 =
          (Dr - gsr) * u_ex ^ 2 + Dr * (u_fp ^ 2 - u_ex ^ 2) := by ring
      rw [hdecomp]
      have h1 : |(Dr - gsr) * u_ex ^ 2| ≤ eps8 * Q := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg u_ex)]
        calc |Dr - gsr| * u_ex ^ 2 ≤ (eps8 * gsr) * u_ex ^ 2 := mul_le_mul_of_nonneg_right hD_err (sq_nonneg _)
          _ = eps8 * (gsr * u_ex ^ 2) := by ring
          _ ≤ eps8 * Q := mul_le_mul_of_nonneg_left hterm_le_Q heps_nn
      have h2 : |Dr * (u_fp ^ 2 - u_ex ^ 2)| ≤
          (1 + eps8) * (2 * (Real.sqrt Q * Real.sqrt rat) * (Real.sqrt Q) * du + (Q * rat) * du ^ 2) := by
        rw [abs_mul, abs_of_nonneg hDr_nn]
        have ha : Dr * |u_fp ^ 2 - u_ex ^ 2| ≤ (1 + eps8) * gsr * (2 * |u_ex| * du + du ^ 2) :=
          mul_le_mul hDr_le hu_sq_diff (abs_nonneg _) (by positivity)
        have hb : gsr * (2 * |u_ex| * du) = 2 * (Real.sqrt gsr * |u_ex|) * Real.sqrt gsr * du := by
          have hsq : Real.sqrt gsr * Real.sqrt gsr = gsr := Real.mul_self_sqrt hgsr_pos.le
          calc gsr * (2 * |u_ex| * du) = (Real.sqrt gsr * Real.sqrt gsr) * (2 * |u_ex| * du) := by rw [hsq]
            _ = 2 * (Real.sqrt gsr * |u_ex|) * Real.sqrt gsr * du := by ring
        have hc : gsr * (2 * |u_ex| * du) ≤ 2 * (Real.sqrt Q * Real.sqrt rat) * Real.sqrt Q * du := by
          rw [hb]
          have hmul : (Real.sqrt gsr * |u_ex|) * Real.sqrt gsr ≤ Real.sqrt Q * (Real.sqrt Q * Real.sqrt rat) :=
            mul_le_mul hsqrt_uex hsqrt_gsr (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)) hdu_nn
          linarith only [hstep]
        have hd : gsr * du ^ 2 ≤ (Q * rat) * du ^ 2 := mul_le_mul_of_nonneg_right hgsr_divQ (sq_nonneg _)
        calc Dr * |u_fp ^ 2 - u_ex ^ 2|
            ≤ (1 + eps8) * gsr * (2 * |u_ex| * du + du ^ 2) := ha
          _ = (1 + eps8) * (gsr * (2 * |u_ex| * du) + gsr * du ^ 2) := by ring
          _ ≤ (1 + eps8) * (2 * (Real.sqrt Q * Real.sqrt rat) * Real.sqrt Q * du + (Q * rat) * du ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add hc hd) (by positivity)
      have hsqrt_sq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ_pos.le
      calc |(Dr - gsr) * u_ex ^ 2 + Dr * (u_fp ^ 2 - u_ex ^ 2)|
          ≤ |(Dr - gsr) * u_ex ^ 2| + |Dr * (u_fp ^ 2 - u_ex ^ 2)| := abs_add_le _ _
        _ ≤ eps8 * Q + (1 + eps8) * (2 * (Real.sqrt Q * Real.sqrt rat) * Real.sqrt Q * du + (Q * rat) * du ^ 2) :=
            add_le_add h1 h2
        _ = eps8 * Q + (1 + eps8) * (2 * (Real.sqrt Q * Real.sqrt Q) * Real.sqrt rat * du + (Q * rat) * du ^ 2) := by ring
        _ = Q * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du + (1 + eps8) * rat * du ^ 2) := by
            rw [hsqrt_sq]; ring
    have hround : (Dr + 1) / (P2I : ℝ) ≤ Q * ((2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) := by
      have h1 : (Dr + 1) / (P2I : ℝ) ≤ (2 * (M_gs : ℝ) + 1) / (P2I : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) h2P_pos.le
      have h2 : (2 * (M_gs : ℝ) + 1) / (P2I : ℝ) =
          (m_gs : ℝ) * ((2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) := by
        field_simp [hm_R.ne', h2P_pos.ne']
      have h3 : (m_gs : ℝ) * ((2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) ≤
          Q * ((2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) :=
        mul_le_mul_of_nonneg_right hQ_ge_m (by positivity)
      linarith
    rw [abs_le]; have hm_abs := abs_le.mp hmid; constructor <;> linarith
  have habs_all : |(fpRho P MU D a q x : ℝ) / (P2I : ℝ) - Q| ≤ Q * η := by
    rw [hrho_diff]
    calc |∑ r ∈ Finset.range q, term r|
        ≤ ∑ r ∈ Finset.range q, |term r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range q, Q * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
            (1 + eps8) * rat * du ^ 2 + (2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) :=
          Finset.sum_le_sum hterm_bound
      _ = Q * ((q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
            (1 + eps8) * rat * du ^ 2 + (2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ Q * ((FP_MAX_Q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
            (1 + eps8) * rat * du ^ 2 + (2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hqK) (by positivity)) hQ_pos.le
      _ ≤ Q * η := mul_le_mul_of_nonneg_left hprec hQ_pos.le
  have hba := abs_le.mp habs_all
  constructor <;> linarith

/-- Helper: under `∀ j < q, 1 / 227² ≤ gsSqR (a + q - 1) / gsSqR (a + q - 1 - j)`,
any nonzero reversed dual vector `z` satisfies `1 / 51529 ≤ Q_d`. -/
theorem dualNormSq_scaled_ge_of_gsLo_q {k a q : Nat} {R : Fin k → Fin k → Int}
    (hq2 : 2 ≤ q) (haq : a + q ≤ k) (hdet : (Matrix.of R).det ≠ 0)
    (hgs_lo : ∀ j < q, (1 / 227 ^ 2 : ℝ) ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))
    {z : Nat → Int} (hnz : ∃ t < q, z t ≠ 0) :
    1 / (51529 : ℝ) ≤
      gsSq (rowToCol R) (a + (q - 1)) *
        ∑ c : Fin k, dualVecOfU R a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2 := by
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < q ∧ j < q then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let u : Nat → ℝ := fun r => (z (q - 1 - r) : ℝ)
  let S := (Finset.range q).filter (fun r => z (q - 1 - r) ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, htnz⟩ := hnz
    exact ⟨q - 1 - t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by rwa [show q - 1 - (q - 1 - t) = t by omega]⟩⟩
  set r0 := S.min' hSne
  have hr0_mem : r0 ∈ S := Finset.min'_mem S hSne
  have hr0_q : r0 < q := Finset.mem_range.mp (Finset.mem_filter.mp hr0_mem).1
  have hr0_nz : z (q - 1 - r0) ≠ 0 := (Finset.mem_filter.mp hr0_mem).2
  have hlo_zero : ∀ j < r0, fwdSub L u j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj; rw [fwdSub]
      have huj : u j = 0 := by
        have hnot : j ∉ S := fun hm => by have := Finset.min'_le S j hm; omega
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_not] at hnot
        simp [u, hnot (by omega)]
      rw [huj, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hl : l.val < j := Finset.mem_range.mp l.property
      rw [ih l.val hl (by omega), mul_zero]
  have hr0_fwd : fwdSub L u r0 = u r0 := by
    rw [fwdSub]
    have hsum0 : ∑ j ∈ (Finset.range r0).attach, L r0 j.val * fwdSub L u j.val = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hlo_zero j.val (Finset.mem_range.mp j.property), mul_zero]
    rw [hsum0, sub_zero]
  have hgs_pos : ∀ s < q, 0 < gsSq (rowToCol R) (a + s) := fun s hs => by
    rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
    exact_mod_cast (bStar_props R hdet (a + s) (by omega)).2.1
  rw [dualVecOfU_normSq haq hdet u, Finset.mul_sum]
  have hsingle := Finset.single_le_sum (s := Finset.range q)
    (f := fun s => gsSq (rowToCol R) (a + (q - 1)) * (fwdSub L u s ^ 2 / gsSq (rowToCol R) (a + s)))
    (fun s hs => mul_nonneg (hgs_pos (q - 1) (by omega)).le (div_nonneg (sq_nonneg _) (hgs_pos s (Finset.mem_range.mp hs)).le))
    (Finset.mem_range.mpr hr0_q)
  have hu2 : (1 : ℝ) ≤ u r0 ^ 2 := by
    have : (1 : Int) ≤ z (q - 1 - r0) ^ 2 := by rcases lt_or_gt_of_ne hr0_nz with h | h <;> nlinarith
    dsimp only [u]; exact_mod_cast this
  have h1 : 1 / (51529 : ℝ) ≤ gsSq (rowToCol R) (a + (q - 1)) / gsSq (rowToCol R) (a + r0) := by
    have hlo := hgs_lo (q - 1 - r0) (by omega)
    rw [show q - 1 - (q - 1 - r0) = r0 by omega,
        gsSqR_eq R (by omega), gsSqR_eq R (by omega),
        ← gsSq_rowToCol_eq_gsSqQ R hdet (by omega), ← gsSq_rowToCol_eq_gsSqQ R hdet (by omega)] at hlo
    norm_num at hlo ⊢; exact hlo
  have h2 : gsSq (rowToCol R) (a + (q - 1)) / gsSq (rowToCol R) (a + r0) ≤
      gsSq (rowToCol R) (a + (q - 1)) * (fwdSub L u r0 ^ 2 / gsSq (rowToCol R) (a + r0)) := by
    rw [hr0_fwd, ← mul_div_assoc, mul_div_right_comm]
    exact le_mul_of_one_le_right (div_nonneg (hgs_pos (q - 1) (by omega)).le (hgs_pos r0 hr0_q).le) hu2
  exact (h1.trans h2).trans hsingle

private theorem pow_301_200_le_pow2_61_R {r : Nat} (hr : r ≤ 103) : (301 / 200 : ℝ) ^ r ≤ (2 : ℝ) ^ 61 := by
  have h13 : (301 / 200 : ℝ) ^ 13 ≤ 204 := by norm_num
  have h12 : (301 / 200 : ℝ) ^ 12 ≤ 136 := by norm_num
  have h103 : (301 / 200 : ℝ) ^ 103 ≤ (204 : ℝ) ^ 7 * 136 := by
    rw [show (103 : Nat) = 13 * 7 + 12 by decide, pow_add, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h13 7) h12 (by positivity) (by positivity)
  exact ((pow_le_pow_right₀ (by norm_num) hr).trans h103).trans (by norm_num)

set_option maxHeartbeats 1200000 in
/-- Runtime-`q` (`2 ≤ q ≤ FP_MAX_Q = 104`) dual `fpRho` relative-error bridge under
`gsLoBound q ≥ 1/227²`, valid for ALL `2 ≤ k ≤ 1024`. -/
theorem dual_fpRho_rel_bounds_q {k a q : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha M_gs m_gs : ℚ} {η : ℝ}
    (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (haq : a + q ≤ k)
    (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hM_gs : ∀ r (hr : r < k), gsSqQ R r hr ≤ M_gs)
    (hm_gs : ∀ r (hr : r < k), m_gs ≤ gsSqQ R r hr)
    (hm_pos : 0 < m_gs)
    (hgs_lo : ∀ j < q, (1 / 227 ^ 2 : ℝ) ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))
    {z : Nat → Int} (hnz : ∃ t < q, z t ≠ 0)
    (hprec : let eps8 : ℝ := (8 : ℝ) ^ k / (2 : ℝ) ^ FP_P
             let epsD : ℝ := 3 * eps8 + (51529 : ℝ) / (2 : ℝ) ^ FP_P
             let rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
             let C_d : ℝ := (2 : ℝ) ^ 86 * eps8
             (FP_MAX_Q : ℝ) * (epsD +
               2 * (1 + epsD) * Real.sqrt rat * C_d +
               (1 + epsD) * rat * C_d ^ 2 +
               (51529 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P) ≤ η) :
    let Q_d : ℝ := gsSq (rowToCol R) (a + (q - 1)) *
      ∑ c : Fin k, dualVecOfU R a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2
    (1 - η) * Q_d ≤ (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ∧
    (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + η) * Q_d := by
  intro Q_d
  have hQ_max : FP_MAX_Q = 64 := rfl
  have hqK104 : q ≤ 104 := le_trans hqK (by decide)
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide : (0 : Int) < 2) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ FP_P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have h2P_Q : (0 : ℚ) < (P2I : ℚ) := Int.cast_pos.mpr h2pI
  have hP_ge_2pow20 : (1048576 : ℝ) ≤ (P2I : ℝ) := by
    have hI : (1048576 : Int) ≤ P2I := by
      rw [hP2I_eq]; exact (by decide : (1048576 : Int) ≤ (2 : Int) ^ 20).trans (pow_le_pow_right₀ (by decide) (by decide))
    exact_mod_cast hI
  rw [hP_castR] at hprec ⊢
  have hP_bigQ : (8 : ℚ) ^ k * 10000 ≤ (P2I : ℚ) := by
    have : (0 : ℚ) ≤ (8 : ℚ) ^ k := by positivity
    rw [← hP_castQ]; linarith [inv.hP_big]
  have hMU_errQ : ∀ i j (hi : i < k) (hj : j < i),
      |(MU i j : ℚ) / (P2I : ℚ) - gsMuQ R i j hi (by omega)| ≤ 4 * ((8 : ℚ) ^ j / (P2I : ℚ)) := by
    intro i j hi hj; have h := inv.hMU_err i j hi hj; rwa [hP_castQ] at h
  have hD_errQ : ∀ i (hi : i < k),
      |(D i : ℚ) / (P2I : ℚ) - gsSqQ R i hi| ≤ ((8 : ℚ) ^ i / (P2I : ℚ)) * gsSqQ R i hi := by
    intro i hi; have h := inv.hD_err i hi; rwa [hP_castQ] at h
  have hfpDualD_def : ∀ r, fpDualDQ q D a r = (D (a + (q - 1)) * P2I) / D (a + (q - 1 - r)) := fun r => by
    unfold fpDualDQ; rw [← hP2I_eq]
  have hfpT_all : ∀ r, 0 < fpDualDQ q D a r →
      (((z r : ℝ) + (fpSj (fpDualMUQ q MU a) 0 r q z : ℝ) / (P2I : ℝ)) ^ 2 *
          ((fpDualDQ q D a r : ℝ) / (P2I : ℝ)) -
        ((fpDualDQ q D a r : ℝ) / (P2I : ℝ) + 1) / (P2I : ℝ) <
        (fpTerm FP_P (fpDualDQ q D a r) (fpSj (fpDualMUQ q MU a) 0 r q z) (z r) : ℝ) / (P2I : ℝ)) ∧
      ((fpTerm FP_P (fpDualDQ q D a r) (fpSj (fpDualMUQ q MU a) 0 r q z) (z r) : ℝ) / (P2I : ℝ) ≤
        ((z r : ℝ) + (fpSj (fpDualMUQ q MU a) 0 r q z : ℝ) / (P2I : ℝ)) ^ 2 *
          ((fpDualDQ q D a r : ℝ) / (P2I : ℝ))) := by
    intro r hpos
    have hfpT := fpTerm_div_bounds (P := FP_P) (D_r := fpDualDQ q D a r)
      (sj := fpSj (fpDualMUQ q MU a) 0 r q z) (xr := z r) hpos
    constructor
    · have hq := hfpT.1; rw [hP_castQ] at hq; exact_mod_cast hq
    · have hq := hfpT.2; rw [hP_castQ] at hq; exact_mod_cast hq
  have hm_R : (0 : ℝ) < (m_gs : ℝ) := by exact_mod_cast hm_pos
  have hM_ge_m : m_gs ≤ M_gs := (hm_gs a (by omega)).trans (hM_gs a (by omega))
  have hM_R : (0 : ℝ) < (M_gs : ℝ) := lt_of_lt_of_le hm_R (by exact_mod_cast hM_ge_m)
  set eps8 : ℝ := (8 : ℝ) ^ k / (P2I : ℝ)
  set epsD : ℝ := 3 * eps8 + (51529 : ℝ) / (P2I : ℝ)
  set rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
  set C_d : ℝ := (2 : ℝ) ^ 86 * eps8
  have heps_nn : 0 ≤ eps8 := by positivity
  have heps_le : eps8 ≤ 1 / 10000 := by
    have h1 : (8 : ℝ) ^ k * 10000 ≤ (P2I : ℝ) := by exact_mod_cast hP_bigQ
    dsimp only [eps8]; rw [div_le_div_iff₀ h2P_pos (by norm_num)]; linarith
  have h1_le_eps : 1 / (P2I : ℝ) ≤ eps8 :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) h2P_pos.le
  have hQ_ge : 1 / (51529 : ℝ) ≤ Q_d := dualNormSq_scaled_ge_of_gsLo_q hq2 haq inv.hdet hgs_lo hnz
  have hQ_pos : 0 < Q_d := lt_of_lt_of_le (by norm_num) hQ_ge
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < q ∧ j < q then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let Lhat : Nat → Nat → ℝ := fun i j => (fpDualLInv MU a i j : ℝ) / (P2I : ℝ)
  let u : Nat → ℝ := fun r => (z (q - 1 - r) : ℝ)
  let w := fwdSub L u
  have hgs_pos : ∀ s < q, 0 < gsSq (rowToCol R) (a + s) := fun s hs => by
    rw [gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)]
    exact_mod_cast (bStar_props R inv.hdet (a + s) (by omega)).2.1
  have hQ_eq : Q_d = ∑ r ∈ Finset.range q,
      (gsSq (rowToCol R) (a + (q - 1)) / gsSq (rowToCol R) (a + (q - 1 - r))) * w (q - 1 - r) ^ 2 := by
    dsimp only [Q_d]
    rw [dualVecOfU_normSq haq inv.hdet u, Finset.mul_sum]
    have hrev := Finset.sum_range_reflect
      (fun s => gsSq (rowToCol R) (a + (q - 1)) * (w s ^ 2 / gsSq (rowToCol R) (a + s))) q
    rw [← hrev]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hMU_502 : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (P2I : ℝ) := by
    intro i hi j hj
    have h1 := inv.hmu (a + i) (a + j) (by omega) (by omega)
    have h2 := hMU_errQ (a + i) (a + j) (by omega) (by omega)
    have h8 : (8 : ℚ) ^ (a + j) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 4 * ((8 : ℚ) ^ (a + j) / (P2I : ℚ)) ≤ 4 / 10000 := by
      have hstep : (8 : ℚ) ^ (a + j) / (P2I : ℚ) ≤ 1 / 10000 := by
        rw [div_le_div_iff₀ h2P_Q (by norm_num)]; linarith
      linarith
    have h4 : |(MU (a + i) (a + j) : ℚ) / (P2I : ℚ)| ≤ 502 / 1000 := by
      have ht := abs_sub_abs_le_abs_sub ((MU (a + i) (a + j) : ℚ) / (P2I : ℚ))
        (gsMuQ R (a + i) (a + j) (by omega) (by omega))
      linarith
    have h5 : |(MU (a + i) (a + j) : ℝ)| / (P2I : ℝ) ≤ 502 / 1000 := by
      have h4R := Rat.cast_le (K := ℝ).mpr h4; push_cast at h4R
      rwa [abs_div, abs_of_pos h2P_pos] at h4R
    exact (div_le_iff₀ h2P_pos).mp h5
  have hPq : (1000 * q : ℝ) ≤ (P2I : ℝ) := by
    have hq104R : (q : ℝ) ≤ 104 := by exact_mod_cast (show q ≤ 104 by omega)
    linarith
  have hLhat_abs : ∀ i < q, ∀ j < i,
      (|fpDualLInv MU a i j| : ℝ) ≤ ((301 / 200 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) := by
    have h := fpDualLInv_abs_le_q (MU := MU) (a := a) (q := q)
      (by intro i hi j hj; rw [hP_castR]; exact hMU_502 i hi j hj)
      (by rw [hP_castR]; exact hPq)
    intro i hi j hj; have := h i hi j hj; rwa [hP_castR] at this
  have hres_all : ∀ i < q, ∀ l < i,
      |Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
        ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ))| ≤
        (q : ℝ) / (P2I : ℝ) := by
    intro i hi l hl
    have h := fpDualLInv_residual_q (MU := MU) (a := a) (q := q) hi hl
    rw [hP_castR] at h; exact h
  clear hP2I_eq hP_castR hP_castQ
  have hDelta : ∀ i < q, ∀ l < i,
      |Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l| ≤ (2 : ℝ) ^ 71 * eps8 := by
    intro i hi l hl
    have hres := hres_all i hi l hl
    have hmu_err : ∀ t, l < t → t ≤ i →
        |(MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l| ≤ 4 * eps8 := fun t ht1 ht2 => by
      simp only [L, dif_pos (show t < q ∧ l < q by omega)]
      have h1 := hMU_errQ (a + t) (a + l) (by omega) (by omega)
      have h8 : (8 : ℚ) ^ (a + l) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : |(MU (a + t) (a + l) : ℚ) / (P2I : ℚ) - gsMuQ R (a + t) (a + l) (by omega) (by omega)| ≤
          4 * ((8 : ℚ) ^ k / (P2I : ℚ)) :=
        h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_Q.le) (by norm_num))
      dsimp only [eps8]; exact_mod_cast h2
    have hdecomp : (Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l) =
        (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ))) -
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l) -
        ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    have hsum_err : |∑ t ∈ Finset.Ico (l + 1) i,
          Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l)| ≤
        (104 : ℝ) * (2 : ℝ) ^ 61 * (4 * eps8) := by
      calc |∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l)|
          ≤ ∑ t ∈ Finset.Ico (l + 1) i, |Lhat i t| * |(MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun t _ => abs_mul _ _
        _ ≤ ∑ _t ∈ Finset.Ico (l + 1) i, (2 : ℝ) ^ 61 * (4 * eps8) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hmem := Finset.mem_Ico.mp ht
            have hL1 : |Lhat i t| ≤ (2 : ℝ) ^ 61 := by
              dsimp only [Lhat]
              rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos]
              have hb := hLhat_abs i hi t hmem.2
              have hp := pow_301_200_le_pow2_61_R (r := i - t) (by omega)
              calc |(fpDualLInv MU a i t : ℝ)| ≤ ((301 / 200 : ℝ) ^ (i - t) - 1) * (P2I : ℝ) := hb
                _ ≤ (2 : ℝ) ^ 61 * (P2I : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hp]) h2P_pos.le
            exact mul_le_mul hL1 (hmu_err t hmem.1 hmem.2.le) (abs_nonneg _) (by positivity)
        _ = ((Finset.Ico (l + 1) i).card : ℝ) * ((2 : ℝ) ^ 61 * (4 * eps8)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (104 : ℝ) * (2 : ℝ) ^ 61 * (4 * eps8) := by
            have hc : ((Finset.Ico (l + 1) i).card : ℝ) ≤ 104 := by
              rw [Nat.card_Ico]; exact_mod_cast (by omega : i - (l + 1) ≤ 104)
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    have htri1 := abs_sub (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)) -
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l))
        (∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l))
    have htri2 := abs_sub (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)))
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l)
    have hq_eps : (q : ℝ) / (P2I : ℝ) ≤ 104 * eps8 := by
      have hq104 : (q : ℝ) ≤ 104 := by exact_mod_cast (show q ≤ 104 by omega)
      calc (q : ℝ) / (P2I : ℝ) = (q : ℝ) * (1 / (P2I : ℝ)) := by ring
        _ ≤ 104 * eps8 := mul_le_mul hq104 h1_le_eps (by positivity) (by norm_num)
    have hm_il := hmu_err i hl le_rfl
    have hcoef : (104 : ℝ) + 4 + 104 * (2 : ℝ) ^ 61 * 4 ≤ (2 : ℝ) ^ 71 := by norm_num
    have hcomb : (104 : ℝ) * eps8 + 4 * eps8 + 104 * (2 : ℝ) ^ 61 * (4 * eps8) ≤ (2 : ℝ) ^ 71 * eps8 := by
      have h1 := mul_le_mul_of_nonneg_right hcoef heps_nn
      linarith only [h1]
    linarith only [htri1, htri2, hres, hq_eps, hm_il, hsum_err, hcomb]
  have hw_le : ∀ l < q, |w l| ≤ 227 * Real.sqrt Q_d := by
    intro l hl
    have hterm_le : (gsSq (rowToCol R) (a + (q - 1)) / gsSq (rowToCol R) (a + l)) * w l ^ 2 ≤ Q_d := by
      rw [hQ_eq]
      have h := Finset.single_le_sum (s := Finset.range q)
        (f := fun r => (gsSq (rowToCol R) (a + (q - 1)) / gsSq (rowToCol R) (a + (q - 1 - r))) *
          w (q - 1 - r) ^ 2)
        (fun r hr => mul_nonneg (div_nonneg (hgs_pos (q - 1) (by omega)).le
          (hgs_pos (q - 1 - r) (by have := Finset.mem_range.mp hr; omega)).le) (sq_nonneg _))
        (Finset.mem_range.mpr (show q - 1 - l < q by omega))
      simpa only [show q - 1 - (q - 1 - l) = l by omega] using h
    have hrat_l : 1 / (51529 : ℝ) ≤ gsSq (rowToCol R) (a + (q - 1)) / gsSq (rowToCol R) (a + l) := by
      have hlo := hgs_lo (q - 1 - l) (by omega)
      rw [show q - 1 - (q - 1 - l) = l by omega, gsSqR_eq R (by omega), gsSqR_eq R (by omega),
          ← gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega), ← gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)] at hlo
      norm_num at hlo ⊢; exact hlo
    have hw_sq : w l ^ 2 ≤ 51529 * Q_d := by
      have hmul := mul_le_mul_of_nonneg_right hrat_l (sq_nonneg (w l))
      linarith only [hmul, hterm_le]
    have hsq227 : (227 * Real.sqrt Q_d) ^ 2 = 51529 * Q_d := by rw [mul_pow, Real.sq_sqrt hQ_pos.le]; ring
    nlinarith only [hw_sq, hsq227, sq_abs (w l), sq_nonneg (227 * Real.sqrt Q_d - |w l|), abs_nonneg (w l), Real.sqrt_nonneg Q_d]
  let dterm : Nat → ℝ := fun r =>
    (fpTerm FP_P (fpDualDQ q D a r) (fpSj (fpDualMUQ q MU a) 0 r q z) (z r) : ℝ) / (P2I : ℝ) -
      (gsSq (rowToCol R) (a + (q - 1)) / gsSq (rowToCol R) (a + (q - 1 - r))) * w (q - 1 - r) ^ 2
  have hrho_diff : (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (P2I : ℝ) - Q_d =
      ∑ r ∈ Finset.range q, dterm r := by
    rw [hQ_eq]; unfold fpRho fpTailRho
    rw [Nat.Ico_zero_eq_range]; push_cast
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by dsimp only [dterm]; simp only [Nat.zero_add]
  have hterm_bound : ∀ r ∈ Finset.range q,
      |dterm r| ≤
      Q_d * (epsD +
        2 * (1 + epsD) * Real.sqrt rat * C_d +
        (1 + epsD) * rat * C_d ^ 2 +
        (51529 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) := by
    intro r hr_mem
    have hr : r < q := Finset.mem_range.mp hr_mem
    dsimp only [dterm]
    set i := q - 1 - r
    have hiq : i < q := by omega
    set gsr : ℝ := gsSq (rowToCol R) (a + (q - 1)) / gsSq (rowToCol R) (a + i)
    set Dr : ℝ := (fpDualDQ q D a r : ℝ) / (P2I : ℝ)
    set u_fp : ℝ := (z r : ℝ) + (fpSj (fpDualMUQ q MU a) 0 r q z : ℝ) / (P2I : ℝ)
    have hgsr_pos : 0 < gsr := div_pos (hgs_pos (q - 1) (by omega)) (hgs_pos i hiq)
    have hgsr_le_rat : gsr ≤ rat := by
      dsimp only [gsr, rat]
      rw [gsSq_rowToCol_eq_gsSqQ (j := a + (q - 1)) R inv.hdet (by omega),
          gsSq_rowToCol_eq_gsSqQ (j := a + i) R inv.hdet (by omega)]
      exact div_le_div₀ hM_R.le (by exact_mod_cast hM_gs (a + (q - 1)) (by omega)) hm_R
        (by exact_mod_cast hm_gs (a + i) (by omega))
    have hgsr_ge : 1 / (51529 : ℝ) ≤ gsr := by
      have hlo := hgs_lo r hr
      dsimp only [gsr, i]
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega),
          ← gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega), ← gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)] at hlo
      norm_num at hlo ⊢; exact hlo
    have hD_err : |Dr - gsr| ≤ epsD * gsr ∧ 0 < fpDualDQ q D a r := by
      have hDlast_pos := (fp_D_pos inv (by omega : a + (q - 1) < k)).2
      have hDi_pos := (fp_D_pos inv (by omega : a + i < k)).2
      have hDlast_R : (0 : ℝ) < (D (a + (q - 1)) : ℝ) := by exact_mod_cast hDlast_pos
      have hDi_R : (0 : ℝ) < (D (a + i) : ℝ) := by exact_mod_cast hDi_pos
      have herr_last : |(D (a + (q - 1)) : ℝ) / (P2I : ℝ) - gsSq (rowToCol R) (a + (q - 1))| ≤
          eps8 * gsSq (rowToCol R) (a + (q - 1)) := by
        rw [gsSq_rowToCol_eq_gsSqQ (j := a + (q - 1)) R inv.hdet (by omega)]
        have h1 := hD_errQ (a + (q - 1)) (by omega)
        have h8 : (8 : ℚ) ^ (a + (q - 1)) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp only [eps8]
        exact_mod_cast h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h8 h2P_Q.le)
          (bStar_props R inv.hdet (a + (q - 1)) (by omega)).2.1.le)
      have herr_i : |(D (a + i) : ℝ) / (P2I : ℝ) - gsSq (rowToCol R) (a + i)| ≤
          eps8 * gsSq (rowToCol R) (a + i) := by
        rw [gsSq_rowToCol_eq_gsSqQ (j := a + i) R inv.hdet (by omega)]
        have h1 := hD_errQ (a + i) (by omega)
        have h8 : (8 : ℚ) ^ (a + i) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp only [eps8]
        exact_mod_cast h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h8 h2P_Q.le)
          (bStar_props R inv.hdet (a + i) (by omega)).2.1.le)
      have hdm := Int.mul_ediv_add_emod (D (a + (q - 1)) * P2I) (D (a + i))
      have hrm0 := Int.emod_nonneg (D (a + (q - 1)) * P2I) hDi_pos.ne'
      have hrm1 := Int.emod_lt_of_pos (D (a + (q - 1)) * P2I) hDi_pos
      have hdiv_le : Dr ≤ (D (a + (q - 1)) : ℝ) / (D (a + i) : ℝ) := by
        have hI : fpDualDQ q D a r * D (a + i) ≤ D (a + (q - 1)) * P2I := by rw [hfpDualD_def r]; linarith
        have hR : (fpDualDQ q D a r : ℝ) * (D (a + i) : ℝ) ≤ (D (a + (q - 1)) : ℝ) * (P2I : ℝ) := by exact_mod_cast hI
        dsimp only [Dr]; rw [div_le_div_iff₀ h2P_pos hDi_R]; linarith
      have hdiv_gt : (D (a + (q - 1)) : ℝ) / (D (a + i) : ℝ) - 1 / (P2I : ℝ) < Dr := by
        have hI : D (a + (q - 1)) * P2I < (fpDualDQ q D a r + 1) * D (a + i) := by
          rw [hfpDualD_def r, add_mul, one_mul, mul_comm ((D (a + (q - 1)) * P2I) / D (a + i))]; linarith
        have hR : (D (a + (q - 1)) : ℝ) * (P2I : ℝ) < ((fpDualDQ q D a r : ℝ) + 1) * (D (a + i) : ℝ) := by exact_mod_cast hI
        dsimp only [Dr]; rw [sub_lt_iff_lt_add, ← add_div, div_lt_div_iff₀ hDi_R h2P_pos]; linarith
      have hrat_D3 : |(D (a + (q - 1)) : ℝ) / (D (a + i) : ℝ) - gsr| ≤ 3 * eps8 * gsr := by
        have hEq : (D (a + (q - 1)) : ℝ) / (D (a + i) : ℝ) =
            ((D (a + (q - 1)) : ℝ) / (P2I : ℝ)) / ((D (a + i) : ℝ) / (P2I : ℝ)) := by field_simp [h2P_pos.ne']
        rw [hEq]
        have hlo_i : (1 - eps8) * gsSq (rowToCol R) (a + i) ≤ (D (a + i) : ℝ) / (P2I : ℝ) := by linarith [(abs_le.mp herr_i).1]
        have hhi_i : (D (a + i) : ℝ) / (P2I : ℝ) ≤ (1 + eps8) * gsSq (rowToCol R) (a + i) := by linarith [(abs_le.mp herr_i).2]
        have hlo_l : (1 - eps8) * gsSq (rowToCol R) (a + (q - 1)) ≤ (D (a + (q - 1)) : ℝ) / (P2I : ℝ) := by linarith [(abs_le.mp herr_last).1]
        have hhi_l : (D (a + (q - 1)) : ℝ) / (P2I : ℝ) ≤ (1 + eps8) * gsSq (rowToCol R) (a + (q - 1)) := by linarith [(abs_le.mp herr_last).2]
        have hdi_div_pos : 0 < (D (a + i) : ℝ) / (P2I : ℝ) := div_pos hDi_R h2P_pos
        rw [abs_le]; constructor
        · have h1 : ((1 - eps8) / (1 + eps8)) * gsr ≤
              ((D (a + (q - 1)) : ℝ) / (P2I : ℝ)) / ((D (a + i) : ℝ) / (P2I : ℝ)) := by
            dsimp only [gsr]
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith only [heps_nn]) (hgs_pos i hiq)) hdi_div_pos]
            exact mul_le_mul hlo_l hhi_i hdi_div_pos.le (div_nonneg hDlast_R.le h2P_pos.le)
          have h2 : 1 - 3 * eps8 ≤ (1 - eps8) / (1 + eps8) := by
            rw [le_div_iff₀ (by linarith only [heps_nn])]; nlinarith only [heps_nn, heps_le]
          have h3 := mul_le_mul_of_nonneg_right h2 hgsr_pos.le
          linarith only [h1, h3]
        · have h1 : ((D (a + (q - 1)) : ℝ) / (P2I : ℝ)) / ((D (a + i) : ℝ) / (P2I : ℝ)) ≤
              ((1 + eps8) / (1 - eps8)) * gsr := by
            dsimp only [gsr]
            rw [div_mul_div_comm, div_le_div_iff₀ hdi_div_pos (mul_pos (by linarith only [heps_le]) (hgs_pos i hiq))]
            exact mul_le_mul hhi_l hlo_i (mul_nonneg (by linarith only [heps_le]) (hgs_pos i hiq).le)
              (mul_nonneg (by linarith only [heps_nn]) (hgs_pos (q - 1) (by omega)).le)
          have h2 : (1 + eps8) / (1 - eps8) ≤ 1 + 3 * eps8 := by
            rw [div_le_iff₀ (by linarith only [heps_le])]; nlinarith only [heps_nn, heps_le]
          have h3 := mul_le_mul_of_nonneg_right h2 hgsr_pos.le
          linarith only [h1, h3]
      have h1_le_p_gsr : 1 / (P2I : ℝ) ≤ ((51529 : ℝ) / (P2I : ℝ)) * gsr := by
        calc 1 / (P2I : ℝ) = ((51529 : ℝ) / (P2I : ℝ)) * (1 / (51529 : ℝ)) := by ring
          _ ≤ ((51529 : ℝ) / (P2I : ℝ)) * gsr := mul_le_mul_of_nonneg_left hgsr_ge (by positivity)
      have hepsD_le1 : epsD ≤ 1 / 10 := by
        have h51 : (51529 : ℝ) / (P2I : ℝ) ≤ 51529 / 1048576 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP_ge_2pow20
        dsimp only [epsD]; linarith only [heps_le, h51]
      have hDr_pos : 0 < Dr := by
        have hlo := (abs_le.mp hrat_D3).1
        have heD : epsD * gsr ≤ (1 / 10 : ℝ) * gsr := mul_le_mul_of_nonneg_right hepsD_le1 hgsr_pos.le
        have hsum : 3 * eps8 * gsr + ((51529 : ℝ) / (P2I : ℝ)) * gsr = epsD * gsr := by dsimp only [epsD]; ring
        linarith only [hlo, hgsr_pos, heD, hsum, h1_le_p_gsr, hdiv_gt]
      constructor
      · rw [abs_le]; have hba := abs_le.mp hrat_D3
        have hsum : 3 * eps8 * gsr + ((51529 : ℝ) / (P2I : ℝ)) * gsr = epsD * gsr := by dsimp only [epsD]; ring
        have h51nn : 0 ≤ ((51529 : ℝ) / (P2I : ℝ)) * gsr := by positivity
        constructor <;> linarith only [hba.1, hba.2, hdiv_le, hdiv_gt, h1_le_p_gsr, hsum, h51nn]
      · have : (0 : ℝ) < (fpDualDQ q D a r : ℝ) := (div_pos_iff_of_pos_right h2P_pos).mp hDr_pos
        exact_mod_cast this
    have hu_fp_eq : u_fp = u i + ∑ j ∈ Finset.range i, Lhat i j * u j := by
      dsimp only [u_fp, fpSj, fpDualMUQ, Lhat, u]
      have hzr : z r = z (q - 1 - i) := by congr 1; omega
      rw [hzr]; congr 1; push_cast; rw [Finset.sum_div]
      refine Finset.sum_bij (fun t _ => q - 1 - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
      · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_Ico] at ht1 ht2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨q - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; rw [Finset.mem_Ico] at ht
        simp only [Nat.zero_add, show q - 1 - (q - 1 - t) = t by omega, show q - 1 - r = i by omega]; ring
    have hdu_diff : |u_fp - w i| ≤ C_d * Real.sqrt Q_d := by
      rw [hu_fp_eq, dual_perturbation_identity Lhat L u i]
      calc |∑ l ∈ Finset.range i,
              (Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l) * w l|
          ≤ ∑ l ∈ Finset.range i, |Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l| * |w l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun l _ => abs_mul _ _
        _ ≤ ∑ _l ∈ Finset.range i, ((2 : ℝ) ^ 71 * eps8) * (227 * Real.sqrt Q_d) := by
            refine Finset.sum_le_sum fun l hl =>
              mul_le_mul (hDelta i hiq l (Finset.mem_range.mp hl)) (hw_le l (by have := Finset.mem_range.mp hl; omega))
                (abs_nonneg _) (by positivity)
        _ = (i : ℝ) * (((2 : ℝ) ^ 71 * eps8) * (227 * Real.sqrt Q_d)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ C_d * Real.sqrt Q_d := by
            have hi104 : (i : ℝ) ≤ 104 := by exact_mod_cast (by omega : i ≤ 104)
            have hcoef : (104 : ℝ) * (227 * (2 : ℝ) ^ 71) ≤ (2 : ℝ) ^ 86 := by norm_num
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi104 (by positivity : (0 : ℝ) ≤ 227 * (2 : ℝ) ^ 71) |>.trans hcoef)
              (mul_nonneg heps_nn (Real.sqrt_nonneg Q_d))
            dsimp only [C_d]; linarith only [hmul]
    have hterm_le_Q : gsr * w i ^ 2 ≤ Q_d := by
      rw [hQ_eq]
      exact Finset.single_le_sum (s := Finset.range q)
        (f := fun s => (gsSq (rowToCol R) (a + (q - 1)) / gsSq (rowToCol R) (a + (q - 1 - s))) * w (q - 1 - s) ^ 2)
        (fun s hs => mul_nonneg (div_nonneg (hgs_pos (q - 1) (by omega)).le
          (hgs_pos (q - 1 - s) (by have := Finset.mem_range.mp hs; omega)).le) (sq_nonneg _)) hr_mem
    have hsqrt_wi : Real.sqrt gsr * |w i| ≤ Real.sqrt Q_d := by
      have hsq : (Real.sqrt gsr * |w i|) ^ 2 = gsr * w i ^ 2 := by rw [mul_pow, Real.sq_sqrt hgsr_pos.le, sq_abs]
      nlinarith only [hsq, hterm_le_Q, Real.sq_sqrt hQ_pos.le, Real.sqrt_nonneg Q_d,
        mul_nonneg (Real.sqrt_nonneg gsr) (abs_nonneg (w i)),
        sq_nonneg (Real.sqrt Q_d - Real.sqrt gsr * |w i|)]
    have hsqrt_gsr : Real.sqrt gsr ≤ Real.sqrt rat := Real.sqrt_le_sqrt hgsr_le_rat
    have hDr_le : Dr ≤ (1 + epsD) * gsr := by linarith [(abs_le.mp hD_err.1).2]
    have hDr_nn : 0 ≤ Dr := div_nonneg (by exact_mod_cast hD_err.2.le) h2P_pos.le
    have hDr_le2rat : Dr ≤ 2 * rat := by
      have h51 : (51529 : ℝ) / (P2I : ℝ) ≤ 51529 / 1048576 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP_ge_2pow20
      have h1 : epsD ≤ 1 := by dsimp only [epsD]; linarith only [heps_le, h51]
      calc Dr ≤ (1 + epsD) * gsr := hDr_le
        _ ≤ 2 * rat := mul_le_mul (by linarith only [h1]) hgsr_le_rat hgsr_pos.le (by norm_num)
    have hfpT := hfpT_all r hD_err.2
    have hu_sq_diff : |u_fp ^ 2 - w i ^ 2| ≤ 2 * |w i| * (C_d * Real.sqrt Q_d) + (C_d * Real.sqrt Q_d) ^ 2 := by
      have heq : u_fp ^ 2 - w i ^ 2 = 2 * w i * (u_fp - w i) + (u_fp - w i) ^ 2 := by ring
      rw [heq]
      calc |2 * w i * (u_fp - w i) + (u_fp - w i) ^ 2|
          ≤ |2 * w i * (u_fp - w i)| + |(u_fp - w i) ^ 2| := abs_add_le _ _
        _ = 2 * |w i| * |u_fp - w i| + |u_fp - w i| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
        _ ≤ 2 * |w i| * (C_d * Real.sqrt Q_d) + (C_d * Real.sqrt Q_d) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hdu_diff (mul_nonneg (by norm_num) (abs_nonneg (w i))))
              (pow_le_pow_left₀ (abs_nonneg _) hdu_diff 2)
    have hmid : |u_fp ^ 2 * Dr - gsr * w i ^ 2| ≤
        Q_d * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d + (1 + epsD) * rat * C_d ^ 2) := by
      have hdecomp : u_fp ^ 2 * Dr - gsr * w i ^ 2 = (Dr - gsr) * w i ^ 2 + Dr * (u_fp ^ 2 - w i ^ 2) := by ring
      rw [hdecomp]
      have h1 : |(Dr - gsr) * w i ^ 2| ≤ epsD * Q_d := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (w i))]
        calc |Dr - gsr| * w i ^ 2 ≤ (epsD * gsr) * w i ^ 2 := mul_le_mul_of_nonneg_right hD_err.1 (sq_nonneg _)
          _ = epsD * (gsr * w i ^ 2) := by ring
          _ ≤ epsD * Q_d := mul_le_mul_of_nonneg_left hterm_le_Q (by positivity)
      have h2 : |Dr * (u_fp ^ 2 - w i ^ 2)| ≤
          (1 + epsD) * (2 * Real.sqrt rat * Q_d * C_d + rat * Q_d * C_d ^ 2) := by
        rw [abs_mul, abs_of_nonneg hDr_nn]
        have ha := mul_le_mul hDr_le hu_sq_diff (abs_nonneg _) (by positivity)
        have hb : gsr * (2 * |w i| * (C_d * Real.sqrt Q_d)) =
            2 * Real.sqrt gsr * (Real.sqrt gsr * |w i|) * C_d * Real.sqrt Q_d := by
          have hsq : Real.sqrt gsr * Real.sqrt gsr = gsr := Real.mul_self_sqrt hgsr_pos.le
          calc gsr * (2 * |w i| * (C_d * Real.sqrt Q_d))
              = (Real.sqrt gsr * Real.sqrt gsr) * (2 * |w i| * (C_d * Real.sqrt Q_d)) := by rw [hsq]
            _ = 2 * Real.sqrt gsr * (Real.sqrt gsr * |w i|) * C_d * Real.sqrt Q_d := by ring
        have hc : gsr * (2 * |w i| * (C_d * Real.sqrt Q_d)) ≤ 2 * Real.sqrt rat * Q_d * C_d := by
          rw [hb]
          have hmul : Real.sqrt gsr * (Real.sqrt gsr * |w i|) ≤ Real.sqrt rat * Real.sqrt Q_d :=
            mul_le_mul hsqrt_gsr hsqrt_wi (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)
          have hsq : Real.sqrt Q_d * Real.sqrt Q_d = Q_d := Real.mul_self_sqrt hQ_pos.le
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2))
            (mul_nonneg (by positivity : 0 ≤ C_d) (Real.sqrt_nonneg Q_d))
          have heq1 : 2 * (Real.sqrt gsr * (Real.sqrt gsr * |w i|)) * (C_d * Real.sqrt Q_d) =
              2 * Real.sqrt gsr * (Real.sqrt gsr * |w i|) * C_d * Real.sqrt Q_d := by ring
          have heq2 : 2 * (Real.sqrt rat * Real.sqrt Q_d) * (C_d * Real.sqrt Q_d) =
              2 * Real.sqrt rat * (Real.sqrt Q_d * Real.sqrt Q_d) * C_d := by ring
          rw [heq1, heq2, hsq] at h1; linarith only [h1]
        have hd : gsr * (C_d * Real.sqrt Q_d) ^ 2 ≤ rat * Q_d * C_d ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hQ_pos.le]
          have := mul_le_mul_of_nonneg_right hgsr_le_rat (mul_nonneg (sq_nonneg C_d) hQ_pos.le)
          linarith only [this]
        calc Dr * |u_fp ^ 2 - w i ^ 2|
            ≤ (1 + epsD) * gsr * (2 * |w i| * (C_d * Real.sqrt Q_d) + (C_d * Real.sqrt Q_d) ^ 2) := ha
          _ = (1 + epsD) * (gsr * (2 * |w i| * (C_d * Real.sqrt Q_d)) + gsr * (C_d * Real.sqrt Q_d) ^ 2) := by ring
          _ ≤ (1 + epsD) * (2 * Real.sqrt rat * Q_d * C_d + rat * Q_d * C_d ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add hc hd) (by positivity)
      calc |(Dr - gsr) * w i ^ 2 + Dr * (u_fp ^ 2 - w i ^ 2)|
          ≤ |(Dr - gsr) * w i ^ 2| + |Dr * (u_fp ^ 2 - w i ^ 2)| := abs_add_le _ _
        _ ≤ epsD * Q_d + (1 + epsD) * (2 * Real.sqrt rat * Q_d * C_d + rat * Q_d * C_d ^ 2) := add_le_add h1 h2
        _ = Q_d * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d + (1 + epsD) * rat * C_d ^ 2) := by ring
    have hround : (Dr + 1) / (P2I : ℝ) ≤ Q_d * ((51529 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) := by
      have h1 : (Dr + 1) / (P2I : ℝ) ≤ (2 * rat + 1) / (P2I : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hDr_le2rat]) h2P_pos.le
      have h2 : (2 * rat + 1) / (P2I : ℝ) = (1 / (51529 : ℝ)) * ((51529 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) := by ring
      have h3 : (1 / (51529 : ℝ)) * ((51529 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) ≤
          Q_d * ((51529 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) :=
        mul_le_mul_of_nonneg_right hQ_ge (by positivity)
      linarith only [h1, h2, h3]
    rw [abs_le]; have hm_abs := abs_le.mp hmid; constructor <;> linarith only [hm_abs.1, hm_abs.2, hfpT.1, hfpT.2, hround]
  have habs_all : |(fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (P2I : ℝ) - Q_d| ≤ Q_d * η := by
    rw [hrho_diff]
    calc |∑ r ∈ Finset.range q, dterm r|
        ≤ ∑ r ∈ Finset.range q, |dterm r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range q, Q_d * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d +
            (1 + epsD) * rat * C_d ^ 2 + (51529 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) := Finset.sum_le_sum hterm_bound
      _ = Q_d * ((q : ℝ) * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d +
            (1 + epsD) * rat * C_d ^ 2 + (51529 : ℝ) * (2 * rat + 1) / (P2I : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ Q_d * ((FP_MAX_Q : ℝ) * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d +
            (1 + epsD) * rat * C_d ^ 2 + (51529 : ℝ) * (2 * rat + 1) / (P2I : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hqK) (by positivity)) hQ_pos.le
      _ ≤ Q_d * η := mul_le_mul_of_nonneg_left hprec hQ_pos.le
  have hba := abs_le.mp habs_all
  constructor <;> linarith

-- =====================================================================
-- 3. Exact Rational Quality Certificates (`gamma = 416978 / 1`)
-- =====================================================================

/-- Slack-adjusted Cohn–Elkies block table `(10000 / 9919) * gammaBarRatCE106 s`. -/
def gammaBarRatCE106_9919 (s : Nat) : Rat :=
  (gammaBarCENum106 s : Rat) / 99190

theorem gammaBarRatCE106_9919_eq_mul (s : Nat) :
    (gammaBarRatCE106_9919 s : ℝ) = (10000 / 9919 : ℝ) * (gammaBarRatCE106 s : ℝ) := by
  unfold gammaBarRatCE106_9919 gammaBarRatCE106
  push_cast; ring

theorem gammaBarRatCE106_9919_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 106) :
    gammaBarRatCE106_9919 a ≤ gammaBarRatCE106_9919 b := by
  have h := gammaBarRatCE106_mono ha hab hb
  unfold gammaBarRatCE106 at h
  unfold gammaBarRatCE106_9919
  have hnum : (gammaBarCENum106 a : Rat) ≤ (gammaBarCENum106 b : Rat) := by linarith
  exact div_le_div_of_nonneg_right hnum (by norm_num)

theorem gammaBarRatCE106_9919_ge_one {d : Nat} (h1 : 1 ≤ d) (h106 : d ≤ 106) :
    (1 : Rat) ≤ gammaBarRatCE106_9919 d := by
  have h := gammaBarRatCE106_ge_one h1 h106
  unfold gammaBarRatCE106 at h
  unfold gammaBarRatCE106_9919
  linarith

theorem gammaBarRatCE106_9919_pos_real {d : Nat} (h1 : 1 ≤ d) (h106 : d ≤ 106) :
    (0 : ℝ) < (gammaBarRatCE106_9919 d : ℝ) := by
  have hge : (1 : ℝ) ≤ (gammaBarRatCE106_9919 d : ℝ) := by exact_mod_cast gammaBarRatCE106_9919_ge_one h1 h106
  linarith

private theorem log_10000_9919_le : Real.log ((10000 / 9919 : Rat) : ℝ) ≤ (136449 : ℝ) / 16777216 := by
  have h := log_le_of_expLowerScaled (q := 10000 / 9919) (r := 136449 / 16777216) (by norm_num) (by norm_num) 6 0
    (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  push_cast at h ⊢; exact h

theorem log_gammaBarRatCE106_9919_le {s : Nat} (hs2 : 2 ≤ s) (hs106 : s ≤ 106) :
    Real.log (gammaBarRatCE106_9919 s : ℝ) ≤ ((lnGbCENat106 s + 136449 : Nat) : ℝ) / 16777216 := by
  rw [gammaBarRatCE106_9919_eq_mul,
      Real.log_mul (by norm_num) (gammaBarRatCE106_pos_real (by omega) hs106).ne']
  have h1 : Real.log ((10000 : ℝ) / 9919) ≤ (136449 : ℝ) / 16777216 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using log_10000_9919_le
  have h2 := lnGbCENat106_spec hs2 hs106
  push_cast; linarith

/-- Reusable per-`β` certificate for `gammaBarRatCE106_9919`. -/
structure BetaCertCE106_9919 (β : Nat) (muHi dHi : Rat) : Prop where
  hβ : 2 ≤ β
  hmuHi_nn : 0 ≤ muHi
  hdHi_nn : 0 ≤ dHi
  hmuHi : muBeta gammaBarRatCE106_9919 β ≤ (muHi : ℝ)
  hdHi : dBeta gammaBarRatCE106_9919 β ≤ (dHi : ℝ)

private theorem muBeta_ge_of_expUpper {β : Nat} (hβ : 2 ≤ β) (hβ106 : β ≤ 106)
    {muLo : Rat} (hmu_nn : 0 ≤ muLo) (m p : Nat) (hm : 0 < m)
    (hle : ((β - 1 : Nat) : Rat) * muLo ≤ ((2 ^ p : Nat) : Rat))
    (hcert : expUpperRat m p (((β - 1 : Nat) : Rat) * muLo) ≤ gammaBarRatCE106_9919 β) :
    (muLo : ℝ) ≤ muBeta gammaBarRatCE106_9919 β := by
  have hden_pos : (0 : ℝ) < ((β - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < β - 1 by omega)
  unfold muBeta
  rw [le_div_iff₀ hden_pos]
  have h1 := exp_le_expUpperRat (mul_nonneg (Nat.cast_nonneg _) hmu_nn) m p hm hle
  have h2 : (expUpperRat m p (((β - 1 : Nat) : Rat) * muLo) : ℝ) ≤ (gammaBarRatCE106_9919 β : ℝ) := by exact_mod_cast hcert
  have h3 := (Real.le_log_iff_exp_le (gammaBarRatCE106_9919_pos_real (by omega) hβ106)).mpr (h1.trans h2)
  simpa only [Rat.cast_mul, Rat.cast_natCast, mul_comm] using h3

/-- Instant linear-integer `dBeta` verifier via `lnGbCENat106`! -/
private def dBeta9919NatCheck (β muLoNum dHiNum : Nat) (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ β then decide (s * (lnGbCENat106 s + 136449) ≤ s * (s - 1) * muLoNum + dHiNum)
  else true

private theorem dBeta9919_of_natCheck {β muLoNum dHiNum : Nat} (hβ : 2 ≤ β) (hβ106 : β ≤ 106)
    (hmuLo : ((muLoNum : Rat) / 16777216 : ℝ) ≤ muBeta gammaBarRatCE106_9919 β)
    (hchk : (List.range (β + 1)).all (dBeta9919NatCheck β muLoNum dHiNum) = true) :
    dBeta gammaBarRatCE106_9919 β ≤ (((dHiNum : Rat) / 16777216 : Rat) : ℝ) := by
  have haux : ∀ t ≤ β, dBetaAux gammaBarRatCE106_9919 β t ≤ (((dHiNum : Rat) / 16777216 : Rat) : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp only [dBetaAux]; positivity
    | succ t ih =>
      cases t with
      | zero => intro _; simp only [dBetaAux]; positivity
      | succ t' =>
        intro ht
        simp only [dBetaAux]
        refine max_le (ih (by omega)) ?_
        unfold blockDefect
        refine max_le (by positivity) ?_
        let s : Nat := t' + 2
        have hs2 : 2 ≤ s := by omega
        have hsβ : s ≤ β := ht
        have hs_check := List.all_eq_true.mp hchk s (List.mem_range.mpr (by omega))
        unfold dBeta9919NatCheck at hs_check
        simp only [hs2, hsβ, and_self, ↓reduceIte] at hs_check
        have hnat := of_decide_eq_true hs_check
        have hnatR : (s : ℝ) * ((lnGbCENat106 s + 136449 : Nat) : ℝ) ≤
            (s : ℝ) * ((s - 1 : Nat) : ℝ) * (muLoNum : ℝ) + (dHiNum : ℝ) := by exact_mod_cast hnat
        have hlog := log_gammaBarRatCE106_9919_le hs2 (hsβ.trans hβ106)
        have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
        have h1 : (s : ℝ) * Real.log (gammaBarRatCE106_9919 s : ℝ) ≤
            ((s : ℝ) * ((lnGbCENat106 s + 136449 : Nat) : ℝ)) / 16777216 := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog hs_nn
        have h2 : (s : ℝ) * (((s - 1 : Nat) : ℝ) * ((muLoNum : ℝ) / 16777216)) ≤
            (s : ℝ) * (((s - 1 : Nat) : ℝ) * muBeta gammaBarRatCE106_9919 β) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hs_nn
          simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hmuLo
        have hnatD : ((s : ℝ) * ((lnGbCENat106 s + 136449 : Nat) : ℝ)) / 16777216 ≤
            (s : ℝ) * (((s - 1 : Nat) : ℝ) * ((muLoNum : ℝ) / 16777216)) + (dHiNum : ℝ) / 16777216 := by
          linarith only [hnatR]
        have hgoal_cast : (((dHiNum : Rat) / 16777216 : Rat) : ℝ) = (dHiNum : ℝ) / 16777216 := by push_cast; rfl
        rw [hgoal_cast]
        change (s : ℝ) * (Real.log (gammaBarRatCE106_9919 s : ℝ) -
            ((s - 1 : Nat) : ℝ) * muBeta gammaBarRatCE106_9919 β) ≤ (dHiNum : ℝ) / 16777216
        rw [mul_sub]
        linarith only [h1, h2, hnatD]
  exact haux β le_rfl

private theorem dBeta9919_32_all :
    (List.range 33).all (dBeta9919NatCheck 32 871002 94642325) = true := by decide

private theorem dBeta9919_104_all :
    (List.range 105).all (dBeta9919NatCheck 104 423837 632292916) = true := by decide

private theorem muLo_ce106_9919_32 :
    ((871002 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE106_9919 32 :=
  muBeta_ge_of_expUpper (by decide) (by decide) (by norm_num) 8 2 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE106_9919, gammaBarCENum106, gammaBarCENum96,
      gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muLo_ce106_9919_104 :
    ((423837 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE106_9919 104 :=
  muBeta_ge_of_expUpper (by decide) (by decide) (by norm_num) 8 2 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE106_9919, gammaBarCENum106,
      Finset.sum_range_succ, Nat.factorial])

theorem betaCert_ce106_9919_32 : BetaCertCE106_9919 32 (871003 / 16777216) (94642325 / 16777216) where
  hβ := by decide
  hmuHi_nn := by norm_num
  hdHi_nn := by norm_num
  hmuHi := muBeta_le_of_cert_scaled gammaBarRatCE106_9919 (by decide)
    (by unfold gammaBarRatCE106_9919 gammaBarCENum106 gammaBarCENum96 gammaBarCENum64 gammaBarCENum; norm_num)
    (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE106_9919, gammaBarCENum106, gammaBarCENum96,
      gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
  hdHi := dBeta9919_of_natCheck (by decide) (by decide) (by simpa using muLo_ce106_9919_32) dBeta9919_32_all

theorem betaCert_ce106_9919_104 : BetaCertCE106_9919 104 (423838 / 16777216) (632292916 / 16777216) where
  hβ := by decide
  hmuHi_nn := by norm_num
  hdHi_nn := by norm_num
  hmuHi := muBeta_le_of_cert_scaled gammaBarRatCE106_9919 (by decide)
    (by unfold gammaBarRatCE106_9919 gammaBarCENum106; norm_num)
    (by norm_num) 8 3
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE106_9919, gammaBarCENum106,
      Finset.sum_range_succ, Nat.factorial])
  hdHi := dBeta9919_of_natCheck (by decide) (by decide) (by simpa using muLo_ce106_9919_104) dBeta9919_104_all

theorem muBeta_ce106_9919_104_le_32 :
    muBeta gammaBarRatCE106_9919 104 ≤ muBeta gammaBarRatCE106_9919 32 := by
  have h1 := betaCert_ce106_9919_104.hmuHi
  have h2 := muLo_ce106_9919_32
  have h3 : ((423838 / 16777216 : Rat) : ℝ) ≤ ((871002 / 16777216 : Rat) : ℝ) := by norm_num
  linarith

private theorem c1_fpsd104_1024 :
    (1 - 1 / (bkzNGS 1024 32 : ℝ)) ^ SD_TOURS1 ≤ ((1 / 773739 : Rat) : ℝ) := by
  have hN : bkzNGS 1024 32 = 266 := by decide
  rw [hN]; unfold SD_TOURS1
  exact cT_cert_log (N := 266) (T := 3600) (by decide) (rLog := 37664 / 10000000) (cT_hi := 1 / 773739)
    (by norm_num) (by norm_num) 6 0 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
    8 4 (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

private theorem c2_fpsd104_1024 :
    (1 - 1 / (bkzNGS 1024 104 : ℝ)) ^ SD_TOURS2 ≤ ((1 / 26832 : Rat) : ℝ) := by
  have hN : bkzNGS 1024 104 = 26 := by decide
  rw [hN]; unfold SD_TOURS2
  exact cT_cert_log (N := 26) (T := 260) (by decide) (rLog := 392207 / 10000000) (cT_hi := 1 / 26832)
    (by norm_num) (by norm_num) 6 0 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
    8 4 (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

/-- Uniform two-stage progressive Hermite quality certificate for `gammaBarRatCE106_9919`. -/
theorem target_fpsd104_dim1024 :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      progBkzHermiteBound gammaBarRatCE106_9919 (99 / 100) k 32 SD_TOURS1 104 SD_TOURS2 ≤
        (416978 : ℝ) / (1 : ℝ) := by
  intro k hk1 hkn
  by_cases hk1_eq : k = 1
  · subst hk1_eq; simp [progBkzHermiteBound]
  · by_cases hk104 : k ≤ 104
    · have hmono := gammaBarRatCE106_9919_mono hk1 hk104 (by decide)
      have hsmall : gammaBarRatCE106_9919 104 ≤ (416978 : Rat) ^ 2 := by
        unfold gammaBarRatCE106_9919 gammaBarCENum106; norm_num
      have hsq : (gammaBarRatCE106_9919 k : ℝ) ≤ (416978 : ℝ) ^ 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr (hmono.trans hsmall); simpa using h'
      have hsqrt : Real.sqrt (gammaBarRatCE106_9919 k : ℝ) ≤ (416978 : ℝ) / 1 := by
        rw [div_one]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
      simpa [progBkzHermiteBound, hk1_eq, hk104] using hsqrt
    · have hk_gt : 105 ≤ k := by omega
      have hcf1 : 1 - 1 / (bkzNGS k 32 : ℝ) ≤ 1 - 1 / (bkzNGS 1024 32 : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k 32 : ℝ) := by exact_mod_cast bkzNGS_pos k 32
        have h2 : (bkzNGS k 32 : ℝ) ≤ (bkzNGS 1024 32 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 32) hkn
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow1 : (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 ≤ ((1 / 773739 : Rat) : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 32) hcf1 SD_TOURS1).trans c1_fpsd104_1024
      have hcf2 : 1 - 1 / (bkzNGS k 104 : ℝ) ≤ 1 - 1 / (bkzNGS 1024 104 : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k 104 : ℝ) := by exact_mod_cast bkzNGS_pos k 104
        have h2 : (bkzNGS k 104 : ℝ) ≤ (bkzNGS 1024 104 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 104) hkn
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow2 : (1 - 1 / (bkzNGS k 104 : ℝ)) ^ SD_TOURS2 ≤ ((1 / 26832 : Rat) : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 104) hcf2 SD_TOURS2).trans c2_fpsd104_1024
      set muHi1 : Rat := 871003 / 16777216
      set muHi2 : Rat := 423838 / 16777216
      set muLo2 : Rat := 423837 / 16777216
      set dHi2  : Rat := 632292916 / 16777216
      set c1_hi : Rat := 1 / 773739
      set c2_hi : Rat := 1 / 26832
      set A : Rat := muHi2 + c2_hi * (c1_hi * (39467 / 262144) + (muHi1 - muLo2))
      set M : Rat := 129407882 / 10000000
      have hconv : (((k - 1 : Nat) : Rat) * A + dHi2 / (k : Rat)) / 2 ≤ M := by
        have hkm1 : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by rw [Nat.cast_sub hk1]; simp
        have hlo_q : (104 : Rat) * A + dHi2 / 105 ≤ 2 * M := by dsimp only [A, M, muHi1, muHi2, muLo2, dHi2, c1_hi, c2_hi]; norm_num
        have hhi_q : (1023 : Rat) * A + dHi2 / 1024 ≤ 2 * M := by dsimp only [A, M, muHi1, muHi2, muLo2, dHi2, c1_hi, c2_hi]; norm_num
        have hkR_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 0 < k)
        have ha_nn : (0 : Rat) ≤ (k : Rat) - 105 := by
          have h105 : (105 : Rat) ≤ (k : Rat) := by exact_mod_cast hk_gt
          linarith
        have hb_nn : (0 : Rat) ≤ 1024 - (k : Rat) := by
          have h1024 : (k : Rat) ≤ 1024 := by exact_mod_cast hkn
          linarith
        have hrecip : (919 : Rat) * (1 / (k : Rat)) ≤ ((k : Rat) - 105) * (1 / 1024) + (1024 - (k : Rat)) * (1 / 105) := by
          rw [← sub_nonneg]
          have heq : (((k : Rat) - 105) * (1 / 1024) + (1024 - (k : Rat)) * (1 / 105)) - 919 * (1 / (k : Rat)) =
              ((k : Rat) - 105) * (1024 - (k : Rat)) * 919 / ((k : Rat) * 1024 * 105) := by
            field_simp [hkR_pos.ne']; ring
          rw [heq]; exact div_nonneg (mul_nonneg (mul_nonneg ha_nn hb_nn) (by norm_num)) (by positivity)
        have hlin : (919 : Rat) * (((k : Rat) - 1) * A) =
            ((k : Rat) - 105) * ((1023 : Rat) * A) + (1024 - (k : Rat)) * ((104 : Rat) * A) := by ring
        have hd_nn : (0 : Rat) ≤ dHi2 := by dsimp only [dHi2]; norm_num
        have hd_mul := mul_le_mul_of_nonneg_left hrecip hd_nn
        have hcomb : (919 : Rat) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) ≤
            ((k : Rat) - 105) * ((1023 : Rat) * A + dHi2 / 1024) + (1024 - (k : Rat)) * ((104 : Rat) * A + dHi2 / 105) := by
          have heqL : (919 : Rat) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) =
              (919 : Rat) * (((k : Rat) - 1) * A) + dHi2 * ((919 : Rat) * (1 / (k : Rat))) := by ring
          have heqR : ((k : Rat) - 105) * ((1023 : Rat) * A + dHi2 / 1024) + (1024 - (k : Rat)) * ((104 : Rat) * A + dHi2 / 105) =
              (((k : Rat) - 105) * ((1023 : Rat) * A) + (1024 - (k : Rat)) * ((104 : Rat) * A)) +
                dHi2 * (((k : Rat) - 105) * (1 / 1024) + (1024 - (k : Rat)) * (1 / 105)) := by ring
          linarith only [heqL, heqR, hlin, hd_mul]
        have hrhs : ((k : Rat) - 105) * ((1023 : Rat) * A + dHi2 / 1024) +
            (1024 - (k : Rat)) * ((104 : Rat) * A + dHi2 / 105) ≤ 919 * (2 * M) := by
          have h1 := mul_le_mul_of_nonneg_left hhi_q ha_nn
          have h2 := mul_le_mul_of_nonneg_left hlo_q hb_nn
          linarith
        rw [hkm1]; linarith
      have harg_le :
          ((((k : ℝ) - 1) * muBeta gammaBarRatCE106_9919 104 +
            dBeta gammaBarRatCE106_9919 104 / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 104 : ℝ)) ^ SD_TOURS2 *
              ((1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) +
                (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104))) / 2) ≤ (M : ℝ) := by
        have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have h1 := mul_le_mul_of_nonneg_left betaCert_ce106_9919_104.hmuHi hkm1_nn
        have h2 : dBeta gammaBarRatCE106_9919 104 / (k : ℝ) ≤ (dHi2 : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right betaCert_ce106_9919_104.hdHi (by positivity)
        have hsl : lllLogSlope (99 / 100) ≤ ((39467 / 262144 : Rat) : ℝ) := by
          have h0 := lllLogSlope_99_100_le; push_cast at h0 ⊢; linarith
        have hsl_nn := lllLogSlope_nonneg (δ := 99 / 100) (by norm_num) (by norm_num)
        have hinner : (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) +
            (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104) ≤
            (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
          have ha := mul_le_mul hpow1 hsl hsl_nn (by positivity)
          have hb := betaCert_ce106_9919_32.hmuHi
          have hc := muLo_ce106_9919_104
          linarith
        have hinner_nn : 0 ≤ (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) +
            (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104) := by
          have h1' : 0 ≤ (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) :=
            mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k 32) _) hsl_nn
          linarith [muBeta_ce106_9919_104_le_32]
        have h3 : ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 104 : ℝ)) ^ SD_TOURS2 *
            ((1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) +
              (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104)) ≤
            ((k : ℝ) - 1) * (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          have hmul := mul_le_mul hpow2 hinner hinner_nn (by positivity)
          have := mul_le_mul_of_nonneg_left hmul hkm1_nn
          linarith
        have hconvR : ((((k : ℝ) - 1) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hconv
          have hkm1 : (((k - 1 : Nat) : Rat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hkm1] using h'
        have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          dsimp only [A]; push_cast; ring
        rw [hAR] at hconvR; linarith
      have hexp_M : Real.exp (M : ℝ) ≤ (416978 : ℝ) / 1 := by
        have h1 : Real.exp (M : ℝ) ≤ (expUpperRat 10 4 M : ℝ) :=
          exp_le_expUpperRat (by dsimp only [M]; norm_num) 10 4 (by decide) (by dsimp only [M]; norm_num)
        have h2 : expUpperRat 10 4 M ≤ (416978 : Rat) / 1 := by
          dsimp only [M]
          norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
        have h2R : (expUpperRat 10 4 M : ℝ) ≤ (416978 : ℝ) / 1 := by
          have h' := (Rat.cast_le (K := ℝ)).mpr h2; simpa using h'
        exact h1.trans h2R
      have hT1_ne : SD_TOURS1 ≠ 0 := by decide
      unfold progBkzHermiteBound
      rw [ite_eq_right hk1_eq, ite_eq_right hk104, ite_eq_right hT1_ne]
      exact (Real.exp_le_exp.mpr harg_le).trans hexp_M

-- =====================================================================
-- 4. Direct `bD (gramMat R)` Gauss–Seidel Convergence → `HermiteShortVector`
-- =====================================================================

/-- Normalized log prefix Gram determinant `g̃(R, r) = log(bD R r) - (r / k) * log(bD R k)`. -/
noncomputable def fpGTilde {k : Nat} (R : Fin k → Fin k → Int) (r : Nat) : ℝ :=
  Real.log (bD (gramMat R) r : ℝ) - ((r : ℝ) / (k : ℝ)) * Real.log (bD (gramMat R) k : ℝ)

private theorem fpGTilde_zero {k : Nat} (R : Fin k → Fin k → Int) : fpGTilde R 0 = 0 := by
  unfold fpGTilde
  have h0 : bD (gramMat R) 0 = 1 := by unfold bD; simp
  simp [h0]

private theorem fpGTilde_full {k : Nat} (hk : 1 ≤ k) (R : Fin k → Fin k → Int) : fpGTilde R k = 0 := by
  unfold fpGTilde
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_self hk0, one_mul, sub_self]

private theorem fpGTilde_mono {k : Nat} {R R' : Fin k → Fin k → Int}
    (hdet' : (Matrix.of R').det ≠ 0) (hfull : bD (gramMat R') k = bD (gramMat R) k)
    {r : Nat} (hr : r ≤ k) (hble : bD (gramMat R') r ≤ bD (gramMat R) r) :
    fpGTilde R' r ≤ fpGTilde R r := by
  unfold fpGTilde
  rw [hfull]
  have hp' : (0 : ℝ) < (bD (gramMat R') r : ℝ) := by exact_mod_cast bD_gram_pos R' hdet' hr
  have hlog : Real.log (bD (gramMat R') r : ℝ) ≤ Real.log (bD (gramMat R) r : ℝ) :=
    Real.log_le_log hp' (by exact_mod_cast hble)
  linarith

private theorem bD_full_eq_of_sameRowLat {k : Nat} {A B : Fin k → Fin k → Int}
    (hlat : SameRowLat A B) : bD (gramMat A) k = bD (gramMat B) k := by
  have hA : bD (gramMat A) k = (Matrix.of A).det ^ 2 := by
    have h1 : bD (gramMat A) k = (Matrix.of A * (Matrix.of A)ᵀ).det := by
      unfold bD gramMat; rw [dite_eq_left le_rfl]
      refine congrArg Matrix.det ?_; ext i j; rfl
    rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
  have hB : bD (gramMat B) k = (Matrix.of B).det ^ 2 := by
    have h1 : bD (gramMat B) k = (Matrix.of B * (Matrix.of B)ᵀ).det := by
      unfold bD gramMat; rw [dite_eq_left le_rfl]
      refine congrArg Matrix.det ?_; ext i j; rfl
    rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hA, hB, det_sq_eq_of_sameRowLat hlat]

/-- Initial LLL defect bound directly from `FPCholeskyInv R MU D k FP_P alpha` with `alpha ≤ 50 / 37`:
`fpGTilde R r ≤ lllLogSlope (99 / 100) * martingaleWeight k r` for all `r ≤ k`. -/
theorem fpGTilde_initial_lll_le {k : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hk : 1 ≤ k) (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha50 : alpha ≤ 50 / 37) :
    ∀ r ≤ k, fpGTilde R r ≤ lllLogSlope (99 / 100) * martingaleWeight k r := by
  intro r hr
  have hdet := hinv.hdet
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog_bD : ∀ m (hm : m ≤ k),
      Real.log (bD (gramMat R) m : ℝ) = ∑ i ∈ Finset.range m, Real.log (gsSqR R i) := fun m hm => by
    have hprod : (bD (gramMat R) m : ℝ) = ∏ i ∈ Finset.range m, gsSqR R i := by
      have hq := bD_eq_prod_gsSqQ R hdet hm
      have hR : (bD (gramMat R) m : ℝ) = ∏ i : Fin m, (gsSqQ R i.val (by omega) : ℝ) := by
        have hc := congrArg (fun q : ℚ => (q : ℝ)) hq
        simpa only [Rat.cast_intCast, Rat.cast_prod] using hc
      rw [hR, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ => (gsSqR_eq R (by omega)).symm
    rw [hprod, Real.log_prod (fun i hi => (gsSqR_pos R hdet (by have := Finset.mem_range.mp hi; omega)).ne')]
  have haR_le : (alpha : ℝ) ≤ (50 : ℝ) / 37 := by
    have h' := Rat.cast_le (K := ℝ).mpr ha50; simpa using h'
  have haR_pos : (0 : ℝ) < (alpha : ℝ) := by
    have h' : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast hinv.halpha_ge
    linarith
  have hpair : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Ico r k,
      Real.log (gsSqR R i) - Real.log (gsSqR R j) ≤ ((j - i : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) := by
    intro i hi j hj
    have hir := Finset.mem_range.mp hi
    have hjm := (Finset.mem_Ico.mp hj).1
    have hjk := (Finset.mem_Ico.mp hj).2
    have h1 := fp_gsSqQ_ratio hinv (l := i) (j := j) (by omega) hjk
    have h2 : gsSqR R i ≤ ((50 : ℝ) / 37) ^ (j - i) * gsSqR R j := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R hjk]
      have h1R : (gsSqQ R i (by omega) : ℝ) ≤ (alpha : ℝ) ^ (j - i) * (gsSqQ R j hjk : ℝ) := by exact_mod_cast h1
      exact h1R.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ haR_pos.le haR_le _)
        (by exact_mod_cast (bStar_props R hdet j hjk).2.1.le))
    have h3 := Real.log_le_log (gsSqR_pos R hdet (by omega)) h2
    rw [Real.log_mul (by positivity) (gsSqR_pos R hdet hjk).ne', Real.log_pow] at h3
    linarith
  have hsum_split : Real.log (bD (gramMat R) k : ℝ) =
      (∑ i ∈ Finset.range r, Real.log (gsSqR R i)) + ∑ j ∈ Finset.Ico r k, Real.log (gsSqR R j) := by
    rw [hlog_bD k le_rfl, Finset.sum_range_add_sum_Ico _ hr]
  have hdiff_eq : (k : ℝ) * fpGTilde R r =
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, (Real.log (gsSqR R i) - Real.log (gsSqR R j)) := by
    unfold fpGTilde
    rw [hlog_bD r hr, hsum_split]
    have h1 : (k : ℝ) * ((∑ i ∈ Finset.range r, Real.log (gsSqR R i)) -
        ((r : ℝ) / (k : ℝ)) * ((∑ i ∈ Finset.range r, Real.log (gsSqR R i)) + ∑ j ∈ Finset.Ico r k, Real.log (gsSqR R j))) =
        ((k - r : Nat) : ℝ) * (∑ i ∈ Finset.range r, Real.log (gsSqR R i)) -
        (r : ℝ) * (∑ j ∈ Finset.Ico r k, Real.log (gsSqR R j)) := by
      rw [Nat.cast_sub hr]; field_simp [hk_pos.ne']; ring
    rw [h1]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have hsum_ji : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, ((j - i : Nat) : ℝ)) =
      (k : ℝ) * (martingaleWeight k r / 2) := by
    have hnat2 : 2 * (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, (j - i)) = k * (r * (k - r)) := by
      have hcast : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Ico r k, (j - i : Int) = (j : Int) - (i : Int) := fun i hi j hj => by
        have := Finset.mem_range.mp hi; have := (Finset.mem_Ico.mp hj).1; omega
      suffices hI : 2 * (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, ((j - i : Nat) : Int)) =
          (k : Int) * ((r : Int) * ((k - r : Nat) : Int)) by exact_mod_cast hI
      have hsum_j : 2 * (∑ j ∈ Finset.Ico r k, (j : Int)) = ((k - r : Nat) : Int) * ((k : Int) + (r : Int) - 1) := by
        have hfull : 2 * (∑ j ∈ Finset.range k, j) = k * (k - 1) := by
          have := Finset.sum_range_id_mul_two k; omega
        have hlo : 2 * (∑ j ∈ Finset.range r, j) = r * (r - 1) := by
          have := Finset.sum_range_id_mul_two r; omega
        have hadd := Finset.sum_range_add_sum_Ico (fun j : Nat => j) hr
        have hI1 : 2 * (∑ j ∈ Finset.range k, (j : Int)) = (k : Int) * ((k : Int) - 1) := by
          have hk1' : 1 ≤ k := hk
          have h' : (2 * ∑ j ∈ Finset.range k, j : Int) = (k * (k - 1) : Nat) := by exact_mod_cast hfull
          rw [Nat.cast_mul, Nat.cast_sub hk1'] at h'; push_cast at h' ⊢; linarith
        have hI2 : 2 * (∑ j ∈ Finset.range r, (j : Int)) = (r : Int) * ((r : Int) - 1) := by
          rcases Nat.eq_zero_or_pos r with rfl | hrp
          · simp
          · have h' : (2 * ∑ j ∈ Finset.range r, j : Int) = (r * (r - 1) : Nat) := by exact_mod_cast hlo
            rw [Nat.cast_mul, Nat.cast_sub hrp] at h'; push_cast at h' ⊢; linarith
        have hIadd : (∑ j ∈ Finset.range r, (j : Int)) + (∑ j ∈ Finset.Ico r k, (j : Int)) =
            ∑ j ∈ Finset.range k, (j : Int) := by
          have := congrArg Int.ofNat hadd
          simpa only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_sum] using this
        have hkr : ((k - r : Nat) : Int) = (k : Int) - (r : Int) := Int.ofNat_sub hr
        rw [hkr]; linarith [sq_nonneg ((k : Int) - (r : Int))]
      have hsum_i : 2 * (∑ i ∈ Finset.range r, (i : Int)) = (r : Int) * ((r : Int) - 1) := by
        rcases Nat.eq_zero_or_pos r with rfl | hrp
        · simp
        · have hlo : 2 * (∑ i ∈ Finset.range r, i) = r * (r - 1) := by have := Finset.sum_range_id_mul_two r; omega
          have h' : (2 * ∑ i ∈ Finset.range r, i : Int) = (r * (r - 1) : Nat) := by exact_mod_cast hlo
          rw [Nat.cast_mul, Nat.cast_sub hrp] at h'; push_cast at h' ⊢; linarith
      have hrew : ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, ((j - i : Nat) : Int) =
          (r : Int) * (∑ j ∈ Finset.Ico r k, (j : Int)) -
          ((k - r : Nat) : Int) * (∑ i ∈ Finset.range r, (i : Int)) := by
        have hcongr : ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, ((j - i : Nat) : Int) =
            ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, ((j : Int) - (i : Int)) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
            have := Finset.mem_range.mp hi; have := (Finset.mem_Ico.mp hj).1; omega
        rw [hcongr]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Finset.card_range, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      rw [hrew]; nlinarith
    have hR : 2 * (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, ((j - i : Nat) : ℝ)) =
        (k : ℝ) * ((r : ℝ) * ((k - r : Nat) : ℝ)) := by exact_mod_cast hnat2
    unfold martingaleWeight; linarith
  have hbound : (k : ℝ) * fpGTilde R r ≤ (k : ℝ) * (lllLogSlope (99 / 100) * martingaleWeight k r) := by
    rw [hdiff_eq]
    calc ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, (Real.log (gsSqR R i) - Real.log (gsSqR R j))
        ≤ ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, ((j - i : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair i hi j hj
      _ = (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, ((j - i : Nat) : ℝ)) * Real.log ((50 : ℝ) / 37) := by
          simp_rw [← Finset.sum_mul]
      _ = (k : ℝ) * (martingaleWeight k r / 2) * Real.log ((50 : ℝ) / 37) := by rw [hsum_ji]
      _ = (k : ℝ) * (lllLogSlope (99 / 100) * martingaleWeight k r) := by
          rw [lllLogSlope_99_100]; push_cast; ring
  exact le_of_mul_le_mul_left hbound hk_pos

private theorem primalBlockCE_le_9919 {k a stop : Nat} {R R' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (ha2 : a + 2 ≤ stop) (hstop : stop ≤ k) (hs106 : stop - a ≤ 106)
    (hce : PrimalBlockCE R R' a stop) :
    (bD (gramMat R') (a + 1) : ℝ) ≤
      (gammaBarRatCE106_9919 (stop - a) : ℝ) *
        (bD (gramMat R) a : ℝ) ^ ((((stop - a : Nat) : ℝ) - 1) / ((stop - a : Nat) : ℝ)) *
        (bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / ((stop - a : Nat) : ℝ)) := by
  have h1 := hce ha2 hstop hs106
  have hba_nn : (0 : ℝ) ≤ (bD (gramMat R) a : ℝ) := by exact_mod_cast (bD_gram_pos R hdet (by omega)).le
  have hbs_nn : (0 : ℝ) ≤ (bD (gramMat R) stop : ℝ) := by exact_mod_cast (bD_gram_pos R hdet hstop).le
  have hg_nn : (0 : ℝ) ≤ (gammaBarRatCE106 (stop - a) : ℝ) := (gammaBarRatCE106_pos_real (by omega) hs106).le
  have hcoef : ((100000 / 99939 : ℝ) * (gammaBarRatCE106 (stop - a) : ℝ)) ≤ (gammaBarRatCE106_9919 (stop - a) : ℝ) := by
    rw [gammaBarRatCE106_9919_eq_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) hg_nn
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hba_nn _)) (Real.rpow_nonneg hbs_nn _))

/-- One `FPPrimalStep` satisfies the exact `fpGTilde` Gauss–Seidel block inequality. -/
private theorem fpPrimalStep_gTilde_le {k beta a : Nat} {B0 R R1 : Fin k → Fin k → Int}
    (hβ2 : 2 ≤ beta) (hβ106 : beta ≤ 106) (ha : a + 1 < k)
    (hlat : SameRowLat R B0) (hstep : FPPrimalStep B0 beta a R R1) :
    let stop := min (a + beta) k
    let s := stop - a
    fpGTilde R1 (a + 1) ≤
      Real.log (gammaBarRatCE106_9919 s : ℝ) +
        (1 - 1 / (s : ℝ)) * fpGTilde R a + (1 / (s : ℝ)) * fpGTilde R stop := by
  intro stop s
  have hs2 : 2 ≤ s := by dsimp only [s, stop]; omega
  have hs106 : s ≤ 106 := by dsimp only [s, stop]; omega
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hdetR : (Matrix.of R).det ≠ 0 := det_ne_zero_of_sameRowLat (sameRowLat_trans' hlat (sameRowLat_symm hstep.hlat)) hstep.hdet
  have hfull : bD (gramMat R1) k = bD (gramMat R) k :=
    bD_full_eq_of_sameRowLat (sameRowLat_trans' hstep.hlat (sameRowLat_symm hlat))
  have hce := primalBlockCE_le_9919 hdetR (by omega) hstop_le hs106 hstep.hce
  have hb1_pos : (0 : ℝ) < (bD (gramMat R1) (a + 1) : ℝ) := by exact_mod_cast bD_gram_pos R1 hstep.hdet (by omega)
  have hba_pos : (0 : ℝ) < (bD (gramMat R) a : ℝ) := by exact_mod_cast bD_gram_pos R hdetR (by omega)
  have hbs_pos : (0 : ℝ) < (bD (gramMat R) stop : ℝ) := by exact_mod_cast bD_gram_pos R hdetR hstop_le
  have hg_pos : (0 : ℝ) < (gammaBarRatCE106_9919 s : ℝ) := gammaBarRatCE106_9919_pos_real (by omega) hs106
  have hlog := Real.log_le_log hb1_pos hce
  rw [Real.log_mul (mul_pos hg_pos (Real.rpow_pos_of_pos hba_pos _)).ne' (Real.rpow_pos_of_pos hbs_pos _).ne',
      Real.log_mul hg_pos.ne' (Real.rpow_pos_of_pos hba_pos _).ne',
      Real.log_rpow hba_pos, Real.log_rpow hbs_pos] at hlog
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstop_R : (stop : ℝ) = (a : ℝ) + (s : ℝ) := by
    have : stop = a + s := by dsimp only [s, stop]; omega
    exact_mod_cast this
  have hcoef1 : ((s : ℝ) - 1) / (s : ℝ) = 1 - 1 / (s : ℝ) := by field_simp [hs_ne]
  have hlin_k : (((a + 1 : Nat) : ℝ) / (k : ℝ)) =
      (1 - 1 / (s : ℝ)) * ((a : ℝ) / (k : ℝ)) + (1 / (s : ℝ)) * ((stop : ℝ) / (k : ℝ)) := by
    rw [hstop_R]; push_cast; field_simp [hs_ne, hk_ne]; ring
  have hlog' : Real.log (bD (gramMat R1) (a + 1) : ℝ) ≤
      Real.log (gammaBarRatCE106_9919 s : ℝ) +
        (1 - 1 / (s : ℝ)) * Real.log (bD (gramMat R) a : ℝ) +
        (1 / (s : ℝ)) * Real.log (bD (gramMat R) stop : ℝ) := by
    simpa only [s, stop, hcoef1] using hlog
  unfold fpGTilde
  rw [hfull, hlin_k]
  linarith only [hlog']

private theorem fpPrimalSweepPrefix_gs_inv {k beta : Nat} {B0 : Fin k → Fin k → Int}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ beta) (hβ106 : beta ≤ 106)
    {m : Nat} {R0 Rm : Fin k → Fin k → Int} (hm : m ≤ k - 1)
    (hlat0 : SameRowLat R0 B0) (hdet0 : (Matrix.of R0).det ≠ 0)
    (hpref : FPPrimalSweepPrefix B0 beta m R0 Rm)
    (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r ≤ k, fpGTilde R0 r ≤ gBar gammaBarRatCE106_9919 k beta r + c * martingaleWeight k r) :
    let c' := (1 - 1 / (bkzNGS k beta : ℝ)) * c
    SameRowLat Rm B0 ∧ (Matrix.of Rm).det ≠ 0 ∧
    (∀ r ≤ m, fpGTilde Rm r ≤ gBar gammaBarRatCE106_9919 k beta r + c' * martingaleWeight k r) ∧
    (∀ r ≤ k, min (m + beta) k ≤ r → bD (gramMat Rm) r ≤ bD (gramMat R0) r) := by
  let c' := (1 - 1 / (bkzNGS k beta : ℝ)) * c
  induction hpref with
  | zero R =>
    refine ⟨hlat0, hdet0, fun r hr => ?_, fun _ _ _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr; subst hr0
    simp [fpGTilde_zero, gBar_zero, martingaleWeight_zero]
  | @succ m R0 Rm Rm1 hprev hstep ih =>
    have hrec := ih (by omega) hlat0 hdet0 hinit
    have hfull_m : bD (gramMat Rm) k = bD (gramMat R0) k :=
      bD_full_eq_of_sameRowLat (sameRowLat_trans' hrec.1 (sameRowLat_symm hlat0))
    have hfull_m1 : bD (gramMat Rm1) k = bD (gramMat Rm) k :=
      bD_full_eq_of_sameRowLat (sameRowLat_trans' hstep.hlat (sameRowLat_symm hrec.1))
    refine ⟨hstep.hlat, hstep.hdet, fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stop := min (m + beta) k
        let s := blockLen k beta (m + 1)
        have hs_eq : stop - m = s := by dsimp only [stop, s, blockLen]; omega
        have hstop_eq' : m + s = stop := by dsimp only [stop, s, blockLen]; omega
        have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
        have hstep_gt := fpPrimalStep_gTilde_le hβ2 hβ106 (by omega) hrec.1 hstep
        dsimp only at hstep_gt
        have hleft := hrec.2.2.1 m le_rfl
        have hright : fpGTilde Rm stop ≤ gBar gammaBarRatCE106_9919 k beta stop + c * martingaleWeight k stop :=
          (fpGTilde_mono hrec.2.1 hfull_m (Nat.min_le_right _ _) (hrec.2.2.2 stop (Nat.min_le_right _ _) le_rfl)).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          linarith [(div_le_one hs_pos).mpr this]
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hstop_eq'' : m + blockLen k beta (m + 1) = stop := hstop_eq'
        have hsup' : Real.log (gammaBarRatCE106_9919 s : ℝ) +
            (1 - 1 / (s : ℝ)) * gBar gammaBarRatCE106_9919 k beta m +
            (1 / (s : ℝ)) * gBar gammaBarRatCE106_9919 k beta stop ≤
            gBar gammaBarRatCE106_9919 k beta (m + 1) := by
          have h := gBar_supersolution gammaBarRatCE106_9919 (k := k) (β := beta) (i := m + 1) hβ2 (Nat.succ_pos m) (by omega)
          simpa only [Nat.add_sub_cancel, hstop_eq''] using h
        have hmart' : (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k m +
            (1 / (s : ℝ)) * martingaleWeight k stop ≤
            (1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k (m + 1) := by
          have h := martingaleWeight_gs_step_le (k := k) (β := beta) (i := m + 1) hβ2 (Nat.succ_pos m) (by omega)
          simpa only [Nat.add_sub_cancel, hstop_eq''] using h
        have hstep_comb : fpGTilde Rm1 (m + 1) ≤
            Real.log (gammaBarRatCE106_9919 s : ℝ) +
              (1 - 1 / (s : ℝ)) * (gBar gammaBarRatCE106_9919 k beta m + c' * martingaleWeight k m) +
              (1 / (s : ℝ)) * (gBar gammaBarRatCE106_9919 k beta stop + c * martingaleWeight k stop) := by
          have h1 := mul_le_mul_of_nonneg_left hleft hw1_nn
          have h2 := mul_le_mul_of_nonneg_left hright hw2_nn
          have hstep_gt' : fpGTilde Rm1 (m + 1) ≤
              Real.log (gammaBarRatCE106_9919 s : ℝ) +
                (1 - 1 / (s : ℝ)) * fpGTilde Rm m + (1 / (s : ℝ)) * fpGTilde Rm stop := by
            simpa only [stop, hs_eq] using hstep_gt
          linarith
        have hcm := mul_le_mul_of_nonneg_left hmart' hc
        have hrearr :
            Real.log (gammaBarRatCE106_9919 s : ℝ) +
              (1 - 1 / (s : ℝ)) * (gBar gammaBarRatCE106_9919 k beta m + c' * martingaleWeight k m) +
              (1 / (s : ℝ)) * (gBar gammaBarRatCE106_9919 k beta stop + c * martingaleWeight k stop) =
            (Real.log (gammaBarRatCE106_9919 s : ℝ) + (1 - 1 / (s : ℝ)) * gBar gammaBarRatCE106_9919 k beta m +
              (1 / (s : ℝ)) * gBar gammaBarRatCE106_9919 k beta stop) +
              c * ((1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by dsimp only [c']; ring
        have hrhs : gBar gammaBarRatCE106_9919 k beta (m + 1) + c' * martingaleWeight k (m + 1) =
            gBar gammaBarRatCE106_9919 k beta (m + 1) + c * ((1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k (m + 1)) := by
          dsimp only [c']; ring
        linarith
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := hstep.hbD r (by omega) (Or.inl hr_le_m)
        exact (fpGTilde_mono hstep.hdet hfull_m1 (by omega) hdet_le).trans (hrec.2.2.1 r hr_le_m)
    · have hmin_prev : min (m + beta) k ≤ r := le_trans (by omega) hmin
      exact (hstep.hbD r hr (Or.inr (Or.inl hmin_prev))).trans (hrec.2.2.2 r hr hmin_prev)

private theorem fpPrimalTours_gs_inv {k beta T : Nat} {B0 R0 RT : Fin k → Fin k → Int}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ beta) (hβ106 : beta ≤ 106)
    (hlat0 : SameRowLat R0 B0) (hdet0 : (Matrix.of R0).det ≠ 0)
    (htours : FPPrimalTours B0 beta T R0 RT)
    (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hinit : ∀ r ≤ k, fpGTilde R0 r ≤ gBar gammaBarRatCE106_9919 k beta r + c0 * martingaleWeight k r) :
    SameRowLat RT B0 ∧ (Matrix.of RT).det ≠ 0 ∧
    (∀ r ≤ k, fpGTilde RT r ≤
      gBar gammaBarRatCE106_9919 k beta r + ((1 - 1 / (bkzNGS k beta : ℝ)) ^ T * c0) * martingaleWeight k r) := by
  induction htours with
  | zero R => exact ⟨hlat0, hdet0, by simpa only [pow_zero, one_mul] using hinit⟩
  | @step T R0 RT RT1 hprev htour ih =>
    have hih := ih hlat0 hdet0 hinit
    have hc_nn : 0 ≤ (1 - 1 / (bkzNGS k beta : ℝ)) ^ T * c0 :=
      mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k beta) T) hc0
    have hsw := fpPrimalSweepPrefix_gs_inv hk2 hβ2 hβ106 le_rfl hih.1 hih.2.1 htour _ hc_nn hih.2.2
    refine ⟨hsw.1, hsw.2.1, fun r hr => ?_⟩
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · rw [fpGTilde_full (by omega), gBar_full, martingaleWeight_full]; simp
    · have h1 := hsw.2.2.1 r (by omega)
      have hpow : (1 - 1 / (bkzNGS k beta : ℝ)) * ((1 - 1 / (bkzNGS k beta : ℝ)) ^ T * c0) =
          (1 - 1 / (bkzNGS k beta : ℝ)) ^ (T + 1) * c0 := by rw [pow_succ]; ring
      simpa only [hpow] using h1

/-- Converts a bound on `bD (gramMat R_out) 1` into `HermiteShortVector a b basis (R_out 0)`. -/
theorem hermiteShortVector_of_bD_one_le {k a b : Nat} (hk : 1 ≤ k) (basis : Basis k)
    {R_out : Fin k → Fin k → Int} (hdet : basis.det ≠ 0)
    (hlat : SameRowLat R_out (fun r c => basis c r))
    (C : ℝ) (hC_nn : 0 ≤ C)
    (hbD1_le : (bD (gramMat R_out) 1 : ℝ) ≤ C ^ 2 * (bD (gramMat R_out) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
    (hC_le : C ≤ (a : ℝ) / (b : ℝ)) :
    HermiteShortVector a b basis (R_out ⟨0, hk⟩) := by
  let B0 : Fin k → Fin k → Int := fun r c => basis c r
  have hB0_mat : Matrix.of B0 = basis.transpose := by ext r c; rfl
  have hdet0 : (Matrix.of B0).det ≠ 0 := by rw [hB0_mat, Matrix.det_transpose]; exact hdet
  have hdet_out : (Matrix.of R_out).det ≠ 0 := det_ne_zero_of_sameRowLat hlat hdet0
  have hbD1_eq : bD (gramMat R_out) 1 = squaredNorm (R_out ⟨0, hk⟩) := by
    unfold bD gramMat squaredNorm
    rw [dite_eq_left hk, Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.val_zero]
    exact Finset.sum_congr rfl fun c _ => (sq _).symm
  have hbDk_eq : (bD (gramMat R_out) k : ℝ) = (|basis.det| : ℝ) ^ 2 := by
    have h1 := bD_full_eq_of_sameRowLat hlat
    have h2 : bD (gramMat B0) k = basis.det ^ 2 := by
      have h3 : bD (gramMat B0) k = (Matrix.of B0 * (Matrix.of B0)ᵀ).det := by
        unfold bD gramMat; rw [dite_eq_left le_rfl]
        refine congrArg Matrix.det ?_; ext i j; rfl
      rw [h3, Matrix.det_mul, Matrix.det_transpose, hB0_mat, Matrix.det_transpose, sq]
    rw [h1, h2]; push_cast; rw [sq_abs]
  have hnz : R_out ⟨0, hk⟩ ≠ 0 := by
    intro h0
    have hsq0 : bD (gramMat R_out) 1 = 0 := by
      rw [hbD1_eq, h0]; unfold squaredNorm; simp
    have hpos := bD_gram_pos R_out hdet_out hk
    omega
  have hin : InLattice basis (R_out ⟨0, hk⟩) := by
    choose V hV using hlat.2
    refine ⟨fun i => V ⟨0, hk⟩ i, fun c => ?_⟩
    have hc := hV ⟨0, hk⟩ c
    simpa only [B0, mul_comm] using hc
  refine ⟨hnz, hin, ?_⟩
  unfold HermiteLengthBound
  have hdet_pos : (0 : ℝ) ≤ (|basis.det| : ℝ) := by positivity
  have hrpow : ((|basis.det| : ℝ) ^ 2) ^ ((1 : ℝ) / (k : ℝ)) = ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    rw [← Real.rpow_natCast (|basis.det| : ℝ) 2, ← Real.rpow_mul hdet_pos,
        ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hdet_pos]
    congr 1; ring
  rw [hbD1_eq, hbDk_eq, hrpow, ← mul_pow] at hbD1_le
  have hsqrt : Real.sqrt (squaredNorm (R_out ⟨0, hk⟩) : ℝ) ≤ C * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by
    calc Real.sqrt (squaredNorm (R_out ⟨0, hk⟩) : ℝ)
        ≤ Real.sqrt ((C * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2) := Real.sqrt_le_sqrt hbD1_le
      _ = C * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := Real.sqrt_sq (mul_nonneg hC_nn (Real.rpow_nonneg hdet_pos _))
  exact hsqrt.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hdet_pos _))

/-- **Unified `dim-1024` Hermite-SVP Quality Theorem (`gamma = 416978 / 1`)**:
Maps `run_fpsd_core`'s exact output across ALL three regimes (`k = 1`, `2 ≤ k ≤ 104`, `104 < k ≤ 1024`)
directly to `HermiteShortVector 416978 1 basis (R_out ⟨0, hk⟩)`! -/
theorem fpsd_hermiteShortVector_dim1024 {k : Nat} (hk : 1 ≤ k) (hkN : k ≤ 1024)
    (basis : Basis k) (hdet : basis.det ≠ 0) {alpha : ℚ} (ha50 : alpha ≤ 50 / 37)
    {R_out : Fin k → Fin k → Int}
    (hlat_out : SameRowLat R_out (fun r c => basis c r))
    (hc1 : k = 1 → R_out = (fun r c => basis c r))
    (hc2 : 2 ≤ k → k ≤ 104 → ∃ R_lll : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧ (Matrix.of R_out).det ≠ 0 ∧
      PrimalBlockCE R_lll R_out 0 k)
    (hc3 : 104 < k → ∃ R_lll R_mid : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧
      (∃ MU0 D0, FPCholeskyInv R_lll MU0 D0 k FP_P alpha) ∧
      FPPrimalTours (fun r c => basis c r) 32 SD_TOURS1 R_lll R_mid ∧
      FPPrimalTours (fun r c => basis c r) 104 SD_TOURS2 R_mid R_out) :
    HermiteShortVector 416978 1 basis (R_out ⟨0, hk⟩) := by
  have hgk := target_fpsd104_dim1024 k hk hkN
  by_cases hk1 : k = 1
  · subst hk1
    exact hermiteShortVector_of_bD_one_le le_rfl basis hdet hlat_out 1 zero_le_one
      (by simp) (by norm_num)
  · have hk2 : 2 ≤ k := by omega
    by_cases hk104 : k ≤ 104
    · obtain ⟨R_lll, hlat_lll, hdet_lll, _, hce⟩ := hc2 hk2 hk104
      have hce' := primalBlockCE_le_9919 hdet_lll (by omega) le_rfl (by omega) hce
      simp only [Nat.zero_add, Nat.sub_zero] at hce'
      have h0 : bD (gramMat R_lll) 0 = 1 := by unfold bD; simp
      have hfull : bD (gramMat R_lll) k = bD (gramMat R_out) k :=
        bD_full_eq_of_sameRowLat (sameRowLat_trans' hlat_lll (sameRowLat_symm hlat_out))
      rw [h0, hfull] at hce'
      simp only [Int.cast_one, Real.one_rpow, mul_one] at hce'
      have hg_nn : (0 : ℝ) ≤ (gammaBarRatCE106_9919 k : ℝ) := (gammaBarRatCE106_9919_pos_real hk (by omega)).le
      have hsmall : Real.sqrt (gammaBarRatCE106_9919 k : ℝ) ≤ (416978 : ℝ) / 1 := by
        simpa [progBkzHermiteBound, hk1, hk104] using hgk
      exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out
        (Real.sqrt (gammaBarRatCE106_9919 k : ℝ)) (Real.sqrt_nonneg _)
        (by rw [Real.sq_sqrt hg_nn]; exact hce') hsmall
    · have hk_gt : 104 < k := by omega
      obtain ⟨R_lll, R_mid, hlat_lll, hdet_lll, ⟨MU0, D0, hinv0⟩, htoursA, htoursB⟩ := hc3 hk_gt
      have hlll_init := fpGTilde_initial_lll_le hk hinv0 ha50
      have hgb32_ge1 : (1 : ℝ) ≤ (gammaBarRatCE106_9919 32 : ℝ) := by
        exact_mod_cast gammaBarRatCE106_9919_ge_one (by decide) (by decide)
      have hinit1 : ∀ r ≤ k, fpGTilde R_lll r ≤
          gBar gammaBarRatCE106_9919 k 32 r + lllLogSlope (99 / 100) * martingaleWeight k r := fun r hr => by
        have h1 := hlll_init r hr
        have h2 := gBar_nonneg (gammaBarRat := gammaBarRatCE106_9919) (k := k) (by decide) hgb32_ge1 r
        linarith
      have hA := fpPrimalTours_gs_inv hk2 (by decide) (by decide) hlat_lll hdet_lll htoursA
        (lllLogSlope (99 / 100)) (lllLogSlope_nonneg (by norm_num) (by norm_num)) hinit1
      have hd_mono : dBeta gammaBarRatCE106_9919 32 ≤ dBeta gammaBarRatCE106_9919 104 :=
        dBeta_mono_of_mu_anti gammaBarRatCE106_9919 (by decide) muBeta_ce106_9919_104_le_32
      let c2_init : ℝ := (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) +
        (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104)
      have hc2_nn : 0 ≤ c2_init := by
        dsimp only [c2_init]
        have h1 : 0 ≤ (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) :=
          mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k 32) _) (lllLogSlope_nonneg (by norm_num) (by norm_num))
        linarith [muBeta_ce106_9919_104_le_32]
      have hinit2 : ∀ r ≤ k, fpGTilde R_mid r ≤ gBar gammaBarRatCE106_9919 k 104 r + c2_init * martingaleWeight k r := by
        intro r hr
        have h1 := hA.2.2 r hr
        have hg_diff : gBar gammaBarRatCE106_9919 k 32 r ≤ gBar gammaBarRatCE106_9919 k 104 r +
            (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104) * martingaleWeight k r := by
          unfold gBar; split_ifs
          · have hdm := mul_le_mul_of_nonneg_left hd_mono (by positivity : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ))
            have hmul : (r : ℝ) / (k : ℝ) * dBeta gammaBarRatCE106_9919 32 = dBeta gammaBarRatCE106_9919 32 * (r : ℝ) / (k : ℝ) := by ring
            have hmul2 : (r : ℝ) / (k : ℝ) * dBeta gammaBarRatCE106_9919 104 = dBeta gammaBarRatCE106_9919 104 * (r : ℝ) / (k : ℝ) := by ring
            linarith only [hdm, hmul, hmul2]
          · rw [show r = k by omega, martingaleWeight_full]; linarith only []
        dsimp only [c2_init]; linarith
      have hB := fpPrimalTours_gs_inv hk2 (by decide) (by decide) hA.1 hA.2.1 htoursB c2_init hc2_nn hinit2
      have hgt1 := hB.2.2 1 hk
      have hgBar1 : gBar gammaBarRatCE106_9919 k 104 1 =
          ((k : ℝ) - 1) * muBeta gammaBarRatCE106_9919 104 + dBeta gammaBarRatCE106_9919 104 / (k : ℝ) := by
        unfold gBar martingaleWeight
        rw [ite_eq_left (by omega : 1 < k), Nat.cast_sub hk]; push_cast; ring
      have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := by
        unfold martingaleWeight; rw [Nat.cast_sub hk]; push_cast; ring
      rw [hgBar1, hw1] at hgt1
      set C_exp : ℝ := ((k : ℝ) - 1) * muBeta gammaBarRatCE106_9919 104 +
        dBeta gammaBarRatCE106_9919 104 / (k : ℝ) +
        ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 104 : ℝ)) ^ SD_TOURS2 * c2_init
      have hgt1' : fpGTilde R_out 1 ≤ C_exp := by dsimp only [C_exp]; linarith
      have hdet_out : (Matrix.of R_out).det ≠ 0 := hB.2.1
      have hd1_pos : (0 : ℝ) < (bD (gramMat R_out) 1 : ℝ) := by exact_mod_cast bD_gram_pos R_out hdet_out hk
      have hdk_pos : (0 : ℝ) < (bD (gramMat R_out) k : ℝ) := by exact_mod_cast bD_gram_pos R_out hdet_out le_rfl
      have hlog_d1 : Real.log (bD (gramMat R_out) 1 : ℝ) ≤
          C_exp + (1 / (k : ℝ)) * Real.log (bD (gramMat R_out) k : ℝ) := by
        unfold fpGTilde at hgt1'; simp only [Nat.cast_one] at hgt1'; linarith
      have hbD1_le : (bD (gramMat R_out) 1 : ℝ) ≤
          (Real.exp (C_exp / 2)) ^ 2 * (bD (gramMat R_out) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        have h2half : (2 : Nat) * (C_exp / 2) = C_exp := by
          rw [Nat.cast_ofNat]; exact mul_div_cancel₀ _ two_ne_zero
        calc (bD (gramMat R_out) 1 : ℝ)
            = Real.exp (Real.log (bD (gramMat R_out) 1 : ℝ)) := (Real.exp_log hd1_pos).symm
          _ ≤ Real.exp (C_exp + (1 / (k : ℝ)) * Real.log (bD (gramMat R_out) k : ℝ)) := Real.exp_le_exp.mpr hlog_d1
          _ = Real.exp C_exp * Real.exp ((1 / (k : ℝ)) * Real.log (bD (gramMat R_out) k : ℝ)) := Real.exp_add _ _
          _ = (Real.exp (C_exp / 2)) ^ 2 * (bD (gramMat R_out) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
              rw [Real.rpow_def_of_pos hdk_pos, mul_comm (Real.log _), ← Real.exp_nat_mul, h2half]
      have hT1_ne : SD_TOURS1 ≠ 0 := by decide
      have hexp_le : Real.exp (C_exp / 2) ≤ (416978 : ℝ) / 1 := by
        unfold progBkzHermiteBound at hgk
        rw [ite_eq_right hk1, ite_eq_right hk104, ite_eq_right hT1_ne] at hgk
        exact hgk
      exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out (Real.exp (C_exp / 2))
        (Real.exp_pos _).le hbD1_le hexp_le


-- =====================================================================
-- 5. Parametric Track-Specific Bounds (`target_fpsd104_small`, `target_fpsd104_of_c2`,
--    and `fpsd_hermiteShortVector_of_progBound`) for Multi-Track Sweeps (`dim-2..dim-1024`)
-- =====================================================================

/-- Uniform Hermite bound for small tracks `N ≤ 104` (direct exact block-SVP via `CohnElkiesBounds106`). -/
theorem target_fpsd104_small {N a b : Nat} (hN104 : N ≤ 104) (hb : 0 < b) (h1 : (b : ℝ) ≤ (a : ℝ))
    (hgb : gammaBarRatCE106_9919 N ≤ ((a : Rat) / (b : Rat)) ^ 2) :
    ∀ k, 1 ≤ k → k ≤ N →
      progBkzHermiteBound gammaBarRatCE106_9919 (99 / 100) k 32 SD_TOURS1 104 SD_TOURS2 ≤
        (a : ℝ) / (b : ℝ) := by
  intro k hk1 hkn
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    have hge1 : (1 : ℝ) ≤ (a : ℝ) / (b : ℝ) := (one_le_div hbR).mpr h1
    simpa [progBkzHermiteBound] using hge1
  · have hk104 : k ≤ 104 := hkn.trans hN104
    have hmono := gammaBarRatCE106_9919_mono hk1 hkn (hN104.trans (by decide : 104 ≤ 106))
    have hsq : (gammaBarRatCE106_9919 k : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
      have h' := (Rat.cast_le (K := ℝ)).mpr (hmono.trans hgb)
      simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using h'
    have hsqrt : Real.sqrt (gammaBarRatCE106_9919 k : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    simpa [progBkzHermiteBound, hk1_eq, hk104] using hsqrt

/-- Parametric two-stage progressive Hermite quality certificate for any `105 ≤ N ≤ 1024`. -/
theorem target_fpsd104_of_c2 {N a b : Nat} (hN105 : 105 ≤ N) (hN1024 : N ≤ 1024)
    (c2_hi M : Rat) (hb : 0 < b) (h1 : (b : ℝ) ≤ (a : ℝ))
    (hc2_nn : 0 ≤ c2_hi) (hM_nn : 0 ≤ M) (hM_lt : M ≤ 16)
    (hsmall : gammaBarRatCE106_9919 104 ≤ ((a : Rat) / (b : Rat)) ^ 2)
    (hc2 : (1 - 1 / (bkzNGS N 104 : ℝ)) ^ SD_TOURS2 ≤ (c2_hi : ℝ))
    (hlo : (104 : Rat) * ((423838 / 16777216 : Rat) + c2_hi * ((1 / 773739 : Rat) * (39467 / 262144) +
        ((871003 / 16777216 : Rat) - (423837 / 16777216 : Rat)))) + (632292916 / 16777216 : Rat) / 105 ≤ 2 * M)
    (hhi : (((N - 1 : Nat) : Rat) * ((423838 / 16777216 : Rat) + c2_hi * ((1 / 773739 : Rat) * (39467 / 262144) +
        ((871003 / 16777216 : Rat) - (423837 / 16777216 : Rat)))) + (632292916 / 16777216 : Rat) / (N : Rat)) ≤ 2 * M)
    (hexp : expUpperRat 10 4 M ≤ (a : Rat) / (b : Rat)) :
    ∀ k, 1 ≤ k → k ≤ N →
      progBkzHermiteBound gammaBarRatCE106_9919 (99 / 100) k 32 SD_TOURS1 104 SD_TOURS2 ≤
        (a : ℝ) / (b : ℝ) := by
  intro k hk1 hkn
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    have hge1 : (1 : ℝ) ≤ (a : ℝ) / (b : ℝ) := (one_le_div hbR).mpr h1
    simpa [progBkzHermiteBound] using hge1
  · by_cases hk104 : k ≤ 104
    · have hmono := gammaBarRatCE106_9919_mono hk1 hk104 (by decide)
      have hsq : (gammaBarRatCE106_9919 k : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr (hmono.trans hsmall)
        simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using h'
      have hsqrt : Real.sqrt (gammaBarRatCE106_9919 k : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      simpa [progBkzHermiteBound, hk1_eq, hk104] using hsqrt
    · have hk_gt : 105 ≤ k := by omega
      have hcf1 : 1 - 1 / (bkzNGS k 32 : ℝ) ≤ 1 - 1 / (bkzNGS 1024 32 : ℝ) := by
        have h1' : (0 : ℝ) < (bkzNGS k 32 : ℝ) := by exact_mod_cast bkzNGS_pos k 32
        have h2' : (bkzNGS k 32 : ℝ) ≤ (bkzNGS 1024 32 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 32) (hkn.trans hN1024)
        linarith [one_div_le_one_div_of_le h1' h2']
      have hpow1 : (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 ≤ ((1 / 773739 : Rat) : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 32) hcf1 SD_TOURS1).trans c1_fpsd104_1024
      have hcf2 : 1 - 1 / (bkzNGS k 104 : ℝ) ≤ 1 - 1 / (bkzNGS N 104 : ℝ) := by
        have h1' : (0 : ℝ) < (bkzNGS k 104 : ℝ) := by exact_mod_cast bkzNGS_pos k 104
        have h2' : (bkzNGS k 104 : ℝ) ≤ (bkzNGS N 104 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 104) hkn
        linarith [one_div_le_one_div_of_le h1' h2']
      have hpow2 : (1 - 1 / (bkzNGS k 104 : ℝ)) ^ SD_TOURS2 ≤ (c2_hi : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 104) hcf2 SD_TOURS2).trans hc2
      set muHi1 : Rat := 871003 / 16777216
      set muHi2 : Rat := 423838 / 16777216
      set muLo2 : Rat := 423837 / 16777216
      set dHi2  : Rat := 632292916 / 16777216
      set c1_hi : Rat := 1 / 773739
      set A : Rat := muHi2 + c2_hi * (c1_hi * (39467 / 262144) + (muHi1 - muLo2))
      have hconv : (((k - 1 : Nat) : Rat) * A + dHi2 / (k : Rat)) / 2 ≤ M := by
        have hkm1 : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by rw [Nat.cast_sub hk1]; simp
        have hNm1 : ((N - 1 : Nat) : Rat) = (N : Rat) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ N)]; simp
        rw [hNm1] at hhi
        by_cases hNeq : N = 105
        · subst hNeq
          have hk105 : k = 105 := by omega
          subst hk105; rw [hkm1]; linarith only [hlo]
        · have hspan_pos : (0 : Rat) < (N : Rat) - 105 := by
            have : (105 : Rat) < (N : Rat) := by exact_mod_cast (show 105 < N by omega)
            linarith
          have hkR_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 0 < k)
          have hNR_pos : (0 : Rat) < (N : Rat) := by exact_mod_cast (by omega : 0 < N)
          have ha_nn : (0 : Rat) ≤ (k : Rat) - 105 := by
            have : (105 : Rat) ≤ (k : Rat) := by exact_mod_cast hk_gt
            linarith
          have hb_nn : (0 : Rat) ≤ (N : Rat) - (k : Rat) := by
            have : (k : Rat) ≤ (N : Rat) := by exact_mod_cast hkn
            linarith
          have hrecip : ((N : Rat) - 105) * (1 / (k : Rat)) ≤ ((k : Rat) - 105) * (1 / (N : Rat)) + ((N : Rat) - (k : Rat)) * (1 / 105) := by
            rw [← sub_nonneg]
            have heq : (((k : Rat) - 105) * (1 / (N : Rat)) + ((N : Rat) - (k : Rat)) * (1 / 105)) - ((N : Rat) - 105) * (1 / (k : Rat)) =
                ((k : Rat) - 105) * ((N : Rat) - (k : Rat)) * ((N : Rat) - 105) / ((k : Rat) * (N : Rat) * 105) := by
              field_simp [hkR_pos.ne', hNR_pos.ne']; ring
            rw [heq]; exact div_nonneg (mul_nonneg (mul_nonneg ha_nn hb_nn) hspan_pos.le) (by positivity)
          have hlin : ((N : Rat) - 105) * (((k : Rat) - 1) * A) =
              ((k : Rat) - 105) * (((N : Rat) - 1) * A) + ((N : Rat) - (k : Rat)) * ((104 : Rat) * A) := by ring
          have hd_nn : (0 : Rat) ≤ dHi2 := by dsimp only [dHi2]; norm_num
          have hd_mul := mul_le_mul_of_nonneg_left hrecip hd_nn
          have hcomb : ((N : Rat) - 105) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) ≤
              ((k : Rat) - 105) * (((N : Rat) - 1) * A + dHi2 / (N : Rat)) + ((N : Rat) - (k : Rat)) * ((104 : Rat) * A + dHi2 / 105) := by
            have heqL : ((N : Rat) - 105) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) =
                ((N : Rat) - 105) * (((k : Rat) - 1) * A) + dHi2 * (((N : Rat) - 105) * (1 / (k : Rat))) := by ring
            have heqR : ((k : Rat) - 105) * (((N : Rat) - 1) * A + dHi2 / (N : Rat)) + ((N : Rat) - (k : Rat)) * ((104 : Rat) * A + dHi2 / 105) =
                (((k : Rat) - 105) * (((N : Rat) - 1) * A) + ((N : Rat) - (k : Rat)) * ((104 : Rat) * A)) +
                  dHi2 * (((k : Rat) - 105) * (1 / (N : Rat)) + ((N : Rat) - (k : Rat)) * (1 / 105)) := by ring
            linarith only [heqL, heqR, hlin, hd_mul]
          have hrhs : ((k : Rat) - 105) * (((N : Rat) - 1) * A + dHi2 / (N : Rat)) +
              ((N : Rat) - (k : Rat)) * ((104 : Rat) * A + dHi2 / 105) ≤ ((N : Rat) - 105) * (2 * M) := by
            have h1' := mul_le_mul_of_nonneg_left hhi ha_nn
            have h2' := mul_le_mul_of_nonneg_left hlo hb_nn
            linarith
          have hle_mul : ((N : Rat) - 105) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) ≤ ((N : Rat) - 105) * (2 * M) :=
            hcomb.trans hrhs
          have hle2 : ((k : Rat) - 1) * A + dHi2 / (k : Rat) ≤ 2 * M :=
            le_of_mul_le_mul_left hle_mul hspan_pos
          rw [hkm1]; linarith
      have harg_le :
          ((((k : ℝ) - 1) * muBeta gammaBarRatCE106_9919 104 +
            dBeta gammaBarRatCE106_9919 104 / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 104 : ℝ)) ^ SD_TOURS2 *
              ((1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) +
                (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104))) / 2) ≤ (M : ℝ) := by
        have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have h1' := mul_le_mul_of_nonneg_left betaCert_ce106_9919_104.hmuHi hkm1_nn
        have h2' : dBeta gammaBarRatCE106_9919 104 / (k : ℝ) ≤ (dHi2 : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right betaCert_ce106_9919_104.hdHi (by positivity)
        have hsl : lllLogSlope (99 / 100) ≤ ((39467 / 262144 : Rat) : ℝ) := by
          have h0 := lllLogSlope_99_100_le; push_cast at h0 ⊢; linarith
        have hsl_nn := lllLogSlope_nonneg (δ := 99 / 100) (by norm_num) (by norm_num)
        have hinner : (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) +
            (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104) ≤
            (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
          have ha := mul_le_mul hpow1 hsl hsl_nn (by positivity)
          have hb' := betaCert_ce106_9919_32.hmuHi
          have hc := muLo_ce106_9919_104
          linarith
        have hinner_nn : 0 ≤ (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) +
            (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104) := by
          have h1'' : 0 ≤ (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) :=
            mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k 32) _) hsl_nn
          linarith [muBeta_ce106_9919_104_le_32]
        have h3 : ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 104 : ℝ)) ^ SD_TOURS2 *
            ((1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) +
              (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104)) ≤
            ((k : ℝ) - 1) * (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          have hmul := mul_le_mul hpow2 hinner hinner_nn (by exact_mod_cast hc2_nn)
          have := mul_le_mul_of_nonneg_left hmul hkm1_nn
          linarith
        have hconvR : ((((k : ℝ) - 1) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hconv
          have hkm1 : (((k - 1 : Nat) : Rat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hkm1] using h'
        have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          dsimp only [A]; push_cast; ring
        rw [hAR] at hconvR; linarith
      have hexp_M : Real.exp (M : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
        have h1' : Real.exp (M : ℝ) ≤ (expUpperRat 10 4 M : ℝ) :=
          exp_le_expUpperRat hM_nn 10 4 (by decide) (by norm_num; exact hM_lt)
        have h2R : (expUpperRat 10 4 M : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hexp
          simpa only [Rat.cast_div, Rat.cast_natCast] using h'
        exact h1'.trans h2R
      have hT1_ne : SD_TOURS1 ≠ 0 := by decide
      unfold progBkzHermiteBound
      rw [ite_eq_right hk1_eq, ite_eq_right hk104, ite_eq_right hT1_ne]
      exact (Real.exp_le_exp.mpr harg_le).trans hexp_M

/-- **Parametric `dim-N` Hermite-SVP Quality Theorem (`1 ≤ k ≤ N ≤ 1024`, any `a / b`)**:
Maps `run_fpsd_core`'s exact output across ALL three regimes (`k = 1`, `2 ≤ k ≤ 104`, `104 < k ≤ N`)
directly to `HermiteShortVector a b basis (R_out ⟨0, hk⟩)` given any `progBkzHermiteBound` certificate. -/
theorem fpsd_hermiteShortVector_of_progBound {N a b k : Nat} (hk : 1 ≤ k) (hkN : k ≤ N)
    (hb : 0 < b) (h1 : (b : ℝ) ≤ (a : ℝ))
    (hprog : ∀ k', 1 ≤ k' → k' ≤ N →
      progBkzHermiteBound gammaBarRatCE106_9919 (99 / 100) k' 32 SD_TOURS1 104 SD_TOURS2 ≤
        (a : ℝ) / (b : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0) {alpha : ℚ} (ha50 : alpha ≤ 50 / 37)
    {R_out : Fin k → Fin k → Int}
    (hlat_out : SameRowLat R_out (fun r c => basis c r))
    (hc1 : k = 1 → R_out = (fun r c => basis c r))
    (hc2 : 2 ≤ k → k ≤ 104 → ∃ R_lll : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧ (Matrix.of R_out).det ≠ 0 ∧
      PrimalBlockCE R_lll R_out 0 k)
    (hc3 : 104 < k → ∃ R_lll R_mid : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧
      (∃ MU0 D0, FPCholeskyInv R_lll MU0 D0 k FP_P alpha) ∧
      FPPrimalTours (fun r c => basis c r) 32 SD_TOURS1 R_lll R_mid ∧
      FPPrimalTours (fun r c => basis c r) 104 SD_TOURS2 R_mid R_out) :
    HermiteShortVector a b basis (R_out ⟨0, hk⟩) := by
  have hgk := hprog k hk hkN
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  by_cases hk1 : k = 1
  · subst hk1
    exact hermiteShortVector_of_bD_one_le le_rfl basis hdet hlat_out 1 zero_le_one
      (by simp) ((one_le_div hbR).mpr h1)
  · have hk2 : 2 ≤ k := by omega
    by_cases hk104 : k ≤ 104
    · obtain ⟨R_lll, hlat_lll, hdet_lll, _, hce⟩ := hc2 hk2 hk104
      have hce' := primalBlockCE_le_9919 hdet_lll (by omega) le_rfl (by omega) hce
      simp only [Nat.zero_add, Nat.sub_zero] at hce'
      have h0 : bD (gramMat R_lll) 0 = 1 := by unfold bD; simp
      have hfull : bD (gramMat R_lll) k = bD (gramMat R_out) k :=
        bD_full_eq_of_sameRowLat (sameRowLat_trans' hlat_lll (sameRowLat_symm hlat_out))
      rw [h0, hfull] at hce'
      simp only [Int.cast_one, Real.one_rpow, mul_one] at hce'
      have hg_nn : (0 : ℝ) ≤ (gammaBarRatCE106_9919 k : ℝ) := (gammaBarRatCE106_9919_pos_real hk (by omega)).le
      have hsmall : Real.sqrt (gammaBarRatCE106_9919 k : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
        simpa [progBkzHermiteBound, hk1, hk104] using hgk
      exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out
        (Real.sqrt (gammaBarRatCE106_9919 k : ℝ)) (Real.sqrt_nonneg _)
        (by rw [Real.sq_sqrt hg_nn]; exact hce') hsmall
    · have hk_gt : 104 < k := by omega
      obtain ⟨R_lll, R_mid, hlat_lll, hdet_lll, ⟨MU0, D0, hinv0⟩, htoursA, htoursB⟩ := hc3 hk_gt
      have hlll_init := fpGTilde_initial_lll_le hk hinv0 ha50
      have hgb32_ge1 : (1 : ℝ) ≤ (gammaBarRatCE106_9919 32 : ℝ) := by
        exact_mod_cast gammaBarRatCE106_9919_ge_one (by decide) (by decide)
      have hinit1 : ∀ r ≤ k, fpGTilde R_lll r ≤
          gBar gammaBarRatCE106_9919 k 32 r + lllLogSlope (99 / 100) * martingaleWeight k r := fun r hr => by
        have h1' := hlll_init r hr
        have h2' := gBar_nonneg (gammaBarRat := gammaBarRatCE106_9919) (k := k) (by decide) hgb32_ge1 r
        linarith
      have hA := fpPrimalTours_gs_inv hk2 (by decide) (by decide) hlat_lll hdet_lll htoursA
        (lllLogSlope (99 / 100)) (lllLogSlope_nonneg (by norm_num) (by norm_num)) hinit1
      have hd_mono : dBeta gammaBarRatCE106_9919 32 ≤ dBeta gammaBarRatCE106_9919 104 :=
        dBeta_mono_of_mu_anti gammaBarRatCE106_9919 (by decide) muBeta_ce106_9919_104_le_32
      let c2_init : ℝ := (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) +
        (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104)
      have hc2_nn : 0 ≤ c2_init := by
        dsimp only [c2_init]
        have h1' : 0 ≤ (1 - 1 / (bkzNGS k 32 : ℝ)) ^ SD_TOURS1 * lllLogSlope (99 / 100) :=
          mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k 32) _) (lllLogSlope_nonneg (by norm_num) (by norm_num))
        linarith [muBeta_ce106_9919_104_le_32]
      have hinit2 : ∀ r ≤ k, fpGTilde R_mid r ≤ gBar gammaBarRatCE106_9919 k 104 r + c2_init * martingaleWeight k r := by
        intro r hr
        have h1' := hA.2.2 r hr
        have hg_diff : gBar gammaBarRatCE106_9919 k 32 r ≤ gBar gammaBarRatCE106_9919 k 104 r +
            (muBeta gammaBarRatCE106_9919 32 - muBeta gammaBarRatCE106_9919 104) * martingaleWeight k r := by
          unfold gBar; split_ifs
          · have hdm := mul_le_mul_of_nonneg_left hd_mono (by positivity : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ))
            have hmul : (r : ℝ) / (k : ℝ) * dBeta gammaBarRatCE106_9919 32 = dBeta gammaBarRatCE106_9919 32 * (r : ℝ) / (k : ℝ) := by ring
            have hmul2 : (r : ℝ) / (k : ℝ) * dBeta gammaBarRatCE106_9919 104 = dBeta gammaBarRatCE106_9919 104 * (r : ℝ) / (k : ℝ) := by ring
            linarith only [hdm, hmul, hmul2]
          · rw [show r = k by omega, martingaleWeight_full]; linarith only []
        dsimp only [c2_init]; linarith
      have hB := fpPrimalTours_gs_inv hk2 (by decide) (by decide) hA.1 hA.2.1 htoursB c2_init hc2_nn hinit2
      have hgt1 := hB.2.2 1 hk
      have hgBar1 : gBar gammaBarRatCE106_9919 k 104 1 =
          ((k : ℝ) - 1) * muBeta gammaBarRatCE106_9919 104 + dBeta gammaBarRatCE106_9919 104 / (k : ℝ) := by
        unfold gBar martingaleWeight
        rw [ite_eq_left (by omega : 1 < k), Nat.cast_sub hk]; push_cast; ring
      have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := by
        unfold martingaleWeight; rw [Nat.cast_sub hk]; push_cast; ring
      rw [hgBar1, hw1] at hgt1
      set C_exp : ℝ := ((k : ℝ) - 1) * muBeta gammaBarRatCE106_9919 104 +
        dBeta gammaBarRatCE106_9919 104 / (k : ℝ) +
        ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 104 : ℝ)) ^ SD_TOURS2 * c2_init
      have hgt1' : fpGTilde R_out 1 ≤ C_exp := by dsimp only [C_exp]; linarith
      have hdet_out : (Matrix.of R_out).det ≠ 0 := hB.2.1
      have hd1_pos : (0 : ℝ) < (bD (gramMat R_out) 1 : ℝ) := by exact_mod_cast bD_gram_pos R_out hdet_out hk
      have hdk_pos : (0 : ℝ) < (bD (gramMat R_out) k : ℝ) := by exact_mod_cast bD_gram_pos R_out hdet_out le_rfl
      have hlog_d1 : Real.log (bD (gramMat R_out) 1 : ℝ) ≤
          C_exp + (1 / (k : ℝ)) * Real.log (bD (gramMat R_out) k : ℝ) := by
        unfold fpGTilde at hgt1'; simp only [Nat.cast_one] at hgt1'; linarith
      have hbD1_le : (bD (gramMat R_out) 1 : ℝ) ≤
          (Real.exp (C_exp / 2)) ^ 2 * (bD (gramMat R_out) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        have h2half : (2 : Nat) * (C_exp / 2) = C_exp := by
          rw [Nat.cast_ofNat]; exact mul_div_cancel₀ _ two_ne_zero
        calc (bD (gramMat R_out) 1 : ℝ)
            = Real.exp (Real.log (bD (gramMat R_out) 1 : ℝ)) := (Real.exp_log hd1_pos).symm
          _ ≤ Real.exp (C_exp + (1 / (k : ℝ)) * Real.log (bD (gramMat R_out) k : ℝ)) := Real.exp_le_exp.mpr hlog_d1
          _ = Real.exp C_exp * Real.exp ((1 / (k : ℝ)) * Real.log (bD (gramMat R_out) k : ℝ)) := Real.exp_add _ _
          _ = (Real.exp (C_exp / 2)) ^ 2 * (bD (gramMat R_out) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
              rw [Real.rpow_def_of_pos hdk_pos, mul_comm (Real.log _), ← Real.exp_nat_mul, h2half]
      have hT1_ne : SD_TOURS1 ≠ 0 := by decide
      have hexp_le : Real.exp (C_exp / 2) ≤ (a : ℝ) / (b : ℝ) := by
        unfold progBkzHermiteBound at hgk
        rw [ite_eq_right hk1, ite_eq_right hk104, ite_eq_right hT1_ne] at hgk
        exact hgk
      exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out (Real.exp (C_exp / 2))
        (Real.exp_pos _).le hbD1_le hexp_le

/-- Tight `dim-64` exact-SVP Hermite certificate using the `100000 / 99939` direct-step slack and `gammaBarRatCE64 64`. -/
theorem fpsd_hermiteShortVector_dim64_9989 {k a b : Nat} (hk : 1 ≤ k) (hk64 : k ≤ 64)
    (hb : 0 < b) (h1 : (b : ℝ) ≤ (a : ℝ))
    (hsq : ((100000 / 99939 : ℚ) * gammaBarRatCE64 64) ≤ ((a : ℚ) / (b : ℚ)) ^ 2)
    (basis : Basis k) (hdet : basis.det ≠ 0)
    {R_out : Fin k → Fin k → Int}
    (hlat_out : SameRowLat R_out (fun r c => basis c r))
    (hc2 : 2 ≤ k → k ≤ 104 → ∃ R_lll : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧ (Matrix.of R_out).det ≠ 0 ∧
      PrimalBlockCE R_lll R_out 0 k) :
    HermiteShortVector a b basis (R_out ⟨0, hk⟩) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  by_cases hk1 : k = 1
  · subst hk1
    exact hermiteShortVector_of_bD_one_le le_rfl basis hdet hlat_out 1 zero_le_one
      (by simp) ((one_le_div hbR).mpr h1)
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨R_lll, hlat_lll, _, _, hce⟩ := hc2 hk2 (by omega)
    have hce' := hce (by omega) le_rfl (by omega)
    simp only [Nat.zero_add, Nat.sub_zero] at hce'
    have h0 : bD (gramMat R_lll) 0 = 1 := by unfold bD; simp
    have hfull : bD (gramMat R_lll) k = bD (gramMat R_out) k :=
      bD_full_eq_of_sameRowLat (sameRowLat_trans' hlat_lll (sameRowLat_symm hlat_out))
    rw [h0, hfull] at hce'
    simp only [Int.cast_one, Real.one_rpow, mul_one] at hce'
    have hmono : (gammaBarRatCE106 k : ℝ) ≤ (gammaBarRatCE64 64 : ℝ) := by
      have heq : gammaBarRatCE106 k = gammaBarRatCE64 k := by
        unfold gammaBarRatCE106 gammaBarRatCE64 gammaBarCENum106 gammaBarCENum96
        simp [show k ≤ 96 by omega, hk64]
      rw [heq]
      exact_mod_cast gammaBarRatCE64_mono hk hk64 le_rfl
    have hsqR : (100000 / 99939 : ℝ) * (gammaBarRatCE64 64 : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hsq
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using h
    have hcoef_le : (100000 / 99939 : ℝ) * (gammaBarRatCE106 k : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 :=
      (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hsqR
    have hpos_k : (0 : ℝ) ≤ (bD (gramMat R_out) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_nonneg (by exact_mod_cast (bD_gram_pos R_out (det_ne_zero_of_sameRowLat hlat_out (by
        have : Matrix.of (fun r c => basis c r) = basis.transpose := by ext r c; rfl
        rw [this, Matrix.det_transpose]; exact hdet)) le_rfl).le) _
    have hbD1 : (bD (gramMat R_out) 1 : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 * (bD (gramMat R_out) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      hce'.trans (mul_le_mul_of_nonneg_right hcoef_le hpos_k)
    exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out ((a : ℝ) / (b : ℝ))
      (div_nonneg (Nat.cast_nonneg _) hbR.le) hbD1 le_rfl

end HermiteSVP.Gen
