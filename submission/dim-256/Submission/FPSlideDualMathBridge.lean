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
   - `dual_fpRho_rel_bounds_q` (under `gsLoBound q ≥ 1 / 122²`, using `FPDualMathQ.dual_perturbation_identity`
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

/-- Exact `m`-dependent prefix Gram-determinant bound for any `alpha`-LLL basis `R` of `L(B0)`:
`(bD (gramMat R) m : ℚ) ^ 2 ≤ M_init ^ (2 * m) * alpha ^ (m * (k - m))` for all `m ≤ k`. -/
theorem bD_sq_le_pow_init_of_lll {k : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {P : Nat} {alpha M_init : ℚ}
    (hk : 0 < k) (hdet0 : (Matrix.of B0).det ≠ 0) (hlat : SameRowLat R B0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ M_init)
    (hM_ge1 : 1 ≤ M_init)
    (inv : FPCholeskyInv R MU D k P alpha) :
    ∀ m ≤ k, (bD (gramMat R) m : ℚ) ^ 2 ≤ M_init ^ (2 * m) * alpha ^ (m * (k - m)) := by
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
  · rw [show bD (gramMat R) 0 = 1 by unfold bD; simp]; norm_num
  · have hbDm_pos : (0 : ℚ) < (bD (gramMat R) m : ℚ) := by exact_mod_cast bD_gram_pos R hdetR hm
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
    have hsum_eq : 2 * (∑ j ∈ Finset.Ico m k, ∑ i ∈ Finset.range m, (j - i)) = m * (k - m) * k := by
      have hinner : ∀ n j, n ≤ j → 2 * (∑ i ∈ Finset.range n, (j - i)) + n * (n - 1) = 2 * n * j := by
        intro n j hnj
        induction n with
        | zero => simp
        | succ n' ih =>
          rw [Finset.sum_range_succ, Nat.mul_add]
          have h' := ih (by omega)
          have hsub : n' + 1 - 1 = n' := Nat.add_sub_cancel n' 1
          rw [hsub]
          have hn' : n' * (n' - 1) + 2 * n' = (n' + 1) * n' := by
            cases n' with
            | zero => simp
            | succ r => simp only [Nat.add_sub_cancel]; ring
          have h2 : 2 * (n' + 1) * j = 2 * n' * j + 2 * j := by ring
          have hj_ge : n' ≤ j := by omega
          omega
      have houter : ∀ n, m ≤ n → 2 * (∑ j ∈ Finset.Ico m n, ∑ i ∈ Finset.range m, (j - i)) = m * (n - m) * n := by
        intro n hmn
        induction n with
        | zero =>
          have hm0 : m = 0 := by omega
          subst hm0; simp
        | succ n' ih =>
          by_cases hlt : m ≤ n'
          · rw [Finset.sum_Ico_succ_top hlt, Nat.mul_add, ih hlt]
            have hin := hinner m n' hlt
            have hsub1 : n' + 1 - m = (n' - m) + 1 := by omega
            rw [hsub1]
            have hm1 : m * (m - 1) + m = m * m := by
              cases m with
              | zero => simp
              | succ r => simp only [Nat.add_sub_cancel]; ring
            have hadd : m * (n' - m) + m * m = m * n' := by rw [← Nat.mul_add, Nat.sub_add_cancel hlt]
            have h2mn : 2 * m * n' = 2 * (m * n') := by ring
            have hrhs : m * ((n' - m) + 1) * (n' + 1) = m * (n' - m) * n' + m * (n' - m) + m * n' + m := by ring
            omega
          · have hmeq : m = n' + 1 := by omega
            subst hmeq; simp
      exact houter k hm
    let E : Nat := ∑ j ∈ Finset.Ico m k, ∑ i ∈ Finset.range m, (j - i)
    have hcross : P_lo ^ (k - m) ≤ alpha ^ E * P_hi ^ m := by
      have h1 : ∀ j ∈ Finset.Ico m k,
          P_lo ≤ alpha ^ (∑ i ∈ Finset.range m, (j - i)) * (if hj : j < k then gsSqQ R j hj else 1) ^ m := fun j hj => by
        have hjm := (Finset.mem_Ico.mp hj).1
        have hjk := (Finset.mem_Ico.mp hj).2
        dsimp only [P_lo]
        calc ∏ i ∈ Finset.range m, (if hi : i < k then gsSqQ R i hi else 1)
            ≤ ∏ i ∈ Finset.range m, (alpha ^ (j - i) * (if hj' : j < k then gsSqQ R j hj' else 1)) := by
              refine finset_prod_le_prod_q' (Finset.range m) _ _ (fun i hi => by
                rw [dite_eq_left (by have := Finset.mem_range.mp hi; omega)]
                exact (bStar_props R hdetR i (by have := Finset.mem_range.mp hi; omega)).2.1.le) (fun i hi => ?_)
              have him := Finset.mem_range.mp hi
              rw [dite_eq_left (by omega), dite_eq_left hjk]
              exact fp_gsSqQ_ratio inv (l := i) (j := j) (by omega) hjk
          _ = (∏ i ∈ Finset.range m, alpha ^ (j - i)) * (∏ _i ∈ Finset.range m, (if hj' : j < k then gsSqQ R j hj' else 1)) :=
              Finset.prod_mul_distrib
          _ = alpha ^ (∑ i ∈ Finset.range m, (j - i)) * (if hj' : j < k then gsSqQ R j hj' else 1) ^ m := by
              rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_range]
      have h2 := finset_prod_le_prod_q' (Finset.Ico m k) _ _ (fun _ _ => hPlo_nn) h1
      rw [Finset.prod_const, Nat.card_Ico] at h2
      have h3 : ∏ j ∈ Finset.Ico m k, (alpha ^ (∑ i ∈ Finset.range m, (j - i)) * (if hj : j < k then gsSqQ R j hj else 1) ^ m) =
          alpha ^ E * P_hi ^ m := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow]
      exact h2.trans_eq h3
    have hpow_k : ((bD (gramMat R) m : ℚ) ^ 2) ^ k ≤ (M_init ^ (2 * m) * alpha ^ (m * (k - m))) ^ k := by
      have hsplit : (bD (gramMat R) m : ℚ) ^ k = P_lo ^ m * P_lo ^ (k - m) := by
        rw [hPlo_eq, ← pow_add, Nat.add_sub_of_le hm]
      have hbase : (bD (gramMat R) m : ℚ) ^ k ≤ alpha ^ E * (M_init ^ k) ^ m := by
        rw [hsplit]
        calc P_lo ^ m * P_lo ^ (k - m)
            ≤ P_lo ^ m * (alpha ^ E * P_hi ^ m) := mul_le_mul_of_nonneg_left hcross (pow_nonneg hPlo_nn _)
          _ = alpha ^ E * (P_lo * P_hi) ^ m := by rw [mul_pow]; ring
          _ = alpha ^ E * (bD (gramMat R) k : ℚ) ^ m := by rw [hPfull]
          _ ≤ alpha ^ E * (M_init ^ k) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by exact_mod_cast (bD_gram_pos R hdetR le_rfl).le) hbD_k_le m)
                (pow_nonneg ha0 _)
      have hsq : ((bD (gramMat R) m : ℚ) ^ k) ^ 2 ≤ (alpha ^ E * (M_init ^ k) ^ m) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hbDm_pos.le _) hbase 2
      have hL : ((bD (gramMat R) m : ℚ) ^ 2) ^ k = ((bD (gramMat R) m : ℚ) ^ k) ^ 2 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have hR : (alpha ^ E * (M_init ^ k) ^ m) ^ 2 = (M_init ^ (2 * m) * alpha ^ (m * (k - m))) ^ k := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        have hE2 : E * 2 = m * (k - m) * k := by dsimp [E]; omega
        have hm2 : k * (m * 2) = 2 * m * k := by ring
        rw [hE2, hm2, mul_comm]
      exact hL.symm ▸ hR ▸ hsq
    exact le_of_pow_le_pow_left₀ (by omega) (mul_nonneg (pow_nonneg hM_pos.le _) (pow_nonneg ha0 _)) hpow_k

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
    (hprec : let eps8 : ℝ := 100 * ((163 / 50 : ℝ) ^ k / (2 : ℝ) ^ FP_P)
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
  set eps8 : ℝ := 100 * ((163 / 50 : ℝ) ^ k / (P2I : ℝ))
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
      have h8 : (163 / 50 : ℚ) ^ (a + r) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : |(D (a + r) : ℚ) / (P2I : ℚ) - gsSqQ R (a + r) (by omega)| ≤
          (100 * ((163 / 50 : ℚ) ^ k / (P2I : ℚ))) * gsSqQ R (a + r) (by omega) :=
        h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_Q.le) (by norm_num))
          (bStar_props R inv.hdet (a + r) (by omega)).2.1.le)
      dsimp only [Dr, gsr, eps8]; simpa using (Rat.cast_le (K := ℝ).mpr h2)
    have hDr_le : Dr ≤ (1 + eps8) * gsr := by linarith [(abs_le.mp hD_err).2]
    have hDr_nn : 0 ≤ Dr := div_nonneg (by exact_mod_cast hD_posI.le) h2P_pos.le
    have hDr_le2M : Dr ≤ 2 * (M_gs : ℝ) := by
      have he1 : eps8 ≤ 1 := by
        have h1q : (163 / 50 : ℚ) ^ k * 100000000 ≤ (P2I : ℚ) := by
          rw [← hP_castQ]; exact inv.hP_big
        have h1 : (163 / 50 : ℝ) ^ k * 100000000 ≤ (P2I : ℝ) := by simpa using (Rat.cast_le (K := ℝ).mpr h1q)
        dsimp only [eps8]; rw [mul_div_assoc', div_le_one h2P_pos]; linarith [pow_pos (by norm_num : (0 : ℝ) < 163 / 50) k]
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
            have h8 : (163 / 50 : ℚ) ^ (a + r) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            have hmuR : |(MU (a + t) (a + r) : ℝ) / (P2I : ℝ) -
                (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ)| ≤ 4 * eps8 := by
              have hq1 : |(MU (a + t) (a + r) : ℚ) / (P2I : ℚ) -
                  gsMuQ R (a + t) (a + r) (by omega) (by omega)| ≤ 4 * (100 * ((163 / 50 : ℚ) ^ k / (P2I : ℚ))) :=
                hmu.trans (by
                  have hd := div_le_div_of_nonneg_right h8 h2P_Q.le
                  have hd0 : 0 ≤ (163 / 50 : ℚ) ^ k / (P2I : ℚ) := by positivity
                  linarith)
              dsimp only [eps8]; simpa using (Rat.cast_le (K := ℝ).mpr hq1)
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

/-- Helper: under `∀ j < q, 1 / 122² ≤ gsSqR (a + q - 1) / gsSqR (a + q - 1 - j)`,
any nonzero reversed dual vector `z` satisfies `1 / 11449 ≤ Q_d`. -/
theorem dualNormSq_scaled_ge_of_gsLo_q {k a q : Nat} {R : Fin k → Fin k → Int}
    (hq2 : 2 ≤ q) (haq : a + q ≤ k) (hdet : (Matrix.of R).det ≠ 0)
    (hgs_lo : ∀ j < q, (1 / 122 ^ 2 : ℝ) ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))
    {z : Nat → Int} (hnz : ∃ t < q, z t ≠ 0) :
    1 / (14884 : ℝ) ≤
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
  have h1 : 1 / (14884 : ℝ) ≤ gsSq (rowToCol R) (a + (q - 1)) / gsSq (rowToCol R) (a + r0) := by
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

private theorem pow_1503_1000_le_pow2_80_R {r : Nat} (hr : r ≤ 136) : (1503 / 1000 : ℝ) ^ r ≤ (2 : ℝ) ^ 80 := by
  have h14 : (1503 / 1000 : ℝ) ^ 14 ≤ 3003 / 10 := by norm_num
  have h136 : (1503 / 1000 : ℝ) ^ 136 ≤ (3003 / 10 : ℝ) ^ 9 * (1503 / 1000 : ℝ) ^ 10 := by
    rw [show (136 : Nat) = 14 * 9 + 10 by decide, pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h14 9) (by positivity)
  exact ((pow_le_pow_right₀ (by norm_num) hr).trans h136).trans (by norm_num)

set_option maxHeartbeats 1200000 in
/-- Runtime-`q` (`2 ≤ q ≤ FP_MAX_Q = 137`) dual `fpRho` relative-error bridge under
`gsLoBound q ≥ 1/122²`, valid for ALL `2 ≤ k ≤ 1024`. -/
theorem dual_fpRho_rel_bounds_q {k a q : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha M_gs m_gs : ℚ} {η : ℝ}
    (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (haq : a + q ≤ k)
    (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hM_gs : ∀ r (hr : r < k), gsSqQ R r hr ≤ M_gs)
    (hm_gs : ∀ r (hr : r < k), m_gs ≤ gsSqQ R r hr)
    (hm_pos : 0 < m_gs)
    (hgs_lo : ∀ j < q, (1 / 122 ^ 2 : ℝ) ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))
    {z : Nat → Int} (hnz : ∃ t < q, z t ≠ 0)
    (hprec : let eps8 : ℝ := 100 * ((163 / 50 : ℝ) ^ k / (2 : ℝ) ^ FP_P)
             let epsD : ℝ := 3 * eps8 + (14884 : ℝ) / (2 : ℝ) ^ FP_P
             let rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
             let C_d : ℝ := (2 : ℝ) ^ 100 * eps8
             (FP_MAX_Q : ℝ) * (epsD +
               2 * (1 + epsD) * Real.sqrt rat * C_d +
               (1 + epsD) * rat * C_d ^ 2 +
               (14884 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P) ≤ η) :
    let Q_d : ℝ := gsSq (rowToCol R) (a + (q - 1)) *
      ∑ c : Fin k, dualVecOfU R a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2
    (1 - η) * Q_d ≤ (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ∧
    (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + η) * Q_d := by
  intro Q_d
  have hQ_max : FP_MAX_Q = 137 := rfl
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
  have hP_bigQ : (163 / 50 : ℚ) ^ k * 100000000 ≤ (P2I : ℚ) := by
    rw [← hP_castQ]; exact inv.hP_big
  have hMU_errQ : ∀ i j (hi : i < k) (hj : j < i),
      |(MU i j : ℚ) / (P2I : ℚ) - gsMuQ R i j hi (by omega)| ≤ 152 * ((163 / 50 : ℚ) ^ j / (P2I : ℚ)) := by
    intro i j hi hj; have h := inv.hMU_err i j hi hj; rwa [hP_castQ] at h
  have hD_errQ : ∀ i (hi : i < k),
      |(D i : ℚ) / (P2I : ℚ) - gsSqQ R i hi| ≤ 100 * ((163 / 50 : ℚ) ^ i / (P2I : ℚ)) * gsSqQ R i hi := by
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
  set eps8 : ℝ := 100 * ((163 / 50 : ℝ) ^ k / (P2I : ℝ))
  set epsD : ℝ := 3 * eps8 + (14884 : ℝ) / (P2I : ℝ)
  set rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
  set C_d : ℝ := (2 : ℝ) ^ 100 * eps8
  have heps_nn : 0 ≤ eps8 := by positivity
  have heps_le : eps8 ≤ 1 / 10000 := by
    have h1 : (163 / 50 : ℝ) ^ k * 100000000 ≤ (P2I : ℝ) := by simpa using (Rat.cast_le (K := ℝ).mpr hP_bigQ)
    dsimp only [eps8]; rw [mul_div_assoc', div_le_div_iff₀ h2P_pos (by norm_num)]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 163 / 50) k]
  have h1_le_eps : 1 / (P2I : ℝ) ≤ eps8 := by
    dsimp only [eps8]; rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by have : (1 : ℝ) ≤ (163 / 50 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith) h2P_pos.le
  have hQ_ge : 1 / (14884 : ℝ) ≤ Q_d := dualNormSq_scaled_ge_of_gsLo_q hq2 haq inv.hdet hgs_lo hnz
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
    have h8 : (163 / 50 : ℚ) ^ (a + j) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 152 * ((163 / 50 : ℚ) ^ (a + j) / (P2I : ℚ)) ≤ 4 / 10000 := by
      have hstep : (163 / 50 : ℚ) ^ (a + j) / (P2I : ℚ) ≤ 1 / 100000000 := by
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
    have hq104R : (q : ℝ) ≤ 137 := by exact_mod_cast (show q ≤ 137 by omega)
    linarith
  have hLhat_abs : ∀ i < q, ∀ j < i,
      (|fpDualLInv MU a i j| : ℝ) ≤ ((1503 / 1000 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) := by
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
      |Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l| ≤ (2 : ℝ) ^ 85 * eps8 := by
    intro i hi l hl
    have hres := hres_all i hi l hl
    have hmu_err : ∀ t, l < t → t ≤ i →
        |(MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l| ≤ (17 / 100 : ℝ) * eps8 := fun t ht1 ht2 => by
      simp only [L, dif_pos (show t < q ∧ l < q by omega)]
      have h1 := hMU_errQ (a + t) (a + l) (by omega) (by omega)
      have h8 : (163 / 50 : ℚ) ^ (a + l) * 9 ≤ (163 / 50 : ℚ) ^ k := by
        have hstep : (163 / 50 : ℚ) ^ (a + l) * (163 / 50 : ℚ) ^ 2 ≤ (163 / 50 : ℚ) ^ k := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have h9 : (9 : ℚ) ≤ (163 / 50 : ℚ) ^ 2 := by norm_num
        exact (mul_le_mul_of_nonneg_left h9 (by positivity)).trans hstep
      have h2 : |(MU (a + t) (a + l) : ℚ) / (P2I : ℚ) - gsMuQ R (a + t) (a + l) (by omega) (by omega)| ≤
          (17 / 100 : ℚ) * (100 * ((163 / 50 : ℚ) ^ k / (P2I : ℚ))) :=
        h1.trans (by
          have hd : (163 / 50 : ℚ) ^ (a + l) / (P2I : ℚ) ≤ ((163 / 50 : ℚ) ^ k / (P2I : ℚ)) / 9 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 9), div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right h8 h2P_Q.le
          have hd0 : 0 ≤ (163 / 50 : ℚ) ^ k / (P2I : ℚ) := by positivity
          linarith)
      dsimp only [eps8]; simpa using (Rat.cast_le (K := ℝ).mpr h2)
    have hdecomp : (Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l) =
        (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ))) -
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l) -
        ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    have hsum_err : |∑ t ∈ Finset.Ico (l + 1) i,
          Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l)| ≤
        (137 : ℝ) * (2 : ℝ) ^ 80 * ((17 / 100 : ℝ) * eps8) := by
      calc |∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l)|
          ≤ ∑ t ∈ Finset.Ico (l + 1) i, |Lhat i t| * |(MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun t _ => abs_mul _ _
        _ ≤ ∑ _t ∈ Finset.Ico (l + 1) i, (2 : ℝ) ^ 80 * ((17 / 100 : ℝ) * eps8) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hmem := Finset.mem_Ico.mp ht
            have hL1 : |Lhat i t| ≤ (2 : ℝ) ^ 80 := by
              dsimp only [Lhat]
              rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos]
              have hb := hLhat_abs i hi t hmem.2
              have hp := pow_1503_1000_le_pow2_80_R (r := i - t) (by omega)
              calc |(fpDualLInv MU a i t : ℝ)| ≤ ((1503 / 1000 : ℝ) ^ (i - t) - 1) * (P2I : ℝ) := hb
                _ ≤ (2 : ℝ) ^ 80 * (P2I : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hp]) h2P_pos.le
            exact mul_le_mul hL1 (hmu_err t hmem.1 hmem.2.le) (abs_nonneg _) (by positivity)
        _ = ((Finset.Ico (l + 1) i).card : ℝ) * ((2 : ℝ) ^ 80 * ((17 / 100 : ℝ) * eps8)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (137 : ℝ) * (2 : ℝ) ^ 80 * ((17 / 100 : ℝ) * eps8) := by
            have hc : ((Finset.Ico (l + 1) i).card : ℝ) ≤ 137 := by
              rw [Nat.card_Ico]; exact_mod_cast (by omega : i - (l + 1) ≤ 137)
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    have htri1 := abs_sub (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)) -
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l))
        (∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l))
    have htri2 := abs_sub (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)))
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l)
    have hq_eps : (q : ℝ) / (P2I : ℝ) ≤ 137 * eps8 := by
      have hq104 : (q : ℝ) ≤ 137 := by exact_mod_cast (show q ≤ 137 by omega)
      calc (q : ℝ) / (P2I : ℝ) = (q : ℝ) * (1 / (P2I : ℝ)) := by ring
        _ ≤ 137 * eps8 := mul_le_mul hq104 h1_le_eps (by positivity) (by norm_num)
    have hm_il := hmu_err i hl le_rfl
    have hcoef : (137 : ℝ) + (17 / 100 : ℝ) + 137 * (2 : ℝ) ^ 80 * (17 / 100 : ℝ) ≤ (2 : ℝ) ^ 85 := by norm_num
    have hcomb : (137 : ℝ) * eps8 + (17 / 100 : ℝ) * eps8 + 137 * (2 : ℝ) ^ 80 * ((17 / 100 : ℝ) * eps8) ≤ (2 : ℝ) ^ 85 * eps8 := by
      have h1 := mul_le_mul_of_nonneg_right hcoef heps_nn
      linarith only [h1]
    linarith only [htri1, htri2, hres, hq_eps, hm_il, hsum_err, hcomb]
  have hw_le : ∀ l < q, |w l| ≤ 122 * Real.sqrt Q_d := by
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
    have hrat_l : 1 / (14884 : ℝ) ≤ gsSq (rowToCol R) (a + (q - 1)) / gsSq (rowToCol R) (a + l) := by
      have hlo := hgs_lo (q - 1 - l) (by omega)
      rw [show q - 1 - (q - 1 - l) = l by omega, gsSqR_eq R (by omega), gsSqR_eq R (by omega),
          ← gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega), ← gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)] at hlo
      norm_num at hlo ⊢; exact hlo
    have hw_sq : w l ^ 2 ≤ 14884 * Q_d := by
      have hmul := mul_le_mul_of_nonneg_right hrat_l (sq_nonneg (w l))
      linarith only [hmul, hterm_le]
    have hsq122 : (122 * Real.sqrt Q_d) ^ 2 = 14884 * Q_d := by rw [mul_pow, Real.sq_sqrt hQ_pos.le]; ring
    nlinarith only [hw_sq, hsq122, sq_abs (w l), sq_nonneg (122 * Real.sqrt Q_d - |w l|), abs_nonneg (w l), Real.sqrt_nonneg Q_d]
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
        (14884 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) := by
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
    have hgsr_ge : 1 / (14884 : ℝ) ≤ gsr := by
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
        have h8 : (163 / 50 : ℚ) ^ (a + (q - 1)) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp only [eps8]
        simpa using (Rat.cast_le (K := ℝ).mpr (h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_Q.le) (by norm_num))
          (bStar_props R inv.hdet (a + (q - 1)) (by omega)).2.1.le)))
      have herr_i : |(D (a + i) : ℝ) / (P2I : ℝ) - gsSq (rowToCol R) (a + i)| ≤
          eps8 * gsSq (rowToCol R) (a + i) := by
        rw [gsSq_rowToCol_eq_gsSqQ (j := a + i) R inv.hdet (by omega)]
        have h1 := hD_errQ (a + i) (by omega)
        have h8 : (163 / 50 : ℚ) ^ (a + i) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp only [eps8]
        simpa using (Rat.cast_le (K := ℝ).mpr (h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_Q.le) (by norm_num))
          (bStar_props R inv.hdet (a + i) (by omega)).2.1.le)))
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
      have h1_le_p_gsr : 1 / (P2I : ℝ) ≤ ((14884 : ℝ) / (P2I : ℝ)) * gsr := by
        calc 1 / (P2I : ℝ) = ((14884 : ℝ) / (P2I : ℝ)) * (1 / (14884 : ℝ)) := by ring
          _ ≤ ((14884 : ℝ) / (P2I : ℝ)) * gsr := mul_le_mul_of_nonneg_left hgsr_ge (by positivity)
      have hepsD_le1 : epsD ≤ 1 / 10 := by
        have h51 : (14884 : ℝ) / (P2I : ℝ) ≤ 14884 / 1048576 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP_ge_2pow20
        dsimp only [epsD]; linarith only [heps_le, h51]
      have hDr_pos : 0 < Dr := by
        have hlo := (abs_le.mp hrat_D3).1
        have heD : epsD * gsr ≤ (1 / 10 : ℝ) * gsr := mul_le_mul_of_nonneg_right hepsD_le1 hgsr_pos.le
        have hsum : 3 * eps8 * gsr + ((14884 : ℝ) / (P2I : ℝ)) * gsr = epsD * gsr := by dsimp only [epsD]; ring
        linarith only [hlo, hgsr_pos, heD, hsum, h1_le_p_gsr, hdiv_gt]
      constructor
      · rw [abs_le]; have hba := abs_le.mp hrat_D3
        have hsum : 3 * eps8 * gsr + ((14884 : ℝ) / (P2I : ℝ)) * gsr = epsD * gsr := by dsimp only [epsD]; ring
        have h51nn : 0 ≤ ((14884 : ℝ) / (P2I : ℝ)) * gsr := by positivity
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
        _ ≤ ∑ _l ∈ Finset.range i, ((2 : ℝ) ^ 85 * eps8) * (122 * Real.sqrt Q_d) := by
            refine Finset.sum_le_sum fun l hl =>
              mul_le_mul (hDelta i hiq l (Finset.mem_range.mp hl)) (hw_le l (by have := Finset.mem_range.mp hl; omega))
                (abs_nonneg _) (by positivity)
        _ = (i : ℝ) * (((2 : ℝ) ^ 85 * eps8) * (122 * Real.sqrt Q_d)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ C_d * Real.sqrt Q_d := by
            have hi104 : (i : ℝ) ≤ 137 := by exact_mod_cast (by omega : i ≤ 137)
            have hcoef : (137 : ℝ) * (122 * (2 : ℝ) ^ 85) ≤ (2 : ℝ) ^ 100 := by norm_num
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi104 (by positivity : (0 : ℝ) ≤ 122 * (2 : ℝ) ^ 85) |>.trans hcoef)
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
      have h51 : (14884 : ℝ) / (P2I : ℝ) ≤ 14884 / 1048576 :=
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
    have hround : (Dr + 1) / (P2I : ℝ) ≤ Q_d * ((14884 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) := by
      have h1 : (Dr + 1) / (P2I : ℝ) ≤ (2 * rat + 1) / (P2I : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hDr_le2rat]) h2P_pos.le
      have h2 : (2 * rat + 1) / (P2I : ℝ) = (1 / (14884 : ℝ)) * ((14884 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) := by ring
      have h3 : (1 / (14884 : ℝ)) * ((14884 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) ≤
          Q_d * ((14884 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) :=
        mul_le_mul_of_nonneg_right hQ_ge (by positivity)
      linarith only [h1, h2, h3]
    rw [abs_le]; have hm_abs := abs_le.mp hmid; constructor <;> linarith only [hm_abs.1, hm_abs.2, hfpT.1, hfpT.2, hround]
  have habs_all : |(fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (P2I : ℝ) - Q_d| ≤ Q_d * η := by
    rw [hrho_diff]
    calc |∑ r ∈ Finset.range q, dterm r|
        ≤ ∑ r ∈ Finset.range q, |dterm r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range q, Q_d * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d +
            (1 + epsD) * rat * C_d ^ 2 + (14884 : ℝ) * (2 * rat + 1) / (P2I : ℝ)) := Finset.sum_le_sum hterm_bound
      _ = Q_d * ((q : ℝ) * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d +
            (1 + epsD) * rat * C_d ^ 2 + (14884 : ℝ) * (2 * rat + 1) / (P2I : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ Q_d * ((FP_MAX_Q : ℝ) * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d +
            (1 + epsD) * rat * C_d ^ 2 + (14884 : ℝ) * (2 * rat + 1) / (P2I : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hqK) (by positivity)) hQ_pos.le
      _ ≤ Q_d * η := mul_le_mul_of_nonneg_left hprec hQ_pos.le
  have hba := abs_le.mp habs_all
  constructor <;> linarith

-- =====================================================================
-- 3. Exact Rational Quality Certificates (`gamma = 42104 / 1`, CE-127 + `gStar1024`)
-- =====================================================================

private theorem primalCEBound128_step_check :
    (List.range 135).all (fun i =>
      let s := i + 1
      decide (primalCENum137 s * primalCEDen128 (s + 1) ≤
        primalCENum137 (s + 1) * primalCEDen128 s)) = true := by decide

theorem primalCEBound128_mono_136 {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 136) :
    primalCEBound128 a ≤ primalCEBound128 b := by
  have hstep : ∀ s, 1 ≤ s → s < 136 → primalCEBound128 s ≤ primalCEBound128 (s + 1) := fun s hs1 hs136 => by
    have hchk := List.all_eq_true.mp primalCEBound128_step_check (s - 1) (List.mem_range.mpr (by omega))
    have hs_eq : s - 1 + 1 = s := by omega
    simp only [hs_eq, decide_eq_true_eq] at hchk
    unfold primalCEBound128
    have hd1 : (0 : Rat) < ((10 * primalCEDen128 s : Nat) : Rat) := by
      unfold primalCEDen128; split_ifs <;> norm_num
    have hd2 : (0 : Rat) < ((10 * primalCEDen128 (s + 1) : Nat) : Rat) := by
      unfold primalCEDen128; split_ifs <;> norm_num
    rw [div_le_div_iff₀ hd1 hd2]
    have hQ : (primalCENum137 s : Rat) * (primalCEDen128 (s + 1) : Rat) ≤
        (primalCENum137 (s + 1) : Rat) * (primalCEDen128 s : Rat) := by exact_mod_cast hchk
    push_cast; linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (by omega) (by omega)).trans (hstep (a + d) (by omega) (by omega))

theorem primalCEBound128_le_136 {a : Nat} (ha : 1 ≤ a) (ha137 : a ≤ 137) :
    primalCEBound128 a ≤ primalCEBound128 136 := by
  by_cases h137 : a = 137
  · subst h137
    unfold primalCEBound128 primalCENum137 primalCEDen128 gammaBarCENum137; norm_num
  · exact primalCEBound128_mono_136 ha (by omega) le_rfl

theorem primalCEBound128_ge_one {d : Nat} (h1 : 1 ≤ d) (h137 : d ≤ 137) :
    (1 : Rat) ≤ primalCEBound128 d := by
  by_cases hd : d = 137
  · subst hd; unfold primalCEBound128 primalCENum137 primalCEDen128; norm_num
  · have h := gammaBarRatCE137_ge_one h1 h137
    unfold gammaBarRatCE137 at h
    unfold primalCEBound128 primalCENum137 primalCEDen128
    simp only [hd, ↓reduceIte]
    split_ifs <;> (push_cast; linarith)

theorem primalCEBound128_pos_real {d : Nat} (h1 : 1 ≤ d) (h137 : d ≤ 137) :
    (0 : ℝ) < (primalCEBound128 d : ℝ) := by
  have hge : (1 : ℝ) ≤ (primalCEBound128 d : ℝ) := by exact_mod_cast primalCEBound128_ge_one h1 h137
  linarith

private theorem log_10000_9919_le : Real.log ((10000 / 9919 : Rat) : ℝ) ≤ (136449 : ℝ) / 16777216 := by
  have h := log_le_of_expLowerScaled (q := 10000 / 9919) (r := 136449 / 16777216) (by norm_num) (by norm_num) 6 0
    (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  push_cast at h ⊢; exact h

private theorem log_10000_9910_le : Real.log ((10000 / 9910 : Rat) : ℝ) ≤ (151685 : ℝ) / 16777216 := by
  have h := log_le_of_expLowerScaled (q := 10000 / 9910) (r := 151685 / 16777216) (by norm_num) (by norm_num) 6 0
    (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  push_cast at h ⊢; exact h

private theorem log_1666066_le : Real.log ((1666066 / 100000 : Rat) : ℝ) ≤ (47195157 : ℝ) / 16777216 := by
  have h := log_le_of_expLowerScaled (q := 1666066 / 100000) (r := 47195157 / 16777216) (by norm_num) (by norm_num) 8 3
    (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  push_cast at h ⊢; exact h

def primalCESlackNat128 (s : Nat) : Nat :=
  if s = 85 then 151685 else 136449

def lnGbCENat137Tight (s : Nat) : Nat :=
  if s = 137 then 47195157 else lnGbCENat137 s

theorem log_primalCEBound128_le {s : Nat} (hs2 : 2 ≤ s) (hs137 : s ≤ 137) :
    Real.log (primalCEBound128 s : ℝ) ≤ ((lnGbCENat137Tight s + primalCESlackNat128 s : Nat) : ℝ) / 16777216 := by
  rw [primalCEBound128_eq_mul]
  have hden_pos : (0 : ℝ) < (primalCEDen128 s : ℝ) := by unfold primalCEDen128; split_ifs <;> norm_num
  rw [Real.log_mul (div_pos (by norm_num) hden_pos).ne' (primalCERat137_pos_real (by omega) hs137).ne']
  have h1 : Real.log ((10000 : ℝ) / (primalCEDen128 s : ℝ)) ≤ (primalCESlackNat128 s : ℝ) / 16777216 := by
    unfold primalCEDen128 primalCESlackNat128
    split_ifs
    · simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using log_10000_9910_le
    · simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using log_10000_9919_le
  have h2 : Real.log (primalCERat137 s : ℝ) ≤ (lnGbCENat137Tight s : ℝ) / 16777216 := by
    by_cases h137 : s = 137
    · subst h137
      unfold primalCERat137 primalCENum137 lnGbCENat137Tight
      simpa only [↓reduceIte, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using log_1666066_le
    · unfold primalCERat137 primalCENum137 lnGbCENat137Tight
      simp only [h137, ↓reduceIte]
      simpa [gammaBarRatCE137] using lnGbCENat137_spec hs2 hs137
  push_cast; linarith

/-- Reusable per-`β` certificate for `primalCEBound128`. -/
structure BetaCertCE128 (β : Nat) (muHi dHi : Rat) : Prop where
  hβ : 2 ≤ β
  hmuHi_nn : 0 ≤ muHi
  hdHi_nn : 0 ≤ dHi
  hmuHi : muBeta primalCEBound128 β ≤ (muHi : ℝ)
  hdHi : dBeta primalCEBound128 β ≤ (dHi : ℝ)

private theorem muBeta_ge_of_expUpper {β : Nat} (hβ : 2 ≤ β) (hβ137 : β ≤ 137)
    {muLo : Rat} (hmu_nn : 0 ≤ muLo) (m p : Nat) (hm : 0 < m)
    (hle : ((β - 1 : Nat) : Rat) * muLo ≤ ((2 ^ p : Nat) : Rat))
    (hcert : expUpperRat m p (((β - 1 : Nat) : Rat) * muLo) ≤ primalCEBound128 β) :
    (muLo : ℝ) ≤ muBeta primalCEBound128 β := by
  have hden_pos : (0 : ℝ) < ((β - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < β - 1 by omega)
  unfold muBeta
  rw [le_div_iff₀ hden_pos]
  have h1 := exp_le_expUpperRat (mul_nonneg (Nat.cast_nonneg _) hmu_nn) m p hm hle
  have h2 : (expUpperRat m p (((β - 1 : Nat) : Rat) * muLo) : ℝ) ≤ (primalCEBound128 β : ℝ) := by exact_mod_cast hcert
  have h3 := (Real.le_log_iff_exp_le (primalCEBound128_pos_real (by omega) hβ137)).mpr (h1.trans h2)
  simpa only [Rat.cast_mul, Rat.cast_natCast, mul_comm] using h3

private def dBeta128NatCheck (β muLoNum dHiNum : Nat) (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ β then decide (s * (lnGbCENat137Tight s + primalCESlackNat128 s) ≤ s * (s - 1) * muLoNum + dHiNum)
  else true

private theorem dBeta128_of_natCheck {β muLoNum dHiNum : Nat} (hβ : 2 ≤ β) (hβ137 : β ≤ 137)
    (hmuLo : ((muLoNum : Rat) / 16777216 : ℝ) ≤ muBeta primalCEBound128 β)
    (hchk : (List.range (β + 1)).all (dBeta128NatCheck β muLoNum dHiNum) = true) :
    dBeta primalCEBound128 β ≤ (((dHiNum : Rat) / 16777216 : Rat) : ℝ) := by
  have haux : ∀ t ≤ β, dBetaAux primalCEBound128 β t ≤ (((dHiNum : Rat) / 16777216 : Rat) : ℝ) := by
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
        unfold dBeta128NatCheck at hs_check
        simp only [hs2, hsβ, and_self, ↓reduceIte] at hs_check
        have hnat := of_decide_eq_true hs_check
        have hnatR : (s : ℝ) * ((lnGbCENat137Tight s + primalCESlackNat128 s : Nat) : ℝ) ≤
            (s : ℝ) * ((s - 1 : Nat) : ℝ) * (muLoNum : ℝ) + (dHiNum : ℝ) := by exact_mod_cast hnat
        have hlog := log_primalCEBound128_le hs2 (hsβ.trans hβ137)
        have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
        have h1 : (s : ℝ) * Real.log (primalCEBound128 s : ℝ) ≤
            ((s : ℝ) * ((lnGbCENat137Tight s + primalCESlackNat128 s : Nat) : ℝ)) / 16777216 := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog hs_nn
        have h2 : (s : ℝ) * (((s - 1 : Nat) : ℝ) * ((muLoNum : ℝ) / 16777216)) ≤
            (s : ℝ) * (((s - 1 : Nat) : ℝ) * muBeta primalCEBound128 β) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hs_nn
          simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hmuLo
        have hnatD : ((s : ℝ) * ((lnGbCENat137Tight s + primalCESlackNat128 s : Nat) : ℝ)) / 16777216 ≤
            (s : ℝ) * (((s - 1 : Nat) : ℝ) * ((muLoNum : ℝ) / 16777216)) + (dHiNum : ℝ) / 16777216 := by
          linarith only [hnatR]
        have hgoal_cast : (((dHiNum : Rat) / 16777216 : Rat) : ℝ) = (dHiNum : ℝ) / 16777216 := by push_cast; rfl
        rw [hgoal_cast]
        change (s : ℝ) * (Real.log (primalCEBound128 s : ℝ) -
            ((s - 1 : Nat) : ℝ) * muBeta primalCEBound128 β) ≤ (dHiNum : ℝ) / 16777216
        rw [mul_sub]
        linarith only [h1, h2, hnatD]
  exact haux β le_rfl

private theorem dBeta128_21_all :
    (List.range 22).all (dBeta128NatCheck 21 1091280 44149917) = true := by decide

private theorem dBeta128_137_all :
    (List.range 138).all (dBeta128NatCheck 137 348025 975759494) = true := by decide

private theorem muLo_ce128_21 :
    ((1091280 / 16777216 : Rat) : ℝ) ≤ muBeta primalCEBound128 21 :=
  muBeta_ge_of_expUpper (by decide) (by decide) (by norm_num) 8 2 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, primalCEBound128, primalCENum137, primalCEDen128, gammaBarCENum137, gammaBarCENum132,
      gammaBarCENum128, gammaBarCENum114, gammaBarCENum108, gammaBarCENum106, gammaBarCENum96, gammaBarCENum64,
      gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muLo_ce128_137 :
    ((348025 / 16777216 : Rat) : ℝ) ≤ muBeta primalCEBound128 137 :=
  muBeta_ge_of_expUpper (by decide) (by decide) (by norm_num) 8 3 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, primalCEBound128, primalCENum137, primalCEDen128,
      Finset.sum_range_succ, Nat.factorial])

theorem betaCert_ce128_21 : BetaCertCE128 21 (1091281 / 16777216) (44149917 / 16777216) where
  hβ := by decide
  hmuHi_nn := by norm_num
  hdHi_nn := by norm_num
  hmuHi := muBeta_le_of_cert_scaled primalCEBound128 (by decide)
    (by unfold primalCEBound128 primalCENum137 primalCEDen128 gammaBarCENum137 gammaBarCENum132 gammaBarCENum128 gammaBarCENum114 gammaBarCENum108 gammaBarCENum106 gammaBarCENum96 gammaBarCENum64 gammaBarCENum; norm_num)
    (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, primalCEBound128, primalCENum137, primalCEDen128, gammaBarCENum137, gammaBarCENum132,
      gammaBarCENum128, gammaBarCENum114, gammaBarCENum108, gammaBarCENum106, gammaBarCENum96, gammaBarCENum64,
      gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
  hdHi := dBeta128_of_natCheck (by decide) (by decide) (by simpa using muLo_ce128_21) dBeta128_21_all

theorem betaCert_ce128_137 : BetaCertCE128 137 (5568425 / 268435456) (975759494 / 16777216) where
  hβ := by decide
  hmuHi_nn := by norm_num
  hdHi_nn := by norm_num
  hmuHi := muBeta_le_of_cert_scaled primalCEBound128 (by decide)
    (by unfold primalCEBound128 primalCENum137 primalCEDen128; norm_num)
    (by norm_num) 8 3
    (by norm_num [expLowerScaled, expLowerRat, primalCEBound128, primalCENum137, primalCEDen128,
      Finset.sum_range_succ, Nat.factorial])
  hdHi := dBeta128_of_natCheck (by decide) (by decide) (by simpa using muLo_ce128_137) dBeta128_137_all

theorem muBeta_ce128_137_le_21 :
    muBeta primalCEBound128 137 ≤ muBeta primalCEBound128 21 := by
  have h1 := betaCert_ce128_137.hmuHi
  have h2 := muLo_ce128_21
  have h3 : ((5568425 / 268435456 : Rat) : ℝ) ≤ ((1091280 / 16777216 : Rat) : ℝ) := by norm_num
  linarith

private theorem lllLogSlope_94_100 :
    lllLogSlope (94 / 100) = Real.log ((100 : ℝ) / 69) / 2 := by
  unfold lllLogSlope; congr 1; norm_num

theorem lllLogSlope_94_100_le :
    lllLogSlope (94 / 100) ≤ ((48638 / 262144 : Rat) : ℝ) := by
  rw [lllLogSlope_94_100]
  have h1 : Real.log ((100 : ℝ) / 69) ≤ ((48638 / 131072 : Rat) : ℝ) := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hq : (100 / 69 : Rat) ≤ expLowerRat 6 (48638 / 131072) := by
      norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
    have h2 := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 48638 / 131072) 6
    have hqR : (((100 / 69 : Rat) : ℝ)) ≤ (expLowerRat 6 (48638 / 131072) : ℝ) := Rat.cast_le.mpr hq
    simpa [Rat.cast_div, Rat.cast_ofNat] using hqR.trans h2
  push_cast at h1 ⊢; linarith

theorem c1_fpsd128_1024 :
    (1 - 1 / (bkzNGS 1024 21 : ℝ)) ^ SD_TOURS1 ≤ ((1 / 1280000 : Rat) : ℝ) := by
  have hN : bkzNGS 1024 21 = 626 := by decide
  rw [hN]; unfold SD_TOURS1
  exact cT_cert_log (N := 626) (T := 8800) (by decide) (rLog := 15987 / 10000000) (cT_hi := 1 / 1280000)
    (by norm_num) (by norm_num) 6 0 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
    8 4 (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem c2_fpsd128_1024 :
    (1 - 1 / (bkzNGS 1024 137 : ℝ)) ^ SD_TOURS2 ≤ ((1 / 1211 : Rat) : ℝ) := by
  have hN : bkzNGS 1024 137 = 16 := by decide
  rw [hN]; unfold SD_TOURS2
  exact cT_cert_log (N := 16) (T := 110) (by decide) (rLog := 645385 / 10000000) (cT_hi := 1 / 1211)
    (by norm_num) (by norm_num) 6 0 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
    8 4 (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

/-- Uniform two-stage progressive Hermite quality certificate for `1 ≤ k ≤ 1023` (`γ = 42104 / 1`). -/
theorem target_fpsd128_dim1023 :
    ∀ k, 1 ≤ k → k ≤ 1023 →
      progBkzHermiteBound primalCEBound128 (94 / 100) k 21 SD_TOURS1 137 SD_TOURS2 ≤
        (42104 : ℝ) / (1 : ℝ) := by
  intro k hk1 hkn
  have hk1024 : k ≤ 1024 := by omega
  by_cases hk1_eq : k = 1
  · subst hk1_eq; simp [progBkzHermiteBound]
  · by_cases hk128 : k ≤ 137
    · have hmono := primalCEBound128_le_136 hk1 hk128
      have hsmall : primalCEBound128 136 ≤ (42104 : Rat) ^ 2 := by
        unfold primalCEBound128 primalCENum137 primalCEDen128 gammaBarCENum137; norm_num
      have hsq : (primalCEBound128 k : ℝ) ≤ (42104 : ℝ) ^ 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr (hmono.trans hsmall); simpa using h'
      have hsqrt : Real.sqrt (primalCEBound128 k : ℝ) ≤ (42104 : ℝ) / 1 := by
        rw [div_one]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
      simpa [progBkzHermiteBound, hk1_eq, hk128] using hsqrt
    · have hk_gt : 138 ≤ k := by omega
      have hcf1 : 1 - 1 / (bkzNGS k 21 : ℝ) ≤ 1 - 1 / (bkzNGS 1024 21 : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k 21 : ℝ) := by exact_mod_cast bkzNGS_pos k 21
        have h2 : (bkzNGS k 21 : ℝ) ≤ (bkzNGS 1024 21 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 21) hk1024
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow1 : (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 ≤ ((1 / 1280000 : Rat) : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 21) hcf1 SD_TOURS1).trans c1_fpsd128_1024
      have hcf2 : 1 - 1 / (bkzNGS k 137 : ℝ) ≤ 1 - 1 / (bkzNGS 1024 137 : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k 137 : ℝ) := by exact_mod_cast bkzNGS_pos k 137
        have h2 : (bkzNGS k 137 : ℝ) ≤ (bkzNGS 1024 137 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 137) hk1024
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow2 : (1 - 1 / (bkzNGS k 137 : ℝ)) ^ SD_TOURS2 ≤ ((1 / 1211 : Rat) : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 137) hcf2 SD_TOURS2).trans c2_fpsd128_1024
      set muHi1 : Rat := 1091281 / 16777216
      set muHi2 : Rat := 5568425 / 268435456
      set muLo2 : Rat := 348025 / 16777216
      set dHi2  : Rat := 975759494 / 16777216
      set c1_hi : Rat := 1 / 1280000
      set c2_hi : Rat := 1 / 1211
      set A : Rat := muHi2 + c2_hi * (c1_hi * (48638 / 262144) + (muHi1 - muLo2))
      set M : Rat := 106473039 / 10000000
      have hconv : (((k - 1 : Nat) : Rat) * A + dHi2 / (k : Rat)) / 2 ≤ M := by
        have hkm1 : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by rw [Nat.cast_sub hk1]; simp
        have hlo_q : (137 : Rat) * A + dHi2 / 138 ≤ 2 * M := by dsimp only [A, M, muHi1, muHi2, muLo2, dHi2, c1_hi, c2_hi]; norm_num
        have hhi_q : (1022 : Rat) * A + dHi2 / 1023 ≤ 2 * M := by dsimp only [A, M, muHi1, muHi2, muLo2, dHi2, c1_hi, c2_hi]; norm_num
        have hkR_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 0 < k)
        have ha_nn : (0 : Rat) ≤ (k : Rat) - 138 := by
          have h138 : (138 : Rat) ≤ (k : Rat) := by exact_mod_cast hk_gt
          linarith
        have hb_nn : (0 : Rat) ≤ 1023 - (k : Rat) := by
          have h1023 : (k : Rat) ≤ 1023 := by exact_mod_cast hkn
          linarith
        have hrecip : (885 : Rat) * (1 / (k : Rat)) ≤ ((k : Rat) - 138) * (1 / 1023) + (1023 - (k : Rat)) * (1 / 138) := by
          rw [← sub_nonneg]
          have heq : (((k : Rat) - 138) * (1 / 1023) + (1023 - (k : Rat)) * (1 / 138)) - 885 * (1 / (k : Rat)) =
              ((k : Rat) - 138) * (1023 - (k : Rat)) * 885 / ((k : Rat) * 1023 * 138) := by
            field_simp [hkR_pos.ne']; ring
          rw [heq]; exact div_nonneg (mul_nonneg (mul_nonneg ha_nn hb_nn) (by norm_num)) (by positivity)
        have hlin : (885 : Rat) * (((k : Rat) - 1) * A) =
            ((k : Rat) - 138) * ((1022 : Rat) * A) + (1023 - (k : Rat)) * ((137 : Rat) * A) := by ring
        have hd_nn : (0 : Rat) ≤ dHi2 := by dsimp only [dHi2]; norm_num
        have hd_mul := mul_le_mul_of_nonneg_left hrecip hd_nn
        have hcomb : (885 : Rat) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) ≤
            ((k : Rat) - 138) * ((1022 : Rat) * A + dHi2 / 1023) + (1023 - (k : Rat)) * ((137 : Rat) * A + dHi2 / 138) := by
          have heqL : (885 : Rat) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) =
              (885 : Rat) * (((k : Rat) - 1) * A) + dHi2 * ((885 : Rat) * (1 / (k : Rat))) := by ring
          have heqR : ((k : Rat) - 138) * ((1022 : Rat) * A + dHi2 / 1023) + (1023 - (k : Rat)) * ((137 : Rat) * A + dHi2 / 138) =
              (((k : Rat) - 138) * ((1022 : Rat) * A) + (1023 - (k : Rat)) * ((137 : Rat) * A)) +
                dHi2 * (((k : Rat) - 138) * (1 / 1023) + (1023 - (k : Rat)) * (1 / 138)) := by ring
          linarith only [heqL, heqR, hlin, hd_mul]
        have hrhs : ((k : Rat) - 138) * ((1022 : Rat) * A + dHi2 / 1023) +
            (1023 - (k : Rat)) * ((137 : Rat) * A + dHi2 / 138) ≤ 885 * (2 * M) := by
          have h1 := mul_le_mul_of_nonneg_left hhi_q ha_nn
          have h2 := mul_le_mul_of_nonneg_left hlo_q hb_nn
          linarith
        rw [hkm1]; linarith
      have harg_le :
          ((((k : ℝ) - 1) * muBeta primalCEBound128 137 +
            dBeta primalCEBound128 137 / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 137 : ℝ)) ^ SD_TOURS2 *
              ((1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
                (muBeta primalCEBound128 21 - muBeta primalCEBound128 137))) / 2) ≤ (M : ℝ) := by
        have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have h1 := mul_le_mul_of_nonneg_left betaCert_ce128_137.hmuHi hkm1_nn
        have h2 : dBeta primalCEBound128 137 / (k : ℝ) ≤ (dHi2 : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right betaCert_ce128_137.hdHi (by positivity)
        have hsl : lllLogSlope (94 / 100) ≤ ((48638 / 262144 : Rat) : ℝ) := lllLogSlope_94_100_le
        have hsl_nn := lllLogSlope_nonneg (δ := 94 / 100) (by norm_num) (by norm_num)
        have hinner : (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
            (muBeta primalCEBound128 21 - muBeta primalCEBound128 137) ≤
            (c1_hi : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
          have ha := mul_le_mul hpow1 hsl hsl_nn (by positivity)
          have hb := betaCert_ce128_21.hmuHi
          have hc := muLo_ce128_137
          linarith
        have hinner_nn : 0 ≤ (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
            (muBeta primalCEBound128 21 - muBeta primalCEBound128 137) := by
          have h1' : 0 ≤ (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) :=
            mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k 21) _) hsl_nn
          linarith [muBeta_ce128_137_le_21]
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul hpow2 hinner hinner_nn (by positivity)) hkm1_nn
        have hconvR : ((((k - 1 : Nat) : ℝ) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by exact_mod_cast hconv
        have hkm1R : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
        have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          dsimp only [A]; push_cast; ring
        rw [hkm1R, hAR] at hconvR
        linarith
      have hM_nn : (0 : Rat) ≤ M := by dsimp only [M]; norm_num
      have hexp_le : Real.exp (M : ℝ) ≤ (42104 : ℝ) / 1 := by
        have h1 : Real.exp (M : ℝ) ≤ (expUpperRat 10 4 M : ℝ) :=
          exp_le_expUpperRat hM_nn 10 4 (by decide) (by dsimp only [M]; norm_num)
        have h2 : expUpperRat 10 4 M ≤ (42104 : Rat) / 1 := by
          dsimp only [M]
          norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
        exact h1.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr h2)
      have hT1_ne : SD_TOURS1 ≠ 0 := by decide
      unfold progBkzHermiteBound
      rw [ite_eq_right hk1_eq, ite_eq_right hk128, ite_eq_right hT1_ne]
      exact (Real.exp_le_exp.mpr harg_le).trans hexp_le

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

/-- Initial LLL defect bound directly from `FPCholeskyInv R MU D k FP_P alpha` with `alpha ≤ 287 / 200`:
`fpGTilde R r ≤ lllLogSlope (94 / 100) * martingaleWeight k r` for all `r ≤ k`. -/
theorem fpGTilde_initial_lll_le {k : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hk : 1 ≤ k) (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha50 : alpha ≤ 287 / 200) :
    ∀ r ≤ k, fpGTilde R r ≤ lllLogSlope (94 / 100) * martingaleWeight k r := by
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
  have haR_le : (alpha : ℝ) ≤ (100 : ℝ) / 69 := by
    have h' := Rat.cast_le (K := ℝ).mpr ha50
    have h1 : (alpha : ℝ) ≤ (287 : ℝ) / 200 := by simpa using h'
    linarith
  have haR_pos : (0 : ℝ) < (alpha : ℝ) := by
    have h' : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast hinv.halpha_ge
    linarith
  have hpair : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Ico r k,
      Real.log (gsSqR R i) - Real.log (gsSqR R j) ≤ ((j - i : Nat) : ℝ) * Real.log ((100 : ℝ) / 69) := by
    intro i hi j hj
    have hir := Finset.mem_range.mp hi
    have hjm := (Finset.mem_Ico.mp hj).1
    have hjk := (Finset.mem_Ico.mp hj).2
    have h1 := fp_gsSqQ_ratio hinv (l := i) (j := j) (by omega) hjk
    have h2 : gsSqR R i ≤ ((100 : ℝ) / 69) ^ (j - i) * gsSqR R j := by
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
  have hbound : (k : ℝ) * fpGTilde R r ≤ (k : ℝ) * (lllLogSlope (94 / 100) * martingaleWeight k r) := by
    rw [hdiff_eq]
    calc ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, (Real.log (gsSqR R i) - Real.log (gsSqR R j))
        ≤ ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, ((j - i : Nat) : ℝ) * Real.log ((100 : ℝ) / 69) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair i hi j hj
      _ = (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico r k, ((j - i : Nat) : ℝ)) * Real.log ((100 : ℝ) / 69) := by
          simp_rw [← Finset.sum_mul]
      _ = (k : ℝ) * (martingaleWeight k r / 2) * Real.log ((100 : ℝ) / 69) := by rw [hsum_ji]
      _ = (k : ℝ) * (lllLogSlope (94 / 100) * martingaleWeight k r) := by
          rw [lllLogSlope_94_100]; push_cast; ring
  exact le_of_mul_le_mul_left hbound hk_pos

/-- One `FPPrimalStep` satisfies the exact `fpGTilde` Gauss–Seidel block inequality. -/
private theorem fpPrimalStep_gTilde_le {k beta a : Nat} {B0 R R1 : Fin k → Fin k → Int}
    (hβ2 : 2 ≤ beta) (hβ128 : beta ≤ 137) (ha : a + 1 < k)
    (hlat : SameRowLat R B0) (hstep : FPPrimalStep B0 beta a R R1) :
    let stop := min (a + beta) k
    let s := stop - a
    fpGTilde R1 (a + 1) ≤
      Real.log (primalCEBound128 s : ℝ) +
        (1 - 1 / (s : ℝ)) * fpGTilde R a + (1 / (s : ℝ)) * fpGTilde R stop := by
  intro stop s
  have hs2 : 2 ≤ s := by dsimp only [s, stop]; omega
  have hs128 : s ≤ 137 := by dsimp only [s, stop]; omega
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hdetR : (Matrix.of R).det ≠ 0 := det_ne_zero_of_sameRowLat (sameRowLat_trans' hlat (sameRowLat_symm hstep.hlat)) hstep.hdet
  have hfull : bD (gramMat R1) k = bD (gramMat R) k :=
    bD_full_eq_of_sameRowLat (sameRowLat_trans' hstep.hlat (sameRowLat_symm hlat))
  have hce := hstep.hce (by omega) hstop_le hs128
  have hb1_pos : (0 : ℝ) < (bD (gramMat R1) (a + 1) : ℝ) := by exact_mod_cast bD_gram_pos R1 hstep.hdet (by omega)
  have hba_pos : (0 : ℝ) < (bD (gramMat R) a : ℝ) := by exact_mod_cast bD_gram_pos R hdetR (by omega)
  have hbs_pos : (0 : ℝ) < (bD (gramMat R) stop : ℝ) := by exact_mod_cast bD_gram_pos R hdetR hstop_le
  have hg_pos : (0 : ℝ) < (primalCEBound128 s : ℝ) := primalCEBound128_pos_real (by omega) hs128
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
      Real.log (primalCEBound128 s : ℝ) +
        (1 - 1 / (s : ℝ)) * Real.log (bD (gramMat R) a : ℝ) +
        (1 / (s : ℝ)) * Real.log (bD (gramMat R) stop : ℝ) := by
    simpa only [s, stop, hcoef1] using hlog
  unfold fpGTilde
  rw [hfull, hlin_k]
  linarith only [hlog']

private theorem fpPrimalSweepPrefix_gs_inv {k beta : Nat} {B0 : Fin k → Fin k → Int}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ beta) (hβ128 : beta ≤ 137)
    {m : Nat} {R0 Rm : Fin k → Fin k → Int} (hm : m ≤ k - 1)
    (hlat0 : SameRowLat R0 B0) (hdet0 : (Matrix.of R0).det ≠ 0)
    (hpref : FPPrimalSweepPrefix B0 beta m R0 Rm)
    (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r ≤ k, fpGTilde R0 r ≤ gBar primalCEBound128 k beta r + c * martingaleWeight k r) :
    let c' := (1 - 1 / (bkzNGS k beta : ℝ)) * c
    SameRowLat Rm B0 ∧ (Matrix.of Rm).det ≠ 0 ∧
    (∀ r ≤ m, fpGTilde Rm r ≤ gBar primalCEBound128 k beta r + c' * martingaleWeight k r) ∧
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
        have hstep_gt := fpPrimalStep_gTilde_le hβ2 hβ128 (by omega) hrec.1 hstep
        dsimp only at hstep_gt
        have hleft := hrec.2.2.1 m le_rfl
        have hright : fpGTilde Rm stop ≤ gBar primalCEBound128 k beta stop + c * martingaleWeight k stop :=
          (fpGTilde_mono hrec.2.1 hfull_m (Nat.min_le_right _ _) (hrec.2.2.2 stop (Nat.min_le_right _ _) le_rfl)).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          linarith [(div_le_one hs_pos).mpr this]
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hstop_eq'' : m + blockLen k beta (m + 1) = stop := hstop_eq'
        have hsup' : Real.log (primalCEBound128 s : ℝ) +
            (1 - 1 / (s : ℝ)) * gBar primalCEBound128 k beta m +
            (1 / (s : ℝ)) * gBar primalCEBound128 k beta stop ≤
            gBar primalCEBound128 k beta (m + 1) := by
          have h := gBar_supersolution primalCEBound128 (k := k) (β := beta) (i := m + 1) hβ2 (Nat.succ_pos m) (by omega)
          simpa only [Nat.add_sub_cancel, hstop_eq''] using h
        have hmart' : (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k m +
            (1 / (s : ℝ)) * martingaleWeight k stop ≤
            (1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k (m + 1) := by
          have h := martingaleWeight_gs_step_le (k := k) (β := beta) (i := m + 1) hβ2 (Nat.succ_pos m) (by omega)
          simpa only [Nat.add_sub_cancel, hstop_eq''] using h
        have hstep_comb : fpGTilde Rm1 (m + 1) ≤
            Real.log (primalCEBound128 s : ℝ) +
              (1 - 1 / (s : ℝ)) * (gBar primalCEBound128 k beta m + c' * martingaleWeight k m) +
              (1 / (s : ℝ)) * (gBar primalCEBound128 k beta stop + c * martingaleWeight k stop) := by
          have h1 := mul_le_mul_of_nonneg_left hleft hw1_nn
          have h2 := mul_le_mul_of_nonneg_left hright hw2_nn
          have hstep_gt' : fpGTilde Rm1 (m + 1) ≤
              Real.log (primalCEBound128 s : ℝ) +
                (1 - 1 / (s : ℝ)) * fpGTilde Rm m + (1 / (s : ℝ)) * fpGTilde Rm stop := by
            simpa only [stop, hs_eq] using hstep_gt
          linarith
        have hcm := mul_le_mul_of_nonneg_left hmart' hc
        have hrearr :
            Real.log (primalCEBound128 s : ℝ) +
              (1 - 1 / (s : ℝ)) * (gBar primalCEBound128 k beta m + c' * martingaleWeight k m) +
              (1 / (s : ℝ)) * (gBar primalCEBound128 k beta stop + c * martingaleWeight k stop) =
            (Real.log (primalCEBound128 s : ℝ) + (1 - 1 / (s : ℝ)) * gBar primalCEBound128 k beta m +
              (1 / (s : ℝ)) * gBar primalCEBound128 k beta stop) +
              c * ((1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by dsimp only [c']; ring
        have hrhs : gBar primalCEBound128 k beta (m + 1) + c' * martingaleWeight k (m + 1) =
            gBar primalCEBound128 k beta (m + 1) + c * ((1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k (m + 1)) := by
          dsimp only [c']; ring
        linarith
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := hstep.hbD r (by omega) (Or.inl hr_le_m)
        exact (fpGTilde_mono hstep.hdet hfull_m1 (by omega) hdet_le).trans (hrec.2.2.1 r hr_le_m)
    · have hmin_prev : min (m + beta) k ≤ r := le_trans (by omega) hmin
      exact (hstep.hbD r hr (Or.inr (Or.inl hmin_prev))).trans (hrec.2.2.2 r hr hmin_prev)

private theorem fpPrimalSweepPrefix_gs_inv_sup {k beta : Nat} {B0 : Fin k → Fin k → Int}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ beta) (hβ137 : beta ≤ 137)
    (gSup : Nat → ℝ) (hg0 : gSup 0 = 0)
    (hsup : ∀ m, m < k - 1 →
      let stop := min (m + beta) k
      let s := blockLen k beta (m + 1)
      Real.log (primalCEBound128 s : ℝ) + (1 - 1 / (s : ℝ)) * gSup m + (1 / (s : ℝ)) * gSup stop ≤ gSup (m + 1))
    {m : Nat} {R0 Rm : Fin k → Fin k → Int} (hm : m ≤ k - 1)
    (hlat0 : SameRowLat R0 B0) (hdet0 : (Matrix.of R0).det ≠ 0)
    (hpref : FPPrimalSweepPrefix B0 beta m R0 Rm)
    (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r ≤ k, fpGTilde R0 r ≤ gSup r + c * martingaleWeight k r) :
    let c' := (1 - 1 / (bkzNGS k beta : ℝ)) * c
    SameRowLat Rm B0 ∧ (Matrix.of Rm).det ≠ 0 ∧
    (∀ r ≤ m, fpGTilde Rm r ≤ gSup r + c' * martingaleWeight k r) ∧
    (∀ r ≤ k, min (m + beta) k ≤ r → bD (gramMat Rm) r ≤ bD (gramMat R0) r) := by
  let c' := (1 - 1 / (bkzNGS k beta : ℝ)) * c
  induction hpref with
  | zero R =>
    refine ⟨hlat0, hdet0, fun r hr => ?_, fun _ _ _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr; subst hr0
    simp [fpGTilde_zero, hg0, martingaleWeight_zero]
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
        have hstep_gt := fpPrimalStep_gTilde_le hβ2 hβ137 (by omega) hrec.1 hstep
        dsimp only at hstep_gt
        have hleft := hrec.2.2.1 m le_rfl
        have hright : fpGTilde Rm stop ≤ gSup stop + c * martingaleWeight k stop :=
          (fpGTilde_mono hrec.2.1 hfull_m (Nat.min_le_right _ _) (hrec.2.2.2 stop (Nat.min_le_right _ _) le_rfl)).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          linarith [(div_le_one hs_pos).mpr this]
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hstop_eq'' : m + blockLen k beta (m + 1) = stop := hstop_eq'
        have hsup' : Real.log (primalCEBound128 s : ℝ) +
            (1 - 1 / (s : ℝ)) * gSup m + (1 / (s : ℝ)) * gSup stop ≤ gSup (m + 1) :=
          hsup m (by omega)
        have hmart' : (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k m +
            (1 / (s : ℝ)) * martingaleWeight k stop ≤
            (1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k (m + 1) := by
          have h := martingaleWeight_gs_step_le (k := k) (β := beta) (i := m + 1) hβ2 (Nat.succ_pos m) (by omega)
          simpa only [Nat.add_sub_cancel, hstop_eq''] using h
        have hstep_comb : fpGTilde Rm1 (m + 1) ≤
            Real.log (primalCEBound128 s : ℝ) +
              (1 - 1 / (s : ℝ)) * (gSup m + c' * martingaleWeight k m) +
              (1 / (s : ℝ)) * (gSup stop + c * martingaleWeight k stop) := by
          have h1 := mul_le_mul_of_nonneg_left hleft hw1_nn
          have h2 := mul_le_mul_of_nonneg_left hright hw2_nn
          have hstep_gt' : fpGTilde Rm1 (m + 1) ≤
              Real.log (primalCEBound128 s : ℝ) +
                (1 - 1 / (s : ℝ)) * fpGTilde Rm m + (1 / (s : ℝ)) * fpGTilde Rm stop := by
            simpa only [stop, hs_eq] using hstep_gt
          linarith
        have hcm := mul_le_mul_of_nonneg_left hmart' hc
        have hrearr :
            Real.log (primalCEBound128 s : ℝ) +
              (1 - 1 / (s : ℝ)) * (gSup m + c' * martingaleWeight k m) +
              (1 / (s : ℝ)) * (gSup stop + c * martingaleWeight k stop) =
            (Real.log (primalCEBound128 s : ℝ) + (1 - 1 / (s : ℝ)) * gSup m + (1 / (s : ℝ)) * gSup stop) +
              c * ((1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by dsimp only [c']; ring
        have hrhs : gSup (m + 1) + c' * martingaleWeight k (m + 1) =
            gSup (m + 1) + c * ((1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k (m + 1)) := by
          dsimp only [c']; ring
        linarith
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := hstep.hbD r (by omega) (Or.inl hr_le_m)
        exact (fpGTilde_mono hstep.hdet hfull_m1 (by omega) hdet_le).trans (hrec.2.2.1 r hr_le_m)
    · have hmin_prev : min (m + beta) k ≤ r := le_trans (by omega) hmin
      exact (hstep.hbD r hr (Or.inr (Or.inl hmin_prev))).trans (hrec.2.2.2 r hr hmin_prev)

private theorem fpPrimalTours_gs_inv_sup {k beta T : Nat} {B0 R0 RT : Fin k → Fin k → Int}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ beta) (hβ137 : beta ≤ 137)
    (gSup : Nat → ℝ) (hg0 : gSup 0 = 0) (hgk : gSup k = 0)
    (hsup : ∀ m, m < k - 1 →
      let stop := min (m + beta) k
      let s := blockLen k beta (m + 1)
      Real.log (primalCEBound128 s : ℝ) + (1 - 1 / (s : ℝ)) * gSup m + (1 / (s : ℝ)) * gSup stop ≤ gSup (m + 1))
    (hlat0 : SameRowLat R0 B0) (hdet0 : (Matrix.of R0).det ≠ 0)
    (htours : FPPrimalTours B0 beta T R0 RT)
    (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hinit : ∀ r ≤ k, fpGTilde R0 r ≤ gSup r + c0 * martingaleWeight k r) :
    SameRowLat RT B0 ∧ (Matrix.of RT).det ≠ 0 ∧
    (∀ r ≤ k, fpGTilde RT r ≤
      gSup r + ((1 - 1 / (bkzNGS k beta : ℝ)) ^ T * c0) * martingaleWeight k r) := by
  induction htours with
  | zero R => exact ⟨hlat0, hdet0, by simpa only [pow_zero, one_mul] using hinit⟩
  | @step T R0 RT RT1 hprev htour ih =>
    have hih := ih hlat0 hdet0 hinit
    have hc_nn : 0 ≤ (1 - 1 / (bkzNGS k beta : ℝ)) ^ T * c0 :=
      mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k beta) T) hc0
    have hsw := fpPrimalSweepPrefix_gs_inv_sup hk2 hβ2 hβ137 gSup hg0 hsup le_rfl hih.1 hih.2.1 htour _ hc_nn hih.2.2
    refine ⟨hsw.1, hsw.2.1, fun r hr => ?_⟩
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · rw [fpGTilde_full (by omega), hgk, martingaleWeight_full]; simp
    · have h1 := hsw.2.2.1 r (by omega)
      have hpow : (1 - 1 / (bkzNGS k beta : ℝ)) * ((1 - 1 / (bkzNGS k beta : ℝ)) ^ T * c0) =
          (1 - 1 / (bkzNGS k beta : ℝ)) ^ (T + 1) * c0 := by rw [pow_succ]; ring
      simpa only [hpow] using h1

private theorem fpPrimalTours_gs_inv {k beta T : Nat} {B0 R0 RT : Fin k → Fin k → Int}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ beta) (hβ137 : beta ≤ 137)
    (hlat0 : SameRowLat R0 B0) (hdet0 : (Matrix.of R0).det ≠ 0)
    (htours : FPPrimalTours B0 beta T R0 RT)
    (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hinit : ∀ r ≤ k, fpGTilde R0 r ≤ gBar primalCEBound128 k beta r + c0 * martingaleWeight k r) :
    SameRowLat RT B0 ∧ (Matrix.of RT).det ≠ 0 ∧
    (∀ r ≤ k, fpGTilde RT r ≤
      gBar primalCEBound128 k beta r + ((1 - 1 / (bkzNGS k beta : ℝ)) ^ T * c0) * martingaleWeight k r) :=
  fpPrimalTours_gs_inv_sup hk2 hβ2 hβ137 (gBar primalCEBound128 k beta)
    (gBar_zero primalCEBound128 k beta) (gBar_full primalCEBound128 k beta)
    (fun m hm => by
      have h := gBar_supersolution primalCEBound128 (k := k) (β := beta) (i := m + 1) hβ2 (Nat.succ_pos m) (by omega)
      have hstop : m + blockLen k beta (m + 1) = min (m + beta) k := by unfold blockLen; omega
      simpa only [Nat.add_sub_cancel, hstop] using h)
    hlat0 hdet0 htours c0 hc0 hinit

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


private def logCE137TightNat (s : Nat) : Nat :=
  if s = 137 then 47331613 else lnGbCENat137Tight s + primalCESlackNat128 s

private theorem log_primalCEBound128_tight_le {s : Nat} (hs2 : 2 ≤ s) (hs137 : s ≤ 137) :
    Real.log (primalCEBound128 s : ℝ) ≤ (logCE137TightNat s : ℝ) / 16777216 := by
  unfold logCE137TightNat
  by_cases h137 : s = 137
  · subst h137
    simp only [↓reduceIte]
    have hmu := betaCert_ce128_137.hmuHi
    unfold muBeta at hmu
    norm_num at hmu ⊢
    linarith
  · simp only [h137, ↓reduceIte]
    exact log_primalCEBound128_le hs2 hs137

private def gStar1024List : List Nat := [
  0, 356656600, 712617144, 1067881635, 1422450073, 1776322458, 2129498790, 2481979069, 2833763295, 3184851468,
  3535243588, 3884939655, 4233939669, 4582243630, 4929851538, 5276763393, 5622979195, 5968498944, 6313322640, 6657450283,
  7000881873, 7343617410, 7685656893, 8027000323, 8367647700, 8707599024, 9046854295, 9385413513, 9723276678, 10060443790,
  10396914849, 10732689855, 11067768807, 11402151706, 11735838552, 12068829345, 12401124085, 12732722771, 13063625404, 13393831984,
  13723342510, 14052156983, 14380275403, 14707697769, 15034424082, 15360454342, 15685788548, 16010426701, 16334368801, 16657614847,
  16980164840, 17302018779, 17623176665, 17943638497, 18263404276, 18582474001, 18900847673, 19218525291, 19535506856, 19851792367,
  20167381825, 20482275229, 20796472580, 21109973877, 21422779121, 21734888311, 22046301448, 22357018531, 22667039561, 22976364537,
  23284993460, 23592926329, 23900163145, 24206703907, 24512548616, 24817697271, 25122149873, 25425906421, 25728966916, 26031331358,
  26332999746, 26633972081, 26934248363, 27233828591, 27532712766, 27830900888, 28128392957, 28425188973, 28721288936, 29016692845,
  29311400701, 29605412504, 29898728254, 30191347952, 30483271597, 30774499189, 31065030728, 31354866214, 31644005648, 31932449029,
  32220196357, 32507247633, 32793602856, 33079262026, 33364225144, 33648492209, 33932063222, 34214938183, 34497117091, 34778599947,
  35059386750, 35339477501, 35618872200, 35897570847, 36175573441, 36452879983, 36729490473, 37005404911, 37280623296, 37555145629,
  37828971910, 38102102139, 38374536316, 38646274440, 38917316512, 39187662532, 39457312500, 39726266415, 39994524278, 40262086089,
  40528951847, 40795121553, 41060595206, 41325372807, 41589454355, 41852839851, 42115529294, 42377522685, 42638820023, 42899421308,
  43159326540, 43418535719, 43677048845, 43934865918, 44191986938, 44448411905, 44704140819, 44959173679, 45213510486, 45467151239,
  45720095939, 45972344585, 46223897177, 46474753716, 46724914201, 46974378632, 47223147009, 47471219331, 47718595599, 47965275813,
  48211259972, 48456548077, 48701140127, 48945036122, 49188236063, 49430739949, 49672547780, 49913659556, 50154075277, 50393794943,
  50632818554, 50871146110, 51108777610, 51345713055, 51581952445, 51817495779, 52052343058, 52286494282, 52519949450, 52752708563,
  52984771620, 53216138622, 53446809569, 53676784460, 53906063296, 54134646077, 54362532803, 54589723473, 54816218088, 55042016648,
  55267119153, 55491525604, 55715236000, 55938250341, 56160568628, 56382190860, 56603117038, 56823347162, 57042881232, 57261719248,
  57479861211, 57697307120, 57914056976, 58130110779, 58345468529, 58560130227, 58774095872, 58987365465, 59199939006, 59411816496,
  59622997934, 59833483321, 60043272657, 60252365942, 60460763177, 60668464361, 60875469495, 61081778579, 61287391614, 61492308599,
  61696529535, 61900054422, 62102883260, 62305016049, 62506452790, 62707193483, 62907238127, 63106586723, 63305239271, 63503195771,
  63700456224, 63897020629, 64092888986, 64288061296, 64482537558, 64676317773, 64869401940, 65061790059, 65253482131, 65444478155,
  65634778131, 65824382059, 66013289939, 66201501770, 66389017553, 66575837287, 66761960972, 66947388608, 67132120195, 67316155732,
  67499495219, 67682138656, 67864086043, 68045337379, 68225892663, 68405751896, 68584915077, 68763382205, 68941153280, 69118228302,
  69294607270, 69470290184, 69645277044, 69819567848, 69993162597, 70166061290, 70338263926, 70509770505, 70680581027, 70850695491,
  71020113897, 71188836244, 71356862531, 71524192758, 71690826925, 71856765031, 72022007076, 72186553059, 72350402980, 72513556839,
  72676014635, 72837776368, 72998842037, 73159211642, 73318885183, 73477862659, 73636144070, 73793729416, 73950618697, 74106811913,
  74262309063, 74417110147, 74571215166, 74724624119, 74877337006, 75029353827, 75180674583, 75331299273, 75481227898, 75630460457,
  75778996951, 75926837381, 76073981746, 76220430047, 76366182285, 76511238459, 76655598571, 76799262621, 76942230609, 77084502536,
  77226078403, 77366958211, 77507141960, 77646629651, 77785421286, 77923516865, 78060916389, 78197619859, 78333627276, 78468938641,
  78603553955, 78737473219, 78870696435, 79003223604, 79135054727, 79266189806, 79396628841, 79526371834, 79655418787, 79783769700,
  79911424575, 80038383414, 80164646218, 80290212988, 80415083725, 80539258431, 80662737107, 80785519755, 80907606375, 81028996969,
  81149691538, 81269690083, 81388992605, 81507599104, 81625509582, 81742724039, 81859242476, 81975064893, 82090191291, 82204621670,
  82318356030, 82431394371, 82543736693, 82655382995, 82766333277, 82876587539, 82986145779, 83095007997, 83203174192, 83310644362,
  83417418506, 83523496623, 83628878712, 83733564770, 83837554796, 83940848788, 84043446744, 84145348662, 84246554539, 84347064373,
  84446878162, 84545995903, 84644417594, 84742143232, 84839172815, 84935506339, 85031143802, 85126085201, 85220330534, 85313879797,
  85406732988, 85498890103, 85590351140, 85681116096, 85771184968, 85860557753, 85949234449, 86037215052, 86124499560, 86211087971,
  86296980282, 86382176490, 86466676594, 86550480590, 86633588477, 86716000253, 86797715916, 86878735464, 86959058895, 87038686208,
  87117617402, 87195852475, 87273391426, 87350234254, 87426380959, 87501831540, 87576585997, 87650644330, 87724006539, 87796672624,
  87868642585, 87939916424, 88010494141, 88080375737, 88149561214, 88218050573, 88285843816, 88352940945, 88419341963, 88485046871,
  88550055673, 88614368371, 88677984969, 88740905470, 88803129878, 88864658197, 88925490431, 88985626584, 89045066660, 89103810665,
  89161858603, 89219210480, 89275866300, 89331826070, 89387089795, 89441657481, 89495529134, 89548704761, 89601184367, 89652967960,
  89704055546, 89754447131, 89804142723, 89853142328, 89901445954, 89949053607, 89995965295, 90042181025, 90087700803, 90132524637,
  90176652534, 90220084501, 90262820544, 90304860671, 90346204888, 90386853201, 90426805617, 90466062141, 90504622780, 90542487539,
  90579656423, 90616129436, 90651906584, 90686987870, 90721373297, 90755062868, 90788056586, 90820354453, 90851956469, 90882862635,
  90913072950, 90942587413, 90971406022, 90999528774, 91026955665, 91053686689, 91079721840, 91105061110, 91129704490, 91153651969,
  91176903536, 91199459176, 91221318876, 91242482620, 91262950391, 91282722173, 91301797948, 91320177697, 91337861402, 91354849043,
  91371140601, 91386736057, 91401635390, 91415838581, 91429345610, 91442156457, 91454271102, 91465689526, 91476411711, 91486437637,
  91495767287, 91504400643, 91512337688, 91519578405, 91526122779, 91531970794, 91537122437, 91541577693, 91545336551, 91548398998,
  91550765024, 91552434619, 91553407774, 91553684481, 91553264735, 91552148529, 91550335859, 91547826722, 91544621116, 91540719040,
  91536120494, 91530825480, 91524834000, 91518146058, 91510761659, 91502680809, 91493903515, 91484429786, 91474259632, 91463393064,
  91451830094, 91439570736, 91426615004, 91412962914, 91398614483, 91383569728, 91367828669, 91351391326, 91334257720, 91316427873,
  91297901809, 91278679552, 91258761127, 91238146561, 91216835880, 91194829113, 91172126288, 91148727435, 91124632584, 91099841766,
  91074355013, 91048172357, 91021293830, 90993719466, 90965449298, 90936483360, 90906821687, 90876464313, 90845411272, 90813662600,
  90781218331, 90748078500, 90714243142, 90679712291, 90644485981, 90608564246, 90571947120, 90534634635, 90496626824, 90457923718,
  90418525347, 90378431742, 90337642930, 90296158940, 90253979797, 90211105527, 90167536152, 90123271695, 90078312175, 90032657611,
  89986308018, 89939263411, 89891523801, 89843089197, 89793959606, 89744135031, 89693615473, 89642400930, 89590491396, 89537886863,
  89484587317, 89430592742, 89375903117, 89320518418, 89264438615, 89207663673, 89150193553, 89092028211, 89033167597, 88973611654,
  88913360321, 88852413529, 88790771202, 88728433259, 88665399609, 88601670154, 88537244788, 88472123395, 88406305851, 88339792022,
  88272581762, 88204674916, 88136071315, 88066770779, 87996773113, 87926078108, 87854685538, 87782595226, 87709807007, 87636320731,
  87562136263, 87487253481, 87411672276, 87335392553, 87258414228, 87180737229, 87102361496, 87023286982, 86943513650, 86863041475,
  86781870441, 86700000544, 86617431789, 86534164191, 86450197774, 86365532573, 86280168629, 86194105994, 86107344727, 86019884895,
  85931726574, 85842869845, 85753314798, 85663061528, 85572110139, 85480460746, 85388113471, 85295068442, 85201325790, 85106885651,
  85011748164, 84915913473, 84819381725, 84722153069, 84624227659, 84525605650, 84426287200, 84326272472, 84225561631, 84124154843,
  84022052278, 83919254105, 83815760498, 83711571629, 83606687671, 83501108798, 83394835182, 83287866997, 83180204417, 83071847614,
  82962796759, 82853052022, 82742613572, 82631481580, 82519656214, 82407137641, 82293926024, 82180021523, 82065424293, 81950134487,
  81834152253, 81717477735, 81600111072, 81482052397, 81363301839, 81243859522, 81123725562, 81002900070, 80881383150, 80759174901,
  80636275417, 80512684782, 80388403073, 80263430357, 80137766692, 80011412127, 79884366702, 79756630446, 79628203377, 79499085501,
  79369276815, 79238777302, 79107586934, 78975705669, 78843133453, 78709870219, 78575915883, 78441270348, 78305933502, 78169905214,
  78033185339, 77895773714, 77757670159, 77618874474, 77479386441, 77339205822, 77198332358, 77056765769, 76914505754, 76771551987,
  76627904120, 76483561779, 76338524566, 76192792054, 76046363790, 75899239293, 75751418052, 75602899524, 75453683134, 75303768273,
  75153154295, 75001840518, 74849826221, 74697110642, 74543692976, 74389572374, 74234747939, 74079218724, 73922983729, 73766041898,
  73608392116, 73450033204, 73290963915, 73131182931, 72970688854, 72809480202, 72647555402, 72484912779, 72321550546, 72157466792,
  71992659465, 71827126350, 71660865028, 71493881695, 71326178163, 71157756211, 70988617588, 70818764101, 70648197409, 70476919143,
  70304930912, 70132234287, 69958830827, 69784722060, 69609909482, 69434394578, 69258178771, 69081263461, 68903650019, 68725339783,
  68546334059, 68366634130, 68186241239, 68005156597, 67823381384, 67640916747, 67457763802, 67273923633, 67089397292, 66904185801,
  66718290147, 66531712310, 66344453088, 66156513426, 65967894051, 65778595660, 65588618919, 65397964467, 65206632913, 65014624840,
  64821940807, 64628581352, 64434547001, 64239838377, 64044456161, 63848400694, 63651672383, 63454271595, 63256198867, 63057454385,
  62858038401, 62657951021, 62457192420, 62255762840, 62053662486, 61850891296, 61647449394, 61443336747, 61238553281, 61033099573,
  60826975456, 60620180720, 60412715110, 60204578327, 59995770024, 59786289809, 59576137367, 59365312209, 59153813799, 58941641549,
  58728794953, 58515273321, 58301075912, 58086202066, 57870650934, 57654422029, 57437514528, 57219927405, 57001659577, 56782709901,
  56563077172, 56342760275, 56121757877, 55900068580, 55677690918, 55454623357, 55230864455, 55006412533, 54781265838, 54555422539,
  54328880977, 54101639292, 53873695160, 53645046569, 53415691329, 53185626994, 52954851324, 52723361656, 52491155604, 52258230256,
  52024582876, 51790210535, 51555110176, 51319278644, 51082712632, 50845408668, 50607363168, 50368572401, 50129032482, 49888739381,
  49647688860, 49405876682, 49163298235, 48919948707, 48675823075, 48430916089, 48185222259, 47938735841, 47691450814, 47443360866,
  47194459369, 46944739437, 46694193707, 46442814416, 46190593364, 45937521868, 45683590715, 45428790108, 45173109593, 44916538015,
  44659063330, 44400672542, 44141351547, 43881084937, 43619855760, 43357645154, 43094431892, 42830191668, 42564894145, 42299717354,
  42034066733, 41767939702, 41501333821, 41234258810, 40966696257, 40698643888, 40430100431, 40161062204, 39891529208, 39621498670,
  39350967778, 39079936607, 38808397936, 38536350320, 38263790872, 37990716603, 37717124558, 37443012763, 37168377048, 36893214289,
  36617521363, 36341295116, 36064532278, 35787229625, 35509383851, 35230991987, 34952050138, 34672695465, 34392767782, 34112288339,
  33831228001, 33549583382, 33267351123, 32984527890, 32701110469, 32417095818, 32132481206, 31847264434, 31561444202, 31275034523,
  30988043694, 30700426159, 30412190990, 30123333408, 29833876844, 29543773797, 29253033521, 28961636330, 28669591605, 28376908940,
  28083583274, 27789578434, 27494919605, 27199585680, 26903570844, 26606964194, 26309664515, 26011665605, 25712961165, 25413544735,
  25113409735, 24812549464, 24510974194, 24208659736, 23905598943, 23601784471, 23297226847, 22991900362, 22685797197, 22378928029,
  22071265888, 21762859935, 21453663277, 21143647624, 20832803935, 20521122896, 20208594971, 19895231231, 19581000724, 19265893126,
  18949897853, 18633003978, 18315222766, 17996520153, 17676884232, 17356302762, 17034797429, 16712339025, 16388862108, 16064407163,
  15738947653, 15412446394, 15084929174, 14756335757, 14426701489, 14095951892, 13764108081, 13431141172, 13097030246, 12761759292,
  12425303928, 12087638564, 11748744182, 11408597019, 11067172439, 10724446572, 10380386951, 10034989373, 9688198328, 9339981795,
  8990306007, 8639135004, 8286430346, 7932151986, 7576256075, 7218696866, 6859424663, 6498397625, 6135543445, 5770799826,
  5404099176, 5035367328, 4664522849, 4291476445, 3916128529, 3538372310, 3158075188, 2775094317, 2389265176, 2000394956,
  1608256621, 1212571740, 812997249, 409090114, 0
]

private noncomputable def gStar1024R (r : Nat) : ℝ :=
  (gStar1024List.getD r 0 : ℝ) / 16777216

private theorem gStar1024_len : gStar1024List.length = 1025 := by decide

private theorem gStar1024_zero : gStar1024R 0 = 0 := by
  unfold gStar1024R
  rw [show gStar1024List.getD 0 0 = 0 by decide]; simp

private theorem gStar1024_one : gStar1024R 1 = (356656600 : ℝ) / 16777216 := by
  unfold gStar1024R
  rw [show gStar1024List.getD 1 0 = 356656600 by decide]; norm_num

private theorem gStar1024_full : gStar1024R 1024 = 0 := by
  unfold gStar1024R
  rw [show gStar1024List.getD 1024 0 = 0 by decide]; simp

private theorem list_getD_drop_nat (l : List Nat) (n j : Nat) :
    (l.drop n).getD j 0 = l.getD (n + j) 0 := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons _ xs => simpa [Nat.succ_add] using ih xs

private def gStar1024SupGo (m : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | [_], _ => true
  | a :: b :: rest, tail =>
    (if m < 1023 then
      let stop := min (m + 137) 1024
      let s := stop - m
      decide (s * logCE137TightNat s + (s - 1) * a + tail.headD 0 ≤ s * b)
     else true) &&
    gStar1024SupGo (m + 1) (b :: rest) tail.tail

private theorem gStar1024SupGo_sound :
    ∀ (xs tail : List Nat) (m j : Nat),
      gStar1024SupGo m xs tail = true →
      j + 1 < xs.length →
      m + j < 1023 →
      let stop := min (m + j + 137) 1024
      let s := stop - (m + j)
      s * logCE137TightNat s + (s - 1) * xs.getD j 0 + tail.getD j 0 ≤
        s * xs.getD (j + 1) 0 := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ hj _; simp at hj
  | cons a rest ih =>
    cases rest with
    | nil => intro _ _ _ _ hj _; simp at hj
    | cons b rest' =>
      intro tail m j hok hj hlt
      simp only [gStar1024SupGo, Bool.and_eq_true] at hok
      cases j with
      | zero =>
        simp only [Nat.add_zero] at hlt ⊢
        have h1 := hok.1
        simp only [hlt, ↓reduceIte, decide_eq_true_eq] at h1
        have hhd : tail.headD 0 = tail.getD 0 0 := by cases tail <;> rfl
        simpa only [List.getD_cons_zero, List.getD_cons_succ, hhd] using h1
      | succ j' =>
        have hrec := ih tail.tail (m + 1) j' hok.2 (by simp at hj ⊢; omega) (by omega)
        have hm : m + 1 + j' = m + (j' + 1) := by omega
        have ht : tail.tail.getD j' 0 = tail.getD (j' + 1) 0 := by
          cases tail <;> simp [List.getD_cons_succ]
        simpa only [hm, ht, List.getD_cons_succ] using hrec

private theorem gStar1024_sup_ok :
    gStar1024SupGo 0 gStar1024List (gStar1024List.drop 137) = true := by decide

private theorem gStar1024_supersolution (m : Nat) (hm : m < 1023) :
    let stop := min (m + 137) 1024
    let s := blockLen 1024 137 (m + 1)
    Real.log (primalCEBound128 s : ℝ) +
      (1 - 1 / (s : ℝ)) * gStar1024R m + (1 / (s : ℝ)) * gStar1024R stop ≤ gStar1024R (m + 1) := by
  intro stop s
  have hs_eq : s = stop - m := by dsimp only [s, stop, blockLen]; omega
  have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
  have hs137 : s ≤ 137 := by dsimp only [s, blockLen]; omega
  have hnat := gStar1024SupGo_sound gStar1024List (gStar1024List.drop 137) 0 m gStar1024_sup_ok
    (by rw [gStar1024_len]; omega) (by omega)
  simp only [Nat.zero_add] at hnat
  have htail_eq : (gStar1024List.drop 137).getD m 0 = gStar1024List.getD stop 0 := by
    rw [list_getD_drop_nat]
    by_cases hlt : m + 137 < 1024
    · have hst : stop = 137 + m := by dsimp only [stop]; omega
      rw [hst]
    · have hst : stop = 1024 := by dsimp only [stop]; omega
      rw [hst]
      by_cases heq : 137 + m = 1024
      · rw [heq]
      · have hgt : gStar1024List.length ≤ 137 + m := by rw [gStar1024_len]; omega
        rw [List.getD_eq_default _ _ hgt, show gStar1024List.getD 1024 0 = 0 by decide]
  rw [htail_eq, ← hs_eq] at hnat
  have hnatR : (s : ℝ) * (logCE137TightNat s : ℝ) + ((s - 1 : Nat) : ℝ) * (gStar1024List.getD m 0 : ℝ) +
      (gStar1024List.getD stop 0 : ℝ) ≤ (s : ℝ) * (gStar1024List.getD (m + 1) 0 : ℝ) := by exact_mod_cast hnat
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hsm1 : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
  rw [hsm1] at hnatR
  have hlog := log_primalCEBound128_tight_le hs2 hs137
  have hdiv : (logCE137TightNat s : ℝ) / 16777216 +
      (1 - 1 / (s : ℝ)) * gStar1024R m + (1 / (s : ℝ)) * gStar1024R stop ≤ gStar1024R (m + 1) := by
    unfold gStar1024R
    have hmul : (s : ℝ) * ((logCE137TightNat s : ℝ) / 16777216 +
        (1 - 1 / (s : ℝ)) * ((gStar1024List.getD m 0 : ℝ) / 16777216) +
        (1 / (s : ℝ)) * ((gStar1024List.getD stop 0 : ℝ) / 16777216)) ≤
        (s : ℝ) * ((gStar1024List.getD (m + 1) 0 : ℝ) / 16777216) := by
      have heqL : (s : ℝ) * ((logCE137TightNat s : ℝ) / 16777216 +
          (1 - 1 / (s : ℝ)) * ((gStar1024List.getD m 0 : ℝ) / 16777216) +
          (1 / (s : ℝ)) * ((gStar1024List.getD stop 0 : ℝ) / 16777216)) =
          ((s : ℝ) * (logCE137TightNat s : ℝ) + ((s : ℝ) - 1) * (gStar1024List.getD m 0 : ℝ) +
            (gStar1024List.getD stop 0 : ℝ)) / 16777216 := by field_simp [hs_pos.ne']
      rw [heqL]; linarith only [hnatR]
    exact le_of_mul_le_mul_left hmul hs_pos
  linarith only [hlog, hdiv]

private def gStar1024HandoffGo (r : Nat) : List Nat → Bool
  | [] => true
  | g :: rest =>
    (if 1 ≤ r ∧ r < 1024 then
      decide (1024 * 1091281 * r * (1024 - r) + 44149917 * r ≤
        1024 * g + 1024 * 742686 * r * (1024 - r))
     else true) &&
    gStar1024HandoffGo (r + 1) rest

private theorem gStar1024HandoffGo_sound :
    ∀ (xs : List Nat) (r0 j : Nat),
      gStar1024HandoffGo r0 xs = true →
      j < xs.length →
      1 ≤ r0 + j → r0 + j < 1024 →
      1024 * 1091281 * (r0 + j) * (1024 - (r0 + j)) + 44149917 * (r0 + j) ≤
        1024 * xs.getD j 0 + 1024 * 742686 * (r0 + j) * (1024 - (r0 + j)) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hj; simp at hj
  | cons g rest ih =>
    intro r0 j hok hj h1 h2
    simp only [gStar1024HandoffGo, Bool.and_eq_true] at hok
    cases j with
    | zero =>
      simp only [Nat.add_zero] at h1 h2 ⊢
      have hcond := hok.1
      simp only [h1, h2, and_self, ↓reduceIte, decide_eq_true_eq] at hcond
      simpa only [List.getD_cons_zero] using hcond
    | succ j' =>
      have hrec := ih (r0 + 1) j' hok.2 (by simp at hj; omega) (by omega) (by omega)
      have hr : r0 + 1 + j' = r0 + (j' + 1) := by omega
      simpa only [hr, List.getD_cons_succ] using hrec

private theorem gStar1024_handoff_ok :
    gStar1024HandoffGo 0 gStar1024List = true := by decide

private theorem gStar1024_handoff_le (r : Nat) (hr : r ≤ 1024) :
    gBar primalCEBound128 1024 21 r ≤
      gStar1024R r + ((742686 : ℝ) / 16777216) * martingaleWeight 1024 r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [gBar_zero, gStar1024_zero, martingaleWeight_zero]; simp
  · rcases Nat.eq_or_lt_of_le hr with rfl | hr_lt
    · rw [gBar_full, gStar1024_full, martingaleWeight_full]; simp
    · have hnat := gStar1024HandoffGo_sound gStar1024List 0 r gStar1024_handoff_ok
        (by rw [gStar1024_len]; omega) (by omega) (by omega)
      simp only [Nat.zero_add] at hnat
      have hnatR : (1024 : ℝ) * 1091281 * (r : ℝ) * ((1024 - r : Nat) : ℝ) + 44149917 * (r : ℝ) ≤
          (1024 : ℝ) * (gStar1024List.getD r 0 : ℝ) + (1024 : ℝ) * 742686 * (r : ℝ) * ((1024 - r : Nat) : ℝ) := by
        exact_mod_cast hnat
      have hmu := betaCert_ce128_21.hmuHi
      have hd := betaCert_ce128_21.hdHi
      have hmw : martingaleWeight 1024 r = (r : ℝ) * ((1024 - r : Nat) : ℝ) := by
        unfold martingaleWeight; rw [Nat.cast_sub hr]
      have hmw_nn : 0 ≤ martingaleWeight 1024 r := by rw [hmw]; positivity
      have h1 : muBeta primalCEBound128 21 * ((r : ℝ) * ((1024 - r : Nat) : ℝ)) ≤
          ((1091281 : ℝ) / 16777216) * ((r : ℝ) * ((1024 - r : Nat) : ℝ)) := by
        rw [← hmw]; exact mul_le_mul_of_nonneg_right (by simpa using hmu) hmw_nn
      have h2 : (r : ℝ) / (1024 : ℝ) * dBeta primalCEBound128 21 ≤
          ((44149917 : ℝ) / 16777216) * (r : ℝ) / 1024 := by
        have := mul_le_mul_of_nonneg_right (by simpa using hd) (Nat.cast_nonneg r)
        linarith
      unfold gBar gStar1024R
      rw [ite_eq_left hr_lt, hmw]
      push_cast
      linarith only [h1, h2, hnatR]

/-- **Unified `dim-1024` Hermite-SVP Quality Theorem (`gamma = 42104 / 1`)**:
Maps `run_fpsd_core`'s exact output across ALL `1 ≤ k ≤ 1024` directly to
`HermiteShortVector 42104 1 basis (R_out ⟨0, hk⟩)`, using exact finite-`k` supersolution `gStar1024`
at `k = 1024` and uniform `target_fpsd128_dim1023` for `1 ≤ k ≤ 1023`! -/
theorem fpsd_hermiteShortVector_dim1024 {k : Nat} (hk : 1 ≤ k) (hkN : k ≤ 1024)
    (basis : Basis k) (hdet : basis.det ≠ 0) {alpha : ℚ} (ha50 : alpha ≤ 287 / 200)
    {R_out : Fin k → Fin k → Int}
    (hlat_out : SameRowLat R_out (fun r c => basis c r))
    (hc1 : k = 1 → R_out = (fun r c => basis c r))
    (hc2 : 2 ≤ k → k ≤ 137 → ∃ R_lll : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧ (Matrix.of R_out).det ≠ 0 ∧
      PrimalBlockCE R_lll R_out 0 k)
    (hc3 : 137 < k → ∃ R_lll R_mid : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧
      (∃ MU0 D0, FPCholeskyInv R_lll MU0 D0 k FP_P alpha) ∧
      FPPrimalTours (fun r c => basis c r) 21 SD_TOURS1 R_lll R_mid ∧
      FPPrimalTours (fun r c => basis c r) 137 SD_TOURS2 R_mid R_out) :
    HermiteShortVector 42104 1 basis (R_out ⟨0, hk⟩) := by
  by_cases hk1024 : k = 1024
  · subst hk1024
    obtain ⟨R_lll, R_mid, hlat_lll, hdet_lll, ⟨MU0, D0, hinv0⟩, htoursA, htoursB⟩ := hc3 (by decide)
    have hlll_init := fpGTilde_initial_lll_le (by decide : 1 ≤ 1024) hinv0 ha50
    have hgb21_ge1 : (1 : ℝ) ≤ (primalCEBound128 21 : ℝ) := by
      exact_mod_cast primalCEBound128_ge_one (by decide) (by decide)
    have hinit1 : ∀ r ≤ 1024, fpGTilde R_lll r ≤
        gBar primalCEBound128 1024 21 r + lllLogSlope (94 / 100) * martingaleWeight 1024 r := fun r hr => by
      have h1 := hlll_init r hr
      have h2 := gBar_nonneg (gammaBarRat := primalCEBound128) (k := 1024) (by decide) hgb21_ge1 r
      linarith
    have hA := fpPrimalTours_gs_inv (by decide) (by decide) (by decide) hlat_lll hdet_lll htoursA
      (lllLogSlope (94 / 100)) (lllLogSlope_nonneg (by norm_num) (by norm_num)) hinit1
    let c2_init : ℝ := (1 - 1 / (bkzNGS 1024 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
      (742686 : ℝ) / 16777216
    have hc2_nn : 0 ≤ c2_init := by
      dsimp only [c2_init]
      have h1 : 0 ≤ (1 - 1 / (bkzNGS 1024 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) :=
        mul_nonneg (pow_nonneg (gsContractionFactor_nonneg 1024 21) _) (lllLogSlope_nonneg (by norm_num) (by norm_num))
      linarith
    have hinit2 : ∀ r ≤ 1024, fpGTilde R_mid r ≤ gStar1024R r + c2_init * martingaleWeight 1024 r := fun r hr => by
      have h1 := hA.2.2 r hr
      have h2 := gStar1024_handoff_le r hr
      dsimp only [c2_init]; linarith
    have hB := fpPrimalTours_gs_inv_sup (by decide) (by decide) (by decide)
      gStar1024R gStar1024_zero gStar1024_full gStar1024_supersolution
      hA.1 hA.2.1 htoursB c2_init hc2_nn hinit2
    have hgt1 := hB.2.2 1 (by decide)
    have hw1 : martingaleWeight 1024 1 = 1023 := by unfold martingaleWeight; norm_num
    rw [gStar1024_one, hw1] at hgt1
    have hc2_le : c2_init ≤ (1 / 1280000 : ℝ) * (48638 / 262144 : ℝ) + (742686 : ℝ) / 16777216 := by
      dsimp only [c2_init]
      have hsl := lllLogSlope_94_100_le
      have hsl_nn := lllLogSlope_nonneg (δ := 94 / 100) (by norm_num) (by norm_num)
      have h1 := mul_le_mul c1_fpsd128_1024 hsl hsl_nn (by positivity)
      norm_num at h1 ⊢; linarith
    set M : Rat := 106478929 / 10000000
    have hgt1_le_2M : fpGTilde R_out 1 ≤ 2 * (M : ℝ) := by
      have hc2_c : (1 - 1 / (bkzNGS 1024 137 : ℝ)) ^ SD_TOURS2 ≤ (1 / 1211 : ℝ) := by
        simpa using c2_fpsd128_1024
      have hmul : (1 - 1 / (bkzNGS 1024 137 : ℝ)) ^ SD_TOURS2 * c2_init ≤
          (1 / 1211 : ℝ) * ((1 / 1280000 : ℝ) * (48638 / 262144 : ℝ) + (742686 : ℝ) / 16777216) :=
        mul_le_mul hc2_c hc2_le hc2_nn (by positivity)
      have hmul1023 := mul_le_mul_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 1023)
      have hq : (356656600 : ℝ) / 16777216 +
          ((1 / 1211 : ℝ) * ((1 / 1280000 : ℝ) * (48638 / 262144 : ℝ) + (742686 : ℝ) / 16777216)) * 1023 ≤
          2 * (M : ℝ) := by dsimp only [M]; norm_num
      exact hgt1.trans ((add_le_add le_rfl hmul1023).trans hq)
    have hdet_out : (Matrix.of R_out).det ≠ 0 := hB.2.1
    have hd1_pos : (0 : ℝ) < (bD (gramMat R_out) 1 : ℝ) := by exact_mod_cast bD_gram_pos R_out hdet_out (by decide)
    have hdk_pos : (0 : ℝ) < (bD (gramMat R_out) 1024 : ℝ) := by exact_mod_cast bD_gram_pos R_out hdet_out le_rfl
    have hlog_d1 : Real.log (bD (gramMat R_out) 1 : ℝ) ≤
        2 * (M : ℝ) + (1 / (1024 : ℝ)) * Real.log (bD (gramMat R_out) 1024 : ℝ) := by
      unfold fpGTilde at hgt1_le_2M; simp only [Nat.cast_one] at hgt1_le_2M; linarith
    have hbD1_le : (bD (gramMat R_out) 1 : ℝ) ≤
        (Real.exp (M : ℝ)) ^ 2 * (bD (gramMat R_out) 1024 : ℝ) ^ ((1 : ℝ) / (1024 : ℝ)) := by
      calc (bD (gramMat R_out) 1 : ℝ)
          = Real.exp (Real.log (bD (gramMat R_out) 1 : ℝ)) := (Real.exp_log hd1_pos).symm
        _ ≤ Real.exp (2 * (M : ℝ) + (1 / (1024 : ℝ)) * Real.log (bD (gramMat R_out) 1024 : ℝ)) :=
            Real.exp_le_exp.mpr hlog_d1
        _ = Real.exp (2 * (M : ℝ)) * Real.exp ((1 / (1024 : ℝ)) * Real.log (bD (gramMat R_out) 1024 : ℝ)) :=
            Real.exp_add _ _
        _ = (Real.exp (M : ℝ)) ^ 2 * (bD (gramMat R_out) 1024 : ℝ) ^ ((1 : ℝ) / (1024 : ℝ)) := by
            rw [Real.rpow_def_of_pos hdk_pos, mul_comm (Real.log _), ← Real.exp_nat_mul]; norm_num
    have hexp_le : Real.exp (M : ℝ) ≤ (42104 : ℝ) / 1 := by
      have h1 : Real.exp (M : ℝ) ≤ (expUpperRat 10 4 M : ℝ) :=
        exp_le_expUpperRat (by dsimp only [M]; norm_num) 10 4 (by decide) (by dsimp only [M]; norm_num)
      have h2 : expUpperRat 10 4 M ≤ (42104 : Rat) / 1 := by
        dsimp only [M]
        norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
      exact h1.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr h2)
    exact hermiteShortVector_of_bD_one_le (by decide) basis hdet hlat_out (Real.exp (M : ℝ))
      (Real.exp_pos _).le hbD1_le hexp_le
  · have hk1023 : k ≤ 1023 := by omega
    have hgk := target_fpsd128_dim1023 k hk hk1023
    by_cases hk1 : k = 1
    · subst hk1
      exact hermiteShortVector_of_bD_one_le le_rfl basis hdet hlat_out 1 zero_le_one
        (by simp) (by norm_num)
    · have hk2 : 2 ≤ k := by omega
      by_cases hk128 : k ≤ 137
      · obtain ⟨R_lll, hlat_lll, _, _, hce⟩ := hc2 hk2 hk128
        have hce' := hce (by omega) le_rfl (by omega)
        simp only [Nat.zero_add, Nat.sub_zero] at hce'
        have h0 : bD (gramMat R_lll) 0 = 1 := by unfold bD; simp
        have hfull : bD (gramMat R_lll) k = bD (gramMat R_out) k :=
          bD_full_eq_of_sameRowLat (sameRowLat_trans' hlat_lll (sameRowLat_symm hlat_out))
        rw [h0, hfull] at hce'
        simp only [Int.cast_one, Real.one_rpow, mul_one] at hce'
        have hg_nn : (0 : ℝ) ≤ (primalCEBound128 k : ℝ) := (primalCEBound128_pos_real hk (by omega)).le
        have hsmall : Real.sqrt (primalCEBound128 k : ℝ) ≤ (42104 : ℝ) / 1 := by
          simpa [progBkzHermiteBound, hk1, hk128] using hgk
        exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out
          (Real.sqrt (primalCEBound128 k : ℝ)) (Real.sqrt_nonneg _)
          (by rw [Real.sq_sqrt hg_nn]; exact hce') hsmall
      · have hk_gt : 137 < k := by omega
        obtain ⟨R_lll, R_mid, hlat_lll, hdet_lll, ⟨MU0, D0, hinv0⟩, htoursA, htoursB⟩ := hc3 hk_gt
        have hlll_init := fpGTilde_initial_lll_le hk hinv0 ha50
        have hgb21_ge1 : (1 : ℝ) ≤ (primalCEBound128 21 : ℝ) := by
          exact_mod_cast primalCEBound128_ge_one (by decide) (by decide)
        have hinit1 : ∀ r ≤ k, fpGTilde R_lll r ≤
            gBar primalCEBound128 k 21 r + lllLogSlope (94 / 100) * martingaleWeight k r := fun r hr => by
          have h1 := hlll_init r hr
          have h2 := gBar_nonneg (gammaBarRat := primalCEBound128) (k := k) (by decide) hgb21_ge1 r
          linarith
        have hA := fpPrimalTours_gs_inv hk2 (by decide) (by decide) hlat_lll hdet_lll htoursA
          (lllLogSlope (94 / 100)) (lllLogSlope_nonneg (by norm_num) (by norm_num)) hinit1
        have hd_mono : dBeta primalCEBound128 21 ≤ dBeta primalCEBound128 137 :=
          dBeta_mono_of_mu_anti primalCEBound128 (by decide) muBeta_ce128_137_le_21
        let c2_init : ℝ := (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
          (muBeta primalCEBound128 21 - muBeta primalCEBound128 137)
        have hc2_nn : 0 ≤ c2_init := by
          dsimp only [c2_init]
          have h1 : 0 ≤ (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) :=
            mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k 21) _) (lllLogSlope_nonneg (by norm_num) (by norm_num))
          linarith [muBeta_ce128_137_le_21]
        have hinit2 : ∀ r ≤ k, fpGTilde R_mid r ≤ gBar primalCEBound128 k 137 r + c2_init * martingaleWeight k r := by
          intro r hr
          have h1 := hA.2.2 r hr
          have hg_diff : gBar primalCEBound128 k 21 r ≤ gBar primalCEBound128 k 137 r +
              (muBeta primalCEBound128 21 - muBeta primalCEBound128 137) * martingaleWeight k r := by
            unfold gBar; split_ifs
            · have hdm := mul_le_mul_of_nonneg_left hd_mono (by positivity : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ))
              have hmul : (r : ℝ) / (k : ℝ) * dBeta primalCEBound128 21 = dBeta primalCEBound128 21 * (r : ℝ) / (k : ℝ) := by ring
              have hmul2 : (r : ℝ) / (k : ℝ) * dBeta primalCEBound128 137 = dBeta primalCEBound128 137 * (r : ℝ) / (k : ℝ) := by ring
              linarith only [hdm, hmul, hmul2]
            · rw [show r = k by omega, martingaleWeight_full]; linarith only []
          dsimp only [c2_init]; linarith
        have hB := fpPrimalTours_gs_inv hk2 (by decide) (by decide) hA.1 hA.2.1 htoursB c2_init hc2_nn hinit2
        have hgt1 := hB.2.2 1 hk
        have hgBar1 : gBar primalCEBound128 k 137 1 =
            ((k : ℝ) - 1) * muBeta primalCEBound128 137 + dBeta primalCEBound128 137 / (k : ℝ) := by
          unfold gBar martingaleWeight
          rw [ite_eq_left (by omega : 1 < k), Nat.cast_sub hk]; push_cast; ring
        have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := by
          unfold martingaleWeight; rw [Nat.cast_sub hk]; push_cast; ring
        rw [hgBar1, hw1] at hgt1
        set C_exp : ℝ := ((k : ℝ) - 1) * muBeta primalCEBound128 137 +
          dBeta primalCEBound128 137 / (k : ℝ) +
          ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 137 : ℝ)) ^ SD_TOURS2 * c2_init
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
        have hexp_le : Real.exp (C_exp / 2) ≤ (42104 : ℝ) / 1 := by
          unfold progBkzHermiteBound at hgk
          rw [ite_eq_right hk1, ite_eq_right hk128, ite_eq_right hT1_ne] at hgk
          exact hgk
        exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out (Real.exp (C_exp / 2))
          (Real.exp_pos _).le hbD1_le hexp_le


-- =====================================================================
-- 6. Track `dim-256` Finite-Tour `gStar` Supersolutions (`gamma = 753 / 50`)
-- =====================================================================

theorem target_fpsd137_dim250_for_256 :
    ∀ k, 1 ≤ k → k ≤ 250 →
      progBkzHermiteBound primalCEBound128 (94 / 100) k 21 SD_TOURS1 137 SD_TOURS2 ≤
        (753 : ℝ) / (50 : ℝ) := by
  intro k hk1 hkn
  have hk1024 : k ≤ 1024 := by omega
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    have hge1 : (1 : ℝ) ≤ (753 : ℝ) / (50 : ℝ) := by norm_num
    simpa [progBkzHermiteBound] using hge1
  · by_cases hk128 : k ≤ 137
    · have hmono := primalCEBound128_le_136 hk1 hk128
      have hsmall : primalCEBound128 136 ≤ ((753 : Rat) / (50 : Rat)) ^ 2 := by
        unfold primalCEBound128 primalCENum137 primalCEDen128 gammaBarCENum137; norm_num
      have hsq : (primalCEBound128 k : ℝ) ≤ ((753 : ℝ) / (50 : ℝ)) ^ 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr (hmono.trans hsmall); simpa using h'
      have hsqrt : Real.sqrt (primalCEBound128 k : ℝ) ≤ (753 : ℝ) / (50 : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      simpa [progBkzHermiteBound, hk1_eq, hk128] using hsqrt
    · have hk_gt : 138 ≤ k := by omega
      have hcf1 : 1 - 1 / (bkzNGS k 21 : ℝ) ≤ 1 - 1 / (bkzNGS 1024 21 : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k 21 : ℝ) := by exact_mod_cast bkzNGS_pos k 21
        have h2 : (bkzNGS k 21 : ℝ) ≤ (bkzNGS 1024 21 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 21) hk1024
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow1 : (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 ≤ ((1 / 1280000 : Rat) : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 21) hcf1 SD_TOURS1).trans c1_fpsd128_1024
      have hcf2 : 1 - 1 / (bkzNGS k 137 : ℝ) ≤ 1 - 1 / (bkzNGS 1024 137 : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k 137 : ℝ) := by exact_mod_cast bkzNGS_pos k 137
        have h2 : (bkzNGS k 137 : ℝ) ≤ (bkzNGS 1024 137 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 137) hk1024
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow2 : (1 - 1 / (bkzNGS k 137 : ℝ)) ^ SD_TOURS2 ≤ ((1 / 1211 : Rat) : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 137) hcf2 SD_TOURS2).trans c2_fpsd128_1024
      set muHi1 : Rat := 1091281 / 16777216
      set muHi2 : Rat := 5568425 / 268435456
      set muLo2 : Rat := 348025 / 16777216
      set dHi2  : Rat := 975759494 / 16777216
      set c1_hi : Rat := 1 / 1280000
      set c2_hi : Rat := 1 / 1211
      set A : Rat := muHi2 + c2_hi * (c1_hi * (48638 / 262144) + (muHi1 - muLo2))
      set M : Rat := 27035022 / 10000000
      have hconv : (((k - 1 : Nat) : Rat) * A + dHi2 / (k : Rat)) / 2 ≤ M := by
        have hkm1 : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by rw [Nat.cast_sub hk1]; simp
        have hlo_q : (137 : Rat) * A + dHi2 / 138 ≤ 2 * M := by dsimp only [A, M, muHi1, muHi2, muLo2, dHi2, c1_hi, c2_hi]; norm_num
        have hhi_q : (249 : Rat) * A + dHi2 / 250 ≤ 2 * M := by dsimp only [A, M, muHi1, muHi2, muLo2, dHi2, c1_hi, c2_hi]; norm_num
        have hkR_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 0 < k)
        have ha_nn : (0 : Rat) ≤ (k : Rat) - 138 := by
          have h138 : (138 : Rat) ≤ (k : Rat) := by exact_mod_cast hk_gt
          linarith
        have hb_nn : (0 : Rat) ≤ 250 - (k : Rat) := by
          have hcut : (k : Rat) ≤ 250 := by exact_mod_cast hkn
          linarith
        have hrecip : (112 : Rat) * (1 / (k : Rat)) ≤ ((k : Rat) - 138) * (1 / 250) + (250 - (k : Rat)) * (1 / 138) := by
          rw [← sub_nonneg]
          have heq : (((k : Rat) - 138) * (1 / 250) + (250 - (k : Rat)) * (1 / 138)) - 112 * (1 / (k : Rat)) =
              ((k : Rat) - 138) * (250 - (k : Rat)) * 112 / ((k : Rat) * 250 * 138) := by
            field_simp [hkR_pos.ne']; ring
          rw [heq]; exact div_nonneg (mul_nonneg (mul_nonneg ha_nn hb_nn) (by norm_num)) (by positivity)
        have hlin : (112 : Rat) * (((k : Rat) - 1) * A) =
            ((k : Rat) - 138) * ((249 : Rat) * A) + (250 - (k : Rat)) * ((137 : Rat) * A) := by ring
        have hd_nn : (0 : Rat) ≤ dHi2 := by dsimp only [dHi2]; norm_num
        have hd_mul := mul_le_mul_of_nonneg_left hrecip hd_nn
        have hcomb : (112 : Rat) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) ≤
            ((k : Rat) - 138) * ((249 : Rat) * A + dHi2 / 250) + (250 - (k : Rat)) * ((137 : Rat) * A + dHi2 / 138) := by
          have heqL : (112 : Rat) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) =
              (112 : Rat) * (((k : Rat) - 1) * A) + dHi2 * ((112 : Rat) * (1 / (k : Rat))) := by ring
          have heqR : ((k : Rat) - 138) * ((249 : Rat) * A + dHi2 / 250) + (250 - (k : Rat)) * ((137 : Rat) * A + dHi2 / 138) =
              (((k : Rat) - 138) * ((249 : Rat) * A) + (250 - (k : Rat)) * ((137 : Rat) * A)) +
                dHi2 * (((k : Rat) - 138) * (1 / 250) + (250 - (k : Rat)) * (1 / 138)) := by ring
          linarith only [heqL, heqR, hlin, hd_mul]
        have hrhs : ((k : Rat) - 138) * ((249 : Rat) * A + dHi2 / 250) +
            (250 - (k : Rat)) * ((137 : Rat) * A + dHi2 / 138) ≤ 112 * (2 * M) := by
          have h1 := mul_le_mul_of_nonneg_left hhi_q ha_nn
          have h2 := mul_le_mul_of_nonneg_left hlo_q hb_nn
          linarith
        rw [hkm1]; linarith
      have harg_le :
          ((((k : ℝ) - 1) * muBeta primalCEBound128 137 +
            dBeta primalCEBound128 137 / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 137 : ℝ)) ^ SD_TOURS2 *
              ((1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
                (muBeta primalCEBound128 21 - muBeta primalCEBound128 137))) / 2) ≤ (M : ℝ) := by
        have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have h1 := mul_le_mul_of_nonneg_left betaCert_ce128_137.hmuHi hkm1_nn
        have h2 : dBeta primalCEBound128 137 / (k : ℝ) ≤ (dHi2 : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right betaCert_ce128_137.hdHi (by positivity)
        have hsl : lllLogSlope (94 / 100) ≤ ((48638 / 262144 : Rat) : ℝ) := lllLogSlope_94_100_le
        have hsl_nn := lllLogSlope_nonneg (δ := 94 / 100) (by norm_num) (by norm_num)
        have hinner : (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
            (muBeta primalCEBound128 21 - muBeta primalCEBound128 137) ≤
            (c1_hi : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
          have ha := mul_le_mul hpow1 hsl hsl_nn (by positivity)
          have hb := betaCert_ce128_21.hmuHi
          have hc := muLo_ce128_137
          linarith
        have hinner_nn : 0 ≤ (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
            (muBeta primalCEBound128 21 - muBeta primalCEBound128 137) := by
          have h1' : 0 ≤ (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) :=
            mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k 21) _) hsl_nn
          linarith [muBeta_ce128_137_le_21]
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul hpow2 hinner hinner_nn (by positivity)) hkm1_nn
        have hconvR : ((((k - 1 : Nat) : ℝ) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by exact_mod_cast hconv
        have hkm1R : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
        have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          dsimp only [A]; push_cast; ring
        rw [hkm1R, hAR] at hconvR; linarith
      have hexp_M : Real.exp (M : ℝ) ≤ (753 : ℝ) / (50 : ℝ) := by
        have h1 : Real.exp (M : ℝ) ≤ (expUpperRat 10 4 M : ℝ) :=
          exp_le_expUpperRat (by dsimp only [M]; norm_num) 10 4 (by decide) (by dsimp only [M]; norm_num)
        have h2 : expUpperRat 10 4 M ≤ (753 : Rat) / (50 : Rat) := by
          dsimp only [M]
          norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
        have h2R : (expUpperRat 10 4 M : ℝ) ≤ (753 : ℝ) / (50 : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr h2; simpa using h'
        exact h1.trans h2R
      have hT1_ne : SD_TOURS1 ≠ 0 := by decide
      unfold progBkzHermiteBound
      rw [ite_eq_right hk1_eq, ite_eq_right hk128, ite_eq_right hT1_ne]
      exact (Real.exp_le_exp.mpr harg_le).trans hexp_M


private def gStar137SupGo (K : Nat) (m : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | [_], _ => true
  | a :: b :: rest, tail =>
    (if m < K - 1 then
      let stop := min (m + 137) K
      let s := stop - m
      decide (s * logCE137TightNat s + (s - 1) * a + tail.headD 0 ≤ s * b)
     else true) &&
    gStar137SupGo K (m + 1) (b :: rest) tail.tail

private theorem gStar137SupGo_sound (K : Nat) :
    ∀ (xs tail : List Nat) (m j : Nat),
      gStar137SupGo K m xs tail = true →
      j + 1 < xs.length →
      m + j < K - 1 →
      let stop := min (m + j + 137) K
      let s := stop - (m + j)
      s * logCE137TightNat s + (s - 1) * xs.getD j 0 + tail.getD j 0 ≤
        s * xs.getD (j + 1) 0 := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ hj _; simp at hj
  | cons a rest ih =>
    cases rest with
    | nil => intro _ _ _ _ hj _; simp at hj
    | cons b rest' =>
      intro tail m j hok hj hlt
      simp only [gStar137SupGo, Bool.and_eq_true] at hok
      cases j with
      | zero =>
        simp only [Nat.add_zero] at hlt ⊢
        have h1 := hok.1
        simp only [hlt, ↓reduceIte, decide_eq_true_eq] at h1
        have hhd : tail.headD 0 = tail.getD 0 0 := by cases tail <;> rfl
        simpa only [List.getD_cons_zero, List.getD_cons_succ, hhd] using h1
      | succ j' =>
        have hrec := ih tail.tail (m + 1) j' hok.2 (by simp at hj ⊢; omega) (by omega)
        have hm : m + 1 + j' = m + (j' + 1) := by omega
        have ht : tail.tail.getD j' 0 = tail.getD (j' + 1) 0 := by
          cases tail <;> simp [List.getD_cons_succ]
        simpa only [hm, ht, List.getD_cons_succ] using hrec

private def gStar137HandoffGo (K H : Nat) (r : Nat) : List Nat → Bool
  | [] => true
  | g :: rest =>
    (if 1 ≤ r ∧ r < K then
      decide (K * 1091281 * r * (K - r) + 44149917 * r ≤
        K * g + K * H * r * (K - r))
     else true) &&
    gStar137HandoffGo K H (r + 1) rest

private theorem gStar137HandoffGo_sound (K H : Nat) :
    ∀ (xs : List Nat) (r0 j : Nat),
      gStar137HandoffGo K H r0 xs = true →
      j < xs.length →
      1 ≤ r0 + j → r0 + j < K →
      K * 1091281 * (r0 + j) * (K - (r0 + j)) + 44149917 * (r0 + j) ≤
        K * xs.getD j 0 + K * H * (r0 + j) * (K - (r0 + j)) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hj; simp at hj
  | cons g rest ih =>
    intro r0 j hok hj h1 h2
    simp only [gStar137HandoffGo, Bool.and_eq_true] at hok
    cases j with
    | zero =>
      simp only [Nat.add_zero] at h1 h2 ⊢
      have hg := hok.1
      simp only [h1, h2, and_self, ↓reduceIte, decide_eq_true_eq] at hg
      simpa only [List.getD_cons_zero] using hg
    | succ j' =>
      have hrec := ih (r0 + 1) j' hok.2 (by simp at hj; omega) (by omega) (by omega)
      have hr : r0 + 1 + j' = r0 + (j' + 1) := by omega
      simpa only [hr, List.getD_cons_succ] using hrec

private theorem fpsd137_hermiteShortVector_of_gStarGen
    {K H gNum gDen : Nat} (hK137 : 137 < K) (hK1024 : K ≤ 1024)
    (gList : List Nat) (hLen : gList.length = K + 1)
    (hEnd0 : gList.getD 0 0 = 0) (hEndK : gList.getD K 0 = 0)
    (hSup : gStar137SupGo K 0 gList (gList.drop 137) = true)
    (hHand : gStar137HandoffGo K H 0 gList = true)
    (M : Rat) (hM_nn : (0 : Rat) ≤ M) (hM_le16 : M ≤ 16)
    (hGt1 : (gList.getD 1 0 : Rat) / 16777216 +
      (1 / 1211 : Rat) * ((1 / 1280000 : Rat) * (48638 / 262144) + (H : Rat) / 16777216) * ((K - 1 : Nat) : Rat) ≤ 2 * M)
    (hExp : expUpperRat 10 4 M ≤ (gNum : Rat) / (gDen : Rat))
    (basis : Basis K) (hdet : basis.det ≠ 0) {alpha : ℚ} (ha50 : alpha ≤ 287 / 200)
    {R_out : Fin K → Fin K → Int}
    (hlat_out : SameRowLat R_out (fun r c => basis c r))
    (hc3 : ∃ R_lll R_mid : Fin K → Fin K → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧
      (Matrix.of R_lll).det ≠ 0 ∧
      (∃ MU0 D0, FPCholeskyInv R_lll MU0 D0 K FP_P alpha) ∧
      FPPrimalTours (fun r c => basis c r) 21 SD_TOURS1 R_lll R_mid ∧
      FPPrimalTours (fun r c => basis c r) 137 SD_TOURS2 R_mid R_out) :
    HermiteShortVector gNum gDen basis (R_out ⟨0, by omega⟩) := by
  have hk : 1 ≤ K := by omega
  have hk2 : 2 ≤ K := by omega
  let gStar : Nat → ℝ := fun r => (gList.getD r 0 : ℝ) / 16777216
  have hgStar_sup : ∀ m, m < K - 1 →
      let stop := min (m + 137) K
      let s := blockLen K 137 (m + 1)
      Real.log (primalCEBound128 s : ℝ) +
        (1 - 1 / (s : ℝ)) * gStar m + (1 / (s : ℝ)) * gStar stop ≤
        gStar (m + 1) := by
    intro m hm
    dsimp only
    have hs_eq : blockLen K 137 (m + 1) = min (m + 137) K - m := by
      unfold blockLen; simp [Nat.add_sub_cancel]
    rw [hs_eq]
    have hs2 : 2 ≤ min (m + 137) K - m := by omega
    have hs137 : min (m + 137) K - m ≤ 137 := by omega
    have hs_pos : (0 : ℝ) < ((min (m + 137) K - m : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < min (m + 137) K - m)
    have hlog := log_primalCEBound128_tight_le hs2 hs137
    have hnat := gStar137SupGo_sound K gList (gList.drop 137) 0 m hSup (by omega) (by omega)
    simp only [Nat.zero_add] at hnat
    have hdrop : (gList.drop 137).getD m 0 = gList.getD (min (m + 137) K) 0 := by
      rw [list_getD_drop_nat]
      by_cases hlt : m + 137 < K
      · have hmin : min (m + 137) K = 137 + m := by omega
        rw [hmin]
      · have hmin : min (m + 137) K = K := by omega
        rw [hmin, hEndK]
        by_cases heq : 137 + m = K
        · rw [heq, hEndK]
        · rw [List.getD_eq_default _ _ (by omega)]
    rw [hdrop] at hnat
    have hnatR : ((min (m + 137) K - m : Nat) : ℝ) * (logCE137TightNat (min (m + 137) K - m) : ℝ) +
        ((min (m + 137) K - m - 1 : Nat) : ℝ) * (gList.getD m 0 : ℝ) +
        (gList.getD (min (m + 137) K) 0 : ℝ) ≤
        ((min (m + 137) K - m : Nat) : ℝ) * (gList.getD (m + 1) 0 : ℝ) := by exact_mod_cast hnat
    have hsm1 : ((min (m + 137) K - m - 1 : Nat) : ℝ) = ((min (m + 137) K - m : Nat) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ min (m + 137) K - m)]; simp
    rw [hsm1] at hnatR
    have hdiv : (logCE137TightNat (min (m + 137) K - m) : ℝ) / 16777216 +
        (1 - 1 / ((min (m + 137) K - m : Nat) : ℝ)) * gStar m +
        (1 / ((min (m + 137) K - m : Nat) : ℝ)) * gStar (min (m + 137) K) ≤ gStar (m + 1) := by
      dsimp only [gStar]
      have hmul : ((min (m + 137) K - m : Nat) : ℝ) *
          ((logCE137TightNat (min (m + 137) K - m) : ℝ) / 16777216 +
           (1 - 1 / ((min (m + 137) K - m : Nat) : ℝ)) * ((gList.getD m 0 : ℝ) / 16777216) +
           (1 / ((min (m + 137) K - m : Nat) : ℝ)) * ((gList.getD (min (m + 137) K) 0 : ℝ) / 16777216)) ≤
          ((min (m + 137) K - m : Nat) : ℝ) * ((gList.getD (m + 1) 0 : ℝ) / 16777216) := by
        have heqL : ((min (m + 137) K - m : Nat) : ℝ) *
            ((logCE137TightNat (min (m + 137) K - m) : ℝ) / 16777216 +
             (1 - 1 / ((min (m + 137) K - m : Nat) : ℝ)) * ((gList.getD m 0 : ℝ) / 16777216) +
             (1 / ((min (m + 137) K - m : Nat) : ℝ)) * ((gList.getD (min (m + 137) K) 0 : ℝ) / 16777216)) =
            (((min (m + 137) K - m : Nat) : ℝ) * (logCE137TightNat (min (m + 137) K - m) : ℝ) +
             (((min (m + 137) K - m : Nat) : ℝ) - 1) * (gList.getD m 0 : ℝ) +
             (gList.getD (min (m + 137) K) 0 : ℝ)) / 16777216 := by field_simp [hs_pos.ne']
        rw [heqL]; linarith only [hnatR]
      exact le_of_mul_le_mul_left hmul hs_pos
    linarith only [hlog, hdiv]
  have hgStar_hand : ∀ r ≤ K, gBar primalCEBound128 K 21 r ≤ gStar r + ((H : ℝ) / 16777216) * martingaleWeight K r := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; unfold gBar martingaleWeight; dsimp only [gStar]; rw [hEnd0]; simp
    · by_cases hrK : r = K
      · subst hrK; unfold gBar martingaleWeight; dsimp only [gStar]; rw [hEndK]; simp
      · have h1 : 1 ≤ r := by omega
        have h2 : r < K := by omega
        have hnat := gStar137HandoffGo_sound K H gList 0 r hHand (by omega) (by omega) (by omega)
        simp only [Nat.zero_add] at hnat
        have hnatR : (K : ℝ) * (1091281 : ℝ) * (r : ℝ) * ((K - r : Nat) : ℝ) + (44149917 : ℝ) * (r : ℝ) ≤
            (K : ℝ) * (gList.getD r 0 : ℝ) + (K : ℝ) * (H : ℝ) * (r : ℝ) * ((K - r : Nat) : ℝ) := by exact_mod_cast hnat
        have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
        have hKr : ((K - r : Nat) : ℝ) = (K : ℝ) - (r : ℝ) := by rw [Nat.cast_sub (by omega)]
        have hmw : martingaleWeight K r = (r : ℝ) * ((K - r : Nat) : ℝ) := by
          unfold martingaleWeight; rw [Nat.cast_sub hr]
        have hmw_nn : (0 : ℝ) ≤ martingaleWeight K r := by rw [hmw]; positivity
        have hmu' : muBeta primalCEBound128 21 * ((r : ℝ) * ((K - r : Nat) : ℝ)) ≤
            ((1091281 : ℝ) / 16777216) * ((r : ℝ) * ((K - r : Nat) : ℝ)) := by
          rw [← hmw]; exact mul_le_mul_of_nonneg_right (by simpa using betaCert_ce128_21.hmuHi) hmw_nn
        have hd' : (r : ℝ) / (K : ℝ) * dBeta primalCEBound128 21 ≤
            ((44149917 : ℝ) / 16777216) * (r : ℝ) / (K : ℝ) := by
          have := mul_le_mul_of_nonneg_right (by simpa using betaCert_ce128_21.hdHi) (by positivity : (0 : ℝ) ≤ (r : ℝ) / (K : ℝ))
          have hL : (r : ℝ) / (K : ℝ) * dBeta primalCEBound128 21 = dBeta primalCEBound128 21 * ((r : ℝ) / (K : ℝ)) := mul_comm _ _
          have hR : ((44149917 : ℝ) / 16777216) * ((r : ℝ) / (K : ℝ)) = ((44149917 : ℝ) / 16777216) * (r : ℝ) / (K : ℝ) := by ring
          linarith only [this, hL, hR]
        have hmul : (K : ℝ) * (((1091281 : ℝ) / 16777216) * ((r : ℝ) * ((K - r : Nat) : ℝ)) +
            ((44149917 : ℝ) / 16777216) * (r : ℝ) / (K : ℝ)) ≤
            (K : ℝ) * ((gList.getD r 0 : ℝ) / 16777216 + ((H : ℝ) / 16777216) * ((r : ℝ) * ((K - r : Nat) : ℝ))) := by
          have hL : (K : ℝ) * (((1091281 : ℝ) / 16777216) * ((r : ℝ) * ((K - r : Nat) : ℝ)) +
              ((44149917 : ℝ) / 16777216) * (r : ℝ) / (K : ℝ)) =
              ((K : ℝ) * 1091281 * (r : ℝ) * ((K - r : Nat) : ℝ) + 44149917 * (r : ℝ)) / 16777216 := by
            field_simp [hK_pos.ne']
          have hR : (K : ℝ) * ((gList.getD r 0 : ℝ) / 16777216 + ((H : ℝ) / 16777216) * ((r : ℝ) * ((K - r : Nat) : ℝ))) =
              ((K : ℝ) * (gList.getD r 0 : ℝ) + (K : ℝ) * (H : ℝ) * (r : ℝ) * ((K - r : Nat) : ℝ)) / 16777216 := by ring
          rw [hL, hR]; linarith only [hnatR]
        have hdiv := le_of_mul_le_mul_left hmul hK_pos
        unfold gBar; rw [ite_eq_left h2, hmw]; dsimp only [gStar]
        linarith only [hmu', hd', hdiv]
  obtain ⟨R_lll, R_mid, hlat_lll, hdet_lll, ⟨MU0, D0, hinv0⟩, htoursA, htoursB⟩ := hc3
  have hlll_init := fpGTilde_initial_lll_le hk hinv0 ha50
  have hgb21_ge1 : (1 : ℝ) ≤ (primalCEBound128 21 : ℝ) := by
    exact_mod_cast primalCEBound128_ge_one (by decide) (by decide)
  have hinit1 : ∀ r ≤ K, fpGTilde R_lll r ≤
      gBar primalCEBound128 K 21 r + lllLogSlope (94 / 100) * martingaleWeight K r := fun r hr => by
    have h1 := hlll_init r hr
    have h2 := gBar_nonneg (gammaBarRat := primalCEBound128) (k := K) (by decide) hgb21_ge1 r
    linarith
  have hA := fpPrimalTours_gs_inv hk2 (by decide) (by decide) hlat_lll hdet_lll htoursA
    (lllLogSlope (94 / 100)) (lllLogSlope_nonneg (by norm_num) (by norm_num)) hinit1
  let c2_init : ℝ := (1 - 1 / (bkzNGS K 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) + ((H : ℝ) / 16777216)
  have hc2_nn : 0 ≤ c2_init := by
    dsimp only [c2_init]
    exact add_nonneg (mul_nonneg (pow_nonneg (gsContractionFactor_nonneg K 21) _)
      (lllLogSlope_nonneg (by norm_num) (by norm_num))) (by positivity)
  have hinit2 : ∀ r ≤ K, fpGTilde R_mid r ≤ gStar r + c2_init * martingaleWeight K r := fun r hr => by
    have h1 := hA.2.2 r hr
    have h2 := hgStar_hand r hr
    dsimp only [c2_init]; linarith only [h1, h2]
  have hB := fpPrimalTours_gs_inv_sup hk2 (by decide) (by decide)
    gStar (by dsimp only [gStar]; rw [hEnd0]; simp) (by dsimp only [gStar]; rw [hEndK]; simp)
    hgStar_sup hA.1 hA.2.1 htoursB c2_init hc2_nn hinit2
  have hgt1 := hB.2.2 1 hk
  have hw1 : martingaleWeight K 1 = ((K - 1 : Nat) : ℝ) := by
    unfold martingaleWeight; rw [Nat.cast_sub hk]; simp
  rw [hw1] at hgt1
  have hcf1 : 1 - 1 / (bkzNGS K 21 : ℝ) ≤ 1 - 1 / (bkzNGS 1024 21 : ℝ) := by
    have h1 : (0 : ℝ) < (bkzNGS K 21 : ℝ) := by exact_mod_cast bkzNGS_pos K 21
    have h2 : (bkzNGS K 21 : ℝ) ≤ (bkzNGS 1024 21 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 21) hK1024
    linarith [one_div_le_one_div_of_le h1 h2]
  have hpow1 : (1 - 1 / (bkzNGS K 21 : ℝ)) ^ SD_TOURS1 ≤ ((1 / 1280000 : Rat) : ℝ) :=
    (pow_le_pow_left₀ (gsContractionFactor_nonneg K 21) hcf1 SD_TOURS1).trans c1_fpsd128_1024
  have hcf2 : 1 - 1 / (bkzNGS K 137 : ℝ) ≤ 1 - 1 / (bkzNGS 1024 137 : ℝ) := by
    have h1 : (0 : ℝ) < (bkzNGS K 137 : ℝ) := by exact_mod_cast bkzNGS_pos K 137
    have h2 : (bkzNGS K 137 : ℝ) ≤ (bkzNGS 1024 137 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 137) hK1024
    linarith [one_div_le_one_div_of_le h1 h2]
  have hpow2 : (1 - 1 / (bkzNGS K 137 : ℝ)) ^ SD_TOURS2 ≤ ((1 / 1211 : Rat) : ℝ) :=
    (pow_le_pow_left₀ (gsContractionFactor_nonneg K 137) hcf2 SD_TOURS2).trans c2_fpsd128_1024
  have hsl := lllLogSlope_94_100_le
  have hsl_nn := lllLogSlope_nonneg (δ := 94 / 100) (by norm_num) (by norm_num)
  have hc2_le : c2_init ≤ ((1 / 1280000 : Rat) : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((H : ℝ) / 16777216) := by
    dsimp only [c2_init]
    have ha := mul_le_mul hpow1 hsl hsl_nn (by positivity)
    linarith only [ha]
  have hgt1_le_2M : fpGTilde R_out 1 ≤ 2 * (M : ℝ) := by
    have hterm : (1 - 1 / (bkzNGS K 137 : ℝ)) ^ SD_TOURS2 * c2_init * ((K - 1 : Nat) : ℝ) ≤
        ((1 / 1211 : Rat) : ℝ) * (((1 / 1280000 : Rat) : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((H : ℝ) / 16777216)) * ((K - 1 : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hpow2 hc2_le hc2_nn (by positivity)) (by positivity)
    have hnumR : (gList.getD 1 0 : ℝ) / 16777216 +
        ((1 / 1211 : Rat) : ℝ) * (((1 / 1280000 : Rat) : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((H : ℝ) / 16777216)) * ((K - 1 : Nat) : ℝ) ≤
        2 * (M : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hGt1
      simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h'
    dsimp only [gStar] at hgt1
    linarith only [hgt1, hterm, hnumR]
  have hdet_out : (Matrix.of R_out).det ≠ 0 := hB.2.1
  have hd1_pos : (0 : ℝ) < (bD (gramMat R_out) 1 : ℝ) := by exact_mod_cast bD_gram_pos R_out hdet_out hk
  have hdk_pos : (0 : ℝ) < (bD (gramMat R_out) K : ℝ) := by exact_mod_cast bD_gram_pos R_out hdet_out le_rfl
  have hlog_d1 : Real.log (bD (gramMat R_out) 1 : ℝ) ≤
      2 * (M : ℝ) + (1 / (K : ℝ)) * Real.log (bD (gramMat R_out) K : ℝ) := by
    unfold fpGTilde at hgt1_le_2M; simp only [Nat.cast_one] at hgt1_le_2M; linarith
  have hbD1_le : (bD (gramMat R_out) 1 : ℝ) ≤
      (Real.exp (M : ℝ)) ^ 2 * (bD (gramMat R_out) K : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
    calc (bD (gramMat R_out) 1 : ℝ)
        = Real.exp (Real.log (bD (gramMat R_out) 1 : ℝ)) := (Real.exp_log hd1_pos).symm
      _ ≤ Real.exp (2 * (M : ℝ) + (1 / (K : ℝ)) * Real.log (bD (gramMat R_out) K : ℝ)) := Real.exp_le_exp.mpr hlog_d1
      _ = Real.exp (2 * (M : ℝ)) * Real.exp ((1 / (K : ℝ)) * Real.log (bD (gramMat R_out) K : ℝ)) := Real.exp_add _ _
      _ = (Real.exp (M : ℝ)) ^ 2 * (bD (gramMat R_out) K : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
          rw [Real.rpow_def_of_pos hdk_pos, mul_comm (Real.log _), ← Real.exp_nat_mul]; simp
  have hexp_le : Real.exp (M : ℝ) ≤ (gNum : ℝ) / (gDen : ℝ) := by
    have h1 : Real.exp (M : ℝ) ≤ (expUpperRat 10 4 M : ℝ) :=
      exp_le_expUpperRat hM_nn 10 4 (by decide) hM_le16
    have h2R : (expUpperRat 10 4 M : ℝ) ≤ (gNum : ℝ) / (gDen : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hExp; simpa using h'
    exact h1.trans h2R
  exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out (Real.exp (M : ℝ))
    (Real.exp_pos _).le hbD1_le hexp_le


private def gStar137_256List : List Nat := [
  0, 90844652, 180993811, 270448765, 359210757, 447280998, 534660668, 621350914, 707352852, 792667566, 877296108, 961239500,
  1044498729, 1127075775, 1208971435, 1290186656, 1370722164, 1450578655, 1529756797, 1608257227, 1686080555, 1763227365, 1839698214, 1915493642,
  1990614174, 2065060433, 2138833100, 2211932516, 2284359088, 2356113183, 2427195338, 2497605739, 2567344638, 2636412141, 2704808423, 2772533726,
  2839588255, 2905971948, 2971684928, 3036727164, 3101098581, 3164799756, 3227830522, 3290190669, 3351879942, 3412898041, 3473244621, 3532919288,
  3591921729, 3650251454, 3707907927, 3764890560, 3821198847, 3876832098, 3931789572, 3986070609, 4039674360, 4092600338, 4144847719, 4196415479,
  4247302534, 4297507741, 4347029895, 4395867881, 4444020366, 4491485952, 4538263173, 4584350495, 4629746476, 4674449437, 4718457625, 4761769208,
  4804382528, 4846295725, 4887506476, 4928012768, 4967812411, 5006902959, 5045282172, 5082947387, 5119896218, 5156125753, 5191633255, 5226415797,
  5260470320, 5293793671, 5326382542, 5358233461, 5389342844, 5419706960, 5449321924, 5478183706, 5506288068, 5533630772, 5560207207, 5586012561,
  5611041811, 5635289708, 5658750761, 5681419226, 5703289082, 5724354017, 5744607402, 5764042353, 5782651506, 5800427098, 5817360928, 5833444315,
  5848668045, 5863022320, 5876496688, 5889079993, 5900760191, 5911524286, 5921358174, 5930246447, 5938172153, 5945116430, 5951058051, 5955972710,
  5959830070, 5963808162, 5967312424, 5970340276, 5972889278, 5974969150, 5976561480, 5977663994, 5978275420, 5978392076, 5978013963, 5977138308,
  5975762299, 5973886011, 5971502223, 5968609490, 5965204925, 5961285538, 5956848376, 5951891464, 5946410632, 5940402756, 5933864713, 5926793349,
  5919185394, 5911037624, 5902346733, 5893109752, 5883322785, 5873122995, 5862350195, 5851025635, 5839120180, 5826630444, 5813553068, 5799884718,
  5785622180, 5770762412, 5755302683, 5739240794, 5722575445, 5705320649, 5687484703, 5669022051, 5649941765, 5630239066, 5609937385, 5588989221,
  5567403828, 5545161520, 5522271678, 5498743896, 5474573113, 5449723156, 5424219210, 5398040168, 5371180215, 5343728448, 5315583652, 5286739625,
  5257190068, 5226928521, 5195948404, 5164243016, 5131822628, 5098663053, 5064757143, 5030097554, 4994694813, 4958523211, 4921574928, 4883860642,
  4845353384, 4806102314, 4766060539, 4725199769, 4683510963, 4640984806, 4597611764, 4553402907, 4508327283, 4462374568, 4415534177, 4367795185,
  4319168856, 4269621126, 4219140088, 4167713501, 4115363051, 4062059530, 4007737496, 3952437434, 3896132807, 3838786431, 3780424093, 3720985559,
  3660506174, 3598911460, 3536222531, 3472410505, 3407454462, 3341338391, 3274037910, 3205527429, 3135787930, 3064795650, 2992525953, 2918954968,
  2844050230, 2767807535, 2690171373, 2611109723, 2530588818, 2448572698, 2365022923, 2279899446, 2193158418, 2104754092, 2014636772, 1922764616,
  1829065319, 1733476583, 1635930816, 1536353851, 1434664255, 1330772734, 1224579701, 1115978364, 1004836124, 891010136, 774335878, 654620541,
  531637089, 405107091, 274687485, 139935232, 0
]

private theorem gStar137_256List_len : gStar137_256List.length = 257 := by decide
private theorem gStar137_256List_end0 : gStar137_256List.getD 0 0 = 0 := by decide
private theorem gStar137_256List_endK : gStar137_256List.getD 256 0 = 0 := by decide
private theorem gStar137_256List_sup_ok : gStar137SupGo 256 0 gStar137_256List (gStar137_256List.drop 137) = true := by decide
private theorem gStar137_256List_hand_ok : gStar137HandoffGo 256 735704 0 gStar137_256List = true := by decide


private def gStar137_255List : List Nat := [
  0, 90505418, 180316626, 269434872, 357861367, 445597290, 532643790, 619001982, 704672950, 789657745, 873957390, 957572872,
  1040506172, 1122758086, 1204329560, 1285221321, 1365434066, 1444968462, 1523825146, 1602004728, 1679507791, 1756334894, 1832486575, 1907963360,
  1982765873, 2056894793, 2130350463, 2203133288, 2275243637, 2346682046, 2417448700, 2487543852, 2556967609, 2625720144, 2693801701, 2761212483,
  2827952430, 2894021664, 2959420153, 3024147823, 3088205251, 3151592271, 3214308672, 3276354199, 3337728552, 3398431385, 3458462306, 3517821000,
  3576506979, 3634519705, 3691858591, 3748523131, 3804512636, 3859826363, 3914463654, 3968423658, 4021705890, 4074309525, 4126233538, 4177476847,
  4228038307, 4277916714, 4327110953, 4375619692, 4423441531, 4470575006, 4517018581, 4562770816, 4607830031, 4652194472, 4695862309, 4738831883,
  4781101334, 4822668338, 4863530884, 4903686780, 4943133581, 4981869048, 5019890516, 5057195600, 5093781389, 5129645145, 5164783941, 5199194718,
  5232874323, 5265819447, 5298026620, 5329492257, 5360212626, 5390183843, 5419401878, 5447862493, 5475561451, 5502494140, 5528655748, 5554041252,
  5578645403, 5602462710, 5625487429, 5647713538, 5669134726, 5689744365, 5709535569, 5728500976, 5746632822, 5763922906, 5780362546, 5795942529,
  5810653058, 5824483680, 5837423238, 5849459690, 5860580038, 5870770179, 5880014706, 5888296665, 5895597196, 5901895071, 5907165983, 5911379597,
  5915713942, 5919574457, 5922958563, 5925863818, 5928299944, 5930248527, 5931707294, 5932674973, 5933147882, 5933126023, 5932606622, 5931586867,
  5930066833, 5928039298, 5925502818, 5922454507, 5918891374, 5914810466, 5910209807, 5905085229, 5899433606, 5893251817, 5886536706, 5879285004,
  5871493487, 5863158850, 5854278122, 5844847409, 5835003872, 5824587325, 5813619018, 5802069816, 5789936334, 5777215211, 5763903115, 5749996831,
  5735493316, 5720389841, 5704684206, 5688375110, 5671476567, 5653996874, 5635890476, 5617166444, 5597819998, 5577874570, 5557282659, 5536053519,
  5514167464, 5491633875, 5468462347, 5444647817, 5420154114, 5395006422, 5369183633, 5342679934, 5315584420, 5287795878, 5259308105, 5230114802,
  5200209508, 5169585645, 5138236510, 5106172376, 5073369055, 5039819398, 5005516063, 4970469575, 4934654227, 4898062198, 4860704166, 4822553161,
  4783658344, 4743972823, 4703468307, 4662135755, 4619965852, 4576949064, 4533096461, 4488377090, 4442780629, 4396296492, 4348913753, 4300643677,
  4251452200, 4201327416, 4150257082, 4098262885, 4045315618, 3991349837, 3936406029, 3880457655, 3823467532, 3765461448, 3706379167, 3646256036,
  3585017576, 3522684901, 3459229128, 3394629338, 3328869520, 3261925293, 3193771065, 3124387819, 3053751792, 2981838348, 2908623617, 2834075132,
  2758188690, 2680908782, 2602203385, 2522038733, 2440378866, 2357185345, 2272418121, 2186033347, 2097985274, 2008224208, 1916708306, 1823365262,
  1728132780, 1630943266, 1531722555, 1430389213, 1326853945, 1221017166, 1112772083, 1001986097, 888516362, 772198358, 652839274, 530212076,
  404038331, 273974978, 139578979, 0
]

private theorem gStar137_255List_len : gStar137_255List.length = 256 := by decide
private theorem gStar137_255List_end0 : gStar137_255List.getD 0 0 = 0 := by decide
private theorem gStar137_255List_endK : gStar137_255List.getD 255 0 = 0 := by decide
private theorem gStar137_255List_sup_ok : gStar137SupGo 255 0 gStar137_255List (gStar137_255List.drop 137) = true := by decide
private theorem gStar137_255List_hand_ok : gStar137HandoffGo 255 735643 0 gStar137_255List = true := by decide


private def gStar137_254List : List Nat := [
  0, 90167533, 179642099, 268424914, 356517158, 443919978, 530634490, 616661778, 702002894, 786658860, 870630663, 953920283,
  1036528517, 1118456312, 1199704394, 1280273459, 1360164175, 1439377179, 1517913082, 1595772466, 1672955889, 1749463891, 1825296997, 1900455830,
  1974941071, 2048753061, 2121892207, 2194358876, 2266153605, 2337276580, 2407728053, 2477508130, 2546616986, 2615054863, 2682821966, 2749918233,
  2816343787, 2882098597, 2947182588, 3011596337, 3075339677, 3138412398, 3200814245, 3262544919, 3323604073, 3383991314, 3443706329, 3502748628,
  3561117675, 3618812882, 3675833743, 3732179568, 3787849616, 3842843227, 3897159552, 3950798104, 4003758059, 4056038393, 4107638022, 4158555803,
  4208790531, 4258341091, 4307206150, 4355384310, 4402874105, 4449674001, 4495782556, 4541198091, 4585918853, 4629943010, 4673268904, 4715894675,
  4757818000, 4799036866, 4839549083, 4879352205, 4918443992, 4956821781, 4994483186, 5031425295, 5067645371, 5103140487, 5137907585, 5171943510,
  5205244955, 5237808448, 5269630405, 5300707095, 5331034633, 5360608989, 5389425925, 5417481204, 5444770213, 5471288142, 5497029966, 5521990437,
  5546164064, 5569545103, 5592127533, 5613905042, 5634871001, 5655018526, 5674340253, 5692828419, 5710474823, 5727270784, 5743207088, 5758273937,
  5772460879, 5785756758, 5798149530, 5809626199, 5820172661, 5829773508, 5838411788, 5846068639, 5852722834, 5858350067, 5862920001, 5867610667,
  5871827503, 5875567929, 5878829505, 5881621951, 5883926855, 5885741943, 5887065943, 5887895173, 5888229634, 5888066553, 5887403118, 5886239404,
  5884568190, 5882388031, 5879696040, 5876489227, 5872764639, 5868520301, 5863752043, 5858456741, 5852631272, 5846272482, 5839377101, 5831941905,
  5823963588, 5815439181, 5806364788, 5796877572, 5786817346, 5776205360, 5765012479, 5753235317, 5740870515, 5727914739, 5714364775, 5700217581,
  5685470426, 5670121111, 5654168336, 5637626114, 5620502742, 5602752664, 5584384952, 5565394827, 5545805720, 5525570130, 5504697311, 5483167577,
  5460990309, 5438175101, 5414716892, 5390579509, 5365788137, 5340321669, 5314174290, 5287435097, 5260002875, 5231871422, 5203034439, 5173485466,
  5143217923, 5112225109, 5080517296, 5048070295, 5014876959, 4980929944, 4946239777, 4910780749, 4874545040, 4837543328, 4799748644, 4761210148,
  4721880947, 4681732751, 4640756519, 4598942937, 4556282469, 4512786186, 4468423136, 4423182995, 4377055178, 4330028760, 4282115005, 4233279849,
  4183511385, 4132797372, 4081159496, 4028568549, 3974959089, 3920371601, 3864779548, 3808145746, 3750495983, 3691770023, 3632003212, 3571121072,
  3509144718, 3446045266, 3381801797, 3316398300, 3249810393, 3182012486, 3112985561, 3042705855, 2971148732, 2898290321, 2824098157, 2748568036,
  2671644448, 2593295372, 2513487041, 2432183495, 2349346294, 2264935391, 2178906937, 2091215185, 2001810439, 1910650857, 1817664134, 1722787972,
  1625954779, 1527090388, 1426113366, 1322934419, 1217453960, 1109565197, 999135532, 886022118, 770060434, 651057671, 528786793, 402969369,
  273262337, 139222658, 0
]

private theorem gStar137_254List_len : gStar137_254List.length = 255 := by decide
private theorem gStar137_254List_end0 : gStar137_254List.getD 0 0 = 0 := by decide
private theorem gStar137_254List_endK : gStar137_254List.getD 254 0 = 0 := by decide
private theorem gStar137_254List_sup_ok : gStar137SupGo 254 0 gStar137_254List (gStar137_254List.drop 137) = true := by decide
private theorem gStar137_254List_hand_ok : gStar137HandoffGo 254 735575 0 gStar137_254List = true := by decide


private def gStar137_253List : List Nat := [
  0, 89830965, 178970174, 267418811, 355178025, 442248931, 528632612, 614330121, 699342480, 783670676, 867316690, 950281318,
  1032565506, 1114169981, 1195095440, 1275342549, 1354911947, 1433804243, 1512020020, 1589559837, 1666424232, 1742613731, 1818128958, 1892970592,
  1967138975, 2040634514, 2113457577, 2185608700, 2257088068, 2327895934, 2398032405, 2467497654, 2536291924, 2604415420, 2671868080, 2738650028,
  2804761231, 2870201615, 2934971757, 2999071490, 3062500605, 3125258846, 3187345913, 3248761460, 3309505095, 3369576503, 3428975196, 3487700636,
  3545752236, 3603129490, 3659831709, 3715858150, 3771208155, 3825880873, 3879875819, 3933192168, 3985828895, 4037784917, 4089059091, 4139650212,
  4189557165, 4238778618, 4287313171, 4335159359, 4382315648, 4428780597, 4474552526, 4519629681, 4564010232, 4607692520, 4650674685, 4692954403,
  4734529662, 4775398272, 4815557787, 4855005967, 4893740149, 4931757947, 4969056449, 5005632919, 5041484429, 5076607920, 5111000239, 5144658077,
  5177577964, 5209756315, 5241189398, 5271873329, 5301804078, 5330977407, 5359389079, 5387034482, 5413908804, 5440007022, 5465323887, 5489853907,
  5513591340, 5536530163, 5558664065, 5579986418, 5600490336, 5620168457, 5639013017, 5657015815, 5674168169, 5690460866, 5705884109, 5720427445,
  5734079717, 5746828883, 5758661945, 5769564800, 5779522041, 5788516714, 5796529959, 5803540548, 5809524174, 5814450502, 5819497561, 5824070790,
  5828167610, 5831785579, 5834934419, 5837595716, 5839767197, 5841447590, 5842633213, 5843324068, 5843517381, 5843210339, 5842403018, 5841088197,
  5839264431, 5836928834, 5834078415, 5830710220, 5826822275, 5822410411, 5817471502, 5812002427, 5806000030, 5799461042, 5792382239, 5784760316,
  5776592302, 5767874303, 5758743480, 5749039647, 5738784054, 5727947566, 5716526798, 5704518389, 5691919007, 5678725437, 5664934636, 5650543875,
  5635550954, 5619954572, 5603768743, 5587001764, 5569608080, 5551596762, 5532963030, 5513730316, 5493851119, 5473334693, 5452161352, 5430340477,
  5407881663, 5384779847, 5360998858, 5336563880, 5311453805, 5285662820, 5259280020, 5232204192, 5204429133, 5175948544, 5146755964, 5116844815,
  5086208394, 5054856974, 5022766367, 4989929424, 4956338802, 4922005028, 4886902394, 4851023079, 4814377761, 4776939470, 4738757367, 4699784560,
  4659992758, 4619372920, 4577915731, 4535611656, 4492471767, 4448465110, 4403581363, 4357809940, 4311139915, 4263582553, 4215103790, 4165691720,
  4115334100, 4064052617, 4011818064, 3958564997, 3904333903, 3849098243, 3792820834, 3735527464, 3677157897, 3617747480, 3557221733, 3495601772,
  3432858713, 3368971637, 3303924533, 3237693020, 3170251506, 3101580974, 3031657661, 2960456931, 2887954914, 2814119143, 2738945415, 2662378221,
  2584385538, 2504933600, 2423986447, 2341505639, 2257451129, 2171779069, 2084443710, 1995395358, 1904592170, 1811961840, 1717442071, 1620965271,
  1522457274, 1421836645, 1319014091, 1213890026, 1106357657, 996284385, 883527364, 767922074, 649275704, 527361220, 401900189, 272549550,
  138866265, 0
]

private theorem gStar137_253List_len : gStar137_253List.length = 254 := by decide
private theorem gStar137_253List_end0 : gStar137_253List.getD 0 0 = 0 := by decide
private theorem gStar137_253List_endK : gStar137_253List.getD 253 0 = 0 := by decide
private theorem gStar137_253List_sup_ok : gStar137SupGo 253 0 gStar137_253List (gStar137_253List.drop 137) = true := by decide
private theorem gStar137_253List_hand_ok : gStar137HandoffGo 253 735502 0 gStar137_253List = true := by decide


private def gStar137_252List : List Nat := [
  0, 89495686, 178300795, 266416481, 353843859, 440584013, 526637994, 612006825, 696691493, 780693979, 864015079, 946655739,
  1028616686, 1109898617, 1190502199, 1270428069, 1349676837, 1428249086, 1506145375, 1583366242, 1659912213, 1735783912, 1810982018, 1885506874,
  1959358885, 2032538420, 2105046015, 2176881855, 2248046193, 2318539136, 2388360857, 2457511600, 2525991568, 2593800701, 2660939121, 2727406796,
  2793203652, 2858330266, 2922786472, 2986572059, 3049686772, 3112130311, 3173902330, 3235002437, 3295430317, 3355185482, 3414267394, 3472675466,
  3530409192, 3587467883, 3643850796, 3699557273, 3754586463, 3808937881, 3862610702, 3915603901, 3967916395, 4019547041, 4070494634, 4120758059,
  4170335984, 4219227009, 4267429670, 4314942431, 4361763852, 4407892253, 4453325880, 4498062903, 4542101663, 4585440300, 4628076490, 4670008222,
  4711233304, 4751749291, 4791553944, 4830644598, 4869018868, 4906673842, 4943606784, 4979814766, 5015294729, 5050043520, 5084057830, 5117334189,
  5149869012, 5181658567, 5212698970, 5242986191, 5272515992, 5301284136, 5329286011, 5356516805, 5382971495, 5408644832, 5433531324, 5457625229,
  5480920524, 5503410898, 5525089723, 5545950113, 5565984706, 5585185738, 5603545008, 5621053834, 5637703003, 5653482718, 5668382526, 5682391270,
  5695496908, 5707686442, 5718945769, 5729259482, 5738610627, 5746980344, 5754347405, 5760687503, 5765970303, 5771373834, 5776303535, 5780756827,
  5784731268, 5788236580, 5791254349, 5793782302, 5795819167, 5797361262, 5798408589, 5798958374, 5799007805, 5798556957, 5797598608, 5796131314,
  5794152189, 5791658242, 5788646520, 5785115047, 5781059655, 5776477218, 5771364615, 5765718690, 5759536174, 5752813843, 5745548392, 5737736850,
  5729375323, 5720600972, 5711253611, 5701354490, 5690874474, 5679810178, 5668158241, 5655915331, 5643078233, 5629643904, 5615609615, 5600973166,
  5585733256, 5569903899, 5553493392, 5536456180, 5518801334, 5500524074, 5481647832, 5462125107, 5441965153, 5421148284, 5399683881, 5377581539,
  5354836195, 5331411678, 5307333172, 5282579569, 5257145056, 5231118728, 5204399372, 5176980785, 5148856668, 5120020560, 5090465883, 5060185934,
  5029190986, 4997456851, 4964976380, 4931742230, 4897764928, 4863018766, 4827495923, 4791207077, 4754125258, 4716299627, 4677683292, 4638247962,
  4597984596, 4556883879, 4514936277, 4472152860, 4428502675, 4383975400, 4338560449, 4292246896, 4245046006, 4196923715, 4147868117, 4097866969,
  4046941958, 3995063877, 3942167282, 3888292660, 3833413472, 3777492535, 3720555637, 3662542542, 3603488597, 3543319323, 3482055834, 3419669247,
  3356138643, 3291448011, 3225572970, 3158487928, 3090173868, 3020607027, 2949762769, 2877617224, 2804137925, 2729320669, 2653109947, 2575473736,
  2496378270, 2415787589, 2333663253, 2249965215, 2164649627, 2077670740, 1988978860, 1898532144, 1806258286, 1712094990, 1615974662, 1517823137,
  1417558981, 1315092899, 1210325306, 1103149409, 993432609, 881032060, 765783242, 647493344, 525935332, 400830773, 271836606, 138509793,
  0
]

private theorem gStar137_252List_len : gStar137_252List.length = 253 := by decide
private theorem gStar137_252List_end0 : gStar137_252List.getD 0 0 = 0 := by decide
private theorem gStar137_252List_endK : gStar137_252List.getD 252 0 = 0 := by decide
private theorem gStar137_252List_sup_ok : gStar137SupGo 252 0 gStar137_252List (gStar137_252List.drop 137) = true := by decide
private theorem gStar137_252List_hand_ok : gStar137HandoffGo 252 735423 0 gStar137_252List = true := by decide


private def gStar137_251List : List Nat := [
  0, 89161671, 177633913, 265417847, 352514557, 438925095, 524650483, 609691708, 694050750, 777728406, 860725623, 943043127,
  1024681614, 1105641752, 1185924178, 1265529502, 1344458308, 1422711153, 1500288577, 1577191105, 1653419360, 1728974023, 1803855435, 1878064003,
  1951600094, 2024464245, 2096656642, 2168177537, 2239027036, 2309205314, 2378712613, 2447549138, 2515714827, 2583209803, 2650034035, 2716187448,
  2781670619, 2846483381, 2910625524, 2974096793, 3036896888, 3099025464, 3160482127, 3221266564, 3281378285, 3340816754, 3399581383, 3457671666,
  3515086913, 3571826383, 3627889416, 3683275163, 3737983137, 3792012514, 3845362270, 3898031321, 3950018524, 4001322674, 4051942656, 4101877137,
  4151124719, 4199683936, 4247553254, 4294731231, 4341216188, 4387006372, 4432099951, 4476495267, 4520190460, 4563183206, 4605471494, 4647053133,
  4687925677, 4728086886, 4767534097, 4806264924, 4844276455, 4881565953, 4918130491, 4953967010, 4989072357, 5023443224, 5057076139, 5089967518,
  5122113630, 5153510590, 5184154368, 5214040726, 5243165426, 5271523857, 5299111207, 5325922453, 5351952346, 5377195395, 5401645856, 5425297708,
  5448144639, 5470180020, 5491396967, 5511788116, 5531345704, 5550061530, 5567926913, 5584932639, 5601068910, 5616325274, 5630690575, 5644152769,
  5656698860, 5668314744, 5678985013, 5688692715, 5697418988, 5705142605, 5711839260, 5717478616, 5723238704, 5728524962, 5733334810, 5737665808,
  5741527676, 5744902002, 5747786512, 5750179934, 5752078586, 5753482469, 5754388810, 5754794797, 5754700505, 5754098713, 5752987976, 5751365407,
  5749228016, 5746572850, 5743397934, 5739699098, 5735473218, 5730717171, 5725427803, 5719601844, 5713236070, 5706327175, 5698872190, 5690867219,
  5682449425, 5673458621, 5663916057, 5653792598, 5643084858, 5631789478, 5619903124, 5607422582, 5594344810, 5580667077, 5566387184, 5551503831,
  5536031031, 5519977081, 5503296425, 5485998135, 5468077432, 5449557747, 5430391579, 5410588182, 5390127870, 5369020024, 5347274238, 5324885451,
  5301817490, 5278095540, 5253698494, 5228620537, 5202950766, 5176587966, 5149525935, 5121758374, 5093278823, 5064080702, 5034157309, 5003518917,
  4972141338, 4940017424, 4907139831, 4873519086, 4839129480, 4803963193, 4768030903, 4731305641, 4693836567, 4655576788, 4616498014, 4576591204,
  4535847043, 4494255997, 4451829136, 4408535508, 4364364789, 4319306394, 4273349398, 4226505065, 4178739331, 4130040289, 4080395698, 4029827244,
  3978305719, 3925765681, 3872247615, 3817724983, 3762160603, 3705580261, 3647923723, 3589226334, 3529413616, 3468506683, 3406476653, 3343302606,
  3278968531, 3213450046, 3146721561, 3078764058, 3009553774, 2939066073, 2867277084, 2794154342, 2719693643, 2643839477, 2566559823, 2487820914,
  2407586790, 2325819011, 2242477530, 2157518498, 2070896168, 1982560844, 1892470684, 1800553383, 1706746643, 1610982872, 1513187903, 1413280303,
  1311170778, 1206759741, 1099940400, 990580156, 878536164, 763643902, 645710561, 524509105, 399761103, 271123493, 138153236, 0
]

private theorem gStar137_251List_len : gStar137_251List.length = 252 := by decide
private theorem gStar137_251List_end0 : gStar137_251List.getD 0 0 = 0 := by decide
private theorem gStar137_251List_endK : gStar137_251List.getD 251 0 = 0 := by decide
private theorem gStar137_251List_sup_ok : gStar137SupGo 251 0 gStar137_251List (gStar137_251List.drop 137) = true := by decide
private theorem gStar137_251List_hand_ok : gStar137HandoffGo 251 735338 0 gStar137_251List = true := by decide


theorem fpsd_hermiteShortVector_dim256 {k : Nat} (hk : 1 ≤ k) (hkN : k ≤ 256)
    (basis : Basis k) (hdet : basis.det ≠ 0) {alpha : ℚ} (ha50 : alpha ≤ 287 / 200)
    {R_out : Fin k → Fin k → Int}
    (hlat_out : SameRowLat R_out (fun r c => basis c r))
    (hc1 : k = 1 → R_out = (fun r c => basis c r))
    (hc2 : 2 ≤ k → k ≤ 137 → ∃ R_lll : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧ (Matrix.of R_out).det ≠ 0 ∧
      PrimalBlockCE R_lll R_out 0 k)
    (hc3 : 137 < k → ∃ R_lll R_mid : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧
      (Matrix.of R_lll).det ≠ 0 ∧
      (∃ MU0 D0, FPCholeskyInv R_lll MU0 D0 k FP_P alpha) ∧
      FPPrimalTours (fun r c => basis c r) 21 SD_TOURS1 R_lll R_mid ∧
      FPPrimalTours (fun r c => basis c r) 137 SD_TOURS2 R_mid R_out) :
    HermiteShortVector 753 50 basis (R_out ⟨0, hk⟩) := by
  by_cases hEq256 : k = 256
  · subst hEq256
    have hGt1 : (gStar137_256List.getD 1 0 : Rat) / 16777216 +
        (1 / 1211 : Rat) * ((1 / 1280000 : Rat) * (48638 / 262144) + (735704 : Rat) / 16777216) * ((255 : Nat) : Rat) ≤
        2 * (27119987 / 10000000 : Rat) := by
      have h1 : gStar137_256List.getD 1 0 = 90844652 := by decide
      rw [h1]; norm_num
    have hExp : expUpperRat 10 4 (27119987 / 10000000 : Rat) ≤ (753 : Rat) / (50 : Rat) := by
      norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
    exact fpsd137_hermiteShortVector_of_gStarGen (by decide) (by decide) gStar137_256List
      gStar137_256List_len gStar137_256List_end0 gStar137_256List_endK
      gStar137_256List_sup_ok gStar137_256List_hand_ok
      (27119987 / 10000000) (by norm_num) (by norm_num) hGt1 hExp
      basis hdet ha50 hlat_out (hc3 (by decide))
  by_cases hEq255 : k = 255
  · subst hEq255
    have hGt1 : (gStar137_255List.getD 1 0 : Rat) / 16777216 +
        (1 / 1211 : Rat) * ((1 / 1280000 : Rat) * (48638 / 262144) + (735643 : Rat) / 16777216) * ((254 : Nat) : Rat) ≤
        2 * (27018702 / 10000000 : Rat) := by
      have h1 : gStar137_255List.getD 1 0 = 90505418 := by decide
      rw [h1]; norm_num
    have hExp : expUpperRat 10 4 (27018702 / 10000000 : Rat) ≤ (753 : Rat) / (50 : Rat) := by
      norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
    exact fpsd137_hermiteShortVector_of_gStarGen (by decide) (by decide) gStar137_255List
      gStar137_255List_len gStar137_255List_end0 gStar137_255List_endK
      gStar137_255List_sup_ok gStar137_255List_hand_ok
      (27018702 / 10000000) (by norm_num) (by norm_num) hGt1 hExp
      basis hdet ha50 hlat_out (hc3 (by decide))
  by_cases hEq254 : k = 254
  · subst hEq254
    have hGt1 : (gStar137_254List.getD 1 0 : Rat) / 16777216 +
        (1 / 1211 : Rat) * ((1 / 1280000 : Rat) * (48638 / 262144) + (735575 : Rat) / 16777216) * ((253 : Nat) : Rat) ≤
        2 * (26917819 / 10000000 : Rat) := by
      have h1 : gStar137_254List.getD 1 0 = 90167533 := by decide
      rw [h1]; norm_num
    have hExp : expUpperRat 10 4 (26917819 / 10000000 : Rat) ≤ (753 : Rat) / (50 : Rat) := by
      norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
    exact fpsd137_hermiteShortVector_of_gStarGen (by decide) (by decide) gStar137_254List
      gStar137_254List_len gStar137_254List_end0 gStar137_254List_endK
      gStar137_254List_sup_ok gStar137_254List_hand_ok
      (26917819 / 10000000) (by norm_num) (by norm_num) hGt1 hExp
      basis hdet ha50 hlat_out (hc3 (by decide))
  by_cases hEq253 : k = 253
  · subst hEq253
    have hGt1 : (gStar137_253List.getD 1 0 : Rat) / 16777216 +
        (1 / 1211 : Rat) * ((1 / 1280000 : Rat) * (48638 / 262144) + (735502 : Rat) / 16777216) * ((252 : Nat) : Rat) ≤
        2 * (26817329 / 10000000 : Rat) := by
      have h1 : gStar137_253List.getD 1 0 = 89830965 := by decide
      rw [h1]; norm_num
    have hExp : expUpperRat 10 4 (26817329 / 10000000 : Rat) ≤ (753 : Rat) / (50 : Rat) := by
      norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
    exact fpsd137_hermiteShortVector_of_gStarGen (by decide) (by decide) gStar137_253List
      gStar137_253List_len gStar137_253List_end0 gStar137_253List_endK
      gStar137_253List_sup_ok gStar137_253List_hand_ok
      (26817329 / 10000000) (by norm_num) (by norm_num) hGt1 hExp
      basis hdet ha50 hlat_out (hc3 (by decide))
  by_cases hEq252 : k = 252
  · subst hEq252
    have hGt1 : (gStar137_252List.getD 1 0 : Rat) / 16777216 +
        (1 / 1211 : Rat) * ((1 / 1280000 : Rat) * (48638 / 262144) + (735423 : Rat) / 16777216) * ((251 : Nat) : Rat) ≤
        2 * (26717222 / 10000000 : Rat) := by
      have h1 : gStar137_252List.getD 1 0 = 89495686 := by decide
      rw [h1]; norm_num
    have hExp : expUpperRat 10 4 (26717222 / 10000000 : Rat) ≤ (753 : Rat) / (50 : Rat) := by
      norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
    exact fpsd137_hermiteShortVector_of_gStarGen (by decide) (by decide) gStar137_252List
      gStar137_252List_len gStar137_252List_end0 gStar137_252List_endK
      gStar137_252List_sup_ok gStar137_252List_hand_ok
      (26717222 / 10000000) (by norm_num) (by norm_num) hGt1 hExp
      basis hdet ha50 hlat_out (hc3 (by decide))
  by_cases hEq251 : k = 251
  · subst hEq251
    have hGt1 : (gStar137_251List.getD 1 0 : Rat) / 16777216 +
        (1 / 1211 : Rat) * ((1 / 1280000 : Rat) * (48638 / 262144) + (735338 : Rat) / 16777216) * ((250 : Nat) : Rat) ≤
        2 * (26617491 / 10000000 : Rat) := by
      have h1 : gStar137_251List.getD 1 0 = 89161671 := by decide
      rw [h1]; norm_num
    have hExp : expUpperRat 10 4 (26617491 / 10000000 : Rat) ≤ (753 : Rat) / (50 : Rat) := by
      norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
    exact fpsd137_hermiteShortVector_of_gStarGen (by decide) (by decide) gStar137_251List
      gStar137_251List_len gStar137_251List_end0 gStar137_251List_endK
      gStar137_251List_sup_ok gStar137_251List_hand_ok
      (26617491 / 10000000) (by norm_num) (by norm_num) hGt1 hExp
      basis hdet ha50 hlat_out (hc3 (by decide))
  have hkCut : k ≤ 250 := by omega
  have hgk := target_fpsd137_dim250_for_256 k hk hkCut
  by_cases hk1 : k = 1
  · subst hk1
    exact hermiteShortVector_of_bD_one_le le_rfl basis hdet hlat_out 1 zero_le_one
      (by simp) (by norm_num)
  · have hk2 : 2 ≤ k := by omega
    by_cases hk128 : k ≤ 137
    · obtain ⟨R_lll, hlat_lll, _, _, hce⟩ := hc2 hk2 hk128
      have hce' := hce (by omega) le_rfl (by omega)
      simp only [Nat.zero_add, Nat.sub_zero] at hce'
      have h0 : bD (gramMat R_lll) 0 = 1 := by unfold bD; simp
      have hfull : bD (gramMat R_lll) k = bD (gramMat R_out) k :=
        bD_full_eq_of_sameRowLat (sameRowLat_trans' hlat_lll (sameRowLat_symm hlat_out))
      rw [h0, hfull] at hce'
      simp only [Int.cast_one, Real.one_rpow, mul_one] at hce'
      have hg_nn : (0 : ℝ) ≤ (primalCEBound128 k : ℝ) := (primalCEBound128_pos_real hk (by omega)).le
      have hsmall : Real.sqrt (primalCEBound128 k : ℝ) ≤ (753 : ℝ) / (50 : ℝ) := by
        simpa [progBkzHermiteBound, hk1, hk128] using hgk
      exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out
        (Real.sqrt (primalCEBound128 k : ℝ)) (Real.sqrt_nonneg _)
        (by rw [Real.sq_sqrt hg_nn]; exact hce') hsmall
    · have hk_gt : 137 < k := by omega
      obtain ⟨R_lll, R_mid, hlat_lll, hdet_lll, ⟨MU0, D0, hinv0⟩, htoursA, htoursB⟩ := hc3 hk_gt
      have hlll_init := fpGTilde_initial_lll_le hk hinv0 ha50
      have hgb21_ge1 : (1 : ℝ) ≤ (primalCEBound128 21 : ℝ) := by
        exact_mod_cast primalCEBound128_ge_one (by decide) (by decide)
      have hinit1 : ∀ r ≤ k, fpGTilde R_lll r ≤
          gBar primalCEBound128 k 21 r + lllLogSlope (94 / 100) * martingaleWeight k r := fun r hr => by
        have h1 := hlll_init r hr
        have h2 := gBar_nonneg (gammaBarRat := primalCEBound128) (k := k) (by decide) hgb21_ge1 r
        linarith
      have hA := fpPrimalTours_gs_inv hk2 (by decide) (by decide) hlat_lll hdet_lll htoursA
        (lllLogSlope (94 / 100)) (lllLogSlope_nonneg (by norm_num) (by norm_num)) hinit1
      have hd_mono : dBeta primalCEBound128 21 ≤ dBeta primalCEBound128 137 :=
        dBeta_mono_of_mu_anti primalCEBound128 (by decide) muBeta_ce128_137_le_21
      let c2_init : ℝ := (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
        (muBeta primalCEBound128 21 - muBeta primalCEBound128 137)
      have hc2_nn : 0 ≤ c2_init := by
        dsimp only [c2_init]
        have h1 : 0 ≤ (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) :=
          mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k 21) _) (lllLogSlope_nonneg (by norm_num) (by norm_num))
        linarith [muBeta_ce128_137_le_21]
      have hinit2 : ∀ r ≤ k, fpGTilde R_mid r ≤ gBar primalCEBound128 k 137 r + c2_init * martingaleWeight k r := by
        intro r hr
        have h1 := hA.2.2 r hr
        have hg_diff : gBar primalCEBound128 k 21 r ≤ gBar primalCEBound128 k 137 r +
            (muBeta primalCEBound128 21 - muBeta primalCEBound128 137) * martingaleWeight k r := by
          unfold gBar; split_ifs
          · have hdm := mul_le_mul_of_nonneg_left hd_mono (by positivity : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ))
            have hmul : (r : ℝ) / (k : ℝ) * dBeta primalCEBound128 21 = dBeta primalCEBound128 21 * (r : ℝ) / (k : ℝ) := by ring
            have hmul2 : (r : ℝ) / (k : ℝ) * dBeta primalCEBound128 137 = dBeta primalCEBound128 137 * (r : ℝ) / (k : ℝ) := by ring
            linarith only [hdm, hmul, hmul2]
          · rw [show r = k by omega, martingaleWeight_full]; linarith only []
        dsimp only [c2_init]; linarith
      have hB := fpPrimalTours_gs_inv hk2 (by decide) (by decide) hA.1 hA.2.1 htoursB c2_init hc2_nn hinit2
      have hgt1 := hB.2.2 1 hk
      have hgBar1 : gBar primalCEBound128 k 137 1 =
          ((k : ℝ) - 1) * muBeta primalCEBound128 137 + dBeta primalCEBound128 137 / (k : ℝ) := by
        unfold gBar martingaleWeight
        rw [ite_eq_left (by omega : 1 < k), Nat.cast_sub hk]; push_cast; ring
      have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := by
        unfold martingaleWeight; rw [Nat.cast_sub hk]; push_cast; ring
      rw [hgBar1, hw1] at hgt1
      set C_exp : ℝ := ((k : ℝ) - 1) * muBeta primalCEBound128 137 +
        dBeta primalCEBound128 137 / (k : ℝ) +
        ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 137 : ℝ)) ^ SD_TOURS2 * c2_init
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
      have hexp_le : Real.exp (C_exp / 2) ≤ (753 : ℝ) / (50 : ℝ) := by
        unfold progBkzHermiteBound at hgk
        rw [ite_eq_right hk1, ite_eq_right hk128, ite_eq_right hT1_ne] at hgk
        exact hgk
      exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out (Real.exp (C_exp / 2))
        (Real.exp_pos _).le hbD1_le hexp_le

end HermiteSVP.Gen
