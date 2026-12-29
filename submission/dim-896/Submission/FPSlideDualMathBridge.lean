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

/-- Runtime-`q` (`q ≤ FP_MAX_Q`) primal `fpRho` relative-error bridge under `FPCholeskyInvGap`. -/
theorem primal_fpRho_rel_bounds_q {k lo hi a q : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {Cg alpha M_gs m_gs : ℚ} {η : ℝ}
    (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k) (hqK : q ≤ FP_MAX_Q)
    (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha)
    (hM_gs : ∀ r (hr : r < hi), gsSqQ R r (by omega) ≤ M_gs)
    (hm_gs : ∀ r (hr : r < hi), m_gs ≤ gsSqQ R r (by omega))
    (hm_pos : 0 < m_gs)
    {x : Nat → Int} {X_sum : ℚ}
    (hnz : ∃ t < q, x t ≠ 0)
    (hsumX : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ X_sum) (hX_nn : 0 ≤ X_sum)
    (hprec : let eps8 : ℝ := (Cg : ℝ) * 100 * ((163 / 50 : ℝ) ^ k / (2 : ℝ) ^ FP_P)
             let du : ℝ := 4 * (X_sum : ℝ) * eps8
             let rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
             (FP_MAX_Q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
               (1 + eps8) * rat * du ^ 2 + (2 * (M_gs : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (m_gs : ℝ))) ≤ η) :
    (1 - η) * (fpProjQForm R a q (by omega) x : ℝ) ≤ (fpRho FP_P MU D a q x : ℝ) / (2 : ℝ) ^ FP_P ∧
    (fpRho FP_P MU D a q x : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + η) * (fpProjQForm R a q (by omega) x : ℝ) := by
  have haq : a + q ≤ k := by omega
  have hC_ge : 1 ≤ Cg := inv.hC_ge
  have hC_nn : (0 : ℚ) ≤ Cg := by linarith
  have hC_R : (0 : ℝ) ≤ (Cg : ℝ) := by exact_mod_cast hC_nn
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
  set eps8 : ℝ := (Cg : ℝ) * 100 * ((163 / 50 : ℝ) ^ k / (P2I : ℝ))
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
    have hD_posI : 0 < D (a + r) := (fp_D_pos_gap inv (by omega)).2
    have hD_err : |Dr - gsr| ≤ eps8 * gsr := by
      have h1 := inv.hD_err (a + r) (by omega); rw [hP_castQ] at h1
      have hgf := gapFac_le (lo := lo) (a := a + r) hC_ge
      have h8 : (163 / 50 : ℚ) ^ (a + r) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : |(D (a + r) : ℚ) / (P2I : ℚ) - gsSqQ R (a + r) (by omega)| ≤
          (Cg * 100 * ((163 / 50 : ℚ) ^ k / (P2I : ℚ))) * gsSqQ R (a + r) (by omega) := by
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (bStar_props R inv.hdet (a + r) (by omega)).2.1.le)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hgf (by norm_num))
          (div_le_div_of_nonneg_right h8 h2P_Q.le) (by positivity) (by positivity)
      dsimp only [Dr, gsr, eps8]; simpa using (Rat.cast_le (K := ℝ).mpr h2)
    have hDr_le : Dr ≤ (1 + eps8) * gsr := by linarith [(abs_le.mp hD_err).2]
    have hDr_nn : 0 ≤ Dr := div_nonneg (by exact_mod_cast hD_posI.le) h2P_pos.le
    have hDr_le2M : Dr ≤ 2 * (M_gs : ℝ) := by
      have he1 : eps8 ≤ 1 := by
        have h1q : Cg * (163 / 50 : ℚ) ^ k * 100000000 ≤ (P2I : ℚ) := by
          rw [← hP_castQ]; exact inv.hP_big
        have h1 : (Cg : ℝ) * (163 / 50 : ℝ) ^ k * 100000000 ≤ (P2I : ℝ) := by simpa using (Rat.cast_le (K := ℝ).mpr h1q)
        dsimp only [eps8]; rw [mul_div_assoc', div_le_one h2P_pos]
        have hnn : (0 : ℝ) ≤ (Cg : ℝ) * (163 / 50 : ℝ) ^ k := mul_nonneg hC_R (pow_nonneg (by norm_num) k)
        linarith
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
            have hgf := gapFac_le (lo := lo) (a := a + r) hC_ge
            have h8 : (163 / 50 : ℚ) ^ (a + r) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            have hmuR : |(MU (a + t) (a + r) : ℝ) / (P2I : ℝ) -
                (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ)| ≤ 4 * eps8 := by
              have hq1 : |(MU (a + t) (a + r) : ℚ) / (P2I : ℚ) -
                  gsMuQ R (a + t) (a + r) (by omega) (by omega)| ≤ 4 * (Cg * 100 * ((163 / 50 : ℚ) ^ k / (P2I : ℚ))) := by
                have hstep : gapFac lo (a + r) Cg * 152 * ((163 / 50 : ℚ) ^ (a + r) / (P2I : ℚ)) ≤
                    Cg * 152 * ((163 / 50 : ℚ) ^ k / (P2I : ℚ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hgf (by norm_num))
                    (div_le_div_of_nonneg_right h8 h2P_Q.le) (by positivity) (by positivity)
                have hd0 : 0 ≤ Cg * ((163 / 50 : ℚ) ^ k / (P2I : ℚ)) := mul_nonneg hC_nn (by positivity)
                linarith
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

private theorem pow_1503_1000_le_pow2_85_R {r : Nat} (hr : r ≤ 143) : (1503 / 1000 : ℝ) ^ r ≤ (2 : ℝ) ^ 85 := by
  have h15 : (1503 / 1000 : ℝ) ^ 15 ≤ 4514 / 10 := by norm_num
  have h143 : (1503 / 1000 : ℝ) ^ 143 ≤ (4514 / 10 : ℝ) ^ 9 * (1503 / 1000 : ℝ) ^ 8 := by
    rw [show (143 : Nat) = 15 * 9 + 8 by decide, pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h15 9) (by positivity)
  exact ((pow_le_pow_right₀ (by norm_num) hr).trans h143).trans (by norm_num)

set_option maxHeartbeats 1200000 in
/-- Runtime-`q` (`2 ≤ q ≤ FP_MAX_Q = 144`) dual `fpRho` relative-error bridge under
`FPCholeskyInvGap` and `gsLoBound q ≥ 1/122²`, valid for ALL `2 ≤ k ≤ 1024`. -/
theorem dual_fpRho_rel_bounds_q {k lo hi a q : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {Cg alpha M_gs m_gs : ℚ} {η : ℝ}
    (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k)
    (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha)
    (hM_gs : ∀ r (hr : r < hi), gsSqQ R r (by omega) ≤ M_gs)
    (hm_gs : ∀ r (hr : r < hi), m_gs ≤ gsSqQ R r (by omega))
    (hm_pos : 0 < m_gs)
    (hgs_lo : ∀ j < q, (1 / 122 ^ 2 : ℝ) ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))
    {z : Nat → Int} (hnz : ∃ t < q, z t ≠ 0)
    (hprec : let eps8 : ℝ := (Cg : ℝ) * 100 * ((163 / 50 : ℝ) ^ k / (2 : ℝ) ^ FP_P)
             let epsD : ℝ := 3 * eps8 + (14884 : ℝ) / (2 : ℝ) ^ FP_P
             let rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
             let C_d : ℝ := (2 : ℝ) ^ 106 * eps8
             (FP_MAX_Q : ℝ) * (epsD +
               2 * (1 + epsD) * Real.sqrt rat * C_d +
               (1 + epsD) * rat * C_d ^ 2 +
               (14884 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P) ≤ η) :
    let Q_d : ℝ := gsSq (rowToCol R) (a + (q - 1)) *
      ∑ c : Fin k, dualVecOfU R a q (by omega) (fun r => (z (q - 1 - r) : ℝ)) c ^ 2
    (1 - η) * Q_d ≤ (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ∧
    (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + η) * Q_d := by
  intro Q_d
  have haq : a + q ≤ k := by omega
  have hC_ge : 1 ≤ Cg := inv.hC_ge
  have hC_nn : (0 : ℚ) ≤ Cg := by linarith
  have hC_R : (0 : ℝ) ≤ (Cg : ℝ) := by exact_mod_cast hC_nn
  have hC_ge_R : (1 : ℝ) ≤ (Cg : ℝ) := by exact_mod_cast hC_ge
  have hQ_max : FP_MAX_Q = 144 := rfl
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
  have hP_bigQ : Cg * (163 / 50 : ℚ) ^ k * 100000000 ≤ (P2I : ℚ) := by
    rw [← hP_castQ]; exact inv.hP_big
  have hMU_errQ : ∀ i j (hi' : i < hi) (hj : j < i),
      |(MU i j : ℚ) / (P2I : ℚ) - gsMuQ R i j (by omega) (by omega)| ≤ Cg * 152 * ((163 / 50 : ℚ) ^ j / (P2I : ℚ)) := by
    intro i j hi' hj
    have h := inv.hMU_err i j hi' hj; rw [hP_castQ] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (gapFac_le hC_ge) (by norm_num)) (by positivity))
  have hD_errQ : ∀ i (hi' : i < hi),
      |(D i : ℚ) / (P2I : ℚ) - gsSqQ R i (by omega)| ≤ Cg * 100 * ((163 / 50 : ℚ) ^ i / (P2I : ℚ)) * gsSqQ R i (by omega) := by
    intro i hi'
    have h := inv.hD_err i hi'; rw [hP_castQ] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (gapFac_le hC_ge) (by norm_num)) (by positivity))
      (bStar_props R inv.hdet i (by omega)).2.1.le)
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
  set eps8 : ℝ := (Cg : ℝ) * 100 * ((163 / 50 : ℝ) ^ k / (P2I : ℝ))
  set epsD : ℝ := 3 * eps8 + (14884 : ℝ) / (P2I : ℝ)
  set rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
  set C_d : ℝ := (2 : ℝ) ^ 106 * eps8
  have heps_nn : 0 ≤ eps8 := by positivity
  have heps_le : eps8 ≤ 1 / 10000 := by
    have h1 : (Cg : ℝ) * (163 / 50 : ℝ) ^ k * 100000000 ≤ (P2I : ℝ) := by simpa using (Rat.cast_le (K := ℝ).mpr hP_bigQ)
    dsimp only [eps8]; rw [mul_div_assoc', div_le_div_iff₀ h2P_pos (by norm_num)]
    have hnn : (0 : ℝ) ≤ (Cg : ℝ) * (163 / 50 : ℝ) ^ k := mul_nonneg hC_R (pow_nonneg (by norm_num) k)
    linarith
  have h1_le_eps : 1 / (P2I : ℝ) ≤ eps8 := by
    dsimp only [eps8]; rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ h2P_pos.le
    have h1 : (1 : ℝ) ≤ (163 / 50 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (Cg : ℝ) * (163 / 50 : ℝ) ^ k := by nlinarith
    linarith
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
    intro i hi' j hj
    have h1 := inv.hmu (a + i) (a + j) (by omega) (by omega)
    have h2 := hMU_errQ (a + i) (a + j) (by omega) (by omega)
    have h8 : (163 / 50 : ℚ) ^ (a + j) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : Cg * 152 * ((163 / 50 : ℚ) ^ (a + j) / (P2I : ℚ)) ≤ 4 / 10000 := by
      have hstep : Cg * (163 / 50 : ℚ) ^ (a + j) / (P2I : ℚ) ≤ 1 / 100000000 := by
        rw [div_le_div_iff₀ h2P_Q (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_left h8 hC_nn
        linarith
      have hrew : Cg * 152 * ((163 / 50 : ℚ) ^ (a + j) / (P2I : ℚ)) = 152 * (Cg * (163 / 50 : ℚ) ^ (a + j) / (P2I : ℚ)) := by ring
      rw [hrew]; linarith
    have h4 : |(MU (a + i) (a + j) : ℚ) / (P2I : ℚ)| ≤ 502 / 1000 := by
      have ht := abs_sub_abs_le_abs_sub ((MU (a + i) (a + j) : ℚ) / (P2I : ℚ))
        (gsMuQ R (a + i) (a + j) (by omega) (by omega))
      linarith
    have h5 : |(MU (a + i) (a + j) : ℝ)| / (P2I : ℝ) ≤ 502 / 1000 := by
      have h4R := Rat.cast_le (K := ℝ).mpr h4; push_cast at h4R
      rwa [abs_div, abs_of_pos h2P_pos] at h4R
    exact (div_le_iff₀ h2P_pos).mp h5
  have hPq : (1000 * q : ℝ) ≤ (P2I : ℝ) := by
    have hq144R : (q : ℝ) ≤ 144 := by exact_mod_cast (show q ≤ 144 by omega)
    linarith
  have hLhat_abs : ∀ i < q, ∀ j < i,
      (|fpDualLInv MU a i j| : ℝ) ≤ ((1503 / 1000 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) := by
    have h := fpDualLInv_abs_le_q (MU := MU) (a := a) (q := q)
      (by intro i hi' j hj; rw [hP_castR]; exact hMU_502 i hi' j hj)
      (by rw [hP_castR]; exact hPq)
    intro i hi' j hj; have := h i hi' j hj; rwa [hP_castR] at this
  have hres_all : ∀ i < q, ∀ l < i,
      |Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
        ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ))| ≤
        (q : ℝ) / (P2I : ℝ) := by
    intro i hi' l hl
    have h := fpDualLInv_residual_q (MU := MU) (a := a) (q := q) hi' hl
    rw [hP_castR] at h; exact h
  clear hP2I_eq hP_castR hP_castQ
  have hDelta : ∀ i < q, ∀ l < i,
      |Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l| ≤ (2 : ℝ) ^ 90 * eps8 := by
    intro i hi' l hl
    have hres := hres_all i hi' l hl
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
          (17 / 100 : ℚ) * (Cg * 100 * ((163 / 50 : ℚ) ^ k / (P2I : ℚ))) :=
        h1.trans (by
          have hd : (163 / 50 : ℚ) ^ (a + l) / (P2I : ℚ) ≤ ((163 / 50 : ℚ) ^ k / (P2I : ℚ)) / 9 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 9), div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right h8 h2P_Q.le
          have hstep := mul_le_mul_of_nonneg_left hd (mul_nonneg hC_nn (by norm_num : (0 : ℚ) ≤ 152))
          have hd0 : 0 ≤ Cg * ((163 / 50 : ℚ) ^ k / (P2I : ℚ)) := mul_nonneg hC_nn (by positivity)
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
        (144 : ℝ) * (2 : ℝ) ^ 85 * ((17 / 100 : ℝ) * eps8) := by
      calc |∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l)|
          ≤ ∑ t ∈ Finset.Ico (l + 1) i, |Lhat i t| * |(MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun t _ => abs_mul _ _
        _ ≤ ∑ _t ∈ Finset.Ico (l + 1) i, (2 : ℝ) ^ 85 * ((17 / 100 : ℝ) * eps8) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hmem := Finset.mem_Ico.mp ht
            have hL1 : |Lhat i t| ≤ (2 : ℝ) ^ 85 := by
              dsimp only [Lhat]
              rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos]
              have hb := hLhat_abs i hi' t hmem.2
              have hp := pow_1503_1000_le_pow2_85_R (r := i - t) (by omega)
              calc |(fpDualLInv MU a i t : ℝ)| ≤ ((1503 / 1000 : ℝ) ^ (i - t) - 1) * (P2I : ℝ) := hb
                _ ≤ (2 : ℝ) ^ 85 * (P2I : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hp]) h2P_pos.le
            exact mul_le_mul hL1 (hmu_err t hmem.1 hmem.2.le) (abs_nonneg _) (by positivity)
        _ = ((Finset.Ico (l + 1) i).card : ℝ) * ((2 : ℝ) ^ 85 * ((17 / 100 : ℝ) * eps8)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (144 : ℝ) * (2 : ℝ) ^ 85 * ((17 / 100 : ℝ) * eps8) := by
            have hc : ((Finset.Ico (l + 1) i).card : ℝ) ≤ 144 := by
              rw [Nat.card_Ico]; exact_mod_cast (by omega : i - (l + 1) ≤ 144)
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    have htri1 := abs_sub (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)) -
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l))
        (∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l))
    have htri2 := abs_sub (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)))
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l)
    have hq_eps : (q : ℝ) / (P2I : ℝ) ≤ 144 * eps8 := by
      have hq144 : (q : ℝ) ≤ 144 := by exact_mod_cast (show q ≤ 144 by omega)
      calc (q : ℝ) / (P2I : ℝ) = (q : ℝ) * (1 / (P2I : ℝ)) := by ring
        _ ≤ 144 * eps8 := mul_le_mul hq144 h1_le_eps (by positivity) (by norm_num)
    have hm_il := hmu_err i hl le_rfl
    have hcoef : (144 : ℝ) + (17 / 100 : ℝ) + 144 * (2 : ℝ) ^ 85 * (17 / 100 : ℝ) ≤ (2 : ℝ) ^ 90 := by norm_num
    have hcomb : (144 : ℝ) * eps8 + (17 / 100 : ℝ) * eps8 + 144 * (2 : ℝ) ^ 85 * ((17 / 100 : ℝ) * eps8) ≤ (2 : ℝ) ^ 90 * eps8 := by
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
      have hDlast_pos := (fp_D_pos_gap inv (by omega : a + (q - 1) < hi)).2
      have hDi_pos := (fp_D_pos_gap inv (by omega : a + i < hi)).2
      have hDlast_R : (0 : ℝ) < (D (a + (q - 1)) : ℝ) := by exact_mod_cast hDlast_pos
      have hDi_R : (0 : ℝ) < (D (a + i) : ℝ) := by exact_mod_cast hDi_pos
      have herr_last : |(D (a + (q - 1)) : ℝ) / (P2I : ℝ) - gsSq (rowToCol R) (a + (q - 1))| ≤
          eps8 * gsSq (rowToCol R) (a + (q - 1)) := by
        rw [gsSq_rowToCol_eq_gsSqQ (j := a + (q - 1)) R inv.hdet (by omega)]
        have h1 := hD_errQ (a + (q - 1)) (by omega)
        have h8 : (163 / 50 : ℚ) ^ (a + (q - 1)) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp only [eps8]
        simpa using (Rat.cast_le (K := ℝ).mpr (h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_Q.le) (by positivity))
          (bStar_props R inv.hdet (a + (q - 1)) (by omega)).2.1.le)))
      have herr_i : |(D (a + i) : ℝ) / (P2I : ℝ) - gsSq (rowToCol R) (a + i)| ≤
          eps8 * gsSq (rowToCol R) (a + i) := by
        rw [gsSq_rowToCol_eq_gsSqQ (j := a + i) R inv.hdet (by omega)]
        have h1 := hD_errQ (a + i) (by omega)
        have h8 : (163 / 50 : ℚ) ^ (a + i) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp only [eps8]
        simpa using (Rat.cast_le (K := ℝ).mpr (h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_Q.le) (by positivity))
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
        _ ≤ ∑ _l ∈ Finset.range i, ((2 : ℝ) ^ 90 * eps8) * (122 * Real.sqrt Q_d) := by
            refine Finset.sum_le_sum fun l hl =>
              mul_le_mul (hDelta i hiq l (Finset.mem_range.mp hl)) (hw_le l (by have := Finset.mem_range.mp hl; omega))
                (abs_nonneg _) (by positivity)
        _ = (i : ℝ) * (((2 : ℝ) ^ 90 * eps8) * (122 * Real.sqrt Q_d)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ C_d * Real.sqrt Q_d := by
            have hi144 : (i : ℝ) ≤ 144 := by exact_mod_cast (by omega : i ≤ 144)
            have hcoef : (144 : ℝ) * (122 * (2 : ℝ) ^ 90) ≤ (2 : ℝ) ^ 106 := by norm_num
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi144 (by positivity : (0 : ℝ) ≤ 122 * (2 : ℝ) ^ 90) |>.trans hcoef)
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
-- 3. Exact Rational Quality Certificates (`gamma = 8008 / 1`)
-- =====================================================================

private theorem primalCEBound144_le_8008_sq_check :
    (List.range 144).all (fun i =>
      let s := i + 1
      decide (primalCENum144 s ≤ (8008 : Nat) ^ 2 * (10 * primalCEDen144 s))) = true := by decide

theorem primalCEBound144_le_8008_sq {a : Nat} (ha : 1 ≤ a) (ha144 : a ≤ 144) :
    primalCEBound144 a ≤ (8008 : Rat) ^ 2 := by
  have hchk := List.all_eq_true.mp primalCEBound144_le_8008_sq_check (a - 1) (List.mem_range.mpr (by omega))
  have ha_eq : a - 1 + 1 = a := by omega
  simp only [ha_eq, decide_eq_true_eq] at hchk
  unfold primalCEBound144
  have hd : (0 : Rat) < ((10 * primalCEDen144 a : Nat) : Rat) := by
    unfold primalCEDen144; split_ifs <;> norm_num
  rw [div_le_iff₀ hd]
  exact_mod_cast hchk

theorem primalCEBound144_ge_one {d : Nat} (h1 : 1 ≤ d) (h144 : d ≤ 144) :
    (1 : Rat) ≤ primalCEBound144 d := by
  by_cases hd : d = 144
  · subst hd; unfold primalCEBound144 primalCENum144 primalCEDen144; norm_num
  · have h := gammaBarRatCE144_ge_one h1 h144
    unfold gammaBarRatCE144 at h
    unfold primalCEBound144 primalCENum144 primalCEDen144
    simp only [hd, ↓reduceIte]
    split_ifs <;> (push_cast; linarith)

theorem primalCEBound144_pos_real {d : Nat} (h1 : 1 ≤ d) (h144 : d ≤ 144) :
    (0 : ℝ) < (primalCEBound144 d : ℝ) := by
  have hge : (1 : ℝ) ≤ (primalCEBound144 d : ℝ) := by exact_mod_cast primalCEBound144_ge_one h1 h144
  linarith

private theorem log_10000_9989_le : Real.log ((10000 / 9989 : Rat) : ℝ) ≤ (18466 : ℝ) / 16777216 := by
  have h := log_le_of_expLowerScaled (q := 10000 / 9989) (r := 18466 / 16777216) (by norm_num) (by norm_num) 6 0
    (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  push_cast at h ⊢; exact h

private theorem log_10000_9974_le : Real.log ((10000 / 9974 : Rat) : ℝ) ≤ (43680 : ℝ) / 16777216 := by
  have h := log_le_of_expLowerScaled (q := 10000 / 9974) (r := 43680 / 16777216) (by norm_num) (by norm_num) 6 0
    (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  push_cast at h ⊢; exact h

private theorem log_10000_9877_le : Real.log ((10000 / 9877 : Rat) : ℝ) ≤ (207642 : ℝ) / 16777216 := by
  have h := log_le_of_expLowerScaled (q := 10000 / 9877) (r := 207642 / 16777216) (by norm_num) (by norm_num) 6 0
    (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  push_cast at h ⊢; exact h

private theorem log_10000_9818_le : Real.log ((10000 / 9818 : Rat) : ℝ) ≤ (308161 : ℝ) / 16777216 := by
  have h := log_le_of_expLowerScaled (q := 10000 / 9818) (r := 308161 / 16777216) (by norm_num) (by norm_num) 6 0
    (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  push_cast at h ⊢; exact h

def primalCESlackNat144 (s : Nat) : Nat :=
  if s = 69 then 43680
  else if s = 99 then 207642
  else if s = 125 then 308161
  else 18466

theorem log_primalCEBound144_le {s : Nat} (hs2 : 2 ≤ s) (hs144 : s ≤ 144) :
    Real.log (primalCEBound144 s : ℝ) ≤ ((lnGbCENat144 s + primalCESlackNat144 s : Nat) : ℝ) / 16777216 := by
  rw [primalCEBound144_eq_mul]
  have hden_pos : (0 : ℝ) < (primalCEDen144 s : ℝ) := by unfold primalCEDen144; split_ifs <;> norm_num
  rw [Real.log_mul (div_pos (by norm_num) hden_pos).ne' (primalCERat144_pos_real (by omega) hs144).ne']
  have h1 : Real.log ((10000 : ℝ) / (primalCEDen144 s : ℝ)) ≤ (primalCESlackNat144 s : ℝ) / 16777216 := by
    unfold primalCEDen144 primalCESlackNat144
    split_ifs
    · simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using log_10000_9974_le
    · simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using log_10000_9877_le
    · simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using log_10000_9818_le
    · simpa only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] using log_10000_9989_le
  have hle_gb : (primalCERat144 s : ℝ) ≤ (gammaBarRatCE144 s : ℝ) := by
    exact_mod_cast primalCERat144_le_gammaBar (s := s)
  have h2 := (Real.log_le_log (primalCERat144_pos_real (by omega) hs144) hle_gb).trans (lnGbCENat144_spec hs2 hs144)
  push_cast; linarith

/-- Reusable per-`β` certificate for `primalCEBound144`. -/
structure BetaCertCE144 (β : Nat) (muHi dHi : Rat) : Prop where
  hβ : 2 ≤ β
  hmuHi_nn : 0 ≤ muHi
  hdHi_nn : 0 ≤ dHi
  hmuHi : muBeta primalCEBound144 β ≤ (muHi : ℝ)
  hdHi : dBeta primalCEBound144 β ≤ (dHi : ℝ)

private theorem muBeta_ge_of_expUpper {β : Nat} (hβ : 2 ≤ β) (hβ144 : β ≤ 144)
    {muLo : Rat} (hmu_nn : 0 ≤ muLo) (m p : Nat) (hm : 0 < m)
    (hle : ((β - 1 : Nat) : Rat) * muLo ≤ ((2 ^ p : Nat) : Rat))
    (hcert : expUpperRat m p (((β - 1 : Nat) : Rat) * muLo) ≤ primalCEBound144 β) :
    (muLo : ℝ) ≤ muBeta primalCEBound144 β := by
  have hden_pos : (0 : ℝ) < ((β - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < β - 1 by omega)
  unfold muBeta
  rw [le_div_iff₀ hden_pos]
  have h1 := exp_le_expUpperRat (mul_nonneg (Nat.cast_nonneg _) hmu_nn) m p hm hle
  have h2 : (expUpperRat m p (((β - 1 : Nat) : Rat) * muLo) : ℝ) ≤ (primalCEBound144 β : ℝ) := by exact_mod_cast hcert
  have h3 := (Real.le_log_iff_exp_le (primalCEBound144_pos_real (by omega) hβ144)).mpr (h1.trans h2)
  simpa only [Rat.cast_mul, Rat.cast_natCast, mul_comm] using h3

/-- Instant linear-integer `dBeta` verifier via `lnGbCENat144`! -/
private def dBeta144NatCheck (β muLoNum dHiNum : Nat) (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ β then decide (s * (lnGbCENat144 s + primalCESlackNat144 s) ≤ s * (s - 1) * muLoNum + dHiNum)
  else true

private theorem dBeta144_of_natCheck {β muLoNum dHiNum : Nat} (hβ : 2 ≤ β) (hβ144 : β ≤ 144)
    (hmuLo : ((muLoNum : Rat) / 16777216 : ℝ) ≤ muBeta primalCEBound144 β)
    (hchk : (List.range (β + 1)).all (dBeta144NatCheck β muLoNum dHiNum) = true) :
    dBeta primalCEBound144 β ≤ (((dHiNum : Rat) / 16777216 : Rat) : ℝ) := by
  have haux : ∀ t ≤ β, dBetaAux primalCEBound144 β t ≤ (((dHiNum : Rat) / 16777216 : Rat) : ℝ) := by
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
        unfold dBeta144NatCheck at hs_check
        simp only [hs2, hsβ, and_self, ↓reduceIte] at hs_check
        have hnat := of_decide_eq_true hs_check
        have hnatR : (s : ℝ) * ((lnGbCENat144 s + primalCESlackNat144 s : Nat) : ℝ) ≤
            (s : ℝ) * ((s - 1 : Nat) : ℝ) * (muLoNum : ℝ) + (dHiNum : ℝ) := by exact_mod_cast hnat
        have hlog := log_primalCEBound144_le hs2 (hsβ.trans hβ144)
        have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
        have h1 : (s : ℝ) * Real.log (primalCEBound144 s : ℝ) ≤
            ((s : ℝ) * ((lnGbCENat144 s + primalCESlackNat144 s : Nat) : ℝ)) / 16777216 := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog hs_nn
        have h2 : (s : ℝ) * (((s - 1 : Nat) : ℝ) * ((muLoNum : ℝ) / 16777216)) ≤
            (s : ℝ) * (((s - 1 : Nat) : ℝ) * muBeta primalCEBound144 β) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hs_nn
          simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hmuLo
        have hnatD : ((s : ℝ) * ((lnGbCENat144 s + primalCESlackNat144 s : Nat) : ℝ)) / 16777216 ≤
            (s : ℝ) * (((s - 1 : Nat) : ℝ) * ((muLoNum : ℝ) / 16777216)) + (dHiNum : ℝ) / 16777216 := by
          linarith only [hnatR]
        have hgoal_cast : (((dHiNum : Rat) / 16777216 : Rat) : ℝ) = (dHiNum : ℝ) / 16777216 := by push_cast; rfl
        rw [hgoal_cast]
        change (s : ℝ) * (Real.log (primalCEBound144 s : ℝ) -
            ((s - 1 : Nat) : ℝ) * muBeta primalCEBound144 β) ≤ (dHiNum : ℝ) / 16777216
        rw [mul_sub]
        linarith only [h1, h2, hnatD]
  exact haux β le_rfl

private theorem dBeta144_21_all :
    (List.range 22).all (dBeta144NatCheck 21 1085381 43535882) = true := by decide

private theorem dBeta144_144_all :
    (List.range 145).all (dBeta144NatCheck 144 335960 1042332960) = true := by decide

private theorem muLo_ce144_21 :
    ((1085381 / 16777216 : Rat) : ℝ) ≤ muBeta primalCEBound144 21 :=
  muBeta_ge_of_expUpper (by decide) (by decide) (by norm_num) 8 2 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, primalCEBound144, primalCENum144, primalCEDen144,
      gammaBarCENum144, gammaBarCENum132, gammaBarCENum128, gammaBarCENum114, gammaBarCENum108,
      gammaBarCENum106, gammaBarCENum96, gammaBarCENum64, gammaBarCENum,
      Finset.sum_range_succ, Nat.factorial])

theorem muLo_ce144_144 :
    ((335960 / 16777216 : Rat) : ℝ) ≤ muBeta primalCEBound144 144 :=
  muBeta_ge_of_expUpper (by decide) (by decide) (by norm_num) 8 3 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, primalCEBound144, primalCENum144, primalCEDen144,
      Finset.sum_range_succ, Nat.factorial])

theorem betaCert_ce144_21 : BetaCertCE144 21 (1085382 / 16777216) (43535882 / 16777216) where
  hβ := by decide
  hmuHi_nn := by norm_num
  hdHi_nn := by norm_num
  hmuHi := muBeta_le_of_cert_scaled primalCEBound144 (by decide)
    (by unfold primalCEBound144 primalCENum144 primalCEDen144 gammaBarCENum144 gammaBarCENum132
          gammaBarCENum128 gammaBarCENum114 gammaBarCENum108 gammaBarCENum106 gammaBarCENum96
          gammaBarCENum64 gammaBarCENum; norm_num)
    (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, primalCEBound144, primalCENum144, primalCEDen144,
      gammaBarCENum144, gammaBarCENum132, gammaBarCENum128, gammaBarCENum114, gammaBarCENum108,
      gammaBarCENum106, gammaBarCENum96, gammaBarCENum64, gammaBarCENum,
      Finset.sum_range_succ, Nat.factorial])
  hdHi := dBeta144_of_natCheck (by decide) (by decide) (by simpa using muLo_ce144_21) dBeta144_21_all

theorem betaCert_ce144_144 : BetaCertCE144 144 (335961 / 16777216) (1042332960 / 16777216) where
  hβ := by decide
  hmuHi_nn := by norm_num
  hdHi_nn := by norm_num
  hmuHi := muBeta_le_of_cert_scaled primalCEBound144 (by decide)
    (by unfold primalCEBound144 primalCENum144 primalCEDen144; norm_num)
    (by norm_num) 8 3
    (by norm_num [expLowerScaled, expLowerRat, primalCEBound144, primalCENum144, primalCEDen144,
      Finset.sum_range_succ, Nat.factorial])
  hdHi := dBeta144_of_natCheck (by decide) (by decide) (by simpa using muLo_ce144_144) dBeta144_144_all

theorem muBeta_ce144_144_le_21 :
    muBeta primalCEBound144 144 ≤ muBeta primalCEBound144 21 := by
  have h1 := betaCert_ce144_144.hmuHi
  have h2 := muLo_ce144_21
  have h3 : ((335961 / 16777216 : Rat) : ℝ) ≤ ((1085381 / 16777216 : Rat) : ℝ) := by norm_num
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

theorem c1_fpsd144_896 :
    (1 - 1 / (bkzNGS 896 21 : ℝ)) ^ SD_TOURS1 ≤ ((1 / 1280000 : Rat) : ℝ) := by
  have hN : bkzNGS 896 21 = 479 := by decide
  rw [hN]; unfold SD_TOURS1
  exact cT_cert_log (N := 479) (T := 6736) (by decide) (rLog := 20896 / 10000000) (cT_hi := 1 / 1280000)
    (by norm_num) (by norm_num) 6 0 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
    8 4 (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem c2_fpsd144_896 :
    (1 - 1 / (bkzNGS 896 144 : ℝ)) ^ SD_TOURS2 ≤ ((1 / 8554 : Rat) : ℝ) := by
  have hN : bkzNGS 896 144 = 11 := by decide
  rw [hN]; unfold SD_TOURS2
  exact cT_cert_log (N := 11) (T := 95) (by decide) (rLog := 953091 / 10000000) (cT_hi := 1 / 8554)
    (by norm_num) (by norm_num) 6 0 (by decide) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
    8 4 (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

/-- Uniform two-stage progressive Hermite quality certificate for `k ≤ 1023` (`γ = 8008 / 1`). -/
theorem target_fpsd144_dim895 :
    ∀ k, 1 ≤ k → k ≤ 895 →
      progBkzHermiteBound primalCEBound144 (94 / 100) k 21 SD_TOURS1 144 SD_TOURS2 ≤
        (8008 : ℝ) / (1 : ℝ) := by
  intro k hk1 hkn
  have hk896 : k ≤ 896 := by omega
  by_cases hk1_eq : k = 1
  · subst hk1_eq; simp [progBkzHermiteBound]
  · by_cases hk144 : k ≤ 144
    · have hsmall := primalCEBound144_le_8008_sq hk1 hk144
      have hsq : (primalCEBound144 k : ℝ) ≤ (8008 : ℝ) ^ 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr hsmall; simpa using h'
      have hsqrt : Real.sqrt (primalCEBound144 k : ℝ) ≤ (8008 : ℝ) / 1 := by
        rw [div_one]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
      simpa [progBkzHermiteBound, hk1_eq, hk144] using hsqrt
    · have hk_gt : 145 ≤ k := by omega
      have hcf1 : 1 - 1 / (bkzNGS k 21 : ℝ) ≤ 1 - 1 / (bkzNGS 896 21 : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k 21 : ℝ) := by exact_mod_cast bkzNGS_pos k 21
        have h2 : (bkzNGS k 21 : ℝ) ≤ (bkzNGS 896 21 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 21) hk896
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow1 : (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 ≤ ((1 / 1280000 : Rat) : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 21) hcf1 SD_TOURS1).trans c1_fpsd144_896
      have hcf2 : 1 - 1 / (bkzNGS k 144 : ℝ) ≤ 1 - 1 / (bkzNGS 896 144 : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k 144 : ℝ) := by exact_mod_cast bkzNGS_pos k 144
        have h2 : (bkzNGS k 144 : ℝ) ≤ (bkzNGS 896 144 : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := 144) hk896
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow2 : (1 - 1 / (bkzNGS k 144 : ℝ)) ^ SD_TOURS2 ≤ ((1 / 8554 : Rat) : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k 144) hcf2 SD_TOURS2).trans c2_fpsd144_896
      set muHi1 : Rat := 1085382 / 16777216
      set muHi2 : Rat := 335961 / 16777216
      set muLo2 : Rat := 335960 / 16777216
      set dHi2  : Rat := 1042332960 / 16777216
      set c1_hi : Rat := 1 / 1280000
      set c2_hi : Rat := 1 / 8554
      set A : Rat := muHi2 + c2_hi * (c1_hi * (48638 / 262144) + (muHi1 - muLo2))
      set M : Rat := 89881453 / 10000000
      have hconv : (((k - 1 : Nat) : Rat) * A + dHi2 / (k : Rat)) / 2 ≤ M := by
        have hkm1 : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by rw [Nat.cast_sub hk1]; simp
        have hlo_q : (144 : Rat) * A + dHi2 / 145 ≤ 2 * M := by dsimp only [A, M, muHi1, muHi2, muLo2, dHi2, c1_hi, c2_hi]; norm_num
        have hhi_q : (894 : Rat) * A + dHi2 / 895 ≤ 2 * M := by dsimp only [A, M, muHi1, muHi2, muLo2, dHi2, c1_hi, c2_hi]; norm_num
        have hkR_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 0 < k)
        have ha_nn : (0 : Rat) ≤ (k : Rat) - 145 := by
          have h145 : (145 : Rat) ≤ (k : Rat) := by exact_mod_cast hk_gt
          linarith
        have hb_nn : (0 : Rat) ≤ 895 - (k : Rat) := by
          have h895 : (k : Rat) ≤ 895 := by exact_mod_cast hkn
          linarith
        have hrecip : (750 : Rat) * (1 / (k : Rat)) ≤ ((k : Rat) - 145) * (1 / 895) + (895 - (k : Rat)) * (1 / 145) := by
          rw [← sub_nonneg]
          have heq : (((k : Rat) - 145) * (1 / 895) + (895 - (k : Rat)) * (1 / 145)) - 750 * (1 / (k : Rat)) =
              ((k : Rat) - 145) * (895 - (k : Rat)) * 750 / ((k : Rat) * 895 * 145) := by
            field_simp [hkR_pos.ne']; ring
          rw [heq]; exact div_nonneg (mul_nonneg (mul_nonneg ha_nn hb_nn) (by norm_num)) (by positivity)
        have hlin : (750 : Rat) * (((k : Rat) - 1) * A) =
            ((k : Rat) - 145) * ((894 : Rat) * A) + (895 - (k : Rat)) * ((144 : Rat) * A) := by ring
        have hd_nn : (0 : Rat) ≤ dHi2 := by dsimp only [dHi2]; norm_num
        have hd_mul := mul_le_mul_of_nonneg_left hrecip hd_nn
        have hcomb : (750 : Rat) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) ≤
            ((k : Rat) - 145) * ((894 : Rat) * A + dHi2 / 895) + (895 - (k : Rat)) * ((144 : Rat) * A + dHi2 / 145) := by
          have heqL : (750 : Rat) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) =
              (750 : Rat) * (((k : Rat) - 1) * A) + dHi2 * ((750 : Rat) * (1 / (k : Rat))) := by ring
          have heqR : ((k : Rat) - 145) * ((894 : Rat) * A + dHi2 / 895) + (895 - (k : Rat)) * ((144 : Rat) * A + dHi2 / 145) =
              (((k : Rat) - 145) * ((894 : Rat) * A) + (895 - (k : Rat)) * ((144 : Rat) * A)) +
                dHi2 * (((k : Rat) - 145) * (1 / 895) + (895 - (k : Rat)) * (1 / 145)) := by ring
          linarith only [heqL, heqR, hlin, hd_mul]
        have hrhs : ((k : Rat) - 145) * ((894 : Rat) * A + dHi2 / 895) +
            (895 - (k : Rat)) * ((144 : Rat) * A + dHi2 / 145) ≤ 750 * (2 * M) := by
          have h1 := mul_le_mul_of_nonneg_left hhi_q ha_nn
          have h2 := mul_le_mul_of_nonneg_left hlo_q hb_nn
          linarith
        rw [hkm1]; linarith
      have harg_le :
          ((((k : ℝ) - 1) * muBeta primalCEBound144 144 +
            dBeta primalCEBound144 144 / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 144 : ℝ)) ^ SD_TOURS2 *
              ((1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
                (muBeta primalCEBound144 21 - muBeta primalCEBound144 144))) / 2) ≤ (M : ℝ) := by
        have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have h1 := mul_le_mul_of_nonneg_left betaCert_ce144_144.hmuHi hkm1_nn
        have h2 : dBeta primalCEBound144 144 / (k : ℝ) ≤ (dHi2 : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right betaCert_ce144_144.hdHi (by positivity)
        have hsl : lllLogSlope (94 / 100) ≤ ((48638 / 262144 : Rat) : ℝ) := lllLogSlope_94_100_le
        have hsl_nn := lllLogSlope_nonneg (δ := 94 / 100) (by norm_num) (by norm_num)
        have hinner : (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
            (muBeta primalCEBound144 21 - muBeta primalCEBound144 144) ≤
            (c1_hi : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
          have ha := mul_le_mul hpow1 hsl hsl_nn (by positivity)
          have hb := betaCert_ce144_21.hmuHi
          have hc := muLo_ce144_144
          linarith
        have hinner_nn : 0 ≤ (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
            (muBeta primalCEBound144 21 - muBeta primalCEBound144 144) := by
          have h1' : 0 ≤ (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) :=
            mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k 21) _) hsl_nn
          linarith [muBeta_ce144_144_le_21]
        have h3 : ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 144 : ℝ)) ^ SD_TOURS2 *
            ((1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
              (muBeta primalCEBound144 21 - muBeta primalCEBound144 144)) ≤
            ((k : ℝ) - 1) * (c2_hi : ℝ) * ((c1_hi : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          have hmul := mul_le_mul hpow2 hinner hinner_nn (by positivity)
          have := mul_le_mul_of_nonneg_left hmul hkm1_nn
          linarith
        have hconvR : ((((k : ℝ) - 1) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hconv
          have hkm1 : (((k - 1 : Nat) : Rat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hkm1] using h'
        have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((48638 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          dsimp only [A]; push_cast; ring
        rw [hAR] at hconvR; linarith
      have hexp_M : Real.exp (M : ℝ) ≤ (8008 : ℝ) / 1 := by
        have h1 : Real.exp (M : ℝ) ≤ (expUpperRat 10 4 M : ℝ) :=
          exp_le_expUpperRat (by dsimp only [M]; norm_num) 10 4 (by decide) (by dsimp only [M]; norm_num)
        have h2 : expUpperRat 10 4 M ≤ (8008 : Rat) / 1 := by
          dsimp only [M]
          norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
        have h2R : (expUpperRat 10 4 M : ℝ) ≤ (8008 : ℝ) / 1 := by
          have h' := (Rat.cast_le (K := ℝ)).mpr h2; simpa using h'
        exact h1.trans h2R
      have hT1_ne : SD_TOURS1 ≠ 0 := by decide
      unfold progBkzHermiteBound
      rw [ite_eq_right hk1_eq, ite_eq_right hk144, ite_eq_right hT1_ne]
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
    (hβ2 : 2 ≤ beta) (hβ144 : beta ≤ 144) (ha : a + 1 < k)
    (hlat : SameRowLat R B0) (hstep : FPPrimalStep B0 beta a R R1) :
    let stop := min (a + beta) k
    let s := stop - a
    fpGTilde R1 (a + 1) ≤
      Real.log (primalCEBound144 s : ℝ) +
        (1 - 1 / (s : ℝ)) * fpGTilde R a + (1 / (s : ℝ)) * fpGTilde R stop := by
  intro stop s
  have hs2 : 2 ≤ s := by dsimp only [s, stop]; omega
  have hs144 : s ≤ 144 := by dsimp only [s, stop]; omega
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hdetR : (Matrix.of R).det ≠ 0 := det_ne_zero_of_sameRowLat (sameRowLat_trans' hlat (sameRowLat_symm hstep.hlat)) hstep.hdet
  have hfull : bD (gramMat R1) k = bD (gramMat R) k :=
    bD_full_eq_of_sameRowLat (sameRowLat_trans' hstep.hlat (sameRowLat_symm hlat))
  have hce := hstep.hce (by omega) hstop_le hs144
  have hb1_pos : (0 : ℝ) < (bD (gramMat R1) (a + 1) : ℝ) := by exact_mod_cast bD_gram_pos R1 hstep.hdet (by omega)
  have hba_pos : (0 : ℝ) < (bD (gramMat R) a : ℝ) := by exact_mod_cast bD_gram_pos R hdetR (by omega)
  have hbs_pos : (0 : ℝ) < (bD (gramMat R) stop : ℝ) := by exact_mod_cast bD_gram_pos R hdetR hstop_le
  have hg_pos : (0 : ℝ) < (primalCEBound144 s : ℝ) := primalCEBound144_pos_real (by omega) hs144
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
      Real.log (primalCEBound144 s : ℝ) +
        (1 - 1 / (s : ℝ)) * Real.log (bD (gramMat R) a : ℝ) +
        (1 / (s : ℝ)) * Real.log (bD (gramMat R) stop : ℝ) := by
    simpa only [s, stop, hcoef1] using hlog
  unfold fpGTilde
  rw [hfull, hlin_k]
  linarith only [hlog']

private theorem fpPrimalSweepPrefix_gs_inv_sup {k beta : Nat} {B0 : Fin k → Fin k → Int}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ beta) (hβ144 : beta ≤ 144)
    (gSup : Nat → ℝ) (hg0 : gSup 0 = 0)
    (hsup : ∀ m, m < k - 1 →
      let stop := min (m + beta) k
      let s := blockLen k beta (m + 1)
      Real.log (primalCEBound144 s : ℝ) + (1 - 1 / (s : ℝ)) * gSup m + (1 / (s : ℝ)) * gSup stop ≤ gSup (m + 1))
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
        have hstep_gt := fpPrimalStep_gTilde_le hβ2 hβ144 (by omega) hrec.1 hstep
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
        have hsup' : Real.log (primalCEBound144 s : ℝ) +
            (1 - 1 / (s : ℝ)) * gSup m + (1 / (s : ℝ)) * gSup stop ≤ gSup (m + 1) :=
          hsup m (by omega)
        have hmart' : (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k m +
            (1 / (s : ℝ)) * martingaleWeight k stop ≤
            (1 - 1 / (bkzNGS k beta : ℝ)) * martingaleWeight k (m + 1) := by
          have h := martingaleWeight_gs_step_le (k := k) (β := beta) (i := m + 1) hβ2 (Nat.succ_pos m) (by omega)
          simpa only [Nat.add_sub_cancel, hstop_eq''] using h
        have hstep_comb : fpGTilde Rm1 (m + 1) ≤
            Real.log (primalCEBound144 s : ℝ) +
              (1 - 1 / (s : ℝ)) * (gSup m + c' * martingaleWeight k m) +
              (1 / (s : ℝ)) * (gSup stop + c * martingaleWeight k stop) := by
          have h1 := mul_le_mul_of_nonneg_left hleft hw1_nn
          have h2 := mul_le_mul_of_nonneg_left hright hw2_nn
          have hstep_gt' : fpGTilde Rm1 (m + 1) ≤
              Real.log (primalCEBound144 s : ℝ) +
                (1 - 1 / (s : ℝ)) * fpGTilde Rm m + (1 / (s : ℝ)) * fpGTilde Rm stop := by
            simpa only [stop, hs_eq] using hstep_gt
          linarith
        have hcm := mul_le_mul_of_nonneg_left hmart' hc
        have hrearr :
            Real.log (primalCEBound144 s : ℝ) +
              (1 - 1 / (s : ℝ)) * (gSup m + c' * martingaleWeight k m) +
              (1 / (s : ℝ)) * (gSup stop + c * martingaleWeight k stop) =
            (Real.log (primalCEBound144 s : ℝ) + (1 - 1 / (s : ℝ)) * gSup m + (1 / (s : ℝ)) * gSup stop) +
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
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ beta) (hβ144 : beta ≤ 144)
    (gSup : Nat → ℝ) (hg0 : gSup 0 = 0) (hgk : gSup k = 0)
    (hsup : ∀ m, m < k - 1 →
      let stop := min (m + beta) k
      let s := blockLen k beta (m + 1)
      Real.log (primalCEBound144 s : ℝ) + (1 - 1 / (s : ℝ)) * gSup m + (1 / (s : ℝ)) * gSup stop ≤ gSup (m + 1))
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
    have hsw := fpPrimalSweepPrefix_gs_inv_sup hk2 hβ2 hβ144 gSup hg0 hsup le_rfl hih.1 hih.2.1 htour _ hc_nn hih.2.2
    refine ⟨hsw.1, hsw.2.1, fun r hr => ?_⟩
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · rw [fpGTilde_full (by omega), hgk, martingaleWeight_full]; simp
    · have h1 := hsw.2.2.1 r (by omega)
      have hpow : (1 - 1 / (bkzNGS k beta : ℝ)) * ((1 - 1 / (bkzNGS k beta : ℝ)) ^ T * c0) =
          (1 - 1 / (bkzNGS k beta : ℝ)) ^ (T + 1) * c0 := by rw [pow_succ]; ring
      simpa only [hpow] using h1

private theorem fpPrimalTours_gs_inv {k beta T : Nat} {B0 R0 RT : Fin k → Fin k → Int}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ beta) (hβ144 : beta ≤ 144)
    (hlat0 : SameRowLat R0 B0) (hdet0 : (Matrix.of R0).det ≠ 0)
    (htours : FPPrimalTours B0 beta T R0 RT)
    (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hinit : ∀ r ≤ k, fpGTilde R0 r ≤ gBar primalCEBound144 k beta r + c0 * martingaleWeight k r) :
    SameRowLat RT B0 ∧ (Matrix.of RT).det ≠ 0 ∧
    (∀ r ≤ k, fpGTilde RT r ≤
      gBar primalCEBound144 k beta r + ((1 - 1 / (bkzNGS k beta : ℝ)) ^ T * c0) * martingaleWeight k r) :=
  fpPrimalTours_gs_inv_sup hk2 hβ2 hβ144 (gBar primalCEBound144 k beta)
    (gBar_zero primalCEBound144 k beta) (gBar_full primalCEBound144 k beta)
    (fun m hm => by
      have h := gBar_supersolution primalCEBound144 (k := k) (β := beta) (i := m + 1) hβ2 (Nat.succ_pos m) (by omega)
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

/-- **Generalized `SlideDual-144` Hermite-SVP Quality Theorem for any track `N ≤ 1024` and rational `a / b ≥ 1`**! -/
theorem fpsd_hermiteShortVector_of_target {N a b k : Nat} (hk : 1 ≤ k) (hkN : k ≤ N) (hN : N ≤ 1024)
    (hab : (1 : ℝ) ≤ (a : ℝ) / (b : ℝ))
    (hgk : progBkzHermiteBound primalCEBound144 (94 / 100) k 21 SD_TOURS1 144 SD_TOURS2 ≤ (a : ℝ) / (b : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0) {alpha : ℚ} (ha50 : alpha ≤ 287 / 200)
    {R_out : Fin k → Fin k → Int}
    (hlat_out : SameRowLat R_out (fun r c => basis c r))
    (hc1 : k = 1 → R_out = (fun r c => basis c r))
    (hc2 : 2 ≤ k → k ≤ 144 → ∃ R_lll : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧ (Matrix.of R_out).det ≠ 0 ∧
      PrimalBlockCE R_lll R_out 0 k)
    (hc3 : 144 < k → ∃ R_lll R_mid : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧
      (∃ MU0 D0, FPCholeskyInv R_lll MU0 D0 k FP_P alpha) ∧
      FPPrimalTours (fun r c => basis c r) 21 SD_TOURS1 R_lll R_mid ∧
      FPPrimalTours (fun r c => basis c r) 144 SD_TOURS2 R_mid R_out) :
    HermiteShortVector a b basis (R_out ⟨0, hk⟩) := by
  by_cases hk1 : k = 1
  · subst hk1
    exact hermiteShortVector_of_bD_one_le le_rfl basis hdet hlat_out 1 zero_le_one (by simp) hab
  · have hk2 : 2 ≤ k := by omega
    by_cases hk144 : k ≤ 144
    · obtain ⟨R_lll, hlat_lll, _, _, hce⟩ := hc2 hk2 hk144
      have hce' := hce (by omega) le_rfl (by omega)
      simp only [Nat.zero_add, Nat.sub_zero] at hce'
      have h0 : bD (gramMat R_lll) 0 = 1 := by unfold bD; simp
      have hfull : bD (gramMat R_lll) k = bD (gramMat R_out) k :=
        bD_full_eq_of_sameRowLat (sameRowLat_trans' hlat_lll (sameRowLat_symm hlat_out))
      rw [h0, hfull] at hce'
      simp only [Int.cast_one, Real.one_rpow, mul_one] at hce'
      have hg_nn : (0 : ℝ) ≤ (primalCEBound144 k : ℝ) := (primalCEBound144_pos_real hk (by omega)).le
      have hsmall : Real.sqrt (primalCEBound144 k : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
        simpa [progBkzHermiteBound, hk1, hk144] using hgk
      exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out
        (Real.sqrt (primalCEBound144 k : ℝ)) (Real.sqrt_nonneg _)
        (by rw [Real.sq_sqrt hg_nn]; exact hce') hsmall
    · have hk_gt : 144 < k := by omega
      obtain ⟨R_lll, R_mid, hlat_lll, hdet_lll, ⟨MU0, D0, hinv0⟩, htoursA, htoursB⟩ := hc3 hk_gt
      have hlll_init := fpGTilde_initial_lll_le hk hinv0 ha50
      have hgb21_ge1 : (1 : ℝ) ≤ (primalCEBound144 21 : ℝ) := by
        exact_mod_cast primalCEBound144_ge_one (by decide) (by decide)
      have hinit1 : ∀ r ≤ k, fpGTilde R_lll r ≤
          gBar primalCEBound144 k 21 r + lllLogSlope (94 / 100) * martingaleWeight k r := fun r hr => by
        have h1 := hlll_init r hr
        have h2 := gBar_nonneg (gammaBarRat := primalCEBound144) (k := k) (by decide) hgb21_ge1 r
        linarith
      have hA := fpPrimalTours_gs_inv hk2 (by decide) (by decide) hlat_lll hdet_lll htoursA
        (lllLogSlope (94 / 100)) (lllLogSlope_nonneg (by norm_num) (by norm_num)) hinit1
      have hd_mono : dBeta primalCEBound144 21 ≤ dBeta primalCEBound144 144 :=
        dBeta_mono_of_mu_anti primalCEBound144 (by decide) muBeta_ce144_144_le_21
      let c2_init : ℝ := (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
        (muBeta primalCEBound144 21 - muBeta primalCEBound144 144)
      have hc2_nn : 0 ≤ c2_init := by
        dsimp only [c2_init]
        have h1 : 0 ≤ (1 - 1 / (bkzNGS k 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) :=
          mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k 21) _) (lllLogSlope_nonneg (by norm_num) (by norm_num))
        linarith [muBeta_ce144_144_le_21]
      have hinit2 : ∀ r ≤ k, fpGTilde R_mid r ≤ gBar primalCEBound144 k 144 r + c2_init * martingaleWeight k r := by
        intro r hr
        have h1 := hA.2.2 r hr
        have hg_diff : gBar primalCEBound144 k 21 r ≤ gBar primalCEBound144 k 144 r +
            (muBeta primalCEBound144 21 - muBeta primalCEBound144 144) * martingaleWeight k r := by
          unfold gBar; split_ifs
          · have hdm := mul_le_mul_of_nonneg_left hd_mono (by positivity : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ))
            have hmul : (r : ℝ) / (k : ℝ) * dBeta primalCEBound144 21 = dBeta primalCEBound144 21 * (r : ℝ) / (k : ℝ) := by ring
            have hmul2 : (r : ℝ) / (k : ℝ) * dBeta primalCEBound144 144 = dBeta primalCEBound144 144 * (r : ℝ) / (k : ℝ) := by ring
            linarith only [hdm, hmul, hmul2]
          · rw [show r = k by omega, martingaleWeight_full]; linarith only []
        dsimp only [c2_init]; linarith
      have hB := fpPrimalTours_gs_inv hk2 (by decide) (by decide) hA.1 hA.2.1 htoursB c2_init hc2_nn hinit2
      have hgt1 := hB.2.2 1 hk
      have hgBar1 : gBar primalCEBound144 k 144 1 =
          ((k : ℝ) - 1) * muBeta primalCEBound144 144 + dBeta primalCEBound144 144 / (k : ℝ) := by
        unfold gBar martingaleWeight
        rw [ite_eq_left (by omega : 1 < k), Nat.cast_sub hk]; push_cast; ring
      have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := by
        unfold martingaleWeight; rw [Nat.cast_sub hk]; push_cast; ring
      rw [hgBar1, hw1] at hgt1
      set C_exp : ℝ := ((k : ℝ) - 1) * muBeta primalCEBound144 144 +
        dBeta primalCEBound144 144 / (k : ℝ) +
        ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k 144 : ℝ)) ^ SD_TOURS2 * c2_init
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
        rw [ite_eq_right hk1, ite_eq_right hk144, ite_eq_right hT1_ne] at hgk
        exact hgk
      exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out (Real.exp (C_exp / 2))
        (Real.exp_pos _).le hbD1_le hexp_le

private def logCE144TightNat (s : Nat) : Nat :=
  if s = 144 then 143 * 335961 else lnGbCENat144 s + primalCESlackNat144 s

private theorem log_primalCEBound144_tight_le {s : Nat} (hs2 : 2 ≤ s) (hs144 : s ≤ 144) :
    Real.log (primalCEBound144 s : ℝ) ≤ (logCE144TightNat s : ℝ) / 16777216 := by
  unfold logCE144TightNat
  by_cases h144 : s = 144
  · subst h144
    simp only [↓reduceIte]
    have hmu := betaCert_ce144_144.hmuHi
    unfold muBeta at hmu
    norm_num at hmu ⊢
    linarith
  · simp only [h144, ↓reduceIte]
    exact log_primalCEBound144_le hs2 hs144

private def gStar896List : List Nat := [
  0, 301449518, 602227112, 902332782, 1201766528, 1500528349, 1798618246, 2096036219, 2392782268, 2688856393,
  2984258594, 3278988870, 3573047222, 3866433650, 4159148154, 4451190734, 4742561390, 5033260122, 5323286930, 5612641815,
  5901324776, 6189335813, 6476674927, 6763342118, 7049337385, 7334660729, 7619312150, 7903291648, 8186599224, 8469234877,
  8751198608, 9032490416, 9313110302, 9593058267, 9872334310, 10150938431, 10428870631, 10706130910, 10982719268, 11258635705,
  11533880222, 11808452819, 12082353496, 12355582253, 12628139090, 12900024008, 13171237007, 13441778087, 13711647248, 13980844490,
  14249369814, 14517223220, 14784404708, 15050914278, 15316751930, 15581917665, 15846411482, 16110233382, 16373383365, 16635861431,
  16897667580, 17158801812, 17419264127, 17679054526, 17938173008, 18196619573, 18454394222, 18711496954, 18967927769, 19223686668,
  19478773650, 19733188715, 19986931863, 20240003094, 20492402408, 20744129804, 20995185283, 21245568844, 21495280487, 21744320212,
  21992688019, 22240383907, 22487407876, 22733759926, 22979440057, 23224448268, 23468784559, 23712448930, 23955441380, 24197761909,
  24439410517, 24680387203, 24920691967, 25160324808, 25399285726, 25637574720, 25875191791, 26112136937, 26348410158, 26584011454,
  26818940825, 27053198270, 27286783788, 27519697379, 27751939043, 27983508779, 28214406587, 28444632466, 28674186416, 28903068436,
  29131278526, 29358816686, 29585682915, 29811877213, 30037399580, 30262250015, 30486428518, 30709935088, 30932769725, 31154932429,
  31376423200, 31597242038, 31817388942, 32036863912, 32255666948, 32473798050, 32691257218, 32908044452, 33124159752, 33339603117,
  33554374548, 33768474045, 33981901608, 34194657237, 34406740933, 34618152695, 34828892524, 35038960420, 35248356384, 35457080415,
  35665132515, 35872512683, 36079220921, 36285257228, 36490621606, 36695314055, 36899334575, 37102683168, 37305359834, 37507364574,
  37708697388, 37909358278, 38109347244, 38308664288, 38507309410, 38705282611, 38902583893, 39099213256, 39295170702, 39490456232,
  39685069846, 39879011546, 40072281334, 40264879210, 40456805176, 40648059233, 40838641382, 41028551624, 41217789961, 41406356394,
  41594250924, 41781473552, 41968024280, 42153903109, 42339110040, 42523645074, 42707508212, 42890699455, 43073218804, 43255066260,
  43436241824, 43616745496, 43796577277, 43975737168, 44154225169, 44332041281, 44509185503, 44685657836, 44861458280, 45036586835,
  45211043501, 45384828277, 45557941163, 45730382158, 45902151261, 46073248472, 46243673790, 46413427213, 46582508741, 46750918372,
  46918656104, 47085721936, 47252115867, 47417837895, 47582888018, 47747266234, 47910972541, 48074006937, 48236369419, 48398059986,
  48559078635, 48719425364, 48879100170, 49038103051, 49196434005, 49354093028, 49511080119, 49667395274, 49823038491, 49978009768,
  50132309101, 50285936488, 50438891927, 50591175414, 50742786948, 50893726525, 51043994143, 51193589800, 51342513493, 51490765220,
  51638344979, 51785252767, 51931488583, 52077052424, 52221944288, 52366164174, 52509712079, 52652588002, 52794791942, 52936323897,
  53077183866, 53217371848, 53356887842, 53495731847, 53633903862, 53771403887, 53908231922, 54044387966, 54179872019, 54314684082,
  54448824155, 54582292238, 54715088332, 54847212438, 54978664557, 55109444691, 55239552841, 55368989008, 55497753195, 55625845403,
  55753265635, 55880013893, 56006090181, 56131494501, 56256226856, 56380287249, 56503675684, 56626392165, 56748436695, 56869809279,
  56990509921, 57110538625, 57229895396, 57348580239, 57466593158, 57583934159, 57700603248, 57816600429, 57931925709, 58046579093,
  58160560587, 58273870196, 58386507928, 58498473788, 58609767782, 58720389917, 58830340199, 58939618635, 59048225231, 59156159994,
  59263422930, 59370014046, 59475933348, 59581180843, 59685756537, 59789660436, 59892892547, 59995452875, 60097341427, 60198558208,
  60299103223, 60398976478, 60498177978, 60596707728, 60694565732, 60791751994, 60888266518, 60984109307, 61079280364, 61173779691,
  61267607290, 61360763163, 61453247310, 61545059731, 61636200425, 61726669391, 61816466626, 61905592127, 61994045891, 62081827912,
  62168938184, 62255376700, 62341143451, 62426238428, 62510661619, 62594413013, 62677492596, 62759900354, 62841636273, 62922700337,
  63003092530, 63082812835, 63161861236, 63240237715, 63317942254, 63394974836, 63471335442, 63547024054, 63622040654, 63696385224,
  63770057746, 63843058202, 63915386574, 63987042845, 64058026997, 64128339015, 64197978882, 64266946582, 64335242100, 64402865422,
  64469816533, 64536095420, 64601702071, 64666636473, 64730898615, 64794488487, 64857406079, 64919651383, 64981224390, 65042125094,
  65102353488, 65161909568, 65220793329, 65279004768, 65336543883, 65393410673, 65449605138, 65505127279, 65559977099, 65614154600,
  65667659787, 65720492665, 65772653240, 65824141520, 65874957513, 65925101229, 65974572678, 66023371872, 66071498823, 66118953545,
  66165736053, 66211846362, 66257284489, 66302050452, 66346144269, 66389565959, 66432315543, 66474393042, 66515798478, 66556531874,
  66596593254, 66635982642, 66674700064, 66712745546, 66750119115, 66786820798, 66822850623, 66858208618, 66892894813, 66926909238,
  66960251922, 66992922897, 67024922193, 67056249841, 67086905872, 67116890319, 67146203213, 67174844586, 67202814470, 67230112897,
  67256739899, 67282695508, 67307979755, 67332592672, 67356534289, 67379804637, 67402403746, 67424331645, 67445588363, 67466173928,
  67486088367, 67505331706, 67523903971, 67541805185, 67559035371, 67575594551, 67591482745, 67606699971, 67621246246, 67635121586,
  67648326004, 67660859511, 67672722117, 67683913829, 67694434651, 67704284586, 67713463633, 67721971789, 67729809047, 67736975398,
  67743470830, 67749295327, 67754448869, 67758931433, 67762742991, 67765883512, 67768352960, 67770151294, 67771278468, 67771734433,
  67771519132, 67770632504, 67769074482, 67766844992, 67763943954, 67760371281, 67756126879, 67751210647, 67745622475, 67739362245,
  67732429831, 67724825096, 67716547894, 67707598068, 67697975450, 67687679859, 67676711103, 67665068974, 67652753310, 67639763961,
  67626100790, 67611763671, 67596752489, 67581067141, 67564707535, 67547673589, 67529965232, 67511582404, 67492525054, 67472793142,
  67452386636, 67431305514, 67409549764, 67387119383, 67364014375, 67340234754, 67315780556, 67290651810, 67264848554, 67238370833,
  67211218699, 67183392212, 67154891437, 67125716447, 67095867320, 67065344142, 67034147003, 67002276000, 66969731234, 66936512813,
  66902620847, 66868055453, 66832816752, 66796904875, 66760319957, 66723062137, 66685131556, 66646528357, 66607252687, 66567304693,
  66526684525, 66485392334, 66443428281, 66400792521, 66357485208, 66313506499, 66268856553, 66223535529, 66177543587, 66130880886,
  66083547587, 66035543851, 65986869836, 65937525701, 65887511603, 65836827697, 65785474139, 65733451082, 65680758677, 65627397074,
  65573366420, 65518666863, 65463298549, 65407261619, 65350556213, 65293182464, 65235140503, 65176430456, 65117052444, 65057006584,
  64996292988, 64934911761, 64872863006, 64810146817, 64746763282, 64682712484, 64617994497, 64552609392, 64486557233, 64419838075,
  64352451965, 64284398942, 64215679035, 64146292264, 64076238640, 64005518164, 63934130826, 63862076606, 63789355472, 63715967382,
  63641912280, 63567190099, 63491800761, 63415744174, 63339020231, 63261628812, 63183569782, 63104842990, 63025448271, 62945385442,
  62864654305, 62783254644, 62701186224, 62618448793, 62535042080, 62450965792, 62366219618, 62280803223, 62194716252, 62107958326,
  62020529043, 61932427975, 61843654668, 61754208645, 61664089398, 61573296392, 61481829061, 61389686807, 61296869000, 61203374975,
  61109204032, 61014355432, 60918828398, 60822622111, 60725735709, 60628168284, 60529918880, 60430986488, 60331370045, 60231068431,
  60130080463, 60028404892, 59926040398, 59822985583, 59719238966, 59614798974, 59509663932, 59403832053, 59297301423, 59190069980,
  59082135488, 58973504340, 58864178116, 58754158371, 58643446638, 58532044492, 58419953420, 58307174885, 58193710328, 58079561239,
  57964729018, 57849215048, 57733020685, 57616147275, 57498596138, 57380368577, 57261465859, 57141889244, 57021639963, 56900721230,
  56779132200, 56656874009, 56533947777, 56410354595, 56286095526, 56161171606, 56035583850, 55909333236, 55782420715, 55654847208,
  55526613609, 55397720783, 55268169567, 55137960768, 55007095168, 54875573517, 54743397511, 54610567723, 54477084869, 54342949458,
  54208161971, 54072722865, 53936632568, 53799891485, 53662499995, 53524459771, 53385769818, 53246430465, 53106442137, 52965805314,
  52824520156, 52682586885, 52540005688, 52396776914, 52252900580, 52108376767, 51963205419, 51817386545, 51670920221, 51523806382,
  51376044924, 51227635814, 51078578871, 50928873875, 50778521227, 50627520622, 50475871715, 50323574119, 50170627405, 50017031102,
  49862784695, 49707887745, 49552339648, 49396139754, 49239287367, 49081782045, 48923622817, 48764808843, 48605339362, 48445213432,
  48284430460, 48122989530, 47960889538, 47798129323, 47634707669, 47470623302, 47305875034, 47140461470, 46974381155, 46807632569,
  46640214127, 46472124335, 46303361472, 46133923748, 45963809298, 45793016423, 45621543233, 45449387397, 45276546881, 45103019483,
  44928802756, 44753894451, 44578291917, 44401992767, 44224994113, 44047293235, 43868887232, 43689773079, 43509947660, 43329407713,
  43148149821, 42966170460, 42783465966, 42600032530, 42415866204, 42230962844, 42045318307, 41858928093, 41671787512, 41483891675,
  41295235477, 41105813583, 40915620420, 40724650150, 40532896659, 40340353534, 40147014118, 39952871300, 39757917589, 39562145081,
  39365545415, 39168109727, 38969828600, 38770691997, 38570689216, 38369808718, 38168038063, 37965363771, 37761771135, 37557244001,
  37351764434, 37145312311, 36937864707, 36729394181, 36521141231, 36312419049, 36103225857, 35893559846, 35683428682, 35472821100,
  35261735351, 35050169747, 34838132469, 34625612384, 34412608362, 34199117834, 33985140664, 33770674586, 33555718334, 33340268234,
  33124324294, 32907883749, 32691233489, 32473791870, 32255843709, 32037387571, 31818420576, 31598939743, 31378942126, 31158425758,
  30937386479, 30715821173, 30493726726, 30271099993, 30047937713, 29824236671, 29599993572, 29375205455, 29149868435, 28924119683,
  28697799024, 28470927718, 28243476641, 28015442418, 27786821700, 27557611165, 27327807610, 27097408004, 26866598806, 26634997545,
  26402794040, 26170002317, 25936630686, 25702633604, 25468020157, 25232785579, 24996953315, 24760475880, 24523362541, 24285593628,
  24047178537, 23808126878, 23568418370, 23328047510, 23087024083, 22845326998, 22602950459, 22359983581, 22116325168, 21871969036,
  21626908907, 21381138340, 21134650776, 20887439535, 20639514911, 20390852738, 20141445892, 19891287052, 19640411984, 19388744205,
  19136301507, 18883094593, 18629096522, 18374356482, 18118827610, 17862481646, 17605309581, 17347302131, 17088449795, 16828763679,
  16568212865, 16306787067, 16044475739, 15781267994, 15517175138, 15252163150, 14986220168, 14719333996, 14451526369, 14182768129,
  13912993886, 13642244181, 13370492532, 13097701815, 12823897881, 12549020560, 12273105265, 11996077591, 11717958727, 11438719871,
  11158340186, 10876803750, 10594086276, 10310162272, 10025012825, 9738614284, 9450942132, 9161972625, 8871673433, 8580040498,
  8287018466, 7992575483, 7696677964, 7399290146, 7100373803, 6799889121, 6497792507, 6194038493, 5888577696, 5581368617,
  5272339336, 4961427991, 4648567480, 4333684199, 4016697362, 3697518432, 3376048716, 3052182495, 2725788480, 2396725464,
  2064831033, 1729915187, 1391754823, 1050077409, 704549712, 354748360, 0
]

private noncomputable def gStar896R (r : Nat) : ℝ :=
  (gStar896List.getD r 0 : ℝ) / 16777216

private theorem gStar896_len : gStar896List.length = 897 := by decide

private theorem gStar896_zero : gStar896R 0 = 0 := by
  unfold gStar896R
  rw [show gStar896List.getD 0 0 = 0 by decide]; simp

private theorem gStar896_one : gStar896R 1 = (301449518 : ℝ) / 16777216 := by
  unfold gStar896R
  rw [show gStar896List.getD 1 0 = 301449518 by decide]; norm_num

private theorem gStar896_full : gStar896R 896 = 0 := by
  unfold gStar896R
  rw [show gStar896List.getD 896 0 = 0 by decide]; simp

private theorem list_getD_drop_nat (l : List Nat) (n j : Nat) :
    (l.drop n).getD j 0 = l.getD (n + j) 0 := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons _ xs => simpa [Nat.succ_add] using ih xs

private def gStar896SupGo (m : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | [_], _ => true
  | a :: b :: rest, tail =>
    (if m < 895 then
      let stop := min (m + 144) 896
      let s := stop - m
      decide (s * logCE144TightNat s + (s - 1) * a + tail.headD 0 ≤ s * b)
     else true) &&
    gStar896SupGo (m + 1) (b :: rest) tail.tail

private theorem gStar896SupGo_sound :
    ∀ (xs tail : List Nat) (m j : Nat),
      gStar896SupGo m xs tail = true →
      j + 1 < xs.length →
      m + j < 895 →
      let stop := min (m + j + 144) 896
      let s := stop - (m + j)
      s * logCE144TightNat s + (s - 1) * xs.getD j 0 + tail.getD j 0 ≤
        s * xs.getD (j + 1) 0 := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ hj _; simp at hj
  | cons a rest ih =>
    cases rest with
    | nil => intro _ _ _ _ hj _; simp at hj
    | cons b rest' =>
      intro tail m j hok hj hlt
      simp only [gStar896SupGo, Bool.and_eq_true] at hok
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

private theorem gStar896_sup_ok :
    gStar896SupGo 0 gStar896List (gStar896List.drop 144) = true := by decide

private theorem gStar896_supersolution (m : Nat) (hm : m < 895) :
    let stop := min (m + 144) 896
    let s := blockLen 896 144 (m + 1)
    Real.log (primalCEBound144 s : ℝ) +
      (1 - 1 / (s : ℝ)) * gStar896R m + (1 / (s : ℝ)) * gStar896R stop ≤ gStar896R (m + 1) := by
  intro stop s
  have hs_eq : s = stop - m := by dsimp only [s, stop, blockLen]; omega
  have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
  have hs144 : s ≤ 144 := by dsimp only [s, blockLen]; omega
  have hnat := gStar896SupGo_sound gStar896List (gStar896List.drop 144) 0 m gStar896_sup_ok
    (by rw [gStar896_len]; omega) (by omega)
  simp only [Nat.zero_add] at hnat
  have htail_eq : (gStar896List.drop 144).getD m 0 = gStar896List.getD stop 0 := by
    rw [list_getD_drop_nat]
    by_cases hlt : m + 144 < 896
    · have hst : stop = 144 + m := by dsimp only [stop]; omega
      rw [hst]
    · have hst : stop = 896 := by dsimp only [stop]; omega
      rw [hst]
      by_cases heq : 144 + m = 896
      · rw [heq]
      · have hgt : gStar896List.length ≤ 144 + m := by rw [gStar896_len]; omega
        rw [List.getD_eq_default _ _ hgt, show gStar896List.getD 896 0 = 0 by decide]
  rw [htail_eq, ← hs_eq] at hnat
  have hnatR : (s : ℝ) * (logCE144TightNat s : ℝ) + ((s - 1 : Nat) : ℝ) * (gStar896List.getD m 0 : ℝ) +
      (gStar896List.getD stop 0 : ℝ) ≤ (s : ℝ) * (gStar896List.getD (m + 1) 0 : ℝ) := by exact_mod_cast hnat
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hsm1 : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
  rw [hsm1] at hnatR
  have hlog := log_primalCEBound144_tight_le hs2 hs144
  have hdiv : (logCE144TightNat s : ℝ) / 16777216 +
      (1 - 1 / (s : ℝ)) * gStar896R m + (1 / (s : ℝ)) * gStar896R stop ≤ gStar896R (m + 1) := by
    unfold gStar896R
    have hmul : (s : ℝ) * ((logCE144TightNat s : ℝ) / 16777216 +
        (1 - 1 / (s : ℝ)) * ((gStar896List.getD m 0 : ℝ) / 16777216) +
        (1 / (s : ℝ)) * ((gStar896List.getD stop 0 : ℝ) / 16777216)) ≤
        (s : ℝ) * ((gStar896List.getD (m + 1) 0 : ℝ) / 16777216) := by
      have heqL : (s : ℝ) * ((logCE144TightNat s : ℝ) / 16777216 +
          (1 - 1 / (s : ℝ)) * ((gStar896List.getD m 0 : ℝ) / 16777216) +
          (1 / (s : ℝ)) * ((gStar896List.getD stop 0 : ℝ) / 16777216)) =
          ((s : ℝ) * (logCE144TightNat s : ℝ) + ((s : ℝ) - 1) * (gStar896List.getD m 0 : ℝ) +
            (gStar896List.getD stop 0 : ℝ)) / 16777216 := by field_simp [hs_pos.ne']
      rw [heqL]; linarith only [hnatR]
    exact le_of_mul_le_mul_left hmul hs_pos
  linarith only [hlog, hdiv]

private def gStar896HandoffGo (r : Nat) : List Nat → Bool
  | [] => true
  | g :: rest =>
    (if 1 ≤ r ∧ r < 896 then
      decide (896 * 1085382 * r * (896 - r) + 43535882 * r ≤
        896 * g + 896 * 748622 * r * (896 - r))
     else true) &&
    gStar896HandoffGo (r + 1) rest

private theorem gStar896HandoffGo_sound :
    ∀ (xs : List Nat) (r0 j : Nat),
      gStar896HandoffGo r0 xs = true →
      j < xs.length →
      1 ≤ r0 + j → r0 + j < 896 →
      896 * 1085382 * (r0 + j) * (896 - (r0 + j)) + 43535882 * (r0 + j) ≤
        896 * xs.getD j 0 + 896 * 748622 * (r0 + j) * (896 - (r0 + j)) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hj; simp at hj
  | cons g rest ih =>
    intro r0 j hok hj h1 h2
    simp only [gStar896HandoffGo, Bool.and_eq_true] at hok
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

private theorem gStar896_handoff_ok :
    gStar896HandoffGo 0 gStar896List = true := by decide

private theorem gStar896_handoff_le (r : Nat) (hr : r ≤ 896) :
    gBar primalCEBound144 896 21 r ≤
      gStar896R r + ((748622 : ℝ) / 16777216) * martingaleWeight 896 r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [gBar_zero, gStar896_zero, martingaleWeight_zero]; simp
  · rcases Nat.eq_or_lt_of_le hr with rfl | hr_lt
    · rw [gBar_full, gStar896_full, martingaleWeight_full]; simp
    · have hnat := gStar896HandoffGo_sound gStar896List 0 r gStar896_handoff_ok
        (by rw [gStar896_len]; omega) (by omega) (by omega)
      simp only [Nat.zero_add] at hnat
      have hnatR : (896 : ℝ) * 1085382 * (r : ℝ) * ((896 - r : Nat) : ℝ) + 43535882 * (r : ℝ) ≤
          (896 : ℝ) * (gStar896List.getD r 0 : ℝ) + (896 : ℝ) * 748622 * (r : ℝ) * ((896 - r : Nat) : ℝ) := by
        exact_mod_cast hnat
      have hmu := betaCert_ce144_21.hmuHi
      have hd := betaCert_ce144_21.hdHi
      have hmw : martingaleWeight 896 r = (r : ℝ) * ((896 - r : Nat) : ℝ) := by
        unfold martingaleWeight; rw [Nat.cast_sub hr]
      have hmw_nn : 0 ≤ martingaleWeight 896 r := by rw [hmw]; positivity
      have h1 : muBeta primalCEBound144 21 * ((r : ℝ) * ((896 - r : Nat) : ℝ)) ≤
          ((1085382 : ℝ) / 16777216) * ((r : ℝ) * ((896 - r : Nat) : ℝ)) := by
        rw [← hmw]; exact mul_le_mul_of_nonneg_right (by simpa using hmu) hmw_nn
      have h2 : (r : ℝ) / (896 : ℝ) * dBeta primalCEBound144 21 ≤
          ((43535882 : ℝ) / 16777216) * (r : ℝ) / 896 := by
        have := mul_le_mul_of_nonneg_right (by simpa using hd) (Nat.cast_nonneg r)
        linarith
      unfold gBar gStar896R
      rw [ite_eq_left hr_lt, hmw]
      push_cast
      linarith only [h1, h2, hnatR]

/-- **Unified `dim-896` Hermite-SVP Quality Theorem (`gamma = 8008 / 1`)**:
Maps `run_fpsd_core`'s exact output across ALL `1 ≤ k ≤ 896` directly to
`HermiteShortVector 8008 1 basis (R_out ⟨0, hk⟩)`, using exact finite-`k` supersolution `gStar896`
at `k = 896` and uniform `target_fpsd144_dim895` for `1 ≤ k ≤ 895`! -/
theorem fpsd_hermiteShortVector_dim896 {k : Nat} (hk : 1 ≤ k) (hkN : k ≤ 896)
    (basis : Basis k) (hdet : basis.det ≠ 0) {alpha : ℚ} (ha50 : alpha ≤ 287 / 200)
    {R_out : Fin k → Fin k → Int}
    (hlat_out : SameRowLat R_out (fun r c => basis c r))
    (hc1 : k = 1 → R_out = (fun r c => basis c r))
    (hc2 : 2 ≤ k → k ≤ 144 → ∃ R_lll : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧ (Matrix.of R_out).det ≠ 0 ∧
      PrimalBlockCE R_lll R_out 0 k)
    (hc3 : 144 < k → ∃ R_lll R_mid : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧
      (∃ MU0 D0, FPCholeskyInv R_lll MU0 D0 k FP_P alpha) ∧
      FPPrimalTours (fun r c => basis c r) 21 SD_TOURS1 R_lll R_mid ∧
      FPPrimalTours (fun r c => basis c r) 144 SD_TOURS2 R_mid R_out) :
    HermiteShortVector 8008 1 basis (R_out ⟨0, hk⟩) := by
  by_cases hk896 : k = 896
  · subst hk896
    obtain ⟨R_lll, R_mid, hlat_lll, hdet_lll, ⟨MU0, D0, hinv0⟩, htoursA, htoursB⟩ := hc3 (by decide)
    have hlll_init := fpGTilde_initial_lll_le (by decide : 1 ≤ 896) hinv0 ha50
    have hgb21_ge1 : (1 : ℝ) ≤ (primalCEBound144 21 : ℝ) := by
      exact_mod_cast primalCEBound144_ge_one (by decide) (by decide)
    have hinit1 : ∀ r ≤ 896, fpGTilde R_lll r ≤
        gBar primalCEBound144 896 21 r + lllLogSlope (94 / 100) * martingaleWeight 896 r := fun r hr => by
      have h1 := hlll_init r hr
      have h2 := gBar_nonneg (gammaBarRat := primalCEBound144) (k := 896) (by decide) hgb21_ge1 r
      linarith
    have hA := fpPrimalTours_gs_inv (by decide) (by decide) (by decide) hlat_lll hdet_lll htoursA
      (lllLogSlope (94 / 100)) (lllLogSlope_nonneg (by norm_num) (by norm_num)) hinit1
    let c2_init : ℝ := (1 - 1 / (bkzNGS 896 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) +
      (748622 : ℝ) / 16777216
    have hc2_nn : 0 ≤ c2_init := by
      dsimp only [c2_init]
      have h1 : 0 ≤ (1 - 1 / (bkzNGS 896 21 : ℝ)) ^ SD_TOURS1 * lllLogSlope (94 / 100) :=
        mul_nonneg (pow_nonneg (gsContractionFactor_nonneg 896 21) _) (lllLogSlope_nonneg (by norm_num) (by norm_num))
      linarith
    have hinit2 : ∀ r ≤ 896, fpGTilde R_mid r ≤ gStar896R r + c2_init * martingaleWeight 896 r := fun r hr => by
      have h1 := hA.2.2 r hr
      have h2 := gStar896_handoff_le r hr
      dsimp only [c2_init]; linarith
    have hB := fpPrimalTours_gs_inv_sup (by decide) (by decide) (by decide)
      gStar896R gStar896_zero gStar896_full gStar896_supersolution
      hA.1 hA.2.1 htoursB c2_init hc2_nn hinit2
    have hgt1 := hB.2.2 1 (by decide)
    have hw1 : martingaleWeight 896 1 = 895 := by unfold martingaleWeight; norm_num
    rw [gStar896_one, hw1] at hgt1
    have hc2_le : c2_init ≤ (1 / 1280000 : ℝ) * (48638 / 262144 : ℝ) + (748622 : ℝ) / 16777216 := by
      dsimp only [c2_init]
      have hsl := lllLogSlope_94_100_le
      have hsl_nn := lllLogSlope_nonneg (δ := 94 / 100) (by norm_num) (by norm_num)
      have h1 := mul_le_mul c1_fpsd144_896 hsl hsl_nn (by positivity)
      norm_num at h1 ⊢; linarith
    set M : Rat := 89862311 / 10000000
    have hgt1_le_2M : fpGTilde R_out 1 ≤ 2 * (M : ℝ) := by
      have hc2_c : (1 - 1 / (bkzNGS 896 144 : ℝ)) ^ SD_TOURS2 ≤ (1 / 8554 : ℝ) := by
        simpa using c2_fpsd144_896
      have hmul : (1 - 1 / (bkzNGS 896 144 : ℝ)) ^ SD_TOURS2 * c2_init ≤
          (1 / 8554 : ℝ) * ((1 / 1280000 : ℝ) * (48638 / 262144 : ℝ) + (748622 : ℝ) / 16777216) :=
        mul_le_mul hc2_c hc2_le hc2_nn (by positivity)
      have hmul895 := mul_le_mul_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 895)
      have hq : (301449518 : ℝ) / 16777216 +
          ((1 / 8554 : ℝ) * ((1 / 1280000 : ℝ) * (48638 / 262144 : ℝ) + (748622 : ℝ) / 16777216)) * 895 ≤
          2 * (M : ℝ) := by dsimp only [M]; norm_num
      exact hgt1.trans ((add_le_add le_rfl hmul895).trans hq)
    have hdet_out : (Matrix.of R_out).det ≠ 0 := hB.2.1
    have hd1_pos : (0 : ℝ) < (bD (gramMat R_out) 1 : ℝ) := by exact_mod_cast bD_gram_pos R_out hdet_out (by decide)
    have hdk_pos : (0 : ℝ) < (bD (gramMat R_out) 896 : ℝ) := by exact_mod_cast bD_gram_pos R_out hdet_out le_rfl
    have hlog_d1 : Real.log (bD (gramMat R_out) 1 : ℝ) ≤
        2 * (M : ℝ) + (1 / (896 : ℝ)) * Real.log (bD (gramMat R_out) 896 : ℝ) := by
      unfold fpGTilde at hgt1_le_2M; simp only [Nat.cast_one] at hgt1_le_2M; linarith
    have hbD1_le : (bD (gramMat R_out) 1 : ℝ) ≤
        (Real.exp (M : ℝ)) ^ 2 * (bD (gramMat R_out) 896 : ℝ) ^ ((1 : ℝ) / (896 : ℝ)) := by
      calc (bD (gramMat R_out) 1 : ℝ)
          = Real.exp (Real.log (bD (gramMat R_out) 1 : ℝ)) := (Real.exp_log hd1_pos).symm
        _ ≤ Real.exp (2 * (M : ℝ) + (1 / (896 : ℝ)) * Real.log (bD (gramMat R_out) 896 : ℝ)) :=
            Real.exp_le_exp.mpr hlog_d1
        _ = Real.exp (2 * (M : ℝ)) * Real.exp ((1 / (896 : ℝ)) * Real.log (bD (gramMat R_out) 896 : ℝ)) :=
            Real.exp_add _ _
        _ = (Real.exp (M : ℝ)) ^ 2 * (bD (gramMat R_out) 896 : ℝ) ^ ((1 : ℝ) / (896 : ℝ)) := by
            rw [Real.rpow_def_of_pos hdk_pos, mul_comm (Real.log _), ← Real.exp_nat_mul]; norm_num
    have hexp_le : Real.exp (M : ℝ) ≤ (8008 : ℝ) / 1 := by
      have h1 : Real.exp (M : ℝ) ≤ (expUpperRat 10 4 M : ℝ) :=
        exp_le_expUpperRat (by dsimp only [M]; norm_num) 10 4 (by decide) (by dsimp only [M]; norm_num)
      have h2 : expUpperRat 10 4 M ≤ (8008 : Rat) / 1 := by
        dsimp only [M]
        norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
      exact h1.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr h2)
    exact hermiteShortVector_of_bD_one_le (by decide) basis hdet hlat_out (Real.exp (M : ℝ))
      (Real.exp_pos _).le hbD1_le hexp_le
  · exact fpsd_hermiteShortVector_of_target (N := 895) (a := 8008) (b := 1) hk (by omega) (by decide)
      (by norm_num) (target_fpsd144_dim895 k hk (by omega)) basis hdet ha50 hlat_out hc1 hc2 hc3

end HermiteSVP.Gen
