import Submission.GenFPDualSetup
import Submission.GenFPEuclidPrimalLoop
import Submission.GenFPEuclidDual
import Submission.Blichfeldt1914
import Submission.AnthropicLattice.CohnElkiesCert46

/-!
# Mathematical Bridges for Fixed-Point Dual-BKZ (`FPDBKZMathBridge`)

100% parameter-invariant across all Layer 2 Dual-BKZ tracks (`dim-64..dim-1024`):
1. One-line successive-minima bound: `SameRowLat R B0 → gsSqQ R (k - 1) ≤ M_init`,
   giving universal tour-independent LLL bounds `gsSqQ R r ≤ alpha^(k - 1) * M_init` and
   `rowSqQ R r ≤ (1 + k) * alpha^(k - 1) * M_init`.
2. Primal `fp_euclid_primal` Cauchy-Schwarz bound: `gsSq (rowToCol R') a ≤ fpProjQForm R a q x`.
3. Universal `dim-16` Cohn-Elkies existence on both primal (`M_primal`) and dual (`M_dual`)
   projected blocks using `cohnElkiesWitness_dim16_tight` (`h_16 = 1.740117`).
4. Relative-error `fpRho` approximation for both primal and dual blocks (scaling with `√(M_sq / gs_min) * eps8`,
   so `η < 10^-6` across all of `dim-64..dim-1024`).
5. Direct constructors of `DualBKZ.BlockStep` (`primal_blockStep_of_fp_enum_euclid` and
   `dual_blockStep_of_fp_enum_euclid`) + `small_k_hermite_of_fp_enum_euclid` (`2 ≤ k ≤ 16`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators Matrix
open HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ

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
    have hsq1 : (Matrix.of V).det ^ 2 * (Matrix.of U).det ^ 2 = 1 := by
      rw [← mul_pow, hUV, one_pow]
    have hU_sq : (Matrix.of U).det ^ 2 = 1 := by nlinarith
    rw [hdB, mul_pow, hU_sq, one_mul]

private theorem qform_gramMat_eq_sqNorm {k : Nat} (B : Fin k → Fin k → Int) (x : Fin k → Int) :
    qform (gramMat B) x = squaredNorm (fun r => ∑ i : Fin k, x i * B i r) := by
  unfold qform gramMat squaredNorm; simp only [Matrix.of_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, x i * (B i r * B j r) * x j
      = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, x i * (B i r * B j r) * x j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, x i * (B i r * B j r) * x j := Finset.sum_comm
    _ = ∑ r : Fin k, (∑ i : Fin k, x i * B i r) ^ 2 :=
        Finset.sum_congr rfl fun r _ => by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring

-- =====================================================================
-- 1. Universal Tour-Independent LLL `gsSqQ` & `rowSqQ` Bounds
-- =====================================================================

/-- **One-Line Successive-Minima Bound:** For ANY integer row-basis `R` of `L(B0)` (`det B0 ≠ 0`),
the last Gram-Schmidt squared norm `gsSqQ R (k - 1)` never exceeds `max_i ‖B0[i]‖^2 ≤ M_init`! -/
theorem gsSqQ_last_le_of_sameRowLat {k : Nat} {R B0 : Fin k → Fin k → Int} {M_init : ℚ}
    (hk : 0 < k) (hdet0 : (Matrix.of B0).det ≠ 0) (hlat : SameRowLat R B0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ M_init) :
    gsSqQ R (k - 1) (by omega) ≤ M_init := by
  have hdetR : (Matrix.of R).det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hlat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact hdet0 (sq_eq_zero_iff.mp h.symm)
  choose U hU using hlat.1
  let MU : Matrix (Fin k) (Fin k) Int := Matrix.of U
  have hB0_eq : Matrix.of B0 = MU * Matrix.of R := by
    ext i c; simpa [MU, Matrix.mul_apply] using hU i c
  have hdetU : MU.det ≠ 0 := by
    intro h0; apply hdet0; rw [hB0_eq, Matrix.det_mul, h0, zero_mul]
  -- Last column of MU cannot be identically zero
  have hex_i : ∃ i : Fin k, U i ⟨k - 1, by omega⟩ ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hdetU
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨k - 1, by omega⟩ fun i => hall i
  obtain ⟨i, hi_nz⟩ := hex_i
  have hlast_lt : k - 1 < k := by omega
  have hgs_pos : 0 < gsSqQ R (k - 1) hlast_lt := (bStar_props R hdetR (k - 1) hlast_lt).2.1
  -- Inner product ⟨B0[i], bStar R (k-1)⟩ = U i (k-1) * gsSqQ R (k-1)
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
    rw [hdecomp]
    unfold gsDot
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
    · rw [if_pos hj]
      have hbe : bStar R j.val j.isLt = bStar R (k - 1) hlast_lt := by
        cases j with | mk jv jlt => dsimp only at hj; subst hj; rfl
      rw [hbe]; rfl
    · rw [if_neg hj]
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
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single ⟨k - 1, hlast_lt⟩]
    · have hfac : ∑ c : Fin k, (U i ⟨k - 1, hlast_lt⟩ : ℚ) * (R ⟨k - 1, hlast_lt⟩ c : ℚ) *
          bStar R (k - 1) hlast_lt c =
          (U i ⟨k - 1, hlast_lt⟩ : ℚ) * gsDot (fun c => (R ⟨k - 1, hlast_lt⟩ c : ℚ)) (bStar R (k - 1) hlast_lt) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac, hdot_R ⟨k - 1, hlast_lt⟩, if_pos rfl]
    · intro j _ hne
      have hfac : ∑ c : Fin k, (U i j : ℚ) * (R j c : ℚ) * bStar R (k - 1) hlast_lt c =
          (U i j : ℚ) * gsDot (fun c => (R j c : ℚ)) (bStar R (k - 1) hlast_lt) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac, hdot_R j, if_neg (fun h => hne (Fin.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Cauchy-Schwarz over ℚ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun c => (B0 i c : ℚ)) (bStar R (k - 1) hlast_lt)
  have hlhs : (∑ c : Fin k, (B0 i c : ℚ) * bStar R (k - 1) hlast_lt c) ^ 2 =
      (U i ⟨k - 1, hlast_lt⟩ : ℚ) ^ 2 * gsSqQ R (k - 1) hlast_lt ^ 2 := by
    have : (∑ c : Fin k, (B0 i c : ℚ) * bStar R (k - 1) hlast_lt c) =
        (U i ⟨k - 1, hlast_lt⟩ : ℚ) * gsSqQ R (k - 1) hlast_lt := hdot_B0
    rw [this, mul_pow]
  have hrhs1 : ∑ c : Fin k, (B0 i c : ℚ) ^ 2 = rowSqQ B0 i.val i.isLt := by
    rw [rowSqQ_eq_sum]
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

/-- Universal tour-independent upper bound on `gsSqQ` and `rowSqQ` of ANY `alpha`-LLL reduced
basis `R` of `L(B0)`: `gsSqQ R r ≤ alpha^(k - 1) * M_init` and `rowSqQ R r ≤ (1 + k) * alpha^(k - 1) * M_init`. -/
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

-- =====================================================================
-- 2. Primal Euclid Cauchy-Schwarz Bound (`gsSq R' a ≤ fpProjQForm R a q x`)
-- =====================================================================

/-- If `SameRowBlock a q R R'`, `g ≠ 0`, and `g * R'[a] = ∑_{t < q} x t * R[a + t]`,
then `gsSq (rowToCol R') a ≤ (fpProjQForm R a q haq x : ℝ)`! -/
theorem gsSq_le_fpProjQForm_of_primal_euclid {k a q : Nat} {R R' : Fin k → Fin k → Int}
    {x : Nat → Int} {g : Int}
    (hq : 1 ≤ q) (haq : a + q ≤ k) (hdetR : (Matrix.of R).det ≠ 0)
    (hblk : SameRowBlock a q R R') (hgnz : g ≠ 0)
    (hcomb : ∀ c : Fin k, g * R' ⟨a, by omega⟩ c =
      ∑ t ∈ Finset.range q, if ht : t < q then x t * R ⟨a + t, by omega⟩ c else 0) :
    gsSq (rowToCol R') a ≤ (fpProjQForm R a q haq x : ℝ) := by
  have hdetR' : (Matrix.of R').det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hblk.sameLat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact hdetR (sq_eq_zero_iff.mp h)
  have ha_lt : a < k := by omega
  rw [gsSq_rowToCol_eq_gsSqQ R' hdetR' ha_lt]
  suffices hQ : gsSqQ R' a ha_lt ≤ fpProjQForm R a q haq x by exact_mod_cast hQ
  have hgs'_pos : 0 < gsSqQ R' a ha_lt := (bStar_props R' hdetR' a ha_lt).2.1
  -- Step 1: `bStar R' a` is orthogonal to `bStar R l` for all `l < a` (since `R'` agrees with `R` on `< a`).
  have horth_lt : ∀ l (hl : l < a), gsDot (bStar R l (by omega)) (bStar R' a ha_lt) = 0 := by
    intro l hl
    obtain ⟨_, _, cvec, _, hc0, hbs_eq⟩ := bStar_props R hdetR l (by omega)
    have hdot_R' : ∀ j : Fin k, j.val < a → gsDot (fun c => (R' j c : ℚ)) (bStar R' a ha_lt) = 0 := by
      intro j hj
      have hdecomp : (fun c => (R' j c : ℚ)) = fun c =>
          bStar R' j.val j.isLt c +
          ∑ m : Fin j.val, gsMuQ R' j.val m.val j.isLt (by omega) * bStar R' m.val (by omega) c := by
        funext c
        conv_lhs => rw [show (R' j c : ℚ) = bStar R' j.val j.isLt c +
          ∑ m : Fin j.val, (gsDot (fun r => (R' j r : ℚ)) (bStar R' m.val (by omega)) /
            gsDot (bStar R' m.val (by omega)) (bStar R' m.val (by omega))) * bStar R' m.val (by omega) c
          by rw [bStar]; ring]
        rfl
      rw [hdecomp]; unfold gsDot
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      have h1 : ∑ c : Fin k, bStar R' j.val j.isLt c * bStar R' a ha_lt c = 0 := by
        rw [show (∑ c : Fin k, bStar R' j.val j.isLt c * bStar R' a ha_lt c) =
          gsDot (bStar R' a ha_lt) (bStar R' j.val j.isLt) by
            unfold gsDot; exact Finset.sum_congr rfl fun c _ => mul_comm _ _]
        exact (bStar_props R' hdetR' a ha_lt).1 j.val hj
      have h2 : ∑ c : Fin k, ∑ m : Fin j.val,
          gsMuQ R' j.val m.val j.isLt (by omega) * bStar R' m.val (by omega) c * bStar R' a ha_lt c = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hfac : ∑ c : Fin k, gsMuQ R' j.val m.val j.isLt (by omega) *
            bStar R' m.val (by omega) c * bStar R' a ha_lt c =
            gsMuQ R' j.val m.val j.isLt (by omega) * gsDot (bStar R' a ha_lt) (bStar R' m.val (by omega)) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hfac, (bStar_props R' hdetR' a ha_lt).1 m.val (by omega), mul_zero]
      rw [h1, h2, add_zero]
    unfold gsDot
    simp_rw [hbs_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjl : j.val ≤ l
    · have hfac : ∑ c : Fin k, cvec j * (R j c : ℚ) * bStar R' a ha_lt c =
          cvec j * gsDot (fun c => (R' j c : ℚ)) (bStar R' a ha_lt) := by
        unfold gsDot; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hblk.fixLeft j (by omega)]; ring
      rw [hfac, hdot_R' j (by omega), mul_zero]
    · rw [hc0 j (by omega)]
      simp
  -- Step 2: Decompose w = ∑_{t < q} x_t R[a+t] into `< a` component + projected block vector `vProj`
  let u : Nat → ℚ := fun r =>
    if hr : r < q then
      (x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0
    else 0
  let vProj : Fin k → ℚ := fun c =>
    ∑ r ∈ Finset.range q, if hr : r < q then u r * bStar R (a + r) (by omega) c else 0
  have hvProj_sq : gsDot vProj vProj = fpProjQForm R a q haq x := by
    unfold gsDot fpProjQForm vProj
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrq := Finset.mem_range.mp hr
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single r]
    · simp only [dif_pos hrq, u]
      have hfac : ∑ c : Fin k,
          ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) *
            bStar R (a + r) (by omega) c *
          (((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) *
            bStar R (a + r) (by omega) c) =
          gsSqQ R (a + r) (by omega) *
          ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 := by
        unfold gsSqQ gsDot; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      exact hfac
    · intro r2 hr2 hne
      have hr2q := Finset.mem_range.mp hr2
      simp only [dif_pos hrq, dif_pos hr2q]
      have hfac : ∑ c : Fin k, u r * bStar R (a + r) (by omega) c * (u r2 * bStar R (a + r2) (by omega) c) =
          u r * u r2 * gsDot (bStar R (a + r) (by omega)) (bStar R (a + r2) (by omega)) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [(bStar_props R hdetR (a + r) (by omega)).1 (a + r2) (by omega), mul_zero]
      · rw [gsDot_comm, (bStar_props R hdetR (a + r2) (by omega)).1 (a + r) (by omega), mul_zero]
    · intro h; exact absurd hr h
  -- Step 3: `gsDot vProj (bStar R' a) = g * gsSqQ R' a`
  have hdot_vProj : gsDot vProj (bStar R' a ha_lt) = (g : ℚ) * gsSqQ R' a ha_lt := by
    -- Compute `gsDot (fun c => g * R'[a] c) (bStar R' a)` two ways!
    have hway1 : gsDot (fun c => (g : ℚ) * (R' ⟨a, ha_lt⟩ c : ℚ)) (bStar R' a ha_lt) =
        (g : ℚ) * gsSqQ R' a ha_lt := by
      have hdecomp : (fun c => (R' ⟨a, ha_lt⟩ c : ℚ)) = fun c =>
          bStar R' a ha_lt c + ∑ m : Fin a, gsMuQ R' a m.val ha_lt (by omega) * bStar R' m.val (by omega) c := by
        funext c
        conv_lhs => rw [show (R' ⟨a, ha_lt⟩ c : ℚ) = bStar R' a ha_lt c +
          ∑ m : Fin a, (gsDot (fun r => (R' ⟨a, ha_lt⟩ r : ℚ)) (bStar R' m.val (by omega)) /
            gsDot (bStar R' m.val (by omega)) (bStar R' m.val (by omega))) * bStar R' m.val (by omega) c
          by rw [bStar]; ring]
        rfl
      have hfac : gsDot (fun c => (g : ℚ) * (R' ⟨a, ha_lt⟩ c : ℚ)) (bStar R' a ha_lt) =
          (g : ℚ) * gsDot (fun c => (R' ⟨a, ha_lt⟩ c : ℚ)) (bStar R' a ha_lt) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac, hdecomp]
      congr 1
      unfold gsDot gsSqQ
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      have h0 : ∑ c : Fin k, ∑ m : Fin a,
          gsMuQ R' a m.val ha_lt (by omega) * bStar R' m.val (by omega) c * bStar R' a ha_lt c = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hf : ∑ c : Fin k, gsMuQ R' a m.val ha_lt (by omega) *
            bStar R' m.val (by omega) c * bStar R' a ha_lt c =
            gsMuQ R' a m.val ha_lt (by omega) * gsDot (bStar R' a ha_lt) (bStar R' m.val (by omega)) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hf, (bStar_props R' hdetR' a ha_lt).1 m.val m.isLt, mul_zero]
      rw [h0, add_zero]; rfl
    have hway2 : gsDot (fun c => (g : ℚ) * (R' ⟨a, ha_lt⟩ c : ℚ)) (bStar R' a ha_lt) =
        gsDot vProj (bStar R' a ha_lt) := by
      have hcombQ : ∀ c : Fin k, (g : ℚ) * (R' ⟨a, ha_lt⟩ c : ℚ) =
          ∑ t ∈ Finset.range q, if ht : t < q then (x t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0 := fun c => by
        have := hcomb c
        have hcast : ((g * R' ⟨a, ha_lt⟩ c : Int) : ℚ) =
            ((∑ t ∈ Finset.range q, if ht : t < q then x t * R ⟨a + t, by omega⟩ c else 0 : Int) : ℚ) := by
          exact_mod_cast this
        simpa only [Int.cast_mul, Int.cast_sum, apply_dite Int.cast, Int.cast_zero] using hcast
      -- Expand each `R[a+t]` via `bStar R` and drop `< a` terms using `horth_lt`
      have hdot_t : ∀ t (ht : t < q),
          gsDot (fun c => (R ⟨a + t, by omega⟩ c : ℚ)) (bStar R' a ha_lt) =
            gsDot (bStar R (a + t) (by omega)) (bStar R' a ha_lt) +
            ∑ r ∈ Finset.range t, if hr : r < t then
              gsMuQ R (a + t) (a + r) (by omega) (by omega) *
                gsDot (bStar R (a + r) (by omega)) (bStar R' a ha_lt) else 0 := by
        intro t ht
        have hdecomp : (fun c => (R ⟨a + t, by omega⟩ c : ℚ)) = fun c =>
            bStar R (a + t) (by omega) c +
            ∑ l : Fin (a + t), gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c := by
          funext c
          conv_lhs => rw [show (R ⟨a + t, by omega⟩ c : ℚ) = bStar R (a + t) (by omega) c +
            ∑ l : Fin (a + t), (gsDot (fun r => (R ⟨a + t, by omega⟩ r : ℚ)) (bStar R l.val (by omega)) /
              gsDot (bStar R l.val (by omega)) (bStar R l.val (by omega))) * bStar R l.val (by omega) c
            by rw [bStar]; ring]
          rfl
        rw [hdecomp]; unfold gsDot
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        have hsum_range := Fin.sum_univ_eq_sum_range (n := a + t) (fun l =>
          if hl : l < a + t then
            gsMuQ R (a + t) l (by omega) (by omega) * gsDot (bStar R l (by omega)) (bStar R' a ha_lt)
          else 0)
        have h1 : (∑ l : Fin (a + t), ∑ c : Fin k,
            gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c * bStar R' a ha_lt c) =
            ∑ l ∈ Finset.range (a + t),
              if hl : l < a + t then
                gsMuQ R (a + t) l (by omega) (by omega) * gsDot (bStar R l (by omega)) (bStar R' a ha_lt)
              else 0 := by
          rw [← hsum_range]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [dif_pos l.isLt]
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [h1, Finset.sum_range_add]
        have hlo0 : ∑ l ∈ Finset.range a,
            (if hl : l < a + t then
              gsMuQ R (a + t) l (by omega) (by omega) * gsDot (bStar R l (by omega)) (bStar R' a ha_lt)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have hla := Finset.mem_range.mp hl
          rw [dif_pos (by omega), horth_lt l hla, mul_zero]
        rw [hlo0, zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrt := Finset.mem_range.mp hr
        rw [dif_pos (by omega), dif_pos hrt]; rfl
      unfold gsDot
      simp_rw [hcombQ, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hlhs_eq : ∑ t ∈ Finset.range q,
            ∑ c : Fin k, (if ht : t < q then (x t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0) * bStar R' a ha_lt c =
          ∑ t ∈ Finset.range q, if ht : t < q then
            (x t : ℚ) * (gsDot (bStar R (a + t) (by omega)) (bStar R' a ha_lt) +
              ∑ r ∈ Finset.range t, if hr : r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) *
                gsDot (bStar R (a + r) (by omega)) (bStar R' a ha_lt) else 0) else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htq := Finset.mem_range.mp ht
        simp only [dif_pos htq]
        have hfac : ∑ c : Fin k, (x t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) * bStar R' a ha_lt c =
            (x t : ℚ) * gsDot (fun c => (R ⟨a + t, by omega⟩ c : ℚ)) (bStar R' a ha_lt) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hfac, hdot_t t htq]
      rw [hlhs_eq]
      -- Swap double sum to match `gsDot vProj (bStar R' a)`
      have hrhs_eq : ∑ c : Fin k, vProj c * bStar R' a ha_lt c =
          ∑ r ∈ Finset.range q, if hr : r < q then
            u r * gsDot (bStar R (a + r) (by omega)) (bStar R' a ha_lt) else 0 := by
        dsimp only [vProj]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrq := Finset.mem_range.mp hr
        simp only [dif_pos hrq]
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hrhs_eq]
      have hsplit1 : (∑ t ∈ Finset.range q, if ht : t < q then
            (x t : ℚ) * (gsDot (bStar R (a + t) (by omega)) (bStar R' a ha_lt) +
              ∑ r ∈ Finset.range t, if hr : r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) *
                gsDot (bStar R (a + r) (by omega)) (bStar R' a ha_lt) else 0) else 0) =
          (∑ t ∈ Finset.range q, if ht : t < q then
            (x t : ℚ) * gsDot (bStar R (a + t) (by omega)) (bStar R' a ha_lt) else 0) +
          (∑ t ∈ Finset.range q, ∑ r ∈ Finset.range q, if htr : r < t ∧ t < q then
            (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) *
              gsDot (bStar R (a + r) (by omega)) (bStar R' a ha_lt) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htq := Finset.mem_range.mp ht
        simp only [dif_pos htq, mul_add, Finset.mul_sum]
        congr 1
        have hfilt : (Finset.range q).filter (· < t) = Finset.range t := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hrt : r < t
        · rw [if_pos hrt, dif_pos hrt, dif_pos ⟨hrt, htq⟩]; ring
        · rw [if_neg hrt, dif_neg (by omega)]
      rw [hsplit1, Finset.sum_comm (s := Finset.range q) (t := Finset.range q), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrq := Finset.mem_range.mp hr
      simp only [dif_pos hrq, u, add_mul, Finset.sum_mul]
      congr 1
      have hfilt : (Finset.range q).filter (fun t => r < t) = Finset.Ico (r + 1) q := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htq := Finset.mem_range.mp ht
      by_cases hrt : r < t
      · rw [if_pos hrt, dif_pos ⟨hrt, htq⟩, dif_pos htq]
      · rw [if_neg hrt, dif_neg (by omega)]
    rw [← hway2, hway1]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) vProj (bStar R' a ha_lt)
  have hlhs : (∑ c : Fin k, vProj c * bStar R' a ha_lt c) ^ 2 = (g : ℚ) ^ 2 * gsSqQ R' a ha_lt ^ 2 := by
    have : (∑ c : Fin k, vProj c * bStar R' a ha_lt c) = (g : ℚ) * gsSqQ R' a ha_lt := hdot_vProj
    rw [this, mul_pow]
  have hr1 : ∑ c : Fin k, vProj c ^ 2 = fpProjQForm R a q haq x := by
    rw [← hvProj_sq]; unfold gsDot; exact Finset.sum_congr rfl fun c _ => by ring
  have hr2 : ∑ c : Fin k, bStar R' a ha_lt c ^ 2 = gsSqQ R' a ha_lt := by
    unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun c _ => by ring
  rw [hlhs, hr1, hr2] at hcs
  have hg2 : (1 : ℚ) ≤ (g : ℚ) ^ 2 := by
    have : (1 : Int) ≤ g ^ 2 := by rcases lt_or_gt_of_ne hgnz with h | h <;> nlinarith
    exact_mod_cast this
  have h1 : gsSqQ R' a ha_lt * gsSqQ R' a ha_lt ≤ fpProjQForm R a q haq x * gsSqQ R' a ha_lt := by nlinarith
  exact le_of_mul_le_mul_right h1 hgs'_pos

-- =====================================================================
-- 3. Universal `dim-46` Cohn-Elkies Existence (Primal & Dual Blocks)
-- =====================================================================

/-- Strict upper bound `H_46 = 2.5712217` above `cohnElkiesWitness_dim46_tight.hermiteFactor`. -/
noncomputable def h46CE : ℝ := 25712217 / 10000000

theorem h46CE_pos : (0 : ℝ) < h46CE := by unfold h46CE; norm_num

theorem h46CE_gt : CohnElkies.cohnElkiesWitness_dim46_tight.hermiteFactor < h46CE := by
  have h := CohnElkies.hermiteFactor_dim46_tight_le
  unfold h46CE; linarith

private theorem exists_short_primal_cohnElkies {K k a : Nat} (hK : 0 < K)
    (w : CohnElkies.CohnElkiesWitness K) {H : ℝ} (hH : w.hermiteFactor < H)
    {R : Fin k → Fin k → Int} (haK : a + K ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ y : Nat → Int,
      (∃ t < K, y t ≠ 0) ∧
      (fpProjQForm R a K haK y : ℝ) ≤ gsSq (rowToCol R) a ∧
      (fpProjQForm R a K haK y : ℝ) ≤
        H ^ 2 * (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / (K : ℝ)) := by
  let M : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun s t =>
    if hst : s.val < t.val then
      Real.sqrt (gsSq (rowToCol R) (a + s.val)) * (gsMuQ R (a + t.val) (a + s.val) (by omega) (by omega) : ℝ)
    else if s.val = t.val then
      Real.sqrt (gsSq (rowToCol R) (a + s.val))
    else 0
  have hgs_pos : ∀ s : Fin K, 0 < gsSq (rowToCol R) (a + s.val) := fun s => by
    rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
    exact_mod_cast (bStar_props R hdet (a + s.val) (by omega)).2.1
  have hM_ut : M.BlockTriangular id := by
    intro s t hst
    simp only [M, Matrix.of_apply]
    have hlt : t.val < s.val := hst
    rw [dite_eq_right (by omega), ite_eq_right (by omega)]
  have hM_det : M.det = ∏ s : Fin K, Real.sqrt (gsSq (rowToCol R) (a + s.val)) := by
    rw [Matrix.det_of_isUpperTriangular hM_ut]
    refine Finset.prod_congr rfl fun s _ => by simp [M]
  have hM_det_pos : 0 < M.det := by
    rw [hM_det]; exact Finset.prod_pos fun s _ => Real.sqrt_pos.mpr (hgs_pos s)
  obtain ⟨z, hz_ne, hz_lt⟩ := exists_short_realMatrix_of_cohnElkies hK w hM_det_pos.ne' hH
  let yz : Nat → Int := fun t => if ht : t < K then z ⟨t, ht⟩ else 0
  have hyz_form : (fpProjQForm R a K haK yz : ℝ) =
      ∑ s : Fin K, (∑ r : Fin K, M s r * (z r : ℝ)) ^ 2 := by
    unfold fpProjQForm
    rw [← Fin.sum_univ_eq_sum_range (n := K)]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dite_eq_left s.isLt]
    push_cast
    rw [← gsSq_rowToCol_eq_gsSqQ (j := a + s.val) R hdet (by omega)]
    have hsum_r : ∑ r : Fin K, M s r * (z r : ℝ) =
        Real.sqrt (gsSq (rowToCol R) (a + s.val)) *
          ((yz s.val : ℝ) + ∑ t ∈ Finset.Ico (s.val + 1) K,
            if ht : t < K then (yz t : ℝ) * (gsMuQ R (a + t) (a + s.val) (by omega) (by omega) : ℝ) else 0) := by
      have h1 := Fin.sum_univ_eq_sum_range (n := K) (fun r =>
        if hr : r < K then M s ⟨r, hr⟩ * (z ⟨r, hr⟩ : ℝ) else 0)
      have h2 : ∑ r : Fin K, M s r * (z r : ℝ) =
          ∑ r ∈ Finset.range K, if hr : r < K then M s ⟨r, hr⟩ * (z ⟨r, hr⟩ : ℝ) else 0 := by
        rw [← h1]; refine Finset.sum_congr rfl fun r _ => by rw [dite_eq_left r.isLt]
      rw [h2]
      have hmem : s.val ∈ Finset.range K := Finset.mem_range.mpr s.isLt
      rw [← Finset.add_sum_erase _ _ hmem, dite_eq_left s.isLt]
      have hdiag : M s s * (z s : ℝ) = Real.sqrt (gsSq (rowToCol R) (a + s.val)) * (yz s.val : ℝ) := by
        simp [M, yz, s.isLt]
      rw [hdiag, mul_add]
      have hfilt : ((Finset.range K).erase s.val).filter (fun r => s.val < r) = Finset.Ico (s.val + 1) K := by
        ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      have htail : (∑ r ∈ (Finset.range K).erase s.val,
            if hr : r < K then M s ⟨r, hr⟩ * (z ⟨r, hr⟩ : ℝ) else 0) =
          Real.sqrt (gsSq (rowToCol R) (a + s.val)) * ∑ t ∈ Finset.Ico (s.val + 1) K,
            if ht : t < K then (yz t : ℝ) * (gsMuQ R (a + t) (a + s.val) (by omega) (by omega) : ℝ) else 0 := by
        rw [Finset.mul_sum, ← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne := (Finset.mem_erase.mp hr).1
        have hrK := Finset.mem_range.mp (Finset.mem_erase.mp hr).2
        by_cases hlt : s.val < r
        · rw [ite_eq_left hlt, dite_eq_left hrK, dite_eq_left hrK]
          simp only [M, Matrix.of_apply, dite_eq_left hlt, yz, dite_eq_left hrK]; ring
        · rw [ite_eq_right hlt, dite_eq_left hrK]
          simp only [M, Matrix.of_apply, dite_eq_right hlt, ite_eq_right (fun h : s.val = r => hne h.symm), zero_mul]
      rw [htail]
    rw [hsum_r, mul_pow, Real.sq_sqrt (hgs_pos s).le]
    congr 2; congr 1
    refine Finset.sum_congr rfl fun t _ => by by_cases ht : t < K <;> simp [ht]
  have hdet_rpow : |M.det| ^ ((2 : ℝ) / (K : ℝ)) =
      (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / (K : ℝ)) := by
    rw [abs_of_pos hM_det_pos, hM_det]
    have hprod_sqrt : (∏ s : Fin K, Real.sqrt (gsSq (rowToCol R) (a + s.val))) ^ 2 =
        ∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j) := by
      rw [← Finset.prod_pow, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun s _ => Real.sq_sqrt (hgs_pos s).le
    have hnn : 0 ≤ ∏ s : Fin K, Real.sqrt (gsSq (rowToCol R) (a + s.val)) :=
      Finset.prod_nonneg fun s _ => Real.sqrt_nonneg _
    rw [← hprod_sqrt, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
    congr 1; push_cast; ring
  have hyz_bound : (fpProjQForm R a K haK yz : ℝ) <
      H ^ 2 * (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / (K : ℝ)) := by
    rw [hyz_form, ← hdet_rpow]; exact hz_lt
  by_cases hle : (fpProjQForm R a K haK yz : ℝ) ≤ gsSq (rowToCol R) a
  · have hyz_nz : ∃ t < K, yz t ≠ 0 := by
      by_contra h0; push Not at h0; apply hz_ne; funext t
      have := h0 t.val t.isLt; simpa [yz, t.isLt] using this
    exact ⟨yz, hyz_nz, hle, hyz_bound.le⟩
  · let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    have he0_form : (fpProjQForm R a K haK e0 : ℝ) = gsSq (rowToCol R) a := by
      rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
      suffices hQ : fpProjQForm R a K haK e0 = gsSqQ R a (by omega) by exact_mod_cast hQ
      unfold fpProjQForm
      rw [Finset.sum_eq_single 0]
      · simp only [hK, dite_true, Nat.add_zero]
        have hsum0 : ∑ t ∈ Finset.Ico 1 K,
            (if ht : t < K then (e0 t : ℚ) * gsMuQ R (a + t) a (by omega) (by omega) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have ht1 := (Finset.mem_Ico.mp ht).1
          simp [e0, show t ≠ 0 by omega]
        rw [hsum0]; simp [e0]
      · intro r hr hne
        have hrK := Finset.mem_range.mp hr
        simp only [hrK, dite_true]
        have hsum0 : ∑ t ∈ Finset.Ico (r + 1) K,
            (if ht : t < K then (e0 t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have ht1 := (Finset.mem_Ico.mp ht).1
          simp [e0, show t ≠ 0 by omega]
        rw [hsum0]; simp [e0, hne]
      · intro h; exact absurd (Finset.mem_range.mpr hK) h
    exact ⟨e0, ⟨0, hK, by simp [e0]⟩, he0_form.le, by linarith⟩

/-- **Primal `dim-46` Cohn-Elkies Existence:** On any nonsingular block `[a, a+46)`, there exists a
nonzero integer vector `y` (supported on `[0, 46)`) satisfying BOTH:
1. `fpProjQForm R a 46 y ≤ gsSq (rowToCol R) a`, and
2. `fpProjQForm R a 46 y ≤ h46CE^2 * (∏ j < 46, gsSq (rowToCol R) (a + j))^(1/46)`! -/
theorem exists_short_primal_cohnElkies46 {k a : Nat} {R : Fin k → Fin k → Int}
    (haK : a + DBKZ_K ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ y : Nat → Int,
      (∃ t < DBKZ_K, y t ≠ 0) ∧
      (fpProjQForm R a DBKZ_K haK y : ℝ) ≤ gsSq (rowToCol R) a ∧
      (fpProjQForm R a DBKZ_K haK y : ℝ) ≤
        h46CE ^ 2 * (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / (DBKZ_K : ℝ)) :=
  exists_short_primal_cohnElkies (K := DBKZ_K) (by decide) CohnElkies.cohnElkiesWitness_dim46_tight
    h46CE_gt haK hdet

private theorem exists_short_dual_cohnElkies {K k a : Nat} (hK : 0 < K)
    (w : CohnElkies.CohnElkiesWitness K) {H : ℝ} (hH : w.hermiteFactor < H)
    {R : Fin k → Fin k → Int} (haK : a + K ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ z : Nat → Int,
      (∃ t < K, z t ≠ 0) ∧
      ∑ c : Fin k, dualVecOfU R a K haK (fun r => (z (K - 1 - r) : ℝ)) c ^ 2 ≤
        1 / gsSq (rowToCol R) (a + (K - 1)) ∧
      ∑ c : Fin k, dualVecOfU R a K haK (fun r => (z (K - 1 - r) : ℝ)) c ^ 2 ≤
        H ^ 2 * (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / (K : ℝ)) := by
  have hgs_pos : ∀ s : Fin K, 0 < gsSq (rowToCol R) (a + s.val) := fun s => by
    rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
    exact_mod_cast (bStar_props R hdet (a + s.val) (by omega)).2.1
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < K ∧ j < K then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let Lmat : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun s t =>
    if t.val < s.val then L s.val t.val else if s = t then 1 else 0
  have hLt_ut : Lmatᵀ.BlockTriangular id := by
    intro s t hst
    simp only [Lmat, Matrix.transpose_apply, Matrix.of_apply]
    have hlt : t.val < s.val := hst
    rw [ite_eq_right (by omega), ite_eq_right (fun h => by have := congrArg Fin.val h; omega)]
  have hLdet : Lmat.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hLt_ut]
    refine Finset.prod_eq_one fun s _ => by simp [Lmat]
  have hLunit : IsUnit Lmat.det := by rw [hLdet]; exact isUnit_one
  let Dinv : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.diagonal fun s => (Real.sqrt (gsSq (rowToCol R) (a + s.val)))⁻¹
  let M : Matrix (Fin K) (Fin K) ℝ := Dinv * Lmat⁻¹
  have hM_det : M.det = ∏ s : Fin K, (Real.sqrt (gsSq (rowToCol R) (a + s.val)))⁻¹ := by
    simp only [M, Matrix.det_mul, Dinv, Matrix.det_diagonal, Matrix.det_nonsing_inv, hLdet,
      Ring.inverse_one, mul_one]
  have hM_det_pos : 0 < M.det := by
    rw [hM_det]; exact Finset.prod_pos fun s _ => inv_pos.mpr (Real.sqrt_pos.mpr (hgs_pos s))
  obtain ⟨uZ, huZ_ne, huZ_lt⟩ := exists_short_realMatrix_of_cohnElkies hK w hM_det_pos.ne' hH
  let z0 : Nat → Int := fun t => if ht : t < K then uZ ⟨K - 1 - t, by omega⟩ else 0
  let u0 : Nat → ℝ := fun r => (z0 (K - 1 - r) : ℝ)
  have hu0_fin : ∀ r : Fin K, u0 r.val = (uZ r : ℝ) := fun r => by
    simp only [u0, z0, show K - 1 - r.val < K by omega, dite_true,
      show K - 1 - (K - 1 - r.val) = r.val by omega, Fin.eta]
  have hmul_eq : ∀ s : Fin K, (Lmat⁻¹ *ᵥ fun r => (uZ r : ℝ)) s = fwdSub L u0 s.val := by
    have hLmul : Lmat *ᵥ (fun s : Fin K => fwdSub L u0 s.val) = fun r : Fin K => (uZ r : ℝ) := by
      funext s
      rw [Matrix.mulVec, dotProduct]
      have h1 := Fin.sum_univ_eq_sum_range (n := K) (fun t =>
        if ht : t < K then Lmat s ⟨t, ht⟩ * fwdSub L u0 t else 0)
      have h2 : ∑ t : Fin K, Lmat s t * fwdSub L u0 t.val =
          ∑ t ∈ Finset.range K, if ht : t < K then Lmat s ⟨t, ht⟩ * fwdSub L u0 t else 0 := by
        rw [← h1]; refine Finset.sum_congr rfl fun t _ => by rw [dite_eq_left t.isLt]
      rw [h2]
      have hmem : s.val ∈ Finset.range K := Finset.mem_range.mpr s.isLt
      rw [← Finset.add_sum_erase _ _ hmem, dite_eq_left s.isLt]
      have hdiag : Lmat s s * fwdSub L u0 s.val = fwdSub L u0 s.val := by simp [Lmat]
      rw [hdiag]
      have hfilt : ((Finset.range K).erase s.val).filter (· < s.val) = Finset.range s.val := by
        ext t; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega
      have hrest : ∑ t ∈ (Finset.range K).erase s.val,
            (if ht : t < K then Lmat s ⟨t, ht⟩ * fwdSub L u0 t else 0) =
          ∑ t ∈ Finset.range s.val, L s.val t * fwdSub L u0 t := by
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne := (Finset.mem_erase.mp ht).1
        have htK := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
        by_cases hlt : t < s.val
        · rw [ite_eq_left hlt, dite_eq_left htK]
          simp only [Lmat, Matrix.of_apply, ite_eq_left hlt]
        · rw [ite_eq_right hlt, dite_eq_left htK]
          have hfin_ne : s ≠ ⟨t, htK⟩ := fun h => hne (congrArg Fin.val h).symm
          simp only [Lmat, Matrix.of_apply, ite_eq_right hlt, ite_eq_right hfin_ne, zero_mul]
      rw [hrest, fwdSub_spec L u0 s.val, hu0_fin s]
    intro s
    have hinv := congrArg (Lmat⁻¹ *ᵥ ·) hLmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Lmat hLunit, Matrix.one_mulVec] at hinv
    exact (congrFun hinv s).symm
  have hnorm_z0 : ∑ c : Fin k, dualVecOfU R a K haK u0 c ^ 2 =
      ∑ s : Fin K, (∑ r : Fin K, M s r * (uZ r : ℝ)) ^ 2 := by
    rw [dualVecOfU_normSq haK hdet u0]
    rw [← Fin.sum_univ_eq_sum_range (n := K)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hrow : ∑ r : Fin K, M s r * (uZ r : ℝ) =
        (Real.sqrt (gsSq (rowToCol R) (a + s.val)))⁻¹ * fwdSub L u0 s.val := by
      have : ∑ r : Fin K, M s r * (uZ r : ℝ) = (M *ᵥ fun r => (uZ r : ℝ)) s := rfl
      rw [this, show M *ᵥ (fun r => (uZ r : ℝ)) = Dinv *ᵥ (Lmat⁻¹ *ᵥ fun r => (uZ r : ℝ)) by
        simp only [M, Matrix.mulVec_mulVec]]
      simp only [Dinv, Matrix.mulVec_diagonal, hmul_eq s]
    rw [hrow, mul_pow, inv_pow, Real.sq_sqrt (hgs_pos s).le]; ring
  have hdet_rpow : |M.det| ^ ((2 : ℝ) / (K : ℝ)) =
      (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / (K : ℝ)) := by
    rw [abs_of_pos hM_det_pos, hM_det]
    have hprod_sqrt : (∏ s : Fin K, (Real.sqrt (gsSq (rowToCol R) (a + s.val)))⁻¹) ^ 2 =
        (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j))⁻¹ := by
      rw [← Finset.prod_pow, ← Fin.prod_univ_eq_prod_range, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun s _ => by rw [inv_pow, Real.sq_sqrt (hgs_pos s).le]
    have hnn : 0 ≤ ∏ s : Fin K, (Real.sqrt (gsSq (rowToCol R) (a + s.val)))⁻¹ :=
      Finset.prod_nonneg fun s _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [← hprod_sqrt, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
    congr 1; push_cast; ring
  have hz0_bound : ∑ c : Fin k, dualVecOfU R a K haK u0 c ^ 2 <
      H ^ 2 * (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / (K : ℝ)) := by
    rw [hnorm_z0, ← hdet_rpow]; exact huZ_lt
  by_cases hle : ∑ c : Fin k, dualVecOfU R a K haK u0 c ^ 2 ≤
      1 / gsSq (rowToCol R) (a + (K - 1))
  · have hz0_nz : ∃ t < K, z0 t ≠ 0 := by
      by_contra h0; push Not at h0; apply huZ_ne; funext r
      have := h0 (K - 1 - r.val) (by omega)
      simpa [z0, show K - 1 - r.val < K by omega, show K - 1 - (K - 1 - r.val) = r.val by omega] using this
    exact ⟨z0, hz0_nz, hle, hz0_bound.le⟩
  · let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    let ue : Nat → ℝ := fun r => (e0 (K - 1 - r) : ℝ)
    have hfwd_zero : ∀ s < K - 1, fwdSub L ue s = 0 := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        intro hsK
        rw [fwdSub]
        have hue0 : ue s = 0 := by simp [ue, e0, show K - 1 - s ≠ 0 by omega]
        rw [hue0, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := Finset.mem_range.mp j.property
        rw [ih j.val hj (by omega), mul_zero]
    have hfwd_last : fwdSub L ue (K - 1) = 1 := by
      rw [fwdSub]
      have hue1 : ue (K - 1) = 1 := by simp [ue, e0]
      have hsum0 : ∑ j ∈ (Finset.range (K - 1)).attach, L (K - 1) j.val * fwdSub L ue j.val = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hfwd_zero j.val (Finset.mem_range.mp j.property), mul_zero]
      rw [hue1, hsum0, sub_zero]
    have he0_norm : ∑ c : Fin k, dualVecOfU R a K haK ue c ^ 2 =
        1 / gsSq (rowToCol R) (a + (K - 1)) := by
      rw [dualVecOfU_normSq haK hdet ue]
      rw [Finset.sum_eq_single (K - 1)]
      · rw [hfwd_last, one_pow]
      · intro s hs hne
        have hsK := Finset.mem_range.mp hs
        rw [hfwd_zero s (by omega), zero_pow (by decide), zero_div]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    exact ⟨e0, ⟨0, hK, by simp [e0]⟩, he0_norm.le, by linarith⟩

/-- **Dual `dim-46` Cohn-Elkies Existence:** On any nonsingular block `[a, a+46)`, there exists a
nonzero integer vector `z` (for reversed dual enumeration, so `u r = z (45 - r)`) satisfying BOTH:
1. `‖dualVecOfU R a 46 u‖^2 ≤ 1 / gsSq (rowToCol R) (a + 45)`, and
2. `‖dualVecOfU R a 46 u‖^2 ≤ h46CE^2 * (∏ j < 46, gsSq (rowToCol R) (a + j))⁻¹ ^ (1 / 46)`. -/
theorem exists_short_dual_cohnElkies46 {k a : Nat} {R : Fin k → Fin k → Int}
    (haK : a + DBKZ_K ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ z : Nat → Int,
      (∃ t < DBKZ_K, z t ≠ 0) ∧
      ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun r => (z (DBKZ_K - 1 - r) : ℝ)) c ^ 2 ≤
        1 / gsSq (rowToCol R) (a + (DBKZ_K - 1)) ∧
      ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun r => (z (DBKZ_K - 1 - r) : ℝ)) c ^ 2 ≤
        h46CE ^ 2 * (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / (DBKZ_K : ℝ)) :=
  exists_short_dual_cohnElkies (K := DBKZ_K) (by decide) CohnElkies.cohnElkiesWitness_dim46_tight
    h46CE_gt haK hdet

-- =====================================================================
-- 4. Universal Relative-Error `fpRho` Bridges (Primal & Dual)
-- =====================================================================

/-- Helper: for any nonzero `x` on `[0, q)`, `fpProjQForm R a q haq x ≥ m_gs`. -/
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
    intro t ht1 ht2
    by_contra hne
    have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hne⟩
    have := Finset.le_max' S t hmem
    omega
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

/-- Helper: for any nonzero `z` on `[0, 16)`, `gsSq (a + 15) * ‖dualVecOfU (rev z)‖^2 ≥ 1 / alpha^15`. -/
theorem dualNormSq_scaled_ge_of_nonzero {k a : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {P : Nat} {alpha : ℚ}
    (haK : a + DBKZ_K ≤ k) (inv : FPCholeskyInv R MU D k P alpha)
    {z : Nat → Int} (hnz : ∃ t < DBKZ_K, z t ≠ 0) :
    1 / (alpha : ℝ) ^ (DBKZ_K - 1) ≤
      gsSq (rowToCol R) (a + (DBKZ_K - 1)) *
        ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun r => (z (DBKZ_K - 1 - r) : ℝ)) c ^ 2 := by
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < DBKZ_K ∧ j < DBKZ_K then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let u : Nat → ℝ := fun r => (z (DBKZ_K - 1 - r) : ℝ)
  let S := (Finset.range DBKZ_K).filter (fun r => z (DBKZ_K - 1 - r) ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, htnz⟩ := hnz
    exact ⟨DBKZ_K - 1 - t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by rwa [show DBKZ_K - 1 - (DBKZ_K - 1 - t) = t by omega]⟩⟩
  set r0 := S.min' hSne
  have hr0_mem : r0 ∈ S := Finset.min'_mem S hSne
  have hr0_K : r0 < DBKZ_K := Finset.mem_range.mp (Finset.mem_filter.mp hr0_mem).1
  have hr0_nz : z (DBKZ_K - 1 - r0) ≠ 0 := (Finset.mem_filter.mp hr0_mem).2
  have hlo_zero : ∀ j < r0, fwdSub L u j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      rw [fwdSub]
      have huj : u j = 0 := by
        have hnot : j ∉ S := fun hm => by have := Finset.min'_le S j hm; omega
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_not] at hnot
        simp [u, hnot (by omega)]
      rw [huj, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hl := Finset.mem_range.mp l.property
      rw [ih l.val hl (by omega), mul_zero]
  have hr0_fwd : fwdSub L u r0 = u r0 := by
    rw [fwdSub]
    have hsum0 : ∑ j ∈ (Finset.range r0).attach, L r0 j.val * fwdSub L u j.val = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hlo_zero j.val (Finset.mem_range.mp j.property), mul_zero]
    rw [hsum0, sub_zero]
  have hgs_pos : ∀ s < DBKZ_K, 0 < gsSq (rowToCol R) (a + s) := fun s hs => by
    rw [gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)]
    exact_mod_cast (bStar_props R inv.hdet (a + s) (by omega)).2.1
  rw [dualVecOfU_normSq haK inv.hdet u, Finset.mul_sum]
  have hsingle := Finset.single_le_sum (s := Finset.range DBKZ_K)
    (f := fun s => gsSq (rowToCol R) (a + (DBKZ_K - 1)) * (fwdSub L u s ^ 2 / gsSq (rowToCol R) (a + s)))
    (fun s hs => by
      have hsK := Finset.mem_range.mp hs
      exact mul_nonneg (hgs_pos (DBKZ_K - 1) (by decide)).le (div_nonneg (sq_nonneg _) (hgs_pos s hsK).le))
    (Finset.mem_range.mpr hr0_K)
  have hu2 : (1 : ℝ) ≤ u r0 ^ 2 := by
    have : (1 : Int) ≤ z (DBKZ_K - 1 - r0) ^ 2 := by rcases lt_or_gt_of_ne hr0_nz with h | h <;> nlinarith
    dsimp only [u]; exact_mod_cast this
  have hrat : gsSq (rowToCol R) (a + r0) ≤ (alpha : ℝ) ^ (DBKZ_K - 1) * gsSq (rowToCol R) (a + (DBKZ_K - 1)) := by
    rw [gsSq_rowToCol_eq_gsSqQ (j := a + r0) R inv.hdet (by omega),
        gsSq_rowToCol_eq_gsSqQ (j := a + (DBKZ_K - 1)) R inv.hdet (by omega)]
    have h1 := fp_gsSqQ_ratio inv (l := a + r0) (j := a + (DBKZ_K - 1)) (by omega) (by omega)
    have h2 : alpha ^ (a + (DBKZ_K - 1) - (a + r0)) ≤ alpha ^ (DBKZ_K - 1) :=
      pow_le_pow_right₀ inv.halpha_ge (by omega)
    have h3 : gsSqQ R (a + r0) (by omega) ≤ alpha ^ (DBKZ_K - 1) * gsSqQ R (a + (DBKZ_K - 1)) (by omega) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (bStar_props R inv.hdet (a + (DBKZ_K - 1)) (by omega)).2.1.le)
    exact_mod_cast h3
  have ha_pos : (0 : ℝ) < (alpha : ℝ) ^ (DBKZ_K - 1) := by
    have : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast inv.halpha_ge
    positivity
  have h1 : 1 / (alpha : ℝ) ^ (DBKZ_K - 1) ≤
      gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + r0) := by
    rw [div_le_div_iff₀ ha_pos (hgs_pos r0 hr0_K)]; linarith
  have h2 : gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + r0) ≤
      gsSq (rowToCol R) (a + (DBKZ_K - 1)) * (fwdSub L u r0 ^ 2 / gsSq (rowToCol R) (a + r0)) := by
    rw [hr0_fwd, ← mul_div_assoc, mul_div_right_comm]
    exact le_mul_of_one_le_right (div_nonneg (hgs_pos (DBKZ_K - 1) (by decide)).le (hgs_pos r0 hr0_K).le) hu2
  exact (h1.trans h2).trans hsingle

/-- **Universal Primal Relative-Error Bound (`dim-64..dim-1024`).** -/
theorem primal_fpRho_rel_bounds {k a q : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha M_gs m_gs : ℚ} {η : ℝ}
    (haq : a + q ≤ k) (hqK : q ≤ DBKZ_K)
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
             (DBKZ_K : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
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
  have hrat_pos : 0 < rat := div_pos hM_R hm_R
  let term : Nat → ℝ := fun r =>
    (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) / (P2I : ℝ) -
      if hr : r < q then
        (gsSqQ R (a + r) (by omega) : ℝ) *
          ((x r : ℝ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (x t : ℝ) * (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ) else 0) ^ 2
      else 0
  have hrho_diff : (fpRho P MU D a q x : ℝ) / (P2I : ℝ) - Q = ∑ r ∈ Finset.range q, term r := by
    unfold fpRho fpTailRho Q fpProjQForm
    rw [Nat.Ico_zero_eq_range]
    push_cast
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
    dsimp only [term]
    simp only [dif_pos hr]
    set gsr : ℝ := (gsSqQ R (a + r) (by omega) : ℝ)
    set Dr : ℝ := (D (a + r) : ℝ) / (P2I : ℝ)
    set u_fp : ℝ := (x r : ℝ) + (fpSj MU a r q x : ℝ) / (P2I : ℝ)
    set u_ex : ℝ := (x r : ℝ) + ∑ t ∈ Finset.Ico (r + 1) q,
      if ht : t < q then (x t : ℝ) * (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ) else 0
    have hgsr_pos : 0 < gsr := by dsimp only [gsr]; exact_mod_cast (bStar_props R inv.hdet (a + r) (by omega)).2.1
    have hgsr_leM : gsr ≤ (M_gs : ℝ) := by dsimp only [gsr]; exact_mod_cast hM_gs (a + r) (by omega)
    have hD_posI : 0 < D (a + r) := (fp_D_pos inv (by omega)).2
    have hD_err : |Dr - gsr| ≤ eps8 * gsr := by
      have h1 := inv.hD_err (a + r) (by omega)
      rw [hP_castQ] at h1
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
        dsimp only [u_fp, u_ex, fpSj]
        push_cast; rw [Finset.sum_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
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
            have hmu := inv.hMU_err (a + t) (a + r) (by omega) (by omega)
            rw [hP_castQ] at hmu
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
            have hle1 : ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)| ≤ ∑ t ∈ Finset.range q, |(x t : ℝ)| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
            have hle2 : ∑ t ∈ Finset.range q, |(x t : ℝ)| ≤ (X_sum : ℝ) := by exact_mod_cast hsumX
            exact hle1.trans hle2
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
      have hsq : (Real.sqrt gsr * |u_ex|) ^ 2 = gsr * u_ex ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hgsr_pos.le, sq_abs]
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
      have hq := hfpT.1; rw [hP_castQ] at hq
      dsimp only [u_fp, Dr]; exact_mod_cast hq
    have hfpT_hi : (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) / (P2I : ℝ) ≤ u_fp ^ 2 * Dr := by
      have hq := hfpT.2; rw [hP_castQ] at hq
      dsimp only [u_fp, Dr]; exact_mod_cast hq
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
        calc |Dr - gsr| * u_ex ^ 2 ≤ (eps8 * gsr) * u_ex ^ 2 :=
              mul_le_mul_of_nonneg_right hD_err (sq_nonneg _)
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
    rw [abs_le]
    have hm_abs := abs_le.mp hmid
    constructor <;> linarith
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
      _ ≤ Q * ((DBKZ_K : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
            (1 + eps8) * rat * du ^ 2 + (2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hqK) (by positivity)) hQ_pos.le
      _ ≤ Q * η := mul_le_mul_of_nonneg_left hprec hQ_pos.le
  have hba := abs_le.mp habs_all
  constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- **Universal Dual Relative-Error Bound (`dim-64..dim-1024`).** -/
theorem dual_fpRho_rel_bounds {k a : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha M_gs m_gs : ℚ} {η : ℝ}
    (haK : a + DBKZ_K ≤ k)
    (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hM_gs : ∀ r (hr : r < k), gsSqQ R r hr ≤ M_gs)
    (hm_gs : ∀ r (hr : r < k), m_gs ≤ gsSqQ R r hr)
    (hm_pos : 0 < m_gs)
    {z : Nat → Int} (hnz : ∃ t < DBKZ_K, z t ≠ 0)
    (hprec : let eps8 : ℝ := (8 : ℝ) ^ k / (2 : ℝ) ^ FP_P
             let rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
             let C_d : ℝ := (30000000000000000 : ℝ) * eps8
             (DBKZ_K : ℝ) * (4 * eps8 + 2 / (2 : ℝ) ^ FP_P +
               2 * (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * Real.sqrt rat * C_d +
               (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * rat * C_d ^ 2 +
               (3765000 : ℝ) * (2 * rat + 2) / (2 : ℝ) ^ FP_P) ≤ η) :
    let Q_d : ℝ := gsSq (rowToCol R) (a + (DBKZ_K - 1)) *
      ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun r => (z (DBKZ_K - 1 - r) : ℝ)) c ^ 2
    (1 - η) * Q_d ≤ (fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z : ℝ) / (2 : ℝ) ^ FP_P ∧
    (fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + η) * Q_d := by
  intro Q_d
  have hK46 : DBKZ_K = 46 := rfl
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide : (0 : Int) < 2) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ FP_P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have h2P_Q : (0 : ℚ) < (P2I : ℚ) := Int.cast_pos.mpr h2pI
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
  have hfpDualD_def : ∀ r, fpDualD D a r = (D (a + (DBKZ_K - 1)) * P2I) / D (a + (DBKZ_K - 1 - r)) := fun r => by
    unfold fpDualD; rw [← hP2I_eq]
  have hfpT_all : ∀ r, 0 < fpDualD D a r →
      (((z r : ℝ) + (fpSj (fpDualMU MU a) 0 r DBKZ_K z : ℝ) / (P2I : ℝ)) ^ 2 *
          ((fpDualD D a r : ℝ) / (P2I : ℝ)) -
        ((fpDualD D a r : ℝ) / (P2I : ℝ) + 1) / (P2I : ℝ) <
        (fpTerm FP_P (fpDualD D a r) (fpSj (fpDualMU MU a) 0 r DBKZ_K z) (z r) : ℝ) / (P2I : ℝ)) ∧
      ((fpTerm FP_P (fpDualD D a r) (fpSj (fpDualMU MU a) 0 r DBKZ_K z) (z r) : ℝ) / (P2I : ℝ) ≤
        ((z r : ℝ) + (fpSj (fpDualMU MU a) 0 r DBKZ_K z : ℝ) / (P2I : ℝ)) ^ 2 *
          ((fpDualD D a r : ℝ) / (P2I : ℝ))) := by
    intro r hpos
    have hfpT := fpTerm_div_bounds (P := FP_P) (D_r := fpDualD D a r)
      (sj := fpSj (fpDualMU MU a) 0 r DBKZ_K z) (xr := z r) hpos
    constructor
    · have hq := hfpT.1; rw [hP_castQ] at hq; exact_mod_cast hq
    · have hq := hfpT.2; rw [hP_castQ] at hq; exact_mod_cast hq
  have hm_R : (0 : ℝ) < (m_gs : ℝ) := by exact_mod_cast hm_pos
  have hM_ge_m : m_gs ≤ M_gs := (hm_gs a (by omega)).trans (hM_gs a (by omega))
  have hM_R : (0 : ℝ) < (M_gs : ℝ) := lt_of_lt_of_le hm_R (by exact_mod_cast hM_ge_m)
  set eps8 : ℝ := (8 : ℝ) ^ k / (P2I : ℝ)
  set rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
  set C_d : ℝ := (30000000000000000 : ℝ) * eps8
  have heps_nn : 0 ≤ eps8 := by positivity
  have heps_le : eps8 ≤ 1 / 10000 := by
    have h1 : (8 : ℝ) ^ k * 10000 ≤ (P2I : ℝ) := by exact_mod_cast hP_bigQ
    dsimp only [eps8]; rw [div_le_div_iff₀ h2P_pos (by norm_num)]; linarith
  have h1_le_eps : 1 / (P2I : ℝ) ≤ eps8 := by
    have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    exact div_le_div_of_nonneg_right h8 h2P_pos.le
  have hrat_pos : 0 < rat := div_pos hM_R hm_R
  have h75_45Q : (7 / 5 : ℚ) ^ 45 ≤ 3765000 := by
    have h15 : (7 / 5 : ℚ) ^ 15 ≤ 1555681 / 10000 := by norm_num
    rw [show (45 : Nat) = 15 * 3 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h15 3).trans (by norm_num)
  have h75_45R : (7 / 5 : ℝ) ^ 45 ≤ 3765000 := by
    have h15 : (7 / 5 : ℝ) ^ 15 ≤ 1555681 / 10000 := by norm_num
    rw [show (45 : Nat) = 15 * 3 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h15 3).trans (by norm_num)
  have hQ_ge : 1 / (3765000 : ℝ) ≤ Q_d := by
    have h1 := dualNormSq_scaled_ge_of_nonzero haK inv hnz
    have ha_le : (alpha : ℝ) ≤ 7 / 5 := by
      have h : (alpha : ℝ) ≤ ((7 / 5 : ℚ) : ℝ) := Rat.cast_le.mpr inv.halpha_le
      push_cast at h; exact h
    have ha_pos : (0 : ℝ) < (alpha : ℝ) := by
      have h1 : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast inv.halpha_ge
      linarith
    have ha45 : (alpha : ℝ) ^ (DBKZ_K - 1) ≤ (3765000 : ℝ) := by
      calc (alpha : ℝ) ^ (DBKZ_K - 1) ≤ (7 / 5 : ℝ) ^ 45 := by
            rw [hK46]; exact pow_le_pow_left₀ ha_pos.le ha_le 45
        _ ≤ 3765000 := h75_45R
    exact (div_le_div_of_nonneg_left zero_le_one (pow_pos ha_pos _) ha45).trans h1
  have hQ_pos : 0 < Q_d := lt_of_lt_of_le (by norm_num) hQ_ge
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < DBKZ_K ∧ j < DBKZ_K then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let Lhat : Nat → Nat → ℝ := fun i j => (fpDualLInv MU a i j : ℝ) / (P2I : ℝ)
  let u : Nat → ℝ := fun r => (z (DBKZ_K - 1 - r) : ℝ)
  let w := fwdSub L u
  have hgs_pos : ∀ s < DBKZ_K, 0 < gsSq (rowToCol R) (a + s) := fun s hs => by
    rw [gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)]
    exact_mod_cast (bStar_props R inv.hdet (a + s) (by omega)).2.1
  have hQ_eq : Q_d = ∑ r ∈ Finset.range DBKZ_K,
      (gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + (DBKZ_K - 1 - r))) *
        w (DBKZ_K - 1 - r) ^ 2 := by
    dsimp only [Q_d]
    rw [dualVecOfU_normSq haK inv.hdet u, Finset.mul_sum]
    have hrev := Finset.sum_range_reflect
      (fun s => gsSq (rowToCol R) (a + (DBKZ_K - 1)) * (w s ^ 2 / gsSq (rowToCol R) (a + s))) DBKZ_K
    rw [← hrev]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hMU_55 : ∀ i < DBKZ_K, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (11 / 20 : ℝ) * (P2I : ℝ) := by
    intro i hi j hj
    have h1 := inv.hmu (a + i) (a + j) (by omega) (by omega)
    have h2 := hMU_errQ (a + i) (a + j) (by omega) (by omega)
    have h8 : (8 : ℚ) ^ (a + j) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 4 * ((8 : ℚ) ^ (a + j) / (P2I : ℚ)) ≤ 4 / 10000 := by
      have hstep : (8 : ℚ) ^ (a + j) / (P2I : ℚ) ≤ 1 / 10000 := by
        rw [div_le_div_iff₀ h2P_Q (by norm_num)]; linarith
      linarith
    have h4 : |(MU (a + i) (a + j) : ℚ) / (P2I : ℚ)| ≤ 11 / 20 := by
      have ht := abs_sub_abs_le_abs_sub ((MU (a + i) (a + j) : ℚ) / (P2I : ℚ))
        (gsMuQ R (a + i) (a + j) (by omega) (by omega))
      linarith
    have h5 : |(MU (a + i) (a + j) : ℝ)| / (P2I : ℝ) ≤ 11 / 20 := by
      have h4R := Rat.cast_le (K := ℝ).mpr h4
      push_cast at h4R
      rwa [abs_div, abs_of_pos h2P_pos] at h4R
    exact (div_le_iff₀ h2P_pos).mp h5
  have hPK : (20 * DBKZ_K : ℝ) ≤ (P2I : ℝ) := by
    have h1 : (8 : ℝ) ^ k * 10000 ≤ (P2I : ℝ) := by exact_mod_cast hP_bigQ
    have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [hK46]; norm_num at *; linarith
  have hLhat_abs : ∀ i < DBKZ_K, ∀ j < i,
      (|fpDualLInv MU a i j| : ℝ) ≤ ((8 / 5 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) := by
    have h := fpDualLInv_abs_le (MU := MU) (a := a)
      (by intro i hi j hj; rw [hP_castR]; exact hMU_55 i hi j hj)
      (by rw [hP_castR]; exact hPK)
    intro i hi j hj; have := h i hi j hj; rwa [hP_castR] at this
  have hres_all : ∀ i < DBKZ_K, ∀ l < i,
      |Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
        ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ))| ≤
        (DBKZ_K : ℝ) / (P2I : ℝ) := by
    intro i hi l hl
    have h := fpDualLInv_residual (MU := MU) (a := a) hi hl
    rw [hP_castR] at h; exact h
  clear hP2I_eq hP_castR hP_castQ
  have hDelta : ∀ i < DBKZ_K, ∀ l < i,
      |Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l| ≤ (300000000000 : ℝ) * eps8 := by
    intro i hi l hl
    have hres := hres_all i hi l hl
    have hmu_err : ∀ t, l < t → t ≤ i →
        |(MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l| ≤ 4 * eps8 := fun t ht1 ht2 => by
      simp only [L, dif_pos (show t < DBKZ_K ∧ l < DBKZ_K by omega)]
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
    have h85_45 : (8 / 5 : ℝ) ^ 45 - 1 ≤ 1600000000 := by
      have h15 : (8 / 5 : ℝ) ^ 15 ≤ 1153 := by norm_num
      have h45 : (8 / 5 : ℝ) ^ 45 ≤ 1153 ^ 3 := by
        rw [show (45 : Nat) = 15 * 3 by decide, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h15 3
      linarith [show (1153 : ℝ) ^ 3 ≤ 1600000000 by norm_num]
    have hsum_err : |∑ t ∈ Finset.Ico (l + 1) i,
          Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l)| ≤
        (46 : ℝ) * (1600000000 : ℝ) * (4 * eps8) := by
      calc |∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l)|
          ≤ ∑ t ∈ Finset.Ico (l + 1) i, |Lhat i t| * |(MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun t _ => abs_mul _ _
        _ ≤ ∑ _t ∈ Finset.Ico (l + 1) i, (1600000000 : ℝ) * (4 * eps8) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hmem := Finset.mem_Ico.mp ht
            have hL1 : |Lhat i t| ≤ 1600000000 := by
              dsimp only [Lhat]
              rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos]
              have hb := hLhat_abs i hi t hmem.2
              have hp : (8 / 5 : ℝ) ^ (i - t) ≤ (8 / 5 : ℝ) ^ 45 :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              calc |(fpDualLInv MU a i t : ℝ)| ≤ ((8 / 5 : ℝ) ^ (i - t) - 1) * (P2I : ℝ) := hb
                _ ≤ 1600000000 * (P2I : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hp, h85_45]) h2P_pos.le
            exact mul_le_mul hL1 (hmu_err t hmem.1 hmem.2.le) (abs_nonneg _) (by norm_num)
        _ = ((Finset.Ico (l + 1) i).card : ℝ) * ((1600000000 : ℝ) * (4 * eps8)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (46 : ℝ) * (1600000000 : ℝ) * (4 * eps8) := by
            have hc : ((Finset.Ico (l + 1) i).card : ℝ) ≤ 46 := by
              rw [Nat.card_Ico]; exact_mod_cast (by omega : i - (l + 1) ≤ 46)
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    have htri1 := abs_sub (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)) -
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l))
        (∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l))
    have htri2 := abs_sub (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)))
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l)
    have hK_eps : (DBKZ_K : ℝ) / (P2I : ℝ) ≤ 46 * eps8 := by
      rw [hK46]
      calc ((46 : Nat) : ℝ) / (P2I : ℝ) = 46 * (1 / (P2I : ℝ)) := by push_cast; ring
        _ ≤ 46 * eps8 := mul_le_mul_of_nonneg_left h1_le_eps (by norm_num)
    have hm_il := hmu_err i hl le_rfl
    linarith
  have hw_le : ∀ l < DBKZ_K, |w l| ≤ 1941 * Real.sqrt Q_d := by
    intro l hl
    have hterm_le : (gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + l)) * w l ^ 2 ≤ Q_d := by
      rw [hQ_eq]
      have h := Finset.single_le_sum (s := Finset.range DBKZ_K)
        (f := fun r => (gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + (DBKZ_K - 1 - r))) *
          w (DBKZ_K - 1 - r) ^ 2)
        (fun r hr => mul_nonneg (div_nonneg (hgs_pos (DBKZ_K - 1) (by decide)).le
          (hgs_pos (DBKZ_K - 1 - r) (by omega)).le) (sq_nonneg _))
        (Finset.mem_range.mpr (show DBKZ_K - 1 - l < DBKZ_K by omega))
      simpa only [show DBKZ_K - 1 - (DBKZ_K - 1 - l) = l by omega] using h
    have hrat_l : gsSq (rowToCol R) (a + l) ≤ (3767481 : ℝ) * gsSq (rowToCol R) (a + (DBKZ_K - 1)) := by
      rw [gsSq_rowToCol_eq_gsSqQ (j := a + l) R inv.hdet (by omega),
          gsSq_rowToCol_eq_gsSqQ (j := a + (DBKZ_K - 1)) R inv.hdet (by omega)]
      have h1 := fp_gsSqQ_ratio inv (l := a + l) (j := a + (DBKZ_K - 1)) (by omega) (by omega)
      have ha45 : alpha ^ (a + (DBKZ_K - 1) - (a + l)) ≤ (7 / 5 : ℚ) ^ 45 :=
        (pow_le_pow_right₀ inv.halpha_ge (by omega)).trans (pow_le_pow_left₀ (by linarith [inv.halpha_ge]) inv.halpha_le 45)
      have hnum : (7 / 5 : ℚ) ^ 45 ≤ 3767481 := h75_45Q.trans (by norm_num)
      have h2 := h1.trans (mul_le_mul_of_nonneg_right (ha45.trans hnum)
        (bStar_props R inv.hdet (a + (DBKZ_K - 1)) (by omega)).2.1.le)
      exact_mod_cast h2
    have hw_sq : w l ^ 2 ≤ 3767481 * Q_d := by
      have hterm' : gsSq (rowToCol R) (a + (DBKZ_K - 1)) * w l ^ 2 ≤ Q_d * gsSq (rowToCol R) (a + l) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (hgs_pos l hl)] at hterm_le
        exact hterm_le
      have hstep : gsSq (rowToCol R) (a + (DBKZ_K - 1)) * w l ^ 2 ≤
          gsSq (rowToCol R) (a + (DBKZ_K - 1)) * (3767481 * Q_d) := by
        calc gsSq (rowToCol R) (a + (DBKZ_K - 1)) * w l ^ 2
            ≤ Q_d * gsSq (rowToCol R) (a + l) := hterm'
          _ ≤ Q_d * (3767481 * gsSq (rowToCol R) (a + (DBKZ_K - 1))) :=
              mul_le_mul_of_nonneg_left hrat_l hQ_pos.le
          _ = gsSq (rowToCol R) (a + (DBKZ_K - 1)) * (3767481 * Q_d) := by ring
      exact le_of_mul_le_mul_left hstep (hgs_pos (DBKZ_K - 1) (by decide))
    have hsq1941 : (1941 * Real.sqrt Q_d) ^ 2 = 3767481 * Q_d := by
      rw [mul_pow, Real.sq_sqrt hQ_pos.le]; ring
    nlinarith only [hw_sq, hsq1941, sq_abs (w l), sq_nonneg (1941 * Real.sqrt Q_d - |w l|), abs_nonneg (w l), Real.sqrt_nonneg Q_d]
  let dterm : Nat → ℝ := fun r =>
    (fpTerm FP_P (fpDualD D a r) (fpSj (fpDualMU MU a) 0 r DBKZ_K z) (z r) : ℝ) / (P2I : ℝ) -
      (gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + (DBKZ_K - 1 - r))) *
        w (DBKZ_K - 1 - r) ^ 2
  have hrho_diff : (fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z : ℝ) / (P2I : ℝ) - Q_d =
      ∑ r ∈ Finset.range DBKZ_K, dterm r := by
    rw [hQ_eq]; unfold fpRho fpTailRho
    rw [Nat.Ico_zero_eq_range]
    push_cast; rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by dsimp only [dterm]; simp only [Nat.zero_add]
  have hterm_bound : ∀ r ∈ Finset.range DBKZ_K,
      |dterm r| ≤
      Q_d * (4 * eps8 + 2 / (P2I : ℝ) +
        2 * (1 + 4 * eps8 + 2 / (P2I : ℝ)) * Real.sqrt rat * C_d +
        (1 + 4 * eps8 + 2 / (P2I : ℝ)) * rat * C_d ^ 2 +
        (3765000 : ℝ) * (2 * rat + 2) / (P2I : ℝ)) := by
    intro r hr_mem
    have hr : r < DBKZ_K := Finset.mem_range.mp hr_mem
    dsimp only [dterm]
    set i := DBKZ_K - 1 - r
    have hiK : i < DBKZ_K := by omega
    set gsr : ℝ := gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + i)
    set Dr : ℝ := (fpDualD D a r : ℝ) / (P2I : ℝ)
    set u_fp : ℝ := (z r : ℝ) + (fpSj (fpDualMU MU a) 0 r DBKZ_K z : ℝ) / (P2I : ℝ)
    have hgsr_pos : 0 < gsr := div_pos (hgs_pos (DBKZ_K - 1) (by decide)) (hgs_pos i hiK)
    have hgsr_le_rat : gsr ≤ rat := by
      dsimp only [gsr, rat]
      rw [gsSq_rowToCol_eq_gsSqQ (j := a + (DBKZ_K - 1)) R inv.hdet (by omega),
          gsSq_rowToCol_eq_gsSqQ (j := a + i) R inv.hdet (by omega)]
      have h1 : (gsSqQ R (a + (DBKZ_K - 1)) (by omega) : ℝ) ≤ (M_gs : ℝ) := by
        exact_mod_cast hM_gs (a + (DBKZ_K - 1)) (by omega)
      have h2 : (m_gs : ℝ) ≤ (gsSqQ R (a + i) (by omega) : ℝ) := by
        exact_mod_cast hm_gs (a + i) (by omega)
      exact div_le_div₀ hM_R.le h1 hm_R h2
    have hD_err : |Dr - gsr| ≤ (4 * eps8 + 2 / (P2I : ℝ)) * gsr ∧ 0 < fpDualD D a r := by
      have hDlast_pos := (fp_D_pos inv (by omega : a + (DBKZ_K - 1) < k)).2
      have hDi_pos := (fp_D_pos inv (by omega : a + i < k)).2
      have hDlast_R : (0 : ℝ) < (D (a + (DBKZ_K - 1)) : ℝ) := by exact_mod_cast hDlast_pos
      have hDi_R : (0 : ℝ) < (D (a + i) : ℝ) := by exact_mod_cast hDi_pos
      have herr_last : |(D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ) - gsSq (rowToCol R) (a + (DBKZ_K - 1))| ≤
          eps8 * gsSq (rowToCol R) (a + (DBKZ_K - 1)) := by
        rw [gsSq_rowToCol_eq_gsSqQ (j := a + (DBKZ_K - 1)) R inv.hdet (by omega)]
        have h1 := hD_errQ (a + (DBKZ_K - 1)) (by omega)
        have h8 : (8 : ℚ) ^ (a + (DBKZ_K - 1)) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp only [eps8]
        exact_mod_cast h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h8 h2P_Q.le)
          (bStar_props R inv.hdet (a + (DBKZ_K - 1)) (by omega)).2.1.le)
      have herr_i : |(D (a + i) : ℝ) / (P2I : ℝ) - gsSq (rowToCol R) (a + i)| ≤
          eps8 * gsSq (rowToCol R) (a + i) := by
        rw [gsSq_rowToCol_eq_gsSqQ (j := a + i) R inv.hdet (by omega)]
        have h1 := hD_errQ (a + i) (by omega)
        have h8 : (8 : ℚ) ^ (a + i) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp only [eps8]
        exact_mod_cast h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h8 h2P_Q.le)
          (bStar_props R inv.hdet (a + i) (by omega)).2.1.le)
      have hgsr_ge : 1 / (3765000 : ℝ) ≤ gsr := by
        dsimp only [gsr]
        rw [gsSq_rowToCol_eq_gsSqQ (j := a + (DBKZ_K - 1)) R inv.hdet (by omega),
            gsSq_rowToCol_eq_gsSqQ (j := a + i) R inv.hdet (by omega)]
        have h1 := fp_gsSqQ_ratio inv (l := a + i) (j := a + (DBKZ_K - 1)) (by omega) (by omega)
        have ha45 : alpha ^ (a + (DBKZ_K - 1) - (a + i)) ≤ (7 / 5 : ℚ) ^ 45 :=
          (pow_le_pow_right₀ inv.halpha_ge (by omega)).trans (pow_le_pow_left₀ (by linarith [inv.halpha_ge]) inv.halpha_le 45)
        have h2 : (gsSqQ R (a + i) (by omega) : ℝ) ≤ 3765000 * (gsSqQ R (a + (DBKZ_K - 1)) (by omega) : ℝ) := by
          exact_mod_cast h1.trans (mul_le_mul_of_nonneg_right (ha45.trans h75_45Q)
            (bStar_props R inv.hdet (a + (DBKZ_K - 1)) (by omega)).2.1.le)
        rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast (bStar_props R inv.hdet (a + i) (by omega)).2.1)]
        linarith
      have hdm := Int.mul_ediv_add_emod (D (a + (DBKZ_K - 1)) * P2I) (D (a + i))
      have hrm0 := Int.emod_nonneg (D (a + (DBKZ_K - 1)) * P2I) hDi_pos.ne'
      have hrm1 := Int.emod_lt_of_pos (D (a + (DBKZ_K - 1)) * P2I) hDi_pos
      have hdiv_le : Dr ≤ (D (a + (DBKZ_K - 1)) : ℝ) / (D (a + i) : ℝ) := by
        have hI : fpDualD D a r * D (a + i) ≤ D (a + (DBKZ_K - 1)) * P2I := by
          rw [hfpDualD_def r]; linarith
        have hR : (fpDualD D a r : ℝ) * (D (a + i) : ℝ) ≤ (D (a + (DBKZ_K - 1)) : ℝ) * (P2I : ℝ) := by
          exact_mod_cast hI
        dsimp only [Dr]; rw [div_le_div_iff₀ h2P_pos hDi_R]; linarith
      have hdiv_gt : (D (a + (DBKZ_K - 1)) : ℝ) / (D (a + i) : ℝ) - 1 / (P2I : ℝ) < Dr := by
        have hI : D (a + (DBKZ_K - 1)) * P2I < (fpDualD D a r + 1) * D (a + i) := by
          rw [hfpDualD_def r, add_mul, one_mul, mul_comm ((D (a + (DBKZ_K - 1)) * P2I) / D (a + i))]
          linarith
        have hR : (D (a + (DBKZ_K - 1)) : ℝ) * (P2I : ℝ) < ((fpDualD D a r : ℝ) + 1) * (D (a + i) : ℝ) := by
          exact_mod_cast hI
        dsimp only [Dr]; rw [sub_lt_iff_lt_add, ← add_div, div_lt_div_iff₀ hDi_R h2P_pos]; linarith
      have hrat_D3 : |(D (a + (DBKZ_K - 1)) : ℝ) / (D (a + i) : ℝ) - gsr| ≤ 3 * eps8 * gsr := by
        have hEq : (D (a + (DBKZ_K - 1)) : ℝ) / (D (a + i) : ℝ) =
            ((D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ)) / ((D (a + i) : ℝ) / (P2I : ℝ)) := by
          field_simp [h2P_pos.ne']
        rw [hEq]
        have hlo_i : (1 - eps8) * gsSq (rowToCol R) (a + i) ≤ (D (a + i) : ℝ) / (P2I : ℝ) := by
          linarith [(abs_le.mp herr_i).1]
        have hhi_i : (D (a + i) : ℝ) / (P2I : ℝ) ≤ (1 + eps8) * gsSq (rowToCol R) (a + i) := by
          linarith [(abs_le.mp herr_i).2]
        have hlo_l : (1 - eps8) * gsSq (rowToCol R) (a + (DBKZ_K - 1)) ≤ (D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ) := by
          linarith [(abs_le.mp herr_last).1]
        have hhi_l : (D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ) ≤ (1 + eps8) * gsSq (rowToCol R) (a + (DBKZ_K - 1)) := by
          linarith [(abs_le.mp herr_last).2]
        have hdi_div_pos : 0 < (D (a + i) : ℝ) / (P2I : ℝ) := div_pos hDi_R h2P_pos
        rw [abs_le]; constructor
        · have h1 : ((1 - eps8) / (1 + eps8)) * gsr ≤
              ((D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ)) / ((D (a + i) : ℝ) / (P2I : ℝ)) := by
            dsimp only [gsr]
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith only [heps_nn]) (hgs_pos i hiK)) hdi_div_pos]
            exact mul_le_mul hlo_l hhi_i hdi_div_pos.le (div_nonneg hDlast_R.le h2P_pos.le)
          have h2 : 1 - 3 * eps8 ≤ (1 - eps8) / (1 + eps8) := by
            rw [le_div_iff₀ (by linarith only [heps_nn])]; nlinarith only [heps_nn, heps_le]
          have h3 := mul_le_mul_of_nonneg_right h2 hgsr_pos.le
          linarith only [h1, h3]
        · have h1 : ((D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ)) / ((D (a + i) : ℝ) / (P2I : ℝ)) ≤
              ((1 + eps8) / (1 - eps8)) * gsr := by
            dsimp only [gsr]
            rw [div_mul_div_comm, div_le_div_iff₀ hdi_div_pos (mul_pos (by linarith only [heps_le]) (hgs_pos i hiK))]
            exact mul_le_mul hhi_l hlo_i
              (mul_nonneg (by linarith only [heps_le]) (hgs_pos i hiK).le)
              (mul_nonneg (by linarith only [heps_nn]) (hgs_pos (DBKZ_K - 1) (by decide)).le)
          have h2 : (1 + eps8) / (1 - eps8) ≤ 1 + 3 * eps8 := by
            rw [div_le_iff₀ (by linarith only [heps_le])]; nlinarith only [heps_nn, heps_le]
          have h3 := mul_le_mul_of_nonneg_right h2 hgsr_pos.le
          linarith only [h1, h3]
      have h1_le_eps_gsr : 1 / (P2I : ℝ) ≤ eps8 * gsr := by
        have h8k : (3765000 : ℝ) ≤ (8 : ℝ) ^ k := by
          calc (3765000 : ℝ) ≤ (8 : ℝ) ^ 8 := by norm_num
            _ ≤ (8 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (3765000 : ℝ) / (P2I : ℝ) ≤ eps8 := div_le_div_of_nonneg_right h8k h2P_pos.le
        calc 1 / (P2I : ℝ) = ((3765000 : ℝ) / (P2I : ℝ)) * (1 / (3765000 : ℝ)) := by ring
          _ ≤ eps8 * gsr := mul_le_mul h2 hgsr_ge (by norm_num) heps_nn
      have hDr_pos : 0 < Dr := by
        have hlo := (abs_le.mp hrat_D3).1
        have h4e : 4 * eps8 * gsr ≤ (4 / 10000 : ℝ) * gsr :=
          mul_le_mul_of_nonneg_right (by linarith only [heps_le]) hgsr_pos.le
        linarith only [hlo, hgsr_pos, h4e, h1_le_eps_gsr, hdiv_gt]
      constructor
      · rw [abs_le]; have hba := abs_le.mp hrat_D3
        have h2p_gsr : 0 ≤ (2 / (P2I : ℝ)) * gsr := mul_nonneg (div_nonneg (by norm_num) h2P_pos.le) hgsr_pos.le
        have heps_gsr : 0 ≤ eps8 * gsr := mul_nonneg heps_nn hgsr_pos.le
        constructor <;> linarith only [hba.1, hba.2, hdiv_le, hdiv_gt, h1_le_eps_gsr, h2p_gsr, heps_gsr]
      · have : (0 : ℝ) < (fpDualD D a r : ℝ) := (div_pos_iff_of_pos_right h2P_pos).mp hDr_pos
        exact_mod_cast this
    have hu_fp_eq : u_fp = u i + ∑ j ∈ Finset.range i, Lhat i j * u j := by
      dsimp only [u_fp, fpSj, fpDualMU, Lhat, u]
      have hzr : z r = z (DBKZ_K - 1 - i) := by congr 1; omega
      rw [hzr]; congr 1
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_bij (fun t _ => DBKZ_K - 1 - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
      · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_Ico] at ht1 ht2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨DBKZ_K - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        rw [Finset.mem_Ico] at ht
        simp only [Nat.zero_add, show DBKZ_K - 1 - (DBKZ_K - 1 - t) = t by omega,
          show DBKZ_K - 1 - r = i by omega]
        ring
    have hdu_diff : |u_fp - w i| ≤ C_d * Real.sqrt Q_d := by
      rw [hu_fp_eq, dual_perturbation_identity Lhat L u i]
      calc |∑ l ∈ Finset.range i,
              (Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l) * w l|
          ≤ ∑ l ∈ Finset.range i, |Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l| * |w l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun l _ => abs_mul _ _
        _ ≤ ∑ _l ∈ Finset.range i, ((300000000000 : ℝ) * eps8) * (1941 * Real.sqrt Q_d) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hli := Finset.mem_range.mp hl
            exact mul_le_mul (hDelta i hiK l hli) (hw_le l (by omega)) (abs_nonneg _) (by positivity)
        _ = (i : ℝ) * (((300000000000 : ℝ) * eps8) * (1941 * Real.sqrt Q_d)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ C_d * Real.sqrt Q_d := by
            have hi46 : (i : ℝ) ≤ 46 := by exact_mod_cast (by omega : i ≤ 46)
            calc (i : ℝ) * (((300000000000 : ℝ) * eps8) * (1941 * Real.sqrt Q_d))
                = ((i : ℝ) * 582300000000000) * (eps8 * Real.sqrt Q_d) := by ring
              _ ≤ (46 * 582300000000000) * (eps8 * Real.sqrt Q_d) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hi46]) (by positivity)
              _ ≤ (30000000000000000 : ℝ) * (eps8 * Real.sqrt Q_d) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = C_d * Real.sqrt Q_d := by dsimp only [C_d]; ring
    have hterm_le_Q : gsr * w i ^ 2 ≤ Q_d := by
      rw [hQ_eq]
      exact Finset.single_le_sum (s := Finset.range DBKZ_K)
        (f := fun s => (gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + (DBKZ_K - 1 - s))) *
          w (DBKZ_K - 1 - s) ^ 2)
        (fun s hs => mul_nonneg (div_nonneg (hgs_pos (DBKZ_K - 1) (by decide)).le
          (hgs_pos (DBKZ_K - 1 - s) (by omega)).le) (sq_nonneg _))
        hr_mem
    have hsqrt_wi : Real.sqrt gsr * |w i| ≤ Real.sqrt Q_d := by
      have hsq : (Real.sqrt gsr * |w i|) ^ 2 = gsr * w i ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hgsr_pos.le, sq_abs]
      nlinarith only [hsq, hterm_le_Q, Real.sq_sqrt hQ_pos.le, Real.sqrt_nonneg Q_d,
        mul_nonneg (Real.sqrt_nonneg gsr) (abs_nonneg (w i)),
        sq_nonneg (Real.sqrt Q_d - Real.sqrt gsr * |w i|)]
    have hsqrt_gsr : Real.sqrt gsr ≤ Real.sqrt rat := Real.sqrt_le_sqrt hgsr_le_rat
    set epsD : ℝ := 4 * eps8 + 2 / (P2I : ℝ)
    have hDr_le : Dr ≤ (1 + epsD) * gsr := by linarith [(abs_le.mp hD_err.1).2]
    have hDr_nn : 0 ≤ Dr := div_nonneg (by exact_mod_cast hD_err.2.le) h2P_pos.le
    have hDr_le2rat : Dr ≤ 2 * rat := by
      have h1 : epsD ≤ 1 := by
        have h2p : 2 / (P2I : ℝ) ≤ 2 * eps8 := by
          rw [show (2 : ℝ) / (P2I : ℝ) = 2 * (1 / (P2I : ℝ)) by ring]; linarith only [h1_le_eps]
        dsimp only [epsD]; linarith only [h2p, heps_le]
      calc Dr ≤ (1 + epsD) * gsr := hDr_le
        _ ≤ 2 * rat := mul_le_mul (by linarith only [h1]) hgsr_le_rat hgsr_pos.le (by norm_num)
    have hfpT := hfpT_all r hD_err.2
    have hfpT_lo : u_fp ^ 2 * Dr - (Dr + 1) / (P2I : ℝ) <
        (fpTerm FP_P (fpDualD D a r) (fpSj (fpDualMU MU a) 0 r DBKZ_K z) (z r) : ℝ) / (P2I : ℝ) := hfpT.1
    have hfpT_hi : (fpTerm FP_P (fpDualD D a r) (fpSj (fpDualMU MU a) 0 r DBKZ_K z) (z r) : ℝ) / (P2I : ℝ) ≤
        u_fp ^ 2 * Dr := hfpT.2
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
          have hCd_nn : 0 ≤ C_d := by positivity
          have : 2 * (Real.sqrt gsr * (Real.sqrt gsr * |w i|)) * C_d * Real.sqrt Q_d ≤
              2 * (Real.sqrt rat * Real.sqrt Q_d) * C_d * Real.sqrt Q_d := by
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2))
              (mul_nonneg hCd_nn (Real.sqrt_nonneg Q_d))
            linarith only [h1]
          have heq2 : 2 * (Real.sqrt rat * Real.sqrt Q_d) * C_d * Real.sqrt Q_d =
              2 * Real.sqrt rat * (Real.sqrt Q_d * Real.sqrt Q_d) * C_d := by ring
          rw [heq2, hsq] at this; linarith only [this]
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
    have hround : (Dr + 1) / (P2I : ℝ) ≤ Q_d * ((3765000 : ℝ) * (2 * rat + 2) / (P2I : ℝ)) := by
      have h1 : (Dr + 1) / (P2I : ℝ) ≤ (2 * rat + 2) / (P2I : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) h2P_pos.le
      have h2 : (2 * rat + 2) / (P2I : ℝ) ≤ Q_d * ((3765000 : ℝ) * (2 * rat + 2) / (P2I : ℝ)) := by
        have : 1 ≤ Q_d * 3765000 := by linarith
        calc (2 * rat + 2) / (P2I : ℝ) = 1 * ((2 * rat + 2) / (P2I : ℝ)) := (one_mul _).symm
          _ ≤ (Q_d * 3765000) * ((2 * rat + 2) / (P2I : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = Q_d * ((3765000 : ℝ) * (2 * rat + 2) / (P2I : ℝ)) := by ring
      linarith
    rw [abs_le]; have hba := abs_le.mp hmid
    constructor <;> linarith
  have habs_all : |(fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z : ℝ) / (P2I : ℝ) - Q_d| ≤
      Q_d * η := by
    rw [hrho_diff]
    calc |∑ r ∈ Finset.range DBKZ_K, dterm r|
        ≤ ∑ r ∈ Finset.range DBKZ_K, |dterm r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range DBKZ_K, Q_d * (4 * eps8 + 2 / (P2I : ℝ) +
            2 * (1 + 4 * eps8 + 2 / (P2I : ℝ)) * Real.sqrt rat * C_d +
            (1 + 4 * eps8 + 2 / (P2I : ℝ)) * rat * C_d ^ 2 +
            (3765000 : ℝ) * (2 * rat + 2) / (P2I : ℝ)) := Finset.sum_le_sum hterm_bound
      _ = Q_d * ((DBKZ_K : ℝ) * (4 * eps8 + 2 / (P2I : ℝ) +
            2 * (1 + 4 * eps8 + 2 / (P2I : ℝ)) * Real.sqrt rat * C_d +
            (1 + 4 * eps8 + 2 / (P2I : ℝ)) * rat * C_d ^ 2 +
            (3765000 : ℝ) * (2 * rat + 2) / (P2I : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ Q_d * η := mul_le_mul_of_nonneg_left hprec hQ_pos.le
  have hba := abs_le.mp habs_all
  constructor <;> linarith

-- =====================================================================
-- 5. Direct `BlockStep` Constructors (Primal & Dual) + Small-`k` Exact SVP
-- =====================================================================

theorem primal_blockStep_of_fp_enum_euclid {k a : Nat} {R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha : ℚ} {bestX : Nat → Int} {g : Int} {η : ℝ}
    (haK : a + DBKZ_K ≤ k) (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hblk : SameRowBlock a DBKZ_K R R') (hgnz : g ≠ 0)
    (hcomb : ∀ c : Fin k, g * R' ⟨a, by unfold DBKZ_K at haK; omega⟩ c =
      ∑ t ∈ Finset.range DBKZ_K, if ht : t < DBKZ_K then bestX t * R ⟨a + t, by omega⟩ c else 0)
    (hmin : ∀ y : Nat → Int, (∃ t < DBKZ_K, y t ≠ 0) →
      fpRho FP_P MU D a DBKZ_K bestX ≤ fpRho FP_P MU D a DBKZ_K y)
    (hrel_bx : (1 - η) * (fpProjQForm R a DBKZ_K haK bestX : ℝ) ≤
      (fpRho FP_P MU D a DBKZ_K bestX : ℝ) / (2 : ℝ) ^ FP_P)
    (hrel_y : ∀ y : Nat → Int, (∃ t < DBKZ_K, y t ≠ 0) →
      (fpProjQForm R a DBKZ_K haK y : ℝ) ≤ gsSq (rowToCol R) a →
      (fpRho FP_P MU D a DBKZ_K y : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + η) * (fpProjQForm R a DBKZ_K haK y : ℝ)) :
    BlockStep (h46CE * Real.sqrt ((1 + η) / (1 - η))) (DBKZ_K - 1) a (a + 1) a (a + DBKZ_K)
      (rowToCol R) (rowToCol R') := by
  have hK46 : DBKZ_K = 46 := rfl
  have hR_det : (rowToCol R).det ≠ 0 := by
    unfold rowToCol; rw [Matrix.det_transpose]; exact inv.hdet
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos h1p h1m
  have hheff_pos : 0 < h46CE * Real.sqrt ((1 + η) / (1 - η)) := mul_pos h46CE_pos (Real.sqrt_pos.mpr hrat_pos)
  obtain ⟨y, hy_nz, hy_le_a, hy_ce⟩ := exists_short_primal_cohnElkies46 haK inv.hdet
  generalize FP_P = P at *
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := pow_pos (by norm_num) P
  have hminR : (fpRho P MU D a DBKZ_K bestX : ℝ) / (2 : ℝ) ^ P ≤
      (fpRho P MU D a DBKZ_K y : ℝ) / (2 : ℝ) ^ P :=
    div_le_div_of_nonneg_right (by exact_mod_cast hmin y hy_nz) h2P_pos.le
  have hgs_le_bx := gsSq_le_fpProjQForm_of_primal_euclid (by decide) haK inv.hdet hblk hgnz hcomb
  have hgs_le_y : gsSq (rowToCol R') a ≤ ((1 + η) / (1 - η)) * (fpProjQForm R a DBKZ_K haK y : ℝ) := by
    have h1 : (1 - η) * gsSq (rowToCol R') a ≤ (1 + η) * (fpProjQForm R a DBKZ_K haK y : ℝ) := by
      have h0 : (1 - η) * gsSq (rowToCol R') a ≤ (1 - η) * (fpProjQForm R a DBKZ_K haK bestX : ℝ) :=
        mul_le_mul_of_nonneg_left hgs_le_bx h1m.le
      exact h0.trans (hrel_bx.trans (hminR.trans (hrel_y y hy_nz hy_le_a)))
    rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR_det
  have hR'_det : (rowToCol R').det ≠ 0 := by
    rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR_det
  have hprod_eq : ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) =
      ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R) (a + j) := by
    rw [← vol_div_eq_prod_gsSq hR'_det a DBKZ_K, ← vol_div_eq_prod_gsSq hR_det a DBKZ_K,
        hEq, hU.vol_eq_of_ge (rowToCol R) le_rfl, hU.vol_eq_of_le (rowToCol R) le_rfl]
  have hprod_pos : 0 < ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) :=
    Finset.prod_pos fun j _ => gsSq_pos hR'_det (a + j)
  have hcomb_ce : gsSq (rowToCol R') a ≤
      (h46CE * Real.sqrt ((1 + η) / (1 - η))) ^ 2 *
        (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j)) ^ ((1 : ℝ) / (DBKZ_K : ℝ)) := by
    rw [hprod_eq, mul_pow, Real.sq_sqrt hrat_pos.le]
    have h1 := hgs_le_y.trans (mul_le_mul_of_nonneg_left hy_ce hrat_pos.le)
    linarith
  have hpow : gsSq (rowToCol R') a ^ DBKZ_K ≤
      (h46CE * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * DBKZ_K) *
        ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) := by
    have h1 := pow_le_pow_left₀ (gsSq_pos hR'_det a).le hcomb_ce DBKZ_K
    rw [mul_pow, ← pow_mul,
        ← Real.rpow_natCast ((∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j)) ^ ((1 : ℝ) / (DBKZ_K : ℝ))) DBKZ_K,
        ← Real.rpow_mul hprod_pos.le] at h1
    have hK_ne : (DBKZ_K : ℝ) ≠ 0 := by rw [hK46]; norm_num
    rw [one_div_mul_cancel hK_ne, Real.rpow_one] at h1
    exact h1
  have hstep := rowPrimalBlockStep_of_gsSq_prod (κ := DBKZ_K - 1) hR_det hheff_pos
    (by rwa [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK46]])
    (by simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK46]] using hpow)
  simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK46]] using hstep

theorem dual_blockStep_of_fp_enum_euclid {k i : Nat} {R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha : ℚ} {bestX : Nat → Int} {g : Int} {η : ℝ}
    (hi : i + DBKZ_K ≤ k) (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hblk : SameRowBlock (k - DBKZ_K - i) DBKZ_K R R') (hgnz : g ≠ 0)
    (hdot0 : ∀ r < DBKZ_K - 1,
      dualDot (dualVecOfU R (k - DBKZ_K - i) DBKZ_K (by omega) (fun t => (bestX (DBKZ_K - 1 - t) : ℝ)))
        (fun row c => if h : row < k ∧ c < k then R' ⟨row, h.1⟩ ⟨c, h.2⟩ else 0) (k - DBKZ_K - i + r) = 0)
    (hdotL : dualDot (dualVecOfU R (k - DBKZ_K - i) DBKZ_K (by omega) (fun t => (bestX (DBKZ_K - 1 - t) : ℝ)))
        (fun row c => if h : row < k ∧ c < k then R' ⟨row, h.1⟩ ⟨c, h.2⟩ else 0)
        (k - DBKZ_K - i + (DBKZ_K - 1)) = (g : ℝ))
    (hmin : ∀ z : Nat → Int, (∃ t < DBKZ_K, z t ≠ 0) →
      fpRho FP_P (fpDualMU MU (k - DBKZ_K - i)) (fpDualD D (k - DBKZ_K - i)) 0 DBKZ_K bestX ≤
        fpRho FP_P (fpDualMU MU (k - DBKZ_K - i)) (fpDualD D (k - DBKZ_K - i)) 0 DBKZ_K z)
    (hrel_bx : (1 - η) * (gsSq (rowToCol R) (k - DBKZ_K - i + (DBKZ_K - 1)) *
      ∑ c : Fin k, dualVecOfU R (k - DBKZ_K - i) DBKZ_K (by omega) (fun t => (bestX (DBKZ_K - 1 - t) : ℝ)) c ^ 2) ≤
      (fpRho FP_P (fpDualMU MU (k - DBKZ_K - i)) (fpDualD D (k - DBKZ_K - i)) 0 DBKZ_K bestX : ℝ) / (2 : ℝ) ^ FP_P)
    (hrel_z : ∀ z : Nat → Int, (∃ t < DBKZ_K, z t ≠ 0) →
      (fpRho FP_P (fpDualMU MU (k - DBKZ_K - i)) (fpDualD D (k - DBKZ_K - i)) 0 DBKZ_K z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + η) * (gsSq (rowToCol R) (k - DBKZ_K - i + (DBKZ_K - 1)) *
          ∑ c : Fin k, dualVecOfU R (k - DBKZ_K - i) DBKZ_K (by omega) (fun t => (z (DBKZ_K - 1 - t) : ℝ)) c ^ 2)) :
    BlockStep (h46CE * Real.sqrt ((1 + η) / (1 - η))) (DBKZ_K - 1)
      (k - DBKZ_K - i) (k - (i + 1)) (k - i) (k - (i + DBKZ_K)) (rowToCol R) (rowToCol R') := by
  have hK46 : DBKZ_K = 46 := rfl
  set a := k - DBKZ_K - i
  have haK : a + DBKZ_K ≤ k := by omega
  have hR_det : (rowToCol R).det ≠ 0 := by
    unfold rowToCol; rw [Matrix.det_transpose]; exact inv.hdet
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR_det
  have hR'_det : (rowToCol R').det ≠ 0 := by
    rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR_det
  have hR'_mat_det : (Matrix.of R').det ≠ 0 := by
    rw [← Matrix.det_transpose]; exact hR'_det
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos h1p h1m
  have hheff_pos : 0 < h46CE * Real.sqrt ((1 + η) / (1 - η)) := mul_pos h46CE_pos (Real.sqrt_pos.mpr hrat_pos)
  set y := dualVecOfU R a DBKZ_K haK (fun t => (bestX (DBKZ_K - 1 - t) : ℝ))
  have hcs := one_le_dualNormSq_mul_gsSq_last (R' := R') (y := y) (g := g) haK (by decide) hR'_mat_det hgnz
    (fun j hj => by
      by_cases hja : j.val < a
      · rw [hblk.fixLeft j hja]
        exact (dualVecOfU_dot_row haK inv.hdet _).1 j hja
      · have hr : j.val - a < DBKZ_K - 1 := by omega
        have h := hdot0 (j.val - a) hr
        unfold dualDot at h
        rw [show a + (j.val - a) = j.val by omega] at h
        have hsum_eq : ∑ c : Fin k, y c * (R' j c : ℝ) =
            ∑ c : Fin k, y c * ((if hc : j.val < k ∧ c.val < k then R' ⟨j.val, hc.1⟩ ⟨c.val, hc.2⟩ else 0 : Int) : ℝ) := by
          refine Finset.sum_congr rfl fun c _ => by simp only [j.isLt, c.isLt, and_self, dite_true, Fin.eta]
        rw [hsum_eq]; exact h)
    (by
      have h := hdotL; unfold dualDot at h
      have hidx_eq : (⟨a + DBKZ_K - 1, by omega⟩ : Fin k) = ⟨a + (DBKZ_K - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx_eq]
      have hsum_eq : ∑ c : Fin k, y c * (R' ⟨a + (DBKZ_K - 1), by omega⟩ c : ℝ) =
          ∑ c : Fin k, y c * ((if hc : a + (DBKZ_K - 1) < k ∧ c.val < k then
            R' ⟨a + (DBKZ_K - 1), hc.1⟩ ⟨c.val, hc.2⟩ else 0 : Int) : ℝ) := by
        refine Finset.sum_congr rfl fun c _ => by
          simp only [show a + (DBKZ_K - 1) < k by omega, c.isLt, and_self, dite_true, Fin.eta]
      rw [hsum_eq]; exact h)
  rw [show a + DBKZ_K - 1 = a + (DBKZ_K - 1) by omega] at hcs
  obtain ⟨z, hz_nz, _, hz_ce⟩ := exists_short_dual_cohnElkies46 haK inv.hdet
  generalize FP_P = P at *
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := pow_pos (by norm_num) P
  have hminR : (fpRho P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K bestX : ℝ) / (2 : ℝ) ^ P ≤
      (fpRho P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z : ℝ) / (2 : ℝ) ^ P :=
    div_le_div_of_nonneg_right (by exact_mod_cast hmin z hz_nz) h2P_pos.le
  have hgs_last_pos : 0 < gsSq (rowToCol R) (a + (DBKZ_K - 1)) := gsSq_pos hR_det (a + (DBKZ_K - 1))
  have hy_le_z : ∑ c : Fin k, y c ^ 2 ≤
      ((1 + η) / (1 - η)) * ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun t => (z (DBKZ_K - 1 - t) : ℝ)) c ^ 2 := by
    have h1 : (1 - η) * (gsSq (rowToCol R) (a + (DBKZ_K - 1)) * ∑ c : Fin k, y c ^ 2) ≤
        (1 + η) * (gsSq (rowToCol R) (a + (DBKZ_K - 1)) *
          ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun t => (z (DBKZ_K - 1 - t) : ℝ)) c ^ 2) :=
      hrel_bx.trans (hminR.trans (hrel_z z hz_nz))
    have h2 : (1 - η) * ∑ c : Fin k, y c ^ 2 ≤
        (1 + η) * ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun t => (z (DBKZ_K - 1 - t) : ℝ)) c ^ 2 :=
      le_of_mul_le_mul_left (by linarith) hgs_last_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
  have hprod_eq : ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) =
      ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R) (a + j) := by
    rw [← vol_div_eq_prod_gsSq hR'_det a DBKZ_K, ← vol_div_eq_prod_gsSq hR_det a DBKZ_K,
        hEq, hU.vol_eq_of_ge (rowToCol R) le_rfl, hU.vol_eq_of_le (rowToCol R) le_rfl]
  have hprod_pos : 0 < ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) :=
    Finset.prod_pos fun j _ => gsSq_pos hR'_det (a + j)
  have hgs'_last_pos : 0 < gsSq (rowToCol R') (a + (DBKZ_K - 1)) := gsSq_pos hR'_det (a + (DBKZ_K - 1))
  have hy_ce : ∑ c : Fin k, y c ^ 2 ≤
      (h46CE * Real.sqrt ((1 + η) / (1 - η))) ^ 2 *
        (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j))⁻¹ ^ ((1 : ℝ) / (DBKZ_K : ℝ)) := by
    rw [hprod_eq, mul_pow, Real.sq_sqrt hrat_pos.le]
    have h1 := hy_le_z.trans (mul_le_mul_of_nonneg_left hz_ce hrat_pos.le)
    linarith
  have hone_le : 1 ≤
      ((h46CE * Real.sqrt ((1 + η) / (1 - η))) ^ 2 *
        (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j))⁻¹ ^ ((1 : ℝ) / (DBKZ_K : ℝ))) *
      gsSq (rowToCol R') (a + (DBKZ_K - 1)) :=
    hcs.trans (mul_le_mul_of_nonneg_right hy_ce hgs'_last_pos.le)
  have hpow : 1 ≤
      (h46CE * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * DBKZ_K) *
        (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j))⁻¹ *
        gsSq (rowToCol R') (a + (DBKZ_K - 1)) ^ DBKZ_K := by
    have h1 := pow_le_pow_left₀ zero_le_one hone_le DBKZ_K
    rw [one_pow, mul_pow, mul_pow, ← pow_mul,
        ← Real.rpow_natCast ((∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j))⁻¹ ^ ((1 : ℝ) / (DBKZ_K : ℝ))) DBKZ_K,
        ← Real.rpow_mul (inv_nonneg.mpr hprod_pos.le)] at h1
    have hK_ne : (DBKZ_K : ℝ) ≠ 0 := by rw [hK46]; norm_num
    rw [one_div_mul_cancel hK_ne, Real.rpow_one] at h1
    exact h1
  have hdual_prod : ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) ≤
      (h46CE * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * DBKZ_K) *
        gsSq (rowToCol R') (a + (DBKZ_K - 1)) ^ DBKZ_K := by
    have h1 := mul_le_mul_of_nonneg_left hpow hprod_pos.le
    have hsimp : (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j)) *
        ((h46CE * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * DBKZ_K) *
          (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j))⁻¹ *
          gsSq (rowToCol R') (a + (DBKZ_K - 1)) ^ DBKZ_K) =
        (h46CE * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * DBKZ_K) *
          gsSq (rowToCol R') (a + (DBKZ_K - 1)) ^ DBKZ_K := by
      field_simp [hprod_pos.ne']
    linarith
  have hstep := rowDualBlockStep_backward_of_gsSq_prod (κ := DBKZ_K - 1) (i := i)
    (by omega) hR_det hheff_pos
    (by simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK46]] using hblk)
    (by simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK46], show a + (DBKZ_K - 1) = k - (i + 1) by omega] using hdual_prod)
  simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK46]] using hstep

/-- Exact Hermite-SVP bound for small dimensions `2 ≤ k ≤ 16`. -/
theorem small_k_hermite_of_fp_enum_euclid {k gNum gDen : Nat} {basis : Matrix (Fin k) (Fin k) Int}
    {R R' : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} {bestX : Nat → Int} {g : Int} {η : ℝ}
    (hk2 : 2 ≤ k) (hk16 : k ≤ DBKZ_K) (hdet : basis.det ≠ 0) (hgDen : 0 < gDen)
    (hlat0 : SameRowLat R (fun r c => basis c r))
    (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hblk : SameRowBlock 0 k R R') (hgnz : g ≠ 0)
    (hcomb : ∀ c : Fin k, g * R' ⟨0, by omega⟩ c =
      ∑ t ∈ Finset.range k, if ht : t < k then bestX t * R ⟨0 + t, by omega⟩ c else 0)
    (hmin : ∀ y : Nat → Int, (∃ t < k, y t ≠ 0) →
      fpRho FP_P MU D 0 k bestX ≤ fpRho FP_P MU D 0 k y)
    (hrel_bx : (1 - η) * (fpProjQForm R 0 k (by omega) bestX : ℝ) ≤
      (fpRho FP_P MU D 0 k bestX : ℝ) / (2 : ℝ) ^ FP_P)
    (hrel_y : ∀ y : Nat → Int, (∃ t < k, y t ≠ 0) →
      (fpProjQForm R 0 k (by omega) y : ℝ) ≤ (rowSqQ R 0 (by omega) : ℝ) →
      (fpRho FP_P MU D 0 k y : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + η) * (fpProjQForm R 0 k (by omega) y : ℝ))
    (hblich_ok : ((1 + η) / (1 - η)) * (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((gNum : ℝ) / (gDen : ℝ)) ^ 2) :
    HermiteShortVector gNum gDen basis (R' ⟨0, by omega⟩) := by
  have hlat_all : SameRowLat R' (fun r c => basis c r) := sameRowLat_trans ⟨hblk.sameLat.2, hblk.sameLat.1⟩ hlat0
  have hdetR' : (Matrix.of R').det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hblk.sameLat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact inv.hdet (sq_eq_zero_iff.mp h)
  have hgs0_eq : gsSq (rowToCol R') 0 = (squaredNorm (R' ⟨0, by omega⟩) : ℝ) := by
    rw [gsSq_rowToCol_eq_gsSqQ R' hdetR' (by omega)]
    have h1 : gsSqQ R' 0 (by omega) = (bD (gramMat R') 1 : ℚ) / (bD (gramMat R') 0 : ℚ) :=
      gsSqQ_eq_bD_div R' hdetR' (by omega)
    rw [h1, bD_zero, Int.cast_one, div_one]
    have hb1 : bD (gramMat R') 1 = squaredNorm (R' ⟨0, by omega⟩) := by
      unfold bD gramMat squaredNorm
      rw [dif_pos (by omega)]
      simp [sq]
    rw [hb1]; push_cast; rfl
  have hnz_v : R' ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have hpos : 0 < gsSq (rowToCol R') 0 := by
      rw [gsSq_rowToCol_eq_gsSqQ R' hdetR' (by omega)]
      exact_mod_cast (bStar_props R' hdetR' 0 (by omega)).2.1
    rw [hgs0_eq, h0] at hpos; simp [squaredNorm] at hpos
  have hin_lat : InLattice basis (R' ⟨0, by omega⟩) := by
    obtain ⟨c, hc⟩ := hlat_all.2 ⟨0, by omega⟩
    exact ⟨c, fun r => by rw [hc r]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _⟩
  refine ⟨hnz_v, hin_lat, ?_⟩
  have hdetR_real : (basis.map (Int.castRingHom ℝ)).det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix basis).det ≠ 0
    rw [← RingHom.map_det]; simpa using (Int.cast_ne_zero (α := ℝ)).mpr hdet
  obtain ⟨cB, hcB_ne, hcB_blich⟩ :=
    HermiteSVP.Blichfeldt.blichfeldt_svp_sq (by omega : 1 ≤ k) (basis.map (Int.castRingHom ℝ)) hdetR_real
  choose U hU using hlat0.1
  let y : Nat → Int := fun t => if ht : t < k then ∑ j : Fin k, cB j * U j ⟨t, ht⟩ else 0
  have hy_vec : ∀ r : Fin k, ∑ t : Fin k, y t.val * R t r = ∑ j : Fin k, basis r j * cB j := by
    intro r
    have h1 : ∑ t : Fin k, y t.val * R t r = ∑ j : Fin k, cB j * ∑ t : Fin k, U j t * R t r := by
      simp only [y, Fin.isLt, dite_true, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => by rw [← hU j r]; ring
  have hy_nz : ∃ t < k, y t ≠ 0 := by
    by_contra h0; push_neg at h0
    have hv0 : (fun r => ∑ j : Fin k, basis r j * cB j) = 0 := by
      funext r; rw [← hy_vec r]; exact Finset.sum_eq_zero fun t _ => by rw [h0 t.val t.isLt, zero_mul]
    have hB_q : (basis.map (Int.castRingHom ℚ)).det ≠ 0 := by
      change ((Int.castRingHom ℚ).mapMatrix basis).det ≠ 0
      rw [← RingHom.map_det]; simpa using (Int.cast_ne_zero (α := ℚ)).mpr hdet
    have hmul_q : (basis.map (Int.castRingHom ℚ)).mulVec (fun j => (cB j : ℚ)) = 0 := by
      ext r; have := congrFun hv0 r; simp [Matrix.mulVec, dotProduct]; exact_mod_cast this
    have hc_q := congrArg ((basis.map (Int.castRingHom ℚ))⁻¹.mulVec) hmul_q
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB_q),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hc_q
    apply hcB_ne; funext j
    have hjq : (cB j : ℚ) = 0 := congrFun hc_q j
    exact_mod_cast hjq
  have hy_form : (fpProjQForm R 0 k (by omega) y : ℝ) =
      ∑ i : Fin k, ((basis.map (Int.castRingHom ℝ)).mulVec (fun j => (cB j : ℝ)) i) ^ 2 := by
    rw [fpProjQForm_full R inv.hdet y, qform_gramMat_eq_sqNorm]
    have : (fun r => ∑ t : Fin k, y t.val * R t r) = (fun r => ∑ j : Fin k, basis r j * cB j) := funext hy_vec
    rw [this]; unfold squaredNorm; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec, dotProduct]
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  generalize FP_P = P at *
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := pow_pos (by norm_num) P
  have hgs_le_bx := gsSq_le_fpProjQForm_of_primal_euclid (by omega) (by omega) inv.hdet hblk hgnz hcomb
  have hsq_le : (squaredNorm (R' ⟨0, by omega⟩) : ℝ) ≤
      ((1 + η) / (1 - η)) * (fpProjQForm R 0 k (by omega) y : ℝ) := by
    rw [← hgs0_eq]
    by_cases hle : (fpProjQForm R 0 k (by omega) y : ℝ) ≤ (rowSqQ R 0 (by omega) : ℝ)
    · have hminR : (fpRho P MU D 0 k bestX : ℝ) / (2 : ℝ) ^ P ≤
          (fpRho P MU D 0 k y : ℝ) / (2 : ℝ) ^ P :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmin y hy_nz) h2P_pos.le
      have h1 : (1 - η) * gsSq (rowToCol R') 0 ≤ (1 + η) * (fpProjQForm R 0 k (by omega) y : ℝ) :=
        (mul_le_mul_of_nonneg_left hgs_le_bx h1m.le).trans (hrel_bx.trans (hminR.trans (hrel_y y hy_nz hle)))
      rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
    · let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
      have he0_form : fpProjQForm R 0 k (by omega) e0 = rowSqQ R 0 (by omega) := by
        rw [fpProjQForm_full R inv.hdet e0, qform_gramMat_eq_sqNorm, rowSqQ_eq_sum]
        unfold squaredNorm; push_cast
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [e0]
        · intro j _ hne; simp [e0, Fin.val_ne_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have he0_nz : ∃ t < k, e0 t ≠ 0 := ⟨0, by omega, by simp [e0]⟩
      have hminR : (fpRho P MU D 0 k bestX : ℝ) / (2 : ℝ) ^ P ≤
          (fpRho P MU D 0 k e0 : ℝ) / (2 : ℝ) ^ P :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmin e0 he0_nz) h2P_pos.le
      have h1 : (1 - η) * gsSq (rowToCol R') 0 ≤ (1 + η) * (rowSqQ R 0 (by omega) : ℝ) := by
        have hrel := hrel_y e0 he0_nz (by rw [he0_form])
        rw [he0_form] at hrel
        exact (mul_le_mul_of_nonneg_left hgs_le_bx h1m.le).trans (hrel_bx.trans (hminR.trans hrel))
      have h2 : (1 + η) * (rowSqQ R 0 (by omega) : ℝ) ≤ (1 + η) * (fpProjQForm R 0 k (by omega) y : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
  have hdet_eq : |(basis.map (Int.castRingHom ℝ)).det| = (|basis.det| : ℝ) := by
    change |((Int.castRingHom ℝ).mapMatrix basis).det| = _
    rw [← RingHom.map_det]; simp
  have hdet_nn : (0 : ℝ) ≤ (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by positivity
  have hsq_real : (squaredNorm (R' ⟨0, by omega⟩) : ℝ) ≤
      ((gNum : ℝ) / (gDen : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    have hrhs_sq : ((gNum : ℝ) / (gDen : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 =
        ((gNum : ℝ) / (gDen : ℝ)) ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (|basis.det| : ℝ))]
      congr 2; rw [Nat.cast_ofNat]; ring
    rw [hrhs_sq]
    rw [hdet_eq] at hcB_blich
    have h1 := hsq_le.trans (mul_le_mul_of_nonneg_left (hy_form.le.trans hcB_blich) (div_nonneg (by linarith) h1m.le))
    have h2 : ((1 + η) / (1 - η)) * ((2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) *
          (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) =
        (((1 + η) / (1 - η)) * (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ))) *
          (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hblich_ok hdet_nn)
  unfold HermiteLengthBound
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_real⟩

end HermiteSVP.Gen
