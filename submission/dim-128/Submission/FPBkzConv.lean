import Submission.BkzMath.CohnElkiesData1
import Submission.BkzMath.CohnElkiesData2
import Submission.BkzMath.CohnElkiesData3
import Submission.FPCholeskyMath
import Submission.Blichfeldt1914

/-!
# Mathematical Foundation for Fixed-Point Cholesky BKZ (`dim-512`)

1. **Universal LLL GSO upper bound** (`gsSqQ_le_of_sameRowLat_lll`, `rowSqQ_le_of_sameRowLat_lll`):
   For ANY LLL-reduced basis `B` of the same row lattice as `B0`, `‖b_{k-1}^*‖² ≤ max_r ‖b_r^{(0)}‖²`,
   so `‖b_j^*‖² ≤ α^{k-1-j} M_0` and `‖b_j‖² ≤ (1 + k) α^{k-1} M_0`, completely independent of
   the number of BKZ tours or insertions.
2. **Projected-block Blichfeldt existence** (`exists_short_proj_blichfeldt`):
   Applies `Blichfeldt.blichfeldt_svp_sq` to the upper-triangular projected-block matrix on
   `[pos, stop)` of size `m = stop - pos`, yielding a nonzero `c : Fin m → ℤ` with
   `projSqNormQ B pos m hstop c ≤ blichConst m * (∏ u, gsSqQ B (pos + u))^(1/m)`.
3. **Gauss–Seidel `O(k² / β²)` Primal BKZ Tour Contraction** (`bkz_gs_sweep_contraction`,
   `bkz_gs_tours_bound`):
   Exact quadratic weight `w(j) = j * (k - j)` with 3-piece concave tail offset `t(j)` giving
   contraction factor `1 - λ` per tour with `λ = 4 β (β - 1) / (k² + 4 β (β - 1))`.
   Crucially, `hS_mono` only requires non-increase at `j ≤ pos` and `j ≥ pos + m`, so
   unimodular block insertions on `[pos, pos + m)` satisfy it directly!
-/

namespace HermiteSVP.FPBkz

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP

-- =====================================================================
-- 1. Universal LLL GSO Upper Bound
-- =====================================================================

/-- If `SameRowLat B B0` and both have nonzero determinant, then the last GSO vector
satisfies `‖b_{k-1}^*‖² ≤ max_r ‖b_r^{(0)}‖²`. -/
theorem gsSqQ_last_le_of_sameRowLat {k : Nat} (hk : 1 ≤ k)
    (B B0 : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hsame : SameRowLat B B0) {M0 : ℚ}
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ M0) :
    gsSqQ B (k - 1) (by omega) ≤ M0 := by
  have hb := bStar_props B hdet
  have hrep : ∀ r : Fin k, ∃ c : Fin k → Int, ∀ col : Fin k, B0 r col = ∑ j : Fin k, c j * B j col := by
    intro r
    obtain ⟨c, hc⟩ := hsame.1 r
    exact ⟨c, hc⟩
  choose U hU using hrep
  have hex : ∃ r : Fin k, U r ⟨k - 1, by omega⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmul : Matrix.of B0 = (Matrix.of U) * (Matrix.of B) := by
      ext r col
      simp [Matrix.mul_apply, hU r col]
    have hdetU : (Matrix.of U).det ≠ 0 := by
      intro hz
      have : (Matrix.of B0).det = 0 := by rw [hmul, Matrix.det_mul, hz, zero_mul]
      exact hdet0 this
    have hcol0 : ∀ r : Fin k, (Matrix.of U) r ⟨k - 1, by omega⟩ = 0 := fun r => hall r
    have hdet0U : (Matrix.of U).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero ⟨k - 1, by omega⟩ hcol0
    exact hdetU hdet0U
  obtain ⟨r, hr_ne⟩ := hex
  have hk1 : k - 1 < k := by omega
  have hpos : 0 < gsSqQ B (k - 1) hk1 := (hb (k - 1) hk1).2.1
  have hdot : gsDot (fun col => (B0 r col : ℚ)) (bStar B (k - 1) hk1) =
      (U r ⟨k - 1, hk1⟩ : ℚ) * gsSqQ B (k - 1) hk1 := by
    have hrow : (fun col => (B0 r col : ℚ)) =
        fun col => ∑ j : Fin k, (U r j : ℚ) * (B j col : ℚ) := by
      funext col; simp [hU r col]
    rw [hrow]
    unfold gsDot
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin k,
        (∑ col : Fin k, (U r j : ℚ) * (B j col : ℚ) * bStar B (k - 1) hk1 col) =
          (U r j : ℚ) * gsR B j.val (k - 1) j.isLt hk1 := by
      intro j
      unfold gsR gsDot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single ⟨k - 1, hk1⟩]
    · rw [gsR_self B hdet hk1]
    · intro j _ hjne
      have hjlt : j.val < k - 1 := by
        have := j.isLt
        have : j.val ≠ k - 1 := fun h => hjne (Fin.ext h)
        omega
      have horth : gsR B j.val (k - 1) j.isLt hk1 = 0 := by
        unfold gsR
        have hbj : (fun col => (B j col : ℚ)) =
            fun col => bStar B j.val j.isLt col +
              ∑ l : Fin j.val, gsMuQ B j.val l.val j.isLt (by omega) * bStar B l.val (by omega) col := by
          funext col; exact row_eq_bStar_sum B j.isLt col
        rw [hbj]
        unfold gsDot
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        have h1 : ∑ col : Fin k, bStar B j.val j.isLt col * bStar B (k - 1) hk1 col = 0 := by
          have := (hb (k - 1) hk1).1 j.val hjlt
          rw [← this]; unfold gsDot
          exact Finset.sum_congr rfl fun col _ => mul_comm _ _
        have h2 : ∑ col : Fin k, ∑ l : Fin j.val,
            gsMuQ B j.val l.val j.isLt (by omega) * bStar B l.val (by omega) col *
              bStar B (k - 1) hk1 col = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun l _ => ?_
          have hl : l.val < k - 1 := by omega
          have h3 : (∑ col : Fin k, gsMuQ B j.val l.val j.isLt (by omega) *
              bStar B l.val (by omega) col * bStar B (k - 1) hk1 col) =
              gsMuQ B j.val l.val j.isLt (by omega) *
                gsDot (bStar B (k - 1) hk1) (bStar B l.val (by omega)) := by
            unfold gsDot; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun col _ => by ring
          rw [h3, (hb (k - 1) hk1).1 l.val hl, mul_zero]
        rw [h1, h2, add_zero]
      rw [horth, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k)))
    (f := fun col => (B0 r col : ℚ)) (g := fun col => bStar B (k - 1) hk1 col)
  have hcs' : (gsDot (fun col => (B0 r col : ℚ)) (bStar B (k - 1) hk1)) ^ 2 ≤
      rowSqQ B0 r.val r.isLt * gsSqQ B (k - 1) hk1 := by
    rw [rowSqQ_eq_sum]
    simpa [gsDot, gsSqQ, sq] using hcs
  rw [hdot, mul_pow] at hcs'
  have hU1 : (1 : ℚ) ≤ (U r ⟨k - 1, hk1⟩ : ℚ) ^ 2 := by
    have : (1 : Int) ≤ (U r ⟨k - 1, hk1⟩) ^ 2 := by
      have : 1 ≤ (U r ⟨k - 1, hk1⟩).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hr_ne)
      nlinarith [sq_abs (U r ⟨k - 1, hk1⟩)]
    exact_mod_cast this
  have hsq_le : gsSqQ B (k - 1) hk1 ^ 2 ≤ rowSqQ B0 r.val r.isLt * gsSqQ B (k - 1) hk1 := by
    nlinarith [sq_nonneg (gsSqQ B (k - 1) hk1)]
  have hle_row : gsSqQ B (k - 1) hk1 ≤ rowSqQ B0 r.val r.isLt := by
    nlinarith
  exact hle_row.trans (hrows0 r.val r.isLt)

/-- For any LLL-reduced basis `B` of the same lattice as `B0`, every GSO squared norm satisfies
`gsSqQ B j ≤ α^(k - 1 - j) * M0`. -/
theorem gsSqQ_le_of_sameRowLat_lll {k : Nat} (hk : 1 ≤ k)
    (B B0 : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hsame : SameRowLat B B0) {M0 alpha : ℚ} (halpha : 1 ≤ alpha)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ M0)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ B a (by omega) ≤ alpha * gsSqQ B (a + 1) ha) :
    ∀ j (hj : j < k), gsSqQ B j hj ≤ alpha ^ (k - 1 - j) * M0 := by
  have hlast := gsSqQ_last_le_of_sameRowLat hk B B0 hdet hdet0 hsame hrows0
  suffices h : ∀ d j (hj : j < k), k - 1 - j = d → gsSqQ B j hj ≤ alpha ^ d * M0 from
    fun j hj => h (k - 1 - j) j hj rfl
  intro d
  induction d with
  | zero =>
    intro j hj hd
    have hjeq : j = k - 1 := by omega
    subst hjeq
    simpa using hlast
  | succ d ih =>
    intro j hj hd
    have hj1 : j + 1 < k := by omega
    have hstep := hlov j hj1
    have hnext := ih (j + 1) hj1 (by omega)
    have hαnn : 0 ≤ alpha := by linarith
    calc gsSqQ B j hj ≤ alpha * gsSqQ B (j + 1) hj1 := hstep
      _ ≤ alpha * (alpha ^ d * M0) := mul_le_mul_of_nonneg_left hnext hαnn
      _ = alpha ^ (d + 1) * M0 := by rw [pow_succ']; ring

/-- For any size-reduced LLL basis `B` of the same lattice as `B0`, every row norm satisfies
`rowSqQ B j ≤ (1 + k) * α^(k - 1) * M0`. -/
theorem rowSqQ_le_of_sameRowLat_lll {k : Nat} (hk : 1 ≤ k)
    (B B0 : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hsame : SameRowLat B B0) {M0 alpha : ℚ} (hM0 : 0 ≤ M0) (halpha : 1 ≤ alpha)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ M0)
    (hmu : ∀ a b (ha : a < k) (hb : b < a), |gsMuQ B a b ha (by omega)| ≤ 1)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ B a (by omega) ≤ alpha * gsSqQ B (a + 1) ha) :
    ∀ j (hj : j < k), rowSqQ B j hj ≤ (1 + (k : ℚ)) * alpha ^ (k - 1) * M0 := by
  have hgs := gsSqQ_le_of_sameRowLat_lll hk B B0 hdet hdet0 hsame halpha hrows0 hlov
  have hpow_le : ∀ t, t ≤ k - 1 → alpha ^ t ≤ alpha ^ (k - 1) :=
    fun t ht => pow_le_pow_right₀ halpha ht
  intro j hj
  rw [rowSqQ_eq_gsSqQ_add_sum B hdet hj]
  have h1 : gsSqQ B j hj ≤ alpha ^ (k - 1) * M0 :=
    (hgs j hj).trans (mul_le_mul_of_nonneg_right (hpow_le _ (by omega)) hM0)
  have h2 : ∑ l : Fin j, (gsMuQ B j l.val hj (by omega)) ^ 2 * gsSqQ B l.val (by omega) ≤
      (j : ℚ) * (alpha ^ (k - 1) * M0) := by
    calc ∑ l : Fin j, (gsMuQ B j l.val hj (by omega)) ^ 2 * gsSqQ B l.val (by omega)
        ≤ ∑ _l : Fin j, (alpha ^ (k - 1) * M0) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hml : (gsMuQ B j l.val hj (by omega)) ^ 2 ≤ 1 := by
            have := hmu j l.val hj l.isLt
            rw [← sq_abs]
            nlinarith [abs_nonneg (gsMuQ B j l.val hj (by omega))]
          have hgl_pos : 0 ≤ gsSqQ B l.val (by omega) :=
            (bStar_props B hdet l.val (by omega)).2.1.le
          have hgl : gsSqQ B l.val (by omega) ≤ alpha ^ (k - 1) * M0 :=
            (hgs l.val (by omega)).trans (mul_le_mul_of_nonneg_right (hpow_le _ (by omega)) hM0)
          nlinarith
      _ = (j : ℚ) * (alpha ^ (k - 1) * M0) := by simp
  have hjk : (j : ℚ) ≤ (k : ℚ) := by exact_mod_cast (le_of_lt hj)
  have hMnn : 0 ≤ alpha ^ (k - 1) * M0 := mul_nonneg (pow_nonneg (by linarith) _) hM0
  nlinarith

-- =====================================================================
-- 2. Projected-Block Squared Norm and Blichfeldt Existence
-- =====================================================================

/-- Exact squared norm of `π_{pos}(∑_{j=0}^{m-1} c_j b_{pos+j})` over `ℚ`. -/
noncomputable def projSqNormQ {k : Nat} (B : Fin k → Fin k → Int)
    (pos m : Nat) (hstop : pos + m ≤ k) (c : Fin m → Int) : ℚ :=
  ∑ u : Fin m,
    ((c u : ℚ) + ∑ j : Fin m, if u.val < j.val then
      (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0) ^ 2 *
    gsSqQ B (pos + u.val) (by omega)

/-- Blichfeldt's 1914 constant `(2 / π) * Γ(m/2 + 2)^(2/m)`. -/
noncomputable def blichConst (m : Nat) : ℝ :=
  (2 / Real.pi) * (Real.Gamma ((m : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (m : ℝ))

/-- On any full-rank basis `B` and block `[pos, pos + m)` with `1 ≤ m`, there exists
a nonzero `c : Fin m → ℤ` whose projected squared norm is at most
`blichConst m * (∏ u, gsSqQ B (pos + u))^(1/m)`. -/
theorem exists_short_proj_blichfeldt {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {pos m : Nat} (hm : 1 ≤ m) (hstop : pos + m ≤ k) :
    ∃ c : Fin m → Int, c ≠ 0 ∧
      (projSqNormQ B pos m hstop c : ℝ) ≤
        blichConst m * (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
  have hb := bStar_props B hdet
  let s : Fin m → ℝ := fun u => Real.sqrt (gsSqQ B (pos + u.val) (by omega) : ℝ)
  have hs_pos : ∀ u : Fin m, 0 < s u := fun u =>
    Real.sqrt_pos.mpr (by exact_mod_cast (hb (pos + u.val) (by omega)).2.1)
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun u j =>
    if u.val = j.val then s u
    else if u.val < j.val then (gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) : ℝ) * s u
    else 0
  have hR_tri : R.BlockTriangular id := by
    intro u j huj
    simp only [id_eq] at huj
    have hne : u.val ≠ j.val := by intro h; exact absurd (Fin.ext h) (ne_of_gt huj)
    have hnotlt : ¬ u.val < j.val := not_lt.mpr (le_of_lt huj)
    simp only [R, Matrix.of_apply]
    rw [if_neg hne, if_neg hnotlt]
  have hR_det : R.det = ∏ u : Fin m, s u := by
    rw [Matrix.det_of_isUpperTriangular hR_tri]
    refine Finset.prod_congr rfl fun u _ => by simp [R]
  have hR_det_pos : 0 < R.det := by
    rw [hR_det]; exact Finset.prod_pos fun u _ => hs_pos u
  obtain ⟨c, hc_ne, hc_le⟩ := Blichfeldt.blichfeldt_svp_sq hm R hR_det_pos.ne'
  refine ⟨c, hc_ne, ?_⟩
  have hnorm_eq : (∑ u : Fin m, (R.mulVec (fun j => (c j : ℝ)) u) ^ 2) =
      (projSqNormQ B pos m hstop c : ℝ) := by
    unfold projSqNormQ
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmulVec : R.mulVec (fun j => (c j : ℝ)) u =
        ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then
          (c j : ℝ) * (gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) : ℝ) else 0) * s u := by
      simp only [Matrix.mulVec, dotProduct, R, Matrix.of_apply]
      rw [add_mul, Finset.sum_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hself : (if u.val = u.val then s u else if u.val < u.val then
          (gsMuQ B (pos + u.val) (pos + u.val) (by omega) (by omega) : ℝ) * s u else 0) * (c u : ℝ) =
          (c u : ℝ) * s u := by simp [mul_comm]
      rw [hself]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hzero : (if u.val < u.val then (c u : ℝ) *
          (gsMuQ B (pos + u.val) (pos + u.val) (by omega) (by omega) : ℝ) else 0) * s u = 0 := by simp
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjne : u.val ≠ j.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
      by_cases hlt : u.val < j.val
      · simp [hjne, hlt]; ring
      · simp [hjne, hlt]
    rw [hmulVec, mul_pow, Real.sq_sqrt (by exact_mod_cast (hb (pos + u.val) (by omega)).2.1.le)]
    congr 3
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hdet_eq : (|R.det|) ^ ((2 : ℝ) / (m : ℝ)) =
      (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
    rw [abs_of_pos hR_det_pos, hR_det]
    have hprod_sq : (∏ u : Fin m, s u) ^ (2 : ℝ) =
        ∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ) := by
      rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun u _ =>
        Real.sq_sqrt (by exact_mod_cast (hb (pos + u.val) (by omega)).2.1.le)
    have hnn : 0 ≤ ∏ u : Fin m, s u := Finset.prod_nonneg fun u _ => (hs_pos u).le
    rw [← hprod_sq, ← Real.rpow_mul hnn]
    congr 1; ring
  rw [← hnorm_eq, ← hdet_eq]
  exact hc_le

-- =====================================================================
-- 3. Gauss–Seidel O(k² / β²) Primal BKZ Tour Contraction
-- =====================================================================

/-- Parabolic weight `w(j) = j * (k - j)`. -/
def gsWeight (k j : Nat) : ℝ := (j : ℝ) * ((k : ℝ) - (j : ℝ))

/-- Exact discrete second-difference identity for `gsWeight k`. -/
theorem gsWeight_step_eq (k pos m : Nat) (hm : 1 ≤ m) :
    ((m : ℝ) - 1) / (m : ℝ) * gsWeight k pos + (1 : ℝ) / (m : ℝ) * gsWeight k (pos + m) =
      gsWeight k (pos + 1) - ((m : ℝ) - 1) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  unfold gsWeight
  push_cast
  field_simp [hm0]
  ring

/-- Gauss–Seidel contraction inequality for `gsWeight`. -/
theorem gsWeight_gs_contraction {k β pos : Nat} (hβ : 2 ≤ β) (hpos : pos + 1 < k) :
    let m := min β (k - pos)
    let lam : ℝ := (4 * (β : ℝ) * ((β : ℝ) - 1)) / ((k : ℝ) ^ 2 + 4 * (β : ℝ) * ((β : ℝ) - 1))
    ((m : ℝ) - 1) / (m : ℝ) * (1 - lam) * gsWeight k pos +
      (1 : ℝ) / (m : ℝ) * gsWeight k (pos + m) ≤ (1 - lam) * gsWeight k (pos + 1) := by
  intro m lam
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hβ_pos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (by omega : 0 < β)
  have hβ1_pos : (0 : ℝ) < (β : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
    linarith
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ 2 + 4 * (β : ℝ) * ((β : ℝ) - 1) := by positivity
  have hlam_le1 : lam ≤ 1 := by
    rw [div_le_one hden_pos]; nlinarith
  have hlam_nn : 0 ≤ lam := by positivity
  have hid := gsWeight_step_eq k pos m (by omega)
  suffices h : lam * (gsWeight k (pos + 1) - ((m : ℝ) - 1) / (m : ℝ) * gsWeight k pos) ≤ (m : ℝ) - 1 by
    linarith
  by_cases htail : k - pos ≤ β
  · have hm_eq : m = k - pos := Nat.min_eq_right htail
    have hdiff : gsWeight k (pos + 1) - ((m : ℝ) - 1) / (m : ℝ) * gsWeight k pos = (m : ℝ) - 1 := by
      have hk_eq : (k : ℝ) = (pos : ℝ) + (m : ℝ) := by
        have : k = pos + m := by omega
        exact_mod_cast this
      unfold gsWeight
      rw [hk_eq]
      push_cast
      field_simp [hm_pos.ne']
      ring
    rw [hdiff]
    have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    nlinarith
  · have hm_eq : m = β := Nat.min_eq_left (by omega)
    rw [hm_eq]
    have hquad : gsWeight k (pos + 1) - ((β : ℝ) - 1) / (β : ℝ) * gsWeight k pos ≤
        (k : ℝ) ^ 2 / (4 * (β : ℝ)) + ((β : ℝ) - 1) := by
      unfold gsWeight
      push_cast
      have hsq : 0 ≤ ((k : ℝ) - 2 * (pos : ℝ) - 2 * (β : ℝ)) ^ 2 := sq_nonneg _
      have hnum : (4 * (β : ℝ)) * (((pos : ℝ) + 1) * ((k : ℝ) - ((pos : ℝ) + 1)) -
          ((β : ℝ) - 1) / (β : ℝ) * ((pos : ℝ) * ((k : ℝ) - (pos : ℝ)))) ≤
          (k : ℝ) ^ 2 + 4 * (β : ℝ) * ((β : ℝ) - 1) := by
        have h1 : (4 * (β : ℝ)) * (((pos : ℝ) + 1) * ((k : ℝ) - ((pos : ℝ) + 1)) -
            ((β : ℝ) - 1) / (β : ℝ) * ((pos : ℝ) * ((k : ℝ) - (pos : ℝ)))) =
            4 * (pos : ℝ) * ((k : ℝ) - (pos : ℝ)) + 4 * (β : ℝ) * ((k : ℝ) - 2 * (pos : ℝ) - 1) := by
          field_simp [hβ_pos.ne']; ring
        rw [h1]
        nlinarith
      have : (k : ℝ) ^ 2 / (4 * (β : ℝ)) + ((β : ℝ) - 1) =
          ((k : ℝ) ^ 2 + 4 * (β : ℝ) * ((β : ℝ) - 1)) / (4 * (β : ℝ)) := by
        field_simp [hβ_pos.ne']
      rw [this, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (β : ℝ))]
      linarith
    calc lam * (gsWeight k (pos + 1) - ((β : ℝ) - 1) / (β : ℝ) * gsWeight k pos)
        ≤ lam * ((k : ℝ) ^ 2 / (4 * (β : ℝ)) + ((β : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hquad hlam_nn
      _ = (β : ℝ) - 1 := by
          dsimp only [lam]
          field_simp [hβ_pos.ne', hden_pos.ne']

/-- 3-piece concave tail offset `t(j)` for `k ≥ β`. -/
noncomputable def tailOffset (k β : Nat) (D : ℝ) (j : Nat) : ℝ :=
  if j = k then 0
  else if j ≤ k - β + 1 then ((j : ℝ) / ((k - β + 1 : Nat) : ℝ)) * D
  else D

theorem tailOffset_zero (k β : Nat) (D : ℝ) (hk : 1 ≤ k) : tailOffset k β D 0 = 0 := by
  unfold tailOffset
  have h0 : (0 : Nat) ≠ k := by omega
  simp [h0]

theorem tailOffset_k (k β : Nat) (D : ℝ) : tailOffset k β D k = 0 := by
  simp [tailOffset]

theorem tailOffset_nonneg (k β : Nat) {D : ℝ} (hD : 0 ≤ D) (j : Nat) : 0 ≤ tailOffset k β D j := by
  unfold tailOffset
  split_ifs <;> positivity

theorem tailOffset_le_D (k β : Nat) {D : ℝ} (hD : 0 ≤ D) (j : Nat) : tailOffset k β D j ≤ D := by
  unfold tailOffset
  split_ifs with h1 h2
  · exact hD
  · have hq : (0 : ℝ) < ((k - β + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < k - β + 1)
    have hj : (j : ℝ) ≤ ((k - β + 1 : Nat) : ℝ) := by exact_mod_cast h2
    have hdiv : (j : ℝ) / ((k - β + 1 : Nat) : ℝ) ≤ 1 := (div_le_one hq).mpr hj
    nlinarith
  · exact le_rfl

theorem tailOffset_step {k β pos : Nat} {D : ℝ} (hβ : 2 ≤ β) (hβk : β ≤ k) (hD : 0 ≤ D)
    (hpos : pos + 1 < k) :
    let m := min β (k - pos)
    ((m : ℝ) - 1) / (m : ℝ) * tailOffset k β D pos +
      (1 : ℝ) / (m : ℝ) * tailOffset k β D (pos + m) +
      (if pos + β ≤ k then 0 else D / (m : ℝ)) ≤ tailOffset k β D (pos + 1) := by
  intro m
  set q := k - β + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  by_cases hint : pos + β ≤ k
  · have hm_eq : m = β := Nat.min_eq_left (by omega)
    rw [if_pos hint, add_zero, hm_eq]
    have hpos1_le_q : pos + 1 ≤ q := by omega
    have hpos_ne_k : pos ≠ k := by omega
    have hpos1_ne_k : pos + 1 ≠ k := by omega
    have ht_pos : tailOffset k β D pos = ((pos : ℝ) / (q : ℝ)) * D := by
      unfold tailOffset; rw [if_neg hpos_ne_k, if_pos (by omega)]
    have ht_pos1 : tailOffset k β D (pos + 1) = (((pos + 1 : Nat) : ℝ) / (q : ℝ)) * D := by
      unfold tailOffset; rw [if_neg hpos1_ne_k, if_pos hpos1_le_q]
    have hβ_pos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (by omega : 0 < β)
    by_cases hstop_le : pos + β ≤ q
    · have hstop_ne_k : pos + β ≠ k := by omega
      have ht_stop : tailOffset k β D (pos + β) = (((pos + β : Nat) : ℝ) / (q : ℝ)) * D := by
        unfold tailOffset; rw [if_neg hstop_ne_k, if_pos hstop_le]
      rw [ht_pos, ht_pos1, ht_stop]
      push_cast
      have : ((β : ℝ) - 1) / (β : ℝ) * ((pos : ℝ) / (q : ℝ) * D) +
          1 / (β : ℝ) * (((pos : ℝ) + (β : ℝ)) / (q : ℝ) * D) =
          ((pos : ℝ) + 1) / (q : ℝ) * D := by
        field_simp [hβ_pos.ne', hq_pos.ne']; ring
      linarith
    · have ht_stop : tailOffset k β D (pos + β) ≤ D := tailOffset_le_D k β hD (pos + β)
      have hq_le : (q : ℝ) ≤ (pos : ℝ) + (β : ℝ) := by exact_mod_cast (by omega : q ≤ pos + β)
      rw [ht_pos, ht_pos1]
      have h1 : ((β : ℝ) - 1) / (β : ℝ) * ((pos : ℝ) / (q : ℝ) * D) +
          1 / (β : ℝ) * tailOffset k β D (pos + β) ≤
          ((β : ℝ) - 1) / (β : ℝ) * ((pos : ℝ) / (q : ℝ) * D) + 1 / (β : ℝ) * D := by
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hβ_pos]
      have h2 : ((β : ℝ) - 1) / (β : ℝ) * ((pos : ℝ) / (q : ℝ) * D) + 1 / (β : ℝ) * D ≤
          (((pos + 1 : Nat) : ℝ) / (q : ℝ)) * D := by
        push_cast
        rw [show ((β : ℝ) - 1) / (β : ℝ) * ((pos : ℝ) / (q : ℝ) * D) + 1 / (β : ℝ) * D =
            (((β : ℝ) - 1) * (pos : ℝ) + (q : ℝ)) / ((β : ℝ) * (q : ℝ)) * D by
              field_simp [hβ_pos.ne', hq_pos.ne']]
        rw [show ((pos : ℝ) + 1) / (q : ℝ) * D =
            ((β : ℝ) * ((pos : ℝ) + 1)) / ((β : ℝ) * (q : ℝ)) * D by
              field_simp [hβ_pos.ne', hq_pos.ne']]
        have hnum : ((β : ℝ) - 1) * (pos : ℝ) + (q : ℝ) ≤ (β : ℝ) * ((pos : ℝ) + 1) := by linarith
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hnum (by positivity)) hD
      linarith
  · have hm_eq : m = k - pos := Nat.min_eq_right (by omega)
    rw [if_neg hint, hm_eq]
    have hstop_eq : pos + (k - pos) = k := by omega
    rw [hstop_eq, tailOffset_k]
    have hpos_ne_k : pos ≠ k := by omega
    have hpos1_ne_k : pos + 1 ≠ k := by omega
    have ht_pos : tailOffset k β D pos = D := by
      unfold tailOffset; rw [if_neg hpos_ne_k]
      split_ifs with hle
      · have heq : pos = q := by omega
        rw [heq]; change ((q : ℝ) / (q : ℝ)) * D = D
        rw [div_self hq_pos.ne', one_mul]
      · rfl
    have ht_pos1 : tailOffset k β D (pos + 1) = D := by
      unfold tailOffset; rw [if_neg hpos1_ne_k, if_neg (by omega)]
    rw [ht_pos, ht_pos1]
    have hm_pos : (0 : ℝ) < ((k - pos : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < k - pos)
    have : (((k - pos : Nat) : ℝ) - 1) / ((k - pos : Nat) : ℝ) * D +
        1 / ((k - pos : Nat) : ℝ) * 0 + D / ((k - pos : Nat) : ℝ) = D := by
      field_simp [hm_pos.ne']; ring
    linarith

/-- One Gauss–Seidel primal BKZ tour step on a log-determinant profile `S : Nat → Nat → ℝ`.
Note that `hS_mono` ONLY requires `S (pos + 1) j ≤ S pos j` for `j ≤ pos` and `j ≥ pos + min β (k - pos)`!
Intermediate indices `pos + 1 < j < pos + min β (k - pos)` may change arbitrarily during block insertion! -/
theorem bkz_gs_sweep_contraction {k β : Nat} (hβ : 2 ≤ β) (hβk : β ≤ k)
    {mu D c : ℝ} (hD : 0 ≤ D) (hc : 0 ≤ c) (Sk : ℝ)
    (Clog : Nat → ℝ)
    (hC_int : Clog β ≤ ((β : ℝ) - 1) * mu)
    (hC_tail : ∀ m, 2 ≤ m → m < β → Clog m ≤ ((m : ℝ) - 1) * mu + 2 * D / (m : ℝ))
    (S : Nat → Nat → ℝ)
    (hS0_bound : ∀ j, j ≤ k →
      S 0 j ≤ (j : ℝ) / (k : ℝ) * Sk + mu * gsWeight k j / 2 + tailOffset k β D j + c * gsWeight k j)
    (hS_zero : ∀ t, t ≤ k - 1 → S t 0 = 0)
    (hS_end : ∀ t, t ≤ k - 1 → S t k = Sk)
    (hS_mono : ∀ pos, pos < k - 1 → ∀ j, j ≤ k →
      (j ≤ pos ∨ pos + min β (k - pos) ≤ j) → S (pos + 1) j ≤ S pos j)
    (hS_step : ∀ pos, pos < k - 1 →
      let m := min β (k - pos)
      S (pos + 1) (pos + 1) ≤
        ((m : ℝ) - 1) / (m : ℝ) * S pos pos + (1 : ℝ) / (m : ℝ) * S pos (pos + m) + Clog m / 2) :
    let lam : ℝ := (4 * (β : ℝ) * ((β : ℝ) - 1)) / ((k : ℝ) ^ 2 + 4 * (β : ℝ) * ((β : ℝ) - 1))
    ∀ j, j ≤ k →
      S (k - 1) j ≤ (j : ℝ) / (k : ℝ) * Sk + mu * gsWeight k j / 2 +
        tailOffset k β D j + (1 - lam) * c * gsWeight k j := by
  intro lam
  set eqProf : Nat → ℝ := fun j => (j : ℝ) / (k : ℝ) * Sk + mu * gsWeight k j / 2 + tailOffset k β D j
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hβ_pos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (by omega : 0 < β)
  have hβ1_pos : (0 : ℝ) < (β : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
    linarith
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ 2 + 4 * (β : ℝ) * ((β : ℝ) - 1) := by positivity
  have hlam_le1 : lam ≤ 1 := by
    rw [div_le_one hden_pos]; nlinarith
  have hlam_nn : 0 ≤ lam := by positivity
  -- Strong invariant after `t` steps (`0 ≤ t ≤ k - 1`):
  -- For j ≤ t: S t j ≤ eqProf j + (1 - lam) * c * w(j)
  -- For t + min β (k - t) ≤ j ≤ k: S t j ≤ eqProf j + c * w(j)
  suffices hinv : ∀ t, t ≤ k - 1 →
      (∀ j, j ≤ t → S t j ≤ eqProf j + (1 - lam) * c * gsWeight k j) ∧
      (∀ j, t + min β (k - t) ≤ j → j ≤ k → S t j ≤ eqProf j + c * gsWeight k j) by
    intro j hj
    by_cases hjk : j = k
    · rw [hjk, hS_end (k - 1) le_rfl]
      simp [eqProf, gsWeight, tailOffset_k, hk_pos.ne']
    · exact (hinv (k - 1) le_rfl).1 j (by omega)
  intro t
  induction t with
  | zero =>
    intro _
    constructor
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [hS_zero 0 (by omega)]
      simp [eqProf, gsWeight, tailOffset_zero k β D (by omega)]
    · intro j _ hjk
      exact hS0_bound j hjk
  | succ pos ih =>
    intro hpos_le
    obtain ⟨ih_le, ih_ge⟩ := ih (by omega)
    have hpos_lt : pos < k - 1 := by omega
    have hpos1_lt_k : pos + 1 < k := by omega
    constructor
    · intro j hj
      by_cases hjeq : j = pos + 1
      · subst hjeq
        set m := min β (k - pos)
        have hm2 : 2 ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1_nn : (0 : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          exact div_nonneg (by linarith) hm_pos.le
        have hstep := hS_step pos hpos_lt
        have hleft := ih_le pos le_rfl
        have hright := ih_ge (pos + m) le_rfl (by omega)
        have hcomb : S (pos + 1) (pos + 1) ≤
            ((m : ℝ) - 1) / (m : ℝ) * (eqProf pos + (1 - lam) * c * gsWeight k pos) +
            (1 : ℝ) / (m : ℝ) * (eqProf (pos + m) + c * gsWeight k (pos + m)) + Clog m / 2 := by
          have h1 := mul_le_mul_of_nonneg_left hleft hm1_nn
          have h2 := mul_le_mul_of_nonneg_left hright (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hm_pos.le)
          linarith
        have hlin : ((m : ℝ) - 1) / (m : ℝ) * ((pos : ℝ) / (k : ℝ) * Sk) +
            (1 : ℝ) / (m : ℝ) * (((pos + m : Nat) : ℝ) / (k : ℝ) * Sk) =
            (((pos + 1 : Nat) : ℝ) / (k : ℝ) * Sk) := by
          push_cast; field_simp [hm_pos.ne', hk_pos.ne']; ring
        have hpar := gsWeight_step_eq k pos m (by omega)
        have hpar_mu : ((m : ℝ) - 1) / (m : ℝ) * (mu * gsWeight k pos / 2) +
            (1 : ℝ) / (m : ℝ) * (mu * gsWeight k (pos + m) / 2) =
            mu * gsWeight k (pos + 1) / 2 - ((m : ℝ) - 1) * mu / 2 := by
          have := congrArg (fun x => x * (mu / 2)) hpar
          linarith
        have htail : ((m : ℝ) - 1) / (m : ℝ) * tailOffset k β D pos +
            (1 : ℝ) / (m : ℝ) * tailOffset k β D (pos + m) +
            (if pos + β ≤ k then 0 else D / (m : ℝ)) ≤ tailOffset k β D (pos + 1) :=
          tailOffset_step hβ hβk hD hpos1_lt_k
        have hC_bound : Clog m / 2 ≤ ((m : ℝ) - 1) * mu / 2 +
            (if pos + β ≤ k then 0 else D / (m : ℝ)) := by
          by_cases hint : pos + β ≤ k
          · simp only [hint, ↓reduceIte, add_zero]
            have hm_eq : m = β := Nat.min_eq_left (by omega)
            rw [hm_eq]; linarith [hC_int]
          · simp only [hint, ↓reduceIte]
            have hm_lt : m < β := by omega
            have hct := hC_tail m hm2 hm_lt
            have : (2 * D / (m : ℝ)) / 2 = D / (m : ℝ) := by ring
            linarith
        have hgs : ((m : ℝ) - 1) / (m : ℝ) * (1 - lam) * gsWeight k pos +
            (1 : ℝ) / (m : ℝ) * gsWeight k (pos + m) ≤ (1 - lam) * gsWeight k (pos + 1) :=
          gsWeight_gs_contraction hβ hpos1_lt_k
        have hgs_c : ((m : ℝ) - 1) / (m : ℝ) * ((1 - lam) * c * gsWeight k pos) +
            (1 : ℝ) / (m : ℝ) * (c * gsWeight k (pos + m)) ≤
            (1 - lam) * c * gsWeight k (pos + 1) := by
          have := mul_le_mul_of_nonneg_left hgs hc
          linarith
        dsimp only [eqProf] at hcomb ⊢
        linarith
      · exact (hS_mono pos hpos_lt j (by omega) (Or.inl (by omega))).trans (ih_le j (by omega))
    · intro j hjge hjk
      have hjge_prev : pos + min β (k - pos) ≤ j := by omega
      exact (hS_mono pos hpos_lt j hjk (Or.inr hjge_prev)).trans (ih_ge j hjge_prev hjk)


/-- Cohn–Elkies (2003) certified rational upper bounds `ceNum26 m / 100000` for `m = 2 .. 36`. -/
def ceNum26 : Nat → Nat
  | 2  => 115758 | 3  => 130605 | 4  => 145078 | 5  => 159228 | 6  => 173085
  | 7  => 186721 | 8  => 200155 | 9  => 213423 | 10 => 226548 | 11 => 239456
  | 12 => 252314 | 13 => 265073 | 14 => 277750 | 15 => 290346 | 16 => 302870
  | 17 => 315335 | 18 => 327745 | 19 => 339822 | 20 => 352077 | 21 => 364288
  | 22 => 376472 | 23 => 388609 | 24 => 400727 | 25 => 412810 | 26 => 424867
  | 27 => 436905 | 28 => 448976 | 29 => 461019 | 30 => 473068 | 31 => 485126
  | 32 => 497205 | 33 => 509308 | 34 => 521437 | 35 => 533595 | 36 => 545783
  | _  => 545783

/-- Cohn–Elkies certified Hermite constant bound `(ceNum26 m : ℝ) / 100000`. -/
noncomputable def ceConst (m : Nat) : ℝ := (ceNum26 m : ℝ) / 100000

theorem one_le_ceConst {m : Nat} (hm2 : 2 ≤ m) (hm36 : m ≤ 36) : (1 : ℝ) ≤ ceConst m := by
  unfold ceConst
  by_cases h20 : m ≤ 20
  · interval_cases m <;> norm_num [ceNum26]
  · interval_cases m <;> norm_num [ceNum26]

/-- Projected-block Cohn–Elkies short-vector existence for all `2 ≤ m ≤ 36`. -/
theorem exists_short_proj_ce {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {pos m : Nat} (hm2 : 2 ≤ m) (hm36 : m ≤ 36) (hstop : pos + m ≤ k) :
    ∃ c : Fin m → Int, c ≠ 0 ∧
      (projSqNormQ B pos m hstop c : ℝ) ≤
        ceConst m * (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
  have hb := bStar_props B hdet
  let s : Fin m → ℝ := fun u => Real.sqrt (gsSqQ B (pos + u.val) (by omega) : ℝ)
  have hs_pos : ∀ u : Fin m, 0 < s u := fun u =>
    Real.sqrt_pos.mpr (by exact_mod_cast (hb (pos + u.val) (by omega)).2.1)
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun u j =>
    if u.val = j.val then s u
    else if u.val < j.val then (gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) : ℝ) * s u
    else 0
  have hR_tri : R.IsUpperTriangular := by
    intro u j huj
    have hne : u.val ≠ j.val := by intro h; exact absurd (Fin.ext h) (ne_of_gt huj)
    have hnotlt : ¬ u.val < j.val := not_lt.mpr (le_of_lt huj)
    simp only [R, Matrix.of_apply]
    rw [if_neg hne, if_neg hnotlt]
  have hR_diag : ∀ u : Fin m, 0 < R u u := fun u => by simp [R, hs_pos u]
  have hce : ∃ c : Fin m → Int, c ≠ 0 ∧
      ∑ u : Fin m, (∑ j ∈ Finset.Ici u, R u j * (c j : ℝ)) ^ 2 ≤
        ceConst m * (∏ u : Fin m, R u u ^ 2) ^ ((1 : ℝ) / (m : ℝ)) := by
    unfold ceConst ceNum26
    by_cases h20 : m ≤ 20
    · interval_cases m
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_2 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_3 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_4 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_5 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_6 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_7 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_8 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_9 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_10 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_11 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_12 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_13 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_14 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_15 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_16 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_17 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_18 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_19 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_20 R hR_tri hR_diag
    · interval_cases m
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_21 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_22 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_23 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_24 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_25 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_26 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_27 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_28 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_29 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_30 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_31 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_32 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_33 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_34 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_35 R hR_tri hR_diag
      · exact HermiteSVP.Bkz.CohnElkiesData.ceBound_36 R hR_tri hR_diag
  obtain ⟨c, hc_ne, hc_le⟩ := hce
  refine ⟨c, hc_ne, ?_⟩
  have hnorm_eq : ∑ u : Fin m, (∑ j ∈ Finset.Ici u, R u j * (c j : ℝ)) ^ 2 =
      (projSqNormQ B pos m hstop c : ℝ) := by
    unfold projSqNormQ
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsum_eq : ∑ j ∈ Finset.Ici u, R u j * (c j : ℝ) =
        ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then
          (c j : ℝ) * (gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) : ℝ) else 0) * s u := by
      have hfull : ∑ j ∈ Finset.Ici u, R u j * (c j : ℝ) = ∑ j : Fin m, R u j * (c j : ℝ) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hlt : j < u := not_le.mp (by simpa [Finset.mem_Ici] using hj)
        have hzero : R u j = 0 := hR_tri hlt
        simp [hzero]
      rw [hfull, add_mul, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hself : R u u * (c u : ℝ) = (c u : ℝ) * s u := by simp [R, mul_comm]
      rw [hself]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hz : (if u.val < u.val then (c u : ℝ) *
          (gsMuQ B (pos + u.val) (pos + u.val) (by omega) (by omega) : ℝ) else 0) * s u = 0 := by simp
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjne : u.val ≠ j.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
      by_cases hlt : u.val < j.val
      · simp only [R, Matrix.of_apply, if_neg hjne, if_pos hlt]; ring
      · simp only [R, Matrix.of_apply, if_neg hjne, if_neg hlt, zero_mul]
    rw [hsum_eq, mul_pow, Real.sq_sqrt (by exact_mod_cast (hb (pos + u.val) (by omega)).2.1.le)]
    congr 3
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hdiag_eq : ∏ u : Fin m, R u u ^ 2 = ∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ) := by
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [R, Matrix.of_apply, ↓reduceIte, s]
    exact Real.sq_sqrt (by exact_mod_cast (hb (pos + u.val) (by omega)).2.1.le)
  rw [← hnorm_eq, ← hdiag_eq]
  exact hc_le

end HermiteSVP.FPBkz
