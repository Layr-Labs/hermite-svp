import Submission.GenFPBkzInsert
import Submission.GenFPBkzEnum

/-!
# Certified RV64IM Fixed-Point Cholesky BKZ-26 Solver (`fpbkz_run`, `1406..1444` & `run_fpbkz_main`)

Composes `run_fplll_prologue`, `run_fplll_run`, `run_fpbkz_enum`, `run_fpbkz_insert`, and
`run_fplll_epilogue` into the full certified BKZ-26 solver achieving:
- `SameRowLat Bf B0` and `(Matrix.of Bf).det ≠ 0`
- `(bD (gramMat Bf) 1 : ℝ) ≤ (173 / 25 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))`
  for every `1 ≤ k ≤ 64` and every eligible input basis with `rowSqQ B0 r ≤ 2^297`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP HermiteSVP.FPBkz

-- =====================================================================
-- 1. Pure BKZ-26 Mathematical Bridges
-- =====================================================================

private theorem pow_alpha_511_le_225 : (339 / 250 : ℚ) ^ 63 ≤ (2 : ℚ) ^ 29 := by
  have h1 : (339 / 250 : ℚ) ^ 64 ≤ 291487631 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 1
  have h3a : (291487631 : ℚ) ^ 0 ≤ (2 : ℚ) ^ 0 := by norm_num
  have h3b : (291487631 : ℚ) ^ 1 ≤ (2 : ℚ) ^ 29 := by norm_num
  have h3 : (291487631 : ℚ) ^ 1 ≤ (2 : ℚ) ^ 29 := by
    rw [show (1 : Nat) = 0 + 1 by decide, show (29 : Nat) = 0 + 29 by decide, pow_add, pow_add]
    exact mul_le_mul h3a h3b (by positivity) (by positivity)
  calc (339 / 250 : ℚ) ^ 63 ≤ (339 / 250 : ℚ) ^ 64 := pow_le_pow_right₀ (by norm_num) (by decide)
    _ = ((339 / 250 : ℚ) ^ 64) ^ 1 := by rw [← pow_mul]
    _ ≤ (291487631 : ℚ) ^ 1 := h2
    _ ≤ (2 : ℚ) ^ 29 := h3

private theorem pow_alpha_511_mul_513_le_234 :
    (65 : ℚ) * (339 / 250 : ℚ) ^ 63 ≤ (2 : ℚ) ^ 36 := by
  calc (65 : ℚ) * (339 / 250 : ℚ) ^ 63
      ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 29 :=
        mul_le_mul (by norm_num) pow_alpha_511_le_225 (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 36 := by rw [← pow_add]

/-- From any LLL-reduced basis `B` of the same row lattice as `B0` (with `rowSqQ B0 r ≤ 2^297`),
derives the exact GSO, ratio, and row-norm bounds required by `run_fpbkz_enum` and `run_fpbkz_insert`. -/
private theorem bkz_lll_bounds {k : Nat} (hk1 : 1 ≤ k) (hk512 : k ≤ 64)
    {B B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hsame : SameRowLat B B0)
    (inv : FPCholeskyInv B MU D k FP_P (339 / 250)) :
    (∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 108) ∧
    (∀ pos (hpos : pos < k) r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 108 * gsSqQ B pos hpos) ∧
    (∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 107) := by
  have halpha1 : (1 : ℚ) ≤ 339 / 250 := by norm_num
  have hgs_all := gsSqQ_le_of_sameRowLat_lll hk1 B B0 inv.hdet hdet0 hsame halpha1 hrows0 inv.hlov
  have hpow_le : ∀ t, t ≤ 63 → (339 / 250 : ℚ) ^ t ≤ (2 : ℚ) ^ 29 := fun t ht =>
    (pow_le_pow_right₀ halpha1 ht).trans pow_alpha_511_le_225
  have hgs_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 108 := by
    intro r hr
    calc gsSqQ B r hr ≤ (339 / 250 : ℚ) ^ (k - 1 - r) * (2 : ℚ) ^ 70 := hgs_all r hr
      _ ≤ (2 : ℚ) ^ 29 * (2 : ℚ) ^ 70 := mul_le_mul_of_nonneg_right (hpow_le _ (by omega)) (by positivity)
      _ = (2 : ℚ) ^ 99 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 108 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hgs_ratio : ∀ pos (hpos : pos < k) r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 108 * gsSqQ B pos hpos := by
    intro pos hpos r hr
    have hgp_nn : 0 ≤ gsSqQ B pos hpos := (bStar_props B inv.hdet pos hpos).2.1.le
    by_cases hlt : r ≤ pos
    · have hr1 := fp_gsSqQ_ratio inv hlt hpos
      have hpow225 : (339 / 250 : ℚ) ^ (pos - r) ≤ (2 : ℚ) ^ 108 :=
        (hpow_le _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by decide))
      exact hr1.trans (mul_le_mul_of_nonneg_right hpow225 hgp_nn)
    · have hlow := fp_gsSqQ_lower inv hpos
      have hup := hgs_all r hr
      have hsum_le : k - 1 - r + pos ≤ 63 := by omega
      have h1 : gsSqQ B r hr ≤ ((339 / 250 : ℚ) ^ (k - 1 - r) * (2 : ℚ) ^ 70) *
          ((339 / 250 : ℚ) ^ pos * gsSqQ B pos hpos) :=
        hup.trans (le_mul_of_one_le_right (by positivity) hlow)
      have heq : ((339 / 250 : ℚ) ^ (k - 1 - r) * (2 : ℚ) ^ 70) *
          ((339 / 250 : ℚ) ^ pos * gsSqQ B pos hpos) =
          ((339 / 250 : ℚ) ^ (k - 1 - r + pos) * (2 : ℚ) ^ 70) * gsSqQ B pos hpos := by
        rw [pow_add]; ring
      rw [heq] at h1
      have hcoef : (339 / 250 : ℚ) ^ (k - 1 - r + pos) * (2 : ℚ) ^ 70 ≤ (2 : ℚ) ^ 108 := by
        calc (339 / 250 : ℚ) ^ (k - 1 - r + pos) * (2 : ℚ) ^ 70
            ≤ (2 : ℚ) ^ 29 * (2 : ℚ) ^ 70 := mul_le_mul_of_nonneg_right (hpow_le _ hsum_le) (by positivity)
          _ = (2 : ℚ) ^ 99 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 108 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef hgp_nn)
  have hB_sq : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 107 := by
    have hmu1 : ∀ a b (ha : a < k) (hb : b < a), |gsMuQ B a b ha (by omega)| ≤ 1 :=
      fun a b ha hb => (inv.hmu a b ha hb).trans (by norm_num)
    have hrow_all := rowSqQ_le_of_sameRowLat_lll hk1 B B0 inv.hdet hdet0 hsame (by positivity) halpha1 hrows0 hmu1 inv.hlov
    intro r hr
    have hkQ : 1 + (k : ℚ) ≤ 65 := by exact_mod_cast (show 1 + k ≤ 65 by omega)
    have hpow_k : (339 / 250 : ℚ) ^ (k - 1) ≤ (339 / 250 : ℚ) ^ 63 := pow_le_pow_right₀ halpha1 (by omega)
    calc rowSqQ B r hr ≤ (1 + (k : ℚ)) * (339 / 250 : ℚ) ^ (k - 1) * (2 : ℚ) ^ 70 := hrow_all r hr
      _ ≤ (65 : ℚ) * (339 / 250 : ℚ) ^ 63 * (2 : ℚ) ^ 70 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hkQ hpow_k (by positivity) (by positivity)) (by positivity)
      _ ≤ (2 : ℚ) ^ 36 * (2 : ℚ) ^ 70 := mul_le_mul_of_nonneg_right pow_alpha_511_mul_513_le_234 (by positivity)
      _ = (2 : ℚ) ^ 106 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 107 := pow_le_pow_right₀ (by norm_num) (by decide)
  exact ⟨hgs_ub, hgs_ratio, hB_sq⟩

private theorem finset_prod_le_prod_q_bkz {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a t)).trans (h1 a (Finset.mem_insert_self a t)))

/-- Potential bound for `run_fplll_run` on any basis with `rowSqQ B r ≤ 2^616`. -/
private theorem hadamard_lllPhi_bound_616 {k : Nat} (p : FPParams) (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 192) (hk2 : 2 ≤ k) :
    (p.d_swap_num : Int) ^ (p.e_half * 192 * (k * (k - 1) / 2)) * lllPhi (gramMat B) <
      (p.d_swap_den : Int) ^ (p.e_half * 192 * (k * (k - 1) / 2)) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B) m : ℚ) ≤ ((2 : ℚ) ^ 192) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B hdet hm]
    have hprod : ∏ j : Fin m, gsSqQ B j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 192 := by
      refine finset_prod_le_prod_q_bkz Finset.univ _ _ (fun j _ => (bStar_props B hdet j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B hdet (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B hdet l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B j.val (by omega) ≤ rowSqQ B j.val (by omega)).trans (hrows j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B) : ℚ) ≤ (2 : ℚ) ^ (192 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 192) ^ m :=
      finset_prod_le_prod_q_bkz (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B hdet (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  have hphiI : lllPhi (gramMat B) ≤ (2 : Int) ^ (192 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := 192 * (k * (k - 1) / 2)
  have hE_pos : 1 ≤ E := by
    have htri : 1 ≤ k * (k - 1) / 2 := by
      have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
      omega
    dsimp only [E]; omega
  have hstep : (2 : Int) * (p.d_swap_num : Int) ^ p.e_half < (p.d_swap_den : Int) ^ p.e_half := by
    exact_mod_cast p.hpow_half
  have hpow_lt : ((2 : Int) * (p.d_swap_num : Int) ^ p.e_half) ^ E < ((p.d_swap_den : Int) ^ p.e_half) ^ E :=
    pow_lt_pow_left₀ hstep (by positivity) (by omega)
  have hL : (p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E = ((2 : Int) * (p.d_swap_num : Int) ^ p.e_half) ^ E := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have hR : (p.d_swap_den : Int) ^ (p.e_half * E) = ((p.d_swap_den : Int) ^ p.e_half) ^ E := by rw [← pow_mul]
  have hmul : (p.d_swap_num : Int) ^ (p.e_half * E) * lllPhi (gramMat B) ≤ (p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E :=
    mul_le_mul_of_nonneg_left hphiI (by positivity)
  have hE_assoc : p.e_half * 192 * (k * (k - 1) / 2) = p.e_half * E := by dsimp only [E]; ring
  rw [hE_assoc, hR]; linarith

private theorem det_sq_eq_of_sameRowLat_bkz {k : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hlat : SameRowLat B1 B2) (hdet2 : (Matrix.of B2).det ≠ 0) :
    (Matrix.of B1).det ^ 2 = (Matrix.of B2).det ^ 2 := by
  choose U hU using hlat.2
  choose V hV using hlat.1
  have hMU : Matrix.of B1 = Matrix.of U * Matrix.of B2 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hU i j
  have hMV : Matrix.of B2 = Matrix.of V * Matrix.of B1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hV i j
  have hdU : (Matrix.of B1).det = (Matrix.of U).det * (Matrix.of B2).det := by rw [hMU, Matrix.det_mul]
  have hdV : (Matrix.of B2).det = (Matrix.of V).det * (Matrix.of B1).det := by rw [hMV, Matrix.det_mul]
  have huv : (Matrix.of V).det * (Matrix.of U).det = 1 := mul_right_cancel₀ hdet2 (by
    calc (Matrix.of V).det * (Matrix.of U).det * (Matrix.of B2).det
        = (Matrix.of V).det * ((Matrix.of U).det * (Matrix.of B2).det) := mul_assoc _ _ _
      _ = (Matrix.of V).det * (Matrix.of B1).det := by rw [← hdU]
      _ = (Matrix.of B2).det := hdV.symm
      _ = 1 * (Matrix.of B2).det := (one_mul _).symm)
  have hu_sq : (Matrix.of U).det ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp huv with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  rw [hdU, mul_pow, hu_sq, one_mul]

private theorem bD_gram_full_eq {k : Nat} (B : Fin k → Fin k → Int) :
    bD (gramMat B) k = (Matrix.of B).det ^ 2 := by
  rw [bD_self]
  have hgram : gramMat B = Matrix.of B * (Matrix.of B).transpose := by
    ext i j
    simp [gramMat, Matrix.mul_apply]
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, sq]

/-- Log-determinant profile `S(j) = (1/2) * log (bD (gramMat B) j)`. -/
private noncomputable def logProf {k : Nat} (B : Fin k → Fin k → Int) (j : Nat) : ℝ :=
  (1 / 2 : ℝ) * Real.log (bD (gramMat B) j : ℝ)

/-- Per-block-size Blichfeldt log-constant `Clog m = log ((1005/1000) * (blichNum26 m / 10000))`. -/
private noncomputable def bkzClog (m : Nat) : ℝ :=
  Real.log ((1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 10000))

private theorem logProf_zero {k : Nat} (B : Fin k → Fin k → Int) : logProf B 0 = 0 := by
  simp [logProf, bD_zero]

private theorem logProf_k {k : Nat} (B : Fin k → Fin k → Int) :
    logProf B k = Real.log (|(Matrix.of B).det| : ℝ) := by
  unfold logProf
  rw [bD_gram_full_eq]
  have hcast : (((Matrix.of B).det ^ 2 : Int) : ℝ) = (|(Matrix.of B).det| : ℝ) ^ 2 := by
    push_cast; rw [sq_abs]
  rw [hcast, Real.log_pow]
  push_cast; ring

private theorem logProf_k_of_sameRowLat {k : Nat} {B B0 : Fin k → Fin k → Int}
    (hsame : SameRowLat B B0) (hdet0 : (Matrix.of B0).det ≠ 0) :
    logProf B k = Real.log (|(Matrix.of B0).det| : ℝ) := by
  unfold logProf
  rw [bD_gram_full_eq, det_sq_eq_of_sameRowLat_bkz hsame hdet0]
  have hcast : (((Matrix.of B0).det ^ 2 : Int) : ℝ) = (|(Matrix.of B0).det| : ℝ) ^ 2 := by
    push_cast; rw [sq_abs]
  rw [hcast, Real.log_pow]
  push_cast; ring

private theorem logProf_mono {k : Nat} {B1 B2 : Fin k → Fin k → Int} {j : Nat}
    (hdet1 : (Matrix.of B1).det ≠ 0) (hj : j ≤ k)
    (hle : bD (gramMat B1) j ≤ bD (gramMat B2) j) :
    logProf B1 j ≤ logProf B2 j := by
  unfold logProf
  have hpos : (0 : ℝ) < (bD (gramMat B1) j : ℝ) := by
    exact_mod_cast bD_gram_pos B1 hdet1 hj
  have hleR : (bD (gramMat B1) j : ℝ) ≤ (bD (gramMat B2) j : ℝ) := by exact_mod_cast hle
  have hlog := Real.log_le_log hpos hleR
  linarith

private theorem prod_gsSqQ_block_eq {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {pos m : Nat} (hstop : pos + m ≤ k) :
    (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) =
      (bD (gramMat B) (pos + m) : ℝ) / (bD (gramMat B) pos : ℝ) := by
  have hb_pos : (0 : ℝ) < (bD (gramMat B) pos : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  rw [eq_div_iff hb_pos.ne']
  have h1 : (bD (gramMat B) pos : ℝ) = ∏ j : Fin pos, (gsSqQ B j.val (by omega) : ℝ) := by
    have hq := bD_eq_prod_gsSqQ B hdet (show pos ≤ k by omega)
    have hR := congrArg (Rat.cast (K := ℝ)) hq
    simpa using hR
  have h2 : (bD (gramMat B) (pos + m) : ℝ) = ∏ j : Fin (pos + m), (gsSqQ B j.val (by omega) : ℝ) := by
    have hq := bD_eq_prod_gsSqQ B hdet hstop
    have hR := congrArg (Rat.cast (K := ℝ)) hq
    simpa using hR
  rw [h1, h2, mul_comm]
  exact (Fin.prod_univ_add (fun i : Fin (pos + m) => (gsSqQ B i.val (by omega) : ℝ))).symm

/-- Converts a single-position projected Blichfeldt bound into the Gauss–Seidel log-profile step inequality. -/
private theorem logProf_step_of_bD_bound {k : Nat} (B Bf : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hdetf : (Matrix.of Bf).det ≠ 0)
    {pos m : Nat} (hm2 : 2 ≤ m) (hm26 : m ≤ 26) (hstop : pos + m ≤ k)
    (hbD : (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) *
      ((1005 / 1000 : ℝ) * blichConst m *
        (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))) :
    logProf Bf (pos + 1) ≤
      ((m : ℝ) - 1) / (m : ℝ) * logProf B pos + (1 : ℝ) / (m : ℝ) * logProf B (pos + m) +
        bkzClog m / 2 := by
  have hbDf_pos : (0 : ℝ) < (bD (gramMat Bf) (pos + 1) : ℝ) := by exact_mod_cast bD_gram_pos Bf hdetf (by omega)
  have hbD0_pos : (0 : ℝ) < (bD (gramMat B) pos : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hbDm_pos : (0 : ℝ) < (bD (gramMat B) (pos + m) : ℝ) := by exact_mod_cast bD_gram_pos B hdet hstop
  have hblich := blichConst_le_26 hm2 hm26
  have hnum_pos : (0 : ℝ) < (1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 10000) := by
    interval_cases m <;> norm_num [blichNum26]
  have hprod := prod_gsSqQ_block_eq B hdet hstop
  have hdiv_pos : (0 : ℝ) < (bD (gramMat B) (pos + m) : ℝ) / (bD (gramMat B) pos : ℝ) := div_pos hbDm_pos hbD0_pos
  have hbound : (bD (gramMat Bf) (pos + 1) : ℝ) ≤
      (bD (gramMat B) pos : ℝ) * (((1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 10000)) *
        ((bD (gramMat B) (pos + m) : ℝ) / (bD (gramMat B) pos : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) := by
    rw [hprod] at hbD
    have hstep : (1005 / 1000 : ℝ) * blichConst m ≤ (1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 10000) :=
      mul_le_mul_of_nonneg_left hblich (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hdiv_pos.le ((1 : ℝ) / (m : ℝ)))
    have hmul2 := mul_le_mul_of_nonneg_left hmul hbD0_pos.le
    linarith
  have hlog := Real.log_le_log hbDf_pos hbound
  have hrpow_pos : (0 : ℝ) < ((bD (gramMat B) (pos + m) : ℝ) / (bD (gramMat B) pos : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.rpow_pos_of_pos hdiv_pos _
  rw [Real.log_mul hbD0_pos.ne' (mul_pos hnum_pos hrpow_pos).ne',
      Real.log_mul hnum_pos.ne' hrpow_pos.ne',
      Real.log_rpow hdiv_pos,
      Real.log_div hbDm_pos.ne' hbD0_pos.ne'] at hlog
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold logProf bkzClog
  have halg : (1 / 2 : ℝ) * (Real.log (bD (gramMat B) pos : ℝ) +
      (Real.log ((1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 10000)) +
        (1 : ℝ) / (m : ℝ) * (Real.log (bD (gramMat B) (pos + m) : ℝ) - Real.log (bD (gramMat B) pos : ℝ)))) =
      ((m : ℝ) - 1) / (m : ℝ) * ((1 / 2 : ℝ) * Real.log (bD (gramMat B) pos : ℝ)) +
      (1 : ℝ) / (m : ℝ) * ((1 / 2 : ℝ) * Real.log (bD (gramMat B) (pos + m) : ℝ)) +
      Real.log ((1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 10000)) / 2 := by
    field_simp [hm_ne]; ring
  linarith

/-- Initial LLL profile bound for `26 ≤ k`: `logProf B j ≤ (j/k) * log |det B| + mu * w(j)/2 + t(j) + c * w(j)`. -/
private theorem initial_lll_profile_bound {k : Nat} (hk26 : 26 ≤ k)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInv B MU D k FP_P (339 / 250)) :
    ∀ j, j ≤ k →
      logProf B j ≤ (j : ℝ) / (k : ℝ) * logProf B k +
        (5966 / 100000 : ℝ) * gsWeight k j / 2 +
        tailOffset k 26 (208 / 100) j +
        (47 / 1000 : ℝ) * gsWeight k j := by
  intro j hj
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let g : Nat → ℝ := fun a => if h : a < k then Real.log (gsSqQ B a h : ℝ) else 0
  have hlog_bD : ∀ m (hm : m ≤ k), Real.log (bD (gramMat B) m : ℝ) = ∑ a ∈ Finset.range m, g a := by
    intro m hm
    have hq := bD_eq_prod_gsSqQ B inv.hdet hm
    have hR : (bD (gramMat B) m : ℝ) = ∏ a ∈ Finset.range m, if h : a < k then (gsSqQ B a h : ℝ) else 1 := by
      have h1 : (bD (gramMat B) m : ℝ) = ∏ i : Fin m, (gsSqQ B i.val (by omega) : ℝ) := by
        simpa using congrArg (Rat.cast (K := ℝ)) hq
      rw [h1, ← Fin.prod_univ_eq_prod_range (fun a => if h : a < k then (gsSqQ B a h : ℝ) else 1) m]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : i.val < k := by omega
      simp [hi]
    rw [hR, Real.log_prod (fun a ha => by
      have ha' : a < k := by have := Finset.mem_range.mp ha; omega
      simp only [ha', ↓reduceDIte]
      have hpos : (0 : ℚ) < gsSqQ B a ha' := (bStar_props B inv.hdet a ha').2.1
      exact ne_of_gt (by exact_mod_cast hpos))]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < k := by have := Finset.mem_range.mp ha; omega
    simp [g, ha']
  have hpair : ∀ a b, a < j → j ≤ b → b < k → g a - g b ≤ ((b : ℝ) - (a : ℝ)) * Real.log (339 / 250 : ℝ) := by
    intro a b haj hjb hbk
    have hak : a < k := by omega
    simp only [g, hak, hbk, ↓reduceDIte]
    have hra : gsSqQ B a hak ≤ (339 / 250 : ℚ) ^ (b - a) * gsSqQ B b hbk := fp_gsSqQ_ratio inv (by omega) hbk
    have hraR : (gsSqQ B a hak : ℝ) ≤ (339 / 250 : ℝ) ^ (b - a) * (gsSqQ B b hbk : ℝ) := by
      simpa using Rat.cast_le (K := ℝ).mpr hra
    have hga_pos : (0 : ℝ) < (gsSqQ B a hak : ℝ) := by exact_mod_cast (bStar_props B inv.hdet a hak).2.1
    have hgb_pos : (0 : ℝ) < (gsSqQ B b hbk : ℝ) := by exact_mod_cast (bStar_props B inv.hdet b hbk).2.1
    have hlog := Real.log_le_log hga_pos hraR
    rw [Real.log_mul (by positivity) hgb_pos.ne', Real.log_pow] at hlog
    have hsub : ((b - a : Nat) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
    rw [hsub] at hlog
    linarith
  have hsplit : ∑ a ∈ Finset.range k, g a = ∑ a ∈ Finset.range j, g a + ∑ b ∈ Finset.Ico j k, g b := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive g (Nat.zero_le j) hj]
  have hdiff_eq : (k : ℝ) * (∑ a ∈ Finset.range j, g a) - (j : ℝ) * (∑ a ∈ Finset.range k, g a) =
      ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, (g a - g b) := by
    rw [hsplit]
    have h1 : ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, (g a - g b) =
        ((k - j : Nat) : ℝ) * (∑ a ∈ Finset.range j, g a) - (j : ℝ) * (∑ b ∈ Finset.Ico j k, g b) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    rw [h1, Nat.cast_sub hj]; ring
  have hsum_ba : ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, ((b : ℝ) - (a : ℝ)) =
      (k : ℝ) * gsWeight k j / 2 := by
    have hsum_nat : ∀ n : Nat, (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    have hsum_ico : ∑ b ∈ Finset.Ico j k, (b : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) / 2 - (j : ℝ) * ((j : ℝ) - 1) / 2 := by
      have h := Finset.sum_Ico_consecutive (fun i : Nat => (i : ℝ)) (Nat.zero_le j) hj
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, hsum_nat k, hsum_nat j] at h
      linarith
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul, hsum_ico]
    rw [← Finset.mul_sum, hsum_nat j, Nat.cast_sub hj]
    unfold gsWeight; ring
  have hsum_le : ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, (g a - g b) ≤
      ((k : ℝ) * gsWeight k j / 2) * Real.log (339 / 250 : ℝ) := by
    calc ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, (g a - g b)
        ≤ ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, ((b : ℝ) - (a : ℝ)) * Real.log (339 / 250 : ℝ) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          exact hpair a b (Finset.mem_range.mp ha) (Finset.mem_Ico.mp hb).1 (Finset.mem_Ico.mp hb).2
      _ = (∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, ((b : ℝ) - (a : ℝ))) * Real.log (339 / 250 : ℝ) := by
          simp_rw [← Finset.sum_mul]
      _ = ((k : ℝ) * gsWeight k j / 2) * Real.log (339 / 250 : ℝ) := by rw [hsum_ba]
  have hmain : logProf B j - (j : ℝ) / (k : ℝ) * logProf B k ≤
      (Real.log (339 / 250 : ℝ) / 4) * gsWeight k j := by
    unfold logProf
    rw [hlog_bD j hj, hlog_bD k le_rfl]
    have hmul : (2 * (k : ℝ)) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range j, g a) -
        (j : ℝ) / (k : ℝ) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range k, g a))) ≤
        (2 * (k : ℝ)) * ((Real.log (339 / 250 : ℝ) / 4) * gsWeight k j) := by
      have hL : (2 * (k : ℝ)) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range j, g a) -
          (j : ℝ) / (k : ℝ) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range k, g a))) =
          (k : ℝ) * (∑ a ∈ Finset.range j, g a) - (j : ℝ) * (∑ a ∈ Finset.range k, g a) := by
        field_simp [hk_pos.ne']
      have hR : (2 * (k : ℝ)) * ((Real.log (339 / 250 : ℝ) / 4) * gsWeight k j) =
          ((k : ℝ) * gsWeight k j / 2) * Real.log (339 / 250 : ℝ) := by ring
      rw [hL, hR, hdiff_eq]; exact hsum_le
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hw_nn : 0 ≤ gsWeight k j := by
    unfold gsWeight
    have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    exact mul_nonneg (Nat.cast_nonneg j) (by linarith)
  have hslope := mul_le_mul_of_nonneg_right log_alpha_lll_le hw_nn
  have htail := tailOffset_nonneg k 26 (by norm_num : (0 : ℝ) ≤ 208 / 100) j
  linarith

-- =====================================================================
-- 2. Cycle-Bound Constants and Disjointness Helpers
-- =====================================================================

def maxSwaps616 (k : Nat) : Nat := 77 * 192 * (k * (k - 1) / 2)

def cyBkzRun (k : Nat) : Nat :=
  cyFPLLL k (2 * maxSwaps616 k + k) + 711000000000000000 + cyInsert k 16 + 200

def cyBkzMain (k inL outL : Nat) : Nat :=
  (44 + (6 * FP_L_W + 7) + k * (15 + k * (30 + (7 + 9 * max inL FP_L_B)))) + 2 +
  cyBkzRun k + (8 + k * (20 + (7 + 9 * max FP_L_B outL)))

private theorem fpRegs_of_ne_b {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State} {rd : Reg}
    (h : ∀ r, r ≠ rd → s'.getReg r = s.getReg r) (hns : ¬ IsSReg rd) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hrs => h r (fun heq => hns (heq ▸ hrs))) hr

private theorem fpRegs_of_get_bkz_base_b {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hrs => h r
    (fun heq => by rw [heq] at hrs; simp [IsSReg] at hrs)
    (fun heq => by rw [heq] at hrs; simp [IsSReg] at hrs)
    (fun heq => by rw [heq] at hrs; simp [IsSReg] at hrs)) hr

private theorem bv64_slt_true_of_lt {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = true := by
  have ha : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [BitVec.slt, ha, hb', decide_eq_true_eq]
  exact_mod_cast hlt

private theorem bv64_slt_false_of_ge {a b : Nat} (hge : b ≤ a) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = false := by
  have ha' : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [BitVec.slt, ha', hb', decide_eq_false_iff_not]
  omega

private theorem bAddr_bounds_bkz {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {r c : Nat} (hr : r < k) (hc : c < k) :
    bl.lay.bBase ≤ bl.lay.bAddr r c ∧ bl.lay.bAddr r c + 8 * FP_L_B ≤ bl.bkzBase := by
  have hrc : r * k + c + 1 ≤ k * k := by
    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have h1 : (r * k + c + 1) * (8 * FP_L_B) ≤ (k * k) * (8 * FP_L_B) := Nat.mul_le_mul_right _ hrc
  have hbt : bl.lay.btmpBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
  have heq1 : r * (8 * FP_L_B * k) + c * (8 * FP_L_B) + 8 * FP_L_B = (r * k + c + 1) * (8 * FP_L_B) := by ring
  have heq2 : k * (8 * FP_L_B * k) = (k * k) * (8 * FP_L_B) := by ring
  simp only [FPLayout.bAddr, FPLayout.btmpBase, FPLayout.bStride] at hbt ⊢
  omega

private theorem dAddr_bounds_bkz {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {r : Nat} (hr : r < k) :
    bl.lay.bBase ≤ bl.lay.dAddr r ∧ bl.lay.dAddr r + 8 * FP_L_W ≤ bl.bkzBase := by
  have h1 : bl.lay.bBase ≤ bl.lay.dBase := by unfold FPLayout.dBase FPLayout.btmpBase; omega
  have h2 : (r + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, one_mul] at h2
  have h3 : bl.lay.dBase + k * (8 * FP_L_W) ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase; omega
  unfold FPLayout.dAddr; omega

private theorem muAddr_bounds_bkz {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a b : Nat} (ha : a < k) (hb : b < a) :
    bl.lay.bBase ≤ bl.lay.muAddr a b ∧ bl.lay.muAddr a b + 8 * FP_L_MU ≤ bl.bkzBase := by
  have h1 : bl.lay.bBase ≤ bl.lay.muBase := by
    unfold FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase; omega
  have htri : a * (a - 1) / 2 + b + 1 ≤ k * (k - 1) / 2 := by
    have hle : (a + 1) * a / 2 ≤ k * (k - 1) / 2 := Nat.div_le_div_right (Nat.mul_le_mul ha (by omega))
    have hstep : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
      have h2 : a * (a - 1) + 2 * a = (a + 1) * a := by cases a <;> simp <;> ring
      omega
    omega
  have hmul : (a * (a - 1) / 2 + b) * (8 * FP_L_MU) + 8 * FP_L_MU ≤ k * (k - 1) / 2 * (8 * FP_L_MU) := by
    have h := Nat.mul_le_mul_right (8 * FP_L_MU) htri
    rw [Nat.add_mul, one_mul] at h; exact h
  exact ⟨by unfold FPLayout.muAddr; omega,
         by unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muAddr FPLayout.muTriIdx; omega⟩

/-- Memory set modified by `fpbkz_run`: excludes `sb + 104`, `sb + 120`, and everything outside `[sb, bkzEnd)`. -/
def BkzRunMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (a : Nat) : Prop :=
  bl.BkzMod a ∧ a ≠ bl.lay.sb + 104 ∧ a ≠ bl.lay.sb + 120

private theorem enumMod_subset_bkzRunMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a : Nat} (ha : EnumMod bl a) : BkzRunMod bl a :=
  ⟨enumMod_subset_bkzMod bl ha,
   fun h => (enumMod_disjoint_sb104_120 bl).1 (h ▸ ha),
   fun h => (enumMod_disjoint_sb104_120 bl).2 (h ▸ ha)⟩

private theorem insMod_subset_bkzRunMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a : Nat} (ha : InsMod bl a) : BkzRunMod bl a :=
  ⟨insMod_subset_bkzMod bl ha,
   fun h => (insMod_disjoint_sb104_120 bl).1 (h ▸ ha),
   fun h => (insMod_disjoint_sb104_120 bl).2 (h ▸ ha)⟩

private theorem fplllMod_subset_bkzRunMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a : Nat} (ha : FPLLLMod bl.lay a) : BkzRunMod bl a :=
  ⟨bl.fplllMod_subset_bkzMod ha,
   fun h => bl.not_fplllMod_hdr104 (h ▸ ha),
   fun h => bl.not_fplllMod_hdr120 (h ▸ ha)⟩

private theorem bkzHdr_subset_bkzRunMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {off : Nat} (hoff : off < 8 * BKZ_EXTRA_WORDS) :
    BkzRunMod bl (bl.bkzBase + off) := by
  have hsb : bl.lay.sb + 256 ≤ bl.bkzBase := by
    have h1 : bl.lay.sb + 256 ≤ bl.lay.bBase := by unfold FPLayout.bBase FPLayout.tb; omega
    have h2 : bl.lay.bBase ≤ bl.bkzBase := by
      unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
        FPLayout.dBase FPLayout.btmpBase; omega
    omega
  exact ⟨bl.bkzRange_subset_bkzMod (by omega) (by unfold BkzLayout.bkzEnd; omega), by omega, by omega⟩

-- =====================================================================
-- 3. Single Position Step (`1416..1436`), Single Tour (`1416..1437`), Multi-Tour (`1411..1442`)
-- =====================================================================

-- =====================================================================
-- 3. AEPS25 1-Step Prefix Composition Bound (`LLL(k, m)` -> `SVP(m)`)
-- =====================================================================

private theorem sum_diff_prefix_suffix (m k : Nat) (hmk : m ≤ k) :
    2 * (∑ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val)) = m * (k - m) * k := by
  by_cases hkm : k = m
  · subst hkm; simp
  have h1 : ∀ u : Fin m, 2 * (∑ t : Fin (k - m), (m + t.val - u.val)) =
      (k - m) * (2 * (m - u.val) + (k - m - 1)) := by
    intro u
    have hsplit : ∑ t : Fin (k - m), (m + t.val - u.val) =
        ∑ t : Fin (k - m), ((m - u.val) + t.val) := by
      refine Finset.sum_congr rfl fun t _ => ?_; omega
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have htri : 2 * (∑ t : Fin (k - m), t.val) = (k - m) * (k - m - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun t => t) (k - m)]
      have h := Finset.sum_range_id_mul_two (k - m)
      omega
    rw [Nat.mul_add, htri]; ring
  rw [Finset.mul_sum]
  simp_rw [h1]
  rw [← Finset.mul_sum]
  have h2 : ∑ u : Fin m, (2 * (m - u.val) + (k - m - 1)) = m * k := by
    have hsplit : ∑ u : Fin m, (2 * (m - u.val) + (k - m - 1)) =
        2 * (∑ u : Fin m, (m - u.val)) + m * (k - m - 1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hrev : 2 * (∑ u : Fin m, (m - u.val)) = m * (m + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun u => m - u) m]
      have : ∀ n : Nat, 2 * (∑ u ∈ Finset.range n, (n - u)) = n * (n + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
          have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
          omega
      exact this m
    rw [hsplit, hrev]
    have : 1 ≤ k - m := by omega
    zify [hmk, this]; ring
  rw [h2]; ring

/-- AEPS25 1-step prefix determinant bound for `339/250`-LLL-reduced bases:
`(∏ u < m, gsSqQ B u)^(1/m) ≤ (339/250)^24 * |det B0|^(2/k)` for `m = min 16 k`, `2 ≤ k ≤ 64`. -/
private theorem lll_prefix_prod_le {k : Nat} (hk2 : 2 ≤ k) (hkMax : k ≤ 64)
    {B B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hsame : SameRowLat B B0)
    (inv : FPCholeskyInv B MU D k FP_P (339 / 250)) :
    let m := min 16 k
    (∏ u : Fin m, (gsSqQ B u.val (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤
      (339 / 250 : ℝ) ^ (24 : Nat) * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  intro m
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hmk : m ≤ k := by dsimp [m]; omega
  have hdet_pos : (0 : ℝ) < (|(Matrix.of B0).det| : ℝ) := by
    have : (0 : Int) < |(Matrix.of B0).det| := abs_pos.mpr hdet0
    exact_mod_cast this
  have hgs_pos : ∀ i (hi : i < k), (0 : ℝ) < (gsSqQ B i hi : ℝ) := fun i hi => by
    exact_mod_cast (bStar_props B inv.hdet i hi).2.1
  have hfull : ∏ i : Fin k, (gsSqQ B i.val i.isLt : ℝ) = (|(Matrix.of B0).det| : ℝ) ^ 2 := by
    have hq : ∏ i : Fin k, gsSqQ B i.val i.isLt = (((Matrix.of B0).det ^ 2 : Int) : ℚ) := by
      rw [← bD_eq_prod_gsSqQ B inv.hdet le_rfl, bD_gram_full_eq, det_sq_eq_of_sameRowLat_bkz hsame hdet0]
    have hR := congrArg (Rat.cast (K := ℝ)) hq
    rw [Rat.cast_prod, Rat.cast_intCast] at hR
    rw [hR, Int.cast_pow, sq_abs]
  set Pm : ℝ := ∏ u : Fin m, (gsSqQ B u.val (by omega) : ℝ)
  set Ps : ℝ := ∏ t : Fin (k - m), (gsSqQ B (m + t.val) (by omega) : ℝ)
  have hPm_pos : 0 < Pm := Finset.prod_pos fun u _ => hgs_pos u.val (by omega)
  have hPs_pos : 0 < Ps := Finset.prod_pos fun t _ => hgs_pos (m + t.val) (by omega)
  have hsplit_full : Pm * Ps = (|(Matrix.of B0).det| : ℝ) ^ 2 := by
    rw [← hfull]
    let f : Nat → ℝ := fun i => if hi : i < k then (gsSqQ B i hi : ℝ) else 1
    have h1 : ∏ i : Fin k, (gsSqQ B i.val i.isLt : ℝ) = ∏ i ∈ Finset.range k, f i := by
      rw [← Fin.prod_univ_eq_prod_range f k]
      exact Finset.prod_congr rfl fun i _ => by simp [f, i.isLt]
    have h2 : ∏ i ∈ Finset.range k, f i = (∏ i ∈ Finset.range m, f i) * (∏ t ∈ Finset.range (k - m), f (m + t)) := by
      conv_lhs => rw [show k = m + (k - m) by omega]
      exact Finset.prod_range_add f m (k - m)
    rw [h1, h2]
    congr 1
    · rw [← Fin.prod_univ_eq_prod_range f m]
      exact Finset.prod_congr rfl fun u _ => by simp [f, show u.val < k by omega]
    · rw [← Fin.prod_univ_eq_prod_range (fun t => f (m + t)) (k - m)]
      exact Finset.prod_congr rfl fun t _ => by simp [f, show m + t.val < k by omega]
  have hpair : Pm ^ (k - m) ≤
      (339 / 250 : ℝ) ^ (∑ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val)) * Ps ^ m := by
    have h1 : ∀ u : Fin m, ∀ t : Fin (k - m),
        (gsSqQ B u.val (by omega) : ℝ) ≤
          (339 / 250 : ℝ) ^ (m + t.val - u.val) * (gsSqQ B (m + t.val) (by omega) : ℝ) := by
      intro u t
      have hq := fp_gsSqQ_ratio inv (show u.val ≤ m + t.val by omega) (show m + t.val < k by omega)
      have hR := Rat.cast_le (K := ℝ).mpr hq
      push_cast at hR; exact hR
    have hprod_all :
        ∏ u : Fin m, ∏ t : Fin (k - m), (gsSqQ B u.val (by omega) : ℝ) ≤
        ∏ u : Fin m, ∏ t : Fin (k - m),
          ((339 / 250 : ℝ) ^ (m + t.val - u.val) * (gsSqQ B (m + t.val) (by omega) : ℝ)) := by
      have hprod_aux : ∀ {α : Type} [DecidableEq α] (s : Finset α) {f g : α → ℝ},
          (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
        intro α _ s f g hf hfg
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
            (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
                (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
            (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
            ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
      refine hprod_aux (Finset.univ : Finset (Fin m)) (fun u _ => Finset.prod_nonneg fun t _ => (hgs_pos _ _).le) fun u _ => ?_
      exact hprod_aux (Finset.univ : Finset (Fin (k - m))) (fun t _ => (hgs_pos _ _).le) (fun t _ => h1 u t)
    have hlhs : ∏ u : Fin m, ∏ _t : Fin (k - m), (gsSqQ B u.val (by omega) : ℝ) = Pm ^ (k - m) := by
      simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.prod_pow]
    have hrhs : ∏ u : Fin m, ∏ t : Fin (k - m),
          ((339 / 250 : ℝ) ^ (m + t.val - u.val) * (gsSqQ B (m + t.val) (by omega) : ℝ)) =
        (339 / 250 : ℝ) ^ (∑ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val)) * Ps ^ m := by
      simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hlhs, ← hrhs]; exact hprod_all
  have hsum_le : ∑ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val) ≤ 24 * (m * k) := by
    have hsum := sum_diff_prefix_suffix m k hmk
    have hkm_le : k - m ≤ 48 := by dsimp [m]; omega
    have hmul : m * (k - m) * k ≤ 48 * (m * k) := by
      rw [show 48 * (m * k) = m * 48 * k by ring]
      exact Nat.mul_le_mul_right k (Nat.mul_le_mul_left m hkm_le)
    omega
  have hpow_le : Pm ^ k ≤ (339 / 250 : ℝ) ^ (24 * (m * k)) * ((|(Matrix.of B0).det| : ℝ) ^ 2) ^ m := by
    have h1 : Pm ^ k = Pm ^ m * Pm ^ (k - m) := by
      rw [← pow_add, show m + (k - m) = k by omega]
    have h2 : ((|(Matrix.of B0).det| : ℝ) ^ 2) ^ m = Pm ^ m * Ps ^ m := by
      rw [← hsplit_full, mul_pow]
    rw [h1, h2]
    have halpha_le : (339 / 250 : ℝ) ^ (∑ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val)) ≤
        (339 / 250 : ℝ) ^ (24 * (m * k)) :=
      pow_le_pow_right₀ (by norm_num) hsum_le
    have hpair' : Pm ^ (k - m) ≤ (339 / 250 : ℝ) ^ (24 * (m * k)) * Ps ^ m :=
      hpair.trans (mul_le_mul_of_nonneg_right halpha_le (by positivity))
    calc Pm ^ m * Pm ^ (k - m)
        ≤ Pm ^ m * ((339 / 250 : ℝ) ^ (24 * (m * k)) * Ps ^ m) :=
          mul_le_mul_of_nonneg_left hpair' (by positivity)
      _ = (339 / 250 : ℝ) ^ (24 * (m * k)) * (Pm ^ m * Ps ^ m) := by ring
  have hmk_pos : (0 : ℝ) < ((m * k : Nat) : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have htake := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((m * k : Nat) : ℝ))
  have hlhs_rpow : (Pm ^ k) ^ ((1 : ℝ) / ((m * k : Nat) : ℝ)) = Pm ^ ((1 : ℝ) / (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPm_pos.le]
    congr 1; push_cast; field_simp [hm_pos.ne', hk_pos.ne']
  have hrhs_rpow :
      ((339 / 250 : ℝ) ^ (24 * (m * k)) * ((|(Matrix.of B0).det| : ℝ) ^ 2) ^ m) ^ ((1 : ℝ) / ((m * k : Nat) : ℝ)) =
      (339 / 250 : ℝ) ^ (24 : Nat) * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have he : ((24 * (m * k) : Nat) : ℝ) * (1 / ((m * k : Nat) : ℝ)) = ((24 : Nat) : ℝ) := by
        push_cast; field_simp [hm_pos.ne', hk_pos.ne']
      rw [he, Real.rpow_natCast]
    · rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
      congr 1; push_cast; field_simp [hm_pos.ne', hk_pos.ne']
  rw [hlhs_rpow, hrhs_rpow] at htake
  exact htake

/-- Combined numeric bound for 1-step Prefix AEPS (`m = min 16 k`, `2 ≤ k ≤ 64`):
`(1005/1000) * blichConst m * (339/250)^24 ≤ (686/10)^2`. -/
private theorem aeps_prefix_coeff_le {m : Nat} (hm2 : 2 ≤ m) (hm16 : m ≤ 16) :
    (1005 / 1000 : ℝ) * blichConst m * (339 / 250 : ℝ) ^ (24 : Nat) ≤ (70 : ℝ) ^ 2 := by
  have hb := blichConst_le_26 hm2 (by omega)
  have hnum : (blichNum26 m : ℝ) / 10000 ≤ 31542 / 10000 := by
    have : blichNum26 m ≤ 31542 := by interval_cases m <;> decide
    have hR : (blichNum26 m : ℝ) ≤ 31542 := by exact_mod_cast this
    linarith
  have hbl : blichConst m ≤ 31542 / 10000 := hb.trans hnum
  have hpow12 : (339 / 250 : ℝ) ^ (12 : Nat) ≤ 393 / 10 := by norm_num
  have hpow24 : (339 / 250 : ℝ) ^ (24 : Nat) ≤ (393 / 10 : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hpow12 2
    simpa [← pow_mul] using h1
  calc (1005 / 1000 : ℝ) * blichConst m * (339 / 250 : ℝ) ^ (24 : Nat)
      ≤ (1005 / 1000 : ℝ) * (31542 / 10000) * (393 / 10 : ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbl (by norm_num)) hpow24 (by positivity) (by norm_num)
    _ ≤ (70 : ℝ) ^ 2 := by norm_num

-- =====================================================================
-- 4. Certified `fpbkz_run` (`1406..1444`: 1-Step Prefix AEPS) & `run_fpbkz_main`
-- =====================================================================

/-- Full certified `fpbkz_run` (`1406..1444`): initial `FPLLL` + 1-step Prefix AEPS `FPEnum(0, min 16 k)`. -/
theorem run_fpbkz_run {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 339 / 250) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 192) (hp_eh : p.e_half = 77)
    {ret : Nat} (hk2 : 2 ≤ k) (hkMax : k ≤ 64) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fpbkz_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs bl.lay s)
    (htone : getS s (bl.lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (bl.lay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions s sf (cyBkzRun k) (cyBkzRun k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (BkzRunMod bl) ∧
      SameRowLat Bf B0 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      (bD (gramMat Bf) 1 : ℝ) ≤ (70 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (bl.lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hk1 := bl.lay.hk1
  have hk512 : k ≤ 64 := bl.lay.hkN
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hra_w := bl.hdr_word_ok (w := 0) (by decide)
  have htour_w := bl.hdr_word_ok (w := 2) (by decide)
  have hpos_w := bl.hdr_word_ok (w := 3) (by decide)
  have hm_w := bl.hdr_word_ok (w := 4) (by decide)
  have hslot20_ok : BufOk regions (bl.lay.slot 20) FP_L_W true := by simpa using bl.lay.slot_ok (idx := 20) (w := 1) (by decide)
  have hlt20 : bl.lay.slot 20 + 8 * FP_L_W ≤ bl.bkzBase := by
    have ha : bl.lay.slot 20 + 8 * FP_L_W ≤ bl.lay.bBase := by unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
    have hb : bl.lay.bBase ≤ bl.bkzBase := by
      unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
        FPLayout.dBase FPLayout.btmpBase; omega
    omega
  -- 1406..1408: save ra, call initial fplll_run (ret = 1409)
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1406)
    (by omega) hpc dec_1406
    (pc_jal_fwd (idx := 1406) (off := 156) (target := 1445) (by decide) (by decide)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_b hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1407) (addr := bl.bkzBase + OFF_RA_RUN) (by omega) hpc1 dec_1407
    (by rw [hx28_1', show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hra_w.1 hra_w.2.1 hra_w.2.2
  have hregs2 := FPRegs.of_sregs (fun r _ => hr2 r) hregs1
  obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_jal_ex (regions := regions) (s := s2)
    (idx := 1408) (target := lbl_fplll_run) (rd := .x1) (by omega) hpc2 dec_1408
    (pc_jal_bwd (idx := 1408) (off := 2095388) (target := 967) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs3 := fpRegs_of_ne_b hr3 (by simp [IsSReg]) hregs2
  have hmem2_1 : MemExcept s1 s2 (fun a => a = bl.bkzBase + OFF_RA_RUN) := fun a ha hn => hfr2 a ha hn
  have hmem3_s : MemExcept s s3 (fun a => a = bl.bkzBase + OFF_RA_RUN) :=
    (MemExcept.of_mem_eq hm1 _).trans (hmem2_1.trans (MemExcept.of_mem_eq hm3 _))
  have hRA3 : rdW s3 (bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [rdW_of_mem_eq hm3, hwr2, hr1 .x1 (by decide) (by decide) (by decide), hra]
  have hrows0_616 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 192 := fun r hr =>
    (hrows0 r hr).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  have hphi0 := hadamard_lllPhi_bound_616 p B0 hdet0 hrows0_616 hk2
  rw [hp_eh] at hphi0
  obtain ⟨s4, B1, MU1, D1, r4, hpc4, hregs4, hmem4, htone4, hsame1, inv1, _, hB4, hD4, hMU4⟩ :=
    run_fplll_run bl.lay p B0 (maxSwaps := maxSwaps616 k) (ret := 1409) hk2 (by omega) hdet0
      (fun r hr => hp_M ▸ hrows0_616 r hr) hphi0 hpc3 hx1_3 hregs3
      (by rw [hmem3_s.getS_eq hslot20_ok.lt_pow64 (fun w hw heq => by unfold OFF_RA_RUN at heq; omega)]; exact htone)
      (fun r c hr hc => by
        have hb := bAddr_bounds_bkz bl hr hc
        rw [hmem3_s.getS_eq (bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw heq => by unfold OFF_RA_RUN at heq; omega)]
        exact hB_mem r c hr hc)
  rw [hp_alpha] at inv1
  -- 1409..1415: OFF_TOUR := 0; tour = 0 < 16; OFF_POS := 0 -> 1416
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := call_get_bkz_base bl.lay hk1 (idx := 1409)
    (by omega) hpc4 dec_1409
    (pc_jal_fwd (idx := 1409) (off := 144) (target := 1445) (by decide) (by decide)) hregs4
  have hregs5 := fpRegs_of_get_bkz_base_b hr5 hregs4
  have hx28_5' : s5.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_5]; rfl
  obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5)
    (idx := 1410) (addr := bl.bkzBase + OFF_TOUR) (by omega) hpc5 dec_1410
    (by rw [hx28_5', show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    htour_w.1 htour_w.2.1 htour_w.2.2
  have hregs6 := FPRegs.of_sregs (fun r _ => hr6 r) hregs5
  obtain ⟨t1, rt1, hpct1, hmt1, hx28_t1, hrt1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1411)
    (by omega) hpc6 dec_1411
    (pc_jal_fwd (idx := 1411) (off := 136) (target := 1445) (by decide) (by decide)) hregs6
  have hregst1 := fpRegs_of_get_bkz_base_b hrt1 hregs6
  have hx28_t1' : t1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_t1]; rfl
  obtain ⟨t2, rt2, hpct2, hmt2, hx5_t2, hrt2⟩ := step_ld_ex (regions := regions) (s := t1)
    (idx := 1412) (addr := bl.bkzBase + OFF_TOUR) (by omega) hpct1 dec_1412
    (by rw [hx28_t1', show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    htour_w.toRead.1 htour_w.toRead.2.1 htour_w.toRead.2.2 (by decide)
  have hregst2 := fpRegs_of_ne_b hrt2 (by simp [IsSReg]) hregst1
  obtain ⟨t3, rt3, hpct3, hmt3, hx6_t3, hrt3⟩ := step_addi_nat_ex (regions := regions) (s := t2)
    (idx := 1413) (rd := .x6) (rs1 := .x0) (a := 0) (off := 16) (imm := 16)
    (by omega) hpct2 dec_1413 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregst3 := fpRegs_of_ne_b hrt3 (by simp [IsSReg]) hregst2
  obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_br_ex (regions := regions) (s := t3)
    (idx := 1414) (target := 1415) (by omega) hpct3 dec_1414 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]
        rw [hrt3 .x5 (by decide), hx5_t2, rdW_of_mem_eq hmt1, hwr6, getReg_x0, hx6_t3,
            show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
            show (0 + 16 : Nat) = 16 by decide, bv64_bge_false_of_lt (by decide) (by decide), hpct3, pc_add4]; rfl)
  have hregst4 := FPRegs.of_sregs (fun r _ => hrt4 r) hregst3
  obtain ⟨t5, rt5, hpct5, hwr_t5, hfr_t5, hrt5⟩ := step_sd_ex (regions := regions) (s := t4)
    (idx := 1415) (addr := bl.bkzBase + OFF_POS) (by omega) hpct4 dec_1415
    (by rw [(hrt4 .x28).trans ((hrt3 .x28 (by decide)).trans ((hrt2 .x28 (by decide)).trans hx28_t1')),
            show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hpos_w.1 hpos_w.2.1 hpos_w.2.2
  have hregst5 := FPRegs.of_sregs (fun r _ => hrt5 r) hregst4
  have hmem_t5_s4 : MemExcept s4 t5 (fun a => a = bl.bkzBase + OFF_TOUR ∨ a = bl.bkzBase + OFF_POS) := by
    have h6_4 : MemExcept s4 s6 (fun a => a = bl.bkzBase + OFF_TOUR) :=
      (MemExcept.of_mem_eq hm5 _).trans (fun a ha hn => hfr6 a ha hn)
    have ht4_6 : t4.mem = s6.mem := hmt4.trans (hmt3.trans (hmt2.trans hmt1))
    have ht5_t4 : MemExcept t4 t5 (fun a => a = bl.bkzBase + OFF_POS) := fun a ha hn => hfr_t5 a ha hn
    exact (h6_4.mono fun _ h => Or.inl h).trans
      ((MemExcept.of_mem_eq ht4_6 _).trans (ht5_t4.mono fun _ h => Or.inr h))
  have hRA_t5 : rdW t5 (bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem_t5_s4 _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega)
          (by unfold OFF_RA_RUN OFF_TOUR OFF_POS; omega),
        hmem4 _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (bl.fplllMod_disjoint_bkz (by omega)), hRA3]
  -- 1416..1425: pos = 0, m = min 16 k, call fpbkz_enum(0, m)
  set m := min 16 k
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hm16 : m ≤ 16 := by dsimp [m]; omega
  have hstop : 0 + m ≤ k := by dsimp [m]; omega
  obtain ⟨hgs_ub, hgs_ratio_all, hB_sq⟩ := bkz_lll_bounds hk1 hk512 hdet0 hrows0 hsame1 inv1
  obtain ⟨p1, rp1, hpcp1, hmp1, hx28_p1, hrp1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1416)
    (by omega) hpct5 dec_1416
    (pc_jal_fwd (idx := 1416) (off := 116) (target := 1445) (by decide) (by decide)) hregst5
  have hregsp1 := fpRegs_of_get_bkz_base_b hrp1 hregst5
  have hx28_p1' : p1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_p1]; rfl
  obtain ⟨p2, rp2, hpcp2, hmp2, hx10_p2, hrp2⟩ := step_ld_ex (regions := regions) (s := p1)
    (idx := 1417) (addr := bl.bkzBase + OFF_POS) (by omega) hpcp1 dec_1417
    (by rw [hx28_p1', show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
  have hregsp2 := fpRegs_of_ne_b hrp2 (by simp [IsSReg]) hregsp1
  have hx10_0 : p2.getReg .x10 = BitVec.ofNat 64 0 := by
    rw [hx10_p2, rdW_of_mem_eq hmp1, hwr_t5, getReg_x0]
  obtain ⟨p3, rp3, hpcp3, hmp3, hx6_p3, hrp3⟩ := step_addi_neg1_ex (regions := regions) (s := p2)
    (idx := 1418) (rd := .x6) (rs1 := .x8) (a := k) (by omega) hpcp2 dec_1418 hregsp2.hx8
    (by omega) (by omega) (by decide)
  have hregsp3 := fpRegs_of_ne_b hrp3 (by simp [IsSReg]) hregsp2
  obtain ⟨p4, rp4, hpcp4, hmp4, hrp4⟩ := step_br_ex (regions := regions) (s := p3)
    (idx := 1419) (target := 1420) (by omega) hpcp3 dec_1419 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hrp3 .x10 (by decide), hx10_0, hx6_p3,
          bv64_bge_false_of_lt (by omega) (by omega), hpcp3, pc_add4]; rfl)
  have hregsp4 := FPRegs.of_sregs (fun r _ => hrp4 r) hregsp3
  obtain ⟨p5, rp5, hpcp5, hmp5, hx11_p5, hrp5⟩ := step_sub_bv_ex (regions := regions) (s := p4)
    (idx := 1420) (rd := .x11) (rs1 := .x8) (rs2 := .x10) (by omega) hpcp4 dec_1420 (by decide)
    hregsp4.hx8 ((hrp4 .x10).trans ((hrp3 .x10 (by decide)).trans hx10_0))
  have hregsp5 := fpRegs_of_ne_b hrp5 (by simp [IsSReg]) hregsp4
  have hx11_k : p5.getReg .x11 = BitVec.ofNat 64 k := by
    rw [hx11_p5]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  obtain ⟨p6, rp6, hpcp6, hmp6, hx6_p6, hrp6⟩ := step_addi_nat_ex (regions := regions) (s := p5)
    (idx := 1421) (rd := .x6) (rs1 := .x0) (a := 0) (off := 16) (imm := 16)
    (by omega) hpcp5 dec_1421 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregsp6 := fpRegs_of_ne_b hrp6 (by simp [IsSReg]) hregsp5
  have hm_step : ∃ p7 : State, GuardedRunsLe regions p6 p7 2 2 ∧
      p7.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_m_ok) ∧ p7.mem = p6.mem ∧
      FPRegs bl.lay p7 ∧
      p7.getReg .x28 = BitVec.ofNat 64 bl.bkzBase ∧
      p7.getReg .x10 = BitVec.ofNat 64 0 ∧
      p7.getReg .x11 = BitVec.ofNat 64 m := by
    have hx28_6 : p6.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
      (hrp6 .x28 (by decide)).trans ((hrp5 .x28 (by decide)).trans ((hrp4 .x28).trans
        ((hrp3 .x28 (by decide)).trans ((hrp2 .x28 (by decide)).trans hx28_p1'))))
    have hx10_6 : p6.getReg .x10 = BitVec.ofNat 64 0 :=
      (hrp6 .x10 (by decide)).trans ((hrp5 .x10 (by decide)).trans ((hrp4 .x10).trans
        ((hrp3 .x10 (by decide)).trans hx10_0)))
    have hx11_6 : p6.getReg .x11 = BitVec.ofNat 64 k := (hrp6 .x11 (by decide)).trans hx11_k
    by_cases hlt16 : k < 16
    · have hm_eq : m = k := by dsimp [m]; omega
      obtain ⟨p7, rp7, hpcp7, hmp7, hrp7⟩ := step_br_ex (regions := regions) (s := p6)
        (idx := 1422) (target := 1424) (by omega) hpcp6 dec_1422 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx11_6, hx6_p6, show (0 + 16 : Nat) = 16 by decide,
              bv64_slt_true_of_lt hlt16 (by decide), hpcp6]
            simp only [↓reduceIte]
            exact congrArg p6.setPC (pc_branch_fwd (idx := 1422) (off := 8) (target := 1424) (by decide) (by decide)))
      exact ⟨p7, (GuardedRunsLe.of_exact rp7).mono (by decide) (by decide), hpcp7, hmp7,
        FPRegs.of_sregs (fun r _ => hrp7 r) hregsp6, (hrp7 .x28).trans hx28_6, (hrp7 .x10).trans hx10_6,
        by rw [hm_eq]; exact (hrp7 .x11).trans hx11_6⟩
    · have hm_eq : m = 16 := by dsimp [m]; omega
      obtain ⟨p6b, rp6b, hpcp6b, hmp6b, hrp6b⟩ := step_br_ex (regions := regions) (s := p6)
        (idx := 1422) (target := 1423) (by omega) hpcp6 dec_1422 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx11_6, hx6_p6, show (0 + 16 : Nat) = 16 by decide,
              bv64_slt_false_of_ge (by omega) (by omega), hpcp6]
            simp only [Bool.false_eq_true, ite_false, pc_add4])
      have hregsp6b := FPRegs.of_sregs (fun r _ => hrp6b r) hregsp6
      obtain ⟨p7, rp7, hpcp7, hmp7, hx11_7, hrp7⟩ := step_addi_nat_ex (regions := regions) (s := p6b)
        (idx := 1423) (rd := .x11) (rs1 := .x6) (a := 16) (off := 0) (imm := 0)
        (by omega) hpcp6b dec_1423 (by rw [hrp6b .x6, hx6_p6]) (by decide) rfl (by decide)
      exact ⟨p7, ((GuardedRunsLe.of_exact rp6b).thenDo (GuardedRunsLe.of_exact rp7)).mono (by decide) (by decide),
        hpcp7, hmp7.trans hmp6b, fpRegs_of_ne_b hrp7 (by simp [IsSReg]) hregsp6b,
        (hrp7 .x28 (by decide)).trans ((hrp6b .x28).trans hx28_6),
        (hrp7 .x10 (by decide)).trans ((hrp6b .x10).trans hx10_6),
        by rw [hm_eq, hx11_7]⟩
  obtain ⟨p7, rp7, hpcp7, hmp7, hregsp7, hx28_p7, hx10_p7, hx11_p7⟩ := hm_step
  obtain ⟨p8, rp8, hpcp8, hwr_p8, hfr_p8, hrp8⟩ := step_sd_ex (regions := regions) (s := p7)
    (idx := 1424) (addr := bl.bkzBase + OFF_M) (by omega) hpcp7 dec_1424
    (by rw [hx28_p7, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.1 hm_w.2.1 hm_w.2.2
  have hregsp8 := FPRegs.of_sregs (fun r _ => hrp8 r) hregsp7
  obtain ⟨p9, rp9, hpcp9, hmp9, hx1_p9, hrp9⟩ := step_jal_ex (regions := regions) (s := p8)
    (idx := 1425) (target := lbl_fpbkz_enum) (rd := .x1) (by omega) hpcp8 dec_1425
    (pc_jal_fwd (idx := 1425) (off := 108) (target := 1452) (by decide) (by decide)) (by decide)
  have hregsp9 := fpRegs_of_ne_b hrp9 (by simp [IsSReg]) hregsp8
  have hmeq_p7_t5 : p7.mem = t5.mem := hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))))
  have hmem_p8_p7 : MemExcept p7 p8 (fun a => a = bl.bkzBase + OFF_M) := fun a ha hn => hfr_p8 a ha hn
  have hmem_p9_t5 : MemExcept t5 p9 (fun a => a = bl.bkzBase + OFF_M) :=
    (MemExcept.of_mem_eq hmeq_p7_t5 _).trans (hmem_p8_p7.trans (MemExcept.of_mem_eq hmp9 _))
  have hmem_p9_s4 : MemExcept s4 p9 (fun a => a = bl.bkzBase + OFF_TOUR ∨ a = bl.bkzBase + OFF_POS ∨ a = bl.bkzBase + OFF_M) :=
    (hmem_t5_s4.mono fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)).trans
      (hmem_p9_t5.mono fun _ h => Or.inr (Or.inr h))
  -- Call run_fpbkz_enum(0, m)
  obtain ⟨p10, found, best_c, rp10, hpcp10, hregsp10, hmemp10, hx10_p10, hP10, hM10, hf01, hf1, hf0⟩ :=
    run_fpbkz_enum bl hk512 inv1 hm2 hm16 hstop (ret := 1426) (by omega) hgs_ub (hgs_ratio_all 0 (by omega))
      hpcp9 hx1_p9 ((hrp9 .x10 (by decide)).trans ((hrp8 .x10).trans hx10_p7))
      ((hrp9 .x11 (by decide)).trans ((hrp8 .x11).trans hx11_p7)) hregsp9
      (fun r hr => by
        have hd := dAddr_bounds_bkz bl hr
        rw [hmem_p9_s4.getS_eq (bl.lay.dAddr_ok hr).lt_pow64 (fun w hw h => by
          rcases h with h | h | h
          · unfold OFF_TOUR at h; omega
          · unfold OFF_POS at h; omega
          · unfold OFF_M at h; omega)]
        exact hD4 r hr)
      (fun a b ha hb => by
        have hmu := muAddr_bounds_bkz bl ha hb
        rw [hmem_p9_s4.getS_eq (bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw h => by
          rcases h with h | h | h
          · unfold OFF_TOUR at h; omega
          · unfold OFF_POS at h; omega
          · unfold OFF_M at h; omega)]
        exact hMU4 a b ha hb)
  have hRA10 : rdW p10 (bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmemp10 _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (enumMod_disjoint_hdr_run bl).1,
        hmem_p9_t5 _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_RUN OFF_M; omega), hRA_t5]
  have hB10 : ∀ r c (hr : r < k) (hc : c < k), getS p10 (bl.lay.bAddr r c) FP_L_B = B1 ⟨r, hr⟩ ⟨c, hc⟩ := by
    intro r c hr hc
    have hb := bAddr_bounds_bkz bl hr hc
    rw [hmemp10.getS_eq (bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
          rcases enumMod_lt_bBase_or_bkz bl h with hlt | hge <;> omega),
        hmem_p9_s4.getS_eq (bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
          rcases h with h | h | h
          · unfold OFF_TOUR at h; omega
          · unfold OFF_POS at h; omega
          · unfold OFF_M at h; omega)]
    exact hB4 r c hr hc
  -- 1426..1432: branch on found = 0 vs found = 1, jumping directly to lbl_bkz_run_done (1442)
  have hpref_prod := lll_prefix_prod_le hk2 hkMax hdet0 hsame1 inv1
  have hcoeff := aeps_prefix_coeff_le hm2 hm16
  have hbl_nn : (0 : ℝ) ≤ blichConst m := by have := one_le_blichConst hm2 (by omega); linarith
  have hdet0_nn : (0 : ℝ) ≤ (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by positivity
  have hmid : ∃ (s7 : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions p10 s7 (cyInsert k 16 + 20) (cyInsert k 16 + 20) ∧
      s7.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_run_done) ∧
      FPRegs bl.lay s7 ∧
      MemExcept p10 s7 (BkzRunMod bl) ∧
      rdW s7 (bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      SameRowLat Bf B0 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      (bD (gramMat Bf) 1 : ℝ) ≤ (70 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS s7 (bl.lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) := by
    rcases hf01 with rfl | rfl
    · -- found = 0: BEQ -> 1432 -> JAL x0, +40 -> 1442 (lbl_bkz_run_done)
      obtain ⟨q1, rq1, hpcq1, hmq1, hrq1⟩ := step_br_ex (regions := regions) (s := p10)
        (idx := 1426) (target := 1432) (by omega) hpcp10 dec_1426 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx10_p10, getReg_x0, show (BitVec.ofNat 64 0 == 0#64) = true by decide]
            simp only [↓reduceIte, hpcp10]
            exact congrArg p10.setPC (pc_branch_fwd (idx := 1426) (off := 24) (target := 1432) (by decide) (by decide)))
      obtain ⟨q2, rq2, hpcq2, hmq2, hrq2⟩ := step_j_ex (regions := regions) (s := q1)
        (idx := 1432) (target := lbl_bkz_run_done) (off := 40) (by omega) hpcq1 dec_1432
        (pc_jal_fwd (idx := 1432) (off := 40) (target := 1442) (by decide) (by decide))
      have hbD1 : (bD (gramMat B1) 1 : ℝ) ≤ (70 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
        have hgs0 : (bD (gramMat B1) 1 : ℝ) = (gsSqQ B1 0 (by omega) : ℝ) := by
          have hq : (bD (gramMat B1) 1 : ℚ) = gsSqQ B1 0 (by omega) := by
            rw [bD_eq_prod_gsSqQ B1 inv1.hdet (by omega), Fin.prod_univ_one]; rfl
          exact_mod_cast hq
        rw [hgs0]
        have hf0' := hf0 rfl
        simp only [Nat.zero_add] at hf0'
        have h1 : (gsSqQ B1 0 (by omega) : ℝ) ≤
            (1005 / 1000 : ℝ) * blichConst m *
              ((339 / 250 : ℝ) ^ (24 : Nat) * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) :=
          hf0'.trans (mul_le_mul_of_nonneg_left hpref_prod (mul_nonneg (by norm_num) hbl_nn))
        calc (gsSqQ B1 0 (by omega) : ℝ)
            ≤ ((1005 / 1000 : ℝ) * blichConst m * (339 / 250 : ℝ) ^ (24 : Nat)) *
                (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by linarith
          _ ≤ (70 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoeff hdet0_nn
      have hmeq : q2.mem = p10.mem := hmq2.trans hmq1
      exact ⟨q2, B1, ((GuardedRunsLe.of_exact rq1).thenDo (GuardedRunsLe.of_exact rq2)).mono (by omega) (by omega),
        hpcq2, FPRegs.of_sregs (fun r _ => (hrq2 r).trans (hrq1 r)) hregsp10,
        MemExcept.of_mem_eq hmeq _, by rw [rdW_of_mem_eq hmeq]; exact hRA10,
        hsame1, inv1.hdet, hbD1, fun r c hr hc => by rw [getS_of_mem_eq hmeq]; exact hB10 r c hr hc⟩
    · -- found = 1: BEQ not taken -> fpbkz_insert(0, m) -> 1431: JAL x0, +44 -> 1442
      obtain ⟨hnz, hc_max, hc_sum, hc_mem, hproj_le⟩ := hf1 rfl
      obtain ⟨q1, rq1, hpcq1, hmq1, hrq1⟩ := step_br_ex (regions := regions) (s := p10)
        (idx := 1426) (target := 1427) (by omega) hpcp10 dec_1426 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx10_p10, getReg_x0, show (BitVec.ofNat 64 1 == 0#64) = false by decide]
            simp only [Bool.false_eq_true, ite_false, hpcp10, pc_add4])
      have hregsq1 := FPRegs.of_sregs (fun r _ => hrq1 r) hregsp10
      obtain ⟨q2, rq2, hpcq2, hmq2, hx28_q2, hrq2⟩ := call_get_bkz_base bl.lay hk1 (idx := 1427)
        (by omega) hpcq1 dec_1427
        (pc_jal_fwd (idx := 1427) (off := 72) (target := 1445) (by decide) (by decide)) hregsq1
      have hregsq2 := fpRegs_of_get_bkz_base_b hrq2 hregsq1
      have hx28_q2' : q2.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_q2]; rfl
      obtain ⟨q3, rq3, hpcq3, hmq3, hx10_q3, hrq3⟩ := step_ld_ex (regions := regions) (s := q2)
        (idx := 1428) (addr := bl.bkzBase + OFF_POS) (by omega) hpcq2 dec_1428
        (by rw [hx28_q2', show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
      have hregsq3 := fpRegs_of_ne_b hrq3 (by simp [IsSReg]) hregsq2
      obtain ⟨q4, rq4, hpcq4, hmq4, hx11_q4, hrq4⟩ := step_ld_ex (regions := regions) (s := q3)
        (idx := 1429) (addr := bl.bkzBase + OFF_M) (by omega) hpcq3 dec_1429
        (by rw [(hrq3 .x28 (by decide)).trans hx28_q2', show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
      have hregsq4 := fpRegs_of_ne_b hrq4 (by simp [IsSReg]) hregsq3
      obtain ⟨q5, rq5, hpcq5, hmq5, hx1_q5, hrq5⟩ := step_jal_ex (regions := regions) (s := q4)
        (idx := 1430) (target := lbl_fpbkz_insert) (rd := .x1) (by omega) hpcq4 dec_1430
        (pc_jal_fwd (idx := 1430) (off := 1348) (target := 1767) (by decide) (by decide)) (by decide)
      have hregsq5 := fpRegs_of_ne_b hrq5 (by simp [IsSReg]) hregsq4
      have hmeq5_10 : q5.mem = p10.mem := hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1)))
      obtain ⟨q6, B_ins, rq6, hpcq6, hregsq6, hmemq6, _, hBq6, hlat_ins, hdet_ins, _, hbD_ins_pos1, _⟩ :=
        run_fpbkz_insert bl hm2 hstop (by unfold BKZ_BETA; omega) (ret := 1431) (by omega) B1 inv1.hdet hB_sq best_c hnz hc_max hc_sum
          hpcq5 hx1_q5
          (by rw [hrq5 .x10 (by decide), hrq4 .x10 (by decide), hx10_q3, rdW_of_mem_eq (hmq2.trans hmq1)]; exact hP10)
          (by rw [hrq5 .x11 (by decide), hx11_q4, rdW_of_mem_eq (hmq3.trans (hmq2.trans hmq1))]; exact hM10)
          hregsq5
          (fun u => by rw [rdW_of_mem_eq hmeq5_10]; exact hc_mem u)
          (fun r c hr hc => by rw [getS_of_mem_eq hmeq5_10]; exact hB10 r c hr hc)
      obtain ⟨q7, rq7, hpcq7, hmq7, hrq7⟩ := step_j_ex (regions := regions) (s := q6)
        (idx := 1431) (target := lbl_bkz_run_done) (off := 44) (by omega) hpcq6 dec_1431
        (pc_jal_fwd (idx := 1431) (off := 44) (target := 1442) (by decide) (by decide))
      have hcy_ins : cyInsert k m ≤ cyInsert k 16 := by
        unfold cyInsert cyInsAbsLp cyInsOuter
        have h1 := Nat.mul_le_mul_right (cyInsNegCol k + 35) hm16
        have h2 := Nat.mul_le_mul_right (cyInsWhile k + 27) (show m - 1 ≤ 16 - 1 by omega)
        omega
      have hbD1 : (bD (gramMat B_ins) 1 : ℝ) ≤ (70 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
        have h1 : (bD (gramMat B_ins) 1 : ℚ) ≤ projSqNormQ B1 0 m hstop best_c := by
          have := hbD_ins_pos1
          simp only [Nat.zero_add, bD_zero, Int.cast_one, one_mul] at this
          exact this
        have h1R : (bD (gramMat B_ins) 1 : ℝ) ≤ (projSqNormQ B1 0 m hstop best_c : ℝ) := by exact_mod_cast h1
        have hproj' := hproj_le
        simp only [Nat.zero_add] at hproj'
        have h2 : (bD (gramMat B_ins) 1 : ℝ) ≤
            (1005 / 1000 : ℝ) * blichConst m *
              ((339 / 250 : ℝ) ^ (24 : Nat) * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) :=
          (h1R.trans hproj').trans
            (mul_le_mul_of_nonneg_left hpref_prod (mul_nonneg (by norm_num) hbl_nn))
        calc (bD (gramMat B_ins) 1 : ℝ)
            ≤ ((1005 / 1000 : ℝ) * blichConst m * (339 / 250 : ℝ) ^ (24 : Nat)) *
                (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by linarith
          _ ≤ (70 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoeff hdet0_nn
      have hRAq7 : rdW q7 (bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) := by
        rw [rdW_of_mem_eq hmq7,
            hmemq6 _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (insMod_disjoint_hdr_run bl).1,
            rdW_of_mem_eq hmeq5_10, hRA10]
      have hr_ins := (GuardedRunsLe.of_exact rq1).thenDo rq2 |>.thenDo (GuardedRunsLe.of_exact rq3)
        |>.thenDo (GuardedRunsLe.of_exact rq4) |>.thenDo (GuardedRunsLe.of_exact rq5)
        |>.thenDo rq6 |>.thenDo (GuardedRunsLe.of_exact rq7)
      exact ⟨q7, B_ins, hr_ins.mono (by omega) (by omega),
        hpcq7, FPRegs.of_sregs (fun r _ => hrq7 r) hregsq6,
        (MemExcept.of_mem_eq hmeq5_10 _).trans ((hmemq6.mono fun _ h => insMod_subset_bkzRunMod bl h).trans (MemExcept.of_mem_eq hmq7 _)),
        hRAq7, sameRowLat_trans hlat_ins hsame1, hdet_ins, hbD1,
        fun r c hr hc => by rw [getS_of_mem_eq hmq7]; exact hBq6 r c hr hc⟩
  obtain ⟨s7, Bf, rmid, hpc7, hregs7, hmem7, hRA7, hsamef, hdetf, hbD1_bound, hB7⟩ := hmid
  -- 1442..1444: restore ra and return
  obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := call_get_bkz_base bl.lay hk1 (idx := 1442)
    (by omega) hpc7 dec_1442
    (pc_jal_fwd (idx := 1442) (off := 12) (target := 1445) (by decide) (by decide)) hregs7
  have hregs8 := fpRegs_of_get_bkz_base_b hr8 hregs7
  have hx28_8' : s8.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_8]; rfl
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 1443) (addr := bl.bkzBase + OFF_RA_RUN) (by omega) hpc8 dec_1443
    (by rw [hx28_8', show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hra_w.toRead.1 hra_w.toRead.2.1 hra_w.toRead.2.2 (by decide)
  have hregs9 := fpRegs_of_ne_b hr9 (by simp [IsSReg]) hregs8
  obtain ⟨sf, r10, hpcf, hm10, hr10⟩ := step_ret_reg_ex (regions := regions) (s := s9)
    (idx := 1444) (target := ret) (rs1 := .x1) (by omega) hpc9 dec_1444
    (by rw [hx1_9, rdW_of_mem_eq hm8, hRA7]) hret
  have hregsf := FPRegs.of_sregs (fun r _ => hr10 r) hregs9
  have hmeq_f_7 : sf.mem = s7.mem := hm10.trans (hm9.trans hm8)
  have hmem_all : MemExcept s sf (BkzRunMod bl) :=
    (((hmem3_s.mono fun a ha => by subst ha; exact bkzHdr_subset_bkzRunMod bl (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS; decide)).trans
      (hmem4.mono fun _ h => fplllMod_subset_bkzRunMod bl h)).trans
      (hmem_p9_s4.mono fun a ha => by
        rcases ha with rfl | rfl | rfl
        · exact bkzHdr_subset_bkzRunMod bl (by unfold OFF_TOUR BKZ_EXTRA_WORDS; decide)
        · exact bkzHdr_subset_bkzRunMod bl (by unfold OFF_POS BKZ_EXTRA_WORDS; decide)
        · exact bkzHdr_subset_bkzRunMod bl (by unfold OFF_M BKZ_EXTRA_WORDS; decide))).trans
      ((hmemp10.mono fun _ h => enumMod_subset_bkzRunMod bl h).trans
        (hmem7.trans (MemExcept.of_mem_eq hmeq_f_7 _)))
  have hr_pre :=
    r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
    |>.thenDo r4 |>.thenDo r5 |>.thenDo (GuardedRunsLe.of_exact r6)
    |>.thenDo rt1 |>.thenDo (GuardedRunsLe.of_exact rt2) |>.thenDo (GuardedRunsLe.of_exact rt3)
    |>.thenDo (GuardedRunsLe.of_exact rt4) |>.thenDo (GuardedRunsLe.of_exact rt5)
  have hr_pos :=
    rp1.thenDo (GuardedRunsLe.of_exact rp2) |>.thenDo (GuardedRunsLe.of_exact rp3)
    |>.thenDo (GuardedRunsLe.of_exact rp4) |>.thenDo (GuardedRunsLe.of_exact rp5)
    |>.thenDo (GuardedRunsLe.of_exact rp6) |>.thenDo rp7 |>.thenDo (GuardedRunsLe.of_exact rp8)
    |>.thenDo (GuardedRunsLe.of_exact rp9) |>.thenDo rp10
  have hr_post := rmid.thenDo r8 |>.thenDo (GuardedRunsLe.of_exact r9) |>.thenDo (GuardedRunsLe.of_exact r10)
  have hr_tot : GuardedRunsLe regions s sf (cyBkzRun k) (cyBkzRun k) :=
    ((hr_pre.thenDo hr_pos).thenDo hr_post).mono (by unfold cyBkzRun; omega) (by unfold cyBkzRun; omega)
  exact ⟨sf, Bf, hr_tot, hpcf, hregsf, hmem_all, hsamef, hdetf, hbD1_bound,
    fun r c hr hc => by rw [getS_of_mem_eq hmeq_f_7]; exact hB7 r c hr hc⟩

/-- Full certified 1-step Prefix AEPS25 program entrypoint (`0` -> `1321..1405` calling `1406..1444`). -/
theorem run_fpbkz_main {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 339 / 250) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 192) (hp_eh : p.e_half = 77)
    (hkMax : k ≤ 64) {s0 : State}
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hout_fit : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
      (bD (gramMat Bf) 1 : ℝ) ≤ (70 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) →
      ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ Bf ⟨0, by have := bl.lay.hk1; omega⟩ c ∧
        Bf ⟨0, by have := bl.lay.hk1; omega⟩ c < 2 ^ (64 * outL - 1))
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 bl.lay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 bl.lay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 bl.lay.sb)
    (hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (bl.lay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions s0 sf (cyBkzMain k inL outL) (cyBkzMain k inL outL) ∧
      fetch image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧
      sf.getReg .x10 = 0#64 ∧
      SameRowLat Bf B0 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      (bD (gramMat Bf) 1 : ℝ) ≤ (70 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ∧
      (∀ c (hc : c < k), getS sf (bl.lay.outBase + 8 * (c * outL)) outL = Bf ⟨0, by have := bl.lay.hk1; omega⟩ ⟨c, hc⟩) := by
  have hk1 := bl.lay.hk1
  have hk512 : k ≤ 64 := bl.lay.hkN
  have hsb_lt := bl.lay.sb_lt_pow64
  obtain ⟨u2, ru2, hpcu2, hregs_u2, hx5_u2, h104_u2, h120_u2, htone_u2, hB0_u2⟩ :=
    run_fplll_prologue bl.lay p B0 hpc hx10 hx11 hx12 hx13 hx14 hx15 hin_mem
  have hmid : ∃ (v1 : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions u2 v1 (2 + cyBkzRun k) (2 + cyBkzRun k) ∧
      v1.pc = BitVec.ofNat 64 (4096 + 4 * lbl_out_start) ∧
      FPRegs bl.lay v1 ∧
      rdW v1 (bl.lay.sb + 104) = BitVec.ofNat 64 outL ∧
      rdW v1 (bl.lay.sb + 120) = BitVec.ofNat 64 bl.lay.outBase ∧
      SameRowLat Bf B0 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      (bD (gramMat Bf) 1 : ℝ) ≤ (70 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ∧
      (∀ c (hc : c < k), getS v1 (bl.lay.bAddr 0 c) FP_L_B = Bf ⟨0, by omega⟩ ⟨c, hc⟩) := by
    by_cases hk2 : k < 2
    · have hk_eq1 : k = 1 := by omega
      obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 1383) (target := 1385) (by omega) hpcu2 dec_1383 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hregs_u2.hx8, hx5_u2, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
              bv64_slt_true_of_lt hk2 (by decide), hpcu2]
            simp only [↓reduceIte]
            exact congrArg u2.setPC (pc_branch_fwd (idx := 1383) (off := 8) (target := 1385) (by decide) (by decide)))
      have hbD1_k1 : (bD (gramMat B0) 1 : ℝ) ≤ (70 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
        have h1 : bD (gramMat B0) 1 = (Matrix.of B0).det ^ 2 := by
          conv_lhs => rw [← hk_eq1]
          exact bD_gram_full_eq B0
        have hkR : (k : ℝ) = 1 := by exact_mod_cast hk_eq1
        rw [h1, hkR]
        have hcast : (((Matrix.of B0).det ^ 2 : Int) : ℝ) = (|(Matrix.of B0).det| : ℝ) ^ 2 := by
          push_cast; rw [sq_abs]
        rw [hcast, show (2 : ℝ) / (1 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
        exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
      exact ⟨v1, B0, (GuardedRunsLe.of_exact rv1).mono (by omega) (by omega), hpcv1,
        FPRegs.of_sregs (fun r _ => hrv1 r) hregs_u2,
        by rw [rdW_of_mem_eq hmv1]; exact h104_u2,
        by rw [rdW_of_mem_eq hmv1]; exact h120_u2,
        sameRowLat_refl B0, hdet0, hbD1_k1,
        fun c hc => by rw [getS_of_mem_eq hmv1]; exact hB0_u2 0 c (by omega) hc⟩
    · have hk2' : 2 ≤ k := by omega
      obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 1383) (target := 1384) (by omega) hpcu2 dec_1383 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hregs_u2.hx8, hx5_u2, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
              bv64_slt_false_of_ge hk2' (by omega), hpcu2]
            simp only [Bool.false_eq_true, ite_false, pc_add4])
      have hregs_u3 := FPRegs.of_sregs (fun r _ => hru3 r) hregs_u2
      obtain ⟨u4, ru4, hpcu4, hmu4, hx1_u4, hru4⟩ := step_jal_ex (regions := regions) (s := u3)
        (idx := 1384) (target := lbl_fpbkz_run) (rd := .x1) (by omega) hpcu3 dec_1384
        (pc_jal_fwd (idx := 1384) (off := 88) (target := 1406) (by decide) (by decide)) (by decide)
      have hregs_u4 := fpRegs_of_ne_b hru4 (by simp [IsSReg]) hregs_u3
      have hmeq4_2 : u4.mem = u2.mem := hmu4.trans hmu3
      obtain ⟨v1, Bf, rbkz, hpcv1, hregs_v1, hmem_v1, hlatf, hdetf, hbD1f, hBv1⟩ :=
        run_fpbkz_run bl p B0 hp_alpha hp_M hp_eh hk2' hkMax (ret := 1385) (by omega) hdet0 hrows0
          hpcu4 hx1_u4 hregs_u4
          (by rw [getS_of_mem_eq hmeq4_2]; exact htone_u2)
          (fun r c hr hc => by rw [getS_of_mem_eq hmeq4_2]; exact hB0_u2 r c hr hc)
      have hr := ((GuardedRunsLe.of_exact ru3).thenDo (GuardedRunsLe.of_exact ru4)).thenDo rbkz
      exact ⟨v1, Bf, hr.mono (by omega) (by omega), hpcv1, hregs_v1,
        by rw [hmem_v1 _ (by omega) (fun h => h.2.1 rfl), rdW_of_mem_eq hmeq4_2]; exact h104_u2,
        by rw [hmem_v1 _ (by omega) (fun h => h.2.2 rfl), rdW_of_mem_eq hmeq4_2]; exact h120_u2,
        hlatf, hdetf, hbD1f, fun c hc => hBv1 0 c (by omega) hc⟩
  obtain ⟨v1, Bf, rmid, hpcv1, hregs_v1, h104_v1, h120_v1, hlatf, hdetf, hbD1f, hBf0⟩ := hmid
  obtain ⟨sf, repi, hfetch, hx5, hx10, hout⟩ :=
    run_fplll_epilogue bl.lay p (Bf ⟨0, by omega⟩) (hout_fit Bf hlatf hdetf hbD1f)
      hpcv1 hregs_v1 h104_v1 h120_v1 hBf0
  exact ⟨sf, Bf, ((ru2.thenDo rmid).thenDo repi).mono (by unfold cyBkzMain; omega) (by unfold cyBkzMain; omega),
    hfetch, hx5, hx10, hlatf, hdetf, hbD1f, hout⟩

end HermiteSVP.Gen
