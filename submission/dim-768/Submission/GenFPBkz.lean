import Submission.GenFPBkzInsert
import Submission.GenFPBkzEnum

/-!
# Certified RV64IM Fixed-Point Cholesky BKZ-26 Solver (`fpbkz_run`, `1406..1444` & `run_fpbkz_main`)

Composes `run_fplll_prologue`, `run_fplll_run`, `run_fpbkz_enum`, `run_fpbkz_insert`, and
`run_fplll_epilogue` into the full certified BKZ-26 solver achieving:
- `SameRowLat Bf B0` and `(Matrix.of Bf).det ≠ 0`
- `(bD (gramMat Bf) 1 : ℝ) ≤ (736150000000 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))`
  for every `1 ≤ k ≤ 768` and every eligible input basis with `rowSqQ B0 r ≤ 2^297`.
-/

set_option exponentiation.threshold 1024

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP HermiteSVP.FPBkz

-- =====================================================================
-- 1. Pure BKZ-26 Mathematical Bridges
-- =====================================================================

private theorem pow_alpha_511_le_225 : (1341 / 1000 : ℚ) ^ 767 ≤ (2 : ℚ) ^ 326 := by
  have h1 : (1341 / 1000 : ℚ) ^ 64 ≤ 143034823 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 12
  have h3 : (143034823 : ℚ) ^ 12 ≤ (2 : ℚ) ^ 326 := by norm_num
  calc (1341 / 1000 : ℚ) ^ 767 ≤ (1341 / 1000 : ℚ) ^ 768 := pow_le_pow_right₀ (by norm_num) (by decide)
    _ = ((1341 / 1000 : ℚ) ^ 64) ^ 12 := by rw [← pow_mul]
    _ ≤ (143034823 : ℚ) ^ 12 := h2
    _ ≤ (2 : ℚ) ^ 326 := h3

private theorem pow_alpha_511_mul_513_le_234 :
    (769 : ℚ) * (1341 / 1000 : ℚ) ^ 767 ≤ (2 : ℚ) ^ 336 := by
  calc (769 : ℚ) * (1341 / 1000 : ℚ) ^ 767
      ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 326 := mul_le_mul (by norm_num) pow_alpha_511_le_225 (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 336 := by rw [← pow_add]

/-- From any LLL-reduced basis `B` of the same row lattice as `B0` (with `rowSqQ B0 r ≤ 2^297`),
derives the exact GSO, ratio, and row-norm bounds required by `run_fpbkz_enum` and `run_fpbkz_insert`. -/
private theorem bkz_lll_bounds {k : Nat} (hk1 : 1 ≤ k) (hk512 : k ≤ 768)
    {B B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 426)
    (hsame : SameRowLat B B0)
    (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000)) :
    (∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 752) ∧
    (∀ pos (hpos : pos < k) r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 752 * gsSqQ B pos hpos) ∧
    (∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 762) := by
  have halpha1 : (1 : ℚ) ≤ 1341 / 1000 := by norm_num
  have hgs_all := gsSqQ_le_of_sameRowLat_lll hk1 B B0 inv.hdet hdet0 hsame halpha1 hrows0 inv.hlov
  have hpow_le : ∀ t, t ≤ 767 → (1341 / 1000 : ℚ) ^ t ≤ (2 : ℚ) ^ 326 := fun t ht =>
    (pow_le_pow_right₀ halpha1 ht).trans pow_alpha_511_le_225
  have hgs_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 752 := by
    intro r hr
    calc gsSqQ B r hr ≤ (1341 / 1000 : ℚ) ^ (k - 1 - r) * (2 : ℚ) ^ 426 := hgs_all r hr
      _ ≤ (2 : ℚ) ^ 326 * (2 : ℚ) ^ 426 := mul_le_mul_of_nonneg_right (hpow_le _ (by omega)) (by positivity)
      _ = (2 : ℚ) ^ 752 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 752 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hgs_ratio : ∀ pos (hpos : pos < k) r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 752 * gsSqQ B pos hpos := by
    intro pos hpos r hr
    have hgp_nn : 0 ≤ gsSqQ B pos hpos := (bStar_props B inv.hdet pos hpos).2.1.le
    by_cases hlt : r ≤ pos
    · have hr1 := fp_gsSqQ_ratio inv hlt hpos
      have hpow225 : (1341 / 1000 : ℚ) ^ (pos - r) ≤ (2 : ℚ) ^ 752 :=
        (hpow_le _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by decide))
      exact hr1.trans (mul_le_mul_of_nonneg_right hpow225 hgp_nn)
    · have hlow := fp_gsSqQ_lower inv hpos
      have hup := hgs_all r hr
      have hsum_le : k - 1 - r + pos ≤ 767 := by omega
      have h1 : gsSqQ B r hr ≤ ((1341 / 1000 : ℚ) ^ (k - 1 - r) * (2 : ℚ) ^ 426) *
          ((1341 / 1000 : ℚ) ^ pos * gsSqQ B pos hpos) :=
        hup.trans (le_mul_of_one_le_right (by positivity) hlow)
      have heq : ((1341 / 1000 : ℚ) ^ (k - 1 - r) * (2 : ℚ) ^ 426) *
          ((1341 / 1000 : ℚ) ^ pos * gsSqQ B pos hpos) =
          ((1341 / 1000 : ℚ) ^ (k - 1 - r + pos) * (2 : ℚ) ^ 426) * gsSqQ B pos hpos := by
        rw [pow_add]; ring
      rw [heq] at h1
      have hcoef : (1341 / 1000 : ℚ) ^ (k - 1 - r + pos) * (2 : ℚ) ^ 426 ≤ (2 : ℚ) ^ 752 := by
        calc (1341 / 1000 : ℚ) ^ (k - 1 - r + pos) * (2 : ℚ) ^ 426
            ≤ (2 : ℚ) ^ 326 * (2 : ℚ) ^ 426 := mul_le_mul_of_nonneg_right (hpow_le _ hsum_le) (by positivity)
          _ = (2 : ℚ) ^ 752 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 752 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef hgp_nn)
  have hB_sq : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 762 := by
    have hmu1 : ∀ a b (ha : a < k) (hb : b < a), |gsMuQ B a b ha (by omega)| ≤ 1 :=
      fun a b ha hb => (inv.hmu a b ha hb).trans (by norm_num)
    have hrow_all := rowSqQ_le_of_sameRowLat_lll hk1 B B0 inv.hdet hdet0 hsame (by positivity) halpha1 hrows0 hmu1 inv.hlov
    intro r hr
    have hkQ : 1 + (k : ℚ) ≤ 769 := by exact_mod_cast (show 1 + k ≤ 769 by omega)
    have hpow_k : (1341 / 1000 : ℚ) ^ (k - 1) ≤ (1341 / 1000 : ℚ) ^ 767 := pow_le_pow_right₀ halpha1 (by omega)
    calc rowSqQ B r hr ≤ (1 + (k : ℚ)) * (1341 / 1000 : ℚ) ^ (k - 1) * (2 : ℚ) ^ 426 := hrow_all r hr
      _ ≤ (769 : ℚ) * (1341 / 1000 : ℚ) ^ 767 * (2 : ℚ) ^ 426 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hkQ hpow_k (by positivity) (by positivity)) (by positivity)
      _ ≤ (2 : ℚ) ^ 336 * (2 : ℚ) ^ 426 := mul_le_mul_of_nonneg_right pow_alpha_511_mul_513_le_234 (by positivity)
      _ = (2 : ℚ) ^ 762 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 762 := pow_le_pow_right₀ (by norm_num) (by decide)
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
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 880) (hk2 : 2 ≤ k) :
    (p.d_swap_num : Int) ^ (p.e_half * 880 * (k * (k - 1) / 2)) * lllPhi (gramMat B) <
      (p.d_swap_den : Int) ^ (p.e_half * 880 * (k * (k - 1) / 2)) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B) m : ℚ) ≤ ((2 : ℚ) ^ 880) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B hdet hm]
    have hprod : ∏ j : Fin m, gsSqQ B j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 880 := by
      refine finset_prod_le_prod_q_bkz Finset.univ _ _ (fun j _ => (bStar_props B hdet j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B hdet (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B hdet l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B j.val (by omega) ≤ rowSqQ B j.val (by omega)).trans (hrows j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B) : ℚ) ≤ (2 : ℚ) ^ (880 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 880) ^ m :=
      finset_prod_le_prod_q_bkz (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B hdet (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  have hphiI : lllPhi (gramMat B) ≤ (2 : Int) ^ (880 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := 880 * (k * (k - 1) / 2)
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
  have hE_assoc : p.e_half * 880 * (k * (k - 1) / 2) = p.e_half * E := by dsimp only [E]; ring
  rw [hE_assoc, hR]; linarith


/-- Per-insertion `lllPhi` potential growth bound (in bits): `1218 * β * (β - 1) / 2`. -/
def phiIncBits (β : Nat) : Nat := 1218 * (β * (β - 1) / 2)

/-- Maximum amortized LLL swaps across initial LLL + all `BKZ_RUN_TOURS * (k - 1)` BKZ steps. -/
def maxSwapsAmort (k : Nat) : Nat :=
  693 * (BKZ_RUN_TOURS * (k - 1) * phiIncBits 18 + 426 * (k * (k - 1) / 2))

private theorem lllPhi_le_pow_426 {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 426) :
    lllPhi (gramMat B) ≤ (2 : Int) ^ (426 * (k * (k - 1) / 2)) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B) m : ℚ) ≤ ((2 : ℚ) ^ 426) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B hdet hm]
    have hprod : ∏ j : Fin m, gsSqQ B j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 426 := by
      refine finset_prod_le_prod_q_bkz Finset.univ _ _ (fun j _ => (bStar_props B hdet j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B hdet (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B hdet l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B j.val (by omega) ≤ rowSqQ B j.val (by omega)).trans (hrows j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B) : ℚ) ≤ (2 : ℚ) ^ (426 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 426) ^ m :=
      finset_prod_le_prod_q_bkz (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B hdet (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      cases k with
      | zero => simp
      | succ k' =>
        have h0 : ∑ m ∈ Finset.range (k' + 1), m = (k' + 1) * k' / 2 := Finset.sum_range_id (k' + 1)
        simp only [Nat.add_sub_cancel]
        rw [← h0, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k' + 1)]
        simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  exact_mod_cast hphi_le

private theorem bD_ratio_block {k : Nat} {B B_ins : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    (hdet_ins : (Matrix.of B_ins).det ≠ 0)
    (hsq_ins : ∀ r (hr : r < k), rowSqQ B_ins r hr ≤ (2 : ℚ) ^ 880)
    {pos m t : Nat} (hstop : pos + m ≤ k)
    (hbD_pos : bD (gramMat B_ins) pos = bD (gramMat B) pos)
    (ht1 : pos < t) (ht2 : t < pos + m) :
    (bD (gramMat B_ins) t : ℚ) ≤ ((2 : ℚ) ^ 1218) ^ (t - pos) * (bD (gramMat B) t : ℚ) := by
  have halpha_le : ∀ r, r < k → (1341 / 1000 : ℚ) ^ r ≤ (2 : ℚ) ^ 338 := fun r hr => by
    have h1 : (1341 / 1000 : ℚ) ^ r ≤ (1341 / 1000 : ℚ) ^ 768 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (1341 / 1000 : ℚ) ^ 64 ≤ 291487631 := by norm_num
    have h3 : ((1341 / 1000 : ℚ) ^ 64) ^ 12 ≤ (291487631 : ℚ) ^ 12 := pow_le_pow_left₀ (by positivity) h2 12
    have h4a : (291487631 : ℚ) ^ 6 ≤ (2 : ℚ) ^ 169 := by norm_num
    have h4 : (291487631 : ℚ) ^ 12 ≤ (2 : ℚ) ^ 338 := by
      rw [show (12 : Nat) = 6 + 6 by decide, show (338 : Nat) = 169 + 169 by decide, pow_add, pow_add]
      exact mul_le_mul h4a h4a (by positivity) (by positivity)
    calc (1341 / 1000 : ℚ) ^ r ≤ (1341 / 1000 : ℚ) ^ 768 := h1
      _ = ((1341 / 1000 : ℚ) ^ 64) ^ 12 := by rw [← pow_mul]
      _ ≤ (291487631 : ℚ) ^ 12 := h3
      _ ≤ (2 : ℚ) ^ 338 := h4
  have hgs_ratio : ∀ r (hr : r < k), gsSqQ B_ins r hr ≤ (2 : ℚ) ^ 1218 * gsSqQ B r hr := fun r hr => by
    have hgs_ins : gsSqQ B_ins r hr ≤ (2 : ℚ) ^ 880 := by
      have h1 := rowSqQ_eq_gsSqQ_add_sum B_ins hdet_ins hr
      have hsum : 0 ≤ ∑ l : Fin r, (gsMuQ B_ins r l.val hr (by omega)) ^ 2 * gsSqQ B_ins l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B_ins hdet_ins l.val (by omega)).2.1.le
      have hle : gsSqQ B_ins r hr ≤ rowSqQ B_ins r hr := by linarith
      exact hle.trans (hsq_ins r hr)
    have hgs_lo : 1 ≤ (2 : ℚ) ^ 338 * gsSqQ B r hr :=
      (fp_gsSqQ_lower inv hr).trans (mul_le_mul_of_nonneg_right (halpha_le r hr) (bStar_props B inv.hdet r hr).2.1.le)
    calc gsSqQ B_ins r hr ≤ (2 : ℚ) ^ 880 * 1 := by linarith
      _ ≤ (2 : ℚ) ^ 880 * ((2 : ℚ) ^ 338 * gsSqQ B r hr) := mul_le_mul_of_nonneg_left hgs_lo (by positivity)
      _ = ((2 : ℚ) ^ 880 * (2 : ℚ) ^ 338) * gsSqQ B r hr := by ring
      _ = (2 : ℚ) ^ 1218 * gsSqQ B r hr := by rw [← pow_add]
  -- Induction on d = t - pos
  suffices h : ∀ d, pos + d ≤ k →
      (bD (gramMat B_ins) (pos + d) : ℚ) ≤ ((2 : ℚ) ^ 1218) ^ d * (bD (gramMat B) (pos + d) : ℚ) by
    have hres := h (t - pos) (by omega)
    rwa [Nat.add_sub_cancel' ht1.le] at hres
  intro d
  induction d with
  | zero =>
    intro _; simp [hbD_pos]
  | succ d ih =>
    intro hle
    have hgs_ins := gsSqQ_eq_bD_div B_ins hdet_ins (show pos + d < k by omega)
    have hgs_B := gsSqQ_eq_bD_div B inv.hdet (show pos + d < k by omega)
    have hb_ins_pos : (0 : ℚ) < (bD (gramMat B_ins) (pos + d) : ℚ) := by
      exact_mod_cast bD_gram_pos B_ins hdet_ins (by omega)
    have hb_B_pos : (0 : ℚ) < (bD (gramMat B) (pos + d) : ℚ) := by
      exact_mod_cast bD_gram_pos B inv.hdet (by omega)
    have h1 : (bD (gramMat B_ins) (pos + (d + 1)) : ℚ) =
        gsSqQ B_ins (pos + d) (by omega) * (bD (gramMat B_ins) (pos + d) : ℚ) := by
      rw [show pos + (d + 1) = (pos + d) + 1 by omega, hgs_ins]; field_simp [hb_ins_pos.ne']
    have h2 : (bD (gramMat B) (pos + (d + 1)) : ℚ) =
        gsSqQ B (pos + d) (by omega) * (bD (gramMat B) (pos + d) : ℚ) := by
      rw [show pos + (d + 1) = (pos + d) + 1 by omega, hgs_B]; field_simp [hb_B_pos.ne']
    rw [h1, h2]
    have hr := hgs_ratio (pos + d) (by omega)
    have hih := ih (by omega)
    have hgs_nn : 0 ≤ gsSqQ B_ins (pos + d) (by omega) := (bStar_props B_ins hdet_ins (pos + d) (by omega)).2.1.le
    calc gsSqQ B_ins (pos + d) (by omega) * (bD (gramMat B_ins) (pos + d) : ℚ)
        ≤ ((2 : ℚ) ^ 1218 * gsSqQ B (pos + d) (by omega)) * (((2 : ℚ) ^ 1218) ^ d * (bD (gramMat B) (pos + d) : ℚ)) :=
          mul_le_mul hr hih hb_ins_pos.le (mul_nonneg (by positivity) (bStar_props B inv.hdet (pos + d) (by omega)).2.1.le)
      _ = ((2 : ℚ) ^ 1218) ^ (d + 1) * (gsSqQ B (pos + d) (by omega) * (bD (gramMat B) (pos + d) : ℚ)) := by
          rw [pow_succ]; ring

/-- Exact amortized potential growth across a single BKZ block insertion (`m ≤ β`). -/
private theorem lllPhi_insert_le {k : Nat} {B B_ins : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    (hdet_ins : (Matrix.of B_ins).det ≠ 0)
    (hsq_ins : ∀ r (hr : r < k), rowSqQ B_ins r hr ≤ (2 : ℚ) ^ 880)
    {β pos m : Nat} (hstop : pos + m ≤ k) (hmβ : m ≤ β)
    (hbD_out : ∀ t, (t ≤ pos ∨ pos + m ≤ t) → bD (gramMat B_ins) t = bD (gramMat B) t) :
    lllPhi (gramMat B_ins) ≤ (2 : Int) ^ (phiIncBits β) * lllPhi (gramMat B) := by
  let f : Nat → Nat := fun t => if pos < t ∧ t < pos + m then t - pos else 0
  have hterm : ∀ t ∈ Finset.Ico 1 k,
      (bD (gramMat B_ins) t : ℚ) ≤ ((2 : ℚ) ^ 1218) ^ (f t) * (bD (gramMat B) t : ℚ) := by
    intro t ht
    by_cases hin : pos < t ∧ t < pos + m
    · simp only [f, hin, and_self, ↓reduceIte]
      exact bD_ratio_block hk inv hdet_ins hsq_ins hstop (hbD_out pos (Or.inl le_rfl)) hin.1 hin.2
    · simp only [f, hin, ↓reduceIte, pow_zero, one_mul]
      rw [hbD_out t (by omega)]
  have hprod : (lllPhi (gramMat B_ins) : ℚ) ≤
      (∏ t ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 1218) ^ (f t)) * (lllPhi (gramMat B) : ℚ) := by
    unfold lllPhi; push_cast
    rw [← Finset.prod_mul_distrib]
    exact finset_prod_le_prod_q_bkz (Finset.Ico 1 k) _ _
      (fun t ht => by exact_mod_cast (bD_gram_pos B_ins hdet_ins (by have := (Finset.mem_Ico.mp ht).2; omega)).le)
      hterm
  have hsum_le : ∑ t ∈ Finset.Ico 1 k, f t ≤ β * (β - 1) / 2 := by
    have hsub : ∑ t ∈ Finset.Ico 1 k, f t ≤ ∑ t ∈ Finset.Ico (pos + 1) (pos + m), (t - pos) := by
      have h1 : ∑ t ∈ Finset.Ico 1 k, f t = ∑ t ∈ (Finset.Ico 1 k).filter (fun t => pos < t ∧ t < pos + m), (t - pos) := by
        rw [Finset.sum_filter]
      rw [h1]
      refine Finset.sum_le_sum_of_subset fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
      omega
    have hshift : ∑ t ∈ Finset.Ico (pos + 1) (pos + m), (t - pos) ≤ ∑ u ∈ Finset.range m, u := by
      have hbij : ∑ t ∈ Finset.Ico (pos + 1) (pos + m), (t - pos) = ∑ u ∈ Finset.Ico 1 m, u := by
        refine Finset.sum_bij (fun t _ => t - pos) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
        · intro t1 ht1 t2 ht2 heq; simp only [Finset.mem_Ico] at ht1 ht2; omega
        · intro u hu; simp only [Finset.mem_Ico] at hu; refine ⟨pos + u, by simp [Finset.mem_Ico]; omega, by omega⟩
        · intro _ _; rfl
      rw [hbij]
      exact Finset.sum_le_sum_of_subset fun u hu => by
        simp only [Finset.mem_Ico, Finset.mem_range] at hu ⊢; omega
    have htri : ∑ u ∈ Finset.range m, u = m * (m - 1) / 2 := Finset.sum_range_id m
    have hmono : m * (m - 1) / 2 ≤ β * (β - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hmβ (by omega))
    omega
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul] at hprod
  have hpow_le : (2 : ℚ) ^ (1218 * ∑ t ∈ Finset.Ico 1 k, f t) ≤ (2 : ℚ) ^ (phiIncBits β) := by
    unfold phiIncBits
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 1218 hsum_le)
  have hphi_nn : (0 : ℚ) ≤ (lllPhi (gramMat B) : ℚ) := by
    exact_mod_cast (lllPhi_pos B inv.hdet).le
  have hfin : (lllPhi (gramMat B_ins) : ℚ) ≤ (2 : ℚ) ^ (phiIncBits β) * (lllPhi (gramMat B) : ℚ) :=
    hprod.trans (mul_le_mul_of_nonneg_right hpow_le hphi_nn)
  exact_mod_cast hfin

private theorem phi_step_compose {d_den d_num : Nat} {sw1 sw2 E1 E2 : Nat} {p0 p1 p2 : Int}
    (hden : 0 < d_den)
    (h1 : (d_den : Int) ^ sw1 * p1 ≤ (d_num : Int) ^ sw1 * ((2 : Int) ^ E1 * p0))
    (h2 : (d_den : Int) ^ sw2 * p2 ≤ (d_num : Int) ^ sw2 * ((2 : Int) ^ E2 * p1)) :
    (d_den : Int) ^ (sw1 + sw2) * p2 ≤ (d_num : Int) ^ (sw1 + sw2) * ((2 : Int) ^ (E1 + E2) * p0) := by
  have hA := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : Int) ≤ (d_den : Int) ^ sw1)
  have hB := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : Int) ≤ (d_num : Int) ^ sw2 * (2 : Int) ^ E2)
  rw [pow_add, pow_add, pow_add]
  calc (d_den : Int) ^ sw1 * (d_den : Int) ^ sw2 * p2
      = (d_den : Int) ^ sw1 * ((d_den : Int) ^ sw2 * p2) := by ring
    _ ≤ (d_den : Int) ^ sw1 * ((d_num : Int) ^ sw2 * ((2 : Int) ^ E2 * p1)) := hA
    _ = ((d_num : Int) ^ sw2 * (2 : Int) ^ E2) * ((d_den : Int) ^ sw1 * p1) := by ring
    _ ≤ ((d_num : Int) ^ sw2 * (2 : Int) ^ E2) * ((d_num : Int) ^ sw1 * ((2 : Int) ^ E1 * p0)) := hB
    _ = (d_num : Int) ^ sw1 * (d_num : Int) ^ sw2 * ((2 : Int) ^ E1 * (2 : Int) ^ E2 * p0) := by ring

private theorem swaps_le_of_phi_pow {p : FPParams} {sw E : Nat} {pf : Int}
    (hpf : 1 ≤ pf) (hE : 1 ≤ E)
    (hle : (p.d_swap_den : Int) ^ sw * pf ≤ (p.d_swap_num : Int) ^ sw * (2 : Int) ^ E) :
    sw ≤ p.e_half * E := by
  by_contra hgt
  have hge : p.e_half * E ≤ sw := by omega
  have hden_pos : (0 : Int) < (p.d_swap_den : Int) := by exact_mod_cast p.hd_swap_den_pos
  have hnum_lt : (p.d_swap_num : Int) < (p.d_swap_den : Int) := by exact_mod_cast p.hd_swap_lt
  have hnum_nn : (0 : Int) ≤ (p.d_swap_num : Int) := by positivity
  have hstep : (2 : Int) * (p.d_swap_num : Int) ^ p.e_half < (p.d_swap_den : Int) ^ p.e_half := by
    exact_mod_cast p.hpow_half
  have hpow_lt : (p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E < (p.d_swap_den : Int) ^ (p.e_half * E) := by
    have h1 := pow_lt_pow_left₀ hstep (by positivity) (by omega : E ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm] at h1
    exact h1
  have hrem_le : (p.d_swap_num : Int) ^ (sw - p.e_half * E) ≤ (p.d_swap_den : Int) ^ (sw - p.e_half * E) :=
    pow_le_pow_left₀ hnum_nn hnum_lt.le _
  have h1 : (p.d_swap_den : Int) ^ sw ≤ (p.d_swap_num : Int) ^ sw * (2 : Int) ^ E :=
    (le_mul_of_one_le_right (by positivity) hpf).trans hle
  have hsd : (p.d_swap_den : Int) ^ sw = (p.d_swap_den : Int) ^ (p.e_half * E) * (p.d_swap_den : Int) ^ (sw - p.e_half * E) := by
    rw [← pow_add, Nat.add_sub_cancel' hge]
  have hsn : (p.d_swap_num : Int) ^ sw = (p.d_swap_num : Int) ^ (p.e_half * E) * (p.d_swap_num : Int) ^ (sw - p.e_half * E) := by
    rw [← pow_add, Nat.add_sub_cancel' hge]
  rw [hsd, hsn] at h1
  have h2 : (p.d_swap_num : Int) ^ (p.e_half * E) * (p.d_swap_num : Int) ^ (sw - p.e_half * E) * (2 : Int) ^ E ≤
      ((p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E) * (p.d_swap_den : Int) ^ (sw - p.e_half * E) := by
    calc (p.d_swap_num : Int) ^ (p.e_half * E) * (p.d_swap_num : Int) ^ (sw - p.e_half * E) * (2 : Int) ^ E
        = ((p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E) * (p.d_swap_num : Int) ^ (sw - p.e_half * E) := by ring
      _ ≤ ((p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E) * (p.d_swap_den : Int) ^ (sw - p.e_half * E) :=
          mul_le_mul_of_nonneg_left hrem_le (by positivity)
  have h3 := mul_lt_mul_of_pos_right hpow_lt (pow_pos hden_pos (sw - p.e_half * E))
  linarith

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

/-- Per-block-size Blichfeldt log-constant `Clog m = log ((1005/1000) * (ceNum36 m / 10000))`. -/
private noncomputable def bkzClog (m : Nat) : ℝ :=
  Real.log ((1005 / 1000 : ℝ) * ((ceNum36 m : ℝ) / 100000))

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
    {pos m : Nat} (hm2 : 2 ≤ m) (hm26 : m ≤ 36) (hstop : pos + m ≤ k)
    (hbD : (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) *
      ((1005 / 1000 : ℝ) * ceConst m *
        (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))) :
    logProf Bf (pos + 1) ≤
      ((m : ℝ) - 1) / (m : ℝ) * logProf B pos + (1 : ℝ) / (m : ℝ) * logProf B (pos + m) +
        bkzClog m / 2 := by
  have hbDf_pos : (0 : ℝ) < (bD (gramMat Bf) (pos + 1) : ℝ) := by exact_mod_cast bD_gram_pos Bf hdetf (by omega)
  have hbD0_pos : (0 : ℝ) < (bD (gramMat B) pos : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hbDm_pos : (0 : ℝ) < (bD (gramMat B) (pos + m) : ℝ) := by exact_mod_cast bD_gram_pos B hdet hstop
  have hblich : ceConst m ≤ (ceNum36 m : ℝ) / 100000 := le_rfl
  have hnum_pos : (0 : ℝ) < (1005 / 1000 : ℝ) * ((ceNum36 m : ℝ) / 100000) := by
    by_cases h20 : m ≤ 20
    · interval_cases m <;> norm_num [ceNum36]
    · interval_cases m <;> norm_num [ceNum36]
  have hprod := prod_gsSqQ_block_eq B hdet hstop
  have hdiv_pos : (0 : ℝ) < (bD (gramMat B) (pos + m) : ℝ) / (bD (gramMat B) pos : ℝ) := div_pos hbDm_pos hbD0_pos
  have hbound : (bD (gramMat Bf) (pos + 1) : ℝ) ≤
      (bD (gramMat B) pos : ℝ) * (((1005 / 1000 : ℝ) * ((ceNum36 m : ℝ) / 100000)) *
        ((bD (gramMat B) (pos + m) : ℝ) / (bD (gramMat B) pos : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) := by
    rw [hprod] at hbD
    have hstep : (1005 / 1000 : ℝ) * ceConst m ≤ (1005 / 1000 : ℝ) * ((ceNum36 m : ℝ) / 100000) :=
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
      (Real.log ((1005 / 1000 : ℝ) * ((ceNum36 m : ℝ) / 100000)) +
        (1 : ℝ) / (m : ℝ) * (Real.log (bD (gramMat B) (pos + m) : ℝ) - Real.log (bD (gramMat B) pos : ℝ)))) =
      ((m : ℝ) - 1) / (m : ℝ) * ((1 / 2 : ℝ) * Real.log (bD (gramMat B) pos : ℝ)) +
      (1 : ℝ) / (m : ℝ) * ((1 / 2 : ℝ) * Real.log (bD (gramMat B) (pos + m) : ℝ)) +
      Real.log ((1005 / 1000 : ℝ) * ((ceNum36 m : ℝ) / 100000)) / 2 := by
    field_simp [hm_ne]; ring
  linarith

/-- Initial LLL profile bound for `18 ≤ k`: `logProf B j ≤ (j/k) * log |det B| + mu * w(j)/2 + t(j) + c * w(j)`. -/
private theorem initial_lll_profile_bound {k : Nat} (hk26 : 18 ≤ k)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000)) :
    ∀ j, j ≤ k →
      logProf B j ≤ (j : ℝ) / (k : ℝ) * logProf B k +
        (7014 / 100000 : ℝ) * gsWeight k j / 2 +
        tailOffset k 18 (100 / 100) j +
        (383 / 10000 : ℝ) * gsWeight k j := by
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
  have hpair : ∀ a b, a < j → j ≤ b → b < k → g a - g b ≤ ((b : ℝ) - (a : ℝ)) * Real.log (1341 / 1000 : ℝ) := by
    intro a b haj hjb hbk
    have hak : a < k := by omega
    simp only [g, hak, hbk, ↓reduceDIte]
    have hra : gsSqQ B a hak ≤ (1341 / 1000 : ℚ) ^ (b - a) * gsSqQ B b hbk := fp_gsSqQ_ratio inv (by omega) hbk
    have hraR : (gsSqQ B a hak : ℝ) ≤ (1341 / 1000 : ℝ) ^ (b - a) * (gsSqQ B b hbk : ℝ) := by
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
      ((k : ℝ) * gsWeight k j / 2) * Real.log (1341 / 1000 : ℝ) := by
    calc ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, (g a - g b)
        ≤ ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, ((b : ℝ) - (a : ℝ)) * Real.log (1341 / 1000 : ℝ) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          exact hpair a b (Finset.mem_range.mp ha) (Finset.mem_Ico.mp hb).1 (Finset.mem_Ico.mp hb).2
      _ = (∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, ((b : ℝ) - (a : ℝ))) * Real.log (1341 / 1000 : ℝ) := by
          simp_rw [← Finset.sum_mul]
      _ = ((k : ℝ) * gsWeight k j / 2) * Real.log (1341 / 1000 : ℝ) := by rw [hsum_ba]
  have hmain : logProf B j - (j : ℝ) / (k : ℝ) * logProf B k ≤
      (Real.log (1341 / 1000 : ℝ) / 4) * gsWeight k j := by
    unfold logProf
    rw [hlog_bD j hj, hlog_bD k le_rfl]
    have hmul : (2 * (k : ℝ)) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range j, g a) -
        (j : ℝ) / (k : ℝ) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range k, g a))) ≤
        (2 * (k : ℝ)) * ((Real.log (1341 / 1000 : ℝ) / 4) * gsWeight k j) := by
      have hL : (2 * (k : ℝ)) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range j, g a) -
          (j : ℝ) / (k : ℝ) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range k, g a))) =
          (k : ℝ) * (∑ a ∈ Finset.range j, g a) - (j : ℝ) * (∑ a ∈ Finset.range k, g a) := by
        field_simp [hk_pos.ne']
      have hR : (2 * (k : ℝ)) * ((Real.log (1341 / 1000 : ℝ) / 4) * gsWeight k j) =
          ((k : ℝ) * gsWeight k j / 2) * Real.log (1341 / 1000 : ℝ) := by ring
      rw [hL, hR, hdiff_eq]; exact hsum_le
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hw_nn : 0 ≤ gsWeight k j := by
    unfold gsWeight
    have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    exact mul_nonneg (Nat.cast_nonneg j) (by linarith)
  have hslope := mul_le_mul_of_nonneg_right log_alpha_lll_le hw_nn
  have htail := tailOffset_nonneg k 18 (by norm_num : (0 : ℝ) ≤ 100 / 100) j
  linarith

-- =====================================================================
-- 2. Cycle-Bound Constants and Disjointness Helpers
-- =====================================================================

def maxSwaps616 (k : Nat) : Nat := 693 * 880 * (k * (k - 1) / 2)

def cyPosStepBase (k : Nat) : Nat :=
  enumCostBeta 18 + cyInsert k 18 + cyFPLLL k k + 200

def cyTourBase (k : Nat) : Nat := (k - 1) * cyPosStepBase k + 100

def cyBkzRun (k : Nat) : Nat :=
  cyFPLLL k k + BKZ_RUN_TOURS * cyTourBase k + 2 * maxSwapsAmort k * cyIter k + 200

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

/-- One iteration of `bkz_pos_lp` (`1416..1436`) at `pos < k - 1`. -/
private theorem bkz_pos_step {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 1341 / 1000) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 880) (hp_eh : p.e_half = 693)
    (hk2 : 2 ≤ k) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 426)
    {pos : Nat} (hpos_lt : pos < k - 1)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int} {s : State}
    (hsame : SameRowLat B B0)
    (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_pos_lp))
    (hregs : FPRegs bl.lay s)
    (hpos_mem : rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos)
    (htone : getS s (bl.lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (bl.lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ r, r < k → getS s (bl.lay.dAddr r) FP_L_W = D r)
    (hMU_mem : ∀ a b, a < k → b < a → getS s (bl.lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (sw : Nat),
      let m := min 18 (k - pos)
      GuardedRunsLe regions s sf (cyPosStepBase k + 2 * sw * cyIter k) (cyPosStepBase k + 2 * sw * cyIter k) ∧
      (p.d_swap_den : Int) ^ sw * lllPhi (gramMat Bf) ≤ (p.d_swap_num : Int) ^ sw * ((2 : Int) ^ (phiIncBits 18) * lllPhi (gramMat B)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_pos_lp) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (BkzRunMod bl) ∧
      rdW sf (bl.bkzBase + OFF_RA_RUN) = rdW s (bl.bkzBase + OFF_RA_RUN) ∧
      rdW sf (bl.bkzBase + OFF_TOUR) = rdW s (bl.bkzBase + OFF_TOUR) ∧
      rdW sf (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 (pos + 1) ∧
      getS sf (bl.lay.slot 20) FP_L_W = 1 ∧
      SameRowLat Bf B0 ∧
      FPCholeskyInv Bf MUf Df k FP_P (1341 / 1000) ∧
      (∀ j, j ≤ k → (j ≤ pos ∨ pos + m ≤ j) → bD (gramMat Bf) j ≤ bD (gramMat B) j) ∧
      (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) *
        ((1005 / 1000 : ℝ) * ceConst m *
          (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (bl.lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ r, r < k → getS sf (bl.lay.dAddr r) FP_L_W = Df r) ∧
      (∀ a b, a < k → b < a → getS sf (bl.lay.muAddr a b) FP_L_MU = MUf a b) := by
  have hk1 := bl.lay.hk1
  have hk512 : k ≤ 768 := bl.lay.hkN
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hpos_w := bl.hdr_word_ok (w := 3) (by decide)
  have hm_w := bl.hdr_word_ok (w := 4) (by decide)
  have hslot20_ok : BufOk regions (bl.lay.slot 20) FP_L_W true := by simpa using bl.lay.slot_ok (idx := 20) (w := 1) (by decide)
  set m := min 18 (k - pos)
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmβ : m ≤ 18 := by dsimp [m]; omega
  have hm26 : m ≤ 36 := by omega
  have hstop : pos + m ≤ k := by dsimp [m]; omega
  obtain ⟨hgs_ub, hgs_ratio_all, hB_sq⟩ := bkz_lll_bounds hk1 hk512 hdet0 hrows0 hsame inv
  -- 1416..1419: get_bkz_base; LD x10, pos; x6 := k - 1; BGE x10, x6, 72 (not taken)
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1416)
    (by omega) hpc dec_1416
    (pc_jal_fwd (idx := 1416) (off := 116) (target := 1445) (by decide) (by decide)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_b hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hm2_s, hx10_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1417) (addr := bl.bkzBase + OFF_POS) (by omega) hpc1 dec_1417
    (by rw [hx28_1', show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_b hr2 (by simp [IsSReg]) hregs1
  have hx10_pos : s2.getReg .x10 = BitVec.ofNat 64 pos := by rw [hx10_2, rdW_of_mem_eq hm1]; exact hpos_mem
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (s := s2)
    (idx := 1418) (rd := .x6) (rs1 := .x8) (a := k) (by omega) hpc2 dec_1418 hregs2.hx8
    (by omega) (by omega) (by decide)
  have hregs3 := fpRegs_of_ne_b hr3 (by simp [IsSReg]) hregs2
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
    (idx := 1419) (target := 1420) (by omega) hpc3 dec_1419 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hr3 .x10 (by decide), hx10_pos, hx6_3,
          bv64_bge_false_of_lt hpos_lt (by omega), hpc3, pc_add4]; rfl)
  have hregs4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
  -- 1420..1424: x11 := min (k - pos) 26; SD x28, x11, OFF_M
  obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_sub_bv_ex (regions := regions) (s := s4)
    (idx := 1420) (rd := .x11) (rs1 := .x8) (rs2 := .x10) (by omega) hpc4 dec_1420 (by decide)
    hregs4.hx8 ((hr4 .x10).trans ((hr3 .x10 (by decide)).trans hx10_pos))
  have hregs5 := fpRegs_of_ne_b hr5 (by simp [IsSReg]) hregs4
  have hx11_kp : s5.getReg .x11 = BitVec.ofNat 64 (k - pos) := by
    rw [hx11_5]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_addi_nat_ex (regions := regions) (s := s5)
    (idx := 1421) (rd := .x6) (rs1 := .x0) (a := 0) (off := 18) (imm := 18)
    (by omega) hpc5 dec_1421 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs6 := fpRegs_of_ne_b hr6 (by simp [IsSReg]) hregs5
  have hm_step : ∃ s7 : State, GuardedRunsLe regions s6 s7 2 2 ∧
      s7.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_m_ok) ∧ s7.mem = s6.mem ∧
      FPRegs bl.lay s7 ∧
      s7.getReg .x28 = BitVec.ofNat 64 bl.bkzBase ∧
      s7.getReg .x10 = BitVec.ofNat 64 pos ∧
      s7.getReg .x11 = BitVec.ofNat 64 m := by
    have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
      (hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28).trans
        ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1'))))
    have hx10_6 : s6.getReg .x10 = BitVec.ofNat 64 pos :=
      (hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10).trans
        ((hr3 .x10 (by decide)).trans hx10_pos)))
    have hx11_6 : s6.getReg .x11 = BitVec.ofNat 64 (k - pos) := (hr6 .x11 (by decide)).trans hx11_kp
    by_cases hlt26 : k - pos < 18
    · have hm_eq : m = k - pos := by dsimp [m]; omega
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_br_ex (regions := regions) (s := s6)
        (idx := 1422) (target := 1424) (by omega) hpc6 dec_1422 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx11_6, hx6_6, show (0 + 18 : Nat) = 18 by decide,
              bv64_slt_true_of_lt hlt26 (by decide), hpc6]
            simp only [↓reduceIte]
            exact congrArg s6.setPC (pc_branch_fwd (idx := 1422) (off := 8) (target := 1424) (by decide) (by decide)))
      exact ⟨s7, (GuardedRunsLe.of_exact r7).mono (by decide) (by decide), hpc7, hm7,
        FPRegs.of_sregs (fun r _ => hr7 r) hregs6, (hr7 .x28).trans hx28_6, (hr7 .x10).trans hx10_6,
        by rw [hm_eq]; exact (hr7 .x11).trans hx11_6⟩
    · have hm_eq : m = 18 := by dsimp [m]; omega
      obtain ⟨s6b, r6b, hpc6b, hm6b, hr6b⟩ := step_br_ex (regions := regions) (s := s6)
        (idx := 1422) (target := 1423) (by omega) hpc6 dec_1422 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx11_6, hx6_6, show (0 + 18 : Nat) = 18 by decide,
              bv64_slt_false_of_ge (by omega) (by omega), hpc6]
            simp only [Bool.false_eq_true, ite_false, pc_add4])
      have hregs6b := FPRegs.of_sregs (fun r _ => hr6b r) hregs6
      obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_addi_nat_ex (regions := regions) (s := s6b)
        (idx := 1423) (rd := .x11) (rs1 := .x6) (a := 18) (off := 0) (imm := 0)
        (by omega) hpc6b dec_1423 (by rw [hr6b .x6, hx6_6]) (by decide) rfl (by decide)
      exact ⟨s7, ((GuardedRunsLe.of_exact r6b).thenDo (GuardedRunsLe.of_exact r7)).mono (by decide) (by decide),
        hpc7, hm7.trans hm6b, fpRegs_of_ne_b hr7 (by simp [IsSReg]) hregs6b,
        (hr7 .x28 (by decide)).trans ((hr6b .x28).trans hx28_6),
        (hr7 .x10 (by decide)).trans ((hr6b .x10).trans hx10_6),
        by rw [hm_eq, hx11_7]⟩
  obtain ⟨s7, r7, hpc7, hm7, hregs7, hx28_7, hx10_7, hx11_7⟩ := hm_step
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7)
    (idx := 1424) (addr := bl.bkzBase + OFF_M) (by omega) hpc7 dec_1424
    (by rw [hx28_7, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.1 hm_w.2.1 hm_w.2.2
  have hregs8 := FPRegs.of_sregs (fun r _ => hr8 r) hregs7
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (regions := regions) (s := s8)
    (idx := 1425) (target := lbl_fpbkz_enum) (rd := .x1) (by omega) hpc8 dec_1425
    (pc_jal_fwd (idx := 1425) (off := 108) (target := 1452) (by decide) (by decide)) (by decide)
  have hregs9 := fpRegs_of_ne_b hr9 (by simp [IsSReg]) hregs8
  have hmeq7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2_s.trans hm1)))))
  have hmem8_7 : MemExcept s7 s8 (fun a => a = bl.bkzBase + OFF_M) := fun a ha hn => hfr8 a ha hn
  have hmem9_s : MemExcept s s9 (fun a => a = bl.bkzBase + OFF_M) :=
    (MemExcept.of_mem_eq hmeq7_s _).trans (hmem8_7.trans (MemExcept.of_mem_eq hm9 _))
  -- Call run_fpbkz_enum(pos, m)
  obtain ⟨s10, found, best_c, r10, hpc10, hregs10, hmem10, hx10_10, hP10, hM10, hf01, hf1, hf0⟩ :=
    run_fpbkz_enum bl hk512 inv (β := 18) (by decide) hm2 hmβ hstop (ret := 1426) (by omega) hgs_ub (hgs_ratio_all pos (by omega))
      hpc9 hx1_9 ((hr9 .x10 (by decide)).trans ((hr8 .x10).trans hx10_7))
      ((hr9 .x11 (by decide)).trans ((hr8 .x11).trans hx11_7)) hregs9
      (fun r hr => by
        have hd := dAddr_bounds_bkz bl hr
        rw [hmem9_s.getS_eq (bl.lay.dAddr_ok hr).lt_pow64 (fun w hw heq => by unfold OFF_M at heq; omega)]
        exact hD_mem r hr)
      (fun a b ha hb => by
        have hmu := muAddr_bounds_bkz bl ha hb
        rw [hmem9_s.getS_eq (bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw heq => by unfold OFF_M at heq; omega)]
        exact hMU_mem a b ha hb)
  have hmem10_s : MemExcept s s10 (BkzRunMod bl) :=
    (hmem9_s.mono fun a ha => by subst ha; exact bkzHdr_subset_bkzRunMod bl (by unfold OFF_M BKZ_EXTRA_WORDS; decide)).trans
      (hmem10.mono fun _ h => enumMod_subset_bkzRunMod bl h)
  have hRA10 : rdW s10 (bl.bkzBase + OFF_RA_RUN) = rdW s (bl.bkzBase + OFF_RA_RUN) := by
    rw [hmem10 _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (enumMod_disjoint_hdr_run bl).1,
        hmem9_s _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_RUN OFF_M; omega)]
  have hT10 : rdW s10 (bl.bkzBase + OFF_TOUR) = rdW s (bl.bkzBase + OFF_TOUR) := by
    rw [hmem10 _ (by unfold OFF_TOUR BKZ_EXTRA_WORDS at *; omega) (enumMod_disjoint_hdr_run bl).2,
        hmem9_s _ (by unfold OFF_TOUR BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_TOUR OFF_M; omega)]
  have htone10 : getS s10 (bl.lay.slot 20) FP_L_W = 1 := by
    have hlt20 : bl.lay.slot 20 + 8 * FP_L_W ≤ bl.bkzBase := by
      have ha : bl.lay.slot 20 + 8 * FP_L_W ≤ bl.lay.bBase := by unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
      have hb : bl.lay.bBase ≤ bl.bkzBase := by
        unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
          FPLayout.dBase FPLayout.btmpBase; omega
      omega
    rw [hmem10.getS_eq hslot20_ok.lt_pow64 (fun w hw => enumMod_disjoint_slot20 bl hw),
        hmem9_s.getS_eq hslot20_ok.lt_pow64 (fun w hw heq => by unfold OFF_M at heq; omega)]
    exact htone
  have hB10 : ∀ r c (hr : r < k) (hc : c < k), getS s10 (bl.lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩ := by
    intro r c hr hc
    have hb := bAddr_bounds_bkz bl hr hc
    rw [hmem10.getS_eq (bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
          rcases enumMod_lt_bBase_or_bkz bl h with hlt | hge <;> omega),
        hmem9_s.getS_eq (bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw heq => by unfold OFF_M at heq; omega)]
    exact hB_mem r c hr hc
  have hD10 : ∀ r, r < k → getS s10 (bl.lay.dAddr r) FP_L_W = D r := by
    intro r hr
    have hd := dAddr_bounds_bkz bl hr
    rw [hmem10.getS_eq (bl.lay.dAddr_ok hr).lt_pow64 (fun w hw h => by
          rcases enumMod_lt_bBase_or_bkz bl h with hlt | hge <;> omega),
        hmem9_s.getS_eq (bl.lay.dAddr_ok hr).lt_pow64 (fun w hw heq => by unfold OFF_M at heq; omega)]
    exact hD_mem r hr
  have hMU10 : ∀ a b, a < k → b < a → getS s10 (bl.lay.muAddr a b) FP_L_MU = MU a b := by
    intro a b ha hb
    have hmu := muAddr_bounds_bkz bl ha hb
    rw [hmem10.getS_eq (bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw h => by
          rcases enumMod_lt_bBase_or_bkz bl h with hlt | hge <;> omega),
        hmem9_s.getS_eq (bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw heq => by unfold OFF_M at heq; omega)]
    exact hMU_mem a b ha hb
  -- 1426..1431: branch on found = 0 vs found = 1, landing at lbl_bkz_pos_next (1432)
  have hmid : ∃ (sM : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (sw : Nat),
      GuardedRunsLe regions s10 sM (cyInsert k 18 + cyFPLLL k k + 2 * sw * cyIter k + 20)
                                   (cyInsert k 18 + cyFPLLL k k + 2 * sw * cyIter k + 20) ∧
      (p.d_swap_den : Int) ^ sw * lllPhi (gramMat Bf) ≤ (p.d_swap_num : Int) ^ sw * ((2 : Int) ^ (phiIncBits 18) * lllPhi (gramMat B)) ∧
      sM.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_pos_next) ∧
      FPRegs bl.lay sM ∧
      MemExcept s10 sM (BkzRunMod bl) ∧
      rdW sM (bl.bkzBase + OFF_RA_RUN) = rdW s (bl.bkzBase + OFF_RA_RUN) ∧
      rdW sM (bl.bkzBase + OFF_TOUR) = rdW s (bl.bkzBase + OFF_TOUR) ∧
      rdW sM (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos ∧
      getS sM (bl.lay.slot 20) FP_L_W = 1 ∧
      SameRowLat Bf B0 ∧
      FPCholeskyInv Bf MUf Df k FP_P (1341 / 1000) ∧
      (∀ j, j ≤ k → (j ≤ pos ∨ pos + m ≤ j) → bD (gramMat Bf) j ≤ bD (gramMat B) j) ∧
      (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) *
        ((1005 / 1000 : ℝ) * ceConst m *
          (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sM (bl.lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ r, r < k → getS sM (bl.lay.dAddr r) FP_L_W = Df r) ∧
      (∀ a b, a < k → b < a → getS sM (bl.lay.muAddr a b) FP_L_MU = MUf a b) := by
    rcases hf01 with rfl | rfl
    · -- found = 0: BEQ taken -> lbl_bkz_pos_next (1432)
      obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_br_ex (regions := regions) (s := s10)
        (idx := 1426) (target := 1432) (by omega) hpc10 dec_1426 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx10_10, getReg_x0, show (BitVec.ofNat 64 0 == 0#64) = true by decide]
            simp only [↓reduceIte, hpc10]
            exact congrArg s10.setPC (pc_branch_fwd (idx := 1426) (off := 24) (target := 1432) (by decide) (by decide)))
      have hbD_step : (bD (gramMat B) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) *
          ((1005 / 1000 : ℝ) * ceConst m *
            (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) := by
        have hgs_eq := gsSqQ_eq_bD_div B inv.hdet (show pos < k by omega)
        have hR : (gsSqQ B pos (by omega) : ℝ) = (bD (gramMat B) (pos + 1) : ℝ) / (bD (gramMat B) pos : ℝ) := by
          simpa using congrArg (Rat.cast (K := ℝ)) hgs_eq
        have hb0_pos : (0 : ℝ) < (bD (gramMat B) pos : ℝ) := by exact_mod_cast bD_gram_pos B inv.hdet (by omega)
        have hbd1 : (bD (gramMat B) (pos + 1) : ℝ) = (bD (gramMat B) pos : ℝ) * (gsSqQ B pos (by omega) : ℝ) := by
          rw [hR]; field_simp [hb0_pos.ne']
        rw [hbd1]
        exact mul_le_mul_of_nonneg_left (hf0 rfl) hb0_pos.le
      exact ⟨s11, B, MU, D, 0, (GuardedRunsLe.of_exact r11).mono (by omega) (by omega),
        by simp only [pow_zero, one_mul]; exact le_mul_of_one_le_left (lllPhi_pos B inv.hdet).le (one_le_pow₀ (by decide)),
        hpc11, FPRegs.of_sregs (fun r _ => hr11 r) hregs10, MemExcept.of_mem_eq hm11 _,
        by rw [rdW_of_mem_eq hm11]; exact hRA10,
        by rw [rdW_of_mem_eq hm11]; exact hT10,
        by rw [rdW_of_mem_eq hm11]; exact hP10,
        by rw [getS_of_mem_eq hm11]; exact htone10,
        hsame, inv, fun _ _ _ => le_rfl, hbD_step,
        fun r c hr hc => by rw [getS_of_mem_eq hm11]; exact hB10 r c hr hc,
        fun r hr => by rw [getS_of_mem_eq hm11]; exact hD10 r hr,
        fun a b ha hb => by rw [getS_of_mem_eq hm11]; exact hMU10 a b ha hb⟩
    · -- found = 1: BEQ not taken -> fpbkz_insert -> fplll_run -> lbl_bkz_pos_next (1432)
      obtain ⟨hnz, hc_max, hc_sum, hc_mem, hproj_le⟩ := hf1 rfl
      obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_br_ex (regions := regions) (s := s10)
        (idx := 1426) (target := 1427) (by omega) hpc10 dec_1426 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx10_10, getReg_x0, show (BitVec.ofNat 64 1 == 0#64) = false by decide]
            simp only [Bool.false_eq_true, ite_false, hpc10, pc_add4])
      have hregs11 := FPRegs.of_sregs (fun r _ => hr11 r) hregs10
      obtain ⟨s12, r12, hpc12, hm12, hx28_12, hr12⟩ := call_get_bkz_base bl.lay hk1 (idx := 1427)
        (by omega) hpc11 dec_1427
        (pc_jal_fwd (idx := 1427) (off := 72) (target := 1445) (by decide) (by decide)) hregs11
      have hregs12 := fpRegs_of_get_bkz_base_b hr12 hregs11
      have hx28_12' : s12.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_12]; rfl
      obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_ld_ex (regions := regions) (s := s12)
        (idx := 1428) (addr := bl.bkzBase + OFF_POS) (by omega) hpc12 dec_1428
        (by rw [hx28_12', show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
      have hregs13 := fpRegs_of_ne_b hr13 (by simp [IsSReg]) hregs12
      obtain ⟨s14, r14, hpc14, hm14, hx11_14, hr14⟩ := step_ld_ex (regions := regions) (s := s13)
        (idx := 1429) (addr := bl.bkzBase + OFF_M) (by omega) hpc13 dec_1429
        (by rw [(hr13 .x28 (by decide)).trans hx28_12', show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
      have hregs14 := fpRegs_of_ne_b hr14 (by simp [IsSReg]) hregs13
      obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (regions := regions) (s := s14)
        (idx := 1430) (target := lbl_fpbkz_insert) (rd := .x1) (by omega) hpc14 dec_1430
        (pc_jal_fwd (idx := 1430) (off := 1348) (target := 1767) (by decide) (by decide)) (by decide)
      have hregs15 := fpRegs_of_ne_b hr15 (by simp [IsSReg]) hregs14
      have hmeq15_10 : s15.mem = s10.mem := hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11)))
      -- Call run_fpbkz_insert
      obtain ⟨s16, B_ins, r16, hpc16, hregs16, hmem16, hP16, hB16, hlat_ins, hdet_ins, hbD_ins_out, hbD_ins_pos1, hsq_ins⟩ :=
        run_fpbkz_insert bl hm2 hstop hm26 (ret := 1431) (by omega) B inv.hdet hB_sq best_c hnz hc_max hc_sum
          hpc15 hx1_15
          (by rw [hr15 .x10 (by decide), hr14 .x10 (by decide), hx10_13, rdW_of_mem_eq (hm12.trans hm11)]; exact hP10)
          (by rw [hr15 .x11 (by decide), hx11_14, rdW_of_mem_eq (hm13.trans (hm12.trans hm11))]; exact hM10)
          hregs15
          (fun u => by rw [rdW_of_mem_eq hmeq15_10]; exact hc_mem u)
          (fun r c hr hc => by rw [getS_of_mem_eq hmeq15_10]; exact hB10 r c hr hc)
      -- 1431: JAL x1, lbl_fplll_run (ret = 1432)
      obtain ⟨s17, r17, hpc17, hm17, hx1_17, hr17⟩ := step_jal_ex (regions := regions) (s := s16)
        (idx := 1431) (target := lbl_fplll_run) (rd := .x1) (by omega) hpc16 dec_1431
        (pc_jal_bwd (idx := 1431) (off := 2095296) (target := 967) (by decide) (by decide) (by omega) (by omega)) (by decide)
      have hregs17 := fpRegs_of_ne_b hr17 (by simp [IsSReg]) hregs16
      have htone17 : getS s17 (bl.lay.slot 20) FP_L_W = 1 := by
        rw [getS_of_mem_eq hm17, hmem16.getS_eq hslot20_ok.lt_pow64 (fun w hw => insMod_disjoint_slot20 bl hw),
            getS_of_mem_eq hmeq15_10]
        exact htone10
      have hphi_ins := hadamard_lllPhi_bound_616 p B_ins hdet_ins hsq_ins hk2
      rw [hp_eh] at hphi_ins
      obtain ⟨s18, Bf, MUf, Df, swf, r18, hphi_swf, hpc18, hregs18, hmem18, htone18, hlat_f, hinv_f, hbD_f, hB18, hD18, hMU18⟩ :=
        run_fplll_run bl.lay p B_ins (maxSwaps := maxSwaps616 k) (ret := 1432) hk2 (by omega) hdet_ins
          (fun r hr => hp_M ▸ hsq_ins r hr) hphi_ins hpc17 hx1_17 hregs17 htone17
          (fun r c hr hc => by rw [getS_of_mem_eq hm17]; exact hB16 r c hr hc)
      rw [hp_alpha] at hinv_f
      have hcy_ins : cyInsert k m ≤ cyInsert k 18 := by
        unfold cyInsert cyInsAbsLp cyInsOuter
        have h1 := Nat.mul_le_mul_right (cyInsNegCol k + 35) hmβ
        have h2 := Nat.mul_le_mul_right (cyInsWhile k + 27) (show m - 1 ≤ 18 - 1 by omega)
        omega
      have hcy_split : cyFPLLL k (2 * swf + k) = cyFPLLL k k + 2 * swf * cyIter k := by
        unfold cyFPLLL; rw [Nat.add_mul]; omega
      have hr_all : GuardedRunsLe regions s10 s18
          (cyInsert k 18 + cyFPLLL k k + 2 * swf * cyIter k + 20)
          (cyInsert k 18 + cyFPLLL k k + 2 * swf * cyIter k + 20) :=
        ((GuardedRunsLe.of_exact r11).thenDo r12 |>.thenDo (GuardedRunsLe.of_exact r13)
          |>.thenDo (GuardedRunsLe.of_exact r14) |>.thenDo (GuardedRunsLe.of_exact r15)
          |>.thenDo r16 |>.thenDo (GuardedRunsLe.of_exact r17) |>.thenDo r18).mono
          (by rw [hcy_split]; omega) (by rw [hcy_split]; omega)
      have hphi_step : (p.d_swap_den : Int) ^ swf * lllPhi (gramMat Bf) ≤
          (p.d_swap_num : Int) ^ swf * ((2 : Int) ^ (phiIncBits 18) * lllPhi (gramMat B)) :=
        hphi_swf.trans (mul_le_mul_of_nonneg_left
          (lllPhi_insert_le hk512 inv hdet_ins hsq_ins hstop hmβ hbD_ins_out) (by positivity))
      have hmem_s10_s18 : MemExcept s10 s18 (BkzRunMod bl) :=
        ((MemExcept.of_mem_eq hmeq15_10 _).trans (hmem16.mono fun _ h => insMod_subset_bkzRunMod bl h)).trans
          ((MemExcept.of_mem_eq hm17 _).trans (hmem18.mono fun _ h => fplllMod_subset_bkzRunMod bl h))
      have hRA18 : rdW s18 (bl.bkzBase + OFF_RA_RUN) = rdW s (bl.bkzBase + OFF_RA_RUN) := by
        rw [hmem18 _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (bl.fplllMod_disjoint_bkz (by omega)),
            rdW_of_mem_eq hm17,
            hmem16 _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (insMod_disjoint_hdr_run bl).1,
            rdW_of_mem_eq hmeq15_10]; exact hRA10
      have hT18 : rdW s18 (bl.bkzBase + OFF_TOUR) = rdW s (bl.bkzBase + OFF_TOUR) := by
        rw [hmem18 _ (by unfold OFF_TOUR BKZ_EXTRA_WORDS at *; omega) (bl.fplllMod_disjoint_bkz (by omega)),
            rdW_of_mem_eq hm17,
            hmem16 _ (by unfold OFF_TOUR BKZ_EXTRA_WORDS at *; omega) (insMod_disjoint_hdr_run bl).2,
            rdW_of_mem_eq hmeq15_10]; exact hT10
      have hP18 : rdW s18 (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
        rw [hmem18 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (bl.fplllMod_disjoint_bkz (by omega)),
            rdW_of_mem_eq hm17]; exact hP16
      have hbD_step : (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) *
          ((1005 / 1000 : ℝ) * ceConst m *
            (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) := by
        have h1 : (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B_ins) (pos + 1) : ℝ) := by
          exact_mod_cast hbD_f (pos + 1) (by omega)
        have h2 : (bD (gramMat B_ins) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) * (projSqNormQ B pos m hstop best_c : ℝ) := by
          have hR := Rat.cast_le (K := ℝ).mpr hbD_ins_pos1
          simpa using hR
        have hb0_nn : (0 : ℝ) ≤ (bD (gramMat B) pos : ℝ) := by exact_mod_cast (bD_gram_pos B inv.hdet (by omega)).le
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hproj_le hb0_nn)
      exact ⟨s18, Bf, MUf, Df, swf, hr_all, hphi_step, hpc18, hregs18, hmem_s10_s18, hRA18, hT18, hP18, htone18,
        sameRowLat_trans hlat_f (sameRowLat_trans hlat_ins hsame), hinv_f,
        fun j hj hside => (hbD_f j hj).trans (le_of_eq (hbD_ins_out j hside)),
        hbD_step, hB18, hD18, hMU18⟩
  obtain ⟨sM, Bf, MUf, Df, swM, rM, hphiM, hpcM, hregsM, hmemM, hRAM, hTM, hPM, htoneM, hlatf, hinvf, hbD_out, hbD_step, hBM, hDM, hMUM⟩ := hmid
  -- 1432..1436: OFF_POS := pos + 1; J lbl_bkz_pos_lp
  obtain ⟨sN1, rN1, hpcN1, hmN1, hx28_N1, hrN1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1432)
    (by omega) hpcM dec_1432
    (pc_jal_fwd (idx := 1432) (off := 52) (target := 1445) (by decide) (by decide)) hregsM
  have hregsN1 := fpRegs_of_get_bkz_base_b hrN1 hregsM
  have hx28_N1' : sN1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_N1]; rfl
  obtain ⟨sN2, rN2, hpcN2, hmN2, hx5_N2, hrN2⟩ := step_ld_ex (regions := regions) (s := sN1)
    (idx := 1433) (addr := bl.bkzBase + OFF_POS) (by omega) hpcN1 dec_1433
    (by rw [hx28_N1', show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
  have hregsN2 := fpRegs_of_ne_b hrN2 (by simp [IsSReg]) hregsN1
  obtain ⟨sN3, rN3, hpcN3, hmN3, hx5_N3, hrN3⟩ := step_addi_nat_ex (regions := regions) (s := sN2)
    (idx := 1434) (rd := .x5) (rs1 := .x5) (a := pos) (off := 1) (imm := 1)
    (by omega) hpcN2 dec_1434 (by rw [hx5_N2, rdW_of_mem_eq hmN1]; exact hPM) (by decide) rfl (by decide)
  have hregsN3 := fpRegs_of_ne_b hrN3 (by simp [IsSReg]) hregsN2
  obtain ⟨sN4, rN4, hpcN4, hwrN4, hfrN4, hrN4⟩ := step_sd_ex (regions := regions) (s := sN3)
    (idx := 1435) (addr := bl.bkzBase + OFF_POS) (by omega) hpcN3 dec_1435
    (by rw [(hrN3 .x28 (by decide)).trans ((hrN2 .x28 (by decide)).trans hx28_N1'),
            show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hpos_w.1 hpos_w.2.1 hpos_w.2.2
  have hregsN4 := FPRegs.of_sregs (fun r _ => hrN4 r) hregsN3
  obtain ⟨sf, rN5, hpcf, hmN5, hrN5⟩ := step_j_ex (regions := regions) (s := sN4)
    (idx := 1436) (target := lbl_bkz_pos_lp) (off := 2097072) (by omega) hpcN4 dec_1436
    (pc_jal_bwd (idx := 1436) (off := 2097072) (target := 1416) (by decide) (by decide) (by omega) (by omega))
  have hregsf := FPRegs.of_sregs (fun r _ => hrN5 r) hregsN4
  have hmeqN3_M : sN3.mem = sM.mem := hmN3.trans (hmN2.trans hmN1)
  have hmemN4_N3 : MemExcept sN3 sN4 (fun a => a = bl.bkzBase + OFF_POS) := fun a ha hn => hfrN4 a ha hn
  have hmem_sf_M : MemExcept sM sf (fun a => a = bl.bkzBase + OFF_POS) :=
    (MemExcept.of_mem_eq hmeqN3_M _).trans (hmemN4_N3.trans (MemExcept.of_mem_eq hmN5 _))
  have hmem_all : MemExcept s sf (BkzRunMod bl) :=
    (hmem10_s.trans hmemM).trans (hmem_sf_M.mono fun a ha => by
      subst ha; exact bkzHdr_subset_bkzRunMod bl (by unfold OFF_POS BKZ_EXTRA_WORDS; decide))
  have hr_pre :=
    r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
    |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
    |>.thenDo (GuardedRunsLe.of_exact r6) |>.thenDo r7
    |>.thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
  have hr_post :=
    rN1.thenDo (GuardedRunsLe.of_exact rN2) |>.thenDo (GuardedRunsLe.of_exact rN3)
    |>.thenDo (GuardedRunsLe.of_exact rN4) |>.thenDo (GuardedRunsLe.of_exact rN5)
  have hr_tot : GuardedRunsLe regions s sf (cyPosStepBase k + 2 * swM * cyIter k) (cyPosStepBase k + 2 * swM * cyIter k) :=
    (((hr_pre.thenDo r10).thenDo rM).thenDo hr_post).mono
      (by unfold cyPosStepBase; omega) (by unfold cyPosStepBase; omega)
  have hlt20 : bl.lay.slot 20 + 8 * FP_L_W ≤ bl.bkzBase := by
    have ha : bl.lay.slot 20 + 8 * FP_L_W ≤ bl.lay.bBase := by unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
    have hb : bl.lay.bBase ≤ bl.bkzBase := by
      unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
        FPLayout.dBase FPLayout.btmpBase; omega
    omega
  refine ⟨sf, Bf, MUf, Df, swM, hr_tot, hphiM, hpcf, hregsf, hmem_all,
    by rw [hmem_sf_M _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_RUN OFF_POS; omega)]; exact hRAM,
    by rw [hmem_sf_M _ (by unfold OFF_TOUR BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_TOUR OFF_POS; omega)]; exact hTM,
    by rw [rdW_of_mem_eq hmN5, hwrN4, hx5_N3],
    by rw [hmem_sf_M.getS_eq hslot20_ok.lt_pow64 (fun w hw heq => by unfold OFF_POS at heq; omega)]; exact htoneM,
    hlatf, hinvf, hbD_out, hbD_step,
    fun r c hr hc => by
      have hb := bAddr_bounds_bkz bl hr hc
      rw [hmem_sf_M.getS_eq (bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw heq => by unfold OFF_POS at heq; omega)]
      exact hBM r c hr hc,
    fun r hr => by
      have hd := dAddr_bounds_bkz bl hr
      rw [hmem_sf_M.getS_eq (bl.lay.dAddr_ok hr).lt_pow64 (fun w hw heq => by unfold OFF_POS at heq; omega)]
      exact hDM r hr,
    fun a b ha hb => by
      have hmu := muAddr_bounds_bkz bl ha hb
      rw [hmem_sf_M.getS_eq (bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw heq => by unfold OFF_POS at heq; omega)]
      exact hMUM a b ha hb⟩

/-- Full inner `bkz_pos_lp` loop (`1416..1437`): sweeps `pos = 0 .. k - 2` and exits to `lbl_bkz_tour_next`,
producing the full sequence `Bseq : Nat → Fin k → Fin k → Int` of intermediate bases for Gauss–Seidel contraction. -/
private theorem bkz_pos_loop {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 1341 / 1000) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 880) (hp_eh : p.e_half = 693)
    (hk2 : 2 ≤ k) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 426) :
    ∀ (rem pos : Nat) (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      pos + rem = k - 1 →
      SameRowLat B B0 →
      FPCholeskyInv B MU D k FP_P (1341 / 1000) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_pos_lp) →
      FPRegs bl.lay s →
      rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      getS s (bl.lay.slot 20) FP_L_W = 1 →
      (∀ r c (hr : r < k) (hc : c < k), getS s (bl.lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ r, r < k → getS s (bl.lay.dAddr r) FP_L_W = D r) →
      (∀ a b, a < k → b < a → getS s (bl.lay.muAddr a b) FP_L_MU = MU a b) →
      ∃ (sf : State) (Bseq : Nat → Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (sw : Nat),
        GuardedRunsLe regions s sf (rem * cyPosStepBase k + 2 * sw * cyIter k + 20) (rem * cyPosStepBase k + 2 * sw * cyIter k + 20) ∧
        (p.d_swap_den : Int) ^ sw * lllPhi (gramMat (Bseq (k - 1))) ≤
          (p.d_swap_num : Int) ^ sw * ((2 : Int) ^ (rem * phiIncBits 18) * lllPhi (gramMat B)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_tour_next) ∧
        FPRegs bl.lay sf ∧
        MemExcept s sf (BkzRunMod bl) ∧
        rdW sf (bl.bkzBase + OFF_RA_RUN) = rdW s (bl.bkzBase + OFF_RA_RUN) ∧
        rdW sf (bl.bkzBase + OFF_TOUR) = rdW s (bl.bkzBase + OFF_TOUR) ∧
        getS sf (bl.lay.slot 20) FP_L_W = 1 ∧
        Bseq pos = B ∧
        (∀ t, pos ≤ t → t ≤ k - 1 → SameRowLat (Bseq t) B0 ∧ (Matrix.of (Bseq t)).det ≠ 0) ∧
        FPCholeskyInv (Bseq (k - 1)) MUf Df k FP_P (1341 / 1000) ∧
        (∀ t, pos ≤ t → t < k - 1 → ∀ j, j ≤ k →
          (j ≤ t ∨ t + min 18 (k - t) ≤ j) → bD (gramMat (Bseq (t + 1))) j ≤ bD (gramMat (Bseq t)) j) ∧
        (∀ t, pos ≤ t → t < k - 1 →
          let m := min 18 (k - t)
          (bD (gramMat (Bseq (t + 1))) (t + 1) : ℝ) ≤ (bD (gramMat (Bseq t)) t : ℝ) *
            ((1005 / 1000 : ℝ) * ceConst m *
              (∏ u : Fin m, (gsSqQ (Bseq t) (t + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (bl.lay.bAddr r c) FP_L_B = Bseq (k - 1) ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ r, r < k → getS sf (bl.lay.dAddr r) FP_L_W = Df r) ∧
        (∀ a b, a < k → b < a → getS sf (bl.lay.muAddr a b) FP_L_MU = MUf a b) := by
  have hk1 := bl.lay.hk1
  have hk512 : k ≤ 768 := bl.lay.hkN
  have hpos_w := bl.hdr_word_ok (w := 3) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro pos B MU D s hsum hsame inv hpc hregs hP htone hB hD hMU
    have hpos_eq : pos = k - 1 := by omega
    subst hpos_eq
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1416)
      (by omega) hpc dec_1416
      (pc_jal_fwd (idx := 1416) (off := 116) (target := 1445) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_get_bkz_base_b hr1 hregs
    have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
    obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1417) (addr := bl.bkzBase + OFF_POS) (by omega) hpc1 dec_1417
      (by rw [hx28_1', show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne_b hr2 (by simp [IsSReg]) hregs1
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (s := s2)
      (idx := 1418) (rd := .x6) (rs1 := .x8) (a := k) (by omega) hpc2 dec_1418 hregs2.hx8
      (by omega) (by omega) (by decide)
    have hregs3 := fpRegs_of_ne_b hr3 (by simp [IsSReg]) hregs2
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 1419) (target := 1437) (by omega) hpc3 dec_1419 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x10 (by decide), hx10_2, rdW_of_mem_eq hm1, hP, hx6_3,
              bv64_bge_true_of_ge le_rfl (by omega), hpc3]
          exact congrArg s3.setPC (pc_branch_fwd (idx := 1419) (off := 72) (target := 1437) (by decide) (by decide)))
    have hmeq : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hr_tot : GuardedRunsLe regions s s4 (0 * cyPosStepBase k + 2 * 0 * cyIter k + 20) (0 * cyPosStepBase k + 2 * 0 * cyIter k + 20) :=
      (r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
        |>.thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega)
    exact ⟨s4, fun _ => B, MU, D, 0, hr_tot, by simp, hpc4, FPRegs.of_sregs (fun r _ => hr4 r) hregs3,
      MemExcept.of_mem_eq hmeq _,
      rdW_of_mem_eq hmeq _, rdW_of_mem_eq hmeq _,
      by rw [getS_of_mem_eq hmeq]; exact htone, rfl,
      fun _ _ _ => ⟨hsame, inv.hdet⟩, inv,
      fun _ h1 h2 => absurd h1 (by omega),
      fun _ h1 h2 => absurd h1 (by omega),
      fun r c hr hc => by rw [getS_of_mem_eq hmeq]; exact hB r c hr hc,
      fun r hr => by rw [getS_of_mem_eq hmeq]; exact hD r hr,
      fun a b ha hb => by rw [getS_of_mem_eq hmeq]; exact hMU a b ha hb⟩
  | succ rem ih =>
    intro pos B MU D s hsum hsame inv hpc hregs hP htone hB hD hMU
    have hpos_lt : pos < k - 1 := by omega
    obtain ⟨s1, B1, MU1, D1, sw1, r1, hphi1, hpc1, hregs1, hmem1, hRA1, hT1, hP1, htone1, hsame1, inv1, hbD_out1, hbD_step1, hB1, hD1, hMU1⟩ :=
      bkz_pos_step bl p B0 hp_alpha hp_M hp_eh hk2 hdet0 hrows0 hpos_lt hsame inv hpc hregs hP htone hB hD hMU
    obtain ⟨sf, Bseq', MUf, Df, swf, rf, hphif, hpcf, hregsf, hmemf, hRAf, hTf, htonef, hseq_pos1, hlat_seq, hinvf, hbD_seq, hstep_seq, hBf, hDf, hMUf⟩ :=
      ih (pos + 1) B1 MU1 D1 s1 (by omega) hsame1 inv1 hpc1 hregs1 hP1 htone1 hB1 hD1 hMU1
    let Bseq : Nat → Fin k → Fin k → Int := fun t => if t = pos then B else Bseq' t
    have hseq_k1 : Bseq (k - 1) = Bseq' (k - 1) := by dsimp [Bseq]; rw [if_neg (by omega)]
    have hphi_tot : (p.d_swap_den : Int) ^ (sw1 + swf) * lllPhi (gramMat (Bseq (k - 1))) ≤
        (p.d_swap_num : Int) ^ (sw1 + swf) * ((2 : Int) ^ ((rem + 1) * phiIncBits 18) * lllPhi (gramMat B)) := by
      rw [hseq_k1, show (rem + 1) * phiIncBits 18 = phiIncBits 18 + rem * phiIncBits 18 by ring]
      exact phi_step_compose p.hd_swap_den_pos hphi1 hphif
    have hsw_cy : 2 * sw1 * cyIter k + 2 * swf * cyIter k = 2 * (sw1 + swf) * cyIter k := by ring
    refine ⟨sf, Bseq, MUf, Df, sw1 + swf,
      (r1.thenDo rf).mono (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega),
      hphi_tot, hpcf, hregsf, hmem1.trans hmemf, hRAf.trans hRA1, hTf.trans hT1, htonef,
      by simp [Bseq], ?_, by rw [hseq_k1]; exact hinvf, ?_, ?_,
      by rw [hseq_k1]; exact hBf, hDf, hMUf⟩
    · intro t ht1 ht2
      by_cases hteq : t = pos
      · subst hteq; simp only [Bseq, ↓reduceIte]; exact ⟨hsame, inv.hdet⟩
      · simp only [Bseq, hteq, ↓reduceIte]; exact hlat_seq t (by omega) ht2
    · intro t ht1 ht2 j hj hside
      by_cases hteq : t = pos
      · rw [hteq]
        have h1 : Bseq pos = B := by simp [Bseq]
        have h2 : Bseq (pos + 1) = B1 := by simp [Bseq, hseq_pos1]
        rw [h1, h2]; exact hbD_out1 j hj (by rwa [← hteq])
      · have h1 : Bseq t = Bseq' t := by simp [Bseq, hteq]
        have h2 : Bseq (t + 1) = Bseq' (t + 1) := by dsimp [Bseq]; rw [if_neg (by omega)]
        rw [h1, h2]; exact hbD_seq t (by omega) ht2 j hj hside
    · intro t ht1 ht2
      by_cases hteq : t = pos
      · rw [hteq]
        have h1 : Bseq pos = B := by simp [Bseq]
        have h2 : Bseq (pos + 1) = B1 := by simp [Bseq, hseq_pos1]
        dsimp only; rw [h1, h2]; exact hbD_step1
      · have h1 : Bseq t = Bseq' t := by simp [Bseq, hteq]
        have h2 : Bseq (t + 1) = Bseq' (t + 1) := by dsimp [Bseq]; rw [if_neg (by omega)]
        dsimp only; rw [h1, h2]; exact hstep_seq t (by omega) ht2

/-- One full tour (`1411..1441`) returning to `lbl_bkz_tour_lp` with `OFF_TOUR := tour + 1`. -/
private theorem bkz_tour_step {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 1341 / 1000) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 880) (hp_eh : p.e_half = 693)
    (hk2 : 2 ≤ k) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 426)
    {tour : Nat} (htour : tour < BKZ_RUN_TOURS)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int} {s : State}
    (hsame : SameRowLat B B0)
    (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_tour_lp))
    (hregs : FPRegs bl.lay s)
    (htour_mem : rdW s (bl.bkzBase + OFF_TOUR) = BitVec.ofNat 64 tour)
    (htone : getS s (bl.lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (bl.lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ r, r < k → getS s (bl.lay.dAddr r) FP_L_W = D r)
    (hMU_mem : ∀ a b, a < k → b < a → getS s (bl.lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (sw : Nat),
      GuardedRunsLe regions s sf (cyTourBase k + 2 * sw * cyIter k) (cyTourBase k + 2 * sw * cyIter k) ∧
      (p.d_swap_den : Int) ^ sw * lllPhi (gramMat Bf) ≤
        (p.d_swap_num : Int) ^ sw * ((2 : Int) ^ ((k - 1) * phiIncBits 18) * lllPhi (gramMat B)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_tour_lp) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (BkzRunMod bl) ∧
      rdW sf (bl.bkzBase + OFF_RA_RUN) = rdW s (bl.bkzBase + OFF_RA_RUN) ∧
      rdW sf (bl.bkzBase + OFF_TOUR) = BitVec.ofNat 64 (tour + 1) ∧
      getS sf (bl.lay.slot 20) FP_L_W = 1 ∧
      SameRowLat Bf B0 ∧
      FPCholeskyInv Bf MUf Df k FP_P (1341 / 1000) ∧
      (k < 18 → (bD (gramMat Bf) 1 : ℝ) ≤ (736150000000 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) ∧
      (∀ (h26 : 18 ≤ k) (c : ℝ) (hc : 0 ≤ c),
        (∀ j, j ≤ k → logProf B j ≤ (j : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ) +
          (7014 / 100000 : ℝ) * gsWeight k j / 2 + tailOffset k 18 (100 / 100) j + c * gsWeight k j) →
        let lam : ℝ := (4 * 18 * 17 : ℝ) / ((k : ℝ) ^ 2 + 4 * 18 * 17)
        ∀ j, j ≤ k → logProf Bf j ≤ (j : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ) +
          (7014 / 100000 : ℝ) * gsWeight k j / 2 + tailOffset k 18 (100 / 100) j + (1 - lam) * c * gsWeight k j) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (bl.lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ r, r < k → getS sf (bl.lay.dAddr r) FP_L_W = Df r) ∧
      (∀ a b, a < k → b < a → getS sf (bl.lay.muAddr a b) FP_L_MU = MUf a b) := by
  have hk1 := bl.lay.hk1
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have htour_w := bl.hdr_word_ok (w := 2) (by decide)
  have hpos_w := bl.hdr_word_ok (w := 3) (by decide)
  have hslot20_ok : BufOk regions (bl.lay.slot 20) FP_L_W true := by simpa using bl.lay.slot_ok (idx := 20) (w := 1) (by decide)
  have hlt20 : bl.lay.slot 20 + 8 * FP_L_W ≤ bl.bkzBase := by
    have ha : bl.lay.slot 20 + 8 * FP_L_W ≤ bl.lay.bBase := by unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
    have hb : bl.lay.bBase ≤ bl.bkzBase := by
      unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
        FPLayout.dBase FPLayout.btmpBase; omega
    omega
  -- 1411..1415: check tour < 656, set OFF_POS := 0
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1411)
    (by omega) hpc dec_1411
    (pc_jal_fwd (idx := 1411) (off := 136) (target := 1445) (by decide) (by decide)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_b hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1412) (addr := bl.bkzBase + OFF_TOUR) (by omega) hpc1 dec_1412
    (by rw [hx28_1', show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    htour_w.toRead.1 htour_w.toRead.2.1 htour_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_b hr2 (by simp [IsSReg]) hregs1
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
    (idx := 1413) (rd := .x6) (rs1 := .x0) (a := 0) (off := 2047) (imm := 2047)
    (by omega) hpc2 dec_1413 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs3 := fpRegs_of_ne_b hr3 (by simp [IsSReg]) hregs2
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
    (idx := 1414) (target := 1415) (by omega) hpc3 dec_1414 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]
        rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, htour_mem, hx6_3,
            show (0 + 2047 : Nat) = 2047 by decide,
            bv64_bge_false_of_lt (by unfold BKZ_RUN_TOURS at htour; exact htour) (by decide), hpc3, pc_add4]; rfl)
  have hregs4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4)
    (idx := 1415) (addr := bl.bkzBase + OFF_POS) (by omega) hpc4 dec_1415
    (by rw [(hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1')),
            show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hpos_w.1 hpos_w.2.1 hpos_w.2.2
  have hregs5 := FPRegs.of_sregs (fun r _ => hr5 r) hregs4
  have hmeq4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hmem5_s : MemExcept s s5 (fun a => a = bl.bkzBase + OFF_POS) :=
    (MemExcept.of_mem_eq hmeq4_s _).trans (fun a ha hn => hfr5 a ha hn)
  -- Run bkz_pos_loop (rem = k - 1, pos = 0)
  obtain ⟨s6, Bseq, MUf, Df, sw6, r6, hphi6, hpc6, hregs6, hmem6, hRA6, hT6, htone6, hseq0, hlat_seq, hinvf, hbD_seq, hstep_seq, hB6, hD6, hMU6⟩ :=
    bkz_pos_loop bl p B0 hp_alpha hp_M hp_eh hk2 hdet0 hrows0 (k - 1) 0 B MU D s5 (by omega) hsame inv hpc5 hregs5
      (by rw [hwr5, getReg_x0])
      (by rw [hmem5_s.getS_eq hslot20_ok.lt_pow64 (fun w hw heq => by unfold OFF_POS at heq; omega)]; exact htone)
      (fun r c hr hc => by
        have hb := bAddr_bounds_bkz bl hr hc
        rw [hmem5_s.getS_eq (bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw heq => by unfold OFF_POS at heq; omega)]
        exact hB_mem r c hr hc)
      (fun r hr => by
        have hd := dAddr_bounds_bkz bl hr
        rw [hmem5_s.getS_eq (bl.lay.dAddr_ok hr).lt_pow64 (fun w hw heq => by unfold OFF_POS at heq; omega)]
        exact hD_mem r hr)
      (fun a b ha hb => by
        have hmu := muAddr_bounds_bkz bl ha hb
        rw [hmem5_s.getS_eq (bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw heq => by unfold OFF_POS at heq; omega)]
        exact hMU_mem a b ha hb)
  have hRA6' : rdW s6 (bl.bkzBase + OFF_RA_RUN) = rdW s (bl.bkzBase + OFF_RA_RUN) := by
    rw [hRA6, hmem5_s _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_RUN OFF_POS; omega)]
  have hT6' : rdW s6 (bl.bkzBase + OFF_TOUR) = BitVec.ofNat 64 tour := by
    rw [hT6, hmem5_s _ (by unfold OFF_TOUR BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_TOUR OFF_POS; omega)]; exact htour_mem
  -- 1437..1441: OFF_TOUR := tour + 1; J lbl_bkz_tour_lp
  obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := call_get_bkz_base bl.lay hk1 (idx := 1437)
    (by omega) hpc6 dec_1437
    (pc_jal_fwd (idx := 1437) (off := 32) (target := 1445) (by decide) (by decide)) hregs6
  have hregs7 := fpRegs_of_get_bkz_base_b hr7 hregs6
  have hx28_7' : s7.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_7]; rfl
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7)
    (idx := 1438) (addr := bl.bkzBase + OFF_TOUR) (by omega) hpc7 dec_1438
    (by rw [hx28_7', show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    htour_w.toRead.1 htour_w.toRead.2.1 htour_w.toRead.2.2 (by decide)
  have hregs8 := fpRegs_of_ne_b hr8 (by simp [IsSReg]) hregs7
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_addi_nat_ex (regions := regions) (s := s8)
    (idx := 1439) (rd := .x5) (rs1 := .x5) (a := tour) (off := 1) (imm := 1)
    (by omega) hpc8 dec_1439 (by rw [hx5_8, rdW_of_mem_eq hm7]; exact hT6') (by decide) rfl (by decide)
  have hregs9 := fpRegs_of_ne_b hr9 (by simp [IsSReg]) hregs8
  obtain ⟨s10, r10, hpc10, hwr10, hfr10, hr10⟩ := step_sd_ex (regions := regions) (s := s9)
    (idx := 1440) (addr := bl.bkzBase + OFF_TOUR) (by omega) hpc9 dec_1440
    (by rw [(hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans hx28_7'),
            show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    htour_w.1 htour_w.2.1 htour_w.2.2
  have hregs10 := FPRegs.of_sregs (fun r _ => hr10 r) hregs9
  obtain ⟨sf, r11, hpcf, hm11, hr11⟩ := step_j_ex (regions := regions) (s := s10)
    (idx := 1441) (target := lbl_bkz_tour_lp) (off := 2097032) (by omega) hpc10 dec_1441
    (pc_jal_bwd (idx := 1441) (off := 2097032) (target := 1411) (by decide) (by decide) (by omega) (by omega))
  have hregsf := FPRegs.of_sregs (fun r _ => hr11 r) hregs10
  have hmeq9_6 : s9.mem = s6.mem := hm9.trans (hm8.trans hm7)
  have hmem10_9 : MemExcept s9 s10 (fun a => a = bl.bkzBase + OFF_TOUR) := fun a ha hn => hfr10 a ha hn
  have hmem_sf_6 : MemExcept s6 sf (fun a => a = bl.bkzBase + OFF_TOUR) :=
    (MemExcept.of_mem_eq hmeq9_6 _).trans (hmem10_9.trans (MemExcept.of_mem_eq hm11 _))
  have hmem_all : MemExcept s sf (BkzRunMod bl) :=
    ((hmem5_s.mono fun a ha => by subst ha; exact bkzHdr_subset_bkzRunMod bl (by unfold OFF_POS BKZ_EXTRA_WORDS; decide)).trans hmem6).trans
      (hmem_sf_6.mono fun a ha => by subst ha; exact bkzHdr_subset_bkzRunMod bl (by unfold OFF_TOUR BKZ_EXTRA_WORDS; decide))
  have hr_pre := r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
    |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
  have hr_post := r7.thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
    |>.thenDo (GuardedRunsLe.of_exact r10) |>.thenDo (GuardedRunsLe.of_exact r11)
  have hr_tot : GuardedRunsLe regions s sf (cyTourBase k + 2 * sw6 * cyIter k) (cyTourBase k + 2 * sw6 * cyIter k) :=
    ((hr_pre.thenDo r6).thenDo hr_post).mono (by unfold cyTourBase; omega) (by unfold cyTourBase; omega)
  -- Small k (< 26) direct Hermite bound from pos = 0 preserved through pos = 1 .. k - 2
  have hsmall : k < 18 → (bD (gramMat (Bseq (k - 1))) 1 : ℝ) ≤
      (736150000000 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
    intro hklt
    have hmon1 : ∀ t, 1 ≤ t → t ≤ k - 1 → bD (gramMat (Bseq t)) 1 ≤ bD (gramMat (Bseq 1)) 1 := by
      intro t ht1 ht2
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht0 : t = 0
        · subst ht0; exact le_rfl
        · exact (hbD_seq t (Nat.zero_le _) (by omega) 1 (by omega) (Or.inl (by omega))).trans (ih (by omega) (by omega))
    have hle1 : (bD (gramMat (Bseq (k - 1))) 1 : ℝ) ≤ (bD (gramMat (Bseq 1)) 1 : ℝ) := by
      exact_mod_cast hmon1 (k - 1) (by omega) le_rfl
    have hstep0 := hstep_seq 0 le_rfl (by omega)
    have hm_eq : min 18 (k - 0) = k := by omega
    dsimp only at hstep0
    rw [hseq0] at hstep0
    have hprod0 := prod_gsSqQ_block_eq B inv.hdet (show 0 + min 18 (k - 0) ≤ k by omega)
    rw [hprod0] at hstep0
    simp only [Nat.zero_add, hm_eq] at hstep0
    rw [bD_zero, bD_gram_full_eq, det_sq_eq_of_sameRowLat_bkz hsame hdet0] at hstep0
    simp only [Int.cast_one, div_one, one_mul] at hstep0
    have hdet_rpow : ((((Matrix.of B0).det ^ 2 : Int) : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) =
        (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
      have hcast : (((Matrix.of B0).det ^ 2 : Int) : ℝ) = (|(Matrix.of B0).det| : ℝ) ^ 2 := by
        push_cast; rw [sq_abs]
      rw [hcast, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      exact congrArg (fun e : ℝ => (|(Matrix.of B0).det| : ℝ) ^ e) (by rw [Nat.cast_ofNat, mul_one_div])
    rw [hdet_rpow] at hstep0
    have hcoef : (1005 / 1000 : ℝ) * ceConst k ≤ (736150000000 : ℝ) ^ 2 := by
      unfold ceConst
      have hnum : (ceNum36 k : ℝ) ≤ 600000 := by
        interval_cases k <;> norm_num [ceNum36]
      linarith
    have hdet_nn : (0 : ℝ) ≤ (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    exact (hle1.trans hstep0).trans (mul_le_mul_of_nonneg_right hcoef hdet_nn)
  -- Large k (18 ≤ k) Gauss–Seidel sweep contraction
  have hlarge : ∀ (h26 : 18 ≤ k) (c : ℝ) (hc : 0 ≤ c),
      (∀ j, j ≤ k → logProf B j ≤ (j : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ) +
        (7014 / 100000 : ℝ) * gsWeight k j / 2 + tailOffset k 18 (100 / 100) j + c * gsWeight k j) →
      let lam : ℝ := (4 * 18 * 17 : ℝ) / ((k : ℝ) ^ 2 + 4 * 18 * 17)
      ∀ j, j ≤ k → logProf (Bseq (k - 1)) j ≤ (j : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ) +
        (7014 / 100000 : ℝ) * gsWeight k j / 2 + tailOffset k 18 (100 / 100) j + (1 - lam) * c * gsWeight k j := by
    intro h26 c hc hS0
    have hgs := bkz_gs_sweep_contraction (k := k) (β := 18) (by decide) h26
      (mu := 7014 / 100000) (D := 100 / 100) (c := c) (by norm_num) hc
      (Real.log (|(Matrix.of B0).det| : ℝ)) bkzClog
      (by rw [show ((18 : Nat) : ℝ) - 1 = 17 by norm_num]; exact log_C26_le)
      (fun m hm2 hm26 => by simpa [bkzClog] using log_Cm_tail_le hm2 hm26)
      (fun t j => logProf (Bseq t) j)
      (fun j hj => by rw [hseq0]; exact hS0 j hj)
      (fun t _ => logProf_zero (Bseq t))
      (fun t ht => logProf_k_of_sameRowLat (hlat_seq t (Nat.zero_le _) ht).1 hdet0)
      (fun pos hpos j hj hside =>
        logProf_mono (hlat_seq (pos + 1) (Nat.zero_le _) (by omega)).2 hj (hbD_seq pos (Nat.zero_le _) hpos j hj hside))
      (fun pos hpos =>
        logProf_step_of_bD_bound (Bseq pos) (Bseq (pos + 1))
          (hlat_seq pos (Nat.zero_le _) (by omega)).2
          (hlat_seq (pos + 1) (Nat.zero_le _) (by omega)).2
          (by omega) (by omega) (by omega)
          (hstep_seq pos (Nat.zero_le _) hpos))
    rw [show ((18 : Nat) : ℝ) - 1 = 17 by norm_num] at hgs
    exact hgs
  refine ⟨sf, Bseq (k - 1), MUf, Df, sw6, hr_tot, hphi6, hpcf, hregsf, hmem_all,
    by rw [hmem_sf_6 _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_RUN OFF_TOUR; omega)]; exact hRA6',
    by rw [rdW_of_mem_eq hm11, hwr10, hx5_9],
    by rw [hmem_sf_6.getS_eq hslot20_ok.lt_pow64 (fun w hw heq => by unfold OFF_TOUR at heq; omega)]; exact htone6,
    (hlat_seq (k - 1) (Nat.zero_le _) le_rfl).1, hinvf, hsmall, hlarge,
    fun r c hr hc => by
      have hb := bAddr_bounds_bkz bl hr hc
      rw [hmem_sf_6.getS_eq (bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw heq => by unfold OFF_TOUR at heq; omega)]
      exact hB6 r c hr hc,
    fun r hr => by
      have hd := dAddr_bounds_bkz bl hr
      rw [hmem_sf_6.getS_eq (bl.lay.dAddr_ok hr).lt_pow64 (fun w hw heq => by unfold OFF_TOUR at heq; omega)]
      exact hD6 r hr,
    fun a b ha hb => by
      have hmu := muAddr_bounds_bkz bl ha hb
      rw [hmem_sf_6.getS_eq (bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw heq => by unfold OFF_TOUR at heq; omega)]
      exact hMU6 a b ha hb⟩

/-- Outer `bkz_tour_lp` loop (`1411..1442`) executing all `rem` remaining tours up to `BKZ_RUN_TOURS = 656`. -/
private theorem bkz_tour_loop {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 1341 / 1000) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 880) (hp_eh : p.e_half = 693)
    (hk2 : 2 ≤ k) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 426) :
    ∀ (rem tour : Nat) (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State) (c : ℝ),
      tour + rem = BKZ_RUN_TOURS →
      0 ≤ c →
      SameRowLat B B0 →
      FPCholeskyInv B MU D k FP_P (1341 / 1000) →
      (18 ≤ k → ∀ j, j ≤ k → logProf B j ≤ (j : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ) +
        (7014 / 100000 : ℝ) * gsWeight k j / 2 + tailOffset k 18 (100 / 100) j + c * gsWeight k j) →
      (rem = 0 → k < 18 → (bD (gramMat B) 1 : ℝ) ≤ (736150000000 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_tour_lp) →
      FPRegs bl.lay s →
      rdW s (bl.bkzBase + OFF_TOUR) = BitVec.ofNat 64 tour →
      getS s (bl.lay.slot 20) FP_L_W = 1 →
      (∀ r c (hr : r < k) (hc : c < k), getS s (bl.lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ r, r < k → getS s (bl.lay.dAddr r) FP_L_W = D r) →
      (∀ a b, a < k → b < a → getS s (bl.lay.muAddr a b) FP_L_MU = MU a b) →
      ∃ (sf : State) (Bf : Fin k → Fin k → Int) (sw : Nat),
        let lam : ℝ := (4 * 18 * 17 : ℝ) / ((k : ℝ) ^ 2 + 4 * 18 * 17)
        GuardedRunsLe regions s sf (rem * cyTourBase k + 2 * sw * cyIter k + 20) (rem * cyTourBase k + 2 * sw * cyIter k + 20) ∧
        (p.d_swap_den : Int) ^ sw * lllPhi (gramMat Bf) ≤
          (p.d_swap_num : Int) ^ sw * ((2 : Int) ^ (rem * (k - 1) * phiIncBits 18) * lllPhi (gramMat B)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bkz_run_done) ∧
        FPRegs bl.lay sf ∧
        MemExcept s sf (BkzRunMod bl) ∧
        rdW sf (bl.bkzBase + OFF_RA_RUN) = rdW s (bl.bkzBase + OFF_RA_RUN) ∧
        SameRowLat Bf B0 ∧
        (Matrix.of Bf).det ≠ 0 ∧
        (k < 18 → (bD (gramMat Bf) 1 : ℝ) ≤ (736150000000 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) ∧
        (18 ≤ k → ∀ j, j ≤ k → logProf Bf j ≤ (j : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ) +
          (7014 / 100000 : ℝ) * gsWeight k j / 2 + tailOffset k 18 (100 / 100) j + (1 - lam) ^ rem * c * gsWeight k j) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (bl.lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hk1 := bl.lay.hk1
  have htour_w := bl.hdr_word_ok (w := 2) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro tour B MU D s c hsum _ hsame inv hprof hsmall0 hpc hregs hT _ hB _ _
    have htour_eq : tour = 2047 := by unfold BKZ_RUN_TOURS at hsum; omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1411)
      (by omega) hpc dec_1411
      (pc_jal_fwd (idx := 1411) (off := 136) (target := 1445) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_get_bkz_base_b hr1 hregs
    have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1412) (addr := bl.bkzBase + OFF_TOUR) (by omega) hpc1 dec_1412
      (by rw [hx28_1', show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      htour_w.toRead.1 htour_w.toRead.2.1 htour_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne_b hr2 (by simp [IsSReg]) hregs1
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 1413) (rd := .x6) (rs1 := .x0) (a := 0) (off := 2047) (imm := 2047)
      (by omega) hpc2 dec_1413 (by rw [getReg_x0]) (by decide) rfl (by decide)
    have hregs3 := fpRegs_of_ne_b hr3 (by simp [IsSReg]) hregs2
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 1414) (target := 1442) (by omega) hpc3 dec_1414 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, hT, htour_eq, hx6_3,
              show (0 + 2047 : Nat) = 2047 by decide, bv64_bge_true_of_ge le_rfl (by decide), hpc3]
          exact congrArg s3.setPC (pc_branch_fwd (idx := 1414) (off := 112) (target := 1442) (by decide) (by decide)))
    have hmeq : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hr_tot : GuardedRunsLe regions s s4 (0 * cyTourBase k + 2 * 0 * cyIter k + 20) (0 * cyTourBase k + 2 * 0 * cyIter k + 20) :=
      (r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
        |>.thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega)
    exact ⟨s4, B, 0, hr_tot, by simp, hpc4, FPRegs.of_sregs (fun r _ => hr4 r) hregs3,
      MemExcept.of_mem_eq hmeq _, rdW_of_mem_eq hmeq _, hsame, inv.hdet,
      hsmall0 rfl, fun h26 j hj => by simpa using hprof h26 j hj,
      fun r c hr hc => by rw [getS_of_mem_eq hmeq]; exact hB r c hr hc⟩
  | succ rem ih =>
    intro tour B MU D s c hsum hc hsame inv hprof _ hpc hregs hT htone hB hD hMU
    obtain ⟨s1, B1, MU1, D1, sw1, r1, hphi1, hpc1, hregs1, hmem1, hRA1, hT1, htone1, hsame1, inv1, hsmall1, hlarge1, hB1, hD1, hMU1⟩ :=
      bkz_tour_step bl p B0 hp_alpha hp_M hp_eh hk2 hdet0 hrows0 (by omega) hsame inv hpc hregs hT htone hB hD hMU
    let lam : ℝ := (4 * 18 * 17 : ℝ) / ((k : ℝ) ^ 2 + 4 * 18 * 17)
    have h1m_nn : 0 ≤ 1 - lam := by
      have hle : lam ≤ 1 := by
        dsimp only [lam]; rw [div_le_one (by positivity)]; exact le_add_of_nonneg_left (sq_nonneg _)
      linarith
    obtain ⟨sf, Bf, swf, rf, hphif, hpcf, hregsf, hmemf, hRAf, hsamef, hdetf, hsmallf, hproff, hBf⟩ :=
      ih (tour + 1) B1 MU1 D1 s1 ((1 - lam) * c) (by omega) (mul_nonneg h1m_nn hc) hsame1 inv1
        (fun h26 => hlarge1 h26 c hc (hprof h26))
        (fun _ => hsmall1)
        hpc1 hregs1 hT1 htone1 hB1 hD1 hMU1
    have hphi_tot : (p.d_swap_den : Int) ^ (sw1 + swf) * lllPhi (gramMat Bf) ≤
        (p.d_swap_num : Int) ^ (sw1 + swf) * ((2 : Int) ^ ((rem + 1) * (k - 1) * phiIncBits 18) * lllPhi (gramMat B)) := by
      rw [show (rem + 1) * (k - 1) * phiIncBits 18 = (k - 1) * phiIncBits 18 + rem * (k - 1) * phiIncBits 18 by ring]
      exact phi_step_compose p.hd_swap_den_pos hphi1 hphif
    have hsw_cy : 2 * sw1 * cyIter k + 2 * swf * cyIter k = 2 * (sw1 + swf) * cyIter k := by ring
    refine ⟨sf, Bf, sw1 + swf,
      (r1.thenDo rf).mono (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega),
      hphi_tot, hpcf, hregsf, hmem1.trans hmemf, hRAf.trans hRA1, hsamef, hdetf, hsmallf, ?_, hBf⟩
    intro h26 j hj
    have h := hproff h26 j hj
    have heq : (1 - lam) ^ rem * ((1 - lam) * c) * gsWeight k j = (1 - lam) ^ (rem + 1) * c * gsWeight k j := by
      rw [pow_succ]; ring
    simpa only [lam, heq] using h

-- =====================================================================
-- 4. Certified `fpbkz_run` (`1406..1444`) and Full Entrypoint `run_fpbkz_main`
-- =====================================================================

/-- Full certified `fpbkz_run` (`1406..1444`): initial LLL + 656 BKZ-26 tours. -/
theorem run_fpbkz_run {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 1341 / 1000) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 880) (hp_eh : p.e_half = 693)
    {ret : Nat} (hk2 : 2 ≤ k) (hkMax : k ≤ 768) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 426)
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
      (bD (gramMat Bf) 1 : ℝ) ≤ (736150000000 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (bl.lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hk1 := bl.lay.hk1
  have hk512 : k ≤ 768 := bl.lay.hkN
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hra_w := bl.hdr_word_ok (w := 0) (by decide)
  have htour_w := bl.hdr_word_ok (w := 2) (by decide)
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
  have hrows0_616 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 880 := fun r hr =>
    (hrows0 r hr).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  have hphi0 := hadamard_lllPhi_bound_616 p B0 hdet0 hrows0_616 hk2
  rw [hp_eh] at hphi0
  obtain ⟨s4, B1, MU1, D1, sw0, r4, hphi_sw0, hpc4, hregs4, hmem4, htone4, hsame1, inv1, _, hB4, hD4, hMU4⟩ :=
    run_fplll_run bl.lay p B0 (maxSwaps := maxSwaps616 k) (ret := 1409) hk2 (by omega) hdet0
      (fun r hr => hp_M ▸ hrows0_616 r hr) hphi0 hpc3 hx1_3 hregs3
      (by rw [hmem3_s.getS_eq hslot20_ok.lt_pow64 (fun w hw heq => by unfold OFF_RA_RUN at heq; omega)]; exact htone)
      (fun r c hr hc => by
        have hb := bAddr_bounds_bkz bl hr hc
        rw [hmem3_s.getS_eq (bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw heq => by unfold OFF_RA_RUN at heq; omega)]
        exact hB_mem r c hr hc)
  rw [hp_alpha] at inv1
  -- 1409..1410: OFF_TOUR := 0 -> lbl_bkz_tour_lp (1411)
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
  have hmem6_4 : MemExcept s4 s6 (fun a => a = bl.bkzBase + OFF_TOUR) :=
    (MemExcept.of_mem_eq hm5 _).trans (fun a ha hn => hfr6 a ha hn)
  have hRA6 : rdW s6 (bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem6_4 _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_RUN OFF_TOUR; omega),
        hmem4 _ (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS at *; omega) (bl.fplllMod_disjoint_bkz (by omega)), hRA3]
  -- Run all BKZ_RUN_TOURS = 656 tours!
  obtain ⟨s7, Bf, sw7, r7, hphi_sw7, hpc7, hregs7, hmem7, hRA7, hsamef, hdetf, hsmallf, hproff, hB7⟩ :=
    bkz_tour_loop bl p B0 hp_alpha hp_M hp_eh hk2 hdet0 hrows0 BKZ_RUN_TOURS 0 B1 MU1 D1 s6 (383 / 10000 : ℝ)
      (by omega) (by norm_num) hsame1 inv1
      (fun h26 j hj => by
        have h := initial_lll_profile_bound h26 inv1 j hj
        rwa [logProf_k_of_sameRowLat hsame1 hdet0] at h)
      (fun h => absurd h (by unfold BKZ_RUN_TOURS; decide))
      hpc6 hregs6 (by rw [hwr6, getReg_x0])
      (by rw [hmem6_4.getS_eq hslot20_ok.lt_pow64 (fun w hw heq => by unfold OFF_TOUR at heq; omega)]; exact htone4)
      (fun r c hr hc => by
        have hb := bAddr_bounds_bkz bl hr hc
        rw [hmem6_4.getS_eq (bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw heq => by unfold OFF_TOUR at heq; omega)]
        exact hB4 r c hr hc)
      (fun r hr => by
        have hd := dAddr_bounds_bkz bl hr
        rw [hmem6_4.getS_eq (bl.lay.dAddr_ok hr).lt_pow64 (fun w hw heq => by unfold OFF_TOUR at heq; omega)]
        exact hD4 r hr)
      (fun a b ha hb => by
        have hmu := muAddr_bounds_bkz bl ha hb
        rw [hmem6_4.getS_eq (bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw heq => by unfold OFF_TOUR at heq; omega)]
        exact hMU4 a b ha hb)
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
    (by rw [hx1_9, rdW_of_mem_eq hm8, hRA7, hRA6]) hret
  have hregsf := FPRegs.of_sregs (fun r _ => hr10 r) hregs9
  have hmeq_f_7 : sf.mem = s7.mem := hm10.trans (hm9.trans hm8)
  have hmem_all : MemExcept s sf (BkzRunMod bl) :=
    (((hmem3_s.mono fun a ha => by subst ha; exact bkzHdr_subset_bkzRunMod bl (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS; decide)).trans
      (hmem4.mono fun _ h => fplllMod_subset_bkzRunMod bl h)).trans
      (hmem6_4.mono fun a ha => by subst ha; exact bkzHdr_subset_bkzRunMod bl (by unfold OFF_TOUR BKZ_EXTRA_WORDS; decide))).trans
      (hmem7.trans (MemExcept.of_mem_eq hmeq_f_7 _))
  -- Combine k < 18 and 18 ≤ k into unified Hermite bound
  have hbD1_bound : (bD (gramMat Bf) 1 : ℝ) ≤ (736150000000 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
    by_cases hk26 : k < 18
    · exact hsmallf hk26
    · have h26 : 18 ≤ k := by omega
      have h1 := hproff h26 1 (by omega)
      have hw1 : gsWeight k 1 = (k : ℝ) - 1 := by unfold gsWeight; simp
      have ht1 : tailOffset k 18 (100 / 100) 1 = (100 / 100 : ℝ) / ((k - 18 + 1 : Nat) : ℝ) := by
        unfold tailOffset
        rw [if_neg (by omega), if_pos (by omega)]
        simp only [Nat.cast_one]; ring
      rw [hw1, ht1] at h1
      simp only [Nat.cast_one] at h1
      set lam : ℝ := (4 * 18 * 17 : ℝ) / ((k : ℝ) ^ 2 + 4 * 18 * 17)
      have hexp_le : (7014 / 100000 : ℝ) * ((k : ℝ) - 1) / 2 + (100 / 100 : ℝ) / ((k - 18 + 1 : Nat) : ℝ) +
          (1 - lam) ^ 2047 * (383 / 10000 : ℝ) * ((k : ℝ) - 1) ≤ 27322 / 1000 :=
        bkz26_final_exp_le h26 hkMax
      have h1' : logProf Bf 1 ≤ (1 : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ) +
          ((7014 / 100000 : ℝ) * ((k : ℝ) - 1) / 2 + (100 / 100 : ℝ) / ((k - 18 + 1 : Nat) : ℝ) +
          (1 - lam) ^ 2047 * (383 / 10000 : ℝ) * ((k : ℝ) - 1)) := by
        simpa only [add_assoc, BKZ_RUN_TOURS, lam] using h1
      have hlog_le : logProf Bf 1 ≤ (1 : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ) + 27322 / 1000 :=
        h1'.trans (add_le_add le_rfl hexp_le)
      have hdet0_pos : (0 : ℝ) < (|(Matrix.of B0).det| : ℝ) := by
        have : (0 : Int) < |(Matrix.of B0).det| := abs_pos.mpr hdet0
        exact_mod_cast this
      have hbD1_pos : (0 : ℝ) < (bD (gramMat Bf) 1 : ℝ) := by exact_mod_cast bD_gram_pos Bf hdetf (by omega)
      have hlog2 : Real.log (bD (gramMat Bf) 1 : ℝ) ≤
          2 * (27322 / 1000 : ℝ) + ((2 : ℝ) / (k : ℝ)) * Real.log (|(Matrix.of B0).det| : ℝ) := by
        have h2k : 2 * ((1 : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ)) =
            ((2 : ℝ) / (k : ℝ)) * Real.log (|(Matrix.of B0).det| : ℝ) := by ring
        unfold logProf at hlog_le; linarith only [hlog_le, h2k]
      have hexp := Real.exp_le_exp.mpr hlog2
      rw [Real.exp_log hbD1_pos, Real.exp_add,
          show (2 : ℝ) * (27322 / 1000 : ℝ) = (27322 / 1000 : ℝ) + (27322 / 1000 : ℝ) by ring,
          Real.exp_add, ← sq, mul_comm ((2 : ℝ) / (k : ℝ)), ← Real.rpow_def_of_pos hdet0_pos] at hexp
      have hsq : (Real.exp (27322 / 1000 : ℝ)) ^ 2 ≤ (736150000000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_bkz26_le_gamma 2
      exact hexp.trans (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hdet0_pos.le _))
  have hsw_tot_le : sw0 + sw7 ≤ maxSwapsAmort k := by
    have hphi_sw0' : (p.d_swap_den : Int) ^ sw0 * lllPhi (gramMat B1) ≤
        (p.d_swap_num : Int) ^ sw0 * ((2 : Int) ^ 0 * lllPhi (gramMat B0)) := by simpa using hphi_sw0
    have hcomp := phi_step_compose p.hd_swap_den_pos hphi_sw0' hphi_sw7
    have hphiB0 := lllPhi_le_pow_426 B0 hdet0 hrows0
    have hcomb : (p.d_swap_den : Int) ^ (sw0 + sw7) * lllPhi (gramMat Bf) ≤
        (p.d_swap_num : Int) ^ (sw0 + sw7) * (2 : Int) ^ (BKZ_RUN_TOURS * (k - 1) * phiIncBits 18 + 426 * (k * (k - 1) / 2)) := by
      have h1 : (2 : Int) ^ (0 + BKZ_RUN_TOURS * (k - 1) * phiIncBits 18) * lllPhi (gramMat B0) ≤
          (2 : Int) ^ (BKZ_RUN_TOURS * (k - 1) * phiIncBits 18 + 426 * (k * (k - 1) / 2)) := by
        rw [Nat.zero_add, pow_add]
        exact mul_le_mul_of_nonneg_left hphiB0 (by positivity)
      exact hcomp.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hE_pos : 1 ≤ BKZ_RUN_TOURS * (k - 1) * phiIncBits 18 + 426 * (k * (k - 1) / 2) := by
      have htri : 1 ≤ k * (k - 1) / 2 := by
        have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1); omega
      omega
    have hle := swaps_le_of_phi_pow (lllPhi_pos Bf hdetf) hE_pos hcomb
    rw [hp_eh] at hle
    exact hle
  have hcy_r4 : cyFPLLL k (2 * sw0 + k) = cyFPLLL k k + 2 * sw0 * cyIter k := by
    unfold cyFPLLL; rw [Nat.add_mul]; omega
  have hcy_sw_tot : 2 * sw0 * cyIter k + 2 * sw7 * cyIter k ≤ 2 * maxSwapsAmort k * cyIter k := by
    have : 2 * sw0 + 2 * sw7 ≤ 2 * maxSwapsAmort k := by omega
    have hmul := Nat.mul_le_mul_right (cyIter k) this
    rw [Nat.add_mul] at hmul; exact hmul
  have hr_tot : GuardedRunsLe regions s sf (cyBkzRun k) (cyBkzRun k) :=
    ((r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
      |>.thenDo r4 |>.thenDo r5 |>.thenDo (GuardedRunsLe.of_exact r6)
      |>.thenDo r7 |>.thenDo r8 |>.thenDo (GuardedRunsLe.of_exact r9)
      |>.thenDo (GuardedRunsLe.of_exact r10))).mono
      (by unfold cyBkzRun; rw [hcy_r4]; omega) (by unfold cyBkzRun; rw [hcy_r4]; omega)
  exact ⟨sf, Bf, hr_tot, hpcf, hregsf, hmem_all, hsamef, hdetf, hbD1_bound,
    fun r c hr hc => by rw [getS_of_mem_eq hmeq_f_7]; exact hB7 r c hr hc⟩

/-- Full certified BKZ-26 program entrypoint (`0` -> `1321..1405` calling `1406..1444`). -/
theorem run_fpbkz_main {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 1341 / 1000) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 880) (hp_eh : p.e_half = 693)
    (hkMax : k ≤ 768) {s0 : State}
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 426)
    (hout_fit : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
      (bD (gramMat Bf) 1 : ℝ) ≤ (736150000000 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) →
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
      (bD (gramMat Bf) 1 : ℝ) ≤ (736150000000 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ∧
      (∀ c (hc : c < k), getS sf (bl.lay.outBase + 8 * (c * outL)) outL = Bf ⟨0, by have := bl.lay.hk1; omega⟩ ⟨c, hc⟩) := by
  have hk1 := bl.lay.hk1
  have hk512 : k ≤ 768 := bl.lay.hkN
  have hsb_lt := bl.lay.sb_lt_pow64
  -- 0, 1321..1382 -> 1383
  obtain ⟨u2, ru2, hpcu2, hregs_u2, hx5_u2, h104_u2, h120_u2, htone_u2, hB0_u2⟩ :=
    run_fplll_prologue bl.lay p B0 hpc hx10 hx11 hx12 hx13 hx14 hx15 hin_mem
  -- 1383..1384 -> 1385 (lbl_out_start)
  have hmid : ∃ (v1 : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions u2 v1 (2 + cyBkzRun k) (2 + cyBkzRun k) ∧
      v1.pc = BitVec.ofNat 64 (4096 + 4 * lbl_out_start) ∧
      FPRegs bl.lay v1 ∧
      rdW v1 (bl.lay.sb + 104) = BitVec.ofNat 64 outL ∧
      rdW v1 (bl.lay.sb + 120) = BitVec.ofNat 64 bl.lay.outBase ∧
      SameRowLat Bf B0 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      (bD (gramMat Bf) 1 : ℝ) ≤ (736150000000 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ∧
      (∀ c (hc : c < k), getS v1 (bl.lay.bAddr 0 c) FP_L_B = Bf ⟨0, by omega⟩ ⟨c, hc⟩) := by
    by_cases hk2 : k < 2
    · have hk_eq1 : k = 1 := by omega
      obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 1383) (target := 1385) (by omega) hpcu2 dec_1383 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hregs_u2.hx8, hx5_u2, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
              bv64_slt_true_of_lt hk2 (by decide), hpcu2]
            simp only [↓reduceIte]
            exact congrArg u2.setPC (pc_branch_fwd (idx := 1383) (off := 8) (target := 1385) (by decide) (by decide)))
      have hbD1_k1 : (bD (gramMat B0) 1 : ℝ) ≤ (736150000000 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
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
