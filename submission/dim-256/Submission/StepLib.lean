import Submission.GenFPLLLSteps
import Submission.LLLMathGen3
import Submission.RiscvAsm

section _mod_Submission_GenFPDBKZMain

/-!
# Verified End-to-End RV64IM Fixed-Point Dual-BKZ-16 Driver (`GenFPDBKZMain`)

100% parameter-invariant across all Layer 2 high-dimensional tracks (`dim-64..dim-1024`):
1. `db_prologue` (`0, 2496..2587`): saves ABI header (`inBase`, `outBase`, `inL`, `outL`),
   initializes all 12 `FPRegs`, sets `T_ONE := 1`, precomputes and saves `DBKZPtrs`,
   sets `dual_T_ONE := 1`, and initializes `sb + 64 := 0`.
2. `db_in_c_loop` / `db_in_i_loop` (`2588..2617`): transposes `inBase` (`inL` limbs) into
   row-major `B` (`FP_L_B` limbs).
3. `db_fwd_lp` (`2661..2705`): forward primal sweep `a = 0 .. k - K - 1`
   (`fp_enum_block` + `fp_euclid_primal` + `fplll_run`), assembling `DualBKZ.ForwardSweep`.
4. `db_bwd_lp` (`2717..2795`): backward dual sweep `idx = 0 .. k - K` (`a = k - K - idx`)
   (`fp_dual_setup` + dual-register switch + `fp_enum_block 0 K` + restore + `fp_euclid_dual`
   + `fplll_run`), assembling `DualBKZ.BackwardSweep`.
5. `db_tour_lp` (`2648..2809`): `dbkzTours k = ceil(2 * L_exp * k^2 / (K - 1)^2)` sequential
   tours assembling `DualBKZ.DBKZRun`.
6. `run_fpdbkz_core` (`0 -> 2816`): handles `k = 1`, `2 ≤ k ≤ DBKZ_K`, and `DBKZ_K < k`
   (+ `db_final_primal` on `[0, DBKZ_K)`).
7. `run_db_out_and_halt` (`2816..2836 -> ECALL`): writes `R_out[0][0..k-1]` via `bi_sext`
   into `outBase` and halts cleanly (`x5 = 1`, `x10 = 0`, `ECALL`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ

private theorem bv64_slt_true_of_lt {a b : Nat} (hab : a < b) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = true :=
  (bv64_slt_of_nat_lt63 (by omega) hb).mpr hab

private theorem bv64_slt_false_of_ge {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = false := by
  cases h : (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b)
  · rfl
  · exact absurd ((bv64_slt_of_nat_lt63 ha (by omega)).mp h) (by omega)

-- =====================================================================
-- 1. Core Definitions, Cycle Budgets, and Arithmetic Bundle
-- =====================================================================

/-- Convert `Fin k → Fin k → Int` to `Nat → Nat → Int` (zero outside `[0, k)`). -/
def fromFinRow (k : Nat) (R : Fin k → Fin k → Int) (r c : Nat) : Int :=
  if h : r < k ∧ c < k then R ⟨r, h.1⟩ ⟨c, h.2⟩ else 0

theorem toFinRow_fromFinRow {k : Nat} (R : Fin k → Fin k → Int) :
    toFinRow k (fromFinRow k R) = R := by
  funext i c; simp [toFinRow, fromFinRow, i.isLt, c.isLt]

/-- Number of Dual-BKZ tours executed by `db_tours_init` (`2640..2647`). -/
def dbkzTours (k : Nat) : Nat :=
  (k * k + 4094) / 102

/-- Effective Cohn-Elkies block-16 Hermite factor including fixed-point `(1 ± η)` slack. -/
noncomputable def hEff (η : ℝ) : ℝ :=
  h16CE * Real.sqrt ((1 + η) / (1 - η))

def cyDBPrologue : Nat :=
  140 + 2 * (10 + 6 * FP_L_W)

def cyDBIn (k inL : Nat) : Nat :=
  k * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2

def cyDBOut (k outL : Nat) : Nat :=
  k * (28 + (7 + 9 * max FP_L_B outL)) + 5

def cyDBFwdStep (aBoundP : Nat → Nat) (k iters BuP : Nat) : Nat :=
  60 + cyEnBlock aBoundP DBKZ_K + cyEuclidPrimal k DBKZ_K BuP + cyFPLLL k iters

def cyDBBwdStep (aBoundD : Nat → Nat) (k iters BuD : Nat) : Nat :=
  110 + cyDualSetup + cyEnBlock aBoundD DBKZ_K + cyEuclidDual k BuD + cyFPLLL k iters

def cyDBTour (aBoundP aBoundD : Nat → Nat) (k iters BuP BuD : Nat) : Nat :=
  90 + (k - DBKZ_K) * cyDBFwdStep aBoundP k iters BuP +
    (k - (DBKZ_K - 1)) * cyDBBwdStep aBoundD k iters BuD

def cyDBKZCore (aBoundP aBoundD : Nat → Nat) (k inL iters BuP BuD : Nat) : Nat :=
  cyDBPrologue + cyDBIn k inL + (6 + cyFPLLL k iters) +
  (if k ≤ DBKZ_K then
    15 + cyEnBlock aBoundP k + cyEuclidPrimal k k BuP
   else
    45 + dbkzTours k * cyDBTour aBoundP aBoundD k iters BuP BuD +
      25 + cyEnBlock aBoundP DBKZ_K + cyEuclidPrimal k DBKZ_K BuP)

/-- Cycle base for one forward Dual-BKZ step excluding actual LLL swaps. -/
def cyDBFwdBase (aBoundP : Nat → Nat) (k BuP : Nat) : Nat :=
  60 + cyEnBlock aBoundP DBKZ_K + cyEuclidPrimal k DBKZ_K BuP + cyFPLLL k k

/-- Cycle base for one backward Dual-BKZ step excluding actual LLL swaps. -/
def cyDBBwdBase (aBoundD : Nat → Nat) (k BuD : Nat) : Nat :=
  110 + cyDualSetup + cyEnBlock aBoundD DBKZ_K + cyEuclidDual k BuD + cyFPLLL k k

/-- Cycle base for one Dual-BKZ tour excluding actual LLL swaps. -/
def cyDBTourBase (aBoundP aBoundD : Nat → Nat) (k BuP BuD : Nat) : Nat :=
  90 + (k - DBKZ_K) * cyDBFwdBase aBoundP k BuP +
    (k - (DBKZ_K - 1)) * cyDBBwdBase aBoundD k BuD

/-- Number of block insertions performed by one Dual-BKZ tour. -/
def cyDBTourIns (k : Nat) : Nat := (k - DBKZ_K) + (k - (DBKZ_K - 1))

/-- Amortized LLL potential growth (in bits) across one Dual-BKZ block insertion. -/
def phiIncBits : Nat := 832 * (DBKZ_K * (DBKZ_K - 1) / 2)

/-- Total amortized LLL swap budget across the initial LLL plus all `tours * insertions`. -/
def maxSwapsAmort (k : Nat) : Nat :=
  2000 * (dbkzTours k * ((k - DBKZ_K) + (k - (DBKZ_K - 1))) * phiIncBits
         + 297 * (k * (k - 1) / 2))

/-- Amortized core cycle bound: all LLL calls share one swap budget `maxSwapsAmort k`. -/
def cyDBKZCoreAmort (aBoundP aBoundD : Nat → Nat) (k inL BuP BuD : Nat) : Nat :=
  cyDBPrologue + cyDBIn k inL + (6 + cyFPLLL k k) +
  (if k ≤ DBKZ_K then
    15 + cyEnBlock aBoundP k + cyEuclidPrimal k k BuP
   else
    45 + dbkzTours k * cyDBTourBase aBoundP aBoundD k BuP BuD + 25 +
      cyEnBlock aBoundP DBKZ_K + cyEuclidPrimal k DBKZ_K BuP) +
  2 * maxSwapsAmort k * cyIter k

def cyDBKZMain (aBoundP aBoundD : Nat → Nat) (k inL outL _iters BuP BuD : Nat) : Nat :=
  cyDBKZCoreAmort aBoundP aBoundD k inL BuP BuD + cyDBOut k outL + 5

private theorem pow_1354_le_pow2_224 {r : Nat} (hr : r ≤ 512) :
    (1336 / 1000 : ℚ) ^ r ≤ (2 : ℚ) ^ 227 := by
  have h64 : (1336 / 1000 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 28 * (63 / 50) := by norm_num
  have h512 : (1336 / 1000 : ℚ) ^ 512 ≤ (2 : ℚ) ^ 227 := by
    calc (1336 / 1000 : ℚ) ^ 512 = ((1336 / 1000 : ℚ) ^ 64) ^ 8 := by rw [← pow_mul]
      _ ≤ ((2 : ℚ) ^ 28 * (63 / 50)) ^ 8 := pow_le_pow_left₀ (by positivity) h64 8
      _ = (2 : ℚ) ^ 224 * (63 / 50) ^ 8 := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 : ℚ) ^ 227 := by norm_num
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h512

private theorem lllPhi_le_pow_init {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 297) :
    lllPhi (gramMat B) ≤ (2 : Int) ^ (297 * (k * (k - 1) / 2)) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B) m : ℚ) ≤ ((2 : ℚ) ^ 297) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B hdet hm]
    have hprod : ∏ j : Fin m, gsSqQ B j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 297 := by
      refine Finset.prod_le_prod₀ (fun j _ => (bStar_props B hdet j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B hdet (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B hdet l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B j.val (by omega) ≤ rowSqQ B j.val (by omega)).trans (hrows j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B) : ℚ) ≤ (2 : ℚ) ^ (297 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 297) ^ m :=
      Finset.prod_le_prod₀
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

/-- Consecutive leading-minor ratio across an inserted block: for rows inside `[pos, pos+m)`,
the squared Gram-Schmidt norms grow by at most `2^812` per step. -/
private theorem bD_ratio_block {k : Nat} {B B_ins : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha : ℚ}
    (hk : k ≤ 512) (halpha : alpha ≤ 1336 / 1000)
    (inv : FPCholeskyInv B MU D k FP_P alpha)
    (hdet_ins : (Matrix.of B_ins).det ≠ 0)
    {pos m t : Nat}
    (hsq_ins : ∀ r (hr : r < k), pos ≤ r → r < pos + m → rowSqQ B_ins r hr ≤ (2 : ℚ) ^ 605)
    (_hstop : pos + m ≤ k)
    (hbD_pos : bD (gramMat B_ins) pos = bD (gramMat B) pos)
    (ht1 : pos < t) (ht2 : t < pos + m) :
    (bD (gramMat B_ins) t : ℚ) ≤ ((2 : ℚ) ^ 832) ^ (t - pos) * (bD (gramMat B) t : ℚ) := by
  have hgs_ratio : ∀ r (hr : r < k), pos ≤ r → r < pos + m →
      gsSqQ B_ins r hr ≤ ((2 : ℚ) ^ 832) * gsSqQ B r hr := fun r hr hle1 hle2 => by
    have hgs_ins_r : gsSqQ B_ins r hr ≤ (2 : ℚ) ^ 605 := by
      have h1 := rowSqQ_eq_gsSqQ_add_sum B_ins hdet_ins hr
      have hsum : 0 ≤ ∑ l : Fin r, (gsMuQ B_ins r l.val hr (by omega)) ^ 2 * gsSqQ B_ins l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B_ins hdet_ins l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B_ins r hr ≤ rowSqQ B_ins r hr).trans (hsq_ins r hr hle1 hle2)
    have hgs_lo : 1 ≤ ((2 : ℚ) ^ 227) * gsSqQ B r hr := by
      have hlow := fp_gsSqQ_lower inv hr
      have hpow : alpha ^ r ≤ ((2 : ℚ) ^ 227) := by
        have h1 : alpha ^ r ≤ (1336 / 1000 : ℚ) ^ r :=
          pow_le_pow_left₀ (by linarith [inv.halpha_ge]) halpha r
        exact h1.trans (pow_1354_le_pow2_224 (by omega))
      have hpos := (bStar_props B inv.hdet r hr).2.1
      calc (1 : ℚ) ≤ alpha ^ r * gsSqQ B r hr := hlow
        _ ≤ ((2 : ℚ) ^ 227) * gsSqQ B r hr := mul_le_mul_of_nonneg_right hpow hpos.le
    calc gsSqQ B_ins r hr ≤ (2 : ℚ) ^ 605 := hgs_ins_r
      _ = (2 : ℚ) ^ 605 * 1 := by ring
      _ ≤ ((2 : ℚ) ^ 605) * (((2 : ℚ) ^ 227) * gsSqQ B r hr) := mul_le_mul_of_nonneg_left hgs_lo (by positivity)
      _ = ((2 : ℚ) ^ 832) * gsSqQ B r hr := by rw [← mul_assoc, ← pow_add]
  suffices h : ∀ d, d < m → pos + d ≤ k →
      (bD (gramMat B_ins) (pos + d) : ℚ) ≤ ((2 : ℚ) ^ 832) ^ d * (bD (gramMat B) (pos + d) : ℚ) from by
    have hres := h (t - pos) (by omega) (by omega)
    rwa [Nat.add_sub_cancel' ht1.le] at hres
  intro d
  induction d with
  | zero => intro _ _; simp [hbD_pos]
  | succ d ih =>
    intro hdm hle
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
    have hr := hgs_ratio (pos + d) (by omega) (by omega) (by omega)
    have hih := ih (by omega) (by omega)
    have hgs_nn : 0 ≤ gsSqQ B_ins (pos + d) (by omega) := (bStar_props B_ins hdet_ins (pos + d) (by omega)).2.1.le
    calc gsSqQ B_ins (pos + d) (by omega) * (bD (gramMat B_ins) (pos + d) : ℚ)
        ≤ (((2 : ℚ) ^ 832) * gsSqQ B (pos + d) (by omega)) * (((2 : ℚ) ^ 832) ^ d * (bD (gramMat B) (pos + d) : ℚ)) :=
          mul_le_mul hr hih hb_ins_pos.le (mul_nonneg (by positivity) (bStar_props B inv.hdet (pos + d) (by omega)).2.1.le)
      _ = ((2 : ℚ) ^ 832) ^ (d + 1) * (gsSqQ B (pos + d) (by omega) * (bD (gramMat B) (pos + d) : ℚ)) := by
          rw [pow_succ]; ring

/-- A `SameRowBlock` row update preserves all leading Gram volumes outside the block. -/
private theorem bD_eq_outside_block {k a q t : Nat} {R R' : Fin k → Fin k → ℤ}
    (haq : a + q ≤ k)
    (hdetR : (Matrix.of R).det ≠ 0) (hblk : SameRowBlock a q R R')
    (ht : t ≤ a ∨ a + q ≤ t) :
    bD (gramMat R') t = bD (gramMat R) t := by
  have hR_det : (rowToCol R).det ≠ 0 := by
    unfold rowToCol; rw [Matrix.det_transpose]; exact hdetR
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR_det
  have hv : vol (rowToCol R') t = vol (rowToCol R) t := by
    rw [hEq]
    rcases ht with ht | ht
    · exact hU.vol_eq_of_le (rowToCol R) ht
    · exact hU.vol_eq_of_ge (rowToCol R) ht
  by_cases htk : t ≤ k
  · have htle : t ≤ k := htk
    rw [vol_rowToCol_eq_bD R' htle, vol_rowToCol_eq_bD R htle] at hv
    exact_mod_cast hv
  · have h0' : bD (gramMat R') t = 0 := by simp [bD, htk]
    have h0 : bD (gramMat R) t = 0 := by simp [bD, htk]
    rw [h0', h0]

/-- One block insertion increases `lllPhi` by at most `2^phiIncBits`. -/
private theorem lllPhi_insert_le {k : Nat} {B B_ins : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha : ℚ}
    (hk : k ≤ 512) (halpha : alpha ≤ 1336 / 1000)
    (inv : FPCholeskyInv B MU D k FP_P alpha)
    (hdet_ins : (Matrix.of B_ins).det ≠ 0)
    {pos m : Nat}
    (hsq_ins : ∀ r (hr : r < k), pos ≤ r → r < pos + m → rowSqQ B_ins r hr ≤ (2 : ℚ) ^ 605)
    (hstop : pos + m ≤ k) (hmK : m ≤ DBKZ_K)
    (hbD_pos : bD (gramMat B_ins) pos = bD (gramMat B) pos)
    (hbD_out_le : ∀ t, (t ≤ pos ∨ pos + m ≤ t) → bD (gramMat B_ins) t ≤ bD (gramMat B) t) :
    lllPhi (gramMat B_ins) ≤ (2 : Int) ^ (phiIncBits) * lllPhi (gramMat B) := by
  let f : Nat → Nat := fun t => if pos < t ∧ t < pos + m then t - pos else 0
  have hterm : ∀ t ∈ Finset.Ico 1 k,
      (bD (gramMat B_ins) t : ℚ) ≤ ((2 : ℚ) ^ 832) ^ (f t) * (bD (gramMat B) t : ℚ) := by
    intro t ht
    by_cases hin : pos < t ∧ t < pos + m
    · simp only [f, hin, and_self, ↓reduceIte]
      exact bD_ratio_block hk halpha inv hdet_ins hsq_ins hstop hbD_pos hin.1 hin.2
    · simp only [f, hin, ↓reduceIte, pow_zero, one_mul]
      have hle := hbD_out_le t (by omega)
      exact_mod_cast hle
  have hprod : (lllPhi (gramMat B_ins) : ℚ) ≤
      (∏ t ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 832) ^ (f t)) * (lllPhi (gramMat B) : ℚ) := by
    unfold lllPhi; push_cast
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun t ht => by exact_mod_cast (bD_gram_pos B_ins hdet_ins (by have := (Finset.mem_Ico.mp ht).2; omega)).le)
      hterm
  have hsum_le : ∑ t ∈ Finset.Ico 1 k, f t ≤ DBKZ_K * (DBKZ_K - 1) / 2 := by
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
    have hmono : m * (m - 1) / 2 ≤ DBKZ_K * (DBKZ_K - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hmK (by omega))
    omega
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul] at hprod
  have hpow_le : (2 : ℚ) ^ (832 * ∑ t ∈ Finset.Ico 1 k, f t) ≤ (2 : ℚ) ^ (phiIncBits) := by
    unfold phiIncBits
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 832 hsum_le)
  have hphi_nn : (0 : ℚ) ≤ (lllPhi (gramMat B) : ℚ) := by
    exact_mod_cast (lllPhi_pos B inv.hdet).le
  have hfin : (lllPhi (gramMat B_ins) : ℚ) ≤ (2 : ℚ) ^ (phiIncBits) * (lllPhi (gramMat B) : ℚ) :=
    hprod.trans (mul_le_mul_of_nonneg_right hpow_le hphi_nn)
  exact_mod_cast hfin

private theorem phi_step_compose {d_den d_num : Nat} {sw1 sw2 E1 E2 : Nat} {p0 p1 p2 : Int}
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

private theorem rowSqQ_le_of_rowMax' {k : Nat} {R : Fin k → Fin k → Int} {M : Nat}
    (hkN : k ≤ 512) {r : Nat} (hr : r < k) (hm : rowMax k (fromFinRow k R) r ≤ M) :
    rowSqQ R r hr ≤ (512 : ℚ) * (M : ℚ) ^ 2 := by
  rw [rowSqQ_eq_sum]
  have hsum : ∑ c : Fin k, (R ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, (M : ℚ) ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 : (fromFinRow k R r c.val).natAbs ≤ M := (natAbs_le_rowMax c.isLt).trans hm
    simp only [fromFinRow, hr, c.isLt, and_self, dite_true] at h1
    have h2 : |(R ⟨r, hr⟩ c : ℚ)| ≤ (M : ℚ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h1
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hkQ : (k : ℚ) ≤ 512 := by exact_mod_cast hkN
  exact hsum.trans (mul_le_mul_of_nonneg_right hkQ (by positivity))

/-- Dimension-parametric arithmetic bundle supplied by `FPDBKZArith<N>.lean` to `run_fpdbkz_core`. -/
structure DBKZMainArith {k : Nat} (p : FPParams) (B0 : Fin k → Fin k → Int)
    (aBoundP aBoundD : Nat → Nat) (maxSwaps BuP BuD PhiP UinitD MinitD : Nat) (η : ℝ) : Prop where
  hLB_lt : 8 * FP_L_B < 2048
  hLBtmp_lt : 8 * FP_L_BTMP < 2048
  hLmu_lt : 8 * FP_L_MU < 2048
  hLW_lt12 : 8 * FP_L_W < 2048
  hMult_lt : 2 * DBKZ_K + 3 < 2048
  hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048
  hDualOff_le : 192 + 8 * DBKZ_K ≤ 2048
  hK_tri_lt : DBKZ_K * (DBKZ_K - 1) / 2 < 2048
  hK_sq_lt : (DBKZ_K - 1) * (DBKZ_K - 1) < 2048
  hLexp_lt : 2 * DBKZ_L_EXP < 2048
  hTours_lt : k * k * (2 * DBKZ_L_EXP) + ((DBKZ_K - 1) * (DBKZ_K - 1) - 1) < 2 ^ 63
  hBuP_lt : 2 ^ BuP < 2 ^ 62
  hPhiP_fit : (PhiP : Int) < 2 ^ (64 * FP_L_B - 1)
  hUD_lt : UinitD < 2 ^ 61
  hUD_Bu : UinitD < 2 ^ BuD
  hPhiD_fit : ((3 ^ BuD * UinitD * MinitD : Nat) : Int) < 2 ^ (64 * FP_L_B - 1)
  hη0 : 0 ≤ η
  hη1 : η < 1
  hdet0 : (Matrix.of B0).det ≠ 0
  hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p.M_sq_0
  hrows0_297 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 297
  halpha_le1353 : p.alpha ≤ 1336 / 1000
  hS1_le : p.S1 ≤ (2 : ℚ) ^ 308
  hPhiP_le : PhiP ≤ 2 ^ 298
  hDualIns_le : 3 ^ BuD * UinitD * MinitD ≤ 2 ^ 298
  he_half_eq : p.e_half = 2000
  hphi0 : 2 ≤ k → (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat B0) < (p.d_swap_den : Int) ^ maxSwaps
  hprimal_enum : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat),
    2 ≤ k → 1 ≤ q → q ≤ DBKZ_K → a + q ≤ k →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    FPEnumArithOk MU D a (a + q) aBoundP
  hprimal_euclid : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (bestX : Nat → Int) (a q : Nat) (haq : a + q ≤ k),
    2 ≤ k → 1 ≤ q → q ≤ DBKZ_K →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    (∃ t < q, bestX t ≠ 0) →
    (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → fpRho FP_P MU D a q bestX ≤ fpRho FP_P MU D a q y) →
    (∀ t < q, (bestX t).natAbs < 2 ^ BuP) ∧
    primalPhi k a q bestX (fromFinRow k R) ≤ PhiP ∧
    (∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ PhiP) ∧
    (1 - η) * (fpProjQForm R a q haq bestX : ℝ) ≤ (fpRho FP_P MU D a q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      (fpProjQForm R a q haq y : ℝ) ≤ gsSq (rowToCol R) a →
      (fpRho FP_P MU D a q y : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + η) * (fpProjQForm R a q haq y : ℝ))
  hpost_primal_lll : ∀ (R R' : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (a : Nat),
    DBKZ_K < k → a + DBKZ_K ≤ k →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    SameRowBlock a DBKZ_K R R' →
    (∀ t < DBKZ_K, rowMax k (fromFinRow k R') (a + t) ≤ PhiP) →
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ p.M_sq_0) ∧
    (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat R') < (p.d_swap_den : Int) ^ maxSwaps
  hdual_setup : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (a : Nat),
    DBKZ_K < k → a + DBKZ_K ≤ k →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    DualSetupArithOk MU D a ∧
    FPEnumArithOk (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K aBoundD ∧
    blockMax k a (fromFinRow k R) ≤ MinitD
  hdual_euclid : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (bestX : Nat → Int) (a : Nat) (haK : a + DBKZ_K ≤ k),
    DBKZ_K < k →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    (∃ t < DBKZ_K, bestX t ≠ 0) →
    (∀ z : Nat → Int, (∃ t < DBKZ_K, z t ≠ 0) →
      fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K bestX ≤
        fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z) →
    (∀ t < DBKZ_K, (bestX t).natAbs ≤ UinitD) ∧
    (1 - η) * (gsSq (rowToCol R) (a + (DBKZ_K - 1)) *
      ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun t => (bestX (DBKZ_K - 1 - t) : ℝ)) c ^ 2) ≤
      (fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ z : Nat → Int, (∃ t < DBKZ_K, z t ≠ 0) →
      (fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + η) * (gsSq (rowToCol R) (a + (DBKZ_K - 1)) *
          ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun t => (z (DBKZ_K - 1 - t) : ℝ)) c ^ 2))
  hpost_dual_lll : ∀ (R R' : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (a : Nat),
    DBKZ_K < k → a + DBKZ_K ≤ k →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    SameRowBlock a DBKZ_K R R' →
    blockMax k a (fromFinRow k R') ≤ 3 ^ BuD * UinitD * MinitD →
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ p.M_sq_0) ∧
    (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat R') < (p.d_swap_den : Int) ^ maxSwaps

-- =====================================================================
-- 2. Disjointness & Frame Preservation Helpers
-- =====================================================================

private theorem vol_le_of_bD_le {k : Nat} {R1 R2 : Fin k → Fin k → Int}
    (hbD : ∀ m ≤ k, bD (gramMat R1) m ≤ bD (gramMat R2) m) :
    ∀ j ≤ k, vol (rowToCol R1) j ≤ vol (rowToCol R2) j := fun j hj => by
  rw [vol_rowToCol_eq_bD R1 hj, vol_rowToCol_eq_bD R2 hj]
  exact_mod_cast hbD j hj

private theorem not_enumAllMod_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {off : Nat} :
    ¬ EnumAllMod dlay.toEnumLayout (dlay.db + off) := fun h => by
  have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq
  unfold EnumAllMod EnumScratchMod InRange at h
  simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.slot, FPLayout.tb] at h h1 h2
  rcases h with (h|h|h|h)|h|h <;> omega

private theorem not_dualEnumAllMod_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (hkK : DBKZ_K ≤ k) {off : Nat} (hoff : off < 192) :
    ¬ EnumAllMod (dlay.dualEnumLayout hkK) (dlay.db + off) := fun h => by
  have h1 := dlay.dual_enumEnd_eq hkK
  unfold EnumAllMod EnumScratchMod InRange at h
  rw [dlay.dualEnumLayout_sb hkK, dlay.dualEnumLayout_tb hkK, dlay.dualEnumLayout_slot hkK 20,
      dlay.dualEnumLayout_eb hkK, h1] at h
  simp only [DBKZLayout.dualSb, DBKZLayout.uBase, DBKZLayout.dualTb, DBKZLayout.dualSlot,
    DBKZLayout.dualEb, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase,
    DBKZLayout.dualRBase, DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
    dbkzDualMuWords] at h
  rcases h with (h|h|h|h)|h|h <;> omega

private theorem not_fplllMod_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {off : Nat} :
    ¬ FPLLLMod dlay.toFPLayout (dlay.db + off) := fun h => by
  have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq
  unfold FPLLLMod FPCholMod FPCholLoopMod FPGramMod FPGramLoopMod MulsHdr SdivHdr InRange at h
  simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muStore,
    FPLayout.muEnd_eq_sb, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb] at h h1 h2
  rcases h with h|h|h|(h|(((h|h|h|h|(h|h|h|h)|h|h)|h|h|h|h|(h|h|h)|h|h)))|h|h <;> omega

private theorem not_primalEuclidMod_db_ctl {regions : MemoryRegions} {k inL outL a q off : Nat}
    (dlay : DBKZLayout regions k inL outL) (haq : a + q ≤ k)
    (hoff : off = 8 ∨ off = 16) :
    ¬ PrimalEuclidMod dlay a q (dlay.db + off) := fun h => by
  have h1 := dlay.enumEnd_eq
  have hBW : FP_L_B ≤ FP_L_W := by decide
  have hstr0 : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
  have hstr : a * dlay.bStride + q * dlay.bStride ≤ k * dlay.bStride := by
    rw [← Nat.add_mul]; exact hstr0
  unfold PrimalEuclidMod PrimalWMod InRange at h
  simp only [DBKZLayout.db, DBKZLayout.uBase, EnumLayout.eb, FPLayout.sbEnd,
    FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
    FPLayout.bBase, FPLayout.slot, FPLayout.tb] at h h1
  rcases hoff with rfl | rfl <;> rcases h with (h|h|h|h|h)|h|h <;> omega

private theorem not_dualSetupMod_db_ctl {regions : MemoryRegions} {k inL outL off : Nat}
    (dlay : DBKZLayout regions k inL outL) (hoff : off = 8 ∨ off = 16) :
    ¬ DualSetupMod dlay (dlay.db + off) := fun h => by
  have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq
  unfold DualSetupMod EnumScratchMod InRange at h
  simp only [DBKZLayout.db, DBKZLayout.dualDBase, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
    DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
    DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualSlot, DBKZLayout.dualEb,
    DBKZLayout.uBase, EnumLayout.eb, FPLayout.slot, FPLayout.tb, dbkzDualMuWords] at h h1 h2
  rcases hoff with rfl | rfl <;> rcases h with (h|h|h|h)|h|h|h|h <;> omega

private theorem bAddr_lt_eb {regions : MemoryRegions} {k inL outL row c j : Nat}
    (dlay : DBKZLayout regions k inL outL) (hrow : row < k) (hc : c < k) (hj : j < FP_L_B) :
    dlay.bAddr row c + 8 * j < dlay.eb := by
  have hcol : c * (8 * FP_L_B) + 8 * j < dlay.bStride := by
    have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hrow_end : row * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrow
  simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bAddr]
  omega

private theorem bAddr_ge_bBase {regions : MemoryRegions} {k inL outL row c j : Nat}
    (dlay : DBKZLayout regions k inL outL) :
    dlay.bBase ≤ dlay.bAddr row c + 8 * j := by
  simp only [FPLayout.bAddr]; omega

private theorem dAddr_lt_eb {regions : MemoryRegions} {k inL outL j w : Nat}
    (dlay : DBKZLayout regions k inL outL) (hj : j < k) (hw : w < FP_L_W) :
    dlay.dAddr j + 8 * w < dlay.eb := by
  have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, one_mul] at h1
  simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dAddr]
  omega

private theorem b_mem_of_enumAllMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {s s' : State} {R : Fin k → Fin k → Int}
    (hmem : MemExcept s s' (EnumAllMod dlay.toEnumLayout))
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) :
    ∀ r c (hr : r < k) (hc : c < k), getS s' (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩ :=
  fun r c hr hc => by
    rw [hmem.getS_eq (dlay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
      have hlt := bAddr_lt_eb dlay hr hc hw
      have hge := bAddr_ge_bBase dlay (row := r) (c := c) (j := w)
      unfold EnumAllMod EnumScratchMod InRange at h
      simp only [FPLayout.bBase, FPLayout.slot, FPLayout.tb] at h hge
      rcases h with (h|h|h|h)|h|h <;> omega)]
    exact hB r c hr hc

private theorem b_mem_of_dualSetupMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {s s' : State} {R : Fin k → Fin k → Int}
    (hmem : MemExcept s s' (DualSetupMod dlay))
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) :
    ∀ r c (hr : r < k) (hc : c < k), getS s' (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩ :=
  fun r c hr hc => by
    rw [hmem.getS_eq (dlay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
      have hlt := bAddr_lt_eb dlay hr hc hw
      have hge := bAddr_ge_bBase dlay (row := r) (c := c) (j := w)
      have he := dlay.enumEnd_eq
      unfold DualSetupMod EnumScratchMod InRange at h
      simp only [DBKZLayout.db, DBKZLayout.dualDBase, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
        DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
        DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualSlot, DBKZLayout.dualEb,
        DBKZLayout.uBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb, dbkzDualMuWords] at h hge he
      rcases h with (h|h|h|h)|h|h|h|h <;> omega)]
    exact hB r c hr hc

private theorem b_mem_of_dualEnumAllMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (hkK : DBKZ_K ≤ k) {s s' : State} {R : Fin k → Fin k → Int}
    (hmem : MemExcept s s' (EnumAllMod (dlay.dualEnumLayout hkK)))
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) :
    ∀ r c (hr : r < k) (hc : c < k), getS s' (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩ :=
  fun r c hr hc => by
    rw [hmem.getS_eq (dlay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
      have hlt := bAddr_lt_eb dlay hr hc hw
      have he := dlay.enumEnd_eq
      have h1 := dlay.dual_enumEnd_eq hkK
      unfold EnumAllMod EnumScratchMod InRange at h
      rw [dlay.dualEnumLayout_sb hkK, dlay.dualEnumLayout_tb hkK, dlay.dualEnumLayout_slot hkK 20,
          dlay.dualEnumLayout_eb hkK, h1] at h
      simp only [DBKZLayout.dualSb, DBKZLayout.uBase, DBKZLayout.db, DBKZLayout.dualTb, DBKZLayout.dualSlot,
        DBKZLayout.dualEb, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase,
        DBKZLayout.dualRBase, DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
        dbkzDualMuWords] at h he
      rcases h with (h|h|h|h)|h|h <;> omega)]
    exact hB r c hr hc

private theorem sameRowLat_of_sameRowBlock {k a q : Nat} {R1 R2 : Fin k → Fin k → Int}
    (h : SameRowBlock a q R1 R2) : SameRowLat R2 R1 :=
  ⟨h.sameLat.2, h.sameLat.1⟩

private theorem sameRowLat_trans_db {k : Nat} {A B C : Fin k → Fin k → Int}
    (hAB : SameRowLat A B) (hBC : SameRowLat B C) : SameRowLat A C := by
  constructor
  · intro i
    obtain ⟨c, hc⟩ := hBC.1 i
    choose d hd using hAB.1
    refine ⟨fun l => ∑ j : Fin k, c j * d j l, fun r => ?_⟩
    rw [hc r]
    simp_rw [hd _ r, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  · intro i
    obtain ⟨c, hc⟩ := hAB.2 i
    choose d hd using hBC.2
    refine ⟨fun l => ∑ j : Fin k, c j * d j l, fun r => ?_⟩
    rw [hc r]
    simp_rw [hd _ r, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring

-- =====================================================================
-- 3. Prologue (`PC 0`, `2496..2587` -> `lbl_db_in_i = 2588`)
-- =====================================================================

private theorem db_prologue_part1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) {s0 : State}
    (hLB_lt : 8 * FP_L_B < 2048) (hLBtmp_lt : 8 * FP_L_BTMP < 2048) (hLW_lt12 : 8 * FP_L_W < 2048)
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dlay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 dlay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL) :
    ∃ s1 : State, GuardedRunsLe regions s0 s1 (56 + 6 * FP_L_W) (56 + 6 * FP_L_W) ∧
      s1.pc = BitVec.ofNat 64 (4096 + 4 * 2525) ∧
      FPRegs dlay.toFPLayout s1 ∧
      MemExcept s0 s1 (fun a => InRange a dlay.sb dlay.dbkzEnd) ∧
      rdW s1 (dlay.sb + 96) = BitVec.ofNat 64 inL ∧
      rdW s1 (dlay.sb + 104) = BitVec.ofNat 64 outL ∧
      rdW s1 (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase ∧
      rdW s1 (dlay.sb + 120) = BitVec.ofNat 64 dlay.outBase ∧
      getS s1 (dlay.slot 20) FP_L_W = 1 := by
  have hk1 := dlay.hk1
  have hkN := dlay.hkN
  have hsb_lt := dlay.sb_lt_pow64
  have hhdr := dlay.hdr_ok
  have hs96w := hhdr.word (show 12 < 32 by decide)
  have hs104w := hhdr.word (show 13 < 32 by decide)
  have hs112w := hhdr.word (show 14 < 32 by decide)
  have hs120w := hhdr.word (show 15 < 32 by decide)
  have hslot20_ok : BufOk regions (dlay.slot 20) FP_L_W true := by
    simpa using dlay.slot_ok (idx := 20) (w := 1) (by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hW_lt60 : FP_L_W < 2 ^ 60 := by have := p.hW_lt; omega
  have hslot20_lt_end : dlay.slot 20 + 8 * FP_L_W ≤ dlay.dbkzEnd := by
    have h1 := dlay.dbkzEnd_eq; have h2 := dlay.dualEb_eq; have h3 := dlay.enumEnd_eq; have h4 := dlay.sbEnd_eq
    simp only [DBKZLayout.dualSb, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
      DBKZLayout.dualSlot, DBKZLayout.dualTb, DBKZLayout.dualEb, DBKZLayout.uBase, DBKZLayout.db,
      EnumLayout.eb, FPLayout.bBase, FPLayout.slot, FPLayout.tb, dbkzDualMuWords] at h1 h2 h3 h4 ⊢
    omega
  -- 0: JAL x0 -> 9 (trampoline)
  obtain ⟨z0, rz0, hpcz0, hmz0, hrz0⟩ := step_j_ex (idx := 0) (target := 9)
    (by omega) hpc dec_0 (pc_jal_fwd (idx := 0) (off := 36) (target := 9) (by decide) (by omega))
  -- 9..16: trampoline computing x15 = inBase + 48 + 8*tri_k*LMU (= dlay.sb)
  obtain ⟨z1, rz1, hpcz1, hmz1, hx5_z1, hrz1⟩ := step_addi_neg1_ex (regions := regions) (s := z0)
    (idx := 9) (rd := .x5) (rs1 := .x12) (by omega) hpcz0 dec_9
    ((hrz0 .x12).trans hx12) (by omega) (by have := hkN; unfold FP_N at this; omega) (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx5_z2, hrz2⟩ := step_mul_nat_ex (regions := regions) (s := z1)
    (idx := 10) (rd := .x5) (rs1 := .x5) (rs2 := .x12) (by omega) hpcz1 dec_10
    hx5_z1 ((hrz1 .x12 (by decide)).trans ((hrz0 .x12).trans hx12)) (by decide)
  obtain ⟨z3, rz3, hpcz3, hmz3, hx5_z3, hrz3⟩ := step_srli1_nat_ex (regions := regions) (s := z2)
    (idx := 11) (rd := .x5) (rs1 := .x5) (by omega) hpcz2 dec_11 hx5_z2
    (by
      have h1 : (k - 1) * k ≤ k * k := Nat.mul_le_mul_right k (Nat.sub_le k 1)
      have h2 : k * k ≤ FP_N * FP_N := Nat.mul_le_mul hkN hkN
      unfold FP_N at h2
      omega) (by decide)
  have hx5_z3' : z3.getReg .x5 = BitVec.ofNat 64 (k * (k - 1) / 2) := by
    rw [hx5_z3]; congr 1; rw [Nat.mul_comm (k - 1) k]
  obtain ⟨z4, rz4, hpcz4, hmz4, hx6_z4, hrz4⟩ := step_addi_nat_ex (regions := regions) (s := z3)
    (idx := 12) (rd := .x6) (rs1 := .x0) (off := 96) (by omega) hpcz3 dec_12
    (getReg_x0 _) (by decide) (by decide) (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx5_z5_raw, hrz5⟩ := step_mul_nat_ex (regions := regions) (s := z4)
    (idx := 13) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (by omega) hpcz4 dec_13
    ((hrz4 .x5 (by decide)).trans hx5_z3') hx6_z4 (by decide)
  have hx5_z5 : z5.getReg .x5 = BitVec.ofNat 64 ((k * (k - 1) / 2) * (8 * FP_L_MU)) := by
    rw [hx5_z5_raw]; congr 1
  obtain ⟨z6, rz6, hpcz6, hmz6, hx5_z6, hrz6⟩ := step_addi_nat_ex (regions := regions) (s := z5)
    (idx := 14) (rd := .x5) (rs1 := .x5) (off := 48) (by omega) hpcz5 dec_14
    hx5_z5 (by decide) (by decide) (by decide)
  obtain ⟨z7, rz7, hpcz7, hmz7, hx15_z7, hrz7⟩ := step_add_nat_ex (regions := regions) (s := z6)
    (idx := 15) (rd := .x15) (rs1 := .x10) (rs2 := .x5) (by omega) hpcz6 dec_15
    ((hrz6 .x10 (by decide)).trans ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans
      ((hrz3 .x10 (by decide)).trans ((hrz2 .x10 (by decide)).trans ((hrz1 .x10 (by decide)).trans
        ((hrz0 .x10).trans hx10))))))) hx5_z6 (by decide)
  have hsb_expr : dlay.inBase + ((k * (k - 1) / 2) * (8 * FP_L_MU) + 48) = dlay.sb := by
    have hf : dlay.sb = dlay.toFPLayout.muStore + (k * (k - 1) / 2) * (8 * FP_L_MU) :=
      dlay.toFPLayout.hsb_formula
    have hm : dlay.toFPLayout.muStore = dlay.inBase + 48 := dlay.hmu_in
    rw [hf, hm]; ring
  have hx15_z7' : z7.getReg .x15 = BitVec.ofNat 64 dlay.sb := by
    rw [hx15_z7]; congr 1
  -- 16: JAL x0 -> 2496
  obtain ⟨m0, rm0, hpcm0, hmm0, hrm0_raw⟩ := step_j_ex (idx := 16) (target := 2496)
    (by omega) hpcz7 dec_16 (pc_jal_fwd (idx := 16) (off := 9920) (target := 2496) (by decide) (by omega))
  have hx15_m0 : m0.getReg .x15 = BitVec.ofNat 64 dlay.sb :=
    (hrm0_raw .x15).trans hx15_z7'
  have hrm0 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x15 → m0.getReg r = s0.getReg r := fun r h5 h6 h15 =>
    (hrm0_raw r).trans ((hrz7 r h15).trans ((hrz6 r h5).trans ((hrz5 r h5).trans
      ((hrz4 r h6).trans ((hrz3 r h5).trans ((hrz2 r h5).trans ((hrz1 r h5).trans (hrz0 r))))))))
  -- 2496..2500: mv s5, a5; save inBase/outBase/inL/outL
  obtain ⟨m1, rm1, hpcm1, hmm1, hx21_1, hrm1⟩ := step_addi_nat_ex (idx := 2496) (rd := .x21) (off := 0)
    (by omega) hpcm0 dec_2496 hx15_m0 (by decide) rfl (by decide)
  have hx21_1' : m1.getReg .x21 = BitVec.ofNat 64 dlay.sb := by simpa using hx21_1
  obtain ⟨m2, rm2, hpcm2, hwr2, hfr2, hrm2⟩ := step_sd_ex (idx := 2497) (addr := dlay.sb + 112)
    (by omega) hpcm1 dec_2497
    (by rw [hx21_1', show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    hs112w.1 hs112w.2.1 hs112w.2.2
  obtain ⟨m3, rm3, hpcm3, hwr3, hfr3, hrm3⟩ := step_sd_ex (idx := 2498) (addr := dlay.sb + 120)
    (by omega) hpcm2 dec_2498
    (by rw [hrm2 .x21, hx21_1', show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    hs120w.1 hs120w.2.1 hs120w.2.2
  obtain ⟨m4, rm4, hpcm4, hwr4, hfr4, hrm4⟩ := step_sd_ex (idx := 2499) (addr := dlay.sb + 96)
    (by omega) hpcm3 dec_2499
    (by rw [hrm3 .x21, hrm2 .x21, hx21_1', show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hs96w.1 hs96w.2.1 hs96w.2.2
  obtain ⟨m5, rm5, hpcm5, hwr5, hfr5, hrm5⟩ := step_sd_ex (idx := 2500) (addr := dlay.sb + 104)
    (by omega) hpcm4 dec_2500
    (by rw [hrm4 .x21, hrm3 .x21, hrm2 .x21, hx21_1', show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    hs104w.1 hs104w.2.1 hs104w.2.2
  have hmem_m5 : MemExcept s0 m5 (fun a => InRange a dlay.sb (dlay.sb + 128)) := fun a ha hnot => by
    unfold InRange at hnot
    change ¬(dlay.sb ≤ a ∧ a < dlay.sb + 128) at hnot
    have hchain : m1.mem = s0.mem := by
      calc m1.mem = m0.mem := hmm1
        _ = z7.mem := hmm0
        _ = z6.mem := hmz7
        _ = z5.mem := hmz6
        _ = z4.mem := hmz5
        _ = z3.mem := hmz4
        _ = z2.mem := hmz3
        _ = z1.mem := hmz2
        _ = z0.mem := hmz1
        _ = s0.mem := hmz0
    rw [hfr5 a ha (by omega), hfr4 a ha (by omega), hfr3 a ha (by omega), hfr2 a ha (by omega),
        rdW_of_mem_eq hchain a]
  have h96_5 : rdW m5 (dlay.sb + 96) = BitVec.ofNat 64 inL := by
    rw [hfr5 _ (by omega) (by omega), hwr4, hrm3 .x13, hrm2 .x13, hrm1 .x13 (by decide), hrm0 .x13 (by decide) (by decide) (by decide), hx13]
  have h104_5 : rdW m5 (dlay.sb + 104) = BitVec.ofNat 64 outL := by
    rw [hwr5, hrm4 .x14, hrm3 .x14, hrm2 .x14, hrm1 .x14 (by decide), hrm0 .x14 (by decide) (by decide) (by decide), hx14]
  have h112_5 : rdW m5 (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase := by
    rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega),
        hwr2, hrm1 .x10 (by decide), hrm0 .x10 (by decide) (by decide) (by decide), hx10]
  have h120_5 : rdW m5 (dlay.sb + 120) = BitVec.ofNat 64 dlay.outBase := by
    rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hwr3, hrm2 .x11, hrm1 .x11 (by decide), hrm0 .x11 (by decide) (by decide) (by decide), hx11]
  have hx12_5 : m5.getReg .x12 = BitVec.ofNat 64 k :=
    (hrm5 .x12).trans ((hrm4 .x12).trans ((hrm3 .x12).trans ((hrm2 .x12).trans ((hrm1 .x12 (by decide)).trans ((hrm0 .x12 (by decide) (by decide) (by decide)).trans hx12)))))
  have hx21_5 : m5.getReg .x21 = BitVec.ofNat 64 dlay.sb :=
    (hrm5 .x21).trans ((hrm4 .x21).trans ((hrm3 .x21).trans ((hrm2 .x21).trans hx21_1')))
  -- 2501..2518: compute all 12 FPRegs
  obtain ⟨n1, rn1, hpcn1, hmn1, hx8_n1, hrn1⟩ := step_addi_nat_ex (idx := 2501) (rd := .x8) (off := 0)
    (by omega) hpcm5 dec_2501 hx12_5 (by decide) rfl (by decide)
  have hx8_n1' : n1.getReg .x8 = BitVec.ofNat 64 k := by simpa using hx8_n1
  obtain ⟨n2, rn2, hpcn2, hmn2, hx9_n2, hrn2⟩ := step_li_nat_ex (idx := 2502) (rd := .x9) (rd_nat := FP_L_W)
    (by omega) hpcn1 dec_2502 (by decide) (by unfold FP_L_W; decide) (by omega)
  obtain ⟨n3, rn3, hpcn3, hmn3, hx18_n3, hrn3⟩ := step_li_nat_ex (idx := 2503) (rd := .x18) (rd_nat := 8 * FP_L_W)
    (by omega) hpcn2 dec_2503 (by decide) (by unfold FP_L_W; decide) hLW_lt12
  obtain ⟨n4, rn4, hpcn4, hmn4, hx22_n4, hrn4⟩ := step_addi_nat_ex (idx := 2504) (rd := .x22) (off := 256)
    (by omega) hpcn3 dec_2504 ((hrn3 .x21 (by decide)).trans ((hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans hx21_5)))
    (by decide) rfl (by decide)
  obtain ⟨n5, rn5, hpcn5, hmn5, hx5_n5, hrn5⟩ := step_li_nat_ex (idx := 2505) (rd := .x5) (rd_nat := 21)
    (by omega) hpcn4 dec_2505 (by decide) rfl (by decide)
  obtain ⟨n6, rn6, hpcn6, hmn6, hx5_n6, hrn6⟩ := step_mul_nat_ex (idx := 2506) (rd := .x5)
    (by omega) hpcn5 dec_2506 hx5_n5
    ((hrn5 .x18 (by decide)).trans ((hrn4 .x18 (by decide)).trans hx18_n3)) (by decide)
  obtain ⟨n7, rn7, hpcn7, hmn7, hx19_n7, hrn7⟩ := step_add_nat_ex (idx := 2507) (rd := .x19)
    (by omega) hpcn6 dec_2507
    ((hrn6 .x22 (by decide)).trans ((hrn5 .x22 (by decide)).trans hx22_n4)) hx5_n6 (by decide)
  obtain ⟨n8, rn8, hpcn8, hmn8, hx6_n8, hrn8⟩ := step_li_nat_ex (idx := 2508) (rd := .x6) (rd_nat := 8 * FP_L_B)
    (by omega) hpcn7 dec_2508 (by decide) (by unfold FP_L_B; decide) hLB_lt
  have hx8_n8 : n8.getReg .x8 = BitVec.ofNat 64 k :=
    (hrn8 .x8 (by decide)).trans ((hrn7 .x8 (by decide)).trans ((hrn6 .x8 (by decide)).trans
      ((hrn5 .x8 (by decide)).trans ((hrn4 .x8 (by decide)).trans ((hrn3 .x8 (by decide)).trans
        ((hrn2 .x8 (by decide)).trans hx8_n1'))))))
  obtain ⟨n9, rn9, hpcn9, hmn9, hx27_n9, hrn9⟩ := step_mul_nat_ex (idx := 2509) (rd := .x27)
    (by omega) hpcn8 dec_2509 hx8_n8 hx6_n8 (by decide)
  have hx27_n9' : n9.getReg .x27 = BitVec.ofNat 64 dlay.bStride := by
    rw [hx27_n9]; congr 1; simp only [FPLayout.bStride]; ring
  obtain ⟨n10, rn10, hpcn10, hmn10, hx7_n10, hrn10⟩ := step_mul_nat_ex (idx := 2510) (rd := .x7)
    (by omega) hpcn9 dec_2510 ((hrn9 .x8 (by decide)).trans hx8_n8) hx27_n9' (by decide)
  obtain ⟨n11, rn11, hpcn11, hmn11, hx20_n11, hrn11⟩ := step_add_nat_ex (idx := 2511) (rd := .x20)
    (by omega) hpcn10 dec_2511
    ((hrn10 .x19 (by decide)).trans ((hrn9 .x19 (by decide)).trans ((hrn8 .x19 (by decide)).trans hx19_n7)))
    hx7_n10 (by decide)
  obtain ⟨n12, rn12, hpcn12, hmn12, hx28_n12, hrn12⟩ := step_li_nat_ex (idx := 2512) (rd := .x28) (rd_nat := 8 * FP_L_BTMP)
    (by omega) hpcn11 dec_2512 (by decide) (by unfold FP_L_BTMP; decide) hLBtmp_lt
  have hx8_n12 : n12.getReg .x8 = BitVec.ofNat 64 k :=
    (hrn12 .x8 (by decide)).trans ((hrn11 .x8 (by decide)).trans ((hrn10 .x8 (by decide)).trans
      ((hrn9 .x8 (by decide)).trans hx8_n8)))
  obtain ⟨n13, rn13, hpcn13, hmn13, hx28_n13, hrn13⟩ := step_mul_nat_ex (idx := 2513) (rd := .x28)
    (by omega) hpcn12 dec_2513 hx8_n12 hx28_n12 (by decide)
  obtain ⟨n14, rn14, hpcn14, hmn14, hx23_n14, hrn14⟩ := step_add_nat_ex (idx := 2514) (rd := .x23)
    (by omega) hpcn13 dec_2514 ((hrn13 .x20 (by decide)).trans ((hrn12 .x20 (by decide)).trans hx20_n11)) hx28_n13 (by decide)
  have hx18_n14 : n14.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrn14 .x18 (by decide)).trans ((hrn13 .x18 (by decide)).trans ((hrn12 .x18 (by decide)).trans
      ((hrn11 .x18 (by decide)).trans ((hrn10 .x18 (by decide)).trans ((hrn9 .x18 (by decide)).trans
        ((hrn8 .x18 (by decide)).trans ((hrn7 .x18 (by decide)).trans ((hrn6 .x18 (by decide)).trans
          ((hrn5 .x18 (by decide)).trans ((hrn4 .x18 (by decide)).trans hx18_n3))))))))))
  obtain ⟨n15, rn15, hpcn15, hmn15, hx29_n15, hrn15⟩ := step_mul_nat_ex (idx := 2515) (rd := .x29)
    (by omega) hpcn14 dec_2515
    ((hrn14 .x8 (by decide)).trans ((hrn13 .x8 (by decide)).trans hx8_n12)) hx18_n14 (by decide)
  obtain ⟨n16, rn16, hpcn16, hmn16, hx24_n16, hrn16⟩ := step_add_nat_ex (idx := 2516) (rd := .x24)
    (by omega) hpcn15 dec_2516 ((hrn15 .x23 (by decide)).trans hx23_n14) hx29_n15 (by decide)
  obtain ⟨n17, rn17, hpcn17, hmn17, hx25_n17, hrn17⟩ := step_add_nat_ex (idx := 2517) (rd := .x25)
    (by omega) hpcn16 dec_2517 hx24_n16 ((hrn16 .x29 (by decide)).trans hx29_n15) (by decide)
  have hx10_n17 : n17.getReg .x10 = BitVec.ofNat 64 dlay.inBase := by
    rw [hrn17 .x10 (by decide), hrn16 .x10 (by decide), hrn15 .x10 (by decide),
        hrn14 .x10 (by decide), hrn13 .x10 (by decide), hrn12 .x10 (by decide),
        hrn11 .x10 (by decide), hrn10 .x10 (by decide), hrn9 .x10 (by decide),
        hrn8 .x10 (by decide), hrn7 .x10 (by decide), hrn6 .x10 (by decide),
        hrn5 .x10 (by decide), hrn4 .x10 (by decide), hrn3 .x10 (by decide),
        hrn2 .x10 (by decide), hrn1 .x10 (by decide), hrm5 .x10, hrm4 .x10,
        hrm3 .x10, hrm2 .x10, hrm1 .x10 (by decide),
        hrm0 .x10 (by decide) (by decide) (by decide)]
    exact hx10
  obtain ⟨n18, rn18, hpcn18, hmn18, hx26_n18, hrn18⟩ := step_addi_nat_ex (idx := 2518) (rd := .x26) (rs1 := .x10) (off := 48)
    (by omega) hpcn17 dec_2518 hx10_n17 (by decide) rfl (by decide)
  have hx26_n18' : n18.getReg .x26 = BitVec.ofNat 64 dlay.toFPLayout.muStore := by
    simpa [dlay.hmu_in] using hx26_n18
  have hm_n18_m5 : n18.mem = m5.mem :=
    hmn18.trans (hmn17.trans (hmn16.trans (hmn15.trans (hmn14.trans (hmn13.trans
      (hmn12.trans (hmn11.trans (hmn10.trans (hmn9.trans (hmn8.trans (hmn7.trans
        (hmn6.trans (hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans hmn1))))))))))))))))
  have hregs_n18 : FPRegs dlay.toFPLayout n18 := {
    hx8 := (hrn18 .x8 (by decide)).trans ((hrn17 .x8 (by decide)).trans ((hrn16 .x8 (by decide)).trans
      ((hrn15 .x8 (by decide)).trans ((hrn14 .x8 (by decide)).trans ((hrn13 .x8 (by decide)).trans hx8_n12))))),
    hx9 := (hrn18 .x9 (by decide)).trans ((hrn17 .x9 (by decide)).trans ((hrn16 .x9 (by decide)).trans
      ((hrn15 .x9 (by decide)).trans ((hrn14 .x9 (by decide)).trans ((hrn13 .x9 (by decide)).trans
        ((hrn12 .x9 (by decide)).trans ((hrn11 .x9 (by decide)).trans ((hrn10 .x9 (by decide)).trans
          ((hrn9 .x9 (by decide)).trans ((hrn8 .x9 (by decide)).trans ((hrn7 .x9 (by decide)).trans
            ((hrn6 .x9 (by decide)).trans ((hrn5 .x9 (by decide)).trans ((hrn4 .x9 (by decide)).trans
              ((hrn3 .x9 (by decide)).trans hx9_n2))))))))))))))),
    hx18 := (hrn18 .x18 (by decide)).trans ((hrn17 .x18 (by decide)).trans ((hrn16 .x18 (by decide)).trans
      ((hrn15 .x18 (by decide)).trans hx18_n14))),
    hx19 := (hrn18 .x19 (by decide)).trans ((hrn17 .x19 (by decide)).trans ((hrn16 .x19 (by decide)).trans
      ((hrn15 .x19 (by decide)).trans ((hrn14 .x19 (by decide)).trans ((hrn13 .x19 (by decide)).trans
        ((hrn12 .x19 (by decide)).trans ((hrn11 .x19 (by decide)).trans ((hrn10 .x19 (by decide)).trans
          ((hrn9 .x19 (by decide)).trans ((hrn8 .x19 (by decide)).trans hx19_n7)))))))))),
    hx20 := (hrn18 .x20 (by decide)).trans ((hrn17 .x20 (by decide)).trans ((hrn16 .x20 (by decide)).trans
      ((hrn15 .x20 (by decide)).trans ((hrn14 .x20 (by decide)).trans ((hrn13 .x20 (by decide)).trans
        ((hrn12 .x20 (by decide)).trans hx20_n11)))))),
    hx21 := (hrn18 .x21 (by decide)).trans ((hrn17 .x21 (by decide)).trans ((hrn16 .x21 (by decide)).trans
      ((hrn15 .x21 (by decide)).trans ((hrn14 .x21 (by decide)).trans ((hrn13 .x21 (by decide)).trans
        ((hrn12 .x21 (by decide)).trans ((hrn11 .x21 (by decide)).trans ((hrn10 .x21 (by decide)).trans
          ((hrn9 .x21 (by decide)).trans ((hrn8 .x21 (by decide)).trans ((hrn7 .x21 (by decide)).trans
            ((hrn6 .x21 (by decide)).trans ((hrn5 .x21 (by decide)).trans ((hrn4 .x21 (by decide)).trans
              ((hrn3 .x21 (by decide)).trans ((hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans hx21_5))))))))))))))))),
    hx22 := (hrn18 .x22 (by decide)).trans ((hrn17 .x22 (by decide)).trans ((hrn16 .x22 (by decide)).trans
      ((hrn15 .x22 (by decide)).trans ((hrn14 .x22 (by decide)).trans ((hrn13 .x22 (by decide)).trans
        ((hrn12 .x22 (by decide)).trans ((hrn11 .x22 (by decide)).trans ((hrn10 .x22 (by decide)).trans
          ((hrn9 .x22 (by decide)).trans ((hrn8 .x22 (by decide)).trans ((hrn7 .x22 (by decide)).trans
            ((hrn6 .x22 (by decide)).trans ((hrn5 .x22 (by decide)).trans hx22_n4))))))))))))),
    hx23 := (hrn18 .x23 (by decide)).trans ((hrn17 .x23 (by decide)).trans ((hrn16 .x23 (by decide)).trans
      ((hrn15 .x23 (by decide)).trans hx23_n14))),
    hx24 := (hrn18 .x24 (by decide)).trans ((hrn17 .x24 (by decide)).trans hx24_n16),
    hx25 := (hrn18 .x25 (by decide)).trans hx25_n17,
    hx26 := hx26_n18',
    hx27 := (hrn18 .x27 (by decide)).trans ((hrn17 .x27 (by decide)).trans ((hrn16 .x27 (by decide)).trans
      ((hrn15 .x27 (by decide)).trans ((hrn14 .x27 (by decide)).trans ((hrn13 .x27 (by decide)).trans
        ((hrn12 .x27 (by decide)).trans ((hrn11 .x27 (by decide)).trans ((hrn10 .x27 (by decide)).trans hx27_n9'))))))))
  }
  -- 2519..2524: bi_set_i64(slot 20, 1, FP_L_W) -> ret 2525
  obtain ⟨t0, rt0, hpct0, hmt0, hx10_t0, hrt0⟩ := step_li_nat_ex (idx := 2519) (rd := .x10) (rd_nat := 20)
    (by omega) hpcn18 dec_2519 (by decide) rfl (by decide)
  obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ := step_mul_nat_ex (idx := 2520) (rd := .x10)
    (by omega) hpct0 dec_2520 hx10_t0 ((hrt0 .x18 (by decide)).trans hregs_n18.hx18) (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx10_t2, hrt2⟩ := step_add_nat_ex (idx := 2521) (rd := .x10)
    (by omega) hpct1 dec_2521 ((hrt1 .x22 (by decide)).trans ((hrt0 .x22 (by decide)).trans hregs_n18.hx22)) hx10_t1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx11_t3, hrt3⟩ := step_li_nat_ex (idx := 2522) (rd := .x11) (rd_nat := 1)
    (by omega) hpct2 dec_2522 (by decide) rfl (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx12_t4, hrt4⟩ := step_addi_nat_ex (idx := 2523) (rd := .x12) (off := 0)
    (by omega) hpct3 dec_2523
    ((hrt3 .x9 (by decide)).trans ((hrt2 .x9 (by decide)).trans ((hrt1 .x9 (by decide)).trans ((hrt0 .x9 (by decide)).trans hregs_n18.hx9))))
    (by decide) rfl (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx1_t5, hrt5⟩ := step_jal_ex (idx := 2524) (target := lbl_bi_set_i64)
    (by omega) hpct4 dec_2524
    (pc_jal_bwd (idx := 2524) (off := 2087492) (target := 109) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64]))
    (by decide)
  have hm_t5_m5 : t5.mem = m5.mem :=
    hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans (hmt0.trans hm_n18_m5)))))
  have hregs_t5 : FPRegs dlay.toFPLayout t5 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrt5 r hne.2.2.2).trans ((hrt4 r hne.2.2.1).trans ((hrt3 r hne.2.1).trans
      ((hrt2 r hne.1).trans ((hrt1 r hne.1).trans (hrt0 r hne.1)))))) hregs_n18
  obtain ⟨sf, rsf, hpcsf, hreg_sf, hmem_sf, hval_sf⟩ := run_bi_set_i64 (regions := regions) (s := t5)
    (dst := dlay.slot 20) (L := FP_L_W) (ret := 2525) (val := BitVec.ofNat 64 1)
    hslot20_ok hW_pos hW_lt60 (by omega) hpct5 hx1_t5
    (by rw [(hrt5 .x10 (by decide)).trans ((hrt4 .x10 (by decide)).trans ((hrt3 .x10 (by decide)).trans hx10_t2))]; rfl)
    ((hrt5 .x11 (by decide)).trans ((hrt4 .x11 (by decide)).trans hx11_t3))
    (by rw [(hrt5 .x12 (by decide)).trans hx12_t4, Nat.add_zero])
  have hregs_sf : FPRegs dlay.toFPLayout sf :=
    FPRegs.of_sregs (fun r hr => hreg_sf r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_t5
  have htone_sf : getS sf (dlay.slot 20) FP_L_W = 1 := by
    have h0 : (BitVec.ofNat 64 1).toInt = 1 := by decide
    simpa [h0] using hval_sf
  have hmem_sf_ex : MemExcept t5 sf (fun a => InRange a dlay.sb dlay.dbkzEnd) := fun a ha hnot =>
    hmem_sf a ha (by unfold InRange at hnot; simp only [FPLayout.slot, FPLayout.tb] at hslot20_lt_end ⊢; omega)
  have hmem_all : MemExcept s0 sf (fun a => InRange a dlay.sb dlay.dbkzEnd) :=
    ((hmem_m5.mono fun a ha => by
        unfold InRange at ha ⊢; simp only [FPLayout.slot, FPLayout.tb] at hslot20_lt_end; omega).trans
      (MemExcept.of_mem_eq hm_t5_m5 _)).trans hmem_sf_ex
  have hio_pres : ∀ off < 128, rdW sf (dlay.sb + off) = rdW m5 (dlay.sb + off) := fun off hoff => by
    rw [hmem_sf _ (by omega) (Or.inl (by simp only [FPLayout.slot, FPLayout.tb]; omega)), rdW_of_mem_eq hm_t5_m5]
  have r_m5 : GuardedRunsLe regions s0 m5 16 16 :=
    ((((((((((((((GuardedRunsLe.of_exact rz0).thenDo (GuardedRunsLe.of_exact rz1)).thenDo
      (GuardedRunsLe.of_exact rz2)).thenDo (GuardedRunsLe.of_exact rz3)).thenDo
      (GuardedRunsLe.of_exact rz4)).thenDo (GuardedRunsLe.of_exact rz5)).thenDo
      (GuardedRunsLe.of_exact rz6)).thenDo (GuardedRunsLe.of_exact rz7)).thenDo
      (GuardedRunsLe.of_exact rm0)).thenDo (GuardedRunsLe.of_exact rm1)).thenDo
      (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo
      (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).mono (by omega) (by omega)
  have r_n18 : GuardedRunsLe regions m5 n18 24 24 :=
    ((((((((((((((((((GuardedRunsLe.of_exact rn1).thenDo (GuardedRunsLe.of_exact rn2)).thenDo
      (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact rn4)).thenDo
      (GuardedRunsLe.of_exact rn5)).thenDo (GuardedRunsLe.of_exact rn6)).thenDo
      (GuardedRunsLe.of_exact rn7)).thenDo (GuardedRunsLe.of_exact rn8)).thenDo
      (GuardedRunsLe.of_exact rn9)).thenDo (GuardedRunsLe.of_exact rn10)).thenDo
      (GuardedRunsLe.of_exact rn11)).thenDo (GuardedRunsLe.of_exact rn12)).thenDo
      (GuardedRunsLe.of_exact rn13)).thenDo (GuardedRunsLe.of_exact rn14)).thenDo
      (GuardedRunsLe.of_exact rn15)).thenDo (GuardedRunsLe.of_exact rn16)).thenDo
      (GuardedRunsLe.of_exact rn17)).thenDo (GuardedRunsLe.of_exact rn18)).mono (by omega) (by omega)
  have r_t5 : GuardedRunsLe regions n18 t5 8 8 :=
    ((((((GuardedRunsLe.of_exact rt0).thenDo (GuardedRunsLe.of_exact rt1)).thenDo
      (GuardedRunsLe.of_exact rt2)).thenDo (GuardedRunsLe.of_exact rt3)).thenDo
      (GuardedRunsLe.of_exact rt4)).thenDo (GuardedRunsLe.of_exact rt5)).mono (by omega) (by omega)
  exact ⟨sf, (((r_m5.thenDo r_n18).thenDo r_t5).thenDo rsf).mono (by omega) (by omega),
    hpcsf, hregs_sf, hmem_all,
    (hio_pres 96 (by decide)).trans h96_5,
    (hio_pres 104 (by decide)).trans h104_5,
    (hio_pres 112 (by decide)).trans h112_5,
    (hio_pres 120 (by decide)).trans h120_5, htone_sf⟩

private theorem db_prologue_part2 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) {s1 : State}
    (hLB_lt : 8 * FP_L_B < 2048) (hLBtmp_lt : 8 * FP_L_BTMP < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048)
    (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048) (hK_tri_lt : DBKZ_K * (DBKZ_K - 1) / 2 < 2048)
    (hDualOff_le : 192 + 8 * DBKZ_K ≤ 2048)
    (hpc : s1.pc = BitVec.ofNat 64 (4096 + 4 * 2525))
    (hregs : FPRegs dlay.toFPLayout s1)
    (h96 : rdW s1 (dlay.sb + 96) = BitVec.ofNat 64 inL)
    (h104 : rdW s1 (dlay.sb + 104) = BitVec.ofNat 64 outL)
    (h112 : rdW s1 (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase)
    (h120 : rdW s1 (dlay.sb + 120) = BitVec.ofNat 64 dlay.outBase)
    (htone : getS s1 (dlay.slot 20) FP_L_W = 1) :
    ∃ sf : State, GuardedRunsLe regions s1 sf (94 + 6 * FP_L_W) (94 + 6 * FP_L_W) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_in_i) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s1 sf (fun a => InRange a dlay.sb dlay.dbkzEnd) ∧
      DBKZStatic dlay sf ∧
      rdW sf (dlay.sb + 64) = BitVec.ofNat 64 0 := by
  have hk1 := dlay.hk1
  have hkN := dlay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by have := p.hN_lt; omega
  have hK_lt : DBKZ_K < 2048 := by omega
  have h8K_lt : 8 * DBKZ_K < 2048 := by omega
  have hdb_lt := dlay.db_lt_pow64
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hW_lt60 : FP_L_W < 2 ^ 60 := by have := p.hW_lt; omega
  have hdbw : ∀ j < 24, BufOk regions (dlay.db + 8 * j) 1 true := fun j hj => dlay.dbHdr_ok.sub (off := j) (n := 1) (by omega)
  have hdb_word := fun (j : Nat) (hj : j < 24) => dlay.dbHdr_ok.word hj
  have hs64w := dlay.hdr_ok.word (show 8 < 32 by decide)
  have hdslot20_ok : BufOk regions (dlay.dualSlot 20) FP_L_W true := by
    have hoff : 24 + DBKZ_K + 5 + dbkzDualMuWords + 32 + 20 * FP_L_W + FP_L_W ≤ dbkzExtraWords := by
      unfold dbkzExtraWords dbkzDualFPWords dbkzDualNonMuWords dbkzDualMuWords fpEnumWords
      rw [dlay.hK_eq]; omega
    have hsub : BufOk regions (dlay.db + 8 * (24 + DBKZ_K + 5 + dbkzDualMuWords + 32 + 20 * FP_L_W)) FP_L_W true :=
      dlay.hdbkz_ok.sub (off := 24 + DBKZ_K + 5 + dbkzDualMuWords + 32 + 20 * FP_L_W) (n := FP_L_W) hoff
    have heq : dlay.db + 8 * (24 + DBKZ_K + 5 + dbkzDualMuWords + 32 + 20 * FP_L_W) = dlay.dualSlot 20 := by
      simp only [DBKZLayout.dualSlot, DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualMuEnd,
        DBKZLayout.dualMuBase, DBKZLayout.uBase, dbkzDualMuWords]
      ring
    rwa [heq] at hsub
  -- 2525..2534: calc_db -> x5 = dlay.db
  obtain ⟨c0, rc0, hpcc0, hmc0, hx5_c0, hrc0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2525)
    (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc hregs
    dec_2525 dec_2526 dec_2527 dec_2528 dec_2529 dec_2530 dec_2531 dec_2532 dec_2533 dec_2534
  have hregs_c0 : FPRegs dlay.toFPLayout c0 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hrc0 r hne.1 hne.2) hregs
  -- 2535..2544: SD s0, s3..s11 to db + 112..184
  obtain ⟨c1, rc1, hpcc1, hwc1, hfc1, hrc1⟩ := step_sd_ex (idx := 2535) (addr := dlay.db + 112)
    (by omega) hpcc0 dec_2535 (by rw [hx5_c0, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 14 (by decide)).1 (hdb_word 14 (by decide)).2.1 (hdb_word 14 (by decide)).2.2
  obtain ⟨c2, rc2, hpcc2, hwc2, hfc2, hrc2⟩ := step_sd_ex (idx := 2536) (addr := dlay.db + 120)
    (by omega) hpcc1 dec_2536 (by rw [hrc1 .x5, hx5_c0, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 15 (by decide)).1 (hdb_word 15 (by decide)).2.1 (hdb_word 15 (by decide)).2.2
  obtain ⟨c3, rc3, hpcc3, hwc3, hfc3, hrc3⟩ := step_sd_ex (idx := 2537) (addr := dlay.db + 128)
    (by omega) hpcc2 dec_2537 (by rw [hrc2 .x5, hrc1 .x5, hx5_c0, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 16 (by decide)).1 (hdb_word 16 (by decide)).2.1 (hdb_word 16 (by decide)).2.2
  obtain ⟨c4, rc4, hpcc4, hwc4, hfc4, hrc4⟩ := step_sd_ex (idx := 2538) (addr := dlay.db + 136)
    (by omega) hpcc3 dec_2538 (by rw [hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 17 (by decide)).1 (hdb_word 17 (by decide)).2.1 (hdb_word 17 (by decide)).2.2
  obtain ⟨c5, rc5, hpcc5, hwc5, hfc5, hrc5⟩ := step_sd_ex (idx := 2539) (addr := dlay.db + 144)
    (by omega) hpcc4 dec_2539 (by rw [hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 18 (by decide)).1 (hdb_word 18 (by decide)).2.1 (hdb_word 18 (by decide)).2.2
  obtain ⟨c6, rc6, hpcc6, hwc6, hfc6, hrc6⟩ := step_sd_ex (idx := 2540) (addr := dlay.db + 152)
    (by omega) hpcc5 dec_2540 (by rw [hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 19 (by decide)).1 (hdb_word 19 (by decide)).2.1 (hdb_word 19 (by decide)).2.2
  obtain ⟨c7, rc7, hpcc7, hwc7, hfc7, hrc7⟩ := step_sd_ex (idx := 2541) (addr := dlay.db + 160)
    (by omega) hpcc6 dec_2541 (by rw [hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (160 : BitVec 12) = BitVec.ofNat 12 160 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 20 (by decide)).1 (hdb_word 20 (by decide)).2.1 (hdb_word 20 (by decide)).2.2
  obtain ⟨c8, rc8, hpcc8, hwc8, hfc8, hrc8⟩ := step_sd_ex (idx := 2542) (addr := dlay.db + 168)
    (by omega) hpcc7 dec_2542 (by rw [hrc7 .x5, hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (168 : BitVec 12) = BitVec.ofNat 12 168 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 21 (by decide)).1 (hdb_word 21 (by decide)).2.1 (hdb_word 21 (by decide)).2.2
  obtain ⟨c9, rc9, hpcc9, hwc9, hfc9, hrc9⟩ := step_sd_ex (idx := 2543) (addr := dlay.db + 176)
    (by omega) hpcc8 dec_2543 (by rw [hrc8 .x5, hrc7 .x5, hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (176 : BitVec 12) = BitVec.ofNat 12 176 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 22 (by decide)).1 (hdb_word 22 (by decide)).2.1 (hdb_word 22 (by decide)).2.2
  obtain ⟨c10, rc10, hpcc10, hwc10, hfc10, hrc10⟩ := step_sd_ex (idx := 2544) (addr := dlay.db + 184)
    (by omega) hpcc9 dec_2544 (by rw [hrc9 .x5, hrc8 .x5, hrc7 .x5, hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (184 : BitVec 12) = BitVec.ofNat 12 184 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 23 (by decide)).1 (hdb_word 23 (by decide)).2.1 (hdb_word 23 (by decide)).2.2
  have hrc10_0 : ∀ r, c10.getReg r = c0.getReg r := fun r =>
    (hrc10 r).trans ((hrc9 r).trans ((hrc8 r).trans ((hrc7 r).trans ((hrc6 r).trans
      ((hrc5 r).trans ((hrc4 r).trans ((hrc3 r).trans ((hrc2 r).trans (hrc1 r)))))))))
  have hregs_c10 : FPRegs dlay.toFPLayout c10 := FPRegs.of_sregs (fun r _ => hrc10_0 r) hregs_c0
  have hmem_c10 : MemExcept s1 c10 (fun a => InRange a (dlay.db + 112) (dlay.db + 192)) := fun a ha hnot => by
    unfold InRange at hnot
    rw [hfc10 a ha (by omega), hfc9 a ha (by omega), hfc8 a ha (by omega), hfc7 a ha (by omega),
        hfc6 a ha (by omega), hfc5 a ha (by omega), hfc4 a ha (by omega), hfc3 a ha (by omega),
        hfc2 a ha (by omega), hfc1 a ha (by omega), rdW_of_mem_eq hmc0]
  -- 2545..2551: compute eb = muRowBase + k*(8*FP_L_W), store at db + 104
  obtain ⟨e1, re1, hpce1, hme1, hx6_e1, hre1⟩ := step_mul_nat_ex (idx := 2545) (rd := .x6)
    (by omega) hpcc10 dec_2545 hregs_c10.hx8 hregs_c10.hx18 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx6_e2, hre2⟩ := step_add_nat_ex (idx := 2546) (rd := .x6)
    (by omega) hpce1 dec_2546 ((hre1 .x25 (by decide)).trans hregs_c10.hx25) hx6_e1 (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx7_e3, hre3⟩ := step_addi_nat_ex (idx := 2547) (rd := .x7) (rs1 := .x0) (off := 0)
    (by omega) hpce2 dec_2547 (getReg_x0 _) (by decide) rfl (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx7_e4, hre4⟩ := step_addi_nat_ex (idx := 2548) (rd := .x7) (rs1 := .x0) (off := 0)
    (by omega) hpce3 dec_2548 (getReg_x0 _) (by decide) rfl (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx7_e5, hre5⟩ := step_addi_nat_ex (idx := 2549) (rd := .x7) (rs1 := .x0) (off := 0)
    (by omega) hpce4 dec_2549 (getReg_x0 _) (by decide) rfl (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx7_e6, hre6⟩ := step_addi_nat_ex (idx := 2550) (rd := .x7) (rs1 := .x0) (off := 0)
    (by omega) hpce5 dec_2550 (getReg_x0 _) (by decide) rfl (by decide)
  have hx6_e2' : e2.getReg .x6 = BitVec.ofNat 64 dlay.eb := by
    rw [hx6_e2]; congr 1
  have hx6_e6 : e6.getReg .x6 = BitVec.ofNat 64 dlay.eb :=
    (hre6 .x6 (by decide)).trans ((hre5 .x6 (by decide)).trans ((hre4 .x6 (by decide)).trans
      ((hre3 .x6 (by decide)).trans hx6_e2')))
  have hx5_e6 : e6.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hre6 .x5 (by decide)).trans ((hre5 .x5 (by decide)).trans ((hre4 .x5 (by decide)).trans
      ((hre3 .x5 (by decide)).trans ((hre2 .x5 (by decide)).trans ((hre1 .x5 (by decide)).trans
        ((hrc10_0 .x5).trans hx5_c0))))))
  obtain ⟨e7, re7, hpce7, hwe7, hfe7, hre7⟩ := step_sd_ex (idx := 2551) (addr := dlay.db + 104)
    (by omega) hpce6 dec_2551 (by rw [hx5_e6, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 13 (by decide)).1 (hdb_word 13 (by decide)).2.1 (hdb_word 13 (by decide)).2.2
  have hwe7' : rdW e7 (dlay.db + 104) = BitVec.ofNat 64 dlay.eb := by
    rw [hwe7, hx6_e6]
  have hx5_e7 : e7.getReg .x5 = BitVec.ofNat 64 dlay.db := (hre7 .x5).trans hx5_e6
  have hx18_e7 : e7.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) := by
    rw [hre7 .x18, hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide),
        hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide)]
    exact hregs_c10.hx18
  -- 2552..2578: dual prologue (uBase, dualMuBase, dualSb, dualDBase, dualEb)
  obtain ⟨d1, rd1, hpcd1, hmd1, hx7_d1, hrd1⟩ := step_addi_nat_ex (idx := 2552) (rd := .x7) (rs1 := .x5) (off := 192)
    (by omega) hpce7 dec_2552 hx5_e7 (by decide) (by decide) (by decide)
  have hx7_d1' : d1.getReg .x7 = BitVec.ofNat 64 dlay.uBase := by
    rw [hx7_d1]; congr 1
  have hx5_d1 : d1.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd1 .x5 (by decide)).trans hx5_e7
  obtain ⟨d2, rd2, hpcd2, hwd2, hfd2, hrd2⟩ := step_sd_ex (idx := 2553) (addr := dlay.db + 64)
    (by omega) hpcd1 dec_2553
    (by rw [hx5_d1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 8 (by decide)).1 (hdb_word 8 (by decide)).2.1 (hdb_word 8 (by decide)).2.2
  have hx7_d2 : d2.getReg .x7 = BitVec.ofNat 64 dlay.uBase := (hrd2 .x7).trans hx7_d1'
  obtain ⟨d3, rd3, hpcd3, hmd3, hx7_d3, hrd3⟩ := step_addi_nat_ex (idx := 2554) (rd := .x7) (rs1 := .x7) (off := 200)
    (by omega) hpcd2 dec_2554 hx7_d2 (by decide) (by decide) (by decide)
  have hx7_d3' : d3.getReg .x7 = BitVec.ofNat 64 dlay.dualMuBase := by
    rw [hx7_d3]; congr 1
  have hx5_d3 : d3.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd3 .x5 (by decide)).trans ((hrd2 .x5).trans hx5_d1)
  obtain ⟨d4, rd4, hpcd4, hwd4, hfd4, hrd4⟩ := step_sd_ex (idx := 2555) (addr := dlay.db + 88)
    (by omega) hpcd3 dec_2555
    (by rw [hx5_d3, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 11 (by decide)).1 (hdb_word 11 (by decide)).2.1 (hdb_word 11 (by decide)).2.2
  obtain ⟨d5, rd5, hpcd5, hmd5, hx28_d5, hrd5⟩ := step_li_nat_ex (idx := 2556) (rd := .x28) (rd_nat := 190)
    (by omega) hpcd4 dec_2556 (by decide) (by decide) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx29_d6, hrd6⟩ := step_li_nat_ex (idx := 2557) (rd := .x29) (rd_nat := 96)
    (by omega) hpcd5 dec_2557 (by decide) (by decide) (by decide)
  have hx28_d6 : d6.getReg .x28 = BitVec.ofNat 64 190 :=
    (hrd6 .x28 (by decide)).trans hx28_d5
  obtain ⟨d7, rd7, hpcd7, hmd7, hx29_d7, hrd7⟩ := step_mul_nat_ex (idx := 2558) (rd := .x29) (rs1 := .x28) (rs2 := .x29)
    (by omega) hpcd6 dec_2558 hx28_d6 hx29_d6 (by decide)
  have hx7_d7 : d7.getReg .x7 = BitVec.ofNat 64 dlay.dualMuBase :=
    (hrd7 .x7 (by decide)).trans ((hrd6 .x7 (by decide)).trans ((hrd5 .x7 (by decide)).trans
      ((hrd4 .x7).trans hx7_d3')))
  obtain ⟨d8, rd8, hpcd8, hmd8, hx7_d8, hrd8⟩ := step_add_nat_ex (idx := 2559) (rd := .x7) (rs1 := .x7) (rs2 := .x29)
    (by omega) hpcd7 dec_2559 hx7_d7 hx29_d7 (by decide)
  have hx7_d8' : d8.getReg .x7 = BitVec.ofNat 64 dlay.dualSb := by
    rw [hx7_d8]; congr 1
  have hx5_d8 : d8.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd8 .x5 (by decide)).trans ((hrd7 .x5 (by decide)).trans ((hrd6 .x5 (by decide)).trans
      ((hrd5 .x5 (by decide)).trans ((hrd4 .x5).trans hx5_d3))))
  obtain ⟨d9, rd9, hpcd9, hwd9, hfd9, hrd9⟩ := step_sd_ex (idx := 2560) (addr := dlay.db + 72)
    (by omega) hpcd8 dec_2560
    (by rw [hx5_d8, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 9 (by decide)).1 (hdb_word 9 (by decide)).2.1 (hdb_word 9 (by decide)).2.2
  have hx7_d9 : d9.getReg .x7 = BitVec.ofNat 64 dlay.dualSb := (hrd9 .x7).trans hx7_d8'
  obtain ⟨d10, rd10, hpcd10, hmd10, hx7_d10, hrd10⟩ := step_addi_nat_ex (idx := 2561) (rd := .x7) (rs1 := .x7) (off := 256)
    (by omega) hpcd9 dec_2561 hx7_d9 (by decide) (by decide) (by decide)
  have hx7_d10' : d10.getReg .x7 = BitVec.ofNat 64 dlay.dualTb := by
    rw [hx7_d10]; congr 1
  obtain ⟨d11, rd11, hpcd11, hmd11, hx28_d11, hrd11⟩ := step_li_nat_ex (idx := 2562) (rd := .x28) (rd_nat := 21)
    (by omega) hpcd10 dec_2562 (by decide) (by decide) (by decide)
  have hx18_d11 : d11.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) := by
    rw [hrd11 .x18 (by decide), hrd10 .x18 (by decide), hrd9 .x18, hrd8 .x18 (by decide),
        hrd7 .x18 (by decide), hrd6 .x18 (by decide), hrd5 .x18 (by decide), hrd4 .x18,
        hrd3 .x18 (by decide), hrd2 .x18, hrd1 .x18 (by decide)]
    exact hx18_e7
  obtain ⟨d12, rd12, hpcd12, hmd12, hx28_d12, hrd12⟩ := step_mul_nat_ex (idx := 2563) (rd := .x28) (rs1 := .x28) (rs2 := .x18)
    (by omega) hpcd11 dec_2563 hx28_d11 hx18_d11 (by decide)
  have hx7_d12 : d12.getReg .x7 = BitVec.ofNat 64 dlay.dualTb :=
    (hrd12 .x7 (by decide)).trans ((hrd11 .x7 (by decide)).trans hx7_d10')
  obtain ⟨d13, rd13, hpcd13, hmd13, hx7_d13, hrd13⟩ := step_add_nat_ex (idx := 2564) (rd := .x7) (rs1 := .x7) (rs2 := .x28)
    (by omega) hpcd12 dec_2564 hx7_d12 hx28_d12 (by decide)
  have hx7_d13' : d13.getReg .x7 = BitVec.ofNat 64 dlay.dualBBase := by
    rw [hx7_d13]; congr 1
  obtain ⟨d14, rd14, hpcd14, hmd14, hx28_d14, hrd14⟩ := step_li_nat_ex (idx := 2565) (rd := .x28) (rd_nat := 20)
    (by omega) hpcd13 dec_2565 (by decide) (by decide) (by decide)
  obtain ⟨d15, rd15, hpcd15, hmd15, hx29_d15, hrd15⟩ := step_li_nat_ex (idx := 2566) (rd := .x29) (rd_nat := 24)
    (by omega) hpcd14 dec_2566 (by decide) (by decide) (by decide)
  have hx28_d15 : d15.getReg .x28 = BitVec.ofNat 64 20 :=
    (hrd15 .x28 (by decide)).trans hx28_d14
  obtain ⟨d16, rd16, hpcd16, hmd16, hx29_d16, hrd16⟩ := step_mul_nat_ex (idx := 2567) (rd := .x29) (rs1 := .x28) (rs2 := .x29)
    (by omega) hpcd15 dec_2567 hx28_d15 hx29_d15 (by decide)
  have hx28_d16 : d16.getReg .x28 = BitVec.ofNat 64 20 :=
    (hrd16 .x28 (by decide)).trans hx28_d15
  obtain ⟨d17, rd17, hpcd17, hmd17, hx29_d17, hrd17⟩ := step_mul_nat_ex (idx := 2568) (rd := .x29) (rs1 := .x28) (rs2 := .x29)
    (by omega) hpcd16 dec_2568 hx28_d16 hx29_d16 (by decide)
  have hx7_d17 : d17.getReg .x7 = BitVec.ofNat 64 dlay.dualBBase :=
    (hrd17 .x7 (by decide)).trans ((hrd16 .x7 (by decide)).trans ((hrd15 .x7 (by decide)).trans
      ((hrd14 .x7 (by decide)).trans hx7_d13')))
  obtain ⟨d18, rd18, hpcd18, hmd18, hx7_d18, hrd18⟩ := step_add_nat_ex (idx := 2569) (rd := .x7) (rs1 := .x7) (rs2 := .x29)
    (by omega) hpcd17 dec_2569 hx7_d17 hx29_d17 (by decide)
  have hx7_d18' : d18.getReg .x7 = BitVec.ofNat 64 dlay.dualBtmpBase := by
    rw [hx7_d18]; congr 1
  obtain ⟨d19, rd19, hpcd19, hmd19, hx29_d19, hrd19⟩ := step_li_nat_ex (idx := 2570) (rd := .x29) (rd_nat := 72)
    (by omega) hpcd18 dec_2570 (by decide) (by decide) (by decide)
  have hx28_d19 : d19.getReg .x28 = BitVec.ofNat 64 20 := by
    rw [hrd19 .x28 (by decide), hrd18 .x28 (by decide), hrd17 .x28 (by decide), hrd16 .x28 (by decide)]
    exact hx28_d15
  obtain ⟨d20, rd20, hpcd20, hmd20, hx29_d20, hrd20⟩ := step_mul_nat_ex (idx := 2571) (rd := .x29) (rs1 := .x28) (rs2 := .x29)
    (by omega) hpcd19 dec_2571 hx28_d19 hx29_d19 (by decide)
  have hx7_d20 : d20.getReg .x7 = BitVec.ofNat 64 dlay.dualBtmpBase :=
    (hrd20 .x7 (by decide)).trans ((hrd19 .x7 (by decide)).trans hx7_d18')
  obtain ⟨d21, rd21, hpcd21, hmd21, hx7_d21, hrd21⟩ := step_add_nat_ex (idx := 2572) (rd := .x7) (rs1 := .x7) (rs2 := .x29)
    (by omega) hpcd20 dec_2572 hx7_d20 hx29_d20 (by decide)
  have hx7_d21' : d21.getReg .x7 = BitVec.ofNat 64 dlay.dualDBase := by
    rw [hx7_d21]; congr 1
  have hx5_d21 : d21.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd21 .x5 (by decide)).trans ((hrd20 .x5 (by decide)).trans ((hrd19 .x5 (by decide)).trans
      ((hrd18 .x5 (by decide)).trans ((hrd17 .x5 (by decide)).trans ((hrd16 .x5 (by decide)).trans
        ((hrd15 .x5 (by decide)).trans ((hrd14 .x5 (by decide)).trans ((hrd13 .x5 (by decide)).trans
          ((hrd12 .x5 (by decide)).trans ((hrd11 .x5 (by decide)).trans ((hrd10 .x5 (by decide)).trans
            ((hrd9 .x5).trans hx5_d8))))))))))))
  obtain ⟨d22, rd22, hpcd22, hwd22, hfd22, hrd22⟩ := step_sd_ex (idx := 2573) (addr := dlay.db + 80)
    (by omega) hpcd21 dec_2573
    (by rw [hx5_d21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 10 (by decide)).1 (hdb_word 10 (by decide)).2.1 (hdb_word 10 (by decide)).2.2
  have hx28_d22 : d22.getReg .x28 = BitVec.ofNat 64 20 :=
    (hrd22 .x28).trans ((hrd21 .x28 (by decide)).trans ((hrd20 .x28 (by decide)).trans hx28_d19))
  have hx18_d22 : d22.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) := by
    rw [hrd22 .x18, hrd21 .x18 (by decide), hrd20 .x18 (by decide), hrd19 .x18 (by decide),
        hrd18 .x18 (by decide), hrd17 .x18 (by decide), hrd16 .x18 (by decide),
        hrd15 .x18 (by decide), hrd14 .x18 (by decide), hrd13 .x18 (by decide),
        hrd12 .x18 (by decide)]
    exact hx18_d11
  obtain ⟨d23, rd23, hpcd23, hmd23, hx29_d23, hrd23⟩ := step_mul_nat_ex (idx := 2574) (rd := .x29) (rs1 := .x28) (rs2 := .x18)
    (by omega) hpcd22 dec_2574 hx28_d22 hx18_d22 (by decide)
  have hx29_d23' : d23.getReg .x29 = BitVec.ofNat 64 (DBKZ_K * (8 * FP_L_W)) := by
    rw [hx29_d23]; congr 1
  obtain ⟨d24, rd24, hpcd24, hmd24, hx7_d24, hrd24⟩ := step_add_nat_ex (idx := 2575) (rd := .x7) (rs1 := .x7) (rs2 := .x29)
    (by omega) hpcd23 dec_2575 ((hrd23 .x7 (by decide)).trans ((hrd22 .x7).trans hx7_d21')) hx29_d23' (by decide)
  have hx7_d24' : d24.getReg .x7 = BitVec.ofNat 64 dlay.dualRBase := by
    rw [hx7_d24]; congr 1
  have hx29_d24 : d24.getReg .x29 = BitVec.ofNat 64 (DBKZ_K * (8 * FP_L_W)) :=
    (hrd24 .x29 (by decide)).trans hx29_d23'
  obtain ⟨d25, rd25, hpcd25, hmd25, hx7_d25, hrd25⟩ := step_add_nat_ex (idx := 2576) (rd := .x7) (rs1 := .x7) (rs2 := .x29)
    (by omega) hpcd24 dec_2576 hx7_d24' hx29_d24 (by decide)
  have hx7_d25' : d25.getReg .x7 = BitVec.ofNat 64 dlay.dualMuRowBase := by
    rw [hx7_d25]; congr 1
  have hx29_d25 : d25.getReg .x29 = BitVec.ofNat 64 (DBKZ_K * (8 * FP_L_W)) :=
    (hrd25 .x29 (by decide)).trans hx29_d24
  obtain ⟨d26, rd26, hpcd26, hmd26, hx7_d26, hrd26⟩ := step_add_nat_ex (idx := 2577) (rd := .x7) (rs1 := .x7) (rs2 := .x29)
    (by omega) hpcd25 dec_2577 hx7_d25' hx29_d25 (by decide)
  have hx7_d26' : d26.getReg .x7 = BitVec.ofNat 64 dlay.dualEb := by
    rw [hx7_d26]; congr 1
  have hx5_d26 : d26.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd26 .x5 (by decide)).trans ((hrd25 .x5 (by decide)).trans ((hrd24 .x5 (by decide)).trans
      ((hrd23 .x5 (by decide)).trans ((hrd22 .x5).trans hx5_d21))))
  obtain ⟨d27, rd27, hpcd27, hwd27, hfd27, hrd27⟩ := step_sd_ex (idx := 2578) (addr := dlay.db + 96)
    (by omega) hpcd26 dec_2578
    (by rw [hx5_d26, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 12 (by decide)).1 (hdb_word 12 (by decide)).2.1 (hdb_word 12 (by decide)).2.2
  -- MemExcept s1 d27 on [db+64, db+192)
  have hmem_c10_d27 : MemExcept c10 d27 (fun a => InRange a (dlay.db + 64) (dlay.db + 112)) := by
    let P : Nat → Prop := fun a => InRange a (dlay.db + 64) (dlay.db + 112)
    have hsd : ∀ {s s' : State} {addr : Nat}, (∀ a, a < 2 ^ 64 → a ≠ addr → rdW s' a = rdW s a) →
        dlay.db + 64 ≤ addr → addr < dlay.db + 112 → MemExcept s s' P := by
      intro s s' addr hfd hlo hhi a ha hnot
      simp only [P, InRange] at hnot
      exact hfd a ha (by omega)
    have h01 : MemExcept c10 e1 P := MemExcept.of_mem_eq hme1 P
    have h02 : MemExcept c10 e2 P := h01.trans (MemExcept.of_mem_eq hme2 P)
    have h03 : MemExcept c10 e3 P := h02.trans (MemExcept.of_mem_eq hme3 P)
    have h04 : MemExcept c10 e4 P := h03.trans (MemExcept.of_mem_eq hme4 P)
    have h05 : MemExcept c10 e5 P := h04.trans (MemExcept.of_mem_eq hme5 P)
    have h06 : MemExcept c10 e6 P := h05.trans (MemExcept.of_mem_eq hme6 P)
    have h07 : MemExcept c10 e7 P := h06.trans (hsd hfe7 (by omega) (by omega))
    have h08 : MemExcept c10 d1 P := h07.trans (MemExcept.of_mem_eq hmd1 P)
    have h09 : MemExcept c10 d2 P := h08.trans (hsd hfd2 (by omega) (by omega))
    have h10 : MemExcept c10 d3 P := h09.trans (MemExcept.of_mem_eq hmd3 P)
    have h11 : MemExcept c10 d4 P := h10.trans (hsd hfd4 (by omega) (by omega))
    have h12 : MemExcept c10 d5 P := h11.trans (MemExcept.of_mem_eq hmd5 P)
    have h13 : MemExcept c10 d6 P := h12.trans (MemExcept.of_mem_eq hmd6 P)
    have h14 : MemExcept c10 d7 P := h13.trans (MemExcept.of_mem_eq hmd7 P)
    have h15 : MemExcept c10 d8 P := h14.trans (MemExcept.of_mem_eq hmd8 P)
    have h16 : MemExcept c10 d9 P := h15.trans (hsd hfd9 (by omega) (by omega))
    have h17 : MemExcept c10 d10 P := h16.trans (MemExcept.of_mem_eq hmd10 P)
    have h18 : MemExcept c10 d11 P := h17.trans (MemExcept.of_mem_eq hmd11 P)
    have h19 : MemExcept c10 d12 P := h18.trans (MemExcept.of_mem_eq hmd12 P)
    have h20 : MemExcept c10 d13 P := h19.trans (MemExcept.of_mem_eq hmd13 P)
    have h21 : MemExcept c10 d14 P := h20.trans (MemExcept.of_mem_eq hmd14 P)
    have h22 : MemExcept c10 d15 P := h21.trans (MemExcept.of_mem_eq hmd15 P)
    have h23 : MemExcept c10 d16 P := h22.trans (MemExcept.of_mem_eq hmd16 P)
    have h24 : MemExcept c10 d17 P := h23.trans (MemExcept.of_mem_eq hmd17 P)
    have h25 : MemExcept c10 d18 P := h24.trans (MemExcept.of_mem_eq hmd18 P)
    have h26 : MemExcept c10 d19 P := h25.trans (MemExcept.of_mem_eq hmd19 P)
    have h27 : MemExcept c10 d20 P := h26.trans (MemExcept.of_mem_eq hmd20 P)
    have h28 : MemExcept c10 d21 P := h27.trans (MemExcept.of_mem_eq hmd21 P)
    have h29 : MemExcept c10 d22 P := h28.trans (hsd hfd22 (by omega) (by omega))
    have h30 : MemExcept c10 d23 P := h29.trans (MemExcept.of_mem_eq hmd23 P)
    have h31 : MemExcept c10 d24 P := h30.trans (MemExcept.of_mem_eq hmd24 P)
    have h32 : MemExcept c10 d25 P := h31.trans (MemExcept.of_mem_eq hmd25 P)
    have h33 : MemExcept c10 d26 P := h32.trans (MemExcept.of_mem_eq hmd26 P)
    have h34 : MemExcept c10 d27 P := h33.trans (hsd hfd27 (by omega) (by omega))
    exact h34
  have hmem_s1_d27 : MemExcept s1 d27 (fun a => InRange a (dlay.db + 64) (dlay.db + 192)) :=
    (hmem_c10.mono fun a ha => by unfold InRange at ha ⊢; omega).trans
      (hmem_c10_d27.mono fun a ha => by unfold InRange at ha ⊢; omega)
  have hpres_c10_d27 : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 →
      d27.getReg r = c10.getReg r := by
    intro r h6 h7 h28 h29
    have hA : d27.getReg r = d10.getReg r := by
      rw [hrd27 r, hrd26 r h7, hrd25 r h7, hrd24 r h7, hrd23 r h29, hrd22 r,
          hrd21 r h7, hrd20 r h29, hrd19 r h29, hrd18 r h7, hrd17 r h29, hrd16 r h29,
          hrd15 r h29, hrd14 r h28, hrd13 r h7, hrd12 r h28, hrd11 r h28]
    have hB : d10.getReg r = e7.getReg r := by
      rw [hrd10 r h7, hrd9 r, hrd8 r h7, hrd7 r h29, hrd6 r h29, hrd5 r h28,
          hrd4 r, hrd3 r h7, hrd2 r, hrd1 r h7]
    have hC : e7.getReg r = c10.getReg r := by
      rw [hre7 r, hre6 r h7, hre5 r h7, hre4 r h7, hre3 r h7, hre2 r h6, hre1 r h6]
    exact hA.trans (hB.trans hC)
  have hregs_d27 : FPRegs dlay.toFPLayout d27 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hpres_c10_d27 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2) hregs_c10
  have hchain64 : rdW d27 (dlay.db + 64) = rdW d2 (dlay.db + 64) := by
    rw [hfd27 (dlay.db + 64) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd26 (dlay.db + 64), rdW_of_mem_eq hmd25 (dlay.db + 64), rdW_of_mem_eq hmd24 (dlay.db + 64), rdW_of_mem_eq hmd23 (dlay.db + 64), hfd22 (dlay.db + 64) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd21 (dlay.db + 64), rdW_of_mem_eq hmd20 (dlay.db + 64), rdW_of_mem_eq hmd19 (dlay.db + 64), rdW_of_mem_eq hmd18 (dlay.db + 64), rdW_of_mem_eq hmd17 (dlay.db + 64), rdW_of_mem_eq hmd16 (dlay.db + 64), rdW_of_mem_eq hmd15 (dlay.db + 64), rdW_of_mem_eq hmd14 (dlay.db + 64), rdW_of_mem_eq hmd13 (dlay.db + 64), rdW_of_mem_eq hmd12 (dlay.db + 64), rdW_of_mem_eq hmd11 (dlay.db + 64), rdW_of_mem_eq hmd10 (dlay.db + 64), hfd9 (dlay.db + 64) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd8 (dlay.db + 64), rdW_of_mem_eq hmd7 (dlay.db + 64), rdW_of_mem_eq hmd6 (dlay.db + 64), rdW_of_mem_eq hmd5 (dlay.db + 64), hfd4 (dlay.db + 64) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd3 (dlay.db + 64)]
  have hchain72 : rdW d27 (dlay.db + 72) = rdW d9 (dlay.db + 72) := by
    rw [hfd27 (dlay.db + 72) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd26 (dlay.db + 72), rdW_of_mem_eq hmd25 (dlay.db + 72), rdW_of_mem_eq hmd24 (dlay.db + 72), rdW_of_mem_eq hmd23 (dlay.db + 72), hfd22 (dlay.db + 72) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd21 (dlay.db + 72), rdW_of_mem_eq hmd20 (dlay.db + 72), rdW_of_mem_eq hmd19 (dlay.db + 72), rdW_of_mem_eq hmd18 (dlay.db + 72), rdW_of_mem_eq hmd17 (dlay.db + 72), rdW_of_mem_eq hmd16 (dlay.db + 72), rdW_of_mem_eq hmd15 (dlay.db + 72), rdW_of_mem_eq hmd14 (dlay.db + 72), rdW_of_mem_eq hmd13 (dlay.db + 72), rdW_of_mem_eq hmd12 (dlay.db + 72), rdW_of_mem_eq hmd11 (dlay.db + 72), rdW_of_mem_eq hmd10 (dlay.db + 72)]
  have hchain80 : rdW d27 (dlay.db + 80) = rdW d22 (dlay.db + 80) := by
    rw [hfd27 (dlay.db + 80) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd26 (dlay.db + 80), rdW_of_mem_eq hmd25 (dlay.db + 80), rdW_of_mem_eq hmd24 (dlay.db + 80), rdW_of_mem_eq hmd23 (dlay.db + 80)]
  have hchain88 : rdW d27 (dlay.db + 88) = rdW d4 (dlay.db + 88) := by
    rw [hfd27 (dlay.db + 88) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd26 (dlay.db + 88), rdW_of_mem_eq hmd25 (dlay.db + 88), rdW_of_mem_eq hmd24 (dlay.db + 88), rdW_of_mem_eq hmd23 (dlay.db + 88), hfd22 (dlay.db + 88) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd21 (dlay.db + 88), rdW_of_mem_eq hmd20 (dlay.db + 88), rdW_of_mem_eq hmd19 (dlay.db + 88), rdW_of_mem_eq hmd18 (dlay.db + 88), rdW_of_mem_eq hmd17 (dlay.db + 88), rdW_of_mem_eq hmd16 (dlay.db + 88), rdW_of_mem_eq hmd15 (dlay.db + 88), rdW_of_mem_eq hmd14 (dlay.db + 88), rdW_of_mem_eq hmd13 (dlay.db + 88), rdW_of_mem_eq hmd12 (dlay.db + 88), rdW_of_mem_eq hmd11 (dlay.db + 88), rdW_of_mem_eq hmd10 (dlay.db + 88), hfd9 (dlay.db + 88) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd8 (dlay.db + 88), rdW_of_mem_eq hmd7 (dlay.db + 88), rdW_of_mem_eq hmd6 (dlay.db + 88), rdW_of_mem_eq hmd5 (dlay.db + 88)]
  have hchain104 : rdW d27 (dlay.db + 104) = rdW e7 (dlay.db + 104) := by
    rw [hfd27 (dlay.db + 104) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd26 (dlay.db + 104), rdW_of_mem_eq hmd25 (dlay.db + 104), rdW_of_mem_eq hmd24 (dlay.db + 104), rdW_of_mem_eq hmd23 (dlay.db + 104), hfd22 (dlay.db + 104) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd21 (dlay.db + 104), rdW_of_mem_eq hmd20 (dlay.db + 104), rdW_of_mem_eq hmd19 (dlay.db + 104), rdW_of_mem_eq hmd18 (dlay.db + 104), rdW_of_mem_eq hmd17 (dlay.db + 104), rdW_of_mem_eq hmd16 (dlay.db + 104), rdW_of_mem_eq hmd15 (dlay.db + 104), rdW_of_mem_eq hmd14 (dlay.db + 104), rdW_of_mem_eq hmd13 (dlay.db + 104), rdW_of_mem_eq hmd12 (dlay.db + 104), rdW_of_mem_eq hmd11 (dlay.db + 104), rdW_of_mem_eq hmd10 (dlay.db + 104), hfd9 (dlay.db + 104) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd8 (dlay.db + 104), rdW_of_mem_eq hmd7 (dlay.db + 104), rdW_of_mem_eq hmd6 (dlay.db + 104), rdW_of_mem_eq hmd5 (dlay.db + 104), hfd4 (dlay.db + 104) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd3 (dlay.db + 104), hfd2 (dlay.db + 104) (by have := dlay.db_lt_pow64; omega) (by omega), rdW_of_mem_eq hmd1 (dlay.db + 104)]
  have hval64 : rdW d27 (dlay.db + 64) = BitVec.ofNat 64 dlay.uBase := by
    rw [hchain64, hwd2, hx7_d1']
  have hval72 : rdW d27 (dlay.db + 72) = BitVec.ofNat 64 dlay.dualSb := by
    rw [hchain72, hwd9, hx7_d8']
  have hval80 : rdW d27 (dlay.db + 80) = BitVec.ofNat 64 dlay.dualDBase := by
    rw [hchain80, hwd22, hx7_d21']
  have hval88 : rdW d27 (dlay.db + 88) = BitVec.ofNat 64 dlay.dualMuBase := by
    rw [hchain88, hwd4, hx7_d3']
  have hval96 : rdW d27 (dlay.db + 96) = BitVec.ofNat 64 dlay.dualEb := by
    rw [hwd27, hx7_d26']
  have hval104 : rdW d27 (dlay.db + 104) = BitVec.ofNat 64 dlay.eb := by
    rw [hchain104, hwe7']
  have hptrs_d27 : DBKZPtrs dlay d27 := {
    hpu := hval64
    hpdsb := hval72
    hpdd := hval80
    hpdmu := hval88
    hpdeb := hval96
    hpeb0 := hval104
    hs0 := by
        rw [hmem_c10_d27 _ (by omega) (by unfold InRange; omega), hfc10 _ (by omega) (by omega),
            hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega), hfc7 _ (by omega) (by omega),
            hfc6 _ (by omega) (by omega), hfc5 _ (by omega) (by omega), hfc4 _ (by omega) (by omega),
            hfc3 _ (by omega) (by omega), hfc2 _ (by omega) (by omega), hwc1, hregs_c0.hx8]
    hs3 := by
        rw [hmem_c10_d27 _ (by omega) (by unfold InRange; omega), hfc10 _ (by omega) (by omega),
            hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega), hfc7 _ (by omega) (by omega),
            hfc6 _ (by omega) (by omega), hfc5 _ (by omega) (by omega), hfc4 _ (by omega) (by omega),
            hfc3 _ (by omega) (by omega), hwc2, hrc1 .x19, hregs_c0.hx19]
    hs4 := by
        rw [hmem_c10_d27 _ (by omega) (by unfold InRange; omega), hfc10 _ (by omega) (by omega),
            hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega), hfc7 _ (by omega) (by omega),
            hfc6 _ (by omega) (by omega), hfc5 _ (by omega) (by omega), hfc4 _ (by omega) (by omega),
            hwc3, hrc2 .x20, hrc1 .x20, hregs_c0.hx20]
    hs5 := by
        rw [hmem_c10_d27 _ (by omega) (by unfold InRange; omega), hfc10 _ (by omega) (by omega),
            hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega), hfc7 _ (by omega) (by omega),
            hfc6 _ (by omega) (by omega), hfc5 _ (by omega) (by omega), hwc4, hrc3 .x21, hrc2 .x21,
            hrc1 .x21, hregs_c0.hx21]
    hs6 := by
        rw [hmem_c10_d27 _ (by omega) (by unfold InRange; omega), hfc10 _ (by omega) (by omega),
            hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega), hfc7 _ (by omega) (by omega),
            hfc6 _ (by omega) (by omega), hwc5, hrc4 .x22, hrc3 .x22, hrc2 .x22, hrc1 .x22, hregs_c0.hx22]
    hs7 := by
        rw [hmem_c10_d27 _ (by omega) (by unfold InRange; omega), hfc10 _ (by omega) (by omega),
            hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega), hfc7 _ (by omega) (by omega),
            hwc6, hrc5 .x23, hrc4 .x23, hrc3 .x23, hrc2 .x23, hrc1 .x23, hregs_c0.hx23]
    hs8 := by
        rw [hmem_c10_d27 _ (by omega) (by unfold InRange; omega), hfc10 _ (by omega) (by omega),
            hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega), hwc7, hrc6 .x24, hrc5 .x24,
            hrc4 .x24, hrc3 .x24, hrc2 .x24, hrc1 .x24, hregs_c0.hx24]
    hs9 := by
        rw [hmem_c10_d27 _ (by omega) (by unfold InRange; omega), hfc10 _ (by omega) (by omega),
            hfc9 _ (by omega) (by omega), hwc8, hrc7 .x25, hrc6 .x25, hrc5 .x25, hrc4 .x25,
            hrc3 .x25, hrc2 .x25, hrc1 .x25, hregs_c0.hx25]
    hs10 := by
        rw [hmem_c10_d27 _ (by omega) (by unfold InRange; omega), hfc10 _ (by omega) (by omega),
            hwc9, hrc8 .x26, hrc7 .x26, hrc6 .x26, hrc5 .x26, hrc4 .x26, hrc3 .x26, hrc2 .x26,
            hrc1 .x26, hregs_c0.hx26]
    hs11 := by
        rw [hmem_c10_d27 _ (by omega) (by unfold InRange; omega), hwc10, hrc9 .x27, hrc8 .x27,
            hrc7 .x27, hrc6 .x27, hrc5 .x27, hrc4 .x27, hrc3 .x27, hrc2 .x27, hrc1 .x27, hregs_c0.hx27]
    }
  -- 2579..2586: bi_set_i64(dualSlot 20, 1, FP_L_W) -> ret 2587
  have hdb9_rd := dlay.dbHdr_ok.toRead.word (show 9 < 24 by decide)
  obtain ⟨u1, ru1, hpcu1, hmu1, hx10_u1, hru1⟩ := step_ld_ex (idx := 2579) (addr := dlay.db + 72)
    (by omega) hpcd27 dec_2579
    (by rw [hrd27 .x5, hx5_d26, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hdb9_rd.1 hdb9_rd.2.1 hdb9_rd.2.2 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx10_u2, hru2⟩ := step_addi_nat_ex (idx := 2580) (rd := .x10) (off := 256)
    (by omega) hpcu1 dec_2580 (hx10_u1.trans hptrs_d27.hpdsb) (by decide) rfl (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx28_u3, hru3⟩ := step_li_nat_ex (idx := 2581) (rd := .x28) (rd_nat := 20)
    (by omega) hpcu2 dec_2581 (by decide) rfl (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx28_u4, hru4⟩ := step_mul_nat_ex (idx := 2582) (rd := .x28)
    (by omega) hpcu3 dec_2582 hx28_u3
    ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hregs_d27.hx18))) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx10_u5, hru5⟩ := step_add_nat_ex (idx := 2583) (rd := .x10)
    (by omega) hpcu4 dec_2583
    ((hru4 .x10 (by decide)).trans ((hru3 .x10 (by decide)).trans hx10_u2)) hx28_u4 (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx11_u6, hru6⟩ := step_li_nat_ex (idx := 2584) (rd := .x11) (rd_nat := 1)
    (by omega) hpcu5 dec_2584 (by decide) rfl (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_addi_nat_ex (idx := 2585) (rd := .x12) (off := 0)
    (by omega) hpcu6 dec_2585
    ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans
      ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans hregs_d27.hx9))))))
    (by decide) rfl (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx1_u8, hru8⟩ := step_jal_ex (idx := 2586) (target := lbl_bi_set_i64)
    (by omega) hpcu7 dec_2586
    (pc_jal_bwd (idx := 2586) (off := 2087244) (target := 109) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64]))
    (by decide)
  have hmu8_d27 : u8.mem = d27.mem :=
    hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))
  have hregs_u8 : FPRegs dlay.toFPLayout u8 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hru8 r hne.2.2.2.2).trans ((hru7 r hne.2.2.1).trans ((hru6 r hne.2.1).trans
      ((hru5 r hne.1).trans ((hru4 r hne.2.2.2.1).trans ((hru3 r hne.2.2.2.1).trans
        ((hru2 r hne.1).trans (hru1 r hne.1)))))))) hregs_d27
  obtain ⟨u9, ru9, hpcu9, hreg_u9, hmem_u9, hval_u9⟩ := run_bi_set_i64 (regions := regions) (s := u8)
    (dst := dlay.dualSlot 20) (L := FP_L_W) (ret := 2587) (val := BitVec.ofNat 64 1)
    hdslot20_ok hW_pos hW_lt60 (by omega) hpcu8 hx1_u8
    (by rw [(hru8 .x10 (by decide)).trans ((hru7 .x10 (by decide)).trans ((hru6 .x10 (by decide)).trans hx10_u5))]; rfl)
    ((hru8 .x11 (by decide)).trans ((hru7 .x11 (by decide)).trans hx11_u6))
    (by rw [(hru8 .x12 (by decide)).trans hx12_u7, Nat.add_zero])
  have hregs_u9 : FPRegs dlay.toFPLayout u9 :=
    FPRegs.of_sregs (fun r hr => hreg_u9 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_u8
  -- 2587: SD x0, 64(x21) -> 2588 = lbl_db_in_i
  obtain ⟨sf, rsf, hpcsf, hwr_sf, hfr_sf, hrsf⟩ := step_sd_ex (idx := 2587) (addr := dlay.sb + 64)
    (by omega) hpcu9 dec_2587
    (by rw [hregs_u9.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  have hregs_sf : FPRegs dlay.toFPLayout sf := FPRegs.of_sregs (fun r _ => hrsf r) hregs_u9
  have hord : dlay.sb + 128 ≤ dlay.slot 20 ∧ dlay.slot 20 + 8 * FP_L_W ≤ dlay.db ∧
      dlay.db + 192 ≤ dlay.dualSlot 20 ∧ dlay.dualSlot 20 + 8 * FP_L_W ≤ dlay.dbkzEnd := by
    have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq; have h3 := dlay.dualEb_eq; have h4 := dlay.dbkzEnd_eq
    have h5 : 32 + 21 * FP_L_W ≤ dbkzDualNonMuWords := by unfold dbkzDualNonMuWords; omega
    simp only [DBKZLayout.db, DBKZLayout.dualSlot, DBKZLayout.dualTb, DBKZLayout.dualSb,
      DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase, DBKZLayout.dualEb, DBKZLayout.uBase,
      dbkzDualNonMuWords, EnumLayout.eb, FPLayout.slot, FPLayout.tb] at h1 h2 h3 h4 ⊢
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hmem_u9_ex : MemExcept u8 u9 (fun a => a = dlay.sb + 64 ∨ InRange a (dlay.dualSlot 20) (dlay.dualSlot 20 + 8 * FP_L_W)) :=
    fun a ha hnot => hmem_u9 a ha (by unfold InRange at hnot; omega)
  have hmem_d27_sf : MemExcept d27 sf (fun a => a = dlay.sb + 64 ∨ InRange a (dlay.dualSlot 20) (dlay.dualSlot 20 + 8 * FP_L_W)) :=
    ((MemExcept.of_mem_eq hmu8_d27 _).trans hmem_u9_ex).trans
      (fun a ha hnot => hfr_sf a ha (fun heq => hnot (Or.inl heq)))
  have hmem_all : MemExcept s1 sf (fun a => InRange a dlay.sb dlay.dbkzEnd) :=
    (hmem_s1_d27.mono fun a ha => by unfold InRange at ha ⊢; omega).trans
      (hmem_d27_sf.mono fun a ha => by unfold InRange at ha ⊢; rcases ha with rfl | ha <;> omega)
  have hdb_pres : ∀ off, 64 ≤ off → off < 192 → rdW sf (dlay.db + off) = rdW d27 (dlay.db + off) := fun off h1 h2 =>
    hmem_d27_sf _ (by omega) (by unfold InRange; omega)
  have hio_pres : ∀ off, 96 ≤ off → off < 128 → rdW sf (dlay.sb + off) = rdW s1 (dlay.sb + off) := fun off h1 h2 => by
    rw [hmem_d27_sf _ (by omega) (by unfold InRange; omega), hmem_s1_d27 _ (by omega) (by unfold InRange; omega)]
  have hst_sf : DBKZStatic dlay sf := {
    hptrs := {
      hpu := (hdb_pres 64 (by omega) (by omega)).trans hptrs_d27.hpu
      hpdsb := (hdb_pres 72 (by omega) (by omega)).trans hptrs_d27.hpdsb
      hpdd := (hdb_pres 80 (by omega) (by omega)).trans hptrs_d27.hpdd
      hpdmu := (hdb_pres 88 (by omega) (by omega)).trans hptrs_d27.hpdmu
      hpdeb := (hdb_pres 96 (by omega) (by omega)).trans hptrs_d27.hpdeb
      hpeb0 := (hdb_pres 104 (by omega) (by omega)).trans hptrs_d27.hpeb0
      hs0 := (hdb_pres 112 (by omega) (by omega)).trans hptrs_d27.hs0
      hs3 := (hdb_pres 120 (by omega) (by omega)).trans hptrs_d27.hs3
      hs4 := (hdb_pres 128 (by omega) (by omega)).trans hptrs_d27.hs4
      hs5 := (hdb_pres 136 (by omega) (by omega)).trans hptrs_d27.hs5
      hs6 := (hdb_pres 144 (by omega) (by omega)).trans hptrs_d27.hs6
      hs7 := (hdb_pres 152 (by omega) (by omega)).trans hptrs_d27.hs7
      hs8 := (hdb_pres 160 (by omega) (by omega)).trans hptrs_d27.hs8
      hs9 := (hdb_pres 168 (by omega) (by omega)).trans hptrs_d27.hs9
      hs10 := (hdb_pres 176 (by omega) (by omega)).trans hptrs_d27.hs10
      hs11 := (hdb_pres 184 (by omega) (by omega)).trans hptrs_d27.hs11
    }
    hinL := (hio_pres 96 (by omega) (by omega)).trans h96
    houtL := (hio_pres 104 (by omega) (by omega)).trans h104
    hinB := (hio_pres 112 (by omega) (by omega)).trans h112
    houtB := (hio_pres 120 (by omega) (by omega)).trans h120
    htone := (getS_congr fun i hi => by
      have hlt64 : dlay.slot 20 + 8 * i < 2 ^ 64 := by
        have := dlay.dbkzEnd_lt_pow64; omega
      rw [hmem_d27_sf _ hlt64 (by unfold InRange; omega), hmem_s1_d27 _ hlt64 (by unfold InRange; omega)]).trans htone
    hdtone := by
      have h0 : (BitVec.ofNat 64 1).toInt = 1 := by decide
      have h1 : getS u9 (dlay.dualSlot 20) FP_L_W = 1 := by simpa [h0] using hval_u9
      exact (getS_congr fun i hi => hfr_sf _ (by have := dlay.dbkzEnd_lt_pow64; omega) (by omega)).trans h1
  }
  have r_c10 : GuardedRunsLe regions s1 c10 24 24 :=
    (((((((((((rc0.thenDo (GuardedRunsLe.of_exact rc1)).thenDo (GuardedRunsLe.of_exact rc2)).thenDo
      (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo
      (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo
      (GuardedRunsLe.of_exact rc7)).thenDo (GuardedRunsLe.of_exact rc8)).thenDo
      (GuardedRunsLe.of_exact rc9)).thenDo (GuardedRunsLe.of_exact rc10))).mono (by omega) (by omega)
  have r_e7 : GuardedRunsLe regions c10 e7 10 10 :=
    (((((((GuardedRunsLe.of_exact re1).thenDo (GuardedRunsLe.of_exact re2)).thenDo
      (GuardedRunsLe.of_exact re3)).thenDo (GuardedRunsLe.of_exact re4)).thenDo
      (GuardedRunsLe.of_exact re5)).thenDo (GuardedRunsLe.of_exact re6)).thenDo
      (GuardedRunsLe.of_exact re7)).mono (by omega) (by omega)
  have r_d16 : GuardedRunsLe regions e7 d16 24 24 :=
    ((((((((((((((((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo
      (GuardedRunsLe.of_exact rd3)).thenDo (GuardedRunsLe.of_exact rd4)).thenDo
      (GuardedRunsLe.of_exact rd5)).thenDo (GuardedRunsLe.of_exact rd6)).thenDo
      (GuardedRunsLe.of_exact rd7)).thenDo (GuardedRunsLe.of_exact rd8)).thenDo
      (GuardedRunsLe.of_exact rd9)).thenDo (GuardedRunsLe.of_exact rd10)).thenDo
      (GuardedRunsLe.of_exact rd11)).thenDo (GuardedRunsLe.of_exact rd12)).thenDo
      (GuardedRunsLe.of_exact rd13)).thenDo (GuardedRunsLe.of_exact rd14)).thenDo
      (GuardedRunsLe.of_exact rd15)).thenDo (GuardedRunsLe.of_exact rd16)).mono (by omega) (by omega)
  have r_d27 : GuardedRunsLe regions d16 d27 14 14 :=
    (((((((((((GuardedRunsLe.of_exact rd17).thenDo (GuardedRunsLe.of_exact rd18)).thenDo
      (GuardedRunsLe.of_exact rd19)).thenDo (GuardedRunsLe.of_exact rd20)).thenDo
      (GuardedRunsLe.of_exact rd21)).thenDo (GuardedRunsLe.of_exact rd22)).thenDo
      (GuardedRunsLe.of_exact rd23)).thenDo (GuardedRunsLe.of_exact rd24)).thenDo
      (GuardedRunsLe.of_exact rd25)).thenDo (GuardedRunsLe.of_exact rd26)).thenDo
      (GuardedRunsLe.of_exact rd27)).mono (by omega) (by omega)
  have r_u8 : GuardedRunsLe regions d27 u8 10 10 :=
    ((((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo
      (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo
      (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo
      (GuardedRunsLe.of_exact ru7)).thenDo (GuardedRunsLe.of_exact ru8)).mono (by omega) (by omega)
  exact ⟨sf, ((((((r_c10.thenDo r_e7).thenDo r_d16).thenDo r_d27).thenDo r_u8).thenDo ru9).thenDo
      (GuardedRunsLe.of_exact rsf)).mono (by omega) (by omega),
    hpcsf, hregs_sf, hmem_all, hst_sf, by rw [hwr_sf, getReg_x0]⟩

-- =====================================================================
-- 4. Input Transpose Loops `db_in_c` (`2591..2613`) & `db_in_i` (`2588..2617`)
-- =====================================================================

private theorem db_in_c_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hLB_lt : 8 * FP_L_B < 2048) {i : Nat} (hi : i < k) :
    ∀ (rem c : Nat) (s : State) (hcr : c + rem = k),
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_in_c) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (dlay.sb + 96) = BitVec.ofNat 64 inL →
      rdW s (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase →
      rdW s (dlay.sb + 72) = BitVec.ofNat 64 c →
      (∀ r u (hr : r < k) (hu : u < k),
        getS s (dlay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ t (ht : t < c), getS s (dlay.bAddr i t) FP_L_B = B0 ⟨i, hi⟩ ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (30 + (7 + 9 * max inL FP_L_B)) + 2) (rem * (30 + (7 + 9 * max inL FP_L_B)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_in_inext) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (fun a => a = dlay.sb + 72 ∨
          InRange a (dlay.bAddr i 0) (dlay.bBase + (i + 1) * dlay.bStride)) ∧
        (∀ t (ht : t < k), getS sf (dlay.bAddr i t) FP_L_B = B0 ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := dlay.sb_lt_pow64
  have hhdr := dlay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hs96r := hhdr.toRead.word (show 12 < 32 by decide)
  have hs112r := hhdr.toRead.word (show 14 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; have := p.hN_lt; omega
  have hLB_lt60 : FP_L_B < 2 ^ 60 := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega
  have hinL_lt60 : inL < 2 ^ 60 := by have := dlay.hinLB; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hcr hpc hregs _ _ _ h72 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (idx := 2591) (addr := dlay.sb + 72)
      (by omega) hpc dec_2591
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (idx := 2592) (target := 2614)
      (by omega) hpc1 dec_2592
      (Or.inl ⟨by rw [hx6_1, h72, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 2592) (off := 88) (target := 2614) (by decide) (by omega)⟩)
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      fun t ht => by rw [getS_of_mem_eq (hm2.trans hm1) _ _]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hcr hpc hregs h64 h96 h112 h72 hin_mem hdone
    have hck : c < k := by omega
    have hidx_lt : c * k + i + 1 ≤ k * k := by
      have h1 : c * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hck
      omega
    have hsrc_off : (c * k + i) * inL + inL ≤ k * k * inL := by
      have := Nat.mul_le_mul_right inL hidx_lt; rw [Nat.add_mul, one_mul] at this; exact this
    have hsrc_ok : BufOk regions (dlay.inBase + 8 + 8 * ((c * k + i) * inL)) inL false :=
      dlay.hin_ok.sub (off := (c * k + i) * inL) (n := inL) hsrc_off
    have hdst_ok := dlay.bAddr_ok hi hck
    have hsrc_lt_dst : dlay.inBase + 8 + 8 * ((c * k + i) * inL) + 8 * inL ≤ dlay.bAddr i c := by
      have := dlay.hin_sb; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (idx := 2591) (addr := dlay.sb + 72)
      (by omega) hpc dec_2591
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have hx6_1' : s1.getReg .x6 = BitVec.ofNat 64 c := hx6_1.trans h72
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (idx := 2592) (target := 2593)
      (by omega) hpc1 dec_2592
      (Or.inr ⟨by rw [hx6_1', (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_true_of_lt hck hk_lt63], rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_ld_ex (idx := 2593) (addr := dlay.sb + 64)
      (by omega) hpc2 dec_2593
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_3' : s3.getReg .x5 = BitVec.ofNat 64 i := hx5_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1)]; exact h64)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (idx := 2594) (rd := .x7)
      (by omega) hpc3 dec_2594 hx5_3'
      ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_li_nat_ex (idx := 2595) (rd := .x28) (rd_nat := 8 * FP_L_B)
      (by omega) hpc4 dec_2595 (by decide) (by unfold FP_L_B; decide) hLB_lt
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 c :=
      (hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6).trans hx6_1')))
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_mul_nat_ex (idx := 2596) (rd := .x28)
      (by omega) hpc5 dec_2596 hx6_5 hx28_5 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (idx := 2597) (rd := .x10)
      (by omega) hpc6 dec_2597
      ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19))))))
      ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans hx7_4)) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_add_nat_ex (idx := 2598) (rd := .x10)
      (by omega) hpc7 dec_2598 hx10_7 ((hr7 .x28 (by decide)).trans hx28_6) (by decide)
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.2.1).trans ((hr6 r hne.2.2.2.2).trans
        ((hr5 r hne.2.2.2.2).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.1).trans ((hr2 r).trans (hr1 r hne.2.1)))))))) hregs
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_mul_nat_ex (idx := 2599) (rd := .x29)
      (by omega) hpc8 dec_2599
      ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_5))) hregs8.hx8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_add_nat_ex (idx := 2600) (rd := .x29)
      (by omega) hpc9 dec_2600 hx29_9
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3')))))) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx30_11, hr11⟩ := step_ld_ex (idx := 2601) (addr := dlay.sb + 96)
      (by omega) hpc10 dec_2601
      (by rw [(hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans hregs8.hx21),
              show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      hs96r.1 hs96r.2.1 hs96r.2.2 (by decide)
    have hx30_11' : s11.getReg .x30 = BitVec.ofNat 64 inL := hx30_11.trans (by rw [rdW_of_mem_eq (hm10.trans (hm9.trans hm8_s))]; exact h96)
    obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_mul_nat_ex (idx := 2602) (rd := .x29)
      (by omega) hpc11 dec_2602 ((hr11 .x29 (by decide)).trans hx29_10) hx30_11' (by decide)
    have hprod_lt : (c * k + i) * inL < 2 ^ 61 := by
      have := dlay.hin_ok.lt_pow64; omega
    obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_slli3_nat_ex (idx := 2603) (rd := .x29)
      (by omega) hpc12 dec_2603 hx29_12 hprod_lt (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx31_14, hr14⟩ := step_ld_ex (idx := 2604) (addr := dlay.sb + 112)
      (by omega) hpc13 dec_2604
      (by rw [(hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans hregs8.hx21)))),
              show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
      hs112r.1 hs112r.2.1 hs112r.2.2 (by decide)
    have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8_s))))
    have hx31_14' : s14.getReg .x31 = BitVec.ofNat 64 dlay.inBase := hx31_14.trans (by rw [rdW_of_mem_eq hm13_s]; exact h112)
    obtain ⟨s15, r15, hpc15, hm15, hx31_15, hr15⟩ := step_addi_nat_ex (idx := 2605) (rd := .x31) (off := 8)
      (by omega) hpc14 dec_2605 hx31_14' (by decide) rfl (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_add_nat_ex (idx := 2606) (rd := .x11)
      (by omega) hpc15 dec_2606 hx31_15 ((hr15 .x29 (by decide)).trans ((hr14 .x29 (by decide)).trans hx29_13)) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := step_addi_nat_ex (idx := 2607) (rd := .x12) (off := 0)
      (by omega) hpc16 dec_2607
      ((hr16 .x30 (by decide)).trans ((hr15 .x30 (by decide)).trans ((hr14 .x30 (by decide)).trans ((hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans hx30_11')))))
      (by decide) rfl (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx13_18, hr18⟩ := step_li_nat_ex (idx := 2608) (rd := .x13) (rd_nat := FP_L_B)
      (by omega) hpc17 dec_2608 (by decide) (by unfold FP_L_B; decide) (by omega)
    obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (idx := 2609) (target := lbl_bi_sext)
      (by omega) hpc18 dec_2609
      (pc_jal_bwd (idx := 2609) (off := 2089808) (target := 773) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext]))
      (by decide)
    have hm19_s : s19.mem = s.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13_s)))))
    have hregs19 : FPRegs dlay.toFPLayout s19 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr19 r hne.2.2.2.2.2.2).trans ((hr18 r hne.2.2.2.2.2.1).trans ((hr17 r hne.2.2.2.2.1).trans
        ((hr16 r hne.2.2.2.1).trans ((hr15 r hne.2.2.1).trans ((hr14 r hne.2.2.1).trans
          ((hr13 r hne.1).trans ((hr12 r hne.1).trans ((hr11 r hne.2.1).trans ((hr10 r hne.1).trans (hr9 r hne.1))))))))))) hregs8
    have hx10_19 : s19.getReg .x10 = BitVec.ofNat 64 (dlay.bAddr i c) := by
      have h := (hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans
        ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans
          ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans
            ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))))))))))
      rw [h]; rfl
    obtain ⟨s20, r20, hpc20, hreg20, hmem20, _, hsext_le, _⟩ := run_bi_sext (regions := regions) (s := s19)
      (dst := dlay.bAddr i c) (src := dlay.inBase + 8 + 8 * ((c * k + i) * inL)) (Ls := inL) (Ld := FP_L_B) (ret := 2610)
      hdst_ok hsrc_ok (Or.inr (Or.inr hsrc_lt_dst)) dlay.hinL1 p.hLB_pos hinL_lt60 hLB_lt60 (by omega) hpc19 hx1_19
      hx10_19 ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans hx11_16)))
      (by rw [(hr19 .x12 (by decide)).trans ((hr18 .x12 (by decide)).trans hx12_17), Nat.add_zero])
      ((hr19 .x13 (by decide)).trans hx13_18)
    have hregs20 : FPRegs dlay.toFPLayout s20 :=
      FPRegs.of_sregs (fun r hr => hreg20 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs19
    -- 2610..2613: c := c + 1; J db_in_c
    obtain ⟨s21, r21, hpc21, hm21, hx6_21, hr21⟩ := step_ld_ex (idx := 2610) (addr := dlay.sb + 72)
      (by omega) hpc20 dec_2610
      (by rw [hregs20.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_20 : rdW s20 (dlay.sb + 72) = BitVec.ofNat 64 c := by
      rw [hmem20 _ (by omega) (Or.inl (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)),
          rdW_of_mem_eq hm19_s, h72]
    obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_addi_nat_ex (idx := 2611) (rd := .x6) (off := 1)
      (by omega) hpc21 dec_2611 (hx6_21.trans h72_20) (by decide) rfl (by decide)
    obtain ⟨s23, r23, hpc23, hwr23, hfr23, hr23⟩ := step_sd_ex (idx := 2612) (addr := dlay.sb + 72)
      (by omega) hpc22 dec_2612
      (by rw [(hr22 .x21 (by decide)).trans ((hr21 .x21 (by decide)).trans hregs20.hx21),
              show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    obtain ⟨s24, r24, hpc24, hm24, hr24⟩ := step_j_ex (idx := 2613) (target := lbl_db_in_c)
      (by omega) hpc23 dec_2613
      (pc_jal_bwd (idx := 2613) (off := 2097064) (target := 2591) (by decide) (by decide) (by omega) (by simp))
    have hregs24 : FPRegs dlay.toFPLayout s24 := FPRegs.of_sregs (fun r hr => by
      have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr24 r).trans ((hr23 r).trans ((hr22 r hne6).trans (hr21 r hne6)))) hregs20
    have hbc_end : dlay.bAddr i c + 8 * FP_L_B ≤ dlay.bBase + (i + 1) * dlay.bStride := by
      have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hck
      have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
      rw [Nat.add_mul, one_mul] at h1 ⊢
      simp only [FPLayout.bAddr]; omega
    have hmem20_ex : MemExcept s19 s20 (fun a => a = dlay.sb + 72 ∨
        InRange a (dlay.bAddr i 0) (dlay.bBase + (i + 1) * dlay.bStride)) := fun a ha hnot =>
      hmem20 a ha (by
        unfold InRange at hnot; simp only [FPLayout.bAddr] at hnot hbc_end ⊢; omega)
    have hmem_s_24 : MemExcept s s24 (fun a => a = dlay.sb + 72 ∨
        InRange a (dlay.bAddr i 0) (dlay.bBase + (i + 1) * dlay.bStride)) :=
      (((MemExcept.of_mem_eq hm19_s _).trans hmem20_ex).trans
        ((MemExcept.of_mem_eq (hm22.trans hm21) _).trans
          (fun a ha hnot => hfr23 a ha (fun heq => hnot (Or.inl heq))))).trans (MemExcept.of_mem_eq hm24 _)
    have hdone24 : ∀ t (ht : t < c + 1), getS s24 (dlay.bAddr i t) FP_L_B = B0 ⟨i, hi⟩ ⟨t, by omega⟩ := fun t ht => by
      by_cases htc : t = c
      · have hv : getS s20 (dlay.bAddr i c) FP_L_B = B0 ⟨i, hi⟩ ⟨c, hck⟩ := by
          rw [hsext_le dlay.hinLB, getS_of_mem_eq hm19_s, show c * k = k * c by ring]
          exact hin_mem i c hi hck
        have hstep : getS s24 (dlay.bAddr i c) FP_L_B = B0 ⟨i, hi⟩ ⟨c, hck⟩ :=
          (getS_congr fun j hj => by
            rw [rdW_of_mem_eq hm24, hfr23 _ (by have := (dlay.bAddr_ok hi hck).lt_pow64; omega)
                (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
                rdW_of_mem_eq (hm22.trans hm21)]).trans hv
        simpa only [htc] using hstep
      · have htlt : t < c := by omega
        have hdisj : ∀ j < FP_L_B, dlay.bAddr i t + 8 * j < dlay.bAddr i c := fun j hj => by
          have h1 : (t + 1) * (8 * FP_L_B) ≤ c * (8 * FP_L_B) := Nat.mul_le_mul_right _ htlt
          rw [Nat.add_mul, one_mul] at h1
          simp only [FPLayout.bAddr]; omega
        refine (getS_congr fun j hj => by
          have hlt64 : dlay.bAddr i t + 8 * j < 2 ^ 64 := by have := (dlay.bAddr_ok (r := i) (c := t) hi (by omega)).lt_pow64; omega
          rw [rdW_of_mem_eq hm24, hfr23 _ hlt64 (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
              rdW_of_mem_eq (hm22.trans hm21), hmem20 _ hlt64 (Or.inl (hdisj j hj)),
              rdW_of_mem_eq hm19_s]).trans (hdone t htlt)
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) s24 (by omega) hpc24 hregs24
      ((hmem_s_24 _ (by omega) (by unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans h64)
      ((hmem_s_24 _ (by omega) (by unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans h96)
      ((hmem_s_24 _ (by omega) (by unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans h112)
      (by rw [rdW_of_mem_eq hm24, hwr23, hx6_22])
      (fun r u hr hu => (getS_congr fun j hj => hmem_s_24 _ (by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
        have := (dlay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) h2).lt_pow64; omega) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
          have := dlay.hin_sb; unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans
        (hin_mem r u hr hu))
      hdone24
    have r_pre1 : GuardedRunsLe regions s s10 13 13 :=
      ((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega)
    have r_pre2 : GuardedRunsLe regions s10 s19 11 11 :=
      (((((((((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
        (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
        (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s20 s24 4 4 :=
      ((((GuardedRunsLe.of_exact r21).thenDo (GuardedRunsLe.of_exact r22)).thenDo
        (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).mono (by omega) (by omega)
    exact ⟨sf, ((((r_pre1.thenDo r_pre2).thenDo r20).thenDo r_post).thenDo rf).mono
      (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_s_24.trans hmemf, hdonef⟩

private theorem db_in_i_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hLB_lt : 8 * FP_L_B < 2048) :
    ∀ (rem i : Nat) (s : State) (hir : i + rem = k),
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_in_i) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (dlay.sb + 96) = BitVec.ofNat 64 inL →
      rdW s (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase →
      (∀ r u (hr : r < k) (hu : u < k),
        getS s (dlay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ r c (hr : r < i) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = B0 ⟨r, by omega⟩ ⟨c, hc⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2)
          (rem * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_in_done) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (DBKZLoopMod dlay) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hsb_lt := dlay.sb_lt_pow64
  have hhdr := dlay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; have := p.hN_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro i s hir hpc hregs h64 _ _ _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2588) (addr := dlay.sb + 64)
      (by omega) hpc dec_2588
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (idx := 2589) (target := 2618)
      (by omega) hpc1 dec_2589
      (Or.inl ⟨by rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 2589) (off := 116) (target := 2618) (by decide) (by omega)⟩)
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      fun r c hr hc => by rw [getS_of_mem_eq (hm2.trans hm1)]; exact hdone r c (by omega) hc⟩
  | succ rem ih =>
    intro i s hir hpc hregs h64 h96 h112 hin_mem hdone
    have hi : i < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2588) (addr := dlay.sb + 64)
      (by omega) hpc dec_2588
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (idx := 2589) (target := 2590)
      (by omega) hpc1 dec_2589
      (Or.inr ⟨by rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_true_of_lt hi hk_lt63], rfl⟩)
    obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (idx := 2590) (addr := dlay.sb + 72)
      (by omega) hpc2 dec_2590
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r hr =>
      (hr3 r).trans ((hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs
    have hmem_s_3 : MemExcept s s3 (fun a => a = dlay.sb + 72) := fun a ha hne => by
      rw [hfr3 a ha hne, rdW_of_mem_eq (hm2.trans hm1)]
    obtain ⟨s4, r4, hpc4, hregs4, hmem4, hrow4⟩ := db_in_c_loop dlay p B0 hLB_lt hi k 0 s3 (by omega) hpc3 hregs3
      ((hmem_s_3 _ (by omega) (by omega)).trans h64)
      ((hmem_s_3 _ (by omega) (by omega)).trans h96)
      ((hmem_s_3 _ (by omega) (by omega)).trans h112)
      (by rw [hwr3, getReg_x0])
      (fun r u hr hu => (getS_congr fun j hj => hmem_s_3 _ (by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
        have := (dlay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) h2).lt_pow64; omega) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
          have := dlay.hin_sb; omega)).trans (hin_mem r u hr hu))
      (fun t ht => by omega)
    -- 2614..2617: i := i + 1; J db_in_i
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (idx := 2614) (addr := dlay.sb + 64)
      (by omega) hpc4 dec_2614
      (by rw [hregs4.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_4 : rdW s4 (dlay.sb + 64) = BitVec.ofNat 64 i :=
      (hmem4 _ (by omega) (by unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans
        ((hmem_s_3 _ (by omega) (by omega)).trans h64)
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_addi_nat_ex (idx := 2615) (rd := .x5) (off := 1)
      (by omega) hpc5 dec_2615 (hx5_5.trans h64_4) (by decide) rfl (by decide)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (idx := 2616) (addr := dlay.sb + 64)
      (by omega) hpc6 dec_2616
      (by rw [(hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans hregs4.hx21),
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_j_ex (idx := 2617) (target := lbl_db_in_i)
      (by omega) hpc7 dec_2617
      (pc_jal_bwd (idx := 2617) (off := 2097036) (target := 2588) (by decide) (by decide) (by omega) (by simp [lbl_db_in_i]))
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr =>
      (hr8 r).trans ((hr7 r).trans ((hr6 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (hr5 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))))) hregs4
    have hrow_end : dlay.bBase + (i + 1) * dlay.bStride ≤ dlay.db := by
      have h1 : (i + 1) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ hi
      have h2 := dlay.enumEnd_eq; have h3 := dlay.sbEnd_eq
      simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
        FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h2 h3 ⊢; omega
    have hmem_s_8 : MemExcept s s8 (fun a => a = dlay.sb + 64 ∨ a = dlay.sb + 72 ∨
        InRange a (dlay.bAddr i 0) (dlay.bBase + (i + 1) * dlay.bStride)) :=
      ((hmem_s_3.mono fun a ha => Or.inr (Or.inl ha)).trans
        (hmem4.mono fun a ha => by rcases ha with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))).trans
        (((MemExcept.of_mem_eq (hm6.trans hm5) _).trans
          (fun a ha hnot => hfr7 a ha (fun heq => hnot (Or.inl heq)))).trans (MemExcept.of_mem_eq hm8 _))
    have hmem_s_8_loop : MemExcept s s8 (DBKZLoopMod dlay) :=
      hmem_s_8.mono fun a ha => by
        unfold DBKZLoopMod
        unfold InRange at ha ⊢
        rcases ha with rfl | rfl | ha
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · simp only [FPLayout.bAddr] at ha
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hdone8 : ∀ r c (hr : r < i + 1) (hc : c < k), getS s8 (dlay.bAddr r c) FP_L_B = B0 ⟨r, by omega⟩ ⟨c, hc⟩ :=
      fun r c hr hc => by
        by_cases hri : r = i
        · have hstep : getS s8 (dlay.bAddr i c) FP_L_B = B0 ⟨i, hi⟩ ⟨c, hc⟩ :=
            (getS_congr fun j hj => by
              rw [rdW_of_mem_eq hm8, hfr7 _ (by have := (dlay.bAddr_ok hi hc).lt_pow64; omega)
                  (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
                  rdW_of_mem_eq (hm6.trans hm5)]).trans (hrow4 c hc)
          simpa only [hri] using hstep
        · have hrlt : r < i := by omega
          have hdisj : ∀ j < FP_L_B, dlay.bAddr r c + 8 * j < dlay.bAddr i 0 := fun j hj => by
            have h1 : (r + 1) * dlay.bStride ≤ i * dlay.bStride := Nat.mul_le_mul_right _ hrlt
            have hcol : c * (8 * FP_L_B) + 8 * j < dlay.bStride := by
              have h2 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
              have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
              rw [Nat.add_mul, one_mul] at h2; omega
            rw [Nat.add_mul, one_mul] at h1
            simp only [FPLayout.bAddr]; omega
          exact (getS_congr fun j hj => hmem_s_8 _ (by have := (dlay.bAddr_ok (r := r) (c := c) (by omega) hc).lt_pow64; omega) (by
            unfold InRange; have := hdisj j hj
            simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at this ⊢; omega)).trans (hdone r c hrlt hc)
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (i + 1) s8 (by omega) hpc8 hregs8
      (by rw [rdW_of_mem_eq hm8, hwr7, hx5_6])
      ((hmem_s_8 _ (by omega) (by unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans h96)
      ((hmem_s_8 _ (by omega) (by unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans h112)
      (fun r u hr hu => (getS_congr fun j hj => hmem_s_8 _ (by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
        have := (dlay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) h2).lt_pow64; omega) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
          have := dlay.hin_sb; unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans
        (hin_mem r u hr hu))
      hdone8
    have r_pre : GuardedRunsLe regions s s3 3 3 :=
      (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s4 s8 4 4 :=
      ((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
    exact ⟨sf, (((r_pre.thenDo r4).thenDo r_post).thenDo rf).mono
      (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_s_8_loop.trans hmemf, hdonef⟩

-- =====================================================================
-- 5. Dual Register Switch (`2735..2761`) & Restore (`2765..2775`)
-- =====================================================================

set_option maxHeartbeats 800000 in
private theorem db_switch_to_dual_regs {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) (hkK : DBKZ_K ≤ k) {s : State}
    (hLB_lt : 8 * FP_L_B < 2048) (hLBtmp_lt : 8 * FP_L_BTMP < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048)
    (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048) (hDualOff_le : 192 + 8 * DBKZ_K ≤ 2048)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2735))
    (hregs : FPRegs dlay.toFPLayout s)
    (hptrs : DBKZPtrs dlay s) :
    ∃ sf : State, GuardedRunsLe regions s sf 36 36 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2762) ∧
      sf.mem = s.mem ∧
      FPRegs (dlay.dualEnumLayout hkK).toFPLayout sf := by
  have hN_lt : FP_N < 2 ^ 20 := by have := p.hN_lt; omega
  have hK_lt : DBKZ_K < 2048 := by omega
  have hdb9_rd := dlay.dbHdr_ok.toRead.word (show 9 < 24 by decide)
  have hdb11_rd := dlay.dbHdr_ok.toRead.word (show 11 < 24 by decide)
  obtain ⟨c0, rc0, hpcc0, hmc0, hx5_c0, hrc0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2735)
    (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc hregs
    dec_2735 dec_2736 dec_2737 dec_2738 dec_2739 dec_2740 dec_2741 dec_2742 dec_2743 dec_2744
  have hx9_c0 : c0.getReg .x9 = BitVec.ofNat 64 FP_L_W := (hrc0 .x9 (by decide) (by decide)).trans hregs.hx9
  have hx18_c0 : c0.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) := (hrc0 .x18 (by decide) (by decide)).trans hregs.hx18
  obtain ⟨s1, r1, hpc1, hm1, hx21_1, hr1⟩ := step_ld_ex (idx := 2745) (addr := dlay.db + 72)
    (by omega) hpcc0 dec_2745
    (by rw [hx5_c0, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hdb9_rd.1 hdb9_rd.2.1 hdb9_rd.2.2 (by decide)
  have hx21_1' : s1.getReg .x21 = BitVec.ofNat 64 dlay.dualSb :=
    hx21_1.trans ((rdW_of_mem_eq hmc0 _).trans hptrs.hpdsb)
  obtain ⟨s2, r2, hpc2, hm2, hx8_2, hr2⟩ := step_li_nat_ex (idx := 2746) (rd := .x8) (rd_nat := DBKZ_K)
    (by omega) hpc1 dec_2746 (by decide) (by unfold DBKZ_K; decide) hK_lt
  obtain ⟨s3, r3, hpc3, hm3, hx22_3, hr3⟩ := step_addi_nat_ex (idx := 2747) (rd := .x22) (off := 256)
    (by omega) hpc2 dec_2747 ((hr2 .x21 (by decide)).trans hx21_1') (by decide) rfl (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_li_nat_ex (idx := 2748) (rd := .x6) (rd_nat := 21)
    (by omega) hpc3 dec_2748 (by decide) rfl (by decide)
  have hx18_4 : s4.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hx18_c0)))
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_mul_nat_ex (idx := 2749) (rd := .x6)
    (by omega) hpc4 dec_2749 hx6_4 hx18_4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx19_6, hr6⟩ := step_add_nat_ex (idx := 2750) (rd := .x19)
    (by omega) hpc5 dec_2750 ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans hx22_3)) hx6_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_li_nat_ex (idx := 2751) (rd := .x6) (rd_nat := 8 * FP_L_B)
    (by omega) hpc6 dec_2751 (by decide) (by unfold FP_L_B; decide) hLB_lt
  have hx8_7 : s7.getReg .x8 = BitVec.ofNat 64 DBKZ_K :=
    (hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans hx8_2))))
  obtain ⟨s8, r8, hpc8, hm8, hx27_8, hr8⟩ := step_mul_nat_ex (idx := 2752) (rd := .x27)
    (by omega) hpc7 dec_2752 hx8_7 hx6_7 (by decide)
  have hx27_8' : s8.getReg .x27 = BitVec.ofNat 64 (dlay.dualEnumLayout hkK).bStride := by
    rw [hx27_8]; rfl
  obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_mul_nat_ex (idx := 2753) (rd := .x6)
    (by omega) hpc8 dec_2753 ((hr8 .x8 (by decide)).trans hx8_7) hx27_8' (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx20_10, hr10⟩ := step_add_nat_ex (idx := 2754) (rd := .x20)
    (by omega) hpc9 dec_2754 ((hr9 .x19 (by decide)).trans ((hr8 .x19 (by decide)).trans ((hr7 .x19 (by decide)).trans hx19_6))) hx6_9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_li_nat_ex (idx := 2755) (rd := .x6) (rd_nat := 8 * FP_L_BTMP)
    (by omega) hpc10 dec_2755 (by decide) (by unfold FP_L_BTMP; decide) hLBtmp_lt
  have hx8_11 : s11.getReg .x8 = BitVec.ofNat 64 DBKZ_K :=
    (hr11 .x8 (by decide)).trans ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans hx8_7)))
  obtain ⟨s12, r12, hpc12, hm12, hx6_12, hr12⟩ := step_mul_nat_ex (idx := 2756) (rd := .x6)
    (by omega) hpc11 dec_2756 hx8_11 hx6_11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx23_13, hr13⟩ := step_add_nat_ex (idx := 2757) (rd := .x23)
    (by omega) hpc12 dec_2757 ((hr12 .x20 (by decide)).trans ((hr11 .x20 (by decide)).trans hx20_10)) hx6_12 (by decide)
  have hx18_13 : s13.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hr13 .x18 (by decide)).trans ((hr12 .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans
      ((hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans
        ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans hx18_4))))))))
  obtain ⟨s14, r14, hpc14, hm14, hx6_14, hr14⟩ := step_mul_nat_ex (idx := 2758) (rd := .x6)
    (by omega) hpc13 dec_2758 ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans hx8_11)) hx18_13 (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx24_15, hr15⟩ := step_add_nat_ex (idx := 2759) (rd := .x24)
    (by omega) hpc14 dec_2759 ((hr14 .x23 (by decide)).trans hx23_13) hx6_14 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx25_16, hr16⟩ := step_add_nat_ex (idx := 2760) (rd := .x25)
    (by omega) hpc15 dec_2760 hx24_15 ((hr15 .x6 (by decide)).trans hx6_14) (by decide)
  have hx5_16 : s16.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hr16 .x5 (by decide)).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5 (by decide)).trans (hx5_c0))))))))))))))))
  obtain ⟨s17, r17, hpc17, hm17, hx26_17, hr17⟩ := step_ld_ex (idx := 2761) (addr := dlay.db + 88)
    (by omega) hpc16 dec_2761
    (by rw [hx5_16, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    hdb11_rd.1 hdb11_rd.2.1 hdb11_rd.2.2 (by decide)
  have hm16_s : s16.mem = s.mem :=
    hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans
      (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans
        (hm2.trans (hm1.trans hmc0)))))))))))))))
  have hx26_17' : s17.getReg .x26 = BitVec.ofNat 64 dlay.dualMuBase :=
    (hx26_17.trans (rdW_of_mem_eq hm16_s _)).trans hptrs.hpdmu
  have hms : s17.mem = s.mem :=
    hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans
      (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans
        (hm3.trans (hm2.trans (hm1.trans hmc0))))))))))))))))
  have hdregs : FPRegs (dlay.dualEnumLayout hkK).toFPLayout s17 := {
    hx8 := (hr17 .x8 (by decide)).trans ((hr16 .x8 (by decide)).trans ((hr15 .x8 (by decide)).trans
      ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans hx8_11))))),
    hx9 := (hr17 .x9 (by decide)).trans ((hr16 .x9 (by decide)).trans ((hr15 .x9 (by decide)).trans
      ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans
        ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans
          ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans
            ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans
              ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hx9_c0)))))))))))))))),
    hx18 := (hr17 .x18 (by decide)).trans ((hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans
      ((hr14 .x18 (by decide)).trans hx18_13))),
    hx19 := (hr17 .x19 (by decide)).trans ((hr16 .x19 (by decide)).trans ((hr15 .x19 (by decide)).trans
      ((hr14 .x19 (by decide)).trans ((hr13 .x19 (by decide)).trans ((hr12 .x19 (by decide)).trans
        ((hr11 .x19 (by decide)).trans ((hr10 .x19 (by decide)).trans ((hr9 .x19 (by decide)).trans
          ((hr8 .x19 (by decide)).trans ((hr7 .x19 (by decide)).trans hx19_6)))))))))),
    hx20 := (hr17 .x20 (by decide)).trans ((hr16 .x20 (by decide)).trans ((hr15 .x20 (by decide)).trans
      ((hr14 .x20 (by decide)).trans ((hr13 .x20 (by decide)).trans ((hr12 .x20 (by decide)).trans
        ((hr11 .x20 (by decide)).trans hx20_10)))))),
    hx21 := (hr17 .x21 (by decide)).trans ((hr16 .x21 (by decide)).trans ((hr15 .x21 (by decide)).trans
      ((hr14 .x21 (by decide)).trans ((hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans
        ((hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans
          ((hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans
            ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans
              ((hr2 .x21 (by decide)).trans hx21_1'))))))))))))))),
    hx22 := (hr17 .x22 (by decide)).trans ((hr16 .x22 (by decide)).trans ((hr15 .x22 (by decide)).trans
      ((hr14 .x22 (by decide)).trans ((hr13 .x22 (by decide)).trans ((hr12 .x22 (by decide)).trans
        ((hr11 .x22 (by decide)).trans ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans
          ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans
            ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans hx22_3))))))))))))),
    hx23 := (hr17 .x23 (by decide)).trans ((hr16 .x23 (by decide)).trans ((hr15 .x23 (by decide)).trans
      ((hr14 .x23 (by decide)).trans hx23_13))),
    hx24 := (hr17 .x24 (by decide)).trans ((hr16 .x24 (by decide)).trans hx24_15),
    hx25 := (hr17 .x25 (by decide)).trans hx25_16,
    hx26 := hx26_17',
    hx27 := (hr17 .x27 (by decide)).trans ((hr16 .x27 (by decide)).trans ((hr15 .x27 (by decide)).trans
      ((hr14 .x27 (by decide)).trans ((hr13 .x27 (by decide)).trans ((hr12 .x27 (by decide)).trans
        ((hr11 .x27 (by decide)).trans ((hr10 .x27 (by decide)).trans ((hr9 .x27 (by decide)).trans hx27_8'))))))))
  }
  have r_rest : GuardedRunsLe regions c0 s17 22 22 :=
    (((((((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
      (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
      (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
      (GuardedRunsLe.of_exact r17)).mono (by omega) (by omega)
  exact ⟨s17, (rc0.thenDo r_rest).mono (by omega) (by omega), hpc17, hms, hdregs⟩

private theorem db_restore_orig_regs {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (hkK : DBKZ_K ≤ k) {s : State}
    (hDualOff_le : 192 + 8 * DBKZ_K ≤ 2048)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2765))
    (hdregs : FPRegs (dlay.dualEnumLayout hkK).toFPLayout s)
    (hptrs : DBKZPtrs dlay s) :
    ∃ sf : State, GuardedRunsLe regions s sf 12 12 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2776) ∧
      sf.mem = s.mem ∧
      sf.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
      FPRegs dlay.toFPLayout sf := by
  have hdb_rd := fun (j : Nat) (hj : j < 24) => dlay.dbHdr_ok.toRead.word hj
  have hmu_lt : dlay.dualMuBase < 2 ^ 64 := by
    have h1 := dlay.dbkzEnd_lt_pow64; have h2 := dlay.dbkzEnd_eq; have h3 := dlay.dualEb_eq
    have h4 : dlay.dualMuBase ≤ dlay.dualSb := by
      simp only [DBKZLayout.dualSb, DBKZLayout.dualMuEnd]; omega
    have h5 : dlay.dualSb ≤ dlay.dualEb := by rw [dlay.dualEb_eq]; omega
    omega
  obtain ⟨s0, r0, hpc0, hm0, hx5_0, hr0⟩ := step_addi_neg_nat_ex (idx := 2765) (a := dlay.dualMuBase)
    (off := 392) (by omega) hpc dec_2765
    (by simpa only [DBKZLayout.dualEnumLayout] using hdregs.hx26) (by decide)
    (by decide) (by decide) (by decide)
    (by simp only [DBKZLayout.dualMuBase, DBKZLayout.uBase]; unfold DBKZ_K; omega)
    hmu_lt
  have hx5_0' : s0.getReg .x5 = BitVec.ofNat 64 dlay.db := by
    rw [hx5_0]
    have hsub : dlay.dualMuBase - 392 = dlay.db := by
      simp only [DBKZLayout.dualMuBase, DBKZLayout.uBase]; unfold DBKZ_K; omega
    rw [hsub]
  obtain ⟨s1, r1, hpc1, hm1, hx8_1, hr1⟩ := step_ld_ex (idx := 2766) (addr := dlay.db + 112)
    (by omega) hpc0 dec_2766 (by rw [hx5_0', show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_rd 14 (by decide)).1 (hdb_rd 14 (by decide)).2.1 (hdb_rd 14 (by decide)).2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx19_2, hr2⟩ := step_ld_ex (idx := 2767) (addr := dlay.db + 120)
    (by omega) hpc1 dec_2767 (by rw [hr1 .x5 (by decide), hx5_0', show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_rd 15 (by decide)).1 (hdb_rd 15 (by decide)).2.1 (hdb_rd 15 (by decide)).2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx20_3, hr3⟩ := step_ld_ex (idx := 2768) (addr := dlay.db + 128)
    (by omega) hpc2 dec_2768 (by rw [hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0', show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_rd 16 (by decide)).1 (hdb_rd 16 (by decide)).2.1 (hdb_rd 16 (by decide)).2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx21_4, hr4⟩ := step_ld_ex (idx := 2769) (addr := dlay.db + 136)
    (by omega) hpc3 dec_2769 (by rw [hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0', show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_rd 17 (by decide)).1 (hdb_rd 17 (by decide)).2.1 (hdb_rd 17 (by decide)).2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx22_5, hr5⟩ := step_ld_ex (idx := 2770) (addr := dlay.db + 144)
    (by omega) hpc4 dec_2770 (by rw [hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0', show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_rd 18 (by decide)).1 (hdb_rd 18 (by decide)).2.1 (hdb_rd 18 (by decide)).2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx23_6, hr6⟩ := step_ld_ex (idx := 2771) (addr := dlay.db + 152)
    (by omega) hpc5 dec_2771 (by rw [hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0', show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_rd 19 (by decide)).1 (hdb_rd 19 (by decide)).2.1 (hdb_rd 19 (by decide)).2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx24_7, hr7⟩ := step_ld_ex (idx := 2772) (addr := dlay.db + 160)
    (by omega) hpc6 dec_2772 (by rw [hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0', show (160 : BitVec 12) = BitVec.ofNat 12 160 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_rd 20 (by decide)).1 (hdb_rd 20 (by decide)).2.1 (hdb_rd 20 (by decide)).2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx25_8, hr8⟩ := step_ld_ex (idx := 2773) (addr := dlay.db + 168)
    (by omega) hpc7 dec_2773 (by rw [hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0', show (168 : BitVec 12) = BitVec.ofNat 12 168 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_rd 21 (by decide)).1 (hdb_rd 21 (by decide)).2.1 (hdb_rd 21 (by decide)).2.2 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx26_9, hr9⟩ := step_ld_ex (idx := 2774) (addr := dlay.db + 176)
    (by omega) hpc8 dec_2774 (by rw [hr8 .x5 (by decide), hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0', show (176 : BitVec 12) = BitVec.ofNat 12 176 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_rd 22 (by decide)).1 (hdb_rd 22 (by decide)).2.1 (hdb_rd 22 (by decide)).2.2 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx27_10, hr10⟩ := step_ld_ex (idx := 2775) (addr := dlay.db + 184)
    (by omega) hpc9 dec_2775 (by rw [hr9 .x5 (by decide), hr8 .x5 (by decide), hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0', show (184 : BitVec 12) = BitVec.ofNat 12 184 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_rd 23 (by decide)).1 (hdb_rd 23 (by decide)).2.1 (hdb_rd 23 (by decide)).2.2 (by decide)
  have hm_all : s10.mem = s.mem :=
    hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))))))))
  have hregs10 : FPRegs dlay.toFPLayout s10 := {
    hx8 := by
      rw [hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide),
          hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide),
          hr2 .x8 (by decide), hx8_1, rdW_of_mem_eq hm0, hptrs.hs0]
    hx9 := by
      rw [hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide),
          hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide),
          hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), hdregs.hx9]
    hx18 := by
      rw [hr10 .x18 (by decide), hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide),
          hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide),
          hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), hdregs.hx18]
    hx19 := by
      rw [hr10 .x19 (by decide), hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide),
          hr6 .x19 (by decide), hr5 .x19 (by decide), hr4 .x19 (by decide), hr3 .x19 (by decide),
          hx19_2, rdW_of_mem_eq (hm1.trans hm0), hptrs.hs3]
    hx20 := by
      rw [hr10 .x20 (by decide), hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide),
          hr6 .x20 (by decide), hr5 .x20 (by decide), hr4 .x20 (by decide), hx20_3,
          rdW_of_mem_eq (hm2.trans (hm1.trans hm0)), hptrs.hs4]
    hx21 := by
      rw [hr10 .x21 (by decide), hr9 .x21 (by decide), hr8 .x21 (by decide), hr7 .x21 (by decide),
          hr6 .x21 (by decide), hr5 .x21 (by decide), hx21_4,
          rdW_of_mem_eq (hm3.trans (hm2.trans (hm1.trans hm0))), hptrs.hs5]
    hx22 := by
      rw [hr10 .x22 (by decide), hr9 .x22 (by decide), hr8 .x22 (by decide), hr7 .x22 (by decide),
          hr6 .x22 (by decide), hx22_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))), hptrs.hs6]
    hx23 := by
      rw [hr10 .x23 (by decide), hr9 .x23 (by decide), hr8 .x23 (by decide), hr7 .x23 (by decide),
          hx23_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))), hptrs.hs7]
    hx24 := by
      rw [hr10 .x24 (by decide), hr9 .x24 (by decide), hr8 .x24 (by decide), hx24_7,
          rdW_of_mem_eq (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))))), hptrs.hs8]
    hx25 := by
      rw [hr10 .x25 (by decide), hr9 .x25 (by decide), hx25_8,
          rdW_of_mem_eq (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))))), hptrs.hs9]
    hx26 := by
      rw [hr10 .x26 (by decide), hx26_9,
          rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))))))), hptrs.hs10]
    hx27 := by
      rw [hx27_10,
          rdW_of_mem_eq (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))))))), hptrs.hs11]
  }
  have r_all : GuardedRunsLe regions s s10 11 11 :=
    (((((((((((GuardedRunsLe.of_exact r0).thenDo (GuardedRunsLe.of_exact r1)).thenDo
      (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
      (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
      (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
      (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega)
  exact ⟨s10, r_all.mono (by omega) (by omega), hpc10, hm_all,
    (hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans
      ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans
        ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans
          ((hr1 .x5 (by decide)).trans hx5_0'))))))))),
    hregs10⟩

-- =====================================================================
-- 6. Forward Primal Sweep `db_fwd_lp` (`2661..2705` -> `2706`)
-- =====================================================================

private theorem db_fwd_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {aBoundP aBoundD : Nat → Nat} {maxSwaps BuP BuD PhiP UinitD MinitD : Nat} {η : ℝ}
    (hkGt : DBKZ_K < k) (hA : DBKZMainArith p B0 aBoundP aBoundD maxSwaps BuP BuD PhiP UinitD MinitD η)
    (R_start : Fin k → Fin k → Int) (tRem : Nat) :
    ∀ (rem a : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      a + rem = k - DBKZ_K →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_fwd_lp) →
      FPRegs dlay.toFPLayout s →
      DBKZStatic dlay s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 tRem →
      rdW s (dlay.db + 16) = BitVec.ofNat 64 a →
      SameRowLat R B0 →
      FPCholeskyInv R MU D k FP_P p.alpha →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      ForwardSweep (hEff η) (DBKZ_K - 1) a (rowToCol R_start) (rowToCol R) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (sw : Nat),
        GuardedRunsLe regions s sf
          (rem * cyDBFwdBase aBoundP k BuP + 2 * sw * cyIter k + 18)
          (rem * cyDBFwdBase aBoundP k BuP + 2 * sw * cyIter k + 18) ∧
        (p.d_swap_den : Int) ^ sw * lllPhi (gramMat Rf) ≤
          (p.d_swap_num : Int) ^ sw * ((2 : Int) ^ (rem * phiIncBits) * lllPhi (gramMat R)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_bwd_init) ∧
        FPRegs dlay.toFPLayout sf ∧
        DBKZStatic dlay sf ∧
        MemExcept s sf (DBKZLoopMod dlay) ∧
        rdW sf (dlay.db + 8) = BitVec.ofNat 64 tRem ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        ForwardSweep (hEff η) (DBKZ_K - 1) (k - DBKZ_K) (rowToCol R_start) (rowToCol Rf) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hkN := dlay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by have := p.hN_lt; omega
  have hK_lt : DBKZ_K < 2048 := by have := hA.hDualOff_le; omega
  have hk_lt63 : k < 2 ^ 63 := by have := p.hN_lt; omega
  have hLB_le_W : FP_L_B ≤ FP_L_W := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb2r := dlay.dbHdr_ok.toRead.word (show 2 < 24 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 24 by decide)
  intro rem
  induction rem with
  | zero =>
    intro a R MU D s har hpc hregs hst htRem hidx hlat hinv hrowsR hfwd hB hD hMU
    obtain ⟨c0, rc0, hpcc0, hmc0, hx5_c0, hrc0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2661)
      (by omega) hN_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc hregs
      dec_2661 dec_2662 dec_2663 dec_2664 dec_2665 dec_2666 dec_2667 dec_2668 dec_2669 dec_2670
    obtain ⟨c1, rc1, hpcc1, hmc1, hx7_c1, hrc1⟩ := step_ld_ex (idx := 2671) (addr := dlay.db + 16)
      (by omega) hpcc0 dec_2671
      (by rw [hx5_c0, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx28_c2, hrc2⟩ := step_li_nat_ex (idx := 2672) (rd := .x28) (rd_nat := DBKZ_K)
      (by omega) hpcc1 dec_2672 (by decide) (by unfold DBKZ_K; decide) hK_lt
    obtain ⟨c3, rc3, hpcc3, hmc3, hx28_c3, hrc3⟩ := step_sub_nat_ex (idx := 2673) (rd := .x28)
      (by omega) hpcc2 dec_2673
      ((hrc2 .x8 (by decide)).trans ((hrc1 .x8 (by decide)).trans ((hrc0 .x8 (by decide) (by decide)).trans hregs.hx8)))
      hx28_c2 (by omega) (by omega) (by decide)
    have hx7_c3 : c3.getReg .x7 = BitVec.ofNat 64 a :=
      (hrc3 .x7 (by decide)).trans ((hrc2 .x7 (by decide)).trans (hx7_c1.trans ((rdW_of_mem_eq hmc0 _).trans hidx)))
    obtain ⟨c4, rc4, hpcc4, hmc4, hrc4⟩ := step_bge_ex (idx := 2674) (target := 2706)
      (by omega) hpcc3 dec_2674
      (Or.inl ⟨by rw [hx7_c3, hx28_c3, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 2674) (off := 128) (target := 2706) (by decide) (by omega)⟩)
    have hmc4_s : c4.mem = s.mem := hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmc0)))
    have hregs4 : FPRegs dlay.toFPLayout c4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrc4 r).trans ((hrc3 r hne.2.2.2).trans ((hrc2 r hne.2.2.2).trans ((hrc1 r hne.2.2.1).trans (hrc0 r hne.1 hne.2.1))))) hregs
    have r_all : GuardedRunsLe regions s c4 18 18 :=
      ((((rc0.thenDo (GuardedRunsLe.of_exact rc1)).thenDo (GuardedRunsLe.of_exact rc2)).thenDo
        (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).mono (by omega) (by omega)
    refine ⟨c4, R, MU, D, 0, r_all.mono (by omega) (by omega),
      by simp only [pow_zero, one_mul, Nat.zero_mul, Int.one_pow]; omega,
      hpcc4, hregs4,
      dbkzStatic_of_loopMod hst (MemExcept.of_mem_eq hmc4_s _), MemExcept.of_mem_eq hmc4_s _,
      by rw [rdW_of_mem_eq hmc4_s]; exact htRem, hlat, hinv, by simpa [show a = k - DBKZ_K by omega] using hfwd,
      hrowsR,
      fun r c hr hc => by rw [getS_of_mem_eq hmc4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hmc4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hmc4_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro a R MU D s har hpc hregs hst htRem hidx hlat hinv hrowsR hfwd hB hD hMU
    have haK : a + DBKZ_K ≤ k := by omega
    have hK_eq16 : DBKZ_K = 20 := rfl
    -- 2661..2677: calc_db, load a, test a < k - K, call fp_enum_block(a, a + K) -> ret 2678
    obtain ⟨c0, rc0, hpcc0, hmc0, hx5_c0, hrc0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2661)
      (by omega) hN_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc hregs
      dec_2661 dec_2662 dec_2663 dec_2664 dec_2665 dec_2666 dec_2667 dec_2668 dec_2669 dec_2670
    obtain ⟨c1, rc1, hpcc1, hmc1, hx7_c1, hrc1⟩ := step_ld_ex (idx := 2671) (addr := dlay.db + 16)
      (by omega) hpcc0 dec_2671
      (by rw [hx5_c0, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx28_c2, hrc2⟩ := step_li_nat_ex (idx := 2672) (rd := .x28) (rd_nat := DBKZ_K)
      (by omega) hpcc1 dec_2672 (by decide) (by unfold DBKZ_K; decide) hK_lt
    obtain ⟨c3, rc3, hpcc3, hmc3, hx28_c3, hrc3⟩ := step_sub_nat_ex (idx := 2673) (rd := .x28)
      (by omega) hpcc2 dec_2673
      ((hrc2 .x8 (by decide)).trans ((hrc1 .x8 (by decide)).trans ((hrc0 .x8 (by decide) (by decide)).trans hregs.hx8)))
      hx28_c2 (by omega) (by omega) (by decide)
    have hx7_c3 : c3.getReg .x7 = BitVec.ofNat 64 a :=
      (hrc3 .x7 (by decide)).trans ((hrc2 .x7 (by decide)).trans (hx7_c1.trans ((rdW_of_mem_eq hmc0 _).trans hidx)))
    obtain ⟨c4, rc4, hpcc4, hmc4, hrc4⟩ := step_bge_ex (idx := 2674) (target := 2675)
      (by omega) hpcc3 dec_2674
      (Or.inr ⟨by rw [hx7_c3, hx28_c3, bv64_slt_true_of_lt (by omega) (by omega)], rfl⟩)
    obtain ⟨c5, rc5, hpcc5, hmc5, hx10_c5, hrc5⟩ := step_addi_nat_ex (idx := 2675) (rd := .x10) (off := 0)
      (by omega) hpcc4 dec_2675 ((hrc4 .x7).trans hx7_c3) (by decide) rfl (by decide)
    obtain ⟨c6, rc6, hpcc6, hmc6, hx11_c6, hrc6⟩ := step_addi_nat_ex (idx := 2676) (rd := .x11) (off := DBKZ_K)
      (by omega) hpcc5 dec_2676 ((hrc5 .x7 (by decide)).trans ((hrc4 .x7).trans hx7_c3)) (by decide) (by unfold DBKZ_K; decide) hK_lt
    obtain ⟨c7, rc7, hpcc7, hmc7, hx1_c7, hrc7⟩ := step_jal_ex (idx := 2677) (target := lbl_fp_enum_block)
      (by omega) hpcc6 dec_2677
      (pc_jal_bwd (idx := 2677) (off := 2091728) (target := 1321) (by decide) (by decide) (by omega) (by simp [lbl_fp_enum_block]))
      (by decide)
    have hmc7_s : c7.mem = s.mem :=
      hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmc0))))))
    have hregs7 : FPRegs dlay.toFPLayout c7 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrc7 r hne.2.2.2.2.2.2).trans ((hrc6 r hne.2.2.2.2.2.1).trans ((hrc5 r hne.2.2.2.2.1).trans
        ((hrc4 r).trans ((hrc3 r hne.2.2.2.1).trans ((hrc2 r hne.2.2.2.1).trans ((hrc1 r hne.2.2.1).trans (hrc0 r hne.1 hne.2.1)))))))) hregs
    have harith_en := hA.hprimal_enum R MU D a DBKZ_K (by omega) (by omega) le_rfl haK hlat hinv
    obtain ⟨s1, bestX, r_en, hpc1, hregs1, hmem1, hptrs_en1, hbx1, hnz_bx, hmin_bx⟩ :=
      run_fp_enum_block dlay.toEnumLayout MU D (a := a) (b := a + DBKZ_K) (ret := 2678) (aBound := aBoundP)
        haK (by omega) harith_en hpcc7 hregs7 hx1_c7
        (by rw [(hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans hx10_c5), Nat.add_zero])
        ((hrc7 .x11 (by decide)).trans hx11_c6)
        (by rw [getS_of_mem_eq hmc7_s]; exact hst.htone)
        (fun j hj => by rw [getS_of_mem_eq hmc7_s]; exact hD (a + j) (by omega))
        (fun i j hi hij => by rw [getS_of_mem_eq hmc7_s]; exact hMU (a + i) (a + j) (by omega) (by omega))
    have hsubK : a + DBKZ_K - a = DBKZ_K := by omega
    rw [hsubK] at r_en hbx1 hnz_bx hmin_bx
    have hmem_s_s1 : MemExcept s s1 (DBKZLoopMod dlay) :=
      (MemExcept.of_mem_eq hmc7_s _).trans (hmem1.mono fun _ h => enumAllMod_to_dbkzLoopMod dlay h)
    have hst1 : DBKZStatic dlay s1 := dbkzStatic_of_loopMod hst hmem_s_s1
    have htRem1 : rdW s1 (dlay.db + 8) = BitVec.ofNat 64 tRem :=
      (hmem1 _ (by omega) (not_enumAllMod_db dlay)).trans ((rdW_of_mem_eq hmc7_s _).trans htRem)
    have hidx1 : rdW s1 (dlay.db + 16) = BitVec.ofNat 64 a :=
      (hmem1 _ (by omega) (not_enumAllMod_db dlay)).trans ((rdW_of_mem_eq hmc7_s _).trans hidx)
    have hB1 : ∀ r c (hr : r < k) (hc : c < k), getS s1 (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩ :=
      b_mem_of_enumAllMod dlay hmem1 (fun r c hr hc => by rw [getS_of_mem_eq hmc7_s]; exact hB r c hr hc)
    -- 2678..2690: calc_db, load a, li K, call fp_euclid_primal(a, K) -> ret 2691
    obtain ⟨e0, re0, hpce0, hme0, hx5_e0, hre0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2678)
      (by omega) hN_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc1 hregs1
      dec_2678 dec_2679 dec_2680 dec_2681 dec_2682 dec_2683 dec_2684 dec_2685 dec_2686 dec_2687
    obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ := step_ld_ex (idx := 2688) (addr := dlay.db + 16)
      (by omega) hpce0 dec_2688
      (by rw [hx5_e0, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨e2, re2, hpce2, hme2, hx11_e2, hre2⟩ := step_li_nat_ex (idx := 2689) (rd := .x11) (rd_nat := DBKZ_K)
      (by omega) hpce1 dec_2689 (by decide) (by unfold DBKZ_K; decide) hK_lt
    obtain ⟨e3, re3, hpce3, hme3, hx1_e3, hre3⟩ := step_jal_ex (idx := 2690) (target := lbl_fp_euclid_primal)
      (by omega) hpce2 dec_2690
      (pc_jal_bwd (idx := 2690) (off := 2094020) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_fp_euclid_primal]))
      (by decide)
    have hme3_s1 : e3.mem = s1.mem := hme3.trans (hme2.trans (hme1.trans hme0))
    have hregs_e3 : FPRegs dlay.toFPLayout e3 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hre3 r hne.2.2.2.2).trans ((hre2 r hne.2.2.2.1).trans ((hre1 r hne.2.2.1).trans (hre0 r hne.1 hne.2.1)))) hregs1
    have hpeu := hA.hprimal_euclid R MU D bestX a DBKZ_K haK (by omega) (by omega) le_rfl hlat hinv hnz_bx hmin_bx
    obtain ⟨s2, g, B_eu, r_eu, hpc2, hregs2, hmem2, hblk_eu, hgnz, hcomb_eu, hrm_eu, hB2⟩ :=
      run_fp_euclid_primal dlay (fromFinRow k R) bestX (a := a) (q := DBKZ_K) (Phi0 := PhiP) (Bu := BuP) (ret := 2691)
        (by omega) haK le_rfl p.hLB_pos hLB_le_W hA.hLB_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt
        hA.hBuP_lt hA.hPhiP_fit (by omega) hnz_bx hpeu.1 hpeu.2.1 hpeu.2.2.1
        hpce3 hregs_e3 (dbkzStatic_of_loopMod hst1 (MemExcept.of_mem_eq hme3_s1 _)).hptrs
        (by rw [rdW_of_mem_eq hme3_s1]; exact hptrs_en1.hpbx) hx1_e3
        ((hre3 .x10 (by decide)).trans ((hre2 .x10 (by decide)).trans (hx10_e1.trans ((rdW_of_mem_eq hme0 _).trans hidx1))))
        ((hre3 .x11 (by decide)).trans hx11_e2)
        (fun t ht => by rw [rdW_of_mem_eq hme3_s1]; exact hbx1 t ht)
        (fun row hrow c hc => by rw [getS_of_mem_eq hme3_s1]; simp only [fromFinRow, hrow, hc, and_self, dite_true]; exact hB1 row c hrow hc)
    let R_eu : Fin k → Fin k → Int := toFinRow k B_eu
    have hblk_R : SameRowBlock a DBKZ_K R R_eu := by simpa only [toFinRow_fromFinRow] using hblk_eu
    have hstep_eu : BlockStep (hEff η) (DBKZ_K - 1) a (a + 1) a (a + DBKZ_K) (rowToCol R) (rowToCol R_eu) := by
      refine primal_blockStep_of_fp_enum_euclid haK hinv hA.hη0 hA.hη1 hblk_R hgnz ?_ hmin_bx hpeu.2.2.2.1 hpeu.2.2.2.2
      intro c
      have h1 := hcomb_eu c.val c.isLt
      simpa only [R_eu, toFinRow] using
        h1.trans (Finset.sum_congr rfl fun t ht => by
          have htK : t < DBKZ_K := Finset.mem_range.mp ht
          simp only [htK, dite_true, fromFinRow, show a + t < k by omega, c.isLt, and_self])
    have hmem_s1_s2 : MemExcept s1 s2 (DBKZLoopMod dlay) :=
      (MemExcept.of_mem_eq hme3_s1 _).trans (hmem2.mono fun _ h => primalEuclidMod_to_dbkzLoopMod dlay haK h)
    have hst2 : DBKZStatic dlay s2 := dbkzStatic_of_loopMod hst1 hmem_s1_s2
    have htRem2 : rdW s2 (dlay.db + 8) = BitVec.ofNat 64 tRem :=
      (hmem2 _ (by omega) (not_primalEuclidMod_db_ctl dlay haK (Or.inl rfl))).trans ((rdW_of_mem_eq hme3_s1 _).trans htRem1)
    have hidx2 : rdW s2 (dlay.db + 16) = BitVec.ofNat 64 a :=
      (hmem2 _ (by omega) (not_primalEuclidMod_db_ctl dlay haK (Or.inr rfl))).trans ((rdW_of_mem_eq hme3_s1 _).trans hidx1)
    -- 2691: JAL fplll_run -> ret 2692
    obtain ⟨f0, rf0, hpcf0, hmf0, hx1_f0, hrf0⟩ := step_jal_ex (idx := 2691) (target := lbl_fplll_run)
      (by omega) hpc2 dec_2691
      (pc_jal_bwd (idx := 2691) (off := 2090256) (target := 967) (by decide) (by decide) (by omega) (by simp [lbl_fplll_run]))
      (by decide)
    have hregs_f0 : FPRegs dlay.toFPLayout f0 := FPRegs.of_sregs (fun r hr =>
      hrf0 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs2
    have hdet_eu : (Matrix.of R_eu).det ≠ 0 := by
      have hR_det : (rowToCol R).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hinv.hdet
      obtain ⟨U, hU, hEq⟩ := hblk_R.exists_blockUnimodular hR_det
      have h1 : (rowToCol R_eu).det ≠ 0 := by rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR_det
      rwa [← Matrix.det_transpose]
    have hrm_eu' : ∀ t < DBKZ_K, rowMax k (fromFinRow k R_eu) (a + t) ≤ PhiP := fun t ht => by
      have heq : rowMax k (fromFinRow k R_eu) (a + t) = rowMax k B_eu (a + t) := by
        unfold rowMax
        refine Finset.sup_congr rfl fun c hc => ?_
        have hck := Finset.mem_range.mp hc
        simp only [fromFinRow, R_eu, toFinRow, show a + t < k by omega, hck, and_self, dite_true]
      rw [heq]; exact hrm_eu t ht
    have hrows_eu : ∀ r (hr : r < k), a ≤ r → r < a + DBKZ_K → rowSqQ R_eu r hr ≤ (2 : ℚ) ^ 605 := fun r hr hle1 hle2 => by
      have hrm : rowMax k (fromFinRow k R_eu) r ≤ 2 ^ 298 := by
        have h := hrm_eu' (r - a) (by omega)
        rw [show a + (r - a) = r by omega] at h
        exact h.trans hA.hPhiP_le
      have h1 := rowSqQ_le_of_rowMax' (hkN.trans (by decide : FP_N ≤ 512)) hr hrm
      calc rowSqQ R_eu r hr ≤ (512 : ℚ) * ((2 ^ 298 : Nat) : ℚ) ^ 2 := h1
        _ = (2 : ℚ) ^ 605 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (512 : ℚ) = (2 : ℚ) ^ 9 by norm_num, ← pow_mul, ← pow_add]
    have hbD_pos_eu : bD (gramMat R_eu) a = bD (gramMat R) a :=
      bD_eq_outside_block haK hinv.hdet hblk_R (Or.inl le_rfl)
    have hbD_out_eu : ∀ t, (t ≤ a ∨ a + DBKZ_K ≤ t) → bD (gramMat R_eu) t ≤ bD (gramMat R) t := fun t ht =>
      le_of_eq (bD_eq_outside_block haK hinv.hdet hblk_R ht)
    have hphi_ins := lllPhi_insert_le (hkN.trans (by decide : FP_N ≤ 512)) hA.halpha_le1353 hinv hdet_eu hrows_eu haK le_rfl hbD_pos_eu hbD_out_eu
    have hpost_lll := hA.hpost_primal_lll R R_eu MU D a hkGt haK hlat hinv hblk_R hrm_eu'
    obtain ⟨s3, R_next, MU_next, D_next, sw0, r_lll, hphi_lll, hpc3, hregs3, hmem3, hlat_next, hbD_next, hinv_next, _, hrows_next, _, hB3, hD3, hMU3⟩ :=
      run_fplll_run dlay.toFPLayout p R_eu (maxSwaps := maxSwaps) (ret := 2692) (by omega) (by omega)
        hdet_eu hpost_lll.1 hpost_lll.2 hpcf0 hx1_f0 hregs_f0
        (by rw [getS_of_mem_eq hmf0]; exact hst2.htone)
        (fun r c hr hc => by rw [getS_of_mem_eq hmf0]; exact hB2 r hr c hc)
    have hphi_step0 : (p.d_swap_den : Int) ^ sw0 * lllPhi (gramMat R_next) ≤
        (p.d_swap_num : Int) ^ sw0 * ((2 : Int) ^ phiIncBits * lllPhi (gramMat R)) :=
      hphi_lll.trans (mul_le_mul_of_nonneg_left hphi_ins (by positivity))
    have hmem_s2_s3 : MemExcept s2 s3 (DBKZLoopMod dlay) :=
      (MemExcept.of_mem_eq hmf0 _).trans (hmem3.mono fun _ h => fplllMod_to_dbkzLoopMod dlay h)
    have hst3 : DBKZStatic dlay s3 := dbkzStatic_of_loopMod hst2 hmem_s2_s3
    have htRem3 : rdW s3 (dlay.db + 8) = BitVec.ofNat 64 tRem :=
      (hmem3 _ (by omega) (not_fplllMod_db dlay)).trans ((rdW_of_mem_eq hmf0 _).trans htRem2)
    have hidx3 : rdW s3 (dlay.db + 16) = BitVec.ofNat 64 a :=
      (hmem3 _ (by omega) (not_fplllMod_db dlay)).trans ((rdW_of_mem_eq hmf0 _).trans hidx2)
    have hR_det : (rowToCol R).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hinv.hdet
    have hstep_full : BlockStep (hEff η) (DBKZ_K - 1) a (a + 1) a (a + DBKZ_K) (rowToCol R) (rowToCol R_next) :=
      BlockStep.comp_row_monotone_vol hR_det hstep_eu ⟨hlat_next.2, hlat_next.1⟩ (vol_le_of_bD_le hbD_next)
    have hfwd_next : ForwardSweep (hEff η) (DBKZ_K - 1) (a + 1) (rowToCol R_start) (rowToCol R_next) :=
      ForwardSweep.succ hfwd (by simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by omega] using hstep_full)
    have hlat_next_B0 : SameRowLat R_next B0 :=
      sameRowLat_trans_db hlat_next (sameRowLat_trans_db (sameRowLat_of_sameRowBlock hblk_R) hlat)
    -- 2692..2705: calc_db, db+16 := a + 1, J 2661
    obtain ⟨n0, rn0, hpcn0, hmn0, hx5_n0, hrn0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2692)
      (by omega) hN_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc3 hregs3
      dec_2692 dec_2693 dec_2694 dec_2695 dec_2696 dec_2697 dec_2698 dec_2699 dec_2700 dec_2701
    obtain ⟨n1, rn1, hpcn1, hmn1, hx7_n1, hrn1⟩ := step_ld_ex (idx := 2702) (addr := dlay.db + 16)
      (by omega) hpcn0 dec_2702
      (by rw [hx5_n0, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx7_n2, hrn2⟩ := step_addi_nat_ex (idx := 2703) (rd := .x7) (off := 1)
      (by omega) hpcn1 dec_2703 (hx7_n1.trans ((rdW_of_mem_eq hmn0 _).trans hidx3)) (by decide) rfl (by decide)
    obtain ⟨n3, rn3, hpcn3, hwn3, hfn3, hrn3⟩ := step_sd_ex (idx := 2704) (addr := dlay.db + 16)
      (by omega) hpcn2 dec_2704
      (by rw [(hrn2 .x5 (by decide)).trans ((hrn1 .x5 (by decide)).trans hx5_n0),
              show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (idx := 2705) (target := lbl_db_fwd_lp)
      (by omega) hpcn3 dec_2705
      (pc_jal_bwd (idx := 2705) (off := 2096976) (target := 2661) (by decide) (by decide) (by omega) (by simp [lbl_db_fwd_lp]))
    have hregs_n4 : FPRegs dlay.toFPLayout n4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r hne.2.2).trans ((hrn1 r hne.2.2).trans (hrn0 r hne.1 hne.2.1))))) hregs3
    have hmem_s3_n4 : MemExcept s3 n4 (fun addr => addr = dlay.db + 16) := fun addr ha hne => by
      rw [rdW_of_mem_eq hmn4, hfn3 addr ha hne, rdW_of_mem_eq (hmn2.trans (hmn1.trans hmn0))]
    have hmem_s3_n4_loop : MemExcept s3 n4 (DBKZLoopMod dlay) :=
      hmem_s3_n4.mono fun addr h => by subst h; unfold DBKZLoopMod InRange; exact Or.inr (Or.inr (Or.inl ⟨by have := dlay.enumEnd_eq; have := dlay.sbEnd_eq; simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at *; omega, by omega⟩))
    have hst4 : DBKZStatic dlay n4 := dbkzStatic_of_loopMod hst3 hmem_s3_n4_loop
    have hlt_db16 : ∀ addr, addr < dlay.eb → addr ≠ dlay.db + 16 := fun addr h => by
      have := dlay.enumEnd_eq; simp only [DBKZLayout.db] at *; omega
    obtain ⟨sf, Rf, MUf, Df, swr, rf, hphi_rf, hpcf, hregsf, hstf, hmemf, htRemf, hlatf, hinvf, hfwdf, hrowsf, hBf, hDf, hMUf⟩ :=
      ih (a + 1) R_next MU_next D_next n4 (by omega) hpcn4 hregs_n4 hst4
        ((hmem_s3_n4 _ (by omega) (by omega)).trans htRem3)
        (by rw [rdW_of_mem_eq hmn4, hwn3, hx7_n2])
        hlat_next_B0 hinv_next hrows_next hfwd_next
        (fun r c hr hc => (getS_congr fun j hj => hmem_s3_n4 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db16 _ (bAddr_lt_eb dlay hr hc hj))).trans (hB3 r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_s3_n4 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db16 _ (dAddr_lt_eb dlay hj hw))).trans (hD3 j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_s3_n4 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db16 _ (by
          exact lt_of_lt_of_le (dlay.muAddr_add_lt_sb hi hij hw) dlay.sb_le_sbEnd))).trans (hMU3 i j hi hij))
    have r_c7 : GuardedRunsLe regions s c7 22 22 :=
      (((((((rc0.thenDo (GuardedRunsLe.of_exact rc1)).thenDo (GuardedRunsLe.of_exact rc2)).thenDo
        (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo
        (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo
        (GuardedRunsLe.of_exact rc7)).mono (by omega) (by omega)
    have r_e3 : GuardedRunsLe regions s1 e3 18 18 :=
      (((re0.thenDo (GuardedRunsLe.of_exact re1)).thenDo (GuardedRunsLe.of_exact re2)).thenDo
        (GuardedRunsLe.of_exact re3)).mono (by omega) (by omega)
    have r_n4 : GuardedRunsLe regions s3 n4 19 19 :=
      ((((rn0.thenDo (GuardedRunsLe.of_exact rn1)).thenDo (GuardedRunsLe.of_exact rn2)).thenDo
        (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact rn4)).mono (by omega) (by omega)
    have hcy_split : cyFPLLL k (2 * sw0 + k) = cyFPLLL k k + 2 * sw0 * cyIter k := by
      unfold cyFPLLL; rw [Nat.add_mul]; omega
    have r_step : GuardedRunsLe regions s n4 (cyDBFwdBase aBoundP k BuP + 2 * sw0 * cyIter k)
        (cyDBFwdBase aBoundP k BuP + 2 * sw0 * cyIter k) :=
      ((((((r_c7.thenDo r_en).thenDo r_e3).thenDo r_eu).thenDo (GuardedRunsLe.of_exact rf0)).thenDo r_lll).thenDo r_n4).mono
        (by unfold cyDBFwdBase; rw [hcy_split]; omega) (by unfold cyDBFwdBase; rw [hcy_split]; omega)
    have hphi_tot : (p.d_swap_den : Int) ^ (sw0 + swr) * lllPhi (gramMat Rf) ≤
        (p.d_swap_num : Int) ^ (sw0 + swr) * ((2 : Int) ^ ((rem + 1) * phiIncBits) * lllPhi (gramMat R)) := by
      have hcomp := phi_step_compose hphi_step0 hphi_rf
      rw [show (rem + 1) * phiIncBits = phiIncBits + rem * phiIncBits by ring]
      exact hcomp
    exact ⟨sf, Rf, MUf, Df, sw0 + swr,
      (r_step.thenDo rf).mono
        (by rw [show 2 * (sw0 + swr) * cyIter k = 2 * sw0 * cyIter k + 2 * swr * cyIter k by ring,
                show (rem + 1) * cyDBFwdBase aBoundP k BuP = cyDBFwdBase aBoundP k BuP + rem * cyDBFwdBase aBoundP k BuP by ring]; omega)
        (by rw [show 2 * (sw0 + swr) * cyIter k = 2 * sw0 * cyIter k + 2 * swr * cyIter k by ring,
                show (rem + 1) * cyDBFwdBase aBoundP k BuP = cyDBFwdBase aBoundP k BuP + rem * cyDBFwdBase aBoundP k BuP by ring]; omega),
      hphi_tot,
      hpcf, hregsf, hstf, ((hmem_s_s1.trans hmem_s1_s2).trans (hmem_s2_s3.trans hmem_s3_n4_loop)).trans hmemf,
      htRemf, hlatf, hinvf, hfwdf, hrowsf, hBf, hDf, hMUf⟩

-- =====================================================================
-- 7. Backward Dual Sweep `db_bwd_lp` (`2717..2795` -> `2796`)
-- =====================================================================

private theorem db_bwd_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {aBoundP aBoundD : Nat → Nat} {maxSwaps BuP BuD PhiP UinitD MinitD : Nat} {η : ℝ}
    (hkGt : DBKZ_K < k) (hA : DBKZMainArith p B0 aBoundP aBoundD maxSwaps BuP BuD PhiP UinitD MinitD η)
    (R_start : Fin k → Fin k → Int) (tRem : Nat) :
    ∀ (rem idx : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      idx + rem = k - (DBKZ_K - 1) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_bwd_lp) →
      FPRegs dlay.toFPLayout s →
      DBKZStatic dlay s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 tRem →
      rdW s (dlay.db + 16) = BitVec.ofNat 64 idx →
      SameRowLat R B0 →
      FPCholeskyInv R MU D k FP_P p.alpha →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      BackwardSweep (hEff η) (DBKZ_K - 1) idx (rowToCol R_start) (rowToCol R) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (sw : Nat),
        GuardedRunsLe regions s sf
          (rem * cyDBBwdBase aBoundD k BuD + 2 * sw * cyIter k + 18)
          (rem * cyDBBwdBase aBoundD k BuD + 2 * sw * cyIter k + 18) ∧
        (p.d_swap_den : Int) ^ sw * lllPhi (gramMat Rf) ≤
          (p.d_swap_num : Int) ^ sw * ((2 : Int) ^ (rem * phiIncBits) * lllPhi (gramMat R)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_tour_next) ∧
        FPRegs dlay.toFPLayout sf ∧
        DBKZStatic dlay sf ∧
        MemExcept s sf (DBKZLoopMod dlay) ∧
        rdW sf (dlay.db + 8) = BitVec.ofNat 64 tRem ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        BackwardSweep (hEff η) (DBKZ_K - 1) (k - (DBKZ_K - 1)) (rowToCol R_start) (rowToCol Rf) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hkK : DBKZ_K ≤ k := by omega
  have hkN := dlay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by have := p.hN_lt; omega
  have hK_lt : DBKZ_K < 2048 := by have := hA.hDualOff_le; omega
  have hk_lt63 : k < 2 ^ 63 := by have := p.hN_lt; omega
  have hLB_le_W : FP_L_B ≤ FP_L_W := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb2r := dlay.dbHdr_ok.toRead.word (show 2 < 24 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 24 by decide)
  intro rem
  induction rem with
  | zero =>
    intro idx R MU D s hir hpc hregs hst htRem hidx hlat hinv hrowsR hbwd hB hD hMU
    obtain ⟨c0, rc0, hpcc0, hmc0, hx5_c0, hrc0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2717)
      (by omega) hN_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc hregs
      dec_2717 dec_2718 dec_2719 dec_2720 dec_2721 dec_2722 dec_2723 dec_2724 dec_2725 dec_2726
    obtain ⟨c1, rc1, hpcc1, hmc1, hx7_c1, hrc1⟩ := step_ld_ex (idx := 2727) (addr := dlay.db + 16)
      (by omega) hpcc0 dec_2727
      (by rw [hx5_c0, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx28_c2, hrc2⟩ := step_li_nat_ex (idx := 2728) (rd := .x28) (rd_nat := DBKZ_K - 1)
      (by omega) hpcc1 dec_2728 (by decide) (by unfold DBKZ_K; decide) (by omega)
    obtain ⟨c3, rc3, hpcc3, hmc3, hx28_c3, hrc3⟩ := step_sub_nat_ex (idx := 2729) (rd := .x28)
      (by omega) hpcc2 dec_2729
      ((hrc2 .x8 (by decide)).trans ((hrc1 .x8 (by decide)).trans ((hrc0 .x8 (by decide) (by decide)).trans hregs.hx8)))
      hx28_c2 (by omega) (by omega) (by decide)
    have hx7_c3 : c3.getReg .x7 = BitVec.ofNat 64 idx :=
      (hrc3 .x7 (by decide)).trans ((hrc2 .x7 (by decide)).trans (hx7_c1.trans ((rdW_of_mem_eq hmc0 _).trans hidx)))
    obtain ⟨c4, rc4, hpcc4, hmc4, hrc4⟩ := step_bge_ex (idx := 2730) (target := 2796)
      (by omega) hpcc3 dec_2730
      (Or.inl ⟨by rw [hx7_c3, hx28_c3, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 2730) (off := 264) (target := 2796) (by decide) (by omega)⟩)
    have hmc4_s : c4.mem = s.mem := hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmc0)))
    have hregs4 : FPRegs dlay.toFPLayout c4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrc4 r).trans ((hrc3 r hne.2.2.2).trans ((hrc2 r hne.2.2.2).trans ((hrc1 r hne.2.2.1).trans (hrc0 r hne.1 hne.2.1))))) hregs
    have r_all : GuardedRunsLe regions s c4 18 18 :=
      ((((rc0.thenDo (GuardedRunsLe.of_exact rc1)).thenDo (GuardedRunsLe.of_exact rc2)).thenDo
        (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).mono (by omega) (by omega)
    refine ⟨c4, R, MU, D, 0, r_all.mono (by omega) (by omega),
      by simp only [pow_zero, one_mul, Nat.zero_mul, Int.one_pow]; omega,
      hpcc4, hregs4,
      dbkzStatic_of_loopMod hst (MemExcept.of_mem_eq hmc4_s _), MemExcept.of_mem_eq hmc4_s _,
      by rw [rdW_of_mem_eq hmc4_s]; exact htRem, hlat, hinv, by simpa [show idx = k - (DBKZ_K - 1) by omega] using hbwd,
      hrowsR,
      fun r c hr hc => by rw [getS_of_mem_eq hmc4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hmc4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hmc4_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro idx R MU D s hir hpc hregs hst htRem hidx hlat hinv hrowsR hbwd hB hD hMU
    set a : Nat := k - DBKZ_K - idx
    have haK : a + DBKZ_K ≤ k := by omega
    have hidxK : idx + DBKZ_K ≤ k := by omega
    -- 2717..2734: calc_db, load idx, test idx < k - (K - 1), a = k - K - idx, JAL fp_dual_setup -> ret 2735
    obtain ⟨c0, rc0, hpcc0, hmc0, hx5_c0, hrc0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2717)
      (by omega) hN_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc hregs
      dec_2717 dec_2718 dec_2719 dec_2720 dec_2721 dec_2722 dec_2723 dec_2724 dec_2725 dec_2726
    obtain ⟨c1, rc1, hpcc1, hmc1, hx7_c1, hrc1⟩ := step_ld_ex (idx := 2727) (addr := dlay.db + 16)
      (by omega) hpcc0 dec_2727
      (by rw [hx5_c0, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx28_c2, hrc2⟩ := step_li_nat_ex (idx := 2728) (rd := .x28) (rd_nat := DBKZ_K - 1)
      (by omega) hpcc1 dec_2728 (by decide) (by unfold DBKZ_K; decide) (by omega)
    obtain ⟨c3, rc3, hpcc3, hmc3, hx28_c3, hrc3⟩ := step_sub_nat_ex (idx := 2729) (rd := .x28)
      (by omega) hpcc2 dec_2729
      ((hrc2 .x8 (by decide)).trans ((hrc1 .x8 (by decide)).trans ((hrc0 .x8 (by decide) (by decide)).trans hregs.hx8)))
      hx28_c2 (by omega) (by omega) (by decide)
    have hx7_c3 : c3.getReg .x7 = BitVec.ofNat 64 idx :=
      (hrc3 .x7 (by decide)).trans ((hrc2 .x7 (by decide)).trans (hx7_c1.trans ((rdW_of_mem_eq hmc0 _).trans hidx)))
    obtain ⟨c4, rc4, hpcc4, hmc4, hrc4⟩ := step_bge_ex (idx := 2730) (target := 2731)
      (by omega) hpcc3 dec_2730
      (Or.inr ⟨by rw [hx7_c3, hx28_c3, bv64_slt_true_of_lt (by omega) (by omega)], rfl⟩)
    obtain ⟨c5, rc5, hpcc5, hmc5, hx29_c5, hrc5⟩ := step_li_nat_ex (idx := 2731) (rd := .x29) (rd_nat := DBKZ_K)
      (by omega) hpcc4 dec_2731 (by decide) (by unfold DBKZ_K; decide) hK_lt
    have hx8_c5 : c5.getReg .x8 = BitVec.ofNat 64 k :=
      (hrc5 .x8 (by decide)).trans ((hrc4 .x8).trans ((hrc3 .x8 (by decide)).trans
        ((hrc2 .x8 (by decide)).trans ((hrc1 .x8 (by decide)).trans ((hrc0 .x8 (by decide) (by decide)).trans hregs.hx8)))))
    obtain ⟨c6, rc6, hpcc6, hmc6, hx29_c6, hrc6⟩ := step_sub_nat_ex (idx := 2732) (rd := .x29)
      (by omega) hpcc5 dec_2732 hx8_c5 hx29_c5 hkK (by omega) (by decide)
    obtain ⟨c7, rc7, hpcc7, hmc7, hx10_c7, hrc7⟩ := step_sub_nat_ex (idx := 2733) (rd := .x10)
      (by omega) hpcc6 dec_2733 hx29_c6
      ((hrc6 .x7 (by decide)).trans ((hrc5 .x7 (by decide)).trans ((hrc4 .x7).trans hx7_c3)))
      (by omega) (by omega) (by decide)
    obtain ⟨c8, rc8, hpcc8, hmc8, hx1_c8, hrc8⟩ := step_jal_ex (idx := 2734) (target := lbl_fp_dual_setup)
      (by omega) hpcc7 dec_2734
      (pc_jal_bwd (idx := 2734) (off := 2094280) (target := 2016) (by decide) (by decide) (by omega) (by simp [lbl_fp_dual_setup]))
      (by decide)
    have hmc8_s : c8.mem = s.mem :=
      hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmc0)))))))
    have hregs8 : FPRegs dlay.toFPLayout c8 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x10 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrc8 r hne.2.2.2.2.2.2).trans ((hrc7 r hne.2.2.2.2.2.1).trans ((hrc6 r hne.2.2.2.2.1).trans
        ((hrc5 r hne.2.2.2.2.1).trans ((hrc4 r).trans ((hrc3 r hne.2.2.2.1).trans ((hrc2 r hne.2.2.2.1).trans
          ((hrc1 r hne.2.2.1).trans (hrc0 r hne.1 hne.2.1))))))))) hregs
    have hds_all := hA.hdual_setup R MU D a hkGt haK hlat hinv
    obtain ⟨s1, r_ds, hpc1, hregs1, hmem1, hdmu1, hdd1⟩ :=
      run_fp_dual_setup dlay hkK MU D haK hds_all.1 (by omega) hpcc8 hx1_c8
        ((hrc8 .x10 (by decide)).trans hx10_c7) hregs8
        (dbkzStatic_of_loopMod hst (MemExcept.of_mem_eq hmc8_s _)).hptrs
        (fun u v hu hv => by rw [getS_of_mem_eq hmc8_s]; exact hMU (a + u) (a + v) (by omega) (by omega))
        (fun t ht => by rw [getS_of_mem_eq hmc8_s]; exact hD (a + t) (by omega))
    have hmem_s_s1 : MemExcept s s1 (DBKZLoopMod dlay) :=
      (MemExcept.of_mem_eq hmc8_s _).trans (hmem1.mono fun _ h => dualSetupMod_to_dbkzLoopMod dlay h)
    have hst1 : DBKZStatic dlay s1 := dbkzStatic_of_loopMod hst hmem_s_s1
    have htRem1 : rdW s1 (dlay.db + 8) = BitVec.ofNat 64 tRem :=
      (hmem1 _ (by omega) (not_dualSetupMod_db_ctl dlay (Or.inl rfl))).trans ((rdW_of_mem_eq hmc8_s _).trans htRem)
    have hidx1 : rdW s1 (dlay.db + 16) = BitVec.ofNat 64 idx :=
      (hmem1 _ (by omega) (not_dualSetupMod_db_ctl dlay (Or.inr rfl))).trans ((rdW_of_mem_eq hmc8_s _).trans hidx)
    have hB1 : ∀ r c (hr : r < k) (hc : c < k), getS s1 (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩ :=
      b_mem_of_dualSetupMod dlay hmem1 (fun r c hr hc => by rw [getS_of_mem_eq hmc8_s]; exact hB r c hr hc)
    -- 2735..2764: switch to dual regs, call fp_enum_block(0, K) on dualEnumLayout -> ret 2765
    obtain ⟨sw1, r_sw, hpc_sw, hm_sw, hdregs_sw⟩ :=
      db_switch_to_dual_regs dlay p hkK hA.hLB_lt hA.hLBtmp_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt hA.hDualOff_le
        hpc1 hregs1 hst1.hptrs
    obtain ⟨sw2, r_sw2, hpc_sw2, hm_sw2, hx10_sw2, hr_sw2⟩ := step_li_nat_ex (idx := 2762) (rd := .x10) (rd_nat := 0)
      (by omega) hpc_sw dec_2762 (by decide) rfl (by decide)
    obtain ⟨sw3, r_sw3, hpc_sw3, hm_sw3, hx11_sw3, hr_sw3⟩ := step_li_nat_ex (idx := 2763) (rd := .x11) (rd_nat := DBKZ_K)
      (by omega) hpc_sw2 dec_2763 (by decide) (by unfold DBKZ_K; decide) hK_lt
    obtain ⟨sw4, r_sw4, hpc_sw4, hm_sw4, hx1_sw4, hr_sw4⟩ := step_jal_ex (idx := 2764) (target := lbl_fp_enum_block)
      (by omega) hpc_sw3 dec_2764
      (pc_jal_bwd (idx := 2764) (off := 2091380) (target := 1321) (by decide) (by decide) (by omega) (by simp [lbl_fp_enum_block]))
      (by decide)
    have hm_sw4_s1 : sw4.mem = s1.mem := hm_sw4.trans (hm_sw3.trans (hm_sw2.trans hm_sw))
    have hdregs_sw4 : FPRegs (dlay.dualEnumLayout hkK).toFPLayout sw4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr_sw4 r hne.2.2).trans ((hr_sw3 r hne.2.1).trans (hr_sw2 r hne.1))) hdregs_sw
    obtain ⟨s2, bestX, r_en, hpc2, hdregs2, hmem2, hptrs_den2, hbx2, hnz_bx, hmin_bx⟩ :=
      run_fp_enum_block (dlay.dualEnumLayout hkK) (fpDualMU MU a) (fpDualD D a)
        (a := 0) (b := DBKZ_K) (ret := 2765) (aBound := aBoundD) le_rfl (by omega) hds_all.2.1
        hpc_sw4 hdregs_sw4 hx1_sw4
        ((hr_sw4 .x10 (by decide)).trans ((hr_sw3 .x10 (by decide)).trans hx10_sw2))
        ((hr_sw4 .x11 (by decide)).trans hx11_sw3)
        (by rw [getS_of_mem_eq hm_sw4_s1, dlay.dualEnumLayout_slot hkK 20]; exact hst1.hdtone)
        (fun j hj => by rw [getS_of_mem_eq hm_sw4_s1, Nat.zero_add, dlay.dualEnumLayout_dAddr hkK]; exact hdd1 j (by omega))
        (fun i j hi hij => by rw [getS_of_mem_eq hm_sw4_s1, Nat.zero_add, Nat.zero_add, dlay.dualEnumLayout_muAddr hkK]; exact hdmu1 i (by omega) j hij)
    simp only [Nat.sub_zero] at r_en hbx2 hnz_bx hmin_bx
    have hmem_s1_s2 : MemExcept s1 s2 (DBKZLoopMod dlay) :=
      (MemExcept.of_mem_eq hm_sw4_s1 _).trans (hmem2.mono fun _ h => dualEnumAllMod_to_dbkzLoopMod dlay hkK h)
    have hst2 : DBKZStatic dlay s2 := dbkzStatic_of_loopMod hst1 hmem_s1_s2
    have htRem2 : rdW s2 (dlay.db + 8) = BitVec.ofNat 64 tRem :=
      (hmem2 _ (by omega) (not_dualEnumAllMod_db dlay hkK (by decide))).trans ((rdW_of_mem_eq hm_sw4_s1 _).trans htRem1)
    have hidx2 : rdW s2 (dlay.db + 16) = BitVec.ofNat 64 idx :=
      (hmem2 _ (by omega) (not_dualEnumAllMod_db dlay hkK (by decide))).trans ((rdW_of_mem_eq hm_sw4_s1 _).trans hidx1)
    have hB2 : ∀ r c (hr : r < k) (hc : c < k), getS s2 (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩ :=
      b_mem_of_dualEnumAllMod dlay hkK hmem2 (fun r c hr hc => by rw [getS_of_mem_eq hm_sw4_s1]; exact hB1 r c hr hc)
    -- 2765..2780: restore orig s-regs, load idx, a = k - K - idx, JAL fp_euclid_dual -> ret 2781
    obtain ⟨rs0, r_rs, hpc_rs, hm_rs, hx5_rs, hregs_rs⟩ :=
      db_restore_orig_regs dlay hkK hA.hDualOff_le hpc2 hdregs2 hst2.hptrs
    obtain ⟨rs1, r_rs1, hpc_rs1, hm_rs1, hx7_rs1, hr_rs1⟩ := step_ld_ex (idx := 2776) (addr := dlay.db + 16)
      (by omega) hpc_rs dec_2776
      (by rw [hx5_rs, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨rs2, r_rs2, hpc_rs2, hm_rs2, hx29_rs2, hr_rs2⟩ := step_li_nat_ex (idx := 2777) (rd := .x29) (rd_nat := DBKZ_K)
      (by omega) hpc_rs1 dec_2777 (by decide) (by unfold DBKZ_K; decide) hK_lt
    obtain ⟨rs3, r_rs3, hpc_rs3, hm_rs3, hx29_rs3, hr_rs3⟩ := step_sub_nat_ex (idx := 2778) (rd := .x29)
      (by omega) hpc_rs2 dec_2778
      ((hr_rs2 .x8 (by decide)).trans ((hr_rs1 .x8 (by decide)).trans hregs_rs.hx8)) hx29_rs2 hkK (by omega) (by decide)
    obtain ⟨rs4, r_rs4, hpc_rs4, hm_rs4, hx10_rs4, hr_rs4⟩ := step_sub_nat_ex (idx := 2779) (rd := .x10)
      (by omega) hpc_rs3 dec_2779 hx29_rs3
      ((hr_rs3 .x7 (by decide)).trans ((hr_rs2 .x7 (by decide)).trans (hx7_rs1.trans ((rdW_of_mem_eq hm_rs _).trans hidx2))))
      (by omega) (by omega) (by decide)
    obtain ⟨rs5, r_rs5, hpc_rs5, hm_rs5, hx1_rs5, hr_rs5⟩ := step_jal_ex (idx := 2780) (target := lbl_fp_euclid_dual)
      (by omega) hpc_rs4 dec_2780
      (pc_jal_bwd (idx := 2780) (off := 2095460) (target := 2357) (by decide) (by decide) (by omega) (by simp [lbl_fp_euclid_dual]))
      (by decide)
    have hm_rs5_s2 : rs5.mem = s2.mem := hm_rs5.trans (hm_rs4.trans (hm_rs3.trans (hm_rs2.trans (hm_rs1.trans hm_rs))))
    have hregs_rs5 : FPRegs dlay.toFPLayout rs5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x29 ∧ r ≠ .x10 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr_rs5 r hne.2.2.2).trans ((hr_rs4 r hne.2.2.1).trans ((hr_rs3 r hne.2.1).trans ((hr_rs2 r hne.2.1).trans (hr_rs1 r hne.1))))) hregs_rs
    have hdeu := hA.hdual_euclid R MU D bestX a haK hkGt hlat hinv hnz_bx hmin_bx
    let y : Fin k → ℝ := dualVecOfU R a DBKZ_K haK (fun t => (bestX (DBKZ_K - 1 - t) : ℝ))
    have hy_dot : ∀ r < DBKZ_K, dualDot y (fromFinRow k R) (a + r) = (bestX (DBKZ_K - 1 - r) : ℝ) := fun r hr => by
      unfold dualDot
      have h1 := (dualVecOfU_dot_row haK hinv.hdet (fun t => (bestX (DBKZ_K - 1 - t) : ℝ))).2 r hr
      refine (Finset.sum_congr rfl fun c _ => ?_).trans h1
      simp only [y, fromFinRow, show a + r < k by omega, c.isLt, and_self, dite_true, Fin.eta]
    obtain ⟨s3, g, B_eu, r_deu, hpc3, hregs3, hmem3, hblk_eu, hgnz, hdot0_eu, hdotL_eu, hbm_eu, hB3⟩ :=
      run_fp_euclid_dual dlay hkK (fromFinRow k R) bestX y (a := a) (Uinit := UinitD) (Minit := MinitD) (Bu := BuD) (ret := 2781)
        haK p.hLB_pos hLB_le_W hA.hLB_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt hA.hUD_lt hA.hUD_Bu hA.hPhiD_fit (by omega)
        hnz_bx hdeu.1 hds_all.2.2 hy_dot hpc_rs5 hregs_rs5
        (dbkzStatic_of_loopMod hst2 (MemExcept.of_mem_eq hm_rs5_s2 _)).hptrs
        (by rw [rdW_of_mem_eq hm_rs5_s2, ← dlay.dualEnumLayout_eb hkK]; exact hptrs_den2.hpbx)
        hx1_rs5 ((hr_rs5 .x10 (by decide)).trans hx10_rs4)
        (fun t ht => by rw [rdW_of_mem_eq hm_rs5_s2]; exact hbx2 t ht)
        (fun row hrow c hc => by rw [getS_of_mem_eq hm_rs5_s2]; simp only [fromFinRow, hrow, hc, and_self, dite_true]; exact hB2 row c hrow hc)
    let R_eu : Fin k → Fin k → Int := toFinRow k B_eu
    have hblk_R : SameRowBlock a DBKZ_K R R_eu := by simpa only [toFinRow_fromFinRow] using hblk_eu
    have hdot_congr : ∀ r < DBKZ_K,
        dualDot y (fun row c => if h : row < k ∧ c < k then R_eu ⟨row, h.1⟩ ⟨c, h.2⟩ else 0) (a + r) =
          dualDot y B_eu (a + r) := fun r hr => by
      unfold dualDot
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [R_eu, toFinRow, show a + r < k by omega, c.isLt, and_self, dite_true]
    have hstep_eu : BlockStep (hEff η) (DBKZ_K - 1) (k - DBKZ_K - idx) (k - (idx + 1)) (k - idx) (k - (idx + DBKZ_K))
        (rowToCol R) (rowToCol R_eu) :=
      dual_blockStep_of_fp_enum_euclid hidxK hinv hA.hη0 hA.hη1 hblk_R hgnz
        (fun r hr => (hdot_congr r (by omega)).trans (hdot0_eu r hr))
        ((hdot_congr (DBKZ_K - 1) (by omega)).trans hdotL_eu)
        hmin_bx hdeu.2.1 hdeu.2.2
    have hmem_s2_s3 : MemExcept s2 s3 (DBKZLoopMod dlay) :=
      (MemExcept.of_mem_eq hm_rs5_s2 _).trans (hmem3.mono fun _ h => primalEuclidMod_to_dbkzLoopMod dlay haK h)
    have hst3 : DBKZStatic dlay s3 := dbkzStatic_of_loopMod hst2 hmem_s2_s3
    have htRem3 : rdW s3 (dlay.db + 8) = BitVec.ofNat 64 tRem :=
      (hmem3 _ (by omega) (not_primalEuclidMod_db_ctl dlay haK (Or.inl rfl))).trans ((rdW_of_mem_eq hm_rs5_s2 _).trans htRem2)
    have hidx3 : rdW s3 (dlay.db + 16) = BitVec.ofNat 64 idx :=
      (hmem3 _ (by omega) (not_primalEuclidMod_db_ctl dlay haK (Or.inr rfl))).trans ((rdW_of_mem_eq hm_rs5_s2 _).trans hidx2)
    -- 2781: JAL fplll_run -> ret 2782
    obtain ⟨f0, rf0, hpcf0, hmf0, hx1_f0, hrf0⟩ := step_jal_ex (idx := 2781) (target := lbl_fplll_run)
      (by omega) hpc3 dec_2781
      (pc_jal_bwd (idx := 2781) (off := 2089896) (target := 967) (by decide) (by decide) (by omega) (by simp [lbl_fplll_run]))
      (by decide)
    have hregs_f0 : FPRegs dlay.toFPLayout f0 := FPRegs.of_sregs (fun r hr =>
      hrf0 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs3
    have hdet_eu : (Matrix.of R_eu).det ≠ 0 := by
      have hR_det : (rowToCol R).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hinv.hdet
      obtain ⟨U, hU, hEq⟩ := hblk_R.exists_blockUnimodular hR_det
      have h1 : (rowToCol R_eu).det ≠ 0 := by rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR_det
      rwa [← Matrix.det_transpose]
    have hbm_eu' : blockMax k a (fromFinRow k R_eu) ≤ 3 ^ BuD * UinitD * MinitD := by
      have heq : blockMax k a (fromFinRow k R_eu) = blockMax k a B_eu := by
        unfold blockMax rowMax
        refine Finset.sup_congr rfl fun t ht => Finset.sup_congr rfl fun c hc => ?_
        have htK := Finset.mem_range.mp ht; have hck := Finset.mem_range.mp hc
        simp only [fromFinRow, R_eu, toFinRow, show a + t < k by omega, hck, and_self, dite_true]
      rw [heq]; exact hbm_eu
    have hrows_eu : ∀ r (hr : r < k), a ≤ r → r < a + DBKZ_K → rowSqQ R_eu r hr ≤ (2 : ℚ) ^ 605 := fun r hr hle1 hle2 => by
      have hbmr : blockMax k a (fromFinRow k R_eu) ≤ 2 ^ 298 := hbm_eu'.trans hA.hDualIns_le
      have hrm : rowMax k (fromFinRow k R_eu) r ≤ 2 ^ 298 := by
        have h1 := rowMax_le_blockMax (k := k) (a := a) (t := r - a) (B := fromFinRow k R_eu) (by omega)
        rw [show a + (r - a) = r by omega] at h1
        exact h1.trans hbmr
      have h1 := rowSqQ_le_of_rowMax' (hkN.trans (by decide : FP_N ≤ 512)) hr hrm
      calc rowSqQ R_eu r hr ≤ (512 : ℚ) * ((2 ^ 298 : Nat) : ℚ) ^ 2 := h1
        _ = (2 : ℚ) ^ 605 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (512 : ℚ) = (2 : ℚ) ^ 9 by norm_num, ← pow_mul, ← pow_add]
    have hbD_pos_eu : bD (gramMat R_eu) a = bD (gramMat R) a :=
      bD_eq_outside_block haK hinv.hdet hblk_R (Or.inl le_rfl)
    have hbD_out_eu : ∀ t, (t ≤ a ∨ a + DBKZ_K ≤ t) → bD (gramMat R_eu) t ≤ bD (gramMat R) t := fun t ht =>
      le_of_eq (bD_eq_outside_block haK hinv.hdet hblk_R ht)
    have hphi_ins := lllPhi_insert_le (hkN.trans (by decide : FP_N ≤ 512)) hA.halpha_le1353 hinv hdet_eu hrows_eu haK le_rfl hbD_pos_eu hbD_out_eu
    have hpost_lll := hA.hpost_dual_lll R R_eu MU D a hkGt haK hlat hinv hblk_R hbm_eu'
    obtain ⟨s4, R_next, MU_next, D_next, sw0, r_lll, hphi_lll, hpc4, hregs4, hmem4, hlat_next, hbD_next, hinv_next, _, hrows_next, _, hB4, hD4, hMU4⟩ :=
      run_fplll_run dlay.toFPLayout p R_eu (maxSwaps := maxSwaps) (ret := 2782) (by omega) (by omega)
        hdet_eu hpost_lll.1 hpost_lll.2 hpcf0 hx1_f0 hregs_f0
        (by rw [getS_of_mem_eq hmf0]; exact hst3.htone)
        (fun r c hr hc => by rw [getS_of_mem_eq hmf0]; exact hB3 r hr c hc)
    have hphi_step0 : (p.d_swap_den : Int) ^ sw0 * lllPhi (gramMat R_next) ≤
        (p.d_swap_num : Int) ^ sw0 * ((2 : Int) ^ phiIncBits * lllPhi (gramMat R)) :=
      hphi_lll.trans (mul_le_mul_of_nonneg_left hphi_ins (by positivity))
    have hmem_s3_s4 : MemExcept s3 s4 (DBKZLoopMod dlay) :=
      (MemExcept.of_mem_eq hmf0 _).trans (hmem4.mono fun _ h => fplllMod_to_dbkzLoopMod dlay h)
    have hst4 : DBKZStatic dlay s4 := dbkzStatic_of_loopMod hst3 hmem_s3_s4
    have htRem4 : rdW s4 (dlay.db + 8) = BitVec.ofNat 64 tRem :=
      (hmem4 _ (by omega) (not_fplllMod_db dlay)).trans ((rdW_of_mem_eq hmf0 _).trans htRem3)
    have hidx4 : rdW s4 (dlay.db + 16) = BitVec.ofNat 64 idx :=
      (hmem4 _ (by omega) (not_fplllMod_db dlay)).trans ((rdW_of_mem_eq hmf0 _).trans hidx3)
    have hR_det : (rowToCol R).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hinv.hdet
    have hstep_full : BlockStep (hEff η) (DBKZ_K - 1) (k - DBKZ_K - idx) (k - (idx + 1)) (k - idx) (k - (idx + DBKZ_K))
        (rowToCol R) (rowToCol R_next) :=
      BlockStep.comp_row_monotone_vol hR_det hstep_eu ⟨hlat_next.2, hlat_next.1⟩ (vol_le_of_bD_le hbD_next)
    have hbwd_next : BackwardSweep (hEff η) (DBKZ_K - 1) (idx + 1) (rowToCol R_start) (rowToCol R_next) :=
      BackwardSweep.succ hbwd (by simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by omega] using hstep_full)
    have hlat_next_B0 : SameRowLat R_next B0 :=
      sameRowLat_trans_db hlat_next (sameRowLat_trans_db (sameRowLat_of_sameRowBlock hblk_R) hlat)
    -- 2782..2795: calc_db, db+16 := idx + 1, J 2717
    obtain ⟨n0, rn0, hpcn0, hmn0, hx5_n0, hrn0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2782)
      (by omega) hN_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc4 hregs4
      dec_2782 dec_2783 dec_2784 dec_2785 dec_2786 dec_2787 dec_2788 dec_2789 dec_2790 dec_2791
    obtain ⟨n1, rn1, hpcn1, hmn1, hx7_n1, hrn1⟩ := step_ld_ex (idx := 2792) (addr := dlay.db + 16)
      (by omega) hpcn0 dec_2792
      (by rw [hx5_n0, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx7_n2, hrn2⟩ := step_addi_nat_ex (idx := 2793) (rd := .x7) (off := 1)
      (by omega) hpcn1 dec_2793 (hx7_n1.trans ((rdW_of_mem_eq hmn0 _).trans hidx4)) (by decide) rfl (by decide)
    obtain ⟨n3, rn3, hpcn3, hwn3, hfn3, hrn3⟩ := step_sd_ex (idx := 2794) (addr := dlay.db + 16)
      (by omega) hpcn2 dec_2794
      (by rw [(hrn2 .x5 (by decide)).trans ((hrn1 .x5 (by decide)).trans hx5_n0),
              show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (idx := 2795) (target := lbl_db_bwd_lp)
      (by omega) hpcn3 dec_2795
      (pc_jal_bwd (idx := 2795) (off := 2096840) (target := 2717) (by decide) (by decide) (by omega) (by simp [lbl_db_bwd_lp]))
    have hregs_n4 : FPRegs dlay.toFPLayout n4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r hne.2.2).trans ((hrn1 r hne.2.2).trans (hrn0 r hne.1 hne.2.1))))) hregs4
    have hmem_s4_n4 : MemExcept s4 n4 (fun addr => addr = dlay.db + 16) := fun addr ha hne => by
      rw [rdW_of_mem_eq hmn4, hfn3 addr ha hne, rdW_of_mem_eq (hmn2.trans (hmn1.trans hmn0))]
    have hmem_s4_n4_loop : MemExcept s4 n4 (DBKZLoopMod dlay) :=
      hmem_s4_n4.mono fun addr h => by subst h; unfold DBKZLoopMod InRange; exact Or.inr (Or.inr (Or.inl ⟨by have := dlay.enumEnd_eq; have := dlay.sbEnd_eq; simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at *; omega, by omega⟩))
    have hst5 : DBKZStatic dlay n4 := dbkzStatic_of_loopMod hst4 hmem_s4_n4_loop
    have hlt_db16 : ∀ addr, addr < dlay.eb → addr ≠ dlay.db + 16 := fun addr h => by
      have := dlay.enumEnd_eq; simp only [DBKZLayout.db] at *; omega
    obtain ⟨sf, Rf, MUf, Df, swr, rf, hphi_rf, hpcf, hregsf, hstf, hmemf, htRemf, hlatf, hinvf, hbwdf, hrowsf, hBf, hDf, hMUf⟩ :=
      ih (idx + 1) R_next MU_next D_next n4 (by omega) hpcn4 hregs_n4 hst5
        ((hmem_s4_n4 _ (by omega) (by omega)).trans htRem4)
        (by rw [rdW_of_mem_eq hmn4, hwn3, hx7_n2])
        hlat_next_B0 hinv_next hrows_next hbwd_next
        (fun r c hr hc => (getS_congr fun j hj => hmem_s4_n4 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db16 _ (bAddr_lt_eb dlay hr hc hj))).trans (hB4 r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_s4_n4 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db16 _ (dAddr_lt_eb dlay hj hw))).trans (hD4 j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_s4_n4 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db16 _ (by
          exact lt_of_lt_of_le (dlay.muAddr_add_lt_sb hi hij hw) dlay.sb_le_sbEnd))).trans (hMU4 i j hi hij))
    have r_c8 : GuardedRunsLe regions s c8 23 23 :=
      ((((((((rc0.thenDo (GuardedRunsLe.of_exact rc1)).thenDo (GuardedRunsLe.of_exact rc2)).thenDo
        (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo
        (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo
        (GuardedRunsLe.of_exact rc7)).thenDo (GuardedRunsLe.of_exact rc8)).mono (by omega) (by omega)
    have r_sw4 : GuardedRunsLe regions s1 sw4 40 40 :=
      (((r_sw.thenDo (GuardedRunsLe.of_exact r_sw2)).thenDo (GuardedRunsLe.of_exact r_sw3)).thenDo
        (GuardedRunsLe.of_exact r_sw4)).mono (by omega) (by omega)
    have r_rs5 : GuardedRunsLe regions s2 rs5 18 18 :=
      (((((r_rs.thenDo (GuardedRunsLe.of_exact r_rs1)).thenDo (GuardedRunsLe.of_exact r_rs2)).thenDo
        (GuardedRunsLe.of_exact r_rs3)).thenDo (GuardedRunsLe.of_exact r_rs4)).thenDo
        (GuardedRunsLe.of_exact r_rs5)).mono (by omega) (by omega)
    have r_n4 : GuardedRunsLe regions s4 n4 19 19 :=
      ((((rn0.thenDo (GuardedRunsLe.of_exact rn1)).thenDo (GuardedRunsLe.of_exact rn2)).thenDo
        (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact rn4)).mono (by omega) (by omega)
    have hcy_split : cyFPLLL k (2 * sw0 + k) = cyFPLLL k k + 2 * sw0 * cyIter k := by
      unfold cyFPLLL; rw [Nat.add_mul]; omega
    have r_step : GuardedRunsLe regions s n4 (cyDBBwdBase aBoundD k BuD + 2 * sw0 * cyIter k)
        (cyDBBwdBase aBoundD k BuD + 2 * sw0 * cyIter k) :=
      ((((((((r_c8.thenDo r_ds).thenDo r_sw4).thenDo r_en).thenDo r_rs5).thenDo r_deu).thenDo
        (GuardedRunsLe.of_exact rf0)).thenDo r_lll).thenDo r_n4).mono
        (by unfold cyDBBwdBase; rw [hcy_split]; omega) (by unfold cyDBBwdBase; rw [hcy_split]; omega)
    have hphi_tot : (p.d_swap_den : Int) ^ (sw0 + swr) * lllPhi (gramMat Rf) ≤
        (p.d_swap_num : Int) ^ (sw0 + swr) * ((2 : Int) ^ ((rem + 1) * phiIncBits) * lllPhi (gramMat R)) := by
      have hcomp := phi_step_compose hphi_step0 hphi_rf
      rw [show (rem + 1) * phiIncBits = phiIncBits + rem * phiIncBits by ring]
      exact hcomp
    exact ⟨sf, Rf, MUf, Df, sw0 + swr,
      (r_step.thenDo rf).mono
        (by rw [show 2 * (sw0 + swr) * cyIter k = 2 * sw0 * cyIter k + 2 * swr * cyIter k by ring,
                show (rem + 1) * cyDBBwdBase aBoundD k BuD = cyDBBwdBase aBoundD k BuD + rem * cyDBBwdBase aBoundD k BuD by ring]; omega)
        (by rw [show 2 * (sw0 + swr) * cyIter k = 2 * sw0 * cyIter k + 2 * swr * cyIter k by ring,
                show (rem + 1) * cyDBBwdBase aBoundD k BuD = cyDBBwdBase aBoundD k BuD + rem * cyDBBwdBase aBoundD k BuD by ring]; omega),
      hphi_tot,
      hpcf, hregsf, hstf, (((hmem_s_s1.trans hmem_s1_s2).trans (hmem_s2_s3.trans hmem_s3_s4)).trans hmem_s4_n4_loop).trans hmemf,
      htRemf, hlatf, hinvf, hbwdf, hrowsf, hBf, hDf, hMUf⟩

-- =====================================================================
-- 8. Tour Loop `db_tour_lp` (`2648..2809` -> `2810 = lbl_db_final_primal`)
-- =====================================================================

private theorem db_tour_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {aBoundP aBoundD : Nat → Nat} {maxSwaps BuP BuD PhiP UinitD MinitD : Nat} {η : ℝ}
    (hkGt : DBKZ_K < k) (hA : DBKZMainArith p B0 aBoundP aBoundD maxSwaps BuP BuD PhiP UinitD MinitD η)
    (R_init : Fin k → Fin k → Int) :
    ∀ (rem done : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      done + rem = dbkzTours k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_tour_lp) →
      FPRegs dlay.toFPLayout s →
      DBKZStatic dlay s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 rem →
      SameRowLat R B0 →
      FPCholeskyInv R MU D k FP_P p.alpha →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      DBKZRun (hEff η) (DBKZ_K - 1) done (rowToCol R_init) (rowToCol R) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (sw : Nat),
        GuardedRunsLe regions s sf
          (rem * cyDBTourBase aBoundP aBoundD k BuP BuD + 2 * sw * cyIter k + 16)
          (rem * cyDBTourBase aBoundP aBoundD k BuP BuD + 2 * sw * cyIter k + 16) ∧
        (p.d_swap_den : Int) ^ sw * lllPhi (gramMat Rf) ≤
          (p.d_swap_num : Int) ^ sw * ((2 : Int) ^ (rem * cyDBTourIns k * phiIncBits) * lllPhi (gramMat R)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_final_primal) ∧
        FPRegs dlay.toFPLayout sf ∧
        DBKZStatic dlay sf ∧
        MemExcept s sf (DBKZLoopMod dlay) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DBKZRun (hEff η) (DBKZ_K - 1) (dbkzTours k) (rowToCol R_init) (rowToCol Rf) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hkN := dlay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by have := p.hN_lt; omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb1r := dlay.dbHdr_ok.toRead.word (show 1 < 24 by decide)
  have hdb1w := dlay.dbHdr_ok.word (show 1 < 24 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 24 by decide)
  have htours_lt63 : dbkzTours k < 2 ^ 63 := by
    unfold dbkzTours
    have hk2 : k * k ≤ 512 * 512 := Nat.mul_le_mul (hkN.trans (by decide : FP_N ≤ 512)) (hkN.trans (by decide : FP_N ≤ 512))
    have h3 : k * k + 4094 ≤ 512 * 512 + 4094 := Nat.add_le_add_right hk2 4094
    have h4 : 512 * 512 + 4094 < 2 ^ 63 := by decide
    have h2 : (k * k + 4094) / 102 ≤ k * k + 4094 := Nat.div_le_self _ _
    omega
  have hlt_db_off : ∀ (off addr : Nat), addr < dlay.eb → addr ≠ dlay.db + off := fun off addr h => by
    have := dlay.enumEnd_eq; simp only [DBKZLayout.db] at *; omega
  intro rem
  induction rem with
  | zero =>
    intro done R MU D s hdr hpc hregs hst htRem hlat hinv hrowsR hrun hB hD hMU
    obtain ⟨c0, rc0, hpcc0, hmc0, hx5_c0, hrc0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2648)
      (by omega) hN_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc hregs
      dec_2648 dec_2649 dec_2650 dec_2651 dec_2652 dec_2653 dec_2654 dec_2655 dec_2656 dec_2657
    obtain ⟨c1, rc1, hpcc1, hmc1, hx7_c1, hrc1⟩ := step_ld_ex (idx := 2658) (addr := dlay.db + 8)
      (by omega) hpcc0 dec_2658
      (by rw [hx5_c0, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hrc2⟩ := step_bge_ex (idx := 2659) (target := 2810)
      (by omega) hpcc1 dec_2659
      (Or.inl ⟨by rw [getReg_x0, hx7_c1, rdW_of_mem_eq hmc0, htRem]; decide,
        pc_branch_fwd (idx := 2659) (off := 604) (target := 2810) (by decide) (by omega)⟩)
    have hmc2_s : c2.mem = s.mem := hmc2.trans (hmc1.trans hmc0)
    have hregs2 : FPRegs dlay.toFPLayout c2 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrc2 r).trans ((hrc1 r hne.2.2).trans (hrc0 r hne.1 hne.2.1))) hregs
    have r_all : GuardedRunsLe regions s c2 16 16 :=
      ((rc0.thenDo (GuardedRunsLe.of_exact rc1)).thenDo (GuardedRunsLe.of_exact rc2)).mono (by omega) (by omega)
    refine ⟨c2, R, MU, D, 0, r_all.mono (by omega) (by omega),
      by simp only [pow_zero, one_mul, Nat.zero_mul, Int.one_pow]; omega,
      hpcc2, hregs2,
      dbkzStatic_of_loopMod hst (MemExcept.of_mem_eq hmc2_s _), MemExcept.of_mem_eq hmc2_s _,
      hlat, hinv, by simpa [show done = dbkzTours k by omega] using hrun,
      hrowsR,
      fun r c hr hc => by rw [getS_of_mem_eq hmc2_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hmc2_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hmc2_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro done R MU D s hdr hpc hregs hst htRem hlat hinv hrowsR hrun hB hD hMU
    have hrem_lt63 : rem + 1 < 2 ^ 63 := by omega
    -- 2648..2660: calc_db, load rem+1, BGE not taken, SD x0 16(db)
    obtain ⟨c0, rc0, hpcc0, hmc0, hx5_c0, hrc0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2648)
      (by omega) hN_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc hregs
      dec_2648 dec_2649 dec_2650 dec_2651 dec_2652 dec_2653 dec_2654 dec_2655 dec_2656 dec_2657
    obtain ⟨c1, rc1, hpcc1, hmc1, hx7_c1, hrc1⟩ := step_ld_ex (idx := 2658) (addr := dlay.db + 8)
      (by omega) hpcc0 dec_2658
      (by rw [hx5_c0, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hrc2⟩ := step_bge_ex (idx := 2659) (target := 2660)
      (by omega) hpcc1 dec_2659
      (Or.inr ⟨by rw [getReg_x0, hx7_c1, rdW_of_mem_eq hmc0, htRem,
                      show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
                      bv64_slt_true_of_lt (by omega) hrem_lt63], rfl⟩)
    obtain ⟨c3, rc3, hpcc3, hwc3, hfc3, hrc3⟩ := step_sd_ex (idx := 2660) (addr := dlay.db + 16)
      (by omega) hpcc2 dec_2660
      (by rw [(hrc2 .x5).trans ((hrc1 .x5 (by decide)).trans hx5_c0),
              show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    have hregs3 : FPRegs dlay.toFPLayout c3 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrc3 r).trans ((hrc2 r).trans ((hrc1 r hne.2.2).trans (hrc0 r hne.1 hne.2.1)))) hregs
    have hmem_s_c3 : MemExcept s c3 (fun addr => addr = dlay.db + 16) := fun addr ha hne => by
      rw [hfc3 addr ha hne, rdW_of_mem_eq (hmc2.trans (hmc1.trans hmc0))]
    have hmem_s_c3_loop : MemExcept s c3 (DBKZLoopMod dlay) :=
      hmem_s_c3.mono fun addr h => by subst h; unfold DBKZLoopMod InRange; exact Or.inr (Or.inr (Or.inl ⟨by have := dlay.enumEnd_eq; have := dlay.sbEnd_eq; simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at *; omega, by omega⟩))
    have hst_c3 : DBKZStatic dlay c3 := dbkzStatic_of_loopMod hst hmem_s_c3_loop
    -- Forward sweep
    obtain ⟨s1, R_mid, MU_mid, D_mid, sw_f, r_fwd, hphi_f, hpc1, hregs1, hst1, hmem1, htRem1, hlat_mid, hinv_mid, hfwd_mid, hrows_mid, hB1, hD1, hMU1⟩ :=
      db_fwd_lp dlay p B0 hkGt hA R (rem + 1) (k - DBKZ_K) 0 R MU D c3 (by omega) hpcc3 hregs3 hst_c3
        ((hmem_s_c3 _ (by omega) (by omega)).trans htRem)
        (by rw [hwc3, getReg_x0]) hlat hinv hrowsR (ForwardSweep.zero (rowToCol R))
        (fun r c hr hc => (getS_congr fun j hj => hmem_s_c3 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db_off 16 _ (bAddr_lt_eb dlay hr hc hj))).trans (hB r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_s_c3 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db_off 16 _ (dAddr_lt_eb dlay hj hw))).trans (hD j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_s_c3 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db_off 16 _ (by
          exact lt_of_lt_of_le (dlay.muAddr_add_lt_sb hi hij hw) dlay.sb_le_sbEnd))).trans (hMU i j hi hij))
    -- 2706..2716: db_bwd_init (calc_db, SD x0 16(db))
    obtain ⟨b0, rb0, hpcb0, hmb0, hx5_b0, hrb0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2706)
      (by omega) hN_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc1 hregs1
      dec_2706 dec_2707 dec_2708 dec_2709 dec_2710 dec_2711 dec_2712 dec_2713 dec_2714 dec_2715
    obtain ⟨b1, rb1, hpcb1, hwb1, hfb1, hrb1⟩ := step_sd_ex (idx := 2716) (addr := dlay.db + 16)
      (by omega) hpcb0 dec_2716
      (by rw [hx5_b0, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    have hregs_b1 : FPRegs dlay.toFPLayout b1 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrb1 r).trans (hrb0 r hne.1 hne.2)) hregs1
    have hmem_s1_b1 : MemExcept s1 b1 (fun addr => addr = dlay.db + 16) := fun addr ha hne => by
      rw [hfb1 addr ha hne, rdW_of_mem_eq hmb0]
    have hmem_s1_b1_loop : MemExcept s1 b1 (DBKZLoopMod dlay) :=
      hmem_s1_b1.mono fun addr h => by subst h; unfold DBKZLoopMod InRange; exact Or.inr (Or.inr (Or.inl ⟨by have := dlay.enumEnd_eq; have := dlay.sbEnd_eq; simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at *; omega, by omega⟩))
    have hst_b1 : DBKZStatic dlay b1 := dbkzStatic_of_loopMod hst1 hmem_s1_b1_loop
    -- Backward sweep
    obtain ⟨s2, R_end, MU_end, D_end, sw_b, r_bwd, hphi_b, hpc2, hregs2, hst2, hmem2, htRem2, hlat_end, hinv_end, hbwd_end, hrows_end, hB2, hD2, hMU2⟩ :=
      db_bwd_lp dlay p B0 hkGt hA R_mid (rem + 1) (k - (DBKZ_K - 1)) 0 R_mid MU_mid D_mid b1 (by omega) hpcb1 hregs_b1 hst_b1
        ((hmem_s1_b1 _ (by omega) (by omega)).trans htRem1)
        (by rw [hwb1, getReg_x0]) hlat_mid hinv_mid hrows_mid (BackwardSweep.zero (rowToCol R_mid))
        (fun r c hr hc => (getS_congr fun j hj => hmem_s1_b1 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db_off 16 _ (bAddr_lt_eb dlay hr hc hj))).trans (hB1 r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_s1_b1 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db_off 16 _ (dAddr_lt_eb dlay hj hw))).trans (hD1 j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_s1_b1 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db_off 16 _ (by
          exact lt_of_lt_of_le (dlay.muAddr_add_lt_sb hi hij hw) dlay.sb_le_sbEnd))).trans (hMU1 i j hi hij))
    have htour : DBKZTour (hEff η) (DBKZ_K - 1) (rowToCol R) (rowToCol R_end) :=
      ⟨rowToCol R_mid, by simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by decide] using hfwd_mid, hbwd_end⟩
    have hrun_next : DBKZRun (hEff η) (DBKZ_K - 1) (done + 1) (rowToCol R_init) (rowToCol R_end) :=
      DBKZRun.succ hrun htour
    -- 2796..2809: db_tour_next (calc_db, db+8 := rem, J 2648)
    obtain ⟨n0, rn0, hpcn0, hmn0, hx5_n0, hrn0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2796)
      (by omega) hN_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc2 hregs2
      dec_2796 dec_2797 dec_2798 dec_2799 dec_2800 dec_2801 dec_2802 dec_2803 dec_2804 dec_2805
    obtain ⟨n1, rn1, hpcn1, hmn1, hx7_n1, hrn1⟩ := step_ld_ex (idx := 2806) (addr := dlay.db + 8)
      (by omega) hpcn0 dec_2806
      (by rw [hx5_n0, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx7_n2, hrn2⟩ := step_addi_neg1_ex (idx := 2807)
      (by omega) hpcn1 dec_2807 (hx7_n1.trans ((rdW_of_mem_eq hmn0 _).trans htRem2)) (by omega) (by omega) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwn3, hfn3, hrn3⟩ := step_sd_ex (idx := 2808) (addr := dlay.db + 8)
      (by omega) hpcn2 dec_2808
      (by rw [(hrn2 .x5 (by decide)).trans ((hrn1 .x5 (by decide)).trans hx5_n0),
              show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1w.1 hdb1w.2.1 hdb1w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (idx := 2809) (target := lbl_db_tour_lp)
      (by omega) hpcn3 dec_2809
      (pc_jal_bwd (idx := 2809) (off := 2096508) (target := 2648) (by decide) (by decide) (by omega) (by simp [lbl_db_tour_lp]))
    have hregs_n4 : FPRegs dlay.toFPLayout n4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r hne.2.2).trans ((hrn1 r hne.2.2).trans (hrn0 r hne.1 hne.2.1))))) hregs2
    have hmem_s2_n4 : MemExcept s2 n4 (fun addr => addr = dlay.db + 8) := fun addr ha hne => by
      rw [rdW_of_mem_eq hmn4, hfn3 addr ha hne, rdW_of_mem_eq (hmn2.trans (hmn1.trans hmn0))]
    have hmem_s2_n4_loop : MemExcept s2 n4 (DBKZLoopMod dlay) :=
      hmem_s2_n4.mono fun addr h => by subst h; unfold DBKZLoopMod InRange; exact Or.inr (Or.inr (Or.inl ⟨by have := dlay.enumEnd_eq; have := dlay.sbEnd_eq; simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at *; omega, by omega⟩))
    have hst_n4 : DBKZStatic dlay n4 := dbkzStatic_of_loopMod hst2 hmem_s2_n4_loop
    obtain ⟨sf, Rf, MUf, Df, swr, rf, hphi_rf, hpcf, hregsf, hstf, hmemf, hlatf, hinvf, hrunf, hrowsf, hBf, hDf, hMUf⟩ :=
      ih (done + 1) R_end MU_end D_end n4 (by omega) hpcn4 hregs_n4 hst_n4
        (by rw [rdW_of_mem_eq hmn4, hwn3, hx7_n2, Nat.add_sub_cancel])
        hlat_end hinv_end hrows_end hrun_next
        (fun r c hr hc => (getS_congr fun j hj => hmem_s2_n4 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db_off 8 _ (bAddr_lt_eb dlay hr hc hj))).trans (hB2 r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_s2_n4 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db_off 8 _ (dAddr_lt_eb dlay hj hw))).trans (hD2 j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_s2_n4 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db_off 8 _ (by
          exact lt_of_lt_of_le (dlay.muAddr_add_lt_sb hi hij hw) dlay.sb_le_sbEnd))).trans (hMU2 i j hi hij))
    have r_c3 : GuardedRunsLe regions s c3 17 17 :=
      (((rc0.thenDo (GuardedRunsLe.of_exact rc1)).thenDo (GuardedRunsLe.of_exact rc2)).thenDo
        (GuardedRunsLe.of_exact rc3)).mono (by omega) (by omega)
    have r_b1 : GuardedRunsLe regions s1 b1 15 15 :=
      (rb0.thenDo (GuardedRunsLe.of_exact rb1)).mono (by omega) (by omega)
    have r_n4 : GuardedRunsLe regions s2 n4 19 19 :=
      ((((rn0.thenDo (GuardedRunsLe.of_exact rn1)).thenDo (GuardedRunsLe.of_exact rn2)).thenDo
        (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact rn4)).mono (by omega) (by omega)
    have hphi_tour : (p.d_swap_den : Int) ^ (sw_f + sw_b) * lllPhi (gramMat R_end) ≤
        (p.d_swap_num : Int) ^ (sw_f + sw_b) *
          ((2 : Int) ^ (cyDBTourIns k * phiIncBits) * lllPhi (gramMat R)) := by
      have hcomp := phi_step_compose hphi_f hphi_b
      have hE : (k - DBKZ_K) * phiIncBits + (k - (DBKZ_K - 1)) * phiIncBits =
          cyDBTourIns k * phiIncBits := by unfold cyDBTourIns; ring
      rwa [hE] at hcomp
    have r_tour : GuardedRunsLe regions s n4
        (cyDBTourBase aBoundP aBoundD k BuP BuD + 2 * (sw_f + sw_b) * cyIter k)
        (cyDBTourBase aBoundP aBoundD k BuP BuD + 2 * (sw_f + sw_b) * cyIter k) :=
      ((((r_c3.thenDo r_fwd).thenDo r_b1).thenDo r_bwd).thenDo r_n4).mono
        (by unfold cyDBTourBase; rw [show 2 * (sw_f + sw_b) * cyIter k = 2 * sw_f * cyIter k + 2 * sw_b * cyIter k by ring]; omega)
        (by unfold cyDBTourBase; rw [show 2 * (sw_f + sw_b) * cyIter k = 2 * sw_f * cyIter k + 2 * sw_b * cyIter k by ring]; omega)
    have hphi_tot : (p.d_swap_den : Int) ^ ((sw_f + sw_b) + swr) * lllPhi (gramMat Rf) ≤
        (p.d_swap_num : Int) ^ ((sw_f + sw_b) + swr) *
          ((2 : Int) ^ ((rem + 1) * cyDBTourIns k * phiIncBits) * lllPhi (gramMat R)) := by
      have hcomp := phi_step_compose hphi_tour hphi_rf
      have hE : cyDBTourIns k * phiIncBits + rem * cyDBTourIns k * phiIncBits =
          (rem + 1) * cyDBTourIns k * phiIncBits := by ring
      rwa [hE] at hcomp
    exact ⟨sf, Rf, MUf, Df, (sw_f + sw_b) + swr,
      (r_tour.thenDo rf).mono
        (by rw [show 2 * ((sw_f + sw_b) + swr) * cyIter k =
                  2 * (sw_f + sw_b) * cyIter k + 2 * swr * cyIter k by ring,
                show (rem + 1) * cyDBTourBase aBoundP aBoundD k BuP BuD =
                  cyDBTourBase aBoundP aBoundD k BuP BuD + rem * cyDBTourBase aBoundP aBoundD k BuP BuD by ring]; omega)
        (by rw [show 2 * ((sw_f + sw_b) + swr) * cyIter k =
                  2 * (sw_f + sw_b) * cyIter k + 2 * swr * cyIter k by ring,
                show (rem + 1) * cyDBTourBase aBoundP aBoundD k BuP BuD =
                  cyDBTourBase aBoundP aBoundD k BuP BuD + rem * cyDBTourBase aBoundP aBoundD k BuP BuD by ring]; omega),
      hphi_tot,
      hpcf, hregsf, hstf, (((hmem_s_c3_loop.trans hmem1).trans (hmem_s1_b1_loop.trans hmem2)).trans hmem_s2_n4_loop).trans hmemf,
      hlatf, hinvf, hrunf, hrowsf, hBf, hDf, hMUf⟩

-- =====================================================================
-- 9. Core End-to-End Driver `run_fpdbkz_core` (`PC 0 -> lbl_db_out_row0 = 2816`)
-- =====================================================================

private theorem db_tours_init {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) {s : State}
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048)
    (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048)
    (hK_sq_lt : (DBKZ_K - 1) * (DBKZ_K - 1) < 2048) (hLexp_lt : 2 * DBKZ_L_EXP < 2048)
    (hTours_lt : k * k * (2 * DBKZ_L_EXP) + ((DBKZ_K - 1) * (DBKZ_K - 1) - 1) < 2 ^ 63)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_tours_init))
    (hregs : FPRegs dlay.toFPLayout s) :
    ∃ sf : State, GuardedRunsLe regions s sf 28 28 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_tour_lp) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s sf (fun a => a = dlay.db + 8) ∧
      rdW sf (dlay.db + 8) = BitVec.ofNat 64 (dbkzTours k) := by
  have hN_lt : FP_N < 2 ^ 20 := by have := p.hN_lt; omega
  have hdb1w := dlay.dbHdr_ok.word (show 1 < 24 by decide)
  have hKsq_pos : 0 < (DBKZ_K - 1) * (DBKZ_K - 1) := by have := dlay.hK2; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨c0, rc0, hpcc0, hmc0, hx5_c0, hrc0⟩ := step_calc_db_ex (dlay := dlay) (idx := 2630)
    (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide) hpc hregs
    dec_2630 dec_2631 dec_2632 dec_2633 dec_2634 dec_2635 dec_2636 dec_2637 dec_2638 dec_2639
  have hx8_c0 : c0.getReg .x8 = BitVec.ofNat 64 k := (hrc0 .x8 (by decide) (by decide)).trans hregs.hx8
  obtain ⟨c1, rc1, hpcc1, hmc1, hx7_c1, hrc1⟩ := step_mul_nat_ex (idx := 2640) (rd := .x7)
    (by omega) hpcc0 dec_2640 hx8_c0 hx8_c0 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx28_c2, hrc2⟩ := step_li_nat_ex (idx := 2641) (rd := .x28) (rd_nat := 2047)
    (by omega) hpcc1 dec_2641 (by decide) (by decide) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx7_c3, hrc3⟩ := step_add_nat_ex (idx := 2642) (rd := .x7)
    (by omega) hpcc2 dec_2642 ((hrc2 .x7 (by decide)).trans hx7_c1) hx28_c2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx28_c4, hrc4⟩ := step_li_nat_ex (idx := 2643) (rd := .x28)
    (rd_nat := 102) (by omega) hpcc3 dec_2643 (by decide) (by decide) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx29_c5, hrc5⟩ := step_li_nat_ex (idx := 2644) (rd := .x29)
    (rd_nat := 2047) (by omega) hpcc4 dec_2644 (by decide) (by decide) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx7_c6, hrc6⟩ := step_add_nat_ex (idx := 2645) (rd := .x7)
    (by omega) hpcc5 dec_2645 ((hrc5 .x7 (by decide)).trans ((hrc4 .x7 (by decide)).trans hx7_c3)) hx29_c5 (by decide)
  have hk_le : k ≤ 512 := dlay.hkN.trans (by decide : FP_N ≤ 512)
  have hk_sq_le : k * k ≤ 512 * 512 := Nat.mul_le_mul hk_le hk_le
  have hk_sq_add : k * k + 4094 ≤ 512 * 512 + 4094 := Nat.add_le_add_right hk_sq_le 4094
  have hdiv_lt : k * k + 2047 + 2047 < 2 ^ 64 := by omega
  obtain ⟨c7, rc7, hpcc7, hmc7, hx7_c7, hrc7⟩ := step_divu_nat_ex (idx := 2646) (rd := .x7)
    (by omega) hpcc6 dec_2646 hx7_c6 ((hrc6 .x28 (by decide)).trans ((hrc5 .x28 (by decide)).trans hx28_c4))
    hdiv_lt (by decide) (by decide) (by decide)
  have hx5_c7 : c7.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrc7 .x5 (by decide)).trans ((hrc6 .x5 (by decide)).trans ((hrc5 .x5 (by decide)).trans
      ((hrc4 .x5 (by decide)).trans ((hrc3 .x5 (by decide)).trans ((hrc2 .x5 (by decide)).trans
        ((hrc1 .x5 (by decide)).trans hx5_c0))))))
  obtain ⟨c8, rc8, hpcc8, hwc8, hfc8, hrc8⟩ := step_sd_ex (idx := 2647) (addr := dlay.db + 8)
    (by omega) hpcc7 dec_2647 (by rw [hx5_c7, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    hdb1w.1 hdb1w.2.1 hdb1w.2.2
  have hmc7_s : c7.mem = s.mem :=
    hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmc0))))))
  have hregs8 : FPRegs dlay.toFPLayout c8 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrc8 r).trans ((hrc7 r hne.2.2.1).trans ((hrc6 r hne.2.2.1).trans ((hrc5 r hne.2.2.2.2).trans
      ((hrc4 r hne.2.2.2.1).trans ((hrc3 r hne.2.2.1).trans ((hrc2 r hne.2.2.2.1).trans
        ((hrc1 r hne.2.2.1).trans (hrc0 r hne.1 hne.2.1))))))))) hregs
  have r_all : GuardedRunsLe regions s c8 28 28 :=
    ((((((((rc0.thenDo (GuardedRunsLe.of_exact rc1)).thenDo (GuardedRunsLe.of_exact rc2)).thenDo
      (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo
      (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo
      (GuardedRunsLe.of_exact rc7)).thenDo (GuardedRunsLe.of_exact rc8)).mono (by omega) (by omega)
  exact ⟨c8, r_all, hpcc8, hregs8, fun a ha hne => by rw [hfc8 a ha hne, rdW_of_mem_eq hmc7_s],
    by rw [hwc8, hx7_c7]; simp [dbkzTours]⟩

/-- **Complete Verified Core Execution (`PC 0 -> lbl_db_out_row0 = 2816`):**
Handles all three dimension regimes (`k = 1`, `2 ≤ k ≤ DBKZ_K`, and `DBKZ_K < k`) and returns
`R_out` stored in `B[0..k-1]` together with the exact mathematical certificate witnesses needed
by `RiscvMain.lean` to prove `HermiteShortVector` and discharge `OutputCapacity.hermite_output_fits`. -/
theorem run_fpdbkz_core {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {aBoundP aBoundD : Nat → Nat} {maxSwaps BuP BuD PhiP UinitD MinitD : Nat} {η : ℝ} {s0 : State}
    (hA : DBKZMainArith p B0 aBoundP aBoundD maxSwaps BuP BuD PhiP UinitD MinitD η)
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dlay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 dlay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (dlay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) :
    ∃ (s_out : State) (R_out : Fin k → Fin k → Int),
      GuardedRunsLe regions s0 s_out
        (cyDBKZCoreAmort aBoundP aBoundD k inL BuP BuD)
        (cyDBKZCoreAmort aBoundP aBoundD k inL BuP BuD) ∧
      s_out.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_out_row0) ∧
      FPRegs dlay.toFPLayout s_out ∧
      DBKZStatic dlay s_out ∧
      (∀ r c (hr : r < k) (hc : c < k), getS s_out (dlay.bAddr r c) FP_L_B = R_out ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (k = 1 → R_out = B0) ∧
      (2 ≤ k → k ≤ DBKZ_K →
        ∃ (R_lll : Fin k → Fin k → Int) (MU_lll : Nat → Nat → Int) (D_lll : Nat → Int)
          (bestX : Nat → Int) (g : Int),
          SameRowLat R_lll B0 ∧
          FPCholeskyInv R_lll MU_lll D_lll k FP_P p.alpha ∧
          SameRowBlock 0 k R_lll R_out ∧
          g ≠ 0 ∧
          (∀ c : Fin k, g * R_out ⟨0, by have := dlay.hk1; omega⟩ c =
            ∑ t ∈ Finset.range k, if ht : t < k then bestX t * R_lll ⟨0 + t, by omega⟩ c else 0) ∧
          (∃ t < k, bestX t ≠ 0) ∧
          (∀ y : Nat → Int, (∃ t < k, y t ≠ 0) →
            fpRho FP_P MU_lll D_lll 0 k bestX ≤ fpRho FP_P MU_lll D_lll 0 k y)) ∧
      (DBKZ_K < k →
        ∃ (R_lll R_mid : Fin k → Fin k → Int),
          SameRowLat R_lll B0 ∧
          (∀ j ≤ k, vol (rowToCol R_lll) j ≤ vol (rowToCol B0) j) ∧
          DBKZRun (hEff η) (DBKZ_K - 1) (dbkzTours k) (rowToCol R_lll) (rowToCol R_mid) ∧
          BlockStep (hEff η) (DBKZ_K - 1) 0 1 0 DBKZ_K (rowToCol R_mid) (rowToCol R_out)) := by
  have hk1 := dlay.hk1
  have hkN := dlay.hkN
  have hk_lt63 : k < 2 ^ 63 := by have := p.hN_lt; omega
  have hK_lt : DBKZ_K < 2048 := by have := hA.hDualOff_le; omega
  have hLB_le_W : FP_L_B ≤ FP_L_W := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; omega
  -- 1. Prologue (PC 0, 2496..2587 -> 2588)
  obtain ⟨p1, rp1, hpcp1, hregs_p1, hmem_p1, h96_p1, h104_p1, h112_p1, h120_p1, htone_p1⟩ :=
    db_prologue_part1 dlay p hA.hLB_lt hA.hLBtmp_lt hA.hLW_lt12 hpc hx10 hx11 hx12 hx13 hx14
  obtain ⟨u0, ru0, hpcu0, hregs_u0, hmem_p1_u0, hst_u0, h64_u0⟩ :=
    db_prologue_part2 dlay p hA.hLB_lt hA.hLBtmp_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt hA.hK_tri_lt hA.hDualOff_le
      hpcp1 hregs_p1 h96_p1 h104_p1 h112_p1 h120_p1 htone_p1
  have hmem_s0_u0 : MemExcept s0 u0 (fun a => InRange a dlay.sb dlay.dbkzEnd) := hmem_p1.trans hmem_p1_u0
  have r_pro : GuardedRunsLe regions s0 u0 cyDBPrologue cyDBPrologue :=
    (rp1.thenDo ru0).mono (by unfold cyDBPrologue; omega) (by unfold cyDBPrologue; omega)
  -- 2. Input transpose (2588..2617 -> 2618)
  obtain ⟨u1, ru1, hpcu1, hregs_u1, hmem_u1, hB0_u1⟩ :=
    db_in_i_loop dlay p B0 hA.hLB_lt k 0 u0 (by omega) hpcu0 hregs_u0 h64_u0 hst_u0.hinL hst_u0.hinB
      (fun r u hr hu => (getS_congr fun j hj => hmem_s0_u0 _ (by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
        have := (dlay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) h2).lt_pow64; omega) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
          have := dlay.hin_sb; unfold InRange; omega)).trans (hin_mem r u hr hu))
      (fun r c hr hc => by omega)
  have hst_u1 : DBKZStatic dlay u1 := dbkzStatic_of_loopMod hst_u0 hmem_u1
  -- 3. 2618..2619: ADDI x5 x0 1; BGE x5 x8 -> 2816 (if k = 1)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_li_nat_ex (idx := 2618) (rd := .x5) (rd_nat := 1)
    (by omega) hpcu1 dec_2618 (by decide) rfl (by decide)
  have hregs_u2 : FPRegs dlay.toFPLayout u2 := FPRegs.of_sregs (fun r hr =>
    hru2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_u1
  by_cases hk2 : 2 ≤ k
  · -- k ≥ 2: BGE not taken -> 2620 JAL fplll_run -> ret 2621
    obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_bge_ex (idx := 2619) (target := 2620)
      (by omega) hpcu2 dec_2619
      (Or.inr ⟨by rw [hx5_u2, hregs_u2.hx8, bv64_slt_true_of_lt (by omega) hk_lt63], rfl⟩)
    obtain ⟨u4, ru4, hpcu4, hmu4, hx1_u4, hru4⟩ := step_jal_ex (idx := 2620) (target := lbl_fplll_run)
      (by omega) hpcu3 dec_2620
      (pc_jal_bwd (idx := 2620) (off := 2090540) (target := 967) (by decide) (by decide) (by omega) (by simp [lbl_fplll_run]))
      (by decide)
    have hmu4_u1 : u4.mem = u1.mem := hmu4.trans (hmu3.trans hmu2)
    have hregs_u4 : FPRegs dlay.toFPLayout u4 := FPRegs.of_sregs (fun r hr =>
      (hru4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hru3 r)) hregs_u2
    obtain ⟨v1, R_lll, MU_lll, D_lll, sw0, r_lll0, hphi_lll0, hpcv1, hregs_v1, hmem_v1, hlat_lll, hbD_lll, hinv_lll, _, hrows_lll, _, hB_v1, hD_v1, hMU_v1⟩ :=
      run_fplll_run dlay.toFPLayout p B0 (maxSwaps := maxSwaps) (ret := 2621) hk2 (by omega)
        hA.hdet0 hA.hrows0 (hA.hphi0 hk2) hpcu4 hx1_u4 hregs_u4
        (by rw [getS_of_mem_eq hmu4_u1]; exact hst_u1.htone)
        (fun r c hr hc => by rw [getS_of_mem_eq hmu4_u1]; exact hB0_u1 r c hr hc)
    have hcy_lll0 : cyFPLLL k (2 * sw0 + k) = cyFPLLL k k + 2 * sw0 * cyIter k := by
      unfold cyFPLLL; rw [Nat.add_mul]; omega
    have hsw0_le : sw0 ≤ 2000 * (297 * (k * (k - 1) / 2)) := by
      have hphiB0 := lllPhi_le_pow_init B0 hA.hdet0 hA.hrows0_297
      have hEpos : 1 ≤ 297 * (k * (k - 1) / 2) := by
        have hk2' : 2 ≤ k := hk2
        have htri : 1 ≤ k * (k - 1) / 2 := by
          have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2' (by omega)
          omega
        omega
      have hcomb : (p.d_swap_den : Int) ^ sw0 * lllPhi (gramMat R_lll) ≤
          (p.d_swap_num : Int) ^ sw0 * (2 : Int) ^ (297 * (k * (k - 1) / 2)) :=
        hphi_lll0.trans (mul_le_mul_of_nonneg_left hphiB0 (by positivity : (0:Int) ≤ (p.d_swap_num : Int) ^ sw0))
      have hle := swaps_le_of_phi_pow (lllPhi_pos R_lll hinv_lll.hdet) hEpos hcomb
      rw [hA.he_half_eq] at hle
      exact hle
    have hsw0_amort : sw0 ≤ maxSwapsAmort k := by
      have htri0 : 297 * (k * (k - 1) / 2) ≤
          dbkzTours k * ((k - DBKZ_K) + (k - (DBKZ_K - 1))) * phiIncBits + 297 * (k * (k - 1) / 2) :=
        Nat.le_add_left _ _
      exact hsw0_le.trans (by unfold maxSwapsAmort; exact Nat.mul_le_mul_left 2000 htri0)
    have hst_v1 : DBKZStatic dlay v1 :=
      dbkzStatic_of_loopMod hst_u1 ((MemExcept.of_mem_eq hmu4_u1 _).trans (hmem_v1.mono fun _ h => fplllMod_to_dbkzLoopMod dlay h))
    -- 2621..2622: LI x5 K; BLT x5 x8 -> 2630 (if K < k)
    obtain ⟨v2, rv2, hpcv2, hmv2, hx5_v2, hrv2⟩ := step_li_nat_ex (idx := 2621) (rd := .x5) (rd_nat := DBKZ_K)
      (by omega) hpcv1 dec_2621 (by decide) (by unfold DBKZ_K; decide) hK_lt
    have hregs_v2 : FPRegs dlay.toFPLayout v2 := FPRegs.of_sregs (fun r hr =>
      hrv2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_v1
    by_cases hkK : k ≤ DBKZ_K
    · -- Branch A: 2 ≤ k ≤ DBKZ_K -> exact primal SVP on [0, k) + Euclid -> J 2816
      obtain ⟨v3, rv3, hpcv3, hmv3, hrv3⟩ := step_blt_ex (idx := 2622) (target := 2623)
        (by omega) hpcv2 dec_2622
        (Or.inr ⟨by rw [hx5_v2, hregs_v2.hx8, bv64_slt_false_of_ge hkK (by omega)]; decide, rfl⟩)
      obtain ⟨v4, rv4, hpcv4, hmv4, hx10_v4, hrv4⟩ := step_li_nat_ex (idx := 2623) (rd := .x10) (rd_nat := 0)
        (by omega) hpcv3 dec_2623 (by decide) rfl (by decide)
      obtain ⟨v5, rv5, hpcv5, hmv5, hx11_v5, hrv5⟩ := step_addi_nat_ex (idx := 2624) (rd := .x11) (off := 0)
        (by omega) hpcv4 dec_2624 ((hrv4 .x8 (by decide)).trans ((hrv3 .x8).trans hregs_v2.hx8)) (by decide) rfl (by decide)
      obtain ⟨v6, rv6, hpcv6, hmv6, hx1_v6, hrv6⟩ := step_jal_ex (idx := 2625) (target := lbl_fp_enum_block)
        (by omega) hpcv5 dec_2625
        (pc_jal_bwd (idx := 2625) (off := 2091936) (target := 1321) (by decide) (by decide) (by omega) (by simp [lbl_fp_enum_block]))
        (by decide)
      have hmv6_v1 : v6.mem = v1.mem := hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans hmv2)))
      have hregs_v6 : FPRegs dlay.toFPLayout v6 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrv6 r hne.2.2).trans ((hrv5 r hne.2.1).trans ((hrv4 r hne.1).trans (hrv3 r)))) hregs_v2
      have harith_en := hA.hprimal_enum R_lll MU_lll D_lll 0 k hk2 hk1 hkK (by omega) hlat_lll hinv_lll
      obtain ⟨s1, bestX, r_en, hpc1, hregs1, hmem1, hptrs_en1, hbx1, hnz_bx, hmin_bx⟩ :=
        run_fp_enum_block dlay.toEnumLayout MU_lll D_lll (a := 0) (b := k) (ret := 2626) (aBound := aBoundP)
          le_rfl (by omega) (by simpa only [Nat.zero_add] using harith_en) hpcv6 hregs_v6 hx1_v6
          ((hrv6 .x10 (by decide)).trans ((hrv5 .x10 (by decide)).trans hx10_v4))
          (by rw [(hrv6 .x11 (by decide)).trans hx11_v5, Nat.add_zero])
          (by rw [getS_of_mem_eq hmv6_v1]; exact hst_v1.htone)
          (fun j hj => by rw [getS_of_mem_eq hmv6_v1, Nat.zero_add]; exact hD_v1 j (by omega))
          (fun i j hi hij => by rw [getS_of_mem_eq hmv6_v1, Nat.zero_add, Nat.zero_add]; exact hMU_v1 i j (by omega) hij)
      simp only [Nat.sub_zero] at r_en hbx1 hnz_bx hmin_bx
      have hst1 : DBKZStatic dlay s1 :=
        dbkzStatic_of_loopMod hst_v1 ((MemExcept.of_mem_eq hmv6_v1 _).trans (hmem1.mono fun _ h => enumAllMod_to_dbkzLoopMod dlay h))
      have hB1 : ∀ r c (hr : r < k) (hc : c < k), getS s1 (dlay.bAddr r c) FP_L_B = R_lll ⟨r, hr⟩ ⟨c, hc⟩ :=
        b_mem_of_enumAllMod dlay hmem1 (fun r c hr hc => by rw [getS_of_mem_eq hmv6_v1]; exact hB_v1 r c hr hc)
      -- 2626..2629: fp_euclid_primal(0, k) -> ret 2629 -> J 2816
      obtain ⟨w1, rw1, hpcw1, hmw1, hx10_w1, hrw1⟩ := step_li_nat_ex (idx := 2626) (rd := .x10) (rd_nat := 0)
        (by omega) hpc1 dec_2626 (by decide) rfl (by decide)
      obtain ⟨w2, rw2, hpcw2, hmw2, hx11_w2, hrw2⟩ := step_addi_nat_ex (idx := 2627) (rd := .x11) (off := 0)
        (by omega) hpcw1 dec_2627 ((hrw1 .x8 (by decide)).trans hregs1.hx8) (by decide) rfl (by decide)
      obtain ⟨w3, rw3, hpcw3, hmw3, hx1_w3, hrw3⟩ := step_jal_ex (idx := 2628) (target := lbl_fp_euclid_primal)
        (by omega) hpcw2 dec_2628
        (pc_jal_bwd (idx := 2628) (off := 2094268) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_fp_euclid_primal]))
        (by decide)
      have hmw3_s1 : w3.mem = s1.mem := hmw3.trans (hmw2.trans hmw1)
      have hregs_w3 : FPRegs dlay.toFPLayout w3 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrw3 r hne.2.2).trans ((hrw2 r hne.2.1).trans (hrw1 r hne.1))) hregs1
      have hpeu := hA.hprimal_euclid R_lll MU_lll D_lll bestX 0 k (by omega) hk2 hk1 hkK hlat_lll hinv_lll hnz_bx hmin_bx
      obtain ⟨s2, g, B_eu, r_eu, hpc2, hregs2, hmem2, hblk_eu, hgnz, hcomb_eu, _, hB2⟩ :=
        run_fp_euclid_primal dlay (fromFinRow k R_lll) bestX (a := 0) (q := k) (Phi0 := PhiP) (Bu := BuP) (ret := 2629)
          hk1 (by omega) hkK p.hLB_pos hLB_le_W hA.hLB_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt
          hA.hBuP_lt hA.hPhiP_fit (by omega) hnz_bx hpeu.1 hpeu.2.1 hpeu.2.2.1
          hpcw3 hregs_w3 (dbkzStatic_of_loopMod hst1 (MemExcept.of_mem_eq hmw3_s1 _)).hptrs
          (by rw [rdW_of_mem_eq hmw3_s1]; exact hptrs_en1.hpbx) hx1_w3
          ((hrw3 .x10 (by decide)).trans ((hrw2 .x10 (by decide)).trans hx10_w1))
          (by rw [(hrw3 .x11 (by decide)).trans hx11_w2, Nat.add_zero])
          (fun t ht => by rw [rdW_of_mem_eq hmw3_s1]; exact hbx1 t ht)
          (fun row hrow c hc => by rw [getS_of_mem_eq hmw3_s1]; simp only [fromFinRow, hrow, hc, and_self, dite_true]; exact hB1 row c hrow hc)
      obtain ⟨s3, rj, hpc3, hmj, hrj⟩ := step_j_ex (idx := 2629) (target := lbl_db_out_row0)
        (by omega) hpc2 dec_2629
        (pc_jal_fwd (idx := 2629) (off := 748) (target := 2816) (by decide) (by simp [lbl_db_out_row0]))
      have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r _ => hrj r) hregs2
      have hst3 : DBKZStatic dlay s3 :=
        dbkzStatic_of_loopMod hst1 (((MemExcept.of_mem_eq hmw3_s1 _).trans
          (hmem2.mono fun _ h => primalEuclidMod_to_dbkzLoopMod dlay (by omega) h)).trans (MemExcept.of_mem_eq hmj _))
      let R_out : Fin k → Fin k → Int := toFinRow k B_eu
      have r_mid : GuardedRunsLe regions u1 s3
          ((6 + cyFPLLL k k) + (15 + cyEnBlock aBoundP k + cyEuclidPrimal k k BuP) + 2 * sw0 * cyIter k)
          ((6 + cyFPLLL k k) + (15 + cyEnBlock aBoundP k + cyEuclidPrimal k k BuP) + 2 * sw0 * cyIter k) :=
        ((((((((((GuardedRunsLe.of_exact ru2).thenDo (GuardedRunsLe.of_exact ru3)).thenDo
          (GuardedRunsLe.of_exact ru4)).thenDo r_lll0).thenDo
          ((((GuardedRunsLe.of_exact rv2).thenDo (GuardedRunsLe.of_exact rv3)).thenDo
            (GuardedRunsLe.of_exact rv4)).thenDo ((GuardedRunsLe.of_exact rv5).thenDo (GuardedRunsLe.of_exact rv6)))).thenDo
          r_en).thenDo
          (((GuardedRunsLe.of_exact rw1).thenDo (GuardedRunsLe.of_exact rw2)).thenDo (GuardedRunsLe.of_exact rw3))).thenDo
          r_eu).thenDo (GuardedRunsLe.of_exact rj))).mono
          (by rw [hcy_lll0]; omega) (by rw [hcy_lll0]; omega)
      have hsw_cy : 2 * sw0 * cyIter k ≤ 2 * maxSwapsAmort k * cyIter k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsw0_amort)
      refine ⟨s3, R_out, ((r_pro.thenDo ru1).thenDo r_mid).mono
          (by unfold cyDBKZCoreAmort cyDBIn; rw [if_pos hkK]; omega)
          (by unfold cyDBKZCoreAmort cyDBIn; rw [if_pos hkK]; omega),
        hpc3, hregs3, hst3,
        fun r c hr hc => by rw [getS_of_mem_eq hmj]; exact hB2 r hr c hc,
        fun h => by omega,
        fun _ _ => ⟨R_lll, MU_lll, D_lll, bestX, g, hlat_lll, hinv_lll,
          by simpa only [toFinRow_fromFinRow] using hblk_eu, hgnz,
          fun c => by
            have h1 := hcomb_eu c.val c.isLt
            simpa only [R_out, toFinRow] using
              h1.trans (Finset.sum_congr rfl fun t ht => by
                have htk : t < k := Finset.mem_range.mp ht
                simp only [htk, dite_true, Nat.zero_add, fromFinRow, c.isLt, and_self]),
          hnz_bx, hmin_bx⟩,
        fun h => by omega⟩
    · -- Branch B: DBKZ_K < k -> db_tours_init -> db_tour_lp -> db_final_primal -> 2816
      have hkGt : DBKZ_K < k := by omega
      obtain ⟨v3, rv3, hpcv3, hmv3, hrv3⟩ := step_blt_ex (idx := 2622) (target := lbl_db_tours_init)
        (by omega) hpcv2 dec_2622
        (Or.inl ⟨by rw [hx5_v2, hregs_v2.hx8, bv64_slt_true_of_lt hkGt hk_lt63],
          pc_branch_fwd (idx := 2622) (off := 32) (target := 2630) (by decide) (by simp [lbl_db_tours_init])⟩)
      have hregs_v3 : FPRegs dlay.toFPLayout v3 := FPRegs.of_sregs (fun r _ => hrv3 r) hregs_v2
      have hmv3_v1 : v3.mem = v1.mem := hmv3.trans hmv2
      obtain ⟨v4, r_ti, hpcv4, hregs_v4, hmem_v4, htours_v4⟩ :=
        db_tours_init dlay p hA.hLmu_lt hA.hMult_lt hA.hConst_lt hA.hK_sq_lt hA.hLexp_lt hA.hTours_lt hpcv3 hregs_v3
      have hmem_v1_v4 : MemExcept v1 v4 (fun a => a = dlay.db + 8) :=
        (MemExcept.of_mem_eq hmv3_v1 _).trans hmem_v4
      have hst_v4 : DBKZStatic dlay v4 := dbkzStatic_of_loopMod hst_v1
        (hmem_v1_v4.mono fun a h => by subst h; unfold DBKZLoopMod InRange; exact Or.inr (Or.inr (Or.inl ⟨by have := dlay.enumEnd_eq; have := dlay.sbEnd_eq; simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at *; omega, by omega⟩)))
      have hlt_db8 : ∀ addr, addr < dlay.eb → addr ≠ dlay.db + 8 := fun addr h => by
        have := dlay.enumEnd_eq; simp only [DBKZLayout.db] at *; omega
      obtain ⟨s1, R_mid, MU_mid, D_mid, swT, r_tlp, hphi_T, hpc1, hregs1, hst1, hmem1, hlat_mid, hinv_mid, hrun_mid, hrows_mid, hB1, hD1, hMU1⟩ :=
        db_tour_lp dlay p B0 hkGt hA R_lll (dbkzTours k) 0 R_lll MU_lll D_lll v4 (by omega) hpcv4 hregs_v4 hst_v4
          htours_v4 hlat_lll hinv_lll hrows_lll (DBKZRun.zero (rowToCol R_lll))
          (fun r c hr hc => (getS_congr fun j hj => hmem_v1_v4 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db8 _ (bAddr_lt_eb dlay hr hc hj))).trans (hB_v1 r c hr hc))
          (fun j hj => (getS_congr fun w hw => hmem_v1_v4 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db8 _ (dAddr_lt_eb dlay hj hw))).trans (hD_v1 j hj))
          (fun i j hi hij => (getS_congr fun w hw => hmem_v1_v4 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db8 _ (by
            exact lt_of_lt_of_le (dlay.muAddr_add_lt_sb hi hij hw) dlay.sb_le_sbEnd))).trans (hMU_v1 i j hi hij))
      -- 2810..2815: db_final_primal -> fp_enum_block(0, K) + fp_euclid_primal(0, K) -> 2816
      obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ := step_li_nat_ex (idx := 2810) (rd := .x10) (rd_nat := 0)
        (by omega) hpc1 dec_2810 (by decide) rfl (by decide)
      obtain ⟨f2, rf2, hpcf2, hmf2, hx11_f2, hrf2⟩ := step_li_nat_ex (idx := 2811) (rd := .x11) (rd_nat := DBKZ_K)
        (by omega) hpcf1 dec_2811 (by decide) (by unfold DBKZ_K; decide) hK_lt
      obtain ⟨f3, rf3, hpcf3, hmf3, hx1_f3, hrf3⟩ := step_jal_ex (idx := 2812) (target := lbl_fp_enum_block)
        (by omega) hpcf2 dec_2812
        (pc_jal_bwd (idx := 2812) (off := 2091188) (target := 1321) (by decide) (by decide) (by omega) (by simp [lbl_fp_enum_block]))
        (by decide)
      have hmf3_s1 : f3.mem = s1.mem := hmf3.trans (hmf2.trans hmf1)
      have hregs_f3 : FPRegs dlay.toFPLayout f3 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrf3 r hne.2.2).trans ((hrf2 r hne.2.1).trans (hrf1 r hne.1))) hregs1
      have harith_en := hA.hprimal_enum R_mid MU_mid D_mid 0 DBKZ_K hk2 (by decide) le_rfl (by omega) hlat_mid hinv_mid
      obtain ⟨s2, bestX, r_en, hpc2, hregs2, hmem2, hptrs_en2, hbx2, hnz_bx, hmin_bx⟩ :=
        run_fp_enum_block dlay.toEnumLayout MU_mid D_mid (a := 0) (b := DBKZ_K) (ret := 2813) (aBound := aBoundP)
          (by omega) (by omega) (by simpa only [Nat.zero_add] using harith_en) hpcf3 hregs_f3 hx1_f3
          ((hrf3 .x10 (by decide)).trans ((hrf2 .x10 (by decide)).trans hx10_f1))
          ((hrf3 .x11 (by decide)).trans hx11_f2)
          (by rw [getS_of_mem_eq hmf3_s1]; exact hst1.htone)
          (fun j hj => by rw [getS_of_mem_eq hmf3_s1, Nat.zero_add]; exact hD1 j (by omega))
          (fun i j hi hij => by rw [getS_of_mem_eq hmf3_s1, Nat.zero_add, Nat.zero_add]; exact hMU1 i j (by omega) hij)
      simp only [Nat.sub_zero] at r_en hbx2 hnz_bx hmin_bx
      have hst2 : DBKZStatic dlay s2 :=
        dbkzStatic_of_loopMod hst1 ((MemExcept.of_mem_eq hmf3_s1 _).trans (hmem2.mono fun _ h => enumAllMod_to_dbkzLoopMod dlay h))
      have hB2 : ∀ r c (hr : r < k) (hc : c < k), getS s2 (dlay.bAddr r c) FP_L_B = R_mid ⟨r, hr⟩ ⟨c, hc⟩ :=
        b_mem_of_enumAllMod dlay hmem2 (fun r c hr hc => by rw [getS_of_mem_eq hmf3_s1]; exact hB1 r c hr hc)
      obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_li_nat_ex (idx := 2813) (rd := .x10) (rd_nat := 0)
        (by omega) hpc2 dec_2813 (by decide) rfl (by decide)
      obtain ⟨g2, rg2, hpcg2, hmg2, hx11_g2, hrg2⟩ := step_li_nat_ex (idx := 2814) (rd := .x11) (rd_nat := DBKZ_K)
        (by omega) hpcg1 dec_2814 (by decide) (by unfold DBKZ_K; decide) hK_lt
      obtain ⟨g3, rg3, hpcg3, hmg3, hx1_g3, hrg3⟩ := step_jal_ex (idx := 2815) (target := lbl_fp_euclid_primal)
        (by omega) hpcg2 dec_2815
        (pc_jal_bwd (idx := 2815) (off := 2093520) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_fp_euclid_primal]))
        (by decide)
      have hmg3_s2 : g3.mem = s2.mem := hmg3.trans (hmg2.trans hmg1)
      have hregs_g3 : FPRegs dlay.toFPLayout g3 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrg3 r hne.2.2).trans ((hrg2 r hne.2.1).trans (hrg1 r hne.1))) hregs2
      have hpeu := hA.hprimal_euclid R_mid MU_mid D_mid bestX 0 DBKZ_K (by omega) hk2 (by decide) le_rfl hlat_mid hinv_mid hnz_bx hmin_bx
      obtain ⟨s3, g, B_eu, r_eu, hpc3, hregs3, hmem3, hblk_eu, hgnz, hcomb_eu, _, hB3⟩ :=
        run_fp_euclid_primal dlay (fromFinRow k R_mid) bestX (a := 0) (q := DBKZ_K) (Phi0 := PhiP) (Bu := BuP) (ret := 2816)
          (by decide) (by omega) le_rfl p.hLB_pos hLB_le_W hA.hLB_lt hA.hLmu_lt hA.hMult_lt hA.hConst_lt
          hA.hBuP_lt hA.hPhiP_fit (by omega) hnz_bx hpeu.1 hpeu.2.1 hpeu.2.2.1
          hpcg3 hregs_g3 (dbkzStatic_of_loopMod hst2 (MemExcept.of_mem_eq hmg3_s2 _)).hptrs
          (by rw [rdW_of_mem_eq hmg3_s2]; exact hptrs_en2.hpbx) hx1_g3
          ((hrg3 .x10 (by decide)).trans ((hrg2 .x10 (by decide)).trans hx10_g1))
          ((hrg3 .x11 (by decide)).trans hx11_g2)
          (fun t ht => by rw [rdW_of_mem_eq hmg3_s2]; exact hbx2 t ht)
          (fun row hrow c hc => by rw [getS_of_mem_eq hmg3_s2]; simp only [fromFinRow, hrow, hc, and_self, dite_true]; exact hB2 row c hrow hc)
      let R_out : Fin k → Fin k → Int := toFinRow k B_eu
      have hblk_R : SameRowBlock 0 DBKZ_K R_mid R_out := by simpa only [toFinRow_fromFinRow] using hblk_eu
      have hfinal_step : BlockStep (hEff η) (DBKZ_K - 1) 0 1 0 DBKZ_K (rowToCol R_mid) (rowToCol R_out) := by
        refine primal_blockStep_of_fp_enum_euclid (a := 0) (by omega) hinv_mid hA.hη0 hA.hη1 hblk_R hgnz ?_ hmin_bx hpeu.2.2.2.1 hpeu.2.2.2.2
        intro c
        have h1 := hcomb_eu c.val c.isLt
        simpa only [R_out, toFinRow] using
          h1.trans (Finset.sum_congr rfl fun t ht => by
            have htK : t < DBKZ_K := Finset.mem_range.mp ht
            simp only [htK, dite_true, fromFinRow, show 0 + t < k by omega, c.isLt, and_self])
      have hst3 : DBKZStatic dlay s3 :=
        dbkzStatic_of_loopMod hst2 ((MemExcept.of_mem_eq hmg3_s2 _).trans
          (hmem3.mono fun _ h => primalEuclidMod_to_dbkzLoopMod dlay (by omega) h))
      have htrsw : 2 * (sw0 + swT) * cyIter k = 2 * sw0 * cyIter k + 2 * swT * cyIter k := by ring
      have r_mid : GuardedRunsLe regions u1 s3
          ((6 + cyFPLLL k k) +
            (45 + dbkzTours k * cyDBTourBase aBoundP aBoundD k BuP BuD +
              25 + cyEnBlock aBoundP DBKZ_K + cyEuclidPrimal k DBKZ_K BuP) + 2 * (sw0 + swT) * cyIter k)
          ((6 + cyFPLLL k k) +
            (45 + dbkzTours k * cyDBTourBase aBoundP aBoundD k BuP BuD +
              25 + cyEnBlock aBoundP DBKZ_K + cyEuclidPrimal k DBKZ_K BuP) + 2 * (sw0 + swT) * cyIter k) :=
        ((((((((((GuardedRunsLe.of_exact ru2).thenDo (GuardedRunsLe.of_exact ru3)).thenDo
          (GuardedRunsLe.of_exact ru4)).thenDo r_lll0).thenDo
          (((GuardedRunsLe.of_exact rv2).thenDo (GuardedRunsLe.of_exact rv3)).thenDo r_ti)).thenDo
          r_tlp).thenDo
          ((((GuardedRunsLe.of_exact rf1).thenDo (GuardedRunsLe.of_exact rf2)).thenDo (GuardedRunsLe.of_exact rf3)).thenDo r_en)).thenDo
          (((GuardedRunsLe.of_exact rg1).thenDo (GuardedRunsLe.of_exact rg2)).thenDo (GuardedRunsLe.of_exact rg3))).thenDo
          r_eu)).mono
          (by rw [hcy_lll0, htrsw]; omega) (by rw [hcy_lll0, htrsw]; omega)
      have hE0pos : 1 ≤ 297 * (k * (k - 1) / 2) := by
        have htri : 1 ≤ k * (k - 1) / 2 := by
          have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega)
          omega
        omega
      have hphiB0 := lllPhi_le_pow_init B0 hA.hdet0 hA.hrows0_297
      have hE_T : (2 : Int) ^ (dbkzTours k * cyDBTourIns k * phiIncBits) * lllPhi (gramMat B0) ≤
          (2 : Int) ^ (dbkzTours k * cyDBTourIns k * phiIncBits + 297 * (k * (k - 1) / 2)) := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_left hphiB0 (by positivity)
      have hphi_lll0' : (p.d_swap_den : Int) ^ sw0 * lllPhi (gramMat R_lll) ≤
          (p.d_swap_num : Int) ^ sw0 * ((2 : Int) ^ 0 * lllPhi (gramMat B0)) := by
        simpa only [pow_zero, one_mul] using hphi_lll0
      have hcomp0 := phi_step_compose hphi_lll0' hphi_T
      rw [Nat.zero_add] at hcomp0
      have hcomb_le : (p.d_swap_den : Int) ^ (sw0 + swT) * lllPhi (gramMat R_mid) ≤
          (p.d_swap_num : Int) ^ (sw0 + swT) *
            (2 : Int) ^ (dbkzTours k * cyDBTourIns k * phiIncBits + 297 * (k * (k - 1) / 2)) :=
        hcomp0.trans (mul_le_mul_of_nonneg_left hE_T (by positivity))
      have hEpos : 1 ≤ dbkzTours k * cyDBTourIns k * phiIncBits + 297 * (k * (k - 1) / 2) := by omega
      have hsw_tot_le : sw0 + swT ≤ maxSwapsAmort k := by
        have h := swaps_le_of_phi_pow (lllPhi_pos R_mid hinv_mid.hdet) hEpos hcomb_le
        rw [hA.he_half_eq] at h
        simpa only [maxSwapsAmort, cyDBTourIns] using h
      have hsw_cy : 2 * (sw0 + swT) * cyIter k ≤ 2 * maxSwapsAmort k * cyIter k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsw_tot_le)
      refine ⟨s3, R_out, ((r_pro.thenDo ru1).thenDo r_mid).mono
          (by unfold cyDBKZCoreAmort cyDBIn; rw [if_neg hkK]; omega)
          (by unfold cyDBKZCoreAmort cyDBIn; rw [if_neg hkK]; omega),
        hpc3, hregs3, hst3,
        fun r c hr hc => hB3 r hr c hc,
        fun h => by omega,
        fun _ h => by omega,
        fun _ => ⟨R_lll, R_mid, hlat_lll, vol_le_of_bD_le hbD_lll, hrun_mid, hfinal_step⟩⟩
  · -- Branch C: k = 1 -> BGE taken straight to 2816 = lbl_db_out_row0
    have hk_eq1 : k = 1 := by omega
    obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_bge_ex (idx := 2619) (target := lbl_db_out_row0)
      (by omega) hpcu2 dec_2619
      (Or.inl ⟨by rw [hx5_u2, hregs_u2.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 2619) (off := 788) (target := 2816) (by decide) (by simp [lbl_db_out_row0])⟩)
    have hmu3_u1 : u3.mem = u1.mem := hmu3.trans hmu2
    have hregs_u3 : FPRegs dlay.toFPLayout u3 := FPRegs.of_sregs (fun r _ => hru3 r) hregs_u2
    have hst_u3 : DBKZStatic dlay u3 := dbkzStatic_of_loopMod hst_u1 (MemExcept.of_mem_eq hmu3_u1 _)
    have r_k1 : GuardedRunsLe regions s0 u3
        (cyDBKZCoreAmort aBoundP aBoundD k inL BuP BuD)
        (cyDBKZCoreAmort aBoundP aBoundD k inL BuP BuD) :=
      ((r_pro.thenDo ru1).thenDo ((GuardedRunsLe.of_exact ru2).thenDo (GuardedRunsLe.of_exact ru3))).mono
        (by unfold cyDBKZCoreAmort cyDBIn; split_ifs <;> omega)
        (by unfold cyDBKZCoreAmort cyDBIn; split_ifs <;> omega)
    exact ⟨u3, B0, r_k1, hpcu3, hregs_u3, hst_u3,
      fun r c hr hc => by rw [getS_of_mem_eq hmu3_u1]; exact hB0_u1 r c hr hc,
      fun _ => rfl, fun h => by omega, fun h => by have := dlay.hK2; omega⟩

-- =====================================================================
-- 10. Output Copy `db_out_lp` (`2817..2833`) & Halt (`2834..2836 -> ECALL`)
-- =====================================================================

private theorem db_out_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) (R_out : Fin k → Fin k → Int)
    (hLB_lt : 8 * FP_L_B < 2048)
    (hout_fit : ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ R_out ⟨0, dlay.hk1⟩ c ∧
      R_out ⟨0, dlay.hk1⟩ c < 2 ^ (64 * outL - 1)) :
    ∀ (rem c : Nat) (s : State) (hcr : c + rem = k),
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_out_lp) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.sb + 64) = BitVec.ofNat 64 c →
      rdW s (dlay.sb + 104) = BitVec.ofNat 64 outL →
      rdW s (dlay.sb + 120) = BitVec.ofNat 64 dlay.outBase →
      (∀ t (ht : t < k), getS s (dlay.bAddr 0 t) FP_L_B = R_out ⟨0, dlay.hk1⟩ ⟨t, ht⟩) →
      (∀ t (ht : t < c), getS s (dlay.outBase + 8 * (t * outL)) outL = R_out ⟨0, dlay.hk1⟩ ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (28 + (7 + 9 * max FP_L_B outL)) + 2) (rem * (28 + (7 + 9 * max FP_L_B outL)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_halt) ∧
        (∀ t (ht : t < k), getS sf (dlay.outBase + 8 * (t * outL)) outL = R_out ⟨0, dlay.hk1⟩ ⟨t, ht⟩) := by
  have hk1 := dlay.hk1
  have hsb_lt := dlay.sb_lt_pow64
  have hhdr := dlay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs104r := hhdr.toRead.word (show 13 < 32 by decide)
  have hs120r := hhdr.toRead.word (show 15 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; have := p.hN_lt; omega
  have hLB_lt60 : FP_L_B < 2 ^ 60 := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega
  have houtL_lt60 : outL < 2 ^ 60 := by have := dlay.houtL_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hcr hpc hregs h64 _ _ _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2817) (addr := dlay.sb + 64)
      (by omega) hpc dec_2817
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (idx := 2818) (target := lbl_db_halt)
      (by omega) hpc1 dec_2818
      (Or.inl ⟨by rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 2818) (off := 64) (target := 2834) (by decide) (by simp [lbl_db_halt])⟩)
    exact ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, fun t ht => by rw [getS_of_mem_eq (hm2.trans hm1)]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hcr hpc hregs h64 h104 h120 hB0 hdone
    have hck : c < k := by omega
    have hout_off : c * outL + outL ≤ k * outL := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right outL hck
    have hdst_ok : BufOk regions (dlay.outBase + 8 * (c * outL)) outL true :=
      dlay.hout_ok.sub (off := c * outL) (n := outL) hout_off
    have hsrc_ok := (dlay.bAddr_ok hk1 hck).toRead
    have hdst_lt_sb : dlay.outBase + 8 * (c * outL) + 8 * outL ≤ dlay.sb := by
      have := dlay.hout_sb; omega
    have hdst_lt_src : dlay.outBase + 8 * (c * outL) + 8 * outL ≤ dlay.bAddr 0 c := by
      simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2817) (addr := dlay.sb + 64)
      (by omega) hpc dec_2817
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_1' : s1.getReg .x5 = BitVec.ofNat 64 c := hx5_1.trans h64
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (idx := 2818) (target := 2819)
      (by omega) hpc1 dec_2818
      (Or.inr ⟨by rw [hx5_1', (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_true_of_lt hck hk_lt63], rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (idx := 2819) (addr := dlay.sb + 104)
      (by omega) hpc2 dec_2819
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
      hs104r.1 hs104r.2.1 hs104r.2.2 (by decide)
    have hx6_3' : s3.getReg .x6 = BitVec.ofNat 64 outL := hx6_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1)]; exact h104)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (idx := 2820) (rd := .x7)
      (by omega) hpc3 dec_2820 ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans hx5_1')) hx6_3' (by decide)
    have hprod_lt : c * outL < 2 ^ 61 := by have := dlay.hout_ok.lt_pow64; omega
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_slli3_nat_ex (idx := 2821) (rd := .x7)
      (by omega) hpc4 dec_2821 hx7_4 hprod_lt (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_ld_ex (idx := 2822) (addr := dlay.sb + 120)
      (by omega) hpc5 dec_2822
      (by rw [(hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)))),
              show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
      hs120r.1 hs120r.2.1 hs120r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hx28_6' : s6.getReg .x28 = BitVec.ofNat 64 dlay.outBase := hx28_6.trans (by rw [rdW_of_mem_eq hm5_s]; exact h120)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (idx := 2823) (rd := .x10)
      (by omega) hpc6 dec_2823 hx28_6' ((hr6 .x7 (by decide)).trans hx7_5) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_li_nat_ex (idx := 2824) (rd := .x29) (rd_nat := 8 * FP_L_B)
      (by omega) hpc7 dec_2824 (by decide) (by unfold FP_L_B; decide) hLB_lt
    have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 c :=
      (hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
        ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans hx5_1'))))))
    obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_mul_nat_ex (idx := 2825) (rd := .x29)
      (by omega) hpc8 dec_2825 hx5_8 hx29_8 (by decide)
    have hx19_9 : s9.getReg .x19 = BitVec.ofNat 64 dlay.bBase :=
      (hr9 .x19 (by decide)).trans ((hr8 .x19 (by decide)).trans ((hr7 .x19 (by decide)).trans
        ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans
          ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19))))))))
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_add_nat_ex (idx := 2826) (rd := .x11)
      (by omega) hpc9 dec_2826 hx19_9 hx29_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_li_nat_ex (idx := 2827) (rd := .x12) (rd_nat := FP_L_B)
      (by omega) hpc10 dec_2827 (by decide) (by unfold FP_L_B; decide) (by omega)
    have hx6_11 : s11.getReg .x6 = BitVec.ofNat 64 outL :=
      (hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans
        ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans
          ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3')))))))
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_addi_nat_ex (idx := 2828) (rd := .x13) (off := 0)
      (by omega) hpc11 dec_2828 hx6_11 (by decide) rfl (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (idx := 2829) (target := lbl_bi_sext)
      (by omega) hpc12 dec_2829
      (pc_jal_bwd (idx := 2829) (off := 2088928) (target := 773) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext]))
      (by decide)
    have hm13_s : s13.mem = s.mem :=
      hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s)))))))
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.2.2.2.2.2.2.2.2.2).trans ((hr12 r hne.2.2.2.2.2.2.2.2.1).trans ((hr11 r hne.2.2.2.2.2.2.2.1).trans
        ((hr10 r hne.2.2.2.2.2.2.1).trans ((hr9 r hne.2.2.2.2.1).trans ((hr8 r hne.2.2.2.2.1).trans
          ((hr7 r hne.2.2.2.2.2.1).trans ((hr6 r hne.2.2.2.1).trans ((hr5 r hne.2.2.1).trans
            ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r).trans (hr1 r hne.1))))))))))))) hregs
    have hx11_13 : s13.getReg .x11 = BitVec.ofNat 64 (dlay.bAddr 0 c) := by
      have h := (hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10))
      rw [h]; simp only [FPLayout.bAddr, zero_mul, add_zero]
    obtain ⟨s14, r14, hpc14, hreg14, hmem14, _, hsext_le, hsext_lt⟩ := run_bi_sext (regions := regions) (s := s13)
      (dst := dlay.outBase + 8 * (c * outL)) (src := dlay.bAddr 0 c) (Ls := FP_L_B) (Ld := outL) (ret := 2830)
      hdst_ok hsrc_ok (Or.inr (Or.inl hdst_lt_src)) p.hLB_pos dlay.houtL1 hLB_lt60 houtL_lt60 (by omega) hpc13 hx1_13
      ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans
        ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7))))))
      hx11_13
      ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
      (by rw [(hr13 .x13 (by decide)).trans hx13_12, Nat.add_zero])
    have hregs14 : FPRegs dlay.toFPLayout s14 :=
      FPRegs.of_sregs (fun r hr => hreg14 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs13
    -- 2830..2833: c := c + 1; J db_out_lp
    obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_ld_ex (idx := 2830) (addr := dlay.sb + 64)
      (by omega) hpc14 dec_2830
      (by rw [hregs14.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_14 : rdW s14 (dlay.sb + 64) = BitVec.ofNat 64 c := by
      rw [hmem14 _ (by omega) (Or.inr (by omega)), rdW_of_mem_eq hm13_s, h64]
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_addi_nat_ex (idx := 2831) (rd := .x5) (off := 1)
      (by omega) hpc15 dec_2831 (hx5_15.trans h64_14) (by decide) rfl (by decide)
    obtain ⟨s17, r17, hpc17, hwr17, hfr17, hr17⟩ := step_sd_ex (idx := 2832) (addr := dlay.sb + 64)
      (by omega) hpc16 dec_2832
      (by rw [(hr16 .x21 (by decide)).trans ((hr15 .x21 (by decide)).trans hregs14.hx21),
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨s18, r18, hpc18, hm18, hr18⟩ := step_j_ex (idx := 2833) (target := lbl_db_out_lp)
      (by omega) hpc17 dec_2833
      (pc_jal_bwd (idx := 2833) (off := 2097088) (target := 2817) (by decide) (by decide) (by omega) (by simp))
    have hregs18 : FPRegs dlay.toFPLayout s18 := FPRegs.of_sregs (fun r hr =>
      (hr18 r).trans ((hr17 r).trans ((hr16 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (hr15 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))))) hregs14
    have hmem14_ex : MemExcept s13 s14 (fun a => a = dlay.sb + 64 ∨
        InRange a (dlay.outBase + 8 * (c * outL)) (dlay.outBase + 8 * (c * outL) + 8 * outL)) :=
      fun a ha hnot => hmem14 a ha (by unfold InRange at hnot; omega)
    have hmem_s_18 : MemExcept s s18 (fun a => a = dlay.sb + 64 ∨
        InRange a (dlay.outBase + 8 * (c * outL)) (dlay.outBase + 8 * (c * outL) + 8 * outL)) :=
      (((MemExcept.of_mem_eq hm13_s _).trans hmem14_ex).trans
        ((MemExcept.of_mem_eq (hm16.trans hm15) _).trans
          (fun a ha hnot => hfr17 a ha (fun heq => hnot (Or.inl heq))))).trans (MemExcept.of_mem_eq hm18 _)
    have hdone18 : ∀ t (ht : t < c + 1), getS s18 (dlay.outBase + 8 * (t * outL)) outL = R_out ⟨0, hk1⟩ ⟨t, by omega⟩ := fun t ht => by
      by_cases htc : t = c
      · have hsrc_v : getS s13 (dlay.bAddr 0 c) FP_L_B = R_out ⟨0, hk1⟩ ⟨c, hck⟩ := by
          rw [getS_of_mem_eq hm13_s]; exact hB0 c hck
        have hv14 : getS s14 (dlay.outBase + 8 * (c * outL)) outL = R_out ⟨0, hk1⟩ ⟨c, hck⟩ := by
          by_cases hle : FP_L_B ≤ outL
          · rw [hsext_le hle, hsrc_v]
          · rw [hsext_lt (by omega) (by rw [hsrc_v]; exact (hout_fit ⟨c, hck⟩).1) (by rw [hsrc_v]; exact (hout_fit ⟨c, hck⟩).2), hsrc_v]
        have hstep : getS s18 (dlay.outBase + 8 * (c * outL)) outL = R_out ⟨0, hk1⟩ ⟨c, hck⟩ :=
          (getS_congr fun j hj => by
            rw [rdW_of_mem_eq hm18, hfr17 _ (by have := hdst_ok.lt_pow64; omega) (by omega),
                rdW_of_mem_eq (hm16.trans hm15)]).trans hv14
        simpa only [htc] using hstep
      · have htlt : t < c := by omega
        have ht_end : dlay.outBase + 8 * (t * outL) + 8 * outL ≤ dlay.outBase + 8 * (c * outL) := by
          have h1 : (t + 1) * outL ≤ c * outL := Nat.mul_le_mul_right outL htlt
          rw [Nat.add_mul, one_mul] at h1; omega
        have htok : BufOk regions (dlay.outBase + 8 * (t * outL)) outL true :=
          dlay.hout_ok.sub (off := t * outL) (n := outL) (by
            have h1 : (t + 1) * outL ≤ k * outL := Nat.mul_le_mul_right outL (by omega)
            rw [Nat.add_mul, one_mul] at h1; exact h1)
        exact (getS_congr fun j hj => hmem_s_18 _ (by have := htok.lt_pow64; omega) (by unfold InRange; omega)).trans (hdone t htlt)
    obtain ⟨sf, rf, hpcf, hdonef⟩ := ih (c + 1) s18 (by omega) hpc18 hregs18
      (by rw [rdW_of_mem_eq hm18, hwr17, hx5_16])
      ((hmem_s_18 _ (by omega) (by unfold InRange; omega)).trans h104)
      ((hmem_s_18 _ (by omega) (by unfold InRange; omega)).trans h120)
      (fun t ht => (getS_congr fun j hj => hmem_s_18 _ (by have := (dlay.bAddr_ok hk1 ht).lt_pow64; omega) (by
        unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans (hB0 t ht))
      hdone18
    have r_pre : GuardedRunsLe regions s s13 20 20 :=
      (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
        (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s14 s18 4 4 :=
      ((((GuardedRunsLe.of_exact r15).thenDo (GuardedRunsLe.of_exact r16)).thenDo
        (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).mono (by omega) (by omega)
    exact ⟨sf, (((r_pre.thenDo r14).thenDo r_post).thenDo rf).mono
      (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega), hpcf, hdonef⟩

/-- **Verified Output & Clean Halt (`lbl_db_out_row0 = 2816 -> 2836 = ECALL`):**
Writes `R_out[0]` from `B[0]` to `outBase` via `bi_sext` and halts with `x5 = 1`, `x10 = 0`, `ECALL`. -/
theorem run_db_out_and_halt {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (p : FPParams) (R_out : Fin k → Fin k → Int) {s_out : State}
    (hLB_lt : 8 * FP_L_B < 2048)
    (hout_fit : ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ R_out ⟨0, dlay.hk1⟩ c ∧
      R_out ⟨0, dlay.hk1⟩ c < 2 ^ (64 * outL - 1))
    (hpc : s_out.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_out_row0))
    (hregs : FPRegs dlay.toFPLayout s_out)
    (hst : DBKZStatic dlay s_out)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s_out (dlay.bAddr r c) FP_L_B = R_out ⟨r, hr⟩ ⟨c, hc⟩) :
    ∃ sf : State,
      GuardedRunsLe regions s_out sf (cyDBOut k outL + 5) (cyDBOut k outL + 5) ∧
      fetch image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧
      sf.getReg .x10 = 0#64 ∧
      (∀ c (hc : c < k), getS sf (dlay.outBase + 8 * (c * outL)) outL = R_out ⟨0, dlay.hk1⟩ ⟨c, hc⟩) := by
  have hk1 := dlay.hk1
  have hsb_lt := dlay.sb_lt_pow64
  have hs64w := dlay.hdr_ok.word (show 8 < 32 by decide)
  -- 2816: SD x0, 64(x21)
  obtain ⟨s0, r0, hpc0, hwr0, hfr0, hr0⟩ := step_sd_ex (idx := 2816) (addr := dlay.sb + 64)
    (by omega) hpc dec_2816
    (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  have hregs0 : FPRegs dlay.toFPLayout s0 := FPRegs.of_sregs (fun r _ => hr0 r) hregs
  obtain ⟨s1, r1, hpc1, hout1⟩ := db_out_lp dlay p R_out hLB_lt hout_fit k 0 s0 (by omega) hpc0 hregs0
    (by rw [hwr0, getReg_x0])
    (by rw [hfr0 _ (by omega) (by omega), hst.houtL])
    (by rw [hfr0 _ (by omega) (by omega), hst.houtB])
    (fun t ht => (getS_congr fun j hj => hfr0 _ (by have := (dlay.bAddr_ok hk1 ht).lt_pow64; omega)
      (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans (hB 0 t hk1 ht))
    (fun t ht => by omega)
  -- 2834..2836: x5 := 1; x10 := 0; ECALL
  obtain ⟨z1, rz1, hpcz1, hmz1, hx5_z1, hrz1⟩ := step_li_nat_ex (idx := 2834) (rd := .x5) (rd_nat := 1)
    (by omega) hpc1 dec_2834 (by decide) rfl (by decide)
  obtain ⟨sf, rz2, hpcsf, hmsf, hx10_sf, hrz2⟩ := step_li_nat_ex (idx := 2835) (rd := .x10) (rd_nat := 0)
    (by omega) hpcz1 dec_2835 (by decide) rfl (by decide)
  have hfetch : fetch image sf = some (.base .ECALL) :=
    fetch_of_code image sf 2836 (.base .ECALL) (by omega) hpcsf dec_2836
  exact ⟨sf, (((GuardedRunsLe.of_exact r0).thenDo r1).thenDo ((GuardedRunsLe.of_exact rz1).thenDo (GuardedRunsLe.of_exact rz2))).mono
      (by unfold cyDBOut; omega) (by unfold cyDBOut; omega),
    hfetch, (hrz2 .x5 (by decide)).trans hx5_z1, hx10_sf,
    fun c hc => by rw [getS_of_mem_eq (hmsf.trans hmz1)]; exact hout1 c hc⟩

end HermiteSVP.Gen

end _mod_Submission_GenFPDBKZMain

section _mod_Submission_FPDBKZArith512

/-!
# Concrete `dim-512` Fixed-Point Dual-BKZ-16 Arithmetic & `DBKZMainArith` (`FPDBKZArith512`)

Instantiates the parameter-invariant `FPParams`, `aBound16`, `fpEllipRow` memoized evaluator,
primal & dual `FPEnumArithOk`, `DualSetupArithOk`, exact triangular prefix-inversion dual
coordinate bound (`|z_u| < 256`, `BuD = 9`), and `DBKZMainArith` for track `dim-512`
(`FP_N = 512`, `DBKZ_K = 16`, `DBKZ_L_EXP = 20`, `FP_P = 2112`, `FP_L_B = 5`, `FP_L_BTMP = 18`,
`FP_L_MU = 34`, `FP_L_W = 50`, `alpha = 1336 / 1000`, `M_sq_0 = 2^589`, `S1 = 2^300`, `η = 1 / 10000`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open HermiteSVP.FP HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ

-- =====================================================================
-- 1. Elementary Power Bounds & Concrete `dim-512` LLL Parameters (`fpParams512`)
-- =====================================================================

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem int_pow2_lt {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b :=
  pow_lt_pow_right₀ (by decide) h

private theorem nat_pow2_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem rat_cast_pow2 (n : Nat) : (((2 : ℚ) ^ n : ℚ) : ℝ) = (2 : ℝ) ^ n := by
  push_cast; rfl

private theorem pow_sr_N : (10507 / 6000 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 207 := by
  rw [show (256 : Nat) = 64 * 4 by decide, pow_mul]
  have h64 : (10507 / 6000 : ℚ) ^ 64 ≤ (5 / 3) * (2 : ℚ) ^ 51 := by norm_num
  calc ((10507 / 6000 : ℚ) ^ 64) ^ 4
      ≤ ((5 / 3) * (2 : ℚ) ^ 51) ^ 4 := pow_le_pow_left₀ (by positivity) h64 4
    _ = (5 / 3 : ℚ) ^ 4 * (2 : ℚ) ^ (51 * 4) := by rw [mul_pow, ← pow_mul]
    _ ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 204 := by
        have h4 : (5 / 3 : ℚ) ^ 4 ≤ (2 : ℚ) ^ 3 := by norm_num
        have h := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (51 * 4))
        simpa only [show 51 * 4 = 204 by decide] using h
    _ = (2 : ℚ) ^ 207 := by rw [← pow_add]

private theorem pow_28_3_N : (28 / 3 : ℚ) ^ 512 ≤ (2 : ℚ) ^ 1650 := by
  rw [show (512 : Nat) = 64 * 8 by decide, pow_mul]
  have h64 : (28 / 3 : ℚ) ^ 64 ≤ (19 / 16) * (2 : ℚ) ^ 206 := by norm_num
  calc ((28 / 3 : ℚ) ^ 64) ^ 8
      ≤ ((19 / 16) * (2 : ℚ) ^ 206) ^ 8 := pow_le_pow_left₀ (by positivity) h64 8
    _ = (19 / 16 : ℚ) ^ 8 * (2 : ℚ) ^ (206 * 8) := by rw [mul_pow, ← pow_mul]
    _ ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 1648 := by
        have h8 : (19 / 16 : ℚ) ^ 8 ≤ (2 : ℚ) ^ 2 := by norm_num
        have h := mul_le_mul_of_nonneg_right h8 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (206 * 8))
        simpa only [show 206 * 8 = 1648 by decide] using h
    _ = (2 : ℚ) ^ 1650 := by rw [← pow_add]

private theorem pow_1356_15 : (1336 / 1000 : ℚ) ^ 15 ≤ (2 : ℚ) ^ 7 := by norm_num

private theorem pow_1359_le_15000 {r : Nat} (hr : r ≤ 33) : (1336 / 1000 : ℚ) ^ r ≤ 15000 := by
  have h33 : (1336 / 1000 : ℚ) ^ 33 ≤ 15000 := by norm_num
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h33

private theorem pow_1354_le_pow2_N {r : Nat} (hr : r ≤ 512) : (1336 / 1000 : ℚ) ^ r ≤ (2 : ℚ) ^ 214 := by
  have h64 : (1336 / 1000 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 26 * (42 / 25) := by norm_num
  have h512 : (1336 / 1000 : ℚ) ^ 512 ≤ (2 : ℚ) ^ 214 := by
    calc (1336 / 1000 : ℚ) ^ 512 = ((1336 / 1000 : ℚ) ^ 64) ^ 8 := by rw [← pow_mul]
      _ ≤ ((2 : ℚ) ^ 26 * (42 / 25)) ^ 8 := pow_le_pow_left₀ (by positivity) h64 8
      _ = (2 : ℚ) ^ 208 * (42 / 25) ^ 8 := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 : ℚ) ^ 208 * (2 : ℚ) ^ 6 := by
          have h8 : (42 / 25 : ℚ) ^ 8 ≤ (2 : ℚ) ^ 6 := by norm_num
          exact mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = (2 : ℚ) ^ 214 := by rw [← pow_add]
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h512

private theorem pow_1502_le_pow2_19 {r : Nat} (hr : r ≤ 32) : (1502 / 1000 : ℚ) ^ r ≤ (2 : ℚ) ^ 19 := by
  have h32 : (1502 / 1000 : ℚ) ^ 32 ≤ (2 : ℚ) ^ 19 := by norm_num
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h32

private theorem pow_1502_lt_pow2_20 {r : Nat} (hr : r ≤ 34) : (1502 / 1000 : ℚ) ^ r < (2 : ℚ) ^ 20 := by
  have h34 : (1502 / 1000 : ℚ) ^ 34 < (2 : ℚ) ^ 20 := by norm_num
  exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hr) h34

private theorem geom_1502_le (n : Nat) :
    ∑ j ∈ Finset.range n, (1502 / 1000 : ℚ) ^ j ≤ 2 * (1502 / 1000 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hc : (3 : ℚ) ≤ 2 * (1502 / 1000 : ℚ) := by norm_num
    have hpow : (0 : ℚ) ≤ (1502 / 1000 : ℚ) ^ n := by positivity
    calc ∑ j ∈ Finset.range n, (1502 / 1000 : ℚ) ^ j + (1502 / 1000 : ℚ) ^ n
        ≤ 2 * (1502 / 1000 : ℚ) ^ n + (1502 / 1000 : ℚ) ^ n := by linarith
      _ = 3 * (1502 / 1000 : ℚ) ^ n := by ring
      _ ≤ (2 * (1502 / 1000 : ℚ)) * (1502 / 1000 : ℚ) ^ n :=
          mul_le_mul_of_nonneg_right hc hpow
      _ = 2 * ((1502 / 1000 : ℚ) ^ n * (1502 / 1000 : ℚ)) := by ring

private theorem pow_8_5_le_pow2_23_R {r : Nat} (hr : r ≤ 33) : (8 / 5 : ℝ) ^ r ≤ (2 : ℝ) ^ 23 := by
  have h33 : (8 / 5 : ℝ) ^ 33 ≤ (2 : ℝ) ^ 23 := by norm_num
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h33

private theorem pow_half_9996_2000 : 2 * 9996 ^ 2000 < 10000 ^ 2000 := by
  have h1 : (9996 / 10000 : ℚ) ^ 100 ≤ 961 / 1000 := by norm_num
  have h2 : (9996 / 10000 : ℚ) ^ 2000 = ((9996 / 10000 : ℚ) ^ 100) ^ 20 := by
    rw [← pow_mul]
  have h3 : (2 : ℚ) * (9996 / 10000 : ℚ) ^ 2000 < 1 := by
    rw [h2]
    have h4 : ((9996 / 10000 : ℚ) ^ 100) ^ 20 ≤ (961 / 1000 : ℚ) ^ 20 :=
      pow_le_pow_left₀ (by positivity) h1 20
    have h5 : (2 : ℚ) * (961 / 1000 : ℚ) ^ 20 < 1 := by norm_num
    linarith [h4]
  rw [div_pow] at h3
  have hden : (0 : ℚ) < (10000 : ℚ) ^ 2000 := by positivity
  have h5 : (2 : ℚ) * (9996 : ℚ) ^ 2000 < (10000 : ℚ) ^ 2000 := by
    rwa [mul_div_assoc', div_lt_one hden] at h3
  exact_mod_cast h5

private theorem pow_311_512_le : (311 / 100 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 420 := by
  rw [show (256 : Nat) = 64 * 4 by decide, pow_mul]
  have h64 : (311 / 100 : ℚ) ^ 64 ≤ (7 / 2) * (2 : ℚ) ^ 103 := by norm_num
  calc ((311 / 100 : ℚ) ^ 64) ^ 4
      ≤ ((7 / 2) * (2 : ℚ) ^ 103) ^ 4 := pow_le_pow_left₀ (by positivity) h64 4
    _ = (7 / 2 : ℚ) ^ 4 * (2 : ℚ) ^ (103 * 4) := by rw [mul_pow, ← pow_mul]
    _ ≤ (2 : ℚ) ^ 8 * (2 : ℚ) ^ 412 := by
        have h8 : (7 / 2 : ℚ) ^ 4 ≤ (2 : ℚ) ^ 8 := by norm_num
        have h := mul_le_mul_of_nonneg_right h8 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (103 * 4))
        simpa only [show 103 * 4 = 412 by decide] using h
    _ = (2 : ℚ) ^ 420 := by rw [← pow_add]

private theorem pow_2177_512_le : (2177 / 600 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 476 := by
  rw [show (256 : Nat) = 64 * 4 by decide, pow_mul]
  have h64 : (2177 / 600 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 119 := by norm_num
  calc ((2177 / 600 : ℚ) ^ 64) ^ 4
      ≤ ((2 : ℚ) ^ 119) ^ 4 := pow_le_pow_left₀ (by positivity) h64 4
    _ = (2 : ℚ) ^ 476 := by rw [← pow_mul]

def fpParams512 : FPParams where
  alpha := 133423 / 100000
  M_sq_0 := (2 : ℚ) ^ 354
  S1_nat := 2 ^ 182
  d_swap_num := 9996
  d_swap_den := 10000
  e_half := 2000
  hP_eq := by decide
  hP_words_pos := by decide
  hLB_pos := by decide
  hLB_lt_Btmp := by decide
  hLBtmp_le_W := by decide
  h11Btmp_le_6W := by decide
  hLMU_le_W := by decide
  hP_lt_LMU := by decide
  hP_lt_W := by decide
  h2LB1_le_W := by decide
  hN_lt := by decide
  hW_lt := by decide
  hdelta_den_pos := by decide
  hdelta_le := by decide
  halpha_ge := by norm_num
  halpha_le := by norm_num
  hM_pos := by positivity
  hS1_pos := Nat.one_le_pow _ _ (by decide)
  hM_S1 := by
    change (1 + (256 : ℚ)) * (2 : ℚ) ^ 354 ≤ ((2 ^ 182 : Nat) : ℚ) ^ 2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (1 + (256 : ℚ)) * (2 : ℚ) ^ 354
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 354 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 363 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 364 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 182) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (311 / 100 : ℚ) ^ 256 * 100000000 ≤ (2 : ℚ) ^ 704
    calc (311 / 100 : ℚ) ^ 256 * 100000000
        ≤ (2 : ℚ) ^ 420 * (2 : ℚ) ^ 27 := by
          have hc : (100000000 : ℚ) ≤ (2 : ℚ) ^ 27 := by norm_num
          exact mul_le_mul pow_311_512_le hc (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 447 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 704 := q_pow2_le (by decide)
  hP_tight := by
    change (311 / 100 : ℚ) ^ 256 * 10000000 ≤ (2 : ℚ) ^ 704
    calc (311 / 100 : ℚ) ^ 256 * 10000000
        ≤ (2 : ℚ) ^ 420 * (2 : ℚ) ^ 24 := by
          have hc : (10000000 : ℚ) ≤ (2 : ℚ) ^ 24 := by norm_num
          exact mul_le_mul pow_311_512_le hc (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 444 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 704 := q_pow2_le (by decide)
  hP_unred := by
    change 940000000 * (2177 / 600 : ℚ) ^ 256 * ((2 ^ 182 : Nat) : ℚ) ≤ (2 : ℚ) ^ 704
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 940000000 * (2177 / 600 : ℚ) ^ 256 * (2 : ℚ) ^ 182
        ≤ (2 : ℚ) ^ 30 * (2 : ℚ) ^ 476 * (2 : ℚ) ^ 182 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_2177_512_le (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 688 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 704 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_9996_2000
  hS1_fit_B := by
    have he : 64 * FP_L_B - 1 = 191 := by decide
    change ((2 ^ 182 : Nat) : Int) < (2 : Int) ^ (64 * FP_L_B - 1)
    rw [he, Nat.cast_pow, Nat.cast_ofNat]
    exact int_pow2_lt (by decide)
  hGram_fit_sum := by
    have hnat : 256 * (2 ^ 182) ^ 2 < 2 ^ 447 := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 256 := rfl
    have he : 64 * (2 * FP_L_B + 1) - 1 = 447 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hGram_fit_shift := by
    have hnat : 256 * (2 ^ 182) ^ 2 < 2 ^ 511 := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 256 := rfl
    have he : 64 * (FP_L_W - FP_P_WORDS) - 1 = 511 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hChol_R_fit := by
    change (4 * (256 : ℚ) + 2) * ((2 ^ 182 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 704 < (2 : ℚ) ^ 1215
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (4 * (256 : ℚ) + 2) * ((2 : ℚ) ^ 182) ^ 2 * (2 : ℚ) ^ 704
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 364 * (2 : ℚ) ^ 704 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1079 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1215 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (10507 / 6000 : ℚ) ^ 256 * ((2 ^ 182 : Nat) : ℚ) < (2 : ℚ) ^ 575
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (10507 / 6000 : ℚ) ^ 256 * (2 : ℚ) ^ 182
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 182 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_sr_N (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 391 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 575 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 7 * (10507 / 6000 : ℚ) ^ 256 * ((2 ^ 182 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 575
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 7 * (10507 / 6000 : ℚ) ^ 256 * ((2 : ℚ) ^ 182) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 364 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_sr_N (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 574 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 575 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (10507 / 6000 : ℚ) ^ 256 * ((2 ^ 182 : Nat) : ℚ) * (2 : ℚ) ^ 704 < (2 : ℚ) ^ 1215
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (10507 / 6000 : ℚ) ^ 256 * (2 : ℚ) ^ 182 * (2 : ℚ) ^ 704
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 182 * (2 : ℚ) ^ 704 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_sr_N (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1095 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1215 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (10507 / 6000 : ℚ) ^ 256 * ((2 ^ 182 : Nat) : ℚ) * (2 : ℚ) ^ 704 < (2 : ℚ) ^ 1215
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 6 * (10507 / 6000 : ℚ) ^ 256 * (2 : ℚ) ^ 182 * (2 : ℚ) ^ 704
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 182 * (2 : ℚ) ^ 704 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_sr_N (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1096 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1215 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 704 < (2 : ℚ) ^ 767
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (256 : ℚ) + 2) * ((2 ^ 182 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 704 * (2047 : ℚ) < (2 : ℚ) ^ 1215
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h2050 : (4 * (256 : ℚ) + 2) ≤ (2 : ℚ) ^ 11 := by norm_num
    have h2047 : (2047 : ℚ) ≤ (2 : ℚ) ^ 11 := by norm_num
    calc (4 * (256 : ℚ) + 2) * ((2 : ℚ) ^ 182) ^ 2 * (2 : ℚ) ^ 704 * (2047 : ℚ)
        ≤ (2 : ℚ) ^ 11 * ((2 : ℚ) ^ 182) ^ 2 * (2 : ℚ) ^ 704 * (2 : ℚ) ^ 11 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2050 (by positivity)) (by positivity))
            h2047 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 11 * (2 : ℚ) ^ 364 * (2 : ℚ) ^ 704 * (2 : ℚ) ^ 11 := by
            rw [← pow_mul]
      _ = (2 : ℚ) ^ 1090 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1215 := q_pow2_lt (by decide)

-- =====================================================================
-- 2. Block-16 `aBound16` Profile & Memoized `fpEllipRow` Evaluator
-- =====================================================================

private theorem pow_alpha256_le_pow2_107 {r : Nat} (hr : r ≤ 256) :
    (1336 / 1000 : ℚ) ^ r ≤ (2 : ℚ) ^ 107 := by
  have h64 : (1336 / 1000 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 26 * (42 / 25) := by norm_num
  have h256 : (1336 / 1000 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 107 := by
    calc (1336 / 1000 : ℚ) ^ 256 = ((1336 / 1000 : ℚ) ^ 64) ^ 4 := by rw [← pow_mul]
      _ ≤ ((2 : ℚ) ^ 26 * (42 / 25)) ^ 4 := pow_le_pow_left₀ (by positivity) h64 4
      _ = (2 : ℚ) ^ 104 * (42 / 25) ^ 4 := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 : ℚ) ^ 104 * (2 : ℚ) ^ 3 := by
          have h4 : (42 / 25 : ℚ) ^ 4 ≤ (2 : ℚ) ^ 3 := by norm_num
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (2 : ℚ) ^ 107 := by rw [← pow_add]
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h256

private theorem pow_alpha512_le_pow2_N {r : Nat} (hr : r ≤ 512) : fpParams512.alpha ^ r ≤ (2 : ℚ) ^ 214 := by
  have hle : fpParams512.alpha ≤ (1336 / 1000 : ℚ) := by unfold fpParams512; norm_num
  exact (pow_le_pow_left₀ (by unfold fpParams512; norm_num) hle r).trans (pow_1354_le_pow2_N hr)

private theorem pow_alpha512_le_15000 {r : Nat} (hr : r ≤ 33) : (133423 / 100000 : ℚ) ^ r ≤ 15000 := by
  have hle : (133423 / 100000 : ℚ) ≤ (1336 / 1000 : ℚ) := by norm_num
  exact (pow_le_pow_left₀ (by norm_num) hle r).trans (pow_1359_le_15000 hr)

def aBound16List : List Nat :=
  [1001, 1156, 1336, 1543, 1782, 2058, 2377, 2746,
   3172, 3664, 4232, 4888, 5646, 6522, 7533, 8701,
   10051, 11609, 13410, 15489, 17891, 20666, 23871, 27573,
   31849, 36789, 42494, 49084, 56697, 65490, 75647, 87378,
   100930, 116583]

def aBound16 (r : Nat) : Nat := aBound16List.getD r 0

private theorem aBound16_sq_ok :
    ∀ r ∈ Finset.range 34, 10015 * 100 * 133423 ^ r ≤ (aBound16 r) ^ 2 * 100000 ^ r := by
  decide

def fpEllipRowStep (aBound : Nat → Nat) (fresh _tryLeaf tryInt tryFail tailUp j : Nat) (prev : List Nat) : List Nat :=
  List.ofFn fun (m : Fin (j + 3)) =>
    let base :=
      if m.val = 0 then fresh + tailUp + 5 * tryFail
      else if m.val = 1 then natCdiv (2 * aBound (j + 1) * tryFail) 1000
      else 0
    let cPrev (t : Nat) : Nat := prev.getD t 0 + if t = 0 then tryInt else 0
    let term0 := if m.val < j + 2 then cPrev m.val else 0
    let term1 := if 1 ≤ m.val ∧ m.val - 1 < j + 2 then
      natCdiv (2 * aBound (j + 1) * wallisNum (m.val - 1) * cPrev (m.val - 1)) (1000 * wallisDen (m.val - 1))
    else 0
    base + term0 + term1

def fpEllipRow (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp : Nat) : Nat → List Nat
  | 0 => [fresh + tailUp + 5 * tryLeaf, natCdiv (2 * aBound 0 * tryLeaf) 1000]
  | j + 1 => fpEllipRowStep aBound fresh tryLeaf tryInt tryFail tailUp j
      (fpEllipRow aBound fresh tryLeaf tryInt tryFail tailUp j)

private theorem getD_ofFn {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (m : Nat) (hm : m < n) (d : α) :
    (List.ofFn f).getD m d = f ⟨m, hm⟩ := by
  simp [List.getD, hm]

private theorem fpEllipCoeff_eq_row (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp : Nat) :
    ∀ (j m : Nat), m < j + 2 →
      fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp j m =
      (fpEllipRow aBound fresh tryLeaf tryInt tryFail tailUp j).getD m 0 := by
  intro j
  induction j with
  | zero => intro m hm; interval_cases m <;> rfl
  | succ j ih =>
    intro m hm
    rw [fpEllipRow, fpEllipRowStep, getD_ofFn _ m hm]
    simp only [fpEllipCoeff]
    congr 1
    · congr 1
      by_cases hlt : m < j + 2
      · simp only [hlt, ite_true, ih m hlt]
      · simp only [hlt, ite_false]
    · by_cases h1 : 1 ≤ m ∧ m - 1 < j + 2
      · simp only [h1, ih (m - 1) h1.2]
      · simp only [h1, ite_false]

private theorem sum_range_getD_eq_list_sum (l : List Nat) :
    ∑ m ∈ Finset.range l.length, l.getD m 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    congr 1

theorem fpEllipTotal_eq_row_sum (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp j : Nat) :
    fpEllipTotal aBound fresh tryLeaf tryInt tryFail tailUp j =
      (fpEllipRow aBound fresh tryLeaf tryInt tryFail tailUp j).sum := by
  unfold fpEllipTotal
  let r := fpEllipRow aBound fresh tryLeaf tryInt tryFail tailUp j
  have hlen : r.length = j + 2 := by
    cases j with
    | zero => rfl
    | succ j' => simp [r, fpEllipRow, fpEllipRowStep]
  have hcongr : ∑ m ∈ Finset.range (j + 2),
      fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp j m =
      ∑ m ∈ Finset.range r.length, r.getD m 0 := by
    rw [hlen]
    exact Finset.sum_congr rfl fun m hm =>
      fpEllipCoeff_eq_row aBound fresh tryLeaf tryInt tryFail tailUp j m (Finset.mem_range.mp hm)
  rw [hcongr]
  exact sum_range_getD_eq_list_sum r

-- =====================================================================
-- 3. Universal Hadamard Potential & LLL GS/Row Bounds (`dim-512`)
-- =====================================================================

private theorem finset_prod_le_prod_q {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a t)).trans (h1 a (Finset.mem_insert_self a t)))

theorem hadamard_lllPhi_bound512 {k : Nat} (R : Fin k → Fin k → Int)
    (hdet : (Matrix.of R).det ≠ 0) (hk2 : 2 ≤ k)
    (hrows : ∀ r (hr : r < k), rowSqQ R r hr ≤ fpParams512.M_sq_0) :
    (fpParams512.d_swap_num : Int) ^ (fpParams512.e_half * (605 * (k * (k - 1) / 2))) * lllPhi (gramMat R) <
      (fpParams512.d_swap_den : Int) ^ (fpParams512.e_half * (605 * (k * (k - 1) / 2))) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat R) m : ℚ) ≤ ((2 : ℚ) ^ 605) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ R hdet hm]
    have hprod : ∏ j : Fin m, gsSqQ R j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 605 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props R hdet j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum R hdet (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ R j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ R l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props R hdet l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ R j.val (by omega) ≤ rowSqQ R j.val (by omega)).trans
        ((hrows j.val (by omega)).trans (q_pow2_le (by decide : 354 ≤ 605)))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat R) : ℚ) ≤ (2 : ℚ) ^ (605 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat R) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 605) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos R hdet (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  have hphiI : lllPhi (gramMat R) ≤ (2 : Int) ^ (605 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := 605 * (k * (k - 1) / 2)
  have hE_pos : 1 ≤ E := by
    have htri : 1 ≤ k * (k - 1) / 2 := by
      have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
      omega
    dsimp only [E]; omega
  have hstep : (2 : Int) * (fpParams512.d_swap_num : Int) ^ fpParams512.e_half <
      (fpParams512.d_swap_den : Int) ^ fpParams512.e_half := by exact_mod_cast fpParams512.hpow_half
  have hpow_lt : ((2 : Int) * (fpParams512.d_swap_num : Int) ^ fpParams512.e_half) ^ E <
      ((fpParams512.d_swap_den : Int) ^ fpParams512.e_half) ^ E :=
    pow_lt_pow_left₀ hstep (by positivity) (by omega)
  have hL : (fpParams512.d_swap_num : Int) ^ (fpParams512.e_half * E) * (2 : Int) ^ E =
      ((2 : Int) * (fpParams512.d_swap_num : Int) ^ fpParams512.e_half) ^ E := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have hR : (fpParams512.d_swap_den : Int) ^ (fpParams512.e_half * E) =
      ((fpParams512.d_swap_den : Int) ^ fpParams512.e_half) ^ E := by rw [← pow_mul]
  have hmul : (fpParams512.d_swap_num : Int) ^ (fpParams512.e_half * E) * lllPhi (gramMat R) ≤
      (fpParams512.d_swap_num : Int) ^ (fpParams512.e_half * E) * (2 : Int) ^ E :=
    mul_le_mul_of_nonneg_left hphiI (by positivity)
  rw [hR]; linarith

private theorem lll_bounds512 {k : Nat} {R B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk1 : 1 ≤ k) (hkN : k ≤ 256) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 168)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams512.alpha) :
    (∀ r (hr : r < k), gsSqQ R r hr ≤ (2 : ℚ) ^ 275) ∧
    (∀ r (hr : r < k), (1 : ℚ) / (2 : ℚ) ^ 107 ≤ gsSqQ R r hr) ∧
    (∀ r (hr : r < k), rowSqQ R r hr ≤ (2 : ℚ) ^ 284) ∧
    (∀ r < k, rowMax k (fromFinRow k R) r ≤ 2 ^ 142) ∧
    (∀ r (hr : r < k), (999999 / 1000000 : ℚ) * gsSqQ R r hr ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (1000001 / 1000000 : ℚ) * gsSqQ R r hr) ∧
    (∀ r < k, 0 < D r ∧ (2 : ℚ) ^ 596 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 980) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hlll := lll_gsSqQ_and_rowSqQ_le_init (by omega) hdet0 hlat hrows0 (by positivity) inv
  have ha_pow : fpParams512.alpha ^ (k - 1) ≤ (2 : ℚ) ^ 107 := by
    have h1 : fpParams512.alpha ^ (k - 1) ≤ (1336 / 1000 : ℚ) ^ (k - 1) :=
      pow_le_pow_left₀ (by unfold fpParams512; norm_num) (by unfold fpParams512; norm_num) _
    exact h1.trans (pow_alpha256_le_pow2_107 (by omega))
  have hM_gs : ∀ r (hr : r < k), gsSqQ R r hr ≤ (2 : ℚ) ^ 275 := fun r hr =>
    ((hlll.2.1 r hr).trans ((mul_le_mul_of_nonneg_right ha_pow (by positivity)).trans_eq (by rw [← pow_add]))).trans
      (q_pow2_le (by decide : 275 ≤ 275))
  have hm_gs : ∀ r (hr : r < k), (1 : ℚ) / (2 : ℚ) ^ 107 ≤ gsSqQ R r hr := fun r hr => by
    have hlow := fp_gsSqQ_lower inv hr
    have hpow : fpParams512.alpha ^ r ≤ (2 : ℚ) ^ 107 := by
      have h1 : fpParams512.alpha ^ r ≤ (1336 / 1000 : ℚ) ^ r :=
        pow_le_pow_left₀ (by unfold fpParams512; norm_num) (by unfold fpParams512; norm_num) _
      exact h1.trans (pow_alpha256_le_pow2_107 (by omega))
    have hgs_pos := (bStar_props R inv.hdet r hr).2.1
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℚ) ≤ fpParams512.alpha ^ r * gsSqQ R r hr := hlow
      _ ≤ (2 : ℚ) ^ 107 * gsSqQ R r hr := mul_le_mul_of_nonneg_right hpow hgs_pos.le
      _ = gsSqQ R r hr * (2 : ℚ) ^ 107 := mul_comm _ _
  have hrow_le : ∀ r (hr : r < k), rowSqQ R r hr ≤ (2 : ℚ) ^ 284 := fun r hr => by
    have h1 := hlll.2.2 r hr
    have hk_le : (1 + (k : ℚ)) ≤ (2 : ℚ) ^ 9 := by
      have : (k : ℚ) ≤ 256 := by exact_mod_cast hkN
      linarith [show (257 : ℚ) ≤ (2 : ℚ) ^ 9 by norm_num]
    calc rowSqQ R r hr ≤ (1 + (k : ℚ)) * (fpParams512.alpha ^ (k - 1) * (2 : ℚ) ^ 168) := h1
      _ ≤ (2 : ℚ) ^ 9 * ((2 : ℚ) ^ 107 * (2 : ℚ) ^ 168) :=
          mul_le_mul hk_le (mul_le_mul_of_nonneg_right ha_pow (by positivity))
            (mul_nonneg (pow_nonneg (by unfold fpParams512; norm_num) _) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 284 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 284 := q_pow2_le (by decide)
  have hrmax : ∀ r (hr : r < k), rowMax k (fromFinRow k R) r ≤ 2 ^ 142 := fun r hr => by
    unfold rowMax
    refine Finset.sup_le fun c hc => ?_
    have hck := Finset.mem_range.mp hc
    simp only [fromFinRow, hr, hck, and_self, dite_true]
    have hsq : (R ⟨r, hr⟩ ⟨c, hck⟩ : ℚ) ^ 2 ≤ rowSqQ R r hr := by
      rw [rowSqQ_eq_sum]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (R ⟨r, hr⟩ j : ℚ)) (Finset.mem_univ (⟨c, hck⟩ : Fin k))
    have hle : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 ≤ ((2 ^ 142 : Nat) : ℚ) ^ 2 := by
      have h1 : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 = (R ⟨r, hr⟩ ⟨c, hck⟩ : ℚ) ^ 2 := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
      rw [h1]
      have hrhs : (2 : ℚ) ^ 284 ≤ ((2 ^ 142 : Nat) : ℚ) ^ 2 := by
        exact le_of_eq (by rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul])
      exact (hsq.trans (hrow_le r hr)).trans hrhs
    have hq : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ≤ ((2 ^ 142 : Nat) : ℚ) := by
      nlinarith only [hle, show (0 : ℚ) ≤ ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) by positivity,
                      show (0 : ℚ) ≤ ((2 ^ 142 : Nat) : ℚ) by positivity]
    exact Nat.cast_le.mp hq
  have hD_err : ∀ r (hr : r < k), (999999 / 1000000 : ℚ) * gsSqQ R r hr ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (1000001 / 1000000 : ℚ) * gsSqQ R r hr := fun r hr => by
    have he := inv.hD_err r hr
    have hgs_pos := (bStar_props R inv.hdet r hr).2.1
    have h8 : 100 * ((311 / 100 : ℚ) ^ r / (2 : ℚ) ^ FP_P) ≤ 1 / 1000000 := by
      rw [← mul_div_assoc, div_le_iff₀ h2P_pos]
      have hbase : (311 / 100 : ℚ) ^ r ≤ (311 / 100 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul := mul_le_mul_of_nonneg_right hbase (by norm_num : (0 : ℚ) ≤ 100000000)
      have hPbig : (311 / 100 : ℚ) ^ k * 100000000 ≤ (2 : ℚ) ^ FP_P := by simpa only using inv.hP_big
      have hx : (311 / 100 : ℚ) ^ r * 100000000 ≤ (2 : ℚ) ^ FP_P := hmul.trans hPbig
      have hx2 : (100 * (311 / 100 : ℚ) ^ r) * 1000000 ≤ (2 : ℚ) ^ FP_P := by
        have heq : (100 * (311 / 100 : ℚ) ^ r) * 1000000 = (311 / 100 : ℚ) ^ r * 100000000 := by ring
        exact le_trans (le_of_eq heq) hx
      calc 100 * (311 / 100 : ℚ) ^ r
          = ((100 * (311 / 100 : ℚ) ^ r) * 1000000) / 1000000 := by ring
        _ ≤ (2 : ℚ) ^ FP_P / 1000000 := div_le_div_of_nonneg_right hx2 (by norm_num)
        _ = (1 / 1000000) * (2 : ℚ) ^ FP_P := by ring
    have hab := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right h8 hgs_pos.le))
    exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  have hD_rng : ∀ r < k, 0 < D r ∧ (2 : ℚ) ^ 596 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 980 := fun r hr => by
    have hpos := (fp_D_pos inv hr).2
    have hlo1 := (hD_err r hr).1
    have hhi1 := (hD_err r hr).2
    have hlo : (2 : ℚ) ^ 596 < (D r : ℚ) := by
      have h1 : (999999 / 1000000 : ℚ) * (1 / (2 : ℚ) ^ 107) ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P :=
        (mul_le_mul_of_nonneg_left (hm_gs r hr) (by norm_num)).trans hlo1
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (2 : ℚ) ^ 596 < (999999 / 1000000 : ℚ) * (1 / (2 : ℚ) ^ 107) * (2 : ℚ) ^ FP_P := by
        have hP : FP_P = 704 := rfl
        have hpos107 : (0 : ℚ) < (2 : ℚ) ^ 107 := by positivity
        have hle : (999999 / 1000000 : ℚ) * (1 / (2 : ℚ) ^ 107) * (2 : ℚ) ^ 704
            = (999999 / 1000000 : ℚ) * (2 : ℚ) ^ 597 := by
          rw [show (704 : Nat) = 107 + 597 by decide, pow_add]
          field_simp [hpos107.ne']
        rw [hP, hle]
        calc (2 : ℚ) ^ 596 = 1 * (2 : ℚ) ^ 596 := (one_mul _).symm
          _ < ((999999 / 1000000 : ℚ) * 2) * (2 : ℚ) ^ 596 :=
              mul_lt_mul_of_pos_right (by norm_num) (by positivity)
          _ = (999999 / 1000000 : ℚ) * (2 : ℚ) ^ 597 := by
              rw [show (597 : Nat) = 1 + 596 by decide, pow_add, pow_one]; ring
      exact h3.trans_le h2
    have hhi : (D r : ℚ) < (2 : ℚ) ^ 980 := by
      have h1 : (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (1000001 / 1000000 : ℚ) * (2 : ℚ) ^ 275 :=
        hhi1.trans (mul_le_mul_of_nonneg_left (hM_gs r hr) (by norm_num))
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (1000001 / 1000000 : ℚ) * (2 : ℚ) ^ 275 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 980 := by
        have hP : FP_P = 704 := rfl
        rw [hP, show (980 : Nat) = 1 + 275 + 704 by decide, pow_add, pow_add, pow_one]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ 275 * (2 : ℚ) ^ 704 := by positivity
        calc (1000001 / 1000000 : ℚ) * (2 : ℚ) ^ 275 * (2 : ℚ) ^ 704
            = (1000001 / 1000000 : ℚ) * ((2 : ℚ) ^ 275 * (2 : ℚ) ^ 704) := mul_assoc _ _ _
          _ < 2 * ((2 : ℚ) ^ 275 * (2 : ℚ) ^ 704) := mul_lt_mul_of_pos_right (by norm_num) hpos
          _ = 2 * (2 : ℚ) ^ 275 * (2 : ℚ) ^ 704 := (mul_assoc _ _ _).symm
      exact lt_of_lt_of_le (h2.trans_lt h3) (q_pow2_le (by decide : 980 ≤ 980))
    exact ⟨hpos, hlo, hhi⟩
  exact ⟨hM_gs, hm_gs, hrow_le, hrmax, hD_err, hD_rng⟩

-- =====================================================================
-- 4. Shared Block-16 `fpRTop`, `fpQ128`, `TryArithBounds`, & Dual Prefix Inversion
-- =====================================================================

private theorem int_lt_pow2_of_rat_lt {x : Int} {e : Nat} (h : (x : ℚ) < (2 : ℚ) ^ e) : x < (2 : Int) ^ e := by
  have : (x : ℚ) < (((2 : Int) ^ e : Int) : ℚ) := by rwa [Int.cast_pow, Int.cast_ofNat]
  exact Int.cast_lt.mp this

private theorem int_abs_lt_pow2_of_rat_lt {x : Int} {e : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ e) : |x| < (2 : Int) ^ e := by
  have : ((|x| : Int) : ℚ) < (((2 : Int) ^ e : Int) : ℚ) := by rwa [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
  exact Int.cast_lt.mp this

private theorem mul_self_lt_of_abs_lt {u b : Int} (h : |u| < b) : u * u < b * b := by
  have hab := abs_lt.mp h; nlinarith only [hab.1, hab.2]

private theorem pow2_add_lt_pow2_succ {a b : Nat} (h : a < b) :
    (2 : Int) ^ a + (2 : Int) ^ b < (2 : Int) ^ (b + 1) := by
  have hlt : (2 : Int) ^ a < (2 : Int) ^ b := int_pow2_lt h
  have hsum : (2 : Int) ^ b + (2 : Int) ^ b = (2 : Int) ^ (b + 1) := by rw [← two_mul, ← pow_succ']
  rw [← hsum]; exact add_lt_add_of_lt_of_le hlt le_rfl

private theorem mk_fpRTop_pos {P : Nat} {D : Nat → Int} {a q : Nat} (hq1 : 1 ≤ q)
    (hD_pos : ∀ j < q, 0 < D (a + j)) : 0 < fpRTop P D a q := by
  unfold fpRTop fpPadRem
  have hDa_pos : 0 < D a := by simpa using hD_pos 0 hq1
  have h1 : (0 : ℝ) < (fpRem0 (D a) : ℝ) := (Int.cast_pos (R := ℝ)).mpr (lt_trans hDa_pos (fpRem0_gt hDa_pos))
  have h2 : 0 ≤ ∑ j ∈ Finset.range q, fpDelta P (D (a + j)) := Finset.sum_nonneg fun j hj => by
    unfold fpDelta
    have hDj : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD_pos j (Finset.mem_range.mp hj)
    exact add_nonneg (div_nonneg hDj.le (pow_nonneg (by norm_num) P)) zero_le_one
  linarith only [h1, h2]

private theorem block16_rtop_and_abound {D : Nat → Int} {a q : Nat}
    (hq1 : 1 ≤ q) (hq16 : q ≤ 34)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hDa_lo : (2 : ℚ) ^ 596 < (D a : ℚ))
    (hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 1196)
    (hratio : ∀ j < q, (D a : ℚ) / (D (a + j) : ℚ) ≤ (10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ j) :
    0 < fpRTop FP_P D a q ∧
    (∀ r < q, Real.sqrt (fpRTop FP_P D a q / (D (a + r) : ℝ)) ≤ (aBound16 r : ℝ) / 1000) ∧
    (∀ r < q, (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) ≤ (10015 / 10000 : ℚ) * (133423 / 100000 : ℚ) ^ r) ∧
    (∀ r < q, ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) ≤ ((2 : ℚ) ^ 7) ^ 2) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hDa_pos : 0 < D a := by simpa using hD_pos 0 hq1
  have hrem0_Q : (fpRem0 (D a) : ℚ) ≤ (10011 / 10000 : ℚ) * (D a : ℚ) := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h10k : (10000 : ℚ) < (D a : ℚ) :=
      (lt_of_lt_of_le (by norm_num : (10000 : ℚ) < (2 : ℚ) ^ 14) (q_pow2_le (by decide : 14 ≤ 596))).trans hDa_lo
    linarith only [h1, h10k]
  have hRtop_pos : 0 < fpRTop FP_P D a q := by
    generalize FP_P = P
    exact mk_fpRTop_pos hq1 hD_pos
  have hRtop_le : fpRTop FP_P D a q ≤ (10012 / 10000 : ℝ) * (D a : ℝ) := by
    unfold fpRTop fpPadRem
    have hsum_le : ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 499 : ℚ) : ℝ) := by
      have hterm : ∀ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 493 : ℚ) : ℝ) := fun j hj => by
        unfold fpDelta
        have hdivQ : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P + 1 ≤ (2 : ℚ) ^ 493 := by
          have hdiv : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 492 := by
            rw [div_lt_iff₀ h2P_pos]
            have hpow : (2 : ℚ) ^ 492 * (2 : ℚ) ^ FP_P = (2 : ℚ) ^ 1196 := by
              change (2 : ℚ) ^ 492 * (2 : ℚ) ^ 704 = (2 : ℚ) ^ 1196; rw [← pow_add]
            rw [hpow]; exact hD_up j (Finset.mem_range.mp hj)
          have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 492 := one_le_pow₀ (by norm_num)
          have h129 : (2 : ℚ) ^ 492 + (2 : ℚ) ^ 492 = (2 : ℚ) ^ 493 := by rw [← two_mul, ← pow_succ']
          rw [← h129]; exact add_le_add hdiv.le h1
        have h' := Rat.cast_le (K := ℝ).mpr hdivQ
        rwa [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, rat_cast_pow2 FP_P, Rat.cast_one] at h'
      have hq16_Q : (q : ℚ) * (2 : ℚ) ^ 493 ≤ (2 : ℚ) ^ 499 := by
        have hqQ : (q : ℚ) ≤ (2 : ℚ) ^ 6 := by
          have hq34 : (q : ℚ) ≤ 34 := by exact_mod_cast hq16
          have h64 : (34 : ℚ) ≤ (2 : ℚ) ^ 6 := by norm_num
          linarith
        calc (q : ℚ) * (2 : ℚ) ^ 493 ≤ (2 : ℚ) ^ 6 * (2 : ℚ) ^ 493 :=
              mul_le_mul_of_nonneg_right hqQ (by positivity)
          _ = (2 : ℚ) ^ 499 := by rw [← pow_add]
      calc ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))
          ≤ ∑ _j ∈ Finset.range q, (((2 : ℚ) ^ 493 : ℚ) : ℝ) := Finset.sum_le_sum hterm
        _ = (q : ℝ) * (((2 : ℚ) ^ 493 : ℚ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (((2 : ℚ) ^ 499 : ℚ) : ℝ) := by
            have h' := Rat.cast_le (K := ℝ).mpr hq16_Q
            rwa [Rat.cast_mul, Rat.cast_natCast] at h'
    have hrem0_R : (fpRem0 (D a) : ℝ) ≤ (10011 / 10000 : ℝ) * (D a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hrem0_Q
      rwa [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_intCast] at h'
    have hpad_Q : (2 : ℚ) ^ 499 ≤ (1 / 10000 : ℚ) * (D a : ℚ) := by
      have h1 : (2 : ℚ) ^ 499 * 10000 ≤ (2 : ℚ) ^ 596 :=
        calc (2 : ℚ) ^ 499 * 10000 ≤ (2 : ℚ) ^ 499 * (2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ = (2 : ℚ) ^ 513 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 596 := q_pow2_le (by decide)
      have h2 : (2 : ℚ) ^ 499 * 10000 < (D a : ℚ) := h1.trans_lt hDa_lo
      have h3 := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1 / 10000)
      have hl : (1 / 10000 : ℚ) * ((2 : ℚ) ^ 499 * 10000) = (2 : ℚ) ^ 499 := by
        rw [mul_comm ((2 : ℚ) ^ 499), ← mul_assoc, show (1 / 10000 : ℚ) * 10000 = 1 by norm_num, one_mul]
      rw [hl] at h3; exact h3.le
    have hpad_R : (((2 : ℚ) ^ 499 : ℚ) : ℝ) ≤ (1 / 10000 : ℝ) * (D a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hpad_Q
      rwa [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at h'
    calc (fpRem0 (D a) : ℝ) + ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))
        ≤ (10011 / 10000 : ℝ) * (D a : ℝ) + (1 / 10000 : ℝ) * (D a : ℝ) :=
          add_le_add hrem0_R (hsum_le.trans hpad_R)
      _ = (10012 / 10000 : ℝ) * (D a : ℝ) := by ring
  have hrem_rat : ∀ r < q, (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) ≤ (10015 / 10000 : ℚ) * (133423 / 100000 : ℚ) ^ r := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hp : (133423 / 100000 : ℚ) ^ r ≤ (133423 / 100000 : ℚ) ^ r :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) r
    calc (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ)
        ≤ ((10011 / 10000 : ℚ) * (D a : ℚ)) / (D (a + r) : ℚ) := div_le_div_of_nonneg_right hrem0_Q hDr_Q.le
      _ = (10011 / 10000 : ℚ) * ((D a : ℚ) / (D (a + r) : ℚ)) := by ring
      _ ≤ (10011 / 10000 : ℚ) * ((10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ r) :=
          mul_le_mul_of_nonneg_left (hratio r hr) (by norm_num)
      _ ≤ (10011 / 10000 : ℚ) * ((10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num)) (by norm_num)
      _ = ((10011 / 10000 : ℚ) * (10001 / 9999)) * (133423 / 100000 : ℚ) ^ r := by ring
      _ ≤ (10015 / 10000 : ℚ) * (133423 / 100000 : ℚ) ^ r := by
          have hx : (0 : ℚ) ≤ (133423 / 100000 : ℚ) ^ r := by positivity
          have hc : (10011 / 10000 : ℚ) * (10001 / 9999) ≤ (10015 / 10000 : ℚ) := by norm_num
          exact mul_le_mul_of_nonneg_right hc hx
  have habound : ∀ r < q, Real.sqrt (fpRTop FP_P D a q / (D (a + r) : ℝ)) ≤ (aBound16 r : ℝ) / 1000 := fun r hr => by
    have hDr_R : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hr
    rw [Real.sqrt_le_left (by positivity)]
    have hrat_R : (D a : ℝ) / (D (a + r) : ℝ) ≤ (10001 / 9999 : ℝ) * (133423 / 100000 : ℝ) ^ r := by
      have h' := Rat.cast_le (K := ℝ).mpr (hratio r hr)
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using h'
    have h1 : fpRTop FP_P D a q / (D (a + r) : ℝ) ≤ (10015 / 10000 : ℝ) * (133423 / 100000 : ℝ) ^ r := by
      calc fpRTop FP_P D a q / (D (a + r) : ℝ)
          ≤ ((10012 / 10000 : ℝ) * (D a : ℝ)) / (D (a + r) : ℝ) := div_le_div_of_nonneg_right hRtop_le hDr_R.le
        _ = (10012 / 10000 : ℝ) * ((D a : ℝ) / (D (a + r) : ℝ)) := by ring
        _ ≤ (10012 / 10000 : ℝ) * ((10001 / 9999 : ℝ) * (133423 / 100000 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hrat_R (by norm_num)
        _ = ((10012 / 10000 : ℝ) * (10001 / 9999)) * (133423 / 100000 : ℝ) ^ r := by ring
        _ ≤ (10015 / 10000 : ℝ) * (133423 / 100000 : ℝ) ^ r := by
            have hx : (0 : ℝ) ≤ (133423 / 100000 : ℝ) ^ r := by positivity
            have hc : (10012 / 10000 : ℝ) * (10001 / 9999) ≤ (10015 / 10000 : ℝ) := by norm_num
            exact mul_le_mul_of_nonneg_right hc hx
    have hsq := aBound16_sq_ok r (Finset.mem_range.mpr (by omega))
    have hsq_R : (10015 : ℝ) * 100 * (133423 : ℝ) ^ r ≤ ((aBound16 r : ℝ)) ^ 2 * (100000 : ℝ) ^ r := by
      exact_mod_cast hsq
    have h2 : (10015 / 10000 : ℝ) * (133423 / 100000 : ℝ) ^ r ≤ ((aBound16 r : ℝ) / 1000) ^ 2 := by
      rw [div_pow, div_pow, ← mul_div_mul_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hsq_R]
    exact h1.trans h2
  have hU_sq : ∀ r < q, ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) ≤ ((2 : ℚ) ^ 7) ^ 2 := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hDr_ge1 : (1 : ℚ) ≤ (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hsplit : ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) =
        (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) + 1 / (2 : ℚ) ^ FP_P + 1 / (D (a + r) : ℚ) := by
      field_simp [hDr_Q.ne', h2P_pos.ne']
    rw [hsplit]
    have h1 : (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) ≤ (10015 / 10000 : ℚ) * 15000 :=
      (hrem_rat r hr).trans (mul_le_mul_of_nonneg_left (pow_alpha512_le_15000 (by omega)) (by norm_num))
    have h2 : 1 / (2 : ℚ) ^ FP_P ≤ 1 := (div_le_one h2P_pos).mpr (one_le_pow₀ (by norm_num))
    have h3 : 1 / (D (a + r) : ℚ) ≤ 1 := (div_le_one hDr_Q).mpr hDr_ge1
    have h4 : (10015 / 10000 : ℚ) * 15000 + 2 ≤ ((2 : ℚ) ^ 7) ^ 2 := by norm_num
    linarith only [h1, h2, h3, h4]
  exact ⟨hRtop_pos, habound, hrem_rat, hU_sq⟩

private theorem block16_q128 {D : Nat → Int} {a q r : Nat} {rem : Int}
    (hr : r < q) (hq32 : q ≤ 34)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hrem_rat : ∀ j < q, (fpRem0 (D a) : ℚ) / (D (a + j) : ℚ) ≤ (10015 / 10000 : ℚ) * (133423 / 100000 : ℚ) ^ j)
    (hrem_pos : 0 < rem) (hrem_le : rem ≤ fpRem0 (D a)) :
    fpQ128 rem (D (a + r)) < 2 ^ 143 ∧ fpRad64 rem (D (a + r)) < (2 : Int) ^ 73 := by
  have hDr_pos := hD_pos r hr
  have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hDr_pos
  have hrem_div : (rem : ℚ) / (D (a + r) : ℚ) < (2 : ℚ) ^ 14 := by
    have h1 : (rem : ℚ) / (D (a + r) : ℚ) ≤ (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hrem_le) hDr_Q.le
    have h2 := (hrem_rat r hr).trans (mul_le_mul_of_nonneg_left (pow_alpha512_le_15000 (by omega)) (by norm_num))
    have h3 : (10015 / 10000 : ℚ) * 15000 < (2 : ℚ) ^ 14 := by norm_num
    linarith only [h1, h2, h3]
  have hq_lt142 : fpQ128 rem (D (a + r)) < 2 ^ 143 := by
    unfold fpQ128
    have hmul : (rem * (2 : Int) ^ 128) / D (a + r) < (2 : Int) ^ 142 := by
      have hdiv_le : (((rem * (2 : Int) ^ 128) / D (a + r) : Int) : ℚ) * (D (a + r) : ℚ) ≤ (rem : ℚ) * (2 : ℚ) ^ 128 := by
        have hI := Int.ediv_mul_le (rem * (2 : Int) ^ 128) hDr_pos.ne'
        have hQ := Int.cast_le (R := ℚ).mpr hI
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hQ
      have hq_lt : (((rem * (2 : Int) ^ 128) / D (a + r) : Int) : ℚ) < (2 : ℚ) ^ 142 := by
        have hstep : (((rem * (2 : Int) ^ 128) / D (a + r) : Int) : ℚ) ≤ ((rem : ℚ) / (D (a + r) : ℚ)) * (2 : ℚ) ^ 128 := by
          have hle := (le_div_iff₀ hDr_Q).mpr hdiv_le
          have heq : (rem : ℚ) * (2 : ℚ) ^ 128 / (D (a + r) : ℚ) = ((rem : ℚ) / (D (a + r) : ℚ)) * (2 : ℚ) ^ 128 := by ring
          linarith only [hle, heq]
        have hlt' : ((rem : ℚ) / (D (a + r) : ℚ)) * (2 : ℚ) ^ 128 < (2 : ℚ) ^ 14 * (2 : ℚ) ^ 128 :=
          mul_lt_mul_of_pos_right hrem_div (by positivity)
        exact (hstep.trans_lt hlt').trans_eq (by rw [← pow_add])
      exact int_lt_pow2_of_rat_lt hq_lt
    have hnn : 0 ≤ (rem * (2 : Int) ^ 128) / D (a + r) :=
      Int.ediv_nonneg (mul_nonneg hrem_pos.le (pow_nonneg (by decide : (0 : Int) ≤ 2) 128)) hDr_pos.le
    have hq_nat : ((rem * (2 : Int) ^ 128) / D (a + r)).toNat < 2 ^ 142 := by
      have hcast : (((rem * (2 : Int) ^ 128) / D (a + r)).toNat : Int) < ((2 ^ 142 : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hnn, Nat.cast_pow, Nat.cast_ofNat]; exact hmul
      exact Int.ofNat_lt.mp hcast
    have h142_pos : 1 ≤ 2 ^ 142 := Nat.one_le_pow 142 2 (by decide)
    have h143 : 2 ^ 142 + 2 ^ 142 = 2 ^ 143 := by rw [← two_mul, ← pow_succ']
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hq_nat 1) (by rw [← h143]; exact Nat.add_le_add_left h142_pos _)
  refine ⟨hq_lt142, ?_⟩
  unfold fpRad64
  have hsq : Nat.sqrt (fpQ128 rem (D (a + r))) < 2 ^ 72 := by
    rw [Nat.sqrt_lt']
    calc fpQ128 rem (D (a + r)) < 2 ^ 143 := hq_lt142
      _ ≤ 2 ^ 144 := Nat.pow_le_pow_right (by decide) (by decide)
      _ = 2 ^ 72 * 2 ^ 72 := by rw [← pow_add]
  have hsqI : (Nat.sqrt (fpQ128 rem (D (a + r))) : Int) < (2 : Int) ^ 72 := by
    have h := Int.ofNat_lt.mpr hsq
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have h72_lt : (2 : Int) ^ 72 + 1 < (2 : Int) ^ 73 := by
    have h1 : (1 : Int) < (2 : Int) ^ 72 := by
      simpa only [pow_zero] using int_pow2_lt (by decide : 0 < 72)
    rw [show (73 : Nat) = 1 + 72 by decide, pow_add, pow_one, two_mul]
    exact add_lt_add_left h1 _
  linarith only [hsqI, h72_lt]

private theorem block16_tail_try_ok {MU : Nat → Nat → Int} {D : Nat → Int} {a q r : Nat}
    {x : Nat → Int} {rem : Int}
    (hr : r < q) (hq32 : q ≤ 34)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_up_I : ∀ j < q, D (a + j) < (2 : Int) ^ 1088)
    (hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 1087)
    (hrem_rat : ∀ j < q, (fpRem0 (D a) : ℚ) / (D (a + j) : ℚ) ≤ (10015 / 10000 : ℚ) * (133423 / 100000 : ℚ) ^ j)
    (hrem_pos : 0 < rem)
    (hrem_eq : rem + fpTailRho FP_P MU D a (r + 1) q x = fpRem0 (D a))
    (hx_le : ∀ t, r < t → t < q → |(x t : ℚ)| ≤ (2 : ℚ) ^ 27)
    (hMU_le : ∀ u, r < u → u < q → |(MU (a + u) (a + r) : ℚ)| ≤ (2 : ℚ) ^ 23 * (2 : ℚ) ^ FP_P) :
    (∀ t, r < t → t < q → -(2 ^ 62 : Int) ≤ x t ∧ x t < 2 ^ 62) ∧
    (∀ t, r < t → t < q → |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ m, r + 1 ≤ m → m ≤ q → |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    |fpSj64 FP_P (fpSj MU a r q x)| < 2 ^ 125 ∧
    (-(2 ^ 62 : Int) ≤ fpLo FP_P (D (a + r)) rem (fpSj MU a r q x) ∧
     fpHi FP_P (D (a + r)) rem (fpSj MU a r q x) + 1 < 2 ^ 62) ∧
    (∀ xr, fpLo FP_P (D (a + r)) rem (fpSj MU a r q x) ≤ xr → xr ≤ fpHi FP_P (D (a + r)) rem (fpSj MU a r q x) →
      TryArithBounds (fpSj MU a r q x) xr (D (a + r)) rem) := by
  have hP_val : FP_P = 704 := rfl
  have hpart_le : ∀ m, r + 1 ≤ m → m ≤ q →
      |((∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r) : Int) : ℚ)| ≤ (2 : ℚ) ^ 760 := fun m hm1 hm2 => by
    rw [Int.cast_sum]
    calc |∑ u ∈ Finset.Ico (r + 1) m, ((x u * MU (a + u) (a + r) : Int) : ℚ)|
        ≤ ∑ u ∈ Finset.Ico (r + 1) m, |((x u * MU (a + u) (a + r) : Int) : ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ Finset.Ico (r + 1) m, ((2 : ℚ) ^ 27 * ((2 : ℚ) ^ 23 * (2 : ℚ) ^ 704)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.mem_Ico] at hu; push_cast; rw [abs_mul]
          exact mul_le_mul (hx_le u (by omega) (by omega)) (by simpa only [hP_val] using hMU_le u (by omega) (by omega))
            (abs_nonneg _) (by positivity)
      _ = ((Finset.Ico (r + 1) m).card : ℚ) * ((2 : ℚ) ^ 27 * ((2 : ℚ) ^ 23 * (2 : ℚ) ^ 704)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℚ) ^ 6 * ((2 : ℚ) ^ 27 * ((2 : ℚ) ^ 23 * (2 : ℚ) ^ 704)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Nat.card_Ico]; exact_mod_cast (by omega : m - (r + 1) ≤ 2 ^ 6)
      _ = (2 : ℚ) ^ 760 := by rw [← pow_add, ← pow_add, ← pow_add]
  have hsjI : |fpSj MU a r q x| ≤ (2 : Int) ^ 760 := by
    have h1 : ((|fpSj MU a r q x| : Int) : ℚ) ≤ (((2 : Int) ^ 760 : Int) : ℚ) := by
      rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
      exact hpart_le q (by omega) le_rfl
    exact Int.cast_le.mp h1
  have hsj64_lt118 : |fpSj64 FP_P (fpSj MU a r q x)| < (2 : Int) ^ 121 := by
    unfold fpSj64
    have hP64 : FP_P - 64 = 640 := by decide
    rw [hP64]
    have hdiv_pos : (0 : Int) < (2 : Int) ^ 640 := pow_pos (by decide) 640
    have hsj_eq : (2 : Int) ^ 760 = (2 : Int) ^ 120 * (2 : Int) ^ 640 := by rw [← pow_add]
    have hab := abs_le.mp hsjI
    have hup : fpSj MU a r q x / (2 : Int) ^ 640 ≤ (2 : Int) ^ 120 :=
      (Int.ediv_le_iff_le_mul hdiv_pos).mpr (by rw [← hsj_eq]; exact lt_of_le_of_lt hab.2 (lt_add_of_pos_right _ hdiv_pos))
    have hlo : -((2 : Int) ^ 120) ≤ fpSj MU a r q x / (2 : Int) ^ 640 :=
      (Int.le_ediv_iff_mul_le hdiv_pos).mpr (by rw [neg_mul, ← hsj_eq]; exact hab.1)
    have h117_lt118 : (2 : Int) ^ 120 < (2 : Int) ^ 121 := int_pow2_lt (by decide)
    exact abs_lt.mpr ⟨by linarith only [hlo, h117_lt118], by linarith only [hup, h117_lt118]⟩
  have hrem_le_rem0 : rem ≤ fpRem0 (D a) := by
    have hnn := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := r + 1) (q := q)
      (fun j _ hj => hD_pos j hj) x
    linarith only [hrem_eq, hnn]
  have hrad_lt73 : fpRad64 rem (D (a + r)) < (2 : Int) ^ 73 :=
    (block16_q128 hr hq32 hD_pos hrem_rat hrem_pos hrem_le_rem0).2
  have hrad_pos : 0 < fpRad64 rem (D (a + r)) := by unfold fpRad64; omega
  have hiv_bnd : -((2 : Int) ^ 62) ≤ fpLo FP_P (D (a + r)) rem (fpSj MU a r q x) ∧
      fpHi FP_P (D (a + r)) rem (fpSj MU a r q x) + 1 < (2 : Int) ^ 62 := by
    unfold fpLo fpHi
    have h64_pos : (0 : Int) < (2 : Int) ^ 64 := pow_pos (by decide) 64
    have hab := abs_lt.mp hsj64_lt118
    have h126_eq : (2 : Int) ^ 126 = (2 : Int) ^ 62 * (2 : Int) ^ 64 := by rw [← pow_add]
    have hlo : -((2 : Int) ^ 62) ≤ (-fpSj64 FP_P (fpSj MU a r q x) - fpRad64 rem (D (a + r)) - 1) / (2 : Int) ^ 64 := by
      have hbig : (2 : Int) ^ 121 + (2 : Int) ^ 73 + 1 ≤ (2 : Int) ^ 126 := by norm_num
      refine (Int.le_ediv_iff_mul_le h64_pos).mpr ?_
      rw [neg_mul, ← h126_eq]
      linarith only [hab.1, hab.2, hrad_lt73, hbig]
    have hhi : (-fpSj64 FP_P (fpSj MU a r q x) + fpRad64 rem (D (a + r))) / (2 : Int) ^ 64 < (2 : Int) ^ 62 - 1 := by
      have hhi_le : (-fpSj64 FP_P (fpSj MU a r q x) + fpRad64 rem (D (a + r))) / (2 : Int) ^ 64 ≤ (2 : Int) ^ 62 - 2 := by
        have hmid : (2 : Int) ^ 121 + (2 : Int) ^ 73 ≤ ((2 : Int) ^ 62 - 2) * (2 : Int) ^ 64 := by
          rw [sub_mul, ← h126_eq]
          norm_num
        exact (Int.ediv_le_iff_le_mul h64_pos).mpr (by linarith only [hab.1, hrad_lt73, hmid, h64_pos])
      linarith only [hhi_le]
    exact ⟨hlo, by linarith only [hhi]⟩
  refine ⟨fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun m hm1 hm2 => ?_, ?_, ?_, fun xr hxr1 hxr2 => ?_⟩
  · have h1 := int_abs_lt_pow2_of_rat_lt (lt_of_le_of_lt (hx_le t ht1 ht2) (q_pow2_lt (by decide : 27 < 62)))
    exact ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2⟩
  · have h1 : |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      calc |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)|
          ≤ (2 : ℚ) ^ 27 * ((2 : ℚ) ^ 23 * (2 : ℚ) ^ 704) :=
            mul_le_mul (hx_le t ht1 ht2) (by simpa only [hP_val] using hMU_le t ht1 ht2) (abs_nonneg _) (by positivity)
        _ = (2 : ℚ) ^ 754 := by rw [← pow_add, ← pow_add]
        _ < (2 : ℚ) ^ (64 * FP_L_W - 1) := q_pow2_lt (by decide)
    have h2 : ((|x t| * |MU (a + t) (a + r)| : Int) : ℚ) < (((2 : Int) ^ (64 * FP_L_W - 1) : Int) : ℚ) := by
      rwa [Int.cast_mul, Int.cast_abs, Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
    exact Int.cast_lt.mp h2
  · exact int_abs_lt_pow2_of_rat_lt (lt_of_le_of_lt (hpart_le m hm1 hm2) (q_pow2_lt (by decide : 760 < 64 * FP_L_W - 1)))
  · exact lt_trans hsj64_lt118 (int_pow2_lt (by decide))
  · exact hiv_bnd
  · have hxr_abs : |xr| ≤ (2 : Int) ^ 62 := abs_le.mpr ⟨by linarith only [hiv_bnd.1, hxr1], by linarith only [hiv_bnd.2, hxr2]⟩
    have hu_lt : |fpSj MU a r q x + xr * (2 : Int) ^ FP_P| < (2 : Int) ^ 767 := by
      have h1 : |xr * (2 : Int) ^ FP_P| ≤ (2 : Int) ^ 766 := by
        rw [abs_mul, abs_of_pos (pow_pos (by decide : (0 : Int) < 2) FP_P)]
        calc |xr| * (2 : Int) ^ FP_P ≤ (2 : Int) ^ 62 * (2 : Int) ^ 704 :=
              mul_le_mul_of_nonneg_right hxr_abs (pow_nonneg (by decide) 704)
          _ = (2 : Int) ^ 766 := by rw [← pow_add]
      have htri_u := abs_add_le (fpSj MU a r q x) (xr * (2 : Int) ^ FP_P)
      exact lt_of_le_of_lt htri_u (lt_of_le_of_lt (add_le_add hsjI h1) (pow2_add_lt_pow2_succ (by decide : 760 < 766)))
    have hu2_lt : ((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P < (2 : Int) ^ 830 := by
      have hsq_lt : (fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P) < (2 : Int) ^ 1534 := by
        have hpow : ((2 : Int) ^ 767) * ((2 : Int) ^ 767) = (2 : Int) ^ 1534 := by rw [← pow_add]
        rw [← hpow]; exact mul_self_lt_of_abs_lt hu_lt
      have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
      exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
        have hpow : (2 : Int) ^ 830 * (2 : Int) ^ FP_P = (2 : Int) ^ 1534 := by
          rw [← pow_add, show 830 + FP_P = 1534 by decide]
        rw [hpow]; exact hsq_lt)
    have hterm_lt : fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ 1214 := by
      unfold fpTerm
      have hDr_pos := hD_pos r hr
      have hDr_lt := hD_up_I r hr
      have hnn : 0 ≤ ((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P :=
        Int.ediv_nonneg (mul_self_nonneg _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _)
      have hprod_lt : (((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P) * D (a + r) < (2 : Int) ^ 1918 := by
        calc _ < (2 : Int) ^ 830 * (2 : Int) ^ 1088 :=
              mul_lt_mul'' hu2_lt hDr_lt hnn hDr_pos.le
          _ = (2 : Int) ^ 1918 := by rw [← pow_add]
      have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
      exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
        have hpow : (2 : Int) ^ 1214 * (2 : Int) ^ FP_P = (2 : Int) ^ 1918 := by
          rw [← pow_add, show 1214 + FP_P = 1918 by decide]
        rw [hpow]; exact hprod_lt)
    have hterm_nn : 0 ≤ fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr := fpTerm_nonneg (hD_pos r hr)
    have hterm_ltW : (2 : Int) ^ 1214 < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    have hrem_ltW : (2 : Int) ^ 1087 < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    have htb : fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ (64 * FP_L_W - 1) :=
      lt_trans hterm_lt hterm_ltW
    have hrb : rem < (2 : Int) ^ (64 * FP_L_W - 1) :=
      lt_trans (lt_of_le_of_lt hrem_le_rem0 hrem0_lt) hrem_ltW
    exact {
      hu_bnd := lt_trans hu_lt (int_pow2_lt (by decide))
      hu2_bnd := lt_trans hu2_lt (int_pow2_lt (by decide))
      hterm_bnd := htb
      hrem_lo := by linarith only [hrem_pos, htb]
      hrem_hi := by linarith only [hrb, hterm_nn]
    }

private theorem tri_inv_perturbation {m : Nat} {M L : Nat → Nat → ℝ} {x w : Nat → ℝ} {eps : ℝ}
    (hm32 : m ≤ 34) (heps : 0 ≤ eps)
    (hw_eq : ∀ i < m, w i = x i + ∑ j ∈ Finset.range i, M i j * x j)
    (hw_le : ∀ i < m, |w i| ≤ 128)
    (hL_le : ∀ i < m, ∀ j < i, |L i j| ≤ 11 / 20)
    (hM_le : ∀ i < m, ∀ j < i, |M i j| ≤ (2 : ℝ) ^ 13)
    (hres : ∀ i < m, ∀ l < i,
      |M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l| ≤ eps) :
    ∀ i < m, |x i| ≤ 2499 + ((2 : ℝ) ^ 13 + 1) ^ i * (8192 * eps) := by
  let B : ℝ := (2 : ℝ) ^ 13 + 1
  have hB_pos : 0 < B := by dsimp only [B]; norm_num
  let y : Nat → ℝ := fun i => w i + ∑ j ∈ Finset.range i, L i j * w j
  have hy_le : ∀ i < m, |y i| ≤ 2499 := fun i hi => by
    calc |y i| ≤ |w i| + ∑ j ∈ Finset.range i, |L i j * w j| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ 128 + ∑ _j ∈ Finset.range i, ((11 / 20 : ℝ) * 128) := by
          refine add_le_add (hw_le i hi) (Finset.sum_le_sum fun j hj => ?_)
          rw [abs_mul]
          exact mul_le_mul (hL_le i hi j (Finset.mem_range.mp hj))
            (hw_le j (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _) (by norm_num)
      _ = 128 + (i : ℝ) * ((11 / 20 : ℝ) * 128) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 128 + 33 * ((11 / 20 : ℝ) * 128) := by
          have hi33 : (i : ℝ) ≤ 33 := by exact_mod_cast (show i ≤ 33 by omega)
          nlinarith only [hi33]
      _ ≤ 2499 := by norm_num
  let δ : Nat → ℝ := fun i => x i - y i
  have hδ_le : ∀ i < m, |δ i| ≤ B ^ i * (8192 * eps) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hMy : y i + ∑ t ∈ Finset.range i, M i t * y t =
          w i + ∑ l ∈ Finset.range i, (L i l + M i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l := by
        have hstep : ∑ t ∈ Finset.range i, M i t * y t =
            (∑ l ∈ Finset.range i, M i l * w l) +
            ∑ t ∈ Finset.range i, ∑ l ∈ Finset.range t, M i t * (L t l * w l) := by
          simp only [y, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        have hswap : ∑ t ∈ Finset.range i, ∑ l ∈ Finset.range t, M i t * (L t l * w l) =
            ∑ l ∈ Finset.range i, (∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l := by
          trans ∑ t ∈ Finset.range i, ∑ l ∈ Finset.range i, if l < t then M i t * (L t l * w l) else 0
          · refine Finset.sum_congr rfl fun t ht => ?_
            have hti := Finset.mem_range.mp ht
            rw [← Finset.sum_filter]
            have hfilt : (Finset.range i).filter (fun l => l < t) = Finset.range t := by
              ext l; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro h <;> omega
            rw [hfilt]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l hl => ?_
            have hli := Finset.mem_range.mp hl
            rw [← Finset.sum_filter, Finset.sum_mul]
            have hfilt : (Finset.range i).filter (fun t => l < t) = Finset.Ico (l + 1) i := by
              ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; constructor <;> intro h <;> omega
            rw [hfilt]
            exact Finset.sum_congr rfl fun t _ => by ring
        rw [hstep, hswap]
        simp only [y, add_mul, Finset.sum_add_distrib]; ring
      have hδ_eq : δ i = -(∑ t ∈ Finset.range i, M i t * δ t) -
          ∑ l ∈ Finset.range i, (M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l := by
        have hw_sub : (x i + ∑ t ∈ Finset.range i, M i t * x t) - (y i + ∑ t ∈ Finset.range i, M i t * y t) =
            δ i + ∑ t ∈ Finset.range i, M i t * δ t := by
          simp only [δ, mul_sub, Finset.sum_sub_distrib]; ring
        rw [← hw_eq i hi, hMy] at hw_sub
        have hcongr : ∑ l ∈ Finset.range i, (L i l + M i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l =
            ∑ l ∈ Finset.range i, (M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l :=
          Finset.sum_congr rfl fun l _ => by ring
        linarith only [hw_sub, hcongr]
      have hres_sum : |∑ l ∈ Finset.range i, (M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l| ≤
          8192 * eps := by
        calc _ ≤ ∑ l ∈ Finset.range i, |(M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l ∈ Finset.range i, (eps * 128) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hli : l < i := Finset.mem_range.mp hl
              rw [abs_mul]
              exact mul_le_mul (hres i hi l hli) (hw_le l (by omega)) (abs_nonneg _) heps
          _ = (i : ℝ) * (eps * 128) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ 64 * (eps * 128) := by
              have hi64 : (i : ℝ) ≤ 64 := by exact_mod_cast (show i ≤ 64 by omega)
              exact mul_le_mul_of_nonneg_right hi64 (mul_nonneg heps (by norm_num))
          _ = 8192 * eps := by ring
      have hM_sum : |∑ t ∈ Finset.range i, M i t * δ t| ≤
          (B ^ i - 1) * (8192 * eps) := by
        calc _ ≤ ∑ t ∈ Finset.range i, |M i t * δ t| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.range i, ((2 : ℝ) ^ 13 * (B ^ t * (8192 * eps))) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have hti := Finset.mem_range.mp ht
              rw [abs_mul]
              exact mul_le_mul (hM_le i hi t hti) (ih t hti (by omega)) (abs_nonneg _) (by norm_num)
          _ = ((2 : ℝ) ^ 13 * ∑ t ∈ Finset.range i, B ^ t) * (8192 * eps) := by
              rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => by ring
          _ = (B ^ i - 1) * (8192 * eps) := by
              rw [geom_sum_eq (by dsimp only [B]; norm_num : B ≠ 1)]
              have hsub : B - 1 = (2 : ℝ) ^ 13 := by dsimp only [B]; ring
              rw [hsub]
              have hpos : ((2 : ℝ) ^ 13) ≠ 0 := by positivity
              field_simp
      have htri : |δ i| ≤ |∑ t ∈ Finset.range i, M i t * δ t| +
          |∑ l ∈ Finset.range i, (M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l| := by
        rw [hδ_eq]
        have h1 := abs_sub (-(∑ t ∈ Finset.range i, M i t * δ t))
          (∑ l ∈ Finset.range i, (M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l) * w l)
        rwa [abs_neg] at h1
      have hB_pow_pos : 0 ≤ B ^ i := pow_nonneg hB_pos.le i
      linarith only [htri, hM_sum, hres_sum, hB_pow_pos]
  intro i hi
  have hx_eq : x i = y i + δ i := by simp [δ]
  rw [hx_eq]
  have hpow_le : B ^ i * (8192 * eps) ≤ B ^ i * (8192 * eps) := le_rfl
  have hy_abs : |y i + δ i| ≤ |y i| + |δ i| := abs_add_le _ _
  have hδ := hδ_le i hi
  have hy := hy_le i hi
  linarith only [hy_abs, hδ, hy]

private theorem dual_suffix_abs_lt_256 {MU : Nat → Nat → Int} {a s : Nat} {z : Nat → Int}
    (hmu : ∀ i < DBKZ_K, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (11 / 20 : ℝ) * (2 : ℝ) ^ FP_P)
    (hw : ∀ u, s ≤ u → u < DBKZ_K →
      |(z u : ℝ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℝ) / (2 : ℝ) ^ FP_P| ≤ 128) :
    ∀ u, s ≤ u → u < DBKZ_K → |(z u : ℚ)| < 2500 := by
  have hK16 : DBKZ_K = 20 := rfl
  obtain ⟨P2I, hP2I_eq⟩ : ∃ x : Int, x = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ FP_P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hPK : (20 * DBKZ_K : ℝ) ≤ (2 : ℝ) ^ FP_P := by
    rw [hP_castR]
    have hI : (20 * (DBKZ_K : Int)) ≤ P2I := by
      rw [hP2I_eq]
      exact (by decide : (20 * (DBKZ_K : Int)) ≤ (2 : Int) ^ 10).trans
        (pow_le_pow_right₀ (by decide) (by decide))
    have hR := Int.cast_le (R := ℝ).mpr hI
    rwa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hR
  have hLinv0 := fpDualLInv_abs_le hmu hPK
  have hres0 : ∀ i < DBKZ_K, ∀ l < i,
      |(fpDualLInv MU a i l : ℝ) / (2 : ℝ) ^ FP_P + (MU (a + i) (a + l) : ℝ) / (2 : ℝ) ^ FP_P +
        ∑ t ∈ Finset.Ico (l + 1) i,
          ((fpDualLInv MU a i t : ℝ) / (2 : ℝ) ^ FP_P) * ((MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ FP_P)| ≤
      (DBKZ_K : ℝ) / (2 : ℝ) ^ FP_P := fun i hi l hl => fpDualLInv_residual hi hl
  have hbound0 : ((2 : ℝ) ^ 13 + 1) ^ 33 * (8192 * ((DBKZ_K : ℝ) / (P2I : ℝ))) < 1 := by
    have hQ : ((2 : ℚ) ^ 13 + 1) ^ 33 * (8192 * ((DBKZ_K : ℚ) / (P2I : ℚ))) < 1 := by
      rw [← hP_castQ, hK16, Nat.cast_ofNat]
      have hB : ((2 : ℚ) ^ 13 + 1) ^ 33 ≤ (2 : ℚ) ^ 462 := by
        calc ((2 : ℚ) ^ 13 + 1) ^ 33 ≤ ((2 : ℚ) ^ 14) ^ 33 := pow_le_pow_left₀ (by norm_num) (by norm_num) 33
          _ = (2 : ℚ) ^ 462 := by rw [← pow_mul]
      have h4096 : (8192 : ℚ) * ((20 : ℚ) / (2 : ℚ) ^ FP_P) ≤ (2 : ℚ) ^ 18 / (2 : ℚ) ^ FP_P := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc ((2 : ℚ) ^ 13 + 1) ^ 33 * (8192 * ((20 : ℚ) / (2 : ℚ) ^ FP_P))
          ≤ ((2 : ℚ) ^ 13 + 1) ^ 33 * ((2 : ℚ) ^ 18 / (2 : ℚ) ^ FP_P) :=
            mul_le_mul_of_nonneg_left h4096 (by positivity)
        _ ≤ (2 : ℚ) ^ 462 * ((2 : ℚ) ^ 18 / (2 : ℚ) ^ FP_P) :=
            mul_le_mul_of_nonneg_right hB (by positivity)
        _ = (2 : ℚ) ^ 480 / (2 : ℚ) ^ FP_P := by rw [mul_div_assoc', ← pow_add]
        _ < 1 := (div_lt_one (by positivity)).mpr (q_pow2_lt (by decide : 480 < FP_P))
    exact_mod_cast hQ
  rw [hP_castR] at hmu hw hLinv0 hres0
  clear hP2I_eq hP_castR hP_castQ hPK
  set m : Nat := DBKZ_K - s
  let x : Nat → ℝ := fun i => (z (DBKZ_K - 1 - i) : ℝ)
  let M : Nat → Nat → ℝ := fun i j =>
    if j < i then (fpDualLInv MU a i j : ℝ) / (P2I : ℝ) else if j = i then 1 else 0
  let L : Nat → Nat → ℝ := fun i j =>
    if j < i then (MU (a + i) (a + j) : ℝ) / (P2I : ℝ) else if j = i then 1 else 0
  let w : Nat → ℝ := fun i => x i + ∑ j ∈ Finset.range i, M i j * x j
  have hpert := tri_inv_perturbation (m := m) (M := M) (L := L) (x := x) (w := w)
    (eps := (DBKZ_K : ℝ) / (P2I : ℝ))
    (by omega) (div_nonneg (Nat.cast_nonneg _) h2P_pos.le)
    (fun _ _ => rfl)
    (fun i hi => by
      have hw_u := hw (DBKZ_K - 1 - i) (by omega) (by omega)
      have hsum_eq : (fpSj (fpDualMU MU a) 0 (DBKZ_K - 1 - i) DBKZ_K z : ℝ) / (P2I : ℝ) =
          ∑ j ∈ Finset.range i, M i j * x j := by
        unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_bij (fun t _ => DBKZ_K - 1 - t) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
        · intro t1 ht1 t2 ht2 h; rw [Finset.mem_Ico] at ht1 ht2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨DBKZ_K - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht; rw [Finset.mem_Ico] at ht
          simp only [M, x, fpDualMU, zero_add, show DBKZ_K - 1 - t < i by omega, ite_true,
            show DBKZ_K - 1 - (DBKZ_K - 1 - i) = i by omega,
            show DBKZ_K - 1 - (DBKZ_K - 1 - t) = t by omega, Int.cast_mul]
          ring
      simpa only [w, x, hsum_eq] using hw_u)
    (fun i hi j hj => by
      simp only [L, hj, ite_true, abs_div, abs_of_pos h2P_pos]
      rw [div_le_iff₀ h2P_pos]
      simpa only [Int.cast_abs] using hmu i (by omega) j hj)
    (fun i hi j hj => by
      simp only [M, hj, ite_true, abs_div, abs_of_pos h2P_pos]
      rw [div_le_iff₀ h2P_pos]
      have h1 := hLinv0 i (by omega) j hj
      have h2 : (8 / 5 : ℝ) ^ (i - j) - 1 ≤ (2 : ℝ) ^ 13 := by
        have h20 : (8 / 5 : ℝ) ^ 19 ≤ (2 : ℝ) ^ 13 := by norm_num
        have hle : (8 / 5 : ℝ) ^ (i - j) ≤ (8 / 5 : ℝ) ^ 19 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith only [hle.trans h20]
      have h1' : |(fpDualLInv MU a i j : ℝ)| ≤ ((8 / 5 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) := by
        simpa only [Int.cast_abs] using h1
      exact h1'.trans (mul_le_mul_of_nonneg_right h2 h2P_pos.le))
    (fun i hi l hl => by
      have hres := hres0 i (by omega) l hl
      have heq : M i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, M i t * L t l =
          (fpDualLInv MU a i l : ℝ) / (P2I : ℝ) + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, ((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)) := by
        simp only [M, L, hl, ite_true]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
        simp only [h2, show l < t by omega, ite_true]
      rw [heq]; exact hres)
  intro u hu1 hu2
  set i := DBKZ_K - 1 - u
  have him : i < m := by omega
  have h1 := hpert i him
  have h2 : ((2 : ℝ) ^ 13 + 1) ^ i * (8192 * ((DBKZ_K : ℝ) / (P2I : ℝ))) < 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) h2P_pos.le))).trans_lt hbound0
  have hx_lt : |x i| < 2500 := by linarith only [h1, h2]
  have hu_eq : DBKZ_K - 1 - i = u := by omega
  have hR : |(z u : ℝ)| < 2500 := by simpa only [x, hu_eq] using hx_lt
  exact_mod_cast hR

-- =====================================================================
-- 5. Primal & Dual `FPEnumArithOk`, `DualSetupArithOk`, & `DBKZMainArith` (`dim-512`)
-- =====================================================================

private theorem mkPrimalEnumArith512 {k a q : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 256) (hq1 : 1 ≤ q) (hqK : q ≤ DBKZ_K) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 168)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams512.alpha) :
    FPEnumArithOk MU D a (a + q) aBound16 ∧
    (∀ (x : Nat → Int), fpRho FP_P MU D a q x < fpRem0 (D a) →
      (∀ t < q, |(x t : ℚ)| < (2 : ℚ) ^ 27) ∧ ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 31) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hK16 : DBKZ_K = 20 := rfl
  have hsub : a + q - a = q := by omega
  have hb := lll_bounds512 (by omega) hkN hdet0 hrows0 hlat inv
  have hD_pos : ∀ j < q, 0 < D (a + j) := fun j hj => (hb.2.2.2.2.2 (a + j) (by omega)).1
  have hDa_lo : (2 : ℚ) ^ 596 < (D a : ℚ) := (hb.2.2.2.2.2 a (by omega)).2.1
  have hD_up980 : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 980 := fun j hj =>
    (hb.2.2.2.2.2 (a + j) (by omega)).2.2
  have hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 1196 := fun j hj =>
    (hD_up980 j hj).trans (q_pow2_lt (by decide : 980 < 1196))
  have hD_up1088 : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 1088 := fun j hj =>
    (hD_up980 j hj).trans (q_pow2_lt (by decide : 980 < 1088))
  have hD_up_I : ∀ j < q, D (a + j) < (2 : Int) ^ 1088 := fun j hj => int_lt_pow2_of_rat_lt (hD_up1088 j hj)
  have hratio : ∀ j < q, (D a : ℚ) / (D (a + j) : ℚ) ≤ (10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ j := fun j hj => by
    have hDj_Q : (0 : ℚ) < (D (a + j) : ℚ) := by exact_mod_cast hD_pos j hj
    rw [div_le_iff₀ hDj_Q]
    have h0 := (hb.2.2.2.2.1 a (by omega)).2
    have hj_lo := (hb.2.2.2.2.1 (a + j) (by omega)).1
    have hgs := fp_gsSqQ_ratio inv (l := a) (j := a + j) (by omega) (by omega)
    rw [show a + j - a = j by omega] at hgs
    have h0' : (D a : ℚ) ≤ (1000001 / 1000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P := by
      have := mul_le_mul_of_nonneg_right h0 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    have hj' : (999999 / 1000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P ≤ (D (a + j) : ℚ) := by
      have := mul_le_mul_of_nonneg_right hj_lo h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    change gsSqQ R a _ ≤ (133423 / 100000 : ℚ) ^ j * gsSqQ R (a + j) _ at hgs
    have h1 : (1000001 / 1000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P ≤
        (10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ j * ((999999 / 1000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P) := by
      have hcoef : (1000001 / 1000000 : ℚ) ≤ (10001 / 9999 : ℚ) * (999999 / 1000000 : ℚ) := by norm_num
      have hmul : (1000001 / 1000000 : ℚ) * gsSqQ R a (by omega) ≤
          ((10001 / 9999 : ℚ) * (999999 / 1000000 : ℚ)) * ((133423 / 100000 : ℚ) ^ j * gsSqQ R (a + j) (by omega)) :=
        mul_le_mul hcoef hgs (bStar_props R inv.hdet a (by omega)).2.1.le (by positivity)
      calc (1000001 / 1000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P
          ≤ ((10001 / 9999 : ℚ) * (999999 / 1000000 : ℚ)) * ((133423 / 100000 : ℚ) ^ j * gsSqQ R (a + j) (by omega)) * (2 : ℚ) ^ FP_P :=
            mul_le_mul_of_nonneg_right hmul h2P_pos.le
        _ = (10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ j * ((999999 / 1000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P) := by ring
    exact h0'.trans (h1.trans (mul_le_mul_of_nonneg_left hj' (by positivity)))
  have hrt := block16_rtop_and_abound hq1 (by omega) hD_pos hDa_lo hD_up hratio
  have hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 981 := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h2 : (D a : ℚ) < (2 : ℚ) ^ 980 := by simpa only [Nat.add_zero] using hD_up980 0 hq1
    have h3 : (1001 / 1000 : ℚ) * (D a : ℚ) + 1 < (2 : ℚ) ^ 981 := by
      have h1_lt : (1 : ℚ) < (1 / 2 : ℚ) * (2 : ℚ) ^ 980 := by
        have h2lt : (2 : ℚ) < (2 : ℚ) ^ 980 := by simpa only [pow_one] using q_pow2_lt (by decide : 1 < 980)
        have hm := mul_lt_mul_of_pos_left h2lt (by norm_num : (0 : ℚ) < 1 / 2)
        simpa only [show (1 / 2 : ℚ) * 2 = 1 by norm_num] using hm
      have h2' : (1001 / 1000 : ℚ) * (D a : ℚ) < (1001 / 1000 : ℚ) * (2 : ℚ) ^ 980 :=
        mul_lt_mul_of_pos_left h2 (by norm_num)
      have h3' : (1001 / 1000 : ℚ) * (2 : ℚ) ^ 980 + (1 / 2 : ℚ) * (2 : ℚ) ^ 980 < 2 * (2 : ℚ) ^ 980 := by
        rw [← add_mul]
        exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      rw [show (981 : Nat) = 1 + 980 by decide, pow_add, pow_one]
      exact (add_lt_add h2' h1_lt).trans h3'
    have hQ981 : (fpRem0 (D a) : ℚ) < (2 : ℚ) ^ 981 := h1.trans_lt h3
    have hI981 : fpRem0 (D a) < (2 : Int) ^ 981 := int_lt_pow2_of_rat_lt hQ981
    exact hI981
  have hsuf_bnd : ∀ (s : Nat) (x : Nat → Int), s ≤ q → fpTailRho FP_P MU D a s q x < fpRem0 (D a) →
      (∀ t, s ≤ t → t < q → |(x t : ℚ)| < (2 : ℚ) ^ 27) ∧
      ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 31 := fun s x hsq htail => by
    have hu_suf : ∀ u, s ≤ u → u < q → |(x u : ℚ) + (fpSj MU a u q x : ℚ) / (2 : ℚ) ^ FP_P| ≤ (2 : ℚ) ^ 7 := fun u hu1 hu2 => by
      have hDu_pos := hD_pos u hu2
      have hDu_Q : (0 : ℚ) < (D (a + u) : ℚ) := by exact_mod_cast hDu_pos
      have hterm_le : fpTerm FP_P (D (a + u)) (fpSj MU a u q x) (x u) ≤ fpTailRho FP_P MU D a s q x :=
        Finset.single_le_sum (fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)) (Finset.mem_Ico.mpr ⟨hu1, hu2⟩)
      have hterm_lt : (fpTerm FP_P (D (a + u)) (fpSj MU a u q x) (x u) : ℚ) < (fpRem0 (D a) : ℚ) :=
        by exact_mod_cast lt_of_le_of_lt hterm_le htail
      have htb := (fpTerm_div_bounds (P := FP_P) (sj := fpSj MU a u q x) (xr := x u) hDu_pos).1
      set P2 : ℚ := (2 : ℚ) ^ FP_P
      have h1 : ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2) ^ 2 * ((D (a + u) : ℚ) / P2) <
          ((fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1) / P2 := by
        have hlt := div_lt_div_of_pos_right hterm_lt h2P_pos
        have hsp : ((fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1) / P2 =
            (fpRem0 (D a) : ℚ) / P2 + ((D (a + u) : ℚ) / P2 + 1) / P2 := by ring
        linarith only [htb, hlt, hsp]
      have h2 : ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2) ^ 2 * (D (a + u) : ℚ) <
          (fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1 := by
        have hmul := mul_lt_mul_of_pos_right h1 h2P_pos
        rw [mul_assoc, div_mul_cancel₀ _ h2P_pos.ne', div_mul_cancel₀ _ h2P_pos.ne'] at hmul; exact hmul
      have hsq : |(x u : ℚ) + (fpSj MU a u q x : ℚ) / P2| ^ 2 ≤ ((2 : ℚ) ^ 7) ^ 2 := by
        rw [sq_abs]; exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (hrt.2.2.2 u hu2)
      nlinarith only [hsq, abs_nonneg ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2)]
    let q' := q - s
    let x' : Nat → Int := fun i => x (s + i)
    let m' : Nat → Nat → ℚ := fun t i => (MU (a + (s + t)) (a + (s + i)) : ℚ) / (2 : ℚ) ^ FP_P
    have htri := fp_tri_x_bound (q := q') (x := x') (m := m') (U := (2 : ℚ) ^ 7) (by positivity)
      (fun t i hti htq => fp_mu_abs_le inv (by omega) (by omega))
      (fun i hi => by
        have hu := hu_suf (s + i) (by omega) (by omega)
        have hsum_eq : (fpSj MU a (s + i) q x : ℚ) / (2 : ℚ) ^ FP_P =
            ∑ t ∈ Finset.Ico (i + 1) q', (x' t : ℚ) * m' t i := by
          unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_bij (fun u _ => u - s) ?_ ?_ ?_ ?_
          · intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
          · intro u1 hu1 u2 hu2 heq; rw [Finset.mem_Ico] at hu1 hu2; omega
          · intro t ht; rw [Finset.mem_Ico] at ht
            exact ⟨s + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro u hu; rw [Finset.mem_Ico] at hu
            simp only [x', m', show s + (u - s) = u by omega, Int.cast_mul, mul_div_assoc]
        simpa only [x', hsum_eq] using hu)
    have hx_le : ∀ t, s ≤ t → t < q → |(x t : ℚ)| < (2 : ℚ) ^ 27 := fun t ht1 ht2 => by
      have h1 := htri.1 (t - s) (by omega)
      simp only [x', show s + (t - s) = t by omega] at h1
      have hp := pow_1502_lt_pow2_20 (r := q' - 1 - (t - s)) (by omega)
      calc |(x t : ℚ)| ≤ (2 : ℚ) ^ 7 * (1502 / 1000 : ℚ) ^ (q' - 1 - (t - s)) := h1
        _ < (2 : ℚ) ^ 7 * (2 : ℚ) ^ 20 := mul_lt_mul_of_pos_left hp (by norm_num)
        _ = (2 : ℚ) ^ 27 := by rw [← pow_add]
    refine ⟨hx_le, ?_⟩
    calc ∑ t ∈ Finset.Ico s q, |(x t : ℚ)|
        ≤ ∑ t ∈ Finset.Ico s q, (2 : ℚ) ^ 7 * (1502 / 1000 : ℚ) ^ (q' - 1 - (t - s)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hm := Finset.mem_Ico.mp ht
            have h1 := htri.1 (t - s) (by omega)
            simp only [x', show s + (t - s) = t by omega] at h1
            simpa only [q'] using h1
      _ = (2 : ℚ) ^ 7 * ∑ t ∈ Finset.Ico s q, (1502 / 1000 : ℚ) ^ (q' - 1 - (t - s)) := by
            rw [Finset.mul_sum]
      _ = (2 : ℚ) ^ 7 * ∑ r ∈ Finset.range q', (1502 / 1000 : ℚ) ^ r := by
            have hbij : ∑ t ∈ Finset.Ico s q, (1502 / 1000 : ℚ) ^ (q' - 1 - (t - s))
                = ∑ r ∈ Finset.range q', (1502 / 1000 : ℚ) ^ r := by
              refine Finset.sum_bij (fun t ht => q' - 1 - (t - s)) ?_ ?_ ?_ ?_
              · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
              · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_Ico] at ht1 ht2; omega
              · intro r hr; rw [Finset.mem_range] at hr
                exact ⟨q' - 1 - r + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro t ht; rfl
            rw [hbij]
      _ ≤ (2 : ℚ) ^ 7 * (2 * (1502 / 1000 : ℚ) ^ q') := by
            exact mul_le_mul_of_nonneg_left (geom_1502_le q') (by positivity)
      _ ≤ (2 : ℚ) ^ 7 * (2 * (2 : ℚ) ^ 20) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left (le_of_lt (pow_1502_lt_pow2_20 (by omega))) (by norm_num)
      _ = (2 : ℚ) ^ 28 := by norm_num
      _ ≤ (2 : ℚ) ^ 31 := by norm_num
  refine ⟨{
    hq_pos := by omega
    hq_le := by unfold FP_MAX_Q; omega
    hmax_lt := by decide
    hPW_pos := by decide
    hPW_gap := by decide
    hP_eq := by decide
    hLMU_pos := by decide
    hLMU_le_W := by decide
    hLW4 := by decide
    hLW_lt := by decide
    hD_pos := fun r hr => hD_pos r (by omega)
    hDa_mul1001_lt := by
      have h1 : D a < (2 : Int) ^ 1088 := by simpa only [Nat.add_zero] using hD_up_I 0 hq1
      have h0 : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 hq1
      calc 1001 * D a < 1024 * D a := by linarith only [h0]
        _ < 1024 * (2 : Int) ^ 1088 := mul_lt_mul_of_pos_left h1 (by decide)
        _ = (2 : Int) ^ 1098 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    hrem0_lt := lt_trans hrem0_lt (int_pow2_lt (by decide))
    hrem0_sh128_lt := by
      calc fpRem0 (D a) * (2 : Int) ^ 128 < (2 : Int) ^ 981 * (2 : Int) ^ 128 :=
            mul_lt_mul_of_pos_right hrem0_lt (pow_pos (by decide) 128)
        _ = (2 : Int) ^ 1109 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    hRtop_pos := by rw [hsub]; exact hrt.1
    haBound_ok := fun r hr => by rw [hsub]; exact hrt.2.1 r (by omega)
    hq128_lt := fun r hr rem hrem_p hrem_le => by
      have hq := block16_q128 (q := q) (r := r) (by omega) (by omega) hD_pos hrt.2.2.1 hrem_p hrem_le
      exact ⟨lt_trans hq.1 (Nat.pow_lt_pow_right (by decide) (by decide)),
             lt_trans hq.2 (int_pow2_lt (by decide))⟩
    htail_ok := fun r hr x rem hrem_p hrem_eq => by
      rw [hsub] at hrem_eq ⊢
      have htail_lt : fpTailRho FP_P MU D a (r + 1) q x < fpRem0 (D a) := by linarith only [hrem_p, hrem_eq]
      have hs := hsuf_bnd (r + 1) x (by omega) htail_lt
      exact block16_tail_try_ok (by omega) (by omega) hD_pos hD_up_I (hrem0_lt.trans (int_pow2_lt (by decide : 981 < 1087))) hrt.2.2.1 hrem_p (by linarith only [hrem_eq])
        (fun t ht1 ht2 => (hs.1 t (by omega) ht2).le)
        (fun u hu1 hu2 => by
          have h1 := fp_mu_abs_le inv (show a + u < k by omega) (show a + r < a + u by omega)
          have h2 : |(MU (a + u) (a + r) : ℚ)| / (2 : ℚ) ^ FP_P ≤ (2 : ℚ) ^ 23 := by
            rw [← abs_of_pos h2P_pos, ← abs_div]; linarith only [h1, show (1 : ℚ) ≤ (2 : ℚ) ^ 23 by norm_num]
          exact (div_le_iff₀ h2P_pos).mp h2)
  }, fun x hrho => by
    have htail : fpTailRho FP_P MU D a 0 q x < fpRem0 (D a) := by simpa [fpRho] using hrho
    have hs := hsuf_bnd 0 x (Nat.zero_le q) htail
    exact ⟨fun t ht => hs.1 t (Nat.zero_le t) ht,
           by simpa only [Nat.Ico_zero_eq_range] using hs.2⟩⟩

private theorem mkDualSetupAndEnumArith512 {k a : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (_hkGt : DBKZ_K < k) (hkN : k ≤ 256) (haK : a + DBKZ_K ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 168)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams512.alpha) :
    DualSetupArithOk MU D a ∧
    FPEnumArithOk (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K aBound16 ∧
    (∀ z : Nat → Int, fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z < fpRem0 (fpDualD D a 0) →
      ∀ t < DBKZ_K, (z t).natAbs ≤ 2500) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hK16 : DBKZ_K = 20 := rfl
  have hP_val : FP_P = 704 := rfl
  obtain ⟨P2I, hP2I_eq⟩ : ∃ x : Int, x = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ FP_P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_R : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hb := lll_bounds512 (by omega) hkN hdet0 hrows0 hlat inv
  have hD_pos : ∀ j < DBKZ_K, 0 < D (a + j) := fun j hj => (hb.2.2.2.2.2 (a + j) (by omega)).1
  have hmu_I : ∀ i < DBKZ_K, ∀ j < i, |MU (a + i) (a + j)| ≤ (2 : Int) ^ FP_P := fun i hi j hj => by
    have h1 := fp_mu_abs_le inv (show a + i < k by omega) (show a + j < a + i by omega)
    have h2 : |(MU (a + i) (a + j) : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
      rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      have hle1 : (502 / 1000 : ℚ) * (2 : ℚ) ^ FP_P ≤ (2 : ℚ) ^ FP_P := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (502 / 1000 : ℚ) ≤ 1) h2P_pos.le
      exact h1.trans hle1
    have h3 : ((|MU (a + i) (a + j)| : Int) : ℚ) ≤ (((2 : Int) ^ FP_P : Int) : ℚ) := by
      rwa [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
    exact Int.cast_le.mp h3
  have hmu_R : ∀ i < DBKZ_K, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (11 / 20 : ℝ) * (2 : ℝ) ^ FP_P := fun i hi j hj => by
    have h1 := fp_mu_abs_le inv (show a + i < k by omega) (show a + j < a + i by omega)
    have h2 : ((|MU (a + i) (a + j)| : Int) : ℚ) ≤ (11 / 20 : ℚ) * (P2I : ℚ) := by
      rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      rw [Int.cast_abs, ← hP_castQ]
      exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) h2P_pos.le)
    rw [hP_castR]
    have h' := Rat.cast_le (K := ℝ).mpr h2
    rwa [Rat.cast_intCast, Int.cast_abs, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_intCast] at h'
  have hPK_R : (20 * DBKZ_K : ℝ) ≤ (2 : ℝ) ^ FP_P := by
    rw [hP_castR]
    have hI : (20 * (DBKZ_K : Int)) ≤ P2I := by
      rw [hP2I_eq]
      exact (by unfold DBKZ_K; decide : (20 * (DBKZ_K : Int)) ≤ (2 : Int) ^ 10).trans
        (pow_le_pow_right₀ (by decide) (by decide))
    have hR := Int.cast_le (R := ℝ).mpr hI
    rwa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hR
  have hLinv_R := fpDualLInv_abs_le hmu_R hPK_R
  have hLinv_le : ∀ i < DBKZ_K, ∀ j < i, |fpDualLInv MU a i j| < (2 : Int) ^ 23 * (2 : Int) ^ FP_P := fun i hi j hj => by
    have h1 := hLinv_R i hi j hj
    rw [hP_castR] at h1
    have hsub_lt : (8 / 5 : ℝ) ^ (i - j) - 1 < (2 : ℝ) ^ 23 := by
      have h85 := pow_8_5_le_pow2_23_R (r := i - j) (by omega)
      linarith only [h85]
    have h2 : ((8 / 5 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) < (2 : ℝ) ^ 23 * (P2I : ℝ) :=
      mul_lt_mul_of_pos_right hsub_lt h2P_R
    have h3 : ((|fpDualLInv MU a i j| : Int) : ℝ) < (((2 : Int) ^ 23 * P2I : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; exact h1.trans_lt h2
    rw [← hP2I_eq]
    exact Int.cast_lt.mp h3
  have hDD0 : fpDualD D a 0 = (2 : Int) ^ FP_P := by
    unfold fpDualD
    have hpos := hD_pos (DBKZ_K - 1) (by omega)
    rw [Nat.sub_zero, Int.mul_ediv_cancel_left _ hpos.ne']
  have hDD_lo_hi : ∀ r < DBKZ_K, 0 < fpDualD D a r ∧
      (fpDualD D a r : ℚ) < (2 : ℚ) ^ 1088 ∧
      (fpDualD D a 0 : ℚ) / (fpDualD D a r : ℚ) ≤ (10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ r := fun r hr => by
    set j := DBKZ_K - 1 - r
    have hj : j < DBKZ_K := by omega
    have hDj_pos := hD_pos j hj
    have hDlast_pos := hD_pos (DBKZ_K - 1) (by omega)
    have hDj_Q : (0 : ℚ) < (D (a + j) : ℚ) := by exact_mod_cast hDj_pos
    have hDlast_Q : (0 : ℚ) < (D (a + (DBKZ_K - 1)) : ℚ) := by exact_mod_cast hDlast_pos
    have hrat_D : (D (a + j) : ℚ) / (D (a + (DBKZ_K - 1)) : ℚ) ≤ (1000001 / 999999 : ℚ) * (133423 / 100000 : ℚ) ^ r := by
      rw [div_le_iff₀ hDlast_Q]
      have h1 := (hb.2.2.2.2.1 (a + j) (by omega)).2
      have h2 := (hb.2.2.2.2.1 (a + (DBKZ_K - 1)) (by omega)).1
      have hgs := fp_gsSqQ_ratio inv (l := a + j) (j := a + (DBKZ_K - 1)) (by omega) (by omega)
      rw [show a + (DBKZ_K - 1) - (a + j) = r by omega] at hgs
      have h1' : (D (a + j) : ℚ) ≤ (1000001 / 1000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P := by
        have := mul_le_mul_of_nonneg_right h1 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
      have h2' : (999999 / 1000000 : ℚ) * gsSqQ R (a + (DBKZ_K - 1)) (by omega) * (2 : ℚ) ^ FP_P ≤ (D (a + (DBKZ_K - 1)) : ℚ) := by
        have := mul_le_mul_of_nonneg_right h2 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
      change gsSqQ R (a + j) _ ≤ (133423 / 100000 : ℚ) ^ r * gsSqQ R (a + (DBKZ_K - 1)) _ at hgs
      calc (D (a + j) : ℚ)
          ≤ (1000001 / 1000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P := h1'
        _ ≤ (1000001 / 1000000 : ℚ) * ((133423 / 100000 : ℚ) ^ r * gsSqQ R (a + (DBKZ_K - 1)) (by omega)) * (2 : ℚ) ^ FP_P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgs (by norm_num)) h2P_pos.le
        _ = (1000001 / 999999 : ℚ) * (133423 / 100000 : ℚ) ^ r * ((999999 / 1000000 : ℚ) * gsSqQ R (a + (DBKZ_K - 1)) (by omega) * (2 : ℚ) ^ FP_P) := by ring
        _ ≤ (1000001 / 999999 : ℚ) * (133423 / 100000 : ℚ) ^ r * (D (a + (DBKZ_K - 1)) : ℚ) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
    have hD_div_up : (D (a + (DBKZ_K - 1)) : ℚ) / (D (a + j) : ℚ) < (2 : ℚ) ^ 384 := by
      rw [div_lt_iff₀ hDj_Q]
      have h1 := (hb.2.2.2.2.2 (a + (DBKZ_K - 1)) (by omega)).2.2
      have h2 := (hb.2.2.2.2.2 (a + j) (by omega)).2.1
      calc (D (a + (DBKZ_K - 1)) : ℚ) < (2 : ℚ) ^ 980 := h1
        _ = (2 : ℚ) ^ 384 * (2 : ℚ) ^ 596 := by rw [← pow_add]
        _ < (2 : ℚ) ^ 384 * (D (a + j) : ℚ) := mul_lt_mul_of_pos_left h2 (by positivity)
    have hdd_eq : fpDualD D a r = (D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P) / D (a + j) := rfl
    have hdd_le : (fpDualD D a r : ℚ) ≤ (D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) := by
      rw [hdd_eq, le_div_iff₀ hDj_Q]
      have hI := Int.ediv_mul_le (D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P) hDj_pos.ne'
      have hQ := Int.cast_le (R := ℚ).mpr hI
      rwa [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hQ
    have hdd_ge : (D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) - 1 < (fpDualD D a r : ℚ) := by
      rw [hdd_eq, sub_lt_iff_lt_add, div_lt_iff₀ hDj_Q]
      have hlt := Int.lt_ediv_add_one_mul_self (D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P) hDj_pos
      have hQ := Int.cast_lt (R := ℚ).mpr hlt
      rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_mul, Int.cast_add, Int.cast_one] at hQ
      exact hQ
    have hdd_up : (fpDualD D a r : ℚ) < (2 : ℚ) ^ 1088 := by
      calc (fpDualD D a r : ℚ)
          ≤ ((D (a + (DBKZ_K - 1)) : ℚ) / (D (a + j) : ℚ)) * (2 : ℚ) ^ FP_P := by
            rwa [div_mul_eq_mul_div]
        _ < (2 : ℚ) ^ 384 * (2 : ℚ) ^ 704 := mul_lt_mul_of_pos_right hD_div_up h2P_pos
        _ = (2 : ℚ) ^ 1088 := by rw [← pow_add]
    have hdd_lo : (2 : ℚ) ^ 689 < (fpDualD D a r : ℚ) := by
      have h1 : (D (a + j) : ℚ) / (D (a + (DBKZ_K - 1)) : ℚ) < (2 : ℚ) ^ 14 :=
        (hrat_D.trans (mul_le_mul_of_nonneg_left (pow_alpha512_le_15000 (by unfold DBKZ_K at hr; omega)) (by norm_num))).trans_lt (by norm_num)
      have h2 : (2 : ℚ) ^ 690 < (D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) := by
        rw [lt_div_iff₀ hDj_Q]
        have h3 := mul_lt_mul_of_pos_left h1 hDlast_Q
        rw [mul_div_cancel₀ _ hDlast_Q.ne'] at h3
        have h4 : (2 : ℚ) ^ 690 * (D (a + j) : ℚ) < (2 : ℚ) ^ 690 * ((2 : ℚ) ^ 14 * (D (a + (DBKZ_K - 1)) : ℚ)) :=
          mul_lt_mul_of_pos_left (by linarith only [h3]) (by positivity)
        have h5 : (2 : ℚ) ^ 690 * ((2 : ℚ) ^ 14 * (D (a + (DBKZ_K - 1)) : ℚ)) = (D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ 704 := by
          rw [← mul_assoc, ← pow_add, mul_comm]
        exact h4.trans_eq h5
      have h6 : (2 : ℚ) ^ 689 + 1 ≤ (2 : ℚ) ^ 690 := by
        rw [show (690 : Nat) = 1 + 689 by decide, pow_add, pow_one, two_mul]
        exact add_le_add le_rfl (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
      exact (lt_sub_iff_add_lt.mpr (h6.trans_lt h2)).trans hdd_ge
    have hdd_pos : 0 < fpDualD D a r := by
      have : (0 : ℚ) < (fpDualD D a r : ℚ) := lt_trans (by positivity) hdd_lo
      exact Int.cast_pos.mp this
    have hdd_rat : (fpDualD D a 0 : ℚ) / (fpDualD D a r : ℚ) ≤ (10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ r := by
      have hdd_Q : (0 : ℚ) < (fpDualD D a r : ℚ) := by exact_mod_cast hdd_pos
      rw [div_le_iff₀ hdd_Q, hDD0]
      have h1_tiny : (1 : ℚ) ≤ (1 / 1000000 : ℚ) * ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) := by
        have h1 : (1000000 : ℚ) ≤ (2 : ℚ) ^ 689 :=
          (by norm_num : (1000000 : ℚ) ≤ (2 : ℚ) ^ 20).trans (q_pow2_le (by decide : 20 ≤ 689))
        have hquot_gt : (1000000 : ℚ) < (D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) :=
          h1.trans_lt (hdd_lo.trans_le hdd_le)
        linarith only [hquot_gt]
      have hdd_lo2 : (999999 / 1000000 : ℚ) * ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) ≤ (fpDualD D a r : ℚ) := by
        linarith only [hdd_ge, h1_tiny]
      have hinv_rat : (2 : ℚ) ^ FP_P ≤ (1000001 / 999999 : ℚ) * (133423 / 100000 : ℚ) ^ r *
          ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) := by
        have hstep := mul_le_mul_of_nonneg_right hrat_D (div_nonneg (mul_nonneg hDlast_Q.le h2P_pos.le) hDj_Q.le)
        have hcancel : (D (a + j) : ℚ) / (D (a + (DBKZ_K - 1)) : ℚ) * ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) =
            (2 : ℚ) ^ FP_P := by field_simp [hDj_Q.ne', hDlast_Q.ne']
        rwa [hcancel] at hstep
      have hcoef : (1000001 / 999999 : ℚ) ≤ (10001 / 9999 : ℚ) * (999999 / 1000000 : ℚ) := by norm_num
      have hmul : (1000001 / 999999 : ℚ) * (133423 / 100000 : ℚ) ^ r * ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) ≤
          (10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ r * (fpDualD D a r : ℚ) := by
        calc _ ≤ ((10001 / 9999 : ℚ) * (999999 / 1000000 : ℚ)) * (133423 / 100000 : ℚ) ^ r *
                ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
          _ = (10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ r *
                ((999999 / 1000000 : ℚ) * ((D (a + (DBKZ_K - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ))) := by ring
          _ ≤ (10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ r * (fpDualD D a r : ℚ) :=
              mul_le_mul_of_nonneg_left hdd_lo2 (by positivity)
      rw [Int.cast_pow, Int.cast_ofNat]
      exact hinv_rat.trans hmul
    exact ⟨hdd_pos, hdd_up, hdd_rat⟩
  have hds_ok : DualSetupArithOk MU D a := {
    hPW_pos := by decide
    hPW_gap := by decide
    hP_eq := by decide
    hLMU_pos := by decide
    hLMU_le_W := by decide
    hLmu_lt := by decide
    hPW_lt := by decide
    hLW_lt := by decide
    hMult_lt := by decide
    hConst_lt := by decide
    hK_lt := by decide
    hD_pos := hD_pos
    hD_last_sh := by
      have h1 : D (a + (DBKZ_K - 1)) < (2 : Int) ^ 980 := int_lt_pow2_of_rat_lt (hb.2.2.2.2.2 (a + (DBKZ_K - 1)) (by omega)).2.2
      calc D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P < (2 : Int) ^ 980 * (2 : Int) ^ 704 :=
            mul_lt_mul_of_pos_right h1 (pow_pos (by decide) 704)
        _ = (2 : Int) ^ 1684 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := int_pow2_lt (by decide)
    hDualD_fit := fun r hr => lt_trans (int_lt_pow2_of_rat_lt (hDD_lo_hi r hr).2.1) (int_pow2_lt (by decide))
    hLInv_fit_MU := fun i hi j hj =>
      (hLinv_le i hi j hj).trans (by rw [hP_val, ← pow_add]; exact int_pow2_lt (by decide))
    hProd_fit := fun i hi j hj t hjt hti => by
      have hL := hLinv_le i hi t hti
      have hM := hmu_I t (by omega) j (by omega)
      have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
      have hprod : |fpDualLInv MU a i t * MU (a + t) (a + j)| < (2 : Int) ^ 23 * (2 : Int) ^ FP_P * (2 : Int) ^ FP_P := by
        calc |fpDualLInv MU a i t * MU (a + t) (a + j)|
            = |fpDualLInv MU a i t| * |MU (a + t) (a + j)| := abs_mul _ _
          _ ≤ |fpDualLInv MU a i t| * (2 : Int) ^ FP_P := mul_le_mul_of_nonneg_left hM (abs_nonneg _)
          _ < ((2 : Int) ^ 23 * (2 : Int) ^ FP_P) * (2 : Int) ^ FP_P := mul_lt_mul_of_pos_right hL hdiv_pos
      have hquot : |(fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| ≤ (2 : Int) ^ 23 * (2 : Int) ^ FP_P := by
        have hab := abs_lt.mp hprod
        exact abs_le.mpr ⟨(Int.le_ediv_iff_mul_le hdiv_pos).mpr (by rw [neg_mul]; exact hab.1.le),
                          (Int.ediv_le_iff_le_mul hdiv_pos).mpr (by linarith only [hab.2, hdiv_pos])⟩
      exact hquot.trans_lt (by rw [hP_val, ← pow_add]; exact int_pow2_lt (by decide))
    hAcc_fit := fun i hi j hj m hm1 hm2 => by
      have hM := hmu_I i hi j hj
      have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
      have hsum : |∑ t ∈ Finset.Ico (j + 1) m, (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| ≤
          (64 : Int) * ((2 : Int) ^ 23 * (2 : Int) ^ FP_P) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _t ∈ Finset.Ico (j + 1) m, ((2 : Int) ^ 23 * (2 : Int) ^ FP_P) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
              have hL := hLinv_le i hi t (by omega)
              have hMt := hmu_I t (by omega) j (by omega)
              have hprod : |fpDualLInv MU a i t * MU (a + t) (a + j)| < (2 : Int) ^ 23 * (2 : Int) ^ FP_P * (2 : Int) ^ FP_P := by
                calc |fpDualLInv MU a i t * MU (a + t) (a + j)|
                    = |fpDualLInv MU a i t| * |MU (a + t) (a + j)| := abs_mul _ _
                  _ ≤ |fpDualLInv MU a i t| * (2 : Int) ^ FP_P := mul_le_mul_of_nonneg_left hMt (abs_nonneg _)
                  _ < ((2 : Int) ^ 23 * (2 : Int) ^ FP_P) * (2 : Int) ^ FP_P := mul_lt_mul_of_pos_right hL hdiv_pos
              have hab := abs_lt.mp hprod
              exact abs_le.mpr ⟨(Int.le_ediv_iff_mul_le hdiv_pos).mpr (by rw [neg_mul]; exact hab.1.le),
                                (Int.ediv_le_iff_le_mul hdiv_pos).mpr (by linarith only [hab.2, hdiv_pos])⟩
          _ = ((Finset.Ico (j + 1) m).card : Int) * ((2 : Int) ^ 23 * (2 : Int) ^ FP_P) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 64 * ((2 : Int) ^ 23 * (2 : Int) ^ FP_P) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [Nat.card_Ico]; exact_mod_cast (by omega : m - (j + 1) ≤ 64)
      have htot : |MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| ≤
          (2 : Int) ^ 734 := by
        have htri := abs_add_le (MU (a + i) (a + j)) (∑ t ∈ Finset.Ico (j + 1) m, (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P)
        have h1 : (2 : Int) ^ FP_P + 64 * ((2 : Int) ^ 23 * (2 : Int) ^ FP_P) ≤ (2 : Int) ^ 734 := by
          rw [hP_val]
          have hring : ∀ x : Int, x + 64 * ((2 : Int) ^ 23 * x) = (1 + 64 * 8388608) * x := fun x => by ring
          rw [hring ((2 : Int) ^ 704), show (734 : Nat) = 30 + 704 by decide, pow_add]
          exact mul_le_mul_of_nonneg_right (by decide) (pow_nonneg (by decide) 704)
        exact htri.trans ((add_le_add hM hsum).trans h1)
      exact htot.trans_lt (int_pow2_lt (by decide))
  }
  have hDD_pos : ∀ j < DBKZ_K, 0 < fpDualD D a (0 + j) := fun j hj => by simpa using (hDD_lo_hi j hj).1
  have hDD0_lo : (2 : ℚ) ^ 596 < (fpDualD D a 0 : ℚ) := by
    rw [hDD0, Int.cast_pow, Int.cast_ofNat]; exact q_pow2_lt (by decide : 596 < FP_P)
  have hDD_up : ∀ j < DBKZ_K, (fpDualD D a (0 + j) : ℚ) < (2 : ℚ) ^ 1196 := fun j hj => by
    have h1 : (fpDualD D a (0 + j) : ℚ) < (2 : ℚ) ^ 1088 := by
      simpa only [Nat.zero_add] using (hDD_lo_hi j hj).2.1
    exact h1.trans (q_pow2_lt (by decide : 1088 < 1196))
  have hDD_up_I : ∀ j < DBKZ_K, fpDualD D a (0 + j) < (2 : Int) ^ 1088 := fun j hj =>
    int_lt_pow2_of_rat_lt (by simpa only [Nat.zero_add] using (hDD_lo_hi j hj).2.1)
  have hDD_rat : ∀ j < DBKZ_K, (fpDualD D a 0 : ℚ) / (fpDualD D a (0 + j) : ℚ) ≤ (10001 / 9999 : ℚ) * (133423 / 100000 : ℚ) ^ j :=
    fun j hj => by simpa using (hDD_lo_hi j hj).2.2
  have hrt := block16_rtop_and_abound (a := 0) (q := DBKZ_K - 0) (by decide) (by decide)
    (fun j hj => hDD_pos j (by omega)) hDD0_lo (fun j hj => hDD_up j (by omega)) (fun j hj => hDD_rat j (by omega))
  have hrem0_lt : fpRem0 (fpDualD D a 0) < (2 : Int) ^ 705 := by
    rw [hDD0]
    unfold fpRem0
    have h1 : (1001 * (2 : Int) ^ FP_P) / 1000 + 1 < 2 * (2 : Int) ^ FP_P := by
      have hdiv : (1001 * (2 : Int) ^ FP_P) / 1000 ≤ (2 : Int) ^ FP_P + (2 : Int) ^ FP_P / 500 := by
        exact (Int.ediv_le_iff_le_mul (by decide : (0 : Int) < 1000)).mpr (by
          have hP_ge : (1000 : Int) ≤ (2 : Int) ^ FP_P := by rw [hP_val]; exact (by decide : (1000 : Int) ≤ (2 : Int) ^ 10).trans (pow_le_pow_right₀ (by decide) (by decide))
          have h500 : (2 : Int) ^ FP_P - 500 ≤ 500 * ((2 : Int) ^ FP_P / 500) := by
            have h1' := Int.mul_ediv_add_emod ((2 : Int) ^ FP_P) 500
            have h2' := Int.emod_lt_of_pos ((2 : Int) ^ FP_P) (by decide : (0 : Int) < 500)
            linarith only [h1', h2']
          linarith only [hP_ge, h500])
      have h500_lt : (2 : Int) ^ FP_P / 500 + 1 < (2 : Int) ^ FP_P := by
        have hP_gt : (1000 : Int) < (2 : Int) ^ FP_P := by rw [hP_val]; exact (by decide : (1000 : Int) < (2 : Int) ^ 10).trans_le (pow_le_pow_right₀ (by decide) (by decide))
        have hle := Int.ediv_mul_le ((2 : Int) ^ FP_P) (by decide : (500 : Int) ≠ 0)
        linarith only [hP_gt, hle]
      linarith only [hdiv, h500_lt]
    rw [← pow_succ', hP_val] at h1
    exact h1
  have hsuf_dual : ∀ (s : Nat) (z : Nat → Int), s ≤ DBKZ_K →
      fpTailRho FP_P (fpDualMU MU a) (fpDualD D a) 0 s DBKZ_K z < fpRem0 (fpDualD D a 0) →
      ∀ u, s ≤ u → u < DBKZ_K → |(z u : ℚ)| < 2500 := fun s z hsK htail => by
    have hu_suf : ∀ u, s ≤ u → u < DBKZ_K →
        |(z u : ℝ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℝ) / (2 : ℝ) ^ FP_P| ≤ 128 := fun u hu1 hu2 => by
      have hDu_pos : 0 < fpDualD D a u := by simpa only [Nat.zero_add] using hDD_pos u hu2
      have hDu_Q : (0 : ℚ) < (fpDualD D a u : ℚ) := by exact_mod_cast hDu_pos
      have hterm_le : fpTerm FP_P (fpDualD D a (0 + u)) (fpSj (fpDualMU MU a) 0 u DBKZ_K z) (z u) ≤
          fpTailRho FP_P (fpDualMU MU a) (fpDualD D a) 0 s DBKZ_K z :=
        Finset.single_le_sum (fun j hj => fpTerm_nonneg (hDD_pos j (Finset.mem_Ico.mp hj).2)) (Finset.mem_Ico.mpr ⟨hu1, hu2⟩)
      have hterm_lt : (fpTerm FP_P (fpDualD D a u) (fpSj (fpDualMU MU a) 0 u DBKZ_K z) (z u) : ℚ) < (fpRem0 (fpDualD D a 0) : ℚ) := by
        simpa only [Nat.zero_add] using (show (fpTerm FP_P (fpDualD D a (0 + u)) (fpSj (fpDualMU MU a) 0 u DBKZ_K z) (z u) : ℚ) < (fpRem0 (fpDualD D a 0) : ℚ) from
          by exact_mod_cast lt_of_le_of_lt hterm_le htail)
      have htb := (fpTerm_div_bounds (P := FP_P) (sj := fpSj (fpDualMU MU a) 0 u DBKZ_K z) (xr := z u) hDu_pos).1
      set P2 : ℚ := (2 : ℚ) ^ FP_P
      have h1 : ((z u : ℚ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℚ) / P2) ^ 2 * ((fpDualD D a u : ℚ) / P2) <
          ((fpRem0 (fpDualD D a 0) : ℚ) + (fpDualD D a u : ℚ) / P2 + 1) / P2 := by
        have hlt := div_lt_div_of_pos_right hterm_lt h2P_pos
        have hsp : ((fpRem0 (fpDualD D a 0) : ℚ) + (fpDualD D a u : ℚ) / P2 + 1) / P2 =
            (fpRem0 (fpDualD D a 0) : ℚ) / P2 + ((fpDualD D a u : ℚ) / P2 + 1) / P2 := by ring
        linarith only [htb, hlt, hsp]
      have h2 : ((z u : ℚ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℚ) / P2) ^ 2 * (fpDualD D a u : ℚ) <
          (fpRem0 (fpDualD D a 0) : ℚ) + (fpDualD D a u : ℚ) / P2 + 1 := by
        have hmul := mul_lt_mul_of_pos_right h1 h2P_pos
        rw [mul_assoc, div_mul_cancel₀ _ h2P_pos.ne', div_mul_cancel₀ _ h2P_pos.ne'] at hmul; exact hmul
      have hsq : |(z u : ℚ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℚ) / P2| ^ 2 ≤ ((2 : ℚ) ^ 7) ^ 2 := by
        rw [sq_abs]; exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (by simpa only [Nat.zero_add] using hrt.2.2.2 u hu2)
      have hQ : |(z u : ℚ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℚ) / P2| ≤ 128 := by
        nlinarith only [hsq, abs_nonneg ((z u : ℚ) + (fpSj (fpDualMU MU a) 0 u DBKZ_K z : ℚ) / P2)]
      have hR := Rat.cast_le (K := ℝ).mpr hQ
      rwa [Rat.cast_abs, Rat.cast_add, Rat.cast_intCast, Rat.cast_div, Rat.cast_intCast,
           show ((P2 : ℚ) : ℝ) = (2 : ℝ) ^ FP_P from rat_cast_pow2 FP_P, Rat.cast_ofNat] at hR
    exact dual_suffix_abs_lt_256 (s := s) hmu_R hu_suf
  exact ⟨hds_ok, {
    hq_pos := by decide
    hq_le := by decide
    hmax_lt := by decide
    hPW_pos := by decide
    hPW_gap := by decide
    hP_eq := by decide
    hLMU_pos := by decide
    hLMU_le_W := by decide
    hLW4 := by decide
    hLW_lt := by decide
    hD_pos := fun r hr => hDD_pos r (by omega)
    hDa_mul1001_lt := by
      rw [hDD0]
      calc 1001 * (2 : Int) ^ FP_P < (2 : Int) ^ 10 * (2 : Int) ^ 704 :=
            mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) 704)
        _ = (2 : Int) ^ 714 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    hrem0_lt := lt_trans hrem0_lt (int_pow2_lt (by decide))
    hrem0_sh128_lt := by
      calc fpRem0 (fpDualD D a 0) * (2 : Int) ^ 128 < (2 : Int) ^ 705 * (2 : Int) ^ 128 :=
            mul_lt_mul_of_pos_right hrem0_lt (pow_pos (by decide) 128)
        _ = (2 : Int) ^ 833 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    hRtop_pos := by
      generalize FP_P = P
      exact mk_fpRTop_pos (by decide) (fun j hj => hDD_pos j (by omega))
    haBound_ok := hrt.2.1
    hq128_lt := fun r hr rem hrem_p hrem_le => by
      have hq := block16_q128 (q := DBKZ_K - 0) (r := r) hr (by decide)
        (fun j hj => hDD_pos j (by omega)) hrt.2.2.1 hrem_p hrem_le
      exact ⟨lt_trans hq.1 (Nat.pow_lt_pow_right (by decide) (by decide)),
             lt_trans hq.2 (int_pow2_lt (by decide))⟩
    htail_ok := fun r hr z rem hrem_p hrem_eq => by
      simp only [Nat.sub_zero] at hrem_eq ⊢
      have htail_lt : fpTailRho FP_P (fpDualMU MU a) (fpDualD D a) 0 (r + 1) DBKZ_K z < fpRem0 (fpDualD D a 0) := by linarith only [hrem_p, hrem_eq]
      have hs := hsuf_dual (r + 1) z (by omega) htail_lt
      exact block16_tail_try_ok (by omega) (by unfold DBKZ_K; omega) hDD_pos hDD_up_I (hrem0_lt.trans (int_pow2_lt (by decide : 705 < 1087)))
        (fun j hj => hrt.2.2.1 j (by omega)) hrem_p (by linarith only [hrem_eq])
        (fun t ht1 ht2 => (hs t (by omega) ht2).le.trans (by norm_num))
        (fun u hu1 hu2 => by
          simp only [Nat.zero_add, fpDualMU]
          have h1 := hLinv_le (DBKZ_K - 1 - r) (by omega) (DBKZ_K - 1 - u) (by omega)
          have h2 : ((|fpDualLInv MU a (DBKZ_K - 1 - r) (DBKZ_K - 1 - u)| : Int) : ℚ) ≤ (((2 : Int) ^ 23 * (2 : Int) ^ FP_P : Int) : ℚ) :=
            Int.cast_le.mpr h1.le
          rwa [Int.cast_abs, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat] at h2)
  }, fun z hrho t ht => by
    have htail : fpTailRho FP_P (fpDualMU MU a) (fpDualD D a) 0 0 DBKZ_K z < fpRem0 (fpDualD D a 0) := by
      simpa [fpRho] using hrho
    have h1 := hsuf_dual 0 z (Nat.zero_le _) htail t (Nat.zero_le t) ht
    have h2 : ((z t).natAbs : ℚ) < (2500 : ℚ) := by rwa [← Int.cast_abs, ← Int.natCast_natAbs] at h1
    exact (Nat.le_of_lt (by exact_mod_cast h2))⟩

private theorem fpRho_e0_eq {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a q : Nat}
    (hq : 1 ≤ q) :
    fpRho P MU D a q (fun t => if t = 0 then 1 else 0) = D a := by
  let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
  have h2P_ne : (2 : Int) ^ P ≠ 0 := by positivity
  unfold fpRho fpTailRho
  rw [Nat.Ico_zero_eq_range]
  rw [Finset.sum_eq_single 0]
  · have hsj0 : fpSj MU a 0 q e0 = 0 := by
      unfold fpSj
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht1 := (Finset.mem_Ico.mp ht).1
      simp only [e0, show t ≠ 0 by omega, ite_false, zero_mul]
    simp only [Nat.add_zero, hsj0, fpTerm, e0, ite_true, one_mul, zero_add]
    rw [Int.mul_ediv_cancel_left _ h2P_ne, Int.mul_ediv_cancel_left _ h2P_ne]
  · intro r hr hne
    have hsjr : fpSj MU a r q e0 = 0 := by
      unfold fpSj
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht1 := (Finset.mem_Ico.mp ht).1
      simp only [e0, show t ≠ 0 by omega, ite_false, zero_mul]
    simp [fpTerm, hsjr, e0, hne]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private theorem rowSqQ_le_of_rowMax {k : Nat} {R : Fin k → Fin k → Int} {M : Nat}
    (hkN : k ≤ 256) {r : Nat} (hr : r < k) (hm : rowMax k (fromFinRow k R) r ≤ M) :
    rowSqQ R r hr ≤ (256 : ℚ) * (M : ℚ) ^ 2 := by
  rw [rowSqQ_eq_sum]
  have hsum : ∑ c : Fin k, (R ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, (M : ℚ) ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 : (fromFinRow k R r c.val).natAbs ≤ M := (natAbs_le_rowMax c.isLt).trans hm
    simp only [fromFinRow, hr, c.isLt, and_self, dite_true] at h1
    have h2 : |(R ⟨r, hr⟩ c : ℚ)| ≤ (M : ℚ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h1
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hkQ : (k : ℚ) ≤ 256 := by exact_mod_cast hkN
  exact hsum.trans (mul_le_mul_of_nonneg_right hkQ (by positivity))

private theorem primal_hprec512 {k : Nat} (hkN : k ≤ 256) :
    let eps8 : ℝ := 100 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ FP_P)
    let du : ℝ := (152 / 100) * (((2 : ℚ) ^ 31 : ℚ) : ℝ) * eps8
    let rat : ℝ := (((2 : ℚ) ^ 275 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 107 : ℚ) : ℝ)
    (DBKZ_K : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
      (1 + eps8) * rat * du ^ 2 +
      (2 * (((2 : ℚ) ^ 275 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 107 : ℚ) : ℝ))) ≤
      (1 / 10000 : ℝ) := by
  intro eps8 du rat
  let eps8Q : ℚ := 100 * ((311 / 100 : ℚ) ^ k / (2 : ℚ) ^ FP_P)
  let duQ : ℚ := (152 / 100) * (2 : ℚ) ^ 31 * eps8Q
  let ratQ : ℚ := (2 : ℚ) ^ 275 / (1 / (2 : ℚ) ^ 107)
  have hP_val : FP_P = 704 := rfl
  have hK16 : DBKZ_K = 20 := rfl
  have hratQ : ratQ = (2 : ℚ) ^ 382 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 277 := by
    dsimp only [eps8Q]; rw [hP_val]
    have h8 : (311 / 100 : ℚ) ^ k ≤ (2 : ℚ) ^ 420 :=
      (pow_le_pow_right₀ (by norm_num) hkN).trans pow_311_512_le
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 100 * (311 / 100 : ℚ) ^ k * (2 : ℚ) ^ 277 ≤ 100 * (2 : ℚ) ^ 420 * (2 : ℚ) ^ 277 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 (by norm_num)) (by positivity)
      _ ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 420 * (2 : ℚ) ^ 277 := by
          have : (100 : ℚ) ≤ (2 : ℚ) ^ 7 := by norm_num
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity)
      _ = 1 * (2 : ℚ) ^ 704 := by
          rw [show (704 : Nat) = 7 + 420 + 277 by decide, pow_add, pow_add, one_mul]
      _ ≤ 1 * (2 : ℚ) ^ 704 := le_rfl
  have heps_1 : eps8Q ≤ 1 := heps_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hdu_nn : 0 ≤ duQ := by positivity
  have hdu_le : duQ ≤ 1 / (2 : ℚ) ^ 245 := by
    dsimp only [duQ]
    calc (152 / 100) * (2 : ℚ) ^ 31 * eps8Q
        ≤ 2 * (2 : ℚ) ^ 31 * (1 / (2 : ℚ) ^ 277) := by
          have hcoef : (152 / 100 : ℚ) ≤ 2 := by norm_num
          exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity)) heps_le (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 32 / (2 : ℚ) ^ 277 := by rw [← pow_succ', mul_one_div]
      _ = 1 / (2 : ℚ) ^ 245 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 245 := le_rfl
  have ht1 : eps8Q ≤ 1 / (2 : ℚ) ^ 30 :=
    heps_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide)))
  have ht2 : 2 * (1 + eps8Q) * (2 : ℚ) ^ 191 * duQ ≤ 1 / (2 : ℚ) ^ 30 := by
    calc 2 * (1 + eps8Q) * (2 : ℚ) ^ 191 * duQ
        ≤ 2 * 2 * (2 : ℚ) ^ 191 * (1 / (2 : ℚ) ^ 245) := by
          apply mul_le_mul _ hdu_le hdu_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 193 / (2 : ℚ) ^ 245 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 52 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht3 : (1 + eps8Q) * ratQ * duQ ^ 2 ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ]
    calc (1 + eps8Q) * (2 : ℚ) ^ 382 * duQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 382 * (1 / (2 : ℚ) ^ 245) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hdu_nn hdu_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 383 / (2 : ℚ) ^ 490 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 382 = (2 : ℚ) ^ 383 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 107 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht4 : (2 * (2 : ℚ) ^ 275 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 107)) ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hP_val]
    have hden : (2 : ℚ) ^ 704 * (1 / (2 : ℚ) ^ 107) = (2 : ℚ) ^ 597 := by
      rw [show (704 : Nat) = 597 + 107 by decide, pow_add, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
    rw [hden]
    have hnum : 2 * (2 : ℚ) ^ 275 + 1 ≤ (2 : ℚ) ^ 277 := by
      have h2a : (2 : ℚ) * (2 : ℚ) ^ 275 = (2 : ℚ) ^ 276 := by rw [← pow_succ']
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 276 := one_le_pow₀ (by norm_num)
      rw [h2a, show (277 : Nat) = 1 + 276 by decide, pow_add, pow_one, two_mul]
      exact add_le_add le_rfl h1
    calc (2 * (2 : ℚ) ^ 275 + 1) / (2 : ℚ) ^ 597
        ≤ (2 : ℚ) ^ 277 / (2 : ℚ) ^ 597 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 320 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have hQ : (DBKZ_K : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 191 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 275 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 107))) ≤ (1 / 10000 : ℚ) := by
    rw [hK16]
    have hsum : eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 191 * duQ + (1 + eps8Q) * ratQ * duQ ^ 2 +
        (2 * (2 : ℚ) ^ 275 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 107)) ≤ 4 / (2 : ℚ) ^ 30 :=
      (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by norm_num)
    calc (20 : ℚ) * _ ≤ (20 : ℚ) * (4 / (2 : ℚ) ^ 30) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 10000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by
    dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 191 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 382 = ((2 : ℚ) ^ 191) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]
    rw [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div, Rat.cast_pow]
    simp only [Rat.cast_div, Rat.cast_ofNat]
    rw [rat_cast_pow2 FP_P]
  have hdu_R : (duQ : ℝ) = du := by
    dsimp only [duQ, du]
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
    simp only [Rat.cast_div, Rat.cast_ofNat, rat_cast_pow2]
    rw [heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have hdu2_R : (((duQ ^ 2 : ℚ) : ℝ)) = du ^ 2 := by rw [Rat.cast_pow, hdu_R]
  have hterm2_R : (((2 * (1 + eps8Q) * (2 : ℚ) ^ 191 * duQ : ℚ) : ℝ)) =
      2 * (1 + eps8) * Real.sqrt rat * du := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one,
        heps_R, hdu_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + eps8Q) * ratQ * duQ ^ 2 : ℚ) : ℝ)) =
      (1 + eps8) * rat * du ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_add, Rat.cast_one, heps_R, hrat_R, hdu2_R]
  have hterm4_R : ((((2 * (2 : ℚ) ^ 275 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 107)) : ℚ) : ℝ)) =
      (2 * (((2 : ℚ) ^ 275 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 107 : ℚ) : ℝ)) := by
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_mul, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 10000 : ℚ) : ℝ)) = (1 / 10000 : ℝ) := by norm_num
  have hlhs_R : ((((DBKZ_K : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 191 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 275 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 107))) : ℚ) : ℝ)) =
      (DBKZ_K : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
        (1 + eps8) * rat * du ^ 2 +
        (2 * (((2 : ℚ) ^ 275 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 107 : ℚ) : ℝ))) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        heps_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

private theorem dual_hprec512 {k : Nat} (hkN : k ≤ 256) :
    let eps8 : ℝ := 152 * ((311 / 100 : ℝ) ^ k / (2 : ℝ) ^ FP_P)
    let rat : ℝ := (((2 : ℚ) ^ 275 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 107 : ℚ) : ℝ)
    let C_d : ℝ := ((2 : ℝ) ^ 42) * eps8
    (DBKZ_K : ℝ) * (4 * eps8 + 2 / (2 : ℝ) ^ FP_P +
      2 * (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * Real.sqrt rat * C_d +
      (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * rat * C_d ^ 2 +
      (16384 : ℝ) * (2 * rat + 2) / (2 : ℝ) ^ FP_P) ≤ (1 / 10000 : ℝ) := by
  intro eps8 rat C_d
  let eps8Q : ℚ := 152 * ((311 / 100 : ℚ) ^ k / (2 : ℚ) ^ FP_P)
  let ratQ : ℚ := (2 : ℚ) ^ 275 / (1 / (2 : ℚ) ^ 107)
  let C_dQ : ℚ := ((2 : ℚ) ^ 42) * eps8Q
  have hP_val : FP_P = 704 := rfl
  have hK16 : DBKZ_K = 20 := rfl
  have hratQ : ratQ = (2 : ℚ) ^ 382 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 276 := by
    dsimp only [eps8Q]; rw [hP_val]
    have h8 : (311 / 100 : ℚ) ^ k ≤ (2 : ℚ) ^ 420 :=
      (pow_le_pow_right₀ (by norm_num) hkN).trans pow_311_512_le
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 152 * (311 / 100 : ℚ) ^ k * (2 : ℚ) ^ 276 ≤ 152 * (2 : ℚ) ^ 420 * (2 : ℚ) ^ 276 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 (by norm_num)) (by positivity)
      _ ≤ (2 : ℚ) ^ 8 * (2 : ℚ) ^ 420 * (2 : ℚ) ^ 276 := by
          have : (152 : ℚ) ≤ (2 : ℚ) ^ 8 := by norm_num
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity)
      _ = 1 * (2 : ℚ) ^ 704 := by
          rw [show (704 : Nat) = 8 + 420 + 276 by decide, pow_add, pow_add, one_mul]
      _ ≤ 1 * (2 : ℚ) ^ 704 := le_rfl
  have h2_le : 2 / (2 : ℚ) ^ FP_P ≤ 2 / (2 : ℚ) ^ 276 := by
    rw [hP_val]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (q_pow2_le (by decide : 276 ≤ 704))
  have hepsD_le : 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 273 := by
    calc 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P
        ≤ 4 * (1 / (2 : ℚ) ^ 276) + 2 / (2 : ℚ) ^ 276 :=
          add_le_add (mul_le_mul_of_nonneg_left heps_le (by norm_num)) h2_le
      _ = (6 : ℚ) / (2 : ℚ) ^ 276 := by rw [mul_one_div, ← add_div]; norm_num
      _ ≤ (8 : ℚ) / (2 : ℚ) ^ 276 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (2 : ℚ) ^ 273 := by
          rw [div_eq_div_iff (by positivity) (by positivity), one_mul, show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_add]
  have hepsD_1 : 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P ≤ 1 :=
    hepsD_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hCd_nn : 0 ≤ C_dQ := by positivity
  have hCd_le : C_dQ ≤ 1 / (2 : ℚ) ^ 234 := by
    dsimp only [C_dQ]
    calc ((2 : ℚ) ^ 42) * eps8Q
        ≤ (2 : ℚ) ^ 42 * (1 / (2 : ℚ) ^ 276) := mul_le_mul (by norm_num) heps_le (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 42 / (2 : ℚ) ^ 276 := by rw [mul_one_div]
      _ = 1 / (2 : ℚ) ^ 234 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ht1 : 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 24 :=
    hepsD_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide : 24 ≤ 273)))
  have ht2 : 2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 191 * C_dQ ≤ 1 / (2 : ℚ) ^ 24 := by
    calc 2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 191 * C_dQ
        ≤ 2 * 2 * (2 : ℚ) ^ 191 * (1 / (2 : ℚ) ^ 234) := by
          apply mul_le_mul _ hCd_le hCd_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 193 / (2 : ℚ) ^ 234 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 41 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 24 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide : 24 ≤ 41))
  have ht3 : (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * ratQ * C_dQ ^ 2 ≤ 1 / (2 : ℚ) ^ 24 := by
    rw [hratQ]
    calc (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 382 * C_dQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 382 * (1 / (2 : ℚ) ^ 234) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hCd_nn hCd_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 383 / (2 : ℚ) ^ 468 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 382 = (2 : ℚ) ^ 383 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 85 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 24 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide : 24 ≤ 85))
  have ht4 : (16384 : ℚ) * (2 * ratQ + 2) / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 24 := by
    rw [hratQ, hP_val]
    have hnum : (16384 : ℚ) * (2 * (2 : ℚ) ^ 382 + 2) ≤ (2 : ℚ) ^ 398 := by
      have h1 : (2 : ℚ) ≤ (2 : ℚ) ^ 383 := by simpa only [pow_one] using q_pow2_le (by decide : 1 ≤ 383)
      have h2 : 2 * (2 : ℚ) ^ 382 + 2 ≤ (2 : ℚ) ^ 384 := by
        have h2a : (2 : ℚ) * (2 : ℚ) ^ 382 = (2 : ℚ) ^ 383 := by rw [← pow_succ']
        rw [h2a, show (384 : Nat) = 1 + 383 by decide, pow_add, pow_one, two_mul]
        exact add_le_add le_rfl (le_trans h1 (by norm_num))
      calc (16384 : ℚ) * (2 * (2 : ℚ) ^ 382 + 2)
          ≤ (2 : ℚ) ^ 14 * (2 : ℚ) ^ 384 := mul_le_mul (by norm_num) h2 (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 398 := by rw [← pow_add]
    calc (16384 : ℚ) * (2 * (2 : ℚ) ^ 382 + 2) / (2 : ℚ) ^ 704
        ≤ (2 : ℚ) ^ 398 / (2 : ℚ) ^ 704 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 306 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 24 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide : 24 ≤ 306))
  have hQ : (DBKZ_K : ℚ) * (4 * eps8Q + 2 / (2 : ℚ) ^ FP_P +
      2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 191 * C_dQ +
      (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * ratQ * C_dQ ^ 2 +
      (16384 : ℚ) * (2 * ratQ + 2) / (2 : ℚ) ^ FP_P) ≤ (1 / 10000 : ℚ) := by
    rw [hK16]
    have hsum : 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P +
        2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 191 * C_dQ +
        (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * ratQ * C_dQ ^ 2 +
        (16384 : ℚ) * (2 * ratQ + 2) / (2 : ℚ) ^ FP_P ≤ 4 / (2 : ℚ) ^ 24 :=
      (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by norm_num)
    calc (20 : ℚ) * _ ≤ (20 : ℚ) * (4 / (2 : ℚ) ^ 24) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 10000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by
    dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 191 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 382 = ((2 : ℚ) ^ 191) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]
    rw [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div, Rat.cast_pow]
    simp only [Rat.cast_div, Rat.cast_ofNat]
    rw [rat_cast_pow2 FP_P]
  have hCd_R : (C_dQ : ℝ) = C_d := by
    dsimp only [C_dQ, C_d]; rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have h2div_R : (((2 / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) = 2 / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_div, Rat.cast_ofNat, rat_cast_pow2 FP_P]
  have h4eps_R : (((4 * eps8Q + 2 / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) = 4 * eps8 + 2 / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, heps_R, h2div_R]
  have h1p_R : (((1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) = 1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_add, Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, heps_R, h2div_R]
  have hCd2_R : (((C_dQ ^ 2 : ℚ) : ℝ)) = C_d ^ 2 := by rw [Rat.cast_pow, hCd_R]
  have hterm2_R : (((2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 191 * C_dQ : ℚ) : ℝ)) =
      2 * (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * Real.sqrt rat * C_d := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, h1p_R, hCd_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * ratQ * C_dQ ^ 2 : ℚ) : ℝ)) =
      (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * rat * C_d ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, h1p_R, hrat_R, hCd2_R]
  have hterm4_R : ((((16384 : ℚ) * (2 * ratQ + 2) / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) =
      (16384 : ℝ) * (2 * rat + 2) / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
        hrat_R, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 10000 : ℚ) : ℝ)) = (1 / 10000 : ℝ) := by norm_num
  have hlhs_R : ((((DBKZ_K : ℚ) * (4 * eps8Q + 2 / (2 : ℚ) ^ FP_P +
      2 * (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ 191 * C_dQ +
      (1 + 4 * eps8Q + 2 / (2 : ℚ) ^ FP_P) * ratQ * C_dQ ^ 2 +
      (16384 : ℚ) * (2 * ratQ + 2) / (2 : ℚ) ^ FP_P) : ℚ) : ℝ)) =
      (DBKZ_K : ℝ) * (4 * eps8 + 2 / (2 : ℝ) ^ FP_P +
        2 * (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * Real.sqrt rat * C_d +
        (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * rat * C_d ^ 2 +
        (16384 : ℝ) * (2 * rat + 2) / (2 : ℝ) ^ FP_P) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        h4eps_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

theorem mkDBKZMainArith512 {k : Nat} (B0 : Fin k → Fin k → Int)
    (hk1 : 1 ≤ k) (hkN : k ≤ 256)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 168) :
    DBKZMainArith fpParams512 B0 aBound16 aBound16
      (2000 * (605 * (k * (k - 1) / 2))) 27 12 (2 ^ 173) 2500 (2 ^ 142) (1 / 10000) where
  hLB_lt := by decide
  hLBtmp_lt := by decide
  hLmu_lt := by decide
  hLW_lt12 := by decide
  hMult_lt := by decide
  hConst_lt := by decide
  hDualOff_le := by decide
  hK_tri_lt := by decide
  hK_sq_lt := by decide
  hLexp_lt := by decide
  hTours_lt := by
    have hk2 : k * k ≤ 256 * 256 := Nat.mul_le_mul hkN hkN
    unfold DBKZ_L_EXP DBKZ_K; omega
  hBuP_lt := by decide
  hPhiP_fit := by
    have he : 64 * FP_L_B - 1 = 191 := by decide
    change ((2 ^ 173 : Nat) : Int) < (2 : Int) ^ (64 * FP_L_B - 1)
    rw [he, Nat.cast_pow, Nat.cast_ofNat]; exact int_pow2_lt (by decide)
  hUD_lt := by decide
  hUD_Bu := by decide
  hPhiD_fit := by
    have he : 64 * FP_L_B - 1 = 191 := by decide
    change ((3 ^ 12 * 2500 * 2 ^ 142 : Nat) : Int) < (2 : Int) ^ (64 * FP_L_B - 1)
    have hnat : 3 ^ 12 * 2500 * 2 ^ 142 < 2 ^ 191 := by
      calc 3 ^ 12 * 2500 * 2 ^ 142 < 2 ^ 31 * 2 ^ 142 :=
            Nat.mul_lt_mul_of_pos_right (by decide : 3 ^ 12 * 2500 < 2 ^ 31) (Nat.pow_pos (by decide))
        _ = 2 ^ 173 := by rw [← pow_add]
        _ < 2 ^ 191 := nat_pow2_lt (by decide)
    rw [he]
    have h := Int.ofNat_lt.mpr hnat
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  hη0 := by norm_num
  hη1 := by norm_num
  hdet0 := hdet0
  hrows0 := fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide))
  hrows0_297 := fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide))
  halpha_le1353 := by unfold fpParams512; norm_num
  hS1_le := by
    unfold FPParams.S1 fpParams512
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact q_pow2_le (by decide : 182 ≤ 308)
  hPhiP_le := by
    show (2 ^ 173 : Nat) ≤ 2 ^ 298
    exact Nat.pow_le_pow_right (by decide) (by decide)
  hDualIns_le := by decide
  he_half_eq := rfl
  hphi0 := fun hk2 =>
    hadamard_lllPhi_bound512 B0 hdet0 hk2 (fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide)))
  hprimal_enum := fun R MU D a q hk2 hq1 hqK haq hlat inv =>
    (mkPrimalEnumArith512 hk2 hkN hq1 hqK haq hdet0 hrows0 hlat inv).1
  hprimal_euclid := fun R MU D bestX a q haq hk2 hq1 hqK hlat inv hnz_bx hmin_bx => by
    have hb := lll_bounds512 (by omega) hkN hdet0 hrows0 hlat inv
    have hpe := mkPrimalEnumArith512 hk2 hkN hq1 hqK haq hdet0 hrows0 hlat inv
    let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    have he0_nz : ∃ t < q, e0 t ≠ 0 := ⟨0, by omega, by simp [e0]⟩
    have hrho_lt : fpRho FP_P MU D a q bestX < fpRem0 (D a) := by
      have h1 := hmin_bx e0 he0_nz
      have h2 : fpRho FP_P MU D a q e0 = D a := fpRho_e0_eq hq1
      have h3 : D a < fpRem0 (D a) := fpRem0_gt (hb.2.2.2.2.2 a (by omega)).1
      linarith only [h1, h2, h3]
    have hbx_bnd := hpe.2 bestX hrho_lt
    have hbx_lt : ∀ t < q, (bestX t).natAbs < 2 ^ 27 := fun t ht => by
      have h1 := hbx_bnd.1 t ht
      have h2 : ((bestX t).natAbs : ℚ) < ((2 ^ 27 : Nat) : ℚ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact h1
      exact Nat.cast_lt.mp h2
    have hbx_sum_nat : ∑ t ∈ Finset.range q, (bestX t).natAbs ≤ 2 ^ 31 := by
      have h1 : ((∑ t ∈ Finset.range q, (bestX t).natAbs : Nat) : ℚ) ≤ ((2 ^ 31 : Nat) : ℚ) := by
        push_cast
        have hcongr : ∑ t ∈ Finset.range q, ((bestX t).natAbs : ℚ) = ∑ t ∈ Finset.range q, |(bestX t : ℚ)| :=
          Finset.sum_congr rfl fun t _ => by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [hcongr]; exact hbx_bnd.2
      exact Nat.cast_le.mp h1
    have hphiP : primalPhi k a q bestX (fromFinRow k R) ≤ 2 ^ 173 := by
      unfold primalPhi
      calc ∑ t ∈ Finset.range q, (bestX t).natAbs * rowMax k (fromFinRow k R) (a + t)
          ≤ ∑ t ∈ Finset.range q, (bestX t).natAbs * 2 ^ 142 :=
            Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _ (hb.2.2.2.1 (a + t) (by have := Finset.mem_range.mp ht; omega))
        _ = (∑ t ∈ Finset.range q, (bestX t).natAbs) * 2 ^ 142 := (Finset.sum_mul ..).symm
        _ ≤ 2 ^ 31 * 2 ^ 142 := Nat.mul_le_mul_right _ hbx_sum_nat
        _ = 2 ^ 173 := by rw [← pow_add]
    have hrm_le : ∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ 2 ^ 173 := fun t ht =>
      (hb.2.2.2.1 (a + t) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by decide))
    have hrel_bx := (primal_fpRho_rel_bounds haq hqK inv hb.1 hb.2.1 (by positivity) hnz_bx hbx_bnd.2 (by positivity)
      (primal_hprec512 hkN)).1
    refine ⟨hbx_lt, hphiP, hrm_le, hrel_bx, fun y hy_nz hy_le => ?_⟩
    have hy_leQ : fpProjQForm R a q haq y ≤ gsSqQ R a (by omega) := by
      rw [gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)] at hy_le
      exact Rat.cast_le.mp hy_le
    have hy_u : ∀ r < q, |(y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        (y t : ℚ) * (if ht : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0)| ≤ 128 := fun r hr => by
      have hterm : gsSqQ R (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
          fpProjQForm R a q haq y := by
        unfold fpProjQForm
        have h := Finset.single_le_sum (s := Finset.range q)
          (f := fun j => if hj : j < q then gsSqQ R (a + j) (by omega) *
            ((y j : ℚ) + ∑ t ∈ Finset.Ico (j + 1) q,
              if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + j) (by omega) (by omega) else 0) ^ 2 else 0)
          (fun j _ => by
            by_cases hj : j < q
            · simp only [hj, dite_true]; exact mul_nonneg (bStar_props R inv.hdet (a + j) (by omega)).2.1.le (sq_nonneg _)
            · simp only [hj, dite_false]; exact le_rfl)
          (Finset.mem_range.mpr hr)
        simpa only [hr, dite_true] using h
      have hgs_pos := (bStar_props R inv.hdet (a + r) (by omega)).2.1
      have hrat : gsSqQ R a (by omega) ≤ (133423 / 100000 : ℚ) ^ r * gsSqQ R (a + r) (by omega) := by
        have h := fp_gsSqQ_ratio inv (l := a) (j := a + r) (by omega) (by omega)
        rw [show a + r - a = r by omega] at h
        exact h
      have h16_sq : gsSqQ R a (by omega) ≤ 128 ^ 2 * gsSqQ R (a + r) (by omega) :=
        hrat.trans (mul_le_mul_of_nonneg_right
          ((pow_alpha512_le_15000 (by unfold DBKZ_K at hqK; omega)).trans (by norm_num)) hgs_pos.le)
      have hsq_le : ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤ 128 ^ 2 := by
        have hmul : gsSqQ R (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
            gsSqQ R (a + r) (by omega) * 128 ^ 2 := by linarith only [hterm, hy_leQ, h16_sq]
        exact le_of_mul_le_mul_left hmul hgs_pos
      have hcongr : ∑ t ∈ Finset.Ico (r + 1) q,
            (y t : ℚ) * (if ht : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) =
          ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hmem := Finset.mem_Ico.mp ht
        simp only [hmem.2, show r < t by omega, and_self, dite_true]
      rw [hcongr]
      rw [← sq_abs] at hsq_le
      nlinarith only [hsq_le, abs_nonneg ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0)]
    let mY : Nat → Nat → ℚ := fun t r =>
      if h : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0
    have htri := fp_tri_x_bound (q := q) (x := y) (m := mY) (U := 128) (by norm_num)
      (fun t r hrt htq => by
        simp only [mY, htq, hrt, and_self, dite_true]
        exact (inv.hmu (a + t) (a + r) (by omega) (by omega)).trans (by norm_num))
      hy_u
    have hsumY : ∑ t ∈ Finset.range q, |(y t : ℚ)| ≤ (2 : ℚ) ^ 31 := by
      calc ∑ t ∈ Finset.range q, |(y t : ℚ)|
          ≤ ∑ t ∈ Finset.range q, (2 : ℚ) ^ 7 * (1502 / 1000 : ℚ) ^ (q - 1 - t) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have htq := Finset.mem_range.mp ht
            calc |(y t : ℚ)| ≤ 128 * (1502 / 1000 : ℚ) ^ (q - 1 - t) := htri.1 t htq
              _ = (2 : ℚ) ^ 7 * (1502 / 1000 : ℚ) ^ (q - 1 - t) := by
                  rw [show (128 : ℚ) = (2 : ℚ) ^ 7 by norm_num]
        _ = (2 : ℚ) ^ 7 * ∑ t ∈ Finset.range q, (1502 / 1000 : ℚ) ^ (q - 1 - t) := by
            rw [Finset.mul_sum]
        _ = (2 : ℚ) ^ 7 * ∑ r ∈ Finset.range q, (1502 / 1000 : ℚ) ^ r := by
            have hbij : ∑ t ∈ Finset.range q, (1502 / 1000 : ℚ) ^ (q - 1 - t)
                = ∑ r ∈ Finset.range q, (1502 / 1000 : ℚ) ^ r := by
              refine Finset.sum_bij (fun t ht => q - 1 - t) ?_ ?_ ?_ ?_
              · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_range]; omega
              · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_range] at ht1 ht2; omega
              · intro r hr; rw [Finset.mem_range] at hr
                exact ⟨q - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
              · intro t ht; rfl
            rw [hbij]
        _ ≤ (2 : ℚ) ^ 7 * (2 * (1502 / 1000 : ℚ) ^ q) := by
            exact mul_le_mul_of_nonneg_left (geom_1502_le q) (by positivity)
        _ ≤ (2 : ℚ) ^ 7 * (2 * (2 : ℚ) ^ 20) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left (le_of_lt (pow_1502_lt_pow2_20 (by unfold DBKZ_K at hqK; omega))) (by norm_num)
        _ = (2 : ℚ) ^ 28 := by norm_num
        _ ≤ (2 : ℚ) ^ 31 := by norm_num
    exact (primal_fpRho_rel_bounds haq hqK inv hb.1 hb.2.1 (by positivity) hy_nz hsumY (by positivity)
      (primal_hprec512 hkN)).2
  hpost_primal_lll := fun R R' MU D a hkGt haK hlat inv hblk hrm' => by
    have hb := lll_bounds512 (by omega) hkN hdet0 hrows0 hlat inv
    have hdetR' : (Matrix.of R').det ≠ 0 := by
      have h := det_sq_eq_of_sameRowLat hblk.sameLat
      intro h0; rw [h0, zero_pow (by decide)] at h
      exact inv.hdet (sq_eq_zero_iff.mp h)
    have hrows' : ∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams512.M_sq_0 := fun r hr => by
      by_cases hin : a ≤ r ∧ r < a + DBKZ_K
      · have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 173 := by
          have h := hrm' (r - a) (by omega)
          rw [show a + (r - a) = r by omega] at h
          exact h
        have h1 := rowSqQ_le_of_rowMax hkN hr hrm
        calc rowSqQ R' r hr ≤ (256 : ℚ) * ((2 ^ 173 : Nat) : ℚ) ^ 2 := h1
          _ = (2 : ℚ) ^ 354 := by
              rw [Nat.cast_pow, Nat.cast_ofNat, show (256 : ℚ) = (2 : ℚ) ^ 8 by norm_num, ← pow_mul, ← pow_add]
          _ ≤ (2 : ℚ) ^ 354 := q_pow2_le (by decide)
      · have hrow_eq : rowSqQ R' r hr = rowSqQ R r hr := by
          rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hlt : r < a
          · rw [hblk.fixLeft ⟨r, hr⟩ hlt]
          · rw [hblk.fixRight ⟨r, hr⟩ (by dsimp; omega)]
        rw [hrow_eq]; exact (hb.2.2.1 r hr).trans (q_pow2_le (by decide))
    exact ⟨hrows', hadamard_lllPhi_bound512 R' hdetR' (by unfold DBKZ_K at hkGt; omega) hrows'⟩
  hdual_setup := fun R MU D a hkGt haK hlat inv => by
    have hb := lll_bounds512 (by omega) hkN hdet0 hrows0 hlat inv
    have hds := mkDualSetupAndEnumArith512 hkGt hkN haK hdet0 hrows0 hlat inv
    have hbm : blockMax k a (fromFinRow k R) ≤ 2 ^ 142 := by
      unfold blockMax
      exact Finset.sup_le fun t ht => hb.2.2.2.1 (a + t) (by have := Finset.mem_range.mp ht; omega)
    exact ⟨hds.1, hds.2.1, hbm⟩
  hdual_euclid := fun R MU D bestX a haK hkGt hlat inv hnz_bx hmin_bx => by
    have hb := lll_bounds512 (by omega) hkN hdet0 hrows0 hlat inv
    have hds := mkDualSetupAndEnumArith512 hkGt hkN haK hdet0 hrows0 hlat inv
    let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    have he0_nz : ∃ t < DBKZ_K, e0 t ≠ 0 := ⟨0, by decide, by simp [e0]⟩
    have hDD0_pos : 0 < fpDualD D a 0 := by
      unfold fpDualD
      have hpos := (hb.2.2.2.2.2 (a + (DBKZ_K - 1)) (by omega)).1
      rw [Nat.sub_zero, Int.mul_ediv_cancel_left _ hpos.ne']; positivity
    have hrho_lt : fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K bestX < fpRem0 (fpDualD D a 0) := by
      have h1 := hmin_bx e0 he0_nz
      have h2 : fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K e0 = fpDualD D a 0 := fpRho_e0_eq (by decide)
      have h3 : fpDualD D a 0 < fpRem0 (fpDualD D a 0) := fpRem0_gt hDD0_pos
      linarith only [h1, h2, h3]
    have hbx_le := hds.2.2 bestX hrho_lt
    have hrel_bx := (dual_fpRho_rel_bounds haK inv hb.1 hb.2.1 (by positivity) hnz_bx (dual_hprec512 hkN)).1
    exact ⟨hbx_le, hrel_bx, fun z hz_nz =>
      (dual_fpRho_rel_bounds haK inv hb.1 hb.2.1 (by positivity) hz_nz (dual_hprec512 hkN)).2⟩
  hpost_dual_lll := fun R R' MU D a hkGt haK hlat inv hblk hbm' => by
    have hb := lll_bounds512 (by omega) hkN hdet0 hrows0 hlat inv
    have hdetR' : (Matrix.of R').det ≠ 0 := by
      have h := det_sq_eq_of_sameRowLat hblk.sameLat
      intro h0; rw [h0, zero_pow (by decide)] at h
      exact inv.hdet (sq_eq_zero_iff.mp h)
    have hbm_le : blockMax k a (fromFinRow k R') ≤ 2 ^ 173 := by
      refine hbm'.trans ?_
      calc 3 ^ 12 * 2500 * 2 ^ 142 ≤ 2 ^ 31 * 2 ^ 142 :=
            Nat.mul_le_mul_right _ (by decide : 3 ^ 12 * 2500 ≤ 2 ^ 31)
        _ = 2 ^ 173 := by rw [← pow_add]
    have hrows' : ∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams512.M_sq_0 := fun r hr => by
      by_cases hin : a ≤ r ∧ r < a + DBKZ_K
      · have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 173 := by
          have h1 := rowMax_le_blockMax (k := k) (a := a) (t := r - a) (B := fromFinRow k R') (by omega)
          rw [show a + (r - a) = r by omega] at h1
          exact h1.trans hbm_le
        have h2 := rowSqQ_le_of_rowMax hkN hr hrm
        calc rowSqQ R' r hr ≤ (256 : ℚ) * ((2 ^ 173 : Nat) : ℚ) ^ 2 := h2
          _ = (2 : ℚ) ^ 354 := by
              rw [Nat.cast_pow, Nat.cast_ofNat, show (256 : ℚ) = (2 : ℚ) ^ 8 by norm_num, ← pow_mul, ← pow_add]
          _ ≤ (2 : ℚ) ^ 354 := q_pow2_le (by decide)
      · have hrow_eq : rowSqQ R' r hr = rowSqQ R r hr := by
          rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hlt : r < a
          · rw [hblk.fixLeft ⟨r, hr⟩ hlt]
          · rw [hblk.fixRight ⟨r, hr⟩ (by dsimp; omega)]
        rw [hrow_eq]; exact (hb.2.2.1 r hr).trans (q_pow2_le (by decide))
    exact ⟨hrows', hadamard_lllPhi_bound512 R' hdetR' (by unfold DBKZ_K at hkGt; omega) hrows'⟩

end HermiteSVP.Gen

end _mod_Submission_FPDBKZArith512
