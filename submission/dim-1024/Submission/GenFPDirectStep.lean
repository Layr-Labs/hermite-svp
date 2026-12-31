import Submission.GenFPLLL
import Submission.FPEnumChernoff128
import Submission.FPEnumRM128
import Submission.FPEnumLocBridge
import Submission.GenFPEuclidPrimal128
import Submission.GenFPDualSetupQ
import Submission.GenFPEuclidDualQ
import Submission.FPSlideDualBarrier

/-!
# Verified `fp_direct_step` (`2311..2436`) & `fp_direct_run` (`2437..2451`)

Connects the runtime-`q` RV64IM fixed-point primal/dual enumeration + Euclid + dirty-hooked LLL
primitives into the two core SlideDual building blocks:

1. **`run_fp_direct_step` (`2311..2436`)**:
   - Primal (`mode = 0`) and Dual (`mode = 1`) single-step block reduction on `[a, stop)` (`2 ≤ q ≤ 96`)
     with a caller-supplied `ChernoffProfile q gsRatio` (`c ≤ 45`, `fZ 0 ≤ 3`, `nodeUB ≤ nodeCap`).
   - Exact `ChernoffProfile` transport from exact `gsRatio` to fixed-point `D (a+j)/D a` (or
     `fpDualDQ / fpDualDQ 0`) with `+0.1%` node overhead (`fpNodeUB nodeCap := (1001 * nodeCap + 999) / 1000`).
   - If `1000 * bestRem ≥ 992 * D_ref` (`x10 = 0`): basis unchanged, certifies `PrimalCleanFP 9919 10000`
     (mode 0) or `DualCleanFP 9919 10000` (mode 1).
   - If `1000 * bestRem < 992 * D_ref` (`x10 = 1`): runs `euclid` + `mark_dirty(tgt)` + `fplll_run`,
     certifying `1000 * bD'[tgt] < 993 * bD[tgt]`, `DirtyTrack dlay 993 1000 sp_chk`, `SpanOrDropB 9501 10000`
     at all `r ≤ a ∨ stop ≤ r`, `bD' m ≤ bD m` at `m ≤ a ∨ stop ≤ m ∨ m = tgt`, and `PrimalPostMin`
     (extending cleanly across trimmed tail vectors to `PrimalBlockCE`!) for mode 0.
2. **`run_fp_direct_run` (`2437..2451`)**:
   - Loops `run_fp_direct_step` on Level-0 blocks (`q ≤ 30`, pure-LLL Chernoff `nodeCapLLL`) up to
     `fuel1` iterations via strict `993/1000` drop on `bD[tgt]` until `PrimalCleanFP`/`DualCleanFP`
     (when `rep = 1`) or single-step `PrimalBlockCE` (when `rep = 0`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Gen.FPSlideDualBarrier

-- =====================================================================
-- 1. Pure-Math Helpers: `fromFinRow`, `SameRowLat`, Chernoff Transport, `PrimalPostMin`, `PrimalBlockCE`
-- =====================================================================

/-- Convert `Fin k → Fin k → Int` to `Nat → Nat → Int` (zero outside `[0, k)`). -/
def fromFinRow (k : Nat) (R : Fin k → Fin k → Int) (r c : Nat) : Int :=
  if h : r < k ∧ c < k then R ⟨r, h.1⟩ ⟨c, h.2⟩ else 0

theorem toFinRow_fromFinRow {k : Nat} (R : Fin k → Fin k → Int) :
    toFinRow k (fromFinRow k R) = R := by
  funext i c; simp [toFinRow, fromFinRow, i.isLt, c.isLt]

theorem fpRho_nonneg {P a q : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {x : Nat → Int}
    (hD : ∀ j < q, 0 < D (a + j)) : 0 ≤ fpRho P MU D a q x :=
  Finset.sum_nonneg fun j hj => fpTerm_nonneg (hD j (Finset.mem_Ico.mp hj).2)

theorem sameRowLat_symm {k : Nat} {A B : Fin k → Fin k → Int}
    (h : SameRowLat A B) : SameRowLat B A := ⟨h.2, h.1⟩

private theorem getS_mul_small_nat {s s' : State} {dst src L m : Nat}
    (hL : 0 < L) (hm_lt : m < 2 ^ 64)
    (hmul : getU s' dst L = (getU s src L * (BitVec.ofNat 64 m).toNat) % 2 ^ (64 * L))
    (hnn : 0 ≤ getS s src L)
    (hfit : (m : Int) * getS s src L < (2 : Int) ^ (64 * L - 1)) :
    getS s' dst L = (m : Int) * getS s src L := by
  have h1 := getS_mul_small_eq hL hmul
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt] at h1
  have hlo : -((2 : Int) ^ (64 * L - 1)) ≤ getS s src L * (m : Int) := by
    have : (0 : Int) ≤ getS s src L * (m : Int) := mul_nonneg hnn (Int.natCast_nonneg m)
    have : (0 : Int) ≤ (2 : Int) ^ (64 * L - 1) := by positivity
    linarith
  have hhi : getS s src L * (m : Int) < (2 : Int) ^ (64 * L - 1) := by linarith
  rw [h1 hlo hhi]; ring

theorem dirtyTrack_of_mem_left {regions : MemoryRegions} {k inL outL num den sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries}
    {B0 B1 : Fin k → Fin k → Int} {s0 s1 s2 : State}
    (heq : ∀ slot : Fin 5, slot.val < sp → rdW s1 (dlay.frameDirty slot.val) = rdW s0 (dlay.frameDirty slot.val))
    (h12 : DirtyTrack dlay num den sp frs B0 B1 s1 s2) :
    DirtyTrack dlay num den sp frs B0 B1 s0 s2 := fun slot hsl => by
  have h := h12 slot hsl
  have e := heq slot hsl
  exact ⟨fun h1 => h.1 (e.trans h1), fun h0 => h.2 (e.trans h0)⟩

theorem dirtyTrack_of_mem_right {regions : MemoryRegions} {k inL outL num den sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries}
    {B0 B1 : Fin k → Fin k → Int} {s0 s1 s2 : State}
    (h01 : DirtyTrack dlay num den sp frs B0 B1 s0 s1)
    (heq : ∀ slot : Fin 5, slot.val < sp → rdW s2 (dlay.frameDirty slot.val) = rdW s1 (dlay.frameDirty slot.val)) :
    DirtyTrack dlay num den sp frs B0 B1 s0 s2 := fun slot hsl => by
  have h := h01 slot hsl
  have e := heq slot hsl
  refine ⟨fun h1 => e.trans (h.1 h1), fun h0 => ?_⟩
  rcases h.2 h0 with ⟨hz, hsp⟩ | ⟨h1, r, hr, hbd, hdrop⟩
  · exact Or.inl ⟨e.trans hz, hsp⟩
  · exact Or.inr ⟨e.trans h1, r, hr, hbd, hdrop⟩

theorem det_ne_zero_of_sameRowLat {k : Nat} {A B : Fin k → Fin k → Int}
    (hlat : SameRowLat A B) (hdetB : (Matrix.of B).det ≠ 0) : (Matrix.of A).det ≠ 0 := by
  choose U hU using hlat.1
  have hB : Matrix.of B = Matrix.of U * Matrix.of A := by
    ext i c; simpa [Matrix.mul_apply] using hU i c
  intro h0
  apply hdetB
  rw [hB, Matrix.det_mul, h0, mul_zero]

/-- Node budget after transporting exact `gsRatio` Chernoff profile to fixed-point `D` (`+0.1%`). -/
def fpNodeUB (nodeCap : Nat) : Nat := (1001 * nodeCap + 999) / 1000

theorem fpNodeUB_mono {n₁ n₂ : Nat} (h : n₁ ≤ n₂) : fpNodeUB n₁ ≤ fpNodeUB n₂ := by
  unfold fpNodeUB; exact Nat.div_le_div_right (by omega)

private theorem theta3_anti {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (hle : a₁ ≤ a₂) :
    theta3 a₂ ≤ theta3 a₁ := by
  have hsum : ∀ a : ℝ, 0 < a → Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := fun a ha => by
    have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
      have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
        (summable_geometric_of_lt_one (Real.exp_pos _).le hlt)
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : n ≤ n * n := Nat.le_mul_self n
        exact_mod_cast (by simpa [pow_two] using this)
      nlinarith
    refine Summable.of_nat_of_neg_add_one hnat ?_
    exact (hnat.comp_injective Nat.succ_injective).congr fun n => by
      dsimp only [Function.comp_apply]; push_cast; ring_nf
  unfold theta3
  exact Summable.tsum_le_tsum (fun n => Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (n : ℝ)]))
    (hsum a₂ (lt_of_lt_of_le ha₁ hle)) (hsum a₁ ha₁)

/-- Transport a `ChernoffProfile q gsRatio` (`ch.c ≤ 45`, `ch.fZ 0 ≤ 3`) across a `10^-6`
fixed-point perturbation `(999999/1000000) * gsRatio j ≤ fpRatio j`! -/
theorem chernoffProfile_transport {q : Nat} {gsRatio fpRatio : Nat → ℝ}
    (ch : ChernoffProfile q gsRatio) (hc50 : ch.c ≤ 50)
    (hpos : ∀ j < q, 0 < gsRatio j)
    (hpert : ∀ j < q, (999999 / 1000000 : ℝ) * gsRatio j ≤ fpRatio j) :
    ∃ ch' : ChernoffProfile q fpRatio,
      ch'.c ≤ 55 ∧ ch'.fZ 0 = ch.fZ 0 ∧ ch'.nodeUB ≤ fpNodeUB ch.nodeUB := by
  let c' : ℝ := ch.c * (1000000 / 999999 : ℝ)
  have hc'_pos : 0 < c' := mul_pos ch.hc_pos (by norm_num)
  have hc'_le55 : c' ≤ 55 := by dsimp only [c']; linarith
  have hexp_fac : Real.exp (ch.c / 999999) ≤ (1001 / 1000 : ℝ) := by
    have hneg_pos : 0 < 1 - ch.c / 999999 := by linarith
    have h1 : 1 - ch.c / 999999 ≤ Real.exp (-(ch.c / 999999)) := by
      linarith [Real.add_one_le_exp (-(ch.c / 999999))]
    have hmul : (1 - ch.c / 999999) * Real.exp (ch.c / 999999) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (ch.c / 999999)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    have hdiv : Real.exp (ch.c / 999999) ≤ 1 / (1 - ch.c / 999999) := (le_div_iff₀' hneg_pos).mpr hmul
    have hnum : (1 : ℝ) / (1 - ch.c / 999999) ≤ 1001 / 1000 := by
      rw [div_le_div_iff₀ hneg_pos (by norm_num)]; linarith
    exact hdiv.trans hnum
  have hexp_eq : Real.exp c' = Real.exp ch.c * Real.exp (ch.c / 999999) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c']; ring
  have hS_nn : 0 ≤ chernoffSR ch.fZ ch.fP (q - 1) :=
    le_trans zero_le_one (chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn _)
  have hnodeUB' : Real.exp c' * chernoffSR ch.fZ ch.fP (q - 1) ≤ (fpNodeUB ch.nodeUB : ℝ) := by
    have h1 : Real.exp c' * chernoffSR ch.fZ ch.fP (q - 1) ≤
        (1001 / 1000 : ℝ) * (Real.exp ch.c * chernoffSR ch.fZ ch.fP (q - 1)) := by
      rw [hexp_eq]
      have h1a := mul_le_mul_of_nonneg_left hexp_fac (Real.exp_pos ch.c).le
      have h1b := mul_le_mul_of_nonneg_right h1a hS_nn
      linarith
    have h2 : (1001 / 1000 : ℝ) * (Real.exp ch.c * chernoffSR ch.fZ ch.fP (q - 1)) ≤
        (1001 / 1000 : ℝ) * (ch.nodeUB : ℝ) :=
      mul_le_mul_of_nonneg_left ch.hnodeUB (by norm_num)
    have h3 : (1001 / 1000 : ℝ) * (ch.nodeUB : ℝ) ≤ (fpNodeUB ch.nodeUB : ℝ) := by
      have hN : 1001 * ch.nodeUB ≤ 1000 * fpNodeUB ch.nodeUB := by unfold fpNodeUB; omega
      have hR : (1001 : ℝ) * (ch.nodeUB : ℝ) ≤ 1000 * (fpNodeUB ch.nodeUB : ℝ) := by exact_mod_cast hN
      linarith
    exact (h1.trans h2).trans h3
  have hth_le : ∀ r < q, theta3 (c' * fpRatio r) ≤ theta3 (ch.c * gsRatio r) := fun r hr => by
    have hle : ch.c * gsRatio r ≤ c' * fpRatio r := by
      have hp := mul_le_mul_of_nonneg_left (hpert r hr) hc'_pos.le
      have heq : c' * ((999999 / 1000000 : ℝ) * gsRatio r) = ch.c * gsRatio r := by
        dsimp only [c']; ring
      linarith
    exact theta3_anti (mul_pos ch.hc_pos (hpos r hr)) hle
  refine ⟨{
    c := c'
    hc_pos := hc'_pos
    fZ := ch.fZ
    fP := ch.fP
    hfZ_nn := ch.hfZ_nn
    hfP_nn := ch.hfP_nn
    hfZ := fun r hr => (hth_le r hr).trans (ch.hfZ r hr)
    hfP := fun r hr => by
      have h1 := hth_le r hr
      have h2 := ch.hfP r hr
      linarith
    nodeUB := fpNodeUB ch.nodeUB
    hnodeUB := hnodeUB'
  }, hc'_le55, rfl, le_rfl⟩

/-- Transport a 2-level Sharp Reverse Minkowski `RMChernoffProfile q gsRatio` (`ch.c ≤ 50`)
across a `10^-6` fixed-point perturbation `(999999/1000000) * gsRatio j ≤ fpRatio j`! -/
theorem rmChernoffProfile_transport {q : Nat} {gsRatio fpRatio : Nat → ℝ}
    (ch : RMChernoffProfile q gsRatio) (hc50 : ch.c ≤ 50)
    (hpos : ∀ j < q, 0 < gsRatio j)
    (hpert : ∀ j < q, (999999 / 1000000 : ℝ) * gsRatio j ≤ fpRatio j) :
    ∃ ch' : RMChernoffProfile q fpRatio,
      ch'.c ≤ 55 ∧ ch'.fZ 0 = ch.fZ 0 ∧ ch'.nodeUB ≤ fpNodeUB ch.nodeUB := by
  let c' : ℝ := ch.c * (1000000 / 999999 : ℝ)
  have hc'_pos : 0 < c' := mul_pos ch.hc_pos (by norm_num)
  have hc'_le55 : c' ≤ 55 := by dsimp only [c']; linarith
  have hexp_fac : Real.exp (ch.c / 999999) ≤ (1001 / 1000 : ℝ) := by
    have hneg_pos : 0 < 1 - ch.c / 999999 := by linarith
    have h1 : 1 - ch.c / 999999 ≤ Real.exp (-(ch.c / 999999)) := by
      linarith [Real.add_one_le_exp (-(ch.c / 999999))]
    have hmul : (1 - ch.c / 999999) * Real.exp (ch.c / 999999) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (ch.c / 999999)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    have hdiv : Real.exp (ch.c / 999999) ≤ 1 / (1 - ch.c / 999999) := (le_div_iff₀' hneg_pos).mpr hmul
    have hnum : (1 : ℝ) / (1 - ch.c / 999999) ≤ 1001 / 1000 := by
      rw [div_le_div_iff₀ hneg_pos (by norm_num)]; linarith
    exact hdiv.trans hnum
  have hexp_eq : Real.exp c' = Real.exp ch.c * Real.exp (ch.c / 999999) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c']; ring
  have hS_nn : 0 ≤ rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1) :=
    le_trans zero_le_one (rmChernoffSR_ge_one ch.fZ ch.fP ch.fPair ch.usePair ch.hfZ_nn ch.hfP_nn ch.hfPair_nn _)
  have hnodeUB' : Real.exp c' * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1) ≤ (fpNodeUB ch.nodeUB : ℝ) := by
    have h1 : Real.exp c' * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1) ≤
        (1001 / 1000 : ℝ) * (Real.exp ch.c * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1)) := by
      rw [hexp_eq]
      have h1a := mul_le_mul_of_nonneg_left hexp_fac (Real.exp_pos ch.c).le
      have h1b := mul_le_mul_of_nonneg_right h1a hS_nn
      linarith
    have h2 : (1001 / 1000 : ℝ) * (Real.exp ch.c * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (q - 1)) ≤
        (1001 / 1000 : ℝ) * (ch.nodeUB : ℝ) :=
      mul_le_mul_of_nonneg_left ch.hnodeUB (by norm_num)
    have h3 : (1001 / 1000 : ℝ) * (ch.nodeUB : ℝ) ≤ (fpNodeUB ch.nodeUB : ℝ) := by
      have hN : 1001 * ch.nodeUB ≤ 1000 * fpNodeUB ch.nodeUB := by unfold fpNodeUB; omega
      have hR : (1001 : ℝ) * (ch.nodeUB : ℝ) ≤ 1000 * (fpNodeUB ch.nodeUB : ℝ) := by exact_mod_cast hN
      linarith
    exact (h1.trans h2).trans h3
  have hth_le : ∀ r < q, theta3 (c' * fpRatio r) ≤ theta3 (ch.c * gsRatio r) := fun r hr => by
    have hle : ch.c * gsRatio r ≤ c' * fpRatio r := by
      have hp := mul_le_mul_of_nonneg_left (hpert r hr) hc'_pos.le
      have heq : c' * ((999999 / 1000000 : ℝ) * gsRatio r) = ch.c * gsRatio r := by
        dsimp only [c']; ring
      linarith
    exact theta3_anti (mul_pos ch.hc_pos (hpos r hr)) hle
  refine ⟨{
    c := c'
    hc_pos := hc'_pos
    fZ := ch.fZ
    fP := ch.fP
    fPair := ch.fPair
    usePair := ch.usePair
    hfZ_nn := ch.hfZ_nn
    hfP_nn := ch.hfP_nn
    hfPair_nn := ch.hfPair_nn
    hfZ := fun r hr => (hth_le r hr).trans (ch.hfZ r hr)
    hfP := fun r hr => by
      have h1 := hth_le r hr
      have h2 := ch.hfP r hr
      linarith
    hfPair := fun r hr huse => by
      have hfp0 : 0 < fpRatio r := lt_of_lt_of_le (mul_pos (by norm_num) (hpos r (by omega))) (hpert r (by omega))
      have hfp1 : 0 < fpRatio (r + 1) := lt_of_lt_of_le (mul_pos (by norm_num) (hpos (r + 1) hr)) (hpert (r + 1) hr)
      have hprod_le : ((999999 / 1000000 : ℝ) ^ 2) * (gsRatio r * gsRatio (r + 1)) ≤ fpRatio r * fpRatio (r + 1) := by
        have h1 := hpert r (by omega)
        have h2 := hpert (r + 1) hr
        have hmul := mul_le_mul h1 h2 (mul_nonneg (by norm_num) (hpos (r + 1) hr).le) hfp0.le
        linarith only [hmul, show ((999999 / 1000000 : ℝ) * gsRatio r) * ((999999 / 1000000 : ℝ) * gsRatio (r + 1)) =
          ((999999 / 1000000 : ℝ) ^ 2) * (gsRatio r * gsRatio (r + 1)) by ring]
      have hsqrt_le : (999999 / 1000000 : ℝ) * Real.sqrt (gsRatio r * gsRatio (r + 1)) ≤
          Real.sqrt (fpRatio r * fpRatio (r + 1)) := by
        have hs := Real.sqrt_le_sqrt hprod_le
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 999999 / 1000000)] at hs
        exact hs
      have hgm_le : ch.c * Real.sqrt (gsRatio r * gsRatio (r + 1)) ≤
          c' * Real.sqrt (fpRatio r * fpRatio (r + 1)) := by
        have hm := mul_le_mul_of_nonneg_left hsqrt_le hc'_pos.le
        have heq : c' * ((999999 / 1000000 : ℝ) * Real.sqrt (gsRatio r * gsRatio (r + 1))) =
            ch.c * Real.sqrt (gsRatio r * gsRatio (r + 1)) := by dsimp only [c']; ring
        linarith
      have hth_gm : theta3 (c' * Real.sqrt (fpRatio r * fpRatio (r + 1))) ≤
          theta3 (ch.c * Real.sqrt (gsRatio r * gsRatio (r + 1))) :=
        theta3_anti (mul_pos ch.hc_pos (Real.sqrt_pos.mpr (mul_pos (hpos r (by omega)) (hpos (r + 1) hr)))) hgm_le
      have hth_gm_sq : theta3 (c' * Real.sqrt (fpRatio r * fpRatio (r + 1))) ^ 2 ≤
          theta3 (ch.c * Real.sqrt (gsRatio r * gsRatio (r + 1))) ^ 2 :=
        pow_le_pow_left₀ (le_trans zero_le_one (theta3_ge_one (mul_pos hc'_pos (Real.sqrt_pos.mpr (mul_pos hfp0 hfp1))))) hth_gm 2
      have h945_le : ch.c * ((945 / 1000 : ℝ) ^ 2 * gsRatio r) ≤ c' * ((945 / 1000 : ℝ) ^ 2 * fpRatio r) := by
        have hp := mul_le_mul_of_nonneg_left (hpert r (by omega)) (mul_nonneg hc'_pos.le (sq_nonneg (945 / 1000 : ℝ)))
        have heq : c' * (945 / 1000 : ℝ) ^ 2 * ((999999 / 1000000 : ℝ) * gsRatio r) =
            ch.c * ((945 / 1000 : ℝ) ^ 2 * gsRatio r) := by dsimp only [c']; ring
        linarith
      have hth_945 : theta3 (c' * ((945 / 1000 : ℝ) ^ 2 * fpRatio r)) ≤
          theta3 (ch.c * ((945 / 1000 : ℝ) ^ 2 * gsRatio r)) :=
        theta3_anti (mul_pos ch.hc_pos (mul_pos (by norm_num) (hpos r (by omega)))) h945_le
      have hth_prod : theta3 (c' * fpRatio r) * theta3 (c' * ((945 / 1000 : ℝ) ^ 2 * fpRatio r)) ≤
          theta3 (ch.c * gsRatio r) * theta3 (ch.c * ((945 / 1000 : ℝ) ^ 2 * gsRatio r)) :=
        mul_le_mul (hth_le r (by omega)) hth_945
          (le_trans zero_le_one (theta3_ge_one (mul_pos hc'_pos (mul_pos (by norm_num) hfp0))))
          (le_trans zero_le_one (theta3_ge_one (mul_pos ch.hc_pos (hpos r (by omega)))))
      exact (max_le_max hth_gm_sq hth_prod).trans (ch.hfPair r hr huse)
    nodeUB := fpNodeUB ch.nodeUB
    hnodeUB := hnodeUB'
  }, hc'_le55, rfl, le_rfl⟩

/-- Slack-adjusted Cohn–Elkies block table (`9989/10000` for all `s ∉ {69, 99, 125}`, with slight
internal-boundary slack at `s ∈ {69, 99, 125}` so `checkTrimCE` passes across all 5 levels
`17 → 42 → 68 → 98 → 124 → 144` with ZERO loss to `s = 144`, `dBeta`, or the final `γ` bound!).
Upgrades `s = 144` with our clean-room degree-127 SOS certificate `1750424 / 100000`. -/
def primalCEDen144 (s : Nat) : Nat :=
  if s = 69 then 9974
  else if s = 99 then 9853
  else if s = 125 then 9815
  else 9989

def primalCENum144 (s : Nat) : Nat :=
  gammaBarCENum160 s

def primalCERat144 (s : Nat) : Rat :=
  (primalCENum144 s : Rat) / 100000

def primalCEBound144 (s : Nat) : Rat :=
  (primalCENum144 s : Rat) / ((10 * primalCEDen144 s : Nat) : Rat)

theorem primalCERat144_pos_real {s : Nat} (hs1 : 1 ≤ s) (hs160 : s ≤ 160) :
    (0 : ℝ) < (primalCERat144 s : ℝ) := by
  simpa [primalCERat144, primalCENum144, gammaBarRatCE160] using gammaBarRatCE160_pos_real hs1 hs160

theorem primalCERat144_le_gammaBar {s : Nat} :
    primalCERat144 s ≤ gammaBarRatCE160 s := le_rfl

theorem primalCEBound144_eq_mul (s : Nat) :
    (primalCEBound144 s : ℝ) =
      ((10000 : ℝ) / (primalCEDen144 s : ℝ)) * (primalCERat144 s : ℝ) := by
  unfold primalCEBound144 primalCERat144 primalCEDen144
  split_ifs <;> (push_cast; ring)

theorem ce_9919_le_primalCEBound144 {s : Nat} (hs1 : 1 ≤ s) (hs160 : s ≤ 160) :
    (10000 / 9989 : ℝ) * (primalCERat144 s : ℝ) ≤ (primalCEBound144 s : ℝ) := by
  rw [primalCEBound144_eq_mul]
  have hgb := (primalCERat144_pos_real hs1 hs160).le
  have hfac : (10000 / 9989 : ℝ) ≤ (10000 : ℝ) / (primalCEDen144 s : ℝ) := by
    unfold primalCEDen144; split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_right hfac hgb

theorem ce_upperTriangular144_tight {d : Nat} (h1 : 1 ≤ d) (h160 : d ≤ 160)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (primalCERat144 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  simpa [primalCERat144, primalCENum144, gammaBarRatCE160] using
    ce_upperTriangular160 h1 h160 R hupper hdiag

/-- Unified Cohn–Elkies post-step bound for all `2 ≤ stop - a ≤ 160`! -/
def PrimalBlockCE {k : Nat} (R R' : Fin k → Fin k → ℤ) (a stop : Nat) : Prop :=
  a + 2 ≤ stop → stop ≤ k → stop - a ≤ 160 →
    (bD (gramMat R') (a + 1) : ℝ) ≤
      (primalCEBound144 (stop - a) : ℝ) *
        (bD (gramMat R) a : ℝ) ^ ((((stop - a : Nat) : ℝ) - 1) / ((stop - a : Nat) : ℝ)) *
        (bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / ((stop - a : Nat) : ℝ))

/-- Post-insertion primal minimizer certificate on `[a, stop')`: extends cleanly across trimmed
tail coordinates `[stop', stop)` and directly implies `PrimalBlockCE`! -/
def PrimalPostMin {k : Nat} (B Bf : Fin k → Fin k → ℤ) (a stop' : Nat) : Prop :=
  ∃ gs1 : ℝ, 0 < gs1 ∧
    (bD (gramMat Bf) (a + 1) : ℝ) ≤ (bD (gramMat B) a : ℝ) * gs1 ∧
    gs1 ≤ gsSqR B a ∧
    (∀ (ha : a < stop') (hstop : stop' ≤ k) (z : Nat → ℤ), (∃ t < stop' - a, z t ≠ 0) →
      (9989 : ℝ) * gs1 ≤ (10000 : ℝ) * (fpProjQForm B a (stop' - a) (by omega) z : ℝ))

/-- Extend `PrimalPostMin B Bf a stop'` to `[a, stop)` when every trimmed `j ∈ [stop', stop)`
satisfies `(9989/10000) * gsSqR B a ≤ gsSqR B j`! -/
theorem primalPostMin_extend_of_trim {k a stop' stop : Nat} {B Bf : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of B).det ≠ 0) (ha' : a < stop') (hle : stop' ≤ stop) (hstop : stop ≤ k)
    (hpm : PrimalPostMin B Bf a stop')
    (htrim : ∀ j, stop' ≤ j → j < stop → (9989 / 10000 : ℝ) * gsSqR B a ≤ gsSqR B j) :
    PrimalPostMin B Bf a stop := by
  obtain ⟨gs1, hgs1_pos, hbD_le, hgs1_le, hmin⟩ := hpm
  refine ⟨gs1, hgs1_pos, hbD_le, hgs1_le, fun ha hst z hnz => ?_⟩
  by_cases htail : ∃ t, stop' - a ≤ t ∧ t < stop - a ∧ z t ≠ 0
  · let S := (Finset.range (stop - a)).filter (fun t => stop' - a ≤ t ∧ z t ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨t, h1, h2, h3⟩ := htail
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, h1, h3⟩⟩
    let m := S.max' hSne
    have hm_mem := S.max'_mem hSne
    have hm_lt : m < stop - a := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_ge : stop' - a ≤ m := (Finset.mem_filter.mp hm_mem).2.1
    have hm_nz : z m ≠ 0 := (Finset.mem_filter.mp hm_mem).2.2
    have hgt_zero : ∀ t, m < t → t < stop - a → z t = 0 := fun t h1 h2 => by
      by_contra hnz_t
      have hle_m := S.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, by omega, hnz_t⟩)
      omega
    have hterm_ge : gsSqR B (a + m) ≤ (fpProjQForm B a (stop - a) (by omega) z : ℝ) := by
      rw [gsSqR_eq B (by omega)]
      have hQ : gsSqQ B (a + m) (by omega) ≤ fpProjQForm B a (stop - a) (by omega) z := by
        unfold fpProjQForm
        have h1 := Finset.single_le_sum
          (f := fun r => if hr : r < stop - a then gsSqQ B (a + r) (by omega) *
              ((z r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) (stop - a),
                if ht : t < stop - a then (z t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 else 0)
          (fun r _ => by
            split_ifs with hr
            · exact mul_nonneg (bStar_props B hdet (a + r) (by omega)).2.1.le (sq_nonneg _)
            · exact le_rfl)
          (Finset.mem_range.mpr hm_lt)
        simp only [hm_lt, dite_true] at h1
        have hsum0 : (∑ t ∈ Finset.Ico (m + 1) (stop - a),
            if ht : t < stop - a then (z t : ℚ) * gsMuQ B (a + t) (a + m) (by omega) (by omega) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
            simp [ht2, hgt_zero t (by omega) ht2]
        rw [hsum0, add_zero] at h1
        have hzm1 : (1 : ℚ) ≤ (z m : ℚ) ^ 2 := by
          have hI : (1 : ℤ) ≤ z m * z m := by rcases lt_or_gt_of_ne hm_nz with h | h <;> nlinarith
          have hQ1 : (1 : ℚ) ≤ (z m : ℚ) * (z m : ℚ) := by exact_mod_cast hI
          linarith [sq (z m : ℚ)]
        have hpos := (bStar_props B hdet (a + m) (by omega)).2.1.le
        nlinarith
      exact_mod_cast hQ
    have htr := htrim (a + m) (by omega) (by omega)
    linarith
  · push Not at htail
    have hnz' : ∃ t < stop' - a, z t ≠ 0 := by
      obtain ⟨t, ht, htnz⟩ := hnz
      by_cases hlt : t < stop' - a
      · exact ⟨t, hlt, htnz⟩
      · exact absurd (htail t (by omega) ht) htnz
    have hcl := hmin ha' (by omega) z hnz'
    have hEq : fpProjQForm B a (stop - a) (by omega) z = fpProjQForm B a (stop' - a) (by omega) z := by
      unfold fpProjQForm
      rw [← Finset.sum_subset (Finset.range_mono (show stop' - a ≤ stop - a by omega))]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_range.mp hr
        simp only [hr', show r < stop - a by omega, dite_true]
        have hsub : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
              if ht : t < stop - a then (z t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) =
            ∑ t ∈ Finset.Ico (r + 1) (stop' - a),
              if ht : t < stop' - a then (z t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0 := by
          rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (show stop' - a ≤ stop - a by omega))]
          · refine Finset.sum_congr rfl fun t ht => by
              have ht2 := (Finset.mem_Ico.mp ht).2; simp only [ht2, show t < stop - a by omega, dite_true]
          · intro t ht hnot
            have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
            have hge : stop' - a ≤ t := by by_contra hlt; exact hnot (Finset.mem_Ico.mpr ⟨ht1, by omega⟩)
            simp [ht2, htail t hge ht2]
        rw [hsub]
      · intro r hr hnot
        have hr2 := Finset.mem_range.mp hr
        have hge : stop' - a ≤ r := by by_contra hlt; exact hnot (Finset.mem_range.mpr (by omega))
        simp only [hr2, dite_true, htail r hge hr2, Int.cast_zero, zero_add]
        have hsum0 : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
            if ht : t < stop - a then (z t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
            simp [ht2, htail t (by omega) ht2]
        rw [hsum0]; ring
    rwa [hEq]

/-- Universal Cohn–Elkies block bound from any `gs1` satisfying `bD Bf (a+1) ≤ bD B a * gs1` and
`9989 * gs1 ≤ 10000 * fpProjQForm B a (stop - a) z` for all nonzero `z`! -/
theorem primalBlockCE_of_gs1 {k a stop : Nat} {B Bf : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of B).det ≠ 0) (gs1 : ℝ)
    (hbD_le : (bD (gramMat Bf) (a + 1) : ℝ) ≤ (bD (gramMat B) a : ℝ) * gs1)
    (hmin : ∀ (ha : a < stop) (hstop : stop ≤ k) (z : Nat → ℤ), (∃ t < stop - a, z t ≠ 0) →
      (9989 : ℝ) * gs1 ≤ (10000 : ℝ) * (fpProjQForm B a (stop - a) (by omega) z : ℝ)) :
    PrimalBlockCE B Bf a stop := by
  intro ha2 hstop hL96
  let L := stop - a
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  let σ : Fin L → ℝ := fun u => Real.sqrt (gsSqR B (a + u.val))
  have hσ_pos : ∀ u : Fin L, 0 < σ u := fun u => Real.sqrt_pos.mpr (gsSqR_pos B hdet (by dsimp [L] at u; omega))
  have hσ_sq : ∀ u : Fin L, σ u ^ 2 = gsSqR B (a + u.val) := fun u =>
    Real.sq_sqrt (gsSqR_pos B hdet (by dsimp [L] at u; omega)).le
  let M : Matrix (Fin L) (Fin L) ℝ := fun u t =>
    if u ≤ t then σ u * (gsMuQ B (a + t.val) (a + u.val) (by dsimp [L] at t; omega) (by dsimp [L] at u; omega) : ℝ) else 0
  have hupper : M.IsUpperTriangular := by
    intro u t htu; dsimp only [id] at htu; simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin L, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp B hdet (a + u.val) (by dsimp [L] at u; omega), Rat.cast_one, mul_one]
    exact hσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular144_tight hL1 hL96 M hupper hdiag
  let z : Nat → ℤ := fun t => if ht : t < L then v ⟨t, ht⟩ else 0
  have hnz : ∃ t < L, z t ≠ 0 := by
    by_contra h0; push Not at h0; apply hv_ne; funext u
    have := h0 u.val u.isLt; simpa [z, u.isLt] using this
  have hlhs_eq : ∑ u : Fin L, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      (fpProjQForm B a L (by dsimp [L]; omega) z : ℝ) := by
    unfold fpProjQForm; push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [u.isLt, dite_true, z]
    have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by ext t; simp [le_iff_eq_or_lt]
    rw [hsplit, Finset.sum_insert (by simp : u ∉ Finset.Ioi u)]
    have hMu : M u u = σ u := by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp B hdet (a + u.val) (by dsimp [L] at u; omega), Rat.cast_one, mul_one]
    have htail : ∑ t ∈ Finset.Ioi u, M u t * (v t : ℝ) =
        σ u * ∑ t ∈ Finset.Ico (u.val + 1) L,
          if ht : t < L then (v ⟨t, ht⟩ : ℝ) * (gsMuQ B (a + t) (a + u.val) (by dsimp [L] at ht; omega) (by dsimp [L] at u; omega) : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp ht), t.isLt⟩
      · intro t1 _ t2 _ h; exact Fin.ext h
      · intro t ht
        have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
        exact ⟨⟨t, h2⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp only; omega)), rfl⟩
      · intro t ht
        have hle : u ≤ t := le_of_lt (Finset.mem_Ioi.mp ht)
        simp only [M, hle, ↓reduceIte, t.isLt, dite_true]; ring
    rw [hMu, htail, ← mul_add, mul_pow, hσ_sq u, gsSqR_eq B (by have := u.isLt; dsimp [L] at this; omega)]
    push_cast
    refine congrArg (fun s => (gsSqQ B (a + u.val) (by have := u.isLt; dsimp [L] at this; omega) : ℝ) * ((v u : ℝ) + s) ^ 2) ?_
    refine Finset.sum_congr rfl fun t ht => by
      have ht2 := (Finset.mem_Ico.mp ht).2
      simp only [ht2, dite_true, Rat.cast_mul, Rat.cast_intCast]
  have hprod_diag : ∏ u : Fin L, M u u ^ 2 = (bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ) := by
    have h1 : ∀ u : Fin L, M u u ^ 2 = (gsSqQ B (a + u.val) (by have := u.isLt; dsimp [L] at this; omega) : ℝ) := fun u => by
      have hu : a + u.val < k := by have := u.isLt; dsimp [L] at this; omega
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp B hdet (a + u.val) hu,
        Rat.cast_one, mul_one, hσ_sq u, gsSqR_eq B hu]
    rw [Finset.prod_congr rfl (fun u _ => h1 u)]
    have hprod_stop := bD_eq_prod_gsSqQ B hdet hstop
    have hprod_a := bD_eq_prod_gsSqQ B hdet (by omega : a ≤ k)
    have hsplitQ : (bD (gramMat B) stop : ℚ) = (bD (gramMat B) a : ℚ) * ∏ u : Fin L, gsSqQ B (a + u.val) (by have := u.isLt; dsimp [L] at this; omega) := by
      have hst_eq : stop = a + L := by dsimp [L]; omega
      have htoR : ∀ (m : Nat) (hm : m ≤ k),
          (∏ i : Fin m, gsSqQ B i.val (by omega)) =
          ∏ i ∈ Finset.range m, if hi : i < k then gsSqQ B i hi else 1 := fun m hm => by
        rw [← Fin.prod_univ_eq_prod_range]
        exact Finset.prod_congr rfl fun i _ => by simp [show i.val < k by omega]
      have htoL : (∏ u : Fin L, gsSqQ B (a + u.val) (by have := u.isLt; dsimp [L] at this; omega)) =
          ∏ u ∈ Finset.range L, if hu : a + u < k then gsSqQ B (a + u) hu else 1 := by
        rw [← Fin.prod_univ_eq_prod_range]
        exact Finset.prod_congr rfl fun u _ => by
          have : a + u.val < k := by have := u.isLt; dsimp [L] at this; omega
          simp [this]
      rw [hprod_stop, hprod_a, htoR stop hstop, htoR a (by omega), htoL, hst_eq, Finset.prod_range_add]
    have hpos_a : (0 : ℝ) < (bD (gramMat B) a : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
    have hsplitR : (bD (gramMat B) stop : ℝ) = (bD (gramMat B) a : ℝ) * ∏ u : Fin L, (gsSqQ B (a + u.val) (by have := u.isLt; dsimp [L] at this; omega) : ℝ) := by
      have hR := congrArg (Rat.cast (K := ℝ)) hsplitQ
      simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_prod] using hR
    rw [hsplitR, mul_div_cancel_left₀ _ hpos_a.ne']
  rw [hlhs_eq, hprod_diag] at hv_le
  have hgs1_le : gs1 ≤ ((10000 / 9989 : ℝ) * (primalCERat144 L : ℝ)) *
      ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) := by
    have hm := hmin (by omega) hstop z hnz
    have h1 : gs1 ≤ (10000 / 9989 : ℝ) * (fpProjQForm B a L (by dsimp [L]; omega) z : ℝ) := by linarith
    calc gs1 ≤ (10000 / 9989 : ℝ) * ((primalCERat144 L : ℝ) *
            ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) :=
          h1.trans (mul_le_mul_of_nonneg_left hv_le (by norm_num))
      _ = _ := by ring
  have hpos_a : (0 : ℝ) < (bD (gramMat B) a : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hpos_s : (0 : ℝ) < (bD (gramMat B) stop : ℝ) := by exact_mod_cast bD_gram_pos B hdet hstop
  have hrpow_eq : (bD (gramMat B) a : ℝ) * ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) =
      (bD (gramMat B) a : ℝ) ^ (((L : ℝ) - 1) / (L : ℝ)) * (bD (gramMat B) stop : ℝ) ^ ((1 : ℝ) / (L : ℝ)) := by
    rw [Real.div_rpow hpos_s.le hpos_a.le]
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : (((L : ℝ) - 1) / (L : ℝ)) + (1 : ℝ) / (L : ℝ) = 1 := by field_simp [hLne]; ring
    have ha_split : (bD (gramMat B) a : ℝ) =
        (bD (gramMat B) a : ℝ) ^ (((L : ℝ) - 1) / (L : ℝ)) * (bD (gramMat B) a : ℝ) ^ ((1 : ℝ) / (L : ℝ)) := by
      rw [← Real.rpow_add hpos_a, hexp, Real.rpow_one]
    have ha_rpow_ne : (bD (gramMat B) a : ℝ) ^ ((1 : ℝ) / (L : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hpos_a _).ne'
    calc (bD (gramMat B) a : ℝ) * ((bD (gramMat B) stop : ℝ) ^ ((1 : ℝ) / (L : ℝ)) / (bD (gramMat B) a : ℝ) ^ ((1 : ℝ) / (L : ℝ)))
        = ((bD (gramMat B) a : ℝ) ^ (((L : ℝ) - 1) / (L : ℝ)) * (bD (gramMat B) a : ℝ) ^ ((1 : ℝ) / (L : ℝ))) *
            ((bD (gramMat B) stop : ℝ) ^ ((1 : ℝ) / (L : ℝ)) / (bD (gramMat B) a : ℝ) ^ ((1 : ℝ) / (L : ℝ))) := by rw [← ha_split]
      _ = (bD (gramMat B) a : ℝ) ^ (((L : ℝ) - 1) / (L : ℝ)) * (bD (gramMat B) stop : ℝ) ^ ((1 : ℝ) / (L : ℝ)) := by
            field_simp [ha_rpow_ne]
  calc (bD (gramMat Bf) (a + 1) : ℝ) ≤ (bD (gramMat B) a : ℝ) * gs1 := hbD_le
    _ ≤ (bD (gramMat B) a : ℝ) * (((10000 / 9989 : ℝ) * (primalCERat144 L : ℝ)) *
          ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hgs1_le hpos_a.le
    _ = ((10000 / 9989 : ℝ) * (primalCERat144 L : ℝ)) *
          ((bD (gramMat B) a : ℝ) * ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) := by ring
    _ = ((10000 / 9989 : ℝ) * (primalCERat144 L : ℝ)) *
          (bD (gramMat B) a : ℝ) ^ (((L : ℝ) - 1) / (L : ℝ)) * (bD (gramMat B) stop : ℝ) ^ ((1 : ℝ) / (L : ℝ)) := by
        rw [hrpow_eq]; ring
    _ ≤ (primalCEBound144 L : ℝ) *
          (bD (gramMat B) a : ℝ) ^ (((L : ℝ) - 1) / (L : ℝ)) * (bD (gramMat B) stop : ℝ) ^ ((1 : ℝ) / (L : ℝ)) := by
        have h1 := ce_9919_le_primalCEBound144 hL1 hL96
        have hnn : 0 ≤ (bD (gramMat B) a : ℝ) ^ (((L : ℝ) - 1) / (L : ℝ)) * (bD (gramMat B) stop : ℝ) ^ ((1 : ℝ) / (L : ℝ)) := by
          positivity
        nlinarith

theorem primalBlockCE_of_clean {k a stop : Nat} {B : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of B).det ≠ 0) (hcl : PrimalCleanFP 9989 10000 B a stop) :
    PrimalBlockCE B B a stop := by
  intro ha2 hstop hL96
  refine primalBlockCE_of_gs1 hdet (gsSqR B a) ?_ ?_ ha2 hstop hL96
  · rw [gsSqR_eq B (by omega), gsSqQ_eq_bD_div B hdet (by omega)]
    have hpos_a : (0 : ℝ) < (bD (gramMat B) a : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
    push_cast; rw [mul_div_cancel₀ _ hpos_a.ne']
  · intro ha hst z hnz
    rw [gsSqR_eq B (by omega)]
    exact_mod_cast hcl ha hst z hnz

theorem primalBlockCE_of_postMin {k a stop : Nat} {B Bf : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of B).det ≠ 0) (hpm : PrimalPostMin B Bf a stop) :
    PrimalBlockCE B Bf a stop := by
  obtain ⟨gs1, _, hbD_le, _, hmin⟩ := hpm
  exact primalBlockCE_of_gs1 hdet gs1 hbD_le hmin

/-- Monotonicity of `PrimalBlockCE` when an earlier clean pass did not increase `bD[a]` or `bD[stop]`. -/
theorem primalBlockCE_of_pre_le {k a stop : Nat} {B0 B1 Bf : Fin k → Fin k → ℤ}
    (hdet1 : (Matrix.of B1).det ≠ 0)
    (ha_le : bD (gramMat B1) a ≤ bD (gramMat B0) a)
    (hs_le : bD (gramMat B1) stop ≤ bD (gramMat B0) stop)
    (hce : PrimalBlockCE B1 Bf a stop) :
    PrimalBlockCE B0 Bf a stop := by
  intro ha2 hstop hL96
  have h1 := hce ha2 hstop hL96
  have hpos1a : (0 : ℝ) < (bD (gramMat B1) a : ℝ) := by exact_mod_cast bD_gram_pos B1 hdet1 (by omega)
  have hpos1s : (0 : ℝ) < (bD (gramMat B1) stop : ℝ) := by exact_mod_cast bD_gram_pos B1 hdet1 hstop
  have hgb_nn : 0 ≤ (primalCEBound144 (stop - a) : ℝ) :=
    (mul_nonneg (by norm_num) (primalCERat144_pos_real (by omega) hL96).le).trans
      (ce_9919_le_primalCEBound144 (by omega) hL96)
  have hexp1 : 0 ≤ (((stop - a : Nat) : ℝ) - 1) / ((stop - a : Nat) : ℝ) := by
    have hL2 : (2 : ℝ) ≤ ((stop - a : Nat) : ℝ) := by exact_mod_cast (by omega : 2 ≤ stop - a)
    exact div_nonneg (by linarith) (by linarith)
  have hexp2 : 0 ≤ (1 : ℝ) / ((stop - a : Nat) : ℝ) := by positivity
  have hpow_a : (bD (gramMat B1) a : ℝ) ^ ((((stop - a : Nat) : ℝ) - 1) / ((stop - a : Nat) : ℝ)) ≤
      (bD (gramMat B0) a : ℝ) ^ ((((stop - a : Nat) : ℝ) - 1) / ((stop - a : Nat) : ℝ)) :=
    Real.rpow_le_rpow hpos1a.le (by exact_mod_cast ha_le) hexp1
  have hpow_s : (bD (gramMat B1) stop : ℝ) ^ ((1 : ℝ) / ((stop - a : Nat) : ℝ)) ≤
      (bD (gramMat B0) stop : ℝ) ^ ((1 : ℝ) / ((stop - a : Nat) : ℝ)) :=
    Real.rpow_le_rpow hpos1s.le (by exact_mod_cast hs_le) hexp2
  exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_a hgb_nn) hpow_s
    (Real.rpow_nonneg hpos1s.le _)
    (mul_nonneg hgb_nn (Real.rpow_nonneg (le_trans hpos1a.le (by exact_mod_cast ha_le)) _)))

/-- Primal CE short-vector existence on any prefix `[a, a + m0)` inside `[a, a + q)` (`2 ≤ m0 ≤ q ≤ 144`). -/
private theorem primal_exists_short_ce144 {k a q m0 : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (haq : a + q ≤ k) (hm2 : 2 ≤ m0) (hmq : m0 ≤ q) (hm160 : m0 ≤ 160) :
    ∃ y0 : Nat → ℤ, (∃ t < q, y0 t ≠ 0) ∧ (∀ t, m0 ≤ t → y0 t = 0) ∧
      (fpProjQForm R a q haq y0 : ℝ) ≤
        (gammaBarRatCE160 m0 : ℝ) *
          (∏ j ∈ Finset.range m0, gsSqR R (a + j)) ^ ((1 : ℝ) / (m0 : ℝ)) := by
  let σ : Fin m0 → ℝ := fun u => Real.sqrt (gsSqR R (a + u.val))
  have hσ_pos : ∀ u : Fin m0, 0 < σ u := fun u => Real.sqrt_pos.mpr (gsSqR_pos R hdet (by omega))
  have hσ_sq : ∀ u : Fin m0, σ u ^ 2 = gsSqR R (a + u.val) := fun u =>
    Real.sq_sqrt (gsSqR_pos R hdet (by omega)).le
  let M : Matrix (Fin m0) (Fin m0) ℝ := fun u t =>
    if u ≤ t then σ u * (gsMuQ R (a + t.val) (a + u.val) (by omega) (by omega) : ℝ) else 0
  have hupper : M.IsUpperTriangular := by
    intro u t htu; dsimp only [id] at htu; simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin m0, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (a + u.val) (by omega), Rat.cast_one, mul_one]
    exact hσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular160 (by omega : 1 ≤ m0) hm160 M hupper hdiag
  let y0 : Nat → ℤ := fun t => if ht : t < m0 then v ⟨t, ht⟩ else 0
  have hnz : ∃ t < q, y0 t ≠ 0 := by
    by_contra h0; push Not at h0; apply hv_ne; funext u
    have := h0 u.val (by omega); simpa [y0, u.isLt] using this
  have hform_m0 : fpProjQForm R a q haq y0 = fpProjQForm R a m0 (by omega) y0 := by
    unfold fpProjQForm
    rw [← Finset.sum_subset (Finset.range_mono hmq)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.mp hr
      simp only [hr', show r < q by omega, dite_true]
      congr 3
      rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right hmq)]
      · refine Finset.sum_congr rfl fun t ht => by
          have ht2 := (Finset.mem_Ico.mp ht).2; simp only [ht2, show t < q by omega, dite_true]
      · intro t ht hnot
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        have hge : ¬ t < m0 := fun hlt => hnot (Finset.mem_Ico.mpr ⟨ht1, hlt⟩)
        simp [y0, hge, ht2]
    · intro r hr hnot
      have hr2 := Finset.mem_range.mp hr
      have hge : ¬ r < m0 := fun hlt => hnot (Finset.mem_range.mpr hlt)
      simp only [hr2, dite_true, y0, hge, dite_false, Int.cast_zero, zero_add]
      have hsum0 : (∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then ((if ht' : t < m0 then v ⟨t, ht'⟩ else 0 : ℤ) : ℚ) *
            gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          have : ¬ t < m0 := by omega
          simp [ht2, this]
      rw [hsum0]; ring
  have hlhs_eq : ∑ u : Fin m0, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      (fpProjQForm R a m0 (by omega) y0 : ℝ) := by
    unfold fpProjQForm; push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [u.isLt, dite_true, y0]
    have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by ext t; simp [le_iff_eq_or_lt]
    rw [hsplit, Finset.sum_insert (by simp : u ∉ Finset.Ioi u)]
    have hMu : M u u = σ u := by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (a + u.val) (by omega), Rat.cast_one, mul_one]
    have htail : ∑ t ∈ Finset.Ioi u, M u t * (v t : ℝ) =
        σ u * ∑ t ∈ Finset.Ico (u.val + 1) m0,
          if ht : t < m0 then (v ⟨t, ht⟩ : ℝ) * (gsMuQ R (a + t) (a + u.val) (by omega) (by omega) : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp ht), t.isLt⟩
      · intro t1 _ t2 _ h; exact Fin.ext h
      · intro t ht
        have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
        exact ⟨⟨t, h2⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp only; omega)), rfl⟩
      · intro t ht
        have hle : u ≤ t := le_of_lt (Finset.mem_Ioi.mp ht)
        simp only [M, hle, ↓reduceIte, t.isLt, dite_true]; ring
    rw [hMu, htail, ← mul_add, mul_pow, hσ_sq u, gsSqR_eq R (by omega)]
    push_cast
    refine congrArg (fun s => (gsSqQ R (a + u.val) (by omega) : ℝ) * ((v u : ℝ) + s) ^ 2) ?_
    refine Finset.sum_congr rfl fun t ht => by
      have ht2 := (Finset.mem_Ico.mp ht).2
      simp only [ht2, dite_true, Rat.cast_mul, Rat.cast_intCast]
  have hprod_eq : ∏ u : Fin m0, M u u ^ 2 = ∏ j ∈ Finset.range m0, gsSqR R (a + j) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (a + u.val) (by omega), Rat.cast_one, mul_one, hσ_sq u]
  refine ⟨y0, hnz, fun t ht => by simp [y0, show ¬ t < m0 by omega], ?_⟩
  rw [hform_m0, ← hlhs_eq, ← hprod_eq]
  exact hv_le

/-- Dual CE short-vector existence on any prefix `0..m0-1` of the reversed dual block (`2 ≤ m0 ≤ q ≤ 144`). -/
private theorem dual_exists_short_ce144 {k a q m0 : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (haq : a + q ≤ k) (hm2 : 2 ≤ m0) (hmq : m0 ≤ q) (hm160 : m0 ≤ 160) :
    ∃ z0 : Nat → ℤ, (∃ t < q, z0 t ≠ 0) ∧ (∀ t, m0 ≤ t → z0 t = 0) ∧
      gsSqR R (a + (q - 1)) *
        ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z0 (q - 1 - t) : ℝ)) c ^ 2 ≤
        (gammaBarRatCE160 m0 : ℝ) *
          (∏ j ∈ Finset.range m0, (gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))) ^ ((1 : ℝ) / (m0 : ℝ)) := by
  let off := q - m0
  let Lfull : Nat → Nat → ℝ := fun r t =>
    if h : r < q ∧ t < q then (gsMuQ R (a + r) (a + t) (by omega) (by omega) : ℝ) else 0
  let Lsub : Nat → Nat → ℝ := fun r t =>
    if h : r < m0 ∧ t < m0 then (gsMuQ R (a + off + r) (a + off + t) (by omega) (by omega) : ℝ) else 0
  let invσ : Fin m0 → ℝ := fun u => 1 / Real.sqrt (gsSqR R (a + (q - 1 - u.val)))
  have hinvσ_pos : ∀ u : Fin m0, 0 < invσ u := fun u =>
    div_pos one_pos (Real.sqrt_pos.mpr (gsSqR_pos R hdet (by omega)))
  have hinvσ_sq : ∀ u : Fin m0, invσ u ^ 2 = 1 / gsSqR R (a + (q - 1 - u.val)) := fun u => by
    dsimp only [invσ]; rw [div_pow, one_pow, Real.sq_sqrt (gsSqR_pos R hdet (by omega)).le]
  let M : Matrix (Fin m0) (Fin m0) ℝ := fun u t =>
    if u ≤ t then invσ u * unitTriInv Lsub (m0 - 1 - u.val) (m0 - 1 - t.val) else 0
  have hupper : M.IsUpperTriangular := by
    intro u t htu; dsimp only [id] at htu; simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin m0, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, unitTriInv_self, mul_one]; exact hinvσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular160 (by omega : 1 ≤ m0) hm160 M hupper hdiag
  let z0 : Nat → ℤ := fun t => if ht : t < m0 then v ⟨t, ht⟩ else 0
  have hnz : ∃ t < q, z0 t ≠ 0 := by
    by_contra h0; push Not at h0; apply hv_ne; funext u
    have := h0 u.val (by omega); simpa [z0, u.isLt] using this
  let uFull : Nat → ℝ := fun t => (z0 (q - 1 - t) : ℝ)
  let uSub : Nat → ℝ := fun r => if r < m0 then (z0 (m0 - 1 - r) : ℝ) else 0
  have hfwd_zero : ∀ r < off, fwdSub Lfull uFull r = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      unfold fwdSub
      have hu0 : uFull r = 0 := by
        have hge : ¬ q - 1 - r < m0 := by dsimp [off] at hr; omega
        simp [uFull, z0, hge]
      rw [hu0, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ => by
        have hj : j.1 < r := Finset.mem_range.mp j.2
        rw [ih j.1 hj (by omega), mul_zero]
  have hfwd_shift : ∀ r' < m0, fwdSub Lfull uFull (off + r') = fwdSub Lsub uSub r' := by
    intro r'
    induction r' using Nat.strong_induction_on with
    | ind r' ih =>
      intro hr'
      unfold fwdSub
      have hu_eq : uFull (off + r') = uSub r' := by
        have hidx : q - 1 - (off + r') = m0 - 1 - r' := by dsimp [off]; omega
        simp [uFull, uSub, hr', hidx]
      rw [hu_eq]
      congr 1
      have h1 : (∑ j ∈ (Finset.range (off + r')).attach,
            Lfull (off + r') j.1 * fwdSub Lfull uFull j.1) =
          ∑ j ∈ Finset.range (off + r'), Lfull (off + r') j * fwdSub Lfull uFull j :=
        Finset.sum_attach (Finset.range (off + r')) (fun j => Lfull (off + r') j * fwdSub Lfull uFull j)
      have h2 : (∑ j ∈ (Finset.range r').attach,
            Lsub r' j.1 * fwdSub Lsub uSub j.1) =
          ∑ j ∈ Finset.range r', Lsub r' j * fwdSub Lsub uSub j :=
        Finset.sum_attach (Finset.range r') (fun j => Lsub r' j * fwdSub Lsub uSub j)
      rw [h1, h2, Finset.sum_range_add]
      have hfirst : ∑ j ∈ Finset.range off, Lfull (off + r') j * fwdSub Lfull uFull j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hfwd_zero j (Finset.mem_range.mp hj), mul_zero]
      rw [hfirst, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hL_eq : Lfull (off + r') (off + j) = Lsub r' j := by
        dsimp only [Lfull, Lsub]
        rw [dif_pos (show off + r' < q ∧ off + j < q by dsimp [off]; omega),
            dif_pos (show r' < m0 ∧ j < m0 by omega)]
        congr 1; congr 1 <;> (dsimp [off]; omega)
      rw [hL_eq, ih j hj' (by omega)]
  have hlhs_eq : ∑ u : Fin m0, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      ∑ c : Fin k, dualVecOfU R a q haq uFull c ^ 2 := by
    rw [dualVecOfU_normSq haq hdet]
    have hq_eq : q = off + m0 := by dsimp [off]; omega
    have hsplit_q : ∑ s ∈ Finset.range q, (fwdSub Lfull uFull s) ^ 2 / gsSq (rowToCol R) (a + s) =
        ∑ s ∈ Finset.range (off + m0), (fwdSub Lfull uFull s) ^ 2 / gsSq (rowToCol R) (a + s) := by
      rw [hq_eq]
    rw [hsplit_q, Finset.sum_range_add]
    have hfirst : ∑ r ∈ Finset.range off,
        (fwdSub Lfull uFull r) ^ 2 / gsSq (rowToCol R) (a + r) = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [hfwd_zero r (Finset.mem_range.mp hr)]; simp
    rw [hfirst, zero_add]
    refine Finset.sum_bij (fun u _ => m0 - 1 - u.val) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_range.mpr (by omega)
    · intro u1 _ u2 _ h; exact Fin.ext (by omega)
    · intro r hr; have hrm := Finset.mem_range.mp hr
      exact ⟨⟨m0 - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro u _
      have hinner : ∑ t ∈ Finset.Ici u, M u t * (v t : ℝ) =
          invσ u * fwdSub Lsub uSub (m0 - 1 - u.val) := by
        rw [fwdSub_eq_sum_unitTriInv, Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => m0 - 1 - t.val) ?_ ?_ ?_ ?_
        · intro t ht; have hle := Fin.le_def.mp (Finset.mem_Ici.mp ht)
          exact Finset.mem_range.mpr (by omega)
        · intro t1 _ t2 _ h; exact Fin.ext (by omega)
        · intro j hj; have hjle := Finset.mem_range.mp hj
          exact ⟨⟨m0 - 1 - j, by omega⟩, Finset.mem_Ici.mpr (Fin.le_def.mpr (by dsimp only; omega)), by dsimp only; omega⟩
        · intro t ht
          have hle : u ≤ t := Finset.mem_Ici.mp ht
          simp only [M, hle, ↓reduceIte, uSub, z0, show m0 - 1 - t.val < m0 by omega,
            show m0 - 1 - (m0 - 1 - t.val) = t.val by omega, t.isLt, dite_true]
          ring
      have hidx : a + (off + (m0 - 1 - u.val)) = a + (q - 1 - u.val) := by dsimp [off]; omega
      rw [hinner, mul_pow, hinvσ_sq u, hfwd_shift (m0 - 1 - u.val) (by omega), hidx,
        gsSqR_eq R (by omega), gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
      ring
  have hprod_eq : gsSqR R (a + (q - 1)) * (∏ u : Fin m0, M u u ^ 2) ^ ((1 : ℝ) / (m0 : ℝ)) =
      (∏ j ∈ Finset.range m0, (gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))) ^ ((1 : ℝ) / (m0 : ℝ)) := by
    have hgl_pos : 0 < gsSqR R (a + (q - 1)) := gsSqR_pos R hdet (by omega)
    have hprod_pos : 0 ≤ ∏ u : Fin m0, M u u ^ 2 := Finset.prod_nonneg fun u _ => sq_nonneg _
    have hm0_ne : (m0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hgl_rpow : gsSqR R (a + (q - 1)) = (gsSqR R (a + (q - 1)) ^ m0) ^ ((1 : ℝ) / (m0 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgl_pos.le, mul_one_div_cancel hm0_ne, Real.rpow_one]
    conv_lhs => rw [hgl_rpow]
    rw [← Real.mul_rpow (pow_nonneg hgl_pos.le m0) hprod_pos]
    congr 1
    rw [← Fin.prod_univ_eq_prod_range, show gsSqR R (a + (q - 1)) ^ m0 = ∏ _u : Fin m0, gsSqR R (a + (q - 1)) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [M, le_refl, ↓reduceIte, unitTriInv_self, mul_one, hinvσ_sq u]
    ring
  refine ⟨z0, hnz, fun t ht => by simp [z0, show ¬ t < m0 by omega], ?_⟩
  rw [← hlhs_eq]
  have hgl_pos : 0 < gsSqR R (a + (q - 1)) := gsSqR_pos R hdet (by omega)
  calc gsSqR R (a + (q - 1)) * ∑ u : Fin m0, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2
      ≤ gsSqR R (a + (q - 1)) * ((gammaBarRatCE160 m0 : ℝ) * (∏ u : Fin m0, M u u ^ 2) ^ ((1 : ℝ) / (m0 : ℝ))) :=
        mul_le_mul_of_nonneg_left hv_le hgl_pos.le
    _ = (gammaBarRatCE160 m0 : ℝ) * (gsSqR R (a + (q - 1)) * (∏ u : Fin m0, M u u ^ 2) ^ ((1 : ℝ) / (m0 : ℝ))) := by ring
    _ = _ := by rw [hprod_eq]

-- =====================================================================
-- 2. Ancestor Stack Disjointness (`DisjointFrame`), Mod Frames & `SDCtrlArith`
-- =====================================================================

/-- An ancestor stack frame `fr = (base, cut, stop)` is disjoint from a step `(mode, a, stop')`
if every boundary of `fr` lies outside `(a, stop')` OR equals the exact drop target `tgt`! -/
def DisjointFrame (mode a stop : Nat) (fr : SDBoundaries) : Prop :=
  let tgt := if mode = 0 then a + 1 else stop - 1
  (fr.base ≤ a ∨ stop ≤ fr.base ∨ fr.base = tgt) ∧
  (fr.cut  ≤ a ∨ stop ≤ fr.cut  ∨ fr.cut  = tgt) ∧
  (fr.stop ≤ a ∨ stop ≤ fr.stop ∨ fr.stop = tgt)

def StackDisjoint (mode a stop sp_chk : Nat) (frs : Fin 5 → SDBoundaries) : Prop :=
  ∀ slot : Fin 5, slot.val < sp_chk → DisjointFrame mode a stop (frs slot) ∧ (frs slot).cut ≠ 2047

/-- Memory touched by `fp_direct_step` (`2311..2436`): strictly disjoint from `SDStatic`, `db+192`
(`sp`), `db+232..256` (`drun_ra`, `drun_rep`), and all non-dirty fields of all five stack frames! -/
def DirectStepMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (addr : Nat) : Prop :=
  InRange addr dlay.sb (dlay.sb + 96) ∨
  InRange addr (dlay.sb + 128) (dlay.slot 20) ∨
  (InRange addr dlay.bBase (dlay.db + 64) ∧ addr ≠ dlay.db + 8 ∧ addr ≠ dlay.db + 16) ∨
  InRange addr (dlay.db + 200) (dlay.db + 232) ∨
  DirtyMod dlay addr ∨
  InRange addr dlay.uBase (dlay.dualSlot 20) ∨
  InRange addr dlay.dualBBase dlay.sdEnd

/-- Memory touched by `fp_direct_run` (`2437..2451`): `DirectStepMod` plus `db+232, db+240`. -/
def DirectRunMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (addr : Nat) : Prop :=
  DirectStepMod dlay addr ∨ addr = dlay.db + 232 ∨ addr = dlay.db + 240

theorem directStepMod_to_sdLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (h : DirectStepMod dlay addr) : SDLoopMod dlay addr := by
  have h1 : dlay.db + 656 = dlay.uBase := rfl
  have h2 : dlay.uBase ≤ dlay.dualSlot 20 := by
    simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb]; omega
  unfold DirectStepMod at h; unfold SDLoopMod; unfold InRange at h ⊢
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact dirtyMod_to_sdLoopMod dlay h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem not_directStepMod_db8 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) : ¬ DirectStepMod dlay (dlay.db + 8) := by
  intro h
  have he := dlay.enumEnd_eq
  have hord : dlay.sb + 96 ≤ dlay.slot 20 ∧ dlay.slot 20 ≤ dlay.db ∧
      dlay.db + 656 = dlay.uBase ∧ dlay.uBase ≤ dlay.dualBBase := by
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
                FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
                FPLayout.slot]; omega,
            rfl,
            by simp only [FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb]; omega⟩
  unfold DirectStepMod DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr InRange at h
  rcases h with h | h | h | h | (h | h | h | h | h) | h | h <;> omega

theorem not_directStepMod_db16 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) : ¬ DirectStepMod dlay (dlay.db + 16) := by
  intro h
  have he := dlay.enumEnd_eq
  have hord : dlay.sb + 96 ≤ dlay.slot 20 ∧ dlay.slot 20 ≤ dlay.db ∧
      dlay.db + 656 = dlay.uBase ∧ dlay.uBase ≤ dlay.dualBBase := by
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
                FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
                FPLayout.slot]; omega,
            rfl,
            by simp only [FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb]; omega⟩
  unfold DirectStepMod DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr InRange at h
  rcases h with h | h | h | h | (h | h | h | h | h) | h | h <;> omega

theorem directRunMod_to_sdLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (h : DirectRunMod dlay addr) : SDLoopMod dlay addr := by
  have h1 : dlay.db + 656 ≤ dlay.dualSlot 20 := by
    simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb,
      FPSlideDualLayout.uBase]; omega
  rcases h with h | rfl | rfl
  · exact directStepMod_to_sdLoopMod dlay h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

theorem not_directStepMod_ctrl {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (hlo : dlay.db + 192 ≤ addr) (hhi : addr < dlay.db + 656)
    (hne_ds : ¬ InRange addr (dlay.db + 200) (dlay.db + 232))
    (hne_dir : ¬ DirtyMod dlay addr) :
    ¬ DirectStepMod dlay addr := by
  intro h
  have he := dlay.enumEnd_eq
  have hord : dlay.sb + 96 ≤ dlay.slot 20 ∧ dlay.slot 20 ≤ dlay.db ∧
      dlay.db + 656 = dlay.uBase ∧ dlay.uBase ≤ dlay.dualBBase := by
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
                FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
                FPLayout.slot]; omega,
            rfl,
            by simp only [FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb]; omega⟩
  unfold DirectStepMod InRange at h
  rcases h with h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · exact hne_ds h
  · exact hne_dir h
  · omega
  · omega

theorem hasSDStack_of_directStepMod {regions : MemoryRegions} {k inL outL sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries} {s s' : State}
    (hstk : HasSDStack dlay sp frs s) (hmem : MemExcept s s' (DirectStepMod dlay)) :
    HasSDStack dlay sp frs s' := by
  have hlt := dlay.db_lt_pow64
  have hok : ∀ a, dlay.db + 192 ≤ a → a < dlay.db + 656 →
      ¬ InRange a (dlay.db + 200) (dlay.db + 232) → ¬ DirtyMod dlay a → rdW s' a = rdW s a :=
    fun a h1 h2 h3 h4 => hmem a (by omega) (not_directStepMod_ctrl dlay h1 h2 h3 h4)
  refine ⟨hstk.hsp_le,
    (hok _ (by omega) (by omega) (by unfold InRange; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans hstk.hsp_w,
    fun sl hsl => (hok _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hbase sl hsl),
    fun sl hsl => (hok _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hstop sl hsl),
    fun sl hsl => (hok _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hcut sl hsl)⟩

theorem hasSDStack_of_directRunMod {regions : MemoryRegions} {k inL outL sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries} {s s' : State}
    (hstk : HasSDStack dlay sp frs s) (hmem : MemExcept s s' (DirectRunMod dlay)) :
    HasSDStack dlay sp frs s' := by
  have hlt := dlay.db_lt_pow64
  have hok : ∀ a, dlay.db + 192 ≤ a → a < dlay.db + 656 →
      ¬ InRange a (dlay.db + 200) (dlay.db + 232) → a ≠ dlay.db + 232 → a ≠ dlay.db + 240 →
      ¬ DirtyMod dlay a → rdW s' a = rdW s a := fun a h1 h2 h3 h4 h5 h6 =>
    hmem a (by omega) (by rintro (hm | rfl | rfl); exact not_directStepMod_ctrl dlay h1 h2 h3 h6 hm; exact h4 rfl; exact h5 rfl)
  refine ⟨hstk.hsp_le,
    (hok _ (by omega) (by omega) (by unfold InRange; omega) (by omega) (by omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans hstk.hsp_w,
    fun sl hsl => (hok _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
      (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hbase sl hsl),
    fun sl hsl => (hok _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
      (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hstop sl hsl),
    fun sl hsl => (hok _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
      (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hcut sl hsl)⟩

theorem enumAllMod_to_directStepMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat}
    (h : EnumAllMod dlay.toEnumLayout a) : DirectStepMod dlay a := by
  have he := dlay.enumEnd_eq
  have hord : dlay.sb + 240 < dlay.slot 20 ∧ dlay.sb + 248 < dlay.slot 20 ∧
      dlay.bBase ≤ dlay.eb ∧ dlay.toEnumLayout.enumEnd = dlay.db :=
    ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
     by simp only [FPLayout.slot, FPLayout.tb]; omega,
     by simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
         FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega, rfl⟩
  unfold EnumAllMod EnumScratchMod InRange at h; unfold DirectStepMod InRange
  rcases h with (h|h|h|h)|h|h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by simp only [FPLayout.tb] at h; omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩))

theorem dualEnumAllMod_to_directStepMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat}
    (h : EnumAllMod dlay.dualEnumLayout a) : DirectStepMod dlay a := by
  have heq_end := dlay.dual_enumEnd_eq
  have h1 : dlay.uBase ≤ dlay.dualSb := by simp only [FPSlideDualLayout.dualSb]; omega
  have h2 : dlay.dualTb = dlay.dualSb + 256 := rfl
  have h3 : dlay.dualSb + 256 ≤ dlay.dualSlot 20 := by
    simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb]; omega
  have h4 : dlay.dualBBase ≤ dlay.dualEb := by
    simp only [FPSlideDualLayout.dualEb, FPSlideDualLayout.dualMuBase, FPSlideDualLayout.dualMuRowBase,
      FPSlideDualLayout.dualRBase, FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase]; omega
  have h5 : dlay.locSave ≤ dlay.sdEnd := by
    rw [dlay.sdEnd_eq]; unfold FPSlideDualLayout.locSave; omega
  unfold EnumAllMod EnumScratchMod InRange at h
  simp only [FPSlideDualLayout.dualEnumLayout_sb, FPSlideDualLayout.dualEnumLayout_tb,
    FPSlideDualLayout.dualEnumLayout_slot, FPSlideDualLayout.dualEnumLayout_eb, heq_end] at h
  unfold DirectStepMod InRange
  rcases h with (h|h|h|h)|h|h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))

theorem wrapLocMod_to_directStepMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat}
    (h : WrapLocMod dlay.toEnumLayout dlay.locSave a) : DirectStepMod dlay a := by
  rcases h with h | h
  · exact enumAllMod_to_directStepMod dlay h
  · have h1 : dlay.dualBBase ≤ dlay.locSave := by
      simp only [FPSlideDualLayout.locSave, FPSlideDualLayout.dualEb, FPSlideDualLayout.dualMuBase,
        FPSlideDualLayout.dualMuRowBase, FPSlideDualLayout.dualRBase, FPSlideDualLayout.dualDBase,
        FPSlideDualLayout.dualBtmpBase]; omega
    have h2 : dlay.locSave + 8 * fpEnumLocExtraWords = dlay.sdEnd := by
      rw [dlay.sdEnd_eq]; unfold FPSlideDualLayout.locSave; omega
    unfold InRange at h; unfold DirectStepMod InRange
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))

theorem dualWrapLocMod_to_directStepMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat}
    (h : WrapLocMod dlay.dualEnumLayout dlay.locSave a) : DirectStepMod dlay a := by
  rcases h with h | h
  · exact dualEnumAllMod_to_directStepMod dlay h
  · have h1 : dlay.dualBBase ≤ dlay.locSave := by
      simp only [FPSlideDualLayout.locSave, FPSlideDualLayout.dualEb, FPSlideDualLayout.dualMuBase,
        FPSlideDualLayout.dualMuRowBase, FPSlideDualLayout.dualRBase, FPSlideDualLayout.dualDBase,
        FPSlideDualLayout.dualBtmpBase]; omega
    have h2 : dlay.locSave + 8 * fpEnumLocExtraWords = dlay.sdEnd := by
      rw [dlay.sdEnd_eq]; unfold FPSlideDualLayout.locSave; omega
    unfold InRange at h; unfold DirectStepMod InRange
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))

theorem dualSetupMod_to_directStepMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat}
    (h : DualSetupMod dlay a) : DirectStepMod dlay a := by
  have h1 := dlay.enumEnd_eq
  have hord : dlay.sb + 256 ≤ dlay.slot 20 ∧ dlay.bBase ≤ dlay.db ∧
      dlay.dualBBase ≤ dlay.dualDBase ∧ dlay.dualDBase + FP_MAX_Q * (8 * FP_L_W) ≤ dlay.dualMuBase ∧
      dlay.dualMuBase ≤ dlay.dualEb ∧ dlay.dualEb ≤ dlay.sdEnd := by
    have h2 := dlay.dualEb_eq; have h3 := dlay.sdEnd_eq
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPSlideDualLayout.db, h1, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
                FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega,
            by simp only [FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase]; omega,
            by simp only [FPSlideDualLayout.dualMuBase, FPSlideDualLayout.dualMuRowBase, FPSlideDualLayout.dualRBase]; omega,
            by simp only [FPSlideDualLayout.dualEb]; omega, by omega⟩
  unfold DualSetupMod EnumScratchMod InRange at h; unfold DirectStepMod InRange
  rcases h with (h|h|h|h)|h|h|h|h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by simp only [FPLayout.tb] at h; omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))

theorem primalEuclidMod_to_directStepMod {regions : MemoryRegions} {k inL outL a q : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (haq : a + q ≤ k) {addr : Nat}
    (h : PrimalEuclidMod dlay a q addr) : DirectStepMod dlay addr := by
  have h1 := dlay.enumEnd_eq
  have hord : dlay.slot 16 ≤ dlay.slot 20 ∧ dlay.bBase + k * dlay.bStride ≤ dlay.db ∧
      dlay.uBase + 16 * FP_MAX_Q = dlay.dualSb ∧ dlay.dualSb ≤ dlay.dualSlot 20 := by
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega,
            by simp only [FPSlideDualLayout.db, h1, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
                FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega,
            rfl,
            by simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FP_L_W]; omega⟩
  have haq_str : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
  unfold PrimalEuclidMod PrimalWMod128 InRange at h; unfold DirectStepMod InRange
  rcases h with (h|h|h|h|h)|h|h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩))

theorem fplllHookMod_to_directStepMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (h : FPLLLHookMod dlay addr) : DirectStepMod dlay addr := by
  rcases h with h | h
  · have h1 := dlay.enumEnd_eq
    have hord : dlay.sb + 128 ≤ dlay.tb ∧ dlay.slot 20 ≤ dlay.bBase ∧ dlay.sbEnd ≤ dlay.db :=
      ⟨by simp only [FPLayout.tb]; omega,
       by simp only [FPLayout.slot, FPLayout.bBase]; omega,
       by simp only [FPSlideDualLayout.db, h1, EnumLayout.eb]; omega⟩
    have hslot_le : dlay.tb ≤ dlay.slot 20 := by simp only [FPLayout.slot]; omega
    unfold FPLLLMod FPCholMod FPCholLoopMod FPGramMod FPGramLoopMod MulsHdr SdivHdr InRange at h
    unfold DirectStepMod InRange
    simp only [FPLayout.slot, FPLayout.tb, FPLayout.bBase, FPLayout.btmpBase, FPLayout.dBase,
      FPLayout.rBase, FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd] at h hord hslot_le ⊢
    rcases h with h | h | h | h | h
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · rcases h with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · rcases h with h | h | h | h | h | h | h | h
        · rcases h with h | h
          · exact Or.inl ⟨by omega, by omega⟩
          · rcases h with h | h | h | h | h | h
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · rcases h with h | h | h | h
              · exact Or.inl ⟨by omega, by omega⟩
              · exact Or.inl ⟨by omega, by omega⟩
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · rcases h with h | h | h
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem sdStatic_of_mem_eq {regions : MemoryRegions} {k inL outL : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {s s' : State}
    (hst : SDStatic dlay s) (hm : s'.mem = s.mem) : SDStatic dlay s' :=
  sdStatic_of_loopMod hst (MemExcept.of_mem_eq hm _)

theorem hasSDStack_of_mem_eq {regions : MemoryRegions} {k inL outL sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries} {s s' : State}
    (hstk : HasSDStack dlay sp frs s) (hm : s'.mem = s.mem) : HasSDStack dlay sp frs s' :=
  hasSDStack_of_directStepMod hstk (MemExcept.of_mem_eq hm _)

private theorem not_enumAllMod_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (off : Nat) :
    ¬ EnumAllMod dlay.toEnumLayout (dlay.db + off) := fun h => by
  have he := dlay.enumEnd_eq
  have hord : dlay.sb + 248 < dlay.db ∧ dlay.slot 20 ≤ dlay.db :=
    ⟨by simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
        FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
        FPLayout.tb]; omega,
     by simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
        FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
        FPLayout.slot]; omega⟩
  unfold EnumAllMod EnumScratchMod InRange at h
  simp only [FPSlideDualLayout.db] at h hord; rcases h with (h|h|h|h)|h|h <;> omega

private theorem not_enumAllMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {r c l : Nat} (hr : r < k) (hc : c < k) (hl : l < FP_L_B) :
    ¬ EnumAllMod dlay.toEnumLayout (dlay.bAddr r c + 8 * l) := fun h => by
  have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  unfold EnumAllMod EnumScratchMod InRange at h
  simp only [FPLayout.bAddr, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
    FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb] at h
  rcases h with (h|h|h|h)|h|h <;> omega

private theorem not_enumAllMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {j l : Nat} (hj : j < k) (hl : l < FP_L_W) :
    ¬ EnumAllMod dlay.toEnumLayout (dlay.dAddr j + 8 * l) := fun h => by
  have hmul : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  unfold EnumAllMod EnumScratchMod InRange at h
  simp only [FPLayout.dAddr, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
    FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb] at h
  rcases h with (h|h|h|h)|h|h <;> omega

private theorem not_enumAllMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {i j l : Nat} (hi : i < k) (hj : j < i) (hl : l < FP_L_MU) :
    ¬ EnumAllMod dlay.toEnumLayout (dlay.muAddr i j + 8 * l) := fun h => by
  have htri := dlay.muTriIdx_lt hi hj
  have hmul : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  unfold EnumAllMod EnumScratchMod InRange at h
  simp only [FPLayout.muAddr, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
    FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb] at h
  rcases h with (h|h|h|h)|h|h <;> omega

private theorem not_slot16_20_ge_bBase {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat} (hge : dlay.bBase ≤ addr) :
    ¬ InRange addr (dlay.slot 16) (dlay.slot 20) := fun h => by
  unfold InRange at h; simp only [FPLayout.bBase, FPLayout.slot] at h hge; omega

private theorem not_slot16_ge_bBase {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat} (hge : dlay.bBase ≤ addr) :
    ¬ InRange addr (dlay.slot 16) (dlay.slot 16 + 8 * FP_L_W) := fun h => by
  unfold InRange at h; simp only [FPLayout.bBase, FPLayout.slot] at h hge; omega

private theorem not_dirtyMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {r c l : Nat} (hr : r < k) (hc : c < k) (hl : l < FP_L_B) :
    ¬ DirtyMod dlay (dlay.bAddr r c + 8 * l) := fun hm => by
  have he := dlay.enumEnd_eq
  have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr at hm
  simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd,
    FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at hm
  rcases hm with h | h | h | h | h <;> omega

private theorem not_dirtyMod_ctrl {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {off : Nat} (h1 : 200 ≤ off) (h2 : off < 232) :
    ¬ DirtyMod dlay (dlay.db + off) := fun hd => by
  unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr at hd
  rcases hd with h | h | h | h | h <;> omega

private theorem not_fplllHookMod_ctrl {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {off : Nat} (h1 : 200 ≤ off) (h2 : off < 232) :
    ¬ FPLLLHookMod dlay (dlay.db + off) := by
  rintro (hf | hd)
  · exact not_fplllMod_ge_sbEnd dlay.toFPLayout
      (by have he := dlay.enumEnd_eq; simp only [FPSlideDualLayout.db, he, EnumLayout.eb]; omega) hf
  · exact not_dirtyMod_ctrl dlay h1 h2 hd

private theorem not_dualEnumAllMod_le_db416 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat} (hlt : addr < dlay.db + 656) :
    ¬ EnumAllMod dlay.dualEnumLayout addr := fun h => by
  have h1 : dlay.db + 656 < dlay.dualSb := by have := dlay.dualSb_eq; omega
  have h2 : dlay.dualSb < dlay.dualTb := by simp only [FPSlideDualLayout.dualTb]; omega
  have h3 : dlay.dualTb < dlay.dualEb := by
    have := dlay.dualEb_eq; have h32 : 32 < sdDualFPWords := by decide
    simp only [FPSlideDualLayout.dualTb]; omega
  unfold EnumAllMod EnumScratchMod InRange at h
  simp only [FPSlideDualLayout.dualEnumLayout_sb, FPSlideDualLayout.dualEnumLayout_tb,
    FPSlideDualLayout.dualEnumLayout_eb] at h
  rcases h with (h|h|h|h)|h|h <;> omega

private theorem not_dualEnumAllMod_dualD0 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {l : Nat} (hl : l < FP_L_W) :
    ¬ EnumAllMod dlay.dualEnumLayout (dlay.dualDAddr 0 + 8 * l) := fun h => by
  have h1 : 1 * (8 * FP_L_W) ≤ FP_MAX_Q * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by decide)
  unfold EnumAllMod EnumScratchMod InRange at h
  simp only [FPSlideDualLayout.dualEnumLayout_sb, FPSlideDualLayout.dualEnumLayout_tb,
    FPSlideDualLayout.dualEnumLayout_slot, FPSlideDualLayout.dualEnumLayout_eb,
    FPSlideDualLayout.dualDAddr, FPSlideDualLayout.dualEb, FPSlideDualLayout.dualMuBase,
    FPSlideDualLayout.dualMuRowBase, FPSlideDualLayout.dualRBase, FPSlideDualLayout.dualDBase,
    FPSlideDualLayout.dualBtmpBase, FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualSlot,
    FPSlideDualLayout.dualTb] at h
  rcases h with (h|h|h|h)|h|h <;> omega

private theorem not_wrapLocMod_lt_db656 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat} (hlt : addr < dlay.db + 656)
    (hne : ¬ EnumAllMod dlay.toEnumLayout addr) :
    ¬ WrapLocMod dlay.toEnumLayout dlay.locSave addr := by
  rintro (h | h)
  · exact hne h
  · have h1 : dlay.db + 656 ≤ dlay.locSave := by
      simp only [FPSlideDualLayout.locSave, dlay.dualEb_eq, dlay.dualSb_eq]; omega
    unfold InRange at h; omega

private theorem not_dualWrapLocMod_le_db416 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat} (hlt : addr < dlay.db + 656) :
    ¬ WrapLocMod dlay.dualEnumLayout dlay.locSave addr := by
  rintro (h | h)
  · exact not_dualEnumAllMod_le_db416 dlay hlt h
  · have h1 : dlay.db + 656 ≤ dlay.locSave := by
      simp only [FPSlideDualLayout.locSave, dlay.dualEb_eq, dlay.dualSb_eq]; omega
    unfold InRange at h; omega

private theorem not_dualWrapLocMod_dualD0 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {l : Nat} (hl : l < FP_L_W) :
    ¬ WrapLocMod dlay.dualEnumLayout dlay.locSave (dlay.dualDAddr 0 + 8 * l) := by
  rintro (h | h)
  · exact not_dualEnumAllMod_dualD0 dlay hl h
  · have h1 : 1 * (8 * FP_L_W) ≤ FP_MAX_Q * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by decide)
    have h2 : dlay.dualDAddr 0 + 8 * l < dlay.locSave := by
      simp only [FPSlideDualLayout.locSave, FPSlideDualLayout.dualDAddr, FPSlideDualLayout.dualEb,
        FPSlideDualLayout.dualMuBase, FPSlideDualLayout.dualMuRowBase, FPSlideDualLayout.dualRBase,
        FPSlideDualLayout.dualDBase]; omega
    unfold InRange at h; omega

private theorem not_dualSetupMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {r c l : Nat} (hr : r < k) (hc : c < k) (hl : l < FP_L_B) :
    ¬ DualSetupMod dlay (dlay.bAddr r c + 8 * l) := fun h => by
  have he := dlay.enumEnd_eq
  have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  unfold DualSetupMod EnumScratchMod InRange at h
  simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb,
    FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase, FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb,
    FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase, FPSlideDualLayout.dualMuBase, FPSlideDualLayout.dualMuRowBase,
    FPSlideDualLayout.dualRBase] at h
  rcases h with (h|h|h|h)|h|h|h|h <;> omega

private theorem not_dualSetupMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {j l : Nat} (hj : j < k) (hl : l < FP_L_W) :
    ¬ DualSetupMod dlay (dlay.dAddr j + 8 * l) := fun h => by
  have he := dlay.enumEnd_eq
  have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  unfold DualSetupMod EnumScratchMod InRange at h
  simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb,
    FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase, FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb,
    FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase, FPSlideDualLayout.dualMuBase, FPSlideDualLayout.dualMuRowBase,
    FPSlideDualLayout.dualRBase] at h
  rcases h with (h|h|h|h)|h|h|h|h <;> omega

private theorem not_dualSetupMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {i j l : Nat} (hi : i < k) (hj : j < i) (hl : l < FP_L_MU) :
    ¬ DualSetupMod dlay (dlay.muAddr i j + 8 * l) := fun h => by
  have he := dlay.enumEnd_eq
  have htri := dlay.muTriIdx_lt hi hj
  have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  unfold DualSetupMod EnumScratchMod InRange at h
  simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb,
    FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase, FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb,
    FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase, FPSlideDualLayout.dualMuBase, FPSlideDualLayout.dualMuRowBase,
    FPSlideDualLayout.dualRBase] at h
  rcases h with (h|h|h|h)|h|h|h|h <;> omega

private theorem bAddr_lt_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {r c l : Nat} (hr : r < k) (hc : c < k) (hl : l < FP_L_B) :
    dlay.bAddr r c + 8 * l < dlay.db := by
  have he := dlay.enumEnd_eq
  have hc1 : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hr1 : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega

private theorem dAddr_lt_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {j l : Nat} (hj : j < k) (hl : l < FP_L_W) :
    dlay.dAddr j + 8 * l < dlay.db := by
  have he := dlay.enumEnd_eq
  have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase]; omega

private theorem muAddr_lt_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {i j l : Nat} (hi : i < k) (hj : j < i) (hl : l < FP_L_MU) :
    dlay.muAddr i j + 8 * l < dlay.db := by
  have he := dlay.enumEnd_eq
  have htri := dlay.muTriIdx_lt hi hj
  have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega

private theorem bBase_le_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) : dlay.bBase ≤ dlay.db := by
  have he := dlay.enumEnd_eq
  simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega

/-- Uniform Gram-Schmidt ratio lower bound used by the enum-128 & Euclid arithmetic side conditions:
`1 / 122^2` uniformly across all block sizes `2 ≤ q ≤ 144`! -/
noncomputable def gsLoBound (_q : Nat) : ℝ := (1 : ℝ) / 122 ^ 2

theorem gsLoBound_le_67 (q : Nat) : gsLoBound q ≤ (1 : ℝ) / 67 ^ 2 := by
  unfold gsLoBound; norm_num

theorem gsLoBound_ge_227 (q : Nat) : (1 : ℝ) / 227 ^ 2 ≤ gsLoBound q := by
  unfold gsLoBound; norm_num

theorem gsLoBound_pos (q : Nat) : 0 < gsLoBound q := by
  unfold gsLoBound; norm_num

/-- Unified caller-supplied Chernoff profile provider for `run_fp_direct_step`:
supports BOTH unclamped (`s_ref = 1`, pure-LLL / P3) and tight CE-clamped (`s_ref = scale`,
`FPSlideDualCut144`) certificates! -/
def ChernoffProfileProvider (q nodeCap : Nat) (gsRatio : Nat → ℝ) : Prop :=
  ∀ (scale : ℝ), (10000 / 10011 : ℝ) ≤ scale →
    (∀ m, 2 ≤ m → m ≤ q →
      1 / scale ≤ ((ceGammaNum144 m : ℝ) / 1024) * (1005 / 1000 : ℝ) *
        (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ))) →
    (scale ≤ 1 ∨
      ∃ m0, 2 ≤ m0 ∧ m0 ≤ q ∧
        (1010 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
          (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ 1 / scale) →
    ∃ (s_ref : ℝ) (ch : RMChernoffProfile q (fun j => gsRatio j * s_ref)),
      (s_ref = 1 ∨ (s_ref = scale ∧ scale ≤ 150)) ∧
      ch.nodeUB ≤ nodeCap ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3

theorem rmChernoffProfileProvider_of_unclamped {q nodeCap : Nat} {gsRatio : Nat → ℝ}
    (h : ∃ ch : RMChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCap ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) :
    ChernoffProfileProvider q nodeCap gsRatio := by
  obtain ⟨ch, hub, hc, hf0⟩ := h
  intro _ _ _ _
  refine ⟨1, {
    c := ch.c, hc_pos := ch.hc_pos, fZ := ch.fZ, fP := ch.fP,
    fPair := ch.fPair, usePair := ch.usePair,
    hfZ_nn := ch.hfZ_nn, hfP_nn := ch.hfP_nn, hfPair_nn := ch.hfPair_nn,
    hfZ := fun u hu => by simpa only [mul_one] using ch.hfZ u hu,
    hfP := fun u hu => by simpa only [mul_one] using ch.hfP u hu,
    hfPair := fun u hu => by simpa only [mul_one] using ch.hfPair u hu,
    nodeUB := ch.nodeUB, hnodeUB := ch.hnodeUB
  }, Or.inl rfl, hub, hc, hf0⟩

theorem chernoffProfileProvider_of_unclamped {q nodeCap : Nat} {gsRatio : Nat → ℝ}
    (h : ∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCap ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) :
    ChernoffProfileProvider q nodeCap gsRatio :=
  let ⟨ch, hub, hc, hf0⟩ := h
  rmChernoffProfileProvider_of_unclamped ⟨ChernoffProfile.toRM ch, hub, hc, hf0⟩

/-- Entry snapshot invariant for the outermost `F[0]` window `[lo, hi)` (width `≤ 144` when `sp > 0`;
trivial `[0, k)` when `sp = 0`). Carried unchanged through every recursive `run_fp_direct_step`,
`run_fp_direct_run`, and `run_sd_frame` call to discharge `run_fplll_run_gen`'s `hgap_lb`,
`f0Snap_chain_k`, and block-local `fuel1Loc` / `fuel3Loc` bounds! -/
structure F0Snap {k : Nat} (R_snap R : Fin k → Fin k → Int) (sp lo hi : Nat) (Cg alpha : ℚ) : Prop where
  hlo : lo ≤ hi
  hhi : hi ≤ k
  hdet0 : (Matrix.of R_snap).det ≠ 0
  hpref_lo : PrefixSpanEqB R_snap R lo (by omega)
  hpref_hi : PrefixSpanEqB R_snap R hi hhi
  hrows_lt : ∀ r (hr : r < lo), R ⟨r, by omega⟩ = R_snap ⟨r, by omega⟩
  hrows_ge : ∀ r (_hr : hi ≤ r) (hrk : r < k), R ⟨r, hrk⟩ = R_snap ⟨r, hrk⟩
  hlll_snap : 0 < sp → ∀ j (hj : j + 1 < k),
    gsSqQ R_snap j (by omega) ≤ alpha * gsSqQ R_snap (j + 1) (by omega)
  hCg_pow : 0 < sp → alpha ^ (hi - (lo + 1)) ≤ Cg
  hwidth : 0 < sp → hi - lo ≤ 160

theorem F0Snap.of_step {k sp lo hi : Nat} {Cg alpha : ℚ} {R_snap R Rf : Fin k → Fin k → Int}
    (h : F0Snap R_snap R sp lo hi Cg alpha)
    (hpref_lo : PrefixSpanEqB R Rf lo (by have := h.hlo; have := h.hhi; omega))
    (hpref_hi : PrefixSpanEqB R Rf hi h.hhi)
    (hrows_lt : ∀ r (hr : r < lo), Rf ⟨r, by have := h.hlo; have := h.hhi; omega⟩ = R ⟨r, by have := h.hlo; have := h.hhi; omega⟩)
    (hrows_ge : ∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) :
    F0Snap R_snap Rf sp lo hi Cg alpha where
  hlo := h.hlo
  hhi := h.hhi
  hdet0 := h.hdet0
  hpref_lo := h.hpref_lo.trans hpref_lo
  hpref_hi := h.hpref_hi.trans hpref_hi
  hrows_lt := fun r hr => (hrows_lt r hr).trans (h.hrows_lt r hr)
  hrows_ge := fun r hr hrk => (hrows_ge r hr hrk).trans (h.hrows_ge r hr hrk)
  hlll_snap := h.hlll_snap
  hCg_pow := h.hCg_pow
  hwidth := h.hwidth

theorem F0Snap.global {k : Nat} {R : Fin k → Fin k → Int} {alpha : ℚ}
    (hdet : (Matrix.of R).det ≠ 0) :
    F0Snap R R 0 0 k 1 alpha where
  hlo := Nat.zero_le k
  hhi := le_rfl
  hdet0 := hdet
  hpref_lo := PrefixSpanEqB.refl R 0 (Nat.zero_le k)
  hpref_hi := PrefixSpanEqB.refl R k le_rfl
  hrows_lt := fun _ hr => (Nat.not_lt_zero _ hr).elim
  hrows_ge := fun _ hr hrk => by omega
  hlll_snap := fun h0 => (Nat.not_lt_zero _ h0).elim
  hCg_pow := fun h0 => (Nat.not_lt_zero _ h0).elim
  hwidth := fun h0 => (Nat.not_lt_zero _ h0).elim

private theorem bStar_eq_of_prefix_eq' {k m : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hm : m ≤ k) (hpref : ∀ a (ha : a < m), B1 ⟨a, by omega⟩ = B2 ⟨a, by omega⟩) :
    ∀ l (hl : l < m), bStar B1 l (by omega) = bStar B2 l (by omega) := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl
    funext c
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    dsimp only
    rw [congrFun (hpref l hl) c]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hbt := ih t.val t.isLt (by omega)
    have hdot : gsDot (fun r => (B1 ⟨l, by omega⟩ r : ℚ)) (bStar B1 t.val (by omega)) =
        gsDot (fun r => (B2 ⟨l, by omega⟩ r : ℚ)) (bStar B2 t.val (by omega)) := by
      unfold gsDot
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only; rw [congrFun (hpref l hl) r, hbt]
    rw [hdot, hbt]

private theorem fpCholeskyInvGap_of_prefix_eq' {k lo m i P : Nat} {Cg alpha : ℚ}
    {B1 B2 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInvGap B1 MU D lo Cg i P alpha) (hmi : m ≤ i)
    (hdet2 : (Matrix.of B2).det ≠ 0)
    (hpref : ∀ a (ha : a < m), B2 ⟨a, by have := inv.hi; omega⟩ = B1 ⟨a, by have := inv.hi; omega⟩) :
    FPCholeskyInvGap B2 MU D lo Cg m P alpha := by
  have hik := inv.hi
  have hbs := bStar_eq_of_prefix_eq' (m := m) (by omega) hpref
  have hgs : ∀ a (ha : a < m), gsSqQ B2 a (by omega) = gsSqQ B1 a (by omega) := fun a ha => by
    unfold gsSqQ; rw [hbs a ha]
  have hmu : ∀ a b (ha : a < m) (hb : b < a), gsMuQ B2 a b (by omega) (by omega) = gsMuQ B1 a b (by omega) (by omega) := by
    intro a b ha hb
    unfold gsMuQ gsDot
    have h1 : (∑ r : Fin k, (B2 ⟨a, by omega⟩ r : ℚ) * bStar B2 b (by omega) r) =
        ∑ r : Fin k, (B1 ⟨a, by omega⟩ r : ℚ) * bStar B1 b (by omega) r :=
      Finset.sum_congr rfl fun r _ => by rw [congrFun (hpref a ha) r, hbs b (by omega)]
    rw [h1, hbs b (by omega)]
  refine ⟨by omega, hdet2, inv.halpha_ge, inv.halpha_le, inv.hC_ge, inv.hP_big, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; rw [hmu a b ha hb]; exact inv.hmu a b (by omega) hb
  · intro a ha hne; rw [hgs a (by omega), hgs (a + 1) (by omega)]; exact inv.hlov a (by omega) hne
  · intro a ha hne; rw [hgs a (by omega), hgs (a + 1) (by omega), hmu (a + 1) a (by omega) (by omega)]; exact inv.hlov_mu a (by omega) hne
  · intro hlo0 hlom; rw [hgs (lo - 1) (by omega), hgs lo hlom]; exact inv.hgap hlo0 (by omega)
  · intro a ha; rw [hgs a ha]; exact inv.hD_err a (by omega)
  · intro a b ha hb; rw [hmu a b ha hb]; exact inv.hMU_err a b (by omega) hb

private theorem lllPhiLocal_le_lllPhi {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (lo hi : Nat) (hhi : hi ≤ k) : lllPhiLocal B lo hi ≤ lllPhi (gramMat B) := by
  unfold lllPhiLocal lllPhi
  have hsub : Finset.Ico (lo + 1) hi ⊆ Finset.Ico 1 k :=
    Finset.Ico_subset_Ico (by omega) hhi
  rw [← Finset.prod_sdiff hsub]
  have h1 : (1 : Int) ≤ ∏ m ∈ Finset.Ico 1 k \ Finset.Ico (lo + 1) hi, bD (gramMat B) m := by
    have hpos_m : ∀ m ∈ Finset.Ico 1 k \ Finset.Ico (lo + 1) hi, (1 : Int) ≤ bD (gramMat B) m := fun m hm => by
      have hm2 := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hm).1).2
      have := bD_gram_pos B hdet (by omega : m ≤ k); omega
    suffices ∀ S : Finset Nat, (∀ m ∈ S, (1 : Int) ≤ bD (gramMat B) m) → (1 : Int) ≤ ∏ m ∈ S, bD (gramMat B) m from
      this _ hpos_m
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hS
      rw [Finset.prod_insert ha]
      have h_a := hS a (Finset.mem_insert_self a s)
      have h_s := ih (fun m hm => hS m (Finset.mem_insert_of_mem hm))
      nlinarith
  have hpos : (0 : Int) ≤ ∏ m ∈ Finset.Ico (lo + 1) hi, bD (gramMat B) m :=
    (lllPhiLocal_pos B hdet lo hi hhi).le
  nlinarith

private theorem cyFPLLL_mono {k m1 m2 : Nat} (h : m1 ≤ m2) : cyFPLLL k m1 ≤ cyFPLLL k m2 := by
  unfold cyFPLLL
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private theorem not_primalEuclidMod_bAddr_out {regions : MemoryRegions} {k inL outL a q row c l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (haq : a + q ≤ k)
    (hrow : row < k) (hc : c < k) (hl : l < FP_L_B) (hout : row < a ∨ a + q ≤ row) :
    ¬ PrimalEuclidMod dlay a q (dlay.bAddr row c + 8 * l) := fun h => by
  have h1 := dlay.enumEnd_eq
  have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hrow_k : row * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrow
  have hrow_out : row * dlay.bStride + dlay.bStride ≤ a * dlay.bStride ∨ (a + q) * dlay.bStride ≤ row * dlay.bStride := by
    rcases hout with hlt | hge
    · left; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
    · right; exact Nat.mul_le_mul_right _ hge
  unfold PrimalEuclidMod PrimalWMod128 InRange at h
  simp only [FPLayout.bAddr, FPSlideDualLayout.db, h1, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
    FPLayout.slot, FPLayout.tb, FPSlideDualLayout.uBase] at h
  rcases h with (h | h | h | h | h) | h | h <;> omega

private theorem not_primalEuclidMod_dAddr {regions : MemoryRegions} {k inL outL a q j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (haq : a + q ≤ k)
    (hj : j < k) (hl : l < FP_L_W) :
    ¬ PrimalEuclidMod dlay a q (dlay.dAddr j + 8 * l) := fun h => by
  have h1 := dlay.enumEnd_eq
  have haq_str : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
  have hj1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  unfold PrimalEuclidMod PrimalWMod128 InRange at h
  simp only [FPLayout.dAddr, FPSlideDualLayout.db, h1, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
    FPLayout.slot, FPLayout.tb, FPSlideDualLayout.uBase] at h
  rcases h with (h | h | h | h | h) | h | h <;> omega

private theorem not_primalEuclidMod_muAddr {regions : MemoryRegions} {k inL outL a q i j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (haq : a + q ≤ k)
    (hi : i < k) (hj : j < i) (hl : l < FP_L_MU) :
    ¬ PrimalEuclidMod dlay a q (dlay.muAddr i j + 8 * l) := fun h => by
  have h1 := dlay.enumEnd_eq
  have haq_str : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
  have htri := dlay.muTriIdx_lt hi hj
  have hm1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  unfold PrimalEuclidMod PrimalWMod128 InRange at h
  simp only [FPLayout.muAddr, FPSlideDualLayout.db, h1, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
    FPLayout.slot, FPLayout.tb, FPSlideDualLayout.uBase] at h
  rcases h with (h | h | h | h | h) | h | h <;> omega

private theorem not_dirtyMod_dAddr {regions : MemoryRegions} {k inL outL j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hj : j < k) (hl : l < FP_L_W) :
    ¬ DirtyMod dlay (dlay.dAddr j + 8 * l) := fun hm => by
  have hlt := dAddr_lt_db dlay hj hl
  unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr at hm
  rcases hm with h | h | h | h | h <;> omega

private theorem not_dirtyMod_muAddr {regions : MemoryRegions} {k inL outL i j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hi : i < k) (hj : j < i) (hl : l < FP_L_MU) :
    ¬ DirtyMod dlay (dlay.muAddr i j + 8 * l) := fun hm => by
  have hlt := muAddr_lt_db dlay hi hj hl
  unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr at hm
  rcases hm with h | h | h | h | h <;> omega

private theorem f0Snap_gap_lb {k sp lo hi : Nat} {Cg alpha : ℚ}
    {R_snap R R1 B' : Fin k → Fin k → Int}
    (hsnap : F0Snap R_snap R sp lo hi Cg alpha) (halpha_ge : 1 ≤ alpha)
    (hlo_hi : lo + 2 ≤ hi) (hhi_k : hi ≤ k)
    (hpref_lo_1 : PrefixSpanEqB R R1 lo (by omega))
    (hpref_hi_1 : PrefixSpanEqB R R1 hi hhi_k)
    (hrows_lt_1 : ∀ r (hr : r < lo), R1 ⟨r, by omega⟩ = R ⟨r, by omega⟩)
    (hdetB' : (Matrix.of B').det ≠ 0)
    (hpref_lo' : PrefixSpanEqB R1 B' lo (by omega))
    (hpref_hi' : PrefixSpanEqB R1 B' hi hhi_k)
    (hrows_lt' : ∀ r (hr : r < lo), B' ⟨r, by omega⟩ = R1 ⟨r, by omega⟩)
    (hsp_pos : 0 < sp) (hlo0 : 0 < lo) :
    gsSqQ B' (lo - 1) (by omega) ≤ Cg * alpha * gsSqQ B' lo (by omega) := by
  have hpref_lo_s : PrefixSpanEqB R_snap B' lo (by omega) := hsnap.hpref_lo.trans (hpref_lo_1.trans hpref_lo')
  have hpref_hi_s : PrefixSpanEqB R_snap B' hi hhi_k := hsnap.hpref_hi.trans (hpref_hi_1.trans hpref_hi')
  have hrows_lt_s : ∀ r (hr : r < lo), B' ⟨r, by omega⟩ = R_snap ⟨r, by omega⟩ :=
    fun r hr => (hrows_lt' r hr).trans ((hrows_lt_1 r hr).trans (hsnap.hrows_lt r hr))
  have hbs_eq : bStar B' (lo - 1) (by omega) = bStar R_snap (lo - 1) (by omega) :=
    bStar_eq_of_prefix_eq' (m := lo) (by omega) hrows_lt_s (lo - 1) (by omega)
  have hgs_eq : gsSqQ B' (lo - 1) (by omega) = gsSqQ R_snap (lo - 1) (by omega) := by
    unfold gsSqQ; rw [hbs_eq]
  have h1 : gsSqQ R_snap (lo - 1) (by omega) ≤ alpha * gsSqQ R_snap lo (by omega) := by
    have h := hsnap.hlll_snap hsp_pos (lo - 1) (by omega)
    simpa only [show lo - 1 + 1 = lo by omega] using h
  have h2 := gsSqQ_base_local_lower hsnap.hdet0 hdetB' (by omega) hhi_k hpref_lo_s hpref_hi_s
    halpha_ge (fun j _ hj => hsnap.hlll_snap hsp_pos j (by omega))
  have h3 := hsnap.hCg_pow hsp_pos
  have ha_nn : (0 : ℚ) ≤ alpha := by linarith
  have hgs_nn : (0 : ℚ) ≤ gsSqQ B' lo (by omega) := (bStar_props B' hdetB' lo (by omega)).2.1.le
  rw [hgs_eq]
  calc gsSqQ R_snap (lo - 1) (by omega)
      ≤ alpha * gsSqQ R_snap lo (by omega) := h1
    _ ≤ alpha * (alpha ^ (hi - (lo + 1)) * gsSqQ B' lo (by omega)) := mul_le_mul_of_nonneg_left h2 ha_nn
    _ = alpha ^ (hi - (lo + 1)) * alpha * gsSqQ B' lo (by omega) := by ring
    _ ≤ Cg * alpha * gsSqQ B' lo (by omega) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 ha_nn) hgs_nn

private theorem memPrefixSpanB_ext_of_rows_ge {k hi m : Nat} {A B : Fin k → Fin k → Int}
    (hhi_m : hi ≤ m) (hm : m ≤ k)
    (hpref : ∀ v, memPrefixSpanB A hi (by omega) v → memPrefixSpanB B hi (by omega) v)
    (hrows_ge : ∀ r, hi ≤ r → (hr : r < k) → B ⟨r, hr⟩ = A ⟨r, hr⟩) :
    ∀ v, memPrefixSpanB A m hm v → memPrefixSpanB B m hm v := by
  intro v ⟨c, hc⟩
  let v_lo : Fin k → Int := fun col => ∑ t : Fin hi, c ⟨t.val, by omega⟩ * A ⟨t.val, by omega⟩ col
  obtain ⟨d, hd⟩ := hpref v_lo ⟨fun t => c ⟨t.val, by omega⟩, fun _ => rfl⟩
  refine ⟨fun t => if ht : t.val < hi then d ⟨t.val, ht⟩ else c t, fun col => ?_⟩
  rw [hc col, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun t : Fin m => t.val < hi),
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun t : Fin m => t.val < hi)]
  congr 1
  · have hA_lo : ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < hi), c t * A ⟨t.val, by omega⟩ col = v_lo col := by
      dsimp only [v_lo]
      refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin hi))
        (fun _ _ => Finset.mem_univ _) (fun t1 _ t2 _ h => Fin.ext (Fin.mk.inj h))
        (fun u _ => ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    have hB_lo : ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < hi),
          (if ht : t.val < hi then d ⟨t.val, ht⟩ else c t) * B ⟨t.val, by omega⟩ col =
        ∑ u : Fin hi, d u * B ⟨u.val, by omega⟩ col := by
      refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin hi))
        (fun _ _ => Finset.mem_univ _) (fun t1 _ t2 _ h => Fin.ext (Fin.mk.inj h))
        (fun u _ => ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, rfl⟩)
        (fun t ht => by have hlt := (Finset.mem_filter.mp ht).2; simp [hlt])
    rw [hA_lo, hB_lo, hd col]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hge : ¬ t.val < hi := (Finset.mem_filter.mp ht).2
    simp only [hge, ↓reduceDIte, congrFun (hrows_ge t.val (by omega) (by omega)) col]

/-- Global Lovász chain from any `r < hi` to any `t ∈ [r, k)` under `F0Snap` + `FPCholeskyInvGap`,
with at most ONE factor of `Cg` (`alpha^(hi - lo - 1)`). Powers tight `gsSqQ R r ≤ 2^1024` bounds! -/
private theorem f0Snap_chain_k {k sp lo hi : Nat} {Cg alpha : ℚ}
    {R_snap R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hhi_def : (sp = 0 → hi = k) ∧ (0 < sp → True))
    (hlo_hi : lo < hi) (hhi_k : hi ≤ k)
    (hsnap : F0Snap R_snap R sp lo hi Cg alpha)
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) :
    ∀ r (hr : r < hi) t (hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * alpha ^ (t - r) * gsSqQ R t ht := by
  have ha1 : 1 ≤ alpha := hinv.halpha_ge
  have ha0 : 0 ≤ alpha := by linarith
  have hC1 : 1 ≤ Cg := hinv.hC_ge
  have hC0 : 0 ≤ Cg := by linarith
  intro r hr t hrt ht
  by_cases hth : t < hi
  · have h1 := fp_gsSqQ_ratio_gap hinv hrt hth
    have hgf_r : 1 ≤ gapFac lo r Cg := by unfold gapFac; split_ifs; exact le_rfl; exact hC1
    have hgf_t : gapFac lo t Cg ≤ Cg := by unfold gapFac; split_ifs; exact hC1; exact le_rfl
    have hgs_r_nn : 0 ≤ gsSqQ R r (by omega) := (bStar_props R hinv.hdet r (by omega)).2.1.le
    have hgs_nn : 0 ≤ alpha ^ (t - r) * gsSqQ R t ht := mul_nonneg (pow_nonneg ha0 _) (bStar_props R hinv.hdet t ht).2.1.le
    calc gsSqQ R r (by omega)
        = 1 * gsSqQ R r (by omega) := (one_mul _).symm
      _ ≤ gapFac lo r Cg * gsSqQ R r (by omega) := mul_le_mul_of_nonneg_right hgf_r hgs_r_nn
      _ ≤ gapFac lo t Cg * alpha ^ (t - r) * gsSqQ R t ht := h1
      _ = gapFac lo t Cg * (alpha ^ (t - r) * gsSqQ R t ht) := mul_assoc _ _ _
      _ ≤ Cg * (alpha ^ (t - r) * gsSqQ R t ht) := mul_le_mul_of_nonneg_right hgf_t hgs_nn
      _ = Cg * alpha ^ (t - r) * gsSqQ R t ht := (mul_assoc _ _ _).symm
  · have hsp_pos : 0 < sp := by by_contra h0; have := hhi_def.1 (by omega); omega
    have hpref_ge : ∀ m, hi ≤ m → (hm : m ≤ k) → PrefixSpanEqB R_snap R m hm := fun m hhim hm v =>
      ⟨memPrefixSpanB_ext_of_rows_ge hhim hm (fun w hw => (hsnap.hpref_hi w).mp hw) hsnap.hrows_ge v,
       memPrefixSpanB_ext_of_rows_ge hhim hm (fun w hw => (hsnap.hpref_hi w).mpr hw)
         (fun idx hidx hidxk => (hsnap.hrows_ge idx hidx hidxk).symm) v⟩
    have hgs_t : gsSqQ R t ht = gsSqQ R_snap t ht := by
      rw [gsSqQ_eq_bD_div R hinv.hdet ht, gsSqQ_eq_bD_div R_snap hsnap.hdet0 ht,
          bD_eq_of_prefixSpanEqB hsnap.hdet0 (by omega) (hpref_ge t (by omega) (by omega)),
          bD_eq_of_prefixSpanEqB hsnap.hdet0 (by omega) (hpref_ge (t + 1) (by omega) (by omega))]
    have hchain_snap : ∀ a b, (hab : a ≤ b) → (hb : b < k) →
        gsSqQ R_snap a (by omega) ≤ alpha ^ (b - a) * gsSqQ R_snap b hb := by
      intro a b hab hb
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [Nat.add_sub_cancel_left]
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := ih (by omega) (by omega)
        have h2 := hsnap.hlll_snap hsp_pos (a + n) (by omega)
        have hidx : gsSqQ R_snap (a + n + 1) (by omega) = gsSqQ R_snap (a + (n + 1)) (by omega) := by congr 1
        calc gsSqQ R_snap a (by omega) ≤ alpha ^ n * gsSqQ R_snap (a + n) (by omega) := h1
          _ ≤ alpha ^ n * (alpha * gsSqQ R_snap (a + n + 1) (by omega)) := mul_le_mul_of_nonneg_left h2 (pow_nonneg ha0 n)
          _ = alpha ^ (n + 1) * gsSqQ R_snap (a + (n + 1)) (by omega) := by rw [hidx, pow_succ]; ring
    by_cases hrlo : r < lo
    · have hbs_r : bStar R r (by omega) = bStar R_snap r (by omega) :=
        bStar_eq_of_prefix_eq' (m := lo) (by omega) hsnap.hrows_lt r hrlo
      have hgs_r : gsSqQ R r (by omega) = gsSqQ R_snap r (by omega) := by unfold gsSqQ; rw [hbs_r]
      have hch := hchain_snap r t hrt ht
      have hnn : 0 ≤ alpha ^ (t - r) * gsSqQ R_snap t ht := mul_nonneg (pow_nonneg ha0 _) (bStar_props R_snap hsnap.hdet0 t ht).2.1.le
      rw [hgs_r, hgs_t]
      calc gsSqQ R_snap r (by omega) ≤ 1 * (alpha ^ (t - r) * gsSqQ R_snap t ht) := by simpa only [one_mul] using hch
        _ ≤ Cg * (alpha ^ (t - r) * gsSqQ R_snap t ht) := mul_le_mul_of_nonneg_right hC1 hnn
        _ = Cg * alpha ^ (t - r) * gsSqQ R_snap t ht := (mul_assoc _ _ _).symm
    · have hlo_r : lo ≤ r := by omega
      have h1 := fp_gsSqQ_ratio_no_cross hinv (l := r) (j := hi - 1) (by omega) (by omega) (Or.inr hlo_r)
      have hbD_hi : bD (gramMat R) hi = bD (gramMat R_snap) hi := bD_eq_of_prefixSpanEqB hsnap.hdet0 hhi_k hsnap.hpref_hi
      have hR_sm1_pos : (0 : ℚ) < (bD (gramMat R) (hi - 1) : ℚ) := by exact_mod_cast bD_gram_pos R hinv.hdet (by omega)
      have hR0_sm1_pos : (0 : ℚ) < (bD (gramMat R_snap) (hi - 1) : ℚ) := by exact_mod_cast bD_gram_pos R_snap hsnap.hdet0 (by omega)
      have hR_st : (bD (gramMat R) (hi - 1) : ℚ) * gsSqQ R (hi - 1) (by omega) =
          (bD (gramMat R_snap) (hi - 1) : ℚ) * gsSqQ R_snap (hi - 1) (by omega) := by
        have hA := gsSqQ_eq_bD_div R hinv.hdet (by omega : hi - 1 < k)
        have hB := gsSqQ_eq_bD_div R_snap hsnap.hdet0 (by omega : hi - 1 < k)
        rw [show hi - 1 + 1 = hi by omega, hbD_hi] at hA
        rw [show hi - 1 + 1 = hi by omega] at hB
        rw [hA, hB]; field_simp [hR_sm1_pos.ne', hR0_sm1_pos.ne']
      have hlow := bD_block_local_lower hsnap.hdet0 hinv.hdet (m := hi - 1) (by omega) (by omega) hhi_k
        hsnap.hpref_lo hsnap.hpref_hi ha1 (fun j _ hj => hsnap.hlll_snap hsp_pos j (by omega))
      have hexp : (hi - 1 - lo) * (hi - (hi - 1)) = hi - (lo + 1) := by
        rw [show hi - (hi - 1) = 1 by omega, mul_one]; omega
      rw [hexp] at hlow
      have hCg_bd : (bD (gramMat R_snap) (hi - 1) : ℚ) ≤ Cg * (bD (gramMat R) (hi - 1) : ℚ) :=
        hlow.trans (mul_le_mul_of_nonneg_right (hsnap.hCg_pow hsp_pos) hR_sm1_pos.le)
      have hgs_top : gsSqQ R (hi - 1) (by omega) ≤ Cg * gsSqQ R_snap (hi - 1) (by omega) := by
        have hgs0_nn : 0 ≤ gsSqQ R_snap (hi - 1) (by omega) := (bStar_props R_snap hsnap.hdet0 (hi - 1) (by omega)).2.1.le
        have hmul : (bD (gramMat R) (hi - 1) : ℚ) * gsSqQ R (hi - 1) (by omega) ≤
            (bD (gramMat R) (hi - 1) : ℚ) * (Cg * gsSqQ R_snap (hi - 1) (by omega)) := by
          calc (bD (gramMat R) (hi - 1) : ℚ) * gsSqQ R (hi - 1) (by omega)
              = (bD (gramMat R_snap) (hi - 1) : ℚ) * gsSqQ R_snap (hi - 1) (by omega) := hR_st
            _ ≤ (Cg * (bD (gramMat R) (hi - 1) : ℚ)) * gsSqQ R_snap (hi - 1) (by omega) :=
                mul_le_mul_of_nonneg_right hCg_bd hgs0_nn
            _ = (bD (gramMat R) (hi - 1) : ℚ) * (Cg * gsSqQ R_snap (hi - 1) (by omega)) := by ring
        exact le_of_mul_le_mul_left hmul hR_sm1_pos
      have hch := hchain_snap (hi - 1) t (by omega) ht
      rw [hgs_t]
      calc gsSqQ R r (by omega)
          ≤ alpha ^ (hi - 1 - r) * gsSqQ R (hi - 1) (by omega) := h1
        _ ≤ alpha ^ (hi - 1 - r) * (Cg * gsSqQ R_snap (hi - 1) (by omega)) := mul_le_mul_of_nonneg_left hgs_top (pow_nonneg ha0 _)
        _ ≤ alpha ^ (hi - 1 - r) * (Cg * (alpha ^ (t - (hi - 1)) * gsSqQ R_snap t ht)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hch hC0) (pow_nonneg ha0 _)
        _ = Cg * (alpha ^ (hi - 1 - r) * alpha ^ (t - (hi - 1))) * gsSqQ R_snap t ht := by ring
        _ = Cg * alpha ^ (t - r) * gsSqQ R_snap t ht := by rw [← pow_add, show hi - 1 - r + (t - (hi - 1)) = t - r by omega]

/-- Dimension-parametric arithmetic & bridge bundle for `GenFPDirectStep` and `GenFPSlideRun`.
Instantiated once for `dim-1024` in `FPSlideDualArith1024.lean`. -/
structure SDCtrlArith {k : Nat} (p : FPParams) (B0 : Fin k → Fin k → Int)
    (maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat) : Prop where
  hk2 : 2 ≤ k
  hLB_pos : 0 < FP_L_B
  hLB_le_W : FP_L_B ≤ FP_L_W
  hLB_lt : 8 * FP_L_B < 2048
  hLmu_lt : 8 * FP_L_MU < 2048
  hLW_lt : FP_L_W < 2 ^ 60
  hLW_pos : 0 < FP_L_W
  hMult_lt : 2 * DBKZ_K + 3 < 2048
  hConst_lt : 8 * (16 + 4 * DBKZ_K) < 8192
  hBuP_lt : BuP ≤ 125
  hPhiP_fit : (PhiP : Int) < 2 ^ (64 * FP_L_B - 1)
  hUD_lt : UinitD < 2 ^ 61
  hUD_Bu : UinitD < 2 ^ BuD
  hPhiD_fit : ((3 ^ BuD * UinitD * MinitD : Nat) : Int) < 2 ^ (64 * FP_L_B - 1)
  hd_swap_954 : 1000 * p.d_swap_num ≤ 954 * p.d_swap_den
  hd_swap_9501 : 10000 * p.d_swap_num ≤ 9501 * p.d_swap_den
  halpha_287_200 : p.alpha ≤ (287 / 200 : ℚ)
  hdet0 : (Matrix.of B0).det ≠ 0
  hD_err : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (lo hi : Nat) (Cg : ℚ), Cg ≤ p.C_gap →
    SameRowLat R B0 → (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha) →
    (∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k), gsSqQ R r (lt_of_lt_of_le hr hinv.hi) ≤ Cg * p.alpha ^ (t - r) * gsSqQ R t ht) →
    ∀ r (hr : r < hi),
      0 < D r ∧ 1000 * D r < (2 : Int) ^ (64 * FP_L_W - 1) ∧
      (9999999 / 10000000 : ℝ) * (gsSqQ R r (lt_of_lt_of_le hr hinv.hi) : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P ∧
      (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r (lt_of_lt_of_le hr hinv.hi) : ℝ)
  hprimal_enum : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (lo hi a q : Nat) (Cg : ℚ) (hCg : Cg ≤ p.C_gap)
    (hlo_a : lo ≤ a) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k)
    (hq2 : 2 ≤ q) (_hqK : q ≤ 148),
    SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
    (∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k), gsSqQ R r (by omega) ≤ Cg * p.alpha ^ (t - r) * gsSqQ R t ht) →
    (∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a) →
    (2 : Int) ^ 256 ≤ D a ∧
    D a < (2 : Int) ^ (64 * (FP_L_W - 1)) ∧
    1000 * fpRem0 (D a) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      (fpProjQForm R a q (by omega) y : ℝ) ≤ (gsSqQ R a (by omega) : ℝ) →
      (fpRho FP_P MU D a q y : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + (1 / 20000 : ℝ)) * (fpProjQForm R a q (by omega) y : ℝ))
  hprimal_euclid : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (bestX : Nat → Int) (lo hi a q : Nat) (Cg : ℚ) (hCg : Cg ≤ p.C_gap)
    (hlo_a : lo ≤ a) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k)
    (hq2 : 2 ≤ q) (_hqK : q ≤ 148),
    SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
    (∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k), gsSqQ R r (by omega) ≤ Cg * p.alpha ^ (t - r) * gsSqQ R t ht) →
    (∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a) →
    (∃ t < q, bestX t ≠ 0) →
    fpRho FP_P MU D a q bestX < fpRem0 (D a) →
    (∀ t < q, (bestX t).natAbs < 2 ^ BuP) ∧
    primalPhi k a q bestX (fromFinRow k R) ≤ PhiP ∧
    (∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ PhiP) ∧
    (1 - (1 / 20000 : ℝ)) * (fpProjQForm R a q (by omega) bestX : ℝ) ≤ (fpRho FP_P MU D a q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      (fpProjQForm R a q (by omega) y : ℝ) ≤ (gsSqQ R a (by omega) : ℝ) →
      (fpRho FP_P MU D a q y : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + (1 / 20000 : ℝ)) * (fpProjQForm R a q (by omega) y : ℝ))
  hpost_primal_lll : ∀ (R R' : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (lo hi a q : Nat) (Cg : ℚ), Cg ≤ p.C_gap →
    2 ≤ q → q ≤ FP_MAX_Q → lo ≤ a → a + q ≤ hi → hi ≤ k →
    SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
    (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
    (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
    SameRowBlockSpan a q R R' →
    (∀ r (hr : r < k), (r < a ∨ a + q ≤ r) → R' ⟨r, hr⟩ = R ⟨r, hr⟩) →
    (∀ t < q, rowMax k (fromFinRow k R') (a + t) ≤ PhiP) →
    (∀ r (hr : r < k), gsSqQ R' r hr ≤ p.M_sq_0) ∧
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ p.S1 ^ 2) ∧
    (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat R') < (p.d_swap_den : Int) ^ maxSwaps
  hdual_setup : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (lo hi a q : Nat) (Cg : ℚ) (hCg : Cg ≤ p.C_gap)
    (hlo_a : lo ≤ a) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k)
    (hq2 : 2 ≤ q) (_hqK : q ≤ FP_MAX_Q),
    SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
    (∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k), gsSqQ R r (by omega) ≤ Cg * p.alpha ^ (t - r) * gsSqQ R t ht) →
    (∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) →
    DualSetupArithOk MU D a q ∧
    (∀ j < q, 0 < fpDualDQ q D a j) ∧
    (∀ i j, i < q → j < i → |fpDualMUQ q MU a i j| < (2 : Int) ^ (FP_P + 95)) ∧
    (∀ r < q, ∀ z : Nat → Int,
      (∀ u, r < u → u < q → |(z u : ℝ) + (fpSj (muLoc 46 (fpDualMUQ q MU a) 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ 123) →
      ∀ u, r < u → u < q → (z u).natAbs ≤ 10200) ∧
    (∀ r < q, ∀ z : Nat → Int,
      (∀ u, r < u → u < q → |(z u : ℝ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ 123) →
      ∀ u, r < u → u < q → (z u).natAbs ≤ 10200) ∧
    1000 * fpRem0 (fpDualDQ q D a 0) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    1000 * fpDualDQ q D a 0 < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    blockMax k a q (fromFinRow k R) ≤ MinitD ∧
    (∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a q (by omega) (fun t => (z (q - 1 - t) : ℝ)) c ^ 2 ≤ 1 →
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + (1 / 20000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a q (by omega) (fun t => (z (q - 1 - t) : ℝ)) c ^ 2))
  hdual_euclid : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (bestX : Nat → Int) (lo hi a q : Nat) (Cg : ℚ) (hCg : Cg ≤ p.C_gap)
    (hlo_a : lo ≤ a) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k)
    (hq2 : 2 ≤ q) (_hqK : q ≤ FP_MAX_Q),
    SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
    (∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k), gsSqQ R r (by omega) ≤ Cg * p.alpha ^ (t - r) * gsSqQ R t ht) →
    (∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) →
    (∃ t < q, bestX t ≠ 0) →
    fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX < fpRem0 (fpDualDQ q D a 0) →
    (∀ t < q, (bestX t).natAbs ≤ UinitD) ∧
    (1 - (1 / 20000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
      ∑ c : Fin k, dualVecOfU R a q (by omega) (fun t => (bestX (q - 1 - t) : ℝ)) c ^ 2) ≤
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a q (by omega) (fun t => (z (q - 1 - t) : ℝ)) c ^ 2 ≤ 1 →
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + (1 / 20000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a q (by omega) (fun t => (z (q - 1 - t) : ℝ)) c ^ 2))
  hpost_dual_lll : ∀ (R R' : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (lo hi a q : Nat) (Cg : ℚ), Cg ≤ p.C_gap →
    2 ≤ q → q ≤ FP_MAX_Q → lo ≤ a → a + q ≤ hi → hi ≤ k →
    SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
    (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
    (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
    SameRowBlockSpan a q R R' →
    (∀ r (hr : r < k), (r < a ∨ a + q ≤ r) → R' ⟨r, hr⟩ = R ⟨r, hr⟩) →
    blockMax k a q (fromFinRow k R') ≤ 3 ^ BuD * UinitD * MinitD →
    (∀ r (hr : r < k), gsSqQ R' r hr ≤ p.M_sq_0) ∧
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ p.S1 ^ 2) ∧
    (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat R') < (p.d_swap_den : Int) ^ maxSwaps
  hlll_prof21 : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ 21 →
    (∀ j < q, 0 < gsRatio j) → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
    (∃ ch : RMChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapLLL21 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j)
  hlll_prof22 : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ 22 →
    (∀ j < q, 0 < gsRatio j) → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
    (∃ ch : RMChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapLLL22 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j)
  hlll_prof23 : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ 23 →
    (∀ j < q, 0 < gsRatio j) → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
    (∃ ch : RMChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapLLL23 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j)
  hfuel1 : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int),
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    ∀ m ≤ k, (954 : Int) ^ fuel1 * bD (gramMat R) m < (1000 : Int) ^ fuel1
  hfuel3 : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int),
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    ∀ b1 b2 b3, b1 ≤ k → b2 ≤ k → b3 ≤ k →
      (954 : Int) ^ fuel3 * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) < (1000 : Int) ^ fuel3

-- =====================================================================
-- 3. Cycle Budgets for `fp_direct_step` & `fp_direct_run`
-- =====================================================================

def cyDirectStepPrimal (k q maxSwaps BuP nodeCap : Nat) : Nat :=
  315 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) +
  (cyWrapLoc q + 20) + cyEn128Chernoff q (fpNodeUB nodeCap) + cyEuclidPrimal128 k q BuP + cyFPLLL k (2 * maxSwaps + k)

def cyDirectStepDual (k q maxSwaps BuD nodeCap : Nat) : Nat :=
  355 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) +
  cyDualSetup q + (cyWrapLoc q + 20) + cyEn128Chernoff q (fpNodeUB nodeCap) + cyEuclidDual k q BuD + cyFPLLL k (2 * maxSwaps + k)

def cyDirectStep (k q maxSwaps BuP BuD nodeCap : Nat) : Nat :=
  max (cyDirectStepPrimal k q maxSwaps BuP nodeCap) (cyDirectStepDual k q maxSwaps BuD nodeCap)

def cyDirectRun (k q maxSwaps BuP BuD fuel1 nodeCap rep : Nat) : Nat :=
  if rep = 0 then
    60 + (40 + cyDirectStep k q maxSwaps BuP BuD nodeCap)
  else
    60 + (fuel1 + 1) * (40 + cyDirectStep k q maxSwaps BuP BuD nodeCap)

-- =====================================================================
-- 4. Pure-Math Helpers for `fp_direct_step` (`DirtyTrack`, `gsRatio` Perturbation)
-- =====================================================================

private theorem dirtyTrack_weaken_sp {regions : MemoryRegions} {k inL outL num den sp1 sp2 : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries}
    {B0 B : Fin k → Fin k → Int} {s0 s : State}
    (hle : sp1 ≤ sp2) (hdt : DirtyTrack dlay num den sp2 frs B0 B s0 s) :
    DirtyTrack dlay num den sp1 frs B0 B s0 s :=
  fun slot hsl => hdt slot (lt_of_lt_of_le hsl hle)

private theorem dirtyTrack_mono_ratio {regions : MemoryRegions} {k inL outL n1 d1 n2 d2 sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries}
    {B0 B : Fin k → Fin k → Int} {s0 s : State}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hrat : d2 * n1 ≤ n2 * d1) (hdt : DirtyTrack dlay n1 d1 sp frs B0 B s0 s) :
    DirtyTrack dlay n2 d2 sp frs B0 B s0 s := fun slot hsl => by
  obtain ⟨h1, h0⟩ := hdt slot hsl
  refine ⟨h1, fun hz => ?_⟩
  rcases h0 hz with h | ⟨hdirty, r, hr, hbd, hdrop⟩
  · exact Or.inl h
  · refine Or.inr ⟨hdirty, r, hr, hbd, ?_⟩
    have hpos0 : 0 < bD (gramMat B0) r := bD_gram_pos B0 hdet0 hr
    have hd1I : (0 : Int) < d1 := by exact_mod_cast hd1
    have hd2I : (0 : Int) < d2 := by exact_mod_cast hd2
    have h1I : (d2 : Int) * (d1 : Int) * bD (gramMat B) r < (d2 : Int) * (n1 : Int) * bD (gramMat B0) r := by
      have := mul_lt_mul_of_pos_left hdrop hd2I; linarith
    have h2I : (d2 : Int) * (n1 : Int) * bD (gramMat B0) r ≤ (n2 : Int) * (d1 : Int) * bD (gramMat B0) r := by
      have hrI : (d2 : Int) * (n1 : Int) ≤ (n2 : Int) * (d1 : Int) := by exact_mod_cast hrat
      exact mul_le_mul_of_nonneg_right hrI hpos0.le
    have h3I : (d1 : Int) * ((d2 : Int) * bD (gramMat B) r) < (d1 : Int) * ((n2 : Int) * bD (gramMat B0) r) := by linarith
    exact lt_of_mul_lt_mul_left h3I hd1I.le

private theorem spanOrDropB_mono_ratio {k n1 d1 n2 d2 m : Nat} {B0 B : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hm : m ≤ k) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hrat : d2 * n1 ≤ n2 * d1) (hs : SpanOrDropB n1 d1 B0 B m hm) :
    SpanOrDropB n2 d2 B0 B m hm := by
  rcases hs with h | hdrop
  · exact Or.inl h
  · right
    have hpos0 : 0 < bD (gramMat B0) m := bD_gram_pos B0 hdet0 hm
    have hd1I : (0 : Int) < d1 := by exact_mod_cast hd1
    have hd2I : (0 : Int) < d2 := by exact_mod_cast hd2
    have h1I : (d2 : Int) * (d1 : Int) * bD (gramMat B) m < (d2 : Int) * (n1 : Int) * bD (gramMat B0) m := by
      have := mul_lt_mul_of_pos_left hdrop hd2I; linarith
    have h2I : (d2 : Int) * (n1 : Int) * bD (gramMat B0) m ≤ (n2 : Int) * (d1 : Int) * bD (gramMat B0) m := by
      have hrI : (d2 : Int) * (n1 : Int) ≤ (n2 : Int) * (d1 : Int) := by exact_mod_cast hrat
      exact mul_le_mul_of_nonneg_right hrI hpos0.le
    have h3I : (d1 : Int) * ((d2 : Int) * bD (gramMat B) m) < (d1 : Int) * ((n2 : Int) * bD (gramMat B0) m) := by linarith
    exact lt_of_mul_lt_mul_left h3I hd1I.le

/-- Combined `DirtyTrack` for `euclid` (`SameRowBlockSpan a q B B1`, strict `< dropNum/1000` drop at `tgt`)
+ `call_mark_dirty(tgt)` + `fplll_run`, under `StackDisjoint mode a stop sp_chk frs`! -/
private theorem dirtyTrack_euclid_mark_fplll {regions : MemoryRegions} {k inL outL sp sp_chk mode a stop dropNum : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {p : FPParams} {frs : Fin 5 → SDBoundaries}
    {B B1 Bf : Fin k → Fin k → Int} {s s_md sf : State}
    (hsp_le : sp_chk ≤ sp) (hdetB : (Matrix.of B).det ≠ 0) (hdetB1 : (Matrix.of B1).det ≠ 0)
    (haq : a + (stop - a) ≤ k) (hq2 : 2 ≤ stop - a)
    (hd_drop : 1000 * p.d_swap_num ≤ dropNum * p.d_swap_den)
    (hdisj : StackDisjoint mode a stop sp_chk frs)
    (hblk : SameRowBlockSpan a (stop - a) B B1)
    (hdrop_tgt : (1000 : Int) * bD (gramMat B1) (if mode = 0 then a + 1 else stop - 1) <
        (dropNum : Int) * bD (gramMat B) (if mode = 0 then a + 1 else stop - 1))
    (hmd : ∀ slot : Fin 5, slot.val < sp →
      let fr := frs slot
      let tgt := if mode = 0 then a + 1 else stop - 1
      (IsFrameBd fr tgt → rdW s_md (dlay.frameDirty slot.val) = BitVec.ofNat 64 1) ∧
      (¬ IsFrameBd fr tgt → rdW s_md (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val)))
    (hdt_lll : DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B1 Bf s_md sf)
    (hbD_lll : ∀ m ≤ k, bD (gramMat Bf) m ≤ bD (gramMat B1) m) :
    DirtyTrack dlay dropNum 1000 sp_chk frs B Bf s sf := by
  let tgt := if mode = 0 then a + 1 else stop - 1
  have htgt_le : tgt ≤ k := by dsimp [tgt]; split_ifs <;> omega
  have htgt_in : a < tgt ∧ tgt < stop := by dsimp [tgt]; split_ifs <;> omega
  have hdt_lll' : DirtyTrack dlay dropNum 1000 sp_chk frs B1 Bf s_md sf :=
    dirtyTrack_weaken_sp hsp_le (dirtyTrack_mono_ratio hdetB1 p.hd_swap_den_pos (by decide) hd_drop hdt_lll)
  have hdt_euc : DirtyTrack dlay dropNum 1000 sp_chk frs B B1 s s_md := fun slot hsl => by
    have hd_fr := (hdisj slot hsl).1
    have hmd_s := hmd slot (lt_of_lt_of_le hsl hsp_le)
    let fr := frs slot
    by_cases hhit : IsFrameBd fr tgt
    · have h1 := hmd_s.1 hhit
      refine ⟨fun _ => h1, fun _ => Or.inr ⟨h1, tgt, htgt_le, hhit, hdrop_tgt⟩⟩
    · have hpres := hmd_s.2 hhit
      refine ⟨fun h1 => hpres.trans h1, fun h0 => Or.inl ⟨hpres.trans h0, fun r hr hbd => ?_⟩⟩
      have houter : r ≤ a ∨ stop ≤ r := by
        rcases hbd with rfl | rfl | rfl | ⟨hcut2047, hblt, hrlt⟩
        · rcases hd_fr.1 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd (Or.inl h.symm) hhit
        · rcases hd_fr.2.1 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd (Or.inr (Or.inl h.symm)) hhit
        · rcases hd_fr.2.2 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd (Or.inr (Or.inr (Or.inl h.symm))) hhit
        · have hnot_in : ¬ ((frs slot).base < tgt ∧ tgt < (frs slot).stop) := fun h => hhit (Or.inr (Or.inr (Or.inr ⟨hcut2047, h.1, h.2⟩)))
          have ha_lt : a < tgt := htgt_in.1
          have hlt_s : tgt < stop := htgt_in.2
          rcases hd_fr.1 with hb1 | hb2 | hb3
          · rcases hd_fr.2.2 with hs1 | hs2 | hs3
            · exact Or.inl (by omega)
            · exact absurd ⟨lt_of_le_of_lt hb1 ha_lt, lt_of_lt_of_le hlt_s hs2⟩ hnot_in
            · exact absurd (Or.inr (Or.inr (Or.inl hs3.symm))) hhit
          · exact Or.inr (by omega)
          · exact absurd (Or.inl hb3.symm) hhit
      have hsp := hblk.2 r hr (by rcases houter with h | h; exact Or.inl h; exact Or.inr (by omega))
      exact ⟨bD_eq_of_prefixSpanEqB_fp hdetB hr hsp, hsp⟩
  -- Compose `hdt_euc` and `hdt_lll'` directly!
  intro slot hsl
  obtain ⟨h1e, h0e⟩ := hdt_euc slot hsl
  obtain ⟨h1l, h0l⟩ := hdt_lll' slot hsl
  refine ⟨fun h1 => h1l (h1e h1), fun h0 => ?_⟩
  rcases h0e h0 with ⟨hz_m, hsp_m⟩ | ⟨h1_m, r, hr, hbd, hdrop_m⟩
  · rcases h0l hz_m with ⟨hz_f, hsp_f⟩ | ⟨h1_f, r, hr, hbd, hdrop_f⟩
    · refine Or.inl ⟨hz_f, fun r hr hbd => ?_⟩
      exact ⟨(hsp_f r hr hbd).1.trans (hsp_m r hr hbd).1, (hsp_m r hr hbd).2.trans (hsp_f r hr hbd).2⟩
    · refine Or.inr ⟨h1_f, r, hr, hbd, ?_⟩
      rwa [(hsp_m r hr hbd).1] at hdrop_f
  · refine Or.inr ⟨h1l h1_m, r, hr, hbd, ?_⟩
    have hle := hbD_lll r hr
    have hmul : (1000 : Int) * bD (gramMat Bf) r ≤ (1000 : Int) * bD (gramMat B1) r := by linarith
    exact lt_of_le_of_lt (by simpa using hmul) hdrop_m

private theorem gsSqQ_le_fpProjQForm_of_primal_euclid' {k a q : Nat} {R R' : Fin k → Fin k → ℤ}
    {bestX : Nat → ℤ} {g : ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (hq1 : 1 ≤ q) (haq : a + q ≤ k) (hgnz : g ≠ 0)
    (hblk : SameRowBlockSpan a q R R')
    (hsum : ∀ c (hc : c < k), g * R' ⟨a, by omega⟩ ⟨c, hc⟩ =
        ∑ t ∈ Finset.range q, if ht : t < q then bestX t * R ⟨a + t, by omega⟩ ⟨c, hc⟩ else 0) :
    gsSqQ R' a (by omega) ≤ fpProjQForm R a q haq bestX := by
  have hspA : PrefixSpanEqB R R' a (by omega) := hblk.2 a (by omega) (Or.inl le_rfl)
  -- Project `g * R'[a] = ∑ bestX[t] * R[a+t]` orthogonally onto `(span R[0..a-1])^⊥`
  have hproj_eq : ∀ c : Fin k,
      (g : ℚ) * bStar R' a (by omega) c =
        ∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) *
          (bStar R (a + t) (by omega) c +
            ∑ l ∈ Finset.Ico a (a + t),
              if hl : l < k then gsMuQ R (a + t) l (by omega) hl * bStar R l hl c else 0) else 0 := by
    let v : Fin k → ℚ := fun c => (g : ℚ) * bStar R' a (by omega) c
    let w : Fin k → ℚ := fun c =>
      ∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) *
        (bStar R (a + t) (by omega) c +
          ∑ l ∈ Finset.Ico a (a + t),
            if hl : l < k then gsMuQ R (a + t) l (by omega) hl * bStar R l hl c else 0) else 0
    have hdiff_in : ∃ coef : Fin a → ℚ, ∀ c : Fin k, v c - w c = ∑ j : Fin a, coef j * (R ⟨j.val, by omega⟩ c : ℚ) := by
      have hbR' : ∀ j : Fin a, ∃ coef : Fin (j.val + 1) → ℚ, ∀ c : Fin k,
          bStar R' j.val (by omega) c = ∑ t : Fin (j.val + 1), coef t * (R' ⟨t.val, by omega⟩ c : ℚ) :=
        fun j => bStar_in_span_rows R' j.val (by omega)
      have hR'_in_R : ∀ i : Fin a, ∃ coef : Fin a → ℤ, ∀ c : Fin k,
          R' ⟨i.val, by omega⟩ c = ∑ j : Fin a, coef j * R ⟨j.val, by omega⟩ c := fun i =>
        (hspA (R' ⟨i.val, by omega⟩)).mpr ⟨fun t => if t = i then 1 else 0, fun c => by simp⟩
      have hbR_in : ∀ l : Fin a, ∃ coef : Fin a → ℚ, ∀ c : Fin k,
          bStar R l.val (by omega) c = ∑ j : Fin a, coef j * (R ⟨j.val, by omega⟩ c : ℚ) := fun l => by
        obtain ⟨co, hco⟩ := bStar_in_span_rows R l.val (by omega)
        refine ⟨fun j => if hj : j.val ≤ l.val then co ⟨j.val, by omega⟩ else 0, fun c => ?_⟩
        rw [hco c]
        have hsub : (∑ j : Fin a, (if hj : j.val ≤ l.val then co ⟨j.val, by omega⟩ else 0) * (R ⟨j.val, by omega⟩ c : ℚ)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin a => j.val ≤ l.val),
              if hj : j.val ≤ l.val then co ⟨j.val, by omega⟩ * (R ⟨j.val, by omega⟩ c : ℚ) else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          · refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          · intro j _ hnot; have : ¬(j.val ≤ l.val) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); simp [this]
        rw [hsub]
        refine Finset.sum_bij (fun t _ => (⟨t.val, by omega⟩ : Fin a)) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
        · intro j hj; exact ⟨⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro t _; simp [show t.val ≤ l.val by omega]
      -- Compute `v c - w c` by subtracting `g * R' a c = ∑ bestX t * R (a + t) c`
      have hvw : ∀ c : Fin k, v c - w c =
          (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * ∑ l : Fin a, gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c else 0) -
          (g : ℚ) * ∑ l : Fin a, gsMuQ R' a l.val (by omega) (by omega) * bStar R' l.val (by omega) c := fun c => by
        have hgR' : (g : ℚ) * (R' ⟨a, by omega⟩ c : ℚ) =
            ∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0 := by
          have h1 := congrArg (Int.cast (R := ℚ)) (hsum c.val c.isLt)
          simpa only [Fin.eta, Int.cast_mul, Int.cast_sum, apply_dite Int.cast, Int.cast_zero] using h1
        have hv : v c = (g : ℚ) * (R' ⟨a, by omega⟩ c : ℚ) -
            (g : ℚ) * ∑ l : Fin a, gsMuQ R' a l.val (by omega) (by omega) * bStar R' l.val (by omega) c := by
          have hrow := row_eq_bStar_sum R' (by omega : a < k) c
          have hmul := congrArg (fun x : ℚ => (g : ℚ) * x) hrow
          dsimp only [v]; linarith
        have hw : w c = (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0) -
            ∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * ∑ l : Fin a, gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c else 0 := by
          rw [← Finset.sum_sub_distrib]; dsimp only [w]
          refine Finset.sum_congr rfl fun t ht => ?_
          have htq := Finset.mem_range.mp ht
          simp only [htq, dite_true]
          have hrow := row_eq_bStar_sum R (by omega : a + t < k) c
          have hsplit : ∑ l : Fin (a + t), gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c =
              (∑ l : Fin a, gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c) +
              (∑ l ∈ Finset.Ico a (a + t), if hl : l < k then gsMuQ R (a + t) l (by omega) hl * bStar R l hl c else 0) := by
            have htoS : ∀ (m : Nat) (hm : m ≤ a + t),
                (∑ l : Fin m, gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c) =
                ∑ l ∈ Finset.range m, if hl : l < k then gsMuQ R (a + t) l (by omega) hl * bStar R l hl c else 0 := fun m hm => by
              rw [← Fin.sum_univ_eq_sum_range]
              exact Finset.sum_congr rfl fun l _ => by simp [show l.val < k by omega]
            rw [htoS (a + t) le_rfl, htoS a (by omega), Finset.sum_range_add]
            congr 1
            refine Finset.sum_bij (fun x _ => a + x) ?_ ?_ ?_ ?_
            · intro x hx; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩
            · intro x1 _ x2 _ h; omega
            · intro l hl; exact ⟨l - a, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hl; omega), by have := Finset.mem_Ico.mp hl; omega⟩
            · intro x hx; have := Finset.mem_range.mp hx; simp only [show a + x < k by omega, dite_true]
          have hmul := congrArg (fun x : ℚ => (bestX t : ℚ) * x) (by linarith :
            (R ⟨a + t, by omega⟩ c : ℚ) = bStar R (a + t) (by omega) c +
              (∑ l : Fin a, gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c) +
              (∑ l ∈ Finset.Ico a (a + t), if hl : l < k then gsMuQ R (a + t) l (by omega) hl * bStar R l hl c else 0))
          linarith
        linarith
      choose CR hCR using hbR_in
      choose CR' hCR' using hbR'
      choose CM hCM using hR'_in_R
      refine ⟨fun j =>
        (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * ∑ l : Fin a, gsMuQ R (a + t) l.val (by omega) (by omega) * CR l j else 0) -
        (g : ℚ) * ∑ l : Fin a, gsMuQ R' a l.val (by omega) (by omega) *
          ∑ s : Fin (l.val + 1), CR' l s * (CM ⟨s.val, by omega⟩ j : ℚ), fun c => ?_⟩
      rw [hvw c]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htq := Finset.mem_range.mp ht
        simp only [htq, dite_true]
        rw [Finset.mul_sum]; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hCR l c, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      · simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hCR' l c, Finset.mul_sum]
        simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hcm : (R' ⟨s.val, by omega⟩ c : ℚ) = ∑ j : Fin a, (CM ⟨s.val, by omega⟩ j : ℚ) * (R ⟨j.val, by omega⟩ c : ℚ) := by
          have := congrArg (Int.cast (R := ℚ)) (hCM ⟨s.val, by omega⟩ c); simpa using this
        rw [hcm, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hdiff_orth : ∀ j : Fin a, gsDot (fun c => v c - w c) (fun c => (R ⟨j.val, by omega⟩ c : ℚ)) = 0 := fun j => by
      have hv_orth : gsDot v (fun c => (R ⟨j.val, by omega⟩ c : ℚ)) = 0 := by
        have hmem : memPrefixSpanB R a (by omega) (R ⟨j.val, by omega⟩) :=
          ⟨fun t => if t = j then 1 else 0, fun c => by simp⟩
        obtain ⟨co, hco⟩ := (hspA (R ⟨j.val, by omega⟩)).mp hmem
        unfold gsDot; dsimp only [v]
        have h1 : ∀ c : Fin k, (g : ℚ) * bStar R' a (by omega) c * (R ⟨j.val, by omega⟩ c : ℚ) =
            ∑ t : Fin a, (g : ℚ) * (co t : ℚ) * (bStar R' a (by omega) c * (R' ⟨t.val, by omega⟩ c : ℚ)) := fun c => by
          have hc := congrArg (Int.cast (R := ℚ)) (hco c); simp only [Int.cast_sum, Int.cast_mul] at hc
          rw [hc, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [← Finset.mul_sum]
        have hdot0 : ∑ c : Fin k, bStar R' a (by omega) c * (R' ⟨t.val, by omega⟩ c : ℚ) = 0 := by
          have hrow : ∀ c : Fin k, (R' ⟨t.val, by omega⟩ c : ℚ) =
              bStar R' t.val (by omega) c + ∑ l : Fin t.val, gsMuQ R' t.val l.val (by omega) (by omega) * bStar R' l.val (by omega) c :=
            fun c => row_eq_bStar_sum R' (by omega) c
          simp_rw [hrow, mul_add, Finset.sum_add_distrib]
          have h01 : ∑ c : Fin k, bStar R' a (by omega) c * bStar R' t.val (by omega) c = 0 :=
            (bStar_props R' hdet' a (by omega)).1 t.val t.isLt
          have h02 : ∑ c : Fin k, bStar R' a (by omega) c *
              ∑ l : Fin t.val, gsMuQ R' t.val l.val (by omega) (by omega) * bStar R' l.val (by omega) c = 0 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun l _ => ?_
            have hfac : ∑ c : Fin k, bStar R' a (by omega) c * (gsMuQ R' t.val l.val (by omega) (by omega) * bStar R' l.val (by omega) c) =
                gsMuQ R' t.val l.val (by omega) (by omega) * gsDot (bStar R' a (by omega)) (bStar R' l.val (by omega)) := by
              unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
            rw [hfac, (bStar_props R' hdet' a (by omega)).1 l.val (by omega), mul_zero]
          rw [h01, h02, add_zero]
        rw [hdot0, mul_zero]
      have hw_orth : gsDot w (fun c => (R ⟨j.val, by omega⟩ c : ℚ)) = 0 := by
        have hrow : ∀ c : Fin k, (R ⟨j.val, by omega⟩ c : ℚ) =
            bStar R j.val (by omega) c + ∑ l : Fin j.val, gsMuQ R j.val l.val (by omega) (by omega) * bStar R l.val (by omega) c :=
          fun c => row_eq_bStar_sum R (by omega) c
        have hdot_ge : ∀ m (hm : m < k), a ≤ m → gsDot (bStar R m hm) (fun c => (R ⟨j.val, by omega⟩ c : ℚ)) = 0 := fun m hm ham => by
          unfold gsDot; simp_rw [hrow, mul_add, Finset.sum_add_distrib]
          have h01 : ∑ c : Fin k, bStar R m hm c * bStar R j.val (by omega) c = 0 :=
            (bStar_props R hdet m hm).1 j.val (by omega)
          have h02 : ∑ c : Fin k, bStar R m hm c *
              ∑ l : Fin j.val, gsMuQ R j.val l.val (by omega) (by omega) * bStar R l.val (by omega) c = 0 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun l _ => ?_
            have hfac : ∑ c : Fin k, bStar R m hm c * (gsMuQ R j.val l.val (by omega) (by omega) * bStar R l.val (by omega) c) =
                gsMuQ R j.val l.val (by omega) (by omega) * gsDot (bStar R m hm) (bStar R l.val (by omega)) := by
              unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
            rw [hfac, (bStar_props R hdet m hm).1 l.val (by omega), mul_zero]
          rw [h01, h02, add_zero]
        unfold gsDot; dsimp only [w]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t ht => ?_
        have htq := Finset.mem_range.mp ht
        simp only [htq, dite_true]
        simp_rw [mul_assoc, ← Finset.mul_sum]; rw [mul_eq_zero]; right
        simp_rw [add_mul, Finset.sum_add_distrib]
        have h1 := hdot_ge (a + t) (by omega) (by omega)
        have h2 : ∑ c : Fin k, (∑ l ∈ Finset.Ico a (a + t),
            if hl : l < k then gsMuQ R (a + t) l (by omega) hl * bStar R l hl c else 0) * (R ⟨j.val, by omega⟩ c : ℚ) = 0 := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun l hl => ?_
          have hl1 := (Finset.mem_Ico.mp hl).1; have hl2 := (Finset.mem_Ico.mp hl).2
          have hlk : l < k := by omega
          simp only [hlk, dite_true, mul_assoc, ← Finset.mul_sum]
          have hd := hdot_ge l hlk hl1; unfold gsDot at hd; rw [hd, mul_zero]
        unfold gsDot at h1; rw [h1, h2, add_zero]
      unfold gsDot at hv_orth hw_orth ⊢
      simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
    obtain ⟨coef, hcoef⟩ := hdiff_in
    have hnorm0 : gsDot (fun c => v c - w c) (fun c => v c - w c) = 0 := by
      unfold gsDot
      have h1 : ∀ c : Fin k, (v c - w c) * (v c - w c) =
          ∑ j : Fin a, coef j * ((v c - w c) * (R ⟨j.val, by omega⟩ c : ℚ)) := fun c => by
        rw [hcoef c, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum]; unfold gsDot at hdiff_orth; rw [hdiff_orth j, mul_zero]
    intro c
    have hsq0 : (v c - w c) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun col : Fin k => (v col - w col) ^ 2)
        (fun col _ => sq_nonneg _) (Finset.mem_univ c)
      have hsum0 : ∑ col : Fin k, (v col - w col) ^ 2 = 0 := by
        simpa only [gsDot, sq] using hnorm0
      nlinarith [sq_nonneg (v c - w c)]
    have : v c - w c = 0 := sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp this
  -- Compute `gsDot` of both sides: `g^2 * gsSqQ R' a = fpProjQForm R a q bestX`!
  have hnorm_eq : (g : ℚ) ^ 2 * gsSqQ R' a (by omega) = fpProjQForm R a q haq bestX := by
    have hL : gsDot (fun c => (g : ℚ) * bStar R' a (by omega) c) (fun c => (g : ℚ) * bStar R' a (by omega) c) =
        (g : ℚ) ^ 2 * gsSqQ R' a (by omega) := by
      unfold gsSqQ gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    have hR : gsDot (fun c => (g : ℚ) * bStar R' a (by omega) c) (fun c => (g : ℚ) * bStar R' a (by omega) c) =
        fpProjQForm R a q haq bestX := by
      have hrew : ∀ c : Fin k, (g : ℚ) * bStar R' a (by omega) c =
          ∑ r ∈ Finset.range q,
            if hr : r < q then
              ((bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
                if ht : t < q then (bestX t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) *
              bStar R (a + r) (by omega) c
            else 0 := fun c => by
        rw [hproj_eq c]
        have hsplit_lhs : (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) *
              (bStar R (a + t) (by omega) c +
                ∑ l ∈ Finset.Ico a (a + t),
                  if hl : l < k then gsMuQ R (a + t) l (by omega) hl * bStar R l hl c else 0) else 0) =
            (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * bStar R (a + t) (by omega) c else 0) +
            (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * ∑ l ∈ Finset.Ico a (a + t),
              if hl : l < k then gsMuQ R (a + t) l (by omega) hl * bStar R l hl c else 0 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht => by
            have htq := Finset.mem_range.mp ht; simp only [htq, dite_true]; ring
        have hsplit_rhs : (∑ r ∈ Finset.range q,
              if hr : r < q then
                ((bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
                  if ht : t < q then (bestX t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) *
                bStar R (a + r) (by omega) c
              else 0) =
            (∑ r ∈ Finset.range q, if hr : r < q then (bestX r : ℚ) * bStar R (a + r) (by omega) c else 0) +
            (∑ r ∈ Finset.range q, if hr : r < q then (∑ t ∈ Finset.Ico (r + 1) q,
              if ht : t < q then (bestX t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) * bStar R (a + r) (by omega) c else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr => by
            have hrq := Finset.mem_range.mp hr; simp only [hrq, dite_true]; ring
        rw [hsplit_lhs, hsplit_rhs]; congr 1
        have h1 : (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * ∑ l ∈ Finset.Ico a (a + t),
              if hl : l < k then gsMuQ R (a + t) l (by omega) hl * bStar R l hl c else 0 else 0) =
          ∑ t ∈ Finset.range q, ∑ r ∈ Finset.range q,
            if r < t then if ht : t < q then if hr : r < q then
              (bestX t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0 else 0 else 0 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have htq := Finset.mem_range.mp ht
          simp only [htq, dite_true]
          rw [Finset.mul_sum]
          rw [← Finset.sum_subset (s₁ := Finset.range t) (Finset.range_mono (by omega))]
          · refine Finset.sum_bij (fun l _ => l - a) ?_ ?_ ?_ ?_
            · intro l hl; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hl; omega)
            · intro l1 hl1 l2 hl2 h; have := Finset.mem_Ico.mp hl1; have := Finset.mem_Ico.mp hl2; omega
            · intro r hr; exact ⟨a + r, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩
            · intro l hl
              have hl1 := (Finset.mem_Ico.mp hl).1; have hl2 := (Finset.mem_Ico.mp hl).2
              simp only [show l < k by omega, show l - a < t by omega, show l - a < q by omega, dite_true, ↓reduceIte]
              have heq : a + (l - a) = l := by omega
              have hmu : gsMuQ R (a + t) l (by omega) (by omega) = gsMuQ R (a + t) (a + (l - a)) (by omega) (by omega) := by
                congr 1; exact heq.symm
              have hbs : bStar R l (by omega) c = bStar R (a + (l - a)) (by omega) c := by
                congr 1; exact heq.symm
              rw [hmu, hbs]; ring
          · intro r hr hnot
            have hrt : ¬(r < t) := fun h => hnot (Finset.mem_range.mpr h)
            simp [hrt]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrq := Finset.mem_range.mp hr
        simp only [hrq, dite_true, Finset.sum_mul]
        rw [← Finset.sum_subset (s₁ := Finset.Ico (r + 1) q) (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)]
        · refine Finset.sum_congr rfl fun t ht => by
            have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
            simp only [ht2, show r < t by omega, dite_true, ↓reduceIte]
        · intro t ht hnot
          have htq := Finset.mem_range.mp ht
          have hle : ¬(r < t) := fun h => hnot (Finset.mem_Ico.mpr ⟨by omega, htq⟩)
          simp [hle]
      unfold gsDot fpProjQForm; simp_rw [hrew, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrq := Finset.mem_range.mp hr
      rw [Finset.sum_comm, Finset.sum_eq_single r]
      · simp only [hrq, dite_true]
        let α := (bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (bestX t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0
        have hfac : ∑ c : Fin k, α * bStar R (a + r) (by omega) c * (α * bStar R (a + r) (by omega) c) =
            gsSqQ R (a + r) (by omega) * α ^ 2 := by
          unfold gsSqQ gsDot; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
        exact hfac
      · intro s hs hne
        have hsq := Finset.mem_range.mp hs
        simp only [hrq, hsq, dite_true]
        let α := (bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (bestX t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0
        let β := (bestX s : ℚ) + ∑ t ∈ Finset.Ico (s + 1) q,
            if ht : t < q then (bestX t : ℚ) * gsMuQ R (a + t) (a + s) (by omega) (by omega) else 0
        have hfac : ∑ c : Fin k, α * bStar R (a + r) (by omega) c * (β * bStar R (a + s) (by omega) c) =
            α * β * gsDot (bStar R (a + r) (by omega)) (bStar R (a + s) (by omega)) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hfac]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [(bStar_props R hdet (a + r) (by omega)).1 (a + s) (by omega), mul_zero]
        · rw [gsDot_comm, (bStar_props R hdet (a + s) (by omega)).1 (a + r) (by omega), mul_zero]
      · intro h; exact absurd hr h
    linarith
  have hg2 : (1 : ℚ) ≤ (g : ℚ) ^ 2 := by
    have hI : (1 : ℤ) ≤ g * g := by rcases lt_or_gt_of_ne hgnz with h | h <;> nlinarith
    have hQ : (1 : ℚ) ≤ (g : ℚ) * (g : ℚ) := by exact_mod_cast hI
    linarith [sq (g : ℚ)]
  have hpos := (bStar_props R' hdet' a (by omega)).2.1.le
  nlinarith

-- =====================================================================
-- 5. Return Tails (`lbl_dstep_ret1` = 3077, `lbl_dstep_ret0` = 3081)
-- =====================================================================

private theorem step_nop_ex {regions : MemoryRegions} {idx : Nat} {s : State}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12)))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have h := step_pure (regions := regions) (s := s) (idx := idx) (instr := .ADDI .x0 .x0 (0 : BitVec 12))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
  have heq : execInstrBr s (.ADDI .x0 .x0 (0 : BitVec 12)) =
      (s.setReg .x0 (s.getReg .x0 + signExtend12 (0 : BitVec 12))).setPC (s.pc + 4) := rfl
  refine ⟨execInstrBr s (.ADDI .x0 .x0 (0 : BitVec 12)), by simpa only [instructionCycles] using h, ?_, ?_, ?_⟩
  · rw [heq, pc_setPC, hpc, pc_add4]
  · rw [heq, mem_setPC, mem_setReg]
  · intro r; rw [heq, getReg_setPC]; rfl

/-- Runtime threshold selector predicate (`lbl_thresh`, indices `3523..3531`):
- `kap = 992` when `sp = 0` (direct top-level Stage A / main call) OR `sp = 1` with `frame[0].b1 < q`
  (top-level Slide-Dual Final call, where `q = stop - a > b1`);
- `kap = 953` when `2 ≤ sp` (any nested Slide-Dual call) OR `sp = 1` with `q ≤ frame[0].b1`
  (top-level Slide-Dual P3 or L0 child call). -/
def SDThresh {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (sp q kap : Nat) (s : State) : Prop :=
  (kap = 999 ∧ (sp = 0 ∨ (sp = 1 ∧ ∃ b1, b1 < q ∧ rdW s (dlay.db + 288) = BitVec.ofNat 64 b1))) ∨
  (kap = 953 ∧ (2 ≤ sp ∨ (sp = 1 ∧ ∃ b1, q ≤ b1 ∧ b1 < 2 ^ 63 ∧ rdW s (dlay.db + 288) = BitVec.ofNat 64 b1)))

theorem SDThresh.cases {regions : MemoryRegions} {k inL outL sp q kap : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {s : State}
    (h : SDThresh dlay sp q kap s) : kap = 999 ∨ kap = 953 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem SDThresh.of_rdW_eq {regions : MemoryRegions} {k inL outL sp q kap : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {s1 s2 : State}
    (h : SDThresh dlay sp q kap s1)
    (heq : rdW s2 (dlay.db + 288) = rdW s1 (dlay.db + 288)) :
    SDThresh dlay sp q kap s2 := by
  rcases h with ⟨rfl, h0 | ⟨rfl, b1, hlt, hb1⟩⟩ | ⟨rfl, h2 | ⟨rfl, b1, hge, h63, hb1⟩⟩
  · exact Or.inl ⟨rfl, Or.inl h0⟩
  · exact Or.inl ⟨rfl, Or.inr ⟨rfl, b1, hlt, heq.trans hb1⟩⟩
  · exact Or.inr ⟨rfl, Or.inl h2⟩
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, b1, hge, h63, heq.trans hb1⟩⟩

private theorem not_directStepMod_db288 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) :
    ¬ DirectStepMod dlay (dlay.db + 288) :=
  not_directStepMod_ctrl dlay (by omega) (by omega) (by unfold InRange; omega)
    (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)

private theorem not_directRunMod_db288 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) :
    ¬ DirectRunMod dlay (dlay.db + 288) := by
  intro h; rcases h with h | h | h
  · exact not_directStepMod_db288 dlay h
  · omega
  · omega

private theorem step_thresh_ex {regions : MemoryRegions} {k inL outL idx sp q kap : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {frs : Fin 5 → SDBoundaries} {s : State} {off : BitVec 21}
    (hidx : idx + 4 < 2 ^ 40) (hq_lt63 : q < 2 ^ 63)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.JAL .x1 off)))
    (hoff : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend21 off = BitVec.ofNat 64 (4096 + 4 * 3523))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 dlay.db)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 q)
    (hstk : HasSDStack dlay sp frs s)
    (hkap : SDThresh dlay sp q kap s) :
    ∃ sf : State, GuardedRunsLe regions s sf 13 13 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 4)) ∧
      sf.mem = s.mem ∧
      sf.getReg .x12 = BitVec.ofNat 64 kap ∧
      (∀ r, r ≠ .x1 → r ≠ .x5 → r ≠ .x7 → r ≠ .x12 → sf.getReg r = s.getReg r) := by
  have hdb24r := dlay.dbHdr_ok.toRead.word (show 24 < 62 by decide)
  have hdb36r := dlay.dbHdr_ok.toRead.word (show 36 < 62 by decide)
  have hret_lt : 4096 + 4 * (idx + 1) < 2 ^ 64 := by omega
  -- idx: JAL x1, 3523 (ret = idx + 1)
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ := step_jal_ex (idx := idx) (target := 3523) (by omega) hpc hd0 hoff (by decide)
  -- 3523: ADDI x12, x0, 999
  obtain ⟨s2, r2, hpc2, hm2, hx12_2, hr2⟩ := step_li_nat_ex (idx := 3523) (rd := .x12) (rd_nat := 999)
    (by decide) hpc1 dec_3523 (by decide) (by decide) (by decide)
  -- 3524: LD x7, 192(x5) -> sp
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 3524) (addr := dlay.db + 192) (by decide) hpc2 dec_3524
    (by rw [hr2 .x5 (by decide), hr1 .x5 (by decide), hx5,
            show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)])
    hdb24r.1 hdb24r.2.1 hdb24r.2.2 (by decide)
  have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hx7_3v : s3.getReg .x7 = BitVec.ofNat 64 sp := by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hstk.hsp_w]
  have hx1_3 : s3.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) :=
    (hr3 .x1 (by decide)).trans ((hr2 .x1 (by decide)).trans hx1_1)
  have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5 (by decide)).trans hx5))
  have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 q :=
    (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans hx6))
  have hkeep3 : ∀ r, r ≠ .x1 → r ≠ .x5 → r ≠ .x7 → r ≠ .x12 → s3.getReg r = s.getReg r := fun r h1 _ h7 h12 =>
    (hr3 r h7).trans ((hr2 r h12).trans (hr1 r h1))
  -- Helper for tail: 3531 (JALR x0, x1, 0) + 3 NOPs at idx+1..idx+3
  have htail : ∀ (st : State),
      st.pc = BitVec.ofNat 64 (4096 + 4 * 3531) → st.mem = s.mem →
      st.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) →
      st.getReg .x12 = BitVec.ofNat 64 kap →
      (∀ r, r ≠ .x1 → r ≠ .x5 → r ≠ .x7 → r ≠ .x12 → st.getReg r = s.getReg r) →
      ∃ sf : State, GuardedRunsLe regions st sf 4 4 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 4)) ∧ sf.mem = s.mem ∧
        sf.getReg .x12 = BitVec.ofNat 64 kap ∧
        (∀ r, r ≠ .x1 → r ≠ .x5 → r ≠ .x7 → r ≠ .x12 → sf.getReg r = s.getReg r) := by
    intro st hpct hmt hx1t hx12t hkeept
    obtain ⟨e1, re1, hpce1, hme1, hre1⟩ := step_ret_ex (idx := 3531) (target := idx + 1) (by decide) hpct dec_3531 hx1t hret_lt
    obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_nop_ex (idx := idx + 1) (by omega) hpce1 hd1
    obtain ⟨e3, re3, hpce3, hme3, hre3⟩ := step_nop_ex (idx := idx + 2) (by omega) hpce2 hd2
    obtain ⟨e4, re4, hpce4, hme4, hre4⟩ := step_nop_ex (idx := idx + 3) (by omega) hpce3 hd3
    exact ⟨e4, ((((GuardedRunsLe.of_exact re1).thenDo (GuardedRunsLe.of_exact re2)).thenDo
      (GuardedRunsLe.of_exact re3)).thenDo (GuardedRunsLe.of_exact re4)).mono (by omega) (by omega),
      by simpa only [Nat.add_assoc] using hpce4,
      hme4.trans (hme3.trans (hme2.trans (hme1.trans hmt))),
      (hre4 .x12).trans ((hre3 .x12).trans ((hre2 .x12).trans ((hre1 .x12).trans hx12t))),
      fun r h1 h5 h7 h12 => (hre4 r).trans ((hre3 r).trans ((hre2 r).trans ((hre1 r).trans (hkeept r h1 h5 h7 h12))))⟩
  have hrun_s_3 := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)
  by_cases hsp0 : sp = 0
  · -- sp = 0 -> BEQ taken to 3531, kap = 999
    have hkap_eq : kap = 999 := by
      rcases hkap with ⟨rfl, _⟩ | ⟨_, h2 | ⟨h1, _⟩⟩
      · rfl
      · omega
      · omega
    subst hkap_eq
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_beq_ex (idx := 3525) (target := 3531) (by decide) hpc3 dec_3525
      (Or.inl ⟨by rw [hx7_3v, hsp0, getReg_x0],
        pc_branch_fwd (idx := 3525) (off := 24) (target := 3531) (by decide) (by decide)⟩)
    obtain ⟨sf, rf, hpcf, hmf, hx12f, hkeepf⟩ := htail s4 hpc4 (hm4.trans hm3_s) ((hr4 .x1).trans hx1_3)
      ((hr4 .x12).trans ((hr3 .x12 (by decide)).trans hx12_2))
      (fun r h1 h5 h7 h12 => (hr4 r).trans (hkeep3 r h1 h5 h7 h12))
    exact ⟨sf, ((hrun_s_3.thenDo (GuardedRunsLe.of_exact r4)).thenDo rf).mono (by omega) (by omega),
      hpcf, hmf, hx12f, hkeepf⟩
  · -- sp ≥ 1: BEQ not taken -> 3526 (LD x5, 288(x5)), 3527 (ADDI x7, x7, -1)
    have hsp_lt : sp ≤ 5 := hstk.hsp_le
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_beq_ex (idx := 3525) (target := 3526) (by decide) hpc3 dec_3525
      (Or.inr ⟨by
        rw [hx7_3v, getReg_x0]; intro h
        have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (idx := 3526) (addr := dlay.db + 288) (by decide) hpc4 dec_3526
      (by rw [hr4 .x5, hx5_3, show (288 : BitVec 12) = BitVec.ofNat 12 288 from rfl, bv64_add_sext12_nat (by decide)])
      hdb36r.1 hdb36r.2.1 hdb36r.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_addi_neg1_ex (regions := regions) (idx := 3527) (by decide) hpc5 dec_3527
      ((hr5 .x7 (by decide)).trans ((hr4 .x7).trans hx7_3v)) (by omega) (by omega) (by decide)
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans hm3_s))
    have hx1_6 : s6.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) :=
      (hr6 .x1 (by decide)).trans ((hr5 .x1 (by decide)).trans ((hr4 .x1).trans hx1_3))
    have hx5_6 : s6.getReg .x5 = rdW s (dlay.db + 288) := by
      rw [hr6 .x5 (by decide), hx5_5, rdW_of_mem_eq (hm4.trans hm3_s)]
    have hx6_6 : s6.getReg .x6 = BitVec.ofNat 64 q :=
      (hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6).trans hx6_3))
    have hx12_6 : s6.getReg .x12 = BitVec.ofNat 64 999 :=
      (hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12).trans ((hr3 .x12 (by decide)).trans hx12_2)))
    have hkeep6 : ∀ r, r ≠ .x1 → r ≠ .x5 → r ≠ .x7 → r ≠ .x12 → s6.getReg r = s.getReg r := fun r h1 h5 h7 h12 =>
      (hr6 r h7).trans ((hr5 r h5).trans ((hr4 r).trans (hkeep3 r h1 h5 h7 h12)))
    have hrun_s_6 := ((hrun_s_3.thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
    by_cases hsp1 : sp = 1
    · -- sp = 1 -> sp - 1 = 0 -> BNE not taken -> 3529 BLT x5, x6, +8
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_bne_ex (idx := 3528) (target := 3529) (by decide) hpc6 dec_3528
        (Or.inr ⟨by rw [hx7_6, hsp1, getReg_x0], rfl⟩)
      have hm7_s : s7.mem = s.mem := hm7.trans hm6_s
      have hrun_s_7 := hrun_s_6.thenDo (GuardedRunsLe.of_exact r7)
      rcases hkap with ⟨rfl, h0 | ⟨_, b1, hlt, hb1⟩⟩ | ⟨rfl, h2 | ⟨_, b1, hge, h63, hb1⟩⟩
      · exact absurd h0 hsp0
      · -- kap = 992, b1 < q -> BLT taken to 3531
        have hslt : BitVec.slt (s7.getReg .x5) (s7.getReg .x6) = true := by
          rw [hr7 .x5, hx5_6, hb1, hr7 .x6, hx6_6]
          exact (bv64_slt_of_nat_lt63_sd (by omega) hq_lt63).mpr hlt
        obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_blt_ex (idx := 3529) (target := 3531) (by decide) hpc7 dec_3529
          (Or.inl ⟨hslt, pc_branch_fwd (idx := 3529) (off := 8) (target := 3531) (by decide) (by decide)⟩)
        obtain ⟨sf, rf, hpcf, hmf, hx12f, hkeepf⟩ := htail s8 hpc8 (hm8.trans hm7_s)
          ((hr8 .x1).trans ((hr7 .x1).trans hx1_6))
          ((hr8 .x12).trans ((hr7 .x12).trans hx12_6))
          (fun r h1 h5 h7 h12 => (hr8 r).trans ((hr7 r).trans (hkeep6 r h1 h5 h7 h12)))
        exact ⟨sf, ((hrun_s_7.thenDo (GuardedRunsLe.of_exact r8)).thenDo rf).mono (by omega) (by omega),
          hpcf, hmf, hx12f, hkeepf⟩
      · omega
      · -- kap = 953, q ≤ b1 -> BLT not taken -> 3530 ADDI x12, x0, 953 -> 3531
        have hnslt : ¬ BitVec.slt (s7.getReg .x5) (s7.getReg .x6) := by
          rw [hr7 .x5, hx5_6, hb1, hr7 .x6, hx6_6, bv64_slt_of_nat_lt63_sd h63 hq_lt63]; omega
        obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_blt_ex (idx := 3529) (target := 3530) (by decide) hpc7 dec_3529
          (Or.inr ⟨hnslt, rfl⟩)
        obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_li_nat_ex (idx := 3530) (rd := .x12) (rd_nat := 953)
          (by decide) hpc8 dec_3530 (by decide) (by decide) (by decide)
        obtain ⟨sf, rf, hpcf, hmf, hx12f, hkeepf⟩ := htail s9 hpc9 (hm9.trans (hm8.trans hm7_s))
          ((hr9 .x1 (by decide)).trans ((hr8 .x1).trans ((hr7 .x1).trans hx1_6))) hx12_9
          (fun r h1 h5 h7 h12 => (hr9 r h12).trans ((hr8 r).trans ((hr7 r).trans (hkeep6 r h1 h5 h7 h12))))
        exact ⟨sf, (((hrun_s_7.thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo rf).mono (by omega) (by omega),
          hpcf, hmf, hx12f, hkeepf⟩
    · -- sp ≥ 2 -> sp - 1 ≠ 0 -> BNE taken to 3530 -> ADDI x12, x0, 953 -> 3531
      have hkap_eq : kap = 953 := by
        rcases hkap with ⟨_, h0 | ⟨h1, _⟩⟩ | ⟨rfl, _⟩
        · exact absurd h0 hsp0
        · exact absurd h1 hsp1
        · rfl
      subst hkap_eq
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_bne_ex (idx := 3528) (target := 3530) (by decide) hpc6 dec_3528
        (Or.inl ⟨by
          rw [hx7_6, getReg_x0]; intro h
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega,
          pc_branch_fwd (idx := 3528) (off := 8) (target := 3530) (by decide) (by decide)⟩)
      obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_li_nat_ex (idx := 3530) (rd := .x12) (rd_nat := 953)
        (by decide) hpc7 dec_3530 (by decide) (by decide) (by decide)
      obtain ⟨sf, rf, hpcf, hmf, hx12f, hkeepf⟩ := htail s8 hpc8 (hm8.trans (hm7.trans hm6_s))
        ((hr8 .x1 (by decide)).trans ((hr7 .x1).trans hx1_6)) hx12_8
        (fun r h1 h5 h7 h12 => (hr8 r h12).trans ((hr7 r).trans (hkeep6 r h1 h5 h7 h12)))
      exact ⟨sf, (((hrun_s_6.thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo rf).mono (by omega) (by omega),
        hpcf, hmf, hx12f, hkeepf⟩

private theorem run_dstep_ret {regions : MemoryRegions} {k inL outL ret : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s : State} (passed : Bool)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (if passed then lbl_dstep_ret1 else lbl_dstep_ret0)))
    (hregs : FPRegs dlay.toFPLayout s)
    (hra_w : rdW s (dlay.db + 200) = BitVec.ofNat 64 (4096 + 4 * ret)) :
    ∃ sf : State, GuardedRunsLe regions s sf 20 20 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.mem = s.mem ∧
      FPRegs dlay.toFPLayout sf ∧
      sf.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) := by
  have hdb25 := dlay.dbHdr_ok.toRead.word (show 25 < 62 by decide)
  cases passed
  · -- lbl_dstep_ret0 (3081..3084)
    obtain ⟨s1, r1, hpc1, hm1, hx10_1, hr1⟩ := step_li_nat_ex (idx := 3081) (rd := .x10) (rd_nat := 0)
      (by omega) hpc dec_3081 (by decide) (by decide) (by decide)
    have hregs1 : FPRegs dlay.toFPLayout s1 :=
      FPRegs.of_sregs (fun r hr => hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
    obtain ⟨s2, r2, hpc2, hm2, hregs2, hx5_2, hr2⟩ := call_load_db dlay (idx := 3082) (by omega) hpc1 dec_3082
      (pc_jal_bwd (idx := 3082) (off := 2092452) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs1
    obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_ld_ex (idx := 3083) (addr := dlay.db + 200) (by omega) hpc2 dec_3083
      (by rw [hx5_2, show (200 : BitVec 12) = BitVec.ofNat 12 200 from rfl, bv64_add_sext12_nat (by decide)])
      hdb25.1 hdb25.2.1 hdb25.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_ret_ex (idx := 3084) (target := ret) (by omega) hpc3 dec_3084
      (by rw [hx1_3, rdW_of_mem_eq (hm2.trans hm1), hra_w]) hret
    have hregs4 : FPRegs dlay.toFPLayout s4 :=
      FPRegs.of_sregs (fun r hr => (hr4 r).trans (hr3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs2
    exact ⟨s4, ((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, hm4.trans (hm3.trans (hm2.trans hm1)), hregs4,
      (hr4 .x10).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide) (by decide) (by decide)).trans hx10_1))⟩
  · -- lbl_dstep_ret1 (3077..3080)
    obtain ⟨s1, r1, hpc1, hm1, hx10_1, hr1⟩ := step_li_nat_ex (idx := 3077) (rd := .x10) (rd_nat := 1)
      (by omega) hpc dec_3077 (by decide) (by decide) (by decide)
    have hregs1 : FPRegs dlay.toFPLayout s1 :=
      FPRegs.of_sregs (fun r hr => hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
    obtain ⟨s2, r2, hpc2, hm2, hregs2, hx5_2, hr2⟩ := call_load_db dlay (idx := 3078) (by omega) hpc1 dec_3078
      (pc_jal_bwd (idx := 3078) (off := 2092468) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs1
    obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_ld_ex (idx := 3079) (addr := dlay.db + 200) (by omega) hpc2 dec_3079
      (by rw [hx5_2, show (200 : BitVec 12) = BitVec.ofNat 12 200 from rfl, bv64_add_sext12_nat (by decide)])
      hdb25.1 hdb25.2.1 hdb25.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_ret_ex (idx := 3080) (target := ret) (by omega) hpc3 dec_3080
      (by rw [hx1_3, rdW_of_mem_eq (hm2.trans hm1), hra_w]) hret
    have hregs4 : FPRegs dlay.toFPLayout s4 :=
      FPRegs.of_sregs (fun r hr => (hr4 r).trans (hr3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs2
    exact ⟨s4, ((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, hm4.trans (hm3.trans (hm2.trans hm1)), hregs4,
      (hr4 .x10).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide) (by decide) (by decide)).trans hx10_1))⟩

-- =====================================================================
-- 6. Master `run_fp_direct_step` (`2947..3084`) — Split Prologue / Primal / Dual
-- =====================================================================

private theorem run_dstep_prologue {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode a stop ret sp hi : Nat} {frs : Fin 5 → SDBoundaries} {s : State}
    (_hret : 4096 + 4 * ret < 2 ^ 64) (hhi : hi ≤ k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_direct_step))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 a)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU_mem : ∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ s5 : State,
      GuardedRunsLe regions s s5 21 21 ∧
      s5.pc = BitVec.ofNat 64 (4096 + 4 * 2952) ∧
      FPRegs dlay.toFPLayout s5 ∧
      MemExcept s s5 (fun addr => InRange addr (dlay.db + 200) (dlay.db + 232)) ∧
      SDStatic dlay s5 ∧
      HasSDStack dlay sp frs s5 ∧
      rdW s5 (dlay.db + 200) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW s5 (dlay.db + 208) = BitVec.ofNat 64 mode ∧
      rdW s5 (dlay.db + 216) = BitVec.ofNat 64 a ∧
      rdW s5 (dlay.db + 224) = BitVec.ofNat 64 stop ∧
      s5.getReg .x10 = BitVec.ofNat 64 mode ∧
      s5.getReg .x11 = BitVec.ofNat 64 a ∧
      s5.getReg .x12 = BitVec.ofNat 64 stop ∧
      (∀ r c (hr : r < k) (hc : c < k), getS s5 (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < hi, getS s5 (dlay.dAddr j) FP_L_W = D j) ∧
      (∀ i j, i < hi → j < i → getS s5 (dlay.muAddr i j) FP_L_MU = MU i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb25 := dlay.dbHdr_ok.word (show 25 < 62 by decide)
  have hdb26 := dlay.dbHdr_ok.word (show 26 < 62 by decide)
  have hdb27 := dlay.dbHdr_ok.word (show 27 < 62 by decide)
  have hdb28 := dlay.dbHdr_ok.word (show 28 < 62 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1⟩ := call_load_db dlay (idx := 2947) (by omega) hpc dec_2947
    (pc_jal_bwd (idx := 2947) (off := 2092992) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs
  obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 2948) (addr := dlay.db + 200) (by omega) hpc1 dec_2948
    (by rw [hx5_1, show (200 : BitVec 12) = BitVec.ofNat 12 200 from rfl, bv64_add_sext12_nat (by decide)])
    hdb25.1 hdb25.2.1 hdb25.2.2
  obtain ⟨s3, r3, hpc3, hsd3_eq, hsd3_ne, hr3⟩ := step_sd_ex (idx := 2949) (addr := dlay.db + 208) (by omega) hpc2 dec_2949
    (by rw [hr2 .x5, hx5_1, show (208 : BitVec 12) = BitVec.ofNat 12 208 from rfl, bv64_add_sext12_nat (by decide)])
    hdb26.1 hdb26.2.1 hdb26.2.2
  obtain ⟨s4, r4, hpc4, hsd4_eq, hsd4_ne, hr4⟩ := step_sd_ex (idx := 2950) (addr := dlay.db + 216) (by omega) hpc3 dec_2950
    (by rw [hr3 .x5, hr2 .x5, hx5_1, show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
    hdb27.1 hdb27.2.1 hdb27.2.2
  obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 2951) (addr := dlay.db + 224) (by omega) hpc4 dec_2951
    (by rw [hr4 .x5, hr3 .x5, hr2 .x5, hx5_1, show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
    hdb28.1 hdb28.2.1 hdb28.2.2
  have hregs5 : FPRegs dlay.toFPLayout s5 :=
    FPRegs.of_sregs (fun r _ => (hr5 r).trans ((hr4 r).trans ((hr3 r).trans (hr2 r)))) hregs1
  have hmem_s_5 : MemExcept s s5 (fun addr => InRange addr (dlay.db + 200) (dlay.db + 232)) :=
    fun addr ha hne => by
      unfold InRange at hne
      rw [hsd5_ne addr ha (by omega), hsd4_ne addr ha (by omega), hsd3_ne addr ha (by omega),
          hsd2_ne addr ha (by omega), rdW_of_mem_eq hm1]
  have hmem_s_5_ds : MemExcept s s5 (DirectStepMod dlay) :=
    hmem_s_5.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hdisj_lt_db : ∀ addr < dlay.db, ¬ InRange addr (dlay.db + 200) (dlay.db + 232) := fun addr hlt h => by
    unfold InRange at h; omega
  refine ⟨s5,
    ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega),
    hpc5, hregs5, hmem_s_5,
    sdStatic_of_loopMod hst (hmem_s_5_ds.mono fun _ => directStepMod_to_sdLoopMod dlay),
    hasSDStack_of_directStepMod hstk hmem_s_5_ds,
    by rw [hsd5_ne _ (by omega) (by omega), hsd4_ne _ (by omega) (by omega), hsd3_ne _ (by omega) (by omega),
           hsd2_eq, hr1 .x1 (by decide) (by decide) (by decide), hra],
    by rw [hsd5_ne _ (by omega) (by omega), hsd4_ne _ (by omega) (by omega), hsd3_eq,
           hr2 .x10, hr1 .x10 (by decide) (by decide) (by decide), hx10],
    by rw [hsd5_ne _ (by omega) (by omega), hsd4_eq, hr3 .x11, hr2 .x11,
           hr1 .x11 (by decide) (by decide) (by decide), hx11],
    by rw [hsd5_eq, hr4 .x12, hr3 .x12, hr2 .x12, hr1 .x12 (by decide) (by decide) (by decide), hx12],
    (hr5 .x10).trans ((hr4 .x10).trans ((hr3 .x10).trans ((hr2 .x10).trans ((hr1 .x10 (by decide) (by decide) (by decide)).trans hx10)))),
    (hr5 .x11).trans ((hr4 .x11).trans ((hr3 .x11).trans ((hr2 .x11).trans ((hr1 .x11 (by decide) (by decide) (by decide)).trans hx11)))),
    (hr5 .x12).trans ((hr4 .x12).trans ((hr3 .x12).trans ((hr2 .x12).trans ((hr1 .x12 (by decide) (by decide) (by decide)).trans hx12)))),
    fun r c hr hc => (getS_congr fun l hl => hmem_s_5 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hdisj_lt_db _ (by
      have h1 := dlay.enumEnd_eq
      have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
        have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
        have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
        have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
        omega
      have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
      simp only [FPLayout.bAddr, FPSlideDualLayout.db, h1, EnumLayout.eb, FPLayout.sbEnd,
        FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans (hB_mem r c hr hc),
    fun j hj => (getS_congr fun l hl => hmem_s_5 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega) (hdisj_lt_db _ (by
      have h1 := dlay.enumEnd_eq
      have hmul : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
      have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
      simp only [FPLayout.dAddr, FPSlideDualLayout.db, h1, EnumLayout.eb, FPLayout.sbEnd,
        FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase]; omega))).trans (hD_mem j hj),
    fun i j hi hj => (getS_congr fun l hl => hmem_s_5 _ (by have := (dlay.muAddr_ok (by omega : i < k) hj).lt_pow64; omega) (hdisj_lt_db _ (by
      have h1 := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt (by omega : i < k) hj
      have hmul : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
      have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
      simp only [FPLayout.muAddr, FPSlideDualLayout.db, h1, EnumLayout.eb, FPLayout.sbEnd]; omega))).trans (hMU_mem i j hi hj)⟩

/-- Pure-real primal `gsRatio` perturbation helper (abstract `S > 0`, avoids `2^4096` in `linarith`). -/
private theorem pertP_of_D_err {S g1 g2 : ℝ} {d1 d2 : Int} (hS : 0 < S) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hd1 : 0 < d1)
    (h1 : (d1 : ℝ) / S ≤ (10000001 / 10000000 : ℝ) * g1)
    (h2 : (9999999 / 10000000 : ℝ) * g2 ≤ (d2 : ℝ) / S) :
    (999999 / 1000000 : ℝ) * (g2 / g1) ≤ (d2 : ℝ) / (d1 : ℝ) := by
  have hd1R : (0 : ℝ) < (d1 : ℝ) := by exact_mod_cast hd1
  have hnum : (9999999 / 10000000 : ℝ) * g2 * S ≤ (d2 : ℝ) := by
    have := mul_le_mul_of_nonneg_right h2 hS.le; rwa [div_mul_cancel₀ _ hS.ne'] at this
  have hden : (d1 : ℝ) ≤ (10000001 / 10000000 : ℝ) * g1 * S := by
    have := mul_le_mul_of_nonneg_right h1 hS.le; rwa [div_mul_cancel₀ _ hS.ne'] at this
  rw [le_div_iff₀ hd1R]
  have ha : (999999 / 1000000 : ℝ) * (g2 / g1) * (d1 : ℝ) ≤
      (999999 / 1000000 : ℝ) * (g2 / g1) * ((10000001 / 10000000 : ℝ) * g1 * S) :=
    mul_le_mul_of_nonneg_left hden (by positivity)
  have hb : (999999 / 1000000 : ℝ) * (g2 / g1) * ((10000001 / 10000000 : ℝ) * g1 * S) =
      ((999999 / 1000000 : ℝ) * (10000001 / 10000000 : ℝ)) * (g2 * S) := by field_simp [hg1.ne']
  have hc : ((999999 / 1000000 : ℝ) * (10000001 / 10000000 : ℝ)) * (g2 * S) ≤
      (9999999 / 10000000 : ℝ) * (g2 * S) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- Pure-real dual `gsRatio` perturbation helper (abstract `SI : Int`, avoids `2^4096` in `linarith`). -/
private theorem pertD_of_D_err {SI : Int} {gl gj : ℝ} {dl dj : Int}
    (hSI_big : (1000000000000 : ℝ) ≤ (SI : ℝ)) (hgl : 0 < gl) (hgj : 0 < gj) (hdj : 0 < dj)
    (hlo : (1 : ℝ) / 227 ^ 2 ≤ gl / gj)
    (hl : (9999999 / 10000000 : ℝ) * gl ≤ (dl : ℝ) / (SI : ℝ))
    (hj : (dj : ℝ) / (SI : ℝ) ≤ (10000001 / 10000000 : ℝ) * gj) :
    (999999 / 1000000 : ℝ) * (gl / gj) ≤ (((dl * SI) / dj : Int) : ℝ) / (SI : ℝ) := by
  have hS : (0 : ℝ) < (SI : ℝ) := by linarith
  have hdjR : (0 : ℝ) < (dj : ℝ) := by exact_mod_cast hdj
  have hdiv_lb : (dl : ℝ) * (SI : ℝ) / (dj : ℝ) - 1 ≤ (((dl * SI) / dj : Int) : ℝ) := by
    have hm := Int.mul_ediv_add_emod (dl * SI) dj
    have hlt_m := Int.emod_lt_of_pos (dl * SI) hdj
    have hI : dl * SI - dj < dj * ((dl * SI) / dj) := by linarith
    have hR : (dl : ℝ) * (SI : ℝ) - (dj : ℝ) < (dj : ℝ) * (((dl * SI) / dj : Int) : ℝ) := by exact_mod_cast hI
    rw [sub_le_iff_le_add, div_le_iff₀ hdjR]; linarith
  have hratio_lb : (9999995 / 10000000 : ℝ) * (gl / gj) ≤ (dl : ℝ) / (dj : ℝ) := by
    have hnum : (9999999 / 10000000 : ℝ) * gl * (SI : ℝ) ≤ (dl : ℝ) := by
      have := mul_le_mul_of_nonneg_right hl hS.le; rwa [div_mul_cancel₀ _ hS.ne'] at this
    have hden : (dj : ℝ) ≤ (10000001 / 10000000 : ℝ) * gj * (SI : ℝ) := by
      have := mul_le_mul_of_nonneg_right hj hS.le; rwa [div_mul_cancel₀ _ hS.ne'] at this
    rw [le_div_iff₀ hdjR]
    have h1 := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ (9999995 / 10000000 : ℝ) * (gl / gj))
    have h2 : (9999995 / 10000000 : ℝ) * (gl / gj) * ((10000001 / 10000000 : ℝ) * gj * (SI : ℝ)) =
        ((9999995 / 10000000 : ℝ) * (10000001 / 10000000 : ℝ)) * (gl * (SI : ℝ)) := by field_simp [hgj.ne']
    have h3 : ((9999995 / 10000000 : ℝ) * (10000001 / 10000000 : ℝ)) * (gl * (SI : ℝ)) ≤
        (9999999 / 10000000 : ℝ) * (gl * (SI : ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have h1divS : (1 : ℝ) / (SI : ℝ) ≤ (1 / 1000000000000 : ℝ) := by
    rw [div_le_div_iff₀ hS (by norm_num)]; linarith
  have hstep : (dl : ℝ) / (dj : ℝ) - 1 / (SI : ℝ) ≤ (((dl * SI) / dj : Int) : ℝ) / (SI : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hdiv_lb hS.le
    have heq : ((dl : ℝ) * (SI : ℝ) / (dj : ℝ) - 1) / (SI : ℝ) = (dl : ℝ) / (dj : ℝ) - 1 / (SI : ℝ) := by
      field_simp [hS.ne', hdjR.ne']
    linarith
  linarith

/-- Pure-real primal `gsRatio` upper perturbation helper (for CE-clamp `hcl` transport). -/
private theorem pertP_ub_of_D_err {S g1 g2 : ℝ} {d1 d2 : Int} (hS : 0 < S) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hd1 : 0 < d1)
    (h1 : (9999999 / 10000000 : ℝ) * g1 ≤ (d1 : ℝ) / S)
    (h2 : (d2 : ℝ) / S ≤ (10000001 / 10000000 : ℝ) * g2) :
    (d2 : ℝ) / (d1 : ℝ) ≤ (1000001 / 1000000 : ℝ) * (g2 / g1) := by
  have hd1R : (0 : ℝ) < (d1 : ℝ) := by exact_mod_cast hd1
  have hnum : (d2 : ℝ) ≤ (10000001 / 10000000 : ℝ) * g2 * S := by
    have := mul_le_mul_of_nonneg_right h2 hS.le; rwa [div_mul_cancel₀ _ hS.ne'] at this
  have hden : (9999999 / 10000000 : ℝ) * g1 * S ≤ (d1 : ℝ) := by
    have := mul_le_mul_of_nonneg_right h1 hS.le; rwa [div_mul_cancel₀ _ hS.ne'] at this
  rw [div_le_iff₀ hd1R]
  have ha : (1000001 / 1000000 : ℝ) * (g2 / g1) * ((9999999 / 10000000 : ℝ) * g1 * S) ≤
      (1000001 / 1000000 : ℝ) * (g2 / g1) * (d1 : ℝ) :=
    mul_le_mul_of_nonneg_left hden (by positivity)
  have hb : (1000001 / 1000000 : ℝ) * (g2 / g1) * ((9999999 / 10000000 : ℝ) * g1 * S) =
      ((1000001 / 1000000 : ℝ) * (9999999 / 10000000 : ℝ)) * (g2 * S) := by field_simp [hg1.ne']
  have hc : (10000001 / 10000000 : ℝ) * (g2 * S) ≤
      ((1000001 / 1000000 : ℝ) * (9999999 / 10000000 : ℝ)) * (g2 * S) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- Pure-real dual `gsRatio` upper perturbation helper (for CE-clamp `hcl` transport). -/
private theorem pertD_ub_of_D_err {SI : Int} {gl gj : ℝ} {dl dj : Int}
    (hSI : 0 < SI) (hgl : 0 < gl) (hgj : 0 < gj) (hdj : 0 < dj)
    (hl : (dl : ℝ) / (SI : ℝ) ≤ (10000001 / 10000000 : ℝ) * gl)
    (hj : (9999999 / 10000000 : ℝ) * gj ≤ (dj : ℝ) / (SI : ℝ)) :
    (((dl * SI) / dj : Int) : ℝ) / (SI : ℝ) ≤ (1000001 / 1000000 : ℝ) * (gl / gj) := by
  have hS : (0 : ℝ) < (SI : ℝ) := by exact_mod_cast hSI
  have hdjR : (0 : ℝ) < (dj : ℝ) := by exact_mod_cast hdj
  have hdiv_ub : (((dl * SI) / dj : Int) : ℝ) ≤ (dl : ℝ) * (SI : ℝ) / (dj : ℝ) := by
    have hm := Int.mul_ediv_add_emod (dl * SI) dj
    have hnn := Int.emod_nonneg (dl * SI) hdj.ne'
    have hI : dj * ((dl * SI) / dj) ≤ dl * SI := by linarith
    have hR : (dj : ℝ) * (((dl * SI) / dj : Int) : ℝ) ≤ (dl : ℝ) * (SI : ℝ) := by exact_mod_cast hI
    rw [le_div_iff₀ hdjR]; linarith
  have hstep : (((dl * SI) / dj : Int) : ℝ) / (SI : ℝ) ≤ (dl : ℝ) / (dj : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hdiv_ub hS.le
    have heq : ((dl : ℝ) * (SI : ℝ) / (dj : ℝ)) / (SI : ℝ) = (dl : ℝ) / (dj : ℝ) := by
      field_simp [hS.ne', hdjR.ne']
    linarith
  exact hstep.trans (pertP_ub_of_D_err hS hgj hgl hdj hj hl)

private theorem prod_rpow_div_const {m : Nat} {f : Nat → ℝ} {c : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hf : ∀ j < m, 0 < f j) :
    (∏ j ∈ Finset.range m, f j) ^ ((1 : ℝ) / (m : ℝ)) / c =
      (∏ j ∈ Finset.range m, (f j / c)) ^ ((1 : ℝ) / (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, f j :=
    Finset.prod_nonneg fun j hj => (hf j (Finset.mem_range.mp hj)).le
  have hc_rpow : c = (c ^ m) ^ ((1 : ℝ) / (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_one_div_cancel hm_ne, Real.rpow_one]
  conv_lhs => rw [hc_rpow]
  rw [← Real.div_rpow hprod_nn (pow_nonneg hc.le m)]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]

private theorem prod_rpow_mul_le {m : Nat} {f g : Nat → ℝ} {α : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hf : ∀ j < m, 0 ≤ f j) (hle : ∀ j < m, f j ≤ α * g j) :
    (∏ j ∈ Finset.range m, f j) ^ ((1 : ℝ) / (m : ℝ)) ≤
      α * (∏ j ∈ Finset.range m, g j) ^ ((1 : ℝ) / (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hprod_le : ∏ j ∈ Finset.range m, f j ≤ α ^ m * ∏ j ∈ Finset.range m, g j := by
    have h1 : ∏ j ∈ Finset.range m, f j ≤ ∏ j ∈ Finset.range m, (α * g j) :=
      Finset.prod_le_prod₀
        (fun j hj => hf j (Finset.mem_range.mp hj))
        (fun j hj => hle j (Finset.mem_range.mp hj))
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at h1
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, f j :=
    Finset.prod_nonneg fun j hj => hf j (Finset.mem_range.mp hj)
  have hprod_g_nn : 0 ≤ ∏ j ∈ Finset.range m, g j :=
    Finset.prod_nonneg fun j hj => by
      have := (hf j (Finset.mem_range.mp hj)).trans (hle j (Finset.mem_range.mp hj))
      nlinarith
  have h1 := Real.rpow_le_rpow hprod_nn hprod_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ))
  rw [Real.mul_rpow (pow_nonneg hα.le m) hprod_g_nn, ← Real.rpow_natCast,
    ← Real.rpow_mul hα.le, mul_one_div_cancel hm_ne, Real.rpow_one] at h1
  exact h1

private theorem fpRem0_le_10011 {x : Int} (hx : 10000 ≤ x) :
    (fpRem0 x : ℝ) ≤ (10011 / 10000 : ℝ) * (x : ℝ) := by
  unfold fpRem0
  have hI : 1000 * ((1001 * x) / 1000) ≤ 1001 * x := by
    have hm := Int.mul_ediv_add_emod (1001 * x) 1000
    have hnn := Int.emod_nonneg (1001 * x) (by decide : (1000 : Int) ≠ 0)
    linarith
  have hR : (1000 : ℝ) * (((1001 * x) / 1000 : Int) : ℝ) ≤ 1001 * (x : ℝ) := by exact_mod_cast hI
  have hxR : (10000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  push_cast
  linarith

/-- Unified bridge from `ChernoffProfileProvider` (exact `gsRatio`) to `run_fp_enum_block128_chernoff`'s
`hch` callback (fixed-point `D (a + j) / R_ref`), supporting both unclamped (`R_ref = D a`) and
CE-clamped (`R_ref = R0`) profiles! -/
private theorem build_enum_hch {a q nodeCap : Nat} {D : Nat → Int} {gsRatio : Nat → ℝ}
    (hq : 0 < q) (hDa_ge : 10000 ≤ D a) (hgs_pos : ∀ j < q, 0 < gsRatio j) (hD_pos : ∀ j < q, 0 < D (a + j))
    (hpert_lb : ∀ j < q, (999999 / 1000000 : ℝ) * gsRatio j ≤ (D (a + j) : ℝ) / (D a : ℝ))
    (hpert_ub : ∀ j < q, (D (a + j) : ℝ) / (D a : ℝ) ≤ (1000001 / 1000000 : ℝ) * gsRatio j)
    (hsum_delta : (∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))) ≤ (1 / 1000000 : ℝ) * (D a : ℝ))
    (hch : ChernoffProfileProvider q nodeCap gsRatio) :
    ∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (D a) →
      (∀ m, 2 ≤ m → m ≤ q →
        (R0 : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
          (∏ j ∈ Finset.range m, (D (a + j) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) →
      (R0 = fpRem0 (D a) ∨
        ∃ m0, 2 ≤ m0 ∧ m0 ≤ q ∧
          (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
            (∏ j ∈ Finset.range m0, (D (a + j) : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
      ∃ (R_ref : ℝ) (ch : RMChernoffProfile q (fun j => (D (a + j) : ℝ) / R_ref)),
        0 < R_ref ∧ ch.nodeUB ≤ fpNodeUB nodeCap ∧ ch.c ≤ 55 ∧ ch.fZ 0 ≤ 3 ∧
        fpPadRem FP_P D a q R0 ≤ (1002 / 1000 : ℝ) * R_ref := by
  intro R0 hR0_pos hR0_le hR0_ub hR0_lb
  have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 hq
  have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast hDa_pos
  have hR0R : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast hR0_pos
  have hrem0_le : (fpRem0 (D a) : ℝ) ≤ (10011 / 10000 : ℝ) * (D a : ℝ) := fpRem0_le_10011 hDa_ge
  have hR0_le_R : (R0 : ℝ) ≤ (10011 / 10000 : ℝ) * (D a : ℝ) :=
    (Int.cast_le.mpr hR0_le).trans hrem0_le
  set scale : ℝ := (D a : ℝ) / (R0 : ℝ)
  have hscale_pos : 0 < scale := div_pos hDaR hR0R
  have hscale_inv : 1 / scale = (R0 : ℝ) / (D a : ℝ) := by dsimp [scale]; field_simp [hDaR.ne', hR0R.ne']
  have hscale_lb : (10000 / 10011 : ℝ) ≤ scale := by
    dsimp [scale]; rw [div_le_div_iff₀ (by norm_num) hR0R]; linarith
  have hscale_ub : ∀ m, 2 ≤ m → m ≤ q →
      1 / scale ≤ ((ceGammaNum144 m : ℝ) / 1024) * (1005 / 1000 : ℝ) *
        (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ)) := by
    intro m hm2 hmq
    rw [hscale_inv]
    have h1 := div_le_div_of_nonneg_right (hR0_ub m hm2 hmq) hDaR.le
    rw [mul_div_assoc, prod_rpow_div_const (by omega) hDaR (fun j hj => by exact_mod_cast hD_pos j (by omega))] at h1
    have h2 := prod_rpow_mul_le (m := m) (f := fun j => (D (a + j) : ℝ) / (D a : ℝ)) (g := gsRatio)
      (α := (1000001 / 1000000 : ℝ)) (by omega) (by norm_num)
      (fun j hj => div_nonneg (by exact_mod_cast (hD_pos j (by omega)).le) hDaR.le)
      (fun j hj => hpert_ub j (by omega))
    have hcoeff_nn : (0 : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) := by positivity
    have hprod_nn : 0 ≤ (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.rpow_nonneg (Finset.prod_nonneg fun j hj => (hgs_pos j (lt_of_lt_of_le (Finset.mem_range.mp hj) hmq)).le) _
    have hconst : (10049 / 10000 : ℝ) * (1000001 / 1000000 : ℝ) ≤ 1005 / 1000 := by norm_num
    calc (R0 : ℝ) / (D a : ℝ)
        ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
            (∏ j ∈ Finset.range m, ((D (a + j) : ℝ) / (D a : ℝ))) ^ ((1 : ℝ) / (m : ℝ)) := h1
      _ ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
            ((1000001 / 1000000 : ℝ) * (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hcoeff_nn
      _ = ((ceGammaNum144 m : ℝ) / 1024) * ((10049 / 10000 : ℝ) * (1000001 / 1000000 : ℝ)) *
            (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ)) := by ring
      _ ≤ ((ceGammaNum144 m : ℝ) / 1024) * (1005 / 1000 : ℝ) *
            (∏ j ∈ Finset.range m, gsRatio j) ^ ((1 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst (by positivity)) hprod_nn
  have hscale_lb2 : scale ≤ 1 ∨
      ∃ m0, 2 ≤ m0 ∧ m0 ≤ q ∧
        (1010 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
          (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ 1 / scale := by
    rcases hR0_lb with rfl | ⟨m0, hm2, hmq, hge⟩
    · left; dsimp [scale]; rw [div_le_one hR0R]
      exact_mod_cast (fpRem0_gt hDa_pos).le
    · right; refine ⟨m0, hm2, hmq, ?_⟩
      rw [hscale_inv]
      have h1 := div_le_div_of_nonneg_right hge hDaR.le
      rw [mul_div_assoc, prod_rpow_div_const (by omega) hDaR (fun j hj => by exact_mod_cast hD_pos j (by omega))] at h1
      have h2 := prod_rpow_mul_le (m := m0) (f := gsRatio) (g := fun j => (D (a + j) : ℝ) / (D a : ℝ))
        (α := (1000000 / 999999 : ℝ)) (by omega) (by norm_num)
        (fun j hj => (hgs_pos j (by omega)).le)
        (fun j hj => by have := hpert_lb j (by omega); linarith)
      have h2' : (999999 / 1000000 : ℝ) * (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) ≤
          (∏ j ∈ Finset.range m0, ((D (a + j) : ℝ) / (D a : ℝ))) ^ ((1 : ℝ) / (m0 : ℝ)) := by linarith
      have hgb_nn : (0 : ℝ) ≤ (gammaBarRatCE160 m0 : ℝ) := by
        unfold gammaBarRatCE160; positivity
      have hprod_nn : 0 ≤ (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) :=
        Real.rpow_nonneg (Finset.prod_nonneg fun j hj => (hgs_pos j (lt_of_lt_of_le (Finset.mem_range.mp hj) hmq)).le) _
      calc (1010 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ))
          ≤ ((1012 / 1000 : ℝ) * (999999 / 1000000 : ℝ)) * (gammaBarRatCE160 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hgb_nn) hprod_nn
        _ = (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
              ((999999 / 1000000 : ℝ) * (∏ j ∈ Finset.range m0, gsRatio j) ^ ((1 : ℝ) / (m0 : ℝ))) := by ring
        _ ≤ (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, ((D (a + j) : ℝ) / (D a : ℝ))) ^ ((1 : ℝ) / (m0 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ ≤ (R0 : ℝ) / (D a : ℝ) := h1
  obtain ⟨s_ref, ch0, hsref, hch0_ub, hch0_c, hch0_f0⟩ := hch scale hscale_lb hscale_ub hscale_lb2
  rcases hsref with rfl | ⟨rfl, hscale_150⟩
  · obtain ⟨chP, hchP_c55, hchP_f0, hchP_ub⟩ :=
      rmChernoffProfile_transport (fpRatio := fun j => (D (a + j) : ℝ) / (D a : ℝ)) ch0 hch0_c
      (fun j hj => by rw [mul_one]; exact hgs_pos j hj)
      (fun j hj => by rw [mul_one]; exact hpert_lb j hj)
    refine ⟨(D a : ℝ), chP, hDaR, hchP_ub.trans (fpNodeUB_mono hch0_ub), hchP_c55, by linarith, ?_⟩
    unfold fpPadRem; linarith only [hR0_le_R, hsum_delta, hDaR]
  · obtain ⟨chP, hchP_c55, hchP_f0, hchP_ub⟩ :=
      rmChernoffProfile_transport (fpRatio := fun j => (D (a + j) : ℝ) / (R0 : ℝ)) ch0 hch0_c
      (fun j hj => mul_pos (hgs_pos j hj) hscale_pos)
      (fun j hj => by
        have h1 := mul_le_mul_of_nonneg_right (hpert_lb j hj) hscale_pos.le
        have h2 : (D (a + j) : ℝ) / (D a : ℝ) * scale = (D (a + j) : ℝ) / (R0 : ℝ) := by
          dsimp [scale]; field_simp [hDaR.ne', hR0R.ne']
        linarith)
    have hDa_le_R0 : (D a : ℝ) ≤ 150 * (R0 : ℝ) := by
      dsimp [scale] at hscale_150; rwa [div_le_iff₀ hR0R] at hscale_150
    refine ⟨(R0 : ℝ), chP, hR0R, hchP_ub.trans (fpNodeUB_mono hch0_ub), hchP_c55, by linarith, ?_⟩
    unfold fpPadRem; linarith only [hsum_delta, hDa_le_R0, hR0R]

/-- Extract the global fixed-point 2D LLL invariant (`|μ| ≤ 5015/10000`, `0.946 D_j ≤ μ² D_j + D_{j+1}`,
`D_j ≤ 1.439 D_{j+1}`) for primal enumeration blocks `[a, stop) ⊆ [lo, hi)` from `FPCholeskyInvGap`. -/
private theorem primal_enum_lll2_glob {k lo hi a stop : Nat} {R : Fin k → Fin k → ℤ}
    {MU : Nat → Nat → Int} {D : Nat → Int} {Cg alpha : ℚ}
    (hlo_a : lo ≤ a) (hstop : stop ≤ hi) (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha)
    (hD_err : ∀ r (hr : r < hi),
      0 < D r ∧ 1000 * D r < (2 : Int) ^ (64 * FP_L_W - 1) ∧
      (9999999 / 10000000 : ℝ) * (gsSqQ R r (lt_of_lt_of_le hr hinv.hi) : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P ∧
      (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r (lt_of_lt_of_le hr hinv.hi) : ℝ)) :
    (∀ i j, i < stop - a → j < i → |(MU (a + i) (a + j) : ℝ) / (2 : ℝ) ^ FP_P| ≤ 5015 / 10000) ∧
    (∀ j, j + 1 < stop - a →
      (946 / 1000 : ℝ) * (D (a + j) : ℝ) ≤
        ((MU (a + j + 1) (a + j) : ℝ) / (2 : ℝ) ^ FP_P) ^ 2 * (D (a + j) : ℝ) + (D (a + j + 1) : ℝ)) ∧
    (∀ j, j + 1 < stop - a → (D (a + j) : ℝ) ≤ (1439 / 1000 : ℝ) * (D (a + j + 1) : ℝ)) := by
  have hhi_k := hinv.hi
  have hP2_pos : (0 : ℝ) < (2 : ℝ) ^ FP_P := by positivity
  have halpha_leR : (alpha : ℝ) ≤ 287 / 200 := by
    have h : (alpha : ℝ) ≤ ((287 / 200 : ℚ) : ℝ) := by exact_mod_cast hinv.halpha_le
    norm_num at h; exact h
  have hmu_err : ∀ i0 j0 (hi0 : i0 < hi) (hj0 : j0 < i0),
      |(MU i0 j0 : ℝ) / (2 : ℝ) ^ FP_P - (gsMuQ R i0 j0 (by omega) (by omega) : ℝ)| ≤ 1 / 100000 := by
    intro i0 j0 hi0 hj0
    have h1 := hinv.hMU_err i0 j0 hi0 hj0
    have hgf_le : gapFac lo j0 Cg ≤ Cg := by unfold gapFac; split_ifs; exact hinv.hC_ge; exact le_rfl
    have hpow : (163 / 50 : ℚ) ^ j0 ≤ (163 / 50 : ℚ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : gapFac lo j0 Cg * ((163 / 50 : ℚ) ^ j0 / (2 : ℚ) ^ FP_P) ≤ 1 / 100000000 := by
      have h2a : gapFac lo j0 Cg * (163 / 50 : ℚ) ^ j0 ≤ Cg * (163 / 50 : ℚ) ^ k :=
        mul_le_mul hgf_le hpow (by positivity) (by linarith [hinv.hC_ge])
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hinv.hP_big, h2a]
    have h3 : |(MU i0 j0 : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ R i0 j0 (by omega) (by omega)| ≤ 1 / 100000 := by
      have h1' : |(MU i0 j0 : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ R i0 j0 (by omega) (by omega)| ≤
          152 * (gapFac lo j0 Cg * ((163 / 50 : ℚ) ^ j0 / (2 : ℚ) ^ FP_P)) := by linarith
      linarith
    have h3R : (((|(MU i0 j0 : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ R i0 j0 (by omega) (by omega)| : ℚ) : ℝ)) ≤
        ((1 / 100000 : ℚ) : ℝ) := by exact_mod_cast h3
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using h3R
  have hinv_alpha : (947 / 1000 : ℝ) ≤ 1 / (alpha : ℝ) + (501 / 1000 : ℝ) ^ 2 := by
    have ha_pos : (0 : ℝ) < (alpha : ℝ) := by
      have : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast hinv.halpha_ge
      linarith
    have hinv_le : (200 / 287 : ℝ) ≤ 1 / (alpha : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) ha_pos]; linarith
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi_lt hij
    have h1 := hmu_err (a + i) (a + j) (by omega) (by omega)
    have h2Q := hinv.hmu (a + i) (a + j) (by omega) (by omega)
    have h2 : |(gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ)| ≤ 501 / 1000 := by
      have hR : ((|gsMuQ R (a + i) (a + j) (by omega) (by omega)| : ℚ) : ℝ) ≤ ((501 / 1000 : ℚ) : ℝ) := by
        exact_mod_cast h2Q
      simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using hR
    have htri := abs_sub_abs_le_abs_sub ((MU (a + i) (a + j) : ℝ) / (2 : ℝ) ^ FP_P)
      (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ)
    linarith
  · intro j hj
    let i0 := a + j
    have hi0_hi : i0 < hi := by omega
    have hi1_hi : i0 + 1 < hi := by omega
    have hi0 : i0 < k := by omega
    have hi1 : i0 + 1 < k := by omega
    have hg0_pos : (0 : ℝ) < (gsSqQ R i0 hi0 : ℝ) := by exact_mod_cast (bStar_props R hinv.hdet i0 hi0).2.1
    have hg1_pos : (0 : ℝ) < (gsSqQ R (i0 + 1) hi1 : ℝ) := by exact_mod_cast (bStar_props R hinv.hdet (i0 + 1) hi1).2.1
    have he0 := hD_err i0 hi0_hi
    have he1 := hD_err (i0 + 1) hi1_hi
    have hmu_e := hmu_err (i0 + 1) i0 hi1_hi (by omega)
    have hmu_bQ := hinv.hmu (i0 + 1) i0 hi1_hi (by omega)
    have hmu_b : |(gsMuQ R (i0 + 1) i0 hi1 hi0 : ℝ)| ≤ 501 / 1000 := by
      have hR : ((|gsMuQ R (i0 + 1) i0 hi1 hi0| : ℚ) : ℝ) ≤ ((501 / 1000 : ℚ) : ℝ) := by exact_mod_cast hmu_bQ
      simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using hR
    have hlovQ := hinv.hlov_mu i0 hi1_hi (by omega)
    have hlovR : (1 / (alpha : ℝ) + (501 / 1000 : ℝ) ^ 2) * (gsSqQ R i0 hi0 : ℝ) ≤
        (gsSqQ R (i0 + 1) hi1 : ℝ) + (gsMuQ R (i0 + 1) i0 hi1 hi0 : ℝ) ^ 2 * (gsSqQ R i0 hi0 : ℝ) := by
      have hR : (((1 / alpha + (501 / 1000 : ℚ) ^ 2) * gsSqQ R i0 hi0 : ℚ) : ℝ) ≤
          ((gsSqQ R (i0 + 1) hi1 + (gsMuQ R (i0 + 1) i0 hi1 hi0) ^ 2 * gsSqQ R i0 hi0 : ℚ) : ℝ) := by
        exact_mod_cast hlovQ
      simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using hR
    set mu_e : ℝ := (gsMuQ R (i0 + 1) i0 hi1 hi0 : ℝ)
    set mu_h : ℝ := (MU (i0 + 1) i0 : ℝ) / (2 : ℝ) ^ FP_P
    have hmu_sq : mu_e ^ 2 ≤ mu_h ^ 2 + 1 / 10000 := by
      have hle1 := (abs_le.mp hmu_e).1; have hle2 := (abs_le.mp hmu_e).2
      have hle3 := (abs_le.mp hmu_b).1; have hle4 := (abs_le.mp hmu_b).2
      nlinarith
    have hlov_hat : (9469 / 10000 : ℝ) * (gsSqQ R i0 hi0 : ℝ) ≤
        (gsSqQ R (i0 + 1) hi1 : ℝ) + mu_h ^ 2 * (gsSqQ R i0 hi0 : ℝ) := by nlinarith
    have hd_ineq : (946 / 1000 : ℝ) * ((D i0 : ℝ) / (2 : ℝ) ^ FP_P) ≤
        mu_h ^ 2 * ((D i0 : ℝ) / (2 : ℝ) ^ FP_P) + (D (i0 + 1) : ℝ) / (2 : ℝ) ^ FP_P := by
      have hmu_h_nn : 0 ≤ mu_h ^ 2 := sq_nonneg mu_h
      have hmu_h_le : mu_h ^ 2 ≤ 1 := by
        have h1 : |mu_h| ≤ 502 / 1000 := by
          have := abs_sub_abs_le_abs_sub mu_h mu_e; linarith
        nlinarith [abs_le.mp h1]
      nlinarith [he0.2.2.1, he0.2.2.2, he1.2.2.1]
    have hmul := mul_le_mul_of_nonneg_right hd_ineq hP2_pos.le
    have h1 : (946 / 1000 : ℝ) * ((D i0 : ℝ) / (2 : ℝ) ^ FP_P) * (2 : ℝ) ^ FP_P =
        (946 / 1000 : ℝ) * (D i0 : ℝ) := by field_simp [hP2_pos.ne']
    have h2 : (mu_h ^ 2 * ((D i0 : ℝ) / (2 : ℝ) ^ FP_P) + (D (i0 + 1) : ℝ) / (2 : ℝ) ^ FP_P) * (2 : ℝ) ^ FP_P =
        mu_h ^ 2 * (D i0 : ℝ) + (D (i0 + 1) : ℝ) := by field_simp [hP2_pos.ne']
    change (946 / 1000 : ℝ) * (D i0 : ℝ) ≤ mu_h ^ 2 * (D i0 : ℝ) + (D (i0 + 1) : ℝ)
    linarith only [hmul, h1, h2]
  · intro j hj
    let i0 := a + j
    have hi0_hi : i0 < hi := by omega
    have hi1_hi : i0 + 1 < hi := by omega
    have hi0 : i0 < k := by omega
    have hi1 : i0 + 1 < k := by omega
    have he0 := hD_err i0 hi0_hi
    have he1 := hD_err (i0 + 1) hi1_hi
    have hlovQ := hinv.hlov i0 hi1_hi (by omega)
    have hlovR : (gsSqQ R i0 hi0 : ℝ) ≤ (287 / 200 : ℝ) * (gsSqQ R (i0 + 1) hi1 : ℝ) := by
      have h1 : (gsSqQ R i0 hi0 : ℝ) ≤ (alpha : ℝ) * (gsSqQ R (i0 + 1) hi1 : ℝ) := by
        exact_mod_cast hlovQ
      have hg1_nn : (0 : ℝ) ≤ (gsSqQ R (i0 + 1) hi1 : ℝ) := by
        exact_mod_cast (bStar_props R hinv.hdet (i0 + 1) hi1).2.1.le
      nlinarith
    have hd_ineq : (D i0 : ℝ) / (2 : ℝ) ^ FP_P ≤ (1439 / 1000 : ℝ) * ((D (i0 + 1) : ℝ) / (2 : ℝ) ^ FP_P) := by
      have hg1_nn : (0 : ℝ) ≤ (gsSqQ R (i0 + 1) hi1 : ℝ) := by
        exact_mod_cast (bStar_props R hinv.hdet (i0 + 1) hi1).2.1.le
      nlinarith [he0.2.2.2, he1.2.2.1]
    have hmul := mul_le_mul_of_nonneg_right hd_ineq hP2_pos.le
    have h1 : (D i0 : ℝ) / (2 : ℝ) ^ FP_P * (2 : ℝ) ^ FP_P = (D i0 : ℝ) := by field_simp [hP2_pos.ne']
    have h2 : (1439 / 1000 : ℝ) * ((D (i0 + 1) : ℝ) / (2 : ℝ) ^ FP_P) * (2 : ℝ) ^ FP_P =
        (1439 / 1000 : ℝ) * (D (i0 + 1) : ℝ) := by field_simp [hP2_pos.ne']
    change (D i0 : ℝ) ≤ (1439 / 1000 : ℝ) * (D (i0 + 1) : ℝ)
    linarith only [hmul, h1, h2]

/-- Extract the global fixed-point 2D LLL invariant for dual enumeration blocks `(fpDualMUQ, fpDualDQ)`. -/
private theorem dual_enum_lll2_glob {k lo hi a stop : Nat} {R : Fin k → Fin k → ℤ}
    {MU : Nat → Nat → Int} {D : Nat → Int} {Cg alpha : ℚ}
    (hlo_a : lo ≤ a) (hstop : stop ≤ hi) (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha)
    (hdD0_pos : (0 : ℝ) < (fpDualDQ (stop - a) D a 0 : ℝ))
    (hpertD : ∀ j < stop - a,
      (999999 / 1000000 : ℝ) * (gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j))) ≤
      (fpDualDQ (stop - a) D a j : ℝ) / (fpDualDQ (stop - a) D a 0 : ℝ))
    (hpertD_ub : ∀ j < stop - a,
      (fpDualDQ (stop - a) D a j : ℝ) / (fpDualDQ (stop - a) D a 0 : ℝ) ≤
      (1000001 / 1000000 : ℝ) * (gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j)))) :
    (∀ j, j + 1 < stop - a → |(fpDualMUQ (stop - a) MU a (j + 1) j : ℝ) / (2 : ℝ) ^ FP_P| ≤ 5015 / 10000) ∧
    (∀ j, j + 1 < stop - a →
      (946 / 1000 : ℝ) * (fpDualDQ (stop - a) D a j : ℝ) ≤
        ((fpDualMUQ (stop - a) MU a (j + 1) j : ℝ) / (2 : ℝ) ^ FP_P) ^ 2 * (fpDualDQ (stop - a) D a j : ℝ) +
          (fpDualDQ (stop - a) D a (j + 1) : ℝ)) ∧
    (∀ j, j + 1 < stop - a →
      (fpDualDQ (stop - a) D a j : ℝ) ≤ (1439 / 1000 : ℝ) * (fpDualDQ (stop - a) D a (j + 1) : ℝ)) := by
  have hhi_k := hinv.hi
  set q := stop - a
  have halpha_leR : (alpha : ℝ) ≤ 287 / 200 := by
    have h : (alpha : ℝ) ≤ ((287 / 200 : ℚ) : ℝ) := by exact_mod_cast hinv.halpha_le
    norm_num at h; exact h
  have hmu_adj_eq : ∀ j, j + 1 < q →
      fpDualMUQ q MU a (j + 1) j = -MU (a + (q - 1 - j)) (a + (q - 1 - (j + 1))) := by
    intro j hj
    unfold fpDualMUQ
    rw [fpDualLInv_eq (by omega)]
    have hIco : Finset.Ico (q - 1 - (j + 1) + 1) (q - 1 - j) = ∅ := by
      apply Finset.Ico_eq_empty; omega
    rw [hIco, Finset.sum_empty, add_zero]
  have hmu_err : ∀ i0 (hi0 : i0 + 1 < hi),
      |(MU (i0 + 1) i0 : ℝ) / (2 : ℝ) ^ FP_P - (gsMuQ R (i0 + 1) i0 (by omega) (by omega) : ℝ)| ≤ 1 / 100000 := by
    intro i0 hi0
    have h1 := hinv.hMU_err (i0 + 1) i0 (by omega) (by omega)
    have hgf_le : gapFac lo i0 Cg ≤ Cg := by unfold gapFac; split_ifs; exact hinv.hC_ge; exact le_rfl
    have hpow : (163 / 50 : ℚ) ^ i0 ≤ (163 / 50 : ℚ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : gapFac lo i0 Cg * ((163 / 50 : ℚ) ^ i0 / (2 : ℚ) ^ FP_P) ≤ 1 / 100000000 := by
      have h2a : gapFac lo i0 Cg * (163 / 50 : ℚ) ^ i0 ≤ Cg * (163 / 50 : ℚ) ^ k :=
        mul_le_mul hgf_le hpow (by positivity) (by linarith [hinv.hC_ge])
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hinv.hP_big, h2a]
    have h3 : |(MU (i0 + 1) i0 : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ R (i0 + 1) i0 (by omega) (by omega)| ≤ 1 / 100000 := by
      have h1' : |(MU (i0 + 1) i0 : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ R (i0 + 1) i0 (by omega) (by omega)| ≤
          152 * (gapFac lo i0 Cg * ((163 / 50 : ℚ) ^ i0 / (2 : ℚ) ^ FP_P)) := by linarith
      linarith
    have h3R : (((|(MU (i0 + 1) i0 : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ R (i0 + 1) i0 (by omega) (by omega)| : ℚ) : ℝ)) ≤
        ((1 / 100000 : ℚ) : ℝ) := by exact_mod_cast h3
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using h3R
  have hinv_alpha : (947 / 1000 : ℝ) ≤ 1 / (alpha : ℝ) + (501 / 1000 : ℝ) ^ 2 := by
    have ha_pos : (0 : ℝ) < (alpha : ℝ) := by
      have : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast hinv.halpha_ge
      linarith
    have hinv_le : (200 / 287 : ℝ) ≤ 1 / (alpha : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) ha_pos]; linarith
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [hmu_adj_eq j hj]
    let i0 := a + (q - 1 - (j + 1))
    have hidx : a + (q - 1 - j) = i0 + 1 := by dsimp [i0]; omega
    rw [hidx]
    have h1 := hmu_err i0 (by dsimp [i0]; omega)
    have h2Q := hinv.hmu (i0 + 1) i0 (by dsimp [i0]; omega) (by omega)
    have h2 : |(gsMuQ R (i0 + 1) i0 (by dsimp [i0]; omega) (by dsimp [i0]; omega) : ℝ)| ≤ 501 / 1000 := by
      have hR : ((|gsMuQ R (i0 + 1) i0 (by dsimp [i0]; omega) (by dsimp [i0]; omega)| : ℚ) : ℝ) ≤ ((501 / 1000 : ℚ) : ℝ) := by
        exact_mod_cast h2Q
      simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using hR
    have hneg : |((-MU (i0 + 1) i0 : Int) : ℝ) / (2 : ℝ) ^ FP_P| =
        |(MU (i0 + 1) i0 : ℝ) / (2 : ℝ) ^ FP_P| := by
      rw [Int.cast_neg, neg_div, abs_neg]
    rw [hneg]
    have htri := abs_sub_abs_le_abs_sub ((MU (i0 + 1) i0 : ℝ) / (2 : ℝ) ^ FP_P)
      (gsMuQ R (i0 + 1) i0 (by dsimp [i0]; omega) (by dsimp [i0]; omega) : ℝ)
    linarith
  · intro j hj
    rw [hmu_adj_eq j hj]
    let i0 := a + (q - 1 - (j + 1))
    have hi0_hi : i0 < hi := by dsimp [i0]; omega
    have hi1_hi : i0 + 1 < hi := by dsimp [i0]; omega
    have hi0 : i0 < k := by omega
    have hi1 : i0 + 1 < k := by omega
    have hidx : a + (q - 1 - j) = i0 + 1 := by dsimp [i0]; omega
    have hglast_pos : (0 : ℝ) < gsSqR R (a + (q - 1)) := gsSqR_pos R hinv.hdet (by omega)
    have hg0_pos : (0 : ℝ) < (gsSqQ R i0 hi0 : ℝ) := by exact_mod_cast (bStar_props R hinv.hdet i0 hi0).2.1
    have hg1_pos : (0 : ℝ) < (gsSqQ R (i0 + 1) hi1 : ℝ) := by exact_mod_cast (bStar_props R hinv.hdet (i0 + 1) hi1).2.1
    have hmu_e := hmu_err i0 hi1_hi
    have hmu_bQ := hinv.hmu (i0 + 1) i0 hi1_hi (by omega)
    have hmu_b : |(gsMuQ R (i0 + 1) i0 hi1 hi0 : ℝ)| ≤ 501 / 1000 := by
      have hR : ((|gsMuQ R (i0 + 1) i0 hi1 hi0| : ℚ) : ℝ) ≤ ((501 / 1000 : ℚ) : ℝ) := by exact_mod_cast hmu_bQ
      simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using hR
    have hlovQ := hinv.hlov_mu i0 hi1_hi (by dsimp [i0]; omega)
    have hlovR : (1 / (alpha : ℝ) + (501 / 1000 : ℝ) ^ 2) * (gsSqQ R i0 hi0 : ℝ) ≤
        (gsSqQ R (i0 + 1) hi1 : ℝ) + (gsMuQ R (i0 + 1) i0 hi1 hi0 : ℝ) ^ 2 * (gsSqQ R i0 hi0 : ℝ) := by
      have hR : (((1 / alpha + (501 / 1000 : ℚ) ^ 2) * gsSqQ R i0 hi0 : ℚ) : ℝ) ≤
          ((gsSqQ R (i0 + 1) hi1 + (gsMuQ R (i0 + 1) i0 hi1 hi0) ^ 2 * gsSqQ R i0 hi0 : ℚ) : ℝ) := by
        exact_mod_cast hlovQ
      simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using hR
    set mu_e : ℝ := (gsMuQ R (i0 + 1) i0 hi1 hi0 : ℝ)
    set mu_h : ℝ := (MU (i0 + 1) i0 : ℝ) / (2 : ℝ) ^ FP_P
    have hmu_sq : mu_e ^ 2 ≤ mu_h ^ 2 + 1 / 10000 := by
      have hle1 := (abs_le.mp hmu_e).1; have hle2 := (abs_le.mp hmu_e).2
      have hle3 := (abs_le.mp hmu_b).1; have hle4 := (abs_le.mp hmu_b).2
      nlinarith
    have hlov_hat : (9469 / 10000 : ℝ) * (gsSqQ R i0 hi0 : ℝ) ≤
        (gsSqQ R (i0 + 1) hi1 : ℝ) + mu_h ^ 2 * (gsSqQ R i0 hi0 : ℝ) := by nlinarith
    have hfac_pos : 0 < gsSqR R (a + (q - 1)) / ((gsSqQ R i0 hi0 : ℝ) * (gsSqQ R (i0 + 1) hi1 : ℝ)) :=
      div_pos hglast_pos (mul_pos hg0_pos hg1_pos)
    have hlov_dual : (9469 / 10000 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) ≤
        (gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - (j + 1)))) +
          mu_h ^ 2 * (gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) := by
      have hm := mul_le_mul_of_nonneg_right hlov_hat hfac_pos.le
      rw [hidx, gsSqR_eq R hi1]
      change (9469 / 10000 : ℝ) * (gsSqR R (a + (q - 1)) / (gsSqQ R (i0 + 1) hi1 : ℝ)) ≤
        gsSqR R (a + (q - 1)) / gsSqR R i0 + mu_h ^ 2 * (gsSqR R (a + (q - 1)) / (gsSqQ R (i0 + 1) hi1 : ℝ))
      rw [gsSqR_eq R hi0]
      have h1 : (9469 / 10000 : ℝ) * (gsSqQ R i0 hi0 : ℝ) *
          (gsSqR R (a + (q - 1)) / ((gsSqQ R i0 hi0 : ℝ) * (gsSqQ R (i0 + 1) hi1 : ℝ))) =
          (9469 / 10000 : ℝ) * (gsSqR R (a + (q - 1)) / (gsSqQ R (i0 + 1) hi1 : ℝ)) := by
        field_simp [hg0_pos.ne', hg1_pos.ne']
      have h2 : ((gsSqQ R (i0 + 1) hi1 : ℝ) + mu_h ^ 2 * (gsSqQ R i0 hi0 : ℝ)) *
          (gsSqR R (a + (q - 1)) / ((gsSqQ R i0 hi0 : ℝ) * (gsSqQ R (i0 + 1) hi1 : ℝ))) =
          gsSqR R (a + (q - 1)) / (gsSqQ R i0 hi0 : ℝ) +
          mu_h ^ 2 * (gsSqR R (a + (q - 1)) / (gsSqQ R (i0 + 1) hi1 : ℝ)) := by
        field_simp [hg0_pos.ne', hg1_pos.ne']
      linarith only [hm, h1, h2]
    have hp0_lb := hpertD j (by omega)
    have hp0_ub := hpertD_ub j (by omega)
    have hp1_lb := hpertD (j + 1) hj
    have hmu_h_le : mu_h ^ 2 ≤ 1 := by
      have h1 : |mu_h| ≤ 502 / 1000 := by
        have := abs_sub_abs_le_abs_sub mu_h mu_e; linarith
      nlinarith [abs_le.mp h1]
    have hdd_ineq : (946 / 1000 : ℝ) * ((fpDualDQ q D a j : ℝ) / (fpDualDQ q D a 0 : ℝ)) ≤
        mu_h ^ 2 * ((fpDualDQ q D a j : ℝ) / (fpDualDQ q D a 0 : ℝ)) +
          (fpDualDQ q D a (j + 1) : ℝ) / (fpDualDQ q D a 0 : ℝ) := by
      have hmu_h_nn : 0 ≤ mu_h ^ 2 := sq_nonneg mu_h
      nlinarith [hp0_lb, hp0_ub, hp1_lb, hlov_dual]
    have hmul := mul_le_mul_of_nonneg_right hdd_ineq hdD0_pos.le
    have h1 : (946 / 1000 : ℝ) * ((fpDualDQ q D a j : ℝ) / (fpDualDQ q D a 0 : ℝ)) * (fpDualDQ q D a 0 : ℝ) =
        (946 / 1000 : ℝ) * (fpDualDQ q D a j : ℝ) := by field_simp [hdD0_pos.ne']
    have h2 : (mu_h ^ 2 * ((fpDualDQ q D a j : ℝ) / (fpDualDQ q D a 0 : ℝ)) +
        (fpDualDQ q D a (j + 1) : ℝ) / (fpDualDQ q D a 0 : ℝ)) * (fpDualDQ q D a 0 : ℝ) =
        mu_h ^ 2 * (fpDualDQ q D a j : ℝ) + (fpDualDQ q D a (j + 1) : ℝ) := by field_simp [hdD0_pos.ne']
    have hsq_eq : (((-MU (a + (q - 1 - j)) (a + (q - 1 - (j + 1))) : Int) : ℝ) / (2 : ℝ) ^ FP_P) ^ 2 = mu_h ^ 2 := by
      dsimp only [mu_h]; rw [hidx, Int.cast_neg, neg_div, neg_sq]
    rw [hsq_eq]
    linarith only [hmul, h1, h2]
  · intro j hj
    let i0 := a + (q - 1 - (j + 1))
    have hi0_hi : i0 < hi := by dsimp [i0]; omega
    have hi1_hi : i0 + 1 < hi := by dsimp [i0]; omega
    have hi0 : i0 < k := by omega
    have hi1 : i0 + 1 < k := by omega
    have hidx : a + (q - 1 - j) = i0 + 1 := by dsimp [i0]; omega
    have hglast_pos : (0 : ℝ) < gsSqR R (a + (q - 1)) := gsSqR_pos R hinv.hdet (by omega)
    have hg0_pos : (0 : ℝ) < (gsSqQ R i0 hi0 : ℝ) := by exact_mod_cast (bStar_props R hinv.hdet i0 hi0).2.1
    have hg1_pos : (0 : ℝ) < (gsSqQ R (i0 + 1) hi1 : ℝ) := by exact_mod_cast (bStar_props R hinv.hdet (i0 + 1) hi1).2.1
    have hlovR : (gsSqQ R i0 hi0 : ℝ) ≤ (287 / 200 : ℝ) * (gsSqQ R (i0 + 1) hi1 : ℝ) := by
      have h1 : (gsSqQ R i0 hi0 : ℝ) ≤ (alpha : ℝ) * (gsSqQ R (i0 + 1) hi1 : ℝ) := by
        exact_mod_cast hinv.hlov i0 hi1_hi (by dsimp [i0]; omega)
      nlinarith
    have hfac_pos : 0 < gsSqR R (a + (q - 1)) / ((gsSqQ R i0 hi0 : ℝ) * (gsSqQ R (i0 + 1) hi1 : ℝ)) :=
      div_pos hglast_pos (mul_pos hg0_pos hg1_pos)
    have hrat_dual : gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)) ≤
        (287 / 200 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - (j + 1)))) := by
      have hm := mul_le_mul_of_nonneg_right hlovR hfac_pos.le
      rw [hidx, gsSqR_eq R hi1]
      change gsSqR R (a + (q - 1)) / (gsSqQ R (i0 + 1) hi1 : ℝ) ≤
        (287 / 200 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R i0)
      rw [gsSqR_eq R hi0]
      have h1 : (gsSqQ R i0 hi0 : ℝ) *
          (gsSqR R (a + (q - 1)) / ((gsSqQ R i0 hi0 : ℝ) * (gsSqQ R (i0 + 1) hi1 : ℝ))) =
          gsSqR R (a + (q - 1)) / (gsSqQ R (i0 + 1) hi1 : ℝ) := by field_simp [hg0_pos.ne', hg1_pos.ne']
      have h2 : (287 / 200 : ℝ) * (gsSqQ R (i0 + 1) hi1 : ℝ) *
          (gsSqR R (a + (q - 1)) / ((gsSqQ R i0 hi0 : ℝ) * (gsSqQ R (i0 + 1) hi1 : ℝ))) =
          (287 / 200 : ℝ) * (gsSqR R (a + (q - 1)) / (gsSqQ R i0 hi0 : ℝ)) := by field_simp [hg0_pos.ne', hg1_pos.ne']
      linarith only [hm, h1, h2]
    have hp0_ub := hpertD_ub j (by omega)
    have hp1_lb := hpertD (j + 1) hj
    have hdd_ineq : (fpDualDQ q D a j : ℝ) / (fpDualDQ q D a 0 : ℝ) ≤
        (1439 / 1000 : ℝ) * ((fpDualDQ q D a (j + 1) : ℝ) / (fpDualDQ q D a 0 : ℝ)) := by
      have hdg1_pos : 0 ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - (j + 1))) :=
        div_nonneg hglast_pos.le (gsSqR_pos R hinv.hdet (by omega)).le
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hdd_ineq hdD0_pos.le
    have h1 : (fpDualDQ q D a j : ℝ) / (fpDualDQ q D a 0 : ℝ) * (fpDualDQ q D a 0 : ℝ) = (fpDualDQ q D a j : ℝ) := by
      field_simp [hdD0_pos.ne']
    have h2 : (1439 / 1000 : ℝ) * ((fpDualDQ q D a (j + 1) : ℝ) / (fpDualDQ q D a 0 : ℝ)) * (fpDualDQ q D a 0 : ℝ) =
        (1439 / 1000 : ℝ) * (fpDualDQ q D a (j + 1) : ℝ) := by field_simp [hdD0_pos.ne']
    linarith only [hmul, h1, h2]

-- =====================================================================
-- 5b. Local `FP192` Enumeration Bridge Helpers (`fpTerm` -> `u`, tails, `hex_lt_loc`, slack bounds)
-- =====================================================================

private theorem fpTerm_lt_sq_bound {P : Nat} {Dr sj xr B : Int}
    (hDr : 0 < Dr) (hlt : fpTerm P Dr sj xr < B) :
    ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 < (B : ℝ) / (Dr : ℝ) + 1 / (2 : ℝ) ^ P := by
  have h2P_posI : (0 : Int) < (2 : Int) ^ P := by positivity
  have h2P_posR : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  set u := sj + xr * (2 : Int) ^ P
  have h1 : ((u * u) / (2 : Int) ^ P) * Dr < B * (2 : Int) ^ P :=
    (Int.ediv_lt_iff_lt_mul h2P_posI).mp hlt
  have h1R : (((u * u) / (2 : Int) ^ P : Int) : ℝ) * (Dr : ℝ) < (B : ℝ) * (2 : ℝ) ^ P := by
    exact_mod_cast h1
  have hdiv := (int_ediv_pow2_bounds (u * u) P).2
  have hdivR : (u : ℝ) ^ 2 / (2 : ℝ) ^ P - 1 < (((u * u) / (2 : Int) ^ P : Int) : ℝ) := by
    have hI : (u : ℝ) * (u : ℝ) - (2 : ℝ) ^ P < (((u * u) / (2 : Int) ^ P : Int) : ℝ) * (2 : ℝ) ^ P := by
      exact_mod_cast (by linarith : u * u - (2 : Int) ^ P < ((u * u) / (2 : Int) ^ P) * (2 : Int) ^ P)
    have h2 := (div_lt_iff₀ h2P_posR).mpr hI
    rw [sub_div, div_self h2P_posR.ne', ← sq] at h2
    exact h2
  have h2R : ((u : ℝ) ^ 2 / (2 : ℝ) ^ P - 1) * (Dr : ℝ) < (B : ℝ) * (2 : ℝ) ^ P :=
    lt_trans (mul_lt_mul_of_pos_right hdivR hDrR) h1R
  have h3R : (u : ℝ) ^ 2 / (2 : ℝ) ^ P < (B : ℝ) * (2 : ℝ) ^ P / (Dr : ℝ) + 1 := by
    have := (lt_div_iff₀ hDrR).mpr h2R
    linarith
  have h4R : ((u : ℝ) / (2 : ℝ) ^ P) ^ 2 < (B : ℝ) / (Dr : ℝ) + 1 / (2 : ℝ) ^ P := by
    have h := div_lt_div_of_pos_right h3R h2P_posR
    have hL : (u : ℝ) ^ 2 / (2 : ℝ) ^ P / (2 : ℝ) ^ P = ((u : ℝ) / (2 : ℝ) ^ P) ^ 2 := by
      field_simp [h2P_posR.ne']
    have hR : ((B : ℝ) * (2 : ℝ) ^ P / (Dr : ℝ) + 1) / (2 : ℝ) ^ P = (B : ℝ) / (Dr : ℝ) + 1 / (2 : ℝ) ^ P := by
      field_simp [h2P_posR.ne', hDrR.ne']
    linarith
  have hu_eq : (u : ℝ) / (2 : ℝ) ^ P = (xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P := by
    dsimp only [u]; push_cast; field_simp [h2P_posR.ne']; ring
  rwa [hu_eq] at h4R

private theorem fpTailRho_term_lt {P a r q u : Nat} {MU : Nat → Nat → Int} {D : Nat → Int}
    {x : Nat → Int} {B : Int}
    (hD_pos : ∀ j < q, 0 < D (a + j)) (hu1 : r < u) (hu2 : u < q)
    (htail : fpTailRho P MU D a (r + 1) q x < B) :
    fpTerm P (D (a + u)) (fpSj MU a u q x) (x u) < B := by
  have hmem : u ∈ Finset.Ico (r + 1) q := Finset.mem_Ico.mpr ⟨by omega, hu2⟩
  have hle : fpTerm P (D (a + u)) (fpSj MU a u q x) (x u) ≤ fpTailRho P MU D a (r + 1) q x :=
    Finset.single_le_sum (fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)) hmem
  omega

private theorem fpRho_term_lt {P a q u : Nat} {MU : Nat → Nat → Int} {D : Nat → Int}
    {x : Nat → Int} {B : Int}
    (hD_pos : ∀ j < q, 0 < D (a + j)) (hu : u < q)
    (hrho : fpRho P MU D a q x < B) :
    fpTerm P (D (a + u)) (fpSj MU a u q x) (x u) < B := by
  have hmem : u ∈ Finset.Ico 0 q := Finset.mem_Ico.mpr ⟨Nat.zero_le _, hu⟩
  have hle : fpTerm P (D (a + u)) (fpSj MU a u q x) (x u) ≤ fpRho P MU D a q x :=
    Finset.single_le_sum (fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)) hmem
  omega

private theorem muLoc_div_pow192_le {a t u : Nat} {MU : Nat → Nat → Int}
    (hmu : |(MU (a + t) (a + u) : ℝ) / (2 : ℝ) ^ FP_P| ≤ 5015 / 10000) :
    |(muLoc 46 MU a t u : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ 502 / 1000 := by
  have h2_192 : (0 : ℝ) < (2 : ℝ) ^ FP_ENUM_P := by positivity
  have h2_sh : (0 : ℝ) < (2 : ℝ) ^ (64 * 43) := by positivity
  have hpow : (2 : ℝ) ^ FP_P = (2 : ℝ) ^ FP_ENUM_P * (2 : ℝ) ^ (64 * 43) := by
    unfold FP_P FP_ENUM_P; rw [← pow_add]
  obtain ⟨h0, h1⟩ := int_ediv_pow2_bounds (MU (a + t) (a + u)) (64 * 43)
  have hdiff : |(muLoc 46 MU a t u : ℝ) / (2 : ℝ) ^ FP_ENUM_P - (MU (a + t) (a + u) : ℝ) / (2 : ℝ) ^ FP_P| ≤
      1 / (2 : ℝ) ^ FP_ENUM_P := by
    have h0R : (0 : ℝ) ≤ (MU (a + t) (a + u) : ℝ) - (muLoc 46 MU a t u : ℝ) * (2 : ℝ) ^ (64 * 43) := by
      unfold muLoc FP_ENUM_P_WORDS; exact_mod_cast h0
    have h1R : (MU (a + t) (a + u) : ℝ) - (muLoc 46 MU a t u : ℝ) * (2 : ℝ) ^ (64 * 43) < (2 : ℝ) ^ (64 * 43) := by
      unfold muLoc FP_ENUM_P_WORDS; exact_mod_cast h1
    rw [abs_le, hpow]
    have hd0 := div_nonneg h0R (mul_pos h2_192 h2_sh).le
    have hd1 := div_lt_div_of_pos_right h1R (mul_pos h2_192 h2_sh)
    have heq1 : ((MU (a + t) (a + u) : ℝ) - (muLoc 46 MU a t u : ℝ) * (2 : ℝ) ^ (64 * 43)) /
        ((2 : ℝ) ^ FP_ENUM_P * (2 : ℝ) ^ (64 * 43)) =
        (MU (a + t) (a + u) : ℝ) / ((2 : ℝ) ^ FP_ENUM_P * (2 : ℝ) ^ (64 * 43)) -
        (muLoc 46 MU a t u : ℝ) / (2 : ℝ) ^ FP_ENUM_P := by field_simp [h2_192.ne', h2_sh.ne']
    have heq2 : (2 : ℝ) ^ (64 * 43) / ((2 : ℝ) ^ FP_ENUM_P * (2 : ℝ) ^ (64 * 43)) = 1 / (2 : ℝ) ^ FP_ENUM_P := by
      field_simp [h2_192.ne', h2_sh.ne']
    rw [heq1] at hd0 hd1; rw [heq2] at hd1
    constructor <;> linarith
  have hsmall : (1 : ℝ) / (2 : ℝ) ^ FP_ENUM_P ≤ 1 / 10000 := by
    unfold FP_ENUM_P; norm_num
  have htri := abs_sub_abs_le_abs_sub ((muLoc 46 MU a t u : ℝ) / (2 : ℝ) ^ FP_ENUM_P)
    ((MU (a + t) (a + u) : ℝ) / (2 : ℝ) ^ FP_P)
  linarith

private theorem fpSj_loc_glob_diff {a r q : Nat} {MU : Nat → Nat → Int} {x : Nat → Int} :
    |(fpSj MU a r q x : ℝ) / (2 : ℝ) ^ FP_P - (fpSj (muLoc 46 MU a) 0 r q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤
      (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)|) / (2 : ℝ) ^ FP_ENUM_P := by
  have h2_192 : (0 : ℝ) < (2 : ℝ) ^ FP_ENUM_P := by positivity
  have h2_sh : (0 : ℝ) < (2 : ℝ) ^ (64 * 43) := by positivity
  have hpow : (2 : ℝ) ^ FP_P = (2 : ℝ) ^ FP_ENUM_P * (2 : ℝ) ^ (64 * 43) := by
    unfold FP_P FP_ENUM_P; rw [← pow_add]
  unfold fpSj
  push_cast
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  simp only [Nat.zero_add]
  have hrew : (x t : ℝ) * (MU (a + t) (a + r) : ℝ) / (2 : ℝ) ^ FP_P -
      (x t : ℝ) * (muLoc 46 MU a t r : ℝ) / (2 : ℝ) ^ FP_ENUM_P =
      (x t : ℝ) * ((MU (a + t) (a + r) : ℝ) / (2 : ℝ) ^ FP_P - (muLoc 46 MU a t r : ℝ) / (2 : ℝ) ^ FP_ENUM_P) := by
    ring
  rw [hrew, abs_mul]
  have hdiff : |(MU (a + t) (a + r) : ℝ) / (2 : ℝ) ^ FP_P - (muLoc 46 MU a t r : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤
      1 / (2 : ℝ) ^ FP_ENUM_P := by
    obtain ⟨h0, h1⟩ := int_ediv_pow2_bounds (MU (a + t) (a + r)) (64 * 43)
    have h0R : (0 : ℝ) ≤ (MU (a + t) (a + r) : ℝ) - (muLoc 46 MU a t r : ℝ) * (2 : ℝ) ^ (64 * 43) := by
      unfold muLoc FP_ENUM_P_WORDS; exact_mod_cast h0
    have h1R : (MU (a + t) (a + r) : ℝ) - (muLoc 46 MU a t r : ℝ) * (2 : ℝ) ^ (64 * 43) < (2 : ℝ) ^ (64 * 43) := by
      unfold muLoc FP_ENUM_P_WORDS; exact_mod_cast h1
    rw [abs_le, hpow]
    have hd0 := div_nonneg h0R (mul_pos h2_192 h2_sh).le
    have hd1 := div_lt_div_of_pos_right h1R (mul_pos h2_192 h2_sh)
    have heq1 : ((MU (a + t) (a + r) : ℝ) - (muLoc 46 MU a t r : ℝ) * (2 : ℝ) ^ (64 * 43)) /
        ((2 : ℝ) ^ FP_ENUM_P * (2 : ℝ) ^ (64 * 43)) =
        (MU (a + t) (a + r) : ℝ) / ((2 : ℝ) ^ FP_ENUM_P * (2 : ℝ) ^ (64 * 43)) -
        (muLoc 46 MU a t r : ℝ) / (2 : ℝ) ^ FP_ENUM_P := by field_simp [h2_192.ne', h2_sh.ne']
    have heq2 : (2 : ℝ) ^ (64 * 43) / ((2 : ℝ) ^ FP_ENUM_P * (2 : ℝ) ^ (64 * 43)) = 1 / (2 : ℝ) ^ FP_ENUM_P := by
      field_simp [h2_192.ne', h2_sh.ne']
    rw [heq1] at hd0 hd1; rw [heq2] at hd1
    constructor <;> linarith
  calc |(x t : ℝ)| * |(MU (a + t) (a + r) : ℝ) / (2 : ℝ) ^ FP_P - (muLoc 46 MU a t r : ℝ) / (2 : ℝ) ^ FP_ENUM_P|
      ≤ |(x t : ℝ)| * (1 / (2 : ℝ) ^ FP_ENUM_P) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = |(x t : ℝ)| / (2 : ℝ) ^ FP_ENUM_P := by ring

private theorem d_ratio_le_pow161_of_unclamped {sh_D a r : Nat} {D : Nat → Int}
    (hDa_pos : 0 < D a)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hcl : dLoc sh_D D a r < (2 : Int) ^ 352) :
    (D (a + r) : ℝ) / (D a : ℝ) ≤ (2 : ℝ) ^ 161 := by
  have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast hDa_pos
  have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
  have h0R : (2 : ℝ) ^ 192 ≤ (dLoc sh_D D a 0 : ℝ) := by
    have h : (((2 : Int) ^ 192 : Int) : ℝ) ≤ (dLoc sh_D D a 0 : ℝ) := by exact_mod_cast hlb0
    simpa only [Int.cast_pow, Int.cast_ofNat] using h
  have hDa_ge : (2 : ℝ) ^ 192 * (2 : ℝ) ^ (64 * sh_D) ≤ (D a : ℝ) := by
    have h := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := 0)).2
    rw [Nat.add_zero] at h; exact (le_div_iff₀ h2sh).mp (h0R.trans h)
  have hDr_lt : (D (a + r) : ℝ) < (2 : ℝ) ^ 353 * (2 : ℝ) ^ (64 * sh_D) := by
    have h := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := r)).1
    have hclR : (dLoc sh_D D a r : ℝ) < (2 : ℝ) ^ 352 := by
      have h' : (dLoc sh_D D a r : ℝ) < (((2 : Int) ^ 352 : Int) : ℝ) := by exact_mod_cast hcl
      simpa only [Int.cast_pow, Int.cast_ofNat] using h'
    have h2_352 : (1 : ℝ) < (2 : ℝ) ^ 352 := one_lt_pow₀ (by norm_num) (by decide)
    have h2_353 : (2 : ℝ) ^ 353 = (2 : ℝ) ^ 352 + (2 : ℝ) ^ 352 := by
      rw [show (353 : Nat) = 1 + 352 by rfl, pow_add, pow_one, two_mul]
    have hdiv : (D (a + r) : ℝ) / (2 : ℝ) ^ (64 * sh_D) < (2 : ℝ) ^ 353 := by
      rw [h2_353]
      exact (sub_lt_iff_lt_add.mp h).trans (add_lt_add hclR h2_352)
    exact (div_lt_iff₀ h2sh).mp hdiv
  rw [div_le_iff₀ hDaR]
  have hpow : (2 : ℝ) ^ 353 = (2 : ℝ) ^ 161 * (2 : ℝ) ^ 192 := by rw [← pow_add]
  exact le_of_lt <| calc (D (a + r) : ℝ)
      < (2 : ℝ) ^ 353 * (2 : ℝ) ^ (64 * sh_D) := hDr_lt
    _ = (2 : ℝ) ^ 161 * ((2 : ℝ) ^ 192 * (2 : ℝ) ^ (64 * sh_D)) := by rw [hpow, mul_assoc]
    _ ≤ (2 : ℝ) ^ 161 * (D a : ℝ) := mul_le_mul_of_nonneg_left hDa_ge (by positivity)

private theorem gammaBarCENum144_mono' {m1 m2 : Nat} (h1 : 2 ≤ m1) (h12 : m1 ≤ m2) (h2 : m2 ≤ 144) :
    gammaBarCENum144 m1 ≤ gammaBarCENum144 m2 := by
  have hall : ∀ a ∈ List.range 145, ∀ b ∈ List.range 145,
      (2 ≤ a ∧ a ≤ b) → gammaBarCENum144 a ≤ gammaBarCENum144 b := by decide
  exact hall m1 (List.mem_range.mpr (by omega)) m2 (List.mem_range.mpr (by omega)) ⟨h1, h12⟩

private theorem primal_local_tail_ok {sh_D a q : Nat} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hqK : q ≤ FP_MAX_Q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lo : ∀ j < q, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ))
    (hmu : ∀ i j, i < q → j < i → |(MU (a + i) (a + j) : ℝ) / (2 : ℝ) ^ FP_P| ≤ 5015 / 10000)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256) :
    ∀ r < q, ∀ x : Nat → Int,
      fpTailRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (r + 1) q x < fpRem0 (dLocClamp sh_D D a 0) →
      (∀ t, r < t → t < q → |x t| < (2 : Int) ^ 102) ∧
      (∑ t ∈ Finset.Ico (r + 1) q, |x t| * |muLoc 46 MU a t r|) < (2 : Int) ^ 310 := by
  intro r hrq x htail
  have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
  have hd_pos : ∀ j < q, 0 < dLocClamp sh_D D a j := fun j hj =>
    lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo j hj))
  have hrem_lt : fpRem0 (dLocClamp sh_D D a 0) < (2 : Int) ^ 14 * dLocClamp sh_D D a 0 :=
    dLocClamp_rem0_ratio hlb0 hub0 (by simpa only [Nat.add_zero] using hD_lo 0 (by omega))
  have hu_le : ∀ u, r < u → u < q →
      |(x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ 129 := by
    intro u hu1 hu2
    have htm := fpTailRho_term_lt (P := FP_ENUM_P) (a := 0) (fun j hj => by simpa only [Nat.zero_add] using hd_pos j hj)
      hu1 hu2 htail
    simp only [Nat.zero_add] at htm
    have hsq := fpTerm_lt_sq_bound (hd_pos u hu2) htm
    have hrat := dLocClamp_rem0_ratio hlb0 hub0 (hD_lo u hu2)
    have hdiv_lt : (fpRem0 (dLocClamp sh_D D a 0) : ℝ) / (dLocClamp sh_D D a u : ℝ) < (2 : ℝ) ^ 14 := by
      rw [div_lt_iff₀ (by exact_mod_cast hd_pos u hu2)]; exact_mod_cast hrat
    have h1 : ((x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P) ^ 2 ≤ (129 : ℝ) ^ 2 := by
      have h2 : (1 : ℝ) / (2 : ℝ) ^ FP_ENUM_P ≤ 1 := by unfold FP_ENUM_P; norm_num
      linarith [show (2 : ℝ) ^ 14 + 1 ≤ (129 : ℝ) ^ 2 by norm_num]
    nlinarith [sq_abs ((x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P), abs_nonneg ((x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P)]
  -- Backward induction on `d = q - 1 - u`: `|(x u : ℝ)| ≤ 129 * (1502 / 1000) ^ (q - 1 - u)`
  have hx_ind : ∀ d, ∀ u, r < u → u < q → q - 1 - u = d →
      |(x u : ℝ)| ≤ 129 * (1502 / 1000 : ℝ) ^ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hu1 hu2 hd
      have h1 := hu_le u hu1 hu2
      have hsj_le : |(fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤
          (502 / 1000 : ℝ) * ∑ t ∈ Finset.Ico (u + 1) q, |(x t : ℝ)| := by
        unfold fpSj; push_cast; rw [Finset.sum_div, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        simp only [Nat.zero_add]
        rw [mul_div_assoc, abs_mul]
        have hm := muLoc_div_pow192_le (hmu t u ht2 (by omega))
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
      have hsum_le : ∑ t ∈ Finset.Ico (u + 1) q, |(x t : ℝ)| ≤
          129 * ∑ j ∈ Finset.range d, (1502 / 1000 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        have hbij : ∑ t ∈ Finset.Ico (u + 1) q, 129 * (1502 / 1000 : ℝ) ^ (q - 1 - t) =
            ∑ j ∈ Finset.range d, 129 * (1502 / 1000 : ℝ) ^ j :=
          Finset.sum_bij (fun t _ => q - 1 - t)
            (fun t ht => Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp ht).1; have := (Finset.mem_Ico.mp ht).2; omega))
            (fun t1 ht1 t2 ht2 h => by have := (Finset.mem_Ico.mp ht1).2; have := (Finset.mem_Ico.mp ht2).2; omega)
            (fun j hj => ⟨q - 1 - j, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hj; omega, by have := Finset.mem_range.mp hj; omega⟩, by have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ => rfl)
        rw [← hbij]
        exact Finset.sum_le_sum fun t ht =>
          ih (q - 1 - t) (by have := (Finset.mem_Ico.mp ht).1; have := (Finset.mem_Ico.mp ht).2; omega)
            t (by have := (Finset.mem_Ico.mp ht).1; omega) (Finset.mem_Ico.mp ht).2 rfl
      have hgeom : (502 / 1000 : ℝ) * ∑ j ∈ Finset.range d, (1502 / 1000 : ℝ) ^ j =
          (1502 / 1000 : ℝ) ^ d - 1 := by
        have h := geom_sum_mul (1502 / 1000 : ℝ) d
        linarith
      have htri := abs_sub_abs_le_abs_sub (x u : ℝ) (-((fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P))
      rw [sub_neg_eq_add, abs_neg] at htri
      have hbound : |(x u : ℝ)| ≤ 129 + (502 / 1000 : ℝ) * (129 * ∑ j ∈ Finset.range d, (1502 / 1000 : ℝ) ^ j) := by
        nlinarith [h1, hsj_le, hsum_le, htri]
      linarith [show 129 + (502 / 1000 : ℝ) * (129 * ∑ j ∈ Finset.range d, (1502 / 1000 : ℝ) ^ j) =
        129 * (1502 / 1000 : ℝ) ^ d by linarith]
  have hx_bnd : ∀ t, r < t → t < q → |x t| < (2 : Int) ^ 102 := fun t ht1 ht2 => by
    have h1 := hx_ind (q - 1 - t) t ht1 ht2 rfl
    have hpow : (1502 / 1000 : ℝ) ^ (q - 1 - t) ≤ (1502 / 1000 : ℝ) ^ 159 :=
      pow_le_pow_right₀ (by norm_num) (by unfold FP_MAX_Q at hqK; omega)
    have hnum : 129 * (1502 / 1000 : ℝ) ^ 159 < (2 : ℝ) ^ 102 := by norm_num
    have hltR : ((|x t| : Int) : ℝ) < (((2 : Int) ^ 102 : Int) : ℝ) := by
      push_cast; linarith
    exact Int.cast_lt.mp hltR
  refine ⟨hx_bnd, ?_⟩
  have hmu_int : ∀ t, r < t → t < q → |muLoc 46 MU a t r| ≤ (2 : Int) ^ 192 := fun t ht1 ht2 => by
    have hm := muLoc_div_pow192_le (hmu t r ht2 ht1)
    have hR : (|muLoc 46 MU a t r| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_ENUM_P := by
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ FP_ENUM_P)).mp (by simpa [abs_div] using hm)
      exact h2
    have hR2 : ((|muLoc 46 MU a t r| : Int) : ℝ) ≤ (((2 : Int) ^ 192 : Int) : ℝ) := by
      unfold FP_ENUM_P at hR; push_cast; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 192 by positivity]
    exact Int.cast_le.mp hR2
  calc ∑ t ∈ Finset.Ico (r + 1) q, |x t| * |muLoc 46 MU a t r|
      ≤ ∑ _t ∈ Finset.Ico (r + 1) q, (2 : Int) ^ 102 * (2 : Int) ^ 192 :=
        Finset.sum_le_sum fun t ht => by
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          exact mul_le_mul (hx_bnd t (by omega) ht2).le (hmu_int t (by omega) ht2) (abs_nonneg _) (by positivity)
    _ = ((Finset.Ico (r + 1) q).card : Int) * ((2 : Int) ^ 102 * (2 : Int) ^ 192) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ < (2 : Int) ^ 310 := by
        have hcard : ((Finset.Ico (r + 1) q).card : Int) ≤ 160 := by
          rw [Nat.card_Ico]; unfold FP_MAX_Q at hqK; exact_mod_cast (by omega : q - (r + 1) ≤ 160)
        have h1 : ((Finset.Ico (r + 1) q).card : Int) * ((2 : Int) ^ 102 * (2 : Int) ^ 192) ≤
            160 * ((2 : Int) ^ 102 * (2 : Int) ^ 192) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        have h2 : (160 : Int) * ((2 : Int) ^ 102 * (2 : Int) ^ 192) < (2 : Int) ^ 310 := by decide
        omega

private theorem dual_local_tail_ok {sh_D q : Nat} {MU_d : Nat → Nat → Int} {D_d : Nat → Int}
    (hqK : q ≤ FP_MAX_Q)
    (hD_pos : ∀ j < q, 0 < D_d j)
    (hD_lo : ∀ j < q, (D_d 0 : ℝ) ≤ 14885 * (D_d j : ℝ))
    (hmu_bnd : ∀ i j, i < q → j < i → |MU_d i j| < (2 : Int) ^ (FP_P + 95))
    (hsuf : ∀ r < q, ∀ z : Nat → Int,
      (∀ u, r < u → u < q → |(z u : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ 123) →
      ∀ u, r < u → u < q → (z u).natAbs ≤ 10200)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D_d 0 0)
    (hub0 : dLoc sh_D D_d 0 0 < (2 : Int) ^ 256) :
    ∀ r < q, ∀ z : Nat → Int,
      fpTailRho FP_ENUM_P (muLoc 46 MU_d 0) (dLocClamp sh_D D_d 0) 0 (r + 1) q z < fpRem0 (dLocClamp sh_D D_d 0 0) →
      (∀ t, r < t → t < q → |z t| < (2 : Int) ^ 102) ∧
      (∑ t ∈ Finset.Ico (r + 1) q, |z t| * |muLoc 46 MU_d 0 t r|) < (2 : Int) ^ 310 := by
  intro r hrq z htail
  have hD0_pos : 0 < D_d 0 := hD_pos 0 (by omega)
  have hd_pos : ∀ j < q, 0 < dLocClamp sh_D D_d 0 j := fun j hj =>
    lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hD0_pos hlb0 (by simpa only [Nat.zero_add] using hD_lo j hj))
  have h0_eq : dLocClamp sh_D D_d 0 0 = dLoc sh_D D_d 0 0 :=
    dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
  have hu_le : ∀ u, r < u → u < q →
      |(z u : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ 123 := by
    intro u hu1 hu2
    have htm := fpTailRho_term_lt (P := FP_ENUM_P) (a := 0) (fun j hj => by simpa only [Nat.zero_add] using hd_pos j hj)
      hu1 hu2 htail
    simp only [Nat.zero_add] at htm
    have hsq := fpTerm_lt_sq_bound (hd_pos u hu2) htm
    have hrem_le : (fpRem0 (dLocClamp sh_D D_d 0 0) : ℝ) ≤ (10011 / 10000 : ℝ) * (dLocClamp sh_D D_d 0 0 : ℝ) :=
      fpRem0_le_10011 (by rw [h0_eq]; exact (by decide : (10000 : Int) ≤ 2 ^ 192).trans hlb0)
    have hrat_le : (dLocClamp sh_D D_d 0 0 : ℝ) ≤ 14886 * (dLocClamp sh_D D_d 0 u : ℝ) := by
      by_cases hcl : dLoc sh_D D_d 0 u < (2 : Int) ^ 352
      · rw [h0_eq, dLocClamp_eq_dLoc hcl]
        have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
        have h0_ub : (dLoc sh_D D_d 0 0 : ℝ) ≤ (D_d 0 : ℝ) / (2 : ℝ) ^ (64 * sh_D) := by
          simpa [Nat.zero_add] using (dLoc_real_bounds (sh_D := sh_D) (D := D_d) (a := 0) (r := 0)).2
        have hu_lb : (D_d u : ℝ) / (2 : ℝ) ^ (64 * sh_D) - 1 < (dLoc sh_D D_d 0 u : ℝ) := by
          simpa [Nat.zero_add] using (dLoc_real_bounds (sh_D := sh_D) (D := D_d) (a := 0) (r := u)).1
        have hdiv_lo := div_le_div_of_nonneg_right (hD_lo u hu2) h2sh.le
        rw [mul_div_assoc] at hdiv_lo
        have hbig : (14886 : ℝ) * 14885 ≤ (dLoc sh_D D_d 0 0 : ℝ) := by
          have : (2 : ℝ) ^ 192 ≤ (dLoc sh_D D_d 0 0 : ℝ) := by exact_mod_cast hlb0
          linarith [show (14886 : ℝ) * 14885 ≤ (2 : ℝ) ^ 192 by norm_num]
        nlinarith
      · rw [h0_eq, dLocClamp_eq_pow352 (not_lt.mp hcl)]
        have h1 : (dLoc sh_D D_d 0 0 : ℝ) < (2 : ℝ) ^ 256 := by
          have h' : (dLoc sh_D D_d 0 0 : ℝ) < (((2 : Int) ^ 256 : Int) : ℝ) := by exact_mod_cast hub0
          simpa only [Int.cast_pow, Int.cast_ofNat] using h'
        have h2 : (2 : ℝ) ^ 256 ≤ (2 : ℝ) ^ 352 := pow_le_pow_right₀ (by norm_num) (by decide)
        have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ 352 := by positivity
        push_cast
        have h4 : (2 : ℝ) ^ 352 ≤ 14886 * (2 : ℝ) ^ 352 := le_mul_of_one_le_left h3 (by norm_num)
        exact (h1.le.trans h2).trans h4
    have hdiv_le : (fpRem0 (dLocClamp sh_D D_d 0 0) : ℝ) / (dLocClamp sh_D D_d 0 u : ℝ) ≤
        (10011 / 10000 : ℝ) * 14886 := by
      rw [div_le_iff₀ (by exact_mod_cast hd_pos u hu2)]
      nlinarith
    have h1 : ((z u : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P) ^ 2 ≤ (123 : ℝ) ^ 2 := by
      have h2 : (1 : ℝ) / (2 : ℝ) ^ FP_ENUM_P ≤ 1 := by unfold FP_ENUM_P; norm_num
      linarith [show (10011 / 10000 : ℝ) * 14886 + 1 ≤ (123 : ℝ) ^ 2 by norm_num]
    nlinarith [sq_abs ((z u : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P),
               abs_nonneg ((z u : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P)]
  have hz_small := hsuf r hrq z hu_le
  have hz_abs : ∀ t, r < t → t < q → |z t| ≤ 10200 := fun t ht1 ht2 => by
    have h1 := hz_small t ht1 ht2
    have h2 : ((z t).natAbs : Int) ≤ 10200 := by exact_mod_cast h1
    rwa [Int.natCast_natAbs] at h2
  refine ⟨fun t ht1 ht2 => lt_of_le_of_lt (hz_abs t ht1 ht2) (by decide), ?_⟩
  have hmu_loc : ∀ t, r < t → t < q → |muLoc 46 MU_d 0 t r| ≤ (2 : Int) ^ 287 := fun t ht1 ht2 => by
    have h1 := hmu_bnd t r ht2 ht1
    have hpow : (2 : Int) ^ (FP_P + 95) = (2 : Int) ^ 287 * (2 : Int) ^ (64 * 43) := by
      unfold FP_P; rw [← pow_add]
    rw [hpow] at h1
    unfold muLoc FP_ENUM_P_WORDS; simp only [Nat.zero_add]
    rw [abs_le]
    have hab := abs_lt.mp h1
    constructor
    · exact (Int.le_ediv_iff_mul_le (by positivity)).mpr (by linarith)
    · have hlt := (Int.ediv_lt_iff_lt_mul (by positivity)).mpr hab.2
      omega
  calc ∑ t ∈ Finset.Ico (r + 1) q, |z t| * |muLoc 46 MU_d 0 t r|
      ≤ ∑ _t ∈ Finset.Ico (r + 1) q, (10200 : Int) * (2 : Int) ^ 287 :=
        Finset.sum_le_sum fun t ht => by
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          exact mul_le_mul (hz_abs t (by omega) ht2) (hmu_loc t (by omega) ht2) (abs_nonneg _) (by positivity)
    _ = ((Finset.Ico (r + 1) q).card : Int) * ((10200 : Int) * (2 : Int) ^ 287) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ < (2 : Int) ^ 310 := by
        have hcard : ((Finset.Ico (r + 1) q).card : Int) ≤ 160 := by
          rw [Nat.card_Ico]; unfold FP_MAX_Q at hqK; exact_mod_cast (by omega : q - (r + 1) ≤ 160)
        have h1 : ((Finset.Ico (r + 1) q).card : Int) * ((10200 : Int) * (2 : Int) ^ 287) ≤
            160 * ((10200 : Int) * (2 : Int) ^ 287) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        have h2 : (160 : Int) * ((10200 : Int) * (2 : Int) ^ 287) < (2 : Int) ^ 310 := by
          rw [show (310 : Nat) = 23 + 287 by rfl, pow_add]
          have hlt23 : (160 : Int) * 10200 < (2 : Int) ^ 23 := by decide
          have h3 := mul_lt_mul_of_pos_right hlt23 (by positivity : (0 : Int) < (2 : Int) ^ 287)
          rwa [mul_assoc] at h3
        exact lt_of_le_of_lt h1 h2

/-- From `fpRho_loc x < 2 * dLocClamp 0` (primal), prove `|fpRho_loc x * 2^(64*sh_D) - fpRho_glob x| ≤ (4/10^8) * D a`. -/
private theorem primal_fpRho_loc_vs_glob_of_loc {sh_D a q : Nat} {MU : Nat → Nat → Int} {D : Nat → Int}
    {x : Nat → Int} (hq1 : 1 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lo : ∀ j < q, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ))
    (hmu : ∀ i j, i < q → j < i → |(MU (a + i) (a + j) : ℝ) / (2 : ℝ) ^ FP_P| ≤ 502 / 1000)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hrho_loc : fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q x < 2 * dLocClamp sh_D D a 0) :
    |(fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q x : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
      (fpRho FP_P MU D a q x : ℝ)| ≤ (4 / 100000000 : ℝ) * (D a : ℝ) := by
  have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
  have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast hDa_pos
  have hd_pos : ∀ j < q, 0 < dLocClamp sh_D D a j := fun j hj =>
    lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo j hj))
  have hzero_cl := clamped_tail_zero_of_fpRho_loc hqK hD_pos hD_lo hD_lll hlb0 hub0 hrho_loc
  -- Backward induction on `d = q - 1 - u`: `|x u + fpSj_glob / 2^FP_P| ≤ √(3 * D a / D(a+u))`
  have hu_glob_ind : ∀ d, ∀ u < q, q - 1 - u = d →
      |(x u : ℝ) + (fpSj MU a u q x : ℝ) / (2 : ℝ) ^ FP_P| ≤
        Real.sqrt (3 * (D a : ℝ) / (D (a + u) : ℝ)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hu hd
      by_cases hcl : dLoc sh_D D a u < (2 : Int) ^ 352
      · have hDrR : (0 : ℝ) < (D (a + u) : ℝ) := by exact_mod_cast hD_pos u hu
        have htm := fpRho_term_lt (P := FP_ENUM_P) (a := 0) (fun j hj => by simpa only [Nat.zero_add] using hd_pos j hj)
          hu hrho_loc
        simp only [Nat.zero_add] at htm
        have hsq := fpTerm_lt_sq_bound (hd_pos u hu) htm
        have hrat_u := (dLocClamp_unclamped_ratio hDa_pos hlb0 hub0 (hD_lo u hu) hcl).1
        have h0_le : (dLocClamp sh_D D a 0 : ℝ) / (dLocClamp sh_D D a u : ℝ) ≤
            (100000000 / 99999999 : ℝ) * ((D a : ℝ) / (D (a + u) : ℝ)) := by
          have hduR : (0 : ℝ) < (dLocClamp sh_D D a u : ℝ) := by exact_mod_cast hd_pos u hu
          have hd0R : (0 : ℝ) < (dLocClamp sh_D D a 0 : ℝ) := by exact_mod_cast hd_pos 0 (by omega)
          rw [div_le_iff₀ hduR]
          have h1 : (99999999 / 100000000 : ℝ) * (D (a + u) : ℝ) ≤
              (D a : ℝ) * (dLocClamp sh_D D a u : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := by
            have hm := mul_le_mul_of_nonneg_left hrat_u hDaR.le
            have hL : (D a : ℝ) * ((99999999 / 100000000 : ℝ) * ((D (a + u) : ℝ) / (D a : ℝ))) =
                (99999999 / 100000000 : ℝ) * (D (a + u) : ℝ) := by field_simp [hDaR.ne']
            have hR : (D a : ℝ) * ((dLocClamp sh_D D a u : ℝ) / (dLocClamp sh_D D a 0 : ℝ)) =
                (D a : ℝ) * (dLocClamp sh_D D a u : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := by ring
            linarith
          have h2 := (le_div_iff₀ hd0R).mp h1
          have h3 : (99999999 / 100000000 : ℝ) * (dLocClamp sh_D D a 0 : ℝ) ≤
              (D a : ℝ) * (dLocClamp sh_D D a u : ℝ) / (D (a + u) : ℝ) :=
            (le_div_iff₀ hDrR).mpr (by linarith)
          rw [← div_mul_eq_mul_div] at h3
          linarith
        have hDr_Da_le : (D (a + u) : ℝ) / (D a : ℝ) ≤ (2 : ℝ) ^ 161 :=
          d_ratio_le_pow161_of_unclamped hDa_pos hlb0 hcl
        have hloc_sq : ((x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P) ^ 2 *
            ((D (a + u) : ℝ) / (D a : ℝ)) ≤ (201 / 100 : ℝ) := by
          have h2 : ((x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P) ^ 2 <
              2 * ((100000000 / 99999999 : ℝ) * ((D a : ℝ) / (D (a + u) : ℝ))) + 1 / (2 : ℝ) ^ FP_ENUM_P := by
            have hcast : ((2 * dLocClamp sh_D D a 0 : Int) : ℝ) / (dLocClamp sh_D D a u : ℝ) =
                2 * ((dLocClamp sh_D D a 0 : ℝ) / (dLocClamp sh_D D a u : ℝ)) := by push_cast; ring
            linarith
          have hmul := mul_le_mul_of_nonneg_right h2.le (div_nonneg hDrR.le hDaR.le)
          have hc1 : 2 * ((100000000 / 99999999 : ℝ) * ((D a : ℝ) / (D (a + u) : ℝ))) * ((D (a + u) : ℝ) / (D a : ℝ)) =
              2 * (100000000 / 99999999 : ℝ) := by field_simp [hDaR.ne', hDrR.ne']
          have hc2 : (1 / (2 : ℝ) ^ FP_ENUM_P) * ((D (a + u) : ℝ) / (D a : ℝ)) ≤ 1 / 1000 := by
            have h1 : (1 / (2 : ℝ) ^ FP_ENUM_P) * ((D (a + u) : ℝ) / (D a : ℝ)) ≤ (2 : ℝ) ^ 161 / (2 : ℝ) ^ FP_ENUM_P := by
              rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hDr_Da_le (by positivity)
            have h2' : (2 : ℝ) ^ 161 / (2 : ℝ) ^ FP_ENUM_P ≤ 1 / 1000 := by
              unfold FP_ENUM_P; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              rw [show (192 : Nat) = 31 + 161 by rfl, pow_add]
              nlinarith [show (1000 : ℝ) ≤ (2 : ℝ) ^ 31 by norm_num, show (0 : ℝ) < (2 : ℝ) ^ 161 by positivity]
            linarith
          rw [add_mul, hc1] at hmul; linarith
        have hloc_abs : |(x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P| *
            Real.sqrt ((D (a + u) : ℝ) / (D a : ℝ)) ≤ 15 / 10 := by
          have hsq' : (|(x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P| *
              Real.sqrt ((D (a + u) : ℝ) / (D a : ℝ))) ^ 2 ≤ (15 / 10 : ℝ) ^ 2 := by
            rw [mul_pow, sq_abs, Real.sq_sqrt (div_nonneg hDrR.le hDaR.le)]
            linarith
          nlinarith [mul_nonneg (abs_nonneg ((x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P))
            (Real.sqrt_nonneg ((D (a + u) : ℝ) / (D a : ℝ)))]
        -- Apply `primal_tail_cancel` using IH on `(u, q)`!
        have htail_u : (∑ t ∈ Finset.Ico (u + 1) q, |(x t : ℝ)|) * Real.sqrt ((D (a + u) : ℝ) / (D a : ℝ)) ≤ (2 : ℝ) ^ 140 :=
          primal_tail_cancel hqK hu hD_pos hD_lll
            (fun t s hs ht => hmu t s ht hs)
            (fun t ht1 ht2 => ih (q - 1 - t) (by omega) t ht2 rfl)
        have hdiff_u : |(fpSj MU a u q x : ℝ) / (2 : ℝ) ^ FP_P - (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P| *
            Real.sqrt ((D (a + u) : ℝ) / (D a : ℝ)) ≤ 1 / 10 := by
          have h1 := mul_le_mul_of_nonneg_right (fpSj_loc_glob_diff (a := a) (r := u) (q := q) (MU := MU) (x := x))
            (Real.sqrt_nonneg ((D (a + u) : ℝ) / (D a : ℝ)))
          rw [div_mul_eq_mul_div] at h1
          have h2 : (∑ t ∈ Finset.Ico (u + 1) q, |(x t : ℝ)|) * Real.sqrt ((D (a + u) : ℝ) / (D a : ℝ)) / (2 : ℝ) ^ FP_ENUM_P ≤
              (2 : ℝ) ^ 140 / (2 : ℝ) ^ FP_ENUM_P := div_le_div_of_nonneg_right htail_u (by positivity)
          have h3 : (2 : ℝ) ^ 140 / (2 : ℝ) ^ FP_ENUM_P ≤ 1 / 10 := by
            unfold FP_ENUM_P; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            rw [show (192 : Nat) = 52 + 140 by rfl, pow_add]
            nlinarith [show (10 : ℝ) ≤ (2 : ℝ) ^ 52 by norm_num, show (0 : ℝ) < (2 : ℝ) ^ 140 by positivity]
          linarith
        have hglob_sr : |(x u : ℝ) + (fpSj MU a u q x : ℝ) / (2 : ℝ) ^ FP_P| *
            Real.sqrt ((D (a + u) : ℝ) / (D a : ℝ)) ≤ 16 / 10 := by
          have htri : |(x u : ℝ) + (fpSj MU a u q x : ℝ) / (2 : ℝ) ^ FP_P| ≤
              |(x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P| +
              |(fpSj MU a u q x : ℝ) / (2 : ℝ) ^ FP_P - (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P| := by
            have h := abs_add_le ((x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P)
              ((fpSj MU a u q x : ℝ) / (2 : ℝ) ^ FP_P - (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P)
            rwa [show ((x u : ℝ) + (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P) +
              ((fpSj MU a u q x : ℝ) / (2 : ℝ) ^ FP_P - (fpSj (muLoc 46 MU a) 0 u q x : ℝ) / (2 : ℝ) ^ FP_ENUM_P) =
              (x u : ℝ) + (fpSj MU a u q x : ℝ) / (2 : ℝ) ^ FP_P by ring] at h
          have hm := mul_le_mul_of_nonneg_right htri (Real.sqrt_nonneg ((D (a + u) : ℝ) / (D a : ℝ)))
          rw [add_mul] at hm; linarith
        have hsr_pos : 0 < Real.sqrt ((D (a + u) : ℝ) / (D a : ℝ)) := Real.sqrt_pos.mpr (div_pos hDrR hDaR)
        have h16_le : (16 / 10 : ℝ) ≤ Real.sqrt 3 := by
          have : (16 / 10 : ℝ) ^ 2 ≤ 3 := by norm_num
          exact Real.le_sqrt_of_sq_le this
        have hdiv : |(x u : ℝ) + (fpSj MU a u q x : ℝ) / (2 : ℝ) ^ FP_P| ≤
            Real.sqrt 3 / Real.sqrt ((D (a + u) : ℝ) / (D a : ℝ)) :=
          (le_div_iff₀ hsr_pos).mpr (hglob_sr.trans h16_le)
        rwa [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), div_div_eq_mul_div] at hdiv
      · have hxu0 : x u = 0 := hzero_cl u hu (not_lt.mp hcl) u le_rfl hu
        have hsj0 : fpSj MU a u q x = 0 := Finset.sum_eq_zero fun t ht => by
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          rw [hzero_cl u hu (not_lt.mp hcl) t (by omega) ht2, zero_mul]
        rw [hxu0, hsj0]; simp [Real.sqrt_nonneg]
  refine fpRho_loc_vs_glob hq1 hqK hD_pos hD_lo hD_lll hlb0 hub0 hzero_cl ?_ ?_
  · intro r hr _
    have h1 := hu_glob_ind (q - 1 - r) r hr rfl
    have hDrR : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hr
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg ((D (a + r) : ℝ) / (D a : ℝ)))
    rw [← Real.sqrt_mul (by positivity)] at h2
    have hprod : 3 * (D a : ℝ) / (D (a + r) : ℝ) * ((D (a + r) : ℝ) / (D a : ℝ)) = 3 := by
      field_simp [hDaR.ne', hDrR.ne']
    rw [hprod] at h2
    exact h2.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  · intro r hr _
    exact primal_tail_cancel hqK hr hD_pos hD_lll (fun t s hs ht => hmu t s ht hs)
      (fun t ht1 ht2 => hu_glob_ind (q - 1 - t) t ht2 rfl)

/-- From `fpRho_glob x < 2 * D a` (primal), prove `fpRho_loc x * 2^(64*sh_D) ≤ fpRho_glob x + (1/10^9) * D a`. -/
private theorem primal_fpRho_loc_le_glob_of_glob {sh_D a q : Nat} {MU : Nat → Nat → Int} {D : Nat → Int}
    {x : Nat → Int} (hq1 : 1 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lo : ∀ j < q, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ))
    (hmu : ∀ i j, i < q → j < i → |(MU (a + i) (a + j) : ℝ) / (2 : ℝ) ^ FP_P| ≤ 502 / 1000)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hrho_glob : fpRho FP_P MU D a q x < 2 * D a) :
    (fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q x : ℝ) * (2 : ℝ) ^ (64 * sh_D) ≤
      (fpRho FP_P MU D a q x : ℝ) + (1 / 1000000000 : ℝ) * (D a : ℝ) := by
  have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
  have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast hDa_pos
  have hzero_cl := clamped_tail_zero_of_fpRho_glob hqK hD_pos hD_lll hlb0 hub0 hrho_glob
  have hu_le : ∀ r < q, |(x r : ℝ) + (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ FP_P| ≤
      Real.sqrt (3 * (D a : ℝ) / (D (a + r) : ℝ)) := by
    intro r hr
    by_cases hcl : dLoc sh_D D a r < (2 : Int) ^ 352
    · have hDrR : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hr
      have htm := fpRho_term_lt hD_pos hr hrho_glob
      have hsq := fpTerm_lt_sq_bound (hD_pos r hr) htm
      have hDr_Da_le : (D (a + r) : ℝ) / (D a : ℝ) ≤ (2 : ℝ) ^ 161 :=
        d_ratio_le_pow161_of_unclamped hDa_pos hlb0 hcl
      have h1P_le : (1 : ℝ) / (2 : ℝ) ^ FP_P ≤ (D a : ℝ) / (D (a + r) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hDrR, one_mul]
        have h1 : (D (a + r) : ℝ) ≤ (2 : ℝ) ^ 161 * (D a : ℝ) := (div_le_iff₀ hDaR).mp hDr_Da_le
        have h2 : (2 : ℝ) ^ 161 ≤ (2 : ℝ) ^ FP_P := pow_le_pow_right₀ (by norm_num) (by decide)
        nlinarith
      have hsq3 : ((x r : ℝ) + (fpSj MU a r q x : ℝ) / (2 : ℝ) ^ FP_P) ^ 2 ≤ 3 * (D a : ℝ) / (D (a + r) : ℝ) := by
        have hcast : ((2 * D a : Int) : ℝ) / (D (a + r) : ℝ) = 2 * ((D a : ℝ) / (D (a + r) : ℝ)) := by push_cast; ring
        have hmul : 3 * (D a : ℝ) / (D (a + r) : ℝ) = 3 * ((D a : ℝ) / (D (a + r) : ℝ)) := by ring
        linarith
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq3
    · have hxr0 : x r = 0 := hzero_cl r hr (not_lt.mp hcl) r le_rfl hr
      have hsj0 : fpSj MU a r q x = 0 := Finset.sum_eq_zero fun t ht => by
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        rw [hzero_cl r hr (not_lt.mp hcl) t (by omega) ht2, zero_mul]
      rw [hxr0, hsj0]; simp [Real.sqrt_nonneg]
  refine fpRho_loc_le_glob_add hq1 hqK hD_pos hD_lo hlb0 hzero_cl ?_ ?_
  · intro r hr _
    have h1 := hu_le r hr
    have hDrR : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hr
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg ((D (a + r) : ℝ) / (D a : ℝ)))
    rw [← Real.sqrt_mul (by positivity)] at h2
    have hprod : 3 * (D a : ℝ) / (D (a + r) : ℝ) * ((D (a + r) : ℝ) / (D a : ℝ)) = 3 := by
      field_simp [hDaR.ne', hDrR.ne']
    rw [hprod] at h2
    exact h2.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  · intro r hr _
    exact primal_tail_cancel hqK hr hD_pos hD_lll (fun t s hs ht => hmu t s ht hs) (fun t _ ht2 => hu_le t ht2)

/-- From `fpRho_loc z < fpRem0 (dLocClamp 0)` (dual), prove `|fpRho_loc z * 2^(64*sh_D) - fpRho_glob z| ≤ (4/10^8) * D_d 0`. -/
private theorem dual_fpRho_loc_vs_glob_of_loc {sh_D q : Nat} {MU_d : Nat → Nat → Int} {D_d : Nat → Int}
    {z : Nat → Int} (hq1 : 1 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hD_pos : ∀ j < q, 0 < D_d j)
    (hD_lo : ∀ j < q, (D_d 0 : ℝ) ≤ 14885 * (D_d j : ℝ))
    (hD_lll : ∀ j, j + 1 < q → (D_d j : ℝ) ≤ (144 / 100 : ℝ) * (D_d (j + 1) : ℝ))
    (hsuf_loc : ∀ r < q, ∀ w : Nat → Int,
      (∀ u, r < u → u < q → |(w u : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 u q w : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ 123) →
      ∀ u, r < u → u < q → (w u).natAbs ≤ 10200)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D_d 0 0)
    (hub0 : dLoc sh_D D_d 0 0 < (2 : Int) ^ 256)
    (hrho_loc : fpRho FP_ENUM_P (muLoc 46 MU_d 0) (dLocClamp sh_D D_d 0) 0 q z < fpRem0 (dLocClamp sh_D D_d 0 0)) :
    |(fpRho FP_ENUM_P (muLoc 46 MU_d 0) (dLocClamp sh_D D_d 0) 0 q z : ℝ) * (2 : ℝ) ^ (64 * sh_D) -
      (fpRho FP_P MU_d D_d 0 q z : ℝ)| ≤ (4 / 100000000 : ℝ) * (D_d 0 : ℝ) := by
  have hD0_pos : 0 < D_d 0 := hD_pos 0 (by omega)
  have hD0R : (0 : ℝ) < (D_d 0 : ℝ) := by exact_mod_cast hD0_pos
  have hd_pos : ∀ j < q, 0 < dLocClamp sh_D D_d 0 j := fun j hj =>
    lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hD0_pos hlb0 (by simpa only [Nat.zero_add] using hD_lo j hj))
  have h0_eq : dLocClamp sh_D D_d 0 0 = dLoc sh_D D_d 0 0 :=
    dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
  have hrem_lt2 : fpRem0 (dLocClamp sh_D D_d 0 0) < 2 * dLocClamp sh_D D_d 0 0 := by
    have hge10k : (10000 : Int) ≤ dLocClamp sh_D D_d 0 0 := by
      rw [h0_eq]; exact (by decide : (10000 : Int) ≤ 2 ^ 192).trans hlb0
    have h1 := fpRem0_le_10011 hge10k
    have hR : (fpRem0 (dLocClamp sh_D D_d 0 0) : ℝ) < ((2 * dLocClamp sh_D D_d 0 0 : Int) : ℝ) := by
      have hd0R : (0 : ℝ) < (dLocClamp sh_D D_d 0 0 : ℝ) := by exact_mod_cast hd_pos 0 (by omega)
      push_cast; linarith
    exact Int.cast_lt.mp hR
  have hzero_cl := clamped_tail_zero_of_fpRho_loc hqK (fun j hj => by simpa only [Nat.zero_add] using hD_pos j hj)
    (fun j hj => by simpa only [Nat.zero_add] using hD_lo j hj)
    (fun j hj => by simpa only [Nat.zero_add] using hD_lll j hj) hlb0 hub0 (lt_trans hrho_loc hrem_lt2)
  have hu_loc_123 : ∀ u, 0 < u → u < q →
      |(z u : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ 123 := by
    intro u hu1 hu2
    have htm := fpRho_term_lt (P := FP_ENUM_P) (a := 0) (fun j hj => by simpa only [Nat.zero_add] using hd_pos j hj)
      hu2 hrho_loc
    simp only [Nat.zero_add] at htm
    have hsq := fpTerm_lt_sq_bound (hd_pos u hu2) htm
    have hrem_le : (fpRem0 (dLocClamp sh_D D_d 0 0) : ℝ) ≤ (10011 / 10000 : ℝ) * (dLocClamp sh_D D_d 0 0 : ℝ) :=
      fpRem0_le_10011 (by rw [h0_eq]; exact (by decide : (10000 : Int) ≤ 2 ^ 192).trans hlb0)
    have hrat_le : (dLocClamp sh_D D_d 0 0 : ℝ) ≤ 14886 * (dLocClamp sh_D D_d 0 u : ℝ) := by
      by_cases hcl : dLoc sh_D D_d 0 u < (2 : Int) ^ 352
      · rw [h0_eq, dLocClamp_eq_dLoc hcl]
        have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
        have h0_ub : (dLoc sh_D D_d 0 0 : ℝ) ≤ (D_d 0 : ℝ) / (2 : ℝ) ^ (64 * sh_D) := by
          simpa [Nat.zero_add] using (dLoc_real_bounds (sh_D := sh_D) (D := D_d) (a := 0) (r := 0)).2
        have hu_lb : (D_d u : ℝ) / (2 : ℝ) ^ (64 * sh_D) - 1 < (dLoc sh_D D_d 0 u : ℝ) := by
          simpa [Nat.zero_add] using (dLoc_real_bounds (sh_D := sh_D) (D := D_d) (a := 0) (r := u)).1
        have hdiv_lo := div_le_div_of_nonneg_right (hD_lo u hu2) h2sh.le
        rw [mul_div_assoc] at hdiv_lo
        have hbig : (14886 : ℝ) * 14885 ≤ (dLoc sh_D D_d 0 0 : ℝ) := by
          have : (2 : ℝ) ^ 192 ≤ (dLoc sh_D D_d 0 0 : ℝ) := by exact_mod_cast hlb0
          linarith [show (14886 : ℝ) * 14885 ≤ (2 : ℝ) ^ 192 by norm_num]
        nlinarith
      · rw [h0_eq, dLocClamp_eq_pow352 (not_lt.mp hcl)]
        have h1 : (dLoc sh_D D_d 0 0 : ℝ) < (2 : ℝ) ^ 256 := by
          have h' : (dLoc sh_D D_d 0 0 : ℝ) < (((2 : Int) ^ 256 : Int) : ℝ) := by exact_mod_cast hub0
          simpa only [Int.cast_pow, Int.cast_ofNat] using h'
        have h2 : (2 : ℝ) ^ 256 ≤ (2 : ℝ) ^ 352 := pow_le_pow_right₀ (by norm_num) (by decide)
        have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ 352 := by positivity
        push_cast
        have h4 : (2 : ℝ) ^ 352 ≤ 14886 * (2 : ℝ) ^ 352 := le_mul_of_one_le_left h3 (by norm_num)
        exact (h1.le.trans h2).trans h4
    have hdiv_le : (fpRem0 (dLocClamp sh_D D_d 0 0) : ℝ) / (dLocClamp sh_D D_d 0 u : ℝ) ≤
        (10011 / 10000 : ℝ) * 14886 := by
      rw [div_le_iff₀ (by exact_mod_cast hd_pos u hu2)]; nlinarith
    have h1 : ((z u : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P) ^ 2 ≤ (123 : ℝ) ^ 2 := by
      have h2 : (1 : ℝ) / (2 : ℝ) ^ FP_ENUM_P ≤ 1 := by unfold FP_ENUM_P; norm_num
      linarith [show (10011 / 10000 : ℝ) * 14886 + 1 ≤ (123 : ℝ) ^ 2 by norm_num]
    nlinarith [sq_abs ((z u : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P),
               abs_nonneg ((z u : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P)]
  have hz_small := hsuf_loc 0 (by omega) z hu_loc_123
  have htail_bnd : ∀ r < q, dLoc sh_D D_d 0 r < (2 : Int) ^ 352 →
      (∑ t ∈ Finset.Ico (r + 1) q, |(z t : ℝ)|) * Real.sqrt ((D_d r : ℝ) / (D_d 0 : ℝ)) ≤ (2 : ℝ) ^ 140 := by
    intro r hr hcl
    have hsr_le : Real.sqrt ((D_d r : ℝ) / (D_d 0 : ℝ)) ≤ (2 : ℝ) ^ 81 := by
      have h0 : (D_d r : ℝ) / (D_d 0 : ℝ) ≤ (2 : ℝ) ^ 161 := by
        simpa only [Nat.zero_add] using d_ratio_le_pow161_of_unclamped hD0_pos hlb0 hcl
      have h1 : (D_d r : ℝ) / (D_d 0 : ℝ) ≤ (2 : ℝ) ^ 162 :=
        h0.trans (pow_le_pow_right₀ (by norm_num) (by decide))
      exact (Real.sqrt_le_sqrt h1).trans (by
        rw [show (2 : ℝ) ^ 162 = ((2 : ℝ) ^ 81) ^ 2 by rw [← pow_mul], Real.sqrt_sq (by positivity)])
    have hsum_le : ∑ t ∈ Finset.Ico (r + 1) q, |(z t : ℝ)| ≤ 160 * 10200 := by
      calc ∑ t ∈ Finset.Ico (r + 1) q, |(z t : ℝ)|
          ≤ ∑ _t ∈ Finset.Ico (r + 1) q, (10200 : ℝ) :=
            Finset.sum_le_sum fun t ht => by
              have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
              have h1 := hz_small t (by omega) ht2
              have h2 : ((z t).natAbs : ℝ) ≤ 10200 := by exact_mod_cast h1
              simpa [← Int.cast_abs] using h2
        _ = ((Finset.Ico (r + 1) q).card : ℝ) * 10200 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 160 * 10200 := by
            have hc : ((Finset.Ico (r + 1) q).card : ℝ) ≤ 160 := by
              rw [Nat.card_Ico]; unfold FP_MAX_Q at hqK; exact_mod_cast (by omega : q - (r + 1) ≤ 160)
            linarith
    calc (∑ t ∈ Finset.Ico (r + 1) q, |(z t : ℝ)|) * Real.sqrt ((D_d r : ℝ) / (D_d 0 : ℝ))
        ≤ (160 * 10200) * (2 : ℝ) ^ 81 := mul_le_mul hsum_le hsr_le (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ 140 := by norm_num
  refine fpRho_loc_vs_glob hq1 hqK (fun j hj => by simpa only [Nat.zero_add] using hD_pos j hj)
    (fun j hj => by simpa only [Nat.zero_add] using hD_lo j hj)
    (fun j hj => by simpa only [Nat.zero_add] using hD_lll j hj) hlb0 hub0 hzero_cl ?_
    (fun r hr hcl => by simpa only [Nat.zero_add] using htail_bnd r hr hcl)
  intro r hr hcl
  simp only [Nat.zero_add]
  have hDrR : (0 : ℝ) < (D_d r : ℝ) := by exact_mod_cast hD_pos r hr
  have htm := fpRho_term_lt (P := FP_ENUM_P) (a := 0) (fun j hj => by simpa only [Nat.zero_add] using hd_pos j hj)
    hr (lt_trans hrho_loc hrem_lt2)
  simp only [Nat.zero_add] at htm
  have hsq := fpTerm_lt_sq_bound (hd_pos r hr) htm
  have hrat_r := (dLocClamp_unclamped_ratio hD0_pos hlb0 hub0 (by simpa only [Nat.zero_add] using hD_lo r hr) hcl).1
  simp only [Nat.zero_add] at hrat_r
  have h0_le : (dLocClamp sh_D D_d 0 0 : ℝ) / (dLocClamp sh_D D_d 0 r : ℝ) ≤
      (100000000 / 99999999 : ℝ) * ((D_d 0 : ℝ) / (D_d r : ℝ)) := by
    have hdrR : (0 : ℝ) < (dLocClamp sh_D D_d 0 r : ℝ) := by exact_mod_cast hd_pos r hr
    have hd0R : (0 : ℝ) < (dLocClamp sh_D D_d 0 0 : ℝ) := by exact_mod_cast hd_pos 0 (by omega)
    rw [div_le_iff₀ hdrR]
    have h1 : (99999999 / 100000000 : ℝ) * (D_d r : ℝ) ≤
        (D_d 0 : ℝ) * (dLocClamp sh_D D_d 0 r : ℝ) / (dLocClamp sh_D D_d 0 0 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hrat_r hD0R.le
      have hL : (D_d 0 : ℝ) * ((99999999 / 100000000 : ℝ) * ((D_d r : ℝ) / (D_d 0 : ℝ))) =
          (99999999 / 100000000 : ℝ) * (D_d r : ℝ) := by field_simp [hD0R.ne']
      have hR : (D_d 0 : ℝ) * ((dLocClamp sh_D D_d 0 r : ℝ) / (dLocClamp sh_D D_d 0 0 : ℝ)) =
          (D_d 0 : ℝ) * (dLocClamp sh_D D_d 0 r : ℝ) / (dLocClamp sh_D D_d 0 0 : ℝ) := by ring
      linarith
    have h2 := (le_div_iff₀ hd0R).mp h1
    have h3 : (99999999 / 100000000 : ℝ) * (dLocClamp sh_D D_d 0 0 : ℝ) ≤
        (D_d 0 : ℝ) * (dLocClamp sh_D D_d 0 r : ℝ) / (D_d r : ℝ) :=
      (le_div_iff₀ hDrR).mpr (by linarith)
    rw [← div_mul_eq_mul_div] at h3
    linarith
  have hDr_D0_le : (D_d r : ℝ) / (D_d 0 : ℝ) ≤ (2 : ℝ) ^ 161 := by
    simpa only [Nat.zero_add] using d_ratio_le_pow161_of_unclamped hD0_pos hlb0 hcl
  have hloc_abs : |(z r : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 r q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| *
      Real.sqrt ((D_d r : ℝ) / (D_d 0 : ℝ)) ≤ 15 / 10 := by
    have h2 : ((z r : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 r q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P) ^ 2 <
        2 * ((100000000 / 99999999 : ℝ) * ((D_d 0 : ℝ) / (D_d r : ℝ))) + 1 / (2 : ℝ) ^ FP_ENUM_P := by
      have hcast : ((2 * dLocClamp sh_D D_d 0 0 : Int) : ℝ) / (dLocClamp sh_D D_d 0 r : ℝ) =
          2 * ((dLocClamp sh_D D_d 0 0 : ℝ) / (dLocClamp sh_D D_d 0 r : ℝ)) := by push_cast; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right h2.le (div_nonneg hDrR.le hD0R.le)
    have hc1 : 2 * ((100000000 / 99999999 : ℝ) * ((D_d 0 : ℝ) / (D_d r : ℝ))) * ((D_d r : ℝ) / (D_d 0 : ℝ)) =
        2 * (100000000 / 99999999 : ℝ) := by field_simp [hD0R.ne', hDrR.ne']
    have hc2 : (1 / (2 : ℝ) ^ FP_ENUM_P) * ((D_d r : ℝ) / (D_d 0 : ℝ)) ≤ 1 / 1000 := by
      have h1 : (1 / (2 : ℝ) ^ FP_ENUM_P) * ((D_d r : ℝ) / (D_d 0 : ℝ)) ≤ (2 : ℝ) ^ 161 / (2 : ℝ) ^ FP_ENUM_P := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hDr_D0_le (by positivity)
      have h2' : (2 : ℝ) ^ 161 / (2 : ℝ) ^ FP_ENUM_P ≤ 1 / 1000 := by
        unfold FP_ENUM_P; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        rw [show (192 : Nat) = 31 + 161 by rfl, pow_add]
        nlinarith [show (1000 : ℝ) ≤ (2 : ℝ) ^ 31 by norm_num, show (0 : ℝ) < (2 : ℝ) ^ 161 by positivity]
      linarith
    rw [add_mul, hc1] at hmul
    have hsq' : (|(z r : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 r q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| *
        Real.sqrt ((D_d r : ℝ) / (D_d 0 : ℝ))) ^ 2 ≤ (15 / 10 : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (div_nonneg hDrR.le hD0R.le)]; linarith
    nlinarith [mul_nonneg (abs_nonneg ((z r : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 r q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P))
      (Real.sqrt_nonneg ((D_d r : ℝ) / (D_d 0 : ℝ)))]
  have hdiff_r : |(fpSj MU_d 0 r q z : ℝ) / (2 : ℝ) ^ FP_P - (fpSj (muLoc 46 MU_d 0) 0 r q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| *
      Real.sqrt ((D_d r : ℝ) / (D_d 0 : ℝ)) ≤ 1 / 10 := by
    have h1 := mul_le_mul_of_nonneg_right (fpSj_loc_glob_diff (a := 0) (r := r) (q := q) (MU := MU_d) (x := z))
      (Real.sqrt_nonneg ((D_d r : ℝ) / (D_d 0 : ℝ)))
    rw [div_mul_eq_mul_div] at h1
    have h2 : (∑ t ∈ Finset.Ico (r + 1) q, |(z t : ℝ)|) * Real.sqrt ((D_d r : ℝ) / (D_d 0 : ℝ)) / (2 : ℝ) ^ FP_ENUM_P ≤
        (2 : ℝ) ^ 140 / (2 : ℝ) ^ FP_ENUM_P := div_le_div_of_nonneg_right (htail_bnd r hr hcl) (by positivity)
    have h3 : (2 : ℝ) ^ 140 / (2 : ℝ) ^ FP_ENUM_P ≤ 1 / 10 := by
      unfold FP_ENUM_P; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [show (192 : Nat) = 52 + 140 by rfl, pow_add]
      nlinarith [show (10 : ℝ) ≤ (2 : ℝ) ^ 52 by norm_num, show (0 : ℝ) < (2 : ℝ) ^ 140 by positivity]
    linarith
  have htri : |(z r : ℝ) + (fpSj MU_d 0 r q z : ℝ) / (2 : ℝ) ^ FP_P| ≤
      |(z r : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 r q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| +
      |(fpSj MU_d 0 r q z : ℝ) / (2 : ℝ) ^ FP_P - (fpSj (muLoc 46 MU_d 0) 0 r q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| := by
    have h := abs_add_le ((z r : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 r q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P)
      ((fpSj MU_d 0 r q z : ℝ) / (2 : ℝ) ^ FP_P - (fpSj (muLoc 46 MU_d 0) 0 r q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P)
    rwa [show ((z r : ℝ) + (fpSj (muLoc 46 MU_d 0) 0 r q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P) +
      ((fpSj MU_d 0 r q z : ℝ) / (2 : ℝ) ^ FP_P - (fpSj (muLoc 46 MU_d 0) 0 r q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P) =
      (z r : ℝ) + (fpSj MU_d 0 r q z : ℝ) / (2 : ℝ) ^ FP_P by ring] at h
  have hm := mul_le_mul_of_nonneg_right htri (Real.sqrt_nonneg ((D_d r : ℝ) / (D_d 0 : ℝ)))
  rw [add_mul] at hm; linarith

/-- From `fpRho_glob z < fpRem0 (D_d 0)` (dual), prove `fpRho_loc z * 2^(64*sh_D) ≤ fpRho_glob z + (1/10^9) * D_d 0`. -/
private theorem dual_fpRho_loc_le_glob_of_glob {sh_D q : Nat} {MU_d : Nat → Nat → Int} {D_d : Nat → Int}
    {z : Nat → Int} (hq1 : 1 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hD_pos : ∀ j < q, 0 < D_d j)
    (hD_lo : ∀ j < q, (D_d 0 : ℝ) ≤ 14885 * (D_d j : ℝ))
    (hD_lll : ∀ j, j + 1 < q → (D_d j : ℝ) ≤ (144 / 100 : ℝ) * (D_d (j + 1) : ℝ))
    (hsuf_glob : ∀ r < q, ∀ w : Nat → Int,
      (∀ u, r < u → u < q → |(w u : ℝ) + (fpSj MU_d 0 u q w : ℝ) / (2 : ℝ) ^ FP_P| ≤ 123) →
      ∀ u, r < u → u < q → (w u).natAbs ≤ 10200)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D_d 0 0)
    (hub0 : dLoc sh_D D_d 0 0 < (2 : Int) ^ 256)
    (hD0_ge : 10000 ≤ D_d 0)
    (hrho_glob : fpRho FP_P MU_d D_d 0 q z < fpRem0 (D_d 0)) :
    (fpRho FP_ENUM_P (muLoc 46 MU_d 0) (dLocClamp sh_D D_d 0) 0 q z : ℝ) * (2 : ℝ) ^ (64 * sh_D) ≤
      (fpRho FP_P MU_d D_d 0 q z : ℝ) + (1 / 1000000000 : ℝ) * (D_d 0 : ℝ) := by
  have hD0_pos : 0 < D_d 0 := hD_pos 0 (by omega)
  have hD0R : (0 : ℝ) < (D_d 0 : ℝ) := by exact_mod_cast hD0_pos
  have hrem_le : (fpRem0 (D_d 0) : ℝ) ≤ (10011 / 10000 : ℝ) * (D_d 0 : ℝ) := fpRem0_le_10011 hD0_ge
  have hrem_lt2 : fpRem0 (D_d 0) < 2 * D_d 0 := by
    have hR : (fpRem0 (D_d 0) : ℝ) < ((2 * D_d 0 : Int) : ℝ) := by push_cast; linarith
    exact Int.cast_lt.mp hR
  have hzero_cl := clamped_tail_zero_of_fpRho_glob hqK (fun j hj => by simpa only [Nat.zero_add] using hD_pos j hj)
    (fun j hj => by simpa only [Nat.zero_add] using hD_lll j hj) hlb0 hub0 (lt_trans hrho_glob hrem_lt2)
  have hu_glob_123 : ∀ u, 0 < u → u < q →
      |(z u : ℝ) + (fpSj MU_d 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ 123 := by
    intro u hu1 hu2
    have htm := fpRho_term_lt (P := FP_P) (a := 0) (fun j hj => by simpa only [Nat.zero_add] using hD_pos j hj)
      hu2 hrho_glob
    simp only [Nat.zero_add] at htm
    have hsq := fpTerm_lt_sq_bound (hD_pos u hu2) htm
    have hdiv_le : (fpRem0 (D_d 0) : ℝ) / (D_d u : ℝ) ≤ (10011 / 10000 : ℝ) * 14885 := by
      rw [div_le_iff₀ (by exact_mod_cast hD_pos u hu2)]; nlinarith [hD_lo u hu2]
    have h1 : ((z u : ℝ) + (fpSj MU_d 0 u q z : ℝ) / (2 : ℝ) ^ FP_P) ^ 2 ≤ (123 : ℝ) ^ 2 := by
      have h2 : (1 : ℝ) / (2 : ℝ) ^ FP_P ≤ 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ FP_P := one_le_pow₀ (by norm_num)
        exact div_le_one_of_le₀ this (by positivity)
      linarith [show (10011 / 10000 : ℝ) * 14885 + 1 ≤ (123 : ℝ) ^ 2 by norm_num]
    nlinarith [sq_abs ((z u : ℝ) + (fpSj MU_d 0 u q z : ℝ) / (2 : ℝ) ^ FP_P),
               abs_nonneg ((z u : ℝ) + (fpSj MU_d 0 u q z : ℝ) / (2 : ℝ) ^ FP_P)]
  have hz_small := hsuf_glob 0 (by omega) z hu_glob_123
  refine fpRho_loc_le_glob_add hq1 hqK (fun j hj => by simpa only [Nat.zero_add] using hD_pos j hj)
    (fun j hj => by simpa only [Nat.zero_add] using hD_lo j hj) hlb0 hzero_cl ?_ ?_
  · intro r hr hcl
    simp only [Nat.zero_add]
    have hDrR : (0 : ℝ) < (D_d r : ℝ) := by exact_mod_cast hD_pos r hr
    have htm := fpRho_term_lt (P := FP_P) (a := 0) (fun j hj => by simpa only [Nat.zero_add] using hD_pos j hj)
      hr (lt_trans hrho_glob hrem_lt2)
    simp only [Nat.zero_add] at htm
    have hsq := fpTerm_lt_sq_bound (hD_pos r hr) htm
    have hDr_D0_le : (D_d r : ℝ) / (D_d 0 : ℝ) ≤ (2 : ℝ) ^ 161 := by
      simpa only [Nat.zero_add] using d_ratio_le_pow161_of_unclamped hD0_pos hlb0 hcl
    have hmul := mul_le_mul_of_nonneg_right hsq.le (div_nonneg hDrR.le hD0R.le)
    have hc1 : ((2 * D_d 0 : Int) : ℝ) / (D_d r : ℝ) * ((D_d r : ℝ) / (D_d 0 : ℝ)) = 2 := by
      push_cast; field_simp [hD0R.ne', hDrR.ne']
    have hc2 : (1 / (2 : ℝ) ^ FP_P) * ((D_d r : ℝ) / (D_d 0 : ℝ)) ≤ 1 := by
      have h1 : (1 / (2 : ℝ) ^ FP_P) * ((D_d r : ℝ) / (D_d 0 : ℝ)) ≤ (2 : ℝ) ^ 161 / (2 : ℝ) ^ FP_P := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hDr_D0_le (by positivity)
      have h2' : (2 : ℝ) ^ 161 / (2 : ℝ) ^ FP_P ≤ 1 :=
        div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) (by decide)) (by positivity)
      linarith
    rw [add_mul] at hmul
    have hsq' : (|(z r : ℝ) + (fpSj MU_d 0 r q z : ℝ) / (2 : ℝ) ^ FP_P| *
        Real.sqrt ((D_d r : ℝ) / (D_d 0 : ℝ))) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (div_nonneg hDrR.le hD0R.le)]; linarith
    nlinarith [mul_nonneg (abs_nonneg ((z r : ℝ) + (fpSj MU_d 0 r q z : ℝ) / (2 : ℝ) ^ FP_P))
      (Real.sqrt_nonneg ((D_d r : ℝ) / (D_d 0 : ℝ)))]
  · intro r hr hcl
    simp only [Nat.zero_add]
    have hsr_le : Real.sqrt ((D_d r : ℝ) / (D_d 0 : ℝ)) ≤ (2 : ℝ) ^ 81 := by
      have h0 : (D_d r : ℝ) / (D_d 0 : ℝ) ≤ (2 : ℝ) ^ 161 := by
        simpa only [Nat.zero_add] using d_ratio_le_pow161_of_unclamped hD0_pos hlb0 hcl
      have h1 : (D_d r : ℝ) / (D_d 0 : ℝ) ≤ (2 : ℝ) ^ 162 :=
        h0.trans (pow_le_pow_right₀ (by norm_num) (by decide))
      exact (Real.sqrt_le_sqrt h1).trans (by
        rw [show (2 : ℝ) ^ 162 = ((2 : ℝ) ^ 81) ^ 2 by rw [← pow_mul], Real.sqrt_sq (by positivity)])
    have hsum_le : ∑ t ∈ Finset.Ico (r + 1) q, |(z t : ℝ)| ≤ 160 * 10200 := by
      calc ∑ t ∈ Finset.Ico (r + 1) q, |(z t : ℝ)|
          ≤ ∑ _t ∈ Finset.Ico (r + 1) q, (10200 : ℝ) :=
            Finset.sum_le_sum fun t ht => by
              have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
              have h1 := hz_small t (by omega) ht2
              have h2 : ((z t).natAbs : ℝ) ≤ 10200 := by exact_mod_cast h1
              simpa [← Int.cast_abs] using h2
        _ = ((Finset.Ico (r + 1) q).card : ℝ) * 10200 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 160 * 10200 := by
            have hc : ((Finset.Ico (r + 1) q).card : ℝ) ≤ 160 := by
              rw [Nat.card_Ico]; unfold FP_MAX_Q at hqK; exact_mod_cast (by omega : q - (r + 1) ≤ 160)
            linarith
    calc (∑ t ∈ Finset.Ico (r + 1) q, |(z t : ℝ)|) * Real.sqrt ((D_d r : ℝ) / (D_d 0 : ℝ))
        ≤ (160 * 10200) * (2 : ℝ) ^ 81 := mul_le_mul hsum_le hsr_le (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ 140 := by norm_num

/-- Given a CE-clamped prefix `m0` on `dLocClamp`, find an UNCLAMPED prefix `m1 ≤ m0` (`2 ≤ m1`)
satisfying the same CE lower bound `1.012 * gammaBar(m1) * (∏_{j<m1} dLocClamp j)^(1/m1) ≤ R0`! -/
private theorem find_unclamped_ce_prefix {sh_D a q m0 : Nat} {D : Nat → Int} {R0 : Int}
    (hqK : q ≤ FP_MAX_Q) (hm2 : 2 ≤ m0) (hmq : m0 ≤ q)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_lo : ∀ j < q, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ))
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hR0_le : R0 ≤ fpRem0 (dLocClamp sh_D D a 0))
    (hge : (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
      (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) :
    ∃ m1, 2 ≤ m1 ∧ m1 ≤ m0 ∧ (∀ j < m1, dLoc sh_D D a j < (2 : Int) ^ 352) ∧
      (1012 / 1000 : ℝ) * (gammaBarRatCE160 m1 : ℝ) *
        (∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) ≤ (R0 : ℝ) := by
  by_cases hall : ∀ j < m0, dLoc sh_D D a j < (2 : Int) ^ 352
  · exact ⟨m0, hm2, le_rfl, hall, hge⟩
  · have hex : ∃ j, j < m0 ∧ (2 : Int) ^ 352 ≤ dLoc sh_D D a j := by
      push Not at hall; exact hall
    let r0 := Nat.find hex
    have hr0_spec := Nat.find_spec hex
    have hr0_lt : r0 < m0 := hr0_spec.1
    have hr0_cl : (2 : Int) ^ 352 ≤ dLoc sh_D D a r0 := hr0_spec.2
    have hr0_uncl : ∀ j < r0, dLoc sh_D D a j < (2 : Int) ^ 352 := fun j hj => by
      have h := Nat.find_min hex hj; push Not at h; exact h (by omega)
    have hr0_ne0 : r0 ≠ 0 := by
      intro h0; rw [h0] at hr0_cl
      have : (2 : Int) ^ 256 ≤ (2 : Int) ^ 352 := pow_le_pow_right₀ (by decide) (by decide)
      omega
    have hDa_pos : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
    have hd_pos : ∀ j < q, (0 : ℝ) < (dLocClamp sh_D D a j : ℝ) := fun j hj =>
      by exact_mod_cast lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo j hj))
    have hd0_pos : (0 : ℝ) < (dLocClamp sh_D D a 0 : ℝ) := hd_pos 0 (by omega)
    have h0_eq : dLocClamp sh_D D a 0 = dLoc sh_D D a 0 :=
      dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
    have hR0_le_d0 : (R0 : ℝ) ≤ (10011 / 10000 : ℝ) * (dLocClamp sh_D D a 0 : ℝ) :=
      (Int.cast_le.mpr hR0_le).trans (fpRem0_le_10011 (by rw [h0_eq]; exact (by decide : (10000 : Int) ≤ 2 ^ 192).trans hlb0))
    have hgb_ge1 : (1 : ℝ) ≤ (gammaBarRatCE160 m0 : ℝ) := by
      have h1 : gammaBarRatCE160 1 ≤ gammaBarRatCE160 m0 :=
        gammaBarRatCE160_mono le_rfl (by omega) (by unfold FP_MAX_Q at hqK; omega)
      have h2 : (1 : Rat) ≤ gammaBarRatCE160 m0 :=
        le_trans (by norm_num [gammaBarRatCE160, gammaBarCENum160, gammaBarCENum96, gammaBarCENum64, gammaBarCENum] : (1 : Rat) ≤ gammaBarRatCE160 1) h1
      exact_mod_cast h2
    set f : Nat → ℝ := fun j => (dLocClamp sh_D D a j : ℝ) / (dLocClamp sh_D D a 0 : ℝ)
    have hf_pos : ∀ j < q, 0 < f j := fun j hj => div_pos (hd_pos j hj) hd0_pos
    set P : ℝ := ∏ j ∈ Finset.range r0, f j
    set Q : ℝ := ∏ j ∈ Finset.Ico r0 m0, f j
    have hP_pos : 0 < P := Finset.prod_pos fun j hj => hf_pos j (by have := Finset.mem_range.mp hj; omega)
    have hQ_pos : 0 < Q := Finset.prod_pos fun j hj => hf_pos j (by have := (Finset.mem_Ico.mp hj).2; omega)
    have hsplit : ∏ j ∈ Finset.range m0, f j = P * Q := by
      have hdisj : Disjoint (Finset.range r0) (Finset.Ico r0 m0) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 => by have := Finset.mem_range.mp hj1; have := (Finset.mem_Ico.mp hj2).1; omega
      have hunion : Finset.range r0 ∪ Finset.Ico r0 m0 = Finset.range m0 := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← hunion, Finset.prod_union hdisj]
    have hQ_ge : ((2 : ℝ) ^ 12) ^ (m0 - r0) ≤ Q := by
      calc ((2 : ℝ) ^ 12) ^ (m0 - r0)
          = ∏ _j ∈ Finset.Ico r0 m0, (2 : ℝ) ^ 12 := by rw [Finset.prod_const, Nat.card_Ico]
        _ ≤ ∏ j ∈ Finset.Ico r0 m0, f j := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => by
            have hj1 := (Finset.mem_Ico.mp hj).1; have hj2 := (Finset.mem_Ico.mp hj).2
            have hcl_t := (dLocClamp_clamped_tail hqK hj1 (by omega) hD_pos hD_lll hlb0 hub0 hr0_cl).1
            exact (le_div_iff₀ hd0_pos).mpr hcl_t
    have hQ_rpow_ge : (1053 / 1000 : ℝ) ≤ Q ^ ((1 : ℝ) / (m0 : ℝ)) := by
      have h1 : ((2 : ℝ) ^ 12) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ Q ^ ((1 : ℝ) / (m0 : ℝ)) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        have h2 : (2 : ℝ) ^ 12 ≤ ((2 : ℝ) ^ 12) ^ (m0 - r0) := by
          conv_lhs => rw [← pow_one ((2 : ℝ) ^ 12)]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        exact h2.trans hQ_ge
      have h2 : (1053 / 1000 : ℝ) ≤ ((2 : ℝ) ^ 12) ^ ((1 : ℝ) / (m0 : ℝ)) := by
        have h160 : ((1053 / 1000 : ℝ) ^ m0) ≤ (2 : ℝ) ^ 12 :=
          (pow_le_pow_right₀ (by norm_num) (by unfold FP_MAX_Q at hqK; omega : m0 ≤ 160)).trans (by norm_num)
        have hm0_ne : (m0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h3 := Real.rpow_le_rpow (by positivity) h160 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m0 : ℝ))
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hm0_ne, Real.rpow_one] at h3
      exact h2.trans h1
    have hge_div : (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) * (P ^ ((1 : ℝ) / (m0 : ℝ)) * Q ^ ((1 : ℝ) / (m0 : ℝ))) ≤
        (R0 : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hge hd0_pos.le
      rw [mul_div_assoc, prod_rpow_div_const (by omega) hd0_pos (fun j hj => hd_pos j (by omega)),
          hsplit, Real.mul_rpow hP_pos.le hQ_pos.le] at h1
      exact h1
    have hR0_div : (R0 : ℝ) / (dLocClamp sh_D D a 0 : ℝ) ≤ 10011 / 10000 :=
      (div_le_iff₀ hd0_pos).mpr hR0_le_d0
    by_cases hP1 : 1 ≤ P
    · exfalso
      have hPr : 1 ≤ P ^ ((1 : ℝ) / (m0 : ℝ)) := Real.one_le_rpow hP1 (by positivity)
      have hPQ : (1053 / 1000 : ℝ) ≤ P ^ ((1 : ℝ) / (m0 : ℝ)) * Q ^ ((1 : ℝ) / (m0 : ℝ)) := by nlinarith
      nlinarith
    · push Not at hP1
      have hr0_ge2 : 2 ≤ r0 := by
        by_contra hlt2
        have hr0_eq1 : r0 = 1 := by omega
        have hP_eq1 : P = 1 := by
          dsimp only [P, f]; rw [hr0_eq1, Finset.prod_range_one, div_self hd0_pos.ne']
        linarith
      refine ⟨r0, hr0_ge2, hr0_lt.le, hr0_uncl, ?_⟩
      have hPr_le : P ^ ((1 : ℝ) / (r0 : ℝ)) ≤ P ^ ((1 : ℝ) / (m0 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hP_pos hP1.le (one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < r0)) (by exact_mod_cast hr0_lt.le))
      have hgb_mono : (gammaBarRatCE160 r0 : ℝ) ≤ (gammaBarRatCE160 m0 : ℝ) := by
        exact_mod_cast gammaBarRatCE160_mono (by omega) hr0_lt.le (by unfold FP_MAX_Q at hqK; omega)
      have hgb_r0_nn : (0 : ℝ) ≤ (gammaBarRatCE160 r0 : ℝ) := by unfold gammaBarRatCE160; positivity
      have h1 : (1012 / 1000 : ℝ) * (gammaBarRatCE160 r0 : ℝ) * P ^ ((1 : ℝ) / (r0 : ℝ)) ≤
          (R0 : ℝ) / (dLocClamp sh_D D a 0 : ℝ) := by
        have hA : P ^ ((1 : ℝ) / (r0 : ℝ)) ≤ P ^ ((1 : ℝ) / (m0 : ℝ)) * Q ^ ((1 : ℝ) / (m0 : ℝ)) := by
          nlinarith [Real.rpow_nonneg hP_pos.le ((1 : ℝ) / (m0 : ℝ))]
        have hB : (1012 / 1000 : ℝ) * (gammaBarRatCE160 r0 : ℝ) * P ^ ((1 : ℝ) / (r0 : ℝ)) ≤
            (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) * (P ^ ((1 : ℝ) / (m0 : ℝ)) * Q ^ ((1 : ℝ) / (m0 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgb_mono (by norm_num)) hA (Real.rpow_nonneg hP_pos.le _) (by positivity)
        exact hB.trans hge_div
      have h2 := (le_div_iff₀ hd0_pos).mp h1
      have h3 : P ^ ((1 : ℝ) / (r0 : ℝ)) * (dLocClamp sh_D D a 0 : ℝ) =
          (∏ j ∈ Finset.range r0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (r0 : ℝ)) := by
        have h := prod_rpow_div_const (m := r0) (f := fun j => (dLocClamp sh_D D a j : ℝ)) (c := (dLocClamp sh_D D a 0 : ℝ))
          (by omega) hd0_pos (fun j hj => hd_pos j (by omega))
        exact ((div_eq_iff hd0_pos.ne').mp h).symm
      nlinarith

/-- Primal `hex_lt` for `run_fp_enum_wrap_loc_primal_rm` (on `dLocClamp`). -/
private theorem primal_enum_hex_lt_loc {k hi sh_D a q : Nat} {R : Fin k → Fin k → ℤ} {MU : Nat → Nat → Int}
    {D : Nat → Int} (hdet : (Matrix.of R).det ≠ 0) (haq_hi : a + q ≤ hi) (hhi : hi ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hD_err : ∀ r (hr : r < hi), 0 < D r ∧
      (9999999 / 10000000 : ℝ) * (gsSqQ R r (by omega) : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P ∧
      (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r (by omega) : ℝ))
    (hD_lo : ∀ j < q, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ))
    (hD_lll : ∀ j, j + 1 < q → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ))
    (hmu : ∀ i j, i < q → j < i → |(MU (a + i) (a + j) : ℝ) / (2 : ℝ) ^ FP_P| ≤ 502 / 1000)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D D a 0)
    (hub0 : dLoc sh_D D a 0 < (2 : Int) ^ 256)
    (hrho_ub : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      (fpProjQForm R a q (by omega) y : ℝ) ≤ (gsSqQ R a (by omega) : ℝ) →
      (fpRho FP_P MU D a q y : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + (1 / 20000 : ℝ)) * (fpProjQForm R a q (by omega) y : ℝ)) :
    ∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D D a 0) →
      (R0 = fpRem0 (dLocClamp sh_D D a 0) ∨
        ∃ m0, 2 ≤ m0 ∧ m0 ≤ q ∧
          (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
            (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
      ∃ y0 : Nat → Int, (∃ t < q, y0 t ≠ 0) ∧
        fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q y0 < R0 := by
  intro R0 hR0_pos hR0_le hR0_lb
  have hD_pos : ∀ j < q, 0 < D (a + j) := fun j hj => (hD_err (a + j) (by omega)).1
  have hDa_pos : 0 < D a := (hD_err a (by omega)).1
  have h0_eq : dLocClamp sh_D D a 0 = dLoc sh_D D a 0 :=
    dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
  have hd0_pos : 0 < dLocClamp sh_D D a 0 := by rw [h0_eq]; exact lt_of_lt_of_le (by positivity) hlb0
  rcases hR0_lb with rfl | ⟨m0, hm2, hmq, hge⟩
  · exact ⟨fun t => if t = 0 then 1 else 0, ⟨0, by omega, by simp⟩,
      (fp_e0_in_tree (P := FP_ENUM_P) (MU := muLoc 46 MU a) (D := dLocClamp sh_D D a) (a := 0) (q := q) (by omega) hd0_pos).2⟩
  · obtain ⟨m1, hm1_2, hm1_le, hm1_uncl, hge1⟩ :=
      find_unclamped_ce_prefix hqK hm2 hmq hD_pos hD_lo hD_lll hlb0 hub0 hR0_le hge
    obtain ⟨y0, hnz, _, hy0_le⟩ := primal_exists_short_ce144 hdet (by omega : a + q ≤ k) hm1_2 (by omega) (by unfold FP_MAX_Q at hqK; omega)
    have hS : (0 : ℝ) < (2 : ℝ) ^ FP_P := pow_pos (by norm_num) FP_P
    have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
    have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast hDa_pos
    have hd0R : (0 : ℝ) < (dLocClamp sh_D D a 0 : ℝ) := by exact_mod_cast hd0_pos
    -- On unclamped `j < m1`, `D (a + j) ≤ (100000000 / 99999999) * dLocClamp j * 2^(64*sh_D)`!
    have hDj_le : ∀ j < m1, (D (a + j) : ℝ) ≤ (100000000 / 99999999 : ℝ) * ((dLocClamp sh_D D a j : ℝ) * (2 : ℝ) ^ (64 * sh_D)) := by
      intro j hj
      have hlb_j := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := j)).1
      have hge176 : (2 : ℝ) ^ 176 ≤ (dLocClamp sh_D D a j : ℝ) := by
        exact_mod_cast dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo j (by omega))
      rw [dLocClamp_eq_dLoc (hm1_uncl j hj)] at hge176 ⊢
      have h4 : (D (a + j) : ℝ) / (2 : ℝ) ^ (64 * sh_D) ≤ (100000000 / 99999999 : ℝ) * (dLoc sh_D D a j : ℝ) := by
        have h1e8 : (100000000 : ℝ) ≤ (2 : ℝ) ^ 176 := by norm_num
        linarith
      have h5 := (div_le_iff₀ h2sh).mp h4
      rw [mul_assoc] at h5; exact h5
    have hgm_le : (∏ j ∈ Finset.range m1, gsSqR R (a + j)) ^ ((1 : ℝ) / (m1 : ℝ)) ≤
        (10000002 / 10000000 : ℝ) *
          ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P) := by
      have h1 := prod_rpow_mul_le (m := m1) (f := fun j => gsSqR R (a + j))
        (g := fun j => (dLocClamp sh_D D a j : ℝ) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P)
        (α := (10000002 / 10000000 : ℝ)) (by omega) (by norm_num)
        (fun j hj => (gsSqR_pos R hdet (by omega)).le)
        (fun j hj => by
          rw [gsSqR_eq R (by omega)]
          have hA := (hD_err (a + j) (by omega)).2.1
          have hB := div_le_div_of_nonneg_right (hDj_le j hj) hS.le
          rw [mul_div_assoc] at hB
          have hpos : (0 : ℝ) ≤ (dLocClamp sh_D D a j : ℝ) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P :=
            div_nonneg (mul_nonneg (by exact_mod_cast (lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo j (by omega)))).le) h2sh.le) hS.le
          linarith)
      have h2 : (∏ j ∈ Finset.range m1, ((dLocClamp sh_D D a j : ℝ) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P)) ^ ((1 : ℝ) / (m1 : ℝ)) =
          (∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P := by
        have hpos_j : ∀ j < m1, (0 : ℝ) < (dLocClamp sh_D D a j : ℝ) := fun j hj => by
          exact_mod_cast lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo j (by omega)))
        have hc : (0 : ℝ) < (2 : ℝ) ^ FP_P / (2 : ℝ) ^ (64 * sh_D) := div_pos hS h2sh
        have heq := prod_rpow_div_const (m := m1) (f := fun j => (dLocClamp sh_D D a j : ℝ)) (c := (2 : ℝ) ^ FP_P / (2 : ℝ) ^ (64 * sh_D))
          (by omega) hc hpos_j
        rw [div_div_eq_mul_div] at heq
        convert heq.symm using 2
        refine Finset.prod_congr rfl fun j _ => by field_simp [hS.ne', h2sh.ne']
      rwa [h2] at h1
    have hgb_pos : (0 : ℝ) < (gammaBarRatCE160 m1 : ℝ) := gammaBarRatCE160_pos_real (by omega) (by unfold FP_MAX_Q at hqK; omega)
    have hprod_pos : 0 < (∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) :=
      Real.rpow_pos_of_pos (Finset.prod_pos fun j hj => by
        exact_mod_cast lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo j (by have := Finset.mem_range.mp hj; omega)))) _
    have hR0_le_Da : (R0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) ≤ (10011 / 10000 : ℝ) * (D a : ℝ) := by
      have h1 := (Int.cast_le.mpr hR0_le).trans (fpRem0_le_10011 (by rw [h0_eq]; exact (by decide : (10000 : Int) ≤ 2 ^ 192).trans hlb0))
      have h0_ub : (dLocClamp sh_D D a 0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) ≤ (D a : ℝ) := by
        rw [h0_eq]; have h := (dLoc_real_bounds (sh_D := sh_D) (D := D) (a := a) (r := 0)).2
        rw [Nat.add_zero] at h; exact (le_div_iff₀ h2sh).mp h
      nlinarith [mul_le_mul_of_nonneg_right h1 h2sh.le]
    have hge_mul : (1012 / 1000 : ℝ) * (gammaBarRatCE160 m1 : ℝ) *
        ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D)) ≤
        (R0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) := by
      have := mul_le_mul_of_nonneg_right hge1 h2sh.le; linarith
    have hy0_R0 : (fpProjQForm R a q (by omega) y0 : ℝ) * (2 : ℝ) ^ FP_P ≤
        (10000002 / 10000000 : ℝ) * (gammaBarRatCE160 m1 : ℝ) *
          ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D)) := by
      have h1 := hy0_le.trans (mul_le_mul_of_nonneg_left hgm_le hgb_pos.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hS.le
      have hR : (gammaBarRatCE160 m1 : ℝ) * ((10000002 / 10000000 : ℝ) *
          ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P)) * (2 : ℝ) ^ FP_P =
          (10000002 / 10000000 : ℝ) * (gammaBarRatCE160 m1 : ℝ) *
            ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D)) := by
        field_simp [hS.ne']
      linarith
    have hy0_le_gs : (fpProjQForm R a q (by omega) y0 : ℝ) ≤ (gsSqQ R a (by omega) : ℝ) := by
      have hDa_ub : (D a : ℝ) ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R a (by omega) : ℝ) * (2 : ℝ) ^ FP_P := by
        have := mul_le_mul_of_nonneg_right (hD_err a (by omega)).2.2 hS.le
        rwa [div_mul_cancel₀ _ hS.ne'] at this
      have hga_pos : (0 : ℝ) < (gsSqQ R a (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdet a (by omega)).2.1
      have h1 : (fpProjQForm R a q (by omega) y0 : ℝ) * (2 : ℝ) ^ FP_P ≤ (gsSqQ R a (by omega) : ℝ) * (2 : ℝ) ^ FP_P := by
        have hx_pos : 0 < (gammaBarRatCE160 m1 : ℝ) * ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D)) := by positivity
        linarith
      exact le_of_mul_le_mul_right h1 hS
    have hrho_g : (fpRho FP_P MU D a q y0 : ℝ) ≤ (1 + (1 / 20000 : ℝ)) * ((fpProjQForm R a q (by omega) y0 : ℝ) * (2 : ℝ) ^ FP_P) := by
      have h := mul_le_mul_of_nonneg_right (hrho_ub y0 hnz hy0_le_gs) hS.le
      rw [div_mul_cancel₀ _ hS.ne'] at h; linarith
    have hrho_g_lt2 : fpRho FP_P MU D a q y0 < 2 * D a := by
      have hR : (fpRho FP_P MU D a q y0 : ℝ) < ((2 * D a : Int) : ℝ) := by
        have hx_pos : 0 < (gammaBarRatCE160 m1 : ℝ) * ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D)) := by positivity
        push_cast; linarith
      exact Int.cast_lt.mp hR
    have hbridge := primal_fpRho_loc_le_glob_of_glob (by omega) hqK hD_pos hD_lo hD_lll hmu hlb0 hub0 hrho_g_lt2
    -- Note: `D a / (R0 * 2^(64*sh_D))` could be large if `R0` is very small, wait:
    -- `R0 ≥ 1.012 * gammaBar(m1) * (∏ dLocClamp)^(1/m1) ≥ 1.012 * 1 * (dLocClamp 0 / 15000)`, so `D a ≤ 15000 * R0 * 2^(64*sh_D)`!
    have hDa_le_R0 : (D a : ℝ) ≤ 15000 * ((R0 : ℝ) * (2 : ℝ) ^ (64 * sh_D)) := by
      have hgb_ge1 : (1 : ℝ) ≤ (gammaBarRatCE160 m1 : ℝ) := by
        have h1 : gammaBarRatCE160 1 ≤ gammaBarRatCE160 m1 :=
          gammaBarRatCE160_mono le_rfl (by omega) (by unfold FP_MAX_Q at hqK; omega)
        have h2 : (1 : Rat) ≤ gammaBarRatCE160 m1 := le_trans (by norm_num [gammaBarRatCE160, gammaBarCENum160, gammaBarCENum96, gammaBarCENum64, gammaBarCENum] : (1 : Rat) ≤ gammaBarRatCE160 1) h1
        exact_mod_cast h2
      have hgm_ge : (D a : ℝ) / 14900 ≤ (∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D) := by
        have hlow : ∀ j < m1, (D a : ℝ) / 14900 ≤ (dLocClamp sh_D D a j : ℝ) * (2 : ℝ) ^ (64 * sh_D) := fun j hj => by
          have h1 := hD_lo j (by omega)
          have h2 := hDj_le j hj
          nlinarith
        have hprod_ge : ((D a : ℝ) / 14900) ^ m1 ≤ ∏ j ∈ Finset.range m1, ((dLocClamp sh_D D a j : ℝ) * (2 : ℝ) ^ (64 * sh_D)) := by
          conv_lhs => rw [← Finset.card_range m1, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => hlow j (Finset.mem_range.mp hj))
        have hrp := Real.rpow_le_rpow (by positivity) hprod_ge (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m1 : ℝ))
        have hm1_ne : (m1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hm1_ne, Real.rpow_one] at hrp
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
            Real.mul_rpow (Finset.prod_nonneg fun j hj => by exact_mod_cast (lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hDa_pos hlb0 (hD_lo j (by have := Finset.mem_range.mp hj; omega)))).le) (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hm1_ne, Real.rpow_one] at hrp
        exact hrp
      nlinarith
    have hlt_mul : (fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q y0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) <
        (R0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) := by
      have hx_pos : 0 < (gammaBarRatCE160 m1 : ℝ) * ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D)) := by positivity
      have hR0_posR : (0 : ℝ) < (R0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) := mul_pos (by exact_mod_cast hR0_pos) h2sh
      linarith
    have hlt_R : (fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 q y0 : ℝ) < (R0 : ℝ) :=
      lt_of_mul_lt_mul_right hlt_mul h2sh.le
    exact ⟨y0, hnz, Int.cast_lt.mp hlt_R⟩

/-- Dual `hex_lt` for `run_fp_enum_wrap_loc_dual_rm` (on `dLocClamp`). -/
private theorem dual_enum_hex_lt_loc {k sh_D a q : Nat} {R : Fin k → Fin k → ℤ} {MU : Nat → Nat → Int}
    {D : Nat → Int} (hdet : (Matrix.of R).det ≠ 0) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hD0_eq : fpDualDQ q D a 0 = (2 : Int) ^ FP_P)
    (hD_pos : ∀ j < q, 0 < fpDualDQ q D a j)
    (hD_lo : ∀ j < q, (fpDualDQ q D a 0 : ℝ) ≤ 14885 * (fpDualDQ q D a j : ℝ))
    (hD_lll : ∀ j, j + 1 < q → (fpDualDQ q D a j : ℝ) ≤ (144 / 100 : ℝ) * (fpDualDQ q D a (j + 1) : ℝ))
    (hsuf_glob : ∀ r < q, ∀ w : Nat → Int,
      (∀ u, r < u → u < q → |(w u : ℝ) + (fpSj (fpDualMUQ q MU a) 0 u q w : ℝ) / (2 : ℝ) ^ FP_P| ≤ 123) →
      ∀ u, r < u → u < q → (w u).natAbs ≤ 10200)
    (hlb0 : (2 : Int) ^ 192 ≤ dLoc sh_D (fpDualDQ q D a) 0 0)
    (hub0 : dLoc sh_D (fpDualDQ q D a) 0 0 < (2 : Int) ^ 256)
    (hpert_lb : ∀ j < q, (999999 / 1000000 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) ≤
      (fpDualDQ q D a j : ℝ) / (2 : ℝ) ^ FP_P)
    (hrho_ub : ∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2 ≤ 1 →
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + (1 / 20000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2)) :
    ∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D (fpDualDQ q D a) 0 0) →
      (R0 = fpRem0 (dLocClamp sh_D (fpDualDQ q D a) 0 0) ∨
        ∃ m0, 2 ≤ m0 ∧ m0 ≤ q ∧
          (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
            (∏ j ∈ Finset.range m0, (dLocClamp sh_D (fpDualDQ q D a) 0 j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
      ∃ z0 : Nat → Int, (∃ t < q, z0 t ≠ 0) ∧
        fpRho FP_ENUM_P (muLoc 46 (fpDualMUQ q MU a) 0) (dLocClamp sh_D (fpDualDQ q D a) 0) 0 q z0 < R0 := by
  intro R0 hR0_pos hR0_le hR0_lb
  set D_d := fpDualDQ q D a
  have hD0_pos : 0 < D_d 0 := hD_pos 0 (by omega)
  have h0_eq : dLocClamp sh_D D_d 0 0 = dLoc sh_D D_d 0 0 :=
    dLocClamp_eq_dLoc (lt_trans hub0 (pow_lt_pow_right₀ (by norm_num) (by decide)))
  have hd0_pos : 0 < dLocClamp sh_D D_d 0 0 := by rw [h0_eq]; exact lt_of_lt_of_le (by positivity) hlb0
  rcases hR0_lb with rfl | ⟨m0, hm2, hmq, hge⟩
  · exact ⟨fun t => if t = 0 then 1 else 0, ⟨0, by omega, by simp⟩,
      (fp_e0_in_tree (P := FP_ENUM_P) (MU := muLoc 46 (fpDualMUQ q MU a) 0) (D := dLocClamp sh_D D_d 0) (a := 0) (q := q) (by omega) hd0_pos).2⟩
  · obtain ⟨m1, hm1_2, hm1_le, hm1_uncl, hge1⟩ :=
      find_unclamped_ce_prefix (a := 0) (D := D_d) hqK hm2 hmq
        (fun j hj => by simpa only [Nat.zero_add] using hD_pos j hj)
        (fun j hj => by simpa only [Nat.zero_add] using hD_lo j hj)
        (fun j hj => by simpa only [Nat.zero_add] using hD_lll j hj) hlb0 hub0 hR0_le hge
    obtain ⟨z0, hnz, _, hz0_le⟩ := dual_exists_short_ce144 hdet haq hm1_2 (by omega) (by unfold FP_MAX_Q at hqK; omega)
    have hS : (0 : ℝ) < (2 : ℝ) ^ FP_P := pow_pos (by norm_num) FP_P
    have h2sh : (0 : ℝ) < (2 : ℝ) ^ (64 * sh_D) := by positivity
    have hD0_R : (D_d 0 : ℝ) = (2 : ℝ) ^ FP_P := by rw [hD0_eq]; push_cast; rfl
    have hDj_le : ∀ j < m1, (D_d j : ℝ) ≤ (100000000 / 99999999 : ℝ) * ((dLocClamp sh_D D_d 0 j : ℝ) * (2 : ℝ) ^ (64 * sh_D)) := by
      intro j hj
      have hlb_j := (dLoc_real_bounds (sh_D := sh_D) (D := D_d) (a := 0) (r := j)).1
      simp only [Nat.zero_add] at hlb_j
      have hge176 : (2 : ℝ) ^ 176 ≤ (dLocClamp sh_D D_d 0 j : ℝ) := by
        exact_mod_cast dLocClamp_ge_pow176 hD0_pos hlb0 (by simpa only [Nat.zero_add] using hD_lo j (by omega))
      rw [dLocClamp_eq_dLoc (hm1_uncl j hj)] at hge176 ⊢
      have h4 : (D_d j : ℝ) / (2 : ℝ) ^ (64 * sh_D) ≤ (100000000 / 99999999 : ℝ) * (dLoc sh_D D_d 0 j : ℝ) := by
        have h1e8 : (100000000 : ℝ) ≤ (2 : ℝ) ^ 176 := by norm_num
        linarith
      have h5 := (div_le_iff₀ h2sh).mp h4
      rw [mul_assoc] at h5; exact h5
    have hgm_le : (∏ j ∈ Finset.range m1, (gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))) ^ ((1 : ℝ) / (m1 : ℝ)) ≤
        (1000002 / 1000000 : ℝ) *
          ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D_d 0 j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P) := by
      have h1 := prod_rpow_mul_le (m := m1)
        (f := fun j => gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))
        (g := fun j => (dLocClamp sh_D D_d 0 j : ℝ) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P)
        (α := (1000002 / 1000000 : ℝ)) (by omega) (by norm_num)
        (fun j hj => div_nonneg (gsSqR_pos R hdet (by omega)).le (gsSqR_pos R hdet (by omega)).le)
        (fun j hj => by
          have hA := hpert_lb j (by omega)
          have hB := div_le_div_of_nonneg_right (hDj_le j hj) hS.le
          rw [mul_div_assoc] at hB
          have hpos : (0 : ℝ) ≤ (dLocClamp sh_D D_d 0 j : ℝ) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P :=
            div_nonneg (mul_nonneg (by exact_mod_cast (lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hD0_pos hlb0 (by simpa only [Nat.zero_add] using hD_lo j (by omega)))).le) h2sh.le) hS.le
          linarith)
      have h2 : (∏ j ∈ Finset.range m1, ((dLocClamp sh_D D_d 0 j : ℝ) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P)) ^ ((1 : ℝ) / (m1 : ℝ)) =
          (∏ j ∈ Finset.range m1, (dLocClamp sh_D D_d 0 j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P := by
        have hpos_j : ∀ j < m1, (0 : ℝ) < (dLocClamp sh_D D_d 0 j : ℝ) := fun j hj => by
          exact_mod_cast lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hD0_pos hlb0 (by simpa only [Nat.zero_add] using hD_lo j (by omega)))
        have hc : (0 : ℝ) < (2 : ℝ) ^ FP_P / (2 : ℝ) ^ (64 * sh_D) := div_pos hS h2sh
        have heq := prod_rpow_div_const (m := m1) (f := fun j => (dLocClamp sh_D D_d 0 j : ℝ)) (c := (2 : ℝ) ^ FP_P / (2 : ℝ) ^ (64 * sh_D))
          (by omega) hc hpos_j
        rw [div_div_eq_mul_div] at heq
        convert heq.symm using 2
        refine Finset.prod_congr rfl fun j _ => by field_simp [hS.ne', h2sh.ne']
      rwa [h2] at h1
    have hgb_pos : (0 : ℝ) < (gammaBarRatCE160 m1 : ℝ) := gammaBarRatCE160_pos_real (by omega) (by unfold FP_MAX_Q at hqK; omega)
    have hprod_pos : 0 < (∏ j ∈ Finset.range m1, (dLocClamp sh_D D_d 0 j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) :=
      Real.rpow_pos_of_pos (Finset.prod_pos fun j hj => by
        exact_mod_cast lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hD0_pos hlb0 (by simpa only [Nat.zero_add] using hD_lo j (by have := Finset.mem_range.mp hj; omega)))) _
    have hR0_le_D0 : (R0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) ≤ (10011 / 10000 : ℝ) * (2 : ℝ) ^ FP_P := by
      have h1 := (Int.cast_le.mpr hR0_le).trans (fpRem0_le_10011 (by rw [h0_eq]; exact (by decide : (10000 : Int) ≤ 2 ^ 192).trans hlb0))
      have h0_ub : (dLocClamp sh_D D_d 0 0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) ≤ (2 : ℝ) ^ FP_P := by
        rw [h0_eq, ← hD0_R]; have h := (dLoc_real_bounds (sh_D := sh_D) (D := D_d) (a := 0) (r := 0)).2
        rw [Nat.zero_add] at h; exact (le_div_iff₀ h2sh).mp h
      nlinarith [mul_le_mul_of_nonneg_right h1 h2sh.le]
    have hge_mul : (1012 / 1000 : ℝ) * (gammaBarRatCE160 m1 : ℝ) *
        ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D_d 0 j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D)) ≤
        (R0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) := by
      have := mul_le_mul_of_nonneg_right hge1 h2sh.le; linarith
    conv_lhs at hz0_le => rw [gsSqR_eq R (by omega)]
    have hz0_R0 : ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z0 (q - 1 - t) : ℝ)) c ^ 2) * (2 : ℝ) ^ FP_P ≤
        (1000002 / 1000000 : ℝ) * (gammaBarRatCE160 m1 : ℝ) *
          ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D_d 0 j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D)) := by
      have h1 := hz0_le.trans (mul_le_mul_of_nonneg_left hgm_le hgb_pos.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hS.le
      have hR : (gammaBarRatCE160 m1 : ℝ) * ((1000002 / 1000000 : ℝ) *
          ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D_d 0 j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D) / (2 : ℝ) ^ FP_P)) * (2 : ℝ) ^ FP_P =
          (1000002 / 1000000 : ℝ) * (gammaBarRatCE160 m1 : ℝ) *
            ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D_d 0 j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D)) := by
        field_simp [hS.ne']
      linarith
    have hx_pos : 0 < (gammaBarRatCE160 m1 : ℝ) * ((∏ j ∈ Finset.range m1, (dLocClamp sh_D D_d 0 j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D)) := by positivity
    have hz0_le1 : (gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z0 (q - 1 - t) : ℝ)) c ^ 2 ≤ 1 := by
      have h1 : ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z0 (q - 1 - t) : ℝ)) c ^ 2) * (2 : ℝ) ^ FP_P ≤ 1 * (2 : ℝ) ^ FP_P := by
        linarith
      exact le_of_mul_le_mul_right h1 hS
    have hrho_g : (fpRho FP_P (fpDualMUQ q MU a) D_d 0 q z0 : ℝ) ≤
        (1 + (1 / 20000 : ℝ)) * (((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z0 (q - 1 - t) : ℝ)) c ^ 2) * (2 : ℝ) ^ FP_P) := by
      have h := mul_le_mul_of_nonneg_right (hrho_ub z0 hnz hz0_le1) hS.le
      rw [div_mul_cancel₀ _ hS.ne'] at h; linarith
    have hrho_g_lt_rem0 : fpRho FP_P (fpDualMUQ q MU a) D_d 0 q z0 < fpRem0 (D_d 0) := by
      have hR : (fpRho FP_P (fpDualMUQ q MU a) D_d 0 q z0 : ℝ) < (fpRem0 (D_d 0) : ℝ) := by
        have hgt : (D_d 0 : ℝ) < (fpRem0 (D_d 0) : ℝ) := by exact_mod_cast fpRem0_gt hD0_pos
        linarith
      exact Int.cast_lt.mp hR
    have hD0_ge10k : (10000 : Int) ≤ D_d 0 := by
      rw [hD0_eq]
      exact (by decide : (10000 : Int) ≤ 2 ^ 14).trans (pow_le_pow_right₀ (by decide) (by decide : 14 ≤ FP_P))
    have hbridge := dual_fpRho_loc_le_glob_of_glob (by omega) hqK hD_pos hD_lo hD_lll hsuf_glob hlb0 hub0 hD0_ge10k hrho_g_lt_rem0
    have hD0_le_R0 : (D_d 0 : ℝ) ≤ 15000 * ((R0 : ℝ) * (2 : ℝ) ^ (64 * sh_D)) := by
      have hgb_ge1 : (1 : ℝ) ≤ (gammaBarRatCE160 m1 : ℝ) := by
        have h1 : gammaBarRatCE160 1 ≤ gammaBarRatCE160 m1 :=
          gammaBarRatCE160_mono le_rfl (by omega) (by unfold FP_MAX_Q at hqK; omega)
        have h2 : (1 : Rat) ≤ gammaBarRatCE160 m1 := le_trans (by norm_num [gammaBarRatCE160, gammaBarCENum160, gammaBarCENum96, gammaBarCENum64, gammaBarCENum] : (1 : Rat) ≤ gammaBarRatCE160 1) h1
        exact_mod_cast h2
      have hgm_ge : (D_d 0 : ℝ) / 14900 ≤ (∏ j ∈ Finset.range m1, (dLocClamp sh_D D_d 0 j : ℝ)) ^ ((1 : ℝ) / (m1 : ℝ)) * (2 : ℝ) ^ (64 * sh_D) := by
        have hlow : ∀ j < m1, (D_d 0 : ℝ) / 14900 ≤ (dLocClamp sh_D D_d 0 j : ℝ) * (2 : ℝ) ^ (64 * sh_D) := fun j hj => by
          have h1 := hD_lo j (by omega); have h2 := hDj_le j hj; nlinarith
        have hprod_ge : ((D_d 0 : ℝ) / 14900) ^ m1 ≤ ∏ j ∈ Finset.range m1, ((dLocClamp sh_D D_d 0 j : ℝ) * (2 : ℝ) ^ (64 * sh_D)) := by
          conv_lhs => rw [← Finset.card_range m1, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => hlow j (Finset.mem_range.mp hj))
        have hrp := Real.rpow_le_rpow (by positivity) hprod_ge (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m1 : ℝ))
        have hm1_ne : (m1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hm1_ne, Real.rpow_one] at hrp
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
            Real.mul_rpow (Finset.prod_nonneg fun j hj => by exact_mod_cast (lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 hD0_pos hlb0 (by simpa only [Nat.zero_add] using hD_lo j (by have := Finset.mem_range.mp hj; omega)))).le) (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hm1_ne, Real.rpow_one] at hrp
        exact hrp
      nlinarith
    have hlt_mul : (fpRho FP_ENUM_P (muLoc 46 (fpDualMUQ q MU a) 0) (dLocClamp sh_D D_d 0) 0 q z0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) <
        (R0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) := by
      have hR0_posR : (0 : ℝ) < (R0 : ℝ) * (2 : ℝ) ^ (64 * sh_D) := mul_pos (by exact_mod_cast hR0_pos) h2sh
      linarith
    have hlt_R : (fpRho FP_ENUM_P (muLoc 46 (fpDualMUQ q MU a) 0) (dLocClamp sh_D D_d 0) 0 q z0 : ℝ) < (R0 : ℝ) :=
      lt_of_mul_lt_mul_right hlt_mul h2sh.le
    exact ⟨z0, hnz, Int.cast_lt.mp hlt_R⟩

private theorem fpProjQForm_ge_gsLoBound {k a q : Nat} {R : Fin k → Fin k → ℤ} {z : Nat → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (haq : a + q ≤ k) (hnz : ∃ t < q, z t ≠ 0)
    (hgs_lo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a) :
    (1 / 14884 : ℝ) * (gsSqQ R a (by omega) : ℝ) ≤ (fpProjQForm R a q haq z : ℝ) := by
  have hS : (Finset.range q).filter (fun t => z t ≠ 0) |>.Nonempty := by
    obtain ⟨t, ht, htnz⟩ := hnz
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, htnz⟩⟩
  let tmax := ((Finset.range q).filter (fun t => z t ≠ 0)).max' hS
  have htmax_mem := Finset.max'_mem _ hS
  have htmax_lt : tmax < q := Finset.mem_range.mp (Finset.mem_filter.mp htmax_mem).1
  have htmax_nz : z tmax ≠ 0 := (Finset.mem_filter.mp htmax_mem).2
  have htmax_top : ∀ t, tmax < t → t < q → z t = 0 := fun t ht1 ht2 => by
    by_contra hne
    have hmem : t ∈ (Finset.range q).filter (fun t => z t ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hne⟩
    have hle := Finset.le_max' ((Finset.range q).filter (fun t => z t ≠ 0)) t hmem
    omega
  have hterm_ge : gsSqQ R (a + tmax) (by omega) ≤ fpProjQForm R a q haq z := by
    unfold fpProjQForm
    have h1 := Finset.single_le_sum (f := fun r =>
      if hr : r < q then
        gsSqQ R (a + r) (by omega) * ((z r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
      else 0)
      (fun r _ => by split_ifs; exact mul_nonneg (bStar_props R hdet (a + r) (by omega)).2.1.le (sq_nonneg _); exact le_rfl)
      (Finset.mem_range.mpr htmax_lt)
    simp only [htmax_lt, dite_true] at h1
    have hsum0 : (∑ t ∈ Finset.Ico (tmax + 1) q,
        if ht : t < q then (z t : ℚ) * gsMuQ R (a + t) (a + tmax) (by omega) (by omega) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
        simp [ht2, htmax_top t (by omega) ht2]
    rw [hsum0, add_zero] at h1
    have hz2 : (1 : ℚ) ≤ (z tmax : ℚ) ^ 2 := by
      have hI : (1 : ℤ) ≤ z tmax * z tmax := by rcases lt_or_gt_of_ne htmax_nz with h | h <;> nlinarith
      have hQ : (1 : ℚ) ≤ (z tmax : ℚ) * (z tmax : ℚ) := by exact_mod_cast hI
      linarith [sq (z tmax : ℚ)]
    have hpos := (bStar_props R hdet (a + tmax) (by omega)).2.1.le
    nlinarith
  have hlo := hgs_lo tmax htmax_lt
  unfold gsLoBound at hlo
  rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)] at hlo
  have hga_pos : (0 : ℝ) < (gsSqQ R a (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdet a (by omega)).2.1
  have h1 := (le_div_iff₀ hga_pos).mp hlo
  have h2 : (gsSqQ R (a + tmax) (by omega) : ℝ) ≤ (fpProjQForm R a q haq z : ℝ) := by exact_mod_cast hterm_ge
  linarith [show (1 : ℝ) / 122 ^ 2 = 1 / 14884 by norm_num]

private theorem primal_pass_lt_loc {S proj gsa : ℝ} {rhoG rhoL da : Int} {kap : Nat}
    (hkap : kap = 999 ∨ kap = 953) (hS : 0 < S) (hga : 0 < gsa)
    (hlt : 1000 * rhoL < (kap : Int) * da)
    (hdiff : |(rhoL : ℝ) - (rhoG : ℝ)| ≤ (4 / 100000000 : ℝ) * (da : ℝ))
    (h1 : (1 - (1 / 20000 : ℝ)) * proj ≤ (rhoG : ℝ) / S)
    (h2 : (da : ℝ) / S ≤ (10000001 / 10000000 : ℝ) * gsa) :
    proj < (((kap + 1 : Nat) : ℝ) / 1000) * gsa := by
  have hltR : (1000 : ℝ) * ((rhoL : ℝ) / S) < (kap : ℝ) * ((da : ℝ) / S) := by
    have ha : (1000 : ℝ) * (rhoL : ℝ) < (kap : ℝ) * (da : ℝ) := by exact_mod_cast hlt
    have hb := div_lt_div_of_pos_right ha hS
    simpa only [mul_div_assoc] using hb
  have hdiffS : (rhoG : ℝ) / S ≤ (rhoL : ℝ) / S + (4 / 100000000 : ℝ) * ((da : ℝ) / S) := by
    have h := (abs_le.mp hdiff).1
    have hd := div_le_div_of_nonneg_right (by linarith : (rhoG : ℝ) ≤ (rhoL : ℝ) + (4 / 100000000 : ℝ) * (da : ℝ)) hS.le
    rw [add_div, mul_div_assoc] at hd; exact hd
  rcases hkap with rfl | rfl <;> push_cast <;> linarith

private theorem primal_postMin_le_loc {S gs1 projB projZ gsa : ℝ} {rhoBG rhoZG rhoBL rhoZL da : Int} (hS : 0 < S)
    (hgs1_nn : 0 ≤ gs1) (hgs1_le : gs1 ≤ projB) (hmin : rhoBL ≤ rhoZL)
    (hdiffB : |(rhoBL : ℝ) - (rhoBG : ℝ)| ≤ (4 / 100000000 : ℝ) * (da : ℝ))
    (hdiffZ : (rhoZL : ℝ) ≤ (rhoZG : ℝ) + (1 / 1000000000 : ℝ) * (da : ℝ))
    (hda_ub : (da : ℝ) / S ≤ (10000001 / 10000000 : ℝ) * gsa)
    (hprojZ_lo : (1 / 14884 : ℝ) * gsa ≤ projZ)
    (hbx_lb : (1 - (1 / 20000 : ℝ)) * projB ≤ (rhoBG : ℝ) / S)
    (hz_ub : (rhoZG : ℝ) / S ≤ (1 + (1 / 20000 : ℝ)) * projZ) :
    (9989 : ℝ) * gs1 ≤ (10000 : ℝ) * projZ := by
  have h1 : (rhoBG : ℝ) ≤ (rhoZG : ℝ) + (41 / 1000000000 : ℝ) * (da : ℝ) := by
    have hB := (abs_le.mp hdiffB).1
    have hminR : (rhoBL : ℝ) ≤ (rhoZL : ℝ) := by exact_mod_cast hmin
    linarith
  have h1S : (rhoBG : ℝ) / S ≤ (rhoZG : ℝ) / S + (41 / 1000000000 : ℝ) * ((da : ℝ) / S) := by
    have hd := div_le_div_of_nonneg_right h1 hS.le
    rw [add_div, mul_div_assoc] at hd; exact hd
  linarith

private theorem primal_clean_loc {S projZ gsa : ℝ} {rhoZG rhoBL rhoZL da : Int} {kap : Nat}
    (hkap : kap = 999 ∨ kap = 953) (hS : 0 < S) (hga : 0 < gsa)
    (hge : (kap : Int) * da ≤ 1000 * rhoBL) (hmin : rhoBL ≤ rhoZL)
    (hdiffZ : (rhoZL : ℝ) ≤ (rhoZG : ℝ) + (1 / 1000000000 : ℝ) * (da : ℝ))
    (hea : (9999999 / 10000000 : ℝ) * gsa ≤ (da : ℝ) / S)
    (hz_ub : (rhoZG : ℝ) / S ≤ (1 + (1 / 20000 : ℝ)) * projZ) :
    ((10 * kap - 1 : Nat) : ℝ) * gsa ≤ (10000 : ℝ) * projZ := by
  have hgeR : (kap : ℝ) * ((da : ℝ) / S) ≤ (1000 : ℝ) * ((rhoBL : ℝ) / S) := by
    have ha : (kap : ℝ) * (da : ℝ) ≤ (1000 : ℝ) * (rhoBL : ℝ) := by exact_mod_cast hge
    have hd := div_le_div_of_nonneg_right ha hS.le
    simpa only [mul_div_assoc] using hd
  have hrho : (rhoBL : ℝ) / S ≤ (rhoZG : ℝ) / S + (1 / 1000000000 : ℝ) * ((da : ℝ) / S) := by
    have hminR : (rhoBL : ℝ) ≤ (rhoZL : ℝ) := by exact_mod_cast hmin
    have hd := div_le_div_of_nonneg_right (by linarith : (rhoBL : ℝ) ≤ (rhoZG : ℝ) + (1 / 1000000000 : ℝ) * (da : ℝ)) hS.le
    rw [add_div, mul_div_assoc] at hd; exact hd
  rcases hkap with rfl | rfl <;> norm_num at * <;> linarith

private theorem dual_pass_lt_loc {SI : Int} {qd : ℝ} {rhoG rhoL : Int} {kap : Nat}
    (hkap : kap = 999 ∨ kap = 953) (hSI : 0 < SI) (_hqd_nn : 0 ≤ qd)
    (hlt : 1000 * rhoL < (kap : Int) * SI)
    (hdiff : |(rhoL : ℝ) - (rhoG : ℝ)| ≤ (4 / 100000000 : ℝ) * (SI : ℝ))
    (h1 : (1 - (1 / 20000 : ℝ)) * qd ≤ (rhoG : ℝ) / (SI : ℝ)) :
    qd < (((kap + 1 : Nat) : ℝ) / 1000) := by
  have hS : (0 : ℝ) < (SI : ℝ) := by exact_mod_cast hSI
  have hltR : (1000 : ℝ) * ((rhoL : ℝ) / (SI : ℝ)) < (kap : ℝ) := by
    have ha : (1000 : ℝ) * (rhoL : ℝ) < (kap : ℝ) * (SI : ℝ) := by exact_mod_cast hlt
    have hb := div_lt_div_of_pos_right ha hS
    rw [mul_div_cancel_right₀ _ hS.ne'] at hb
    simpa only [mul_div_assoc] using hb
  have hdiffS : (rhoG : ℝ) / (SI : ℝ) ≤ (rhoL : ℝ) / (SI : ℝ) + (4 / 100000000 : ℝ) := by
    have h := (abs_le.mp hdiff).1
    have hd := div_le_div_of_nonneg_right (by linarith : (rhoG : ℝ) ≤ (rhoL : ℝ) + (4 / 100000000 : ℝ) * (SI : ℝ)) hS.le
    rw [add_div, mul_div_cancel_right₀ _ hS.ne'] at hd; exact hd
  rcases hkap with rfl | rfl <;> push_cast <;> linarith

private theorem dual_clean_loc {SI : Int} {qd : ℝ} {rhoZG rhoBL rhoZL : Int} {kap : Nat}
    (hkap : kap = 999 ∨ kap = 953) (hSI : 0 < SI)
    (hge : (kap : Int) * SI ≤ 1000 * rhoBL) (hmin : rhoBL ≤ rhoZL)
    (hdiffZ : (rhoZL : ℝ) ≤ (rhoZG : ℝ) + (1 / 1000000000 : ℝ) * (SI : ℝ))
    (hz_ub : (rhoZG : ℝ) / (SI : ℝ) ≤ (1 + (1 / 20000 : ℝ)) * qd) :
    ((10 * kap - 1 : Nat) : ℝ) ≤ (10000 : ℝ) * qd := by
  have hS : (0 : ℝ) < (SI : ℝ) := by exact_mod_cast hSI
  have hgeR : (kap : ℝ) ≤ (1000 : ℝ) * ((rhoBL : ℝ) / (SI : ℝ)) := by
    have ha : (kap : ℝ) * (SI : ℝ) ≤ (1000 : ℝ) * (rhoBL : ℝ) := by exact_mod_cast hge
    have hb := div_le_div_of_nonneg_right ha hS.le
    rw [mul_div_cancel_right₀ _ hS.ne'] at hb
    simpa only [mul_div_assoc] using hb
  have hrho : (rhoBL : ℝ) / (SI : ℝ) ≤ (rhoZG : ℝ) / (SI : ℝ) + (1 / 1000000000 : ℝ) := by
    have hminR : (rhoBL : ℝ) ≤ (rhoZL : ℝ) := by exact_mod_cast hmin
    have hd := div_le_div_of_nonneg_right (by linarith : (rhoBL : ℝ) ≤ (rhoZG : ℝ) + (1 / 1000000000 : ℝ) * (SI : ℝ)) hS.le
    rw [add_div, mul_div_cancel_right₀ _ hS.ne'] at hd; exact hd
  rcases hkap with rfl | rfl <;> norm_num at * <;> linarith

/-- Helper for primal comparison tail (`2956..2987`): computes `bi_cmp_s(1000 * bestRem, kap * D[a])`. -/
private theorem run_dstep_primal_cmp {regions : MemoryRegions} {k inL outL a stop sp kap : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {frs : Fin 5 → SDBoundaries} {brVal daVal : Int} {s10 : State}
    (ha_lt : a < k) (hq_le : a ≤ stop) (hstop_lt63 : stop < 2 ^ 63)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 60)
    (hbr_nn : 0 ≤ brVal) (hbr_fit : 1000 * brVal < (2 : Int) ^ (64 * FP_L_W - 1))
    (hda_nn : 0 ≤ daVal) (hda_fit : (kap : Int) * daVal < (2 : Int) ^ (64 * FP_L_W - 1))
    (hpc10 : s10.pc = BitVec.ofNat 64 (4096 + 4 * 2956))
    (hregs10 : FPRegs dlay.toFPLayout s10)
    (hstk10 : HasSDStack dlay sp frs s10)
    (hkap : SDThresh dlay sp (stop - a) kap s10)
    (hpeb0 : rdW s10 (dlay.db + 104) = BitVec.ofNat 64 dlay.eb)
    (hpbr : rdW s10 (dlay.eb + 104) = BitVec.ofNat 64 dlay.bestRemAddr)
    (ha_w : rdW s10 (dlay.db + 216) = BitVec.ofNat 64 a)
    (hstop_w : rdW s10 (dlay.db + 224) = BitVec.ofNat 64 stop)
    (hbr_val : getS s10 dlay.bestRemAddr FP_L_W = brVal)
    (hda_val : getS s10 (dlay.dAddr a) FP_L_W = daVal) :
    ∃ s32 : State,
      GuardedRunsLe regions s10 s32 (89 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (89 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) ∧
      s32.pc = BitVec.ofNat 64 (4096 + 4 * 2988) ∧
      FPRegs dlay.toFPLayout s32 ∧
      MemExcept s10 s32 (fun addr => InRange addr (dlay.slot 16) (dlay.slot 20)) ∧
      s32.getReg .x10 = (if 1000 * brVal < (kap : Int) * daVal then BitVec.ofInt 64 (-1)
        else if (kap : Int) * daVal < 1000 * brVal then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := by
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 62 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 62 by decide)
  have hdb13r := dlay.dbHdr_ok.toRead.word (show 13 < 62 by decide)
  have heb13 := dlay.ehdr_ok.toRead.word (show 13 < 16 by decide)
  have hsl16_ok : BufOk regions (dlay.slot 16) FP_L_W true := by simpa using dlay.slot_ok (idx := 16) (w := 1) (by decide)
  have hsl18_ok : BufOk regions (dlay.slot 18) FP_L_W true := by simpa using dlay.slot_ok (idx := 18) (w := 1) (by decide)
  have hdb_lt := dlay.db_lt_pow64
  obtain ⟨s11, r11, hpc11, hm11, hregs11, hx5_11, hr11⟩ := call_load_db dlay (idx := 2956) (by decide) hpc10 dec_2956
    (pc_jal_bwd (idx := 2956) (off := 2092956) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs10
  obtain ⟨s12, r12, hpc12, hm12, hx6_12, hr12⟩ := step_ld_ex (idx := 2957) (addr := dlay.db + 104) (by decide) hpc11 dec_2957
    (by rw [hx5_11, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    hdb13r.1 hdb13r.2.1 hdb13r.2.2 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx11_13, hr13⟩ := step_ld_ex (idx := 2958) (addr := dlay.eb + 104) (by decide) hpc12 dec_2958
    (by rw [hx6_12, rdW_of_mem_eq hm11, hpeb0, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    heb13.1 heb13.2.1 heb13.2.2 (by decide)
  have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x6 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr13 r hne.2).trans (hr12 r hne.1)) hregs11
  obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2959) (slot := 16)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc13 hregs13.hx18 hregs13.hx22 dec_2959 dec_2960 dec_2961
  obtain ⟨s15, r15, hpc15, hm15, hx12_15, hr15⟩ := step_li_nat_ex (idx := 2962) (rd := .x12) (rd_nat := 1000)
    (by decide) hpc14 dec_2962 (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx13_16, hr16⟩ := step_mv_bv_ex (idx := 2963) (by decide) hpc15 dec_2963
    ((hr15 .x9 (by decide)).trans ((hr14 .x9 (by decide)).trans hregs13.hx9)) (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx1_17, hr17⟩ := step_jal_ex (idx := 2964) (target := lbl_bi_mul_small) (by decide) hpc16 dec_2964
    (pc_jal_bwd (idx := 2964) (off := 2088324) (target := 757) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm17_10 : s17.mem = s10.mem := hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11)))))
  have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr17 r hne.1).trans ((hr16 r hne.2.2.2).trans ((hr15 r hne.2.2.1).trans (hr14 r hne.2.1)))) hregs13
  have hsl16_lt_br : dlay.slot 16 + 8 * FP_L_W ≤ dlay.bestRemAddr := by
    simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
      EnumLayout.bestXBase, EnumLayout.xBase, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
      FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
      FPLayout.slot]; omega
  obtain ⟨s18, r18, hpc18, hreg18, hmem18, hmul18⟩ := run_bi_mul_small (ret := 2965) (m := BitVec.ofNat 64 1000)
    hsl16_ok dlay.bestRem_ok.toRead (Or.inr (Or.inl hsl16_lt_br)) hLW_lt (by decide) hpc17 hx1_17
    ((hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans hx10_14)))
    ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans
      (by rw [hx11_13, rdW_of_mem_eq (hm12.trans hm11), hpbr])))))
    ((hr17 .x12 (by decide)).trans ((hr16 .x12 (by decide)).trans hx12_15))
    ((hr17 .x13 (by decide)).trans hx13_16)
  have hregs18 : FPRegs dlay.toFPLayout s18 := FPRegs.of_leaf hreg18 hregs17
  have hsl16_val : getS s18 (dlay.slot 16) FP_L_W = 1000 * brVal := by
    have hsrc : getS s17 dlay.bestRemAddr FP_L_W = brVal := by rw [getS_of_mem_eq hm17_10, hbr_val]
    have h := getS_mul_small_nat hLW_pos (by decide : 1000 < 2 ^ 64) hmul18 (by rw [hsrc]; exact hbr_nn)
      (by rw [hsrc, Nat.cast_ofNat]; exact hbr_fit)
    rw [hsrc, Nat.cast_ofNat] at h; exact h
  have hmem_10_18 : MemExcept s10 s18 (fun addr => InRange addr (dlay.slot 16) (dlay.slot 16 + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm17_10 _).trans (MemExcept.of_memOnlyIn_range hmem18)
  obtain ⟨s19, r19, hpc19, hm19, hregs19, hx5_19, hr19⟩ := call_load_db dlay (idx := 2965) (by decide) hpc18 dec_2965
    (pc_jal_bwd (idx := 2965) (off := 2092920) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs18
  obtain ⟨s20, r20, hpc20, hm20, hx7_20, hr20⟩ := step_ld_ex (idx := 2966) (addr := dlay.db + 216) (by decide) hpc19 dec_2966
    (by rw [hx5_19, show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
    hdb27r.1 hdb27r.2.1 hdb27r.2.2 (by decide)
  have hx7_20v : s20.getReg .x7 = BitVec.ofNat 64 a := by
    rw [hx7_20, rdW_of_mem_eq hm19, hmem_10_18 _ (by omega) (not_slot16_ge_bBase dlay (by have := bBase_le_db dlay; omega)), ha_w]
  obtain ⟨s20a, r20a, hpc20a, hm20a, hx6_20a, hr20a⟩ := step_ld_ex (idx := 2967) (addr := dlay.db + 224) (by decide) hpc20 dec_2967
    (by rw [hr20 .x5 (by decide), hx5_19, show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
    hdb28r.1 hdb28r.2.1 hdb28r.2.2 (by decide)
  obtain ⟨s20b, r20b, hpc20b, hm20b, hx6_20b, hr20b⟩ := step_sub_nat_ex (idx := 2968) (by decide) hpc20a dec_2968
    (by rw [hx6_20a, rdW_of_mem_eq (hm20.trans hm19), hmem_10_18 _ (by omega) (not_slot16_ge_bBase dlay (by have := bBase_le_db dlay; omega)), hstop_w])
    ((hr20a .x7 (by decide)).trans hx7_20v) hq_le (by omega) (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx7_21, hr21⟩ := step_mul_nat_ex (idx := 2969) (by decide) hpc20b dec_2969
    ((hr20b .x7 (by decide)).trans ((hr20a .x7 (by decide)).trans hx7_20v))
    ((hr20b .x18 (by decide)).trans ((hr20a .x18 (by decide)).trans ((hr20 .x18 (by decide)).trans hregs19.hx18))) (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx11_22, hr22⟩ := step_add_nat_ex (idx := 2970) (by decide) hpc21 dec_2970
    ((hr21 .x23 (by decide)).trans ((hr20b .x23 (by decide)).trans ((hr20a .x23 (by decide)).trans ((hr20 .x23 (by decide)).trans hregs19.hx23))))
    hx7_21 (by decide)
  have hregs22 : FPRegs dlay.toFPLayout s22 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr22 r hne.2.2).trans ((hr21 r hne.2.1).trans ((hr20b r hne.1).trans ((hr20a r hne.1).trans (hr20 r hne.2.1))))) hregs19
  obtain ⟨s23, r23, hpc23, hm23, hx10_23, hr23⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2971) (slot := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc22 hregs22.hx18 hregs22.hx22 dec_2971 dec_2972 dec_2973
  have hm23_18 : s23.mem = s18.mem :=
    hm23.trans (hm22.trans (hm21.trans (hm20b.trans (hm20a.trans (hm20.trans hm19)))))
  have hstk23 : HasSDStack dlay sp frs s23 :=
    hasSDStack_of_mem_eq (hasSDStack_of_directStepMod hstk10 (hmem_10_18.mono fun _ h =>
      Or.inr (Or.inl (by unfold InRange at h ⊢; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega)))) hm23_18
  have hkap23 : SDThresh dlay sp (stop - a) kap s23 :=
    hkap.of_rdW_eq (by rw [rdW_of_mem_eq hm23_18, hmem_10_18 _ (by have := dlay.db_lt_pow64; omega) (not_slot16_ge_bBase dlay (by have := bBase_le_db dlay; omega))])
  have hx5_23 : s23.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hr23 .x5 (by decide)).trans ((hr22 .x5 (by decide)).trans ((hr21 .x5 (by decide)).trans
      ((hr20b .x5 (by decide)).trans ((hr20a .x5 (by decide)).trans ((hr20 .x5 (by decide)).trans hx5_19)))))
  have hx6_23 : s23.getReg .x6 = BitVec.ofNat 64 (stop - a) :=
    (hr23 .x6 (by decide)).trans ((hr22 .x6 (by decide)).trans ((hr21 .x6 (by decide)).trans hx6_20b))
  obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_thresh_ex dlay (idx := 2974) (by decide) (by omega) hpc23
    dec_2974 (pc_jal_fwd (idx := 2974) (off := 2196) (target := 3523) (by decide) (by decide))
    dec_2975 dec_2976 dec_2977 hx5_23 hx6_23 hstk23 hkap23
  obtain ⟨s25, r25, hpc25, hm25, hx13_25, hr25⟩ := step_mv_bv_ex (idx := 2978) (by decide) hpc24 dec_2978
    ((hr24 .x9 (by decide) (by decide) (by decide) (by decide)).trans ((hr23 .x9 (by decide)).trans hregs22.hx9)) (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx1_26, hr26⟩ := step_jal_ex (idx := 2979) (target := lbl_bi_mul_small) (by decide) hpc25 dec_2979
    (pc_jal_bwd (idx := 2979) (off := 2088264) (target := 757) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm26_18 : s26.mem = s18.mem := hm26.trans (hm25.trans (hm24.trans hm23_18))
  have hregs26 : FPRegs dlay.toFPLayout s26 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr26 r hne.1).trans ((hr25 r hne.2.2.2.2.2).trans ((hr24 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.2.1).trans (hr23 r hne.2.2.2.1)))) hregs22
  have hsl18_lt_da : dlay.slot 18 + 8 * FP_L_W ≤ dlay.dAddr a := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s27, r27, hpc27, hreg27, hmem27, hmul27⟩ := run_bi_mul_small (ret := 2980) (m := BitVec.ofNat 64 kap)
    hsl18_ok (dlay.dAddr_ok ha_lt).toRead (Or.inr (Or.inl hsl18_lt_da)) hLW_lt (by decide) hpc26 hx1_26
    ((hr26 .x10 (by decide)).trans ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10_23)))
    ((hr26 .x11 (by decide)).trans ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide) (by decide) (by decide) (by decide)).trans ((hr23 .x11 (by decide)).trans
      (by simpa [FPLayout.dAddr] using hx11_22)))))
    ((hr26 .x12 (by decide)).trans ((hr25 .x12 (by decide)).trans hx12_24))
    ((hr26 .x13 (by decide)).trans hx13_25)
  have hregs27 : FPRegs dlay.toFPLayout s27 := FPRegs.of_leaf hreg27 hregs26
  have hmem_18_27 : MemExcept s18 s27 (fun addr => InRange addr (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm26_18 _).trans (MemExcept.of_memOnlyIn_range hmem27)
  have hda_26 : getS s26 (dlay.dAddr a) FP_L_W = daVal := by
    rw [getS_of_mem_eq hm26_18]
    exact (getS_congr fun l hl => hmem_10_18 _ (by have := (dlay.dAddr_ok ha_lt).lt_pow64; omega)
      (not_slot16_ge_bBase dlay (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans hda_val
  have hkap_lt64 : kap < 2 ^ 64 := by rcases hkap.cases with rfl | rfl <;> decide
  have hsl18_val : getS s27 (dlay.slot 18) FP_L_W = (kap : Int) * daVal := by
    have h := getS_mul_small_nat hLW_pos hkap_lt64 hmul27 (by rw [hda_26]; exact hda_nn)
      (by rw [hda_26]; exact hda_fit)
    rw [hda_26] at h; exact h
  have hsl16_27 : getS s27 (dlay.slot 16) FP_L_W = 1000 * brVal := by
    rw [← hsl16_val]
    exact getS_congr fun l hl => hmem_18_27 _ (by have := hsl16_ok.lt_pow64; omega) (by unfold InRange; simp [FPLayout.slot]; omega)
  obtain ⟨s28, r28, hpc28, hm28, hx10_28, hr28⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2980) (slot := 16)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc27 hregs27.hx18 hregs27.hx22 dec_2980 dec_2981 dec_2982
  obtain ⟨s29, r29, hpc29, hm29, hx11_29, hr29⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2983) (slot := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc28
    ((hr28 .x18 (by decide)).trans hregs27.hx18) ((hr28 .x22 (by decide)).trans hregs27.hx22) dec_2983 dec_2984 dec_2985
  obtain ⟨s30, r30, hpc30, hm30, hx12_30, hr30⟩ := step_mv_bv_ex (idx := 2986) (by decide) hpc29 dec_2986
    ((hr29 .x9 (by decide)).trans ((hr28 .x9 (by decide)).trans hregs27.hx9)) (by decide)
  obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (idx := 2987) (target := lbl_bi_cmp_s) (by decide) hpc30 dec_2987
    (pc_jal_bwd (idx := 2987) (off := 2085928) (target := 181) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm31_27 : s31.mem = s27.mem := hm31.trans (hm30.trans (hm29.trans hm28))
  have hregs31 : FPRegs dlay.toFPLayout s31 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr31 r hne.1).trans ((hr30 r hne.2.2.2).trans ((hr29 r hne.2.2.1).trans (hr28 r hne.2.1)))) hregs27
  obtain ⟨s32, r32, hpc32, hm32, hreg32, hx10_32⟩ := run_bi_cmp_s (ret := 2988)
    hsl16_ok.toRead hsl18_ok.toRead hLW_pos hLW_lt (by decide) hpc31 hx1_31
    ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans ((hr29 .x10 (by decide)).trans hx10_28)))
    ((hr31 .x11 (by decide)).trans ((hr30 .x11 (by decide)).trans hx11_29))
    ((hr31 .x12 (by decide)).trans hx12_30)
  have hregs32 : FPRegs dlay.toFPLayout s32 := FPRegs.of_sregs (fun r hr =>
    hreg32 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs31
  rw [getS_of_mem_eq hm31_27, getS_of_mem_eq hm31_27, hsl16_27, hsl18_val] at hx10_32
  have hmem_10_32 : MemExcept s10 s32 (fun addr => InRange addr (dlay.slot 16) (dlay.slot 20)) :=
    ((hmem_10_18.mono fun _ h => by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega).trans
      (hmem_18_27.mono fun _ h => by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega)).trans
      (MemExcept.of_mem_eq (hm32.trans hm31_27) _)
  have rb := (((((((r11.thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14).thenDo
    (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo r18)
  have rc := ((((((((((r19.thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r20a)).thenDo
    (GuardedRunsLe.of_exact r20b)).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo
    r23).thenDo r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo r27)
  have rd := ((((r28.thenDo r29).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo r32)
  exact ⟨s32, ((rb.thenDo rc).thenDo rd).mono (by omega) (by omega), hpc32, hregs32, hmem_10_32, hx10_32⟩

/-- Primal branch (`mode = 0`) of `fp_direct_step` (`2947..2999 -> 3077..3084`). -/
private theorem run_fp_direct_step_primal {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (R_snap R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a stop ret sp sp_chk lo hi nodeCap kap : Nat} {Cg Sg : ℚ} {frs : Fin 5 → SDBoundaries} {s : State}
    (hlo_def : (sp = 0 → lo = 0) ∧ (0 < sp → lo = (frs 0).base))
    (hhi_def : (sp = 0 → hi = k) ∧ (0 < sp → hi = (frs 0).stop))
    (hlo_a : lo ≤ a) (hq2 : 2 ≤ stop - a) (hq148 : stop - a ≤ 148) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hret : 4096 + 4 * ret < 2 ^ 64) (hsp_le : sp_chk ≤ sp)
    (hdisj : StackDisjoint 0 a stop sp_chk frs)
    (hsnap : F0Snap R_snap R sp lo hi Cg p.alpha)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha)
    (hgsR : ∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0)
    (hrowsR : ∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2)
    (hch : ChernoffProfileProvider (stop - a) nodeCap (fun j => gsSqR R (a + j) / gsSqR R a))
    (hgs_lo : ∀ j < stop - a, gsLoBound (stop - a) ≤ gsSqR R (a + j) / gsSqR R a)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_direct_step))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 a)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hkap : SDThresh dlay sp (stop - a) kap s)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU_mem : ∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (passed : Bool) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap)
        (cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay sp frs sf ∧
      MemExcept s sf (DirectStepMod dlay) ∧
      rdW sf (dlay.db + 208) = BitVec.ofNat 64 0 ∧
      rdW sf (dlay.db + 216) = BitVec.ofNat 64 a ∧
      rdW sf (dlay.db + 224) = BitVec.ofNat 64 stop ∧
      SameRowLat Rf B0 ∧
      FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
      F0Snap R_snap Rf sp lo hi Cg p.alpha ∧
      PrefixSpanEqB R Rf lo (by omega) ∧
      PrefixSpanEqB R Rf hi hhi_k ∧
      (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
      (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay (kap + 1) 1000 sp_chk frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ a ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ a ∨ stop ≤ m ∨ m = a + 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (passed = false → Rf = R ∧ PrimalCleanFP (10 * kap - 1) 10000 R a stop) ∧
      (passed = true → (1000 : Int) * bD (gramMat Rf) (a + 1) < ((kap + 1 : Nat) : Int) * bD (gramMat R) (a + 1) ∧ PrimalPostMin R Rf a stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hdb_lt := dlay.db_lt_pow64
  have hstop : stop ≤ k := le_trans hstop_hi hhi_k
  have hdetR := hinv.hdet
  have hchain_k := f0Snap_chain_k ⟨hhi_def.1, fun _ => trivial⟩ (by omega) hhi_k hsnap hinv
  have hD_err := hA.hD_err R MU D lo hi Cg hCg_le hlat hinv hchain_k
  have hq_def : a + (stop - a) = stop := by omega
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 62 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 62 by decide)
  obtain ⟨s5, hr_pre5, hpc5, hregs5, hmem_s_5, hst5, hstk5, hra_5, hmode_5, ha_5, hstop_5, hx10_5, hx11_5, hx12_5, hB5, hD5, hMU5⟩ :=
    run_dstep_prologue dlay R MU D hret hhi_k hpc hra hx10 hx11 hx12 hregs hst hstk hB_mem hD_mem hMU_mem
  have hmem_s_5_ds : MemExcept s s5 (DirectStepMod dlay) :=
    hmem_s_5.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bne_ex (idx := 2952) (target := 2953) (by decide) hpc5 dec_2952
    (Or.inr ⟨by simp [hx10_5, getReg_x0], rfl⟩)
  obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_addi_nat_ex (idx := 2953) (off := 0) (by decide) hpc6 dec_2953
    ((hr6 .x11).trans hx11_5) (by decide) rfl (by decide)
  rw [Nat.add_zero] at hx10_7
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_addi_nat_ex (idx := 2954) (off := 0) (by decide) hpc7 dec_2954
    ((hr7 .x12 (by decide)).trans ((hr6 .x12).trans hx12_5)) (by decide) rfl (by decide)
  rw [Nat.add_zero] at hx11_8
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (idx := 2955) (target := lbl_fp_enum_wrap_loc_primal) (by decide) hpc8 dec_2955
    (pc_jal_fwd (idx := 2955) (off := 3492) (target := 3828) (by decide) (by decide)) (by decide)
  have hm9_5 : s9.mem = s5.mem := hm9.trans (hm8.trans (hm7.trans hm6))
  have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr9 r hne.1).trans ((hr8 r hne.2.2).trans ((hr7 r hne.2.1).trans (hr6 r)))) hregs5
  -- Transport ChernoffProfileProvider and LLL2 bounds to local `FP192` `(muLoc, dLocClamp)`
  have hqK : stop - a ≤ FP_MAX_Q := hq148.trans (by decide)
  have hpr_en := hA.hprimal_enum R MU D lo hi a (stop - a) Cg hCg_le hlo_a (by omega) hhi_k hq2 hq148 hlat hinv hchain_k hgs_lo
  have hpertP : ∀ j < stop - a, (999999 / 1000000 : ℝ) * (gsSqR R (a + j) / gsSqR R a) ≤ (D (a + j) : ℝ) / (D a : ℝ) := fun j hj => by
    have hej := hD_err (a + j) (by omega); have hea := hD_err a (by omega)
    rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
    exact pertP_of_D_err (S := (2 : ℝ) ^ FP_P) (pow_pos (by norm_num) FP_P)
      (by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1)
      (by exact_mod_cast (bStar_props R hdetR (a + j) (by omega)).2.1)
      hea.1 hea.2.2.2 hej.2.2.1
  have hpertP_ub : ∀ j < stop - a, (D (a + j) : ℝ) / (D a : ℝ) ≤ (1000001 / 1000000 : ℝ) * (gsSqR R (a + j) / gsSqR R a) := fun j hj => by
    have hej := hD_err (a + j) (by omega); have hea := hD_err a (by omega)
    rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
    exact pertP_ub_of_D_err (S := (2 : ℝ) ^ FP_P) (pow_pos (by norm_num) FP_P)
      (by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1)
      (by exact_mod_cast (bStar_props R hdetR (a + j) (by omega)).2.1)
      hea.1 hea.2.2.1 hej.2.2.2
  have hD_lo_P : ∀ j < stop - a, (D a : ℝ) ≤ 14885 * (D (a + j) : ℝ) := fun j hj => by
    have h1 := hpertP j hj
    have h2 := hgs_lo j hj; unfold gsLoBound at h2
    have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast (hD_err a (by omega)).1
    have h3 : (1 / 14885 : ℝ) ≤ (D (a + j) : ℝ) / (D a : ℝ) := by
      linarith only [h1, h2, show (1 : ℝ) / 122 ^ 2 = 1 / 14884 by norm_num]
    have h4 := (le_div_iff₀ hDaR).mp h3
    linarith only [h4]
  have hlll2_glob := primal_enum_lll2_glob (a := a) hlo_a hstop_hi hinv hD_err
  have hD_lll_P : ∀ j, j + 1 < stop - a → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ) := fun j hj => by
    have h1 := hlll2_glob.2.2 j hj
    have hpos : (0 : ℝ) ≤ (D (a + j + 1) : ℝ) := by exact_mod_cast (hD_err (a + j + 1) (by omega)).1.le
    linarith
  have hloc_cond_P : ∀ sh_D : Nat, sh_D ≤ 89 → (sh_D = 0 ∨ (2 : Int) ^ 192 ≤ dLoc sh_D D a 0) → dLoc sh_D D a 0 < (2 : Int) ^ 256 →
      FPEnum128ArithOk (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (stop - a) ∧
      FPEnum128LLL2Ok (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (stop - a) ∧
      (∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D D a 0) →
        (∀ m, 2 ≤ m → m ≤ stop - a →
          (R0 : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
            (∏ j ∈ Finset.range m, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) →
        (R0 = fpRem0 (dLocClamp sh_D D a 0) ∨
          ∃ m0, 2 ≤ m0 ∧ m0 ≤ stop - a ∧
            (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
        ∃ (R_ref : ℝ) (ch : RMChernoffProfile (stop - a) (fun j => (dLocClamp sh_D D a j : ℝ) / R_ref)),
          0 < R_ref ∧ ch.nodeUB ≤ fpNodeUB nodeCap ∧ ch.c ≤ 55 ∧ ch.fZ 0 ≤ 3 ∧
          fpPadRem FP_ENUM_P (dLocClamp sh_D D a) 0 (stop - a) R0 ≤ (1002 / 1000 : ℝ) * R_ref) ∧
      (∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D D a 0) →
        (R0 = fpRem0 (dLocClamp sh_D D a 0) ∨
          ∃ m0, 2 ≤ m0 ∧ m0 ≤ stop - a ∧
            (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
        ∃ y0 : Nat → Int, (∃ t < stop - a, y0 t ≠ 0) ∧
          fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (stop - a) y0 < R0) := by
    intro sh_D _ hdiv_lb hdiv_ub
    obtain ⟨_, hlb0, _⟩ := dLocClamp_zero_bounds hpr_en.1 hdiv_lb hdiv_ub
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mkLocalArithOk hq2 hqK (fun j hj => (hD_err (a + j) (by omega)).1) hD_lo_P hlb0 hdiv_ub
        (primal_local_tail_ok hqK (fun j hj => (hD_err (a + j) (by omega)).1) hD_lo_P hlll2_glob.1 hlb0 hdiv_ub)
    · exact mkLocalLLL2Ok (hD_err a (by omega)).1 hlb0 hD_lo_P
        (fun j hj => hlll2_glob.1 (j + 1) j hj (by omega)) hlll2_glob.2.1 hlll2_glob.2.2
    · exact build_enum_hch_loc hq2 hqK
        (by rw [Nat.add_zero, div_self (gsSqR_pos R hdetR (by omega)).ne'])
        (fun j hj => div_pos (gsSqR_pos R hdetR (by omega)) (gsSqR_pos R hdetR (by omega)))
        (fun j hj => (hD_err (a + j) (by omega)).1) hD_lo_P hD_lll_P hlb0 hdiv_ub
        hpertP hpertP_ub hch
    · exact primal_enum_hex_lt_loc hdetR (hi := hi) (a := a) (q := stop - a) (by omega) hhi_k hq2 hqK
        (fun r hr => ⟨(hD_err r hr).1, (hD_err r hr).2.2.1, (hD_err r hr).2.2.2⟩)
        hD_lo_P hD_lll_P (fun i j hi hij => (hlll2_glob.1 i j hi hij).trans (by norm_num)) hlb0 hdiv_ub hpr_en.2.2.2
  -- Run `fp_enum_wrap_loc_primal` (3828 -> ret 2956) via Sharp Reverse Minkowski (`ExactD2`)
  obtain ⟨s10, sh_D, bestX, r10, hpc10, hregs10, hmem10, _, hpbx10, hpbr10, _, hdiv_lb10, hdiv_ub10, hbr10, hbx10, hnz10, hmin10⟩ :=
    run_fp_enum_wrap_loc_primal_rm dlay MU D (a := a) (b := stop) (ret := 2956)
      (nodeUB := fpNodeUB nodeCap) (by omega) hstop hqK (by decide)
      (fun r hr => (hD_err (a + r) (by omega)).1.le) (hD_err a (by omega)).1 hpr_en.2.1
      hloc_cond_P hpc9 hregs9
      (by rw [rdW_of_mem_eq hm9_5]; exact hst5.hptrs.hpdeb)
      hx1_9
      ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7))
      ((hr9 .x11 (by decide)).trans hx11_8)
      (fun j hj => by rw [getS_of_mem_eq hm9_5]; exact hD5 (a + j) (by omega))
      (fun i j hi hij => by rw [getS_of_mem_eq hm9_5]; exact hMU5 (a + i) (a + j) (by omega) (by omega))
  obtain ⟨_, hlb0_10, h0_eq10⟩ := dLocClamp_zero_bounds hpr_en.1 hdiv_lb10 hdiv_ub10
  have hmem_5_10 : MemExcept s5 s10 (WrapLocMod dlay.toEnumLayout dlay.locSave) :=
    (MemExcept.of_mem_eq hm9_5 _).trans hmem10
  have hmem_s_10 : MemExcept s s10 (DirectStepMod dlay) :=
    hmem_s_5_ds.trans (hmem_5_10.mono fun _ => wrapLocMod_to_directStepMod dlay)
  have hst10 : SDStatic dlay s10 := sdStatic_of_loopMod hst (hmem_s_10.mono fun _ => directStepMod_to_sdLoopMod dlay)
  set brVal := fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (stop - a) bestX * (2 : Int) ^ (64 * sh_D)
  have hd_pos10 : ∀ j < stop - a, 0 < dLocClamp sh_D D a j := fun j hj =>
    lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 (hD_err a (by omega)).1 hlb0_10 (hD_lo_P j hj))
  have hbr_loc_nn : 0 ≤ fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (stop - a) bestX :=
    fpRho_nonneg (fun j hj => by simpa only [Nat.zero_add] using hd_pos10 j hj)
  have hbr_nn : 0 ≤ brVal := mul_nonneg hbr_loc_nn (by positivity)
  have hbr_loc_le_d0 : fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (stop - a) bestX ≤ dLocClamp sh_D D a 0 := by
    have he0 := (fp_e0_in_tree (P := FP_ENUM_P) (MU := muLoc 46 MU a) (D := dLocClamp sh_D D a) (a := 0) (q := stop - a)
      (by omega) (hd_pos10 0 (by omega))).1
    exact (hmin10 (fun t => if t = 0 then 1 else 0) ⟨0, by omega, by simp⟩).trans_eq he0
  have hbr_le_Da : brVal ≤ D a := by
    dsimp only [brVal]
    have h1 : (dLocClamp sh_D D a 0) * (2 : Int) ^ (64 * sh_D) ≤ D a := by
      rw [h0_eq10]; unfold dLoc; rw [Nat.add_zero]
      linarith only [(int_ediv_pow2_bounds (D a) (64 * sh_D)).1]
    exact le_trans (mul_le_mul_of_nonneg_right hbr_loc_le_d0 (by positivity)) h1
  have hbr_lt_rem0 : brVal < fpRem0 (D a) := lt_of_le_of_lt hbr_le_Da (fpRem0_gt (hD_err a (by omega)).1)
  have hbr_diff : |(brVal : ℝ) - (fpRho FP_P MU D a (stop - a) bestX : ℝ)| ≤ (4 / 100000000 : ℝ) * (D a : ℝ) := by
    have hloc_lt2 : fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (stop - a) bestX < 2 * dLocClamp sh_D D a 0 := by
      have := hd_pos10 0 (by omega); omega
    simpa only [brVal, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
      primal_fpRho_loc_vs_glob_of_loc (by omega) hqK (fun j hj => (hD_err (a + j) (by omega)).1) hD_lo_P hD_lll_P
        (fun i j hi hij => (hlll2_glob.1 i j hi hij).trans (by norm_num)) hlb0_10 hdiv_ub10 hloc_lt2
  have hglob_lt_rem0 : fpRho FP_P MU D a (stop - a) bestX < fpRem0 (D a) := by
    have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast (hD_err a (by omega)).1
    have h1 := (abs_le.mp hbr_diff).1
    have h2 : (brVal : ℝ) ≤ (D a : ℝ) := by exact_mod_cast hbr_le_Da
    have h3 : (10005 / 10000 : ℝ) * (D a : ℝ) < (fpRem0 (D a) : ℝ) := by
      unfold fpRem0
      have hdiv := (int_ediv_pow2_bounds (1001 * D a) 0) -- direct via Int.mul_ediv_add_emod
      have hm := Int.mul_ediv_add_emod (1001 * D a) 1000
      have hlt_m := Int.emod_lt_of_pos (1001 * D a) (by decide : (0 : Int) < 1000)
      have hI : 1001 * D a < 1000 * ((1001 * D a) / 1000 + 1) := by linarith
      have hR : (1001 : ℝ) * (D a : ℝ) < 1000 * ((((1001 * D a) / 1000 + 1 : Int) : ℝ)) := by exact_mod_cast hI
      linarith
    have hR : (fpRho FP_P MU D a (stop - a) bestX : ℝ) < (fpRem0 (D a) : ℝ) := by linarith
    exact Int.cast_lt.mp hR
  have hda10 : getS s10 (dlay.dAddr a) FP_L_W = D a :=
    (getS_congr fun l hl => hmem_5_10 _ (by have := (dlay.dAddr_ok (by omega : a < k)).lt_pow64; omega)
      (not_wrapLocMod_lt_db656 dlay (by have := dAddr_lt_db dlay (by omega : a < k) hl; omega)
        (not_enumAllMod_dAddr dlay (by omega) hl))).trans (hD5 a (by omega))
  have hkap_le1000 : (kap : Int) ≤ 1000 := by rcases hkap.cases with rfl | rfl <;> decide
  have hstk10 : HasSDStack dlay sp frs s10 := hasSDStack_of_directStepMod hstk hmem_s_10
  have hkap10 : SDThresh dlay sp (stop - a) kap s10 :=
    hkap.of_rdW_eq (hmem_s_10 _ (by omega) (not_directStepMod_db288 dlay))
  obtain ⟨s32, r_cmp, hpc32, hregs32, hmem_10_32, hx10_32⟩ := run_dstep_primal_cmp dlay (by omega) (by omega) (by omega)
    hA.hLW_pos hA.hLW_lt hbr_nn
    (lt_trans (mul_lt_mul_of_pos_left hbr_lt_rem0 (by decide : (0 : Int) < 1000)) hpr_en.2.2.1)
    (hD_err a (by omega)).1.le
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hkap_le1000 (hD_err a (by omega)).1.le) (hD_err a (by omega)).2.1)
    hpc10 hregs10 hstk10 hkap10 hst10.hptrs.hpeb0 hpbr10
    ((hmem_5_10 _ (by omega) (not_wrapLocMod_lt_db656 dlay (by omega) (not_enumAllMod_db dlay 216))).trans ha_5)
    ((hmem_5_10 _ (by omega) (not_wrapLocMod_lt_db656 dlay (by omega) (not_enumAllMod_db dlay 224))).trans hstop_5) hbr10 hda10
  have hmem_s_32 : MemExcept s s32 (DirectStepMod dlay) :=
    hmem_s_10.trans (hmem_10_32.mono fun _ h => Or.inr (Or.inl (by unfold InRange at h ⊢; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega)))
  have hst32 : SDStatic dlay s32 := sdStatic_of_loopMod hst (hmem_s_32.mono fun _ => directStepMod_to_sdLoopMod dlay)
  have hstk32 : HasSDStack dlay sp frs s32 := hasSDStack_of_directStepMod hstk hmem_s_32
  have hhdr32 : rdW s32 (dlay.db + 200) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW s32 (dlay.db + 208) = BitVec.ofNat 64 0 ∧
      rdW s32 (dlay.db + 216) = BitVec.ofNat 64 a ∧
      rdW s32 (dlay.db + 224) = BitVec.ofNat 64 stop := by
    have hbb := bBase_le_db dlay
    exact ⟨(hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_wrapLocMod_lt_db656 dlay (by omega) (not_enumAllMod_db dlay 200))).trans hra_5),
           (hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_wrapLocMod_lt_db656 dlay (by omega) (not_enumAllMod_db dlay 208))).trans hmode_5),
           (hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_wrapLocMod_lt_db656 dlay (by omega) (not_enumAllMod_db dlay 216))).trans ha_5),
           (hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_wrapLocMod_lt_db656 dlay (by omega) (not_enumAllMod_db dlay 224))).trans hstop_5)⟩
  have hB32 : ∀ r c (hr : r < k) (hc : c < k), getS s32 (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
    (getS_congr fun l hl => (hmem_10_32 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega)
      (not_slot16_20_ge_bBase dlay (by simp only [FPLayout.bAddr]; omega))).trans
      (hmem_5_10 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega)
        (not_wrapLocMod_lt_db656 dlay (by have := bAddr_lt_db dlay hr hc hl; omega) (not_enumAllMod_bAddr dlay hr hc hl)))).trans (hB5 r c hr hc)
  have hD32 : ∀ j < hi, getS s32 (dlay.dAddr j) FP_L_W = D j := fun j hj =>
    (getS_congr fun l hl => (hmem_10_32 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega)
      (not_slot16_20_ge_bBase dlay (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans
      (hmem_5_10 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega)
        (not_wrapLocMod_lt_db656 dlay (by have := dAddr_lt_db dlay (by omega : j < k) hl; omega) (not_enumAllMod_dAddr dlay (by omega) hl)))).trans (hD5 j hj)
  have hMU32 : ∀ i j, i < hi → j < i → getS s32 (dlay.muAddr i j) FP_L_MU = MU i j := fun i j hi_lt hj =>
    (getS_congr fun l hl => (hmem_10_32 _ (by have := (dlay.muAddr_ok (by omega : i < k) hj).lt_pow64; omega)
      (not_slot16_20_ge_bBase dlay (by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans
      (hmem_5_10 _ (by have := (dlay.muAddr_ok (by omega : i < k) hj).lt_pow64; omega)
        (not_wrapLocMod_lt_db656 dlay (by have := muAddr_lt_db dlay (by omega : i < k) hj hl; omega) (not_enumAllMod_muAddr dlay (by omega) hj hl)))).trans (hMU5 i j hi_lt hj)
  have hrun_s_32 : GuardedRunsLe regions s s32
      (120 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap))
      (120 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) := by
    have ra := ((((hr_pre5.thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
      (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10
    exact (ra.thenDo r_cmp).mono (by omega) (by omega)
  have hpr_euc := hA.hprimal_euclid R MU D bestX lo hi a (stop - a) Cg hCg_le hlo_a (by omega) hhi_k hq2 hq148 hlat hinv hchain_k hgs_lo hnz10 hglob_lt_rem0
  by_cases hlt : 1000 * brVal < (kap : Int) * D a
  · -- PASS (`passed = true`): 2988 not taken -> euclid_primal_128 -> mark_dirty(a+1) -> fplll_run -> ret1
    have hslt_m1 : BitVec.slt (s32.getReg .x10) (s32.getReg .x0) = true := by
      rw [hx10_32, if_pos hlt, getReg_x0]; decide
    obtain ⟨s33, r33, hpc33, hm33, hr33⟩ := step_bge_ex (idx := 2988) (target := 2989) (by omega) hpc32 dec_2988 (Or.inr ⟨hslt_m1, rfl⟩)
    have hregs33 : FPRegs dlay.toFPLayout s33 := FPRegs.of_sregs (fun r _ => hr33 r) hregs32
    obtain ⟨s34, r34, hpc34, hm34, hregs34, hx5_34, hr34⟩ := call_load_db dlay (idx := 2989) (by omega) hpc33 dec_2989
      (pc_jal_bwd (idx := 2989) (off := 2092824) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs33
    obtain ⟨s35, r35, hpc35, hm35, hx10_35, hr35⟩ := step_ld_ex (idx := 2990) (addr := dlay.db + 216) (by omega) hpc34 dec_2990
      (by rw [hx5_34, show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
      hdb27r.1 hdb27r.2.1 hdb27r.2.2 (by decide)
    obtain ⟨s36, r36, hpc36, hm36, hx12_36, hr36⟩ := step_ld_ex (idx := 2991) (addr := dlay.db + 224) (by omega) hpc35 dec_2991
      (by rw [hr35 .x5 (by decide), hx5_34, show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
      hdb28r.1 hdb28r.2.1 hdb28r.2.2 (by decide)
    obtain ⟨s37, r37, hpc37, hm37, hx11_37, hr37⟩ := step_sub_nat_ex (idx := 2992) (by omega) hpc36 dec_2992
      (by rw [hx12_36, rdW_of_mem_eq (hm35.trans (hm34.trans hm33)), hhdr32.2.2.2])
      (by rw [hr36 .x10 (by decide), hx10_35, rdW_of_mem_eq (hm34.trans hm33), hhdr32.2.2.1])
      (by omega) (by omega) (by decide)
    obtain ⟨s38, r38, hpc38, hm38, hx1_38, hr38⟩ := step_jal_ex (idx := 2993) (target := lbl_fp_euclid_primal_128) (by omega) hpc37 dec_2993
      (pc_jal_bwd (idx := 2993) (off := 2095308) (target := 2532) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm38_32 : s38.mem = s32.mem := hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33))))
    have hregs38 : FPRegs dlay.toFPLayout s38 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr38 r hne.1).trans ((hr37 r hne.2.2.1).trans ((hr36 r hne.2.2.2).trans (hr35 r hne.2.1)))) hregs34
    have hbx_ptr38 : rdW s38 (dlay.eb + 72) = BitVec.ofNat 64 dlay.bestXBase := by
      rw [rdW_of_mem_eq hm38_32, hmem_10_32 _ (by have := dlay.ehdr_ok.lt_pow64; omega) (by
        unfold InRange; simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
          FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega), hpbx10]
    have hbx_w38 : ∀ t < stop - a, getS s38 (dlay.bestXAddr t) 2 = bestX t := fun t ht => by
      rw [getS_of_mem_eq hm38_32, hmem_10_32.getS_eq (dlay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
        unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, EnumLayout.eb,
          FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
          FPLayout.bBase, FPLayout.slot] at h; omega), hbx10 t ht]
    obtain ⟨s39, g, B1, r39, hpc39, hregs39, hmem39, hblk39, hgnz, hsum39, hrm39, hB39⟩ :=
      run_fp_euclid_primal_128 dlay (fromFinRow k R) bestX (a := a) (q := stop - a) (Phi0 := PhiP) (Bu := BuP) (ret := 2994)
        (by omega) (by omega) hqK hA.hBuP_lt hA.hPhiP_fit (by omega) hnz10 hpr_euc.1 hpr_euc.2.1 hpr_euc.2.2.1 hpc38 hregs38
        (sdStatic_of_mem_eq hst32 hm38_32).hptrs hbx_ptr38 hx1_38
        ((hr38 .x10 (by decide)).trans ((hr37 .x10 (by decide)).trans ((hr36 .x10 (by decide)).trans
          (by rw [hx10_35, rdW_of_mem_eq (hm34.trans hm33), hhdr32.2.2.1]))))
        ((hr38 .x11 (by decide)).trans hx11_37) hbx_w38
        (fun row hrow c hc => by rw [getS_of_mem_eq hm38_32, hB32 row c hrow hc]; simp [fromFinRow, hrow, hc])
    rw [toFinRow_fromFinRow] at hblk39
    have hmem_32_39 : MemExcept s32 s39 (PrimalEuclidMod dlay a (stop - a)) :=
      (MemExcept.of_mem_eq hm38_32 _).trans hmem39
    have hmem_s_39 : MemExcept s s39 (DirectStepMod dlay) :=
      hmem_s_32.trans (hmem_32_39.mono fun _ => primalEuclidMod_to_directStepMod dlay (by omega))
    have hstk39 : HasSDStack dlay sp frs s39 := hasSDStack_of_directStepMod hstk hmem_s_39
    have hst39 : SDStatic dlay s39 := sdStatic_of_loopMod hst (hmem_s_39.mono fun _ => directStepMod_to_sdLoopMod dlay)
    -- 2994..2997: call_mark_dirty(a + 1)
    obtain ⟨s40, r40, hpc40, hm40, hregs40, hx5_40, hr40⟩ := call_load_db dlay (idx := 2994) (by omega) hpc39 dec_2994
      (pc_jal_bwd (idx := 2994) (off := 2092804) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs39
    obtain ⟨s41, r41, hpc41, hm41, hx7_41, hr41⟩ := step_ld_ex (idx := 2995) (addr := dlay.db + 216) (by omega) hpc40 dec_2995
      (by rw [hx5_40, show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
      hdb27r.1 hdb27r.2.1 hdb27r.2.2 (by decide)
    obtain ⟨s42, r42, hpc42, hm42, hx7_42, hr42⟩ := step_addi_nat_ex (idx := 2996) (off := 1) (by omega) hpc41 dec_2996
      (by rw [hx7_41, rdW_of_mem_eq hm40, hmem_32_39 _ (by omega) (not_primalEuclidMod_ctrl dlay (by omega) (by omega) (by omega)), hhdr32.2.2.1])
      (by decide) rfl (by decide)
    have hm42_39 : s42.mem = s39.mem := hm42.trans (hm41.trans hm40)
    have hstk42 : HasSDStack dlay sp frs s42 := hasSDStack_of_mem_eq hstk39 hm42_39
    obtain ⟨s43, r43, hpc43, hmem43, hstk43, hdir43, hr43⟩ := call_mark_dirty dlay (idx := 2997) (tgt := a + 1)
      (by omega) (by omega) hpc42 dec_2997
      (pc_jal_bwd (idx := 2997) (off := 2092920) (target := 1939) (by decide) (by decide) (by omega) (by omega))
      ((hr42 .x5 (by decide)).trans ((hr41 .x5 (by decide)).trans hx5_40)) hx7_42 hstk42
    have hregs43 : FPRegs dlay.toFPLayout s43 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x4 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr43 r hne.1 hne.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2).trans
        ((hr42 r hne.2.2.1).trans (hr41 r hne.2.2.1))) hregs40
    -- 2998: JAL x1, lbl_fplll_run (ret = 2999)
    obtain ⟨s44, r44, hpc44, hm44, hx1_44, hr44⟩ := step_jal_ex (idx := 2998) (target := lbl_fplll_run) (by omega) hpc43 dec_2998
      (pc_jal_bwd (idx := 2998) (off := 2089028) (target := 967) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hregs44 : FPRegs dlay.toFPLayout s44 :=
      FPRegs.of_sregs (fun r hr => hr44 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs43
    have hmem_39_44 : MemExcept s39 s44 (DirtyMod dlay) :=
      ((MemExcept.of_mem_eq hm42_39 _).trans hmem43).trans (MemExcept.of_mem_eq hm44 _)
    have hmem_s_44 : MemExcept s s44 (DirectStepMod dlay) :=
      hmem_s_39.trans (hmem_39_44.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hst44 : SDStatic dlay s44 := sdStatic_of_loopMod hst (hmem_s_44.mono fun _ => directStepMod_to_sdLoopMod dlay)
    have hstk44 : HasSDStack dlay sp frs s44 := hasSDStack_of_mem_eq hstk43 hm44
    let R1 := toFinRow k B1
    have hlat_1 : SameRowLat R1 B0 := sameRowLat_trans (sameRowLat_symm hblk39.1.sameLat) hlat
    have hdet1 : (Matrix.of R1).det ≠ 0 := det_ne_zero_of_sameRowLat hlat_1 hA.hdet0
    have hrows_out_1 : ∀ r (hr : r < k), (r < a ∨ a + (stop - a) ≤ r) → R1 ⟨r, hr⟩ = R ⟨r, hr⟩ := fun r hr hout => by
      funext c
      have h1 := hB39 r hr c.val c.isLt
      have h2 : getS s39 (dlay.bAddr r c.val) FP_L_B = getS s32 (dlay.bAddr r c.val) FP_L_B :=
        getS_congr fun l hl => hmem_32_39 _ (by have := (dlay.bAddr_ok hr c.isLt).lt_pow64; omega)
          (not_primalEuclidMod_bAddr_out dlay (by omega) hr c.isLt hl hout)
      have h3 := hB32 r c.val hr c.isLt
      change B1 r c.val = R ⟨r, hr⟩ c
      rw [← h1, h2, h3]
    have hD44 : ∀ j < hi, getS s44 (dlay.dAddr j) FP_L_W = D j := fun j hj =>
      (getS_congr fun l hl => (hmem_39_44 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega)
        (not_dirtyMod_dAddr dlay (by omega) hl)).trans
        (hmem_32_39 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega)
          (not_primalEuclidMod_dAddr dlay (by omega) (by omega) hl))).trans (hD32 j hj)
    have hMU44 : ∀ i j, i < hi → j < i → getS s44 (dlay.muAddr i j) FP_L_MU = MU i j := fun i j hi_lt hij =>
      (getS_congr fun l hl => (hmem_39_44 _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega)
        (not_dirtyMod_muAddr dlay (by omega) hij hl)).trans
        (hmem_32_39 _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega)
          (not_primalEuclidMod_muAddr dlay (by omega) (by omega) hij hl))).trans (hMU32 i j hi_lt hij)
    have hpost_lll := hA.hpost_primal_lll R R1 MU D lo hi a (stop - a) Cg hCg_le hq2 hqK hlo_a (by omega) hhi_k
      hlat hinv hgsR hrowsR hblk39 hrows_out_1 (by
      intro t ht
      have heq : rowMax k (fromFinRow k R1) (a + t) = rowMax k B1 (a + t) := by
        unfold rowMax; refine Finset.sup_congr rfl fun c hc => ?_
        have hck := Finset.mem_range.mp hc; simp [fromFinRow, R1, toFinRow, show a + t < k by omega, hck]
      rw [heq]; exact hrm39 t ht)
    have hpref_lo_1 : PrefixSpanEqB R R1 lo (by omega) := hblk39.2 lo (by omega) (Or.inl hlo_a)
    have hpref_hi_1 : PrefixSpanEqB R R1 hi hhi_k := hblk39.2 hi hhi_k (Or.inr (by omega))
    have hphi0_1 : (p.d_swap_num : ℚ) ^ maxSwaps * (lllPhiLocal R1 lo hi : ℚ) < (p.d_swap_den : ℚ) ^ maxSwaps * 1 := by
      have hle : (lllPhiLocal R1 lo hi : ℚ) ≤ (lllPhi (gramMat R1) : ℚ) := by
        exact_mod_cast lllPhiLocal_le_lllPhi R1 hdet1 lo hi hhi_k
      have hltQ : (p.d_swap_num : ℚ) ^ maxSwaps * (lllPhi (gramMat R1) : ℚ) < (p.d_swap_den : ℚ) ^ maxSwaps := by
        exact_mod_cast hpost_lll.2.2
      have hnum_nn : (0 : ℚ) ≤ (p.d_swap_num : ℚ) ^ maxSwaps := by positivity
      rw [mul_one]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hnum_nn) hltQ
    obtain ⟨s45, Rf, MUf, Df, r45, hpc45, hregs45, hmem45, hstk45, hlat_f1, hsod45, hbD45, hdt45,
        hpref_lo_45, hpref_hi_45, hrows_lt_45, hrows_ge_45, hinvf, hgsf, hrowsf, _, hBf, hDf, hMUf⟩ :=
      run_fplll_run_gen dlay p R1 (maxSwaps := maxSwaps) (ret := 2999) (sp := sp) (lo := lo) (hi := hi)
        (Cg := Cg) (Sg := Sg) (phiMin := 1) (frs := frs)
        hlo_def hhi_def (by omega) hhi_k (by omega) hCg_ge hCg_le hSg1 hSg_le hCS (by norm_num)
        hdet1 hpost_lll.1 hpost_lll.2.1 hphi0_1
        (fun B' hdetB' _ _ => by
          have hpos := lllPhiLocal_pos B' hdetB' lo hi hhi_k
          exact_mod_cast (by omega : (1 : Int) ≤ lllPhiLocal B' lo hi))
        (fun B' hdetB' hplo hphi hlt hsp_p hlo0 =>
          f0Snap_gap_lb hsnap hinv.halpha_ge (by omega) hhi_k hpref_lo_1 hpref_hi_1
            (fun r hr => hrows_out_1 r (by omega) (Or.inl (by omega))) hdetB' hplo hphi hlt hsp_p hlo0)
        (fun _ _ => ⟨MU, D,
          fpCholeskyInvGap_of_prefix_eq' hinv (by omega) hdet1 (fun r hr => hrows_out_1 r (by omega) (Or.inl (by omega))),
          fun j hj => hD44 j (by omega), fun i j hi_l hij => hMU44 i j (by omega) hij⟩)
        hpc44 hx1_44 hregs44 hstk44 hst44.htone
        (fun row col hrow hcol => by
          rw [getS_congr (fun l hl => hmem_39_44 _ (by have := (dlay.bAddr_ok hrow hcol).lt_pow64; omega)
              (not_dirtyMod_bAddr dlay hrow hcol hl)), hB39 row hrow col hcol]; rfl)
    -- 2999: J lbl_dstep_ret1 -> 3077..3080
    obtain ⟨s46, r46, hpc46, hm46, hr46⟩ := step_j_ex (idx := 2999) (target := lbl_dstep_ret1) (by decide) hpc45 dec_2999
      (pc_jal_fwd (idx := 2999) (off := 312) (target := 3077) (by decide) (by decide))
    have hregs46 : FPRegs dlay.toFPLayout s46 := FPRegs.of_sregs (fun r _ => hr46 r) hregs45
    have hmem_s_46 : MemExcept s s46 (DirectStepMod dlay) :=
      (hmem_s_44.trans (hmem45.mono fun _ => fplllHookMod_to_directStepMod dlay)).trans (MemExcept.of_mem_eq hm46 _)
    have hhdr_46 : rdW s46 (dlay.db + 200) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        rdW s46 (dlay.db + 208) = BitVec.ofNat 64 0 ∧
        rdW s46 (dlay.db + 216) = BitVec.ofNat 64 a ∧
        rdW s46 (dlay.db + 224) = BitVec.ofNat 64 stop := by
      have hkeep : ∀ off, 200 ≤ off → off < 232 → rdW s46 (dlay.db + off) = rdW s32 (dlay.db + off) := fun off h1 h2 => by
        rw [rdW_of_mem_eq hm46, hmem45 _ (by omega) (not_fplllHookMod_ctrl dlay h1 h2),
            hmem_39_44 _ (by omega) (not_dirtyMod_ctrl dlay h1 h2),
            hmem_32_39 _ (by omega) (not_primalEuclidMod_ctrl dlay (by omega) (by omega) (by omega))]
      exact ⟨(hkeep 200 (by omega) (by omega)).trans hhdr32.1, (hkeep 208 (by omega) (by omega)).trans hhdr32.2.1,
             (hkeep 216 (by omega) (by omega)).trans hhdr32.2.2.1, (hkeep 224 (by omega) (by omega)).trans hhdr32.2.2.2⟩
    obtain ⟨sf, rf, hpcf, hmf, hregsf, hx10f⟩ := run_dstep_ret dlay true hret hpc46 hregs46 hhdr_46.1
    have hmem_s_f : MemExcept s sf (DirectStepMod dlay) := hmem_s_46.trans (MemExcept.of_mem_eq hmf _)
    -- Math proof of `gsSqQ R1 a < ((kap+1)/1000) * gsSqQ R a`, `1000 * bD R1 (a+1) < (kap+1) * bD R (a+1)`, and `PrimalPostMin`!
    have hgs1_le_proj : (gsSqQ R1 a (by omega) : ℝ) ≤ (fpProjQForm R a (stop - a) (by omega) bestX : ℝ) := by
      exact_mod_cast gsSqQ_le_fpProjQForm_of_primal_euclid' hdetR hdet1 (by omega) (by omega) hgnz hblk39
        (fun c hc => by
          have h1 := hsum39 c hc
          simpa only [R1, toFinRow, fromFinRow, hc, show a < k by omega, and_self, dite_true] using
            h1.trans (Finset.sum_congr rfl fun t ht => by
              have htq := Finset.mem_range.mp ht
              simp only [htq, dite_true, fromFinRow, show a + t < k by omega, hc, and_self]))
    have hproj_lt : (fpProjQForm R a (stop - a) (by omega) bestX : ℝ) < (((kap + 1 : Nat) : ℝ) / 1000) * (gsSqQ R a (by omega) : ℝ) :=
      primal_pass_lt_loc hkap.cases (S := (2 : ℝ) ^ FP_P) (pow_pos (by norm_num) FP_P)
        (by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1) hlt hbr_diff hpr_euc.2.2.2.1 (hD_err a (by omega)).2.2.2
    have hgs1_lt : (gsSqQ R1 a (by omega) : ℝ) < (((kap + 1 : Nat) : ℝ) / 1000) * (gsSqQ R a (by omega) : ℝ) :=
      lt_of_le_of_lt hgs1_le_proj hproj_lt
    have hgs1_lt993 : (gsSqQ R1 a (by omega) : ℝ) < (gsSqQ R a (by omega) : ℝ) := by
      have hga : (0 : ℝ) < (gsSqQ R a (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1
      rcases hkap.cases with rfl | rfl <;> push_cast at hgs1_lt <;> linarith
    have hbDa_eq : bD (gramMat R1) a = bD (gramMat R) a :=
      bD_eq_of_prefixSpanEqB_fp hdetR (by omega) (hblk39.2 a (by omega) (Or.inl le_rfl))
    have hdrop1 : (1000 : Int) * bD (gramMat R1) (a + 1) < ((kap + 1 : Nat) : Int) * bD (gramMat R) (a + 1) := by
      have hpos_a : (0 : ℝ) < (bD (gramMat R) a : ℝ) := by exact_mod_cast bD_gram_pos R hdetR (by omega)
      have h1 : (gsSqQ R1 a (by omega) : ℝ) = (bD (gramMat R1) (a + 1) : ℝ) / (bD (gramMat R) a : ℝ) := by
        rw [gsSqQ_eq_bD_div R1 hdet1 (by omega), hbDa_eq]; push_cast; rfl
      have h2 : (gsSqQ R a (by omega) : ℝ) = (bD (gramMat R) (a + 1) : ℝ) / (bD (gramMat R) a : ℝ) := by
        rw [gsSqQ_eq_bD_div R hdetR (by omega)]; push_cast; rfl
      rw [h1, h2] at hgs1_lt
      have hmul := mul_lt_mul_of_pos_right hgs1_lt hpos_a
      rw [div_mul_cancel₀ _ hpos_a.ne', mul_div_assoc', div_mul_cancel₀ _ hpos_a.ne'] at hmul
      have hR : ((1000 * bD (gramMat R1) (a + 1) : Int) : ℝ) < ((((kap + 1 : Nat) : Int) * bD (gramMat R) (a + 1) : Int) : ℝ) := by
        push_cast at hmul ⊢; linarith
      exact Int.cast_lt.mp hR
    have hdropf : (1000 : Int) * bD (gramMat Rf) (a + 1) < ((kap + 1 : Nat) : Int) * bD (gramMat R) (a + 1) := by
      have := hbD45 (a + 1) (by omega); linarith
    have hpm : PrimalPostMin R Rf a stop := by
      refine ⟨gsSqR R1 a, gsSqR_pos R1 hdet1 (by omega), ?_, ?_, ?_⟩
      · have hbD1 : (bD (gramMat R1) (a + 1) : ℝ) = (bD (gramMat R) a : ℝ) * gsSqR R1 a := by
          rw [gsSqR_eq R1 (by omega), gsSqQ_eq_bD_div R1 hdet1 (by omega), hbDa_eq]
          have hpos_a : (0 : ℝ) < (bD (gramMat R) a : ℝ) := by exact_mod_cast bD_gram_pos R hdetR (by omega)
          push_cast; rw [mul_div_cancel₀ _ hpos_a.ne']
        have hle : (bD (gramMat Rf) (a + 1) : ℝ) ≤ (bD (gramMat R1) (a + 1) : ℝ) := by exact_mod_cast hbD45 (a + 1) (by omega)
        linarith
      · rw [gsSqR_eq R1 (by omega), gsSqR_eq R (by omega)]; exact hgs1_lt993.le
      · intro _ _ z hnz_z
        rw [gsSqR_eq R1 (by omega)]
        by_cases hbig : (gsSqQ R a (by omega) : ℝ) < (fpProjQForm R a (stop - a) (by omega) z : ℝ)
        · have hga : (0 : ℝ) < (gsSqQ R a (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1
          linarith
        · push Not at hbig
          have hz_glob_ub := hpr_euc.2.2.2.2 z hnz_z hbig
          have hz_lt2 : fpRho FP_P MU D a (stop - a) z < 2 * D a := by
            have hS : (0 : ℝ) < (2 : ℝ) ^ FP_P := pow_pos (by norm_num) FP_P
            have h1 := mul_le_mul_of_nonneg_right hz_glob_ub hS.le
            rw [div_mul_cancel₀ _ hS.ne'] at h1
            have h2 := mul_le_mul_of_nonneg_right (hD_err a (by omega)).2.2.1 hS.le
            rw [div_mul_cancel₀ _ hS.ne'] at h2
            have hga : (0 : ℝ) < (gsSqQ R a (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1
            have hR : (fpRho FP_P MU D a (stop - a) z : ℝ) < ((2 * D a : Int) : ℝ) := by
              push_cast; nlinarith only [h1, h2, hbig, hga, hS]
            exact Int.cast_lt.mp hR
          have hz_diff : ((fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (stop - a) z * (2 : Int) ^ (64 * sh_D) : Int) : ℝ) ≤
              (fpRho FP_P MU D a (stop - a) z : ℝ) + (1 / 1000000000 : ℝ) * (D a : ℝ) := by
            simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
              primal_fpRho_loc_le_glob_of_glob (by omega) hqK (fun j hj => (hD_err (a + j) (by omega)).1) hD_lo_P hD_lll_P
                (fun i j hi hij => (hlll2_glob.1 i j hi hij).trans (by norm_num)) hlb0_10 hdiv_ub10 hz_lt2
          exact primal_postMin_le_loc (S := (2 : ℝ) ^ FP_P) (pow_pos (by norm_num) FP_P)
            (by exact_mod_cast (bStar_props R1 hdet1 a (by omega)).2.1.le)
            hgs1_le_proj (mul_le_mul_of_nonneg_right (hmin10 z hnz_z) (by positivity))
            hbr_diff hz_diff (hD_err a (by omega)).2.2.2
            (fpProjQForm_ge_gsLoBound hdetR (by omega) hnz_z hgs_lo)
            hpr_euc.2.2.2.1 hz_glob_ub
    -- DirtyTrack composition
    have hdir_s_44 : ∀ slot : Fin 5, slot.val < sp →
        let fr := frs slot
        (IsFrameBd fr (a + 1) → rdW s44 (dlay.frameDirty slot.val) = BitVec.ofNat 64 1) ∧
        (¬ IsFrameBd fr (a + 1) → rdW s44 (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val)) := fun slot hsl => by
      have h0 := hdir43 slot hsl
      have hpres_s_42 : rdW s42 (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val) := by
        have ha_d : dlay.db + 192 ≤ dlay.frameDirty slot.val ∧ dlay.frameDirty slot.val < dlay.db + 656 := by
          unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega
        have hbb := bBase_le_db dlay
        rw [rdW_of_mem_eq hm42_39, hmem_32_39 _ (by omega) (not_primalEuclidMod_ctrl dlay (by omega) ha_d.1 ha_d.2),
            hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega)),
            hmem_5_10 _ (by omega) (not_wrapLocMod_lt_db656 dlay ha_d.2 (by have := not_enumAllMod_db dlay (dlay.frameDirty slot.val - dlay.db); rwa [Nat.add_sub_cancel' (by omega)] at this)),
            hmem_s_5 _ (by omega) (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)]
      exact ⟨fun h => by rw [rdW_of_mem_eq hm44]; exact h0.1 h,
             fun h => by rw [rdW_of_mem_eq hm44, h0.2 h, hpres_s_42]⟩
    have hd_swap_kap : 1000 * p.d_swap_num ≤ (kap + 1) * p.d_swap_den := by
      have h954 := hA.hd_swap_954
      have h954_le : 954 ≤ kap + 1 := by rcases hkap.cases with rfl | rfl <;> decide
      exact h954.trans (Nat.mul_le_mul_right p.d_swap_den h954_le)
    have hdt_45 : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R Rf s s45 :=
      dirtyTrack_euclid_mark_fplll (mode := 0) (a := a) (stop := stop) hsp_le hdetR hdet1 (by omega) hq2
        hd_swap_kap hdisj hblk39 hdrop1 hdir_s_44 hdt45 hbD45
    have hdt_f : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R Rf s sf :=
      dirtyTrack_of_mem_right hdt_45 (fun _ _ => rdW_of_mem_eq (hmf.trans hm46) _)
    have hcy_lll_le : cyFPLLL k (2 * maxSwaps + (hi - lo)) ≤ cyFPLLL k (2 * maxSwaps + k) :=
      cyFPLLL_mono (by omega)
    have hrun_tail : GuardedRunsLe regions s32 sf
        (195 + cyEuclidPrimal128 k (stop - a) BuP + cyFPLLL k (2 * maxSwaps + k))
        (195 + cyEuclidPrimal128 k (stop - a) BuP + cyFPLLL k (2 * maxSwaps + k)) := by
      have ra := ((((((GuardedRunsLe.of_exact r33).thenDo r34).thenDo (GuardedRunsLe.of_exact r35)).thenDo
        (GuardedRunsLe.of_exact r36)).thenDo (GuardedRunsLe.of_exact r37)).thenDo (GuardedRunsLe.of_exact r38)).thenDo r39
      have rb := (((((r40.thenDo (GuardedRunsLe.of_exact r41)).thenDo (GuardedRunsLe.of_exact r42)).thenDo r43).thenDo
        (GuardedRunsLe.of_exact r44)).thenDo r45).thenDo ((GuardedRunsLe.of_exact r46).thenDo rf)
      exact (ra.thenDo rb).mono (by omega) (by omega)
    have hcy_all : (120 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) +
        (195 + cyEuclidPrimal128 k (stop - a) BuP + cyFPLLL k (2 * maxSwaps + k)) ≤
        cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap :=
      (le_of_eq (by unfold cyDirectStepPrimal; ring)).trans (le_max_left _ _)
    have hpref_lo_f : PrefixSpanEqB R Rf lo (by omega) := hpref_lo_1.trans hpref_lo_45
    have hpref_hi_f : PrefixSpanEqB R Rf hi hhi_k := hpref_hi_1.trans hpref_hi_45
    have hrows_lt_f : ∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩ :=
      fun r hr => (hrows_lt_45 r hr).trans (hrows_out_1 r (by omega) (Or.inl (by omega)))
    have hrows_ge_f : ∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩ :=
      fun r hr hrk => (hrows_ge_45 r hr hrk).trans (hrows_out_1 r hrk (Or.inr (by omega)))
    refine ⟨sf, true, Rf, MUf, Df, (hrun_s_32.thenDo hrun_tail).mono hcy_all hcy_all,
      hpcf, hx10f, hregsf, sdStatic_of_loopMod hst (hmem_s_f.mono fun _ => directStepMod_to_sdLoopMod dlay),
      hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f,
      (rdW_of_mem_eq hmf _).trans hhdr_46.2.1, (rdW_of_mem_eq hmf _).trans hhdr_46.2.2.1, (rdW_of_mem_eq hmf _).trans hhdr_46.2.2.2,
      sameRowLat_trans hlat_f1 hlat_1, hinvf, hsnap.of_step hpref_lo_f hpref_hi_f hrows_lt_f hrows_ge_f,
      hpref_lo_f, hpref_hi_f, hrows_lt_f, hrows_ge_f, hgsf, hrowsf, hdt_f, ?_, ?_,
      fun h => Bool.noConfusion h, fun _ => ⟨hdropf, hpm⟩,
      fun r c hr hc => by rw [getS_of_mem_eq (hmf.trans hm46)]; exact hBf r c hr hc,
      fun j hj => by rw [getS_of_mem_eq (hmf.trans hm46)]; exact hDf j hj,
      fun i j hi_lt hij => by rw [getS_of_mem_eq (hmf.trans hm46)]; exact hMUf i j hi_lt hij⟩
    · intro m hm houter
      have hsp1 := hblk39.2 m hm (by rcases houter with h|h; exact Or.inl h; exact Or.inr (by omega))
      have hbD1 := bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1
      have hsodf := spanOrDropB_mono_ratio hdet1 hm p.hd_swap_den_pos (by decide) hA.hd_swap_9501 (hsod45 m hm)
      rcases hsodf with ⟨heq, hsp2⟩ | hdrop
      · exact Or.inl ⟨heq.trans hbD1, hsp1.trans hsp2⟩
      · exact Or.inr (by rwa [hbD1] at hdrop)
    · intro m hm hcase
      rcases hcase with h1 | h2 | rfl
      · have hsp1 := hblk39.2 m hm (Or.inl h1)
        rw [← bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1]; exact hbD45 m hm
      · have hsp1 := hblk39.2 m hm (Or.inr (by omega))
        rw [← bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1]; exact hbD45 m hm
      · have := bD_gram_pos R hdetR hm
        have hkap_le : ((kap + 1 : Nat) : Int) ≤ 1000 := by rcases hkap.cases with rfl | rfl <;> decide
        nlinarith only [hdropf, this, hkap_le]
  · -- CLEAN (`passed = false`): 2988 taken -> lbl_dstep_ret0 (3081..3084)
    have hge_0 : ¬ BitVec.slt (s32.getReg .x10) (s32.getReg .x0) := by
      rw [hx10_32, if_neg hlt, getReg_x0]; split_ifs <;> decide
    obtain ⟨s33, r33, hpc33, hm33, hr33⟩ := step_bge_ex (idx := 2988) (target := lbl_dstep_ret0) (by omega) hpc32 dec_2988
      (Or.inl ⟨hge_0, pc_branch_fwd (idx := 2988) (off := 372) (target := 3081) (by decide) (by omega)⟩)
    have hregs33 : FPRegs dlay.toFPLayout s33 := FPRegs.of_sregs (fun r _ => hr33 r) hregs32
    obtain ⟨sf, rf, hpcf, hmf, hregsf, hx10f⟩ := run_dstep_ret dlay false hret hpc33 hregs33 ((rdW_of_mem_eq hm33 _).trans hhdr32.1)
    have hm_32_f : sf.mem = s32.mem := hmf.trans hm33
    have hmem_s_f : MemExcept s sf (DirectStepMod dlay) := hmem_s_32.trans (MemExcept.of_mem_eq hm_32_f _)
    have hclean : PrimalCleanFP (10 * kap - 1) 10000 R a stop := by
      intro _ _ z hnz_z
      by_cases hbig : gsSqQ R a (by omega) < fpProjQForm R a (stop - a) (by omega) z
      · have hga := (bStar_props R hdetR a (by omega)).2.1
        rcases hkap.cases with rfl | rfl <;> push_cast <;> linarith only [hbig, hga]
      · push Not at hbig
        have hz_glob_ub := hpr_euc.2.2.2.2 z hnz_z (by exact_mod_cast hbig)
        have hz_lt2 : fpRho FP_P MU D a (stop - a) z < 2 * D a := by
          have hS : (0 : ℝ) < (2 : ℝ) ^ FP_P := pow_pos (by norm_num) FP_P
          have h1 := mul_le_mul_of_nonneg_right hz_glob_ub hS.le
          rw [div_mul_cancel₀ _ hS.ne'] at h1
          have h2 := mul_le_mul_of_nonneg_right (hD_err a (by omega)).2.2.1 hS.le
          rw [div_mul_cancel₀ _ hS.ne'] at h2
          have hga : (0 : ℝ) < (gsSqQ R a (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1
          have hbigR : (fpProjQForm R a (stop - a) (by omega) z : ℝ) ≤ (gsSqQ R a (by omega) : ℝ) := by exact_mod_cast hbig
          have hR : (fpRho FP_P MU D a (stop - a) z : ℝ) < ((2 * D a : Int) : ℝ) := by
            push_cast; nlinarith only [h1, h2, hbigR, hga, hS]
          exact Int.cast_lt.mp hR
        have hz_diff : ((fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (stop - a) z * (2 : Int) ^ (64 * sh_D) : Int) : ℝ) ≤
            (fpRho FP_P MU D a (stop - a) z : ℝ) + (1 / 1000000000 : ℝ) * (D a : ℝ) := by
          simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
            primal_fpRho_loc_le_glob_of_glob (by omega) hqK (fun j hj => (hD_err (a + j) (by omega)).1) hD_lo_P hD_lll_P
              (fun i j hi hij => (hlll2_glob.1 i j hi hij).trans (by norm_num)) hlb0_10 hdiv_ub10 hz_lt2
        have hR : (((10 * kap - 1 : Nat) : ℚ) * gsSqQ R a (by omega) : ℝ) ≤ ((10000 : ℚ) * fpProjQForm R a (stop - a) (by omega) z : ℝ) := by
          push_cast
          exact primal_clean_loc hkap.cases (S := (2 : ℝ) ^ FP_P) (pow_pos (by norm_num) FP_P)
            (by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1) (not_lt.mp hlt)
            (mul_le_mul_of_nonneg_right (hmin10 z hnz_z) (by positivity)) hz_diff
            (hD_err a (by omega)).2.2.1 hz_glob_ub
        exact_mod_cast hR
    have hdt_f : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R R s sf := fun slot hsl => by
      have ha_d : dlay.db + 192 ≤ dlay.frameDirty slot.val ∧ dlay.frameDirty slot.val < dlay.db + 656 := by
        unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega
      have heq : rdW sf (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val) := by
        have hbb := bBase_le_db dlay
        rw [rdW_of_mem_eq hm_32_f,
            hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega)),
            hmem_5_10 _ (by omega) (not_wrapLocMod_lt_db656 dlay ha_d.2 (by have := not_enumAllMod_db dlay (dlay.frameDirty slot.val - dlay.db); rwa [Nat.add_sub_cancel' (by omega)] at this)),
            hmem_s_5 _ (by omega) (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)]
      exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩
    have hcy_all : (120 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) + 21 ≤
        cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap := by
      refine le_trans ?_ (le_max_left (cyDirectStepPrimal k (stop - a) maxSwaps BuP nodeCap) _)
      unfold cyDirectStepPrimal
      exact Nat.le_trans (Nat.le_trans (by
        have h1 : (120 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) + 21 =
            141 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap) := by ring
        rw [h1]
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 141 ≤ 315) _) _) _) _)
        (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    exact ⟨sf, false, R, MU, D,
      (hrun_s_32.thenDo (((GuardedRunsLe.of_exact r33).thenDo rf).mono (by omega) (by omega))).mono hcy_all hcy_all,
      hpcf, hx10f, hregsf, sdStatic_of_loopMod hst (hmem_s_f.mono fun _ => directStepMod_to_sdLoopMod dlay),
      hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f,
      (rdW_of_mem_eq hm_32_f _).trans hhdr32.2.1, (rdW_of_mem_eq hm_32_f _).trans hhdr32.2.2.1, (rdW_of_mem_eq hm_32_f _).trans hhdr32.2.2.2,
      hlat, hinv, hsnap, PrefixSpanEqB.refl R lo (by omega), PrefixSpanEqB.refl R hi hhi_k,
      fun _ _ => rfl, fun _ _ _ => rfl, hgsR, hrowsR, hdt_f, fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      fun _ => ⟨rfl, hclean⟩, fun h => Bool.noConfusion h,
      fun r c hr hc => by rw [getS_of_mem_eq hm_32_f]; exact hB32 r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm_32_f]; exact hD32 j hj,
      fun i j hi_lt hij => by rw [getS_of_mem_eq hm_32_f]; exact hMU32 i j hi_lt hij⟩

/-- Dual helper 1 (`3003..3023`): switches `FPRegs` to `dlay.dualEnumLayout` and jumps to `lbl_fp_enum_wrap_loc_dual`. -/
private theorem run_dstep_dual_switch_regs {regions : MemoryRegions} {k inL outL a stop : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s10 : State}
    (hq2 : 2 ≤ stop - a) (hstop : stop ≤ k)
    (hpc10 : s10.pc = BitVec.ofNat 64 (4096 + 4 * 3003))
    (hregs10 : FPRegs dlay.toFPLayout s10)
    (hst10 : SDStatic dlay s10)
    (ha_w : rdW s10 (dlay.db + 216) = BitVec.ofNat 64 a)
    (hstop_w : rdW s10 (dlay.db + 224) = BitVec.ofNat 64 stop) :
    ∃ s31 : State,
      GuardedRunsLe regions s10 s31 42 42 ∧
      s31.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_wrap_loc_dual) ∧
      s31.mem = s10.mem ∧
      FPRegs dlay.dualEnumLayout.toFPLayout s31 ∧
      s31.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3024) ∧
      s31.getReg .x10 = BitVec.ofNat 64 0 ∧
      s31.getReg .x11 = BitVec.ofNat 64 (stop - a) := by
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 62 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 62 by decide)
  have hdb9r := dlay.dbHdr_ok.toRead.word (show 9 < 62 by decide)
  have hdb10r := dlay.dbHdr_ok.toRead.word (show 10 < 62 by decide)
  have hdb11r := dlay.dbHdr_ok.toRead.word (show 11 < 62 by decide)
  obtain ⟨s11, r11, hpc11, hm11, hregs11, hx5_11, hr11⟩ := call_load_db dlay (idx := 3003) (by decide) hpc10 dec_3003
    (pc_jal_bwd (idx := 3003) (off := 2092768) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs10
  obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_ld_ex (idx := 3004) (addr := dlay.db + 224) (by decide) hpc11 dec_3004
    (by rw [hx5_11, show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
    hdb28r.1 hdb28r.2.1 hdb28r.2.2 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_ld_ex (idx := 3005) (addr := dlay.db + 216) (by decide) hpc12 dec_3005
    (by rw [hr12 .x5 (by decide), hx5_11, show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
    hdb27r.1 hdb27r.2.1 hdb27r.2.2 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx11_14, hr14⟩ := step_sub_nat_ex (idx := 3006) (by decide) hpc13 dec_3006
    (by rw [hr13 .x11 (by decide), hx11_12, rdW_of_mem_eq hm11, hstop_w])
    (by rw [hx10_13, rdW_of_mem_eq (hm12.trans hm11), ha_w]) (by omega) (by omega) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx10_15, hr15⟩ := step_li_nat_ex (idx := 3007) (rd := .x10) (rd_nat := 0)
    (by decide) hpc14 dec_3007 (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx8_16, hr16⟩ := step_li_nat_ex (idx := 3008) (rd := .x8) (rd_nat := FP_MAX_Q)
    (by decide) hpc15 dec_3008 (by decide) (by decide) (by decide)
  have hx5_16 : s16.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hr16 .x5 (by decide)).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans ((hr12 .x5 (by decide)).trans hx5_11))))
  have hm16_10 : s16.mem = s10.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11))))
  obtain ⟨s17, r17, hpc17, hm17, hx21_17, hr17⟩ := step_ld_ex (idx := 3009) (addr := dlay.db + 72) (by decide) hpc16 dec_3009
    (by rw [hx5_16, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hdb9r.1 hdb9r.2.1 hdb9r.2.2 (by decide)
  have hx21_17v : s17.getReg .x21 = BitVec.ofNat 64 dlay.dualSb := by rw [hx21_17, rdW_of_mem_eq hm16_10, hst10.hptrs.hpdsb]
  obtain ⟨s18, r18, hpc18, hm18, hx22_18, hr18⟩ := step_addi_nat_ex (idx := 3010) (off := 256) (by decide) hpc17 dec_3010
    hx21_17v (by decide) (by decide) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx6_19, hr19⟩ := step_li_nat_ex (idx := 3011) (rd := .x6) (rd_nat := 21)
    (by decide) hpc18 dec_3011 (by decide) (by decide) (by decide)
  have hx18_19 : s19.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hr19 .x18 (by decide)).trans ((hr18 .x18 (by decide)).trans ((hr17 .x18 (by decide)).trans
      ((hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans ((hr14 .x18 (by decide)).trans
        ((hr13 .x18 (by decide)).trans ((hr12 .x18 (by decide)).trans hregs11.hx18)))))))
  obtain ⟨s20, r20, hpc20, hm20, hx6_20, hr20⟩ := step_mul_nat_ex (idx := 3012) (by decide) hpc19 dec_3012 hx6_19 hx18_19 (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx19_21, hr21⟩ := step_add_nat_ex (idx := 3013) (by decide) hpc20 dec_3013
    ((hr20 .x22 (by decide)).trans ((hr19 .x22 (by decide)).trans hx22_18)) hx6_20 (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_li_nat_ex (idx := 3014) (rd := .x6) (rd_nat := 8 * FP_L_B)
    (by decide) hpc21 dec_3014 (by decide) (by decide) (by decide)
  have hx8_22 : s22.getReg .x8 = BitVec.ofNat 64 FP_MAX_Q :=
    (hr22 .x8 (by decide)).trans ((hr21 .x8 (by decide)).trans ((hr20 .x8 (by decide)).trans ((hr19 .x8 (by decide)).trans
      ((hr18 .x8 (by decide)).trans ((hr17 .x8 (by decide)).trans hx8_16)))))
  obtain ⟨s23, r23, hpc23, hm23, hx27_23, hr23⟩ := step_mul_nat_ex (idx := 3015) (by decide) hpc22 dec_3015 hx8_22 hx6_22 (by decide)
  obtain ⟨s24, r24, hpc24, hm24, hx6_24, hr24⟩ := step_mul_nat_ex (idx := 3016) (by decide) hpc23 dec_3016
    ((hr23 .x8 (by decide)).trans hx8_22) hx27_23 (by decide)
  obtain ⟨s25, r25, hpc25, hm25, hx20_25, hr25⟩ := step_add_nat_ex (idx := 3017) (by decide) hpc24 dec_3017
    ((hr24 .x19 (by decide)).trans ((hr23 .x19 (by decide)).trans ((hr22 .x19 (by decide)).trans hx19_21))) hx6_24 (by decide)
  have hx5_25 : s25.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hr25 .x5 (by decide)).trans ((hr24 .x5 (by decide)).trans ((hr23 .x5 (by decide)).trans ((hr22 .x5 (by decide)).trans
      ((hr21 .x5 (by decide)).trans ((hr20 .x5 (by decide)).trans ((hr19 .x5 (by decide)).trans ((hr18 .x5 (by decide)).trans
        ((hr17 .x5 (by decide)).trans hx5_16))))))))
  have hm25_10 : s25.mem = s10.mem :=
    hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16_10))))))))
  obtain ⟨s26, r26, hpc26, hm26, hx23_26, hr26⟩ := step_ld_ex (idx := 3018) (addr := dlay.db + 80) (by decide) hpc25 dec_3018
    (by rw [hx5_25, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    hdb10r.1 hdb10r.2.1 hdb10r.2.2 (by decide)
  have hx23_26v : s26.getReg .x23 = BitVec.ofNat 64 dlay.dualDBase := by rw [hx23_26, rdW_of_mem_eq hm25_10, hst10.hptrs.hpdd]
  obtain ⟨s27, r27, hpc27, hm27, hx6_27, hr27⟩ := step_mul_nat_ex (idx := 3019) (by decide) hpc26 dec_3019
    ((hr26 .x8 (by decide)).trans ((hr25 .x8 (by decide)).trans ((hr24 .x8 (by decide)).trans ((hr23 .x8 (by decide)).trans hx8_22))))
    ((hr26 .x18 (by decide)).trans ((hr25 .x18 (by decide)).trans ((hr24 .x18 (by decide)).trans ((hr23 .x18 (by decide)).trans
      ((hr22 .x18 (by decide)).trans ((hr21 .x18 (by decide)).trans ((hr20 .x18 (by decide)).trans hx18_19))))))) (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx24_28, hr28⟩ := step_add_nat_ex (idx := 3020) (by decide) hpc27 dec_3020
    ((hr27 .x23 (by decide)).trans hx23_26v) hx6_27 (by decide)
  obtain ⟨s29, r29, hpc29, hm29, hx25_29, hr29⟩ := step_add_nat_ex (idx := 3021) (by decide) hpc28 dec_3021
    hx24_28 ((hr28 .x6 (by decide)).trans hx6_27) (by decide)
  obtain ⟨s30, r30, hpc30, hm30, hx26_30, hr30⟩ := step_ld_ex (idx := 3022) (addr := dlay.db + 88) (by decide) hpc29 dec_3022
    (by rw [hr29 .x5 (by decide), hr28 .x5 (by decide), hr27 .x5 (by decide), hr26 .x5 (by decide), hx5_25,
            show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    hdb11r.1 hdb11r.2.1 hdb11r.2.2 (by decide)
  obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (idx := 3023) (target := lbl_fp_enum_wrap_loc_dual) (by decide) hpc30 dec_3023
    (pc_jal_fwd (idx := 3023) (off := 3272) (target := 3841) (by decide) (by decide)) (by decide)
  have hm31_10 : s31.mem = s10.mem := hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25_10)))))
  have hregs31_dual : FPRegs dlay.dualEnumLayout.toFPLayout s31 := {
    hx8  := (hr31 .x8 (by decide)).trans ((hr30 .x8 (by decide)).trans ((hr29 .x8 (by decide)).trans ((hr28 .x8 (by decide)).trans ((hr27 .x8 (by decide)).trans
              ((hr26 .x8 (by decide)).trans ((hr25 .x8 (by decide)).trans ((hr24 .x8 (by decide)).trans ((hr23 .x8 (by decide)).trans hx8_22))))))))
    hx9  := (hr31 .x9 (by decide)).trans ((hr30 .x9 (by decide)).trans ((hr29 .x9 (by decide)).trans ((hr28 .x9 (by decide)).trans ((hr27 .x9 (by decide)).trans
              ((hr26 .x9 (by decide)).trans ((hr25 .x9 (by decide)).trans ((hr24 .x9 (by decide)).trans ((hr23 .x9 (by decide)).trans ((hr22 .x9 (by decide)).trans
                ((hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans
                  ((hr16 .x9 (by decide)).trans ((hr15 .x9 (by decide)).trans ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans hregs11.hx9)))))))))))))))))))
    hx18 := (hr31 .x18 (by decide)).trans ((hr30 .x18 (by decide)).trans ((hr29 .x18 (by decide)).trans ((hr28 .x18 (by decide)).trans ((hr27 .x18 (by decide)).trans
              ((hr26 .x18 (by decide)).trans ((hr25 .x18 (by decide)).trans ((hr24 .x18 (by decide)).trans ((hr23 .x18 (by decide)).trans
                ((hr22 .x18 (by decide)).trans ((hr21 .x18 (by decide)).trans ((hr20 .x18 (by decide)).trans hx18_19)))))))))))
    hx19 := (hr31 .x19 (by decide)).trans ((hr30 .x19 (by decide)).trans ((hr29 .x19 (by decide)).trans ((hr28 .x19 (by decide)).trans ((hr27 .x19 (by decide)).trans
              ((hr26 .x19 (by decide)).trans ((hr25 .x19 (by decide)).trans ((hr24 .x19 (by decide)).trans ((hr23 .x19 (by decide)).trans ((hr22 .x19 (by decide)).trans
                (by simpa [FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb] using hx19_21))))))))))
    hx20 := (hr31 .x20 (by decide)).trans ((hr30 .x20 (by decide)).trans ((hr29 .x20 (by decide)).trans ((hr28 .x20 (by decide)).trans ((hr27 .x20 (by decide)).trans
              ((hr26 .x20 (by decide)).trans (by rw [hx20_25]; rfl))))))
    hx21 := (hr31 .x21 (by decide)).trans ((hr30 .x21 (by decide)).trans ((hr29 .x21 (by decide)).trans ((hr28 .x21 (by decide)).trans ((hr27 .x21 (by decide)).trans
              ((hr26 .x21 (by decide)).trans ((hr25 .x21 (by decide)).trans ((hr24 .x21 (by decide)).trans ((hr23 .x21 (by decide)).trans ((hr22 .x21 (by decide)).trans
                ((hr21 .x21 (by decide)).trans ((hr20 .x21 (by decide)).trans ((hr19 .x21 (by decide)).trans ((hr18 .x21 (by decide)).trans hx21_17v)))))))))))))
    hx22 := (hr31 .x22 (by decide)).trans ((hr30 .x22 (by decide)).trans ((hr29 .x22 (by decide)).trans ((hr28 .x22 (by decide)).trans ((hr27 .x22 (by decide)).trans
              ((hr26 .x22 (by decide)).trans ((hr25 .x22 (by decide)).trans ((hr24 .x22 (by decide)).trans ((hr23 .x22 (by decide)).trans ((hr22 .x22 (by decide)).trans
                ((hr21 .x22 (by decide)).trans ((hr20 .x22 (by decide)).trans ((hr19 .x22 (by decide)).trans hx22_18))))))))))))
    hx23 := (hr31 .x23 (by decide)).trans ((hr30 .x23 (by decide)).trans ((hr29 .x23 (by decide)).trans ((hr28 .x23 (by decide)).trans ((hr27 .x23 (by decide)).trans hx23_26v))))
    hx24 := (hr31 .x24 (by decide)).trans ((hr30 .x24 (by decide)).trans ((hr29 .x24 (by decide)).trans hx24_28))
    hx25 := (hr31 .x25 (by decide)).trans ((hr30 .x25 (by decide)).trans hx25_29)
    hx26 := (hr31 .x26 (by decide)).trans (by rw [dlay.dualEnumLayout_muBase, hx26_30, rdW_of_mem_eq (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25_10)))), hst10.hptrs.hpdmu])
    hx27 := (hr31 .x27 (by decide)).trans ((hr30 .x27 (by decide)).trans ((hr29 .x27 (by decide)).trans ((hr28 .x27 (by decide)).trans ((hr27 .x27 (by decide)).trans
              ((hr26 .x27 (by decide)).trans ((hr25 .x27 (by decide)).trans ((hr24 .x27 (by decide)).trans (by rw [hx27_23]; rfl))))))))
  }
  have rb1 := ((((((((r11.thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
    (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
    (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19))
  have rb2 := (((((((((((GuardedRunsLe.of_exact r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo
    (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).thenDo
    (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo
    (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo
    (GuardedRunsLe.of_exact r31)
  exact ⟨s31, (rb1.thenDo rb2).mono (by decide) (by decide), hpc31, hm31_10, hregs31_dual, hx1_31,
    (hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans ((hr29 .x10 (by decide)).trans ((hr28 .x10 (by decide)).trans ((hr27 .x10 (by decide)).trans
      ((hr26 .x10 (by decide)).trans ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans
        ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans
          ((hr16 .x10 (by decide)).trans hx10_15))))))))))))))),
    (hr31 .x11 (by decide)).trans ((hr30 .x11 (by decide)).trans ((hr29 .x11 (by decide)).trans ((hr28 .x11 (by decide)).trans ((hr27 .x11 (by decide)).trans
      ((hr26 .x11 (by decide)).trans ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans
        ((hr21 .x11 (by decide)).trans ((hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans
          ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans hx11_14))))))))))))))))⟩

/-- Dual helper 2 (`3024..3035`): restores `x5 = db` (via 2× `-1040` = `-2080`) and reloads `FPRegs dlay.toFPLayout`. -/
private theorem run_dstep_dual_restore_regs {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s32 : State}
    (hpc32 : s32.pc = BitVec.ofNat 64 (4096 + 4 * 3024))
    (hregs32_dual : FPRegs dlay.dualEnumLayout.toFPLayout s32)
    (hst32 : SDStatic dlay s32) :
    ∃ s43 : State,
      GuardedRunsLe regions s32 s43 13 13 ∧
      s43.pc = BitVec.ofNat 64 (4096 + 4 * 3036) ∧
      s43.mem = s32.mem ∧
      FPRegs dlay.toFPLayout s43 ∧
      s43.getReg .x5 = BitVec.ofNat 64 dlay.db := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb14r := dlay.dbHdr_ok.toRead.word (show 14 < 62 by decide)
  have hdb15r := dlay.dbHdr_ok.toRead.word (show 15 < 62 by decide)
  have hdb16r := dlay.dbHdr_ok.toRead.word (show 16 < 62 by decide)
  have hdb17r := dlay.dbHdr_ok.toRead.word (show 17 < 62 by decide)
  have hdb18r := dlay.dbHdr_ok.toRead.word (show 18 < 62 by decide)
  have hdb19r := dlay.dbHdr_ok.toRead.word (show 19 < 62 by decide)
  have hdb20r := dlay.dbHdr_ok.toRead.word (show 20 < 62 by decide)
  have hdb21r := dlay.dbHdr_ok.toRead.word (show 21 < 62 by decide)
  have hdb22r := dlay.dbHdr_ok.toRead.word (show 22 < 62 by decide)
  have hdb23r := dlay.dbHdr_ok.toRead.word (show 23 < 62 by decide)
  have hdsb_lt64 : dlay.dualSb < 2 ^ 64 := by
    have h1 := dlay.sdEnd_lt_pow64; have h2 := dlay.sdEnd_eq; have h3 := dlay.dualEb_eq; omega
  have hx21_32 : s32.getReg .x21 = BitVec.ofNat 64 dlay.dualSb := hregs32_dual.hx21
  obtain ⟨s33a, r33a, hpc33a, hm33a, hx5_33a, hr33a⟩ := step_addi_neg_nat_ex (idx := 3024) (off := 1608)
    (by decide) hpc32 dec_3024 hx21_32 (by decide) (by decide) (by decide) (by decide)
    (by rw [dlay.dualSb_eq]; omega) hdsb_lt64
  obtain ⟨s33, r33b, hpc33, hm33b, hx5_33, hr33b⟩ := step_addi_neg_nat_ex (idx := 3025) (off := 1608)
    (by decide) hpc33a dec_3025 hx5_33a (by decide) (by decide) (by decide) (by decide)
    (by rw [dlay.dualSb_eq]; omega) (by omega)
  rw [show dlay.dualSb - 1608 - 1608 = dlay.db by rw [dlay.dualSb_eq]; omega] at hx5_33
  have hm33 : s33.mem = s32.mem := hm33b.trans hm33a
  have hr33 : ∀ r, r ≠ .x5 → s33.getReg r = s32.getReg r := fun r hr => (hr33b r hr).trans (hr33a r hr)
  have r33 : GuardedRunsLe regions s32 s33 2 2 := ((GuardedRunsLe.of_exact r33a).thenDo (GuardedRunsLe.of_exact r33b)).mono (by omega) (by omega)
  obtain ⟨s34, r34, hpc34, hm34, hx8_34, hr34⟩ := step_ld_ex (idx := 3026) (addr := dlay.db + 112) (by decide) hpc33 dec_3026
    (by rw [hx5_33, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    hdb14r.1 hdb14r.2.1 hdb14r.2.2 (by decide)
  obtain ⟨s35, r35, hpc35, hm35, hx19_35, hr35⟩ := step_ld_ex (idx := 3027) (addr := dlay.db + 120) (by decide) hpc34 dec_3027
    (by rw [hr34 .x5 (by decide), hx5_33, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    hdb15r.1 hdb15r.2.1 hdb15r.2.2 (by decide)
  obtain ⟨s36, r36, hpc36, hm36, hx20_36, hr36⟩ := step_ld_ex (idx := 3028) (addr := dlay.db + 128) (by decide) hpc35 dec_3028
    (by rw [hr35 .x5 (by decide), hr34 .x5 (by decide), hx5_33, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (by decide)])
    hdb16r.1 hdb16r.2.1 hdb16r.2.2 (by decide)
  obtain ⟨s37, r37, hpc37, hm37, hx21_37, hr37⟩ := step_ld_ex (idx := 3029) (addr := dlay.db + 136) (by decide) hpc36 dec_3029
    (by rw [hr36 .x5 (by decide), hr35 .x5 (by decide), hr34 .x5 (by decide), hx5_33, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (by decide)])
    hdb17r.1 hdb17r.2.1 hdb17r.2.2 (by decide)
  obtain ⟨s38, r38, hpc38, hm38, hx22_38, hr38⟩ := step_ld_ex (idx := 3030) (addr := dlay.db + 144) (by decide) hpc37 dec_3030
    (by rw [hr37 .x5 (by decide), hr36 .x5 (by decide), hr35 .x5 (by decide), hr34 .x5 (by decide), hx5_33, show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (by decide)])
    hdb18r.1 hdb18r.2.1 hdb18r.2.2 (by decide)
  obtain ⟨s39, r39, hpc39, hm39, hx23_39, hr39⟩ := step_ld_ex (idx := 3031) (addr := dlay.db + 152) (by decide) hpc38 dec_3031
    (by rw [hr38 .x5 (by decide), hr37 .x5 (by decide), hr36 .x5 (by decide), hr35 .x5 (by decide), hr34 .x5 (by decide), hx5_33, show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (by decide)])
    hdb19r.1 hdb19r.2.1 hdb19r.2.2 (by decide)
  obtain ⟨s40, r40, hpc40, hm40, hx24_40, hr40⟩ := step_ld_ex (idx := 3032) (addr := dlay.db + 160) (by decide) hpc39 dec_3032
    (by rw [hr39 .x5 (by decide), hr38 .x5 (by decide), hr37 .x5 (by decide), hr36 .x5 (by decide), hr35 .x5 (by decide), hr34 .x5 (by decide), hx5_33, show (160 : BitVec 12) = BitVec.ofNat 12 160 from rfl, bv64_add_sext12_nat (by decide)])
    hdb20r.1 hdb20r.2.1 hdb20r.2.2 (by decide)
  obtain ⟨s41, r41, hpc41, hm41, hx25_41, hr41⟩ := step_ld_ex (idx := 3033) (addr := dlay.db + 168) (by decide) hpc40 dec_3033
    (by rw [hr40 .x5 (by decide), hr39 .x5 (by decide), hr38 .x5 (by decide), hr37 .x5 (by decide), hr36 .x5 (by decide), hr35 .x5 (by decide), hr34 .x5 (by decide), hx5_33, show (168 : BitVec 12) = BitVec.ofNat 12 168 from rfl, bv64_add_sext12_nat (by decide)])
    hdb21r.1 hdb21r.2.1 hdb21r.2.2 (by decide)
  obtain ⟨s42, r42, hpc42, hm42, hx26_42, hr42⟩ := step_ld_ex (idx := 3034) (addr := dlay.db + 176) (by decide) hpc41 dec_3034
    (by rw [hr41 .x5 (by decide), hr40 .x5 (by decide), hr39 .x5 (by decide), hr38 .x5 (by decide), hr37 .x5 (by decide), hr36 .x5 (by decide), hr35 .x5 (by decide), hr34 .x5 (by decide), hx5_33, show (176 : BitVec 12) = BitVec.ofNat 12 176 from rfl, bv64_add_sext12_nat (by decide)])
    hdb22r.1 hdb22r.2.1 hdb22r.2.2 (by decide)
  obtain ⟨s43, r43, hpc43, hm43, hx27_43, hr43⟩ := step_ld_ex (idx := 3035) (addr := dlay.db + 184) (by decide) hpc42 dec_3035
    (by rw [hr42 .x5 (by decide), hr41 .x5 (by decide), hr40 .x5 (by decide), hr39 .x5 (by decide), hr38 .x5 (by decide), hr37 .x5 (by decide), hr36 .x5 (by decide), hr35 .x5 (by decide), hr34 .x5 (by decide), hx5_33, show (184 : BitVec 12) = BitVec.ofNat 12 184 from rfl, bv64_add_sext12_nat (by decide)])
    hdb23r.1 hdb23r.2.1 hdb23r.2.2 (by decide)
  have hm43_32 : s43.mem = s32.mem :=
    hm43.trans (hm42.trans (hm41.trans (hm40.trans (hm39.trans (hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33)))))))))
  have hregs43 : FPRegs dlay.toFPLayout s43 := {
    hx8  := (hr43 .x8 (by decide)).trans ((hr42 .x8 (by decide)).trans ((hr41 .x8 (by decide)).trans ((hr40 .x8 (by decide)).trans
              ((hr39 .x8 (by decide)).trans ((hr38 .x8 (by decide)).trans ((hr37 .x8 (by decide)).trans ((hr36 .x8 (by decide)).trans
                ((hr35 .x8 (by decide)).trans (by rw [hx8_34, rdW_of_mem_eq hm33, hst32.hptrs.hs0])))))))))
    hx9  := (hr43 .x9 (by decide)).trans ((hr42 .x9 (by decide)).trans ((hr41 .x9 (by decide)).trans ((hr40 .x9 (by decide)).trans
              ((hr39 .x9 (by decide)).trans ((hr38 .x9 (by decide)).trans ((hr37 .x9 (by decide)).trans ((hr36 .x9 (by decide)).trans
                ((hr35 .x9 (by decide)).trans ((hr34 .x9 (by decide)).trans ((hr33 .x9 (by decide)).trans hregs32_dual.hx9))))))))))
    hx18 := (hr43 .x18 (by decide)).trans ((hr42 .x18 (by decide)).trans ((hr41 .x18 (by decide)).trans ((hr40 .x18 (by decide)).trans
              ((hr39 .x18 (by decide)).trans ((hr38 .x18 (by decide)).trans ((hr37 .x18 (by decide)).trans ((hr36 .x18 (by decide)).trans
                ((hr35 .x18 (by decide)).trans ((hr34 .x18 (by decide)).trans ((hr33 .x18 (by decide)).trans hregs32_dual.hx18))))))))))
    hx19 := (hr43 .x19 (by decide)).trans ((hr42 .x19 (by decide)).trans ((hr41 .x19 (by decide)).trans ((hr40 .x19 (by decide)).trans
              ((hr39 .x19 (by decide)).trans ((hr38 .x19 (by decide)).trans ((hr37 .x19 (by decide)).trans ((hr36 .x19 (by decide)).trans
                (by rw [hx19_35, rdW_of_mem_eq (hm34.trans hm33), hst32.hptrs.hs3]))))))))
    hx20 := (hr43 .x20 (by decide)).trans ((hr42 .x20 (by decide)).trans ((hr41 .x20 (by decide)).trans ((hr40 .x20 (by decide)).trans
              ((hr39 .x20 (by decide)).trans ((hr38 .x20 (by decide)).trans ((hr37 .x20 (by decide)).trans
                (by rw [hx20_36, rdW_of_mem_eq (hm35.trans (hm34.trans hm33)), hst32.hptrs.hs4])))))))
    hx21 := (hr43 .x21 (by decide)).trans ((hr42 .x21 (by decide)).trans ((hr41 .x21 (by decide)).trans ((hr40 .x21 (by decide)).trans
              ((hr39 .x21 (by decide)).trans ((hr38 .x21 (by decide)).trans
                (by rw [hx21_37, rdW_of_mem_eq (hm36.trans (hm35.trans (hm34.trans hm33))), hst32.hptrs.hs5]))))))
    hx22 := (hr43 .x22 (by decide)).trans ((hr42 .x22 (by decide)).trans ((hr41 .x22 (by decide)).trans ((hr40 .x22 (by decide)).trans
              ((hr39 .x22 (by decide)).trans
                (by rw [hx22_38, rdW_of_mem_eq (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33)))), hst32.hptrs.hs6])))))
    hx23 := (hr43 .x23 (by decide)).trans ((hr42 .x23 (by decide)).trans ((hr41 .x23 (by decide)).trans ((hr40 .x23 (by decide)).trans
              (by rw [hx23_39, rdW_of_mem_eq (hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33))))), hst32.hptrs.hs7]))))
    hx24 := (hr43 .x24 (by decide)).trans ((hr42 .x24 (by decide)).trans ((hr41 .x24 (by decide)).trans
              (by rw [hx24_40, rdW_of_mem_eq (hm39.trans (hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33)))))), hst32.hptrs.hs8])))
    hx25 := (hr43 .x25 (by decide)).trans ((hr42 .x25 (by decide)).trans
              (by rw [hx25_41, rdW_of_mem_eq (hm40.trans (hm39.trans (hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33))))))), hst32.hptrs.hs9]))
    hx26 := (hr43 .x26 (by decide)).trans
              (by rw [hx26_42, rdW_of_mem_eq (hm41.trans (hm40.trans (hm39.trans (hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33)))))))), hst32.hptrs.hs10])
    hx27 := by rw [hx27_43, rdW_of_mem_eq (hm42.trans (hm41.trans (hm40.trans (hm39.trans (hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33))))))))), hst32.hptrs.hs11]
  }
  have rc1 := (((((((((r33.thenDo (GuardedRunsLe.of_exact r34)).thenDo
    (GuardedRunsLe.of_exact r35)).thenDo (GuardedRunsLe.of_exact r36)).thenDo (GuardedRunsLe.of_exact r37)).thenDo
    (GuardedRunsLe.of_exact r38)).thenDo (GuardedRunsLe.of_exact r39)).thenDo (GuardedRunsLe.of_exact r40)).thenDo
    (GuardedRunsLe.of_exact r41)).thenDo (GuardedRunsLe.of_exact r42)).thenDo (GuardedRunsLe.of_exact r43)
  exact ⟨s43, rc1.mono (by decide) (by decide), hpc43, hm43_32, hregs43,
    (hr43 .x5 (by decide)).trans ((hr42 .x5 (by decide)).trans ((hr41 .x5 (by decide)).trans ((hr40 .x5 (by decide)).trans
      ((hr39 .x5 (by decide)).trans ((hr38 .x5 (by decide)).trans ((hr37 .x5 (by decide)).trans ((hr36 .x5 (by decide)).trans
        ((hr35 .x5 (by decide)).trans ((hr34 .x5 (by decide)).trans hx5_33)))))))))⟩

/-- Dual helper 3 (`3036..3065`): computes `bi_cmp_s(1000 * dualBestRem, kap * dualD[0])`. -/
private theorem run_dstep_dual_cmp {regions : MemoryRegions} {k inL outL a stop sp kap : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {frs : Fin 5 → SDBoundaries} {dbrVal dd0Val : Int} {s43 : State}
    (hq_le : a ≤ stop) (hstop_lt63 : stop < 2 ^ 63)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 60)
    (hdbr_nn : 0 ≤ dbrVal) (hdbr_fit : 1000 * dbrVal < (2 : Int) ^ (64 * FP_L_W - 1))
    (hdd0_nn : 0 ≤ dd0Val) (hdd0_fit : (kap : Int) * dd0Val < (2 : Int) ^ (64 * FP_L_W - 1))
    (hpc43 : s43.pc = BitVec.ofNat 64 (4096 + 4 * 3036))
    (hregs43 : FPRegs dlay.toFPLayout s43)
    (hstk43 : HasSDStack dlay sp frs s43)
    (hkap : SDThresh dlay sp (stop - a) kap s43)
    (hx5_43 : s43.getReg .x5 = BitVec.ofNat 64 dlay.db)
    (hpdeb : rdW s43 (dlay.db + 96) = BitVec.ofNat 64 dlay.dualEb)
    (hpdd : rdW s43 (dlay.db + 80) = BitVec.ofNat 64 dlay.dualDBase)
    (hpbr : rdW s43 (dlay.dualEb + 104) = BitVec.ofNat 64 dlay.dualEnumLayout.bestRemAddr)
    (ha_w : rdW s43 (dlay.db + 216) = BitVec.ofNat 64 a)
    (hstop_w : rdW s43 (dlay.db + 224) = BitVec.ofNat 64 stop)
    (hdbr_val : getS s43 dlay.dualEnumLayout.bestRemAddr FP_L_W = dbrVal)
    (hdd0_val : getS s43 (dlay.dualDAddr 0) FP_L_W = dd0Val) :
    ∃ s62 : State,
      GuardedRunsLe regions s43 s62 (69 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (69 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) ∧
      s62.pc = BitVec.ofNat 64 (4096 + 4 * 3066) ∧
      FPRegs dlay.toFPLayout s62 ∧
      MemExcept s43 s62 (fun addr => InRange addr (dlay.slot 16) (dlay.slot 20)) ∧
      s62.getReg .x10 = (if 1000 * dbrVal < (kap : Int) * dd0Val then BitVec.ofInt 64 (-1)
        else if (kap : Int) * dd0Val < 1000 * dbrVal then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb10r := dlay.dbHdr_ok.toRead.word (show 10 < 62 by decide)
  have hdb12r := dlay.dbHdr_ok.toRead.word (show 12 < 62 by decide)
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 62 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 62 by decide)
  have hsl16_ok : BufOk regions (dlay.slot 16) FP_L_W true := by simpa using dlay.slot_ok (idx := 16) (w := 1) (by decide)
  have hsl18_ok : BufOk regions (dlay.slot 18) FP_L_W true := by simpa using dlay.slot_ok (idx := 18) (w := 1) (by decide)
  have hdeb13 := dlay.dualEnumLayout.ehdr_ok.toRead.word (show 13 < 16 by decide)
  rw [dlay.dualEnumLayout_eb] at hdeb13
  obtain ⟨s44, r44, hpc44, hm44, hx6_44, hr44⟩ := step_ld_ex (idx := 3036) (addr := dlay.db + 96) (by decide) hpc43 dec_3036
    (by rw [hx5_43, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hdb12r.1 hdb12r.2.1 hdb12r.2.2 (by decide)
  obtain ⟨s45, r45, hpc45, hm45, hx11_45, hr45⟩ := step_ld_ex (idx := 3037) (addr := dlay.dualEb + 104) (by decide) hpc44 dec_3037
    (by rw [hx6_44, hpdeb, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    hdeb13.1 hdeb13.2.1 hdeb13.2.2 (by decide)
  have hregs45 : FPRegs dlay.toFPLayout s45 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x6 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr45 r hne.2).trans (hr44 r hne.1)) hregs43
  obtain ⟨s46, r46, hpc46, hm46, hx10_46, hr46⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3038) (slot := 16)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc45 hregs45.hx18 hregs45.hx22 dec_3038 dec_3039 dec_3040
  obtain ⟨s47, r47, hpc47, hm47, hx12_47, hr47⟩ := step_li_nat_ex (idx := 3041) (rd := .x12) (rd_nat := 1000)
    (by decide) hpc46 dec_3041 (by decide) (by decide) (by decide)
  obtain ⟨s48, r48, hpc48, hm48, hx13_48, hr48⟩ := step_mv_bv_ex (idx := 3042) (by decide) hpc47 dec_3042
    ((hr47 .x9 (by decide)).trans ((hr46 .x9 (by decide)).trans hregs45.hx9)) (by decide)
  obtain ⟨s49, r49, hpc49, hm49, hx1_49, hr49⟩ := step_jal_ex (idx := 3043) (target := lbl_bi_mul_small) (by decide) hpc48 dec_3043
    (pc_jal_bwd (idx := 3043) (off := 2088008) (target := 757) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm49_43 : s49.mem = s43.mem := hm49.trans (hm48.trans (hm47.trans (hm46.trans (hm45.trans hm44))))
  have hregs49 : FPRegs dlay.toFPLayout s49 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr49 r hne.1).trans ((hr48 r hne.2.2.2).trans ((hr47 r hne.2.2.1).trans (hr46 r hne.2.1)))) hregs45
  have hsl16_lt_dbr : dlay.slot 16 + 8 * FP_L_W ≤ dlay.dualEnumLayout.bestRemAddr := by
    have hbb := bBase_le_db dlay
    have h1 : dlay.slot 16 + 8 * FP_L_W ≤ dlay.bBase := by simp only [FPLayout.slot, FPLayout.bBase]; omega
    have h2 : dlay.db ≤ dlay.dualEnumLayout.bestRemAddr := by
      unfold EnumLayout.bestRemAddr EnumLayout.remBase EnumLayout.nzBase EnumLayout.hiBase
        EnumLayout.bestXBase EnumLayout.xBase
      rw [dlay.dualEnumLayout_eb, dlay.dualEb_eq, dlay.dualSb_eq]; omega
    omega
  obtain ⟨s50, r50, hpc50, hreg50, hmem50, hmul50⟩ := run_bi_mul_small (ret := 3044) (m := BitVec.ofNat 64 1000)
    hsl16_ok dlay.dualEnumLayout.bestRem_ok.toRead (Or.inr (Or.inl hsl16_lt_dbr)) hLW_lt (by decide) hpc49 hx1_49
    ((hr49 .x10 (by decide)).trans ((hr48 .x10 (by decide)).trans ((hr47 .x10 (by decide)).trans hx10_46)))
    ((hr49 .x11 (by decide)).trans ((hr48 .x11 (by decide)).trans ((hr47 .x11 (by decide)).trans ((hr46 .x11 (by decide)).trans
      (by rw [hx11_45, rdW_of_mem_eq hm44, hpbr])))))
    ((hr49 .x12 (by decide)).trans ((hr48 .x12 (by decide)).trans hx12_47))
    ((hr49 .x13 (by decide)).trans hx13_48)
  have hregs50 : FPRegs dlay.toFPLayout s50 := FPRegs.of_leaf hreg50 hregs49
  have hsl16_val : getS s50 (dlay.slot 16) FP_L_W = 1000 * dbrVal := by
    have hsrc : getS s49 dlay.dualEnumLayout.bestRemAddr FP_L_W = dbrVal := by rw [getS_of_mem_eq hm49_43, hdbr_val]
    have h := getS_mul_small_nat hLW_pos (by decide : 1000 < 2 ^ 64) hmul50 (by rw [hsrc]; exact hdbr_nn)
      (by rw [hsrc, Nat.cast_ofNat]; exact hdbr_fit)
    rw [hsrc, Nat.cast_ofNat] at h; exact h
  have hmem_43_50 : MemExcept s43 s50 (fun addr => InRange addr (dlay.slot 16) (dlay.slot 16 + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm49_43 _).trans (MemExcept.of_memOnlyIn_range hmem50)
  obtain ⟨s51, r51, hpc51, hm51, hregs51, hx5_51, hr51⟩ := call_load_db dlay (idx := 3044) (by decide) hpc50 dec_3044
    (pc_jal_bwd (idx := 3044) (off := 2092604) (target := 1907) (by decide) (by decide) (by decide) (by decide)) hregs50
  obtain ⟨s51a, r51a, hpc51a, hm51a, hx7_51a, hr51a⟩ := step_ld_ex (idx := 3045) (addr := dlay.db + 216) (by decide) hpc51 dec_3045
    (by rw [hx5_51, show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
    hdb27r.1 hdb27r.2.1 hdb27r.2.2 (by decide)
  obtain ⟨s51b, r51b, hpc51b, hm51b, hx6_51b, hr51b⟩ := step_ld_ex (idx := 3046) (addr := dlay.db + 224) (by decide) hpc51a dec_3046
    (by rw [hr51a .x5 (by decide), hx5_51, show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
    hdb28r.1 hdb28r.2.1 hdb28r.2.2 (by decide)
  obtain ⟨s51c, r51c, hpc51c, hm51c, hx6_51c, hr51c⟩ := step_sub_nat_ex (idx := 3047) (by decide) hpc51b dec_3047
    (by rw [hx6_51b, rdW_of_mem_eq (hm51a.trans hm51), hmem_43_50 _ (by omega) (not_slot16_ge_bBase dlay (by have := bBase_le_db dlay; omega)), hstop_w])
    (by rw [hr51b .x7 (by decide), hx7_51a, rdW_of_mem_eq hm51, hmem_43_50 _ (by omega) (not_slot16_ge_bBase dlay (by have := bBase_le_db dlay; omega)), ha_w])
    hq_le (by omega) (by decide)
  obtain ⟨s52, r52, hpc52, hm52, hx11_52, hr52⟩ := step_ld_ex (idx := 3048) (addr := dlay.db + 80) (by decide) hpc51c dec_3048
    (by rw [hr51c .x5 (by decide), hr51b .x5 (by decide), hr51a .x5 (by decide), hx5_51, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    hdb10r.1 hdb10r.2.1 hdb10r.2.2 (by decide)
  have hregs52 : FPRegs dlay.toFPLayout s52 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr52 r hne.2.2).trans ((hr51c r hne.1).trans ((hr51b r hne.1).trans (hr51a r hne.2.1)))) hregs51
  obtain ⟨s53, r53, hpc53, hm53, hx10_53, hr53⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3049) (slot := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc52 hregs52.hx18 hregs52.hx22 dec_3049 dec_3050 dec_3051
  have hm53_50 : s53.mem = s50.mem :=
    hm53.trans (hm52.trans (hm51c.trans (hm51b.trans (hm51a.trans hm51))))
  have hstk53 : HasSDStack dlay sp frs s53 :=
    hasSDStack_of_mem_eq (hasSDStack_of_directStepMod hstk43 (hmem_43_50.mono fun _ h =>
      Or.inr (Or.inl (by unfold InRange at h ⊢; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega)))) hm53_50
  have hkap53 : SDThresh dlay sp (stop - a) kap s53 :=
    hkap.of_rdW_eq (by rw [rdW_of_mem_eq hm53_50, hmem_43_50 _ (by omega) (not_slot16_ge_bBase dlay (by have := bBase_le_db dlay; omega))])
  have hx5_53 : s53.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hr53 .x5 (by decide)).trans ((hr52 .x5 (by decide)).trans ((hr51c .x5 (by decide)).trans
      ((hr51b .x5 (by decide)).trans ((hr51a .x5 (by decide)).trans hx5_51))))
  have hx6_53 : s53.getReg .x6 = BitVec.ofNat 64 (stop - a) :=
    (hr53 .x6 (by decide)).trans ((hr52 .x6 (by decide)).trans hx6_51c)
  obtain ⟨s54, r54, hpc54, hm54, hx12_54, hr54⟩ := step_thresh_ex dlay (idx := 3052) (by decide) (by omega) hpc53
    dec_3052 (pc_jal_fwd (idx := 3052) (off := 1884) (target := 3523) (by decide) (by decide))
    dec_3053 dec_3054 dec_3055 hx5_53 hx6_53 hstk53 hkap53
  obtain ⟨s55, r55, hpc55, hm55, hx13_55, hr55⟩ := step_mv_bv_ex (idx := 3056) (by decide) hpc54 dec_3056
    ((hr54 .x9 (by decide) (by decide) (by decide) (by decide)).trans ((hr53 .x9 (by decide)).trans hregs52.hx9)) (by decide)
  obtain ⟨s56, r56, hpc56, hm56, hx1_56, hr56⟩ := step_jal_ex (idx := 3057) (target := lbl_bi_mul_small) (by decide) hpc55 dec_3057
    (pc_jal_bwd (idx := 3057) (off := 2087952) (target := 757) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm56_50 : s56.mem = s50.mem := hm56.trans (hm55.trans (hm54.trans hm53_50))
  have hregs56 : FPRegs dlay.toFPLayout s56 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr56 r hne.1).trans ((hr55 r hne.2.2.2.2.2).trans ((hr54 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.2.1).trans (hr53 r hne.2.2.2.1)))) hregs52
  have hsl18_lt_dd0 : dlay.slot 18 + 8 * FP_L_W ≤ dlay.dualDAddr 0 := by
    have he := dlay.enumEnd_eq
    simp only [FPSlideDualLayout.dualDAddr, FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase,
      FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase,
      FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
      FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s57, r57, hpc57, hreg57, hmem57, hmul57⟩ := run_bi_mul_small (ret := 3058) (m := BitVec.ofNat 64 kap)
    hsl18_ok (dlay.dualDAddr_ok (by decide : 0 < FP_MAX_Q)).toRead (Or.inr (Or.inl hsl18_lt_dd0)) hLW_lt (by decide) hpc56 hx1_56
    ((hr56 .x10 (by decide)).trans ((hr55 .x10 (by decide)).trans ((hr54 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10_53)))
    ((hr56 .x11 (by decide)).trans ((hr55 .x11 (by decide)).trans ((hr54 .x11 (by decide) (by decide) (by decide) (by decide)).trans ((hr53 .x11 (by decide)).trans
      (by rw [hx11_52, rdW_of_mem_eq (hm51c.trans (hm51b.trans (hm51a.trans hm51))), hmem_43_50 _ (by omega) (not_slot16_ge_bBase dlay (by have := bBase_le_db dlay; omega)), hpdd]; simp [FPSlideDualLayout.dualDAddr])))))
    ((hr56 .x12 (by decide)).trans ((hr55 .x12 (by decide)).trans hx12_54))
    ((hr56 .x13 (by decide)).trans hx13_55)
  have hregs57 : FPRegs dlay.toFPLayout s57 := FPRegs.of_leaf hreg57 hregs56
  have hmem_50_57 : MemExcept s50 s57 (fun addr => InRange addr (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm56_50 _).trans (MemExcept.of_memOnlyIn_range hmem57)
  have hdd0_56 : getS s56 (dlay.dualDAddr 0) FP_L_W = dd0Val := by
    rw [getS_of_mem_eq hm56_50]
    exact (getS_congr fun l hl => hmem_43_50 _ (by have := (dlay.dualDAddr_ok (by decide : 0 < FP_MAX_Q)).lt_pow64; omega)
      (not_slot16_ge_bBase dlay (by
        have hbb := bBase_le_db dlay
        simp only [FPSlideDualLayout.dualDAddr, FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase,
          FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase]; omega))).trans hdd0_val
  have hkap_lt64 : kap < 2 ^ 64 := by rcases hkap.cases with rfl | rfl <;> decide
  have hsl18_val : getS s57 (dlay.slot 18) FP_L_W = (kap : Int) * dd0Val := by
    have h := getS_mul_small_nat hLW_pos hkap_lt64 hmul57 (by rw [hdd0_56]; exact hdd0_nn)
      (by rw [hdd0_56]; exact hdd0_fit)
    rw [hdd0_56] at h; exact h
  have hsl16_57 : getS s57 (dlay.slot 16) FP_L_W = 1000 * dbrVal := by
    rw [← hsl16_val]
    exact getS_congr fun l hl => hmem_50_57 _ (by have := hsl16_ok.lt_pow64; omega) (by unfold InRange; simp [FPLayout.slot]; omega)
  obtain ⟨s58, r58, hpc58, hm58, hx10_58, hr58⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3058) (slot := 16)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc57 hregs57.hx18 hregs57.hx22 dec_3058 dec_3059 dec_3060
  obtain ⟨s59, r59, hpc59, hm59, hx11_59, hr59⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3061) (slot := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc58
    ((hr58 .x18 (by decide)).trans hregs57.hx18) ((hr58 .x22 (by decide)).trans hregs57.hx22) dec_3061 dec_3062 dec_3063
  obtain ⟨s60, r60, hpc60, hm60, hx12_60, hr60⟩ := step_mv_bv_ex (idx := 3064) (by decide) hpc59 dec_3064
    ((hr59 .x9 (by decide)).trans ((hr58 .x9 (by decide)).trans hregs57.hx9)) (by decide)
  obtain ⟨s61, r61, hpc61, hm61, hx1_61, hr61⟩ := step_jal_ex (idx := 3065) (target := lbl_bi_cmp_s) (by decide) hpc60 dec_3065
    (pc_jal_bwd (idx := 3065) (off := 2085616) (target := 181) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm61_57 : s61.mem = s57.mem := hm61.trans (hm60.trans (hm59.trans hm58))
  have hregs61 : FPRegs dlay.toFPLayout s61 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr61 r hne.1).trans ((hr60 r hne.2.2.2).trans ((hr59 r hne.2.2.1).trans (hr58 r hne.2.1)))) hregs57
  obtain ⟨s62, r62, hpc62, hm62, hreg62, hx10_62⟩ := run_bi_cmp_s (ret := 3066)
    hsl16_ok.toRead hsl18_ok.toRead hLW_pos hLW_lt (by decide) hpc61 hx1_61
    ((hr61 .x10 (by decide)).trans ((hr60 .x10 (by decide)).trans ((hr59 .x10 (by decide)).trans hx10_58)))
    ((hr61 .x11 (by decide)).trans ((hr60 .x11 (by decide)).trans hx11_59))
    ((hr61 .x12 (by decide)).trans hx12_60)
  have hregs62 : FPRegs dlay.toFPLayout s62 := FPRegs.of_sregs (fun r hr =>
    hreg62 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs61
  rw [getS_of_mem_eq hm61_57, getS_of_mem_eq hm61_57, hsl16_57, hsl18_val] at hx10_62
  have hmem_43_62 : MemExcept s43 s62 (fun addr => InRange addr (dlay.slot 16) (dlay.slot 20)) :=
    ((hmem_43_50.mono fun _ h => by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega).trans
      (hmem_50_57.mono fun _ h => by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega)).trans
      (MemExcept.of_mem_eq (hm62.trans hm61_57) _)
  have rc2 := (((((((GuardedRunsLe.of_exact r44).thenDo (GuardedRunsLe.of_exact r45)).thenDo r46).thenDo
    (GuardedRunsLe.of_exact r47)).thenDo (GuardedRunsLe.of_exact r48)).thenDo (GuardedRunsLe.of_exact r49)).thenDo r50)
  have rd1 := (((((((((r51.thenDo (GuardedRunsLe.of_exact r51a)).thenDo (GuardedRunsLe.of_exact r51b)).thenDo
    (GuardedRunsLe.of_exact r51c)).thenDo (GuardedRunsLe.of_exact r52)).thenDo r53).thenDo r54).thenDo
    (GuardedRunsLe.of_exact r55)).thenDo (GuardedRunsLe.of_exact r56)).thenDo r57)
  have rd2 := ((((r58.thenDo r59).thenDo (GuardedRunsLe.of_exact r60)).thenDo (GuardedRunsLe.of_exact r61)).thenDo r62)
  exact ⟨s62, (rc2.thenDo (rd1.thenDo rd2)).mono (by omega) (by omega), hpc62, hregs62, hmem_43_62, hx10_62⟩

private theorem fwdSub_congr (L : Nat → Nat → ℝ) (u₁ u₂ : Nat → ℝ) (s : Nat)
    (h : ∀ r ≤ s, u₁ r = u₂ r) : fwdSub L u₁ s = fwdSub L u₂ s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    unfold fwdSub
    rw [h s le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.1 < s := Finset.mem_range.mp j.2
    rw [ih j.1 hj (fun r hr => h r (by omega))]

/-- Dual branch (`mode = 1`) of `fp_direct_step` (`2947..2952 -> 3000..3084`). -/
private theorem run_fp_direct_step_dual {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (R_snap R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a stop ret sp sp_chk lo hi nodeCap kap : Nat} {Cg Sg : ℚ} {frs : Fin 5 → SDBoundaries} {s : State}
    (hlo_def : (sp = 0 → lo = 0) ∧ (0 < sp → lo = (frs 0).base))
    (hhi_def : (sp = 0 → hi = k) ∧ (0 < sp → hi = (frs 0).stop))
    (hlo_a : lo ≤ a) (hq2 : 2 ≤ stop - a) (hqK : stop - a ≤ FP_MAX_Q) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hret : 4096 + 4 * ret < 2 ^ 64) (hsp_le : sp_chk ≤ sp)
    (hdisj : StackDisjoint 1 a stop sp_chk frs)
    (hsnap : F0Snap R_snap R sp lo hi Cg p.alpha)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha)
    (hgsR : ∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0)
    (hrowsR : ∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2)
    (hch : ChernoffProfileProvider (stop - a) nodeCap (fun j => gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j))))
    (hgs_lo : ∀ j < stop - a, gsLoBound (stop - a) ≤ gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j)))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_direct_step))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 1)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 a)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hkap : SDThresh dlay sp (stop - a) kap s)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU_mem : ∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (passed : Bool) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap)
        (cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay sp frs sf ∧
      MemExcept s sf (DirectStepMod dlay) ∧
      rdW sf (dlay.db + 208) = BitVec.ofNat 64 1 ∧
      rdW sf (dlay.db + 216) = BitVec.ofNat 64 a ∧
      rdW sf (dlay.db + 224) = BitVec.ofNat 64 stop ∧
      SameRowLat Rf B0 ∧
      FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
      F0Snap R_snap Rf sp lo hi Cg p.alpha ∧
      PrefixSpanEqB R Rf lo (by omega) ∧
      PrefixSpanEqB R Rf hi hhi_k ∧
      (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
      (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay (kap + 1) 1000 sp_chk frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ a ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ a ∨ stop ≤ m ∨ m = stop - 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (passed = false → Rf = R ∧ DualCleanFP (10 * kap - 1) 10000 R a stop) ∧
      (passed = true → (1000 : Int) * bD (gramMat Rf) (stop - 1) < ((kap + 1 : Nat) : Int) * bD (gramMat R) (stop - 1)) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hdb_lt := dlay.db_lt_pow64
  have hstop : stop ≤ k := le_trans hstop_hi hhi_k
  have hdetR := hinv.hdet
  have hchain_k := f0Snap_chain_k ⟨hhi_def.1, fun _ => trivial⟩ (by omega) hhi_k hsnap hinv
  have hD_err := hA.hD_err R MU D lo hi Cg hCg_le hlat hinv hchain_k
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 62 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 62 by decide)
  obtain ⟨s5, hr_pre5, hpc5, hregs5, hmem_s_5, hst5, hstk5, hra_5, hmode_5, ha_5, hstop_5, hx10_5, hx11_5, hx12_5, hB5, hD5, hMU5⟩ :=
    run_dstep_prologue dlay R MU D hret hhi_k hpc hra hx10 hx11 hx12 hregs hst hstk hB_mem hD_mem hMU_mem
  have hmem_s_5_ds : MemExcept s s5 (DirectStepMod dlay) :=
    hmem_s_5.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bne_ex (idx := 2952) (target := lbl_dstep_dual) (by decide) hpc5 dec_2952
    (Or.inl ⟨by rw [hx10_5, getReg_x0]; decide, pc_branch_fwd (idx := 2952) (off := 192) (target := 3000) (by decide) (by decide)⟩)
  obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_addi_nat_ex (idx := 3000) (off := 0) (by decide) hpc6 dec_3000
    ((hr6 .x11).trans hx11_5) (by decide) rfl (by decide)
  rw [Nat.add_zero] at hx10_7
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_sub_nat_ex (idx := 3001) (by decide) hpc7 dec_3001
    ((hr7 .x12 (by decide)).trans ((hr6 .x12).trans hx12_5))
    ((hr7 .x11 (by decide)).trans ((hr6 .x11).trans hx11_5)) (by omega) (by omega) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (idx := 3002) (target := lbl_fp_dual_setup_q) (by decide) hpc8 dec_3002
    (pc_jal_bwd (idx := 3002) (off := 2095796) (target := 2663) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm9_5 : s9.mem = s5.mem := hm9.trans (hm8.trans (hm7.trans hm6))
  have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr9 r hne.1).trans ((hr8 r hne.2.2).trans ((hr7 r hne.2.1).trans (hr6 r)))) hregs5
  -- Call `fp_dual_setup_q` (2663..2852 -> ret 3003)
  have hds_all := hA.hdual_setup R MU D lo hi a (stop - a) Cg hCg_le hlo_a (by omega) hhi_k hq2 hqK hlat hinv hchain_k hgs_lo
  obtain ⟨s10, r10, hpc10, hregs10, hmem10, hdmu10, hdd10⟩ :=
    run_fp_dual_setup_q dlay MU D (a := a) (q := stop - a) (ret := 3003) (by omega) hds_all.1 (by decide)
      hpc9 hx1_9
      ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7))
      ((hr9 .x11 (by decide)).trans hx11_8)
      hregs9 (sdStatic_of_mem_eq hst5 hm9_5).hptrs
      (fun i j hi hij => by rw [getS_of_mem_eq hm9_5]; exact hMU5 (a + i) (a + j) (by omega) (by omega))
      (fun j hj => by rw [getS_of_mem_eq hm9_5]; exact hD5 (a + j) (by omega))
  have hmem_5_10 : MemExcept s5 s10 (DualSetupMod dlay) := (MemExcept.of_mem_eq hm9_5 _).trans hmem10
  have hmem_s_10 : MemExcept s s10 (DirectStepMod dlay) :=
    hmem_s_5_ds.trans (hmem_5_10.mono fun _ => dualSetupMod_to_directStepMod dlay)
  have hst10 : SDStatic dlay s10 := sdStatic_of_loopMod hst (hmem_s_10.mono fun _ => directStepMod_to_sdLoopMod dlay)
  -- 3003..3023: switch to `dualEnumLayout`
  obtain ⟨s31, r_sw, hpc31, hm31_10, hregs31_dual, hx1_31, hx10_31, hx11_31⟩ :=
    run_dstep_dual_switch_regs dlay hq2 hstop hpc10 hregs10 hst10
      ((hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay (by omega) (by omega))).trans ha_5)
      ((hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay (by omega) (by omega))).trans hstop_5)
  -- Transport dual ChernoffProfile and LLL2 bounds to local `FP192` `(muLoc, dLocClamp)`
  have hdD_pos := hds_all.2.1
  have hdMU_bnd := hds_all.2.2.1
  have hsuf_loc := hds_all.2.2.2.1
  have hsuf_glob := hds_all.2.2.2.2.1
  have hdD0_eq : fpDualDQ (stop - a) D a 0 = (2 : Int) ^ FP_P := by
    unfold fpDualDQ; rw [Nat.sub_zero]
    exact Int.mul_ediv_cancel_left ((2 : Int) ^ FP_P) (hD_err (a + (stop - a - 1)) (by omega)).1.ne'
  have hdD0_ge256 : (2 : Int) ^ 256 ≤ fpDualDQ (stop - a) D a 0 := by
    rw [hdD0_eq]; exact pow_le_pow_right₀ (by decide) (by decide)
  have hdD0_lt_max : fpDualDQ (stop - a) D a 0 < (2 : Int) ^ (64 * (FP_L_W - 1)) := by
    rw [hdD0_eq]; exact pow_lt_pow_right₀ (by decide) (by decide)
  have hpertD : ∀ j < stop - a,
      (999999 / 1000000 : ℝ) * (gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j))) ≤
      (fpDualDQ (stop - a) D a j : ℝ) / (fpDualDQ (stop - a) D a 0 : ℝ) := fun j hj => by
    have hDlast := hD_err (a + (stop - a - 1)) (by omega)
    have hDj := hD_err (a + (stop - a - 1 - j)) (by omega)
    have hlo_j := (gsLoBound_ge_227 (stop - a)).trans (hgs_lo j hj)
    rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)] at hlo_j ⊢
    rw [hdD0_eq]; unfold fpDualDQ
    have hSI_big : (1000000000000 : ℝ) ≤ (((2 : Int) ^ FP_P : Int) : ℝ) := by
      push_cast
      exact (by norm_num : (1000000000000 : ℝ) ≤ (2 : ℝ) ^ 40).trans
        (pow_le_pow_right₀ (by norm_num) (by decide : 40 ≤ FP_P))
    have hcast : (((2 : Int) ^ FP_P : Int) : ℝ) = (2 : ℝ) ^ FP_P := by push_cast; rfl
    exact pertD_of_D_err (SI := (2 : Int) ^ FP_P) hSI_big
      (by exact_mod_cast (bStar_props R hdetR (a + (stop - a - 1)) (by omega)).2.1)
      (by exact_mod_cast (bStar_props R hdetR (a + (stop - a - 1 - j)) (by omega)).2.1)
      hDj.1 hlo_j (by rw [hcast]; exact hDlast.2.2.1) (by rw [hcast]; exact hDj.2.2.2)
  have hpertD_ub : ∀ j < stop - a,
      (fpDualDQ (stop - a) D a j : ℝ) / (fpDualDQ (stop - a) D a 0 : ℝ) ≤
      (1000001 / 1000000 : ℝ) * (gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j))) := fun j hj => by
    have hDlast := hD_err (a + (stop - a - 1)) (by omega)
    have hDj := hD_err (a + (stop - a - 1 - j)) (by omega)
    rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega), hdD0_eq]; unfold fpDualDQ
    have hcast : (((2 : Int) ^ FP_P : Int) : ℝ) = (2 : ℝ) ^ FP_P := by push_cast; rfl
    exact pertD_ub_of_D_err (SI := (2 : Int) ^ FP_P) (by positivity)
      (by exact_mod_cast (bStar_props R hdetR (a + (stop - a - 1)) (by omega)).2.1)
      (by exact_mod_cast (bStar_props R hdetR (a + (stop - a - 1 - j)) (by omega)).2.1)
      hDj.1 (by rw [hcast]; exact hDlast.2.2.2) (by rw [hcast]; exact hDj.2.2.1)
  have hdD0_ge10k : (10000 : Int) ≤ fpDualDQ (stop - a) D a 0 := by
    rw [hdD0_eq]
    exact (by decide : (10000 : Int) ≤ 2 ^ 14).trans (pow_le_pow_right₀ (by decide) (by decide : 14 ≤ FP_P))
  have hdD0_pos : (0 : ℝ) < (fpDualDQ (stop - a) D a 0 : ℝ) := by
    have : (0 : Int) < fpDualDQ (stop - a) D a 0 := lt_of_lt_of_le (by decide) hdD0_ge10k
    exact_mod_cast this
  have hD_lo_D : ∀ j < stop - a, (fpDualDQ (stop - a) D a 0 : ℝ) ≤ 14885 * (fpDualDQ (stop - a) D a j : ℝ) := fun j hj => by
    have h1 := hpertD j hj
    have h2 := hgs_lo j hj; unfold gsLoBound at h2
    have h3 : (1 / 14885 : ℝ) ≤ (fpDualDQ (stop - a) D a j : ℝ) / (fpDualDQ (stop - a) D a 0 : ℝ) := by
      linarith only [h1, h2, show (1 : ℝ) / 122 ^ 2 = 1 / 14884 by norm_num]
    have h4 := (le_div_iff₀ hdD0_pos).mp h3
    linarith only [h4]
  have hlll2_dglob := dual_enum_lll2_glob hlo_a hstop_hi hinv hdD0_pos hpertD hpertD_ub
  have hD_lll_D : ∀ j, j + 1 < stop - a → (fpDualDQ (stop - a) D a j : ℝ) ≤ (144 / 100 : ℝ) * (fpDualDQ (stop - a) D a (j + 1) : ℝ) := fun j hj => by
    have h1 := hlll2_dglob.2.2 j hj
    have hpos : (0 : ℝ) ≤ (fpDualDQ (stop - a) D a (j + 1) : ℝ) := by exact_mod_cast (hdD_pos (j + 1) hj).le
    linarith
  have hloc_cond_D : ∀ sh_D : Nat, sh_D ≤ 89 → (sh_D = 0 ∨ (2 : Int) ^ 192 ≤ dLoc sh_D (fpDualDQ (stop - a) D a) 0 0) →
      dLoc sh_D (fpDualDQ (stop - a) D a) 0 0 < (2 : Int) ^ 256 →
      FPEnum128ArithOk (muLoc 46 (fpDualMUQ (stop - a) MU a) 0) (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) 0 (stop - a - 0) ∧
      FPEnum128LLL2Ok (muLoc 46 (fpDualMUQ (stop - a) MU a) 0) (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) 0 (stop - a - 0) ∧
      (∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 0) →
        (∀ m, 2 ≤ m → m ≤ stop - a - 0 →
          (R0 : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
            (∏ j ∈ Finset.range m, (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 j : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) →
        (R0 = fpRem0 (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 0) ∨
          ∃ m0, 2 ≤ m0 ∧ m0 ≤ stop - a - 0 ∧
            (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
        ∃ (R_ref : ℝ) (ch : RMChernoffProfile (stop - a - 0) (fun j => (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 j : ℝ) / R_ref)),
          0 < R_ref ∧ ch.nodeUB ≤ fpNodeUB nodeCap ∧ ch.c ≤ 55 ∧ ch.fZ 0 ≤ 3 ∧
          fpPadRem FP_ENUM_P (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) 0 (stop - a - 0) R0 ≤ (1002 / 1000 : ℝ) * R_ref) ∧
      (∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 0) →
        (R0 = fpRem0 (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 0) ∨
          ∃ m0, 2 ≤ m0 ∧ m0 ≤ stop - a - 0 ∧
            (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
        ∃ y0 : Nat → Int, (∃ t < stop - a - 0, y0 t ≠ 0) ∧
          fpRho FP_ENUM_P (muLoc 46 (fpDualMUQ (stop - a) MU a) 0) (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) 0 (stop - a - 0) y0 < R0) := by
    intro sh_D _ hdiv_lb hdiv_ub
    simp only [Nat.sub_zero]
    obtain ⟨_, hlb0, _⟩ := dLocClamp_zero_bounds hdD0_ge256 hdiv_lb hdiv_ub
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mkLocalArithOk hq2 hqK (fun j hj => by simpa only [Nat.zero_add] using hdD_pos j hj)
        (fun j hj => by simpa only [Nat.zero_add] using hD_lo_D j hj) hlb0 hdiv_ub
        (dual_local_tail_ok hqK hdD_pos hD_lo_D hdMU_bnd hsuf_loc hlb0 hdiv_ub)
    · exact mkLocalLLL2Ok (hdD_pos 0 (by omega)) hlb0 (fun j hj => by simpa only [Nat.zero_add] using hD_lo_D j hj)
        (fun j hj => by simpa only [Nat.zero_add] using hlll2_dglob.1 j hj)
        (fun j hj => by simpa only [Nat.zero_add] using hlll2_dglob.2.1 j hj)
        (fun j hj => by simpa only [Nat.zero_add] using hlll2_dglob.2.2 j hj)
    · exact build_enum_hch_loc hq2 hqK
        (by rw [Nat.sub_zero, div_self (gsSqR_pos R hdetR (by omega)).ne'])
        (fun j hj => div_pos (gsSqR_pos R hdetR (by omega)) (gsSqR_pos R hdetR (by omega)))
        (fun j hj => by simpa only [Nat.zero_add] using hdD_pos j hj)
        (fun j hj => by simpa only [Nat.zero_add] using hD_lo_D j hj)
        (fun j hj => by simpa only [Nat.zero_add] using hD_lll_D j hj)
        hlb0 hdiv_ub (fun j hj => by rw [Nat.zero_add]; exact hpertD j hj)
        (fun j hj => by rw [Nat.zero_add]; exact hpertD_ub j hj) hch
    · exact dual_enum_hex_lt_loc hdetR (a := a) (q := stop - a) (by omega) hq2 hqK hdD0_eq
        hdD_pos hD_lo_D hD_lll_D hsuf_glob hlb0 hdiv_ub
        (fun j hj => by have h1 := hpertD j hj; rw [hdD0_eq] at h1; simpa only [Int.cast_pow, Int.cast_ofNat] using h1)
        hds_all.2.2.2.2.2.2.2.2
  -- Call `fp_enum_wrap_loc_dual` on `dlay.dualEnumLayout` (`0 .. stop - a`, ret = 3024) via Sharp Reverse Minkowski (`ExactD2`)
  obtain ⟨s32, sh_D, bestX, r32, hpc32, hregs32_dual, hmem32, _, hpbx32, hpbr32, _, hdiv_lb32, hdiv_ub32, hbr32, hbx32, hnz32, hmin32⟩ :=
    run_fp_enum_wrap_loc_dual_rm dlay (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a)
      (a := 0) (b := stop - a) (ret := 3024) (nodeUB := fpNodeUB nodeCap) (by omega) hqK (by decide)
      (fun r hr => by rw [Nat.zero_add]; exact (hdD_pos r (by omega)).le)
      (hdD_pos 0 (by omega)) hdD0_lt_max hloc_cond_D
      hpc31 hregs31_dual hx1_31 hx10_31 hx11_31
      (fun j hj => by rw [Nat.zero_add, getS_of_mem_eq hm31_10]; exact hdd10 j (by omega))
      (fun i j hi hij => by rw [Nat.zero_add, Nat.zero_add, getS_of_mem_eq hm31_10]; exact hdmu10 i (by omega) j hij)
  obtain ⟨_, hlb0_32, h0_eq32⟩ := dLocClamp_zero_bounds hdD0_ge256 hdiv_lb32 hdiv_ub32
  have hmem_10_32 : MemExcept s10 s32 (WrapLocMod dlay.dualEnumLayout dlay.locSave) :=
    (MemExcept.of_mem_eq hm31_10 _).trans hmem32
  have hmem_s_32 : MemExcept s s32 (DirectStepMod dlay) :=
    hmem_s_10.trans (hmem_10_32.mono fun _ => dualWrapLocMod_to_directStepMod dlay)
  have hst32 : SDStatic dlay s32 := sdStatic_of_loopMod hst (hmem_s_32.mono fun _ => directStepMod_to_sdLoopMod dlay)
  have hhdr32 : rdW s32 (dlay.db + 200) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW s32 (dlay.db + 208) = BitVec.ofNat 64 1 ∧
      rdW s32 (dlay.db + 216) = BitVec.ofNat 64 a ∧
      rdW s32 (dlay.db + 224) = BitVec.ofNat 64 stop :=
    ⟨(hmem_10_32 _ (by omega) (not_dualWrapLocMod_le_db416 dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay (by omega) (by omega))).trans hra_5),
     (hmem_10_32 _ (by omega) (not_dualWrapLocMod_le_db416 dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay (by omega) (by omega))).trans hmode_5),
     (hmem_10_32 _ (by omega) (not_dualWrapLocMod_le_db416 dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay (by omega) (by omega))).trans ha_5),
     (hmem_10_32 _ (by omega) (not_dualWrapLocMod_le_db416 dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay (by omega) (by omega))).trans hstop_5)⟩
  -- 3024..3035: restore `x5 = db` and `FPRegs dlay.toFPLayout`
  obtain ⟨s43, r_rest, hpc43, hm43_32, hregs43, hx5_43⟩ := run_dstep_dual_restore_regs dlay hpc32 hregs32_dual hst32
  set dbrVal := fpRho FP_ENUM_P (muLoc 46 (fpDualMUQ (stop - a) MU a) 0) (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) 0 (stop - a) bestX * (2 : Int) ^ (64 * sh_D)
  have hd_pos32 : ∀ j < stop - a, 0 < dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 j := fun j hj =>
    lt_of_lt_of_le (by positivity) (dLocClamp_ge_pow176 (hdD_pos 0 (by omega)) hlb0_32 (by simpa only [Nat.zero_add] using hD_lo_D j hj))
  have hdbr_loc_nn : 0 ≤ fpRho FP_ENUM_P (muLoc 46 (fpDualMUQ (stop - a) MU a) 0) (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) 0 (stop - a) bestX :=
    fpRho_nonneg (fun j hj => by simpa only [Nat.zero_add] using hd_pos32 j hj)
  have hdbr_nn : 0 ≤ dbrVal := mul_nonneg hdbr_loc_nn (by positivity)
  have hdbr_loc_le_d0 : fpRho FP_ENUM_P (muLoc 46 (fpDualMUQ (stop - a) MU a) 0) (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) 0 (stop - a) bestX ≤
      dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 0 := by
    have he0 := (fp_e0_in_tree (P := FP_ENUM_P) (MU := muLoc 46 (fpDualMUQ (stop - a) MU a) 0)
      (D := dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) (a := 0) (q := stop - a)
      (by omega) (hd_pos32 0 (by omega))).1
    have hmin_e0 : fpRho FP_ENUM_P (muLoc 46 (fpDualMUQ (stop - a) MU a) 0) (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) 0 (stop - a) bestX ≤
        fpRho FP_ENUM_P (muLoc 46 (fpDualMUQ (stop - a) MU a) 0) (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) 0 (stop - a) (fun t => if t = 0 then 1 else 0) := by
      simpa only [Nat.sub_zero] using hmin32 (fun t => if t = 0 then 1 else 0) ⟨0, by omega, by simp⟩
    exact hmin_e0.trans_eq he0
  have hdbr_le_D0 : dbrVal ≤ fpDualDQ (stop - a) D a 0 := by
    dsimp only [dbrVal]
    have h1 : (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 0) * (2 : Int) ^ (64 * sh_D) ≤ fpDualDQ (stop - a) D a 0 := by
      rw [h0_eq32]; unfold dLoc; rw [Nat.add_zero]
      linarith only [(int_ediv_pow2_bounds (fpDualDQ (stop - a) D a 0) (64 * sh_D)).1]
    exact le_trans (mul_le_mul_of_nonneg_right hdbr_loc_le_d0 (by positivity)) h1
  have hdbr_lt_rem0 : dbrVal < fpRem0 (fpDualDQ (stop - a) D a 0) :=
    lt_of_le_of_lt hdbr_le_D0 (fpRem0_gt (hdD_pos 0 (by omega)))
  have hdbr_diff : |(dbrVal : ℝ) - (fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) bestX : ℝ)| ≤
      (4 / 100000000 : ℝ) * (fpDualDQ (stop - a) D a 0 : ℝ) := by
    have hloc_lt_rem0 : fpRho FP_ENUM_P (muLoc 46 (fpDualMUQ (stop - a) MU a) 0) (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) 0 (stop - a) bestX <
        fpRem0 (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0 0) :=
      lt_of_le_of_lt hdbr_loc_le_d0 (fpRem0_gt (hd_pos32 0 (by omega)))
    simpa only [dbrVal, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
      dual_fpRho_loc_vs_glob_of_loc (by omega) hqK hdD_pos hD_lo_D hD_lll_D hsuf_loc hlb0_32 hdiv_ub32 hloc_lt_rem0
  have hdglob_lt_rem0 : fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) bestX <
      fpRem0 (fpDualDQ (stop - a) D a 0) := by
    have h1 := (abs_le.mp hdbr_diff).1
    have h2 : (dbrVal : ℝ) ≤ (fpDualDQ (stop - a) D a 0 : ℝ) := by exact_mod_cast hdbr_le_D0
    have h3 : (10005 / 10000 : ℝ) * (fpDualDQ (stop - a) D a 0 : ℝ) < (fpRem0 (fpDualDQ (stop - a) D a 0) : ℝ) := by
      unfold fpRem0
      have hm := Int.mul_ediv_add_emod (1001 * fpDualDQ (stop - a) D a 0) 1000
      have hlt_m := Int.emod_lt_of_pos (1001 * fpDualDQ (stop - a) D a 0) (by decide : (0 : Int) < 1000)
      have hI : 1001 * fpDualDQ (stop - a) D a 0 < 1000 * ((1001 * fpDualDQ (stop - a) D a 0) / 1000 + 1) := by linarith
      have hR : (1001 : ℝ) * (fpDualDQ (stop - a) D a 0 : ℝ) < 1000 * ((((1001 * fpDualDQ (stop - a) D a 0) / 1000 + 1 : Int) : ℝ)) := by exact_mod_cast hI
      linarith
    have hR : (fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) bestX : ℝ) < (fpRem0 (fpDualDQ (stop - a) D a 0) : ℝ) := by linarith
    exact Int.cast_lt.mp hR
  have hdd0_43 : getS s43 (dlay.dualDAddr 0) FP_L_W = fpDualDQ (stop - a) D a 0 := by
    rw [getS_of_mem_eq hm43_32]
    exact (getS_congr fun l hl => hmem_10_32 _ (by have := (dlay.dualDAddr_ok (by decide : 0 < FP_MAX_Q)).lt_pow64; omega)
      (not_dualWrapLocMod_dualD0 dlay hl)).trans (hdd10 0 (by omega))
  -- 3036..3065: compare `1000 * dualBestRem` vs `kap * dualD[0]`
  have hkap_le1000 : (kap : Int) ≤ 1000 := by rcases hkap.cases with rfl | rfl <;> decide
  have hstk43 : HasSDStack dlay sp frs s43 := hasSDStack_of_mem_eq (hasSDStack_of_directStepMod hstk hmem_s_32) hm43_32
  have hkap43 : SDThresh dlay sp (stop - a) kap s43 :=
    hkap.of_rdW_eq (by rw [rdW_of_mem_eq hm43_32, hmem_s_32 _ (by omega) (not_directStepMod_db288 dlay)])
  obtain ⟨s62, r_dcmp, hpc62, hregs62, hmem_43_62, hx10_62⟩ := run_dstep_dual_cmp dlay (by omega) (by omega) hA.hLW_pos hA.hLW_lt
    hdbr_nn
    (lt_trans (mul_lt_mul_of_pos_left hdbr_lt_rem0 (by decide : (0 : Int) < 1000)) hds_all.2.2.2.2.2.1)
    (by rw [hdD0_eq]; exact pow_nonneg (by decide) FP_P)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hkap_le1000 (by rw [hdD0_eq]; exact pow_nonneg (by decide) FP_P)) hds_all.2.2.2.2.2.2.1)
    hpc43 hregs43 hstk43 hkap43 hx5_43
    ((rdW_of_mem_eq hm43_32 _).trans hst32.hptrs.hpdeb)
    ((rdW_of_mem_eq hm43_32 _).trans hst32.hptrs.hpdd)
    ((rdW_of_mem_eq hm43_32 _).trans (by simpa [dlay.dualEnumLayout_eb] using hpbr32))
    ((rdW_of_mem_eq hm43_32 _).trans hhdr32.2.2.1)
    ((rdW_of_mem_eq hm43_32 _).trans hhdr32.2.2.2)
    (by rw [getS_of_mem_eq hm43_32]; simpa only [Nat.sub_zero] using hbr32) hdd0_43
  have hmem_32_62 : MemExcept s32 s62 (fun addr => InRange addr (dlay.slot 16) (dlay.slot 20)) :=
    (MemExcept.of_mem_eq hm43_32 _).trans hmem_43_62
  have hmem_s_62 : MemExcept s s62 (DirectStepMod dlay) :=
    hmem_s_32.trans (hmem_32_62.mono fun _ h => Or.inr (Or.inl (by unfold InRange at h ⊢; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega)))
  have hst62 : SDStatic dlay s62 := sdStatic_of_loopMod hst (hmem_s_62.mono fun _ => directStepMod_to_sdLoopMod dlay)
  have hstk62 : HasSDStack dlay sp frs s62 := hasSDStack_of_directStepMod hstk hmem_s_62
  have hhdr62 : rdW s62 (dlay.db + 200) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW s62 (dlay.db + 208) = BitVec.ofNat 64 1 ∧
      rdW s62 (dlay.db + 216) = BitVec.ofNat 64 a ∧
      rdW s62 (dlay.db + 224) = BitVec.ofNat 64 stop := by
    have hbb := bBase_le_db dlay
    exact ⟨(hmem_32_62 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans hhdr32.1,
           (hmem_32_62 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans hhdr32.2.1,
           (hmem_32_62 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans hhdr32.2.2.1,
           (hmem_32_62 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans hhdr32.2.2.2⟩
  -- Preservation of B, D, MU up to s62
  have hB62 : ∀ r c (hr : r < k) (hc : c < k), getS s62 (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
    (getS_congr fun l hl => by
      have hlt64 : dlay.bAddr r c + 8 * l < 2 ^ 64 := by have := (dlay.bAddr_ok hr hc).lt_pow64; omega
      have hltdb := bAddr_lt_db dlay hr hc hl
      rw [hmem_32_62 _ hlt64 (not_slot16_20_ge_bBase dlay (by simp only [FPLayout.bAddr]; omega)),
          hmem_10_32 _ hlt64 (not_dualWrapLocMod_le_db416 dlay (by omega)),
          hmem_5_10 _ hlt64 (not_dualSetupMod_bAddr dlay hr hc hl)]).trans (hB5 r c hr hc)
  have hD62 : ∀ j < hi, getS s62 (dlay.dAddr j) FP_L_W = D j := fun j hj =>
    (getS_congr fun l hl => by
      have hlt64 : dlay.dAddr j + 8 * l < 2 ^ 64 := by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega
      have hltdb := dAddr_lt_db dlay (by omega : j < k) hl
      rw [hmem_32_62 _ hlt64 (not_slot16_20_ge_bBase dlay (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase]; omega)),
          hmem_10_32 _ hlt64 (not_dualWrapLocMod_le_db416 dlay (by omega)),
          hmem_5_10 _ hlt64 (not_dualSetupMod_dAddr dlay (by omega) hl)]).trans (hD5 j hj)
  have hMU62 : ∀ i j, i < hi → j < i → getS s62 (dlay.muAddr i j) FP_L_MU = MU i j := fun i j hi_lt hj =>
    (getS_congr fun l hl => by
      have hlt64 : dlay.muAddr i j + 8 * l < 2 ^ 64 := by have := (dlay.muAddr_ok (by omega : i < k) hj).lt_pow64; omega
      have hltdb := muAddr_lt_db dlay (by omega : i < k) hj hl
      rw [hmem_32_62 _ hlt64 (not_slot16_20_ge_bBase dlay (by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega)),
          hmem_10_32 _ hlt64 (not_dualWrapLocMod_le_db416 dlay (by omega)),
          hmem_5_10 _ hlt64 (not_dualSetupMod_muAddr dlay (by omega) hj hl)]).trans (hMU5 i j hi_lt hj)
  have hrun_s_62 : GuardedRunsLe regions s s62
      (160 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap))
      (160 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) := by
    have ra := ((((hr_pre5.thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
      (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10
    have hmono : cyEn128Chernoff (stop - a - 0) (fpNodeUB nodeCap) ≤ cyEn128Chernoff (stop - a) (fpNodeUB nodeCap) :=
      cyEn128Chernoff_mono (show stop - a - 0 ≤ stop - a by omega) le_rfl
    have hwrap_eq : cyWrapLoc (stop - a - 0) = cyWrapLoc (stop - a) := by rw [Nat.sub_zero]
    exact (((ra.thenDo r_sw).thenDo r32).thenDo (r_rest.thenDo r_dcmp)).mono (by omega) (by omega)
  have hdu_euc := hA.hdual_euclid R MU D bestX lo hi a (stop - a) Cg hCg_le hlo_a (by omega) hhi_k hq2 hqK hlat hinv hchain_k hgs_lo
    (by simpa only [Nat.sub_zero] using hnz32) hdglob_lt_rem0
  by_cases hlt : 1000 * dbrVal < (kap : Int) * fpDualDQ (stop - a) D a 0
  · -- DUAL PASS (`passed = true`): 3066 not taken -> euclid_dual_q -> mark_dirty(stop - 1) -> fplll_run -> ret1
    have hslt_m1 : BitVec.slt (s62.getReg .x10) (s62.getReg .x0) = true := by
      rw [hx10_62, if_pos hlt, getReg_x0]; decide
    obtain ⟨s63, r63, hpc63, hm63, hr63⟩ := step_bge_ex (regions := regions) (idx := 3066) (target := 3067) (by omega) hpc62 dec_3066 (Or.inr ⟨hslt_m1, rfl⟩)
    have hregs63 : FPRegs dlay.toFPLayout s63 := FPRegs.of_sregs (fun r _ => hr63 r) hregs62
    obtain ⟨s64, r64, hpc64, hm64, hregs64, hx5_64, hr64⟩ := call_load_db dlay (idx := 3067) (by omega) hpc63 dec_3067
      (pc_jal_bwd (idx := 3067) (off := 2092512) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs63
    obtain ⟨s65, r65, hpc65, hm65, hx10_65, hr65⟩ := step_ld_ex (idx := 3068) (addr := dlay.db + 216) (by omega) hpc64 dec_3068
      (by rw [hx5_64, show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
      hdb27r.1 hdb27r.2.1 hdb27r.2.2 (by decide)
    obtain ⟨s66, r66, hpc66, hm66, hx12_66, hr66⟩ := step_ld_ex (idx := 3069) (addr := dlay.db + 224) (by omega) hpc65 dec_3069
      (by rw [hr65 .x5 (by decide), hx5_64, show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
      hdb28r.1 hdb28r.2.1 hdb28r.2.2 (by decide)
    obtain ⟨s67, r67, hpc67, hm67, hx11_67, hr67⟩ := step_sub_nat_ex (regions := regions) (idx := 3070) (by omega) hpc66 dec_3070
      (by rw [hx12_66, rdW_of_mem_eq (hm65.trans (hm64.trans hm63)), hhdr62.2.2.2])
      (by rw [hr66 .x10 (by decide), hx10_65, rdW_of_mem_eq (hm64.trans hm63), hhdr62.2.2.1])
      (by omega) (by omega) (by decide)
    obtain ⟨s68, r68, hpc68, hm68, hx1_68, hr68⟩ := step_jal_ex (regions := regions) (idx := 3071) (target := lbl_fp_euclid_dual_q) (by omega) hpc67 dec_3071
      (pc_jal_bwd (idx := 3071) (off := 2096280) (target := 2853) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm68_62 : s68.mem = s62.mem := hm68.trans (hm67.trans (hm66.trans (hm65.trans (hm64.trans hm63))))
    have hregs68 : FPRegs dlay.toFPLayout s68 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr68 r hne.1).trans ((hr67 r hne.2.2.1).trans ((hr66 r hne.2.2.2).trans (hr65 r hne.2.1)))) hregs64
    let y_dual : Fin k → ℝ := dualVecOfU R a (stop - a) (by omega) (fun t => (bestX (stop - a - 1 - t) : ℝ))
    have hdot_y : ∀ r < stop - a, dualDot y_dual (fromFinRow k R) (a + r) = (bestX (stop - a - 1 - r) : ℝ) := fun r hr => by
      have hspec := (dualVecOfU_dot_row (by omega : a + (stop - a) ≤ k) hdetR (fun t => (bestX (stop - a - 1 - t) : ℝ))).2 r hr
      unfold dualDot; rw [← hspec]; dsimp only [y_dual]
      exact Finset.sum_congr rfl fun c _ => by simp [fromFinRow, show a + r < k by omega, c.isLt]
    have hdbx_ptr68 : rdW s68 (dlay.dualEb + 72) = BitVec.ofNat 64 dlay.dualEnumLayout.bestXBase := by
      have hbb := bBase_le_db dlay
      rw [rdW_of_mem_eq hm68_62, hmem_32_62 _ (by have := dlay.dualEnumLayout.ehdr_ok.lt_pow64; rw [dlay.dualEnumLayout_eb] at this; omega)
          (not_slot16_20_ge_bBase dlay (by have := dlay.dualEb_eq; simp only [FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase] at this; omega))]
      simpa [dlay.dualEnumLayout_eb] using hpbx32
    have hdbx_w68 : ∀ t < stop - a, getS s68 (dlay.dualEnumLayout.bestXAddr t) 2 = bestX t := fun t ht => by
      have hbb := bBase_le_db dlay
      rw [getS_of_mem_eq hm68_62, hmem_32_62.getS_eq (dlay.dualEnumLayout.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h =>
        not_slot16_20_ge_bBase dlay (by have := dlay.dualEb_eq; simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase,
          dlay.dualEnumLayout_eb, this, FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase]; omega) h)]
      exact hbx32 t (by omega)
    obtain ⟨s69, g, B1, r69, hpc69, hregs69, hmem69, hblk69, hgnz, hdot0, hdotL, hbm69, hB69⟩ :=
      run_fp_euclid_dual_q dlay (fromFinRow k R) bestX y_dual (a := a) (q := stop - a)
        (Uinit := UinitD) (Minit := MinitD) (Bu := BuD) (ret := 3072)
        hq2 hqK (by omega) hA.hLB_pos hA.hLB_le_W hA.hLB_lt hA.hLmu_lt
        (by unfold FP_MAX_Q at hqK; omega)
        (by unfold FP_MAX_Q at hqK; omega)
        hA.hUD_lt hA.hUD_Bu hA.hPhiD_fit (by omega) (by simpa only [Nat.sub_zero] using hnz32)
        hdu_euc.1 hds_all.2.2.2.2.2.2.2.1 hdot_y hpc68 hregs68 (sdStatic_of_mem_eq hst62 hm68_62).hptrs
        hdbx_ptr68 hx1_68
        ((hr68 .x10 (by decide)).trans ((hr67 .x10 (by decide)).trans ((hr66 .x10 (by decide)).trans
          (by rw [hx10_65, rdW_of_mem_eq (hm64.trans hm63), hhdr62.2.2.1]))))
        ((hr68 .x11 (by decide)).trans hx11_67) hdbx_w68
        (fun row hrow c hc => by rw [getS_of_mem_eq hm68_62, hB62 row c hrow hc]; simp [fromFinRow, hrow, hc])
    rw [toFinRow_fromFinRow] at hblk69
    have hmem_62_69 : MemExcept s62 s69 (PrimalEuclidMod dlay a (stop - a)) :=
      (MemExcept.of_mem_eq hm68_62 _).trans hmem69
    have hmem_s_69 : MemExcept s s69 (DirectStepMod dlay) :=
      hmem_s_62.trans (hmem_62_69.mono fun _ => primalEuclidMod_to_directStepMod dlay (by omega))
    have hstk69 : HasSDStack dlay sp frs s69 := hasSDStack_of_directStepMod hstk hmem_s_69
    -- 3072..3075: call_mark_dirty(stop - 1)
    obtain ⟨s70, r70, hpc70, hm70, hregs70, hx5_70, hr70⟩ := call_load_db dlay (idx := 3072) (by omega) hpc69 dec_3072
      (pc_jal_bwd (idx := 3072) (off := 2092492) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs69
    obtain ⟨s71, r71, hpc71, hm71, hx7_71, hr71⟩ := step_ld_ex (idx := 3073) (addr := dlay.db + 224) (by omega) hpc70 dec_3073
      (by rw [hx5_70, show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
      hdb28r.1 hdb28r.2.1 hdb28r.2.2 (by decide)
    obtain ⟨s72, r72, hpc72, hm72, hx7_72, hr72⟩ := step_addi_neg1_ex (regions := regions) (idx := 3074) (by omega) hpc71 dec_3074
      (by rw [hx7_71, rdW_of_mem_eq hm70, hmem_62_69 _ (by omega) (not_primalEuclidMod_ctrl dlay (by omega) (by omega) (by omega)), hhdr62.2.2.2])
      (by omega) (by omega) (by decide)
    have hm72_69 : s72.mem = s69.mem := hm72.trans (hm71.trans hm70)
    have hstk72 : HasSDStack dlay sp frs s72 := hasSDStack_of_mem_eq hstk69 hm72_69
    obtain ⟨s73, r73, hpc73, hmem73, hstk73, hdir73, hr73⟩ := call_mark_dirty dlay (idx := 3075) (tgt := stop - 1)
      (by omega) (by omega) hpc72 dec_3075
      (pc_jal_bwd (idx := 3075) (off := 2092608) (target := 1939) (by decide) (by decide) (by omega) (by omega))
      ((hr72 .x5 (by decide)).trans ((hr71 .x5 (by decide)).trans hx5_70)) hx7_72 hstk72
    have hregs73 : FPRegs dlay.toFPLayout s73 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x4 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr73 r hne.1 hne.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2).trans
        ((hr72 r hne.2.2.1).trans (hr71 r hne.2.2.1))) hregs70
    -- 3076: JAL x1, lbl_fplll_run (ret = 3077 = lbl_dstep_ret1)
    obtain ⟨s74, r74, hpc74, hm74, hx1_74, hr74⟩ := step_jal_ex (regions := regions) (idx := 3076) (target := lbl_fplll_run) (by omega) hpc73 dec_3076
      (pc_jal_bwd (idx := 3076) (off := 2088716) (target := 967) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hregs74 : FPRegs dlay.toFPLayout s74 :=
      FPRegs.of_sregs (fun r hr => hr74 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs73
    have hmem_69_74 : MemExcept s69 s74 (DirtyMod dlay) :=
      ((MemExcept.of_mem_eq hm72_69 _).trans hmem73).trans (MemExcept.of_mem_eq hm74 _)
    have hmem_s_74 : MemExcept s s74 (DirectStepMod dlay) :=
      hmem_s_69.trans (hmem_69_74.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hst74 : SDStatic dlay s74 := sdStatic_of_loopMod hst (hmem_s_74.mono fun _ => directStepMod_to_sdLoopMod dlay)
    have hstk74 : HasSDStack dlay sp frs s74 := hasSDStack_of_mem_eq hstk73 hm74
    let R1 := toFinRow k B1
    have hlat_1 : SameRowLat R1 B0 := sameRowLat_trans (sameRowLat_symm hblk69.1.sameLat) hlat
    have hdet1 : (Matrix.of R1).det ≠ 0 := det_ne_zero_of_sameRowLat hlat_1 hA.hdet0
    have hrows_out_1 : ∀ r (hr : r < k), (r < a ∨ a + (stop - a) ≤ r) → R1 ⟨r, hr⟩ = R ⟨r, hr⟩ := fun r hr hout => by
      funext c
      have h1 := hB69 r hr c.val c.isLt
      have h2 : getS s69 (dlay.bAddr r c.val) FP_L_B = getS s62 (dlay.bAddr r c.val) FP_L_B :=
        getS_congr fun l hl => hmem_62_69 _ (by have := (dlay.bAddr_ok hr c.isLt).lt_pow64; omega)
          (not_primalEuclidMod_bAddr_out dlay (by omega) hr c.isLt hl hout)
      have h3 := hB62 r c.val hr c.isLt
      change B1 r c.val = R ⟨r, hr⟩ c
      rw [← h1, h2, h3]
    have hD74 : ∀ j < hi, getS s74 (dlay.dAddr j) FP_L_W = D j := fun j hj =>
      (getS_congr fun l hl => (hmem_69_74 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega)
        (not_dirtyMod_dAddr dlay (by omega) hl)).trans
        (hmem_62_69 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega)
          (not_primalEuclidMod_dAddr dlay (by omega) (by omega) hl))).trans (hD62 j hj)
    have hMU74 : ∀ i j, i < hi → j < i → getS s74 (dlay.muAddr i j) FP_L_MU = MU i j := fun i j hi_lt hij =>
      (getS_congr fun l hl => (hmem_69_74 _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega)
        (not_dirtyMod_muAddr dlay (by omega) hij hl)).trans
        (hmem_62_69 _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega)
          (not_primalEuclidMod_muAddr dlay (by omega) (by omega) hij hl))).trans (hMU62 i j hi_lt hij)
    have hpost_lll := hA.hpost_dual_lll R R1 MU D lo hi a (stop - a) Cg hCg_le hq2 hqK hlo_a (by omega) hhi_k
      hlat hinv hgsR hrowsR hblk69 hrows_out_1 (by
      have heq : blockMax k a (stop - a) (fromFinRow k R1) = blockMax k a (stop - a) B1 := by
        unfold blockMax rowMax; refine Finset.sup_congr rfl fun t ht => Finset.sup_congr rfl fun c hc => ?_
        have htq := Finset.mem_range.mp ht; have hck := Finset.mem_range.mp hc
        simp [fromFinRow, R1, toFinRow, show a + t < k by omega, hck]
      rw [heq]; exact hbm69)
    have hpref_lo_1 : PrefixSpanEqB R R1 lo (by omega) := hblk69.2 lo (by omega) (Or.inl hlo_a)
    have hpref_hi_1 : PrefixSpanEqB R R1 hi hhi_k := hblk69.2 hi hhi_k (Or.inr (by omega))
    have hphi0_1 : (p.d_swap_num : ℚ) ^ maxSwaps * (lllPhiLocal R1 lo hi : ℚ) < (p.d_swap_den : ℚ) ^ maxSwaps * 1 := by
      have hle : (lllPhiLocal R1 lo hi : ℚ) ≤ (lllPhi (gramMat R1) : ℚ) := by
        exact_mod_cast lllPhiLocal_le_lllPhi R1 hdet1 lo hi hhi_k
      have hltQ : (p.d_swap_num : ℚ) ^ maxSwaps * (lllPhi (gramMat R1) : ℚ) < (p.d_swap_den : ℚ) ^ maxSwaps := by
        exact_mod_cast hpost_lll.2.2
      have hnum_nn : (0 : ℚ) ≤ (p.d_swap_num : ℚ) ^ maxSwaps := by positivity
      rw [mul_one]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hnum_nn) hltQ
    obtain ⟨s75, Rf, MUf, Df, r75, hpc75, hregs75, hmem75, hstk75, hlat_f1, hsod75, hbD75, hdt75,
        hpref_lo_75, hpref_hi_75, hrows_lt_75, hrows_ge_75, hinvf, hgsf, hrowsf, _, hBf, hDf, hMUf⟩ :=
      run_fplll_run_gen dlay p R1 (maxSwaps := maxSwaps) (ret := lbl_dstep_ret1) (sp := sp) (lo := lo) (hi := hi)
        (Cg := Cg) (Sg := Sg) (phiMin := 1) (frs := frs)
        hlo_def hhi_def (by omega) hhi_k (by unfold lbl_dstep_ret1; decide) hCg_ge hCg_le hSg1 hSg_le hCS (by norm_num)
        hdet1 hpost_lll.1 hpost_lll.2.1 hphi0_1
        (fun B' hdetB' _ _ => by
          have hpos := lllPhiLocal_pos B' hdetB' lo hi hhi_k
          exact_mod_cast (by omega : (1 : Int) ≤ lllPhiLocal B' lo hi))
        (fun B' hdetB' hplo hphi hlt hsp_p hlo0 =>
          f0Snap_gap_lb hsnap hinv.halpha_ge (by omega) hhi_k hpref_lo_1 hpref_hi_1
            (fun r hr => hrows_out_1 r (by omega) (Or.inl (by omega))) hdetB' hplo hphi hlt hsp_p hlo0)
        (fun _ _ => ⟨MU, D,
          fpCholeskyInvGap_of_prefix_eq' hinv (by omega) hdet1 (fun r hr => hrows_out_1 r (by omega) (Or.inl (by omega))),
          fun j hj => hD74 j (by omega), fun i j hi_l hij => hMU74 i j (by omega) hij⟩)
        hpc74 hx1_74 hregs74 hstk74 hst74.htone
        (fun row col hrow hcol => by
          rw [getS_congr (fun l hl => hmem_69_74 _ (by have := (dlay.bAddr_ok hrow hcol).lt_pow64; omega)
              (not_dirtyMod_bAddr dlay hrow hcol hl)), hB69 row hrow col hcol]; rfl)
    have hhdr75 : rdW s75 (dlay.db + 200) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        rdW s75 (dlay.db + 208) = BitVec.ofNat 64 1 ∧
        rdW s75 (dlay.db + 216) = BitVec.ofNat 64 a ∧
        rdW s75 (dlay.db + 224) = BitVec.ofNat 64 stop := by
      have hkeep : ∀ off, 200 ≤ off → off < 232 → rdW s75 (dlay.db + off) = rdW s62 (dlay.db + off) := fun off h1 h2 => by
        rw [hmem75 _ (by omega) (not_fplllHookMod_ctrl dlay h1 h2),
            hmem_69_74 _ (by omega) (not_dirtyMod_ctrl dlay h1 h2),
            hmem_62_69 _ (by omega) (not_primalEuclidMod_ctrl dlay (by omega) (by omega) (by omega))]
      exact ⟨(hkeep 200 (by omega) (by omega)).trans hhdr62.1, (hkeep 208 (by omega) (by omega)).trans hhdr62.2.1,
             (hkeep 216 (by omega) (by omega)).trans hhdr62.2.2.1, (hkeep 224 (by omega) (by omega)).trans hhdr62.2.2.2⟩
    obtain ⟨sf, rf, hpcf, hmf, hregsf, hx10f⟩ := run_dstep_ret dlay true hret hpc75 hregs75 hhdr75.1
    have hmem_s_f : MemExcept s sf (DirectStepMod dlay) :=
      (hmem_s_74.trans (hmem75.mono fun _ => fplllHookMod_to_directStepMod dlay)).trans (MemExcept.of_mem_eq hmf _)
    -- Dual Cauchy-Schwarz -> `1000 * bD R1 (stop - 1) < 993 * bD R (stop - 1)`!
    have hy_orth_R1 : ∀ r (hr : r < stop - 1), ∑ c : Fin k, y_dual c * (R1 ⟨r, by omega⟩ c : ℝ) = 0 := fun r hr => by
      by_cases hra : r < a
      · have hspA := hblk69.2 a (by omega) (Or.inl le_rfl)
        have hmem : memPrefixSpanB R1 a (by omega) (R1 ⟨r, by omega⟩) :=
          ⟨fun t => if t.val = r then 1 else 0, fun c => by
            rw [Finset.sum_eq_single (⟨r, hra⟩ : Fin a)]; simp
            · intro t _ hne; have : t.val ≠ r := fun h => hne (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h⟩
        obtain ⟨co, hco⟩ := (hspA (R1 ⟨r, by omega⟩)).mpr hmem
        have hrew : ∀ c : Fin k, y_dual c * (R1 ⟨r, by omega⟩ c : ℝ) =
            ∑ t : Fin a, (co t : ℝ) * (y_dual c * (R ⟨t.val, by omega⟩ c : ℝ)) := fun c => by
          have hc := congrArg (Int.cast (R := ℝ)) (hco c); simp only [Int.cast_sum, Int.cast_mul] at hc
          rw [hc, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
        simp_rw [hrew]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [← Finset.mul_sum, (dualVecOfU_dot_row (by omega : a + (stop - a) ≤ k) hdetR _).1 ⟨t.val, by omega⟩ t.isLt, mul_zero]
      · have h0 := hdot0 (r - a) (by omega)
        unfold dualDot at h0
        have heq : a + (r - a) = r := by omega
        simpa only [heq, R1, toFinRow] using h0
    have hy_last_R1 : ∑ c : Fin k, y_dual c * (R1 ⟨stop - 1, by omega⟩ c : ℝ) = (g : ℝ) := by
      unfold dualDot at hdotL
      have heq : a + (stop - a - 1) = stop - 1 := by omega
      simpa only [heq, R1, toFinRow] using hdotL
    have hcs := one_le_dualNormSq_mul_gsSq_last (R' := R1) (a := a) (K := stop - a) (y := y_dual) (g := g)
      (by omega) (by omega) hdet1 hgnz
      (fun i hi => by have := hy_orth_R1 i.val (by omega); simpa only [Fin.eta] using this)
      (by simpa only [show a + (stop - a) - 1 = stop - 1 by omega] using hy_last_R1)
    rw [gsSq_rowToCol_eq_gsSqQ R1 hdet1 (by omega), gsSqQ_congr (j := stop - 1) (hj := by omega) (by omega)] at hcs
    have hy_lt : (gsSqQ R (stop - 1) (by omega) : ℝ) * ∑ c : Fin k, y_dual c ^ 2 < (((kap + 1 : Nat) : ℝ) / 1000) := by
      have h1 := hdu_euc.2.1
      rw [gsSqQ_congr (j := stop - 1) (hj := by omega) (by omega)] at h1
      have hnn : 0 ≤ (gsSqQ R (stop - 1) (by omega) : ℝ) * ∑ c : Fin k, y_dual c ^ 2 :=
        mul_nonneg (by exact_mod_cast (bStar_props R hdetR (stop - 1) (by omega)).2.1.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hcast : (((2 : Int) ^ FP_P : Int) : ℝ) = (2 : ℝ) ^ FP_P := by push_cast; rfl
      exact dual_pass_lt_loc hkap.cases (SI := (2 : Int) ^ FP_P) (pow_pos (by decide) FP_P) hnn
        (by rwa [hdD0_eq] at hlt) (by rwa [hdD0_eq] at hdbr_diff) (by rw [hcast]; exact h1)
    have hgs1_gt : (1000 : ℝ) * (gsSqQ R (stop - 1) (by omega) : ℝ) < ((kap + 1 : Nat) : ℝ) * (gsSqQ R1 (stop - 1) (by omega) : ℝ) := by
      have hpos1 : (0 : ℝ) < (gsSqQ R1 (stop - 1) (by omega) : ℝ) := by exact_mod_cast (bStar_props R1 hdet1 (stop - 1) (by omega)).2.1
      have hpos0 : (0 : ℝ) < (gsSqQ R (stop - 1) (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdetR (stop - 1) (by omega)).2.1
      have hm1 := mul_lt_mul_of_pos_right hy_lt hpos1
      have hm2 := mul_le_mul_of_nonneg_left hcs hpos0.le
      have hassoc : (gsSqQ R (stop - 1) (by omega) : ℝ) * ((∑ c : Fin k, y_dual c ^ 2) * (gsSqQ R1 (stop - 1) (by omega) : ℝ)) =
          ((gsSqQ R (stop - 1) (by omega) : ℝ) * ∑ c : Fin k, y_dual c ^ 2) * (gsSqQ R1 (stop - 1) (by omega) : ℝ) := by ring
      have hm1' : (1000 : ℝ) * (((gsSqQ R (stop - 1) (by omega) : ℝ) * ∑ c : Fin k, y_dual c ^ 2) * (gsSqQ R1 (stop - 1) (by omega) : ℝ)) <
          ((kap + 1 : Nat) : ℝ) * (gsSqQ R1 (stop - 1) (by omega) : ℝ) := by
        have := mul_lt_mul_of_pos_left hm1 (by norm_num : (0 : ℝ) < 1000)
        linarith
      linarith only [hm1', hm2, hassoc]
    have hbDs_eq : bD (gramMat R1) stop = bD (gramMat R) stop :=
      bD_eq_of_prefixSpanEqB_fp hdetR hstop (hblk69.2 stop hstop (Or.inr (by omega)))
    have hdrop1 : (1000 : Int) * bD (gramMat R1) (stop - 1) < ((kap + 1 : Nat) : Int) * bD (gramMat R) (stop - 1) := by
      rw [gsSqQ_eq_bD_div R hdetR (by omega), gsSqQ_eq_bD_div R1 hdet1 (by omega),
          show stop - 1 + 1 = stop by omega, hbDs_eq] at hgs1_gt
      push_cast at hgs1_gt
      have hps : (0 : ℝ) < (bD (gramMat R) stop : ℝ) := by exact_mod_cast bD_gram_pos R hdetR hstop
      have hp0 : (0 : ℝ) < (bD (gramMat R) (stop - 1) : ℝ) := by exact_mod_cast bD_gram_pos R hdetR (by omega)
      have hp1 : (0 : ℝ) < (bD (gramMat R1) (stop - 1) : ℝ) := by exact_mod_cast bD_gram_pos R1 hdet1 (by omega)
      have hmul := mul_lt_mul_of_pos_right hgs1_gt (mul_pos hp0 hp1)
      have hL : (1000 : ℝ) * ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) (stop - 1) : ℝ)) *
          ((bD (gramMat R) (stop - 1) : ℝ) * (bD (gramMat R1) (stop - 1) : ℝ)) =
          (bD (gramMat R) stop : ℝ) * ((1000 : ℝ) * (bD (gramMat R1) (stop - 1) : ℝ)) := by field_simp [hp0.ne']
      have hR' : ((kap : ℝ) + 1) * ((bD (gramMat R) stop : ℝ) / (bD (gramMat R1) (stop - 1) : ℝ)) *
          ((bD (gramMat R) (stop - 1) : ℝ) * (bD (gramMat R1) (stop - 1) : ℝ)) =
          (bD (gramMat R) stop : ℝ) * (((kap : ℝ) + 1) * (bD (gramMat R) (stop - 1) : ℝ)) := by field_simp [hp1.ne']
      rw [hL, hR'] at hmul
      have hlt_R2 : ((1000 * bD (gramMat R1) (stop - 1) : Int) : ℝ) < ((((kap + 1 : Nat) : Int) * bD (gramMat R) (stop - 1) : Int) : ℝ) := by
        push_cast; exact lt_of_mul_lt_mul_left hmul hps.le
      exact Int.cast_lt.mp hlt_R2
    have hdropf : (1000 : Int) * bD (gramMat Rf) (stop - 1) < ((kap + 1 : Nat) : Int) * bD (gramMat R) (stop - 1) := by
      have := hbD75 (stop - 1) (by omega); linarith only [hdrop1, this]
    have hdir_s_74 : ∀ slot : Fin 5, slot.val < sp →
        let fr := frs slot
        (IsFrameBd fr (stop - 1) → rdW s74 (dlay.frameDirty slot.val) = BitVec.ofNat 64 1) ∧
        (¬ IsFrameBd fr (stop - 1) → rdW s74 (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val)) := fun slot hsl => by
      have h0 := hdir73 slot hsl
      have hpres_s_72 : rdW s72 (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val) := by
        have ha_d : dlay.db + 192 ≤ dlay.frameDirty slot.val ∧ dlay.frameDirty slot.val < dlay.db + 656 := by
          unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega
        have hbb := bBase_le_db dlay
        rw [rdW_of_mem_eq hm72_69, hmem_62_69 _ (by omega) (not_primalEuclidMod_ctrl dlay (by omega) ha_d.1 ha_d.2),
            hmem_32_62 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega)),
            hmem_10_32 _ (by omega) (not_dualWrapLocMod_le_db416 dlay ha_d.2),
            hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay ha_d.1 ha_d.2),
            hmem_s_5 _ (by omega) (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)]
      exact ⟨fun h => by rw [rdW_of_mem_eq hm74]; exact h0.1 h,
             fun h => by rw [rdW_of_mem_eq hm74, h0.2 h, hpres_s_72]⟩
    have hd_swap_kap : 1000 * p.d_swap_num ≤ (kap + 1) * p.d_swap_den := by
      have h954 := hA.hd_swap_954
      have h954_le : 954 ≤ kap + 1 := by rcases hkap.cases with rfl | rfl <;> decide
      exact h954.trans (Nat.mul_le_mul_right p.d_swap_den h954_le)
    have hdt_75 : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R Rf s s75 :=
      dirtyTrack_euclid_mark_fplll (mode := 1) (a := a) (stop := stop) hsp_le hdetR hdet1 (by omega) hq2
        hd_swap_kap hdisj hblk69 hdrop1 hdir_s_74 hdt75 hbD75
    have hdt_f : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R Rf s sf :=
      dirtyTrack_of_mem_right hdt_75 (fun _ _ => rdW_of_mem_eq hmf _)
    have hcy_lll_le : cyFPLLL k (2 * maxSwaps + (hi - lo)) ≤ cyFPLLL k (2 * maxSwaps + k) :=
      cyFPLLL_mono (by omega)
    have hrun_tail : GuardedRunsLe regions s62 sf
        (195 + cyEuclidDual k (stop - a) BuD + cyFPLLL k (2 * maxSwaps + k))
        (195 + cyEuclidDual k (stop - a) BuD + cyFPLLL k (2 * maxSwaps + k)) := by
      have ra := ((((((GuardedRunsLe.of_exact r63).thenDo r64).thenDo (GuardedRunsLe.of_exact r65)).thenDo
        (GuardedRunsLe.of_exact r66)).thenDo (GuardedRunsLe.of_exact r67)).thenDo (GuardedRunsLe.of_exact r68)).thenDo r69
      have rb := (((((r70.thenDo (GuardedRunsLe.of_exact r71)).thenDo (GuardedRunsLe.of_exact r72)).thenDo r73).thenDo
        (GuardedRunsLe.of_exact r74)).thenDo r75).thenDo rf
      exact (ra.thenDo rb).mono (by omega) (by omega)
    have hcy_all : (160 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) +
        (195 + cyEuclidDual k (stop - a) BuD + cyFPLLL k (2 * maxSwaps + k)) ≤
        cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap :=
      (le_of_eq (by unfold cyDirectStepDual; ring)).trans (le_max_right _ _)
    have hpref_lo_f : PrefixSpanEqB R Rf lo (by omega) := hpref_lo_1.trans hpref_lo_75
    have hpref_hi_f : PrefixSpanEqB R Rf hi hhi_k := hpref_hi_1.trans hpref_hi_75
    have hrows_lt_f : ∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩ :=
      fun r hr => (hrows_lt_75 r hr).trans (hrows_out_1 r (by omega) (Or.inl (by omega)))
    have hrows_ge_f : ∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩ :=
      fun r hr hrk => (hrows_ge_75 r hr hrk).trans (hrows_out_1 r hrk (Or.inr (by omega)))
    refine ⟨sf, true, Rf, MUf, Df, (hrun_s_62.thenDo hrun_tail).mono hcy_all hcy_all,
      hpcf, hx10f, hregsf, sdStatic_of_loopMod hst (hmem_s_f.mono fun _ => directStepMod_to_sdLoopMod dlay),
      hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f,
      (rdW_of_mem_eq hmf _).trans hhdr75.2.1, (rdW_of_mem_eq hmf _).trans hhdr75.2.2.1, (rdW_of_mem_eq hmf _).trans hhdr75.2.2.2,
      sameRowLat_trans hlat_f1 hlat_1, hinvf, hsnap.of_step hpref_lo_f hpref_hi_f hrows_lt_f hrows_ge_f,
      hpref_lo_f, hpref_hi_f, hrows_lt_f, hrows_ge_f, hgsf, hrowsf, hdt_f, ?_, ?_,
      fun h => Bool.noConfusion h, fun _ => hdropf,
      fun r c hr hc => by rw [getS_of_mem_eq hmf]; exact hBf r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hmf]; exact hDf j hj,
      fun i j hi_lt hij => by rw [getS_of_mem_eq hmf]; exact hMUf i j hi_lt hij⟩
    · intro m hm houter
      have hsp1 := hblk69.2 m hm (by rcases houter with h|h; exact Or.inl h; exact Or.inr (by omega))
      have hbD1 := bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1
      have hsodf := spanOrDropB_mono_ratio hdet1 hm p.hd_swap_den_pos (by decide) hA.hd_swap_9501 (hsod75 m hm)
      rcases hsodf with ⟨heq, hsp2⟩ | hdrop
      · exact Or.inl ⟨heq.trans hbD1, hsp1.trans hsp2⟩
      · exact Or.inr (by rwa [hbD1] at hdrop)
    · intro m hm hcase
      rcases hcase with h1 | h2 | rfl
      · have hsp1 := hblk69.2 m hm (Or.inl h1)
        rw [← bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1]; exact hbD75 m hm
      · have hsp1 := hblk69.2 m hm (Or.inr (by omega))
        rw [← bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1]; exact hbD75 m hm
      · have := bD_gram_pos R hdetR hm
        have hkap_le : ((kap + 1 : Nat) : Int) ≤ 1000 := by rcases hkap.cases with rfl | rfl <;> decide
        nlinarith only [hdropf, this, hkap_le]
  · -- DUAL CLEAN (`passed = false`): 3066 taken -> lbl_dstep_ret0 (3081..3084)
    have hge_0 : ¬ BitVec.slt (s62.getReg .x10) (s62.getReg .x0) := by
      rw [hx10_62, if_neg hlt, getReg_x0]; split_ifs <;> decide
    obtain ⟨s63, r63, hpc63, hm63, hr63⟩ := step_bge_ex (idx := 3066) (target := lbl_dstep_ret0) (by omega) hpc62 dec_3066
      (Or.inl ⟨hge_0, pc_branch_fwd (idx := 3066) (off := 60) (target := 3081) (by decide) (by omega)⟩)
    have hregs63 : FPRegs dlay.toFPLayout s63 := FPRegs.of_sregs (fun r _ => hr63 r) hregs62
    obtain ⟨sf, rf, hpcf, hmf, hregsf, hx10f⟩ := run_dstep_ret dlay false hret hpc63 hregs63 ((rdW_of_mem_eq hm63 _).trans hhdr62.1)
    have hm_62_f : sf.mem = s62.mem := hmf.trans hm63
    have hmem_s_f : MemExcept s sf (DirectStepMod dlay) := hmem_s_62.trans (MemExcept.of_mem_eq hm_62_f _)
    have hclean : DualCleanFP (10 * kap - 1) 10000 R a stop := by
      intro _ _ u hnz_u
      let z : Nat → Int := fun t => if t < stop - a then u (stop - a - 1 - t) else 0
      have hnz_z : ∃ t < stop - a, z t ≠ 0 := by
        obtain ⟨t, ht, htnz⟩ := hnz_u
        refine ⟨stop - a - 1 - t, by omega, ?_⟩
        simp only [z, show stop - a - 1 - t < stop - a by omega, ↓reduceIte, show stop - a - 1 - (stop - a - 1 - t) = t by omega]
        exact htnz
      have hdv_eq : dualVecOfU R a (stop - a) (by omega) (fun r => if r < stop - a then (u r : ℝ) else 0) =
          dualVecOfU R a (stop - a) (by omega) (fun r => (z (stop - a - 1 - r) : ℝ)) := by
        funext c; unfold dualVecOfU
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsK := Finset.mem_range.mp hs
        simp only [dif_pos hsK]
        rw [fwdSub_congr _ (fun r => if r < stop - a then (u r : ℝ) else 0) (fun r => (z (stop - a - 1 - r) : ℝ)) s (fun r hr => by
          dsimp only [z]
          rw [if_pos (by omega : r < stop - a), if_pos (by omega : stop - a - 1 - r < stop - a),
              show stop - a - 1 - (stop - a - 1 - r) = r by omega])]
      by_cases hbig : (1 : ℝ) < (gsSqQ R (stop - 1) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a (stop - a) (by omega) (fun r => if r < stop - a then (u r : ℝ) else 0) c ^ 2
      · rcases hkap.cases with rfl | rfl <;> push_cast <;> linarith only [hbig]
      · push Not at hbig
        have hge_int : (kap : Int) * (2 : Int) ^ FP_P ≤ 1000 * dbrVal := by
          have := not_lt.mp hlt; rwa [hdD0_eq] at this
        have hz_ub := hdu_euc.2.2 z hnz_z (by
          rw [gsSqQ_congr (j := stop - 1) (hj := by omega) (by omega), ← hdv_eq]; exact hbig)
        rw [gsSqQ_congr (j := stop - 1) (hj := by omega) (by omega), ← hdv_eq] at hz_ub
        have hz_lt_rem0 : fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) z <
            fpRem0 (fpDualDQ (stop - a) D a 0) := by
          have hS : (0 : ℝ) < (2 : ℝ) ^ FP_P := pow_pos (by norm_num) FP_P
          have h1 := mul_le_mul_of_nonneg_right hz_ub hS.le
          rw [div_mul_cancel₀ _ hS.ne'] at h1
          have h3 : (10005 / 10000 : ℝ) * (fpDualDQ (stop - a) D a 0 : ℝ) < (fpRem0 (fpDualDQ (stop - a) D a 0) : ℝ) := by
            unfold fpRem0
            have hm := Int.mul_ediv_add_emod (1001 * fpDualDQ (stop - a) D a 0) 1000
            have hlt_m := Int.emod_lt_of_pos (1001 * fpDualDQ (stop - a) D a 0) (by decide : (0 : Int) < 1000)
            have hI : 1001 * fpDualDQ (stop - a) D a 0 < 1000 * ((1001 * fpDualDQ (stop - a) D a 0) / 1000 + 1) := by linarith
            have hR : (1001 : ℝ) * (fpDualDQ (stop - a) D a 0 : ℝ) < 1000 * ((((1001 * fpDualDQ (stop - a) D a 0) / 1000 + 1 : Int) : ℝ)) := by exact_mod_cast hI
            linarith
          have hD0_R : (fpDualDQ (stop - a) D a 0 : ℝ) = (2 : ℝ) ^ FP_P := by rw [hdD0_eq]; push_cast; rfl
          have hR : (fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) z : ℝ) <
              (fpRem0 (fpDualDQ (stop - a) D a 0) : ℝ) := by nlinarith only [h1, h3, hD0_R, hbig, hS]
          exact Int.cast_lt.mp hR
        have hz_diff : ((fpRho FP_ENUM_P (muLoc 46 (fpDualMUQ (stop - a) MU a) 0) (dLocClamp sh_D (fpDualDQ (stop - a) D a) 0) 0 (stop - a) z * (2 : Int) ^ (64 * sh_D) : Int) : ℝ) ≤
            (fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) z : ℝ) + (1 / 1000000000 : ℝ) * (((2 : Int) ^ FP_P : Int) : ℝ) := by
          rw [← hdD0_eq]
          simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
            dual_fpRho_loc_le_glob_of_glob (by omega) hqK hdD_pos hD_lo_D hD_lll_D hsuf_glob hlb0_32 hdiv_ub32 hdD0_ge10k hz_lt_rem0
        have hcast : (((2 : Int) ^ FP_P : Int) : ℝ) = (2 : ℝ) ^ FP_P := by push_cast; rfl
        simpa only [Nat.cast_ofNat, mul_assoc] using
          dual_clean_loc hkap.cases (SI := (2 : Int) ^ FP_P) (pow_pos (by decide) FP_P) hge_int
            (mul_le_mul_of_nonneg_right (by simpa only [Nat.sub_zero] using hmin32 z (by simpa only [Nat.sub_zero] using hnz_z)) (by positivity))
            hz_diff (by rw [hcast]; exact hz_ub)
    have hdt_f : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R R s sf := fun slot hsl => by
      have ha_d : dlay.db + 192 ≤ dlay.frameDirty slot.val ∧ dlay.frameDirty slot.val < dlay.db + 656 := by
        unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega
      have heq : rdW sf (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val) := by
        have hbb := bBase_le_db dlay
        rw [rdW_of_mem_eq hm_62_f, hmem_32_62 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega)),
            hmem_10_32 _ (by omega) (not_dualWrapLocMod_le_db416 dlay ha_d.2),
            hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay ha_d.1 ha_d.2),
            hmem_s_5 _ (by omega) (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)]
      exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩
    have hcy_all : (160 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) + 21 ≤
        cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap := by
      refine le_trans ?_ (le_max_right _ (cyDirectStepDual k (stop - a) maxSwaps BuD nodeCap))
      unfold cyDirectStepDual
      exact Nat.le_trans (Nat.le_trans (by
        have h1 : (160 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) + 21 =
            181 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + (cyWrapLoc (stop - a) + 20) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap) := by ring
        rw [h1]
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 181 ≤ 355) _) _) _) _) _)
        (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    exact ⟨sf, false, R, MU, D,
      (hrun_s_62.thenDo (((GuardedRunsLe.of_exact r63).thenDo rf).mono (by omega) (by omega))).mono hcy_all hcy_all,
      hpcf, hx10f, hregsf, sdStatic_of_loopMod hst (hmem_s_f.mono fun _ => directStepMod_to_sdLoopMod dlay),
      hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f,
      (rdW_of_mem_eq hm_62_f _).trans hhdr62.2.1, (rdW_of_mem_eq hm_62_f _).trans hhdr62.2.2.1, (rdW_of_mem_eq hm_62_f _).trans hhdr62.2.2.2,
      hlat, hinv, hsnap, PrefixSpanEqB.refl R lo (by omega), PrefixSpanEqB.refl R hi hhi_k,
      fun _ _ => rfl, fun _ _ _ => rfl, hgsR, hrowsR, hdt_f, fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      fun _ => ⟨rfl, hclean⟩, fun h => Bool.noConfusion h,
      fun r c hr hc => by rw [getS_of_mem_eq hm_62_f]; exact hB62 r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm_62_f]; exact hD62 j hj,
      fun i j hi_lt hij => by rw [getS_of_mem_eq hm_62_f]; exact hMU62 i j hi_lt hij⟩

/-- **Complete Verified `fp_direct_step` (`2947..3084`)** for both Primal (`mode = 0`) and Dual
(`mode = 1`), any runtime block `[a, stop) ⊆ [lo, hi)` (`2 ≤ stop - a ≤ 144`), and any caller-supplied
`ChernoffProfileProvider (stop - a) nodeCap gsRatio` under `FPCholeskyInvGap` + `F0Snap`! -/
theorem run_fp_direct_step {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (R_snap R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode a stop ret sp sp_chk lo hi nodeCap kap : Nat} {Cg Sg : ℚ} {frs : Fin 5 → SDBoundaries} {s : State}
    (hmode : mode = 0 ∨ mode = 1)
    (hlo_def : (sp = 0 → lo = 0) ∧ (0 < sp → lo = (frs 0).base))
    (hhi_def : (sp = 0 → hi = k) ∧ (0 < sp → hi = (frs 0).stop))
    (hlo_a : lo ≤ a) (hq2 : 2 ≤ stop - a) (hq148 : stop - a ≤ 148) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hret : 4096 + 4 * ret < 2 ^ 64) (hsp_le : sp_chk ≤ sp)
    (hdisj : StackDisjoint mode a stop sp_chk frs)
    (hsnap : F0Snap R_snap R sp lo hi Cg p.alpha)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha)
    (hgsR : ∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0)
    (hrowsR : ∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2)
    (hch : ChernoffProfileProvider (stop - a) nodeCap
        (if mode = 0 then (fun j => gsSqR R (a + j) / gsSqR R a)
         else (fun j => gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j)))))
    (hgs_lo : ∀ j < stop - a, gsLoBound (stop - a) ≤
      if mode = 0 then gsSqR R (a + j) / gsSqR R a
      else gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j)))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_direct_step))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 a)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hkap : SDThresh dlay sp (stop - a) kap s)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU_mem : ∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (passed : Bool) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap)
        (cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay sp frs sf ∧
      MemExcept s sf (DirectStepMod dlay) ∧
      rdW sf (dlay.db + 208) = BitVec.ofNat 64 mode ∧
      rdW sf (dlay.db + 216) = BitVec.ofNat 64 a ∧
      rdW sf (dlay.db + 224) = BitVec.ofNat 64 stop ∧
      SameRowLat Rf B0 ∧
      FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
      F0Snap R_snap Rf sp lo hi Cg p.alpha ∧
      PrefixSpanEqB R Rf lo (by omega) ∧
      PrefixSpanEqB R Rf hi hhi_k ∧
      (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
      (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay (kap + 1) 1000 sp_chk frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ a ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ a ∨ stop ≤ m ∨ m = if mode = 0 then a + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (passed = false →
        Rf = R ∧
        (mode = 0 → PrimalCleanFP (10 * kap - 1) 10000 R a stop) ∧
        (mode = 1 → DualCleanFP (10 * kap - 1) 10000 R a stop)) ∧
      (passed = true →
        (1000 : Int) * bD (gramMat Rf) (if mode = 0 then a + 1 else stop - 1) <
          ((kap + 1 : Nat) : Int) * bD (gramMat R) (if mode = 0 then a + 1 else stop - 1) ∧
        (mode = 0 → PrimalPostMin R Rf a stop)) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  rcases hmode with rfl | rfl
  · simp only [ite_true] at hch hgs_lo ⊢
    obtain ⟨sf, passed, Rf, MUf, Df, r, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hm208, hm216, hm224,
        hlatf, hinvf, hsnapf, hplo, hphi, hlt_lo, hge_hi, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl, hp, hBf, hDf, hMUf⟩ :=
      run_fp_direct_step_primal dlay p B0 hA R_snap R MU D hlo_def hhi_def hlo_a hq2 hq148 hstop_hi hhi_k
        hCg_ge hCg_le hSg1 hSg_le hCS hret hsp_le hdisj hsnap hlat hinv hgsR hrowsR
        hch hgs_lo hpc hra hx10 hx11 hx12 hregs hst hstk hkap hB_mem hD_mem hMU_mem
    exact ⟨sf, passed, Rf, MUf, Df, r, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hm208, hm216, hm224,
      hlatf, hinvf, hsnapf, hplo, hphi, hlt_lo, hge_hi, hgsf, hrowsf, hdtf, hsodf, hbDf,
      fun h => ⟨(hcl h).1, fun _ => (hcl h).2, (fun h0 => by cases h0)⟩,
      fun h => ⟨(hp h).1, fun _ => (hp h).2⟩, hBf, hDf, hMUf⟩
  · simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at hch hgs_lo ⊢
    obtain ⟨sf, passed, Rf, MUf, Df, r, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hm208, hm216, hm224,
        hlatf, hinvf, hsnapf, hplo, hphi, hlt_lo, hge_hi, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl, hp, hBf, hDf, hMUf⟩ :=
      run_fp_direct_step_dual dlay p B0 hA R_snap R MU D hlo_def hhi_def hlo_a hq2 (hq148.trans (by decide)) hstop_hi hhi_k
        hCg_ge hCg_le hSg1 hSg_le hCS hret hsp_le hdisj hsnap hlat hinv hgsR hrowsR
        hch hgs_lo hpc hra hx10 hx11 hx12 hregs hst hstk hkap hB_mem hD_mem hMU_mem
    exact ⟨sf, passed, Rf, MUf, Df, r, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hm208, hm216, hm224,
      hlatf, hinvf, hsnapf, hplo, hphi, hlt_lo, hge_hi, hgsf, hrowsf, hdtf, hsodf, hbDf,
      fun h => ⟨(hcl h).1, (fun h0 => by cases h0), fun _ => (hcl h).2⟩,
      fun h => ⟨hp h, (fun h0 => by cases h0)⟩, hBf, hDf, hMUf⟩

-- =====================================================================
-- 7. Level-0 `run_fp_direct_run` (`3085..3099`, `q ≤ 21`, pure-LLL Chernoff!)
-- =====================================================================

private theorem lll_gsRatio_ge_200_287 {k lo hi a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {Cg alpha : ℚ} (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) (ha287 : alpha ≤ 287 / 200)
    (hlo_a : lo ≤ a) (haq : a + q ≤ hi) :
    ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsSqR R (a + j) / gsSqR R a := by
  have hdet := hinv.hdet
  have hhi_k := hinv.hi
  intro j
  induction j with
  | zero =>
    intro hj; rw [pow_zero, Nat.add_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hlov := hinv.hlov (a + j) (by omega) (by omega)
    have hgj : 0 < gsSqR R (a + j) := gsSqR_pos R hdet (by omega)
    have hgj1 : 0 < gsSqR R (a + j + 1) := gsSqR_pos R hdet (by omega)
    have hga : 0 < gsSqR R a := gsSqR_pos R hdet (by omega)
    have hstepQ : gsSqQ R (a + j) (by omega) ≤ (287 / 200 : ℚ) * gsSqQ R (a + j + 1) (by omega) :=
      hlov.trans (mul_le_mul_of_nonneg_right ha287 (bStar_props R hdet (a + j + 1) (by omega)).2.1.le)
    have hstepR : (200 / 287 : ℝ) * gsSqR R (a + j) ≤ gsSqR R (a + j + 1) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
      have hR : (gsSqQ R (a + j) (by omega) : ℝ) ≤ (287 / 200 : ℝ) * (gsSqQ R (a + j + 1) (by omega) : ℝ) := by
        have hcast := (Rat.cast_le (K := ℝ)).mpr hstepQ
        simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hcast
      linarith
    rw [pow_succ']
    calc (200 / 287 : ℝ) * ((200 / 287 : ℝ) ^ j)
        ≤ (200 / 287 : ℝ) * (gsSqR R (a + j) / gsSqR R a) := mul_le_mul_of_nonneg_left hprev (by norm_num)
      _ = ((200 / 287 : ℝ) * gsSqR R (a + j)) / gsSqR R a := by ring
      _ ≤ gsSqR R (a + j + 1) / gsSqR R a := div_le_div_of_nonneg_right hstepR hga.le

private theorem lll_dualGsRatio_ge_200_287 {k lo hi a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {Cg alpha : ℚ} (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) (ha287 : alpha ≤ 287 / 200)
    (hlo_a : lo ≤ a) (haq : a + q ≤ hi) :
    ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)) := by
  have hdet := hinv.hdet
  have hhi_k := hinv.hi
  intro j
  induction j with
  | zero =>
    intro hj; rw [pow_zero, Nat.sub_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    let p := a + (q - 1 - (j + 1))
    have hp1 : p + 1 = a + (q - 1 - j) := by dsimp [p]; omega
    have hlov := hinv.hlov p (by dsimp [p]; omega) (by dsimp [p]; omega)
    have hstepQ : gsSqQ R p (by dsimp [p]; omega) ≤ (287 / 200 : ℚ) * gsSqQ R (p + 1) (by dsimp [p]; omega) :=
      hlov.trans (mul_le_mul_of_nonneg_right ha287 (bStar_props R hdet (p + 1) (by dsimp [p]; omega)).2.1.le)
    have hstepR : gsSqR R p ≤ (287 / 200 : ℝ) * gsSqR R (p + 1) := by
      rw [gsSqR_eq R (by dsimp [p]; omega), gsSqR_eq R (by dsimp [p]; omega)]
      have hcast := (Rat.cast_le (K := ℝ)).mpr hstepQ
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hcast
    have hgp : 0 < gsSqR R p := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hgp1 : 0 < gsSqR R (p + 1) := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hgl : 0 < gsSqR R (a + (q - 1)) := gsSqR_pos R hdet (by omega)
    have hdiv_step : (200 / 287 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (p + 1)) ≤ gsSqR R (a + (q - 1)) / gsSqR R p := by
      rw [show (200 / 287 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (p + 1)) =
          gsSqR R (a + (q - 1)) / ((287 / 200 : ℝ) * gsSqR R (p + 1)) by field_simp]
      exact div_le_div_of_nonneg_left hgl.le hgp hstepR
    rw [← hp1] at hprev
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hprev (by norm_num)).trans hdiv_step

/-- Inner loop of `lbl_fp_direct_run` (`3088..3099`) on pure-LLL blocks `2 ≤ stop - a ≤ 23`
(with `q ≤ 21 → nodeCapLLL21`, `q = 22 → nodeCapLLL22`, `q = 23 → nodeCapLLL23`) and caller-supplied lower bound `bD_min`. -/
private theorem run_drun_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (R_snap : Fin k → Fin k → Int)
    {mode a stop rep ret sp sp_chk lo hi kap : Nat} {Cg Sg bD_min : ℚ} {frs : Fin 5 → SDBoundaries}
    (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hrep_kap : (rep = 0 → kap = 999) ∧ (rep = 1 → kap = 953))
    (hlo_def : (sp = 0 → lo = 0) ∧ (0 < sp → lo = (frs 0).base))
    (hhi_def : (sp = 0 → hi = k) ∧ (0 < sp → hi = (frs 0).stop))
    (hlo_a : lo ≤ a) (hq2 : 2 ≤ stop - a) (hq23 : stop - a ≤ 23) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hret : 4096 + 4 * ret < 2 ^ 64) (hsp_le : sp_chk ≤ sp)
    (hdisj : StackDisjoint mode a stop sp_chk frs)
    (hbD_lb : ∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
      PrefixSpanEqB R_snap Rf lo (by omega) → PrefixSpanEqB R_snap Rf hi hhi_k →
      bD_min ≤ (bD (gramMat Rf) (if mode = 0 then a + 1 else stop - 1) : ℚ)) :
    let nc := if stop - a ≤ 21 then nodeCapLLL21 else if stop - a ≤ 22 then nodeCapLLL22 else nodeCapLLL23
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (954 : ℚ) ^ rem * (bD (gramMat R) (if mode = 0 then a + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem * bD_min →
      F0Snap R_snap R sp lo hi Cg p.alpha →
      SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_drun_lp) →
      s.getReg .x10 = BitVec.ofNat 64 mode →
      s.getReg .x11 = BitVec.ofNat 64 a →
      s.getReg .x12 = BitVec.ofNat 64 stop →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay sp frs s →
      SDThresh dlay sp (stop - a) kap s →
      rdW s (dlay.db + 232) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (dlay.db + 240) = BitVec.ofNat 64 rep →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (passed : Bool) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          (if rep = 0 then 25 + (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)
           else 25 + (rem + 1) * (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc))
          (if rep = 0 then 25 + (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)
           else 25 + (rem + 1) * (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        sf.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay sp frs sf ∧
        MemExcept s sf (DirectStepMod dlay) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
        F0Snap R_snap Rf sp lo hi Cg p.alpha ∧
        PrefixSpanEqB R Rf lo (by omega) ∧
        PrefixSpanEqB R Rf hi hhi_k ∧
        (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
        (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        DirtyTrack dlay (kap + 1) 1000 sp_chk frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ a ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ a ∨ stop ≤ m ∨ m = if mode = 0 then a + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (passed = false → (mode = 0 → PrimalCleanFP (10 * kap - 1) 10000 Rf a stop) ∧ (mode = 1 → DualCleanFP (10 * kap - 1) 10000 Rf a stop)) ∧
        (passed = true → rep = 0 ∧ (1000 : Int) * bD (gramMat Rf) (if mode = 0 then a + 1 else stop - 1) < ((kap + 1 : Nat) : Int) * bD (gramMat R) (if mode = 0 then a + 1 else stop - 1)) ∧
        (rep = 1 → (mode = 0 → PrimalCleanFP 9529 10000 Rf a stop) ∧ (mode = 1 → DualCleanFP 9529 10000 Rf a stop)) ∧
        (rep = 0 → mode = 0 → PrimalBlockCE R Rf a stop) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro nc
  have hstop : stop ≤ k := le_trans hstop_hi hhi_k
  have hdb_lt := dlay.db_lt_pow64
  have hdb26r := dlay.dbHdr_ok.toRead.word (show 26 < 62 by decide)
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 62 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 62 by decide)
  have hdb29r := dlay.dbHdr_ok.toRead.word (show 29 < 62 by decide)
  have hdb30r := dlay.dbHdr_ok.toRead.word (show 30 < 62 by decide)
  have hdone : ∀ (se : State),
      se.pc = BitVec.ofNat 64 (4096 + 4 * lbl_drun_done) →
      FPRegs dlay.toFPLayout se →
      rdW se (dlay.db + 232) = BitVec.ofNat 64 (4096 + 4 * ret) →
      ∃ sf : State, GuardedRunsLe regions se sf 19 19 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧ sf.mem = se.mem ∧ FPRegs dlay.toFPLayout sf ∧
        sf.getReg .x10 = se.getReg .x10 := by
    intro se hpce hregse hrae
    obtain ⟨e1, re1, hpce1, hme1, hregse1, hx5e1, hre1⟩ := call_load_db dlay (idx := 3097) (by omega) hpce dec_3097
      (pc_jal_bwd (idx := 3097) (off := 2092392) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregse
    obtain ⟨e2, re2, hpce2, hme2, hx1e2, hre2⟩ := step_ld_ex (idx := 3098) (addr := dlay.db + 232) (by omega) hpce1 dec_3098
      (by rw [hx5e1, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hdb29r.1 hdb29r.2.1 hdb29r.2.2 (by decide)
    obtain ⟨e3, re3, hpce3, hme3, hre3⟩ := step_ret_ex (idx := 3099) (target := ret) (by omega) hpce2 dec_3099
      (by rw [hx1e2, rdW_of_mem_eq hme1, hrae]) hret
    exact ⟨e3, ((re1.thenDo (GuardedRunsLe.of_exact re2)).thenDo (GuardedRunsLe.of_exact re3)).mono (by omega) (by omega),
      hpce3, hme3.trans (hme2.trans hme1),
      FPRegs.of_sregs (fun r hr => (hre3 r).trans (hre2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregse1,
      (hre3 .x10).trans ((hre2 .x10 (by decide)).trans (hre1 .x10 (by decide) (by decide) (by decide)))⟩
  have hnot_ds_232 : ¬ DirectStepMod dlay (dlay.db + 232) :=
    not_directStepMod_ctrl dlay (by omega) (by omega) (by unfold InRange; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
  have hnot_ds_240 : ¬ DirectStepMod dlay (dlay.db + 240) :=
    not_directStepMod_ctrl dlay (by omega) (by omega) (by unfold InRange; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
  intro rem
  induction rem with
  | zero =>
    intro R MU D s hpow hsnap hlat hinv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exfalso
    have hge := hbD_lb R hinv.hdet hsnap.hpref_lo hsnap.hpref_hi
    simp at hpow; linarith
  | succ rem' ih =>
    intro R MU D s hpow hsnap hlat hinv hgsR hrowsR hpc hx10 hx11 hx12 hregs hst hstk hkap hra_w hrep_w hB hD hMU
    -- Build pure-LLL ChernoffProfile (`q ≤ 21` -> `nodeCapLLL21`, `q = 22` -> `nodeCapLLL22`, `q = 23` -> `nodeCapLLL23`)
    have hprof : (∃ ch : RMChernoffProfile (stop - a)
          (if mode = 0 then (fun j => gsSqR R (a + j) / gsSqR R a)
           else (fun j => gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j)))),
        ch.nodeUB ≤ nc ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < stop - a, gsLoBound (stop - a) ≤
        if mode = 0 then gsSqR R (a + j) / gsSqR R a
        else gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j))) := by
      dsimp only [nc]
      by_cases hq21 : stop - a ≤ 21
      · simp only [hq21, ↓reduceIte]
        rcases hmode with rfl | rfl
        · simp only [ite_true]
          exact hA.hlll_prof21 (stop - a) _ hq2 hq21
            (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
            (lll_gsRatio_ge_200_287 hinv hA.halpha_287_200 hlo_a (by omega))
        · simp only [show (1 : Nat) ≠ 0 by decide, ite_false]
          exact hA.hlll_prof21 (stop - a) _ hq2 hq21
            (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
            (lll_dualGsRatio_ge_200_287 hinv hA.halpha_287_200 hlo_a (by omega))
      · by_cases hq22 : stop - a ≤ 22
        · simp only [hq21, hq22, ↓reduceIte]
          rcases hmode with rfl | rfl
          · simp only [ite_true]
            exact hA.hlll_prof22 (stop - a) _ hq2 hq22
              (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
              (lll_gsRatio_ge_200_287 hinv hA.halpha_287_200 hlo_a (by omega))
          · simp only [show (1 : Nat) ≠ 0 by decide, ite_false]
            exact hA.hlll_prof22 (stop - a) _ hq2 hq22
              (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
              (lll_dualGsRatio_ge_200_287 hinv hA.halpha_287_200 hlo_a (by omega))
        · simp only [hq21, hq22, ↓reduceIte]
          rcases hmode with rfl | rfl
          · simp only [ite_true]
            exact hA.hlll_prof23 (stop - a) _ hq2 hq23
              (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
              (lll_gsRatio_ge_200_287 hinv hA.halpha_287_200 hlo_a (by omega))
          · simp only [show (1 : Nat) ≠ 0 by decide, ite_false]
            exact hA.hlll_prof23 (stop - a) _ hq2 hq23
              (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
              (lll_dualGsRatio_ge_200_287 hinv hA.halpha_287_200 hlo_a (by omega))
    -- 3088: JAL x1, lbl_fp_direct_step (ret = 3089)
    obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ := step_jal_ex (idx := 3088) (target := lbl_fp_direct_step) (by omega) hpc dec_3088
      (pc_jal_bwd (idx := 3088) (off := 2096588) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hregs1 : FPRegs dlay.toFPLayout s1 :=
      FPRegs.of_sregs (fun r hr => hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
    obtain ⟨s2, passed, R1, MU1, D1, r2, hpc2, hx10_2, hregs2, hst2, hstk2, hmem2, hmode2, ha2, hstop2,
        hlat1, hinv1, hsnap1, hplo1, hphi1, hlt1, hge1, hgs1, hrows1, hdt1, hsod1, hbD1, hclean1, hpass1, hB2, hD2, hMU2⟩ :=
      run_fp_direct_step dlay p B0 hA R_snap R MU D hmode hlo_def hhi_def hlo_a hq2 (by omega) hstop_hi hhi_k
        hCg_ge hCg_le hSg1 hSg_le hCS (by omega) hsp_le hdisj hsnap hlat hinv hgsR hrowsR
        (rmChernoffProfileProvider_of_unclamped hprof.1) hprof.2 hpc1 hx1_1 ((hr1 .x10 (by decide)).trans hx10) ((hr1 .x11 (by decide)).trans hx11)
        ((hr1 .x12 (by decide)).trans hx12) hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
        (hkap.of_rdW_eq (rdW_of_mem_eq hm1 _))
        (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
        (fun i j hi_lt hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi_lt hij)
    have hmem_s_2 : MemExcept s s2 (DirectStepMod dlay) := (MemExcept.of_mem_eq hm1 _).trans hmem2
    have hdt_s_2 : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R R1 s s2 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm1 _) hdt1
    have hra_2 : rdW s2 (dlay.db + 232) = BitVec.ofNat 64 (4096 + 4 * ret) := (hmem_s_2 _ (by omega) hnot_ds_232).trans hra_w
    have hrep_2 : rdW s2 (dlay.db + 240) = BitVec.ofNat 64 rep := (hmem_s_2 _ (by omega) hnot_ds_240).trans hrep_w
    cases passed
    · -- Clean (`passed = false`): 3089 BEQ taken -> lbl_drun_done
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_beq_ex (idx := 3089) (target := lbl_drun_done) (by omega) hpc2 dec_3089
        (Or.inl ⟨by rw [hx10_2, getReg_x0]; rfl, pc_branch_fwd (idx := 3089) (off := 32) (target := 3097) (by decide) (by omega)⟩)
      obtain ⟨sf, rf, hpcf, hmf, hregsf, hx10f⟩ := hdone s3 hpc3 (FPRegs.of_sregs (fun r _ => hr3 r) hregs2) ((rdW_of_mem_eq hm3 _).trans hra_2)
      have hm_2_f : sf.mem = s2.mem := hmf.trans hm3
      have hmem_s_f : MemExcept s sf (DirectStepMod dlay) := hmem_s_2.trans (MemExcept.of_mem_eq hm_2_f _)
      have hdt_s_f : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R R1 s sf :=
        dirtyTrack_of_mem_right hdt_s_2 (fun _ _ => rdW_of_mem_eq hm_2_f _)
      obtain ⟨hR1_eq, hcl0, hcl1⟩ := hclean1 rfl
      have hcy_cl : 1 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc + (1 + 19) ≤
          (if rep = 0 then 25 + (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)
           else 25 + (rem' + 1 + 1) * (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)) := by
        split_ifs
        · omega
        · have h1 : 1 * (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc) ≤
              (rem' + 1 + 1) * (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc) := Nat.mul_le_mul_right _ (by omega)
          omega
      refine ⟨sf, false, R1, MU1, D1, (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo ((GuardedRunsLe.of_exact r3).thenDo rf)).mono hcy_cl hcy_cl,
        hpcf, hx10f.trans ((hr3 .x10).trans hx10_2), hregsf, sdStatic_of_loopMod hst (hmem_s_f.mono fun _ => directStepMod_to_sdLoopMod dlay),
        hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f, hlat1, hinv1, hsnap1, hplo1, hphi1, hlt1, hge1, hgs1, hrows1, hdt_s_f, hsod1, hbD1,
        fun _ => by rw [hR1_eq]; exact ⟨hcl0, hcl1⟩, fun h => Bool.noConfusion h,
        fun hr1 => by
          have hk953 : kap = 953 := hrep_kap.2 hr1
          subst hk953; rw [hR1_eq]; exact ⟨hcl0, hcl1⟩,
        fun hr0 hm0 => by
          have hk992 : kap = 999 := hrep_kap.1 hr0
          subst hk992; rw [hR1_eq]; exact primalBlockCE_of_clean hinv.hdet (hcl0 hm0),
        fun r c hr hc => by rw [getS_of_mem_eq hm_2_f]; exact hB2 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm_2_f]; exact hD2 j hj,
        fun i j hi_lt hij => by rw [getS_of_mem_eq hm_2_f]; exact hMU2 i j hi_lt hij⟩
    · -- Progress (`passed = true`): 3089 not taken -> check rep at 3090..3092
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_beq_ex (idx := 3089) (target := 3090) (by omega) hpc2 dec_3089
        (Or.inr ⟨by rw [hx10_2, getReg_x0]; decide, rfl⟩)
      obtain ⟨s4, r4, hpc4, hm4, hregs4, hx5_4, hr4⟩ := call_load_db dlay (idx := 3090) (by omega) hpc3 dec_3090
        (pc_jal_bwd (idx := 3090) (off := 2092420) (target := 1907) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hr3 r) hregs2)
      obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (idx := 3091) (addr := dlay.db + 240) (by omega) hpc4 dec_3091
        (by rw [hx5_4, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
        hdb30r.1 hdb30r.2.1 hdb30r.2.2 (by decide)
      have hm5_2 : s5.mem = s2.mem := hm5.trans (hm4.trans hm3)
      have hregs5 : FPRegs dlay.toFPLayout s5 :=
        FPRegs.of_sregs (fun r hr => hr5 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs4
      have hx6_5v : s5.getReg .x6 = BitVec.ofNat 64 rep := by rw [hx6_5, rdW_of_mem_eq (hm4.trans hm3), hrep_2]
      have hx10_5v : s5.getReg .x10 = BitVec.ofNat 64 1 :=
        (hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide) (by decide) (by decide)).trans ((hr3 .x10).trans hx10_2))
      rcases hrep with rfl | rfl
      · -- `rep = 0`: exit immediately to `lbl_drun_done`!
        obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_beq_ex (idx := 3092) (target := lbl_drun_done) (by omega) hpc5 dec_3092
          (Or.inl ⟨by simp [hx6_5v, getReg_x0], pc_branch_fwd (idx := 3092) (off := 20) (target := 3097) (by decide) (by omega)⟩)
        obtain ⟨sf, rf, hpcf, hmf, hregsf, hx10f⟩ := hdone s6 hpc6 (FPRegs.of_sregs (fun r _ => hr6 r) hregs5) ((rdW_of_mem_eq (hm6.trans hm5_2) _).trans hra_2)
        have hm_2_f : sf.mem = s2.mem := hmf.trans (hm6.trans hm5_2)
        have hmem_s_f : MemExcept s sf (DirectStepMod dlay) := hmem_s_2.trans (MemExcept.of_mem_eq hm_2_f _)
        have hdt_s_f : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R R1 s sf :=
          dirtyTrack_of_mem_right hdt_s_2 (fun _ _ => rdW_of_mem_eq hm_2_f _)
        have hrun_all := ((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo
          (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo rf
        have hcy_r0 : 1 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc + 1 + 17 + 1 + 1 + 19 ≤
            (if (0 : Nat) = 0 then 25 + (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)
             else 25 + (rem' + 1 + 1) * (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)) := by
          simp only [ite_true]; omega
        exact ⟨sf, true, R1, MU1, D1, hrun_all.mono hcy_r0 hcy_r0, hpcf, hx10f.trans ((hr6 .x10).trans hx10_5v), hregsf,
          sdStatic_of_loopMod hst (hmem_s_f.mono fun _ => directStepMod_to_sdLoopMod dlay),
          hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f, hlat1, hinv1, hsnap1, hplo1, hphi1, hlt1, hge1, hgs1, hrows1,
          hdt_s_f, hsod1, hbD1,
          fun h => Bool.noConfusion h, fun _ => ⟨rfl, (hpass1 rfl).1⟩,
          fun h => by omega, fun _ hm0 => primalBlockCE_of_postMin hinv.hdet ((hpass1 rfl).2 hm0),
          fun r c hr hc => by rw [getS_of_mem_eq hm_2_f]; exact hB2 r c hr hc,
          fun j hj => by rw [getS_of_mem_eq hm_2_f]; exact hD2 j hj,
          fun i j hi_lt hij => by rw [getS_of_mem_eq hm_2_f]; exact hMU2 i j hi_lt hij⟩
      · -- `rep = 1`: reload mode/a/stop, jump back to `lbl_drun_lp`, apply `ih`!
        obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_beq_ex (idx := 3092) (target := 3093) (by omega) hpc5 dec_3092
          (Or.inr ⟨by rw [hx6_5v, getReg_x0]; decide, rfl⟩)
        have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 dlay.db := (hr6 .x5).trans ((hr5 .x5 (by decide)).trans hx5_4)
        obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_ld_ex (idx := 3093) (addr := dlay.db + 208) (by omega) hpc6 dec_3093
          (by rw [hx5_6, show (208 : BitVec 12) = BitVec.ofNat 12 208 from rfl, bv64_add_sext12_nat (by decide)])
          hdb26r.1 hdb26r.2.1 hdb26r.2.2 (by decide)
        obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_ld_ex (idx := 3094) (addr := dlay.db + 216) (by omega) hpc7 dec_3094
          (by rw [hr7 .x5 (by decide), hx5_6, show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
          hdb27r.1 hdb27r.2.1 hdb27r.2.2 (by decide)
        obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_ld_ex (idx := 3095) (addr := dlay.db + 224) (by omega) hpc8 dec_3095
          (by rw [hr8 .x5 (by decide), hr7 .x5 (by decide), hx5_6, show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
          hdb28r.1 hdb28r.2.1 hdb28r.2.2 (by decide)
        obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_j_ex (regions := regions) (idx := 3096) (target := lbl_drun_lp) (by omega) hpc9 dec_3096
          (pc_jal_bwd (idx := 3096) (off := 2097120) (target := 3088) (by decide) (by decide) (by omega) (by omega))
        have hm10_2 : s10.mem = s2.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_2))))
        have hregs10 : FPRegs dlay.toFPLayout s10 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr10 r).trans ((hr9 r hne.2.2).trans ((hr8 r hne.2.1).trans ((hr7 r hne.1).trans (hr6 r))))) hregs5
        -- Strict potential drop on `bD[tgt]`!
        have hkap_953 : kap = 953 := hrep_kap.2 rfl
        have hpow_next : (954 : ℚ) ^ rem' * (bD (gramMat R1) (if mode = 0 then a + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem' * bD_min := by
          have hdropI : (1000 : Int) * bD (gramMat R1) (if mode = 0 then a + 1 else stop - 1) <
              (954 : Int) * bD (gramMat R) (if mode = 0 then a + 1 else stop - 1) := by
            have := (hpass1 rfl).1; rwa [hkap_953] at this
          have hdrop : (1000 : ℚ) * (bD (gramMat R1) (if mode = 0 then a + 1 else stop - 1) : ℚ) <
              (954 : ℚ) * (bD (gramMat R) (if mode = 0 then a + 1 else stop - 1) : ℚ) := by exact_mod_cast hdropI
          have hmul := mul_lt_mul_of_pos_left hdrop (by positivity : (0 : ℚ) < (954 : ℚ) ^ rem')
          have hL : (954 : ℚ) ^ rem' * ((1000 : ℚ) * (bD (gramMat R1) (if mode = 0 then a + 1 else stop - 1) : ℚ)) =
              (1000 : ℚ) * ((954 : ℚ) ^ rem' * (bD (gramMat R1) (if mode = 0 then a + 1 else stop - 1) : ℚ)) := by ring
          have hR : (954 : ℚ) ^ rem' * ((954 : ℚ) * (bD (gramMat R) (if mode = 0 then a + 1 else stop - 1) : ℚ)) =
              (954 : ℚ) ^ (rem' + 1) * (bD (gramMat R) (if mode = 0 then a + 1 else stop - 1) : ℚ) := by rw [pow_succ]; ring
          have h1000 : (1000 : ℚ) ^ (rem' + 1) * bD_min = (1000 : ℚ) * ((1000 : ℚ) ^ rem' * bD_min) := by rw [pow_succ']; ring
          linarith
        have hkap10 : SDThresh dlay sp (stop - a) kap s10 :=
          hkap.of_rdW_eq (by rw [rdW_of_mem_eq hm10_2, hmem_s_2 _ (by omega) (not_directStepMod_db288 dlay)])
        obtain ⟨sf, passedf, Rf, MUf, Df, rf, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf,
            hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl_p, hpass_p, hcl_f, hce_f, hBf, hDf, hMUf⟩ :=
          ih R1 MU1 D1 s10 hpow_next hsnap1 hlat1 hinv1 hgs1 hrows1 hpc10
            ((hr10 .x10).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans (by rw [hx10_7, rdW_of_mem_eq (hm6.trans hm5_2), hmode2]))))
            ((hr10 .x11).trans ((hr9 .x11 (by decide)).trans (by rw [hx11_8, rdW_of_mem_eq (hm7.trans (hm6.trans hm5_2)), ha2])))
            ((hr10 .x12).trans (by rw [hx12_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans hm5_2))), hstop2]))
            hregs10 (sdStatic_of_mem_eq hst2 hm10_2) (hasSDStack_of_mem_eq hstk2 hm10_2) hkap10
            ((rdW_of_mem_eq hm10_2 _).trans hra_2) ((rdW_of_mem_eq hm10_2 _).trans hrep_2)
            (fun r c hr hc => by rw [getS_of_mem_eq hm10_2]; exact hB2 r c hr hc)
            (fun j hj => by rw [getS_of_mem_eq hm10_2]; exact hD2 j hj)
            (fun i j hi_lt hij => by rw [getS_of_mem_eq hm10_2]; exact hMU2 i j hi_lt hij)
        have hdt_s_10 : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R R1 s s10 :=
          dirtyTrack_of_mem_right hdt_s_2 (fun _ _ => rdW_of_mem_eq hm10_2 _)
        have hdt_all : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R Rf s sf := by
          intro slot hsl
          obtain ⟨h1a, h0a⟩ := hdt_s_10 slot hsl
          obtain ⟨h1b, h0b⟩ := hdtf slot hsl
          refine ⟨fun h => h1b (h1a h), fun h0 => ?_⟩
          rcases h0a h0 with ⟨hz1, hsp1⟩ | ⟨h1_1, r, hr, hbd, hdrop1⟩
          · rcases h0b hz1 with ⟨hz2, hsp2⟩ | ⟨h1_2, r, hr, hbd, hdrop2⟩
            · exact Or.inl ⟨hz2, fun r hr hbd => ⟨(hsp2 r hr hbd).1.trans (hsp1 r hr hbd).1, (hsp1 r hr hbd).2.trans (hsp2 r hr hbd).2⟩⟩
            · exact Or.inr ⟨h1_2, r, hr, hbd, by rwa [(hsp1 r hr hbd).1] at hdrop2⟩
          · refine Or.inr ?_
            have hd_fr := (hdisj slot hsl).1
            set tgt := if mode = 0 then a + 1 else stop - 1
            have htgt_in : a < tgt ∧ tgt < stop := by dsimp [tgt]; rcases hmode with rfl | rfl <;> simp <;> omega
            have hdrop_of_le : ∀ m, bD (gramMat Rf) m ≤ bD (gramMat R1) m →
                ((1000 : Nat) : Int) * bD (gramMat R1) m < ((kap + 1 : Nat) : Int) * bD (gramMat R) m →
                ((1000 : Nat) : Int) * bD (gramMat Rf) m < ((kap + 1 : Nat) : Int) * bD (gramMat R) m := fun m hle hlt =>
              lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by decide)) hlt
            rcases hbd with rfl | rfl | rfl | ⟨hcut2047, hblt, hrlt⟩
            · exact ⟨h1b h1_1, (frs slot).base, hr, Or.inl rfl, hdrop_of_le _ (hbDf (frs slot).base hr hd_fr.1) hdrop1⟩
            · exact ⟨h1b h1_1, (frs slot).cut, hr, Or.inr (Or.inl rfl), hdrop_of_le _ (hbDf (frs slot).cut hr hd_fr.2.1) hdrop1⟩
            · exact ⟨h1b h1_1, (frs slot).stop, hr, Or.inr (Or.inr (Or.inl rfl)), hdrop_of_le _ (hbDf (frs slot).stop hr hd_fr.2.2) hdrop1⟩
            · have hdrop_t : ((1000 : Nat) : Int) * bD (gramMat R1) tgt < ((kap + 1 : Nat) : Int) * bD (gramMat R) tgt := by
                have h := (hpass1 rfl).1; simpa [tgt] using h
              have hle_t := hbDf tgt (by omega) (Or.inr (Or.inr rfl))
              by_cases htgt_in_fr : (frs slot).base < tgt ∧ tgt < (frs slot).stop
              · exact ⟨h1b h1_1, tgt, by omega, Or.inr (Or.inr (Or.inr ⟨hcut2047, htgt_in_fr.1, htgt_in_fr.2⟩)), hdrop_of_le tgt hle_t hdrop_t⟩
              · rcases hd_fr.1 with hb1 | hb2 | hb3
                · rcases hd_fr.2.2 with hs1 | hs2 | hs3
                  · exact ⟨h1b h1_1, r, hr, Or.inr (Or.inr (Or.inr ⟨hcut2047, hblt, hrlt⟩)), hdrop_of_le r (hbDf r hr (Or.inl (by omega))) hdrop1⟩
                  · exact absurd ⟨by omega, by omega⟩ htgt_in_fr
                  · exact ⟨h1b h1_1, tgt, by omega, Or.inr (Or.inr (Or.inl hs3.symm)), hdrop_of_le tgt hle_t hdrop_t⟩
                · exact ⟨h1b h1_1, r, hr, Or.inr (Or.inr (Or.inr ⟨hcut2047, hblt, hrlt⟩)), hdrop_of_le r (hbDf r hr (Or.inr (Or.inl (by omega)))) hdrop1⟩
                · exact ⟨h1b h1_1, tgt, by omega, Or.inl hb3.symm, hdrop_of_le tgt hle_t hdrop_t⟩
        have hcy_iter : 1 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc + 1 + 17 + 1 + 1 + 1 + 1 + 1 + 1 ≤
            40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc := by omega
        have hrun_iter : GuardedRunsLe regions s s10 (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)
            (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc) :=
          ((((((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo
            (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
            (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).mono hcy_iter hcy_iter
        have hcy_rec : (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc) +
            (25 + (rem' + 1) * (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)) ≤
            25 + (rem' + 1 + 1) * (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc) := by ring_nf; omega
        simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at rf ⊢
        refine ⟨sf, passedf, Rf, MUf, Df, (hrun_iter.thenDo rf).mono hcy_rec hcy_rec, hpcf, hx10f, hregsf, hstf, hstkf,
          (hmem_s_2.trans (MemExcept.of_mem_eq hm10_2 _)).trans hmemf, hlatf, hinvf, hsnapf,
          hplo1.trans hplof, hphi1.trans hphif,
          fun r hr => (hltf r hr).trans (hlt1 r hr), fun r hr hrk => (hgef r hr hrk).trans (hge1 r hr hrk),
          hgsf, hrowsf, hdt_all, ?_, ?_, hcl_p,
          fun hp => absurd (hpass_p hp).1 (by decide), fun _ => hcl_f rfl, fun hr0 => absurd hr0 (by decide), hBf, hDf, hMUf⟩
        · intro m hm houter
          rcases hsod1 m hm houter with ⟨heq1, hsp1⟩ | hdrop1
          · rcases hsodf m hm houter with ⟨heq2, hsp2⟩ | hdrop2
            · exact Or.inl ⟨heq2.trans heq1, hsp1.trans hsp2⟩
            · exact Or.inr (by rwa [heq1] at hdrop2)
          · exact Or.inr (by
              have hle := hbDf m hm (by rcases houter with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
              have hmul : (10000 : Int) * bD (gramMat Rf) m ≤ (10000 : Int) * bD (gramMat R1) m := by linarith
              exact lt_of_le_of_lt (by simpa using hmul) hdrop1)
        · intro m hm hcase; exact (hbDf m hm hcase).trans (hbD1 m hm hcase)

/-- **Complete Verified `fp_direct_run` (`3085..3099`)** for pure-LLL Level-0 blocks `2 ≤ stop - a ≤ 23`
(with `q ≤ 21 → nodeCapLLL21`, `q = 22 → nodeCapLLL22`, `q = 23 → nodeCapLLL23`) and caller-supplied `fuel` + `bD_min`. -/
theorem run_fp_direct_run {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (R_snap R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode a stop rep ret sp sp_chk lo hi fuel kap : Nat} {Cg Sg bD_min : ℚ} {frs : Fin 5 → SDBoundaries} {s : State}
    (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hrep_kap : (rep = 0 → kap = 999) ∧ (rep = 1 → kap = 953))
    (hlo_def : (sp = 0 → lo = 0) ∧ (0 < sp → lo = (frs 0).base))
    (hhi_def : (sp = 0 → hi = k) ∧ (0 < sp → hi = (frs 0).stop))
    (hlo_a : lo ≤ a) (hq2 : 2 ≤ stop - a) (hq23 : stop - a ≤ 23) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hret : 4096 + 4 * ret < 2 ^ 64) (hsp_le : sp_chk ≤ sp)
    (hdisj : StackDisjoint mode a stop sp_chk frs)
    (hsnap : F0Snap R_snap R sp lo hi Cg p.alpha)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha)
    (hgsR : ∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0)
    (hrowsR : ∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2)
    (hpow_init : (954 : ℚ) ^ fuel * (bD (gramMat R) (if mode = 0 then a + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ fuel * bD_min)
    (hbD_lb : ∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
      PrefixSpanEqB R_snap Rf lo (by omega) → PrefixSpanEqB R_snap Rf hi hhi_k →
      bD_min ≤ (bD (gramMat Rf) (if mode = 0 then a + 1 else stop - 1) : ℚ))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_direct_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 a)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hkap : SDThresh dlay sp (stop - a) kap s)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU_mem : ∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (passed : Bool) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cyDirectRun k (stop - a) maxSwaps BuP BuD fuel (if stop - a ≤ 21 then nodeCapLLL21 else if stop - a ≤ 22 then nodeCapLLL22 else nodeCapLLL23) rep)
        (cyDirectRun k (stop - a) maxSwaps BuP BuD fuel (if stop - a ≤ 21 then nodeCapLLL21 else if stop - a ≤ 22 then nodeCapLLL22 else nodeCapLLL23) rep) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay sp frs sf ∧
      MemExcept s sf (DirectRunMod dlay) ∧
      SameRowLat Rf B0 ∧
      FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
      F0Snap R_snap Rf sp lo hi Cg p.alpha ∧
      PrefixSpanEqB R Rf lo (by omega) ∧
      PrefixSpanEqB R Rf hi hhi_k ∧
      (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
      (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay (kap + 1) 1000 sp_chk frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ a ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ a ∨ stop ≤ m ∨ m = if mode = 0 then a + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (passed = false → (mode = 0 → PrimalCleanFP (10 * kap - 1) 10000 Rf a stop) ∧ (mode = 1 → DualCleanFP (10 * kap - 1) 10000 Rf a stop)) ∧
      (passed = true → rep = 0 ∧ (1000 : Int) * bD (gramMat Rf) (if mode = 0 then a + 1 else stop - 1) < ((kap + 1 : Nat) : Int) * bD (gramMat R) (if mode = 0 then a + 1 else stop - 1)) ∧
      (rep = 1 → (mode = 0 → PrimalCleanFP 9529 10000 Rf a stop) ∧ (mode = 1 → DualCleanFP 9529 10000 Rf a stop)) ∧
      (rep = 0 → mode = 0 → PrimalBlockCE R Rf a stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb29 := dlay.dbHdr_ok.word (show 29 < 62 by decide)
  have hdb30 := dlay.dbHdr_ok.word (show 30 < 62 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1⟩ := call_load_db dlay (idx := 3085) (by omega) hpc dec_3085
    (pc_jal_bwd (idx := 3085) (off := 2092440) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs
  obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 3086) (addr := dlay.db + 232) (by omega) hpc1 dec_3086
    (by rw [hx5_1, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hdb29.1 hdb29.2.1 hdb29.2.2
  obtain ⟨s3, r3, hpc3, hsd3_eq, hsd3_ne, hr3⟩ := step_sd_ex (idx := 3087) (addr := dlay.db + 240) (by omega) hpc2 dec_3087
    (by rw [hr2 .x5, hx5_1, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hdb30.1 hdb30.2.1 hdb30.2.2
  have hmem_s_3 : MemExcept s s3 (fun addr => addr = dlay.db + 232 ∨ addr = dlay.db + 240) := fun addr ha hne => by
    rw [hsd3_ne addr ha (fun h => hne (Or.inr h)), hsd2_ne addr ha (fun h => hne (Or.inl h)), rdW_of_mem_eq hm1]
  have hmem_s_3_dr : MemExcept s s3 (DirectRunMod dlay) := hmem_s_3.mono fun _ h => Or.inr h
  have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r _ => (hr3 r).trans (hr2 r)) hregs1
  have hst3 : SDStatic dlay s3 := sdStatic_of_loopMod hst (hmem_s_3_dr.mono fun _ => directRunMod_to_sdLoopMod dlay)
  have hstk3 : HasSDStack dlay sp frs s3 := hasSDStack_of_directRunMod hstk hmem_s_3_dr
  have hkap3 : SDThresh dlay sp (stop - a) kap s3 :=
    hkap.of_rdW_eq (hmem_s_3 _ (by omega) (by omega))
  have hlt_db_disj : ∀ addr < dlay.db, ¬ (addr = dlay.db + 232 ∨ addr = dlay.db + 240) := fun _ hlt h => by rcases h with h|h <;> omega
  obtain ⟨sf, passed, Rf, MUf, Df, rf, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf,
      hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl_p, hpass_p, hcl_f, hce_f, hBf, hDf, hMUf⟩ :=
    run_drun_lp dlay p B0 hA R_snap hmode hrep hrep_kap hlo_def hhi_def hlo_a hq2 hq23 hstop_hi hhi_k
      hCg_ge hCg_le hSg1 hSg_le hCS hret hsp_le hdisj hbD_lb
      fuel R MU D s3 hpow_init hsnap hlat hinv hgsR hrowsR hpc3
      ((hr3 .x10).trans ((hr2 .x10).trans ((hr1 .x10 (by decide) (by decide) (by decide)).trans hx10)))
      ((hr3 .x11).trans ((hr2 .x11).trans ((hr1 .x11 (by decide) (by decide) (by decide)).trans hx11)))
      ((hr3 .x12).trans ((hr2 .x12).trans ((hr1 .x12 (by decide) (by decide) (by decide)).trans hx12)))
      hregs3 hst3 hstk3 hkap3
      (by rw [hsd3_ne _ (by omega) (by omega), hsd2_eq, hr1 .x1 (by decide) (by decide) (by decide), hra])
      (by rw [hsd3_eq, hr2 .x13, hr1 .x13 (by decide) (by decide) (by decide), hx13])
      (fun r c hr hc => (getS_congr fun l hl => hmem_s_3 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db_disj _ (by
        have he := dlay.enumEnd_eq
        have hc1 : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
          have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
          have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
          have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
          omega
        have hr1 : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
        simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans (hB_mem r c hr hc))
      (fun j hj => (getS_congr fun l hl => hmem_s_3 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega) (hlt_db_disj _ (by
        have he := dlay.enumEnd_eq
        have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
        have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
        simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase]; omega))).trans (hD_mem j hj))
      (fun i j hi_lt hij => (getS_congr fun l hl => hmem_s_3 _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega) (hlt_db_disj _ (by
        have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt (by omega : i < k) hij
        have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
        have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
        simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega))).trans (hMU_mem i j hi_lt hij))
  have hdt_s_f : DirtyTrack dlay (kap + 1) 1000 sp_chk frs R Rf s sf :=
    dirtyTrack_of_mem_left (fun slot _ => hmem_s_3 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega)
      (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)) hdtf
  have hrun_all := (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo rf)
  exact ⟨sf, passed, Rf, MUf, Df, hrun_all.mono (by unfold cyDirectRun; split_ifs <;> omega) (by unfold cyDirectRun; split_ifs <;> omega),
    hpcf, hx10f, hregsf, hstf, hstkf, hmem_s_3_dr.trans (hmemf.mono fun _ h => Or.inl h),
    hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdt_s_f, hsodf, hbDf, hcl_p, hpass_p, hcl_f, hce_f, hBf, hDf, hMUf⟩

-- =====================================================================
-- 8. One-Sided `F[0]`-Local Potential Fuel Helpers (`edge_only_1s`)
-- =====================================================================

/-- One-sided `F[0]`-local 1-boundary fuel when `m = lo + 1 ∨ m = hi - 1` (`(m-lo)*(hi-m) ≤ 159`). -/
def fuel1Edge : Nat := 1234

/-- One-sided `F[0]`-local 1-boundary fuel for arbitrary `m ∈ [lo, hi]` (`(m-lo)*(hi-m) ≤ 6400`). -/
def fuel1Mid : Nat := 49624

/-- One-sided `F[0]`-local 3-boundary fuel for top-level `L5` (`b1 = lo, b3 = hi, (b2-lo)*(hi-b2) ≤ 2480`). -/
def fuel3Top : Nat := 19250

/-- One-sided `F[0]`-local 3-boundary fuel when `b1 = lo ∨ b3 = hi` (`d1 + d2 + d3 ≤ 12800`). -/
def fuel3Edge : Nat := 99248

/-- One-sided `F[0]`-local 3-boundary fuel for arbitrary `b1, b2, b3 ∈ [lo, hi]` (`d1 + d2 + d3 ≤ 19200`). -/
def fuel3Mid : Nat := 148872

private theorem ratio_31_4_lt : ((954 : ℚ) / 1000) ^ 31 * ((287 : ℚ) / 200) ^ 4 < 1 := by norm_num
private theorem ratio_24_3_lt : ((954 : ℚ) / 1000) ^ 24 * ((287 : ℚ) / 200) ^ 3 < 1 := by norm_num

theorem ratio_mul4_lt (q r : Nat) (hq : 0 < q) :
    ((954 : ℚ) / 1000) ^ (31 * q + r) * ((287 : ℚ) / 200) ^ (4 * q) < 1 := by
  have h1 : (((954 : ℚ) / 1000) ^ 31 * ((287 : ℚ) / 200) ^ 4) ^ q < 1 :=
    pow_lt_one₀ (by positivity) ratio_31_4_lt (by omega)
  have hrem : ((954 : ℚ) / 1000) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have heq : ((954 : ℚ) / 1000) ^ (31 * q + r) * ((287 : ℚ) / 200) ^ (4 * q) =
      ((954 : ℚ) / 1000) ^ r * (((954 : ℚ) / 1000) ^ 31 * ((287 : ℚ) / 200) ^ 4) ^ q := by
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
  rw [heq]
  have hpos : (0 : ℚ) < (((954 : ℚ) / 1000) ^ 31 * ((287 : ℚ) / 200) ^ 4) ^ q := by positivity
  nlinarith

private theorem ratio_159_lt : ((954 : ℚ) / 1000) ^ fuel1Edge * ((287 : ℚ) / 200) ^ 159 < 1 := by
  have h39 : (((954 : ℚ) / 1000) ^ 31 * ((287 : ℚ) / 200) ^ 4) ^ 39 < 1 :=
    pow_lt_one₀ (by positivity) ratio_31_4_lt (by decide)
  have h24 : ((954 : ℚ) / 1000) ^ 24 * ((287 : ℚ) / 200) ^ 3 < 1 := ratio_24_3_lt
  have h1 : ((954 : ℚ) / 1000) ^ 1 ≤ 1 := by norm_num
  have heq : ((954 : ℚ) / 1000) ^ fuel1Edge * ((287 : ℚ) / 200) ^ 159 =
      ((954 : ℚ) / 1000) ^ 1 *
        (((954 : ℚ) / 1000) ^ 31 * ((287 : ℚ) / 200) ^ 4) ^ 39 *
        (((954 : ℚ) / 1000) ^ 24 * ((287 : ℚ) / 200) ^ 3) := by
    unfold fuel1Edge; rw [mul_pow, ← pow_mul, ← pow_mul]
    have h954 : ((954 : ℚ) / 1000) ^ 1234 = ((954 : ℚ) / 1000) ^ 1 * ((954 : ℚ) / 1000) ^ (31 * 39) * ((954 : ℚ) / 1000) ^ 24 := by
      rw [show 1234 = 1 + 31 * 39 + 24 by decide, pow_add, pow_add]
    have h287 : ((287 : ℚ) / 200) ^ 159 = ((287 : ℚ) / 200) ^ (4 * 39) * ((287 : ℚ) / 200) ^ 3 := by
      rw [show 159 = 4 * 39 + 3 by decide, pow_add]
    rw [h954, h287]; ring
  rw [heq]
  have hp1 : (0 : ℚ) < (((954 : ℚ) / 1000) ^ 31 * ((287 : ℚ) / 200) ^ 4) ^ 39 := by positivity
  have hp2 : (0 : ℚ) < ((954 : ℚ) / 1000) ^ 24 * ((287 : ℚ) / 200) ^ 3 := by positivity
  nlinarith

theorem f0Snap_bD_local_bound_gen {k sp lo hi m d fuel : Nat} {Cg alpha : ℚ}
    {R_snap R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hlo_m : lo ≤ m) (hm_hi : m ≤ hi) (hhi_k : hi ≤ k)
    (hd : (m - lo) * (hi - m) ≤ d)
    (hrat : ((954 : ℚ) / 1000) ^ fuel * ((287 : ℚ) / 200) ^ d < 1)
    (hsnap : F0Snap R_snap R sp lo hi Cg alpha)
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) :
    ∃ bD_min : ℚ,
      (954 : ℚ) ^ fuel * (bD (gramMat R) m : ℚ) < (1000 : ℚ) ^ fuel * bD_min ∧
      (∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
        PrefixSpanEqB R_snap Rf lo (by omega) → PrefixSpanEqB R_snap Rf hi hhi_k →
        bD_min ≤ (bD (gramMat Rf) m : ℚ)) := by
  have ha1 : 1 ≤ alpha := hinv.halpha_ge
  have ha287 : alpha ≤ 287 / 200 := hinv.halpha_le
  have ha_pos : (0 : ℚ) < alpha ^ d := pow_pos (by linarith) d
  have hpos_R : (0 : ℚ) < (bD (gramMat R) m : ℚ) := by
    exact_mod_cast bD_gram_pos R hinv.hdet (by omega : m ≤ k)
  refine ⟨(bD (gramMat R) m : ℚ) / alpha ^ d, ?_, ?_⟩
  · have h1000_pos : (0 : ℚ) < (1000 : ℚ) ^ fuel := by positivity
    rw [div_pow] at hrat
    have hmul_lt : (954 : ℚ) ^ fuel * ((287 : ℚ) / 200) ^ d < (1000 : ℚ) ^ fuel := by
      have := mul_lt_mul_of_pos_right hrat h1000_pos
      have heq : (954 : ℚ) ^ fuel / (1000 : ℚ) ^ fuel * ((287 : ℚ) / 200) ^ d * (1000 : ℚ) ^ fuel =
          (954 : ℚ) ^ fuel * ((287 : ℚ) / 200) ^ d := by field_simp [h1000_pos.ne']
      linarith
    have ha_le : alpha ^ d ≤ ((287 : ℚ) / 200) ^ d := pow_le_pow_left₀ (by linarith) ha287 d
    have hstep1 : (954 : ℚ) ^ fuel * alpha ^ d < (1000 : ℚ) ^ fuel :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha_le (by positivity)) hmul_lt
    have hstep2 := mul_lt_mul_of_pos_right hstep1 (div_pos hpos_R ha_pos)
    have hL : (954 : ℚ) ^ fuel * alpha ^ d * ((bD (gramMat R) m : ℚ) / alpha ^ d) =
        (954 : ℚ) ^ fuel * (bD (gramMat R) m : ℚ) := by field_simp [ha_pos.ne']
    linarith
  · intro Rf hdetf hplof hphif
    have hlo := bD_block_local_lower hinv.hdet hdetf hlo_m hm_hi hhi_k
      (hsnap.hpref_lo.symm.trans hplof) (hsnap.hpref_hi.symm.trans hphif) ha1
      (fun j hlo_j hj1 => hinv.hlov j hj1 (by omega))
    have hpos_f : (0 : ℚ) < (bD (gramMat Rf) m : ℚ) := by
      exact_mod_cast bD_gram_pos Rf hdetf (by omega : m ≤ k)
    have hlo_d : (bD (gramMat R) m : ℚ) ≤ alpha ^ d * (bD (gramMat Rf) m : ℚ) :=
      hlo.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha1 hd) hpos_f.le)
    rw [div_le_iff₀ ha_pos]; linarith

theorem f0Snap_bD3_local_bound_gen {k sp lo hi b1 b2 b3 d fuel : Nat} {Cg alpha : ℚ}
    {R_snap R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hb1 : lo ≤ b1 ∧ b1 ≤ hi) (hb2 : lo ≤ b2 ∧ b2 ≤ hi) (hb3 : lo ≤ b3 ∧ b3 ≤ hi) (hhi_k : hi ≤ k)
    (hd : (b1 - lo) * (hi - b1) + (b2 - lo) * (hi - b2) + (b3 - lo) * (hi - b3) ≤ d)
    (hrat : ((954 : ℚ) / 1000) ^ fuel * ((287 : ℚ) / 200) ^ d < 1)
    (hsnap : F0Snap R_snap R sp lo hi Cg alpha)
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) :
    ∃ bD3_min : ℚ,
      (954 : ℚ) ^ fuel * ((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) <
        (1000 : ℚ) ^ fuel * bD3_min ∧
      (∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
        PrefixSpanEqB R_snap Rf lo (by omega) → PrefixSpanEqB R_snap Rf hi hhi_k →
        bD3_min ≤ ((bD (gramMat Rf) b1 * bD (gramMat Rf) b2 * bD (gramMat Rf) b3 : Int) : ℚ)) := by
  have ha1 : 1 ≤ alpha := hinv.halpha_ge
  have ha287 : alpha ≤ 287 / 200 := hinv.halpha_le
  have ha_pos : (0 : ℚ) < alpha ^ d := pow_pos (by linarith) d
  have hp1 : (0 : ℚ) < (bD (gramMat R) b1 : ℚ) := by exact_mod_cast bD_gram_pos R hinv.hdet (by omega)
  have hp2 : (0 : ℚ) < (bD (gramMat R) b2 : ℚ) := by exact_mod_cast bD_gram_pos R hinv.hdet (by omega)
  have hp3 : (0 : ℚ) < (bD (gramMat R) b3 : ℚ) := by exact_mod_cast bD_gram_pos R hinv.hdet (by omega)
  have hprod_pos : (0 : ℚ) < ((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) := by
    push_cast; exact mul_pos (mul_pos hp1 hp2) hp3
  refine ⟨((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) / alpha ^ d, ?_, ?_⟩
  · have h1000_pos : (0 : ℚ) < (1000 : ℚ) ^ fuel := by positivity
    rw [div_pow] at hrat
    have hmul_lt : (954 : ℚ) ^ fuel * ((287 : ℚ) / 200) ^ d < (1000 : ℚ) ^ fuel := by
      have := mul_lt_mul_of_pos_right hrat h1000_pos
      have heq : (954 : ℚ) ^ fuel / (1000 : ℚ) ^ fuel * ((287 : ℚ) / 200) ^ d * (1000 : ℚ) ^ fuel =
          (954 : ℚ) ^ fuel * ((287 : ℚ) / 200) ^ d := by field_simp [h1000_pos.ne']
      linarith
    have ha_le : alpha ^ d ≤ ((287 : ℚ) / 200) ^ d := pow_le_pow_left₀ (by linarith) ha287 d
    have hstep1 : (954 : ℚ) ^ fuel * alpha ^ d < (1000 : ℚ) ^ fuel :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha_le (by positivity)) hmul_lt
    have hstep2 := mul_lt_mul_of_pos_right hstep1 (div_pos hprod_pos ha_pos)
    have hL : (954 : ℚ) ^ fuel * alpha ^ d *
        (((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) / alpha ^ d) =
        (954 : ℚ) ^ fuel * ((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) := by
      field_simp [ha_pos.ne']
    linarith
  · intro Rf hdetf hplof hphif
    have hlo1 : ∀ m, lo ≤ m → m ≤ hi →
        (bD (gramMat R) m : ℚ) ≤ alpha ^ ((m - lo) * (hi - m)) * (bD (gramMat Rf) m : ℚ) := fun m h1 h2 =>
      bD_block_local_lower hinv.hdet hdetf h1 h2 hhi_k
        (hsnap.hpref_lo.symm.trans hplof) (hsnap.hpref_hi.symm.trans hphif) ha1
        (fun j hlo_j hj1 => hinv.hlov j hj1 (by omega))
    have hl1 := hlo1 b1 hb1.1 hb1.2
    have hl2 := hlo1 b2 hb2.1 hb2.2
    have hl3 := hlo1 b3 hb3.1 hb3.2
    have hf1 : (0 : ℚ) < (bD (gramMat Rf) b1 : ℚ) := by exact_mod_cast bD_gram_pos Rf hdetf (by omega)
    have hf2 : (0 : ℚ) < (bD (gramMat Rf) b2 : ℚ) := by exact_mod_cast bD_gram_pos Rf hdetf (by omega)
    have hf3 : (0 : ℚ) < (bD (gramMat Rf) b3 : ℚ) := by exact_mod_cast bD_gram_pos Rf hdetf (by omega)
    rw [div_le_iff₀ ha_pos]; push_cast
    have h12 := mul_le_mul hl1 hl2 hp2.le (by positivity)
    have h123 := mul_le_mul h12 hl3 hp3.le (by positivity)
    have hpow : alpha ^ ((b1 - lo) * (hi - b1)) * alpha ^ ((b2 - lo) * (hi - b2)) * alpha ^ ((b3 - lo) * (hi - b3)) ≤
        alpha ^ d := by
      rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ ha1 hd
    have heq : (alpha ^ ((b1 - lo) * (hi - b1)) * (bD (gramMat Rf) b1 : ℚ)) *
        (alpha ^ ((b2 - lo) * (hi - b2)) * (bD (gramMat Rf) b2 : ℚ)) *
        (alpha ^ ((b3 - lo) * (hi - b3)) * (bD (gramMat Rf) b3 : ℚ)) =
        (alpha ^ ((b1 - lo) * (hi - b1)) * alpha ^ ((b2 - lo) * (hi - b2)) * alpha ^ ((b3 - lo) * (hi - b3))) *
        ((bD (gramMat Rf) b1 : ℚ) * (bD (gramMat Rf) b2 : ℚ) * (bD (gramMat Rf) b3 : ℚ)) := by ring
    have hstep := mul_le_mul_of_nonneg_right hpow (mul_pos (mul_pos hf1 hf2) hf3).le
    linarith

private theorem prod_le_6400 {lo hi m : Nat} (h1 : lo ≤ m) (h2 : m ≤ hi) (hw : hi - lo ≤ 160) :
    (m - lo) * (hi - m) ≤ 6400 := by
  have ha : 4 * ((m - lo) * (hi - m)) ≤ (hi - lo) ^ 2 := by
    have haZ : (4 : Int) * (((m - lo : Nat) : Int) * ((hi - m : Nat) : Int)) ≤ ((hi - lo : Nat) : Int) ^ 2 := by
      have hsum : ((m - lo : Nat) : Int) + ((hi - m : Nat) : Int) = ((hi - lo : Nat) : Int) := by omega
      nlinarith [sq_nonneg (((m - lo : Nat) : Int) - ((hi - m : Nat) : Int))]
    exact_mod_cast haZ
  have hb : (hi - lo) ^ 2 ≤ 160 ^ 2 := Nat.pow_le_pow_left hw 2
  omega

theorem f0Snap_bD_edge_bound {k sp lo hi m : Nat} {Cg alpha : ℚ}
    {R_snap R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hsp : 0 < sp) (hlo_m : lo ≤ m) (hm_hi : m ≤ hi) (hhi_k : hi ≤ k)
    (hedge : m = lo + 1 ∨ m = hi - 1)
    (hsnap : F0Snap R_snap R sp lo hi Cg alpha)
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) :
    ∃ bD_min : ℚ,
      (954 : ℚ) ^ fuel1Edge * (bD (gramMat R) m : ℚ) < (1000 : ℚ) ^ fuel1Edge * bD_min ∧
      (∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
        PrefixSpanEqB R_snap Rf lo (by omega) → PrefixSpanEqB R_snap Rf hi hhi_k →
        bD_min ≤ (bD (gramMat Rf) m : ℚ)) :=
  f0Snap_bD_local_bound_gen hlo_m hm_hi hhi_k
    (by
      have hw := hsnap.hwidth hsp
      rcases hedge with rfl | rfl
      · rw [show lo + 1 - lo = 1 by omega, one_mul]; omega
      · by_cases hhi0 : hi = 0
        · subst hhi0; simp
        · rw [show hi - (hi - 1) = 1 by omega, mul_one]; omega)
    ratio_159_lt hsnap hinv

theorem f0Snap_bD_mid_bound {k sp lo hi m : Nat} {Cg alpha : ℚ}
    {R_snap R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hsp : 0 < sp) (hlo_m : lo ≤ m) (hm_hi : m ≤ hi) (hhi_k : hi ≤ k)
    (hsnap : F0Snap R_snap R sp lo hi Cg alpha)
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) :
    ∃ bD_min : ℚ,
      (954 : ℚ) ^ fuel1Mid * (bD (gramMat R) m : ℚ) < (1000 : ℚ) ^ fuel1Mid * bD_min ∧
      (∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
        PrefixSpanEqB R_snap Rf lo (by omega) → PrefixSpanEqB R_snap Rf hi hhi_k →
        bD_min ≤ (bD (gramMat Rf) m : ℚ)) :=
  f0Snap_bD_local_bound_gen hlo_m hm_hi hhi_k
    (prod_le_6400 hlo_m hm_hi (hsnap.hwidth hsp))
    (by simpa [fuel1Mid] using ratio_mul4_lt 1600 24 (by decide)) hsnap hinv

theorem f0Snap_bD3_top_bound {k sp lo hi b2 : Nat} {Cg alpha : ℚ}
    {R_snap R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hb2 : lo ≤ b2 ∧ b2 ≤ hi) (hhi_k : hi ≤ k)
    (hd : (b2 - lo) * (hi - b2) ≤ 2480)
    (hsnap : F0Snap R_snap R sp lo hi Cg alpha)
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) :
    ∃ bD3_min : ℚ,
      (954 : ℚ) ^ fuel3Top * ((bD (gramMat R) lo * bD (gramMat R) b2 * bD (gramMat R) hi : Int) : ℚ) <
        (1000 : ℚ) ^ fuel3Top * bD3_min ∧
      (∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
        PrefixSpanEqB R_snap Rf lo (by omega) → PrefixSpanEqB R_snap Rf hi hhi_k →
        bD3_min ≤ ((bD (gramMat Rf) lo * bD (gramMat Rf) b2 * bD (gramMat Rf) hi : Int) : ℚ)) :=
  f0Snap_bD3_local_bound_gen ⟨le_rfl, by omega⟩ hb2 ⟨by omega, le_rfl⟩ hhi_k
    (by simp only [Nat.sub_self, zero_mul, mul_zero, zero_add, add_zero]; exact hd)
    (by simpa [fuel3Top] using ratio_mul4_lt 620 30 (by decide)) hsnap hinv

theorem f0Snap_bD3_edge_bound {k sp lo hi b1 b2 b3 : Nat} {Cg alpha : ℚ}
    {R_snap R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hsp : 0 < sp) (hb1 : lo ≤ b1 ∧ b1 ≤ hi) (hb2 : lo ≤ b2 ∧ b2 ≤ hi) (hb3 : lo ≤ b3 ∧ b3 ≤ hi)
    (hhi_k : hi ≤ k) (hpin : b1 = lo ∨ b3 = hi)
    (hsnap : F0Snap R_snap R sp lo hi Cg alpha)
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) :
    ∃ bD3_min : ℚ,
      (954 : ℚ) ^ fuel3Edge * ((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) <
        (1000 : ℚ) ^ fuel3Edge * bD3_min ∧
      (∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
        PrefixSpanEqB R_snap Rf lo (by omega) → PrefixSpanEqB R_snap Rf hi hhi_k →
        bD3_min ≤ ((bD (gramMat Rf) b1 * bD (gramMat Rf) b2 * bD (gramMat Rf) b3 : Int) : ℚ)) :=
  f0Snap_bD3_local_bound_gen (d := 12800) hb1 hb2 hb3 hhi_k
    (by
      have hw := hsnap.hwidth hsp
      have h1 := prod_le_6400 hb1.1 hb1.2 hw
      have h2 := prod_le_6400 hb2.1 hb2.2 hw
      have h3 := prod_le_6400 hb3.1 hb3.2 hw
      rcases hpin with rfl | rfl <;> simp only [Nat.sub_self, zero_mul, mul_zero] <;> omega)
    (by simpa [fuel3Edge] using ratio_mul4_lt 3200 48 (by decide)) hsnap hinv

theorem f0Snap_bD3_mid_bound {k sp lo hi b1 b2 b3 : Nat} {Cg alpha : ℚ}
    {R_snap R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hsp : 0 < sp) (hb1 : lo ≤ b1 ∧ b1 ≤ hi) (hb2 : lo ≤ b2 ∧ b2 ≤ hi) (hb3 : lo ≤ b3 ∧ b3 ≤ hi)
    (hhi_k : hi ≤ k)
    (hsnap : F0Snap R_snap R sp lo hi Cg alpha)
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) :
    ∃ bD3_min : ℚ,
      (954 : ℚ) ^ fuel3Mid * ((bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 : Int) : ℚ) <
        (1000 : ℚ) ^ fuel3Mid * bD3_min ∧
      (∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
        PrefixSpanEqB R_snap Rf lo (by omega) → PrefixSpanEqB R_snap Rf hi hhi_k →
        bD3_min ≤ ((bD (gramMat Rf) b1 * bD (gramMat Rf) b2 * bD (gramMat Rf) b3 : Int) : ℚ)) :=
  f0Snap_bD3_local_bound_gen (d := 19200) hb1 hb2 hb3 hhi_k
    (by
      have hw := hsnap.hwidth hsp
      have h1 := prod_le_6400 hb1.1 hb1.2 hw
      have h2 := prod_le_6400 hb2.1 hb2.2 hw
      have h3 := prod_le_6400 hb3.1 hb3.2 hw
      omega)
    (by simpa [fuel3Mid] using ratio_mul4_lt 4800 72 (by decide)) hsnap hinv

end HermiteSVP.Gen
