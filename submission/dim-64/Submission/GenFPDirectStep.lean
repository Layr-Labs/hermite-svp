import Submission.GenFPLLL
import Submission.FPEnumChernoff128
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
     with a caller-supplied `ChernoffProfile q gsRatio` (`c ≤ 45`, `fZ 0 ≤ 11 / 10`, `nodeUB ≤ nodeCap`).
   - Exact `ChernoffProfile` transport from exact `gsRatio` to fixed-point `D (a+j)/D a` (or
     `fpDualDQ / fpDualDQ 0`) with `+0.1%` node overhead (`fpNodeUB nodeCap := (1001 * nodeCap + 999) / 1000`).
   - If `1000 * bestRem ≥ 999 * D_ref` (`x10 = 0`): basis unchanged, certifies `PrimalCleanFP 9989 10000`
     (mode 0) or `DualCleanFP 9989 10000` (mode 1).
   - If `1000 * bestRem < 999 * D_ref` (`x10 = 1`): runs `euclid` + `mark_dirty(tgt)` + `fplll_run`,
     certifying `1000 * bD'[tgt] < 993 * bD[tgt]`, `DirtyTrack dlay 1999 2000 sp_chk`, `SpanOrDropB 9916 10000`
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
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 2 → SDBoundaries}
    {B0 B1 : Fin k → Fin k → Int} {s0 s1 s2 : State}
    (heq : ∀ slot : Fin 2, slot.val < sp → rdW s1 (dlay.frameDirty slot.val) = rdW s0 (dlay.frameDirty slot.val))
    (h12 : DirtyTrack dlay num den sp frs B0 B1 s1 s2) :
    DirtyTrack dlay num den sp frs B0 B1 s0 s2 := fun slot hsl => by
  have h := h12 slot hsl
  have e := heq slot hsl
  exact ⟨fun h1 => h.1 (e.trans h1), fun h0 => h.2 (e.trans h0)⟩

theorem dirtyTrack_of_mem_right {regions : MemoryRegions} {k inL outL num den sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 2 → SDBoundaries}
    {B0 B1 : Fin k → Fin k → Int} {s0 s1 s2 : State}
    (h01 : DirtyTrack dlay num den sp frs B0 B1 s0 s1)
    (heq : ∀ slot : Fin 2, slot.val < sp → rdW s2 (dlay.frameDirty slot.val) = rdW s1 (dlay.frameDirty slot.val)) :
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

/-- Transport a `ChernoffProfile q gsRatio` (`ch.c ≤ 45`, `ch.fZ 0 ≤ 11 / 10`) across a `10^-6`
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

/-- Split-threshold numerator: `2046/2047` for top-level `q > 38`, `2031/2047` (`397/400` drop) for `q ≤ 38`. -/
def thNum (q : Nat) : Nat := if 38 < q then 2046 else 2031

/-- Split Cohn–Elkies slack factor matching `thNum`: `1000000/999509` for `L > 38`, `10000/9919` for `L ≤ 38`. -/
noncomputable def primalCEFactor (L : Nat) : ℝ :=
  if 38 < L then (1000000 / 999509 : ℝ) else (10000 / 9919 : ℝ)

/-- Unified Cohn–Elkies post-step bound for `2 ≤ stop - a ≤ 64`. -/
def PrimalBlockCE {k : Nat} (R R' : Fin k → Fin k → ℤ) (a stop : Nat) : Prop :=
  a + 2 ≤ stop → stop ≤ k → stop - a ≤ 106 →
    (bD (gramMat R') (a + 1) : ℝ) ≤
      (primalCEFactor (stop - a) * (gammaBarRatCE106 (stop - a) : ℝ)) *
        (bD (gramMat R) a : ℝ) ^ ((((stop - a : Nat) : ℝ) - 1) / ((stop - a : Nat) : ℝ)) *
        (bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / ((stop - a : Nat) : ℝ))

/-- Post-insertion primal minimizer certificate on `[a, stop')`: extends cleanly across trimmed
tail coordinates `[stop', stop)` and directly implies `PrimalBlockCE`! -/
def PrimalPostMin {k : Nat} (B Bf : Fin k → Fin k → ℤ) (a stop' : Nat) : Prop :=
  ∃ gs1 : ℝ, 0 < gs1 ∧
    (bD (gramMat Bf) (a + 1) : ℝ) ≤ (bD (gramMat B) a : ℝ) * gs1 ∧
    gs1 ≤ gsSqR B a ∧
    (∀ (ha : a < stop') (hstop : stop' ≤ k) (z : Nat → ℤ), (∃ t < stop' - a, z t ≠ 0) →
      (999509 : ℝ) * gs1 ≤ (1000000 : ℝ) * (fpProjQForm B a (stop' - a) (by omega) z : ℝ))

/-- Extend `PrimalPostMin B Bf a stop'` to `[a, stop)` when every trimmed `j ∈ [stop', stop)`
satisfies `(999509/1000000) * gsSqR B a ≤ gsSqR B j`! -/
theorem primalPostMin_extend_of_trim {k a stop' stop : Nat} {B Bf : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of B).det ≠ 0) (ha' : a < stop') (hle : stop' ≤ stop) (hstop : stop ≤ k)
    (hpm : PrimalPostMin B Bf a stop')
    (htrim : ∀ j, stop' ≤ j → j < stop → (999509 / 1000000 : ℝ) * gsSqR B a ≤ gsSqR B j) :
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
`num * gs1 ≤ den * fpProjQForm B a (stop - a) z` for all nonzero `z`! -/
theorem primalBlockCE_of_gs1_gen {k a stop : Nat} {B Bf : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of B).det ≠ 0) (gs1 num den : ℝ) (hnum : 0 < num) (hden : 0 < den)
    (hfac : den / num ≤ primalCEFactor (stop - a))
    (hbD_le : (bD (gramMat Bf) (a + 1) : ℝ) ≤ (bD (gramMat B) a : ℝ) * gs1)
    (hmin : ∀ (ha : a < stop) (hstop : stop ≤ k) (z : Nat → ℤ), (∃ t < stop - a, z t ≠ 0) →
      num * gs1 ≤ den * (fpProjQForm B a (stop - a) (by omega) z : ℝ)) :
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
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular106 hL1 hL96 M hupper hdiag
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
  have hgs1_le : gs1 ≤ (primalCEFactor L * (gammaBarRatCE106 L : ℝ)) *
      ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) := by
    have hm := hmin (by omega) hstop z hnz
    have h1 : gs1 ≤ (den / num) * (fpProjQForm B a L (by dsimp [L]; omega) z : ℝ) := by
      have h' := div_le_div_of_nonneg_right hm hnum.le
      rw [mul_div_cancel_left₀ _ hnum.ne', mul_div_right_comm] at h'; exact h'
    have h2 : (den / num) * ((gammaBarRatCE106 L : ℝ) *
        ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) ≤
        (primalCEFactor L * (gammaBarRatCE106 L : ℝ)) *
          ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (gammaBarRatCE106_pos_real (by omega) hL96).le)
        (Real.rpow_nonneg (div_nonneg (by exact_mod_cast (bD_gram_pos B hdet hstop).le) (by exact_mod_cast (bD_gram_pos B hdet (by omega)).le)) _)
    exact (h1.trans (mul_le_mul_of_nonneg_left hv_le (div_nonneg hden.le hnum.le))).trans h2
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
    _ ≤ (bD (gramMat B) a : ℝ) * ((primalCEFactor L * (gammaBarRatCE106 L : ℝ)) *
          ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hgs1_le hpos_a.le
    _ = (primalCEFactor L * (gammaBarRatCE106 L : ℝ)) *
          ((bD (gramMat B) a : ℝ) * ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) := by ring
    _ = (primalCEFactor L * (gammaBarRatCE106 L : ℝ)) *
          (bD (gramMat B) a : ℝ) ^ (((L : ℝ) - 1) / (L : ℝ)) * (bD (gramMat B) stop : ℝ) ^ ((1 : ℝ) / (L : ℝ)) := by
        rw [hrpow_eq]; ring

theorem primalBlockCE_of_clean_lo {k a stop : Nat} {B : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of B).det ≠ 0) (hle38 : stop - a ≤ 38) (hcl : PrimalCleanFP 9919 10000 B a stop) :
    PrimalBlockCE B B a stop := by
  intro ha2 hstop hL96
  refine primalBlockCE_of_gs1_gen hdet (gsSqR B a) 9919 10000 (by norm_num) (by norm_num)
    (by unfold primalCEFactor; rw [if_neg (by omega)]) ?_ ?_ ha2 hstop hL96
  · rw [gsSqR_eq B (by omega), gsSqQ_eq_bD_div B hdet (by omega)]
    have hpos_a : (0 : ℝ) < (bD (gramMat B) a : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
    push_cast; rw [mul_div_cancel₀ _ hpos_a.ne']
  · intro ha hst z hnz
    rw [gsSqR_eq B (by omega)]
    exact_mod_cast hcl ha hst z hnz

theorem primalBlockCE_of_clean_hi {k a stop : Nat} {B : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of B).det ≠ 0) (hcl : PrimalCleanFP 999509 1000000 B a stop) :
    PrimalBlockCE B B a stop := by
  intro ha2 hstop hL96
  refine primalBlockCE_of_gs1_gen hdet (gsSqR B a) 999509 1000000 (by norm_num) (by norm_num)
    (by unfold primalCEFactor; split_ifs <;> norm_num) ?_ ?_ ha2 hstop hL96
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
  exact primalBlockCE_of_gs1_gen hdet gs1 999509 1000000 (by norm_num) (by norm_num)
    (by unfold primalCEFactor; split_ifs <;> norm_num) hbD_le hmin

/-- When Level-2 Tail-Trim trims ALL the way down to `cut = a + 38` (with `PrimalCleanFP 9919 10000`
on `[a, cut)` and `(999509/1000000) * gsSqR a ≤ gsSqR j` on `[cut, stop)`), we STILL get full
`PrimalBlockCE B B a stop` because `(10000/9919) * γ_38 < γ_39 ≤ γ_L`! -/
theorem primalBlockCE_of_trim_cut38 {k a cut stop : Nat} {B : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of B).det ≠ 0) (hcut : cut = a + 38) (hgt : cut < stop) (hstop : stop ≤ k)
    (hcl : PrimalCleanFP 9919 10000 B a cut)
    (htrim : ∀ j, cut ≤ j → j < stop → (999509 / 1000000 : ℝ) * gsSqR B a ≤ gsSqR B j) :
    PrimalBlockCE B B a stop := by
  intro ha2 hst hL106
  let L := stop - a
  have hL_gt38 : 38 < L := by dsimp [L]; omega
  have hce38 := primalBlockCE_of_clean_lo hdet (by omega : cut - a ≤ 38) hcl (by omega) (by omega) (by omega)
  have hcut_sub : cut - a = 38 := by omega
  rw [hcut_sub] at hce38
  have hpos_a : (0 : ℝ) < (bD (gramMat B) a : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hpos_c : (0 : ℝ) < (bD (gramMat B) cut : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hpos_s : (0 : ℝ) < (bD (gramMat B) stop : ℝ) := by exact_mod_cast bD_gram_pos B hdet hstop
  have hgs_pos : 0 < gsSqR B a := gsSqR_pos B hdet (by omega)
  let C : ℝ := (10000 / 9919 : ℝ) * (gammaBarRatCE106 38 : ℝ)
  have hC_pos : 0 < C := mul_pos (by norm_num) (gammaBarRatCE106_pos_real (by decide) (by decide))
  have hC_ge_trim : (1000000 / 999509 : ℝ) ≤ C := by
    dsimp only [C]; unfold gammaBarRatCE106 gammaBarCENum106 gammaBarCENum96 gammaBarCENum64 gammaBarCENum; norm_num
  have hC_le_L : C ≤ primalCEFactor L * (gammaBarRatCE106 L : ℝ) := by
    have h39 : C ≤ (gammaBarRatCE106 39 : ℝ) := by
      dsimp only [C]; unfold gammaBarRatCE106 gammaBarCENum106 gammaBarCENum96 gammaBarCENum64 gammaBarCENum; norm_num
    have hmono : (gammaBarRatCE106 39 : ℝ) ≤ (gammaBarRatCE106 L : ℝ) := by
      exact_mod_cast gammaBarRatCE106_mono (by decide) (by omega) hL106
    have hfac : (1 : ℝ) ≤ primalCEFactor L := by unfold primalCEFactor; split_ifs <;> norm_num
    have hg_nn : 0 ≤ (gammaBarRatCE106 L : ℝ) := (gammaBarRatCE106_pos_real (by omega) hL106).le
    calc C ≤ (gammaBarRatCE106 L : ℝ) := h39.trans hmono
      _ = 1 * (gammaBarRatCE106 L : ℝ) := (one_mul _).symm
      _ ≤ primalCEFactor L * (gammaBarRatCE106 L : ℝ) := mul_le_mul_of_nonneg_right hfac hg_nn
  -- 1. From `hce38`: `gsSqR B a ^ 38 ≤ C ^ 38 * (bD[cut] / bD[a])`
  have hgs_le_c : gsSqR B a ≤ C * ((bD (gramMat B) cut : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / 38) := by
    have hfac38 : primalCEFactor 38 = (10000 / 9919 : ℝ) := by unfold primalCEFactor; norm_num
    rw [hfac38] at hce38
    have hbD1 : (bD (gramMat B) (a + 1) : ℝ) = (bD (gramMat B) a : ℝ) * gsSqR B a := by
      rw [gsSqR_eq B (by omega), gsSqQ_eq_bD_div B hdet (by omega)]
      push_cast; rw [mul_div_cancel₀ _ hpos_a.ne']
    have hrpow_c : (bD (gramMat B) a : ℝ) ^ ((((38 : Nat) : ℝ) - 1) / ((38 : Nat) : ℝ)) *
        (bD (gramMat B) cut : ℝ) ^ ((1 : ℝ) / ((38 : Nat) : ℝ)) =
        (bD (gramMat B) a : ℝ) * ((bD (gramMat B) cut : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / 38) := by
      rw [Real.div_rpow hpos_c.le hpos_a.le]
      have ha_split : (bD (gramMat B) a : ℝ) =
          (bD (gramMat B) a : ℝ) ^ ((((38 : Nat) : ℝ) - 1) / ((38 : Nat) : ℝ)) * (bD (gramMat B) a : ℝ) ^ ((1 : ℝ) / 38) := by
        rw [← Real.rpow_add hpos_a]; norm_num
      have hne : (bD (gramMat B) a : ℝ) ^ ((1 : ℝ) / 38) ≠ 0 := (Real.rpow_pos_of_pos hpos_a _).ne'
      calc _ = (bD (gramMat B) a : ℝ) ^ ((((38 : Nat) : ℝ) - 1) / ((38 : Nat) : ℝ)) * (bD (gramMat B) cut : ℝ) ^ ((1 : ℝ) / 38) := by norm_num
        _ = ((bD (gramMat B) a : ℝ) ^ ((((38 : Nat) : ℝ) - 1) / ((38 : Nat) : ℝ)) * (bD (gramMat B) a : ℝ) ^ ((1 : ℝ) / 38)) *
              ((bD (gramMat B) cut : ℝ) ^ ((1 : ℝ) / 38) / (bD (gramMat B) a : ℝ) ^ ((1 : ℝ) / 38)) := by field_simp [hne]
        _ = (bD (gramMat B) a : ℝ) * ((bD (gramMat B) cut : ℝ) ^ ((1 : ℝ) / 38) / (bD (gramMat B) a : ℝ) ^ ((1 : ℝ) / 38)) := by rw [← ha_split]
    rw [hbD1, mul_assoc, hrpow_c] at hce38
    have hmul : (bD (gramMat B) a : ℝ) * gsSqR B a ≤
        (bD (gramMat B) a : ℝ) * (C * ((bD (gramMat B) cut : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / 38)) := by
      dsimp only [C]; linarith
    exact le_of_mul_le_mul_left hmul hpos_a
  have hpow38 : gsSqR B a ^ 38 ≤ C ^ 38 * ((bD (gramMat B) cut : ℝ) / (bD (gramMat B) a : ℝ)) := by
    have h1 := pow_le_pow_left₀ hgs_pos.le hgs_le_c 38
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (div_nonneg hpos_c.le hpos_a.le)] at h1
    simpa only [show ((1 : ℝ) / 38) * ((38 : Nat) : ℝ) = 1 by norm_num, Real.rpow_one] using h1
  -- 2. From `htrim`: `gsSqR B a ^ (stop - cut) ≤ C ^ (stop - cut) * (bD[stop] / bD[cut])`
  have htail_prod : gsSqR B a ^ (stop - cut) ≤ C ^ (stop - cut) * ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) cut : ℝ)) := by
    have hprod_eq : (bD (gramMat B) stop : ℝ) / (bD (gramMat B) cut : ℝ) =
        ∏ j ∈ Finset.Ico cut stop, gsSqR B j := by
      have hps := bD_eq_prod_gsSqQ B hdet hstop
      have hpc := bD_eq_prod_gsSqQ B hdet (by omega : cut ≤ k)
      have htoR : ∀ (m : Nat) (hm : m ≤ k),
          (∏ i : Fin m, gsSqQ B i.val (by omega)) =
          ∏ i ∈ Finset.range m, if hi : i < k then gsSqQ B i hi else 1 := fun m hm => by
        rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun i _ => by simp [show i.val < k by omega]
      have hsplitQ : (bD (gramMat B) stop : ℚ) = (bD (gramMat B) cut : ℚ) *
          ∏ j ∈ Finset.Ico cut stop, if hj : j < k then gsSqQ B j hj else 1 := by
        rw [hps, hpc, htoR stop hstop, htoR cut (by omega), ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
            Finset.prod_Ico_consecutive _ (Nat.zero_le cut) (by omega : cut ≤ stop)]
      have hsplitR : (bD (gramMat B) stop : ℝ) = (bD (gramMat B) cut : ℝ) * ∏ j ∈ Finset.Ico cut stop, gsSqR B j := by
        have hR := congrArg (Rat.cast (K := ℝ)) hsplitQ
        simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_prod] at hR
        rw [hR]; congr 1; refine Finset.prod_congr rfl fun j hj => ?_
        have hj2 : j < k := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hstop
        rw [dif_pos hj2, gsSqR_eq B hj2]
      rw [hsplitR, mul_div_cancel_left₀ _ hpos_c.ne']
    rw [hprod_eq]
    have hper : ∀ j ∈ Finset.Ico cut stop, gsSqR B a ≤ C * gsSqR B j := fun j hj => by
      have hj1 := (Finset.mem_Ico.mp hj).1; have hj2 := (Finset.mem_Ico.mp hj).2
      have htr := htrim j hj1 hj2
      have h1 : gsSqR B a ≤ (1000000 / 999509 : ℝ) * gsSqR B j := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hC_ge_trim (gsSqR_pos B hdet (by omega)).le)
    have hp : ∏ _j ∈ Finset.Ico cut stop, gsSqR B a ≤ ∏ j ∈ Finset.Ico cut stop, (C * gsSqR B j) :=
      Finset.prod_le_prod₀ (fun _ _ => hgs_pos.le) hper
    rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico] at hp
    exact hp
  -- 3. Combine: `gsSqR B a ^ L ≤ C ^ L * (bD[stop] / bD[a])` -> take `L`-th root!
  have hpowL : gsSqR B a ^ L ≤ C ^ L * ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) := by
    have hL_eq : L = 38 + (stop - cut) := by dsimp [L]; omega
    have hmul := mul_le_mul hpow38 htail_prod (pow_nonneg hgs_pos.le _)
      (mul_nonneg (pow_nonneg hC_pos.le _) (div_nonneg hpos_c.le hpos_a.le))
    rw [hL_eq, pow_add, pow_add]
    have hcancel : (C ^ 38 * ((bD (gramMat B) cut : ℝ) / (bD (gramMat B) a : ℝ))) *
        (C ^ (stop - cut) * ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) cut : ℝ))) =
        (C ^ 38 * C ^ (stop - cut)) * ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) := by
      field_simp [hpos_c.ne', hpos_a.ne']
    linarith only [hmul, hcancel]
  have hgs_le : gsSqR B a ≤ C * ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hrp := Real.rpow_le_rpow (pow_nonneg hgs_pos.le L) hpowL (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (L : ℝ))
    rw [← Real.rpow_natCast (gsSqR B a), ← Real.rpow_mul hgs_pos.le,
        mul_one_div_cancel hLpos.ne', Real.rpow_one,
        Real.mul_rpow (pow_nonneg hC_pos.le L) (div_nonneg hpos_s.le hpos_a.le),
        ← Real.rpow_natCast C, ← Real.rpow_mul hC_pos.le,
        mul_one_div_cancel hLpos.ne', Real.rpow_one] at hrp
    exact hrp
  have hgs_le2 : gsSqR B a ≤ (primalCEFactor L * (gammaBarRatCE106 L : ℝ)) *
      ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) :=
    hgs_le.trans (mul_le_mul_of_nonneg_right hC_le_L (Real.rpow_nonneg (div_nonneg hpos_s.le hpos_a.le) _))
  have hbD1 : (bD (gramMat B) (a + 1) : ℝ) = (bD (gramMat B) a : ℝ) * gsSqR B a := by
    rw [gsSqR_eq B (by omega), gsSqQ_eq_bD_div B hdet (by omega)]
    push_cast; rw [mul_div_cancel₀ _ hpos_a.ne']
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
  calc (bD (gramMat B) (a + 1) : ℝ) = (bD (gramMat B) a : ℝ) * gsSqR B a := hbD1
    _ ≤ (bD (gramMat B) a : ℝ) * ((primalCEFactor L * (gammaBarRatCE106 L : ℝ)) *
          ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hgs_le2 hpos_a.le
    _ = (primalCEFactor L * (gammaBarRatCE106 L : ℝ)) *
          ((bD (gramMat B) a : ℝ) * ((bD (gramMat B) stop : ℝ) / (bD (gramMat B) a : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) := by ring
    _ = (primalCEFactor L * (gammaBarRatCE106 L : ℝ)) *
          (bD (gramMat B) a : ℝ) ^ (((L : ℝ) - 1) / (L : ℝ)) * (bD (gramMat B) stop : ℝ) ^ ((1 : ℝ) / (L : ℝ)) := by
        rw [hrpow_eq]; ring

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
  have hgb_nn : 0 ≤ primalCEFactor (stop - a) * (gammaBarRatCE106 (stop - a) : ℝ) :=
    mul_nonneg (by unfold primalCEFactor; split_ifs <;> norm_num) (gammaBarRatCE106_pos_real (by omega) hL96).le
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

def StackDisjoint (mode a stop sp_chk : Nat) (frs : Fin 2 → SDBoundaries) : Prop :=
  ∀ slot : Fin 2, slot.val < sp_chk → DisjointFrame mode a stop (frs slot)

/-- Memory touched by `fp_direct_step` (`2311..2436`): strictly disjoint from `SDStatic`, `db+192`
(`sp`), `db+232..256` (`drun_ra`, `drun_rep`), and all non-dirty fields of both stack frames! -/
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
  have h1 : dlay.db + 416 = dlay.uBase := rfl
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
      dlay.db + 416 = dlay.uBase ∧ dlay.uBase ≤ dlay.dualBBase := by
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
                FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
                FPLayout.slot]; omega,
            rfl,
            by simp only [FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb]; omega⟩
  unfold DirectStepMod DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr InRange at h
  rcases h with h | h | h | h | (h | h) | h | h <;> omega

theorem not_directStepMod_db16 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) : ¬ DirectStepMod dlay (dlay.db + 16) := by
  intro h
  have he := dlay.enumEnd_eq
  have hord : dlay.sb + 96 ≤ dlay.slot 20 ∧ dlay.slot 20 ≤ dlay.db ∧
      dlay.db + 416 = dlay.uBase ∧ dlay.uBase ≤ dlay.dualBBase := by
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
                FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
                FPLayout.slot]; omega,
            rfl,
            by simp only [FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb]; omega⟩
  unfold DirectStepMod DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr InRange at h
  rcases h with h | h | h | h | (h | h) | h | h <;> omega

theorem directRunMod_to_sdLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (h : DirectRunMod dlay addr) : SDLoopMod dlay addr := by
  have h1 : dlay.db + 416 ≤ dlay.dualSlot 20 := by
    simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb,
      FPSlideDualLayout.uBase]; omega
  rcases h with h | rfl | rfl
  · exact directStepMod_to_sdLoopMod dlay h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

theorem not_directStepMod_ctrl {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (hlo : dlay.db + 192 ≤ addr) (hhi : addr < dlay.db + 416)
    (hne_ds : ¬ InRange addr (dlay.db + 200) (dlay.db + 232))
    (hne_dir : ¬ DirtyMod dlay addr) :
    ¬ DirectStepMod dlay addr := by
  intro h
  have he := dlay.enumEnd_eq
  have hord : dlay.sb + 96 ≤ dlay.slot 20 ∧ dlay.slot 20 ≤ dlay.db ∧
      dlay.db + 416 = dlay.uBase ∧ dlay.uBase ≤ dlay.dualBBase := by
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
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 2 → SDBoundaries} {s s' : State}
    (hstk : HasSDStack dlay sp frs s) (hmem : MemExcept s s' (DirectStepMod dlay)) :
    HasSDStack dlay sp frs s' := by
  have hlt := dlay.db_lt_pow64
  have hok : ∀ a, dlay.db + 192 ≤ a → a < dlay.db + 416 →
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
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 2 → SDBoundaries} {s s' : State}
    (hstk : HasSDStack dlay sp frs s) (hmem : MemExcept s s' (DirectRunMod dlay)) :
    HasSDStack dlay sp frs s' := by
  have hlt := dlay.db_lt_pow64
  have hok : ∀ a, dlay.db + 192 ≤ a → a < dlay.db + 416 →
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

theorem dualSetupMod_to_directStepMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat}
    (h : DualSetupMod dlay a) : DirectStepMod dlay a := by
  have h1 := dlay.enumEnd_eq
  have hord : dlay.sb + 256 ≤ dlay.slot 20 ∧ dlay.bBase ≤ dlay.db ∧
      dlay.dualBBase ≤ dlay.dualDBase ∧ dlay.dualDBase + FP_DUAL_Q * (8 * FP_L_W) ≤ dlay.dualMuBase ∧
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
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 2 → SDBoundaries} {s s' : State}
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
  rcases hm with h | h <;> omega

private theorem not_dirtyMod_ctrl {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {off : Nat} (h1 : 200 ≤ off) (h2 : off < 232) :
    ¬ DirtyMod dlay (dlay.db + off) := fun hd => by
  unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr at hd
  rcases hd with h | h <;> omega

private theorem not_fplllHookMod_ctrl {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {off : Nat} (h1 : 200 ≤ off) (h2 : off < 232) :
    ¬ FPLLLHookMod dlay (dlay.db + off) := by
  rintro (hf | hd)
  · exact not_fplllMod_ge_sbEnd dlay.toFPLayout
      (by have he := dlay.enumEnd_eq; simp only [FPSlideDualLayout.db, he, EnumLayout.eb]; omega) hf
  · exact not_dirtyMod_ctrl dlay h1 h2 hd

private theorem not_dualEnumAllMod_le_db416 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat} (hlt : addr < dlay.db + 416) :
    ¬ EnumAllMod dlay.dualEnumLayout addr := fun h => by
  have h1 : dlay.db + 416 < dlay.dualSb := by have := dlay.dualSb_eq; omega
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
  have h1 : 1 * (8 * FP_L_W) ≤ FP_DUAL_Q * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by decide)
  unfold EnumAllMod EnumScratchMod InRange at h
  simp only [FPSlideDualLayout.dualEnumLayout_sb, FPSlideDualLayout.dualEnumLayout_tb,
    FPSlideDualLayout.dualEnumLayout_slot, FPSlideDualLayout.dualEnumLayout_eb,
    FPSlideDualLayout.dualDAddr, FPSlideDualLayout.dualEb, FPSlideDualLayout.dualMuBase,
    FPSlideDualLayout.dualMuRowBase, FPSlideDualLayout.dualRBase, FPSlideDualLayout.dualDBase,
    FPSlideDualLayout.dualBtmpBase, FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualSlot,
    FPSlideDualLayout.dualTb] at h
  rcases h with (h|h|h|h)|h|h <;> omega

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

/-- Exact `gsRatio` lower bound: `1/107²` for pure-LLL `q ≤ 32`, `1/60²` for `SlideDual` `q > 32`. -/
noncomputable def gsLoBound (q : Nat) : ℝ :=
  if q ≤ 32 then (1 : ℝ) / 107 ^ 2 else (1 : ℝ) / 60 ^ 2

theorem gsLoBound_le_60 (q : Nat) : gsLoBound q ≤ (1 : ℝ) / 60 ^ 2 := by
  unfold gsLoBound; split_ifs <;> norm_num

theorem gsLoBound_ge_107 (q : Nat) : (1 : ℝ) / 107 ^ 2 ≤ gsLoBound q := by
  unfold gsLoBound; split_ifs <;> norm_num

theorem gsLoBound_ge_227 (q : Nat) : (1 : ℝ) / 227 ^ 2 ≤ gsLoBound q := by
  unfold gsLoBound; split_ifs <;> norm_num

theorem gsLoBound_pos (q : Nat) : 0 < gsLoBound q := by
  unfold gsLoBound; split_ifs <;> norm_num

/-- Dimension-parametric arithmetic & bridge bundle for `GenFPDirectStep` and `GenFPSlideRun`.
Instantiated once for `dim-64` in `FPSlideDualArith64.lean`. -/
structure SDCtrlArith {k : Nat} (p : FPParams) (B0 : Fin k → Fin k → Int)
    (maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3L1 fuel3L2 nodeCapLLL18 nodeCapLLL19 nodeCapLLL27 : Nat) : Prop where
  hk2 : 2 ≤ k
  hLB_pos : 0 < FP_L_B
  hLB_le_W : FP_L_B ≤ FP_L_W
  hLB_lt : 8 * FP_L_B < 2048
  hLmu_lt : 8 * FP_L_MU < 2048
  hLW_lt : FP_L_W < 2 ^ 60
  hLW_pos : 0 < FP_L_W
  hMult_lt : 2 * DBKZ_K + 3 < 2048
  hConst_lt : 8 * (16 + 4 * DBKZ_K) < 4096
  hBuP_lt : BuP ≤ 125
  hPhiP_fit : (PhiP : Int) < 2 ^ (64 * FP_L_B - 1)
  hUD_lt : UinitD < 2 ^ 61
  hUD_Bu : UinitD < 2 ^ BuD
  hPhiD_fit : ((3 ^ BuD * UinitD * MinitD : Nat) : Int) < 2 ^ (64 * FP_L_B - 1)
  hd_swap_397 : 400 * p.d_swap_num ≤ 397 * p.d_swap_den
  hd_swap_9916 : 10000 * p.d_swap_num ≤ 9916 * p.d_swap_den
  halpha_50_37 : p.alpha ≤ (50 / 37 : ℚ)
  hdet0 : (Matrix.of B0).det ≠ 0
  hD_err : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int),
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    ∀ r (hr : r < k),
      0 < D r ∧ 2048 * D r < (2 : Int) ^ (64 * FP_L_W - 1) ∧
      (9999999 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P ∧
      (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ)
  hprimal_enum : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat),
    2 ≤ q → q ≤ FP_MAX_Q → a + q ≤ k →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    (∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a) →
    FPEnum128ArithOk MU D a (a + q) ∧
    fpRTop FP_P D a q ≤ (1002 / 1000 : ℝ) * (D a : ℝ) ∧
    2048 * fpRem0 (D a) < (2 : Int) ^ (64 * FP_L_W - 1)
  hprimal_euclid : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (bestX : Nat → Int) (a q : Nat) (haq : a + q ≤ k)
    (hq2 : 2 ≤ q) (_hqK : q ≤ FP_MAX_Q),
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    (∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a) →
    (∃ t < q, bestX t ≠ 0) →
    (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → fpRho FP_P MU D a q bestX ≤ fpRho FP_P MU D a q y) →
    (∀ t < q, (bestX t).natAbs < 2 ^ BuP) ∧
    primalPhi k a q bestX (fromFinRow k R) ≤ PhiP ∧
    (∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ PhiP) ∧
    (1 - (1 / 1000000 : ℝ)) * (fpProjQForm R a q haq bestX : ℝ) ≤ (fpRho FP_P MU D a q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      (fpProjQForm R a q haq y : ℝ) ≤ (gsSqQ R a (by omega) : ℝ) →
      (fpRho FP_P MU D a q y : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + (1 / 1000000 : ℝ)) * (fpProjQForm R a q haq y : ℝ))
  hpost_primal_lll : ∀ (R R' : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat),
    2 ≤ q → q ≤ FP_MAX_Q → a + q ≤ k →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    SameRowBlockSpan a q R R' →
    (∀ t < q, rowMax k (fromFinRow k R') (a + t) ≤ PhiP) →
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ p.M_sq_0) ∧
    (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat R') < (p.d_swap_den : Int) ^ maxSwaps
  hdual_setup : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat),
    2 ≤ q → q ≤ FP_DUAL_Q → a + q ≤ k →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    (∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) →
    DualSetupArithOk MU D a q ∧
    FPEnum128ArithOk (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q ∧
    fpRTop FP_P (fpDualDQ q D a) 0 q ≤ (1002 / 1000 : ℝ) * (fpDualDQ q D a 0 : ℝ) ∧
    2048 * fpRem0 (fpDualDQ q D a 0) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    2048 * fpDualDQ q D a 0 < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    blockMax k a q (fromFinRow k R) ≤ MinitD
  hdual_euclid : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (bestX : Nat → Int) (a q : Nat) (haq : a + q ≤ k)
    (hq2 : 2 ≤ q) (_hqK : q ≤ FP_DUAL_Q),
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    (∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) →
    (∃ t < q, bestX t ≠ 0) →
    (∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX ≤
        fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z) →
    (∀ t < q, (bestX t).natAbs ≤ UinitD) ∧
    (1 - (1 / 1000000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
      ∑ c : Fin k, dualVecOfU R a q haq (fun t => (bestX (q - 1 - t) : ℝ)) c ^ 2) ≤
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2 ≤ 1 →
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + (1 / 1000000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2))
  hpost_dual_lll : ∀ (R R' : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat),
    2 ≤ q → q ≤ FP_DUAL_Q → a + q ≤ k →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    SameRowBlockSpan a q R R' →
    blockMax k a q (fromFinRow k R') ≤ 3 ^ BuD * UinitD * MinitD →
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ p.M_sq_0) ∧
    (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat R') < (p.d_swap_den : Int) ^ maxSwaps
  hlll_prof18 : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ 18 →
    (∀ j < q, 0 < gsRatio j) → (∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsRatio j) →
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapLLL18 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 11 / 10) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j)
  hlll_prof19 : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ 19 →
    (∀ j < q, 0 < gsRatio j) → (∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsRatio j) →
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapLLL19 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 11 / 10) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j)
  hlll_prof27 : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ 27 →
    (∀ j < q, 0 < gsRatio j) → (∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsRatio j) →
    (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapLLL27 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 11 / 10) ∧
    (∀ j < q, gsLoBound q ≤ gsRatio j)
  hfuel1 : ∀ (R_init R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int),
    SameRowLat R_init B0 → SameRowLat R B0 → FPCholeskyInv R_init MU D k FP_P p.alpha →
    ∀ m ≤ k, (397 : Int) ^ fuel1 * bD (gramMat R_init) m < (400 : Int) ^ fuel1 * bD (gramMat R) m
  hfuel3L1 : ∀ (R_init R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int),
    SameRowLat R_init B0 → SameRowLat R B0 → FPCholeskyInv R_init MU D k FP_P p.alpha →
    ∀ b1 b2 b3, b1 ≤ k → b2 ≤ k → b3 ≤ k →
      b1 * (k - b1) + b2 * (k - b2) + b3 * (k - b3) ≤ 3072 →
      (397 : Int) ^ fuel3L1 * (bD (gramMat R_init) b1 * bD (gramMat R_init) b2 * bD (gramMat R_init) b3) <
        (400 : Int) ^ fuel3L1 * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3)
  hfuel3L2 : ∀ (R_init R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int),
    SameRowLat R_init B0 → SameRowLat R B0 → FPCholeskyInv R_init MU D k FP_P p.alpha →
    ∀ b1 b2 b3, b1 ≤ k → b2 ≤ k → b3 ≤ k →
      b1 * (k - b1) + b2 * (k - b2) + b3 * (k - b3) ≤ 988 →
      (397 : Int) ^ fuel3L2 * (bD (gramMat R_init) b1 * bD (gramMat R_init) b2 * bD (gramMat R_init) b3) <
        (400 : Int) ^ fuel3L2 * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3)

-- =====================================================================
-- 3. Cycle Budgets for `fp_direct_step` & `fp_direct_run`
-- =====================================================================

def cyDirectStepPrimal (k q maxSwaps BuP nodeCap : Nat) : Nat :=
  225 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) +
  cyEn128Chernoff q (fpNodeUB nodeCap) + cyEuclidPrimal128 k q BuP + cyFPLLL k (2 * maxSwaps + k)

def cyDirectStepDual (k q maxSwaps BuD nodeCap : Nat) : Nat :=
  260 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) +
  cyDualSetup q + cyEn128Chernoff q (fpNodeUB nodeCap) + cyEuclidDual k q BuD + cyFPLLL k (2 * maxSwaps + k)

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
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 2 → SDBoundaries}
    {B0 B : Fin k → Fin k → Int} {s0 s : State}
    (hle : sp1 ≤ sp2) (hdt : DirtyTrack dlay num den sp2 frs B0 B s0 s) :
    DirtyTrack dlay num den sp1 frs B0 B s0 s :=
  fun slot hsl => hdt slot (lt_of_lt_of_le hsl hle)

private theorem dirtyTrack_mono_ratio {regions : MemoryRegions} {k inL outL n1 d1 n2 d2 sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 2 → SDBoundaries}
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

/-- Combined `DirtyTrack` for `euclid` (`SameRowBlockSpan a q B B1`, strict `< 993/1000` drop at `tgt`)
+ `call_mark_dirty(tgt)` + `fplll_run`, under `StackDisjoint mode a stop sp_chk frs`! -/
private theorem dirtyTrack_euclid_mark_fplll {regions : MemoryRegions} {k inL outL sp sp_chk mode a stop : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {p : FPParams} {frs : Fin 2 → SDBoundaries}
    {B B1 Bf : Fin k → Fin k → Int} {s s_md sf : State}
    (hsp_le : sp_chk ≤ sp) (hdetB : (Matrix.of B).det ≠ 0) (hdetB1 : (Matrix.of B1).det ≠ 0)
    (haq : a + (stop - a) ≤ k) (hq2 : 2 ≤ stop - a)
    (hd_397 : 400 * p.d_swap_num ≤ 397 * p.d_swap_den)
    (hdisj : StackDisjoint mode a stop sp_chk frs)
    (hblk : SameRowBlockSpan a (stop - a) B B1)
    (hdrop_tgt : (400 : Int) * bD (gramMat B1) (if mode = 0 then a + 1 else stop - 1) <
        (397 : Int) * bD (gramMat B) (if mode = 0 then a + 1 else stop - 1))
    (hmd : ∀ slot : Fin 2, slot.val < sp →
      let fr := frs slot
      let tgt := if mode = 0 then a + 1 else stop - 1
      (tgt = fr.base ∨ tgt = fr.cut ∨ tgt = fr.stop → rdW s_md (dlay.frameDirty slot.val) = BitVec.ofNat 64 1) ∧
      (tgt ≠ fr.base ∧ tgt ≠ fr.cut ∧ tgt ≠ fr.stop → rdW s_md (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val)))
    (hdt_lll : DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B1 Bf s_md sf)
    (hbD_lll : ∀ m ≤ k, bD (gramMat Bf) m ≤ bD (gramMat B1) m) :
    DirtyTrack dlay 397 400 sp_chk frs B Bf s sf := by
  let tgt := if mode = 0 then a + 1 else stop - 1
  have htgt_le : tgt ≤ k := by dsimp [tgt]; split_ifs <;> omega
  have hdt_lll' : DirtyTrack dlay 397 400 sp_chk frs B1 Bf s_md sf :=
    dirtyTrack_weaken_sp hsp_le (dirtyTrack_mono_ratio hdetB1 p.hd_swap_den_pos (by decide) hd_397 hdt_lll)
  have hdt_euc : DirtyTrack dlay 397 400 sp_chk frs B B1 s s_md := fun slot hsl => by
    have hd_fr := hdisj slot hsl
    have hmd_s := hmd slot (lt_of_lt_of_le hsl hsp_le)
    let fr := frs slot
    by_cases hhit : tgt = fr.base ∨ tgt = fr.cut ∨ tgt = fr.stop
    · have h1 := hmd_s.1 hhit
      refine ⟨fun _ => h1, fun _ => Or.inr ⟨h1, tgt, htgt_le, ?_, hdrop_tgt⟩⟩
      rcases hhit with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
    · push Not at hhit
      have hpres := hmd_s.2 hhit
      refine ⟨fun h1 => hpres.trans h1, fun h0 => Or.inl ⟨hpres.trans h0, fun r hr hbd => ?_⟩⟩
      have houter : r ≤ a ∨ stop ≤ r := by
        rcases hbd with rfl | rfl | rfl
        · rcases hd_fr.1 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h.symm hhit.1
        · rcases hd_fr.2.1 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h.symm hhit.2.1
        · rcases hd_fr.2.2 with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h.symm hhit.2.2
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
    have hmul : (400 : Int) * bD (gramMat Bf) r ≤ (400 : Int) * bD (gramMat B1) r := by linarith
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

private theorem step_thresh999_ex {regions : MemoryRegions} {idx q : Nat} {s : State}
    (hidx : idx + 4 < 2 ^ 40) (hq_lt : q < 2 ^ 63)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 q)
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2046 : BitVec 12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (38 : BitVec 12))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.BLT .x7 .x6 (8 : BitVec 13))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2031 : BitVec 12)))) :
    ∃ sf : State, GuardedRunsLe regions s sf 4 4 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 4)) ∧
      sf.mem = s.mem ∧
      sf.getReg .x12 = BitVec.ofNat 64 (thNum q) ∧
      (∀ r, r ≠ .x7 → r ≠ .x12 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx12_1, hr1⟩ := step_li_nat_ex (idx := idx) (rd := .x12) (rd_nat := 2046)
    (by omega) hpc hd0 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_li_nat_ex (idx := idx + 1) (rd := .x7) (rd_nat := 38)
    (by omega) hpc1 hd1 (by decide) (by decide) (by decide)
  have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 q := (hr2 .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans hx6)
  by_cases hgt : 38 < q
  · have hlt : BitVec.slt (s2.getReg .x7) (s2.getReg .x6) = true := by
      rw [hx7_2, hx6_2]; exact (bv64_slt_of_nat_lt63 (by decide) hq_lt).mpr hgt
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (idx := idx + 2) (target := idx + 4) (by omega) hpc2 hd2
      (Or.inl ⟨hlt, pc_branch_fwd (idx := idx + 2) (off := 8) (target := idx + 4) (by decide) (by omega)⟩)
    exact ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, hm3.trans (hm2.trans hm1),
      by rw [hr3 .x12, hr2 .x12 (by decide), hx12_1, show thNum q = 2046 by simp [thNum, hgt]],
      fun r h7 h12 => (hr3 r).trans ((hr2 r h7).trans (hr1 r h12))⟩
  · have hge : ¬ BitVec.slt (s2.getReg .x7) (s2.getReg .x6) = true := by
      rw [hx7_2, hx6_2]; intro h; exact hgt ((bv64_slt_of_nat_lt63 (by decide) hq_lt).mp h)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (idx := idx + 2) (target := idx + 3) (by omega) hpc2 hd2
      (Or.inr ⟨hge, rfl⟩)
    obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_li_nat_ex (idx := idx + 3) (rd := .x12) (rd_nat := 2031)
      (by omega) hpc3 hd3 (by decide) (by decide) (by decide)
    exact ⟨s4, ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, hm4.trans (hm3.trans (hm2.trans hm1)),
      by rw [hx12_4, show thNum q = 2031 by simp [thNum, hgt]],
      fun r h7 h12 => (hr4 r h12).trans ((hr3 r).trans ((hr2 r h7).trans (hr1 r h12)))⟩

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
  have hdb25 := dlay.dbHdr_ok.toRead.word (show 25 < 52 by decide)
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
    {mode a stop ret sp : Nat} {frs : Fin 2 → SDBoundaries} {s : State}
    (_hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_direct_step))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 a)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU_mem : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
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
      (∀ j < k, getS s5 (dlay.dAddr j) FP_L_W = D j) ∧
      (∀ i j, i < k → j < i → getS s5 (dlay.muAddr i j) FP_L_MU = MU i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb25 := dlay.dbHdr_ok.word (show 25 < 52 by decide)
  have hdb26 := dlay.dbHdr_ok.word (show 26 < 52 by decide)
  have hdb27 := dlay.dbHdr_ok.word (show 27 < 52 by decide)
  have hdb28 := dlay.dbHdr_ok.word (show 28 < 52 by decide)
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
    fun j hj => (getS_congr fun l hl => hmem_s_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hdisj_lt_db _ (by
      have h1 := dlay.enumEnd_eq
      have hmul : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
      have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
      simp only [FPLayout.dAddr, FPSlideDualLayout.db, h1, EnumLayout.eb, FPLayout.sbEnd,
        FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase]; omega))).trans (hD_mem j hj),
    fun i j hi hj => (getS_congr fun l hl => hmem_s_5 _ (by have := (dlay.muAddr_ok hi hj).lt_pow64; omega) (hdisj_lt_db _ (by
      have h1 := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hj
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

private theorem primal_pass_lt_397 {S proj gsa : ℝ} {rho da : Int} (hS : 0 < S) (hga : 0 < gsa)
    (hlt : 2047 * rho < 2031 * da)
    (h1 : (1 - (1 / 1000000 : ℝ)) * proj ≤ (rho : ℝ) / S)
    (h2 : (da : ℝ) / S ≤ (10000001 / 10000000 : ℝ) * gsa) :
    proj < (397 / 400 : ℝ) * gsa := by
  have hltR : (2047 : ℝ) * ((rho : ℝ) / S) < (2031 : ℝ) * ((da : ℝ) / S) := by
    have ha : (2047 : ℝ) * (rho : ℝ) < (2031 : ℝ) * (da : ℝ) := by exact_mod_cast hlt
    have hb := div_lt_div_of_pos_right ha hS
    simpa only [mul_div_assoc] using hb
  have h3 : (2047 : ℝ) * ((rho : ℝ) / S) < (2031 : ℝ) * ((10000001 / 10000000 : ℝ) * gsa) :=
    lt_of_lt_of_le hltR (mul_le_mul_of_nonneg_left h2 (by norm_num))
  linarith

private theorem primal_pass_lt_one {S proj gsa : ℝ} {rho da : Int} (hS : 0 < S) (hga : 0 < gsa)
    (hlt : 2047 * rho < 2046 * da)
    (h1 : (1 - (1 / 1000000 : ℝ)) * proj ≤ (rho : ℝ) / S)
    (h2 : (da : ℝ) / S ≤ (10000001 / 10000000 : ℝ) * gsa) :
    proj < gsa := by
  have hltR : (2047 : ℝ) * ((rho : ℝ) / S) < (2046 : ℝ) * ((da : ℝ) / S) := by
    have ha : (2047 : ℝ) * (rho : ℝ) < (2046 : ℝ) * (da : ℝ) := by exact_mod_cast hlt
    have hb := div_lt_div_of_pos_right ha hS
    simpa only [mul_div_assoc] using hb
  have h3 : (2047 : ℝ) * ((rho : ℝ) / S) < (2046 : ℝ) * ((10000001 / 10000000 : ℝ) * gsa) :=
    lt_of_lt_of_le hltR (mul_le_mul_of_nonneg_left h2 (by norm_num))
  linarith

private theorem primal_postMin_le {S gs1 projB projZ : ℝ} {rhoB rhoZ : Int} (hS : 0 < S)
    (hgs1_nn : 0 ≤ gs1) (hgs1_le : gs1 ≤ projB) (hmin : rhoB ≤ rhoZ)
    (hbx_lb : (1 - (1 / 1000000 : ℝ)) * projB ≤ (rhoB : ℝ) / S)
    (hz_ub : (rhoZ : ℝ) / S ≤ (1 + (1 / 1000000 : ℝ)) * projZ) :
    (999509 : ℝ) * gs1 ≤ (1000000 : ℝ) * projZ := by
  have hrho : (rhoB : ℝ) / S ≤ (rhoZ : ℝ) / S := div_le_div_of_nonneg_right (by exact_mod_cast hmin) hS.le
  linarith

private theorem primal_clean_lo {S projZ gsa : ℝ} {rhoB rhoZ da : Int} (hS : 0 < S) (hga : 0 < gsa)
    (hge : 2031 * da ≤ 2047 * rhoB) (hmin : rhoB ≤ rhoZ)
    (hea : (9999999 / 10000000 : ℝ) * gsa ≤ (da : ℝ) / S)
    (hz_ub : (rhoZ : ℝ) / S ≤ (1 + (1 / 1000000 : ℝ)) * projZ) :
    (9919 : ℝ) * gsa ≤ (10000 : ℝ) * projZ := by
  have hgeR : (2031 : ℝ) * ((da : ℝ) / S) ≤ (2047 : ℝ) * ((rhoB : ℝ) / S) := by
    have ha : (2031 : ℝ) * (da : ℝ) ≤ (2047 : ℝ) * (rhoB : ℝ) := by exact_mod_cast hge
    have hb := div_le_div_of_nonneg_right ha hS.le
    simpa only [mul_div_assoc] using hb
  have hrho : (rhoB : ℝ) / S ≤ (rhoZ : ℝ) / S := div_le_div_of_nonneg_right (by exact_mod_cast hmin) hS.le
  linarith

private theorem primal_clean_hi {S projZ gsa : ℝ} {rhoB rhoZ da : Int} (hS : 0 < S) (hga : 0 < gsa)
    (hge : 2046 * da ≤ 2047 * rhoB) (hmin : rhoB ≤ rhoZ)
    (hea : (9999999 / 10000000 : ℝ) * gsa ≤ (da : ℝ) / S)
    (hz_ub : (rhoZ : ℝ) / S ≤ (1 + (1 / 1000000 : ℝ)) * projZ) :
    (999509 : ℝ) * gsa ≤ (1000000 : ℝ) * projZ := by
  have hgeR : (2046 : ℝ) * ((da : ℝ) / S) ≤ (2047 : ℝ) * ((rhoB : ℝ) / S) := by
    have ha : (2046 : ℝ) * (da : ℝ) ≤ (2047 : ℝ) * (rhoB : ℝ) := by exact_mod_cast hge
    have hb := div_le_div_of_nonneg_right ha hS.le
    simpa only [mul_div_assoc] using hb
  have hrho : (rhoB : ℝ) / S ≤ (rhoZ : ℝ) / S := div_le_div_of_nonneg_right (by exact_mod_cast hmin) hS.le
  linarith

private theorem dual_pass_lt_397 {SI : Int} {qd : ℝ} {rho : Int} (hSI : 0 < SI) (_hqd_nn : 0 ≤ qd)
    (hlt : 2047 * rho < 2031 * SI)
    (h1 : (1 - (1 / 1000000 : ℝ)) * qd ≤ (rho : ℝ) / (SI : ℝ)) :
    qd < (397 / 400 : ℝ) := by
  have hS : (0 : ℝ) < (SI : ℝ) := by exact_mod_cast hSI
  have hltR : (2047 : ℝ) * ((rho : ℝ) / (SI : ℝ)) < (2031 : ℝ) := by
    have ha : (2047 : ℝ) * (rho : ℝ) < (2031 : ℝ) * (SI : ℝ) := by exact_mod_cast hlt
    have hb := div_lt_div_of_pos_right ha hS
    rw [mul_div_cancel_right₀ _ hS.ne'] at hb
    simpa only [mul_div_assoc] using hb
  linarith

private theorem dual_pass_lt_one {SI : Int} {qd : ℝ} {rho : Int} (hSI : 0 < SI) (_hqd_nn : 0 ≤ qd)
    (hlt : 2047 * rho < 2046 * SI)
    (h1 : (1 - (1 / 1000000 : ℝ)) * qd ≤ (rho : ℝ) / (SI : ℝ)) :
    qd < 1 := by
  have hS : (0 : ℝ) < (SI : ℝ) := by exact_mod_cast hSI
  have hltR : (2047 : ℝ) * ((rho : ℝ) / (SI : ℝ)) < (2046 : ℝ) := by
    have ha : (2047 : ℝ) * (rho : ℝ) < (2046 : ℝ) * (SI : ℝ) := by exact_mod_cast hlt
    have hb := div_lt_div_of_pos_right ha hS
    rw [mul_div_cancel_right₀ _ hS.ne'] at hb
    simpa only [mul_div_assoc] using hb
  linarith

private theorem dual_clean_lo {SI : Int} {qd : ℝ} {rhoB rhoZ : Int} (hSI : 0 < SI)
    (hge : 2031 * SI ≤ 2047 * rhoB) (hmin : rhoB ≤ rhoZ)
    (hz_ub : (rhoZ : ℝ) / (SI : ℝ) ≤ (1 + (1 / 1000000 : ℝ)) * qd) :
    (9919 : ℝ) ≤ (10000 : ℝ) * qd := by
  have hS : (0 : ℝ) < (SI : ℝ) := by exact_mod_cast hSI
  have hgeR : (2031 : ℝ) ≤ (2047 : ℝ) * ((rhoB : ℝ) / (SI : ℝ)) := by
    have ha : (2031 : ℝ) * (SI : ℝ) ≤ (2047 : ℝ) * (rhoB : ℝ) := by exact_mod_cast hge
    have hb := div_le_div_of_nonneg_right ha hS.le
    rw [mul_div_cancel_right₀ _ hS.ne'] at hb
    simpa only [mul_div_assoc] using hb
  have hrho : (rhoB : ℝ) / (SI : ℝ) ≤ (rhoZ : ℝ) / (SI : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hmin) hS.le
  linarith

private theorem dual_clean_hi {SI : Int} {qd : ℝ} {rhoB rhoZ : Int} (hSI : 0 < SI)
    (hge : 2046 * SI ≤ 2047 * rhoB) (hmin : rhoB ≤ rhoZ)
    (hz_ub : (rhoZ : ℝ) / (SI : ℝ) ≤ (1 + (1 / 1000000 : ℝ)) * qd) :
    (999509 : ℝ) ≤ (1000000 : ℝ) * qd := by
  have hS : (0 : ℝ) < (SI : ℝ) := by exact_mod_cast hSI
  have hgeR : (2046 : ℝ) ≤ (2047 : ℝ) * ((rhoB : ℝ) / (SI : ℝ)) := by
    have ha : (2046 : ℝ) * (SI : ℝ) ≤ (2047 : ℝ) * (rhoB : ℝ) := by exact_mod_cast hge
    have hb := div_le_div_of_nonneg_right ha hS.le
    rw [mul_div_cancel_right₀ _ hS.ne'] at hb
    simpa only [mul_div_assoc] using hb
  have hrho : (rhoB : ℝ) / (SI : ℝ) ≤ (rhoZ : ℝ) / (SI : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hmin) hS.le
  linarith

/-- Helper for primal comparison tail (`2956..2987`): computes `bi_cmp_s(2047 * bestRem, thNum (stop - a) * D[a])`. -/
private theorem run_dstep_primal_cmp {regions : MemoryRegions} {k inL outL a stop : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {brVal daVal : Int} {s10 : State}
    (ha_lt : a < k) (hq_le : a ≤ stop) (hstop_lt63 : stop < 2 ^ 63)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 60)
    (hbr_nn : 0 ≤ brVal) (hbr_fit : 2047 * brVal < (2 : Int) ^ (64 * FP_L_W - 1))
    (hda_nn : 0 ≤ daVal) (hda_fit : (thNum (stop - a) : Int) * daVal < (2 : Int) ^ (64 * FP_L_W - 1))
    (hpc10 : s10.pc = BitVec.ofNat 64 (4096 + 4 * 2956))
    (hregs10 : FPRegs dlay.toFPLayout s10)
    (hpeb0 : rdW s10 (dlay.db + 104) = BitVec.ofNat 64 dlay.eb)
    (hpbr : rdW s10 (dlay.eb + 104) = BitVec.ofNat 64 dlay.bestRemAddr)
    (ha_w : rdW s10 (dlay.db + 216) = BitVec.ofNat 64 a)
    (hstop_w : rdW s10 (dlay.db + 224) = BitVec.ofNat 64 stop)
    (hbr_val : getS s10 dlay.bestRemAddr FP_L_W = brVal)
    (hda_val : getS s10 (dlay.dAddr a) FP_L_W = daVal) :
    ∃ s32 : State,
      GuardedRunsLe regions s10 s32 (80 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (80 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) ∧
      s32.pc = BitVec.ofNat 64 (4096 + 4 * 2988) ∧
      FPRegs dlay.toFPLayout s32 ∧
      MemExcept s10 s32 (fun addr => InRange addr (dlay.slot 16) (dlay.slot 20)) ∧
      s32.getReg .x10 = (if 2047 * brVal < (thNum (stop - a) : Int) * daVal then BitVec.ofInt 64 (-1)
        else if (thNum (stop - a) : Int) * daVal < 2047 * brVal then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := by
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 52 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 52 by decide)
  have hdb13r := dlay.dbHdr_ok.toRead.word (show 13 < 52 by decide)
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
  obtain ⟨s15, r15, hpc15, hm15, hx12_15, hr15⟩ := step_li_nat_ex (idx := 2962) (rd := .x12) (rd_nat := 2047)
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
  obtain ⟨s18, r18, hpc18, hreg18, hmem18, hmul18⟩ := run_bi_mul_small (ret := 2965) (m := BitVec.ofNat 64 2047)
    hsl16_ok dlay.bestRem_ok.toRead (Or.inr (Or.inl hsl16_lt_br)) hLW_lt (by decide) hpc17 hx1_17
    ((hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans hx10_14)))
    ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans
      (by rw [hx11_13, rdW_of_mem_eq (hm12.trans hm11), hpbr])))))
    ((hr17 .x12 (by decide)).trans ((hr16 .x12 (by decide)).trans hx12_15))
    ((hr17 .x13 (by decide)).trans hx13_16)
  have hregs18 : FPRegs dlay.toFPLayout s18 := FPRegs.of_leaf hreg18 hregs17
  have hsl16_val : getS s18 (dlay.slot 16) FP_L_W = 2047 * brVal := by
    have hsrc : getS s17 dlay.bestRemAddr FP_L_W = brVal := by rw [getS_of_mem_eq hm17_10, hbr_val]
    have h := getS_mul_small_nat hLW_pos (by decide : 2047 < 2 ^ 64) hmul18 (by rw [hsrc]; exact hbr_nn)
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
  have hx6_23 : s23.getReg .x6 = BitVec.ofNat 64 (stop - a) :=
    (hr23 .x6 (by decide)).trans ((hr22 .x6 (by decide)).trans ((hr21 .x6 (by decide)).trans hx6_20b))
  obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_thresh999_ex (idx := 2974) (q := stop - a) (by decide) (by omega) hpc23 hx6_23 dec_2974 dec_2975 dec_2976 dec_2977
  obtain ⟨s25, r25, hpc25, hm25, hx13_25, hr25⟩ := step_mv_bv_ex (idx := 2978) (by decide) hpc24 dec_2978
    ((hr24 .x9 (by decide) (by decide)).trans ((hr23 .x9 (by decide)).trans hregs22.hx9)) (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx1_26, hr26⟩ := step_jal_ex (idx := 2979) (target := lbl_bi_mul_small) (by decide) hpc25 dec_2979
    (pc_jal_bwd (idx := 2979) (off := 2088264) (target := 757) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm26_18 : s26.mem = s18.mem :=
    hm26.trans (hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20b.trans (hm20a.trans (hm20.trans hm19))))))))
  have hregs26 : FPRegs dlay.toFPLayout s26 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr26 r hne.1).trans ((hr25 r hne.2.2.2.2).trans ((hr24 r hne.2.1 hne.2.2.2.1).trans (hr23 r hne.2.2.1)))) hregs22
  have hsl18_lt_da : dlay.slot 18 + 8 * FP_L_W ≤ dlay.dAddr a := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s27, r27, hpc27, hreg27, hmem27, hmul27⟩ := run_bi_mul_small (ret := 2980) (m := BitVec.ofNat 64 (thNum (stop - a)))
    hsl18_ok (dlay.dAddr_ok ha_lt).toRead (Or.inr (Or.inl hsl18_lt_da)) hLW_lt (by decide) hpc26 hx1_26
    ((hr26 .x10 (by decide)).trans ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide) (by decide)).trans hx10_23)))
    ((hr26 .x11 (by decide)).trans ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide) (by decide)).trans ((hr23 .x11 (by decide)).trans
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
  have hsl18_val : getS s27 (dlay.slot 18) FP_L_W = (thNum (stop - a) : Int) * daVal := by
    have hth_lt : thNum (stop - a) < 2 ^ 64 := by unfold thNum; split_ifs <;> decide
    have h := getS_mul_small_nat hLW_pos hth_lt hmul27 (by rw [hda_26]; exact hda_nn)
      (by rw [hda_26]; exact hda_fit)
    rw [hda_26] at h; exact h
  have hsl16_27 : getS s27 (dlay.slot 16) FP_L_W = 2047 * brVal := by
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
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3L1 fuel3L2 nodeCapLLL18 nodeCapLLL19 nodeCapLLL27 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3L1 fuel3L2 nodeCapLLL18 nodeCapLLL19 nodeCapLLL27)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a stop ret sp sp_chk nodeCap : Nat} {frs : Fin 2 → SDBoundaries} {s : State}
    (hq2 : 2 ≤ stop - a) (hqK : stop - a ≤ FP_MAX_Q) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64) (hsp_le : sp_chk ≤ sp)
    (hsp_gt38 : 38 < stop - a → sp_chk = 0)
    (hdisj : StackDisjoint 0 a stop sp_chk frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hch : ∃ ch : ChernoffProfile (stop - a) (fun j => gsSqR R (a + j) / gsSqR R a),
      ch.nodeUB ≤ nodeCap ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 11 / 10)
    (hgs_lo : ∀ j < stop - a, gsLoBound (stop - a) ≤ gsSqR R (a + j) / gsSqR R a)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_direct_step))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 a)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU_mem : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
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
      FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 397 400 sp_chk frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ a ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ a ∨ stop ≤ m ∨ m = a + 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (passed = false → Rf = R ∧ PrimalCleanFP 9919 10000 R a stop ∧ (38 < stop - a → PrimalCleanFP 999509 1000000 R a stop)) ∧
      (passed = true → (stop - a ≤ 38 → (400 : Int) * bD (gramMat Rf) (a + 1) < (397 : Int) * bD (gramMat R) (a + 1)) ∧ PrimalPostMin R Rf a stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hdb_lt := dlay.db_lt_pow64
  have hdetR := hinv.hdet
  have hD_err := hA.hD_err R MU D hlat hinv
  have hq_def : a + (stop - a) = stop := by omega
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 52 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 52 by decide)
  obtain ⟨s5, hr_pre5, hpc5, hregs5, hmem_s_5, hst5, hstk5, hra_5, hmode_5, ha_5, hstop_5, hx10_5, hx11_5, hx12_5, hB5, hD5, hMU5⟩ :=
    run_dstep_prologue dlay R MU D hret hpc hra hx10 hx11 hx12 hregs hst hstk hB_mem hD_mem hMU_mem
  have hmem_s_5_ds : MemExcept s s5 (DirectStepMod dlay) :=
    hmem_s_5.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨ch0, hch_ub, hch_c45, hch_f0⟩ := hch
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bne_ex (idx := 2952) (target := 2953) (by decide) hpc5 dec_2952
    (Or.inr ⟨by simp [hx10_5, getReg_x0], rfl⟩)
  obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_addi_nat_ex (idx := 2953) (off := 0) (by decide) hpc6 dec_2953
    ((hr6 .x11).trans hx11_5) (by decide) rfl (by decide)
  rw [Nat.add_zero] at hx10_7
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_addi_nat_ex (idx := 2954) (off := 0) (by decide) hpc7 dec_2954
    ((hr7 .x12 (by decide)).trans ((hr6 .x12).trans hx12_5)) (by decide) rfl (by decide)
  rw [Nat.add_zero] at hx11_8
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (idx := 2955) (target := lbl_fp_enum_block128) (by decide) hpc8 dec_2955
    (pc_jal_bwd (idx := 2955) (off := 2093672) (target := 2085) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm9_5 : s9.mem = s5.mem := hm9.trans (hm8.trans (hm7.trans hm6))
  have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr9 r hne.1).trans ((hr8 r hne.2.2).trans ((hr7 r hne.2.1).trans (hr6 r)))) hregs5
  -- Transport ChernoffProfile from exact `gsRatio` to fixed-point `D (a+j) / D a`
  have hpr_en := hA.hprimal_enum R MU D a (stop - a) hq2 hqK (by omega) hlat hinv hgs_lo
  have hpertP : ∀ j < stop - a, (999999 / 1000000 : ℝ) * (gsSqR R (a + j) / gsSqR R a) ≤ (D (a + j) : ℝ) / (D a : ℝ) := fun j hj => by
    have hej := hD_err (a + j) (by omega); have hea := hD_err a (by omega)
    rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
    exact pertP_of_D_err (S := (2 : ℝ) ^ FP_P) (pow_pos (by norm_num) FP_P)
      (by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1)
      (by exact_mod_cast (bStar_props R hdetR (a + j) (by omega)).2.1)
      hea.1 hea.2.2.2 hej.2.2.1
  obtain ⟨chP, hchP_c50, hchP_f0, hchP_ub⟩ := chernoffProfile_transport ch0 hch_c45
    (fun j hj => div_pos (gsSqR_pos R hdetR (by omega)) (gsSqR_pos R hdetR (by omega))) hpertP
  -- Run `fp_enum_block128` (2085..2531 -> ret 2956)
  obtain ⟨s10, bestX, r10, hpc10, hregs10, hmem10, hptrs10, hbr10, hbx10, hnz10, hmin10⟩ :=
    run_fp_enum_block128_chernoff dlay.toEnumLayout MU D (a := a) (b := stop) (ret := 2956)
      hstop (by omega) (by simpa only [hq_def] using hpr_en.1) chP hchP_c50 (by linarith)
      (by simpa only [hq_def] using hpr_en.2.1) hpc9 hregs9 hx1_9
      ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7))
      ((hr9 .x11 (by decide)).trans hx11_8)
      (by rw [getS_of_mem_eq hm9_5]; exact hst5.htone)
      (fun j hj => by rw [getS_of_mem_eq hm9_5]; exact hD5 (a + j) (by omega))
      (fun i j hi hij => by rw [getS_of_mem_eq hm9_5]; exact hMU5 (a + i) (a + j) (by omega) (by omega))
  have hmem_5_10 : MemExcept s5 s10 (EnumAllMod dlay.toEnumLayout) :=
    (MemExcept.of_mem_eq hm9_5 _).trans hmem10
  have hmem_s_10 : MemExcept s s10 (DirectStepMod dlay) :=
    hmem_s_5_ds.trans (hmem_5_10.mono fun _ => enumAllMod_to_directStepMod dlay)
  have hst10 : SDStatic dlay s10 := sdStatic_of_loopMod hst (hmem_s_10.mono fun _ => directStepMod_to_sdLoopMod dlay)
  have hbr_nn : 0 ≤ fpRho FP_P MU D a (stop - a) bestX :=
    fpRho_nonneg (fun j hj => (hD_err (a + j) (by omega)).1)
  have hbr_lt_rem0 : fpRho FP_P MU D a (stop - a) bestX < fpRem0 (D a) := by
    have he0 := fp_e0_in_tree (P := FP_P) (MU := MU) (D := D) (a := a) (q := stop - a) (by omega) (hD_err a (by omega)).1
    exact lt_of_le_of_lt (hmin10 (fun t => if t = 0 then 1 else 0) ⟨0, by omega, by simp⟩) he0.2
  have hda10 : getS s10 (dlay.dAddr a) FP_L_W = D a :=
    (getS_congr fun l hl => hmem_5_10 _ (by have := (dlay.dAddr_ok (by omega : a < k)).lt_pow64; omega)
      (not_enumAllMod_dAddr dlay (by omega) hl)).trans (hD5 a (by omega))
  obtain ⟨s32, r_cmp, hpc32, hregs32, hmem_10_32, hx10_32⟩ := run_dstep_primal_cmp dlay (by omega) (by omega) (by omega)
    hA.hLW_pos hA.hLW_lt hbr_nn
    (lt_of_le_of_lt (mul_le_mul (by decide : (2047 : Int) ≤ 2048) hbr_lt_rem0.le hbr_nn (by decide : (0 : Int) ≤ 2048)) hpr_en.2.2)
    (hD_err a (by omega)).1.le
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by unfold thNum; split_ifs <;> decide : (thNum (stop - a) : Int) ≤ 2048) (hD_err a (by omega)).1.le) (hD_err a (by omega)).2.1)
    hpc10 hregs10 hst10.hptrs.hpeb0 hptrs10.hpbr
    ((hmem_5_10 _ (by omega) (not_enumAllMod_db dlay 216)).trans ha_5)
    ((hmem_5_10 _ (by omega) (not_enumAllMod_db dlay 224)).trans hstop_5) hbr10 hda10
  have hmem_s_32 : MemExcept s s32 (DirectStepMod dlay) :=
    hmem_s_10.trans (hmem_10_32.mono fun _ h => Or.inr (Or.inl (by unfold InRange at h ⊢; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega)))
  have hst32 : SDStatic dlay s32 := sdStatic_of_loopMod hst (hmem_s_32.mono fun _ => directStepMod_to_sdLoopMod dlay)
  have hstk32 : HasSDStack dlay sp frs s32 := hasSDStack_of_directStepMod hstk hmem_s_32
  have hhdr32 : rdW s32 (dlay.db + 200) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW s32 (dlay.db + 208) = BitVec.ofNat 64 0 ∧
      rdW s32 (dlay.db + 216) = BitVec.ofNat 64 a ∧
      rdW s32 (dlay.db + 224) = BitVec.ofNat 64 stop := by
    have hbb := bBase_le_db dlay
    exact ⟨(hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_enumAllMod_db dlay 200)).trans hra_5),
           (hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_enumAllMod_db dlay 208)).trans hmode_5),
           (hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_enumAllMod_db dlay 216)).trans ha_5),
           (hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_enumAllMod_db dlay 224)).trans hstop_5)⟩
  have hB32 : ∀ r c (hr : r < k) (hc : c < k), getS s32 (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
    (getS_congr fun l hl => (hmem_10_32 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega)
      (not_slot16_20_ge_bBase dlay (by simp only [FPLayout.bAddr]; omega))).trans
      (hmem_5_10 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_enumAllMod_bAddr dlay hr hc hl))).trans (hB5 r c hr hc)
  have hD32 : ∀ j < k, getS s32 (dlay.dAddr j) FP_L_W = D j := fun j hj =>
    (getS_congr fun l hl => (hmem_10_32 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
      (not_slot16_20_ge_bBase dlay (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans
      (hmem_5_10 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_enumAllMod_dAddr dlay hj hl))).trans (hD5 j hj)
  have hMU32 : ∀ i j, i < k → j < i → getS s32 (dlay.muAddr i j) FP_L_MU = MU i j := fun i j hi hj =>
    (getS_congr fun l hl => (hmem_10_32 _ (by have := (dlay.muAddr_ok hi hj).lt_pow64; omega)
      (not_slot16_20_ge_bBase dlay (by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans
      (hmem_5_10 _ (by have := (dlay.muAddr_ok hi hj).lt_pow64; omega) (not_enumAllMod_muAddr dlay hi hj hl))).trans (hMU5 i j hi hj)
  have hrun_s_32 : GuardedRunsLe regions s s32
      (110 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap))
      (110 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) := by
    have ra := ((((hr_pre5.thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
      (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10
    have hmono := cyEn128Chernoff_mono (le_refl (stop - a)) (hchP_ub.trans (fpNodeUB_mono hch_ub))
    exact (ra.thenDo r_cmp).mono (by omega) (by omega)
  have hpr_euc := hA.hprimal_euclid R MU D bestX a (stop - a) (by omega) hq2 hqK hlat hinv hgs_lo hnz10 hmin10
  by_cases hlt : 2047 * fpRho FP_P MU D a (stop - a) bestX < (thNum (stop - a) : Int) * D a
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
          FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega), hptrs10.hpbx]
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
    have hpost_lll := hA.hpost_primal_lll R R1 MU D a (stop - a) hq2 hqK (by omega) hlat hinv hblk39 (by
      intro t ht
      have heq : rowMax k (fromFinRow k R1) (a + t) = rowMax k B1 (a + t) := by
        unfold rowMax; refine Finset.sup_congr rfl fun c hc => ?_
        have hck := Finset.mem_range.mp hc; simp [fromFinRow, R1, toFinRow, show a + t < k by omega, hck]
      rw [heq]; exact hrm39 t ht)
    obtain ⟨s45, Rf, MUf, Df, r45, hpc45, hregs45, hmem45, hstk45, hlat_f1, hsod45, hbD45, hdt45, hinvf, _, _, _, hBf, hDf, hMUf⟩ :=
      run_fplll_run dlay p R1 (maxSwaps := maxSwaps) (ret := 2999) (sp := sp) (frs := frs)
        hA.hk2 (by omega) hdet1 hpost_lll.1 hpost_lll.2 hpc44 hx1_44 hregs44 hstk44 hst44.htone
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
    -- Math proof of `gsSqQ R1 a < (993/1000) * gsSqQ R a`, `1000 * bD R1 (a+1) < 993 * bD R (a+1)`, and `PrimalPostMin`!
    have hgs1_le_proj : (gsSqQ R1 a (by omega) : ℝ) ≤ (fpProjQForm R a (stop - a) (by omega) bestX : ℝ) := by
      exact_mod_cast gsSqQ_le_fpProjQForm_of_primal_euclid' hdetR hdet1 (by omega) (by omega) hgnz hblk39
        (fun c hc => by
          have h1 := hsum39 c hc
          simpa only [R1, toFinRow, fromFinRow, hc, show a < k by omega, and_self, dite_true] using
            h1.trans (Finset.sum_congr rfl fun t ht => by
              have htq := Finset.mem_range.mp ht
              simp only [htq, dite_true, fromFinRow, show a + t < k by omega, hc, and_self]))
    have hth_le2046 : (thNum (stop - a) : Int) * D a ≤ 2046 * D a :=
      mul_le_mul_of_nonneg_right (by unfold thNum; split_ifs <;> decide) (hD_err a (by omega)).1.le
    have hproj_lt_one : (fpProjQForm R a (stop - a) (by omega) bestX : ℝ) < (gsSqQ R a (by omega) : ℝ) :=
      primal_pass_lt_one (S := (2 : ℝ) ^ FP_P) (pow_pos (by norm_num) FP_P)
        (by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1) (lt_of_lt_of_le hlt hth_le2046) hpr_euc.2.2.2.1 (hD_err a (by omega)).2.2.2
    have hgs1_lt_one : (gsSqQ R1 a (by omega) : ℝ) < (gsSqQ R a (by omega) : ℝ) :=
      lt_of_le_of_lt hgs1_le_proj hproj_lt_one
    have hbDa_eq : bD (gramMat R1) a = bD (gramMat R) a :=
      bD_eq_of_prefixSpanEqB_fp hdetR (by omega) (hblk39.2 a (by omega) (Or.inl le_rfl))
    have hbD1_lt : bD (gramMat R1) (a + 1) < bD (gramMat R) (a + 1) := by
      have hpos_a : (0 : ℝ) < (bD (gramMat R) a : ℝ) := by exact_mod_cast bD_gram_pos R hdetR (by omega)
      have h1 : (gsSqQ R1 a (by omega) : ℝ) = (bD (gramMat R1) (a + 1) : ℝ) / (bD (gramMat R) a : ℝ) := by
        rw [gsSqQ_eq_bD_div R1 hdet1 (by omega), hbDa_eq]; push_cast; rfl
      have h2 : (gsSqQ R a (by omega) : ℝ) = (bD (gramMat R) (a + 1) : ℝ) / (bD (gramMat R) a : ℝ) := by
        rw [gsSqQ_eq_bD_div R hdetR (by omega)]; push_cast; rfl
      rw [h1, h2] at hgs1_lt_one
      have hmul := mul_lt_mul_of_pos_right hgs1_lt_one hpos_a
      rw [div_mul_cancel₀ _ hpos_a.ne', div_mul_cancel₀ _ hpos_a.ne'] at hmul
      exact Int.cast_lt.mp hmul
    have hdrop1 : stop - a ≤ 38 → (400 : Int) * bD (gramMat R1) (a + 1) < (397 : Int) * bD (gramMat R) (a + 1) := fun hq38 => by
      have hlt2031 : 2047 * fpRho FP_P MU D a (stop - a) bestX < 2031 * D a := by
        simpa only [thNum, show ¬(38 < stop - a) by omega, ↓reduceIte, Nat.cast_ofNat] using hlt
      have hproj_lt397 : (fpProjQForm R a (stop - a) (by omega) bestX : ℝ) < (397 / 400 : ℝ) * (gsSqQ R a (by omega) : ℝ) :=
        primal_pass_lt_397 (S := (2 : ℝ) ^ FP_P) (pow_pos (by norm_num) FP_P)
          (by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1) hlt2031 hpr_euc.2.2.2.1 (hD_err a (by omega)).2.2.2
      have hgs1_lt397 : (gsSqQ R1 a (by omega) : ℝ) < (397 / 400 : ℝ) * (gsSqQ R a (by omega) : ℝ) :=
        lt_of_le_of_lt hgs1_le_proj hproj_lt397
      have hpos_a : (0 : ℝ) < (bD (gramMat R) a : ℝ) := by exact_mod_cast bD_gram_pos R hdetR (by omega)
      have h1 : (gsSqQ R1 a (by omega) : ℝ) = (bD (gramMat R1) (a + 1) : ℝ) / (bD (gramMat R) a : ℝ) := by
        rw [gsSqQ_eq_bD_div R1 hdet1 (by omega), hbDa_eq]; push_cast; rfl
      have h2 : (gsSqQ R a (by omega) : ℝ) = (bD (gramMat R) (a + 1) : ℝ) / (bD (gramMat R) a : ℝ) := by
        rw [gsSqQ_eq_bD_div R hdetR (by omega)]; push_cast; rfl
      rw [h1, h2] at hgs1_lt397
      have hmul := mul_lt_mul_of_pos_right hgs1_lt397 hpos_a
      rw [div_mul_cancel₀ _ hpos_a.ne', mul_div_assoc', div_mul_cancel₀ _ hpos_a.ne'] at hmul
      have hR : ((400 * bD (gramMat R1) (a + 1) : Int) : ℝ) < ((397 * bD (gramMat R) (a + 1) : Int) : ℝ) := by
        push_cast; linarith
      exact Int.cast_lt.mp hR
    have hdropf : stop - a ≤ 38 → (400 : Int) * bD (gramMat Rf) (a + 1) < (397 : Int) * bD (gramMat R) (a + 1) := fun hq38 => by
      have := hbD45 (a + 1) (by omega); have := hdrop1 hq38; linarith
    have hpm : PrimalPostMin R Rf a stop := by
      refine ⟨gsSqR R1 a, gsSqR_pos R1 hdet1 (by omega), ?_, ?_, ?_⟩
      · have hbD1 : (bD (gramMat R1) (a + 1) : ℝ) = (bD (gramMat R) a : ℝ) * gsSqR R1 a := by
          rw [gsSqR_eq R1 (by omega), gsSqQ_eq_bD_div R1 hdet1 (by omega), hbDa_eq]
          have hpos_a : (0 : ℝ) < (bD (gramMat R) a : ℝ) := by exact_mod_cast bD_gram_pos R hdetR (by omega)
          push_cast; rw [mul_div_cancel₀ _ hpos_a.ne']
        have hle : (bD (gramMat Rf) (a + 1) : ℝ) ≤ (bD (gramMat R1) (a + 1) : ℝ) := by exact_mod_cast hbD45 (a + 1) (by omega)
        linarith
      · rw [gsSqR_eq R1 (by omega), gsSqR_eq R (by omega)]; exact hgs1_lt_one.le
      · intro _ _ z hnz_z
        rw [gsSqR_eq R1 (by omega)]
        by_cases hbig : (gsSqQ R a (by omega) : ℝ) < (fpProjQForm R a (stop - a) (by omega) z : ℝ)
        · have hga : (0 : ℝ) < (gsSqQ R a (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1
          linarith
        · push Not at hbig
          exact primal_postMin_le (S := (2 : ℝ) ^ FP_P) (pow_pos (by norm_num) FP_P)
            (by exact_mod_cast (bStar_props R1 hdet1 a (by omega)).2.1.le)
            hgs1_le_proj (hmin10 z hnz_z) hpr_euc.2.2.2.1 (hpr_euc.2.2.2.2 z hnz_z hbig)
    -- DirtyTrack composition
    have hdir_s_44 : ∀ slot : Fin 2, slot.val < sp →
        let fr := frs slot
        (a + 1 = fr.base ∨ a + 1 = fr.cut ∨ a + 1 = fr.stop → rdW s44 (dlay.frameDirty slot.val) = BitVec.ofNat 64 1) ∧
        (a + 1 ≠ fr.base ∧ a + 1 ≠ fr.cut ∧ a + 1 ≠ fr.stop → rdW s44 (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val)) := fun slot hsl => by
      have h0 := hdir43 slot hsl
      have hpres_s_42 : rdW s42 (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val) := by
        have ha_d : dlay.db + 192 ≤ dlay.frameDirty slot.val ∧ dlay.frameDirty slot.val < dlay.db + 416 := by
          unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega
        have hbb := bBase_le_db dlay
        rw [rdW_of_mem_eq hm42_39, hmem_32_39 _ (by omega) (not_primalEuclidMod_ctrl dlay (by omega) ha_d.1 ha_d.2),
            hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega)),
            hmem_5_10 _ (by omega) (by have := not_enumAllMod_db dlay (dlay.frameDirty slot.val - dlay.db); rwa [Nat.add_sub_cancel' (by omega)] at this),
            hmem_s_5 _ (by omega) (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)]
      exact ⟨fun h => by rw [rdW_of_mem_eq hm44]; exact h0.1 h,
             fun h => by rw [rdW_of_mem_eq hm44, h0.2 h, hpres_s_42]⟩
    have hdt_45 : DirtyTrack dlay 397 400 sp_chk frs R Rf s s45 := by
      by_cases hq38 : stop - a ≤ 38
      · exact dirtyTrack_euclid_mark_fplll (mode := 0) (a := a) (stop := stop) hsp_le hdetR hdet1 (by omega) hq2
          hA.hd_swap_397 hdisj hblk39 (hdrop1 hq38) hdir_s_44 hdt45 hbD45
      · have hsp0 := hsp_gt38 (by omega)
        exact fun slot hsl => absurd hsl (by omega)
    have hdt_f : DirtyTrack dlay 397 400 sp_chk frs R Rf s sf :=
      dirtyTrack_of_mem_right hdt_45 (fun _ _ => rdW_of_mem_eq (hmf.trans hm46) _)
    have hrun_tail : GuardedRunsLe regions s32 sf
        (115 + cyEuclidPrimal128 k (stop - a) BuP + cyFPLLL k (2 * maxSwaps + k))
        (115 + cyEuclidPrimal128 k (stop - a) BuP + cyFPLLL k (2 * maxSwaps + k)) := by
      have ra := ((((((GuardedRunsLe.of_exact r33).thenDo r34).thenDo (GuardedRunsLe.of_exact r35)).thenDo
        (GuardedRunsLe.of_exact r36)).thenDo (GuardedRunsLe.of_exact r37)).thenDo (GuardedRunsLe.of_exact r38)).thenDo r39
      have rb := (((((r40.thenDo (GuardedRunsLe.of_exact r41)).thenDo (GuardedRunsLe.of_exact r42)).thenDo r43).thenDo
        (GuardedRunsLe.of_exact r44)).thenDo r45).thenDo ((GuardedRunsLe.of_exact r46).thenDo rf)
      exact (ra.thenDo rb).mono (by omega) (by omega)
    have hcy_all : (110 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) +
        (115 + cyEuclidPrimal128 k (stop - a) BuP + cyFPLLL k (2 * maxSwaps + k)) ≤
        cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap :=
      (le_of_eq (by unfold cyDirectStepPrimal; ring)).trans (le_max_left _ _)
    refine ⟨sf, true, Rf, MUf, Df, (hrun_s_32.thenDo hrun_tail).mono hcy_all hcy_all,
      hpcf, hx10f, hregsf, sdStatic_of_loopMod hst (hmem_s_f.mono fun _ => directStepMod_to_sdLoopMod dlay),
      hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f,
      (rdW_of_mem_eq hmf _).trans hhdr_46.2.1, (rdW_of_mem_eq hmf _).trans hhdr_46.2.2.1, (rdW_of_mem_eq hmf _).trans hhdr_46.2.2.2,
      sameRowLat_trans hlat_f1 hlat_1, hinvf, hdt_f, ?_, ?_,
      fun h => Bool.noConfusion h, fun _ => ⟨hdropf, hpm⟩,
      fun r c hr hc => by rw [getS_of_mem_eq (hmf.trans hm46)]; exact hBf r c hr hc,
      fun j hj => by rw [getS_of_mem_eq (hmf.trans hm46)]; exact hDf j hj,
      fun i j hi hij => by rw [getS_of_mem_eq (hmf.trans hm46)]; exact hMUf i j hi hij⟩
    · intro m hm houter
      have hsp1 := hblk39.2 m hm (by rcases houter with h|h; exact Or.inl h; exact Or.inr (by omega))
      have hbD1 := bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1
      have hsodf := spanOrDropB_mono_ratio hdet1 hm p.hd_swap_den_pos (by decide) hA.hd_swap_9916 (hsod45 m hm)
      rcases hsodf with ⟨heq, hsp2⟩ | hdrop
      · exact Or.inl ⟨heq.trans hbD1, hsp1.trans hsp2⟩
      · exact Or.inr (by rwa [hbD1] at hdrop)
    · intro m hm hcase
      rcases hcase with h1 | h2 | rfl
      · have hsp1 := hblk39.2 m hm (Or.inl h1)
        rw [← bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1]; exact hbD45 m hm
      · have hsp1 := hblk39.2 m hm (Or.inr (by omega))
        rw [← bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1]; exact hbD45 m hm
      · have := hbD45 (a + 1) (by omega); linarith only [hbD1_lt, this]
  · -- CLEAN (`passed = false`): 2988 taken -> lbl_dstep_ret0 (3081..3084)
    have hge_0 : ¬ BitVec.slt (s32.getReg .x10) (s32.getReg .x0) := by
      rw [hx10_32, if_neg hlt, getReg_x0]; split_ifs <;> decide
    obtain ⟨s33, r33, hpc33, hm33, hr33⟩ := step_bge_ex (idx := 2988) (target := lbl_dstep_ret0) (by omega) hpc32 dec_2988
      (Or.inl ⟨hge_0, pc_branch_fwd (idx := 2988) (off := 372) (target := 3081) (by decide) (by omega)⟩)
    have hregs33 : FPRegs dlay.toFPLayout s33 := FPRegs.of_sregs (fun r _ => hr33 r) hregs32
    obtain ⟨sf, rf, hpcf, hmf, hregsf, hx10f⟩ := run_dstep_ret dlay false hret hpc33 hregs33 ((rdW_of_mem_eq hm33 _).trans hhdr32.1)
    have hm_32_f : sf.mem = s32.mem := hmf.trans hm33
    have hmem_s_f : MemExcept s sf (DirectStepMod dlay) := hmem_s_32.trans (MemExcept.of_mem_eq hm_32_f _)
    have hclean_lo : PrimalCleanFP 9919 10000 R a stop := by
      intro _ _ z hnz_z
      by_cases hbig : gsSqQ R a (by omega) < fpProjQForm R a (stop - a) (by omega) z
      · have hga := (bStar_props R hdetR a (by omega)).2.1; push_cast; linarith only [hbig, hga]
      · push Not at hbig
        have hge2031 : 2031 * D a ≤ 2047 * fpRho FP_P MU D a (stop - a) bestX :=
          le_trans (mul_le_mul_of_nonneg_right (by unfold thNum; split_ifs <;> decide) (hD_err a (by omega)).1.le) (not_lt.mp hlt)
        have hR : ((9919 : ℚ) * gsSqQ R a (by omega) : ℝ) ≤ ((10000 : ℚ) * fpProjQForm R a (stop - a) (by omega) z : ℝ) := by
          push_cast
          exact primal_clean_lo (S := (2 : ℝ) ^ FP_P) (pow_pos (by norm_num) FP_P)
            (by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1) hge2031
            (hmin10 z hnz_z) (hD_err a (by omega)).2.2.1 (hpr_euc.2.2.2.2 z hnz_z (by exact_mod_cast hbig))
        exact_mod_cast hR
    have hclean_hi : 38 < stop - a → PrimalCleanFP 999509 1000000 R a stop := fun hgt38 => by
      intro _ _ z hnz_z
      by_cases hbig : gsSqQ R a (by omega) < fpProjQForm R a (stop - a) (by omega) z
      · have hga := (bStar_props R hdetR a (by omega)).2.1; push_cast; linarith only [hbig, hga]
      · push Not at hbig
        have hge2046 : 2046 * D a ≤ 2047 * fpRho FP_P MU D a (stop - a) bestX := by
          have h := not_lt.mp hlt
          simpa only [thNum, hgt38, ↓reduceIte, Nat.cast_ofNat] using h
        have hR : ((999509 : ℚ) * gsSqQ R a (by omega) : ℝ) ≤ ((1000000 : ℚ) * fpProjQForm R a (stop - a) (by omega) z : ℝ) := by
          push_cast
          exact primal_clean_hi (S := (2 : ℝ) ^ FP_P) (pow_pos (by norm_num) FP_P)
            (by exact_mod_cast (bStar_props R hdetR a (by omega)).2.1) hge2046
            (hmin10 z hnz_z) (hD_err a (by omega)).2.2.1 (hpr_euc.2.2.2.2 z hnz_z (by exact_mod_cast hbig))
        exact_mod_cast hR
    have hdt_f : DirtyTrack dlay 397 400 sp_chk frs R R s sf := fun slot hsl => by
      have ha_d : dlay.db + 192 ≤ dlay.frameDirty slot.val ∧ dlay.frameDirty slot.val < dlay.db + 416 := by
        unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega
      have heq : rdW sf (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val) := by
        have hbb := bBase_le_db dlay
        rw [rdW_of_mem_eq hm_32_f,
            hmem_10_32 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega)),
            hmem_5_10 _ (by omega) (by have := not_enumAllMod_db dlay (dlay.frameDirty slot.val - dlay.db); rwa [Nat.add_sub_cancel' (by omega)] at this),
            hmem_s_5 _ (by omega) (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)]
      exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩
    have hcy_all : (110 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) + 21 ≤
        cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap := by
      refine le_trans ?_ (le_max_left (cyDirectStepPrimal k (stop - a) maxSwaps BuP nodeCap) _)
      unfold cyDirectStepPrimal
      exact Nat.le_trans (Nat.le_trans (by
        have h1 : (110 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) + 21 =
            131 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap) := by ring
        rw [h1]
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 131 ≤ 225) _) _) _)
        (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    exact ⟨sf, false, R, MU, D,
      (hrun_s_32.thenDo (((GuardedRunsLe.of_exact r33).thenDo rf).mono (by omega) (by omega))).mono hcy_all hcy_all,
      hpcf, hx10f, hregsf, sdStatic_of_loopMod hst (hmem_s_f.mono fun _ => directStepMod_to_sdLoopMod dlay),
      hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f,
      (rdW_of_mem_eq hm_32_f _).trans hhdr32.2.1, (rdW_of_mem_eq hm_32_f _).trans hhdr32.2.2.1, (rdW_of_mem_eq hm_32_f _).trans hhdr32.2.2.2,
      hlat, hinv, hdt_f, fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      fun _ => ⟨rfl, hclean_lo, hclean_hi⟩, fun h => Bool.noConfusion h,
      fun r c hr hc => by rw [getS_of_mem_eq hm_32_f]; exact hB32 r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm_32_f]; exact hD32 j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm_32_f]; exact hMU32 i j hi hij⟩

/-- Dual helper 1 (`3003..3023`): switches `FPRegs` to `dlay.dualEnumLayout` and jumps to `lbl_fp_enum_block128`. -/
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
      s31.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block128) ∧
      s31.mem = s10.mem ∧
      FPRegs dlay.dualEnumLayout.toFPLayout s31 ∧
      s31.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3024) ∧
      s31.getReg .x10 = BitVec.ofNat 64 0 ∧
      s31.getReg .x11 = BitVec.ofNat 64 (stop - a) := by
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 52 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 52 by decide)
  have hdb9r := dlay.dbHdr_ok.toRead.word (show 9 < 52 by decide)
  have hdb10r := dlay.dbHdr_ok.toRead.word (show 10 < 52 by decide)
  have hdb11r := dlay.dbHdr_ok.toRead.word (show 11 < 52 by decide)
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
  obtain ⟨s16, r16, hpc16, hm16, hx8_16, hr16⟩ := step_li_nat_ex (idx := 3008) (rd := .x8) (rd_nat := FP_DUAL_Q)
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
  have hx8_22 : s22.getReg .x8 = BitVec.ofNat 64 FP_DUAL_Q :=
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
  obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (idx := 3023) (target := lbl_fp_enum_block128) (by decide) hpc30 dec_3023
    (pc_jal_bwd (idx := 3023) (off := 2093400) (target := 2085) (by decide) (by decide) (by decide) (by decide)) (by decide)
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

/-- Dual helper 2 (`3024..3035`): restores `x5 = db` (via 2× `-720` = `-1440`) and reloads `FPRegs dlay.toFPLayout`. -/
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
  have hdb14r := dlay.dbHdr_ok.toRead.word (show 14 < 52 by decide)
  have hdb15r := dlay.dbHdr_ok.toRead.word (show 15 < 52 by decide)
  have hdb16r := dlay.dbHdr_ok.toRead.word (show 16 < 52 by decide)
  have hdb17r := dlay.dbHdr_ok.toRead.word (show 17 < 52 by decide)
  have hdb18r := dlay.dbHdr_ok.toRead.word (show 18 < 52 by decide)
  have hdb19r := dlay.dbHdr_ok.toRead.word (show 19 < 52 by decide)
  have hdb20r := dlay.dbHdr_ok.toRead.word (show 20 < 52 by decide)
  have hdb21r := dlay.dbHdr_ok.toRead.word (show 21 < 52 by decide)
  have hdb22r := dlay.dbHdr_ok.toRead.word (show 22 < 52 by decide)
  have hdb23r := dlay.dbHdr_ok.toRead.word (show 23 < 52 by decide)
  have hdsb_lt64 : dlay.dualSb < 2 ^ 64 := by
    have h1 := dlay.sdEnd_lt_pow64; have h2 := dlay.sdEnd_eq; have h3 := dlay.dualEb_eq; omega
  have hx21_32 : s32.getReg .x21 = BitVec.ofNat 64 dlay.dualSb := hregs32_dual.hx21
  obtain ⟨s33a, r33a, hpc33a, hm33a, hx5_33a, hr33a⟩ := step_addi_neg_nat_ex (idx := 3024) (off := 720)
    (by decide) hpc32 dec_3024 hx21_32 (by decide) (by decide) (by decide) (by decide)
    (by rw [dlay.dualSb_eq]; omega) hdsb_lt64
  obtain ⟨s33, r33b, hpc33, hm33b, hx5_33, hr33b⟩ := step_addi_neg_nat_ex (idx := 3025) (off := 720)
    (by decide) hpc33a dec_3025 hx5_33a (by decide) (by decide) (by decide) (by decide)
    (by rw [dlay.dualSb_eq]; omega) (by omega)
  rw [show dlay.dualSb - 720 - 720 = dlay.db by rw [dlay.dualSb_eq]; omega] at hx5_33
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

/-- Dual helper 3 (`3036..3065`): computes `bi_cmp_s(2047 * dualBestRem, thNum (stop - a) * dualD[0])`. -/
private theorem run_dstep_dual_cmp {regions : MemoryRegions} {k inL outL a stop : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {dbrVal dd0Val : Int} {s43 : State}
    (hq_le : a ≤ stop) (hstop_lt63 : stop < 2 ^ 63)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 60)
    (hdbr_nn : 0 ≤ dbrVal) (hdbr_fit : 2047 * dbrVal < (2 : Int) ^ (64 * FP_L_W - 1))
    (hdd0_nn : 0 ≤ dd0Val) (hdd0_fit : (thNum (stop - a) : Int) * dd0Val < (2 : Int) ^ (64 * FP_L_W - 1))
    (hpc43 : s43.pc = BitVec.ofNat 64 (4096 + 4 * 3036))
    (hregs43 : FPRegs dlay.toFPLayout s43)
    (hx5_43 : s43.getReg .x5 = BitVec.ofNat 64 dlay.db)
    (hpdeb : rdW s43 (dlay.db + 96) = BitVec.ofNat 64 dlay.dualEb)
    (hpdd : rdW s43 (dlay.db + 80) = BitVec.ofNat 64 dlay.dualDBase)
    (hpbr : rdW s43 (dlay.dualEb + 104) = BitVec.ofNat 64 dlay.dualEnumLayout.bestRemAddr)
    (ha_w : rdW s43 (dlay.db + 216) = BitVec.ofNat 64 a)
    (hstop_w : rdW s43 (dlay.db + 224) = BitVec.ofNat 64 stop)
    (hdbr_val : getS s43 dlay.dualEnumLayout.bestRemAddr FP_L_W = dbrVal)
    (hdd0_val : getS s43 (dlay.dualDAddr 0) FP_L_W = dd0Val) :
    ∃ s62 : State,
      GuardedRunsLe regions s43 s62 (60 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (60 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) ∧
      s62.pc = BitVec.ofNat 64 (4096 + 4 * 3066) ∧
      FPRegs dlay.toFPLayout s62 ∧
      MemExcept s43 s62 (fun addr => InRange addr (dlay.slot 16) (dlay.slot 20)) ∧
      s62.getReg .x10 = (if 2047 * dbrVal < (thNum (stop - a) : Int) * dd0Val then BitVec.ofInt 64 (-1)
        else if (thNum (stop - a) : Int) * dd0Val < 2047 * dbrVal then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb10r := dlay.dbHdr_ok.toRead.word (show 10 < 52 by decide)
  have hdb12r := dlay.dbHdr_ok.toRead.word (show 12 < 52 by decide)
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 52 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 52 by decide)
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
  obtain ⟨s47, r47, hpc47, hm47, hx12_47, hr47⟩ := step_li_nat_ex (idx := 3041) (rd := .x12) (rd_nat := 2047)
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
  obtain ⟨s50, r50, hpc50, hreg50, hmem50, hmul50⟩ := run_bi_mul_small (ret := 3044) (m := BitVec.ofNat 64 2047)
    hsl16_ok dlay.dualEnumLayout.bestRem_ok.toRead (Or.inr (Or.inl hsl16_lt_dbr)) hLW_lt (by decide) hpc49 hx1_49
    ((hr49 .x10 (by decide)).trans ((hr48 .x10 (by decide)).trans ((hr47 .x10 (by decide)).trans hx10_46)))
    ((hr49 .x11 (by decide)).trans ((hr48 .x11 (by decide)).trans ((hr47 .x11 (by decide)).trans ((hr46 .x11 (by decide)).trans
      (by rw [hx11_45, rdW_of_mem_eq hm44, hpbr])))))
    ((hr49 .x12 (by decide)).trans ((hr48 .x12 (by decide)).trans hx12_47))
    ((hr49 .x13 (by decide)).trans hx13_48)
  have hregs50 : FPRegs dlay.toFPLayout s50 := FPRegs.of_leaf hreg50 hregs49
  have hsl16_val : getS s50 (dlay.slot 16) FP_L_W = 2047 * dbrVal := by
    have hsrc : getS s49 dlay.dualEnumLayout.bestRemAddr FP_L_W = dbrVal := by rw [getS_of_mem_eq hm49_43, hdbr_val]
    have h := getS_mul_small_nat hLW_pos (by decide : 2047 < 2 ^ 64) hmul50 (by rw [hsrc]; exact hdbr_nn)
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
  have hx6_53 : s53.getReg .x6 = BitVec.ofNat 64 (stop - a) :=
    (hr53 .x6 (by decide)).trans ((hr52 .x6 (by decide)).trans hx6_51c)
  obtain ⟨s54, r54, hpc54, hm54, hx12_54, hr54⟩ := step_thresh999_ex (idx := 3052) (q := stop - a) (by decide) (by omega) hpc53 hx6_53 dec_3052 dec_3053 dec_3054 dec_3055
  obtain ⟨s55, r55, hpc55, hm55, hx13_55, hr55⟩ := step_mv_bv_ex (idx := 3056) (by decide) hpc54 dec_3056
    ((hr54 .x9 (by decide) (by decide)).trans ((hr53 .x9 (by decide)).trans hregs52.hx9)) (by decide)
  obtain ⟨s56, r56, hpc56, hm56, hx1_56, hr56⟩ := step_jal_ex (idx := 3057) (target := lbl_bi_mul_small) (by decide) hpc55 dec_3057
    (pc_jal_bwd (idx := 3057) (off := 2087952) (target := 757) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm56_50 : s56.mem = s50.mem :=
    hm56.trans (hm55.trans (hm54.trans (hm53.trans (hm52.trans (hm51c.trans (hm51b.trans (hm51a.trans hm51)))))))
  have hregs56 : FPRegs dlay.toFPLayout s56 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr56 r hne.1).trans ((hr55 r hne.2.2.2.2).trans ((hr54 r hne.2.1 hne.2.2.2.1).trans (hr53 r hne.2.2.1)))) hregs52
  have hsl18_lt_dd0 : dlay.slot 18 + 8 * FP_L_W ≤ dlay.dualDAddr 0 := by
    have he := dlay.enumEnd_eq
    simp only [FPSlideDualLayout.dualDAddr, FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase,
      FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase,
      FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
      FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s57, r57, hpc57, hreg57, hmem57, hmul57⟩ := run_bi_mul_small (ret := 3058) (m := BitVec.ofNat 64 (thNum (stop - a)))
    hsl18_ok (dlay.dualDAddr_ok (by decide : 0 < FP_DUAL_Q)).toRead (Or.inr (Or.inl hsl18_lt_dd0)) hLW_lt (by decide) hpc56 hx1_56
    ((hr56 .x10 (by decide)).trans ((hr55 .x10 (by decide)).trans ((hr54 .x10 (by decide) (by decide)).trans hx10_53)))
    ((hr56 .x11 (by decide)).trans ((hr55 .x11 (by decide)).trans ((hr54 .x11 (by decide) (by decide)).trans ((hr53 .x11 (by decide)).trans
      (by rw [hx11_52, rdW_of_mem_eq (hm51c.trans (hm51b.trans (hm51a.trans hm51))), hmem_43_50 _ (by omega) (not_slot16_ge_bBase dlay (by have := bBase_le_db dlay; omega)), hpdd]; simp [FPSlideDualLayout.dualDAddr])))))
    ((hr56 .x12 (by decide)).trans ((hr55 .x12 (by decide)).trans hx12_54))
    ((hr56 .x13 (by decide)).trans hx13_55)
  have hregs57 : FPRegs dlay.toFPLayout s57 := FPRegs.of_leaf hreg57 hregs56
  have hmem_50_57 : MemExcept s50 s57 (fun addr => InRange addr (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm56_50 _).trans (MemExcept.of_memOnlyIn_range hmem57)
  have hdd0_56 : getS s56 (dlay.dualDAddr 0) FP_L_W = dd0Val := by
    rw [getS_of_mem_eq hm56_50]
    exact (getS_congr fun l hl => hmem_43_50 _ (by have := (dlay.dualDAddr_ok (by decide : 0 < FP_DUAL_Q)).lt_pow64; omega)
      (not_slot16_ge_bBase dlay (by
        have hbb := bBase_le_db dlay
        simp only [FPSlideDualLayout.dualDAddr, FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase,
          FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase]; omega))).trans hdd0_val
  have hsl18_val : getS s57 (dlay.slot 18) FP_L_W = (thNum (stop - a) : Int) * dd0Val := by
    have hth_lt : thNum (stop - a) < 2 ^ 64 := by unfold thNum; split_ifs <;> decide
    have h := getS_mul_small_nat hLW_pos hth_lt hmul57 (by rw [hdd0_56]; exact hdd0_nn)
      (by rw [hdd0_56]; exact hdd0_fit)
    rw [hdd0_56] at h; exact h
  have hsl16_57 : getS s57 (dlay.slot 16) FP_L_W = 2047 * dbrVal := by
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
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3L1 fuel3L2 nodeCapLLL18 nodeCapLLL19 nodeCapLLL27 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3L1 fuel3L2 nodeCapLLL18 nodeCapLLL19 nodeCapLLL27)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a stop ret sp sp_chk nodeCap : Nat} {frs : Fin 2 → SDBoundaries} {s : State}
    (hq2 : 2 ≤ stop - a) (hqK : stop - a ≤ FP_DUAL_Q) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64) (hsp_le : sp_chk ≤ sp)
    (hsp_gt38 : 38 < stop - a → sp_chk = 0)
    (hdisj : StackDisjoint 1 a stop sp_chk frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hch : ∃ ch : ChernoffProfile (stop - a) (fun j => gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j))),
      ch.nodeUB ≤ nodeCap ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 11 / 10)
    (hgs_lo : ∀ j < stop - a, gsLoBound (stop - a) ≤ gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j)))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_direct_step))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 1)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 a)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU_mem : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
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
      FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 397 400 sp_chk frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ a ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ a ∨ stop ≤ m ∨ m = stop - 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (passed = false → Rf = R ∧ DualCleanFP 9919 10000 R a stop ∧ (38 < stop - a → DualCleanFP 999509 1000000 R a stop)) ∧
      (passed = true → (stop - a ≤ 38 → (400 : Int) * bD (gramMat Rf) (stop - 1) < (397 : Int) * bD (gramMat R) (stop - 1))) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hq64 : stop - a ≤ FP_MAX_Q := by simp only [FP_DUAL_Q, FP_MAX_Q] at hqK ⊢; omega
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hdb_lt := dlay.db_lt_pow64
  have hdetR := hinv.hdet
  have hD_err := hA.hD_err R MU D hlat hinv
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 52 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 52 by decide)
  obtain ⟨s5, hr_pre5, hpc5, hregs5, hmem_s_5, hst5, hstk5, hra_5, hmode_5, ha_5, hstop_5, hx10_5, hx11_5, hx12_5, hB5, hD5, hMU5⟩ :=
    run_dstep_prologue dlay R MU D hret hpc hra hx10 hx11 hx12 hregs hst hstk hB_mem hD_mem hMU_mem
  have hmem_s_5_ds : MemExcept s s5 (DirectStepMod dlay) :=
    hmem_s_5.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨ch0, hch_ub, hch_c45, hch_f0⟩ := hch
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
  have hds_all := hA.hdual_setup R MU D a (stop - a) hq2 hqK (by omega) hlat hinv hgs_lo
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
  -- Transport dual ChernoffProfile to fixed-point `fpDualDQ q D a j / fpDualDQ q D a 0`
  have harith_den := hds_all.2.1
  have hdD0_eq : fpDualDQ (stop - a) D a 0 = (2 : Int) ^ FP_P := by
    unfold fpDualDQ; rw [Nat.sub_zero]
    exact Int.mul_ediv_cancel_left ((2 : Int) ^ FP_P) (hD_err (a + (stop - a - 1)) (by omega)).1.ne'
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
  obtain ⟨chD, hchD_c50, hchD_f0, hchD_ub⟩ := chernoffProfile_transport ch0 hch_c45
    (fun j hj => div_pos (gsSqR_pos R hdetR (by omega)) (gsSqR_pos R hdetR (by omega))) hpertD
  -- Call `fp_enum_block128` on `dlay.dualEnumLayout` (`0 .. stop - a`, ret = 3024)
  let chD0 : ChernoffProfile (stop - a - 0)
      (fun j => (fpDualDQ (stop - a) D a (0 + j) : ℝ) / (fpDualDQ (stop - a) D a 0 : ℝ)) := {
    c := chD.c, hc_pos := chD.hc_pos, fZ := chD.fZ, fP := chD.fP,
    hfZ_nn := chD.hfZ_nn, hfP_nn := chD.hfP_nn,
    hfZ := fun u hu => by rw [Nat.zero_add]; exact chD.hfZ u hu,
    hfP := fun u hu => by rw [Nat.zero_add]; exact chD.hfP u hu,
    nodeUB := chD.nodeUB, hnodeUB := chD.hnodeUB
  }
  obtain ⟨s32, bestX, r32, hpc32, hregs32_dual, hmem32, hptrs32, hbr32, hbx32, hnz32, hmin32⟩ :=
    run_fp_enum_block128_chernoff dlay.dualEnumLayout (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a)
      (a := 0) (b := stop - a) (ret := 3024) hqK (by omega) (by simpa only [Nat.sub_zero] using harith_den) chD0
      hchD_c50 (by linarith only [hchD_f0, hch_f0])
      hds_all.2.2.1 hpc31 hregs31_dual hx1_31 hx10_31 hx11_31
      (by rw [getS_of_mem_eq hm31_10]; exact hst10.hdtone)
      (fun j hj => by rw [Nat.zero_add, getS_of_mem_eq hm31_10]; exact hdd10 j (by omega))
      (fun i j hi hij => by rw [Nat.zero_add, Nat.zero_add, getS_of_mem_eq hm31_10]; exact hdmu10 i (by omega) j hij)
  have hmem_10_32 : MemExcept s10 s32 (EnumAllMod dlay.dualEnumLayout) :=
    (MemExcept.of_mem_eq hm31_10 _).trans hmem32
  have hmem_s_32 : MemExcept s s32 (DirectStepMod dlay) :=
    hmem_s_10.trans (hmem_10_32.mono fun _ => dualEnumAllMod_to_directStepMod dlay)
  have hst32 : SDStatic dlay s32 := sdStatic_of_loopMod hst (hmem_s_32.mono fun _ => directStepMod_to_sdLoopMod dlay)
  have hhdr32 : rdW s32 (dlay.db + 200) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW s32 (dlay.db + 208) = BitVec.ofNat 64 1 ∧
      rdW s32 (dlay.db + 216) = BitVec.ofNat 64 a ∧
      rdW s32 (dlay.db + 224) = BitVec.ofNat 64 stop :=
    ⟨(hmem_10_32 _ (by omega) (not_dualEnumAllMod_le_db416 dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay (by omega) (by omega))).trans hra_5),
     (hmem_10_32 _ (by omega) (not_dualEnumAllMod_le_db416 dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay (by omega) (by omega))).trans hmode_5),
     (hmem_10_32 _ (by omega) (not_dualEnumAllMod_le_db416 dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay (by omega) (by omega))).trans ha_5),
     (hmem_10_32 _ (by omega) (not_dualEnumAllMod_le_db416 dlay (by omega))).trans ((hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay (by omega) (by omega))).trans hstop_5)⟩
  -- 3024..3035: restore `x5 = db` and `FPRegs dlay.toFPLayout`
  obtain ⟨s43, r_rest, hpc43, hm43_32, hregs43, hx5_43⟩ := run_dstep_dual_restore_regs dlay hpc32 hregs32_dual hst32
  have hdbr_nn : 0 ≤ fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) bestX :=
    fpRho_nonneg (fun j hj => harith_den.hD_pos (by omega))
  have hdbr_lt_rem0 : fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) bestX <
      fpRem0 (fpDualDQ (stop - a) D a 0) := by
    have he0 := fp_e0_in_tree (P := FP_P) (MU := fpDualMUQ (stop - a) MU a) (D := fpDualDQ (stop - a) D a)
      (a := 0) (q := stop - a) (by omega) (by rw [hdD0_eq]; positivity)
    exact lt_of_le_of_lt (hmin32 (fun t => if t = 0 then 1 else 0) ⟨0, by omega, by simp⟩) he0.2
  have hdd0_43 : getS s43 (dlay.dualDAddr 0) FP_L_W = fpDualDQ (stop - a) D a 0 := by
    rw [getS_of_mem_eq hm43_32]
    exact (getS_congr fun l hl => hmem_10_32 _ (by have := (dlay.dualDAddr_ok (by decide : 0 < FP_DUAL_Q)).lt_pow64; omega)
      (not_dualEnumAllMod_dualD0 dlay hl)).trans (hdd10 0 (by omega))
  -- 3036..3065: compare `2047 * dualBestRem` vs `thNum (stop - a) * dualD[0]`
  obtain ⟨s62, r_dcmp, hpc62, hregs62, hmem_43_62, hx10_62⟩ := run_dstep_dual_cmp dlay (by omega) (by omega) hA.hLW_pos hA.hLW_lt
    hdbr_nn
    (lt_of_le_of_lt (mul_le_mul (by decide : (2047 : Int) ≤ 2048) hdbr_lt_rem0.le hdbr_nn (by decide : (0 : Int) ≤ 2048)) hds_all.2.2.2.1)
    (by rw [hdD0_eq]; exact pow_nonneg (by decide) FP_P)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by unfold thNum; split_ifs <;> decide : (thNum (stop - a) : Int) ≤ 2048) (by rw [hdD0_eq]; exact pow_nonneg (by decide) FP_P)) hds_all.2.2.2.2.1)
    hpc43 hregs43 hx5_43
    ((rdW_of_mem_eq hm43_32 _).trans hst32.hptrs.hpdeb)
    ((rdW_of_mem_eq hm43_32 _).trans hst32.hptrs.hpdd)
    ((rdW_of_mem_eq hm43_32 _).trans (by simpa [dlay.dualEnumLayout_eb] using hptrs32.hpbr))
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
          hmem_10_32 _ hlt64 (not_dualEnumAllMod_le_db416 dlay (by omega)),
          hmem_5_10 _ hlt64 (not_dualSetupMod_bAddr dlay hr hc hl)]).trans (hB5 r c hr hc)
  have hD62 : ∀ j < k, getS s62 (dlay.dAddr j) FP_L_W = D j := fun j hj =>
    (getS_congr fun l hl => by
      have hlt64 : dlay.dAddr j + 8 * l < 2 ^ 64 := by have := (dlay.dAddr_ok hj).lt_pow64; omega
      have hltdb := dAddr_lt_db dlay hj hl
      rw [hmem_32_62 _ hlt64 (not_slot16_20_ge_bBase dlay (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase]; omega)),
          hmem_10_32 _ hlt64 (not_dualEnumAllMod_le_db416 dlay (by omega)),
          hmem_5_10 _ hlt64 (not_dualSetupMod_dAddr dlay hj hl)]).trans (hD5 j hj)
  have hMU62 : ∀ i j, i < k → j < i → getS s62 (dlay.muAddr i j) FP_L_MU = MU i j := fun i j hi hj =>
    (getS_congr fun l hl => by
      have hlt64 : dlay.muAddr i j + 8 * l < 2 ^ 64 := by have := (dlay.muAddr_ok hi hj).lt_pow64; omega
      have hltdb := muAddr_lt_db dlay hi hj hl
      rw [hmem_32_62 _ hlt64 (not_slot16_20_ge_bBase dlay (by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega)),
          hmem_10_32 _ hlt64 (not_dualEnumAllMod_le_db416 dlay (by omega)),
          hmem_5_10 _ hlt64 (not_dualSetupMod_muAddr dlay hi hj hl)]).trans (hMU5 i j hi hj)
  have hrun_s_62 : GuardedRunsLe regions s s62
      (150 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap))
      (150 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) := by
    have ra := ((((hr_pre5.thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
      (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10
    have hmono : cyEn128Chernoff (stop - a - 0) chD0.nodeUB ≤ cyEn128Chernoff (stop - a) (fpNodeUB nodeCap) :=
      cyEn128Chernoff_mono (show stop - a - 0 ≤ stop - a by omega) (hchD_ub.trans (fpNodeUB_mono hch_ub))
    exact (((ra.thenDo r_sw).thenDo r32).thenDo (r_rest.thenDo r_dcmp)).mono (by omega) (by omega)
  have hdu_euc := hA.hdual_euclid R MU D bestX a (stop - a) (by omega) hq2 hqK hlat hinv hgs_lo
    (by simpa only [Nat.sub_zero] using hnz32) (by simpa only [Nat.sub_zero] using hmin32)
  by_cases hlt : 2047 * fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) bestX <
      (thNum (stop - a) : Int) * fpDualDQ (stop - a) D a 0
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
      simpa [dlay.dualEnumLayout_eb] using hptrs32.hpbx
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
        (by unfold FP_DUAL_Q at hqK; omega)
        (by unfold FP_DUAL_Q at hqK; omega)
        hA.hUD_lt hA.hUD_Bu hA.hPhiD_fit (by omega) (by simpa only [Nat.sub_zero] using hnz32)
        hdu_euc.1 hds_all.2.2.2.2.2 hdot_y hpc68 hregs68 (sdStatic_of_mem_eq hst62 hm68_62).hptrs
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
    have hpost_lll := hA.hpost_dual_lll R R1 MU D a (stop - a) hq2 hqK (by omega) hlat hinv hblk69 (by
      have heq : blockMax k a (stop - a) (fromFinRow k R1) = blockMax k a (stop - a) B1 := by
        unfold blockMax rowMax; refine Finset.sup_congr rfl fun t ht => Finset.sup_congr rfl fun c hc => ?_
        have htq := Finset.mem_range.mp ht; have hck := Finset.mem_range.mp hc
        simp [fromFinRow, R1, toFinRow, show a + t < k by omega, hck]
      rw [heq]; exact hbm69)
    obtain ⟨s75, Rf, MUf, Df, r75, hpc75, hregs75, hmem75, hstk75, hlat_f1, hsod75, hbD75, hdt75, hinvf, _, _, _, hBf, hDf, hMUf⟩ :=
      run_fplll_run dlay p R1 (maxSwaps := maxSwaps) (ret := lbl_dstep_ret1) (sp := sp) (frs := frs)
        hA.hk2 (by unfold lbl_dstep_ret1; decide) hdet1 hpost_lll.1 hpost_lll.2 hpc74 hx1_74 hregs74 hstk74 hst74.htone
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
    have hth_le2046 : (thNum (stop - a) : Int) * fpDualDQ (stop - a) D a 0 ≤ 2046 * fpDualDQ (stop - a) D a 0 :=
      mul_le_mul_of_nonneg_right (by unfold thNum; split_ifs <;> decide) (by rw [hdD0_eq]; exact pow_nonneg (by decide) FP_P)
    have hy_lt_one : (gsSqQ R (stop - 1) (by omega) : ℝ) * ∑ c : Fin k, y_dual c ^ 2 < 1 := by
      have h1 := hdu_euc.2.1
      rw [gsSqQ_congr (j := stop - 1) (hj := by omega) (by omega)] at h1
      have hnn : 0 ≤ (gsSqQ R (stop - 1) (by omega) : ℝ) * ∑ c : Fin k, y_dual c ^ 2 :=
        mul_nonneg (by exact_mod_cast (bStar_props R hdetR (stop - 1) (by omega)).2.1.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hcast : (((2 : Int) ^ FP_P : Int) : ℝ) = (2 : ℝ) ^ FP_P := by push_cast; rfl
      exact dual_pass_lt_one (SI := (2 : Int) ^ FP_P) (pow_pos (by decide) FP_P) hnn
        (by have h' := lt_of_lt_of_le hlt hth_le2046; rwa [hdD0_eq] at h') (by rw [hcast]; exact h1)
    have hgs1_gt_one : (gsSqQ R (stop - 1) (by omega) : ℝ) < (gsSqQ R1 (stop - 1) (by omega) : ℝ) := by
      have hpos1 : (0 : ℝ) < (gsSqQ R1 (stop - 1) (by omega) : ℝ) := by exact_mod_cast (bStar_props R1 hdet1 (stop - 1) (by omega)).2.1
      have hpos0 : (0 : ℝ) < (gsSqQ R (stop - 1) (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdetR (stop - 1) (by omega)).2.1
      have hm1 := mul_lt_mul_of_pos_right hy_lt_one hpos1
      have hm2 := mul_le_mul_of_nonneg_left hcs hpos0.le
      have hassoc : (gsSqQ R (stop - 1) (by omega) : ℝ) * ((∑ c : Fin k, y_dual c ^ 2) * (gsSqQ R1 (stop - 1) (by omega) : ℝ)) =
          ((gsSqQ R (stop - 1) (by omega) : ℝ) * ∑ c : Fin k, y_dual c ^ 2) * (gsSqQ R1 (stop - 1) (by omega) : ℝ) := by ring
      linarith only [hm1, hm2, hassoc]
    have hbDs_eq : bD (gramMat R1) stop = bD (gramMat R) stop :=
      bD_eq_of_prefixSpanEqB_fp hdetR hstop (hblk69.2 stop hstop (Or.inr (by omega)))
    have hbD1_lt : bD (gramMat R1) (stop - 1) < bD (gramMat R) (stop - 1) := by
      rw [gsSqQ_eq_bD_div R hdetR (by omega), gsSqQ_eq_bD_div R1 hdet1 (by omega),
          show stop - 1 + 1 = stop by omega, hbDs_eq] at hgs1_gt_one
      push_cast at hgs1_gt_one
      have hps : (0 : ℝ) < (bD (gramMat R) stop : ℝ) := by exact_mod_cast bD_gram_pos R hdetR hstop
      have hp0 : (0 : ℝ) < (bD (gramMat R) (stop - 1) : ℝ) := by exact_mod_cast bD_gram_pos R hdetR (by omega)
      have hp1 : (0 : ℝ) < (bD (gramMat R1) (stop - 1) : ℝ) := by exact_mod_cast bD_gram_pos R1 hdet1 (by omega)
      have hmul := mul_lt_mul_of_pos_right hgs1_gt_one (mul_pos hp0 hp1)
      have hL : ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) (stop - 1) : ℝ)) *
          ((bD (gramMat R) (stop - 1) : ℝ) * (bD (gramMat R1) (stop - 1) : ℝ)) =
          (bD (gramMat R) stop : ℝ) * (bD (gramMat R1) (stop - 1) : ℝ) := by field_simp [hp0.ne']
      have hR' : ((bD (gramMat R) stop : ℝ) / (bD (gramMat R1) (stop - 1) : ℝ)) *
          ((bD (gramMat R) (stop - 1) : ℝ) * (bD (gramMat R1) (stop - 1) : ℝ)) =
          (bD (gramMat R) stop : ℝ) * (bD (gramMat R) (stop - 1) : ℝ) := by field_simp [hp1.ne']
      rw [hL, hR'] at hmul
      exact Int.cast_lt.mp (lt_of_mul_lt_mul_left hmul hps.le)
    have hdrop1 : stop - a ≤ 38 → (400 : Int) * bD (gramMat R1) (stop - 1) < (397 : Int) * bD (gramMat R) (stop - 1) := fun hq38 => by
      have hlt2031 : 2047 * fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) bestX <
          2031 * (2 : Int) ^ FP_P := by
        have h' : 2047 * fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) bestX <
            2031 * fpDualDQ (stop - a) D a 0 := by
          simpa only [thNum, show ¬(38 < stop - a) by omega, ↓reduceIte, Nat.cast_ofNat] using hlt
        rwa [hdD0_eq] at h'
      have hy_lt397 : (gsSqQ R (stop - 1) (by omega) : ℝ) * ∑ c : Fin k, y_dual c ^ 2 < (397 / 400 : ℝ) := by
        have h1 := hdu_euc.2.1
        rw [gsSqQ_congr (j := stop - 1) (hj := by omega) (by omega)] at h1
        have hnn : 0 ≤ (gsSqQ R (stop - 1) (by omega) : ℝ) * ∑ c : Fin k, y_dual c ^ 2 :=
          mul_nonneg (by exact_mod_cast (bStar_props R hdetR (stop - 1) (by omega)).2.1.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hcast : (((2 : Int) ^ FP_P : Int) : ℝ) = (2 : ℝ) ^ FP_P := by push_cast; rfl
        exact dual_pass_lt_397 (SI := (2 : Int) ^ FP_P) (pow_pos (by decide) FP_P) hnn hlt2031 (by rw [hcast]; exact h1)
      have hgs1_gt : (400 : ℝ) * (gsSqQ R (stop - 1) (by omega) : ℝ) < (397 : ℝ) * (gsSqQ R1 (stop - 1) (by omega) : ℝ) := by
        have hpos1 : (0 : ℝ) < (gsSqQ R1 (stop - 1) (by omega) : ℝ) := by exact_mod_cast (bStar_props R1 hdet1 (stop - 1) (by omega)).2.1
        have hpos0 : (0 : ℝ) < (gsSqQ R (stop - 1) (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdetR (stop - 1) (by omega)).2.1
        have hm1 := mul_lt_mul_of_pos_right hy_lt397 hpos1
        have hm2 := mul_le_mul_of_nonneg_left hcs hpos0.le
        have hassoc : (gsSqQ R (stop - 1) (by omega) : ℝ) * ((∑ c : Fin k, y_dual c ^ 2) * (gsSqQ R1 (stop - 1) (by omega) : ℝ)) =
            ((gsSqQ R (stop - 1) (by omega) : ℝ) * ∑ c : Fin k, y_dual c ^ 2) * (gsSqQ R1 (stop - 1) (by omega) : ℝ) := by ring
        linarith only [hm1, hm2, hassoc]
      rw [gsSqQ_eq_bD_div R hdetR (by omega), gsSqQ_eq_bD_div R1 hdet1 (by omega),
          show stop - 1 + 1 = stop by omega, hbDs_eq] at hgs1_gt
      push_cast at hgs1_gt
      have hps : (0 : ℝ) < (bD (gramMat R) stop : ℝ) := by exact_mod_cast bD_gram_pos R hdetR hstop
      have hp0 : (0 : ℝ) < (bD (gramMat R) (stop - 1) : ℝ) := by exact_mod_cast bD_gram_pos R hdetR (by omega)
      have hp1 : (0 : ℝ) < (bD (gramMat R1) (stop - 1) : ℝ) := by exact_mod_cast bD_gram_pos R1 hdet1 (by omega)
      have hmul := mul_lt_mul_of_pos_right hgs1_gt (mul_pos hp0 hp1)
      have hL : (400 : ℝ) * ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) (stop - 1) : ℝ)) *
          ((bD (gramMat R) (stop - 1) : ℝ) * (bD (gramMat R1) (stop - 1) : ℝ)) =
          (bD (gramMat R) stop : ℝ) * ((400 : ℝ) * (bD (gramMat R1) (stop - 1) : ℝ)) := by field_simp [hp0.ne']
      have hR' : (397 : ℝ) * ((bD (gramMat R) stop : ℝ) / (bD (gramMat R1) (stop - 1) : ℝ)) *
          ((bD (gramMat R) (stop - 1) : ℝ) * (bD (gramMat R1) (stop - 1) : ℝ)) =
          (bD (gramMat R) stop : ℝ) * ((397 : ℝ) * (bD (gramMat R) (stop - 1) : ℝ)) := by field_simp [hp1.ne']
      rw [hL, hR'] at hmul
      have hlt_R2 : ((400 * bD (gramMat R1) (stop - 1) : Int) : ℝ) < ((397 * bD (gramMat R) (stop - 1) : Int) : ℝ) := by
        push_cast; exact lt_of_mul_lt_mul_left hmul hps.le
      exact Int.cast_lt.mp hlt_R2
    have hdropf : stop - a ≤ 38 → (400 : Int) * bD (gramMat Rf) (stop - 1) < (397 : Int) * bD (gramMat R) (stop - 1) := fun hq38 => by
      have := hbD75 (stop - 1) (by omega); have := hdrop1 hq38; linarith
    have hdir_s_74 : ∀ slot : Fin 2, slot.val < sp →
        let fr := frs slot
        (stop - 1 = fr.base ∨ stop - 1 = fr.cut ∨ stop - 1 = fr.stop → rdW s74 (dlay.frameDirty slot.val) = BitVec.ofNat 64 1) ∧
        (stop - 1 ≠ fr.base ∧ stop - 1 ≠ fr.cut ∧ stop - 1 ≠ fr.stop → rdW s74 (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val)) := fun slot hsl => by
      have h0 := hdir73 slot hsl
      have hpres_s_72 : rdW s72 (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val) := by
        have ha_d : dlay.db + 192 ≤ dlay.frameDirty slot.val ∧ dlay.frameDirty slot.val < dlay.db + 416 := by
          unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega
        have hbb := bBase_le_db dlay
        rw [rdW_of_mem_eq hm72_69, hmem_62_69 _ (by omega) (not_primalEuclidMod_ctrl dlay (by omega) ha_d.1 ha_d.2),
            hmem_32_62 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega)),
            hmem_10_32 _ (by omega) (not_dualEnumAllMod_le_db416 dlay ha_d.2),
            hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay ha_d.1 ha_d.2),
            hmem_s_5 _ (by omega) (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)]
      exact ⟨fun h => by rw [rdW_of_mem_eq hm74]; exact h0.1 h,
             fun h => by rw [rdW_of_mem_eq hm74, h0.2 h, hpres_s_72]⟩
    have hdt_75 : DirtyTrack dlay 397 400 sp_chk frs R Rf s s75 := by
      by_cases hq38 : stop - a ≤ 38
      · exact dirtyTrack_euclid_mark_fplll (mode := 1) (a := a) (stop := stop) hsp_le hdetR hdet1 (by omega) hq2
          hA.hd_swap_397 hdisj hblk69 (hdrop1 hq38) hdir_s_74 hdt75 hbD75
      · have hsp0 := hsp_gt38 (by omega)
        exact fun slot hsl => absurd hsl (by omega)
    have hdt_f : DirtyTrack dlay 397 400 sp_chk frs R Rf s sf :=
      dirtyTrack_of_mem_right hdt_75 (fun _ _ => rdW_of_mem_eq hmf _)
    have hrun_tail : GuardedRunsLe regions s62 sf
        (110 + cyEuclidDual k (stop - a) BuD + cyFPLLL k (2 * maxSwaps + k))
        (110 + cyEuclidDual k (stop - a) BuD + cyFPLLL k (2 * maxSwaps + k)) := by
      have ra := ((((((GuardedRunsLe.of_exact r63).thenDo r64).thenDo (GuardedRunsLe.of_exact r65)).thenDo
        (GuardedRunsLe.of_exact r66)).thenDo (GuardedRunsLe.of_exact r67)).thenDo (GuardedRunsLe.of_exact r68)).thenDo r69
      have rb := (((((r70.thenDo (GuardedRunsLe.of_exact r71)).thenDo (GuardedRunsLe.of_exact r72)).thenDo r73).thenDo
        (GuardedRunsLe.of_exact r74)).thenDo r75).thenDo rf
      exact (ra.thenDo rb).mono (by omega) (by omega)
    have hcy_all : (150 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) +
        (110 + cyEuclidDual k (stop - a) BuD + cyFPLLL k (2 * maxSwaps + k)) ≤
        cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap :=
      (le_of_eq (by unfold cyDirectStepDual; ring)).trans (le_max_right _ _)
    refine ⟨sf, true, Rf, MUf, Df, (hrun_s_62.thenDo hrun_tail).mono hcy_all hcy_all,
      hpcf, hx10f, hregsf, sdStatic_of_loopMod hst (hmem_s_f.mono fun _ => directStepMod_to_sdLoopMod dlay),
      hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f,
      (rdW_of_mem_eq hmf _).trans hhdr75.2.1, (rdW_of_mem_eq hmf _).trans hhdr75.2.2.1, (rdW_of_mem_eq hmf _).trans hhdr75.2.2.2,
      sameRowLat_trans hlat_f1 hlat_1, hinvf, hdt_f, ?_, ?_,
      fun h => Bool.noConfusion h, fun _ => hdropf,
      fun r c hr hc => by rw [getS_of_mem_eq hmf]; exact hBf r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hmf]; exact hDf j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hmf]; exact hMUf i j hi hij⟩
    · intro m hm houter
      have hsp1 := hblk69.2 m hm (by rcases houter with h|h; exact Or.inl h; exact Or.inr (by omega))
      have hbD1 := bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1
      have hsodf := spanOrDropB_mono_ratio hdet1 hm p.hd_swap_den_pos (by decide) hA.hd_swap_9916 (hsod75 m hm)
      rcases hsodf with ⟨heq, hsp2⟩ | hdrop
      · exact Or.inl ⟨heq.trans hbD1, hsp1.trans hsp2⟩
      · exact Or.inr (by rwa [hbD1] at hdrop)
    · intro m hm hcase
      rcases hcase with h1 | h2 | rfl
      · have hsp1 := hblk69.2 m hm (Or.inl h1)
        rw [← bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1]; exact hbD75 m hm
      · have hsp1 := hblk69.2 m hm (Or.inr (by omega))
        rw [← bD_eq_of_prefixSpanEqB_fp hdetR hm hsp1]; exact hbD75 m hm
      · have := hbD75 (stop - 1) (by omega); linarith only [hbD1_lt, this]
  · -- DUAL CLEAN (`passed = false`): 3066 taken -> lbl_dstep_ret0 (3081..3084)
    have hge_0 : ¬ BitVec.slt (s62.getReg .x10) (s62.getReg .x0) := by
      rw [hx10_62, if_neg hlt, getReg_x0]; split_ifs <;> decide
    obtain ⟨s63, r63, hpc63, hm63, hr63⟩ := step_bge_ex (idx := 3066) (target := lbl_dstep_ret0) (by omega) hpc62 dec_3066
      (Or.inl ⟨hge_0, pc_branch_fwd (idx := 3066) (off := 60) (target := 3081) (by decide) (by omega)⟩)
    have hregs63 : FPRegs dlay.toFPLayout s63 := FPRegs.of_sregs (fun r _ => hr63 r) hregs62
    obtain ⟨sf, rf, hpcf, hmf, hregsf, hx10f⟩ := run_dstep_ret dlay false hret hpc63 hregs63 ((rdW_of_mem_eq hm63 _).trans hhdr62.1)
    have hm_62_f : sf.mem = s62.mem := hmf.trans hm63
    have hmem_s_f : MemExcept s sf (DirectStepMod dlay) := hmem_s_62.trans (MemExcept.of_mem_eq hm_62_f _)
    have hclean_lo : DualCleanFP 9919 10000 R a stop := by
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
      · push_cast; linarith only [hbig]
      · push Not at hbig
        have hge_int : 2031 * (2 : Int) ^ FP_P ≤
            2047 * fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) bestX := by
          have hth : (2031 : Int) ≤ (thNum (stop - a) : Int) := by unfold thNum; split_ifs <;> decide
          have h1 := le_trans (mul_le_mul_of_nonneg_right hth
            (by rw [hdD0_eq]; exact pow_nonneg (by decide) FP_P)) (not_lt.mp hlt)
          rwa [hdD0_eq] at h1
        have hz_ub := hdu_euc.2.2 z hnz_z (by
          rw [gsSqQ_congr (j := stop - 1) (hj := by omega) (by omega), ← hdv_eq]; exact hbig)
        rw [gsSqQ_congr (j := stop - 1) (hj := by omega) (by omega), ← hdv_eq] at hz_ub
        have hcast : (((2 : Int) ^ FP_P : Int) : ℝ) = (2 : ℝ) ^ FP_P := by push_cast; rfl
        simpa only [Nat.cast_ofNat, mul_assoc] using
          dual_clean_lo (SI := (2 : Int) ^ FP_P) (pow_pos (by decide) FP_P) hge_int
            (hmin32 z (by simpa only [Nat.sub_zero] using hnz_z)) (by rw [hcast]; exact hz_ub)
    have hclean_hi : 38 < stop - a → DualCleanFP 999509 1000000 R a stop := fun hgt38 => by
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
      · push_cast; linarith only [hbig]
      · push Not at hbig
        have hge_int : 2046 * (2 : Int) ^ FP_P ≤
            2047 * fpRho FP_P (fpDualMUQ (stop - a) MU a) (fpDualDQ (stop - a) D a) 0 (stop - a) bestX := by
          have h := not_lt.mp hlt
          simp only [thNum, hgt38, ↓reduceIte, Nat.cast_ofNat] at h
          rwa [hdD0_eq] at h
        have hz_ub := hdu_euc.2.2 z hnz_z (by
          rw [gsSqQ_congr (j := stop - 1) (hj := by omega) (by omega), ← hdv_eq]; exact hbig)
        rw [gsSqQ_congr (j := stop - 1) (hj := by omega) (by omega), ← hdv_eq] at hz_ub
        have hcast : (((2 : Int) ^ FP_P : Int) : ℝ) = (2 : ℝ) ^ FP_P := by push_cast; rfl
        simpa only [Nat.cast_ofNat, mul_assoc] using
          dual_clean_hi (SI := (2 : Int) ^ FP_P) (pow_pos (by decide) FP_P) hge_int
            (hmin32 z (by simpa only [Nat.sub_zero] using hnz_z)) (by rw [hcast]; exact hz_ub)
    have hdt_f : DirtyTrack dlay 397 400 sp_chk frs R R s sf := fun slot hsl => by
      have ha_d : dlay.db + 192 ≤ dlay.frameDirty slot.val ∧ dlay.frameDirty slot.val < dlay.db + 416 := by
        unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega
      have heq : rdW sf (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val) := by
        have hbb := bBase_le_db dlay
        rw [rdW_of_mem_eq hm_62_f, hmem_32_62 _ (by omega) (not_slot16_20_ge_bBase dlay (by omega)),
            hmem_10_32 _ (by omega) (not_dualEnumAllMod_le_db416 dlay ha_d.2),
            hmem_5_10 _ (by omega) (not_dualSetupMod_ctrl dlay ha_d.1 ha_d.2),
            hmem_s_5 _ (by omega) (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)]
      exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩
    have hcy_all : (150 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) + 21 ≤
        cyDirectStep k (stop - a) maxSwaps BuP BuD nodeCap := by
      refine le_trans ?_ (le_max_right _ (cyDirectStepDual k (stop - a) maxSwaps BuD nodeCap))
      unfold cyDirectStepDual
      exact Nat.le_trans (Nat.le_trans (by
        have h1 : (150 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap)) + 21 =
            171 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + cyDualSetup (stop - a) + cyEn128Chernoff (stop - a) (fpNodeUB nodeCap) := by ring
        rw [h1]
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 171 ≤ 260) _) _) _) _)
        (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    exact ⟨sf, false, R, MU, D,
      (hrun_s_62.thenDo (((GuardedRunsLe.of_exact r63).thenDo rf).mono (by omega) (by omega))).mono hcy_all hcy_all,
      hpcf, hx10f, hregsf, sdStatic_of_loopMod hst (hmem_s_f.mono fun _ => directStepMod_to_sdLoopMod dlay),
      hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f,
      (rdW_of_mem_eq hm_62_f _).trans hhdr62.2.1, (rdW_of_mem_eq hm_62_f _).trans hhdr62.2.2.1, (rdW_of_mem_eq hm_62_f _).trans hhdr62.2.2.2,
      hlat, hinv, hdt_f, fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      fun _ => ⟨rfl, hclean_lo, hclean_hi⟩, fun h => Bool.noConfusion h,
      fun r c hr hc => by rw [getS_of_mem_eq hm_62_f]; exact hB62 r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm_62_f]; exact hD62 j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm_62_f]; exact hMU62 i j hi hij⟩

/-- **Complete Verified `fp_direct_step` (`2947..3084`)** for both Primal (`mode = 0`) and Dual
(`mode = 1`), any runtime block `[a, stop)` (`2 ≤ stop - a ≤ 64`), and any caller-supplied
`ChernoffProfile (stop - a) gsRatio` (`c ≤ 50`, `fZ 0 ≤ 11 / 10`, `nodeUB ≤ nodeCap`). -/
theorem run_fp_direct_step {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3L1 fuel3L2 nodeCapLLL18 nodeCapLLL19 nodeCapLLL27 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3L1 fuel3L2 nodeCapLLL18 nodeCapLLL19 nodeCapLLL27)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode a stop ret sp sp_chk nodeCap : Nat} {frs : Fin 2 → SDBoundaries} {s : State}
    (hmode : mode = 0 ∨ mode = 1) (hqD : mode = 1 → stop - a ≤ FP_DUAL_Q)
    (hq2 : 2 ≤ stop - a) (hqK : stop - a ≤ FP_MAX_Q) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64) (hsp_le : sp_chk ≤ sp)
    (hsp_gt38 : 38 < stop - a → sp_chk = 0)
    (hdisj : StackDisjoint mode a stop sp_chk frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hch : ∃ ch : ChernoffProfile (stop - a)
        (if mode = 0 then (fun j => gsSqR R (a + j) / gsSqR R a)
         else (fun j => gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j)))),
      ch.nodeUB ≤ nodeCap ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 11 / 10)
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
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU_mem : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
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
      FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 397 400 sp_chk frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ a ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ a ∨ stop ≤ m ∨ m = if mode = 0 then a + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (passed = false →
        Rf = R ∧
        (mode = 0 → PrimalCleanFP 9919 10000 R a stop ∧ (38 < stop - a → PrimalCleanFP 999509 1000000 R a stop)) ∧
        (mode = 1 → DualCleanFP 9919 10000 R a stop ∧ (38 < stop - a → DualCleanFP 999509 1000000 R a stop))) ∧
      (passed = true →
        (stop - a ≤ 38 → (400 : Int) * bD (gramMat Rf) (if mode = 0 then a + 1 else stop - 1) <
          (397 : Int) * bD (gramMat R) (if mode = 0 then a + 1 else stop - 1)) ∧
        (mode = 0 → PrimalPostMin R Rf a stop)) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  rcases hmode with rfl | rfl
  · simp only [ite_true] at hch hgs_lo ⊢
    obtain ⟨sf, passed, Rf, MUf, Df, r, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hm208, hm216, hm224,
        hlatf, hinvf, hdtf, hsodf, hbDf, hcl, hp, hBf, hDf, hMUf⟩ :=
      run_fp_direct_step_primal dlay p B0 hA R MU D hq2 hqK hstop hret hsp_le hsp_gt38 hdisj hlat hinv
        hch hgs_lo hpc hra hx10 hx11 hx12 hregs hst hstk hB_mem hD_mem hMU_mem
    exact ⟨sf, passed, Rf, MUf, Df, r, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hm208, hm216, hm224,
      hlatf, hinvf, hdtf, hsodf, hbDf,
      fun h => ⟨(hcl h).1, fun _ => (hcl h).2, (fun h0 => by cases h0)⟩,
      fun h => ⟨(hp h).1, fun _ => (hp h).2⟩, hBf, hDf, hMUf⟩
  · simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at hch hgs_lo ⊢
    obtain ⟨sf, passed, Rf, MUf, Df, r, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hm208, hm216, hm224,
        hlatf, hinvf, hdtf, hsodf, hbDf, hcl, hp, hBf, hDf, hMUf⟩ :=
      run_fp_direct_step_dual dlay p B0 hA R MU D hq2 (hqD rfl) hstop hret hsp_le hsp_gt38 hdisj hlat hinv
        hch hgs_lo hpc hra hx10 hx11 hx12 hregs hst hstk hB_mem hD_mem hMU_mem
    exact ⟨sf, passed, Rf, MUf, Df, r, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hm208, hm216, hm224,
      hlatf, hinvf, hdtf, hsodf, hbDf,
      fun h => ⟨(hcl h).1, (fun h0 => by cases h0), fun _ => (hcl h).2⟩,
      fun h => ⟨hp h, (fun h0 => by cases h0)⟩, hBf, hDf, hMUf⟩

-- =====================================================================
-- 7. Level-0 `run_fp_direct_run` (`2437..2451`, `q ≤ 30`, pure-LLL Chernoff!)
-- =====================================================================

private theorem lll_gsRatio_ge_37_50 {k a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha50 : alpha ≤ 50 / 37)
    (haq : a + q ≤ k) :
    ∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsSqR R (a + j) / gsSqR R a := by
  have hdet := hinv.hdet
  intro j
  induction j with
  | zero =>
    intro hj; rw [pow_zero, Nat.add_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hlov := hinv.hlov (a + j) (by omega)
    have hgj : 0 < gsSqR R (a + j) := gsSqR_pos R hdet (by omega)
    have hgj1 : 0 < gsSqR R (a + j + 1) := gsSqR_pos R hdet (by omega)
    have hga : 0 < gsSqR R a := gsSqR_pos R hdet (by omega)
    have hstepQ : gsSqQ R (a + j) (by omega) ≤ (50 / 37 : ℚ) * gsSqQ R (a + j + 1) (by omega) :=
      hlov.trans (mul_le_mul_of_nonneg_right ha50 (bStar_props R hdet (a + j + 1) (by omega)).2.1.le)
    have hstepR : (37 / 50 : ℝ) * gsSqR R (a + j) ≤ gsSqR R (a + j + 1) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
      have hR : (gsSqQ R (a + j) (by omega) : ℝ) ≤ (50 / 37 : ℝ) * (gsSqQ R (a + j + 1) (by omega) : ℝ) := by
        have hcast := (Rat.cast_le (K := ℝ)).mpr hstepQ
        simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hcast
      linarith
    rw [pow_succ']
    calc (37 / 50 : ℝ) * ((37 / 50 : ℝ) ^ j)
        ≤ (37 / 50 : ℝ) * (gsSqR R (a + j) / gsSqR R a) := mul_le_mul_of_nonneg_left hprev (by norm_num)
      _ = ((37 / 50 : ℝ) * gsSqR R (a + j)) / gsSqR R a := by ring
      _ ≤ gsSqR R (a + j + 1) / gsSqR R a := div_le_div_of_nonneg_right hstepR hga.le

private theorem lll_dualGsRatio_ge_37_50 {k a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha50 : alpha ≤ 50 / 37)
    (haq : a + q ≤ k) :
    ∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)) := by
  have hdet := hinv.hdet
  intro j
  induction j with
  | zero =>
    intro hj; rw [pow_zero, Nat.sub_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    let p := a + (q - 1 - (j + 1))
    have hp1 : p + 1 = a + (q - 1 - j) := by dsimp [p]; omega
    have hlov := hinv.hlov p (by dsimp [p]; omega)
    have hstepQ : gsSqQ R p (by dsimp [p]; omega) ≤ (50 / 37 : ℚ) * gsSqQ R (p + 1) (by dsimp [p]; omega) :=
      hlov.trans (mul_le_mul_of_nonneg_right ha50 (bStar_props R hdet (p + 1) (by dsimp [p]; omega)).2.1.le)
    have hstepR : gsSqR R p ≤ (50 / 37 : ℝ) * gsSqR R (p + 1) := by
      rw [gsSqR_eq R (by dsimp [p]; omega), gsSqR_eq R (by dsimp [p]; omega)]
      have hcast := (Rat.cast_le (K := ℝ)).mpr hstepQ
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hcast
    have hgp : 0 < gsSqR R p := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hgp1 : 0 < gsSqR R (p + 1) := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hgl : 0 < gsSqR R (a + (q - 1)) := gsSqR_pos R hdet (by omega)
    have hdiv_step : (37 / 50 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (p + 1)) ≤ gsSqR R (a + (q - 1)) / gsSqR R p := by
      rw [show (37 / 50 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (p + 1)) =
          gsSqR R (a + (q - 1)) / ((50 / 37 : ℝ) * gsSqR R (p + 1)) by field_simp]
      exact div_le_div_of_nonneg_left hgl.le hgp hstepR
    rw [← hp1] at hprev
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hprev (by norm_num)).trans hdiv_step

/-- Inner loop of `lbl_fp_direct_run` (`3088..3099`) on pure-LLL blocks `2 ≤ stop - a ≤ 19`. -/
private theorem run_drun_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3L1 fuel3L2 nodeCapLLL18 nodeCapLLL19 nodeCapLLL27 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3L1 fuel3L2 nodeCapLLL18 nodeCapLLL19 nodeCapLLL27)
    {mode a stop rep ret sp sp_chk : Nat} {frs : Fin 2 → SDBoundaries}
    (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hq2 : 2 ≤ stop - a) (hq19 : stop - a ≤ 19) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64) (hsp_le : sp_chk ≤ sp)
    (hdisj : StackDisjoint mode a stop sp_chk frs) :
    let nc := if stop - a ≤ 18 then nodeCapLLL18 else nodeCapLLL19
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (∀ R_end : Fin k → Fin k → Int, SameRowLat R_end B0 →
        (397 : Int) ^ rem * bD (gramMat R) (if mode = 0 then a + 1 else stop - 1) <
          (400 : Int) ^ rem * bD (gramMat R_end) (if mode = 0 then a + 1 else stop - 1)) →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_drun_lp) →
      s.getReg .x10 = BitVec.ofNat 64 mode →
      s.getReg .x11 = BitVec.ofNat 64 a →
      s.getReg .x12 = BitVec.ofNat 64 stop →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay sp frs s →
      rdW s (dlay.db + 232) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (dlay.db + 240) = BitVec.ofNat 64 rep →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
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
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay 397 400 sp_chk frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ a ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ a ∨ stop ≤ m ∨ m = if mode = 0 then a + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (passed = false → (mode = 0 → PrimalCleanFP 9919 10000 Rf a stop) ∧ (mode = 1 → DualCleanFP 9919 10000 Rf a stop)) ∧
        (passed = true → rep = 0 ∧ (400 : Int) * bD (gramMat Rf) (if mode = 0 then a + 1 else stop - 1) < (397 : Int) * bD (gramMat R) (if mode = 0 then a + 1 else stop - 1)) ∧
        (rep = 1 → (mode = 0 → PrimalCleanFP 9919 10000 Rf a stop) ∧ (mode = 1 → DualCleanFP 9919 10000 Rf a stop)) ∧
        (mode = 0 → PrimalBlockCE R Rf a stop) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro nc
  have hdb_lt := dlay.db_lt_pow64
  have hdb26r := dlay.dbHdr_ok.toRead.word (show 26 < 52 by decide)
  have hdb27r := dlay.dbHdr_ok.toRead.word (show 27 < 52 by decide)
  have hdb28r := dlay.dbHdr_ok.toRead.word (show 28 < 52 by decide)
  have hdb29r := dlay.dbHdr_ok.toRead.word (show 29 < 52 by decide)
  have hdb30r := dlay.dbHdr_ok.toRead.word (show 30 < 52 by decide)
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
    intro R MU D s hpow hlat hinv hpc hx10 hx11 hx12 hregs hst hstk hra_w hrep_w hB hD hMU
    exfalso
    have h0 := hpow R hlat
    simp at h0
  | succ rem' ih =>
    intro R MU D s hpow hlat hinv hpc hx10 hx11 hx12 hregs hst hstk hra_w hrep_w hB hD hMU
    -- Build pure-LLL ChernoffProfile (`q ≤ 18` -> `nodeCapLLL18`, `q = 19` -> `nodeCapLLL19`)
    have hprof : (∃ ch : ChernoffProfile (stop - a)
          (if mode = 0 then (fun j => gsSqR R (a + j) / gsSqR R a)
           else (fun j => gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j)))),
        ch.nodeUB ≤ nc ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 11 / 10) ∧
      (∀ j < stop - a, gsLoBound (stop - a) ≤
        if mode = 0 then gsSqR R (a + j) / gsSqR R a
        else gsSqR R (a + (stop - a - 1)) / gsSqR R (a + (stop - a - 1 - j))) := by
      dsimp only [nc]
      by_cases hq18 : stop - a ≤ 18
      · simp only [hq18, ↓reduceIte]
        rcases hmode with rfl | rfl
        · simp only [ite_true]
          exact hA.hlll_prof18 (stop - a) _ hq2 hq18
            (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
            (lll_gsRatio_ge_37_50 hinv hA.halpha_50_37 (by omega))
        · simp only [show (1 : Nat) ≠ 0 by decide, ite_false]
          exact hA.hlll_prof18 (stop - a) _ hq2 hq18
            (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
            (lll_dualGsRatio_ge_37_50 hinv hA.halpha_50_37 (by omega))
      · simp only [hq18, ↓reduceIte]
        rcases hmode with rfl | rfl
        · simp only [ite_true]
          exact hA.hlll_prof19 (stop - a) _ hq2 hq19
            (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
            (lll_gsRatio_ge_37_50 hinv hA.halpha_50_37 (by omega))
        · simp only [show (1 : Nat) ≠ 0 by decide, ite_false]
          exact hA.hlll_prof19 (stop - a) _ hq2 hq19
            (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
            (lll_dualGsRatio_ge_37_50 hinv hA.halpha_50_37 (by omega))
    -- 3088: JAL x1, lbl_fp_direct_step (ret = 3089)
    obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ := step_jal_ex (idx := 3088) (target := lbl_fp_direct_step) (by omega) hpc dec_3088
      (pc_jal_bwd (idx := 3088) (off := 2096588) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hregs1 : FPRegs dlay.toFPLayout s1 :=
      FPRegs.of_sregs (fun r hr => hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
    obtain ⟨s2, passed, R1, MU1, D1, r2, hpc2, hx10_2, hregs2, hst2, hstk2, hmem2, hmode2, ha2, hstop2,
        hlat1, hinv1, hdt1, hsod1, hbD1, hclean1, hpass1, hB2, hD2, hMU2⟩ :=
      run_fp_direct_step dlay p B0 hA R MU D hmode (by intro _; unfold FP_DUAL_Q; omega) hq2 (by unfold FP_MAX_Q; omega) hstop (by omega) hsp_le (fun h => by omega) hdisj
        hlat hinv hprof.1 hprof.2 hpc1 hx1_1 ((hr1 .x10 (by decide)).trans hx10) ((hr1 .x11 (by decide)).trans hx11)
        ((hr1 .x12 (by decide)).trans hx12) hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
        (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
    have hmem_s_2 : MemExcept s s2 (DirectStepMod dlay) := (MemExcept.of_mem_eq hm1 _).trans hmem2
    have hdt_s_2 : DirtyTrack dlay 397 400 sp_chk frs R R1 s s2 :=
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
      have hdt_s_f : DirtyTrack dlay 397 400 sp_chk frs R R1 s sf :=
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
        hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f, hlat1, hinv1, hdt_s_f, hsod1, hbD1,
        fun _ => by rw [hR1_eq]; exact ⟨fun hm0 => (hcl0 hm0).1, fun hm1 => (hcl1 hm1).1⟩, fun h => Bool.noConfusion h,
        fun _ => by rw [hR1_eq]; exact ⟨fun hm0 => (hcl0 hm0).1, fun hm1 => (hcl1 hm1).1⟩,
        fun hm0 => by rw [hR1_eq]; exact primalBlockCE_of_clean_lo hinv.hdet (by omega) (hcl0 hm0).1,
        fun r c hr hc => by rw [getS_of_mem_eq hm_2_f]; exact hB2 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm_2_f]; exact hD2 j hj,
        fun i j hi hij => by rw [getS_of_mem_eq hm_2_f]; exact hMU2 i j hi hij⟩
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
        have hdt_s_f : DirtyTrack dlay 397 400 sp_chk frs R R1 s sf :=
          dirtyTrack_of_mem_right hdt_s_2 (fun _ _ => rdW_of_mem_eq hm_2_f _)
        have hrun_all := ((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo
          (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo rf
        have hcy_r0 : 1 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc + 1 + 17 + 1 + 1 + 19 ≤
            (if (0 : Nat) = 0 then 25 + (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)
             else 25 + (rem' + 1 + 1) * (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)) := by
          simp only [ite_true]; omega
        exact ⟨sf, true, R1, MU1, D1, hrun_all.mono hcy_r0 hcy_r0, hpcf, hx10f.trans ((hr6 .x10).trans hx10_5v), hregsf,
          sdStatic_of_loopMod hst (hmem_s_f.mono fun _ => directStepMod_to_sdLoopMod dlay),
          hasSDStack_of_directStepMod hstk hmem_s_f, hmem_s_f, hlat1, hinv1, hdt_s_f, hsod1, hbD1,
          fun h => Bool.noConfusion h, fun _ => ⟨rfl, (hpass1 rfl).1 (by omega)⟩,
          fun h => by omega, fun hm0 => primalBlockCE_of_postMin hinv.hdet ((hpass1 rfl).2 hm0),
          fun r c hr hc => by rw [getS_of_mem_eq hm_2_f]; exact hB2 r c hr hc,
          fun j hj => by rw [getS_of_mem_eq hm_2_f]; exact hD2 j hj,
          fun i j hi hij => by rw [getS_of_mem_eq hm_2_f]; exact hMU2 i j hi hij⟩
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
        obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_j_ex (idx := 3096) (target := lbl_drun_lp) (by omega) hpc9 dec_3096
          (pc_jal_bwd (idx := 3096) (off := 2097120) (target := 3088) (by decide) (by decide) (by omega) (by omega))
        have hm10_2 : s10.mem = s2.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_2))))
        have hregs10 : FPRegs dlay.toFPLayout s10 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr10 r).trans ((hr9 r hne.2.2).trans ((hr8 r hne.2.1).trans ((hr7 r hne.1).trans (hr6 r))))) hregs5
        -- Strict potential drop on `bD[tgt]`!
        have hpow_next : ∀ R_end : Fin k → Fin k → Int, SameRowLat R_end B0 →
            (397 : Int) ^ rem' * bD (gramMat R1) (if mode = 0 then a + 1 else stop - 1) <
              (400 : Int) ^ rem' * bD (gramMat R_end) (if mode = 0 then a + 1 else stop - 1) := by
          intro R_end hlat_end
          have hpow_end := hpow R_end hlat_end
          have hdrop := (hpass1 rfl).1 (by omega)
          have hmul := mul_lt_mul_of_pos_left hdrop (by positivity : (0 : Int) < (397 : Int) ^ rem')
          have hL : (397 : Int) ^ rem' * ((400 : Int) * bD (gramMat R1) (if mode = 0 then a + 1 else stop - 1)) =
              (400 : Int) * ((397 : Int) ^ rem' * bD (gramMat R1) (if mode = 0 then a + 1 else stop - 1)) := by ring
          have hR : (397 : Int) ^ rem' * ((397 : Int) * bD (gramMat R) (if mode = 0 then a + 1 else stop - 1)) =
              (397 : Int) ^ (rem' + 1) * bD (gramMat R) (if mode = 0 then a + 1 else stop - 1) := by rw [pow_succ]; ring
          have h400 : (400 : Int) ^ (rem' + 1) * bD (gramMat R_end) (if mode = 0 then a + 1 else stop - 1) =
              (400 : Int) * ((400 : Int) ^ rem' * bD (gramMat R_end) (if mode = 0 then a + 1 else stop - 1)) := by rw [pow_succ']; ring
          linarith
        obtain ⟨sf, passedf, Rf, MUf, Df, rf, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hcl_p, hpass_p, hcl_f, hce_f, hBf, hDf, hMUf⟩ :=
          ih R1 MU1 D1 s10 hpow_next hlat1 hinv1 hpc10
            ((hr10 .x10).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans (by rw [hx10_7, rdW_of_mem_eq (hm6.trans hm5_2), hmode2]))))
            ((hr10 .x11).trans ((hr9 .x11 (by decide)).trans (by rw [hx11_8, rdW_of_mem_eq (hm7.trans (hm6.trans hm5_2)), ha2])))
            ((hr10 .x12).trans (by rw [hx12_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans hm5_2))), hstop2]))
            hregs10 (sdStatic_of_mem_eq hst2 hm10_2) (hasSDStack_of_mem_eq hstk2 hm10_2)
            ((rdW_of_mem_eq hm10_2 _).trans hra_2) ((rdW_of_mem_eq hm10_2 _).trans hrep_2)
            (fun r c hr hc => by rw [getS_of_mem_eq hm10_2]; exact hB2 r c hr hc)
            (fun j hj => by rw [getS_of_mem_eq hm10_2]; exact hD2 j hj)
            (fun i j hi hij => by rw [getS_of_mem_eq hm10_2]; exact hMU2 i j hi hij)
        have hdt_s_10 : DirtyTrack dlay 397 400 sp_chk frs R R1 s s10 :=
          dirtyTrack_of_mem_right hdt_s_2 (fun _ _ => rdW_of_mem_eq hm10_2 _)
        have hdt_all : DirtyTrack dlay 397 400 sp_chk frs R Rf s sf := by
          intro slot hsl
          obtain ⟨h1a, h0a⟩ := hdt_s_10 slot hsl
          obtain ⟨h1b, h0b⟩ := hdtf slot hsl
          refine ⟨fun h => h1b (h1a h), fun h0 => ?_⟩
          rcases h0a h0 with ⟨hz1, hsp1⟩ | ⟨h1_1, r, hr, hbd, hdrop1⟩
          · rcases h0b hz1 with ⟨hz2, hsp2⟩ | ⟨h1_2, r, hr, hbd, hdrop2⟩
            · exact Or.inl ⟨hz2, fun r hr hbd => ⟨(hsp2 r hr hbd).1.trans (hsp1 r hr hbd).1, (hsp1 r hr hbd).2.trans (hsp2 r hr hbd).2⟩⟩
            · exact Or.inr ⟨h1_2, r, hr, hbd, by rwa [(hsp1 r hr hbd).1] at hdrop2⟩
          · refine Or.inr ⟨h1b h1_1, r, hr, hbd, ?_⟩
            have hd_fr := hdisj slot hsl
            have hcase : r ≤ a ∨ stop ≤ r ∨ r = if mode = 0 then a + 1 else stop - 1 := by
              rcases hbd with rfl | rfl | rfl; exact hd_fr.1; exact hd_fr.2.1; exact hd_fr.2.2
            have hle := hbDf r hr hcase
            have hmul : (400 : Int) * bD (gramMat Rf) r ≤ (400 : Int) * bD (gramMat R1) r := by linarith
            exact lt_of_le_of_lt (by simpa using hmul) hdrop1
        have hrun_iter : GuardedRunsLe regions s s10 (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)
            (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc) :=
          ((((((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo
            (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
            (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega)
        have hcy_rec : (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc) +
            (25 + (rem' + 1) * (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc)) ≤
            25 + (rem' + 1 + 1) * (40 + cyDirectStep k (stop - a) maxSwaps BuP BuD nc) := by ring_nf; omega
        simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at rf ⊢
        refine ⟨sf, passedf, Rf, MUf, Df, (hrun_iter.thenDo rf).mono hcy_rec hcy_rec, hpcf, hx10f, hregsf, hstf, hstkf,
          (hmem_s_2.trans (MemExcept.of_mem_eq hm10_2 _)).trans hmemf, hlatf, hinvf, hdt_all, ?_, ?_, hcl_p,
          fun hp => absurd (hpass_p hp).1 (by decide), fun _ => hcl_f rfl, ?_, hBf, hDf, hMUf⟩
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
        · intro hm0
          exact primalBlockCE_of_pre_le hinv1.hdet (hbD1 a (by omega) (Or.inl le_rfl)) (hbD1 stop hstop (Or.inr (Or.inl le_rfl))) (hce_f hm0)

/-- **Complete Verified `fp_direct_run` (`3085..3099`)** for pure-LLL Level-0 blocks `2 ≤ stop - a ≤ 19`. -/
theorem run_fp_direct_run {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3L1 fuel3L2 nodeCapLLL18 nodeCapLLL19 nodeCapLLL27 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3L1 fuel3L2 nodeCapLLL18 nodeCapLLL19 nodeCapLLL27)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode a stop rep ret sp sp_chk : Nat} {frs : Fin 2 → SDBoundaries} {s : State}
    (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hq2 : 2 ≤ stop - a) (hq19 : stop - a ≤ 19) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64) (hsp_le : sp_chk ≤ sp)
    (hdisj : StackDisjoint mode a stop sp_chk frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_direct_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 a)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU_mem : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (passed : Bool) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cyDirectRun k (stop - a) maxSwaps BuP BuD fuel1 (if stop - a ≤ 18 then nodeCapLLL18 else nodeCapLLL19) rep)
        (cyDirectRun k (stop - a) maxSwaps BuP BuD fuel1 (if stop - a ≤ 18 then nodeCapLLL18 else nodeCapLLL19) rep) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay sp frs sf ∧
      MemExcept s sf (DirectRunMod dlay) ∧
      SameRowLat Rf B0 ∧
      FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 397 400 sp_chk frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ a ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ a ∨ stop ≤ m ∨ m = if mode = 0 then a + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (passed = false → (mode = 0 → PrimalCleanFP 9919 10000 Rf a stop) ∧ (mode = 1 → DualCleanFP 9919 10000 Rf a stop)) ∧
      (passed = true → rep = 0 ∧ (400 : Int) * bD (gramMat Rf) (if mode = 0 then a + 1 else stop - 1) < (397 : Int) * bD (gramMat R) (if mode = 0 then a + 1 else stop - 1)) ∧
      (rep = 1 → (mode = 0 → PrimalCleanFP 9919 10000 Rf a stop) ∧ (mode = 1 → DualCleanFP 9919 10000 Rf a stop)) ∧
      (mode = 0 → PrimalBlockCE R Rf a stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb29 := dlay.dbHdr_ok.word (show 29 < 52 by decide)
  have hdb30 := dlay.dbHdr_ok.word (show 30 < 52 by decide)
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
  have hlt_db_disj : ∀ addr < dlay.db, ¬ (addr = dlay.db + 232 ∨ addr = dlay.db + 240) := fun _ hlt h => by rcases h with h|h <;> omega
  obtain ⟨sf, passed, Rf, MUf, Df, rf, hpcf, hx10f, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hcl_p, hpass_p, hcl_f, hce_f, hBf, hDf, hMUf⟩ :=
    run_drun_lp dlay p B0 hA hmode hrep hq2 hq19 hstop hret hsp_le hdisj
      fuel1 R MU D s3 (fun R_end hlat_end => hA.hfuel1 R R_end MU D hlat hlat_end hinv _ (by split_ifs <;> omega)) hlat hinv hpc3
      ((hr3 .x10).trans ((hr2 .x10).trans ((hr1 .x10 (by decide) (by decide) (by decide)).trans hx10)))
      ((hr3 .x11).trans ((hr2 .x11).trans ((hr1 .x11 (by decide) (by decide) (by decide)).trans hx11)))
      ((hr3 .x12).trans ((hr2 .x12).trans ((hr1 .x12 (by decide) (by decide) (by decide)).trans hx12)))
      hregs3 hst3 hstk3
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
      (fun j hj => (getS_congr fun l hl => hmem_s_3 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db_disj _ (by
        have he := dlay.enumEnd_eq
        have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
        have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
        simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase]; omega))).trans (hD_mem j hj))
      (fun i j hi hij => (getS_congr fun l hl => hmem_s_3 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db_disj _ (by
        have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
        have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
        have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
        simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega))).trans (hMU_mem i j hi hij))
  have hdt_s_f : DirtyTrack dlay 397 400 sp_chk frs R Rf s sf :=
    dirtyTrack_of_mem_left (fun slot _ => hmem_s_3 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega)
      (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)) hdtf
  have hrun_all := (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo rf)
  exact ⟨sf, passed, Rf, MUf, Df, hrun_all.mono (by unfold cyDirectRun; split_ifs <;> omega) (by unfold cyDirectRun; split_ifs <;> omega),
    hpcf, hx10f, hregsf, hstf, hstkf, hmem_s_3_dr.trans (hmemf.mono fun _ h => Or.inl h),
    hlatf, hinvf, hdt_s_f, hsodf, hbDf, hcl_p, hpass_p, hcl_f, hce_f, hBf, hDf, hMUf⟩

end HermiteSVP.Gen
