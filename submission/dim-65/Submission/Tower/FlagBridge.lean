import Submission.Tower.RodataLoadCode
import Submission.Tower.TowerRunnerModel
import Submission.Math.FlagHom

/-!
# Flag-Tower Sublattice & `TowerConfig.Valid` Bridge (`FlagBridge`)

Connects the compiled RV64IM `.rodata` level-table builder (`RodataLoadCode`), `S12` column-table
generator (`FlagTableCode`), bit-sliced mod-4 coset hash (`FlagHashCode`), and pure math
invertibility (`Submission.Math.FlagHom`) into the exact `TowerConfig.Valid` + `TowerStaticValid`
+ `RegionCEpochsLe` invariants consumed by `towerRun_randCps_spec` (`TowerRunnerSpec`) and
`TrialLoopSpec`:
1. **`gf2kTable_eq_s12Col` & `flagMatVec_even_of_all_mod2_eq`:** Proves `FlagTableCode.gf2kTable`
   equals `FlagHom.s12Col` identically and lifts `s12MatrixF2_mulVec_injective` directly to
   `flagMatVec` parity injectivity (`2 ∣ w1 j + w2 j`).
2. **`mkTowerConfig` & `mkTowerConfig_valid`:** Constructs the concrete `TowerConfig` for ANY
   `(m, k, isHeavy, sb, n1Out, n1In, alphas, babai, M_klein, params_klein)` across ALL `40 ≤ m ≤ k ≤ 65`
   and proves ALL 25 fields of `TowerConfig.Valid` (disjoint Region B/C geometry + `hLvlTop/Div/Comb`)!
3. **`RegionCEpochsLe`:** Universal monotonic-epoch invariant over BOTH `Light_meta` and `Heavy_meta`
   (initialized at `0` from `riscvDimensionInitial`, giving `MetaTagsLe s cfg (curEpoch - 1)` for
   `towerMemValid_fresh_epoch` and preserved across every `towerRunCode` call via `ArenaWritten`!).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein Submission.Math.FlagHom

-- =====================================================================
-- Section 1: `FlagTableCode.gf2kTable = FlagHom.s12Col` & Parity Injectivity
-- =====================================================================

theorem gf2kStep_eq_gf2StepMod {k low a : Nat} (hk : 1 ≤ k) (hlow : low < 2 ^ k) (ha : a < 2 ^ k) :
    gf2kStep k low a = gf2StepMod k low a := by
  unfold gf2kStep gf2StepMod
  apply Nat.eq_of_testBit_eq
  intro b
  have hx : a <<< 1 = 2 * a := by rw [Nat.shiftLeft_eq, pow_one, Nat.mul_comm]
  have h1k : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have htb : (a <<< 1).testBit k = a.testBit (k - 1) := by
    rw [hx, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ']
    rw [hpow, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  dsimp only
  rw [htb]
  by_cases hhi : a.testBit (k - 1) = true
  · simp only [hhi, ↓reduceIte, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_mod_two_pow]
    rw [hx, h1k]
    by_cases hbk : b < k
    · have hneq : b ≠ k := by omega
      have h1b : (2 ^ k).testBit b = false := by
        rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hneq)
      simp only [hbk, decide_true, Bool.true_and, h1b, Bool.false_or]
    · by_cases heq : b = k
      · subst heq
        have hlow0 : low.testBit b = false := Nat.testBit_lt_two_pow hlow
        have h2a : (2 * a).testBit b = true := by rw [← hx, htb, hhi]
        have h1b : (2 ^ b).testBit b = true := Nat.testBit_two_pow_self
        simp only [Nat.lt_irrefl, decide_false, Bool.false_and, hlow0, h2a, h1b, Bool.or_false, Bool.xor_self]
      · have hgt : k < b := by omega
        have hlow0 : low.testBit b = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlow (Nat.pow_le_pow_right (by decide) (by omega)))
        have h2a0 : (2 * a).testBit b = false :=
          Nat.testBit_lt_two_pow (by
            have h1 : 2 * a < 2 ^ (k + 1) := by rw [Nat.pow_succ']; omega
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega)))
        have h1b : (2 ^ k).testBit b = false := by
          rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        simp only [hbk, decide_false, Bool.false_and, hlow0, h2a0, h1b, Bool.false_or, Bool.xor_self]
  · simp only [hhi, Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
    rw [hx]
    have hlt2 : 2 * a < 2 ^ k := by
      have hdiv : a / 2 ^ (k - 1) = 0 := by
        have hlt : a / 2 ^ (k - 1) < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
          have hpow : 2 ^ (k - 1) * 2 = 2 ^ k := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
          omega
        have hmod : a / 2 ^ (k - 1) % 2 ≠ 1 := by
          intro heq1; apply hhi
          rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true heq1
        generalize a / 2 ^ (k - 1) = q at hlt hmod ⊢
        omega
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ']
      have ha_lt : a < 2 ^ (k - 1) := by
        by_contra hge
        have : 1 ≤ a / 2 ^ (k - 1) := Nat.div_pos (by omega) (Nat.two_pow_pos _)
        omega
      omega
    rw [Nat.mod_eq_of_lt hlt2]

theorem gf2kTable_eq_s12Col {k low α : Nat} (hk : 1 ≤ k) (hlow : low < 2 ^ k) (hα : α < 2 ^ k) :
    ∀ i, gf2kTable k low α i = s12Col k low α i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold gf2kTable s12Col
    rw [ih]
    exact gf2kStep_eq_gf2StepMod hk hlow (s12Col_lt hlow hα i)

theorem flagMatVec_zmod2_eq_s12 {m low α : Nat} (hm : 1 ≤ m) (hlow : low < 2 ^ m) (hα : α < 2 ^ m)
    (v : Fin m → Int) (b : Fin m) :
    ((flagMatVec m (gf2kTable m low α) v b.val : Int) : ZMod 2) =
      Matrix.mulVec (s12MatrixF2 m low α) (fun i => (v i : ZMod 2)) b := by
  unfold flagMatVec s12MatrixF2 s12MatrixZ Matrix.mulVec dotProduct
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [gf2kTable_eq_s12Col hm hlow hα i.val]
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp only [Int.cast_one, Int.cast_zero]

theorem flagMatVec_even_of_all_mod2_eq {m low α : Nat}
    (hm : 1 ≤ m) (hf : Irreducible (gf2Poly m low)) (hlow : low < 2 ^ m)
    (hα0 : α ≠ 0) (hα : α < 2 ^ m) {v1 v2 : Fin m → Int}
    (hall : ∀ b, b < m →
      flagMatVec m (gf2kTable m low α) v1 b % 2 = flagMatVec m (gf2kTable m low α) v2 b % 2) :
    ∀ i : Fin m, (2 : Int) ∣ (v1 i + v2 i) := by
  have hmul : Matrix.mulVec (s12MatrixF2 m low α) (fun i => (v1 i : ZMod 2)) =
      Matrix.mulVec (s12MatrixF2 m low α) (fun i => (v2 i : ZMod 2)) := by
    funext b
    rw [← flagMatVec_zmod2_eq_s12 hm hlow hα v1 b, ← flagMatVec_zmod2_eq_s12 hm hlow hα v2 b]
    have hmod := hall b.val b.isLt
    have hdvd : (2 : Int) ∣ (flagMatVec m (gf2kTable m low α) v1 b.val -
        flagMatVec m (gf2kTable m low α) v2 b.val) := by omega
    have h0 : ((flagMatVec m (gf2kTable m low α) v1 b.val -
        flagMatVec m (gf2kTable m low α) v2 b.val : Int) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hveq : (fun i : Fin m => (v1 i : ZMod 2)) = (fun i : Fin m => (v2 i : ZMod 2)) :=
    s12MatrixF2_mulVec_injective hf hlow hα0 hα hmul
  intro i
  have hi : (v1 i : ZMod 2) = (v2 i : ZMod 2) := congrFun hveq i
  have hsum0 : ((v1 i + v2 i : Int) : ZMod 2) = 0 := by
    push_cast; rw [hi]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have : (v2 i : ZMod 2) + (v2 i : ZMod 2) = 2 * (v2 i : ZMod 2) := by ring
    rw [this, h2, zero_mul]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hsum0

theorem flagMatVec_add {m : Nat} (T : Nat → Nat) (v1 v2 : Fin m → Int) (b : Nat) :
    flagMatVec m T (fun i => v1 i + v2 i) b = flagMatVec m T v1 b + flagMatVec m T v2 b := by
  unfold flagMatVec
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem flagMatVec_mul_two {m : Nat} (T : Nat → Nat) (v : Fin m → Int) (b : Nat) :
    flagMatVec m T (fun i => 2 * v i) b = 2 * flagMatVec m T v b := by
  unfold flagMatVec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

-- =====================================================================
-- Section 2: Kernel-Certified Descriptor Transition Properties
-- =====================================================================

theorem towerLevelDesc_transitions :
    ∀ kIdx : Fin 26, ∀ isHeavy : Bool, ∀ lIdx : Fin (towerLevels isHeavy),
      let m := 40 + kIdx.val
      let l := lIdx.val + 1
      let d := towerLevelDesc m isHeavy l
      d.loBits ≤ d.hiStart ∧
      d.shift ≤ 3 ∧
      d.cShift ≤ d.shift ∧
      d.cycIdx < (if isHeavy then 3 else 2) ∧
      d.cShift = d.cycIdx ∧
      (l = towerLevels isHeavy →
        d.shift = towerTopShift isHeavy ∧ d.cShift + 1 = d.shift ∧ d.loBits = 0) ∧
      (1 < l →
        let dp := towerLevelDesc m isHeavy (l - 1)
        (d.cycIdx = dp.cycIdx ∧ d.cShift = dp.cShift ∧ d.hiStart = dp.loBits ∧
          dp.shift = d.cShift ∧ (d.shift = d.cShift ∨ d.shift = d.cShift + 1)) ∨
        (d.shift = d.cShift ∧ dp.shift = d.cShift ∧ dp.cShift + 1 = d.cShift ∧ dp.loBits = 0)) := by
  decide

-- =====================================================================
-- Section 3: Concrete `mkTowerConfig` & Master `mkTowerConfig_valid`
-- =====================================================================

/-- Concrete sublattice membership predicate `M_{lvl-1}` for `mkTowerConfig`. -/
def towerLvlMem (m : Nat) (isHeavy : Bool) (alphas : Fin 3 → Nat) (lvl : Nat) (w : Fin m → Int) : Prop :=
  if towerLevels isHeavy < lvl then
    ∀ j : Fin m, (2 ^ towerTopShift isHeavy : Int) ∣ w j
  else if 2 ≤ lvl then
    let l := lvl - 1
    let d := towerLevelDesc m isHeavy l
    (∀ j : Fin m, (2 ^ d.shift : Int) ∣ w j) ∧
    (∀ b, d.loBits ≤ b → b < m →
      flagMatVec m (gf2kTable m (s12PolyLow m) (alphas ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩))
        (fun j => w j / (2 ^ d.cShift : Int)) b % 2 = 0)
  else
    True

/-- Concrete `TowerConfig` instantiated from `.rodata` descriptors, `S12` alphas, Babai states, and Klein tables. -/
def mkTowerConfig (m k : Nat) (isHeavy : Bool) (sb n1Out n1In : Nat)
    (alphas : Fin 3 → Nat) (babai : Nat → Babai2MParams m)
    (M_klein : Nat → Nat → Int) (params_klein : Nat → KleinCoordParam) : TowerConfig where
  m := m
  k := k
  L_f := towerLevels isHeavy
  fifoCap := towerFifoCap isHeavy
  slotWords := towerSlotWords isHeavy
  topShift := towerTopShift isHeavy
  warm2 := towerWarmupDraws m isHeavy 2
  warm3 := towerWarmupDraws m isHeavy 3
  n1Outer := n1Out
  n1Inner := n1In
  desc := fun l =>
    let d := towerLevelDesc m isHeavy l
    { a := d.a
      shift := d.shift
      cShift := d.cShift
      loBits := d.loBits
      hiStart := d.hiStart
      metaPtr := levelMetaPtr sb m isHeavy l
      dataPtr := levelDataPtr sb m isHeavy l
      flagTblPtr := sb + flagTableOff d.cycIdx
      babaiStPtr := sb + babaiStateOff l }
  flagTbl := fun l =>
    let d := towerLevelDesc m isHeavy l
    gf2kTable m (s12PolyLow m) (alphas ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩)
  babai := babai
  M_klein := M_klein
  params_klein := params_klein
  lvlMem := towerLvlMem m isHeavy alphas

/-- Master proof that `mkTowerConfig` satisfies EVERY field of `TowerConfig.Valid` across `40 ≤ m ≤ k ≤ 65`! -/
theorem mkTowerConfig_valid {m k sb n1Out n1In : Nat} {isHeavy : Bool}
    {alphas : Fin 3 → Nat} {babai : Nat → Babai2MParams m}
    {M_klein : Nat → Nat → Int} {params_klein : Nat → KleinCoordParam}
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hk65 : k ≤ 65)
    (hsbAl : sb % 8 = 0)
    (hArenaEnd : sb + REGION_C_OFF + arenaTotalBytes m < 2 ^ 64)
    (hN1Out : n1Out < 2 ^ 63) (hN1In : n1In < 2 ^ 63)
    (hAlpha : ∀ c : Fin 3, c.val < (if isHeavy then 3 else 2) → 0 < alphas c ∧ alphas c < 2 ^ m)
    (hBabaiW : ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy → wordsPerVec (babai l).B ≤ towerSlotWords isHeavy)
    (hBabaiM : ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
      ∀ j r : Fin m, r < j → -(2 ^ 63 : Int) ≤ (babai l).M j r ∧ (babai l).M j r < 2 ^ 63) :
    (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_klein params_klein).Valid sb := by
  have hm65 : m ≤ 65 := by omega
  have hpoly_eq : s12PolyLow m = s12LowU32 m := by
    have h := s12PolyLow_eq_flagHom ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  have hpoly_lt30 : s12PolyLow m < 2 ^ 30 := by
    have h := s12PolyLow_lt_pow30 ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  have hpoly_lt : s12PolyLow m < 2 ^ m :=
    lt_of_lt_of_le hpoly_lt30 (Nat.pow_le_pow_right (by decide) (by omega))
  have hirr : Irreducible (gf2Poly m (s12PolyLow m)) := by
    rw [hpoly_eq]; exact (s12_poly_irreducible m hm40 hm65).1
  have hptot := prefixOff_total_eq ⟨m - 40, by omega⟩
  rw [show 40 + (m - 40) = m by omega] at hptot
  have hlm_align : totalMetaBytes (lightAList m) % 8 = 0 := by
    rw [← hptot.1]; exact metaPrefixOff_aligned hm40 hm65 (by decide)
  have hhm_align : totalMetaBytes (heavyAList m) % 8 = 0 := by
    rw [← hptot.2.1]; exact metaPrefixOff_aligned hm40 hm65 (by decide)
  have hStateBytes : stateBytes m ≤ BABAI_STATE_STRIDE := by
    unfold stateBytes stateWords triWords BABAI_STATE_STRIDE
    have hmm : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hWarmLt : ∀ j, j = 2 ∨ j = 3 → towerWarmupDraws m isHeavy j < 2 ^ 63 := fun j hj => by
    rcases hj with rfl | rfl
    · have ha50 : (towerLevelDesc m isHeavy 2).a ≤ 50 := by
        cases isHeavy with
        | false =>
          have hv := lightLevelDesc_all_valid ⟨m - 40, by omega⟩ ⟨1, by decide⟩
          rw [show 40 + (m - 40) = m by omega] at hv
          exact hv.2.2.2.2.1 (by rw [hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; decide)
        | true =>
          have hv := heavyLevelDesc_all_valid ⟨m - 40, by omega⟩ ⟨1, by decide⟩
          rw [show 40 + (m - 40) = m by omega] at hv
          exact hv.2.2.2.2.1 (by rw [hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; decide)
      unfold towerWarmupDraws towerWarmupFactor towerFifoCap LIGHT_FIFO_CAP HEAVY_FIFO_CAP
      have h2 : 2 ^ (towerLevelDesc m isHeavy 2).a ≤ 2 ^ 50 := Nat.pow_le_pow_right (by decide) ha50
      cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true, beq_self_eq_true] at h2 ⊢; omega)
    · unfold towerWarmupDraws; simp only [show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte]; decide
  have hMetaEnd : ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
      metaPrefixOff m isHeavy (l - 1) + levelMetaBytes l (towerLevelDesc m isHeavy l).a ≤
        totalMetaBytes (towerAList m isHeavy) := fun l hl1 hlL => by
    have hstep : metaPrefixOff m isHeavy l =
        metaPrefixOff m isHeavy (l - 1) + levelMetaBytes l (towerLevelDesc m isHeavy l).a := by
      have heq : (l - 1) + 1 = l := by omega
      rw [← heq, metaPrefixOff_succ, heq]
    rw [← hstep]
    have hle := metaPrefixOff_mono m isHeavy hlL
    cases isHeavy with
    | false => change metaPrefixOff m false l ≤ metaPrefixOff m false 11 at hle; rw [hptot.1] at hle; exact hle
    | true => change metaPrefixOff m true l ≤ metaPrefixOff m true 13 at hle; rw [hptot.2.1] at hle; exact hle
  have hDataEnd : ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
      dataPrefixOff m isHeavy (l - 1) +
        levelDataBytes l (towerLevelDesc m isHeavy l).a (towerFifoCap isHeavy) (towerSlotWords isHeavy) ≤
        totalDataBytes (towerAList m isHeavy) (towerFifoCap isHeavy) (towerSlotWords isHeavy) := fun l hl1 hlL => by
    have hstep : dataPrefixOff m isHeavy l =
        dataPrefixOff m isHeavy (l - 1) +
          levelDataBytes l (towerLevelDesc m isHeavy l).a (towerFifoCap isHeavy) (towerSlotWords isHeavy) := by
      have heq : (l - 1) + 1 = l := by omega
      rw [← heq, dataPrefixOff_succ, heq]
    rw [← hstep]
    have hle := dataPrefixOff_mono m isHeavy hlL
    cases isHeavy with
    | false => change dataPrefixOff m false l ≤ dataPrefixOff m false 11 at hle; rw [hptot.2.2.1] at hle; exact hle
    | true => change dataPrefixOff m true l ≤ dataPrefixOff m true 13 at hle; rw [hptot.2.2.2] at hle; exact hle
  refine
    { hm40 := hm40, hmk := hmk, hk65 := hk65
      hLf4 := by dsimp only [mkTowerConfig, towerLevels]; cases isHeavy <;> decide
      hLf13 := by dsimp only [mkTowerConfig, towerLevels]; cases isHeavy <;> decide
      hCap1 := by dsimp only [mkTowerConfig, towerFifoCap, LIGHT_FIFO_CAP, HEAVY_FIFO_CAP]; cases isHeavy <;> decide
      hCap128 := by dsimp only [mkTowerConfig, towerFifoCap, LIGHT_FIFO_CAP, HEAVY_FIFO_CAP]; cases isHeavy <;> decide
      hSlot1 := by dsimp only [mkTowerConfig, towerSlotWords, LIGHT_SLOT_WORDS, HEAVY_SLOT_WORDS]; cases isHeavy <;> decide
      hSlot16 := by dsimp only [mkTowerConfig, towerSlotWords, LIGHT_SLOT_WORDS, HEAVY_SLOT_WORDS]; cases isHeavy <;> decide
      hTopSh := by dsimp only [mkTowerConfig, towerTopShift]; cases isHeavy <;> decide
      hWarm2 := hWarmLt 2 (Or.inl rfl)
      hWarm3 := hWarmLt 3 (Or.inr rfl)
      hN1Out := hN1Out, hN1In := hN1In, hArenaEnd := hArenaEnd
      hDescOk := ?_, hDisjMeta := ?_, hDisjData := ?_, hDisjMD := ?_
      hLvlTop := ?_, hLvlDiv := ?_, hLvlComb := ?_ }
  · -- hDescOk
    intro l hl1 hlL
    dsimp only [mkTowerConfig] at hlL ⊢
    have hme := hMetaEnd l hl1 hlL
    have hde := hDataEnd l hl1 hlL
    have hma := metaPrefixOff_aligned hm40 hm65 (by omega : l - 1 ≤ towerLevels isHeavy)
    have hda := dataPrefixOff_aligned m (l - 1) isHeavy
    have hv_props : let d := towerLevelDesc m isHeavy l
        2 ≤ d.a ∧ d.a ≤ 56 ∧ d.shift ≤ 3 ∧ d.cShift < 62 ∧
        d.loBits < 64 ∧ d.loBits ≤ m ∧ 1 ≤ d.hiStart ∧ d.hiStart ≤ m ∧
        d.loBits + (m - d.hiStart) = d.a ∧ d.cycIdx < (if isHeavy then 3 else 2) := by
      cases isHeavy with
      | false =>
        dsimp only [towerLevels] at hlL; simp only [Bool.false_eq_true, ↓reduceIte] at hlL
        have hv := lightLevelDesc_all_valid ⟨m - 40, by omega⟩ ⟨l - 1, by omega⟩
        rw [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at hv
        unfold towerLevelDesc; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hv.2.2.1, hv.2.2.2.1, by omega, by omega,
          hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      | true =>
        dsimp only [towerLevels] at hlL; simp only [↓reduceIte] at hlL
        have hv := heavyLevelDesc_all_valid ⟨m - 40, by omega⟩ ⟨l - 1, by omega⟩
        rw [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at hv
        unfold towerLevelDesc; simp only [↓reduceIte]
        exact ⟨hv.2.2.1, hv.2.2.2.1, by omega, by omega,
          hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    have hcyc3 : (towerLevelDesc m isHeavy l).cycIdx < 3 := by
      have hcy := hv_props.2.2.2.2.2.2.2.2.2; cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hcy; omega)
    have hαLt : alphas ⟨(towerLevelDesc m isHeavy l).cycIdx % 3, Nat.mod_lt _ (by decide)⟩ < 2 ^ m := by
      have hmod : (towerLevelDesc m isHeavy l).cycIdx % 3 = (towerLevelDesc m isHeavy l).cycIdx :=
        Nat.mod_eq_of_lt hcyc3
      exact (hAlpha ⟨(towerLevelDesc m isHeavy l).cycIdx % 3, Nat.mod_lt _ (by decide)⟩
        (by dsimp only; rw [hmod]; exact hv_props.2.2.2.2.2.2.2.2.2)).2
    have hL13 : l ≤ 13 := by cases isHeavy <;> (dsimp only [towerLevels] at hlL; simp only [↓reduceIte, Bool.false_eq_true] at hlL; omega)
    refine ⟨hv_props.1, hv_props.2.1, hv_props.2.2.1, hv_props.2.2.2.1,
      hv_props.2.2.2.2.1, hv_props.2.2.2.2.2.1, hv_props.2.2.2.2.2.2.1, hv_props.2.2.2.2.2.2.2.1,
      hv_props.2.2.2.2.2.2.2.2.1, hBabaiW l hl1 hlL, hBabaiM l hl1 hlL,
      fun i _ => gf2kTable_lt hαLt hpoly_lt i,
      by unfold flagTableOff; omega,
      by unfold flagTableOff OFF_FLAGS FLAG_CYCLE_STRIDE OFF_LEVEL_DESC; omega,
      by unfold flagTableOff OFF_FLAGS FLAG_CYCLE_STRIDE; omega,
      by unfold babaiStateOff; omega,
      by unfold babaiStateOff OFF_BABAI_STATES BABAI_STATE_STRIDE OFF_M_KLEIN at *; omega,
      by unfold babaiStateOff OFF_BABAI_STATES BABAI_STATE_STRIDE; omega,
      by unfold levelMetaPtr; omega,
      by unfold levelMetaPtr arenaTotalBytes; unfold towerAList at hme; cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hme ⊢; omega),
      by unfold levelMetaPtr REGION_C_OFF; cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hma ⊢; omega),
      by unfold levelDataPtr; omega,
      by unfold levelDataPtr arenaTotalBytes; unfold towerAList at hde; unfold towerFifoCap towerSlotWords at hde ⊢; cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hde ⊢; omega),
      by unfold levelDataPtr REGION_C_OFF; omega,
      Or.inl (by unfold levelMetaPtr levelDataPtr; unfold towerAList at hme; cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hme ⊢; omega))⟩
  · -- hDisjMeta
    intro l1 l2 h11 h1L h21 h2L hne
    dsimp only [mkTowerConfig] at h1L h2L ⊢
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (levelPtr_disjoint hm40 hm65 h11 hlt h2L).1
    · exact Or.inr (levelPtr_disjoint hm40 hm65 h21 hgt h1L).1
  · -- hDisjData
    intro l1 l2 h11 h1L h21 h2L hne
    dsimp only [mkTowerConfig] at h1L h2L ⊢
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (levelPtr_disjoint hm40 hm65 h11 hlt h2L).2
    · exact Or.inr (levelPtr_disjoint hm40 hm65 h21 hgt h1L).2
  · -- hDisjMD
    intro l1 l2 h11 h1L _ _
    dsimp only [mkTowerConfig] at h1L ⊢
    have hme := hMetaEnd l1 h11 h1L
    exact Or.inl (by unfold levelMetaPtr levelDataPtr; unfold towerAList at hme; cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hme ⊢; omega))
  · -- hLvlTop
    intro z _; dsimp only [mkTowerConfig, towerLvlMem]
    simp only [Nat.lt_succ_self, ↓reduceIte]
    intro j; exact ⟨z j, by ring⟩
  · -- hLvlDiv
    intro l hl1 hlL w hw
    dsimp only [mkTowerConfig, towerLvlMem] at hlL hw ⊢
    have hlL' : l - 1 < towerLevels isHeavy := by omega
    by_cases htop : towerLevels isHeavy < l + 1
    · simp only [htop, ↓reduceIte] at hw
      have htr := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, hlL'⟩
      rw [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at htr
      have hsh := (htr.2.2.2.2.2.1 (by omega)).1
      rw [hsh]; exact hw
    · have hl2 : 2 ≤ l + 1 := by omega
      simp only [htop, hl2, ↓reduceIte, Nat.add_sub_cancel] at hw
      exact hw.1
  · -- hLvlComb
    dsimp only [mkTowerConfig]
    intro l hl1 hlL w1 w2 hw1 hw2 hphi
    dsimp only [towerLvlMem] at hw1 hw2 ⊢
    have htr := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
    rw [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at htr
    let d := towerLevelDesc m isHeavy l
    let cFin : Fin 3 := ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩
    have hcyc3 : d.cycIdx < 3 := by
      have hcy : d.cycIdx < if isHeavy then 3 else 2 := htr.2.2.2.1
      cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hcy; omega)
    have hcMod : d.cycIdx % 3 = d.cycIdx := Nat.mod_eq_of_lt hcyc3
    have hαPos : 0 < alphas cFin := (hAlpha cFin (by dsimp only [cFin]; rw [hcMod]; exact htr.2.2.2.1)).1
    have hαLt : alphas cFin < 2 ^ m := (hAlpha cFin (by dsimp only [cFin]; rw [hcMod]; exact htr.2.2.2.1)).2
    let T := gf2kTable m (s12PolyLow m) (alphas cFin)
    let v1 : Fin m → Int := fun j => w1 j / (2 ^ d.cShift : Int)
    let v2 : Fin m → Int := fun j => w2 j / (2 ^ d.cShift : Int)
    -- Step A: `2 ^ d.cShift ∣ w1, w2` and `∀ b ∈ [d.loBits, m), flagMatVec m T v_i b % 2 = 0`
    have hPre : (∀ j : Fin m, (2 ^ d.cShift : Int) ∣ w1 j ∧ (2 ^ d.cShift : Int) ∣ w2 j) ∧
        (∀ b, d.loBits ≤ b → b < m →
          flagMatVec m T v1 b % 2 = 0 ∧ flagMatVec m T v2 b % 2 = 0) := by
      by_cases htop : towerLevels isHeavy < l + 1
      · simp only [htop, ↓reduceIte] at hw1 hw2
        have htopE := htr.2.2.2.2.2.1 (by omega)
        have hpow : (2 ^ towerTopShift isHeavy : Int) = 2 * (2 ^ d.cShift : Int) := by
          rw [← htopE.1, ← htopE.2.1, pow_succ']
        have hdvd12 : ∀ j : Fin m, (2 ^ d.cShift : Int) ∣ w1 j ∧ (2 ^ d.cShift : Int) ∣ w2 j := fun j => by
          obtain ⟨q1, hq1⟩ := hw1 j; obtain ⟨q2, hq2⟩ := hw2 j
          rw [hpow] at hq1 hq2
          exact ⟨⟨2 * q1, by linarith only [hq1]⟩, ⟨2 * q2, by linarith only [hq2]⟩⟩
        have heven : ∀ (w : Fin m → Int), (∀ j, (2 ^ towerTopShift isHeavy : Int) ∣ w j) →
            ∀ b, flagMatVec m T (fun j => w j / (2 ^ d.cShift : Int)) b % 2 = 0 := fun w hw b => by
          have hpos : (0 : Int) < (2 ^ d.cShift : Int) := by positivity
          have h2v : (fun j : Fin m => w j / (2 ^ d.cShift : Int)) =
              fun j => 2 * (w j / (2 ^ towerTopShift isHeavy : Int)) := funext fun j => by
            obtain ⟨q, hq⟩ := hw j
            rw [hq, hpow, Int.mul_ediv_cancel_left q (by positivity),
                show 2 * (2 ^ d.cShift : Int) * q = (2 ^ d.cShift : Int) * (2 * q) by ring,
                Int.mul_ediv_cancel_left _ (ne_of_gt hpos)]
          rw [h2v, flagMatVec_mul_two]; omega
        exact ⟨hdvd12, fun b _ _ => ⟨heven w1 hw1 b, heven w2 hw2 b⟩⟩
      · have hl2 : 2 ≤ l + 1 := by omega
        simp only [htop, hl2, ↓reduceIte, Nat.add_sub_cancel] at hw1 hw2
        refine ⟨fun j => ?_, fun b hb1 hb2 => ⟨hw1.2 b hb1 hb2, hw2.2 b hb1 hb2⟩⟩
        have hpow_dvd : (2 ^ d.cShift : Int) ∣ (2 ^ d.shift : Int) :=
          pow_dvd_pow (2 : Int) htr.2.2.1
        exact ⟨dvd_trans hpow_dvd (hw1.1 j), dvd_trans hpow_dvd (hw2.1 j)⟩
    -- Step B: Match `flagMatVec` on ALL `b < m` via `hphi` (`loBits`) + `hPre.2` (`≥ loBits`) → `2 ∣ v1 j + v2 j`!
    have ha_eq : d.loBits + (m - d.hiStart) = d.a := by
      cases isHeavy with
      | false =>
        dsimp only [towerLevels] at hlL; simp only [Bool.false_eq_true, ↓reduceIte] at hlL
        have hv := lightLevelDesc_all_valid ⟨m - 40, by omega⟩ ⟨l - 1, by omega⟩
        rw [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at hv
        exact hv.2.2.2.2.2.2.2.2.2.2.2.2.1
      | true =>
        dsimp only [towerLevels] at hlL; simp only [↓reduceIte] at hlL
        have hv := heavyLevelDesc_all_valid ⟨m - 40, by omega⟩ ⟨l - 1, by omega⟩
        rw [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at hv
        exact hv.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ha64 : d.a ≤ 64 := by
      have ha56 : d.a ≤ 56 := (towerLevelDesc_valid hm40 hm65 hl1 hlL).2.1; omega
    have hAllMod2 : ∀ b, b < m → flagMatVec m T v1 b % 2 = flagMatVec m T v2 b % 2 := fun b hbm => by
      by_cases hlo : b < d.loBits
      · have hbit := congrArg (fun bv => bv.getLsbD b) hphi
        dsimp only [flagPhiBits] at hbit
        rw [mkBv64_getLsbD _ (by omega), mkBv64_getLsbD _ (by omega)] at hbit
        simp only [d, hlo, ↓reduceIte] at hbit
        have h1 : (flagMatVec m T v1 b % 2 = 1) ↔ (flagMatVec m T v2 b % 2 = 1) := by
          simpa only [decide_eq_decide] using hbit
        omega
      · have ⟨e1, e2⟩ := hPre.2 b (by omega) hbm; omega
    have hdvdV : ∀ j : Fin m, (2 : Int) ∣ (v1 j + v2 j) :=
      flagMatVec_even_of_all_mod2_eq (by omega) hirr hpoly_lt (by omega) hαLt hAllMod2
    have hdvdW : ∀ j : Fin m, (2 ^ (d.cShift + 1) : Int) ∣ (w1 j + w2 j) := fun j => by
      obtain ⟨q1, hq1⟩ := (hPre.1 j).1; obtain ⟨q2, hq2⟩ := (hPre.1 j).2
      have hpos : (0 : Int) < (2 ^ d.cShift : Int) := by positivity
      have hv1j : v1 j = q1 := by dsimp only [v1]; rw [hq1, Int.mul_ediv_cancel_left _ (ne_of_gt hpos)]
      have hv2j : v2 j = q2 := by dsimp only [v2]; rw [hq2, Int.mul_ediv_cancel_left _ (ne_of_gt hpos)]
      obtain ⟨r, hr⟩ := hdvdV j
      rw [hv1j, hv2j] at hr
      refine ⟨r, ?_⟩; rw [hq1, hq2, ← mul_add, hr, pow_succ']; ring
    have hdvdAvg : ∀ j : Fin m, (2 ^ d.cShift : Int) ∣ ((w1 j + w2 j) / 2) := fun j => by
      obtain ⟨r, hr⟩ := hdvdW j
      rw [pow_succ'] at hr
      refine ⟨r, ?_⟩
      rw [hr, show 2 * (2 ^ d.cShift : Int) * r = 2 * ((2 ^ d.cShift : Int) * r) by ring,
          Int.mul_ediv_cancel_left _ (by decide)]
    -- Step C: Discharge `towerLvlMem m isHeavy alphas l ((w1 + w2) / 2)`!
    have hnotTop : ¬(towerLevels isHeavy < l) := by omega
    simp only [hnotTop, ↓reduceIte]
    by_cases hl2 : 2 ≤ l
    · simp only [hl2, ↓reduceIte]
      set dp := towerLevelDesc m isHeavy (l - 1)
      rcases htr.2.2.2.2.2.2 (by omega) with ⟨hcycEq, hcshEq, hhiEq, hshEq, _⟩ | ⟨_, hshEq, hcshPrev, hlo0⟩
      · -- Same cycle: `dp.shift = d.cShift`, `dp.loBits = d.hiStart`, `dp.cShift = d.cShift`
        refine ⟨by rw [hshEq]; exact hdvdAvg, fun b hb1 hb2 => ?_⟩
        have hbHi : d.hiStart ≤ b := by dsimp only [d]; rw [hhiEq]; exact hb1
        have hbit := congrArg (fun bv => bv.getLsbD (d.loBits + (b - d.hiStart))) hphi
        dsimp only [flagPhiBits] at hbit
        have hblt : d.loBits + (b - d.hiStart) < 64 := by omega
        have hnotlo : ¬(d.loBits + (b - d.hiStart) < d.loBits) := by omega
        have hlt2 : d.loBits + (b - d.hiStart) < d.loBits + (m - d.hiStart) := by omega
        rw [mkBv64_getLsbD _ hblt, mkBv64_getLsbD _ hblt] at hbit
        simp only [d, hnotlo, hlt2, ↓reduceIte, Nat.add_sub_cancel_left,
          show d.hiStart + (b - d.hiStart) = b by omega] at hbit
        have h1 : ((flagMatVec m T v1 b / 2) % 2 = 1) ↔ ((flagMatVec m T v2 b / 2) % 2 = 1) := by
          simpa only [decide_eq_decide] using hbit
        have ⟨he1, he2⟩ := hPre.2 b (by have h1' : d.loBits ≤ d.hiStart := htr.1; omega) hb2
        have h4 : (4 : Int) ∣ (flagMatVec m T v1 b + flagMatVec m T v2 b) := by
          obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero he1
          obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero he2
          rw [hq1, hq2, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)] at h1
          have h2q : (2 : Int) ∣ (q1 + q2) := by omega
          obtain ⟨r, hr⟩ := h2q
          exact ⟨r, by rw [hq1, hq2, ← mul_add, hr]; ring⟩
        have hpos : (0 : Int) < (2 ^ d.cShift : Int) := by positivity
        have havgV : (fun j : Fin m => ((w1 j + w2 j) / 2) / (2 ^ d.cShift : Int)) =
            fun j => (v1 j + v2 j) / 2 := funext fun j => by
          obtain ⟨q1, hq1⟩ := (hPre.1 j).1; obtain ⟨q2, hq2⟩ := (hPre.1 j).2
          have hv1j : v1 j = q1 := by dsimp only [v1]; rw [hq1, Int.mul_ediv_cancel_left _ (ne_of_gt hpos)]
          have hv2j : v2 j = q2 := by dsimp only [v2]; rw [hq2, Int.mul_ediv_cancel_left _ (ne_of_gt hpos)]
          obtain ⟨r, hr⟩ := hdvdV j
          rw [hv1j, hv2j] at hr
          rw [hv1j, hv2j, hq1, hq2, ← mul_add, hr,
              show (2 ^ d.cShift : Int) * (2 * r) = 2 * ((2 ^ d.cShift : Int) * r) by ring,
              Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (ne_of_gt hpos),
              Int.mul_ediv_cancel_left _ (by decide)]
        have hlin : 2 * flagMatVec m T (fun j => (v1 j + v2 j) / 2) b =
            flagMatVec m T v1 b + flagMatVec m T v2 b := by
          rw [← flagMatVec_mul_two, ← flagMatVec_add]
          congr 1; funext j; obtain ⟨r, hr⟩ := hdvdV j
          rw [hr, Int.mul_ediv_cancel_left _ (by decide)]
        have hTeq : gf2kTable m (s12PolyLow m) (alphas ⟨dp.cycIdx % 3, Nat.mod_lt _ (by decide)⟩) = T := by
          dsimp only [T, cFin]; rw [hcycEq]
        rw [hTeq, ← hcshEq, havgV]; omega
      · -- Cycle boundary: `dp.shift = d.cShift = dp.cShift + 1`, so `(w1+w2)/2` is divisible by `2^{dp.cShift + 1}`!
        refine ⟨by rw [hshEq]; exact hdvdAvg, fun b _ _ => ?_⟩
        set Tp := gf2kTable m (s12PolyLow m) (alphas ⟨dp.cycIdx % 3, Nat.mod_lt _ (by decide)⟩)
        have hpos : (0 : Int) < (2 ^ dp.cShift : Int) := by positivity
        have h2v : (fun j : Fin m => ((w1 j + w2 j) / 2) / (2 ^ dp.cShift : Int)) =
            fun j => 2 * (((w1 j + w2 j) / 2) / (2 ^ d.cShift : Int)) := funext fun j => by
          obtain ⟨q, hq⟩ := hdvdAvg j
          have hpow : (2 ^ d.cShift : Int) = 2 * (2 ^ dp.cShift : Int) := by
            rw [← hcshPrev, pow_succ']
          rw [hq, Int.mul_ediv_cancel_left _ (by positivity), hpow,
              show 2 * (2 ^ dp.cShift : Int) * q = (2 ^ dp.cShift : Int) * (2 * q) by ring,
              Int.mul_ediv_cancel_left _ (ne_of_gt hpos)]
        change flagMatVec m Tp (fun j => ((w1 j + w2 j) / 2) / (2 ^ dp.cShift : Int)) b % 2 = 0
        rw [h2v, flagMatVec_mul_two]; omega
    · simp only [hl2, ↓reduceIte]

-- =====================================================================
-- Section 4: Universal Region-C Monotonic-Epoch Invariant (`RegionCEpochsLe`)
-- =====================================================================

/-- Universal monotonic-epoch invariant covering BOTH `Light_meta` (`1..11`) and `Heavy_meta` (`1..13`). -/
def RegionCEpochsLe (s : State) (sb m maxEp : Nat) : Prop :=
  ∀ isHeavy : Bool, ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
    if l = 2 then
      ∀ c, c < 2 ^ (towerLevelDesc m isHeavy l).a →
        fifoEpoch (rdMeta32 s (levelMetaPtr sb m isHeavy l) c) ≤ maxEp
    else
      ∀ c, c < 2 ^ (towerLevelDesc m isHeavy l).a →
        (rdMeta16 s (levelMetaPtr sb m isHeavy l) c).toNat / 2 ≤ maxEp

theorem regionCEpochsLe_mono {s : State} {sb m e1 e2 : Nat} (hle : e1 ≤ e2)
    (h : RegionCEpochsLe s sb m e1) : RegionCEpochsLe s sb m e2 := by
  intro isHeavy l hl1 hlL
  have hi := h isHeavy l hl1 hlL
  split_ifs with h23
  · subst h23; simp only [↓reduceIte] at hi; intro c hc; exact (hi c hc).trans hle
  · simp only [h23, ↓reduceIte] at hi; intro c hc; exact (hi c hc).trans hle

/-- Holds at epoch `0` whenever Region C scratch is zero-initialized (`riscvDimensionInitial`!). -/
theorem regionCEpochsLe_zero_of_all_zero {s : State} {sb m : Nat}
    (hzero : ∀ a, sb + REGION_C_OFF ≤ a → a < sb + REGION_C_OFF + arenaTotalBytes m → rdW s a = 0#64)
    (hm40 : 40 ≤ m) (hm65 : m ≤ 65) :
    RegionCEpochsLe s sb m 0 := by
  have hptot := prefixOff_total_eq ⟨m - 40, by omega⟩
  rw [show 40 + (m - 40) = m by omega] at hptot
  intro isHeavy l hl1 hlL
  have hme : metaPrefixOff m isHeavy (l - 1) + levelMetaBytes l (towerLevelDesc m isHeavy l).a ≤
      totalMetaBytes (towerAList m isHeavy) := by
    have heq : (l - 1) + 1 = l := by omega
    have hstep : metaPrefixOff m isHeavy l =
        metaPrefixOff m isHeavy (l - 1) + levelMetaBytes l (towerLevelDesc m isHeavy l).a := by
      rw [← heq, metaPrefixOff_succ, heq]
    rw [← hstep]
    have hle := metaPrefixOff_mono m isHeavy hlL
    cases isHeavy with
    | false => change metaPrefixOff m false l ≤ metaPrefixOff m false 11 at hle; rw [hptot.1] at hle; exact hle
    | true => change metaPrefixOff m true l ≤ metaPrefixOff m true 13 at hle; rw [hptot.2.1] at hle; exact hle
  split_ifs with h23
  · intro c hc
    have hmb : levelMetaBytes l (towerLevelDesc m isHeavy l).a = 4 * 2 ^ (towerLevelDesc m isHeavy l).a := by
      unfold levelMetaBytes; have ht : (l == 2) = true := by subst h23; decide
      rw [ht]; simp only [↓reduceIte]
    have hdiv : 8 * (c / 2) < levelMetaBytes l (towerLevelDesc m isHeavy l).a := by omega
    unfold rdMeta32 fifoEpoch getLane32
    rw [hzero _ (by unfold levelMetaPtr; omega)
        (by unfold levelMetaPtr arenaTotalBytes; unfold towerAList at hme; cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hme ⊢; omega))]
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (0#64).toNat = 0 from rfl, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_div]
  · intro c hc
    have hmb : levelMetaBytes l (towerLevelDesc m isHeavy l).a = 2 * 2 ^ (towerLevelDesc m isHeavy l).a := by
      unfold levelMetaBytes
      have hf : (l == 2) = false := beq_eq_false_iff_ne.mpr h23
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hdiv : 8 * (c / 4) < levelMetaBytes l (towerLevelDesc m isHeavy l).a := by omega
    unfold rdMeta16 getLane16
    rw [hzero _ (by unfold levelMetaPtr; omega)
        (by unfold levelMetaPtr arenaTotalBytes; unfold towerAList at hme; cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hme ⊢; omega))]
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (0#64).toNat = 0 from rfl, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_div]

/-- Any non-Region-C write preserves `RegionCEpochsLe` verbatim! -/
theorem regionCEpochsLe_of_nonArena {s s' : State} {sb m maxEp : Nat}
    (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (h : RegionCEpochsLe s sb m maxEp)
    (hEq : ∀ a, sb + REGION_C_OFF ≤ a → a < sb + REGION_C_OFF + arenaTotalBytes m → rdW s' a = rdW s a) :
    RegionCEpochsLe s' sb m maxEp := by
  have hptot := prefixOff_total_eq ⟨m - 40, by omega⟩
  rw [show 40 + (m - 40) = m by omega] at hptot
  intro isHeavy l hl1 hlL
  have hme : metaPrefixOff m isHeavy (l - 1) + levelMetaBytes l (towerLevelDesc m isHeavy l).a ≤
      totalMetaBytes (towerAList m isHeavy) := by
    have heq : (l - 1) + 1 = l := by omega
    have hstep : metaPrefixOff m isHeavy l =
        metaPrefixOff m isHeavy (l - 1) + levelMetaBytes l (towerLevelDesc m isHeavy l).a := by
      rw [← heq, metaPrefixOff_succ, heq]
    rw [← hstep]
    have hle := metaPrefixOff_mono m isHeavy hlL
    cases isHeavy with
    | false => change metaPrefixOff m false l ≤ metaPrefixOff m false 11 at hle; rw [hptot.1] at hle; exact hle
    | true => change metaPrefixOff m true l ≤ metaPrefixOff m true 13 at hle; rw [hptot.2.1] at hle; exact hle
  have hi := h isHeavy l hl1 hlL
  split_ifs with h23
  · subst h23; simp only [↓reduceIte] at hi; intro c hc
    have hmb : levelMetaBytes 2 (towerLevelDesc m isHeavy 2).a = 4 * 2 ^ (towerLevelDesc m isHeavy 2).a := by
      unfold levelMetaBytes; rfl
    have hdiv : 8 * (c / 2) < levelMetaBytes 2 (towerLevelDesc m isHeavy 2).a := by omega
    unfold rdMeta32
    rw [hEq _ (by unfold levelMetaPtr; omega)
        (by unfold levelMetaPtr arenaTotalBytes; unfold towerAList at hme; cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hme ⊢; omega))]
    exact hi c hc
  · simp only [h23, ↓reduceIte] at hi; intro c hc
    have hmb : levelMetaBytes l (towerLevelDesc m isHeavy l).a = 2 * 2 ^ (towerLevelDesc m isHeavy l).a := by
      unfold levelMetaBytes
      have hf : (l == 2) = false := beq_eq_false_iff_ne.mpr h23
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hdiv : 8 * (c / 4) < levelMetaBytes l (towerLevelDesc m isHeavy l).a := by omega
    unfold rdMeta16
    rw [hEq _ (by unfold levelMetaPtr; omega)
        (by unfold levelMetaPtr arenaTotalBytes; unfold towerAList at hme; cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hme ⊢; omega))]
    exact hi c hc

/-- Extract `MetaTagsLe s cfg maxEp` for `mkTowerConfig` from `RegionCEpochsLe` (1 line!). -/
theorem metaTagsLe_of_regionCEpochsLe {s : State} {m k sb n1Out n1In maxEp : Nat} {isHeavy : Bool}
    {alphas : Fin 3 → Nat} {babai : Nat → Babai2MParams m}
    {M_klein : Nat → Nat → Int} {params_klein : Nat → KleinCoordParam}
    (h : RegionCEpochsLe s sb m maxEp) :
    MetaTagsLe s (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_klein params_klein) maxEp :=
  fun l hl1 hlL => h isHeavy l hl1 hlL

/-- After a `towerRunCode` call at `curEpoch` (`maxEp ≤ curEpoch`) exits with `MetaTagsLe s' cfg curEpoch`
and `MemExcept s s' (TowerWritten cfg sb outPtr)`, `RegionCEpochsLe s' sb m curEpoch` holds for BOTH modes! -/
theorem regionCEpochsLe_of_towerRun {s s' : State} {m k sb outPtr n1Out n1In maxEp curEpoch : Nat}
    {isHeavy : Bool} {alphas : Fin 3 → Nat} {babai : Nat → Babai2MParams m}
    {M_klein : Nat → Nat → Int} {params_klein : Nat → KleinCoordParam}
    (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (hArenaEnd : sb + REGION_C_OFF + arenaTotalBytes m < 2 ^ 64)
    (hOutDisj : outPtr + 8 * k ≤ sb ∨ sb + REGION_C_OFF + arenaTotalBytes m ≤ outPtr)
    (hle : maxEp ≤ curEpoch)
    (hPre : RegionCEpochsLe s sb m maxEp)
    (hME : MemExcept s s' (TowerWritten (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_klein params_klein) sb outPtr))
    (hTags' : MetaTagsLe s' (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_klein params_klein) curEpoch) :
    RegionCEpochsLe s' sb m curEpoch := by
  have hptot := prefixOff_total_eq ⟨m - 40, by omega⟩
  rw [show 40 + (m - 40) = m by omega] at hptot
  have hMetaEndAny : ∀ b l, 1 ≤ l → l ≤ towerLevels b →
      metaPrefixOff m b (l - 1) + levelMetaBytes l (towerLevelDesc m b l).a ≤
        totalMetaBytes (towerAList m b) := fun b l hl1 hlL => by
    have heq : (l - 1) + 1 = l := by omega
    have hstep : metaPrefixOff m b l =
        metaPrefixOff m b (l - 1) + levelMetaBytes l (towerLevelDesc m b l).a := by
      rw [← heq, metaPrefixOff_succ, heq]
    rw [← hstep]
    have hle' := metaPrefixOff_mono m b hlL
    cases b with
    | false => change metaPrefixOff m false l ≤ metaPrefixOff m false 11 at hle'; rw [hptot.1] at hle'; exact hle'
    | true => change metaPrefixOff m true l ≤ metaPrefixOff m true 13 at hle'; rw [hptot.2.1] at hle'; exact hle'
  intro isH' l hl1 hlL
  by_cases hsame : isH' = isHeavy
  · subst hsame; exact hTags' l hl1 hlL
  · -- Opposite mode metadata is strictly disjoint from `TowerWritten (mkTowerConfig ... isHeavy ...)`!
    have hme' := hMetaEndAny isH' l hl1 hlL
    have hNotW : ∀ a, levelMetaPtr sb m isH' l ≤ a →
        a < levelMetaPtr sb m isH' l + levelMetaBytes l (towerLevelDesc m isH' l).a →
        ¬TowerWritten (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_klein params_klein) sb outPtr a := by
      intro a ha1 ha2
      unfold TowerWritten ArenaWritten InRange mkTowerConfig
      dsimp only
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, l0, hl01, hl0L, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · unfold levelMetaPtr KLEIN_OFF_SAVE REGION_C_OFF at *; omega
      · unfold levelMetaPtr OFF_QCNT256 REGION_C_OFF at *; omega
      · unfold levelMetaPtr OFF_TOWER_STACK REGION_C_OFF at *; omega
      · unfold levelMetaPtr OFF_VEC_SCRATCH OFF_VEC_SCRATCH_END REGION_C_OFF at *; omega
      · unfold levelMetaPtr arenaTotalBytes at *; unfold towerAList at hme'
        cases isH' <;> (simp only [↓reduceIte, Bool.false_eq_true] at ha1 ha2 hme'; omega)
      · have hme0 := hMetaEndAny isHeavy l0 hl01 hl0L
        unfold levelMetaPtr at ha1 ha2 h1 h2; unfold towerAList at hme' hme0
        cases isH' <;> cases isHeavy <;> simp only [↓reduceIte, Bool.false_eq_true] at ha1 ha2 h1 h2 hsame hme' hme0 <;>
          first | contradiction | omega
      · unfold levelMetaPtr at ha1 ha2; unfold levelDataPtr at h1 h2; unfold towerAList at hme'
        cases isH' <;> (simp only [↓reduceIte, Bool.false_eq_true] at ha1 ha2 hme'; omega)
    have hi := hPre isH' l hl1 hlL
    split_ifs with h23
    · subst h23; simp only [↓reduceIte] at hi; intro c hc
      have hmb : levelMetaBytes 2 (towerLevelDesc m isH' 2).a = 4 * 2 ^ (towerLevelDesc m isH' 2).a := by
        unfold levelMetaBytes; rfl
      have hdiv : 8 * (c / 2) < levelMetaBytes 2 (towerLevelDesc m isH' 2).a := by omega
      unfold rdMeta32
      rw [hME.rdW_eq (by unfold levelMetaPtr arenaTotalBytes at *; unfold towerAList at hme'; cases isH' <;> (simp only [↓reduceIte, Bool.false_eq_true] at hme' ⊢; omega))
          (hNotW _ (by omega) (by omega))]
      exact (hi c hc).trans hle
    · simp only [h23, ↓reduceIte] at hi; intro c hc
      have hmb : levelMetaBytes l (towerLevelDesc m isH' l).a = 2 * 2 ^ (towerLevelDesc m isH' l).a := by
        unfold levelMetaBytes
        have hf : (l == 2) = false := beq_eq_false_iff_ne.mpr h23
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : 8 * (c / 4) < levelMetaBytes l (towerLevelDesc m isH' l).a := by omega
      unfold rdMeta16
      rw [hME.rdW_eq (by unfold levelMetaPtr arenaTotalBytes at *; unfold towerAList at hme'; cases isH' <;> (simp only [↓reduceIte, Bool.false_eq_true] at hme' ⊢; omega))
          (hNotW _ (by omega) (by omega))]
      exact (hi c hc).trans hle

end Submission.Tower
