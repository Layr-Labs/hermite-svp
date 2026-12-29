import Submission.Tower.FullStep1Bridge
import Submission.Tower.FullProgramProbPrime

/-!
# Step 1 Pure Outcome, Synthetic Input State & Exact Gram-Schmidt / `normGS` Bridges (`FullStep1ValidSub`)

Provides the clean foundational building blocks for `FullStep1Valid.lean` and `FullProgram.lean`:
1. **Pure State-Free `fullStep1Outcome` & `fullStep1_trial_contract_spec`:**
   Defines `Step3VerifiedVecPure`, `step3IsShortPure`, and pure `fullStep1Outcome` from
   `lllPureRun`, and proves `fullStep1_trial_contract_spec` matching
   `TrialLoopModel.Step0Step1Contract.step1_spec` verbatim.
2. **Synthetic Step-1 Input State (`synthStep1State`):**
   Constructs a concrete RV64IM `State` from pure `Step0MathData` and trial parameters so
   `fullStep1_trial_det_spec` directly yields `lllPureRun` termination and all post-LLL bounds!
3. **Unimodular `U` Extraction (`psiInv_exists_unimodular`) & Exact Gram-Schmidt Norm Identities:**
   Proves `gsNorm_sq_eq_rowComb_sq`, `vecSqNorm_normGS_mulVec`, and `gsNorm_sq_eq_vecSqNorm_Bsup`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators Matrix
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Babai Submission.Klein
open Submission.Math.ProthPrimes Submission.Math.SuperlatticeStep1
open Submission.Math.GaussianPoisson Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Pure State-Free `fullStep1Outcome` & `fullStep1_trial_contract_spec`
-- =====================================================================

/-- Pure state-free Step-3 verified-vector predicate matching `TowerRunnerRunHelpers.Step3VerifiedVec`. -/
def Step3VerifiedVecPure (k m pv Tsq : Nat) (PSI : Nat → Nat)
    (B : Fin k → Fin k → Int) (w : Fin m → Int) (v : Fin k → BitVec 64) : Prop :=
  (∃ j : Fin m, w j ≠ 0) ∧
  ((pv : Int) ∣ ∑ j : Fin m, (PSI j.val : Int) * w j) ∧
  (∀ i : Fin k, (pv : Int) * (v i).toInt =
    ∑ j : Fin m, (if hjk : j.val < k then B ⟨j.val, hjk⟩ i else 0) * w j) ∧
  (∃ i : Fin k, v i ≠ 0#64) ∧
  (∑ i : Fin k, (v i).toInt.natAbs ^ 2) ≤ Tsq

/-- Pure state-free boolean short-vector predicate matching `TowerRunnerRunHelpers.step3IsShort`. -/
noncomputable def step3IsShortPure (k m pv Tsq : Nat) (PSI : Nat → Nat)
    (B : Fin k → Fin k → Int) (w : Fin m → Int) : Bool :=
  open Classical in
  decide (∃ v : Fin k → BitVec 64, Step3VerifiedVecPure k m pv Tsq PSI B w v)

/-- Pure state-free `Step1Outcome m` uniquely determined by `(B_act, D_s0, detSqFp32, m, pIdx, s0Fp32, psi)`. -/
noncomputable def fullStep1Outcome {k : Nat} (B_act : Fin k → Fin k → Int) (D_s0 : Nat → Nat)
    (detSqFp32 : Nat) (m : Nat) (_isHeavy : Bool) (pIdx s0Fp32 : Nat) (psi : List Nat) :
    Step1Outcome m :=
  let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
  let sp := Nat.log2 e.val - 3
  let pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
  let sTopSq := computeSTopSqModel pFp32 s0Fp32 detSqFp32
  let thresh := ((e.val * e.val * (detSqFp32 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)
  let Tsq := certifiedTSq m 384 D_s0
  let B_init := fullStep1BInit B_act m e.val psi
  let psi_init : Nat → Nat := fun r => if r = m - 1 then 1 else 0
  let st0 := lllPureInit B_init psi_init
  open Classical in
  if h : (psi.length = m ∧ ∀ x ∈ psi, x < e.val) ∧
      ∃ n isEarly st_f,
        lllPureRun 0 m (2 * sp) 1 e.val n (.running 0 st0) = .done isEarly st_f then
    let isEarly := Classical.choose (Classical.choose_spec h.2)
    let st_f := Classical.choose (Classical.choose_spec (Classical.choose_spec h.2))
    if isEarly then .abort
    else if st_f.PSI 0 = 0 ∧
        (∑ c ∈ Finset.range k,
          (((if hk : 0 < k then if hc : c < k then st_f.B ⟨0, hk⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int)) *
           ((if hk : 0 < k then if hc : c < k then st_f.B ⟨0, hk⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int))).toNat) ≤ Tsq then
      .hit
    else if (st_f.D 0).toNat ≤ thresh then
      .abort
    else
      let Dfn : Nat → Nat := fun j => (st_f.D j).toNat
      let dShift := dBabaiShift sTopSq Dfn m
      let M_b : Fin m → Fin m → Int := fun j r =>
        if r < j then (st_f.MU j.val r.val + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0
      let D_b : Fin m → Nat := fun j => Dfn j.val / 2 ^ dShift
      let M_k : Nat → Nat → Int := fun i j => (-(st_f.MU i j) + (2 : Int) ^ 257) / (2 : Int) ^ 258
      let P_k : Nat → KleinCoordParam := fun j => step1KleinParam (Dfn j) sTopSq
      .ready M_b D_b dShift M_k P_k (step3IsShortPure k m e.val Tsq st_f.PSI st_f.B)
  else .abort

private theorem prothPrimeTable_getD_eq_getElem {pIdx : Nat} (hpIdx : pIdx < 144) :
    prothPrimeTable.getD pIdx ⟨1, 6, 3⟩ =
      prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx) := by
  simp only [List.getD, List.getElem?_eq_getElem (by rw [prothPrimeTable_length]; exact hpIdx), Option.getD_some]

private theorem getS4_eq_getU_of_lt {s : State} {addr : Nat} (hlt : getU s addr 4 < 2 ^ 255) :
    getS s addr 4 = (getU s addr 4 : Int) := by
  unfold getS; dsimp only; rw [show 64 * 4 - 1 = 255 by decide, ite_eq_left hlt]

private theorem getU_two_eq_rdW_sum (s : State) (addr : Nat) :
    getU s addr 2 = (rdW s addr).toNat + (rdW s (addr + 8)).toNat * 2 ^ 64 := by
  rw [getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one,
      Nat.pow_zero, Nat.mul_one, show 64 * 1 = 64 by decide]

private theorem step3IsShort_eq_pure {k m sb pv Tsq : Nat}
    {B_init : Fin k → Fin k → Int} {st_f : LLLPureState k} {sf : State}
    (hmk : m ≤ k) (hp_lt : pv < 2 ^ 144)
    (hp_sf : getU sf (sb + Submission.Tower.OFF_P_LIMBS) 4 = pv)
    (hT_sf : getU sf (sb + Submission.Tower.OFF_T_SQ) 2 = Tsq)
    (hpsi_lt : ∀ r < m, getU sf (psiEntryAddr sb r) 4 < pv)
    (hmatch : LLLMatchesPure sb m 1 B_init m st_f sf) :
    step3IsShort sf sb k m = step3IsShortPure k m pv Tsq st_f.PSI st_f.B := by
  funext w
  unfold step3IsShort step3IsShortPure
  refine decide_eq_decide.mpr (exists_congr fun v => ?_)
  have hpsi_eq : ∀ j : Fin m, getS sf (sb + Submission.Tower.OFF_PSI_ARR + 32 * j.val) 4 = (st_f.PSI j.val : Int) := fun j => by
    have hlt : getU sf (sb + Submission.Tower.OFF_PSI_ARR + 32 * j.val) 4 < 2 ^ 255 :=
      lt_trans (hpsi_lt j.val j.isLt) (lt_trans hp_lt (by decide))
    rw [getS4_eq_getU_of_lt hlt]
    exact congrArg Int.ofNat (hmatch.2.1 (by decide) j.val j.isLt)
  have hB_eq : ∀ (j : Fin m) (i : Fin k),
      getS sf (sb + Submission.Tower.OFF_PB0 + 32 * i.val + j.val * (32 * k)) 4 =
        st_f.B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ i := fun j i => by
    have haddr : sb + Submission.Tower.OFF_PB0 + 32 * i.val + j.val * (32 * k) =
        bEntryAddr sb k j.val i.val := by
      unfold bEntryAddr Submission.Tower.OFF_PB0 Submission.Step0.OFF_PB0; ring
    rw [haddr]
    have h := congrFun (congrFun hmatch.1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩) i
    dsimp only [stateToMat] at h; rw [ite_eq_left j.isLt] at h; exact h
  have hT_eq : (rdW sf (sb + Submission.Tower.OFF_T_SQ)).toNat +
      (rdW sf (sb + Submission.Tower.OFF_T_SQ + 8)).toNat * 2 ^ 64 = Tsq := by
    rw [← getU_two_eq_rdW_sum, hT_sf]
  unfold Step3VerifiedVec Step3VerifiedVecPure
  constructor <;> rintro ⟨hw, hdvd, hmul, hv, hnorm⟩ <;> refine ⟨hw, ?_, ?_, hv, ?_⟩
  · rw [hp_sf] at hdvd
    simpa only [hpsi_eq] using hdvd
  · intro i; have hi := hmul i; rw [hp_sf] at hi
    rw [hi]; refine Finset.sum_congr rfl fun j _ => by
      rw [dite_eq_left (Nat.lt_of_lt_of_le j.isLt hmk), hB_eq j i]
  · rwa [hT_eq] at hnorm
  · rw [hp_sf]; simpa only [hpsi_eq] using hdvd
  · intro i; rw [hp_sf, hmul i]
    refine Finset.sum_congr rfl fun j _ => by
      rw [dite_eq_left (Nat.lt_of_lt_of_le j.isLt hmk), hB_eq j i]
  · rwa [hT_eq]

/-- If `fullStep1Outcome` returns `.ready`, the input `psi` has length `m` and entries `< p`. -/
theorem fullStep1Outcome_ready_psi_ok {k m detSqFp32 pIdx s0Fp32 dShift : Nat} {isHeavy : Bool}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {psi : List Nat}
    {M_b : Fin m → Fin m → Int} {D_b : Fin m → Nat}
    {M_k : Nat → Nat → Int} {P_k : Nat → KleinCoordParam} {isShort : (Fin m → Int) → Bool}
    (h : fullStep1Outcome B_act D_s0 detSqFp32 m isHeavy pIdx s0Fp32 psi =
      .ready M_b D_b dShift M_k P_k isShort) :
    psi.length = m ∧ ∀ x ∈ psi, x < (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val := by
  by_contra hneg
  unfold fullStep1Outcome at h; dsimp only at h
  rw [dite_eq_right (fun hc => hneg hc.1)] at h
  cases h

/-- Helper evaluating `fullStep1Outcome` when `lllPureRun` reaches `.done isEarly st_f`. -/
theorem fullStep1Outcome_of_run {k m detSqFp32 pIdx s0Fp32 n : Nat} {isHeavy isEarly : Bool}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {psi : List Nat} {st_f : LLLPureState k}
    (hpsiLen : psi.length = m)
    (hpsiLt : ∀ x ∈ psi, x < (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val)
    (hrun : let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      let sp := Nat.log2 e.val - 3
      let B_init := fullStep1BInit B_act m e.val psi
      let psi_init : Nat → Nat := fun r => if r = m - 1 then 1 else 0
      lllPureRun 0 m (2 * sp) 1 e.val n (.running 0 (lllPureInit B_init psi_init)) = .done isEarly st_f) :
    let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
    let sp := Nat.log2 e.val - 3
    let pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
    let sTopSq := computeSTopSqModel pFp32 s0Fp32 detSqFp32
    let thresh := ((e.val * e.val * (detSqFp32 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)
    let Tsq := certifiedTSq m 384 D_s0
    fullStep1Outcome B_act D_s0 detSqFp32 m isHeavy pIdx s0Fp32 psi =
      if isEarly then .abort
      else if st_f.PSI 0 = 0 ∧
          (∑ c ∈ Finset.range k,
            (((if hk : 0 < k then if hc : c < k then st_f.B ⟨0, hk⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int)) *
             ((if hk : 0 < k then if hc : c < k then st_f.B ⟨0, hk⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int))).toNat) ≤ Tsq then
        .hit
      else if (st_f.D 0).toNat ≤ thresh then
        .abort
      else
        let Dfn : Nat → Nat := fun j => (st_f.D j).toNat
        let dShift := dBabaiShift sTopSq Dfn m
        let M_b : Fin m → Fin m → Int := fun j r =>
          if r < j then (st_f.MU j.val r.val + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0
        let D_b : Fin m → Nat := fun j => Dfn j.val / 2 ^ dShift
        let M_k : Nat → Nat → Int := fun i j => (-(st_f.MU i j) + (2 : Int) ^ 257) / (2 : Int) ^ 258
        let P_k : Nat → KleinCoordParam := fun j => step1KleinParam (Dfn j) sTopSq
        .ready M_b D_b dShift M_k P_k (step3IsShortPure k m e.val Tsq st_f.PSI st_f.B) := by
  intro e sp pFp32 sTopSq thresh Tsq
  unfold fullStep1Outcome; dsimp only
  have hex : (psi.length = m ∧ ∀ x ∈ psi, x < e.val) ∧
      ∃ n' isEarly' st_f',
        lllPureRun 0 m (2 * sp) 1 e.val n' (.running 0 (lllPureInit (fullStep1BInit B_act m e.val psi) (fun r => if r = m - 1 then 1 else 0))) =
          .done isEarly' st_f' := ⟨⟨hpsiLen, hpsiLt⟩, n, isEarly, st_f, hrun⟩
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex.2))
  have ⟨heq1, heq2⟩ := lllPureRun_done_unique hspec hrun
  revert heq1 heq2
  generalize Classical.choose (Classical.choose_spec (Classical.choose_spec hex.2)) = st_f'
  generalize Classical.choose (Classical.choose_spec hex.2) = isEarly'
  intro h1 h2; subst h1; subst h2; rfl

/-- Congruence of `dBabaiShift` on any two `D` functions agreeing on `0 .. m - 1`. -/
theorem dBabaiShift_congr {sTopSq m : Nat} {D1 D2 : Nat → Nat}
    (h : ∀ j < m, D1 j = D2 j) :
    dBabaiShift sTopSq D1 m = dBabaiShift sTopSq D2 m := by
  have hmax : ∀ t, (∀ j < t, D1 j = D2 j) →
      dBabaiMaxBit sTopSq D1 t = dBabaiMaxBit sTopSq D2 t := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht; simp only [dBabaiMaxBit, ih (fun j hj => ht j (by omega)), ht t (by omega)]
  unfold dBabaiShift; rw [hmax m h]

/-- Exact contract-matching `Step1Trial` specification for `TrialLoopModel.Step0Step1Contract.step1_spec`! -/
theorem fullStep1_trial_contract_spec {p k m pIdx s0Fp32 detSqFp32 ret : Nat} {isHeavy : Bool}
    {psi : List Nat} {basis : Basis k} {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ} {s : State}
    (hk : 0 < k) (hkp : k ≤ p) (hp65 : p ≤ 65)
    (hpIdx : pIdx < 144) (hpMode : isHeavy = false → pIdx < 18) (hm40 : 40 ≤ m) (hmk : m ≤ k)
    (H : Step0HandoffData p k m detSqFp32 fullImage basis B_act D_s0 η_s0 s)
    (hs0Lo : 2 ^ 32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hP_mem : getU s ((dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
      Submission.Tower.OFF_P_LIMBS) 4 = (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val)
    (hSp_mem : rdW s ((dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
      Submission.Tower.OFF_S_P_SHIFT) =
      BitVec.ofNat 64 (Nat.log2 (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val - 3))
    (hSTopLo : let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      let sp := Nat.log2 e.val - 3
      let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
      rdW s ((dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
        Submission.Tower.OFF_S_TOP_SQ) = BitVec.ofNat 64 (sTopSq % 2 ^ 64))
    (hSTopHi : let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      let sp := Nat.log2 e.val - 3
      let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
      rdW s ((dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
        Submission.Tower.OFF_S_TOP_SQ + 8) = BitVec.ofNat 64 (sTopSq / 2 ^ 64))
    (hPB0_pref : let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      let sb := (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
      ∀ r c, r < m - 1 → c < k → getU s (sb + Submission.Tower.OFF_PB0 + 32 * (r * k + c)) 4 =
        (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (r * k + c)) 4 * e.val) % 2 ^ 256)
    (hPB0_last : let sb := (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
      ∀ c, c < k → getU s (sb + Submission.Tower.OFF_PB0 + 32 * ((m - 1) * k + c)) 4 =
        (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * ((m - 1) * k + c)) 4 +
         ∑ j ∈ Finset.range (m - 1),
           getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j * k + c)) 4 * psi.getD j 0) % 2 ^ 256)
    (hpsiLen : psi.length = m)
    (hpsiLt : let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      ∀ j (hj : j < m), psi[j]'(by omega) < e.val)
    (hpsiBasis : let sb := (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
      ∀ j, j < m → getU s (sb + Submission.Tower.OFF_PSI_ARR + 32 * j) 4 = if j = m - 1 then 1 else 0)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt fullTrialBases.step1Trial) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 k)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).output.1)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1) :
    let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let outPtr := regs.output.1
    let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
    let sp := Nat.log2 e.val - 3
    let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
    ∃ sf : State,
      GuardedRunsLe regs fullImage s sf STEP1_MAX_CYC STEP1_MAX_CYC ∧
      sf.pc = pcAt ret ∧
      MemExcept s sf (Step1Written sb outPtr k) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      match fullStep1Outcome B_act D_s0 detSqFp32 m isHeavy pIdx s0Fp32 psi with
      | .hit =>
        sf.getReg .x10 = 2#64 ∧ HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec sf outPtr k)
      | .abort =>
        sf.getReg .x10 = 1#64
      | .ready M_b D_b dShift M_k P_k isShort =>
        sf.getReg .x10 = 0#64 ∧
        dShift < 2 ^ 20 ∧
        (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41 ∧
        rdW sf (sb + Submission.Tower.OFF_D_BABAI_SHIFT) = BitVec.ofNat 64 dShift ∧
        (∀ j : Fin m, rdW sf (sb + Submission.Tower.OFF_D_BABAI + 8 * j.val) = BitVec.ofNat 64 (D_b j) ∧ 0 < D_b j ∧ D_b j < 2 ^ 42) ∧
        (∀ r j : Fin m, r < j →
          (rdW sf (sb + Submission.Tower.OFF_MU_BABAI + 8 * (j.val * m + r.val))).toInt = M_b j r ∧
          -(2 ^ 63 : Int) ≤ M_b j r ∧ M_b j r < 2 ^ 63) ∧
        (∀ l, l ≤ 13 → KleinNDMemValid regs fullImage sf sb (sb + wCurOff l) m M_k P_k) ∧
        (∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
          let d := towerLevelDesc m isHeavy l
          let csSq := levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift
          wordsPerVec (initParams M_b D_b csSq).B ≤ towerSlotWords isHeavy) ∧
        step3IsShort sf sb k m = isShort ∧
        (∀ wOut v, Step3VerifiedVec sf sb k m wOut v →
          HermiteShortVector GAMMA_NUM GAMMA_DEN basis (fun i => (v i).toInt)) := by
  intro regs sb outPtr e sp sTopSq
  have he_eq : e = prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx) :=
    prothPrimeTable_getD_eq_getElem hpIdx
  have hp_lt144 : e.val < 2 ^ 144 := by
    have hall : (List.range 144).all (fun i => decide ((prothPrimeTable.getD i ⟨1, 6, 3⟩).val < 2 ^ 144)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall pIdx (List.mem_range.mpr hpIdx))
  obtain ⟨sf, rsf, hpcf, hmemf, hcsf, hres⟩ :=
    fullStep1_trial_det_spec fullImage_byteSize_lt hk hkp hp65 hpIdx hpMode hm40 hmk H hs0Lo hs0Hi
      (he_eq ▸ hP_mem) (he_eq ▸ hSp_mem) (he_eq ▸ hSTopLo) (he_eq ▸ hSTopHi)
      (he_eq ▸ hPB0_pref) hPB0_last hpsiLen (he_eq ▸ hpsiLt) hpsiBasis hret hpc hra hx10 hx11 hx12 hx13
  refine ⟨sf, rsf, hpcf, hmemf, hcsf, ?_⟩
  have hB0_match : ∀ {st_f : LLLPureState k}, LLLMatchesPure sb m 1 (fullStep1BInit B_act m e.val psi) m st_f sf →
      (∑ c ∈ Finset.range k,
        (((if hk' : 0 < k then if hc : c < k then st_f.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int)) *
         ((if hk' : 0 < k then if hc : c < k then st_f.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int))).toNat) =
      (∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (e.val : Int)) *
        (getS sf (bEntryAddr sb k 0 c) 4 / (e.val : Int))).toNat) := fun {st_f} hmp =>
    Finset.sum_congr rfl fun c hc => by
      have hck := Finset.mem_range.mp hc
      rw [dite_eq_left hk, dite_eq_left hck]
      have h0 := congrFun (congrFun hmp.1 ⟨0, hk⟩) ⟨c, hck⟩
      dsimp only [stateToMat] at h0; rw [ite_eq_left (by omega : 0 < m)] at h0; rw [h0]
  have hpsiLtMem : ∀ x ∈ psi, x < e.val := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact hpsiLt j (hpsiLen ▸ hj)
  rcases hres with ⟨hx10_2, hshort2, hpsi0_2, hsq2, n2, st2, hrun2, hmp2⟩ |
      ⟨hx10_1, hAb⟩ |
      ⟨hx10_0, hdsh_lt, hcs_lt, hsh_w, hDb_w, hMb_w, hKl_w, hSl_w, hVer_w, hReady⟩
  · -- Outcome 2: `.hit`
    rw [← he_eq] at hrun2 hmp2 hsq2
    rw [fullStep1Outcome_of_run hpsiLen hpsiLtMem hrun2]
    have hpsi_eq : st2.PSI 0 = 0 := (hmp2.2.1 (by decide) 0 (by omega)).symm.trans hpsi0_2
    have hcond : st2.PSI 0 = 0 ∧
        (∑ c ∈ Finset.range k,
          (((if hk' : 0 < k then if hc : c < k then st2.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int)) *
           ((if hk' : 0 < k then if hc : c < k then st2.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int))).toNat) ≤
          certifiedTSq m 384 D_s0 := ⟨hpsi_eq, by rw [hB0_match hmp2]; exact hsq2⟩
    rw [ite_eq_right (by decide : ¬(false = true)), ite_eq_left hcond]
    exact ⟨hx10_2, hshort2⟩
  · -- Outcome 1: `.abort`
    rw [← he_eq] at hAb
    rcases hAb with ⟨_, _, _, _, _, n1, st1, hrun1, _⟩ |
        ⟨_, _, _, _, hD0_nat, _, hD0_le, hnohit1, n1, st1, hrun1, hmp1⟩
    · rw [fullStep1Outcome_of_run hpsiLen hpsiLtMem hrun1, ite_eq_left rfl]; exact hx10_1
    · rw [fullStep1Outcome_of_run hpsiLen hpsiLtMem hrun1, ite_eq_right (by decide : ¬(false = true))]
      have hnot_hit : ¬(st1.PSI 0 = 0 ∧
          (∑ c ∈ Finset.range k,
            (((if hk' : 0 < k then if hc : c < k then st1.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int)) *
             ((if hk' : 0 < k then if hc : c < k then st1.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int))).toNat) ≤
            certifiedTSq m 384 D_s0) := by
        rintro ⟨hpz, hle⟩
        rw [hB0_match hmp1] at hle
        have hpz' : getU sf (psiEntryAddr sb 0) 4 = 0 := (hmp1.2.1 (by decide) 0 (by omega)).trans hpz
        rcases hnohit1 with hnz | hgt
        · exact hnz hpz'
        · exact Nat.not_le_of_gt hgt hle
      have hD0_eq : (st1.D 0).toNat = getU sf (dEntryAddr sb 0) 14 := by
        rw [hD0_nat, ← hmp1.2.2.2 0 (by omega)]
      rw [ite_eq_right hnot_hit, ite_eq_left (hD0_eq.symm ▸ hD0_le)]
      exact hx10_1
  · -- Outcome 0: `.ready`
    rw [← he_eq] at hdsh_lt hcs_lt hsh_w hDb_w hKl_w hSl_w hReady
    obtain ⟨_, _, _, hpsiInv, hpass0, _, hD_eq, _, _, _, _, hp_sf, hT_sf, hnohit0, n0, st0', hrun0, hmp0⟩ := hReady
    rw [fullStep1Outcome_of_run hpsiLen hpsiLtMem hrun0, ite_eq_right (by decide : ¬(false = true))]
    have hnot_hit : ¬(st0'.PSI 0 = 0 ∧
        (∑ c ∈ Finset.range k,
          (((if hk' : 0 < k then if hc : c < k then st0'.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int)) *
           ((if hk' : 0 < k then if hc : c < k then st0'.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int))).toNat) ≤
          certifiedTSq m 384 D_s0) := by
      rintro ⟨hpz, hle⟩
      rw [hB0_match hmp0] at hle
      have hpz' : getU sf (psiEntryAddr sb 0) 4 = 0 := (hmp0.2.1 (by decide) 0 (by omega)).trans hpz
      rcases hnohit0 with hnz | hgt
      · exact hnz hpz'
      · exact Nat.not_le_of_gt hgt hle
    have hDfn_eq : ∀ j < m, (st0'.D j).toNat = getU sf (dEntryAddr sb j) 14 := fun j hj => by
      have hD0 := (hD_eq j hj).1; dsimp only at hD0
      rw [hD0, ← hmp0.2.2.2 j hj]
    have hnot_ab : ¬((st0'.D 0).toNat ≤ ((e.val * e.val * (detSqFp32 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)) := by
      rw [hDfn_eq 0 (by omega)]; exact Nat.not_le_of_gt hpass0
    rw [ite_eq_right hnot_hit, ite_eq_right hnot_ab]
    have hdsh_eq : dBabaiShift sTopSq (fun j => (st0'.D j).toNat) m =
        dBabaiShift sTopSq (fun j => getU sf (dEntryAddr sb j) 14) m :=
      dBabaiShift_congr hDfn_eq
    have hMb_eq : (fun j r : Fin m => if r < j then (st0'.MU j.val r.val + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0) =
        (fun j r : Fin m => if r < j then (getS sf (muTriAddr sb j.val r.val) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0) := by
      funext j r; split_ifs with hrj
      · rw [← hmp0.2.2.1 j.val j.isLt r.val hrj]
      · rfl
    have hDb_eq : (fun j : Fin m => (st0'.D j.val).toNat / 2 ^ dBabaiShift sTopSq (fun j => (st0'.D j).toNat) m) =
        (fun j : Fin m => getU sf (dEntryAddr sb j.val) 14 / 2 ^ dBabaiShift sTopSq (fun j => getU sf (dEntryAddr sb j) 14) m) := by
      funext j; rw [hdsh_eq, hDfn_eq j.val j.isLt]
    have hKl_eq : ∀ l ≤ 13, KleinNDMemValid regs fullImage sf sb (sb + wCurOff l) m
        (fun i j => (-(st0'.MU i j) + (2 : Int) ^ 257) / (2 : Int) ^ 258)
        (fun j => step1KleinParam (st0'.D j).toNat sTopSq) := fun l hl => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hKl_w l hl
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun j i hji him => ?_, fun j hjm => ?_⟩
      · have h := h9 j i hji him
        dsimp only at h ⊢; rw [hmp0.2.2.1 i him j hji] at h; exact h
      · have h := h10 j hjm
        dsimp only at h ⊢; rw [← hDfn_eq j hjm] at h; exact h
    have hpsi_lt_sf : ∀ r < m, getU sf (psiEntryAddr sb r) 4 < e.val := fun r hr => by
      obtain ⟨_, _, _, _, hUp⟩ := hpsiInv; exact (hUp r hr).1
    refine ⟨hx10_0,
      by rw [hdsh_eq]; exact hdsh_lt,
      by rw [hdsh_eq]; exact hcs_lt,
      by rw [hdsh_eq]; exact hsh_w,
      fun j => by rw [hDb_eq]; exact hDb_w j,
      fun r j hrj => by rw [hMb_eq]; exact hMb_w r j hrj,
      hKl_eq,
      fun l hl1 hlL => by rw [hDb_eq, hdsh_eq, hMb_eq]; exact hSl_w l hl1 hlL,
      step3IsShort_eq_pure hmk hp_lt144 hp_sf hT_sf hpsi_lt_sf hmp0,
      hVer_w⟩

-- =====================================================================
-- Section 2: Synthetic Step-1 Input State (`synthStep1State`)
-- =====================================================================

/-- `w`-th 64-bit limb of `val : Nat`. -/
def limb64 (val w : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((val / 2 ^ (64 * w)) % 2 ^ 64)

theorem getU_of_limb64 {s : State} {ptr L val : Nat}
    (hlt : val < 2 ^ (64 * L))
    (hw : ∀ w < L, rdW s (ptr + 8 * w) = limb64 val w) :
    getU s ptr L = val := by
  induction L generalizing val with
  | zero =>
    rw [getU_zero]; rw [Nat.mul_zero, pow_zero] at hlt; omega
  | succ L ih =>
    rw [getU_succ, hw L (by omega)]
    have hmod_lt : (val / 2 ^ (64 * L)) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
    have hdiv_lt : val / 2 ^ (64 * L) < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      rw [show 64 * (L + 1) = 64 + 64 * L by omega, Nat.pow_add] at hlt; exact hlt
    have htop : (limb64 val L).toNat = val / 2 ^ (64 * L) := by
      unfold limb64; rw [bv64_toNat_eq hmod_lt, Nat.mod_eq_of_lt hdiv_lt]
    have hlo : getU s ptr L = val % 2 ^ (64 * L) :=
      ih (Nat.mod_lt _ (Nat.two_pow_pos _)) fun w hwL => by
        rw [hw w (by omega)]; unfold limb64; congr 1
        have hpow : 2 ^ (64 * L) = 2 ^ (64 * w) * 2 ^ (64 * (L - w)) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpos : 0 < 2 ^ (64 * w) := Nat.two_pow_pos _
        have hsub : 64 * (L - w) = 64 + 64 * (L - w - 1) := by omega
        have hdiv : (val % (2 ^ (64 * w) * 2 ^ (64 * (L - w)))) / 2 ^ (64 * w) =
            (val / 2 ^ (64 * w)) % 2 ^ (64 * (L - w)) := by
          rw [Nat.mod_mul_right_div_self]
        rw [hpow, hdiv, hsub, Nat.pow_add, Nat.mod_mul_right_mod]
    rw [hlo, htop, Nat.mul_comm (val / 2 ^ (64 * L)), Nat.mod_add_div]

theorem getS4_of_mod256 {s : State} {ptr : Nat} {z : Int}
    (hlo : -(2 ^ 255 : Int) ≤ z) (hhi : z < (2 ^ 255 : Int))
    (hu : getU s ptr 4 = (z % (2 ^ 256 : Int)).toNat) :
    getS s ptr 4 = z := by
  unfold getS; dsimp only; rw [show 64 * 4 - 1 = 255 by decide, show 64 * 4 = 256 by decide, hu]
  have hnn : 0 ≤ z % (2 ^ 256 : Int) := Int.emod_nonneg z (by decide)
  have hlt256 : z % (2 ^ 256 : Int) < 2 ^ 256 := Int.emod_lt_of_pos z (by decide)
  by_cases hz0 : 0 ≤ z
  · have hmod : z % (2 ^ 256 : Int) = z := Int.emod_eq_of_lt hz0 (by omega)
    rw [hmod, ite_eq_left (by omega)]
    exact Int.toNat_of_nonneg hz0
  · have hmod : z % (2 ^ 256 : Int) = z + 2 ^ 256 := by
      have h1 : (z + 2 ^ 256) % (2 ^ 256 : Int) = z % (2 ^ 256 : Int) := Int.add_emod_right z _
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod, ite_eq_right (by omega)]
    have : ((z + 2 ^ 256).toNat : Int) = z + 2 ^ 256 := Int.toNat_of_nonneg (by omega)
    omega

/-- Memory lookup function for `synthStep1State`, parameterized by plain `Nat`s (no `fullImage`). -/
def synthStep1Mem (sb k m detSqFp32 pIdx s0Fp32 : Nat)
    (B_act : Fin k → Fin k → Int) (D_s0 : Nat → Nat) (psi : List Nat) (a : Nat) : BitVec 64 :=
  let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
  let sp := Nat.log2 e.val - 3
  let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
  let Tsq := certifiedTSq m 384 D_s0
  let origU : Nat → Nat → Nat := fun r c =>
    if hr : r < k then if hc : c < k then (B_act ⟨r, hr⟩ ⟨c, hc⟩ % (2 ^ 256 : Int)).toNat else 0 else 0
  if a < sb then 0#64
  else
    let off := a - sb
    if off < 16 then
      limb64 detSqFp32 (off / 8)
    else if Submission.Tower.OFF_PB0 ≤ off ∧ off < Submission.Tower.OFF_PB0 + 32 * (m * k) then
      let idx := (off - Submission.Tower.OFF_PB0) / 32
      let r := idx / k
      let c := idx % k
      let w := ((off - Submission.Tower.OFF_PB0) % 32) / 8
      let val :=
        if r < m - 1 then (origU r c * e.val) % 2 ^ 256
        else (origU (m - 1) c + ∑ j ∈ Finset.range (m - 1), origU j c * psi.getD j 0) % 2 ^ 256
      limb64 val w
    else if Submission.Tower.OFF_B_ORIG ≤ off ∧ off < Submission.Tower.OFF_B_ORIG + 32 * (m * k) then
      let idx := (off - Submission.Tower.OFF_B_ORIG) / 32
      let r := idx / k
      let c := idx % k
      let w := ((off - Submission.Tower.OFF_B_ORIG) % 32) / 8
      limb64 (origU r c) w
    else if Submission.Tower.OFF_P_LIMBS ≤ off ∧ off < Submission.Tower.OFF_P_LIMBS + 32 then
      limb64 e.val ((off - Submission.Tower.OFF_P_LIMBS) / 8)
    else if Submission.Tower.OFF_PSI_ARR ≤ off ∧ off < Submission.Tower.OFF_PSI_ARR + 32 * m then
      let j := (off - Submission.Tower.OFF_PSI_ARR) / 32
      let w := ((off - Submission.Tower.OFF_PSI_ARR) % 32) / 8
      limb64 (if j = m - 1 then 1 else 0) w
    else if Submission.Tower.OFF_T_SQ ≤ off ∧ off < Submission.Tower.OFF_T_SQ + 16 then
      limb64 Tsq ((off - Submission.Tower.OFF_T_SQ) / 8)
    else if off = Submission.Tower.OFF_S_P_SHIFT then
      BitVec.ofNat 64 sp
    else if off = Submission.Tower.OFF_S_TOP_SQ then
      BitVec.ofNat 64 (sTopSq % 2 ^ 64)
    else if off = Submission.Tower.OFF_S_TOP_SQ + 8 then
      BitVec.ofNat 64 (sTopSq / 2 ^ 64)
    else 0#64

/-- Pure synthetic RV64IM input `State` populated from `Step0MathData` and trial parameters. -/
def synthStep1State (sb outPtr k m detSqFp32 pIdx s0Fp32 : Nat)
    (B_act : Fin k → Fin k → Int) (D_s0 : Nat → Nat) (psi : List Nat) (pcVal : Word) : State :=
  { regs := fun r => match r with
      | .x1  => pcAt 0
      | .x10 => BitVec.ofNat 64 k
      | .x11 => BitVec.ofNat 64 m
      | .x12 => BitVec.ofNat 64 outPtr
      | .x13 => BitVec.ofNat 64 sb
      | _    => 0#64
    mem := fun a => synthStep1Mem sb k m detSqFp32 pIdx s0Fp32 B_act D_s0 psi a.toNat
    pc := pcVal }

private theorem synthStep1_rdW {sb outPtr k m detSqFp32 pIdx s0Fp32 off : Nat}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {psi : List Nat} {pcVal : Word}
    (hlt : sb + off < 2 ^ 64) :
    rdW (synthStep1State sb outPtr k m detSqFp32 pIdx s0Fp32 B_act D_s0 psi pcVal) (sb + off) =
      synthStep1Mem sb k m detSqFp32 pIdx s0Fp32 B_act D_s0 psi (sb + off) := by
  unfold rdW MachineState.getMem synthStep1State; dsimp only
  rw [bv64_toNat_eq hlt]

private theorem synthStep1_mem_props {sb outPtr k m detSqFp32 pIdx s0Fp32 : Nat}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {psi : List Nat} {pcVal : Word}
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hm40 : 40 ≤ m) (hmk : m ≤ k)
    (hsb_lt : sb + REGION_AB_BYTES < 2 ^ 63)
    (hdet_hi : detSqFp32 < 2 ^ 105)
    (hT_lt : certifiedTSq m 384 D_s0 < 2 ^ 120)
    (hp_lt144 : (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val < 2 ^ 144)
    (hB_row : ∀ r (hr : r < m), rowSqQ B_act r (by omega) ≤ (2 : ℚ) ^ 83) :
    let s := synthStep1State sb outPtr k m detSqFp32 pIdx s0Fp32 B_act D_s0 psi pcVal
    let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
    let sp := Nat.log2 e.val - 3
    let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
    let Tsq := certifiedTSq m 384 D_s0
    getU s sb 2 = detSqFp32 ∧
    (∀ j (hj : j < m) c (hc : c < k),
      getS s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j * k + c)) 4 = B_act ⟨j, by omega⟩ ⟨c, hc⟩) ∧
    getU s (sb + Submission.Tower.OFF_T_SQ) 2 = Tsq ∧
    getU s (sb + Submission.Tower.OFF_P_LIMBS) 4 = e.val ∧
    rdW s (sb + Submission.Tower.OFF_S_P_SHIFT) = BitVec.ofNat 64 sp ∧
    rdW s (sb + Submission.Tower.OFF_S_TOP_SQ) = BitVec.ofNat 64 (sTopSq % 2 ^ 64) ∧
    rdW s (sb + Submission.Tower.OFF_S_TOP_SQ + 8) = BitVec.ofNat 64 (sTopSq / 2 ^ 64) ∧
    (∀ r c, r < m - 1 → c < k →
      getU s (sb + Submission.Tower.OFF_PB0 + 32 * (r * k + c)) 4 =
        (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (r * k + c)) 4 * e.val) % 2 ^ 256) ∧
    (∀ c, c < k →
      getU s (sb + Submission.Tower.OFF_PB0 + 32 * ((m - 1) * k + c)) 4 =
        (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * ((m - 1) * k + c)) 4 +
         ∑ j ∈ Finset.range (m - 1),
           getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j * k + c)) 4 * psi.getD j 0) % 2 ^ 256) ∧
    (∀ j, j < m → getU s (sb + Submission.Tower.OFF_PSI_ARR + 32 * j) 4 = if j = m - 1 then 1 else 0) := by
  intro s e sp sTopSq Tsq
  have hm65 : m ≤ 65 := by omega
  have hmk_le : m * k ≤ 65 * 65 := Nat.mul_le_mul hm65 hk65
  let origU : Nat → Nat → Nat := fun r c =>
    if hr : r < k then if hc : c < k then (B_act ⟨r, hr⟩ ⟨c, hc⟩ % (2 ^ 256 : Int)).toNat else 0 else 0
  have hdet_m : getU s sb 2 = detSqFp32 := by
    refine getU_of_limb64 (lt_trans hdet_hi (by decide)) fun w hw => ?_
    rw [synthStep1_rdW (by unfold REGION_AB_BYTES at hsb_lt; omega)]
    unfold synthStep1Mem; dsimp only
    rw [ite_eq_right (by omega : ¬(sb + 8 * w < sb))]
    have hsub : sb + 8 * w - sb = 8 * w := by omega
    rw [hsub, ite_eq_left (by omega : 8 * w < 16)]; congr 1; omega
  have horig_getU : ∀ r < m, ∀ c < k,
      getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (r * k + c)) 4 = origU r c := fun r hr c hc => by
    have hrc : r * k + c < m * k := by
      have h1 : (r + 1) * k ≤ m * k := Nat.mul_le_mul_right k hr
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hu_lt : origU r c < 2 ^ (64 * 4) := by
      dsimp only [origU]; rw [dite_eq_left (by omega), dite_eq_left hc]
      have hlt := Int.emod_lt_of_pos (B_act ⟨r, by omega⟩ ⟨c, hc⟩) (by decide : (0 : Int) < 2 ^ 256)
      omega
    refine getU_of_limb64 hu_lt fun w hw => ?_
    have hadd : sb + Submission.Tower.OFF_B_ORIG + 32 * (r * k + c) + 8 * w =
        sb + (Submission.Tower.OFF_B_ORIG + 32 * (r * k + c) + 8 * w) := by omega
    rw [hadd, synthStep1_rdW (by unfold Submission.Tower.OFF_B_ORIG REGION_AB_BYTES at *; omega)]
    unfold synthStep1Mem; dsimp only
    rw [ite_eq_right (by omega)]
    set off := Submission.Tower.OFF_B_ORIG + 32 * (r * k + c) + 8 * w
    have hsub : sb + off - sb = off := by omega
    rw [hsub, ite_eq_right (by unfold off Submission.Tower.OFF_B_ORIG; omega),
        ite_eq_right (by unfold off Submission.Tower.OFF_PB0 Submission.Tower.OFF_B_ORIG; omega),
        ite_eq_left (by unfold off Submission.Tower.OFF_B_ORIG; omega)]
    have hoff_sub : off - Submission.Tower.OFF_B_ORIG = 32 * (r * k + c) + 8 * w := by unfold off; omega
    have hidx : (32 * (r * k + c) + 8 * w) / 32 = r * k + c := by omega
    have hr_eq : (r * k + c) / k = r := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
    have hc_eq : (r * k + c) % k = c := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    have hw_eq : (32 * (r * k + c) + 8 * w) % 32 / 8 = w := by omega
    rw [hoff_sub, hidx, hr_eq, hc_eq, hw_eq]
  have hB_orig : ∀ j (hj : j < m) c (hc : c < k),
      getS s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j * k + c)) 4 = B_act ⟨j, by omega⟩ ⟨c, hc⟩ := fun j hj c hc => by
    have habs : |B_act ⟨j, by omega⟩ ⟨c, hc⟩| < 2 ^ 42 := by
      have h1 : (B_act ⟨j, by omega⟩ ⟨c, hc⟩ : ℚ) ^ 2 ≤ (2 : ℚ) ^ 83 := by
        have hs := Finset.single_le_sum (f := fun c' : Fin k => (B_act ⟨j, by omega⟩ c' : ℚ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨c, hc⟩)
        rw [← rowSqQ_eq_sum] at hs; exact hs.trans (hB_row j hj)
      have hlt_sq : |(B_act ⟨j, by omega⟩ ⟨c, hc⟩ : ℚ)| ^ 2 < ((2 : ℚ) ^ 42) ^ 2 := by
        rw [sq_abs]; exact lt_of_le_of_lt h1 (by norm_num)
      exact_mod_cast (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp hlt_sq
    have ⟨hlo, hhi⟩ := abs_lt.mp habs
    have h42 : (2 : Int) ^ 42 ≤ (2 : Int) ^ 255 := by decide
    refine getS4_of_mod256 (by omega) (by omega) ?_
    rw [horig_getU j hj c hc]; dsimp only [origU]; rw [dite_eq_left (by omega), dite_eq_left hc]
  have hT_eq : getU s (sb + Submission.Tower.OFF_T_SQ) 2 = Tsq := by
    refine getU_of_limb64 (lt_trans hT_lt (by decide)) fun w hw => ?_
    have hadd : sb + Submission.Tower.OFF_T_SQ + 8 * w = sb + (Submission.Tower.OFF_T_SQ + 8 * w) := by omega
    rw [hadd, synthStep1_rdW (by unfold Submission.Tower.OFF_T_SQ REGION_AB_BYTES at *; omega)]
    unfold synthStep1Mem; dsimp only; rw [ite_eq_right (by omega)]
    have hsub : sb + (Submission.Tower.OFF_T_SQ + 8 * w) - sb = Submission.Tower.OFF_T_SQ + 8 * w := by omega
    rw [hsub,
        ite_eq_right (by unfold Submission.Tower.OFF_T_SQ; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_T_SQ Submission.Tower.OFF_PB0; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_T_SQ Submission.Tower.OFF_B_ORIG; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_T_SQ Submission.Tower.OFF_P_LIMBS; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_T_SQ Submission.Tower.OFF_PSI_ARR; omega),
        ite_eq_left (by unfold Submission.Tower.OFF_T_SQ; omega)]
    congr 1; omega
  have hP_mem : getU s (sb + Submission.Tower.OFF_P_LIMBS) 4 = e.val := by
    refine getU_of_limb64 (lt_trans hp_lt144 (by decide)) fun w hw => ?_
    have hadd : sb + Submission.Tower.OFF_P_LIMBS + 8 * w = sb + (Submission.Tower.OFF_P_LIMBS + 8 * w) := by omega
    rw [hadd, synthStep1_rdW (by unfold Submission.Tower.OFF_P_LIMBS REGION_AB_BYTES at *; omega)]
    unfold synthStep1Mem; dsimp only; rw [ite_eq_right (by omega)]
    have hsub : sb + (Submission.Tower.OFF_P_LIMBS + 8 * w) - sb = Submission.Tower.OFF_P_LIMBS + 8 * w := by omega
    rw [hsub,
        ite_eq_right (by unfold Submission.Tower.OFF_P_LIMBS; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_P_LIMBS Submission.Tower.OFF_PB0; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_P_LIMBS Submission.Tower.OFF_B_ORIG; omega),
        ite_eq_left (by unfold Submission.Tower.OFF_P_LIMBS; omega)]
    congr 1; omega
  have hSp_mem : rdW s (sb + Submission.Tower.OFF_S_P_SHIFT) = BitVec.ofNat 64 sp := by
    rw [synthStep1_rdW (by unfold Submission.Tower.OFF_S_P_SHIFT REGION_AB_BYTES at *; omega)]
    unfold synthStep1Mem; dsimp only; rw [ite_eq_right (by omega)]
    have hsub : sb + Submission.Tower.OFF_S_P_SHIFT - sb = Submission.Tower.OFF_S_P_SHIFT := by omega
    rw [hsub,
        ite_eq_right (by unfold Submission.Tower.OFF_S_P_SHIFT; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_P_SHIFT Submission.Tower.OFF_PB0; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_P_SHIFT Submission.Tower.OFF_B_ORIG; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_P_SHIFT Submission.Tower.OFF_P_LIMBS; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_P_SHIFT Submission.Tower.OFF_PSI_ARR; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_P_SHIFT Submission.Tower.OFF_T_SQ; omega),
        ite_eq_left rfl]
  have hSTopLo : rdW s (sb + Submission.Tower.OFF_S_TOP_SQ) = BitVec.ofNat 64 (sTopSq % 2 ^ 64) := by
    rw [synthStep1_rdW (by unfold Submission.Tower.OFF_S_TOP_SQ REGION_AB_BYTES at *; omega)]
    unfold synthStep1Mem; dsimp only; rw [ite_eq_right (by omega)]
    have hsub : sb + Submission.Tower.OFF_S_TOP_SQ - sb = Submission.Tower.OFF_S_TOP_SQ := by omega
    rw [hsub,
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_PB0; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_B_ORIG; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_P_LIMBS; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_PSI_ARR; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_T_SQ; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_S_P_SHIFT; omega),
        ite_eq_left rfl]
  have hSTopHi : rdW s (sb + Submission.Tower.OFF_S_TOP_SQ + 8) = BitVec.ofNat 64 (sTopSq / 2 ^ 64) := by
    have hadd : sb + Submission.Tower.OFF_S_TOP_SQ + 8 = sb + (Submission.Tower.OFF_S_TOP_SQ + 8) := by omega
    rw [hadd, synthStep1_rdW (by unfold Submission.Tower.OFF_S_TOP_SQ REGION_AB_BYTES at *; omega)]
    unfold synthStep1Mem; dsimp only; rw [ite_eq_right (by omega)]
    have hsub : sb + (Submission.Tower.OFF_S_TOP_SQ + 8) - sb = Submission.Tower.OFF_S_TOP_SQ + 8 := by omega
    rw [hsub,
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_PB0; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_B_ORIG; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_P_LIMBS; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_PSI_ARR; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_T_SQ; omega),
        ite_eq_right (by unfold Submission.Tower.OFF_S_TOP_SQ Submission.Tower.OFF_S_P_SHIFT; omega),
        ite_eq_right (by omega), ite_eq_left rfl]
  have hPB0_pref : ∀ r c, r < m - 1 → c < k →
      getU s (sb + Submission.Tower.OFF_PB0 + 32 * (r * k + c)) 4 =
        (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (r * k + c)) 4 * e.val) % 2 ^ 256 := fun r c hr hc => by
    rw [horig_getU r (by omega) c hc]
    have hrc : r * k + c < m * k := by
      have h1 : (r + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    refine getU_of_limb64 (Nat.mod_lt _ (Nat.two_pow_pos 256)) fun w hw => ?_
    have hadd : sb + Submission.Tower.OFF_PB0 + 32 * (r * k + c) + 8 * w =
        sb + (Submission.Tower.OFF_PB0 + 32 * (r * k + c) + 8 * w) := by omega
    rw [hadd, synthStep1_rdW (by unfold Submission.Tower.OFF_PB0 REGION_AB_BYTES at *; omega)]
    unfold synthStep1Mem; dsimp only; rw [ite_eq_right (by omega)]
    set off := Submission.Tower.OFF_PB0 + 32 * (r * k + c) + 8 * w
    have hsub : sb + off - sb = off := by omega
    rw [hsub, ite_eq_right (by unfold off Submission.Tower.OFF_PB0; omega),
        ite_eq_left (by unfold off Submission.Tower.OFF_PB0; omega)]
    have hoff_sub : off - Submission.Tower.OFF_PB0 = 32 * (r * k + c) + 8 * w := by unfold off; omega
    have hidx : (32 * (r * k + c) + 8 * w) / 32 = r * k + c := by omega
    have hr_eq : (r * k + c) / k = r := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
    have hc_eq : (r * k + c) % k = c := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    have hw_eq : (32 * (r * k + c) + 8 * w) % 32 / 8 = w := by omega
    rw [hoff_sub, hidx, hr_eq, hc_eq, hw_eq, ite_eq_left hr]
  have hPB0_last : ∀ c, c < k →
      getU s (sb + Submission.Tower.OFF_PB0 + 32 * ((m - 1) * k + c)) 4 =
        (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * ((m - 1) * k + c)) 4 +
         ∑ j ∈ Finset.range (m - 1),
           getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j * k + c)) 4 * psi.getD j 0) % 2 ^ 256 := fun c hc => by
    rw [horig_getU (m - 1) (by omega) c hc,
        Finset.sum_congr rfl fun j hj => by rw [horig_getU j (by have := Finset.mem_range.mp hj; omega) c hc]]
    have hrc : (m - 1) * k + c < m * k := by
      have h1 : (m - 1 + 1) * k = m * k := by rw [Nat.sub_add_cancel (by omega)]
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    refine getU_of_limb64 (Nat.mod_lt _ (Nat.two_pow_pos 256)) fun w hw => ?_
    have hadd : sb + Submission.Tower.OFF_PB0 + 32 * ((m - 1) * k + c) + 8 * w =
        sb + (Submission.Tower.OFF_PB0 + 32 * ((m - 1) * k + c) + 8 * w) := by omega
    rw [hadd, synthStep1_rdW (by unfold Submission.Tower.OFF_PB0 REGION_AB_BYTES at *; omega)]
    unfold synthStep1Mem; dsimp only; rw [ite_eq_right (by omega)]
    set off := Submission.Tower.OFF_PB0 + 32 * ((m - 1) * k + c) + 8 * w
    have hsub : sb + off - sb = off := by omega
    rw [hsub, ite_eq_right (by unfold off Submission.Tower.OFF_PB0; omega),
        ite_eq_left (by unfold off Submission.Tower.OFF_PB0; omega)]
    have hoff_sub : off - Submission.Tower.OFF_PB0 = 32 * ((m - 1) * k + c) + 8 * w := by unfold off; omega
    have hidx : (32 * ((m - 1) * k + c) + 8 * w) / 32 = (m - 1) * k + c := by omega
    have hr_eq : ((m - 1) * k + c) / k = m - 1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
    have hc_eq : ((m - 1) * k + c) % k = c := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    have hw_eq : (32 * ((m - 1) * k + c) + 8 * w) % 32 / 8 = w := by omega
    rw [hoff_sub, hidx, hr_eq, hc_eq, hw_eq, ite_eq_right (lt_irrefl (m - 1))]
  have hpsiBasis : ∀ j, j < m → getU s (sb + Submission.Tower.OFF_PSI_ARR + 32 * j) 4 = if j = m - 1 then 1 else 0 := fun j hj => by
    refine getU_of_limb64 (by split_ifs <;> decide) fun w hw => ?_
    have hadd : sb + Submission.Tower.OFF_PSI_ARR + 32 * j + 8 * w =
        sb + (Submission.Tower.OFF_PSI_ARR + 32 * j + 8 * w) := by omega
    rw [hadd, synthStep1_rdW (by unfold Submission.Tower.OFF_PSI_ARR REGION_AB_BYTES at *; omega)]
    unfold synthStep1Mem; dsimp only; rw [ite_eq_right (by omega)]
    set off := Submission.Tower.OFF_PSI_ARR + 32 * j + 8 * w
    have hsub : sb + off - sb = off := by omega
    rw [hsub,
        ite_eq_right (by unfold off Submission.Tower.OFF_PSI_ARR; omega),
        ite_eq_right (by unfold off Submission.Tower.OFF_PSI_ARR Submission.Tower.OFF_PB0; omega),
        ite_eq_right (by unfold off Submission.Tower.OFF_PSI_ARR Submission.Tower.OFF_B_ORIG; omega),
        ite_eq_right (by unfold off Submission.Tower.OFF_PSI_ARR Submission.Tower.OFF_P_LIMBS; omega),
        ite_eq_left (by unfold off Submission.Tower.OFF_PSI_ARR; omega)]
    have hoff_sub : off - Submission.Tower.OFF_PSI_ARR = 32 * j + 8 * w := by unfold off; omega
    have hj_eq : (32 * j + 8 * w) / 32 = j := by omega
    have hw_eq : (32 * j + 8 * w) % 32 / 8 = w := by omega
    rw [hoff_sub, hj_eq, hw_eq]
  exact ⟨hdet_m, hB_orig, hT_eq, hP_mem, hSp_mem, hSTopLo, hSTopHi, hPB0_pref, hPB0_last, hpsiBasis⟩

/-- Applies `fullStep1_trial_det_spec` on `synthStep1State` directly from pure `Step0MathData`! -/
theorem fullStep1_det_of_mathData {p k m detSqFp32 pIdx s0Fp32 : Nat} {isHeavy : Bool}
    {psi : List Nat} {basis : Basis k} {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ}
    (hkp : k ≤ p) (hp65 : p ≤ 65)
    (hpIdx : pIdx < 144) (hpMode : isHeavy = false → pIdx < 18)
    (hM : Step0MathData k m detSqFp32 basis B_act D_s0 η_s0)
    (hs0Lo : 2 ^ 32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hpsiLen : psi.length = m)
    (hpsiLt : ∀ x ∈ psi, x < (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val) :
    let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
    let sp := Nat.log2 e.val - 3
    let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
    let B_init := fullStep1BInit B_act m e.val psi
    let psi_init : Nat → Nat := fun r => if r = m - 1 then 1 else 0
    let st0 := lllPureInit B_init psi_init
    let Tsq := certifiedTSq m 384 D_s0
    ∃ sf : State,
      ((sf.getReg .x10 = 2#64 ∧
        getU sf (psiEntryAddr sb 0) 4 = 0 ∧
        (∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (e.val : Int)) *
          (getS sf (bEntryAddr sb k 0 c) 4 / (e.val : Int))).toNat) ≤ Tsq ∧
        ∃ n st_f, lllPureRun 0 m (2 * sp) 1 e.val n (.running 0 st0) = .done false st_f ∧
          LLLMatchesPure sb m 1 B_init m st_f sf) ∨
       (sf.getReg .x10 = 1#64 ∧ Step1AbortDet sb k m sp e.val detSqFp32 Tsq B_init sf) ∨
       (let Dfn : Nat → Nat := fun j => getU sf (dEntryAddr sb j) 14
        let dShift := dBabaiShift sTopSq Dfn m
        let M_b : Fin m → Fin m → Int := fun j r =>
          if r < j then (getS sf (muTriAddr sb j.val r.val) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0
        let D_b : Fin m → Nat := fun j => Dfn j.val / 2 ^ dShift
        sf.getReg .x10 = 0#64 ∧
        dShift < 2 ^ 20 ∧
        (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41 ∧
        (∀ j : Fin m, 0 < D_b j ∧ D_b j < 2 ^ 42) ∧
        (∀ r j : Fin m, r < j → -(2 ^ 63 : Int) ≤ M_b j r ∧ M_b j r < 2 ^ 63) ∧
        (∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
          let d := towerLevelDesc m isHeavy l
          let csSq := levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift
          wordsPerVec (initParams M_b D_b csSq).B ≤ towerSlotWords isHeavy) ∧
        Step1ReadyDet sb k m sp e.val detSqFp32 sTopSq Tsq B_act B_init sf)) := by
  intro regs sb e sp sTopSq B_init psi_init st0 Tsq
  have hk1 := hM.hk1; have hk65 := hM.hk65; have hm40 := hM.hm40; have hmk := hM.hmk
  have he_eq : e = prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx) :=
    prothPrimeTable_getD_eq_getElem hpIdx
  have hp_lt144 : e.val < 2 ^ 144 := by
    have hall : (List.range 144).all (fun i => decide ((prothPrimeTable.getD i ⟨1, 6, 3⟩).val < 2 ^ 144)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall pIdx (List.mem_range.mpr hpIdx))
  have ⟨_, hsb_le⟩ := scratch_base_aligned (image := fullImage) hk1 hkp hp65
  have hsb_lt : sb + REGION_AB_BYTES < 2 ^ 63 := by
    change sb ≤ 0x208618 at hsb_le; unfold REGION_AB_BYTES; omega
  let s := synthStep1State sb regs.output.1 k m detSqFp32 pIdx s0Fp32 B_act D_s0 psi (pcAt fullTrialBases.step1Trial)
  obtain ⟨hdet_m, hB_orig, hT_eq, hP_mem, hSp_mem, hSTopLo, hSTopHi, hPB0_pref, hPB0_last, hpsiBasis⟩ :=
    synthStep1_mem_props (outPtr := regs.output.1) (pcVal := pcAt fullTrialBases.step1Trial)
      hk1 hk65 hm40 hmk hsb_lt hM.hdet_hi hM.hT_lt hp_lt144 hM.hB_row
  have hH : Step0HandoffData p k m detSqFp32 fullImage basis B_act D_s0 η_s0 s :=
    { hm40 := hM.hm40, hmk := hM.hmk, hk1 := hM.hk1, hk65 := hM.hk65
      hB_lat := hM.hB_lat, hB_det := hM.hB_det, hB_orig := hB_orig
      hB_gs := hM.hB_gs, hB_row := hM.hB_row, hdet2m_le := hM.hdet2m_le
      hB_bmax := hM.hB_bmax
      hsuf_prod := fun T hT => hM.hsuf_prod T hT
      hpref := hM.hpref, hdet_lo := hM.hdet_lo, hdet_hi := hM.hdet_hi
      hdet_m := hdet_m, hdet_lb := hM.hdet_lb, hdet_ub := hM.hdet_ub
      hη_0 := hM.hη_0, hη_1 := hM.hη_1, hD_pos := hM.hD_pos, hD_hi := hM.hD_hi
      hT_eq := hT_eq, hT_lt := hT_eq.symm ▸ hM.hT_lt }
  have hpsiLt' : ∀ j (hj : j < m), psi[j]'(by omega) < e.val := fun j hj =>
    hpsiLt _ (List.getElem_mem (by omega))
  obtain ⟨sf, _, _, _, _, hres⟩ :=
    fullStep1_trial_det_spec (ret := 0) fullImage_byteSize_lt hk1 hkp hp65 hpIdx hpMode hm40 hmk hH
      hs0Lo hs0Hi (he_eq ▸ hP_mem) (he_eq ▸ hSp_mem) (he_eq ▸ hSTopLo) (he_eq ▸ hSTopHi)
      (he_eq ▸ hPB0_pref) hPB0_last hpsiLen (he_eq ▸ hpsiLt') hpsiBasis (by decide)
      rfl rfl rfl rfl rfl rfl
  refine ⟨sf, ?_⟩
  rw [← he_eq] at hres
  rcases hres with ⟨hx2, _, hp2, hsq2, hdet2⟩ | ⟨hx1, hAb⟩ |
      ⟨hx0, hdsh, hcs, _, hDb, hMb, _, hSl, _, hRd⟩
  · exact Or.inl ⟨hx2, hp2, hsq2, hdet2⟩
  · exact Or.inr (Or.inl ⟨hx1, hAb⟩)
  · exact Or.inr (Or.inr ⟨hx0, hdsh, hcs, fun j => ⟨(hDb j).2.1, (hDb j).2.2⟩,
      fun r j hrj => ⟨(hMb r j hrj).2.1, (hMb r j hrj).2.2⟩, hSl, hRd⟩)

-- =====================================================================
-- Section 3: Unimodular `U` Extraction & Exact Gram-Schmidt / `normGS` Identities
-- =====================================================================

/-- Extracts the unimodular prefix transition matrix `U` (`|U.det| = 1`) from `PsiInv` + `SameRowLat`
+ tail-fixed rows `≥ m`, together with the `psi` congruence `p ∣ (psi1 r - ∑ u, U r u * psi2 u)`. -/
theorem psiInv_exists_unimodular {k m pv : Nat} {B1 B2 : Fin k → Fin k → Int}
    {psi1 psi2 : Nat → Nat}
    (_hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hS : SameRowLat B1 B2)
    (hfix : ∀ r (hr : r < k), m ≤ r → B1 ⟨r, hr⟩ = B2 ⟨r, hr⟩)
    (hpsi : PsiInv B1 B2 psi1 psi2 pv m) :
    ∃ U : Matrix (Fin m) (Fin m) ℤ,
      |U.det| = 1 ∧
      (∀ r : Fin m, ∀ c : Fin k, B1 ⟨r.val, by have := hpsi.2.1; omega⟩ c =
        ∑ u : Fin m, U r u * B2 ⟨u.val, by have := hpsi.2.1; omega⟩ c) ∧
      (∀ r : Fin m, psi1 r.val < pv ∧
        ((psi1 r.val : ℤ) - ∑ u : Fin m, U r u * (psi2 u.val : ℤ)) % (pv : ℤ) = 0) := by
  obtain ⟨_, hm, Ufn, hUB, hUpsi⟩ := hpsi
  let U : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun r u => Ufn r.val u.val
  have hB1 : ∀ r : Fin m, ∀ c : Fin k,
      B1 ⟨r.val, by omega⟩ c = ∑ u : Fin m, U r u * B2 ⟨u.val, by omega⟩ c := fun r c => by
    rw [hUB r.val r.isLt c, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun u _ => by dsimp only [U, Matrix.of_apply]; rw [dite_eq_left u.isLt]
  let W : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r u =>
    if r.val < m then (if u.val < m then Ufn r.val u.val else 0)
    else (if r = u then 1 else 0)
  have hW_eq : Matrix.of B1 = W * Matrix.of B2 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.of_apply, W]
    by_cases hr : r.val < m
    · simp only [hr, ↓reduceIte]
      rw [hUB r.val hr c, ← Fin.sum_univ_eq_sum_range]
      let g : Fin m → Fin k := fun u => ⟨u.val, by omega⟩
      have hinj : Function.Injective g := fun _ _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h)
      have h2 : ∑ u : Fin m, (if hu : u.val < m then Ufn r.val u.val * B2 ⟨u.val, by omega⟩ c else 0) =
          ∑ u : Fin m, (if (g u).val < m then Ufn r.val (g u).val else 0) * B2 (g u) c :=
        Finset.sum_congr rfl fun u _ => by dsimp only [g]; rw [dite_eq_left u.isLt, ite_eq_left u.isLt]
      rw [h2]
      let f : Fin k → ℤ := fun x => (if x.val < m then Ufn r.val x.val else 0) * B2 x c
      change ∑ u : Fin m, f (g u) = ∑ x : Fin k, f x
      rw [← Finset.sum_image (s := Finset.univ) (f := f) (fun a _ b _ h => hinj h)]
      exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hu
        have hnm : ¬u.val < m := fun hlt => hu ⟨u.val, hlt⟩ (Fin.ext rfl)
        dsimp only [f]; rw [ite_eq_right hnm, zero_mul]
    · simp only [hr, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      exact congrFun (hfix r.val r.isLt (by omega)) c
  have hdetW_eq : W.det = U.det := by
    have hblk : ∀ (n : Nat) (hmn : m ≤ n) (A : Matrix (Fin n) (Fin n) ℤ),
        (∀ r u : Fin n, m ≤ r.val → A r u = if r = u then 1 else 0) →
        A.det = (Matrix.of fun (r u : Fin m) => A ⟨r.val, by omega⟩ ⟨u.val, by omega⟩).det := by
      intro n; induction n with
      | zero =>
        intro hmn A _; have hm0 : m = 0 := by omega
        subst hm0; simp only [Matrix.det_fin_zero]
      | succ n ih =>
        intro hmn A hbot
        by_cases hmeq : m = n + 1
        · subst hmeq; rfl
        · have hle : m ≤ n := by omega
          rw [Matrix.det_succ_row A (Fin.last n), Finset.sum_eq_single (Fin.last n)]
          · have hdiag : A (Fin.last n) (Fin.last n) = 1 := by
              rw [hbot (Fin.last n) (Fin.last n) (by simp only [Fin.val_last]; omega), ite_eq_left rfl]
            have hsign : (-1 : ℤ) ^ ((Fin.last n : Nat) + (Fin.last n : Nat)) = 1 := by
              rw [← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
            rw [hsign, hdiag, one_mul, one_mul]
            let A' : Matrix (Fin n) (Fin n) ℤ := A.submatrix (Fin.last n).succAbove (Fin.last n).succAbove
            refine (ih hle A' fun r u hr => ?_).trans (congrArg Matrix.det (by
              ext r u; simp only [A', Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last]; rfl))
            have h := hbot ((Fin.last n).succAbove r) ((Fin.last n).succAbove u)
              (by simpa only [Fin.succAbove_last, Fin.val_castSucc] using hr)
            simpa only [A', Matrix.submatrix_apply, Fin.succAbove_last, Fin.castSucc_inj] using h
          · intro u _ hne
            have h0 : A (Fin.last n) u = 0 := by
              rw [hbot (Fin.last n) u (by simp only [Fin.val_last]; omega), ite_eq_right (Ne.symm hne)]
            rw [h0, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
    refine (hblk k hm W fun r u hr => ?_).trans (by
      congr 1; ext r u; dsimp only [W, U, Matrix.of_apply]; rw [ite_eq_left r.isLt, ite_eq_left u.isLt])
    dsimp only [W, Matrix.of_apply]; rw [ite_eq_right (by omega : ¬r.val < m)]
  have hdet_eq : |(Matrix.of B1).det| = |(Matrix.of B2).det| := by
    have hmul : ∀ A B : Fin k → Fin k → ℤ, (∀ r : Fin k, InRowLat B (A r)) →
        ∃ Q : Matrix (Fin k) (Fin k) ℤ, Matrix.of A = Q * Matrix.of B := fun A B hAB => by
      choose c hc using hAB
      exact ⟨Matrix.of c, by ext r i; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hc r i⟩
    obtain ⟨Q1, hQ1⟩ := hmul B2 B1 hS.1
    obtain ⟨Q2, hQ2⟩ := hmul B1 B2 hS.2
    have d1 : (Matrix.of B1).det ∣ (Matrix.of B2).det := ⟨Q1.det, by rw [hQ1, Matrix.det_mul, mul_comm]⟩
    have d2 : (Matrix.of B2).det ∣ (Matrix.of B1).det := ⟨Q2.det, by rw [hQ2, Matrix.det_mul, mul_comm]⟩
    have habs : (Matrix.of B1).det.natAbs = (Matrix.of B2).det.natAbs :=
      Int.associated_iff_natAbs.mp (associated_of_dvd_dvd d1 d2)
    have h1 : ((Matrix.of B1).det.natAbs : ℤ) = ((Matrix.of B2).det.natAbs : ℤ) := by exact_mod_cast habs
    simpa only [Int.natCast_natAbs] using h1
  have hdetU_abs : |U.det| = 1 := by
    have h1 : |W.det| * |(Matrix.of B2).det| = |(Matrix.of B2).det| := by
      rw [← abs_mul, ← Matrix.det_mul, ← hW_eq, hdet_eq]
    have h2 : |(Matrix.of B2).det| ≠ 0 := abs_ne_zero.mpr hdet2
    rw [← hdetW_eq]; exact mul_right_cancel₀ h2 (by rw [one_mul]; exact h1)
  refine ⟨U, hdetU_abs, hB1, fun r => ?_⟩
  have ⟨hlt, hmod⟩ := hUpsi r.val r.isLt
  refine ⟨hlt, ?_⟩
  rwa [← Fin.sum_univ_eq_sum_range] at hmod

/-- Exact Gram-Schmidt orthogonal decomposition of any integer row combination `∑ r, w_r * B_r`. -/
theorem gsNorm_sq_eq_rowComb_sq {k m : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hmk : m ≤ k) (w : Fin m → ℤ) :
    let r : Fin m → ℝ := fun i => Real.sqrt (gsSqR B i.val)
    let mu : Fin m → Fin m → ℝ := fun i j =>
      (gsMuQ B i.val j.val (Nat.lt_of_lt_of_le i.isLt hmk) (Nat.lt_of_lt_of_le j.isLt hmk) : ℝ)
    gsNorm r mu w ^ 2 = ∑ c : Fin k, (∑ j : Fin m, (w j : ℝ) * (B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℝ)) ^ 2 := by
  intro r mu
  -- Work in ℚ first using `bStar` orthogonality, then cast to ℝ!
  let coeffQ : Fin m → ℚ := fun i =>
    (w i : ℚ) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
      gsMuQ B j.val i.val (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le i.isLt hmk) * (w j : ℚ)
  have hrow_decomp : ∀ (j : Fin m) (c : Fin k),
      (B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℚ) =
        bStar B j.val (Nat.lt_of_lt_of_le j.isLt hmk) c +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < j),
          gsMuQ B j.val i.val (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le i.isLt hmk) *
            bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk) c := fun j c => by
    have hb : bStar B j.val (Nat.lt_of_lt_of_le j.isLt hmk) c =
        (B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℚ) -
        ∑ l : Fin j.val,
          gsMuQ B j.val l.val (Nat.lt_of_lt_of_le j.isLt hmk) (by omega) * bStar B l.val (by omega) c := by
      conv_lhs => unfold bStar
      rfl
    have hsum_eq : ∑ l : Fin j.val,
          gsMuQ B j.val l.val (Nat.lt_of_lt_of_le j.isLt hmk) (by omega) * bStar B l.val (by omega) c =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < j),
          gsMuQ B j.val i.val (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le i.isLt hmk) *
            bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk) c :=
      Finset.sum_bij (fun l _ => (⟨l.val, lt_trans l.isLt j.isLt⟩ : Fin m))
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr l.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin m => x.val) h))
        (fun i hi => ⟨⟨i.val, Fin.lt_def.mp (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [← hsum_eq]; linarith only [hb]
  have hvec_eq : ∀ c : Fin k,
      ∑ j : Fin m, (w j : ℚ) * (B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℚ) =
        ∑ i : Fin m, coeffQ i * bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk) c := fun c => by
    calc ∑ j : Fin m, (w j : ℚ) * (B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℚ)
        = ∑ j : Fin m, (w j : ℚ) * bStar B j.val (Nat.lt_of_lt_of_le j.isLt hmk) c +
          ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < j),
            (gsMuQ B j.val i.val (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le i.isLt hmk) * (w j : ℚ)) *
              bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk) c := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hrow_decomp j c, mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin m, (w i : ℚ) * bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk) c +
          ∑ i : Fin m, (∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
            gsMuQ B j.val i.val (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le i.isLt hmk) * (w j : ℚ)) *
              bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk) c := by
          congr 1
          simp_rw [Finset.sum_mul, Finset.sum_filter]
          rw [Finset.sum_comm]
      _ = ∑ i : Fin m, coeffQ i * bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk) c := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by dsimp only [coeffQ]; ring
  have horth : ∀ i j : Fin m, i ≠ j →
      gsDot (bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk)) (bStar B j.val (Nat.lt_of_lt_of_le j.isLt hmk)) = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · rw [show gsDot (bStar B i.val _) (bStar B j.val _) = gsDot (bStar B j.val _) (bStar B i.val _) by
        unfold gsDot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _]
      exact (bStar_props B hdet j.val (Nat.lt_of_lt_of_le j.isLt hmk)).1 i.val hlt
    · exact (bStar_props B hdet i.val (Nat.lt_of_lt_of_le i.isLt hmk)).1 j.val hgt
  have hQ : ∑ i : Fin m, gsSqQ B i.val (Nat.lt_of_lt_of_le i.isLt hmk) * (coeffQ i) ^ 2 =
      ∑ c : Fin k, (∑ j : Fin m, (w j : ℚ) * (B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℚ)) ^ 2 := Eq.symm <| by
    calc ∑ c : Fin k, (∑ j : Fin m, (w j : ℚ) * (B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℚ)) ^ 2
        = ∑ c : Fin k, ∑ i : Fin m, ∑ j : Fin m,
            (coeffQ i * coeffQ j) * (bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk) c *
              bStar B j.val (Nat.lt_of_lt_of_le j.isLt hmk) c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hvec_eq c, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin m, ∑ j : Fin m, (coeffQ i * coeffQ j) *
            gsDot (bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk))
              (bStar B j.val (Nat.lt_of_lt_of_le j.isLt hmk)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by unfold gsDot; rw [Finset.mul_sum]
      _ = ∑ i : Fin m, (coeffQ i * coeffQ i) *
            gsDot (bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk))
              (bStar B i.val (Nat.lt_of_lt_of_le i.isLt hmk)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_eq_single i
            (fun j _ hne => by rw [horth i j (Ne.symm hne), mul_zero])
            (fun h => absurd (Finset.mem_univ i) h)
      _ = ∑ i : Fin m, gsSqQ B i.val (Nat.lt_of_lt_of_le i.isLt hmk) * (coeffQ i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by unfold gsSqQ; ring
  have hR := congrArg (Rat.cast (K := ℝ)) hQ
  rw [sq_gsNorm]
  push_cast at hR
  rw [← hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold gsCoord; dsimp only [r, mu, coeffQ]
  rw [mul_pow, Real.sq_sqrt (gsSqR_pos hdet i.val).le]
  unfold gsSqR; rw [dite_eq_left (Nat.lt_of_lt_of_le i.isLt hmk)]
  push_cast; rfl

/-- Exact Euclidean norm identity for `normGS B_act hmk`:
`‖(normGS B_act hmk) * v‖² = ‖∑ j, v_j * B_act_j‖² / det2m`. -/
theorem vecSqNorm_normGS_mulVec {k m : Nat} {B_act : Fin k → Fin k → Int}
    (hdet : (Matrix.of B_act).det ≠ 0) (hmk : m ≤ k) (v : Fin m → ℤ) :
    let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
    vecSqNorm ((normGS B_act hmk).mulVec (liftZ v)) =
      (∑ c : Fin k, (∑ j : Fin m, (v j : ℝ) * (B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℝ)) ^ 2) / det2m := by
  intro det2m
  have hdet2m_pos : 0 < det2m := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => gsSqR_pos hdet i) _
  have hgs := gsNorm_sq_eq_rowComb_sq hdet hmk v
  dsimp only at hgs
  rw [sq_gsNorm] at hgs
  rw [← hgs, Finset.sum_div]
  unfold vecSqNorm
  refine Finset.sum_congr rfl fun i _ => ?_
  have hentry : (normGS B_act hmk).mulVec (liftZ v) i =
      (gsCoord (fun t => Real.sqrt (gsSqR B_act t.val))
        (fun a b => (gsMuQ B_act a.val b.val (Nat.lt_of_lt_of_le a.isLt hmk) (Nat.lt_of_lt_of_le b.isLt hmk) : ℝ)) v i) /
        Real.sqrt det2m := by
    simp only [Matrix.mulVec, dotProduct, normGS, liftZ, gsCoord]
    have hsplit : ∑ j : Fin m,
        (if _h : i.val ≤ j.val then
          (if i = j then (1 : ℝ) else
            (gsMuQ B_act j.val i.val (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le i.isLt hmk) : ℝ)) *
          (Real.sqrt (gsSqR B_act i.val) / Real.sqrt det2m)
        else 0) * (v j : ℝ) =
        ((v i : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          (gsMuQ B_act j.val i.val (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le i.isLt hmk) : ℝ) * (v j : ℝ)) *
          (Real.sqrt (gsSqR B_act i.val) / Real.sqrt det2m) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [dite_eq_left (le_refl i.val), ite_eq_left rfl, one_mul, add_mul]
      congr 1
      · ring
      · rw [Finset.sum_mul, Finset.sum_filter]
        rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          by_cases hij : i < j
          · rw [dite_eq_left (le_of_lt (Fin.lt_def.mp hij)), ite_eq_right (Ne.symm hne), ite_eq_left hij]; ring
          · have hnotle : ¬(i.val ≤ j.val) := by
              have hne' : j.val ≠ i.val := Fin.val_ne_of_ne hne
              have hlt' : ¬(i.val < j.val) := fun h => hij (Fin.lt_def.mpr h)
              omega
            simp only [hnotle, hij, ↓reduceDIte, ↓reduceIte, zero_mul]
        · intro j _ hj
          have hji : j = i := by by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
          subst hji; simp only [lt_irrefl, ↓reduceIte]
    change ∑ j : Fin m,
        (if _h : i.val ≤ j.val then
          (if i = j then (1 : ℝ) else
            (gsMuQ B_act j.val i.val (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le i.isLt hmk) : ℝ)) *
          (Real.sqrt (gsSqR B_act i.val) / Real.sqrt det2m)
        else 0) * (v j : ℝ) = _
    rw [hsplit]; ring
  rw [hentry, div_pow, Real.sq_sqrt hdet2m_pos.le]

/-- Exact GSO norm identity for the superlattice matrix `B_sup = (1/p) * normGS B_act * (superBasisMat * Uᵀ)`:
`gsNorm r_LLL mu_LLL w ^ 2 = vecSqNorm (B_sup.mulVec (liftZ w))` for EVERY `w : Fin m → ℤ`! -/
theorem gsNorm_sq_eq_vecSqNorm_Bsup {k m pv : Nat} {B_act B_init B_LLL : Fin k → Fin k → Int}
    {psi : List Nat} {U : Matrix (Fin m) (Fin m) ℤ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (hpv : 0 < pv)
    (hdet_act : (Matrix.of B_act).det ≠ 0) (hdet_LLL : (Matrix.of B_LLL).det ≠ 0)
    (hB_sup_pref : ∀ r (hr : r < m - 1), ∀ c : Fin k, B_init ⟨r, by omega⟩ c = (pv : ℤ) * B_act ⟨r, by omega⟩ c)
    (hB_sup_last : ∀ c : Fin k, B_init ⟨m - 1, by omega⟩ c =
      B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), ((psi.getD j.val 0 : Nat) : ℤ) * B_act ⟨j.val, by omega⟩ c)
    (hUB : ∀ r : Fin m, ∀ c : Fin k,
      B_LLL ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmk⟩ c =
        ∑ u : Fin m, U r u * B_init ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmk⟩ c)
    (w : Fin m → ℤ) :
    let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
    let B_sup : Matrix (Fin m) (Fin m) ℝ :=
      ((1 : ℝ) / (pv : ℝ)) • (normGS B_act hmk * ((superBasisMat m pv psi * Uᵀ).map Int.cast))
    let r : Fin m → ℝ := fun i => Real.sqrt (gsSqR B_LLL i.val / ((pv : ℝ) ^ 2 * det2m))
    let mu : Fin m → Fin m → ℝ := fun i j =>
      (gsMuQ B_LLL i.val j.val (Nat.lt_of_lt_of_le i.isLt hmk) (Nat.lt_of_lt_of_le j.isLt hmk) : ℝ)
    gsNorm r mu w ^ 2 = vecSqNorm (B_sup.mulVec (liftZ w)) := by
  intro det2m B_sup r mu
  have hdet2m_pos : 0 < det2m := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => gsSqR_pos hdet_act i) _
  have hp_pos : (0 : ℝ) < (pv : ℝ) := by exact_mod_cast hpv
  -- Relate `v = (superBasisMat * Uᵀ) * w` to row combinations of `B_LLL`
  let v : Fin m → ℤ := (superBasisMat m pv psi * Uᵀ).mulVec w
  have hv_comb : ∀ c : Fin k,
      ∑ j : Fin m, (v j : ℤ) * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c =
        ∑ i : Fin m, w i * B_LLL ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmk⟩ c := fun c => by
    have hinit_mat : ∀ u : Fin m,
        B_init ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmk⟩ c =
          ∑ j : Fin m, superBasisMat m pv psi j u * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c := fun u => by
      by_cases hu : u.val + 1 < m
      · rw [hB_sup_pref u.val (by omega) c, Finset.sum_eq_single u]
        · dsimp only [superBasisMat]; rw [ite_eq_left hu, ite_eq_left rfl]
        · intro j _ hne; dsimp only [superBasisMat]; rw [ite_eq_left hu, ite_eq_right hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hueq : u.val = m - 1 := by have := u.isLt; omega
        have huf : u = ⟨m - 1, by omega⟩ := Fin.ext hueq
        rw [huf, hB_sup_last c]
        have hmem : (⟨m - 1, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ hmem]
        have hlast_t : superBasisMat m pv psi ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ = 1 := by
          dsimp only [superBasisMat]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hlast_t, one_mul]; congr 1
        refine Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin m))
          (fun j _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin m => x.val) h))
          (fun j hj => ⟨⟨j.val, by have := (Finset.mem_erase.mp hj).1; have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => by dsimp only [superBasisMat]; rw [ite_eq_right (by omega), ite_eq_left (by omega)])
    calc ∑ j : Fin m, (v j : ℤ) * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c
        = ∑ j : Fin m, (∑ i : Fin m, (∑ u : Fin m, superBasisMat m pv psi j u * U i u) * w i) *
            B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c := by
          refine Finset.sum_congr rfl fun j _ => by
            simp only [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ i : Fin m, w i * ∑ u : Fin m, U i u *
            (∑ j : Fin m, superBasisMat m pv psi j u * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin m, w i * B_LLL ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmk⟩ c := by
          refine Finset.sum_congr rfl fun i _ => by rw [hUB i c]; congr 1; exact Finset.sum_congr rfl fun u _ => by rw [hinit_mat u]
  -- Evaluate RHS via `vecSqNorm_normGS_mulVec`
  have hBsup_apply : B_sup.mulVec (liftZ w) = ((1 : ℝ) / (pv : ℝ)) • (normGS B_act hmk).mulVec (liftZ v) := by
    dsimp only [B_sup]
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    congr 2; ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, liftZ, v]
    push_cast; rfl
  have hrhs : vecSqNorm (B_sup.mulVec (liftZ w)) =
      (∑ c : Fin k, (∑ i : Fin m, (w i : ℝ) * (B_LLL ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmk⟩ c : ℝ)) ^ 2) /
        ((pv : ℝ) ^ 2 * det2m) := by
    have hng := vecSqNorm_normGS_mulVec hdet_act hmk v
    change vecSqNorm ((normGS B_act hmk).mulVec (liftZ v)) =
      (∑ c : Fin k, (∑ j : Fin m, (v j : ℝ) * (B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℝ)) ^ 2) / det2m at hng
    rw [hBsup_apply, vecSqNorm_smul, hng]
    have hsumR : ∀ c : Fin k,
        (∑ j : Fin m, (v j : ℝ) * (B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℝ)) =
        (∑ i : Fin m, (w i : ℝ) * (B_LLL ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmk⟩ c : ℝ)) := fun c => by
      have h := congrArg (Int.cast (R := ℝ)) (hv_comb c); push_cast at h; exact h
    simp_rw [hsumR]
    field_simp [hp_pos.ne', hdet2m_pos.ne']
  -- Evaluate LHS via `gsNorm_sq_eq_rowComb_sq` on `B_LLL`
  have hlhs : gsNorm r mu w ^ 2 =
      gsNorm (fun i => Real.sqrt (gsSqR B_LLL i.val)) mu w ^ 2 / ((pv : ℝ) ^ 2 * det2m) := by
    rw [sq_gsNorm, sq_gsNorm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold gsCoord; dsimp only [r]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (gsSqR_pos hdet_LLL i.val).le (by positivity)),
        Real.sq_sqrt (gsSqR_pos hdet_LLL i.val).le, div_mul_eq_mul_div]
  rw [hlhs, hrhs, gsNorm_sq_eq_rowComb_sq hdet_LLL hmk w]

end Submission.Tower
