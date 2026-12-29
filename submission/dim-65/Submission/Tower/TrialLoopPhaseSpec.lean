import Submission.Tower.TrialLoopOneTrial
/-!
# Outer Prime-Sweep Driver — Trial Loop, Prime Loop & Full `runPhaseCode` Specification (`TrialLoopPhaseSpec`)

Proves the complete relocatable `RandCps` + `ProbEq` specification of `runPhaseCode` (`[0..116]`):
1. `PhaseMemInv` & `PhaseRegs`: phase-level invariant preserved seamlessly across Step 0 → Scale-A →
   Scale-B Light → Scale-B Heavy.
2. `runPhase_trials_spec` (`[46..107]`): `k_tr` sequential trials matching `runTrialsModel`.
3. `runPhase_primeSetup_spec` (`[9..45]`): deterministic `unpackProth` + `computeSTopSq` + `(n1Out, n1In)` setup (`≤ 140` cyc).
4. `runPhase_primeLoop_spec` (`[9..109]`): prime sweep over `[pStart, pEnd)` matching `runPhaseModel`.
5. `runPhase_randCps_spec` (`[0..116]`): complete `runPhaseCode` matching `runPhaseModel` within
   `maxPhaseDetCyc m isHeavy isScaleA pStart (pEnd - pStart) + 28 * (q - q')` cycles!

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Submission.Tower

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein Submission.Rand Submission.Math.ProthPrimes
open OracleComp
-- =====================================================================
-- Section 1: Phase-Level Invariant (`PhaseMemInv`) & Epilogue `[110..116]`
-- =====================================================================
/-- Memory invariant held across phase boundaries (independent of `isHeavy`, `pIdx`, `n1`). -/
structure PhaseMemInv {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (m detSqFp32 maxEp q : Nat) (s : State) : Prop where
  hRo     : RodataLoaded image s
  hStep0  : C.Step0Post s m
  hDetLo  : rdW s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + 0) =
              BitVec.ofNat 64 (detSqFp32 % 2 ^ 64)
  hDetHi  : rdW s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + 8) =
              BitVec.ofNat 64 (detSqFp32 / 2 ^ 64)
  hQcnt   : let sb := (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
            qcnt256Val (rdW s (sb + OFF_QCNT256 + 0)) (rdW s (sb + OFF_QCNT256 + 8))
                       (rdW s (sb + OFF_QCNT256 + 16)) (rdW s (sb + OFF_QCNT256 + 24)) = q
  hEpochs : RegionCEpochsLe s (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 m maxEp

/-- Extract `PhaseMemInv` + `LevelTableValid` from any `TrialMemInv`. -/
theorem phaseMemInv_of_trialMemInv {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    {C : Step0Step1Contract p k image B basis}
    {m pIdx s0Fp32 detSqFp32 n1Out n1In maxEp q : Nat} {isHeavy : Bool} {s : State}
    (h : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In maxEp q isHeavy s) :
    PhaseMemInv C m detSqFp32 maxEp q s ∧
    LevelTableValid s (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 m isHeavy :=
  ⟨⟨h.hRo, h.hStep0, h.hDetLo, h.hDetHi, h.hQcnt, h.hEpochs⟩, h.hLvlTbl⟩

/-- Framing helper for `PhaseMemInv`. -/
theorem phaseMemInv_update {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    {C : Step0Step1Contract p k image B basis}
    {m detSqFp32 maxEp maxEp' q q' : Nat} {s s' : State}
    (h : PhaseMemInv C m detSqFp32 maxEp q s)
    (hPres : ∀ a,
      InRange a (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + 16) ∨
      InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_B_ORIG)
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_B_ORIG + 32 * m * k) ∨
      InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_T_SQ)
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_T_SQ + 16) ∨
      InRange a (Riscv.dataBase image) (2 ^ 64) →
      rdW s' a = rdW s a)
    (hQ' : let sb := (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
           qcnt256Val (rdW s' (sb + OFF_QCNT256 + 0)) (rdW s' (sb + OFF_QCNT256 + 8))
                      (rdW s' (sb + OFF_QCNT256 + 16)) (rdW s' (sb + OFF_QCNT256 + 24)) = q')
    (hEp' : RegionCEpochsLe s' (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 m maxEp') :
    PhaseMemInv C m detSqFp32 maxEp' q' s' :=
  { hRo := ⟨h.hRo.1, fun idx hidx => by
      have hdb := fullRodata_dataBase_eq h.hRo.1
      rw [fullRodataWords_length] at hidx
      exact (hPres _ (Or.inr (Or.inr (Or.inr ⟨Nat.le_add_right _ _, by rw [hdb]; unfold RODATA_TOTAL_BYTES RODATA_TOTAL_WORDS at *; omega⟩)))).trans
        (h.hRo.2 idx (by rw [fullRodataWords_length]; exact hidx))⟩
    hStep0 := C.step0Post_congr (fun a ha => by
      rcases ha with h1 | h2 | h3
      · exact hPres a (Or.inl h1)
      · exact hPres a (Or.inr (Or.inl h2))
      · exact hPres a (Or.inr (Or.inr (Or.inl h3)))) h.hStep0
    hDetLo := (hPres _ (Or.inl ⟨by omega, by omega⟩)).trans h.hDetLo
    hDetHi := (hPres _ (Or.inl ⟨by omega, by omega⟩)).trans h.hDetHi
    hQcnt := hQ'
    hEpochs := hEp' }

/-- Exact `n1TablePtr` expected in `x21` for `runPhaseCode`. -/
def phaseN1TablePtr (dataBase m : Nat) (isHeavy isScaleA : Bool) : Nat :=
  if isHeavy then 0
  else if isScaleA then dataBase + RODATA_OFF_SCALEA_N1 + 72 * (m - 64)
  else dataBase + RODATA_OFF_LIGHT_N1 + 144 * (m - 40)

/-- Register precondition on entry to `runPhaseCode` (and during its prime loop). -/
def PhaseRegs (isHeavy : Bool) (pEnd pIdx s0Fp32 n1TblPtr curEpoch m k outPtr dataBase sb : Nat) (s : State) : Prop :=
  s.getReg .x8  = BitVec.ofNat 64 (if isHeavy then 1 else 0) ∧
  s.getReg .x18 = BitVec.ofNat 64 pEnd ∧
  s.getReg .x19 = BitVec.ofNat 64 pIdx ∧
  s.getReg .x20 = BitVec.ofNat 64 s0Fp32 ∧
  s.getReg .x21 = BitVec.ofNat 64 n1TblPtr ∧
  s.getReg .x22 = BitVec.ofNat 64 curEpoch ∧
  s.getReg .x23 = BitVec.ofNat 64 m ∧
  s.getReg .x24 = BitVec.ofNat 64 k ∧
  s.getReg .x25 = BitVec.ofNat 64 outPtr ∧
  s.getReg .x26 = BitVec.ofNat 64 dataBase ∧
  s.getReg .x27 = BitVec.ofNat 64 sb

/-- Epilogue `[113..116]` (`4` steps): restores `x1` from `sb + OFF_TRIAL_RA` and returns to `pcAt ret`. -/
private theorem runPhase_epilogue_spec {p k : Nat} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    (hS : TrialLoopAllSlices image myBase B)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data.length ≤ MAX_DATA_BYTES)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) {m ret : Nat} (hm40 : 40 ≤ m) (hmk : m ≤ k)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) {s : State}
    (hpc : s.pc = pcAt (myBase + TRIAL_OFF_PHASE + 117))
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1)
    (hRa : rdW s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_TRIAL_RA) = pcAt ret) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    ∃ sf : State, GuardedRuns regs image s sf 4 4 ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      sf.getReg .x10 = s.getReg .x10 ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) := by
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1
  have hRaBuf : BufOk regs image (sb + OFF_TRIAL_RA) 1 false :=
    scratch_sub_bufOk himg hdata hk hkp hp hm40 hmk (by unfold OFF_TRIAL_RA OFF_TRIAL_SCALARS; decide)
      (by unfold OFF_TRIAL_RA OFF_TRIAL_SCALARS REGION_C_OFF; omega)
  obtain ⟨u0, ru0, hpc0, hm0, hx5_0, hr0⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 117) (by rw [runPhaseCode_length]; decide) hpc) hpc (by decide)
  obtain ⟨u1, ru1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 118) (by rw [runPhaseCode_length]; decide) hpc0) hpc0 (by decide)
  have hx5_1eq : u1.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
    rw [hx5_1, hr0 .x27 (by decide), hx27, hx5_0, trial_lui_465, bv64_add]
  obtain ⟨u2, ru2, hpc2, hm2, hx1_2, hr2⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 119) (by rw [runPhaseCode_length]; decide) hpc1) hpc1 hRaBuf
      (i := 0) (by decide) (by rw [hx5_1eq, ← bv64_add, BitVec.add_assoc, trial_add_465_ra, Nat.mul_zero, Nat.add_zero, bv64_add]) (by decide)
  have hx1_2eq : u2.getReg .x1 = pcAt ret := by
    rw [hx1_2, Nat.mul_zero, Nat.add_zero]; unfold rdW MachineState.getMem; rw [hm1, hm0]; exact hRa
  obtain ⟨u3, ru3, hpc3, hm3, hr3⟩ :=
    step_jalr_x0_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 120) (by rw [runPhaseCode_length]; decide) hpc2) hpc2
      (by rw [hx1_2eq, pc_ret_val hret])
  refine ⟨u3, ((ru0.thenDo ru1).thenDo ru2).thenDo ru3, hpc3, hm3.trans (hm2.trans (hm1.trans hm0)),
    (hr3 .x10).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans (hr0 .x10 (by decide)))),
    fun r hr h1 => (hr3 r).trans ((hr2 r h1).trans ((hr1 r (isBabaiSaved_ne_tl hr).1).trans (hr0 r (isBabaiSaved_ne_tl hr).1)))⟩
-- =====================================================================
-- Section 2: Inner Trial Loop (`runPhase_trials_spec`, `[46..107]`)
-- =====================================================================
/-- Exact specification of `rem` sequential trials (`1 ≤ rem ≤ 10`, starting at `pb + 46`),
matching `runTrialsModel` in `ProbEq` within `rem * (maxOneTrialDetCyc ... + 2) + 28 * (q - q')` cyc! -/
theorem runPhase_trials_spec {p k : Nat} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    {basis : Basis k} (hS : TrialLoopAllSlices image myBase B)
    (C : Step0Step1Contract p k image B basis)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    {m pEnd pIdx s0Fp32 detSqFp32 n1TblPtr n1Out n1In : Nat} {isHeavy : Bool}
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hm1 : 1 ≤ m)
    (hs0Lo : 2 ^ 32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (hN1Out : n1Out < 2 ^ 63) (hN1In : n1In < 2 ^ 63) (hN1Pos : n1Out = 0 ∨ 1 ≤ n1In) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let outPtr := regs.output.1
    let trDet := maxOneTrialDetCyc m isHeavy n1Out n1In
    ∀ (rem curEpoch q : Nat) (s : State),
      1 ≤ rem → curEpoch + rem < 2 ^ 15 →
      TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In curEpoch q isHeavy s →
      s.pc = pcAt (myBase + TRIAL_OFF_PHASE + 46) →
      TrialLoopRegs isHeavy rem pEnd pIdx s0Fp32 n1TblPtr curEpoch m k outPtr (Riscv.dataBase image) sb s →
      ∃ joint : ProbComp ((State × Nat × Nat) × (Nat × Nat)),
        RandCps image (some regs) s (Prod.fst <$> joint) (rem * (trDet + 2) + 28 * q) (rem * (trDet + 2) + 28 * q) ∧
        ProbEq (Prod.snd <$> joint) (runTrialsModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In rem q) ∧
        ∀ res ∈ support joint,
          let st' := res.1.1; let cy := res.1.2.2; let code := res.2.1; let q' := res.2.2
          MemExcept s st' (PhaseWritten sb outPtr m k) ∧
          rdW st' (sb + OFF_TRIAL_RA) = rdW s (sb + OFF_TRIAL_RA) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x9 → r ≠ .x22 → st'.getReg r = s.getReg r) ∧
          q' ≤ q ∧ res.1.2.1 ≤ rem * (trDet + 2) + 28 * (q - q') ∧ cy ≤ rem * (trDet + 2) + 28 * (q - q') ∧
          (code = 0 →
            st'.pc = pcAt (myBase + TRIAL_OFF_PHASE + 112) ∧
            TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + rem) q' isHeavy st' ∧
            PhaseRegs isHeavy pEnd pIdx s0Fp32 n1TblPtr (curEpoch + rem) m k outPtr (Riscv.dataBase image) sb st') ∧
          (code = 1 →
            st'.pc = pcAt (myBase + TRIAL_OFF_PHASE + 117) ∧ st'.getReg .x10 = 1#64 ∧
            HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec st' outPtr k)) ∧
          (code = 2 → st'.pc = pcAt (myBase + TRIAL_OFF_PHASE + 117) ∧ st'.getReg .x10 = 2#64) ∧
          (code = 0 ∨ code = 1 ∨ code = 2) := by
  classical
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1
  set outPtr := regs.output.1
  set db := Riscv.dataBase image
  set pb := myBase + TRIAL_OFF_PHASE
  set trDet := maxOneTrialDetCyc m isHeavy n1Out n1In
  dsimp only
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ r ih =>
    intro curEpoch q s _ hEpLt hInv hpc hR
    obtain ⟨j1, hrc1, hpeq1, hsupp1⟩ :=
      runPhase_oneTrial_spec hS C himg hdata hk hkp hp hm40 hmk hm1 hs0Lo hs0Hi hdetLo hdetHi
        (by omega) hN1Out hN1In hN1Pos hInv hpc hR
    let contMdl (res1 : Nat × Nat) : ProbComp (Nat × Nat) :=
      if res1.1 = 0 then runTrialsModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In r res1.2
      else pure res1
    have hAfter1 : ∀ p1 ∈ support j1,
        ∃ j2 : ProbComp ((State × Nat × Nat) × (Nat × Nat)),
          RandCps image (some regs) p1.1.1 (Prod.fst <$> j2)
            (2 + r * (trDet + 2) + 28 * p1.2.2) (2 + r * (trDet + 2) + 28 * p1.2.2) ∧
          ProbEq (Prod.snd <$> j2) (contMdl p1.2) ∧
          ∀ res ∈ support j2,
            let st' := res.1.1; let cy := res.1.2.2; let code := res.2.1; let q' := res.2.2
            MemExcept p1.1.1 st' (PhaseWritten sb outPtr m k) ∧
            rdW st' (sb + OFF_TRIAL_RA) = rdW p1.1.1 (sb + OFF_TRIAL_RA) ∧
            (∀ rr, IsCalleeSaved rr → rr ≠ .x1 → rr ≠ .x9 → rr ≠ .x22 → st'.getReg rr = p1.1.1.getReg rr) ∧
            q' ≤ p1.2.2 ∧ res.1.2.1 ≤ 2 + r * (trDet + 2) + 28 * (p1.2.2 - q') ∧ cy ≤ 2 + r * (trDet + 2) + 28 * (p1.2.2 - q') ∧
            (code = 0 →
              st'.pc = pcAt (pb + 112) ∧
              TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + (r + 1)) q' isHeavy st' ∧
              PhaseRegs isHeavy pEnd pIdx s0Fp32 n1TblPtr (curEpoch + (r + 1)) m k outPtr db sb st') ∧
            (code = 1 →
              st'.pc = pcAt (pb + 117) ∧ st'.getReg .x10 = 1#64 ∧
              HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec st' outPtr k)) ∧
            (code = 2 → st'.pc = pcAt (pb + 117) ∧ st'.getReg .x10 = 2#64) ∧
            (code = 0 ∨ code = 1 ∨ code = 2) := by
      intro p1 hp1
      obtain ⟨_, _, _, _, hq1, _, _, hc0, hc1, hc2, hcd⟩ := hsupp1 p1 hp1
      rcases hcd with h0 | h1 | h2
      · -- `code = 0`: execute `[106..107]` (`trialRem -= 1`, `BNE x9, x0, 46`)!
        obtain ⟨hpc106, hInv1, hR1⟩ := hc0 h0
        dsimp only [contMdl]; rw [h0]; simp only [↓reduceIte]
        obtain ⟨u0, ru0, hpc107, hm0, hx9_0, hr0⟩ :=
          step_addi_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 110) (by rw [runPhaseCode_length]; decide) hpc106) hpc106 (by decide)
        have hx9_eq : u0.getReg .x9 = BitVec.ofNat 64 r := by
          rw [hx9_0, hR1.2.1]
          have hm1bv : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
          rw [hm1bv, bv64_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
          rw [show r + 1 + (2 ^ 64 - 1) = r + 2 ^ 64 by omega, Nat.add_mod_right]
        cases r with
        | zero =>
          obtain ⟨u1, ru1, hpc108, hm1', hr1⟩ :=
            step_bne_nt_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 111) (by rw [runPhaseCode_length]; decide) hpc107) hpc107
              (by rw [hx9_eq, getReg_x0])
          have hJ := joint_of_guardedRuns (0, p1.2.2) (ru0.thenDo ru1)
          refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
          have hmu1 : u1.mem = p1.1.1.mem := hm1'.trans hm0
          have hInvU1 : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + 1) p1.2.2 isHeavy u1 :=
            trialMemInv_update hInv1
              (fun _ _ => by unfold rdW MachineState.getMem; rw [hmu1])
              (by unfold rdW MachineState.getMem; rw [hmu1]; exact hInv1.hQcnt)
              (regionCEpochsLe_of_nonArena hm40 (by omega) hInv1.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmu1])
          refine ⟨MemExcept.of_mem_eq hmu1 _, by unfold rdW MachineState.getMem; rw [hmu1],
            fun rr _ _ h9 _ => (hr1 rr).trans (hr0 rr h9), le_refl _, by omega, by omega,
            fun _ => ⟨hpc108, hInvU1,
              (hr1 .x8).trans ((hr0 .x8 (by decide)).trans hR1.1),
              (hr1 .x18).trans ((hr0 .x18 (by decide)).trans hR1.2.2.1),
              (hr1 .x19).trans ((hr0 .x19 (by decide)).trans hR1.2.2.2.1),
              (hr1 .x20).trans ((hr0 .x20 (by decide)).trans hR1.2.2.2.2.1),
              (hr1 .x21).trans ((hr0 .x21 (by decide)).trans hR1.2.2.2.2.2.1),
              (hr1 .x22).trans ((hr0 .x22 (by decide)).trans hR1.2.2.2.2.2.2.1),
              (hr1 .x23).trans ((hr0 .x23 (by decide)).trans hR1.2.2.2.2.2.2.2.1),
              (hr1 .x24).trans ((hr0 .x24 (by decide)).trans hR1.2.2.2.2.2.2.2.2.1),
              (hr1 .x25).trans ((hr0 .x25 (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.1),
              (hr1 .x26).trans ((hr0 .x26 (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.2.1),
              (hr1 .x27).trans ((hr0 .x27 (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.2.2)⟩,
            (fun h => by cases h), (fun h => by cases h), Or.inl rfl⟩
        | succ r' =>
          obtain ⟨u1, ru1, hpc46', hm1', hr1⟩ :=
            step_bne_taken_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 111) (by rw [runPhaseCode_length]; decide) hpc107) hpc107
              (by rw [hx9_eq, getReg_x0]; intro h; have := congrArg BitVec.toNat h
                  rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega)
              (pcAt_br_tl pb rfl (by decide) (by decide))
          have hmu1 : u1.mem = p1.1.1.mem := hm1'.trans hm0
          have hInvU1 : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + 1) p1.2.2 isHeavy u1 :=
            trialMemInv_update hInv1
              (fun _ _ => by unfold rdW MachineState.getMem; rw [hmu1])
              (by unfold rdW MachineState.getMem; rw [hmu1]; exact hInv1.hQcnt)
              (regionCEpochsLe_of_nonArena hm40 (by omega) hInv1.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmu1])
          have hRU1 : TrialLoopRegs isHeavy (r' + 1) pEnd pIdx s0Fp32 n1TblPtr (curEpoch + 1) m k outPtr db sb u1 :=
            ⟨(hr1 .x8).trans ((hr0 .x8 (by decide)).trans hR1.1), (hr1 .x9).trans hx9_eq,
             (hr1 .x18).trans ((hr0 .x18 (by decide)).trans hR1.2.2.1),
             (hr1 .x19).trans ((hr0 .x19 (by decide)).trans hR1.2.2.2.1),
             (hr1 .x20).trans ((hr0 .x20 (by decide)).trans hR1.2.2.2.2.1),
             (hr1 .x21).trans ((hr0 .x21 (by decide)).trans hR1.2.2.2.2.2.1),
             (hr1 .x22).trans ((hr0 .x22 (by decide)).trans hR1.2.2.2.2.2.2.1),
             (hr1 .x23).trans ((hr0 .x23 (by decide)).trans hR1.2.2.2.2.2.2.2.1),
             (hr1 .x24).trans ((hr0 .x24 (by decide)).trans hR1.2.2.2.2.2.2.2.2.1),
             (hr1 .x25).trans ((hr0 .x25 (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.1),
             (hr1 .x26).trans ((hr0 .x26 (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.2.1),
             (hr1 .x27).trans ((hr0 .x27 (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.2.2)⟩
          obtain ⟨jR, hrcR, hpeqR, hsuppR⟩ := ih (curEpoch + 1) p1.2.2 u1 (by omega) (by omega) hInvU1 hpc46' hRU1
          have hPre := joint_det_pre_ex (ru0.thenDo ru1) hrcR hpeqR
          refine ⟨_, hPre.1.mono (by omega) (by omega), hPre.2.1, fun res hres => ?_⟩
          obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
          have hsp := hsuppR q0 hq0
          rw [h1eq, h2eq, hsteq, hcyeq]
          refine ⟨(MemExcept.of_mem_eq hmu1 _).trans hsp.1,
            hsp.2.1.trans (by unfold rdW MachineState.getMem; rw [hmu1]),
            fun rr hrr h1' h9' h22' => (hsp.2.2.1 rr hrr h1' h9' h22').trans ((hr1 rr).trans (hr0 rr h9')),
            hsp.2.2.2.1, by omega, by omega,
            fun h0' => by
              have h := hsp.2.2.2.2.2.2.1 h0'
              rw [show curEpoch + 1 + (r' + 1) = curEpoch + (r' + 1 + 1) by omega] at h; exact h,
            hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2⟩
      · -- `code = 1`: already at `pb + 117` (`0` steps)!
        dsimp only [contMdl]; rw [h1]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have hJ := joint_of_guardedRuns p1.2 (GuardedRuns.zero regs image p1.1.1)
        refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
        exact ⟨MemExcept.refl _ _, rfl, (fun _ _ _ _ _ => rfl), le_refl _, by omega, by omega,
          (fun h => by rw [h1] at h; cases h), (fun _ => hc1 h1), (fun h => by rw [h1] at h; cases h), Or.inr (Or.inl h1)⟩
      · -- `code = 2`: already at `pb + 117` (`0` steps)!
        dsimp only [contMdl]; rw [h2]; simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
        have hJ := joint_of_guardedRuns p1.2 (GuardedRuns.zero regs image p1.1.1)
        refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
        exact ⟨MemExcept.refl _ _, rfl, (fun _ _ _ _ _ => rfl), le_refl _, by omega, by omega,
          (fun h => by rw [h2] at h; cases h), (fun h => by rw [h2] at h; cases h), (fun _ => hc2 h2), Or.inr (Or.inr h2)⟩
    let pick1 (st1 : State) (r1 : Nat × Nat) : ProbComp ((State × Nat × Nat) × (Nat × Nat)) :=
      if h : ∃ p1 ∈ support j1, p1.1.1 = st1 ∧ p1.2 = r1 then (hAfter1 h.choose h.choose_spec.1).choose
      else pure ((st1, 0, 0), r1)
    have hmul0 : (r + 1) * (trDet + 2) = trDet + 2 + r * (trDet + 2) := by ring
    have hB := joint_bind_tight (regions := regs) (image := image)
      (stTot := (r + 1) * (trDet + 2) + 28 * q) (cyTot := (r + 1) * (trDet + 2) + 28 * q)
      (st2 := fun _ r1 => 2 + r * (trDet + 2) + 28 * r1.2)
      (cy2 := fun _ r1 => 2 + r * (trDet + 2) + 28 * r1.2)
      (joint2 := pick1) (mdl2 := contMdl)
      hrc1 (by omega) hpeq1
      (fun p1 hp1 => by
        have hex : ∃ p0 ∈ support j1, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
        dsimp only [pick1]; simp only [hex, ↓reduceDIte]
        have hsp := (hAfter1 hex.choose hex.choose_spec.1).choose_spec.1
        have h1 := Eq.mp (congrArg (fun x => RandCps image (some regs) x _ (2 + r * (trDet + 2) + 28 * hex.choose.2.2) (2 + r * (trDet + 2) + 28 * hex.choose.2.2)) hex.choose_spec.2.1) hsp
        exact Eq.mp (congrArg (fun m => RandCps image (some regs) p1.1.1 _ (2 + r * (trDet + 2) + 28 * m.2) (2 + r * (trDet + 2) + 28 * m.2)) hex.choose_spec.2.2) h1)
      (fun p1 hp1 => by
        have hex : ∃ p0 ∈ support j1, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
        dsimp only [pick1]; simp only [hex, ↓reduceDIte]
        have hpe := (hAfter1 hex.choose hex.choose_spec.1).choose_spec.2.1
        exact Eq.mp (congrArg (fun m => ProbEq _ (contMdl m)) hex.choose_spec.2.2) hpe)
      (fun p1 hp1 => by
        obtain ⟨_, _, _, _, hq1, hst1, hcy1, _⟩ := hsupp1 p1 hp1
        have hmul : (r + 1) * (trDet + 2) = trDet + 2 + r * (trDet + 2) := by ring
        exact ⟨by omega, by omega⟩)
    refine ⟨_, hB.1, hB.2.1, fun res hres => ?_⟩
    obtain ⟨p1, hp1, r2, hr2, rfl⟩ := hB.2.2 res hres
    have hex : ∃ p0 ∈ support j1, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
    dsimp only [pick1] at hr2; simp only [hex, ↓reduceDIte] at hr2
    have hsp1 := hsupp1 p1 hp1
    have hsp2 := (hAfter1 hex.choose hex.choose_spec.1).choose_spec.2.2 r2 hr2
    have hme2 : MemExcept p1.1.1 r2.1.1 (PhaseWritten sb outPtr m k) :=
      Eq.mp (congrArg (fun x => MemExcept x r2.1.1 (PhaseWritten sb outPtr m k)) hex.choose_spec.2.1) hsp2.1
    have hRa2 : rdW r2.1.1 (sb + OFF_TRIAL_RA) = rdW p1.1.1 (sb + OFF_TRIAL_RA) :=
      Eq.mp (congrArg (fun x => rdW r2.1.1 (sb + OFF_TRIAL_RA) = rdW x (sb + OFF_TRIAL_RA)) hex.choose_spec.2.1) hsp2.2.1
    have hsav2 : ∀ rr, IsCalleeSaved rr → rr ≠ .x1 → rr ≠ .x9 → rr ≠ .x22 → r2.1.1.getReg rr = p1.1.1.getReg rr :=
      fun rr hrr h1' h9' h22' => (hsp2.2.2.1 rr hrr h1' h9' h22').trans (congrArg (fun st => st.getReg rr) hex.choose_spec.2.1)
    have hq2 : r2.2.2 ≤ p1.2.2 := by rw [← hex.choose_spec.2.2]; exact hsp2.2.2.2.1
    have hst2 : r2.1.2.1 ≤ 2 + r * (trDet + 2) + 28 * (p1.2.2 - r2.2.2) := by rw [← hex.choose_spec.2.2]; exact hsp2.2.2.2.2.1
    have hcy2 : r2.1.2.2 ≤ 2 + r * (trDet + 2) + 28 * (p1.2.2 - r2.2.2) := by rw [← hex.choose_spec.2.2]; exact hsp2.2.2.2.2.2.1
    have hmul : (r + 1) * (trDet + 2) = trDet + 2 + r * (trDet + 2) := by ring
    dsimp only
    exact ⟨hsp1.1.trans hme2, hRa2.trans hsp1.2.1,
      fun rr hrr h1' h9' h22' => (hsav2 rr hrr h1' h9' h22').trans (hsp1.2.2.1 rr hrr h1' h22'),
      hq2.trans hsp1.2.2.2.2.1, by omega, by omega,
      hsp2.2.2.2.2.2.2.1, hsp2.2.2.2.2.2.2.2.1, hsp2.2.2.2.2.2.2.2.2.1, hsp2.2.2.2.2.2.2.2.2.2⟩
-- =====================================================================
-- Section 3: Per-Prime Setup `[9..45]` (`runPhase_primeSetup_spec`)
-- =====================================================================
/-- Deterministic per-prime setup (`runPhaseCode [9..45]`, `≤ 140` cycles):
unpacks `prothPrimeTable[pIdx]` → `OFF_P_LIMBS` + `OFF_S_P_SHIFT`, computes `sTopSq` → `OFF_S_TOP_SQ`,
sets `(n1Out, n1In) := phaseN1Schedule m isHeavy isScaleA pIdx`, and sets `x9 := 10`. -/
private theorem runPhase_primeSetup_spec {p k : Nat} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    {basis : Basis k} (hS : TrialLoopAllSlices image myBase B)
    (C : Step0Step1Contract p k image B basis)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    {m pEnd pIdx s0Fp32 detSqFp32 curEpoch q : Nat} {isHeavy isScaleA : Bool}
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hpIdx : pIdx < 144)
    (hModeOk : isHeavy = false →
      (isScaleA = true → 64 ≤ m ∧ pIdx < (dimParams m).nScaleAPrimes) ∧ (isScaleA = false → pIdx < 18))
    (hs0Lo : 2 ^ 32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    {s : State}
    (hInv : PhaseMemInv C m detSqFp32 curEpoch q s)
    (hLvl : LevelTableValid s (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 m isHeavy)
    (hpc : s.pc = pcAt (myBase + TRIAL_OFF_PHASE + 9))
    (hR : PhaseRegs isHeavy pEnd pIdx s0Fp32 (phaseN1TablePtr (Riscv.dataBase image) m isHeavy isScaleA)
            curEpoch m k (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1
            (Riscv.dataBase image) (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 s) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let outPtr := regs.output.1
    let n1 := phaseN1Schedule m isHeavy isScaleA pIdx
    ∃ sf : State, GuardedRunsLe regs image s sf 140 140 ∧
      sf.pc = pcAt (myBase + TRIAL_OFF_PHASE + 46) ∧
      MemExcept s sf (PhaseWritten sb outPtr m k) ∧
      rdW sf (sb + OFF_TRIAL_RA) = rdW s (sb + OFF_TRIAL_RA) ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x9 → sf.getReg r = s.getReg r) ∧
      TrialMemInv C m pIdx s0Fp32 detSqFp32 n1.1 n1.2 curEpoch q isHeavy sf ∧
      TrialLoopRegs isHeavy 18 pEnd pIdx s0Fp32 (phaseN1TablePtr (Riscv.dataBase image) m isHeavy isScaleA)
        curEpoch m k outPtr (Riscv.dataBase image) sb sf := by
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1
  set outPtr := regs.output.1
  set db := Riscv.dataBase image
  set pb := myBase + TRIAL_OFF_PHASE
  have hdataLen : image.data.length ≤ MAX_DATA_BYTES := by rw [hdata]; exact fullRodata_length_le
  have hval := dimensionLayoutValid_all himg hdataLen hk hkp hp
  have hfit := arena_fits_scratch himg hk hkp hp hm40 (by omega)
  have hSbArenaDb : sb + REGION_C_OFF + arenaTotalBytes m ≤ db := by
    have h1 := hval.2.2; dsimp only [sb, db, regs] at h1 ⊢; omega
  have hSbDb : sb + REGION_C_OFF ≤ db := by omega
  have hDbLt : db < 2 ^ 64 := by
    have h3 : 0 < image.data.length := by rw [hdata, fullRodata_length]; decide
    unfold db Riscv.dataBase MEMORY_BYTES; omega
  have hDb64 : db ≤ 2 ^ 64 := hDbLt.le
  have hArenaEnd : sb + REGION_C_OFF + arenaTotalBytes m < 2 ^ 64 := lt_of_le_of_lt hSbArenaDb hDbLt
  have hmk32 : 32 * m * k ≤ 135200 := by
    have h1 : m * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) (by omega)
    calc 32 * m * k = 32 * (m * k) := Nat.mul_assoc 32 m k
      _ ≤ 32 * (65 * 65) := Nat.mul_le_mul_left 32 h1
      _ = 135200 := by decide
  have hRoBuf : BufOk regs image db RODATA_TOTAL_WORDS false := by
    have := bufOk_fullRodata (image := image) (p := p) (k := k) hdata (off := 0) (L := RODATA_TOTAL_WORDS)
      (by decide) (by decide)
    simpa only [Nat.add_zero] using this
  have hPBuf : BufOk regs image (sb + OFF_P_LIMBS) 4 true :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_P_LIMBS; decide)
      (by unfold OFF_P_LIMBS REGION_C_OFF; omega)
  have hSpBuf : BufOk regs image (sb + OFF_S_P_SHIFT) 1 true :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_S_P_SHIFT; decide)
      (by unfold OFF_S_P_SHIFT REGION_C_OFF; omega)
  have hSTopBuf : BufOk regs image (sb + OFF_S_TOP_SQ) 2 true :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_S_TOP_SQ; decide)
      (by unfold OFF_S_TOP_SQ REGION_C_OFF; omega)
  have hDetBuf : BufOk regs image sb 2 false := by
    have := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (off := 0) (words := 2) (w := false)
      (by decide) (by unfold REGION_C_OFF; omega)
    simpa only [Nat.add_zero] using this
  have hLvlBuf : BufOk regs image (sb + OFF_LEVEL_DESC) 8 true :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_LEVEL_DESC; decide)
      (by unfold OFF_LEVEL_DESC REGION_C_OFF; omega)
  set e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)
  have heBd := prothTable_entry_bounds ⟨pIdx, hpIdx⟩
  dsimp only at heBd
  set sp := Nat.log2 e.val - 3
  set pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
  set sTopSq := computeSTopSqModel pFp32 s0Fp32 detSqFp32
  -- 1. `[9..14]`: load `packProthWord e` and call `unpackProth`
  obtain ⟨a0, ra0, hpca0, hma0, hx5_a0, hra0⟩ :=
    step_slli_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 9) (by rw [runPhaseCode_length]; decide) hpc) hpc (by decide)
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 10) (by rw [runPhaseCode_length]; decide) hpca0) hpca0 (by decide)
  have hx5_a1eq : a1.getReg .x5 = BitVec.ofNat 64 (db + 8 * pIdx) := by
    rw [hx5_a1, hra0 .x26 (by decide), hR.2.2.2.2.2.2.2.2.2.1, hx5_a0, hR.2.2.1, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 11) (by rw [runPhaseCode_length]; decide) hpca1) hpca1 hRoBuf
      (i := pIdx) (by unfold RODATA_TOTAL_WORDS; omega) (by rw [hx5_a1eq, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 12) (by rw [runPhaseCode_length]; decide) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 13) (by rw [runPhaseCode_length]; decide) hpca3) hpca3 (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx1_a5, hra5⟩ :=
    step_jal_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 14) (by rw [runPhaseCode_length]; decide) hpca4) hpca4
      (pcAt_jl_abs_tl (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hS.hSmall.2.2.2.2.1) (by decide)
  have ra05 := ((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5
  have hma5 : a5.mem = s.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))
  have hsav_a5 : ∀ r, IsBabaiSaved r → r ≠ .x1 → a5.getReg r = s.getReg r := fun r hr h1 => by
    have hne := isBabaiSaved_ne_tl hr
    exact (hra5 r h1).trans ((hra4 r hne.2.2.2.2.1).trans ((hra3 r hne.2.2.2.2.1).trans
      ((hra2 r hne.2.2.2.1).trans ((hra1 r hne.1).trans (hra0 r hne.1)))))
  obtain ⟨uP, ruP, hpcuP, hmouP, hPVal, hP3, hx10_uP, hx11_uP, hpLo, hpHi, hsav_uP⟩ :=
    unpackProth_spec (regions := regs) (e := e) (ret := pb + 15) hS.hUnpackProth hPBuf
      heBd.1 heBd.2.1 heBd.2.2.1 heBd.2.2.2.1 heBd.2.2.2.2.1
      (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hpca5 (by rw [hx1_a5])
      (by rw [hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hx10_a2]
          have hproth := (rodata_proth_read hInv.hRo hpIdx).1
          rw [RODATA_OFF_PROTH, Nat.add_zero] at hproth
          have hm1' : rdW a1 (db + 8 * pIdx) = rdW s (db + 8 * pIdx) := by unfold rdW MachineState.getMem; rw [hma1, hma0]
          exact hm1'.trans hproth)
      (by rw [hra5 .x11 (by decide), hx11_a4, hra3 .x27 (by decide), hra2 .x27 (by decide),
              hra1 .x27 (by decide), hra0 .x27 (by decide), hR.2.2.2.2.2.2.2.2.2.2, hx11_a3, trial_lui_464, bv64_add])
  have hsav_uP_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → uP.getReg r = s.getReg r := fun r hr h1 =>
    (hsav_uP r hr).trans (hsav_a5 r hr h1)
  -- 2. `[15..26]`: store `s_p`, call `computeSTopSq`, store `sTopSqLo/Hi`
  obtain ⟨b0, rb0, hpcb0, hmb0, hx5_b0, hrb0⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 15) (by rw [runPhaseCode_length]; decide) hpcuP) hpcuP (by decide)
  obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 16) (by rw [runPhaseCode_length]; decide) hpcb0) hpcb0 (by decide)
  have hx5_b1eq : b1.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
    rw [hx5_b1, hrb0 .x27 (by decide), hsav_uP_s .x27 (by decide) (by decide), hR.2.2.2.2.2.2.2.2.2.2, hx5_b0, trial_lui_465, bv64_add]
  obtain ⟨b2, rb2, hpcb2, hspW, hoth_b2, hrb2⟩ :=
    step_sd_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 17) (by rw [runPhaseCode_length]; decide) hpcb1) hpcb1 hSpBuf
      (i := 0) (by decide) (by rw [hx5_b1eq, ← bv64_add, BitVec.add_assoc, trial_add_465_sp, Nat.mul_zero, Nat.add_zero, bv64_add])
  obtain ⟨b3, rb3, hpcb3, hmb3, hx10_b3, hrb3⟩ :=
    step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 18) (by rw [runPhaseCode_length]; decide) hpcb2) hpcb2 (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ :=
    step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 19) (by rw [runPhaseCode_length]; decide) hpcb3) hpcb3 (by decide)
  have hx27_b4 : b4.getReg .x27 = BitVec.ofNat 64 sb :=
    (hrb4 .x27 (by decide)).trans ((hrb3 .x27 (by decide)).trans ((hrb2 .x27).trans
      ((hrb1 .x27 (by decide)).trans ((hrb0 .x27 (by decide)).trans ((hsav_uP_s .x27 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.2)))))
  obtain ⟨b5, rb5, hpcb5, hmb5, hx12_b5, hrb5⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 20) (by rw [runPhaseCode_length]; decide) hpcb4) hpcb4 hDetBuf
      (i := 0) (by decide) (by rw [hx27_b4, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨b6, rb6, hpcb6, hmb6, hx13_b6, hrb6⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 21) (by rw [runPhaseCode_length]; decide) hpcb5) hpcb5 hDetBuf
      (i := 1) (by decide) (by rw [hrb5 .x27 (by decide), hx27_b4, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨b7, rb7, hpcb7, hmb7, hx1_b7, hrb7⟩ :=
    step_jal_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 22) (by rw [runPhaseCode_length]; decide) hpcb6) hpcb6
      (pcAt_jl_abs_tl (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hS.hSmall.2.2.2.2.2.1) (by decide)
  have rb07 := ((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7
  have hmb7_b2 : b7.mem = b2.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans hmb3)))
  have hsav_b7 : ∀ r, IsBabaiSaved r → r ≠ .x1 → b7.getReg r = s.getReg r := fun r hr h1 => by
    have hne := isBabaiSaved_ne_tl hr
    exact (hrb7 r h1).trans ((hrb6 r hne.2.2.2.2.2.2.1).trans ((hrb5 r hne.2.2.2.2.2.1).trans
      ((hrb4 r hne.2.2.2.2.1).trans ((hrb3 r hne.2.2.2.1).trans ((hrb2 r).trans
        ((hrb1 r hne.1).trans ((hrb0 r hne.1).trans (hsav_uP_s r hr h1))))))))
  have hSpMem_b2 : rdW b2 (sb + OFF_S_P_SHIFT) = BitVec.ofNat 64 sp := by
    rw [show sb + OFF_S_P_SHIFT = sb + OFF_S_P_SHIFT + 8 * 0 by omega, hspW,
        hrb1 .x10 (by decide), hrb0 .x10 (by decide), hx10_uP]
  have hb2_pres : ∀ a, a < 2 ^ 64 →
      (a < sb + OFF_P_LIMBS ∨ sb + OFF_P_LIMBS + 32 ≤ a) →
      (a < sb + OFF_S_P_SHIFT ∨ sb + OFF_S_P_SHIFT + 8 ≤ a) →
      rdW b2 a = rdW s a := fun a ha h1 h2 => by
    rw [hoth_b2 a ha (by rcases h2 with h2 | h2 <;> omega)]
    have hEq1 : rdW b1 a = rdW uP a := by unfold rdW MachineState.getMem; rw [hmb1, hmb0]
    rw [hEq1, hmouP a ha h1]; unfold rdW MachineState.getMem; rw [hma5]
  obtain ⟨cS, rcS, hpccS, hmcS, hx10_cS, hx11_cS, _, hsav_cS⟩ :=
    computeSTopSq_spec (regions := regs) (pFp32 := pFp32) (s0Fp32 := s0Fp32) (detSqFp32 := detSqFp32)
      (ret := pb + 23) hS.hComputeSTop hpHi (by split_ifs at hs0Hi <;> omega) hdetHi
      (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hpcb7 (by rw [hx1_b7])
      (by rw [hrb7 .x10 (by decide), hrb6 .x10 (by decide), hrb5 .x10 (by decide), hrb4 .x10 (by decide),
              hx10_b3, hrb2 .x11, hrb1 .x11 (by decide), hrb0 .x11 (by decide), hx11_uP])
      (by rw [hrb7 .x11 (by decide), hrb6 .x11 (by decide), hrb5 .x11 (by decide), hx11_b4,
              hrb3 .x20 (by decide), hrb2 .x20, hrb1 .x20 (by decide), hrb0 .x20 (by decide),
              hsav_uP_s .x20 (by decide) (by decide), hR.2.2.2.1])
      (by rw [hrb7 .x12 (by decide), hrb6 .x12 (by decide), hx12_b5, Nat.mul_zero]
          unfold rdW MachineState.getMem; rw [hmb4, hmb3]
          exact (hb2_pres _ (by unfold REGION_C_OFF at *; omega) (by unfold OFF_P_LIMBS; omega) (by unfold OFF_S_P_SHIFT; omega)).trans hInv.hDetLo)
      (by rw [hrb7 .x13 (by decide), hx13_b6]
          unfold rdW MachineState.getMem; rw [hmb5, hmb4, hmb3]
          exact (hb2_pres _ (by unfold REGION_C_OFF at *; omega) (by unfold OFF_P_LIMBS; omega) (by unfold OFF_S_P_SHIFT; omega)).trans hInv.hDetHi)
  obtain ⟨c0, rc0, hpcc0, hmc0, hx5_c0, hrc0⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 23) (by rw [runPhaseCode_length]; decide) hpccS) hpccS (by decide)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 24) (by rw [runPhaseCode_length]; decide) hpcc0) hpcc0 (by decide)
  have hx5_c1eq : c1.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
    rw [hx5_c1, hrc0 .x27 (by decide), hsav_cS .x27 (by decide), hsav_b7 .x27 (by decide) (by decide),
        hR.2.2.2.2.2.2.2.2.2.2, hx5_c0, trial_lui_465, bv64_add]
  obtain ⟨c2, rc2, hpcc2, hstLoW, hoth_c2, hrc2⟩ :=
    step_sd_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 25) (by rw [runPhaseCode_length]; decide) hpcc1) hpcc1 hSTopBuf
      (i := 0) (by decide) (by rw [hx5_c1eq, ← bv64_add, BitVec.add_assoc, trial_add_465_stop0, Nat.mul_zero, Nat.add_zero, bv64_add])
  obtain ⟨c3, rc3, hpcc3, hstHiW, hoth_c3, hrc3⟩ :=
    step_sd_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 26) (by rw [runPhaseCode_length]; decide) hpcc2) hpcc2 hSTopBuf
      (i := 1) (by decide) (by rw [hrc2 .x5, hx5_c1eq, ← bv64_add, BitVec.add_assoc, trial_add_465_stop1, bv64_add]; exact congrArg (BitVec.ofNat 64) (by omega))
  have rc03 := ((rc0.thenDo rc1).thenDo rc2).thenDo rc3
  have hsav_c3 : ∀ r, IsBabaiSaved r → r ≠ .x1 → c3.getReg r = s.getReg r := fun r hr h1 =>
    (hrc3 r).trans ((hrc2 r).trans ((hrc1 r (isBabaiSaved_ne_tl hr).1).trans
      ((hrc0 r (isBabaiSaved_ne_tl hr).1).trans ((hsav_cS r hr).trans (hsav_b7 r hr h1)))))
  have hc3_pres : ∀ a, a < 2 ^ 64 →
      (a < sb + OFF_P_LIMBS ∨ sb + OFF_P_LIMBS + 32 ≤ a) →
      (a < sb + OFF_S_P_SHIFT ∨ sb + OFF_S_P_SHIFT + 24 ≤ a) →
      rdW c3 a = rdW s a := fun a ha h1 h2 => by
    rw [hoth_c3 a ha (by unfold OFF_S_P_SHIFT OFF_S_TOP_SQ at *; omega),
        hoth_c2 a ha (by unfold OFF_S_P_SHIFT OFF_S_TOP_SQ at *; omega)]
    unfold rdW MachineState.getMem; rw [hmc1, hmc0, hmcS, hmb7_b2]
    exact hb2_pres a ha h1 (by unfold OFF_S_P_SHIFT at *; omega)
  have hRo_c3 : RodataLoaded image c3 := ⟨hInv.hRo.1, fun idx hidx => by
    have hdb := fullRodata_dataBase_eq hInv.hRo.1; rw [fullRodataWords_length] at hidx
    have hgeDb : db ≤ Riscv.dataBase image + 8 * idx := Nat.le_add_right _ _
    exact (hc3_pres _ (by rw [hdb]; unfold RODATA_TOTAL_BYTES RODATA_TOTAL_WORDS at *; omega)
      (Or.inr (le_trans (by dsimp only [OFF_P_LIMBS, REGION_C_OFF]; omega : sb + OFF_P_LIMBS + 32 ≤ sb + REGION_C_OFF) (hSbDb.trans hgeDb)))
      (Or.inr (le_trans (by dsimp only [OFF_S_P_SHIFT, REGION_C_OFF]; omega : sb + OFF_S_P_SHIFT + 24 ≤ sb + REGION_C_OFF) (hSbDb.trans hgeDb)))).trans
      (hInv.hRo.2 idx (by rw [fullRodataWords_length]; exact hidx))⟩
  -- 3. `[27..45]`: compute `(n1Out, n1In)` and store at `OFF_LEVEL_DESC + 48/56`, set `x9 := 10`
  obtain ⟨d0, rd0, hpcd0, hmd0, hx5_d0, hrd0⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 27) (by rw [runPhaseCode_length]; decide) hpcc3) hpcc3 (by decide)
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 28) (by rw [runPhaseCode_length]; decide) hpcd0) hpcd0 (by decide)
  have hx5_d1eq : d1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) := by
    rw [hx5_d1, hrd0 .x27 (by decide), hsav_c3 .x27 (by decide) (by decide), hR.2.2.2.2.2.2.2.2.2.2, hx5_d0, trial_lui_462, bv64_add]
  have hmd1_c3 : d1.mem = c3.mem := hmd1.trans hmd0
  have hN1Setup : ∃ dN : State, GuardedRunsLe regs image d1 dN 10 10 ∧
      dN.pc = pcAt (pb + 43) ∧ dN.mem = c3.mem ∧
      dN.getReg .x5 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) ∧
      dN.getReg .x6 = BitVec.ofNat 64 (phaseN1Schedule m isHeavy isScaleA pIdx).1 ∧
      dN.getReg .x7 = BitVec.ofNat 64 (phaseN1Schedule m isHeavy isScaleA pIdx).2 ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → dN.getReg r = s.getReg r) := by
    cases isHeavy with
    | false =>
      have hMod := hModeOk rfl
      obtain ⟨l0, rl0, hpcl0, hml0, hrl0⟩ :=
        step_bne_nt_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 29) (by rw [runPhaseCode_length]; decide) hpcd1) hpcd1
          (by rw [hrd1 .x8 (by decide), hrd0 .x8 (by decide), hsav_c3 .x8 (by decide) (by decide), hR.1, getReg_x0]; rfl)
      obtain ⟨l1, rl1, hpcl1, hml1, hx6_l1, hrl1⟩ :=
        step_li12_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 30) (by rw [runPhaseCode_length]; decide) hpcl0) hpcl0 (by decide)
      obtain ⟨l2, rl2, hpcl2, hml2, hx7_l2, hrl2⟩ :=
        step_slli_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 31) (by rw [runPhaseCode_length]; decide) hpcl1) hpcl1 (by decide)
      obtain ⟨l3, rl3, hpcl3, hml3, hx7_l3, hrl3⟩ :=
        step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 32) (by rw [runPhaseCode_length]; decide) hpcl2) hpcl2 (by decide)
      have hx7_l3eq : l3.getReg .x7 = BitVec.ofNat 64 (phaseN1TablePtr db m false isScaleA + 8 * pIdx) := by
        rw [hx7_l3, hrl2 .x21 (by decide), hrl1 .x21 (by decide), hrl0 .x21, hrd1 .x21 (by decide),
            hrd0 .x21 (by decide), hsav_c3 .x21 (by decide) (by decide), hR.2.2.2.2.1,
            hx7_l2, hrl1 .x19 (by decide), hrl0 .x19, hrd1 .x19 (by decide), hrd0 .x19 (by decide),
            hsav_c3 .x19 (by decide) (by decide), hR.2.2.1, slli3_eq_mul8 (by omega), bv64_add]
      have hN1Read : ∃ wIdx, wIdx < RODATA_TOTAL_WORDS ∧
          phaseN1TablePtr db m false isScaleA + 8 * pIdx = db + 8 * wIdx ∧
          rdW c3 (db + 8 * wIdx) = BitVec.ofNat 64 (phaseN1Schedule m false isScaleA pIdx).2 := by
        cases isScaleA with
        | true =>
          have ⟨hm64, hpA⟩ := hMod.1 rfl
          have hp9 : pIdx < 9 := by
            have hv := dimParams_all_valid ⟨m - 40, by omega⟩
            rw [show 40 + (m - 40) = m by omega] at hv; omega
          refine ⟨RODATA_WORD_SCALEA_N1 + (m - 64) * 9 + pIdx,
            by unfold RODATA_WORD_SCALEA_N1 RODATA_TOTAL_WORDS; omega,
            by unfold phaseN1TablePtr RODATA_OFF_SCALEA_N1 RODATA_WORD_SCALEA_N1; simp only [Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩
          rw [show db + 8 * (RODATA_WORD_SCALEA_N1 + (m - 64) * 9 + pIdx) =
                Riscv.dataBase image + RODATA_OFF_SCALEA_N1 + 8 * ((m - 64) * 9 + pIdx) by
                unfold db RODATA_OFF_SCALEA_N1 RODATA_WORD_SCALEA_N1; omega]
          exact rodata_scaleAN1_read hRo_c3 hm64 (by omega) hp9
        | false =>
          have hp18 := hMod.2 rfl
          refine ⟨RODATA_WORD_LIGHT_N1 + (m - 40) * 18 + pIdx,
            by unfold RODATA_WORD_LIGHT_N1 RODATA_TOTAL_WORDS; omega,
            by unfold phaseN1TablePtr RODATA_OFF_LIGHT_N1 RODATA_WORD_LIGHT_N1; simp only [Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩
          rw [show db + 8 * (RODATA_WORD_LIGHT_N1 + (m - 40) * 18 + pIdx) =
                Riscv.dataBase image + RODATA_OFF_LIGHT_N1 + 8 * ((m - 40) * 18 + pIdx) by
                unfold db RODATA_OFF_LIGHT_N1 RODATA_WORD_LIGHT_N1; omega]
          exact rodata_lightN1_read hRo_c3 hm40 (by omega) hp18
      obtain ⟨wIdx, hwIdxLt, hwAddr, hwVal⟩ := hN1Read
      obtain ⟨l4, rl4, hpcl4, hml4, hx7_l4, hrl4⟩ :=
        step_ld_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 33) (by rw [runPhaseCode_length]; decide) hpcl3) hpcl3 hRoBuf
          (i := wIdx) hwIdxLt (by rw [hx7_l3eq, sext12_zero, BitVec.add_zero, hwAddr]) (by decide)
      obtain ⟨l5, rl5, hpcl5, hml5, hrl5⟩ :=
        step_j_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 34) (by rw [runPhaseCode_length]; decide) hpcl4) hpcl4
          (pcAt_add_signExtend21_rel (base := pb) (fromIdx := 34) (toIdx := 43) (by decide) (by decide))
      have hml5_c3 : l5.mem = c3.mem := hml5.trans (hml4.trans (hml3.trans (hml2.trans (hml1.trans (hml0.trans hmd1_c3)))))
      refine ⟨l5, (GuardedRunsLe.of_exact (((((rl0.thenDo rl1).thenDo rl2).thenDo rl3).thenDo rl4).thenDo rl5)).mono
          (by decide) (by decide), hpcl5, hml5_c3,
        (hrl5 .x5).trans ((hrl4 .x5 (by decide)).trans ((hrl3 .x5 (by decide)).trans
          ((hrl2 .x5 (by decide)).trans ((hrl1 .x5 (by decide)).trans ((hrl0 .x5).trans hx5_d1eq))))),
        by rw [hrl5 .x6, hrl4 .x6 (by decide), hrl3 .x6 (by decide), hrl2 .x6 (by decide), hx6_l1]
           unfold phaseN1Schedule; cases isScaleA <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide,
        by rw [hrl5 .x7, hx7_l4]; unfold rdW MachineState.getMem
           rw [hml3, hml2, hml1, hml0, hmd1_c3]; exact hwVal,
        fun r hr h1 => by
          have hne := isBabaiSaved_ne_tl hr
          exact (hrl5 r).trans ((hrl4 r hne.2.2.1).trans ((hrl3 r hne.2.2.1).trans ((hrl2 r hne.2.2.1).trans
            ((hrl1 r hne.2.1).trans ((hrl0 r).trans ((hrd1 r hne.1).trans ((hrd0 r hne.1).trans (hsav_c3 r hr h1))))))))⟩
    | true =>
      obtain ⟨h0, rh0, hpch0, hmh0, hrh0⟩ :=
        step_bne_taken_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 29) (by rw [runPhaseCode_length]; decide) hpcd1) hpcd1
          (by rw [hrd1 .x8 (by decide), hrd0 .x8 (by decide), hsav_c3 .x8 (by decide) (by decide), hR.1, getReg_x0]; decide)
          (pcAt_br_tl pb rfl (by decide) (by decide))
      obtain ⟨h1, rh1, hpch1, hmh1, hx6_h1, hrh1⟩ :=
        step_li12_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 35) (by rw [runPhaseCode_length]; decide) hpch0) hpch0 (by decide)
      obtain ⟨h2, rh2, hpch2, hmh2, hx7_h2, hrh2⟩ :=
        step_addi_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 36) (by rw [runPhaseCode_length]; decide) hpch1) hpch1 (by decide)
      obtain ⟨h3, rh3, hpch3, hmh3, hx28_h3, hrh3⟩ :=
        step_li12_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 37) (by rw [runPhaseCode_length]; decide) hpch2) hpch2 (by decide)
      obtain ⟨h4, rh4, hpch4, hmh4, hx7_h4, hrh4⟩ :=
        step_mul_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 38) (by rw [runPhaseCode_length]; decide) hpch3) hpch3 (by decide)
      obtain ⟨h5, rh5, hpch5, hmh5, hx28_h5, hrh5⟩ :=
        step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 39) (by rw [runPhaseCode_length]; decide) hpch4) hpch4 (by decide)
      obtain ⟨h6, rh6, hpch6, hmh6, hx7_h6, hrh6⟩ :=
        step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 40) (by rw [runPhaseCode_length]; decide) hpch5) hpch5 (by decide)
      obtain ⟨h7, rh7, hpch7, hmh7, hx7_h7, hrh7⟩ :=
        step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 41) (by rw [runPhaseCode_length]; decide) hpch6) hpch6 (by decide)
      have hx7_h7eq : h7.getReg .x7 = BitVec.ofNat 64 (db + 80 * (m - 40)) + (((BitVec.ofNat 20 2).zeroExtend 32 <<< 12).signExtend 64) := by
        have hm40bv : BitVec.ofNat 64 m + signExtend12 (BitVec.ofInt 12 (-40)) = BitVec.ofNat 64 (m - 40) := by
          have h1' : signExtend12 (BitVec.ofInt 12 (-40)) = BitVec.ofNat 64 (2 ^ 64 - 40) := by decide
          rw [h1', bv64_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
          rw [show m + (2 ^ 64 - 40) = (m - 40) + 2 ^ 64 by omega, Nat.add_mod_right]
        have hmul80 : BitVec.ofNat 64 (m - 40) * signExtend12 (BitVec.ofNat 12 80) = BitVec.ofNat 64 (80 * (m - 40)) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (signExtend12 (BitVec.ofNat 12 80)).toNat = 80 by decide]
          rw [Nat.mod_eq_of_lt (by omega : m - 40 < 2 ^ 64), Nat.mul_comm,
              Nat.mod_eq_of_lt (by omega : 80 * (m - 40) < 2 ^ 64)]
        rw [hx7_h7, hrh6 .x28 (by decide), hx28_h5, hx7_h6, hrh5 .x26 (by decide), hrh4 .x26 (by decide),
            hrh3 .x26 (by decide), hrh2 .x26 (by decide), hrh1 .x26 (by decide), hrh0 .x26,
            hrd1 .x26 (by decide), hrd0 .x26 (by decide), hsav_c3 .x26 (by decide) (by decide),
            hR.2.2.2.2.2.2.2.2.2.1, hrh5 .x7 (by decide), hx7_h4, hrh3 .x7 (by decide), hx7_h2,
            hrh1 .x23 (by decide), hrh0 .x23, hrd1 .x23 (by decide), hrd0 .x23 (by decide),
            hsav_c3 .x23 (by decide) (by decide), hR.2.2.2.2.2.2.1, hm40bv, hx28_h3, hmul80, bv64_add]
      obtain ⟨h8, rh8, hpch8, hmh8, hx7_h8, hrh8⟩ :=
        step_ld_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 42) (by rw [runPhaseCode_length]; decide) hpch7) hpch7 hRoBuf
          (i := RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 1) (by unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega)
          (by rw [hx7_h7eq, BitVec.add_assoc, trial_add_rodata_dp_n1h, bv64_add]
              congr 1; unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS; omega) (by decide)
      have hmh8_c3 : h8.mem = c3.mem :=
        hmh8.trans (hmh7.trans (hmh6.trans (hmh5.trans (hmh4.trans (hmh3.trans (hmh2.trans (hmh1.trans (hmh0.trans hmd1_c3))))))))
      refine ⟨h8, (GuardedRunsLe.of_exact ((((((((rh0.thenDo rh1).thenDo rh2).thenDo rh3).thenDo rh4).thenDo rh5).thenDo rh6).thenDo rh7).thenDo rh8)).mono
          (by decide) (by decide), hpch8, hmh8_c3,
        (hrh8 .x5 (by decide)).trans ((hrh7 .x5 (by decide)).trans ((hrh6 .x5 (by decide)).trans ((hrh5 .x5 (by decide)).trans
          ((hrh4 .x5 (by decide)).trans ((hrh3 .x5 (by decide)).trans ((hrh2 .x5 (by decide)).trans ((hrh1 .x5 (by decide)).trans
            ((hrh0 .x5).trans hx5_d1eq)))))))),
        by rw [hrh8 .x6 (by decide), hrh7 .x6 (by decide), hrh6 .x6 (by decide), hrh5 .x6 (by decide),
               hrh4 .x6 (by decide), hrh3 .x6 (by decide), hrh2 .x6 (by decide), hx6_h1]; rfl,
        by rw [hx7_h8]; unfold rdW MachineState.getMem
           rw [hmh7, hmh6, hmh5, hmh4, hmh3, hmh2, hmh1, hmh0, hmd1_c3]
           rw [show db + 8 * (RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 1) =
                 Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40) + 8 * 1 by
                 unfold db RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega]
           exact rodata_dimParams_read hRo_c3 hm40 (by omega) (wIdx := 1) (by decide),
        fun r hr h1 => by
          have hne := isBabaiSaved_ne_tl hr
          exact (hrh8 r hne.2.2.1).trans ((hrh7 r hne.2.2.1).trans ((hrh6 r hne.2.2.1).trans
            ((hrh5 r hne.2.2.2.2.2.2.2.2.2.2.2).trans ((hrh4 r hne.2.2.1).trans ((hrh3 r hne.2.2.2.2.2.2.2.2.2.2.2).trans
              ((hrh2 r hne.2.2.1).trans ((hrh1 r hne.2.1).trans ((hrh0 r).trans
                ((hrd1 r hne.1).trans ((hrd0 r hne.1).trans (hsav_c3 r hr h1)))))))))))⟩
  obtain ⟨dN, rdN, hpcdN, hmdN, hx5_dN, hx6_dN, hx7_dN, hsav_dN⟩ := hN1Setup
  obtain ⟨s0', rs0', hpcs0', hn1OutW, hoth_s0', hrs0'⟩ :=
    step_sd_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 43) (by rw [runPhaseCode_length]; decide) hpcdN) hpcdN hLvlBuf
      (i := 6) (by decide) (by rw [hx5_dN, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨s1', rs1', hpcs1', hn1InW, hoth_s1', hrs1'⟩ :=
    step_sd_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 44) (by rw [runPhaseCode_length]; decide) hpcs0') hpcs0' hLvlBuf
      (i := 7) (by decide) (by rw [hrs0' .x5, hx5_dN, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨sf, rsf, hpcsf, hmsf, hx9_sf, hrsf⟩ :=
    step_li12_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 45) (by rw [runPhaseCode_length]; decide) hpcs1') hpcs1' (by decide)
  have hAllRun : GuardedRunsLe regs image s sf 140 140 :=
    (((((((GuardedRunsLe.of_exact ra05).thenDo ruP).thenDo (GuardedRunsLe.of_exact rb07)).thenDo
      (GuardedRunsLe.of_exact rcS)).thenDo (GuardedRunsLe.of_exact (rc03.thenDo (rd0.thenDo rd1)))).thenDo rdN).thenDo
      (GuardedRunsLe.of_exact ((rs0'.thenDo rs1').thenDo rsf))).mono (by omega) (by omega)
  have hsf_pres : ∀ a, a < 2 ^ 64 →
      (a < sb + OFF_P_LIMBS ∨ sb + OFF_P_LIMBS + 32 ≤ a) →
      (a < sb + OFF_S_P_SHIFT ∨ sb + OFF_S_P_SHIFT + 24 ≤ a) →
      (a < sb + OFF_LEVEL_DESC + 48 ∨ sb + OFF_LEVEL_DESC + 64 ≤ a) →
      rdW sf a = rdW s a := fun a ha h1 h2 h3 => by
    have hEq0 : rdW sf a = rdW s1' a := by unfold rdW MachineState.getMem; rw [hmsf]
    rw [hEq0, hoth_s1' a ha (by omega), hoth_s0' a ha (by omega)]
    have hEq1 : rdW dN a = rdW c3 a := by unfold rdW MachineState.getMem; rw [hmdN]
    rw [hEq1]; exact hc3_pres a ha h1 h2
  have hsav_sf : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x9 → sf.getReg r = s.getReg r := fun r hr h1 h9 =>
    (hrsf r h9).trans ((hrs1' r).trans ((hrs0' r).trans (hsav_dN r hr h1)))
  have hPhaseSf : PhaseMemInv C m detSqFp32 curEpoch q sf :=
    phaseMemInv_update hInv
      (fun a ha => by
        have ha' : InRange a sb (sb + 16) ∨ InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * m * k) ∨
            InRange a (sb + OFF_T_SQ) (sb + OFF_T_SQ + 16) ∨ InRange a db (2 ^ 64) := ha
        have haLt : a < 2 ^ 64 := by
          rcases ha' with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact lt_of_lt_of_le h2 (by dsimp only [REGION_C_OFF] at *; omega)
          · exact lt_of_lt_of_le h2 (by dsimp only [OFF_B_ORIG, REGION_C_OFF] at *; omega)
          · exact lt_of_lt_of_le h2 (by dsimp only [OFF_T_SQ, REGION_C_OFF] at *; omega)
          · exact h2
        exact hsf_pres a haLt
          (by rcases ha' with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_P_LIMBS]; omega))
              · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_B_ORIG, OFF_P_LIMBS]; omega))
              · exact Or.inr (le_trans (by dsimp only [OFF_P_LIMBS, OFF_T_SQ]; omega) h1)
              · exact Or.inr (le_trans (by dsimp only [OFF_P_LIMBS, REGION_C_OFF]; omega : sb + OFF_P_LIMBS + 32 ≤ sb + REGION_C_OFF) (hSbDb.trans h1)))
          (by rcases ha' with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_S_P_SHIFT]; omega))
              · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_B_ORIG, OFF_S_P_SHIFT]; omega))
              · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_T_SQ, OFF_S_P_SHIFT]; omega))
              · exact Or.inr (le_trans (by dsimp only [OFF_S_P_SHIFT, REGION_C_OFF]; omega : sb + OFF_S_P_SHIFT + 24 ≤ sb + REGION_C_OFF) (hSbDb.trans h1)))
          (by rcases ha' with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_LEVEL_DESC]; omega))
              · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_B_ORIG, OFF_LEVEL_DESC]; omega))
              · exact Or.inr (le_trans (by dsimp only [OFF_LEVEL_DESC, OFF_T_SQ]; omega) h1)
              · exact Or.inr (le_trans (by dsimp only [OFF_LEVEL_DESC, REGION_C_OFF]; omega : sb + OFF_LEVEL_DESC + 64 ≤ sb + REGION_C_OFF) (hSbDb.trans h1))))
      (by have hq : ∀ off, off < 32 → rdW sf (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho =>
            hsf_pres _ (by dsimp only [OFF_QCNT256, REGION_C_OFF] at *; omega)
              (Or.inr (by dsimp only [OFF_P_LIMBS, OFF_QCNT256]; omega))
              (Or.inl (by dsimp only [OFF_S_P_SHIFT, OFF_QCNT256]; omega))
              (Or.inr (by dsimp only [OFF_LEVEL_DESC, OFF_QCNT256]; omega))
          dsimp only; rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hInv.hQcnt)
      (regionCEpochsLe_of_nonArena hm40 (by omega) hInv.hEpochs fun a h1 h2 => by
        have h1' : sb + REGION_C_OFF ≤ a := h1
        have h2' : a < sb + REGION_C_OFF + arenaTotalBytes m := h2
        exact hsf_pres a (lt_of_lt_of_le h2' (hSbArenaDb.trans hDb64))
          (Or.inr (le_trans (by dsimp only [OFF_P_LIMBS, REGION_C_OFF]; omega) h1'))
          (Or.inr (le_trans (by dsimp only [OFF_S_P_SHIFT, REGION_C_OFF]; omega) h1'))
          (Or.inr (le_trans (by dsimp only [OFF_LEVEL_DESC, REGION_C_OFF]; omega) h1')))
  have hLvlSf : LevelTableValid sf sb m isHeavy := by
    have hEq : ∀ a, sb + OFF_LEVEL_DESC ≤ a → a < sb + OFF_LEVEL_DESC + 48 ∨
        sb + OFF_LEVEL_DESC + 64 ≤ a ∧ a < sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES → rdW sf a = rdW s a := fun a h1 h2 =>
      hsf_pres a
        (by rcases h2 with h2 | ⟨_, h2⟩
            · exact lt_of_lt_of_le h2 (le_trans (show sb + OFF_LEVEL_DESC + 48 ≤ sb + REGION_C_OFF by dsimp only [OFF_LEVEL_DESC, REGION_C_OFF]; omega) (hSbDb.trans hDb64))
            · exact lt_of_lt_of_le h2 (le_trans (show sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES ≤ sb + REGION_C_OFF by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, REGION_C_OFF]; omega) (hSbDb.trans hDb64)))
        (Or.inl (by rcases h2 with h2 | ⟨_, h2⟩
                    · exact lt_of_lt_of_le h2 (show sb + OFF_LEVEL_DESC + 48 ≤ sb + OFF_P_LIMBS by dsimp only [OFF_LEVEL_DESC, OFF_P_LIMBS]; omega)
                    · exact lt_of_lt_of_le h2 (show sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES ≤ sb + OFF_P_LIMBS by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS]; omega)))
        (Or.inl (by rcases h2 with h2 | ⟨_, h2⟩
                    · exact lt_of_lt_of_le h2 (show sb + OFF_LEVEL_DESC + 48 ≤ sb + OFF_S_P_SHIFT by dsimp only [OFF_LEVEL_DESC, OFF_S_P_SHIFT]; omega)
                    · exact lt_of_lt_of_le h2 (show sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES ≤ sb + OFF_S_P_SHIFT by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_S_P_SHIFT]; omega)))
        (by rcases h2 with h2l | ⟨h2r, _⟩; exact Or.inl h2l; exact Or.inr h2r)
    have hs0 : ∀ off, off < 48 → rdW sf (sb + OFF_LEVEL_DESC + off) = rdW s (sb + OFF_LEVEL_DESC + off) := fun off ho =>
      hEq _ (by omega) (Or.inl (by omega))
    refine ⟨?_, fun l hl1 hlL => ?_⟩
    · rcases hLvl.1 with ⟨r0, r1, r2, r3, r4, r5⟩
      exact ⟨(hs0 0 (by decide)).trans r0, (hs0 8 (by decide)).trans r1,
             (hs0 16 (by decide)).trans r2, (hs0 24 (by decide)).trans r3,
             (hs0 32 (by decide)).trans r4, (hs0 40 (by decide)).trans r5⟩
    · have hL13 : l ≤ 13 := by cases isHeavy <;> simp only [towerLevels, Bool.false_eq_true, ↓reduceIte] at hlL <;> omega
      rcases hLvl.2 l hl1 hlL with ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
      have hs : ∀ off, off < 64 → rdW sf (levelSlotAddr sb l + off) = rdW s (levelSlotAddr sb l + off) := fun off ho =>
        hEq _ (by unfold levelSlotAddr LEVEL_DESC_STRIDE; omega)
          (Or.inr ⟨by unfold levelSlotAddr LEVEL_DESC_STRIDE; omega, by unfold levelSlotAddr LEVEL_DESC_STRIDE LEVEL_TABLE_BYTES; omega⟩)
      exact ⟨(hs 0 (by decide)).trans r0, (hs 8 (by decide)).trans r1, (hs 16 (by decide)).trans r2,
             (hs 24 (by decide)).trans r3, (hs 32 (by decide)).trans r4, (hs 40 (by decide)).trans r5,
             (hs 48 (by decide)).trans r6, (hs 56 (by decide)).trans r7⟩
  have hP_sf : ∀ off, off < 32 → rdW sf (sb + OFF_P_LIMBS + off) = rdW uP (sb + OFF_P_LIMBS + off) := fun off ho => by
    have hEq0 : rdW sf (sb + OFF_P_LIMBS + off) = rdW s1' (sb + OFF_P_LIMBS + off) := by unfold rdW MachineState.getMem; rw [hmsf]
    rw [hEq0, hoth_s1' _ (by dsimp only [OFF_P_LIMBS, REGION_C_OFF] at *; omega) (by dsimp only [OFF_LEVEL_DESC, OFF_P_LIMBS]; omega),
        hoth_s0' _ (by dsimp only [OFF_P_LIMBS, REGION_C_OFF] at *; omega) (by dsimp only [OFF_LEVEL_DESC, OFF_P_LIMBS]; omega)]
    have hEq1 : rdW dN (sb + OFF_P_LIMBS + off) = rdW c3 (sb + OFF_P_LIMBS + off) := by unfold rdW MachineState.getMem; rw [hmdN]
    rw [hEq1, hoth_c3 _ (by dsimp only [OFF_P_LIMBS, REGION_C_OFF] at *; omega) (by dsimp only [OFF_P_LIMBS, OFF_S_TOP_SQ]; omega),
        hoth_c2 _ (by dsimp only [OFF_P_LIMBS, REGION_C_OFF] at *; omega) (by dsimp only [OFF_P_LIMBS, OFF_S_TOP_SQ]; omega)]
    have hEq2 : rdW c1 (sb + OFF_P_LIMBS + off) = rdW b2 (sb + OFF_P_LIMBS + off) := by unfold rdW MachineState.getMem; rw [hmc1, hmc0, hmcS, hmb7_b2]
    rw [hEq2, hoth_b2 _ (by dsimp only [OFF_P_LIMBS, REGION_C_OFF] at *; omega) (by dsimp only [OFF_P_LIMBS, OFF_S_P_SHIFT]; omega)]
    unfold rdW MachineState.getMem; rw [hmb1, hmb0]
  have hTrialInvSf : TrialMemInv C m pIdx s0Fp32 detSqFp32 (phaseN1Schedule m isHeavy isScaleA pIdx).1
      (phaseN1Schedule m isHeavy isScaleA pIdx).2 curEpoch q isHeavy sf :=
    { hpIdx := hpIdx, hpMode := fun hF => by
        have hMod := hModeOk hF; cases isScaleA
        · exact hMod.2 rfl
        · have h1 := hMod.1 rfl; have hv := dimParams_all_valid ⟨m - 40, by omega⟩
          rw [show 40 + (m - 40) = m by omega] at hv; have := hv.2.2.2.2.2.2.2.1; omega
      hRo := hPhaseSf.hRo, hStep0 := hPhaseSf.hStep0, hDetLo := hPhaseSf.hDetLo,
      hDetHi := hPhaseSf.hDetHi, hLvlTbl := hLvlSf,
      hN1OutMem := by
        have h0 : rdW sf (sb + OFF_LEVEL_DESC + 48) = rdW s1' (sb + OFF_LEVEL_DESC + 48) := by unfold rdW MachineState.getMem; rw [hmsf]
        have h1 : rdW s1' (sb + OFF_LEVEL_DESC + 48) = rdW s0' (sb + OFF_LEVEL_DESC + 48) :=
          hoth_s1' (sb + OFF_LEVEL_DESC + 48) (lt_of_lt_of_le (by unfold OFF_LEVEL_DESC REGION_C_OFF; omega) (hSbDb.trans hDb64)) (by omega)
        rw [h0, h1, show sb + OFF_LEVEL_DESC + 48 = sb + OFF_LEVEL_DESC + 8 * 6 by omega, hn1OutW, hx6_dN],
      hN1InMem := by
        have h0 : rdW sf (sb + OFF_LEVEL_DESC + 56) = rdW s1' (sb + OFF_LEVEL_DESC + 56) := by unfold rdW MachineState.getMem; rw [hmsf]
        rw [h0, show sb + OFF_LEVEL_DESC + 56 = sb + OFF_LEVEL_DESC + 8 * 7 by omega, hn1InW, hrs0' .x7, hx7_dN],
      hPLimbs := (getU_congr fun i hi => hP_sf (8 * i) (by omega)).trans hPVal,
      hP3Zero := (hP_sf 24 (by decide)).trans hP3,
      hSpMem := by
        have h0 : rdW sf (sb + OFF_S_P_SHIFT) = rdW s1' (sb + OFF_S_P_SHIFT) := by unfold rdW MachineState.getMem; rw [hmsf]
        have hlt : sb + OFF_S_P_SHIFT < 2 ^ 64 := lt_of_lt_of_le (by unfold OFF_S_P_SHIFT REGION_C_OFF; omega) (hSbDb.trans hDb64)
        rw [h0, hoth_s1' (sb + OFF_S_P_SHIFT) hlt (by unfold OFF_LEVEL_DESC OFF_S_P_SHIFT; omega),
            hoth_s0' (sb + OFF_S_P_SHIFT) hlt (by unfold OFF_LEVEL_DESC OFF_S_P_SHIFT; omega)]
        have h1 : rdW dN (sb + OFF_S_P_SHIFT) = rdW c3 (sb + OFF_S_P_SHIFT) := by unfold rdW MachineState.getMem; rw [hmdN]
        rw [h1, hoth_c3 (sb + OFF_S_P_SHIFT) hlt (by unfold OFF_S_P_SHIFT OFF_S_TOP_SQ; omega),
            hoth_c2 (sb + OFF_S_P_SHIFT) hlt (by unfold OFF_S_P_SHIFT OFF_S_TOP_SQ; omega)]
        unfold rdW MachineState.getMem; rw [hmc1, hmc0, hmcS, hmb7_b2]; exact hSpMem_b2,
      hSTopLo := by
        have h0 : rdW sf (sb + OFF_S_TOP_SQ) = rdW s1' (sb + OFF_S_TOP_SQ) := by unfold rdW MachineState.getMem; rw [hmsf]
        have hlt : sb + OFF_S_TOP_SQ < 2 ^ 64 := lt_of_lt_of_le (by unfold OFF_S_TOP_SQ REGION_C_OFF; omega) (hSbDb.trans hDb64)
        rw [h0, hoth_s1' (sb + OFF_S_TOP_SQ) hlt (by unfold OFF_LEVEL_DESC OFF_S_TOP_SQ; omega),
            hoth_s0' (sb + OFF_S_TOP_SQ) hlt (by unfold OFF_LEVEL_DESC OFF_S_TOP_SQ; omega)]
        have h1 : rdW dN (sb + OFF_S_TOP_SQ) = rdW c3 (sb + OFF_S_TOP_SQ) := by unfold rdW MachineState.getMem; rw [hmdN]
        rw [h1, hoth_c3 (sb + OFF_S_TOP_SQ) hlt (by omega),
            show sb + OFF_S_TOP_SQ = sb + OFF_S_TOP_SQ + 8 * 0 by omega, hstLoW,
            hrc1 .x10 (by decide), hrc0 .x10 (by decide), hx10_cS],
      hSTopHi := by
        have h0 : rdW sf (sb + OFF_S_TOP_SQ + 8) = rdW s1' (sb + OFF_S_TOP_SQ + 8) := by unfold rdW MachineState.getMem; rw [hmsf]
        have hlt : sb + OFF_S_TOP_SQ + 8 < 2 ^ 64 := lt_of_lt_of_le (by unfold OFF_S_TOP_SQ REGION_C_OFF; omega) (hSbDb.trans hDb64)
        rw [h0, hoth_s1' (sb + OFF_S_TOP_SQ + 8) hlt (by unfold OFF_LEVEL_DESC OFF_S_TOP_SQ; omega),
            hoth_s0' (sb + OFF_S_TOP_SQ + 8) hlt (by unfold OFF_LEVEL_DESC OFF_S_TOP_SQ; omega)]
        have h1 : rdW dN (sb + OFF_S_TOP_SQ + 8) = rdW c3 (sb + OFF_S_TOP_SQ + 8) := by unfold rdW MachineState.getMem; rw [hmdN]
        rw [h1, show sb + OFF_S_TOP_SQ + 8 = sb + OFF_S_TOP_SQ + 8 * 1 by omega, hstHiW,
            hrc2 .x11, hrc1 .x11 (by decide), hrc0 .x11 (by decide), hx11_cS],
      hQcnt := hPhaseSf.hQcnt, hEpochs := hPhaseSf.hEpochs }
  refine ⟨sf, hAllRun, hpcsf, fun a ha hn => hsf_pres a ha
      (by by_cases h1 : a < sb + OFF_P_LIMBS
          · exact Or.inl h1
          · by_cases h2 : a < sb + OFF_P_LIMBS + 32
            · exact False.elim (hn (Or.inr (Or.inr (Or.inl ⟨by dsimp only [OFF_BABAI_STATES, OFF_P_LIMBS] at h1 ⊢; omega, by dsimp only [OFF_P_LIMBS, OFF_T_SQ] at h2 ⊢; omega⟩))))
            · exact Or.inr (Nat.le_of_not_lt h2))
      (by by_cases h1 : a < sb + OFF_S_P_SHIFT
          · exact Or.inl h1
          · by_cases h2 : a < sb + OFF_S_P_SHIFT + 24
            · exact False.elim (hn (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only [OFF_QCNT256, OFF_S_P_SHIFT] at h1 ⊢; omega, by dsimp only [OFF_S_P_SHIFT, OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS] at h2 ⊢; omega⟩)))))
            · exact Or.inr (Nat.le_of_not_lt h2))
      (by by_cases h1 : a < sb + OFF_LEVEL_DESC + 48
          · exact Or.inl h1
          · by_cases h2 : a < sb + OFF_LEVEL_DESC + 64
            · exact False.elim (hn (Or.inr (Or.inr (Or.inl ⟨by dsimp only [OFF_BABAI_STATES, OFF_LEVEL_DESC] at h1 ⊢; omega, by dsimp only [OFF_LEVEL_DESC, OFF_T_SQ] at h2 ⊢; omega⟩))))
            · exact Or.inr (Nat.le_of_not_lt h2)),
    hsf_pres _ (by unfold OFF_TRIAL_RA OFF_TRIAL_SCALARS REGION_C_OFF at *; omega)
      (by unfold OFF_P_LIMBS OFF_TRIAL_RA OFF_TRIAL_SCALARS; omega)
      (by unfold OFF_S_P_SHIFT OFF_TRIAL_RA OFF_TRIAL_SCALARS; omega)
      (by unfold OFF_LEVEL_DESC OFF_TRIAL_RA OFF_TRIAL_SCALARS; omega),
    hsav_sf, hTrialInvSf,
      (hsav_sf .x8 (by decide) (by decide) (by decide)).trans hR.1, by rw [hx9_sf]; decide,
      (hsav_sf .x18 (by decide) (by decide) (by decide)).trans hR.2.1, (hsav_sf .x19 (by decide) (by decide) (by decide)).trans hR.2.2.1,
      (hsav_sf .x20 (by decide) (by decide) (by decide)).trans hR.2.2.2.1, (hsav_sf .x21 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.1,
      (hsav_sf .x22 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.1, (hsav_sf .x23 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.1,
      (hsav_sf .x24 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1,
    (hsav_sf .x25 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.1,
    (hsav_sf .x26 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.1,
    (hsav_sf .x27 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.2⟩
-- =====================================================================
-- Section 4: Prime Loop (`runPhase_primeLoop_spec`) & Full `runPhaseCode`
-- =====================================================================
/-- Exact `RandCps` + `ProbEq` specification of the prime loop `runPhaseCode [9..109]` over `cnt` primes! -/
theorem runPhase_primeLoop_spec {p k : Nat} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    {basis : Basis k} (hS : TrialLoopAllSlices image myBase B)
    (C : Step0Step1Contract p k image B basis)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    {m pEnd s0Fp32 detSqFp32 : Nat} {isHeavy isScaleA : Bool}
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hm1 : 1 ≤ m) (hpEnd : pEnd ≤ 144)
    (hModeOk : isHeavy = false →
      (isScaleA = true → 64 ≤ m ∧ pEnd ≤ (dimParams m).nScaleAPrimes) ∧ (isScaleA = false → pEnd ≤ 18))
    (hs0Lo : 2 ^ 32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let outPtr := regs.output.1
    ∀ (cnt pStart curEpoch q : Nat) (s : State),
      1 ≤ cnt → pStart + cnt = pEnd → curEpoch + 18 * cnt < 2 ^ 15 →
      (isHeavy = false → isScaleA = true → 7 ≤ pStart) →
      PhaseMemInv C m detSqFp32 curEpoch q s →
      LevelTableValid s sb m isHeavy →
      s.pc = pcAt (myBase + TRIAL_OFF_PHASE + 9) →
      PhaseRegs isHeavy pEnd pStart s0Fp32 (phaseN1TablePtr (Riscv.dataBase image) m isHeavy isScaleA)
        curEpoch m k outPtr (Riscv.dataBase image) sb s →
      let loopDet := ∑ idx ∈ Finset.range cnt,
        (200 + 18 * maxOneTrialDetCyc m isHeavy
          (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).1
          (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).2)
      ∃ joint : ProbComp ((State × Nat × Nat) × (Nat × Nat)),
        RandCps image (some regs) s (Prod.fst <$> joint) (loopDet + 28 * q) (loopDet + 28 * q) ∧
        ProbEq (Prod.snd <$> joint) (runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 pStart cnt q) ∧
        ∀ res ∈ support joint,
          let st' := res.1.1; let cy := res.1.2.2; let code := res.2.1; let q' := res.2.2
          MemExcept s st' (PhaseWritten sb outPtr m k) ∧
          rdW st' (sb + OFF_TRIAL_RA) = rdW s (sb + OFF_TRIAL_RA) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x9 → r ≠ .x19 → r ≠ .x22 → st'.getReg r = s.getReg r) ∧
          q' ≤ q ∧ res.1.2.1 ≤ loopDet + 28 * (q - q') ∧ cy ≤ loopDet + 28 * (q - q') ∧
          (code = 0 →
            st'.pc = pcAt (myBase + TRIAL_OFF_PHASE + 114) ∧
            PhaseMemInv C m detSqFp32 (curEpoch + 18 * cnt) q' st' ∧
            st'.getReg .x22 = BitVec.ofNat 64 (curEpoch + 18 * cnt) ∧
            st'.getReg .x27 = BitVec.ofNat 64 sb) ∧
          (code = 1 →
            st'.pc = pcAt (myBase + TRIAL_OFF_PHASE + 117) ∧ st'.getReg .x10 = 1#64 ∧
            HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec st' outPtr k)) ∧
          (code = 2 → st'.pc = pcAt (myBase + TRIAL_OFF_PHASE + 117) ∧ st'.getReg .x10 = 2#64) ∧
          (code = 0 ∨ code = 1 ∨ code = 2) := by
  classical
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1
  set outPtr := regs.output.1
  set db := Riscv.dataBase image
  set pb := myBase + TRIAL_OFF_PHASE
  dsimp only
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ h1; omega
  | succ c ih =>
    intro pStart curEpoch q s _ hSum hEpLt hP7 hInv hLvl hpc hR
    have hpStartLt : pStart < 144 := by omega
    have hMode1 : isHeavy = false →
        (isScaleA = true → 64 ≤ m ∧ pStart < (dimParams m).nScaleAPrimes) ∧ (isScaleA = false → pStart < 18) :=
      fun hF => ⟨fun hA => ⟨(hModeOk hF).1 hA |>.1, by have := (hModeOk hF).1 hA |>.2; omega⟩,
                 fun hB => by have := (hModeOk hF).2 hB; omega⟩
    obtain ⟨s0, rs0, hpc46, hme0, hRa0, hsav0, hTrInv0, hTrR0⟩ :=
      runPhase_primeSetup_spec hS C himg hdata hk hkp hp hm40 hmk hpStartLt hMode1
        hs0Lo hs0Hi hdetLo hdetHi hInv hLvl hpc hR
    set n1 := phaseN1Schedule m isHeavy isScaleA pStart
    have hN1Bd : n1.1 < 2 ^ 63 ∧ n1.2 < 2 ^ 63 ∧ (n1.1 = 0 ∨ 1 ≤ n1.2) := by
      dsimp only [n1, phaseN1Schedule]
      have hv := dimParams_all_valid ⟨m - 40, by omega⟩
      rw [show 40 + (m - 40) = m by omega] at hv
      cases isHeavy with
      | true => simp only [↓reduceIte]; exact ⟨by decide, by omega, Or.inr (by omega)⟩
      | false =>
        cases isScaleA with
        | true =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ⟨hm64, hpA⟩ := hMode1 rfl |>.1 rfl; have hp7 : 7 ≤ pStart := hP7 rfl rfl
          rcases (show m = 64 ∨ m = 65 by omega) with rfl | rfl
          · have hp7eq : pStart = 7 := by have : (dimParams 64).nScaleAPrimes = 8 := (by decide); omega
            rw [hp7eq]; have h := scaleAN1_all_valid.1
            exact ⟨by decide, Nat.lt_trans h.2 (by decide), Or.inr (Nat.le_of_mul_le_mul_left (le_trans (by decide : 1024 * 1 ≤ 8 * 10 ^ 9) h.1) (by decide : 0 < 1024))⟩
          · have hp7eq : pStart = 7 := by have : (dimParams 65).nScaleAPrimes = 8 := (by decide); omega
            rw [hp7eq]; have h := scaleAN1_all_valid.2
            exact ⟨by decide, Nat.lt_trans h.2 (by decide), Or.inr (Nat.le_of_mul_le_mul_left (le_trans (by decide : 1024 * 1 ≤ 8 * 10 ^ 9) h.1) (by decide : 0 < 1024))⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hp18 := hMode1 rfl |>.2 rfl
          have h := hv.2.2.2.2.2.2.2.2.2.2.2.2 ⟨pStart, hp18⟩
          exact ⟨by decide, Nat.lt_of_le_of_lt h.2 (Nat.lt_trans hv.1 (by decide)), Or.inr (Nat.le_of_mul_le_mul_left (le_trans (by decide : 1024 * 1 ≤ 6 * 10 ^ 9) h.1) (by decide : 0 < 1024))⟩
    obtain ⟨jT, hrcT, hpeqT, hsuppT⟩ :=
      runPhase_trials_spec hS C himg hdata hk hkp hp hm40 hmk hm1 hs0Lo hs0Hi hdetLo hdetHi
        hN1Bd.1 hN1Bd.2.1 hN1Bd.2.2 18 curEpoch q s0 (by decide) (by omega) hTrInv0 hpc46 hTrR0
    set trDet := maxOneTrialDetCyc m isHeavy n1.1 n1.2
    set restDet := ∑ idx ∈ Finset.range c,
      (200 + 18 * maxOneTrialDetCyc m isHeavy
        (phaseN1Schedule m isHeavy isScaleA (pStart + 1 + idx)).1
        (phaseN1Schedule m isHeavy isScaleA (pStart + 1 + idx)).2)
    have hSumSplit : (∑ idx ∈ Finset.range (c + 1),
        (200 + 18 * maxOneTrialDetCyc m isHeavy
          (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).1
          (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).2)) =
        (200 + 18 * trDet) + restDet := by
      rw [Finset.sum_range_succ', Nat.add_zero]
      have hcongr : restDet = ∑ idx ∈ Finset.range c,
          (200 + 18 * maxOneTrialDetCyc m isHeavy
            (phaseN1Schedule m isHeavy isScaleA (pStart + (idx + 1))).1
            (phaseN1Schedule m isHeavy isScaleA (pStart + (idx + 1))).2) :=
        Finset.sum_congr rfl fun idx _ => by rw [show pStart + (idx + 1) = pStart + 1 + idx by omega]
      rw [← hcongr, Nat.add_comm]
    let contMdl (r1 : Nat × Nat) : ProbComp (Nat × Nat) :=
      if r1.1 = 0 then runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 (pStart + 1) c r1.2
      else pure r1
    have hAfterT : ∀ pT ∈ support jT,
        ∃ j2 : ProbComp ((State × Nat × Nat) × (Nat × Nat)),
          RandCps image (some regs) pT.1.1 (Prod.fst <$> j2)
            (2 + restDet + 28 * pT.2.2) (2 + restDet + 28 * pT.2.2) ∧
          ProbEq (Prod.snd <$> j2) (contMdl pT.2) ∧
          ∀ res ∈ support j2,
            let st' := res.1.1; let cy := res.1.2.2; let code := res.2.1; let q' := res.2.2
            MemExcept pT.1.1 st' (PhaseWritten sb outPtr m k) ∧
            rdW st' (sb + OFF_TRIAL_RA) = rdW pT.1.1 (sb + OFF_TRIAL_RA) ∧
            (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x9 → r ≠ .x19 → r ≠ .x22 → st'.getReg r = pT.1.1.getReg r) ∧
            q' ≤ pT.2.2 ∧ res.1.2.1 ≤ 2 + restDet + 28 * (pT.2.2 - q') ∧ cy ≤ 2 + restDet + 28 * (pT.2.2 - q') ∧
            (code = 0 →
              st'.pc = pcAt (pb + 114) ∧
              PhaseMemInv C m detSqFp32 (curEpoch + 18 * (c + 1)) q' st' ∧
              st'.getReg .x22 = BitVec.ofNat 64 (curEpoch + 18 * (c + 1)) ∧
              st'.getReg .x27 = BitVec.ofNat 64 sb) ∧
            (code = 1 →
              st'.pc = pcAt (pb + 117) ∧ st'.getReg .x10 = 1#64 ∧
              HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec st' outPtr k)) ∧
            (code = 2 → st'.pc = pcAt (pb + 117) ∧ st'.getReg .x10 = 2#64) ∧
            (code = 0 ∨ code = 1 ∨ code = 2) := by
      intro pT hpT
      obtain ⟨_, _, _, hqT, _, _, hc0, hc1, hc2, hcd⟩ := hsuppT pT hpT
      rcases hcd with h0 | h1 | h2
      · obtain ⟨hpc108, hTrInvT, hPhRT⟩ := hc0 h0
        dsimp only [contMdl]; rw [h0]; simp only [↓reduceIte]
        obtain ⟨u0, ru0, hpc109, hm0, hx19_0, hr0⟩ :=
          step_addi_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 112) (by rw [runPhaseCode_length]; decide) hpc108) hpc108 (by decide)
        have hx19_eq : u0.getReg .x19 = BitVec.ofNat 64 (pStart + 1) := by
          rw [hx19_0, hPhRT.2.2.1, Common.bv64_add_sext12_nat (by decide)]
        have hx18_eq : u0.getReg .x18 = BitVec.ofNat 64 pEnd := (hr0 .x18 (by decide)).trans hPhRT.2.1
        cases c with
        | zero =>
          obtain ⟨u1, ru1, hpc110, hm1', hr1⟩ :=
            step_bltu_nt_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 113) (by rw [runPhaseCode_length]; decide) hpc109) hpc109
              (by rw [hx19_eq, hx18_eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          have hJ := joint_of_guardedRuns (0, pT.2.2) (ru0.thenDo ru1)
          refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
          have hmu1 : u1.mem = pT.1.1.mem := hm1'.trans hm0
          have hPh := (phaseMemInv_of_trialMemInv hTrInvT).1
          have hPhU1 : PhaseMemInv C m detSqFp32 (curEpoch + 18) pT.2.2 u1 :=
            phaseMemInv_update hPh (fun _ _ => by unfold rdW MachineState.getMem; rw [hmu1])
              (by unfold rdW MachineState.getMem; rw [hmu1]; exact hPh.hQcnt)
              (regionCEpochsLe_of_nonArena hm40 (by omega) hPh.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmu1])
          refine ⟨MemExcept.of_mem_eq hmu1 _, by unfold rdW MachineState.getMem; rw [hmu1],
            fun r _ _ _ h19 _ => (hr1 r).trans (hr0 r h19), le_refl _, by omega, by omega,
            fun _ => ⟨hpc110, by simpa only [Nat.mul_one] using hPhU1,
              (hr1 .x22).trans ((hr0 .x22 (by decide)).trans hPhRT.2.2.2.2.2.1),
              (hr1 .x27).trans ((hr0 .x27 (by decide)).trans hPhRT.2.2.2.2.2.2.2.2.2.2)⟩,
            (fun h => by cases h), (fun h => by cases h), Or.inl rfl⟩
        | succ c' =>
          obtain ⟨u1, ru1, hpc9', hm1', hr1⟩ :=
            step_bltu_taken_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 113) (by rw [runPhaseCode_length]; decide) hpc109) hpc109
              (by rw [hx19_eq, hx18_eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
              (pcAt_br_tl pb rfl (by decide) (by decide))
          have hmu1 : u1.mem = pT.1.1.mem := hm1'.trans hm0
          have ⟨hPh, hLvlT⟩ := phaseMemInv_of_trialMemInv hTrInvT
          have hPhU1 : PhaseMemInv C m detSqFp32 (curEpoch + 18) pT.2.2 u1 :=
            phaseMemInv_update hPh (fun _ _ => by unfold rdW MachineState.getMem; rw [hmu1])
              (by unfold rdW MachineState.getMem; rw [hmu1]; exact hPh.hQcnt)
              (regionCEpochsLe_of_nonArena hm40 (by omega) hPh.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmu1])
          have hLvlU1 : LevelTableValid u1 sb m isHeavy :=
            (trialMemInv_update hTrInvT (fun _ _ => by unfold rdW MachineState.getMem; rw [hmu1])
              (by unfold rdW MachineState.getMem; rw [hmu1])
              (regionCEpochsLe_of_nonArena hm40 (by omega) hTrInvT.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmu1])).hLvlTbl
          have hPhRU1 : PhaseRegs isHeavy pEnd (pStart + 1) s0Fp32 (phaseN1TablePtr db m isHeavy isScaleA)
              (curEpoch + 18) m k outPtr db sb u1 :=
            ⟨(hr1 .x8).trans ((hr0 .x8 (by decide)).trans hPhRT.1), (hr1 .x18).trans hx18_eq, (hr1 .x19).trans hx19_eq,
             (hr1 .x20).trans ((hr0 .x20 (by decide)).trans hPhRT.2.2.2.1), (hr1 .x21).trans ((hr0 .x21 (by decide)).trans hPhRT.2.2.2.2.1),
             (hr1 .x22).trans ((hr0 .x22 (by decide)).trans hPhRT.2.2.2.2.2.1), (hr1 .x23).trans ((hr0 .x23 (by decide)).trans hPhRT.2.2.2.2.2.2.1),
             (hr1 .x24).trans ((hr0 .x24 (by decide)).trans hPhRT.2.2.2.2.2.2.2.1), (hr1 .x25).trans ((hr0 .x25 (by decide)).trans hPhRT.2.2.2.2.2.2.2.2.1),
             (hr1 .x26).trans ((hr0 .x26 (by decide)).trans hPhRT.2.2.2.2.2.2.2.2.2.1), (hr1 .x27).trans ((hr0 .x27 (by decide)).trans hPhRT.2.2.2.2.2.2.2.2.2.2)⟩
          obtain ⟨jR, hrcR, hpeqR, hsuppR⟩ :=
            ih (pStart + 1) (curEpoch + 18) pT.2.2 u1 (by omega) (by omega) (by omega)
              (fun hF hA => by have := hP7 hF hA; omega) hPhU1 hLvlU1 hpc9' hPhRU1
          have hPre := joint_det_pre_ex (ru0.thenDo ru1) hrcR hpeqR
          refine ⟨_, hPre.1.mono (by omega) (by omega), hPre.2.1, fun res hres => ?_⟩
          obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
          have hsp := hsuppR q0 hq0
          rw [h1eq, h2eq, hsteq, hcyeq]
          refine ⟨(MemExcept.of_mem_eq hmu1 _).trans hsp.1,
            hsp.2.1.trans (by unfold rdW MachineState.getMem; rw [hmu1]),
            fun r hr h1' h9' h19' h22' => (hsp.2.2.1 r hr h1' h9' h19' h22').trans ((hr1 r).trans (hr0 r h19')),
            hsp.2.2.2.1, by omega, by omega,
            fun h0' => by
              have h := hsp.2.2.2.2.2.2.1 h0'
              rw [show curEpoch + 18 + 18 * (c' + 1) = curEpoch + 18 * (c' + 1 + 1) by omega] at h; exact h,
            hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2⟩
      · dsimp only [contMdl]; rw [h1]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have hJ := joint_of_guardedRuns pT.2 (GuardedRuns.zero regs image pT.1.1)
        refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
        exact ⟨MemExcept.refl _ _, rfl, fun _ _ _ _ _ _ => rfl, le_refl _, by omega, by omega,
          (fun h => by rw [h1] at h; cases h), fun _ => hc1 h1, (fun h => by rw [h1] at h; cases h), Or.inr (Or.inl h1)⟩
      · dsimp only [contMdl]; rw [h2]; simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
        have hJ := joint_of_guardedRuns pT.2 (GuardedRuns.zero regs image pT.1.1)
        refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
        exact ⟨MemExcept.refl _ _, rfl, fun _ _ _ _ _ _ => rfl, le_refl _, by omega, by omega,
          (fun h => by rw [h2] at h; cases h), (fun h => by rw [h2] at h; cases h), fun _ => hc2 h2, Or.inr (Or.inr h2)⟩
    let pickT (stT : State) (rT : Nat × Nat) : ProbComp ((State × Nat × Nat) × (Nat × Nat)) :=
      if h : ∃ pT ∈ support jT, pT.1.1 = stT ∧ pT.2 = rT then (hAfterT h.choose h.choose_spec.1).choose
      else pure ((stT, 0, 0), rT)
    have hBT := joint_bind_tight (regions := regs) (image := image)
      (stTot := (18 * (trDet + 2) + 2 + restDet) + 28 * q) (cyTot := (18 * (trDet + 2) + 2 + restDet) + 28 * q)
      (st2 := fun _ rT => 2 + restDet + 28 * rT.2) (cy2 := fun _ rT => 2 + restDet + 28 * rT.2)
      (joint2 := pickT) (mdl2 := contMdl)
      hrcT (by omega) hpeqT
      (fun pT hpT => by
        have hex : ∃ p0 ∈ support jT, p0.1.1 = pT.1.1 ∧ p0.2 = pT.2 := ⟨pT, hpT, rfl, rfl⟩
        dsimp only [pickT]; simp only [hex, ↓reduceDIte]
        have hsp := (hAfterT hex.choose hex.choose_spec.1).choose_spec.1
        have h1 := Eq.mp (congrArg (fun x => RandCps image (some regs) x _ (2 + restDet + 28 * hex.choose.2.2) (2 + restDet + 28 * hex.choose.2.2)) hex.choose_spec.2.1) hsp
        exact Eq.mp (congrArg (fun m => RandCps image (some regs) pT.1.1 _ (2 + restDet + 28 * m.2) (2 + restDet + 28 * m.2)) hex.choose_spec.2.2) h1)
      (fun pT hpT => by
        have hex : ∃ p0 ∈ support jT, p0.1.1 = pT.1.1 ∧ p0.2 = pT.2 := ⟨pT, hpT, rfl, rfl⟩
        dsimp only [pickT]; simp only [hex, ↓reduceDIte]
        have hpe := (hAfterT hex.choose hex.choose_spec.1).choose_spec.2.1
        exact Eq.mp (congrArg (fun m => ProbEq _ (contMdl m)) hex.choose_spec.2.2) hpe)
      (fun pT hpT => by
        obtain ⟨_, _, _, hqT, hstT, hcyT, _⟩ := hsuppT pT hpT
        exact ⟨by omega, by omega⟩)
    obtain ⟨jPre, hrcPre, hpeqPre, hsuppPre⟩ := joint_det_pre_le rs0 hBT.1 hBT.2.1
    refine ⟨jPre, hrcPre.mono (by rw [hSumSplit]; omega) (by rw [hSumSplit]; omega), hpeqPre, fun res hres => ?_⟩
    obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq, _⟩ := hsuppPre res hres
    obtain ⟨pT, hpT, r2, hr2, rfl⟩ := hBT.2.2 q0 hq0
    have hex : ∃ p0 ∈ support jT, p0.1.1 = pT.1.1 ∧ p0.2 = pT.2 := ⟨pT, hpT, rfl, rfl⟩
    dsimp only [pickT] at hr2; simp only [hex, ↓reduceDIte] at hr2
    have hspT := hsuppT pT hpT
    have hsp2 := (hAfterT hex.choose hex.choose_spec.1).choose_spec.2.2 r2 hr2
    have hme2 : MemExcept pT.1.1 r2.1.1 (PhaseWritten sb outPtr m k) :=
      Eq.mp (congrArg (fun x => MemExcept x r2.1.1 (PhaseWritten sb outPtr m k)) hex.choose_spec.2.1) hsp2.1
    have hRa2 : rdW r2.1.1 (sb + OFF_TRIAL_RA) = rdW pT.1.1 (sb + OFF_TRIAL_RA) :=
      Eq.mp (congrArg (fun x => rdW r2.1.1 (sb + OFF_TRIAL_RA) = rdW x (sb + OFF_TRIAL_RA)) hex.choose_spec.2.1) hsp2.2.1
    have hsav2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x9 → r ≠ .x19 → r ≠ .x22 → r2.1.1.getReg r = pT.1.1.getReg r :=
      fun r hr h1' h9' h19' h22' => (hsp2.2.2.1 r hr h1' h9' h19' h22').trans (congrArg (fun st => st.getReg r) hex.choose_spec.2.1)
    have hq2 : r2.2.2 ≤ pT.2.2 := by rw [← hex.choose_spec.2.2]; exact hsp2.2.2.2.1
    have hst2 : r2.1.2.1 ≤ 2 + restDet + 28 * (pT.2.2 - r2.2.2) := by rw [← hex.choose_spec.2.2]; exact hsp2.2.2.2.2.1
    have hcy2 : r2.1.2.2 ≤ 2 + restDet + 28 * (pT.2.2 - r2.2.2) := by rw [← hex.choose_spec.2.2]; exact hsp2.2.2.2.2.2.1
    rw [h1eq, h2eq]; dsimp only
    have hstT := hspT.2.2.2.2.1; have hcyT := hspT.2.2.2.2.2.1
    have hqT := hspT.2.2.2.1
    exact ⟨hme0.trans (hspT.1.trans hme2), hRa2.trans (hspT.2.1.trans hRa0),
      fun r hr h1' h9' h19' h22' => (hsav2 r hr h1' h9' h19' h22').trans
        ((hspT.2.2.1 r hr h1' h9' h22').trans (hsav0 r (isBabaiSaved_of_calleeSaved hr) h1' h9')),
      hq2.trans hqT,
      by rw [hSumSplit]; dsimp only at hsteq ⊢; omega,
      by rw [hSumSplit]; dsimp only at hcyeq ⊢; omega,
      hsp2.2.2.2.2.2.2.1, hsp2.2.2.2.2.2.2.2.1, hsp2.2.2.2.2.2.2.2.2.1, hsp2.2.2.2.2.2.2.2.2.2⟩

/-- **Master Specification of `runPhaseCode` (`[0..116]`):**
Saves `ra`, builds the phase level table via `rodataBuildLevelTable_spec` (when `pStart < pEnd`),
runs the prime × `10`-trial sweep, restores `ra`, and returns `a0 ∈ {0, 1, 2}` at `pcAt ret`,
matching `runPhaseModel` bit-for-bit in `ProbEq` within `maxPhaseDetCyc m isHeavy isScaleA pStart (pEnd - pStart) + 28 * (q - q')` cyc! -/
theorem runPhase_randCps_spec {p k : Nat} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    {basis : Basis k} (hS : TrialLoopAllSlices image myBase B)
    (C : Step0Step1Contract p k image B basis)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    {m pStart pEnd s0Fp32 detSqFp32 curEpoch q ret : Nat} {isHeavy isScaleA : Bool}
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hm1 : 1 ≤ m) (hpLe : pStart ≤ pEnd) (hpEnd : pEnd ≤ 144)
    (hEpLt : curEpoch + 18 * (pEnd - pStart) < 2 ^ 15)
    (hModeOk : isHeavy = false →
      (isScaleA = true → 64 ≤ m ∧ 7 ≤ pStart ∧ pEnd ≤ (dimParams m).nScaleAPrimes) ∧ (isScaleA = false → pEnd ≤ 18))
    (hs0Lo : 2 ^ 32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) {s : State}
    (hInv : PhaseMemInv C m detSqFp32 curEpoch q s)
    (hpc : s.pc = pcAt (myBase + TRIAL_OFF_PHASE)) (hra : s.getReg .x1 = pcAt ret)
    (hR : PhaseRegs isHeavy pEnd pStart s0Fp32 (phaseN1TablePtr (Riscv.dataBase image) m isHeavy isScaleA)
            curEpoch m k (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1
            (Riscv.dataBase image) (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 s) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let outPtr := regs.output.1
    let phDet := maxPhaseDetCyc m isHeavy isScaleA pStart (pEnd - pStart)
    ∃ joint : ProbComp ((State × Nat × Nat) × (Nat × Nat)),
      RandCps image (some regs) s (Prod.fst <$> joint) (phDet + 28 * q) (phDet + 28 * q) ∧
      ProbEq (Prod.snd <$> joint) (runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 pStart (pEnd - pStart) q) ∧
      ∀ res ∈ support joint,
        let st' := res.1.1; let cy := res.1.2.2; let code := res.2.1; let q' := res.2.2
        st'.pc = pcAt ret ∧ st'.getReg .x10 = BitVec.ofNat 64 code ∧
        MemExcept s st' (PhaseWritten sb outPtr m k) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x9 → r ≠ .x19 → r ≠ .x22 → st'.getReg r = s.getReg r) ∧
        q' ≤ q ∧ res.1.2.1 ≤ phDet + 28 * (q - q') ∧ cy ≤ phDet + 28 * (q - q') ∧
        (code = 0 →
          PhaseMemInv C m detSqFp32 (curEpoch + 18 * (pEnd - pStart)) q' st' ∧
          st'.getReg .x22 = BitVec.ofNat 64 (curEpoch + 18 * (pEnd - pStart))) ∧
        (code = 1 → HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec st' outPtr k)) ∧
        (code = 0 ∨ code = 1 ∨ code = 2) := by
  classical
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1
  set outPtr := regs.output.1
  set db := Riscv.dataBase image
  set pb := myBase + TRIAL_OFF_PHASE
  have hdataLen : image.data.length ≤ MAX_DATA_BYTES := by rw [hdata]; exact fullRodata_length_le
  have hval := dimensionLayoutValid_all himg hdataLen hk hkp hp
  have hfit := arena_fits_scratch himg hk hkp hp hm40 (by omega)
  have hSbArenaDb : sb + REGION_C_OFF + arenaTotalBytes m ≤ db := by
    have h1 := hval.2.2; dsimp only [sb, db, regs] at h1 ⊢; omega
  have hSbDb : sb + REGION_C_OFF ≤ db := by omega
  have hDbLt : db < 2 ^ 64 := by
    have h3 : 0 < image.data.length := by rw [hdata, fullRodata_length]; decide
    unfold db Riscv.dataBase MEMORY_BYTES; omega
  have hDb64 : db ≤ 2 ^ 64 := hDbLt.le
  have hArenaEnd : sb + REGION_C_OFF + arenaTotalBytes m < 2 ^ 64 := lt_of_le_of_lt hSbArenaDb hDbLt
  have hmk32 : 32 * m * k ≤ 135200 := by
    have h1 : m * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) (by omega)
    calc 32 * m * k = 32 * (m * k) := Nat.mul_assoc 32 m k
      _ ≤ 32 * (65 * 65) := Nat.mul_le_mul_left 32 h1
      _ = 135200 := by decide
  have hRaBuf : BufOk regs image (sb + OFF_TRIAL_RA) 1 true :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_TRIAL_RA OFF_TRIAL_SCALARS; decide)
      (by unfold OFF_TRIAL_RA OFF_TRIAL_SCALARS REGION_C_OFF; omega)
  -- `[0..2]`: save `ra` at `sb + OFF_TRIAL_RA`
  obtain ⟨u0, ru0, hpc0, hm0, hx5_0, hr0⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 0) (by rw [runPhaseCode_length]; decide) (by simpa only [Nat.add_zero] using hpc))
      (by simpa only [Nat.add_zero] using hpc) (by decide)
  obtain ⟨u1, ru1, hpc1, hm1', hx5_1, hr1⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 1) (by rw [runPhaseCode_length]; decide) hpc0) hpc0 (by decide)
  have hx5_1eq : u1.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
    rw [hx5_1, hr0 .x27 (by decide), hR.2.2.2.2.2.2.2.2.2.2, hx5_0, trial_lui_465, bv64_add]
  obtain ⟨u2, ru2, hpc2, hRaW, hoth_u2, hr2⟩ :=
    step_sd_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 2) (by rw [runPhaseCode_length]; decide) hpc1) hpc1 hRaBuf
      (i := 0) (by decide) (by rw [hx5_1eq, ← bv64_add, BitVec.add_assoc, trial_add_465_ra, Nat.mul_zero, Nat.add_zero, bv64_add])
  have hRa_u2 : rdW u2 (sb + OFF_TRIAL_RA) = pcAt ret := by
    rw [show sb + OFF_TRIAL_RA = sb + OFF_TRIAL_RA + 8 * 0 by omega, hRaW,
        hr1 .x1 (by decide), hr0 .x1 (by decide), hra]
  have hsav_u2 : ∀ r, IsBabaiSaved r → u2.getReg r = s.getReg r := fun r hr =>
    (hr2 r).trans ((hr1 r (isBabaiSaved_ne_tl hr).1).trans (hr0 r (isBabaiSaved_ne_tl hr).1))
  have hme_u2 : MemExcept s u2 (PhaseWritten sb outPtr m k) := fun a ha hn => by
    rw [hoth_u2 a ha (fun hEq => hn (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hEq]; show sb + OFF_QCNT256 ≤ sb + OFF_TRIAL_RA + 8 * 0; dsimp only [OFF_QCNT256, OFF_TRIAL_RA, OFF_TRIAL_SCALARS]; omega,
      by rw [hEq]; show sb + OFF_TRIAL_RA + 8 * 0 < sb + OFF_TRIAL_DPPTR; dsimp only [OFF_TRIAL_RA, OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS]; omega⟩)))))]
    unfold rdW MachineState.getMem; rw [hm1', hm0]
  have hInv_u2 : PhaseMemInv C m detSqFp32 curEpoch q u2 :=
    phaseMemInv_update hInv
      (fun a ha => by
        change InRange a sb (sb + 16) ∨ InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * m * k) ∨
               InRange a (sb + OFF_T_SQ) (sb + OFF_T_SQ + 16) ∨ InRange a db (2 ^ 64) at ha
        exact hme_u2 a (by
          rcases ha with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact lt_of_lt_of_le h2 (le_trans (by dsimp only [REGION_C_OFF]; omega) (hSbDb.trans hDb64))
          · exact lt_of_lt_of_le h2 (le_trans (by have := hmk32; dsimp only [OFF_B_ORIG, REGION_C_OFF]; omega) (hSbDb.trans hDb64))
          · exact lt_of_lt_of_le h2 (le_trans (by dsimp only [OFF_T_SQ, REGION_C_OFF]; omega) (hSbDb.trans hDb64))
          · exact h2)
          (by rcases ha with h1 | h2 | h3 | h4
              · exact phaseWritten_not_step0Core (by omega) (by omega) (Or.inl (output_end_le_scratch hk hkp hp)) (Or.inl h1)
              · exact phaseWritten_not_step0Core (by omega) (by omega) (Or.inl (output_end_le_scratch hk hkp hp)) (Or.inr (Or.inl h2))
              · exact phaseWritten_not_step0Core (by omega) (by omega) (Or.inl (output_end_le_scratch hk hkp hp)) (Or.inr (Or.inr (Or.inl h3)))
              · exact phaseWritten_not_rodata himg hdataLen hk hkp hp hm40 hmk h4.1))
      (by have hq : ∀ off, off < 32 → rdW u2 (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho => by
            rw [hoth_u2 _ (lt_of_lt_of_le (by unfold OFF_QCNT256 REGION_C_OFF; omega : sb + OFF_QCNT256 + off < sb + REGION_C_OFF) (hSbDb.trans hDb64))
              (by unfold OFF_QCNT256 OFF_TRIAL_RA OFF_TRIAL_SCALARS; omega)]
            unfold rdW MachineState.getMem; rw [hm1', hm0]
          dsimp only; rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hInv.hQcnt)
      (regionCEpochsLe_of_nonArena hm40 (by omega) hInv.hEpochs fun a h1 h2 => by
        have h1' : sb + REGION_C_OFF ≤ a := h1
        have h2' : a < sb + REGION_C_OFF + arenaTotalBytes m := h2
        rw [hoth_u2 a (lt_of_lt_of_le h2' (hSbArenaDb.trans hDb64))
          (by unfold OFF_TRIAL_RA OFF_TRIAL_SCALARS REGION_C_OFF at *; omega)]
        unfold rdW MachineState.getMem; rw [hm1', hm0])
  by_cases hEmpty : pStart = pEnd
  · -- Empty phase (`pEnd - pStart = 0`): `[3]` BGEU taken → `[110..111]` → `[113..116]` (`10` steps)!
    have hSub0 : pEnd - pStart = 0 := by omega
    obtain ⟨e0, re0, hpce0, hme0, hre0⟩ :=
      step_bgeu_taken_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 3) (by rw [runPhaseCode_length]; decide) hpc2) hpc2
        (by rw [hsav_u2 .x19 (by decide), hR.2.2.1, hsav_u2 .x18 (by decide), hR.2.1,
                bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
        (pcAt_br_tl pb rfl (by decide) (by decide))
    obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ :=
      step_li12_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 114) (by rw [runPhaseCode_length]; decide) hpce0) hpce0 (by decide)
    obtain ⟨e2, re2, hpce2, hme2, hre2⟩ :=
      step_j_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 115) (by rw [runPhaseCode_length]; decide) hpce1) hpce1
        (pcAt_add_signExtend21_rel (base := pb) (fromIdx := 115) (toIdx := 117) (by decide) (by decide))
    have hme2_u2 : e2.mem = u2.mem := hme2.trans (hme1.trans hme0)
    obtain ⟨sf, rsf, hpcsf, hmsf, hx10_sf, hsav_sf⟩ :=
      runPhase_epilogue_spec hS himg hdataLen hk hkp hp hm40 hmk hret hpce2
        ((hre2 .x27).trans ((hre1 .x27 (by decide)).trans ((hre0 .x27).trans ((hsav_u2 .x27 (by decide)).trans hR.2.2.2.2.2.2.2.2.2.2))))
        (by unfold rdW MachineState.getMem; rw [hme2_u2]; exact hRa_u2)
    have hJ := joint_of_guardedRuns (0, q) (((((ru0.thenDo ru1).thenDo ru2).thenDo re0).thenDo (re1.thenDo re2)).thenDo rsf)
    rw [hSub0]
    refine ⟨_, hJ.1.mono (by unfold maxPhaseDetCyc; omega) (by unfold maxPhaseDetCyc; omega), hJ.2, fun res hres => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
    have hmsf_u2 : sf.mem = u2.mem := hmsf.trans hme2_u2
    have hInvSf : PhaseMemInv C m detSqFp32 curEpoch q sf :=
      phaseMemInv_update hInv_u2 (fun _ _ => by unfold rdW MachineState.getMem; rw [hmsf_u2])
        (by unfold rdW MachineState.getMem; rw [hmsf_u2]; exact hInv_u2.hQcnt)
        (regionCEpochsLe_of_nonArena hm40 (by omega) hInv_u2.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmsf_u2])
    refine ⟨hpcsf, hx10_sf.trans ((hre2 .x10).trans (hx10_e1.trans sext12_zero)),
      hme_u2.trans (MemExcept.of_mem_eq hmsf_u2 _),
      fun r hr h1 _ _ _ => (hsav_sf r (isBabaiSaved_of_calleeSaved hr) h1).trans ((hre2 r).trans ((hre1 r (isCalleeSaved_ne_tl hr).2.2.2.1).trans ((hre0 r).trans (hsav_u2 r (isBabaiSaved_of_calleeSaved hr))))),
      le_refl _, by unfold maxPhaseDetCyc; omega, by unfold maxPhaseDetCyc; omega,
      fun _ => ⟨by simpa only [Nat.mul_zero, Nat.add_zero] using hInvSf,
        by rw [hsav_sf .x22 (by decide) (by decide), hre2 .x22, hre1 .x22 (by decide), hre0 .x22,
               hsav_u2 .x22 (by decide), hR.2.2.2.2.2.1]; simp only [Nat.mul_zero, Nat.add_zero]⟩,
      (fun h => by cases h), Or.inl rfl⟩
  · -- Non-empty phase (`1 ≤ pEnd - pStart`): `[3..8]` call `rodataBuildLevelTable` → `runPhase_primeLoop_spec` → epilogue!
    obtain ⟨v0, rv0, hpcv0, hmv0, hrv0⟩ := step_bgeu_nt_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 3) (by rw [runPhaseCode_length]; decide) hpc2) hpc2
        (by rw [hsav_u2 .x19 (by decide), hR.2.2.1, hsav_u2 .x18 (by decide), hR.2.1, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
    obtain ⟨v1, rv1, hpcv1, hmv1, hx10_v1, hrv1⟩ := step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 4) (by rw [runPhaseCode_length]; decide) hpcv0) hpcv0 (by decide)
    obtain ⟨v2, rv2, hpcv2, hmv2, hx11_v2, hrv2⟩ := step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 5) (by rw [runPhaseCode_length]; decide) hpcv1) hpcv1 (by decide)
    obtain ⟨v3, rv3, hpcv3, hmv3, hx12_v3, hrv3⟩ := step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 6) (by rw [runPhaseCode_length]; decide) hpcv2) hpcv2 (by decide)
    obtain ⟨v4, rv4, hpcv4, hmv4, hx13_v4, hrv4⟩ := step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 7) (by rw [runPhaseCode_length]; decide) hpcv3) hpcv3 (by decide)
    obtain ⟨v5, rv5, hpcv5, hmv5, hx1_v5, hrv5⟩ := step_jal_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 8) (by rw [runPhaseCode_length]; decide) hpcv4) hpcv4
        (pcAt_jl_abs_tl (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hS.hSmall.2.2.2.1) (by decide)
    have rv05 := ((((rv0.thenDo rv1).thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5
    have hmv5_u2 : v5.mem = u2.mem := hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans (hmv1.trans hmv0))))
    have hsav_v5 : ∀ r, IsBabaiSaved r → r ≠ .x1 → v5.getReg r = s.getReg r := fun r hr h1 => by
      have hne := isBabaiSaved_ne_tl hr
      exact (hrv5 r h1).trans ((hrv4 r hne.2.2.2.2.2.2.1).trans ((hrv3 r hne.2.2.2.2.2.1).trans
        ((hrv2 r hne.2.2.2.2.1).trans ((hrv1 r hne.2.2.2.1).trans ((hrv0 r).trans (hsav_u2 r hr))))))
    have hRoBuf : BufOk regs image db RODATA_TOTAL_WORDS false := by
      have := bufOk_fullRodata (image := image) (p := p) (k := k) hdata (off := 0) (L := RODATA_TOTAL_WORDS)
        (by decide) (by decide)
      simpa only [Nat.add_zero] using this
    have hLvlBufAll : BufOk regs image (sb + OFF_LEVEL_DESC) LEVEL_TABLE_WORDS true :=
      scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_LEVEL_DESC; decide)
        (by unfold OFF_LEVEL_DESC LEVEL_TABLE_WORDS REGION_C_OFF; omega)
    obtain ⟨lS, rLvl, hpclS, _, hmoLvl, hRo_lS, hsav_lS, hLvl_lS⟩ :=
      rodataBuildLevelTable_spec (regions := regs) (isHeavy := isHeavy) (ret := pb + 9) hS.hRodataLvl
        (rodataLoaded_of_mem_eq hInv_u2.hRo hmv5_u2) hRoBuf hLvlBufAll
        (by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, REGION_C_OFF] at *; omega)
        hm40 (by omega) (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hpcv5
        (by rw [hx1_v5])
        (by rw [hrv5 .x10 (by decide), hrv4 .x10 (by decide), hrv3 .x10 (by decide), hrv2 .x10 (by decide),
                hx10_v1, hrv0 .x23, hsav_u2 .x23 (by decide), hR.2.2.2.2.2.2.1])
        (by rw [hrv5 .x11 (by decide), hrv4 .x11 (by decide), hrv3 .x11 (by decide), hx11_v2,
                hrv1 .x8 (by decide), hrv0 .x8, hsav_u2 .x8 (by decide), hR.1])
        (by rw [hrv5 .x12 (by decide), hrv4 .x12 (by decide), hx12_v3, hrv2 .x27 (by decide),
                hrv1 .x27 (by decide), hrv0 .x27, hsav_u2 .x27 (by decide), hR.2.2.2.2.2.2.2.2.2.2])
        (by rw [hrv5 .x13 (by decide), hx13_v4, hrv3 .x26 (by decide), hrv2 .x26 (by decide),
                hrv1 .x26 (by decide), hrv0 .x26, hsav_u2 .x26 (by decide), hR.2.2.2.2.2.2.2.2.2.1])
    have hsav_lS_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → lS.getReg r = s.getReg r := fun r hr h1 =>
      (hsav_lS r hr).trans (hsav_v5 r hr h1)
    have hme_lS_s : MemExcept s lS (PhaseWritten sb outPtr m k) :=
      hme_u2.trans ((MemExcept.of_mem_eq hmv5_u2 _).trans fun a ha hn =>
        hmoLvl a ha (by
          by_cases h1 : a < sb + OFF_LEVEL_DESC
          · exact Or.inl h1
          · by_cases h2 : a < sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES
            · exact False.elim (hn (Or.inr (Or.inr (Or.inl ⟨by dsimp only [OFF_BABAI_STATES, OFF_LEVEL_DESC] at h1 ⊢; omega,
                by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_T_SQ] at h2 ⊢; omega⟩))))
            · exact Or.inr (Nat.le_of_not_lt h2)))
    have hRa_lS : rdW lS (sb + OFF_TRIAL_RA) = pcAt ret := by
      rw [hmoLvl _ (lt_of_lt_of_le (by dsimp only [OFF_TRIAL_RA, OFF_TRIAL_SCALARS, REGION_C_OFF]; omega) (hSbDb.trans hDb64))
          (Or.inr (by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_TRIAL_RA, OFF_TRIAL_SCALARS]; omega))]
      unfold rdW MachineState.getMem; rw [hmv5_u2]; exact hRa_u2
    have hInv_lS : PhaseMemInv C m detSqFp32 curEpoch q lS :=
      phaseMemInv_update hInv_u2
        (fun a ha => by
          change InRange a sb (sb + 16) ∨ InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * m * k) ∨
                 InRange a (sb + OFF_T_SQ) (sb + OFF_T_SQ + 16) ∨ InRange a db (2 ^ 64) at ha
          have haLt : a < 2 ^ 64 := by
            rcases ha with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact lt_of_lt_of_le h2 (le_trans (by dsimp only [REGION_C_OFF]; omega) (hSbDb.trans hDb64))
            · exact lt_of_lt_of_le h2 (le_trans (by have := hmk32; dsimp only [OFF_B_ORIG, REGION_C_OFF]; omega) (hSbDb.trans hDb64))
            · exact lt_of_lt_of_le h2 (le_trans (by dsimp only [OFF_T_SQ, REGION_C_OFF]; omega) (hSbDb.trans hDb64))
            · exact h2
          have hNotL : a < sb + OFF_LEVEL_DESC ∨ sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES ≤ a := by
            rcases ha with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_LEVEL_DESC]; omega))
            · exact Or.inl (lt_of_lt_of_le h2 (by have := hmk32; dsimp only [OFF_B_ORIG, OFF_LEVEL_DESC]; omega))
            · exact Or.inr (le_trans (by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_T_SQ]; omega) h1)
            · exact Or.inr (le_trans (show sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES ≤ sb + REGION_C_OFF by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, REGION_C_OFF]; omega) (hSbDb.trans h1))
          rw [hmoLvl a haLt hNotL]
          unfold rdW MachineState.getMem; rw [hmv5_u2])
        (by have hq : ∀ off, off < 32 → rdW lS (sb + OFF_QCNT256 + off) = rdW u2 (sb + OFF_QCNT256 + off) := fun off ho => by
              rw [hmoLvl _ (by dsimp only [OFF_QCNT256, REGION_C_OFF] at *; omega) (Or.inr (by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_QCNT256]; omega))]
              unfold rdW MachineState.getMem; rw [hmv5_u2]
            dsimp only; rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hInv_u2.hQcnt)
        (regionCEpochsLe_of_nonArena hm40 (by omega) hInv_u2.hEpochs fun a h1 h2 => by
          have h1' : sb + REGION_C_OFF ≤ a := h1
          have h2' : a < sb + REGION_C_OFF + arenaTotalBytes m := h2
          rw [hmoLvl a (lt_of_lt_of_le h2' (hSbArenaDb.trans hDb64))
            (Or.inr (le_trans (by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, REGION_C_OFF]; omega) h1'))]
          unfold rdW MachineState.getMem; rw [hmv5_u2])
    have hPhR_lS : PhaseRegs isHeavy pEnd pStart s0Fp32 (phaseN1TablePtr db m isHeavy isScaleA)
        curEpoch m k outPtr db sb lS :=
      ⟨(hsav_lS_s .x8 (by decide) (by decide)).trans hR.1, (hsav_lS_s .x18 (by decide) (by decide)).trans hR.2.1,
       (hsav_lS_s .x19 (by decide) (by decide)).trans hR.2.2.1, (hsav_lS_s .x20 (by decide) (by decide)).trans hR.2.2.2.1,
       (hsav_lS_s .x21 (by decide) (by decide)).trans hR.2.2.2.2.1, (hsav_lS_s .x22 (by decide) (by decide)).trans hR.2.2.2.2.2.1,
       (hsav_lS_s .x23 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1, (hsav_lS_s .x24 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1,
       (hsav_lS_s .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.1, (hsav_lS_s .x26 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.1,
       (hsav_lS_s .x27 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.2⟩
    obtain ⟨jL, hrcL, hpeqL, hsuppL⟩ :=
      runPhase_primeLoop_spec hS C himg hdata hk hkp hp hm40 hmk hm1 hpEnd
        (fun hF => ⟨fun hA => ⟨((hModeOk hF).1 hA).1, ((hModeOk hF).1 hA).2.2⟩, (hModeOk hF).2⟩)
        hs0Lo hs0Hi hdetLo hdetHi
        (pEnd - pStart) pStart curEpoch q lS (by omega) (by omega) hEpLt
        (fun hF hA => ((hModeOk hF).1 hA).2.1) hInv_lS hLvl_lS hpclS hPhR_lS
    -- Post-loop epilogue `[110..116]` (`6` steps on `code = 0`, `4` steps on `code ∈ {1, 2}`)!
    have hAfterL : ∀ rL ∈ support jL,
        ∃ sf : State, GuardedRunsLe regs image rL.1.1 sf 6 6 ∧
          sf.pc = pcAt ret ∧ sf.mem = rL.1.1.mem ∧ sf.getReg .x10 = BitVec.ofNat 64 rL.2.1 ∧
          (∀ r, IsBabaiSaved r → r ≠ .x1 → sf.getReg r = rL.1.1.getReg r) := fun rL hrL => by
      obtain ⟨_, hRaL, hsavL, _, _, _, hc0L, hc1L, hc2L, hcdL⟩ := hsuppL rL hrL
      rcases hcdL with h0 | h1 | h2
      · obtain ⟨hpc110, _, _, hx27L⟩ := hc0L h0
        obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ :=
          step_li12_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 114) (by rw [runPhaseCode_length]; decide) hpc110) hpc110 (by decide)
        obtain ⟨e2, re2, hpce2, hme2, hre2⟩ :=
          step_j_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 115) (by rw [runPhaseCode_length]; decide) hpce1) hpce1
            (pcAt_add_signExtend21_rel (base := pb) (fromIdx := 115) (toIdx := 117) (by decide) (by decide))
        obtain ⟨sf, rsf, hpcsf, hmsf, hx10_sf, hsav_sf⟩ :=
          runPhase_epilogue_spec hS himg hdataLen hk hkp hp hm40 hmk hret hpce2
            ((hre2 .x27).trans ((hre1 .x27 (by decide)).trans hx27L))
            (by unfold rdW MachineState.getMem; rw [hme2, hme1]; exact hRaL.trans hRa_lS)
        exact ⟨sf, GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo rsf), hpcsf,
          hmsf.trans (hme2.trans hme1), by rw [h0]; exact hx10_sf.trans ((hre2 .x10).trans (hx10_e1.trans sext12_zero)),
          fun r hr h1' => (hsav_sf r hr h1').trans ((hre2 r).trans (hre1 r (isBabaiSaved_ne_tl hr).2.2.2.1))⟩
      · obtain ⟨hpc113, hx10L, _⟩ := hc1L h1
        obtain ⟨sf, rsf, hpcsf, hmsf, hx10_sf, hsav_sf⟩ :=
          runPhase_epilogue_spec hS himg hdataLen hk hkp hp hm40 hmk hret hpc113
            ((hsavL .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhR_lS.2.2.2.2.2.2.2.2.2.2)
            (hRaL.trans hRa_lS)
        exact ⟨sf, (GuardedRunsLe.of_exact rsf).mono (by decide) (by decide), hpcsf, hmsf,
          by rw [h1]; exact hx10_sf.trans hx10L, hsav_sf⟩
      · obtain ⟨hpc113, hx10L⟩ := hc2L h2
        obtain ⟨sf, rsf, hpcsf, hmsf, hx10_sf, hsav_sf⟩ :=
          runPhase_epilogue_spec hS himg hdataLen hk hkp hp hm40 hmk hret hpc113
            ((hsavL .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhR_lS.2.2.2.2.2.2.2.2.2.2)
            (hRaL.trans hRa_lS)
        exact ⟨sf, (GuardedRunsLe.of_exact rsf).mono (by decide) (by decide), hpcsf, hmsf,
          by rw [h2]; exact hx10_sf.trans hx10L, hsav_sf⟩
    set loopDet := ∑ idx ∈ Finset.range (pEnd - pStart),
      (200 + 18 * maxOneTrialDetCyc m isHeavy
        (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).1
        (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).2)
    let pickEpi (stL : State) (rL : Nat × Nat) : ProbComp ((State × Nat × Nat) × (Nat × Nat)) :=
      if h : ∃ pL ∈ support jL, pL.1.1 = stL ∧ pL.2 = rL then
        let sp := (hAfterL h.choose h.choose_spec.1).choose_spec.1
        pure (((hAfterL h.choose h.choose_spec.1).choose, sp.choose, sp.choose_spec.choose), rL)
      else pure ((stL, 0, 0), rL)
    have hBEpi := joint_bind_tight (regions := regs) (image := image)
      (stTot := loopDet + 6 + 28 * q) (cyTot := loopDet + 6 + 28 * q)
      (st2 := fun _ _ => 6) (cy2 := fun _ _ => 6)
      (joint2 := pickEpi) (mdl2 := fun rL => pure rL)
      hrcL (by omega) hpeqL
      (fun rL hrL => by
        have hex : ∃ p0 ∈ support jL, p0.1.1 = rL.1.1 ∧ p0.2 = rL.2 := ⟨rL, hrL, rfl, rfl⟩
        dsimp only [pickEpi]; simp only [hex, ↓reduceDIte, map_pure]
        have hgl := (hAfterL hex.choose hex.choose_spec.1).choose_spec.1
        have hrun := Eq.mp (congrArg (fun x => GuardedRuns regs image x _ _ _) hex.choose_spec.2.1) hgl.choose_spec.choose_spec.2.2
        exact (RandCps.of_guardedRuns hrun).mono hgl.choose_spec.choose_spec.1 hgl.choose_spec.choose_spec.2.1)
      (fun rL hrL => by
        have hex : ∃ p0 ∈ support jL, p0.1.1 = rL.1.1 ∧ p0.2 = rL.2 := ⟨rL, hrL, rfl, rfl⟩
        dsimp only [pickEpi]; rw [dite_eq_left hex]; simp only [map_pure]; exact ProbEq.refl _)
      (fun rL hrL => by
        have hb := hrcL.1 rL.1 (by simp only [support_map, Set.mem_image]; exact ⟨rL, hrL, rfl⟩)
        exact ⟨by omega, by omega⟩)
    have hDetPro : GuardedRunsLe regs image s lS 609 609 :=
      ((GuardedRunsLe.of_exact (((ru0.thenDo ru1).thenDo ru2).thenDo rv05)).thenDo rLvl).mono (by omega) (by omega)
    obtain ⟨jPre, hrcPre, hpeqPre, hsuppPre⟩ := joint_det_pre_le hDetPro hBEpi.1 (hBEpi.2.1.trans (ProbEq.of_eq (bind_pure _)))
    refine ⟨jPre, hrcPre.mono (by unfold maxPhaseDetCyc; dsimp only [loopDet]; omega)
        (by unfold maxPhaseDetCyc; dsimp only [loopDet]; omega),
      hpeqPre, fun res hres => ?_⟩
    obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq, _⟩ := hsuppPre res hres
    obtain ⟨rL, hrL, rE, hrE, rfl⟩ := hBEpi.2.2 q0 hq0
    have hex : ∃ p0 ∈ support jL, p0.1.1 = rL.1.1 ∧ p0.2 = rL.2 := ⟨rL, hrL, rfl, rfl⟩
    dsimp only [pickEpi] at hrE; simp only [hex, ↓reduceDIte] at hrE
    simp only [support_pure, Set.mem_singleton_iff] at hrE; subst hrE
    have hspL := hsuppL rL hrL
    have hspE := (hAfterL hex.choose hex.choose_spec.1).choose_spec
    have hstE_mem : (hAfterL hex.choose hex.choose_spec.1).choose.mem = rL.1.1.mem :=
      hspE.2.2.1.trans (congrArg MachineState.mem hex.choose_spec.2.1)
    have hstE_reg : ∀ r, IsBabaiSaved r → r ≠ .x1 → (hAfterL hex.choose hex.choose_spec.1).choose.getReg r = rL.1.1.getReg r :=
      fun r hr h1' => (hspE.2.2.2.2 r hr h1').trans (congrArg (fun st => st.getReg r) hex.choose_spec.2.1)
    have hstE_le : hspE.1.choose ≤ 6 ∧ hspE.1.choose_spec.choose ≤ 6 :=
      ⟨hspE.1.choose_spec.choose_spec.1, hspE.1.choose_spec.choose_spec.2.1⟩
    rw [h1eq, h2eq]; dsimp only
    have hstL := hspL.2.2.2.2.1; have hcyL := hspL.2.2.2.2.2.1
    dsimp only at hsteq hcyeq
    refine ⟨hspE.2.1, by rw [hspE.2.2.2.1, hex.choose_spec.2.2],
      hme_lS_s.trans (hspL.1.trans (MemExcept.of_mem_eq hstE_mem _)),
      fun r hr h1' h9' h19' h22' => (hstE_reg r (isBabaiSaved_of_calleeSaved hr) h1').trans ((hspL.2.2.1 r hr h1' h9' h19' h22').trans (hsav_lS_s r (isBabaiSaved_of_calleeSaved hr) h1')),
      hspL.2.2.2.1,
      by unfold maxPhaseDetCyc; dsimp only [loopDet] at hstL ⊢; omega,
      by unfold maxPhaseDetCyc; dsimp only [loopDet] at hcyL ⊢; omega,
      fun h0 => by
        obtain ⟨_, hPhL, hx22L, _⟩ := hspL.2.2.2.2.2.2.1 h0
        refine ⟨phaseMemInv_update hPhL (fun _ _ => by unfold rdW MachineState.getMem; rw [hstE_mem])
          (by unfold rdW MachineState.getMem; rw [hstE_mem]; exact hPhL.hQcnt)
          (regionCEpochsLe_of_nonArena hm40 (by omega) hPhL.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hstE_mem]),
          (hstE_reg .x22 (by decide) (by decide)).trans hx22L⟩,
      fun h1 => by
        obtain ⟨_, _, hHSVP⟩ := hspL.2.2.2.2.2.2.2.1 h1
        have hSame : readOutVec (hAfterL hex.choose hex.choose_spec.1).choose outPtr k = readOutVec rL.1.1 outPtr k :=
          funext fun i => by unfold readOutVec rdW MachineState.getMem; rw [hstE_mem]
        rw [hSame]; exact hHSVP,
      hspL.2.2.2.2.2.2.2.2.2⟩

end Submission.Tower
