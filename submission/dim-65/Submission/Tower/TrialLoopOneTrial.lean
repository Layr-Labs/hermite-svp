import Submission.Tower.TrialLoopHelpers

/-!
# Outer Prime-Sweep Driver — Single-Trial `RandCps` Specification (`TrialLoopOneTrial`)

Proves the complete relocatable `RandCps` + `ProbEq` specification of ONE trial iteration
(`runPhaseCode [46..107]`, `TrialLoopCode.lean`) chaining:
1. `curEpoch += 1` + `scalePB0_spec` (`OFF_PB0 := p * OFF_B_ORIG`),
2. `samplePsi_spec` (`drawPsiCoords p Lp m` → nonzero `ψ ∈ F_p^m \ {0}`),
3. `Step1Trial` (`C.step1_spec` → `.hit` / `.abort` / `.ready`),
4. `runPhase_afterStep1Ready_spec` (`initBabaiAll` + `flagSampleAll` + `towerRun` + `BNE`),
matching `oneTrialModel` bit-for-bit in `ProbEq` within `maxOneTrialDetCyc + 28 * (q - q')` cycles!

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein Submission.Rand Submission.Math.ProthPrimes
open OracleComp

/-- **Exact Specification of ONE Trial (`runPhaseCode [46..107]`):**
Executes `curEpoch += 1`, `scalePB0`, `samplePsi`, `Step1Trial`, `initBabaiAll`, `flagSampleAll`,
and `towerRunCode`, matching `oneTrialModel` bit-for-bit in `ProbEq` within
`maxOneTrialDetCyc m isHeavy n1Out n1In + 28 * (q - q')` cycles!
- On `code = 0`: lands at `pb + 106` with `TrialMemInv ... (curEpoch + 1) q'`, `TrialLoopRegs` (with `curEpoch + 1`).
- On `code = 1` or `code = 2`: lands at `pb + 113` (`exit_ret`) with `x10 = BitVec.ofNat 64 code`
  and (when `code = 1`) certified `HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec st' outPtr k)`! -/
theorem runPhase_oneTrial_spec {p k : Nat} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    {basis : Basis k} (hS : TrialLoopAllSlices image myBase B)
    (C : Step0Step1Contract p k image B basis)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    {m trialRem pEnd pIdx s0Fp32 detSqFp32 n1TblPtr curEpoch n1Out n1In q : Nat} {isHeavy : Bool}
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hm1 : 1 ≤ m)
    (hs0Lo : 2 ^ 32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (hEpLt : curEpoch + 1 < 2 ^ 15)
    (hN1Out : n1Out < 2 ^ 63) (hN1In : n1In < 2 ^ 63) (hN1Pos : n1Out = 0 ∨ 1 ≤ n1In)
    {s : State}
    (hInv : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In curEpoch q isHeavy s)
    (hpc : s.pc = pcAt (myBase + TRIAL_OFF_PHASE + 46))
    (hR : TrialLoopRegs isHeavy trialRem pEnd pIdx s0Fp32 n1TblPtr curEpoch m k
            (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1 (Riscv.dataBase image)
            (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 s) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let outPtr := regs.output.1
    let trDet := maxOneTrialDetCyc m isHeavy n1Out n1In
    ∃ joint : ProbComp ((State × Nat × Nat) × (Nat × Nat)),
      RandCps image (some regs) s (Prod.fst <$> joint) (trDet + 28 * q) (trDet + 28 * q) ∧
      ProbEq (Prod.snd <$> joint) (oneTrialModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In q) ∧
      ∀ res ∈ support joint,
        let st' := res.1.1; let cy := res.1.2.2; let code := res.2.1; let q' := res.2.2
        MemExcept s st' (PhaseWritten sb outPtr m k) ∧
        rdW st' (sb + OFF_TRIAL_RA) = rdW s (sb + OFF_TRIAL_RA) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x22 → st'.getReg r = s.getReg r) ∧
        st'.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) ∧
        q' ≤ q ∧ res.1.2.1 ≤ trDet + 28 * (q - q') ∧ cy ≤ trDet + 28 * (q - q') ∧
        (code = 0 →
          st'.pc = pcAt (myBase + TRIAL_OFF_PHASE + 110) ∧
          TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + 1) q' isHeavy st' ∧
          TrialLoopRegs isHeavy trialRem pEnd pIdx s0Fp32 n1TblPtr (curEpoch + 1) m k outPtr (Riscv.dataBase image) sb st') ∧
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
  have hOutLe : outPtr + 8 * k ≤ sb := output_end_le_scratch hk hkp hp
  have hmk65 : m * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) (by omega)
  have hmk32 : 32 * m * k ≤ 135200 := by
    calc 32 * m * k = 32 * (m * k) := Nat.mul_assoc 32 m k
      _ ≤ 32 * (65 * 65) := Nat.mul_le_mul_left 32 hmk65
      _ = 135200 := by decide
  have hpIdx := hInv.hpIdx
  set e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)
  have heGetD : prothPrimeTable.getD pIdx ⟨1, 6, 3⟩ = e := by
    simp only [List.getD, List.getElem?_eq_getElem (by rw [prothPrimeTable_length]; exact hpIdx), Option.getD_some, e]
  have heBd := prothTable_entry_bounds ⟨pIdx, hpIdx⟩
  dsimp only at heBd
  set sp := Nat.log2 e.val - 3
  set Lp := sp + 4
  set pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
  set sTopSq := computeSTopSqModel pFp32 s0Fp32 detSqFp32
  have hpFpLo : 2 ^ 35 ≤ pFp32 := by
    have hlo : 2 ^ Nat.log2 e.val ≤ e.val := Nat.log2_self_le (Nat.ne_of_gt heBd.2.2.2.2.2.1)
    have hpow : 2 ^ Nat.log2 e.val * 2 ^ 32 = 2 ^ 35 * 2 ^ sp := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    exact Nat.le_div_iff_mul_le (Nat.two_pow_pos sp) |>.mpr (by rw [← hpow]; exact Nat.mul_le_mul_right _ hlo)
  have hpFpHi : pFp32 < 2 ^ 36 := by
    have hhi : e.val < 2 ^ (Nat.log2 e.val + 1) := Nat.lt_log2_self
    have hpow : 2 ^ (Nat.log2 e.val + 1) * 2 ^ 32 = 2 ^ 36 * 2 ^ sp := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    exact Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sp) |>.mpr (by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos 32))
  have hs0Hi33 : s0Fp32 < 2 ^ 33 := by split_ifs at hs0Hi <;> omega
  have hsTopBd := computeSTopSqModel_bounds hpFpLo hpFpHi hs0Lo hs0Hi33 hdetLo hdetHi
  -- 1. `[46..54]`: curEpoch += 1, call `scalePB0` (`9` steps + `≤ 66*m*k + 5` cyc)
  obtain ⟨a0, ra0, hpca0, hma0, hx22_a0, hra0⟩ :=
    step_addi_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 46) (by rw [runPhaseCode_length]; decide) hpc) hpc (by decide)
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 47) (by rw [runPhaseCode_length]; decide) hpca0) hpca0 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 48) (by rw [runPhaseCode_length]; decide) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 49) (by rw [runPhaseCode_length]; decide) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 50) (by rw [runPhaseCode_length]; decide) hpca3) hpca3 (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 51) (by rw [runPhaseCode_length]; decide) hpca4) hpca4 (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 52) (by rw [runPhaseCode_length]; decide) hpca5) hpca5 (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx13_a7, hra7⟩ :=
    step_mul_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 53) (by rw [runPhaseCode_length]; decide) hpca6) hpca6 (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx1_a8, hra8⟩ :=
    step_jal_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 54) (by rw [runPhaseCode_length]; decide) hpca7) hpca7
      (pcAt_jl_abs_tl (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hS.hSmall.2.2.2.2.2.2.1) (by decide)
  have ra08 := (((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8
  have hma8 : a8.mem = s.mem :=
    hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0)))))))
  have hx22_a8 : a8.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) := by
    rw [hra8 .x22 (by decide), hra7 .x22 (by decide), hra6 .x22 (by decide), hra5 .x22 (by decide),
        hra4 .x22 (by decide), hra3 .x22 (by decide), hra2 .x22 (by decide), hra1 .x22 (by decide),
        hx22_a0, hR.2.2.2.2.2.2.1, Common.bv64_add_sext12_nat (by decide)]
  have hsav_a8 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → a8.getReg r = s.getReg r := fun r hr h1 h22 => by
    have hne := isBabaiSaved_ne_tl hr
    exact (hra8 r h1).trans ((hra7 r hne.2.2.2.2.2.2.1).trans ((hra6 r hne.2.2.2.2.2.1).trans
      ((hra5 r hne.2.2.2.2.2.1).trans ((hra4 r hne.2.2.2.2.1).trans ((hra3 r hne.2.2.2.2.1).trans
        ((hra2 r hne.2.2.2.1).trans ((hra1 r hne.2.2.2.1).trans (hra0 r h22))))))))
  have hPB0Buf : BufOk regs image (sb + OFF_PB0) (4 * (m * k)) true :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_PB0; decide)
      (by unfold OFF_PB0 REGION_C_OFF; omega)
  have hBOrigBuf : BufOk regs image (sb + OFF_B_ORIG) (4 * (m * k)) false :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_B_ORIG; decide)
      (by unfold OFF_B_ORIG REGION_C_OFF; omega)
  have hPBuf : BufOk regs image (sb + OFF_P_LIMBS) 4 false :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_P_LIMBS; decide)
      (by unfold OFF_P_LIMBS REGION_C_OFF; omega)
  obtain ⟨sc, rsc, hpcsc, hmosc, hsc_eq, hsav_sc⟩ :=
    scalePB0_spec (regions := regs) (ret := pb + 55) hS.hScalePB0 hPB0Buf hBOrigBuf hPBuf
      (Or.inl (by unfold OFF_PB0 OFF_B_ORIG; omega))
      (Or.inl (by unfold OFF_PB0 OFF_P_LIMBS; omega)) (by omega)
      (by unfold rdW MachineState.getMem; rw [hma8]; exact hInv.hP3Zero)
      (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hpca8
      (by rw [hx1_a8])
      (by rw [hra8 .x10 (by decide), hra7 .x10 (by decide), hra6 .x10 (by decide), hra5 .x10 (by decide),
              hra4 .x10 (by decide), hra3 .x10 (by decide), hx10_a2, hra1 .x27 (by decide), hra0 .x27 (by decide),
              hR.2.2.2.2.2.2.2.2.2.2.2, hx10_a1, trial_lui_001, bv64_add])
      (by rw [hra8 .x11 (by decide), hra7 .x11 (by decide), hra6 .x11 (by decide), hra5 .x11 (by decide),
              hx11_a4, hra3 .x27 (by decide), hra2 .x27 (by decide), hra1 .x27 (by decide), hra0 .x27 (by decide),
              hR.2.2.2.2.2.2.2.2.2.2.2, hx11_a3, trial_lui_030, bv64_add])
      (by rw [hra8 .x12 (by decide), hra7 .x12 (by decide), hx12_a6, hra5 .x27 (by decide), hra4 .x27 (by decide),
              hra3 .x27 (by decide), hra2 .x27 (by decide), hra1 .x27 (by decide), hra0 .x27 (by decide),
              hR.2.2.2.2.2.2.2.2.2.2.2, hx12_a5, trial_lui_464, bv64_add])
      (by rw [hra8 .x13 (by decide), hx13_a7, hra6 .x23 (by decide), hra5 .x23 (by decide), hra4 .x23 (by decide),
              hra3 .x23 (by decide), hra2 .x23 (by decide), hra1 .x23 (by decide), hra0 .x23 (by decide),
              hra6 .x24 (by decide), hra5 .x24 (by decide), hra4 .x24 (by decide), hra3 .x24 (by decide),
              hra2 .x24 (by decide), hra1 .x24 (by decide), hra0 .x24 (by decide),
              hR.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.1]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : m * k < 2 ^ 64)])
  have hP_a8 : getU a8 (sb + OFF_P_LIMBS) 4 = e.val :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma8]).trans hInv.hPLimbs
  have hsc_pb0 : ∀ idx, idx < m * k →
      getU sc (sb + OFF_PB0 + 32 * idx) 4 = (getU sc (sb + OFF_B_ORIG + 32 * idx) 4 * e.val) % 2 ^ 256 := by
    intro idx hidx
    have hBorigEq : getU sc (sb + OFF_B_ORIG + 32 * idx) 4 = getU a8 (sb + OFF_B_ORIG + 32 * idx) 4 :=
      getU_congr fun t ht =>
        hmosc (sb + OFF_B_ORIG + 32 * idx + 8 * t)
          (by unfold OFF_B_ORIG REGION_C_OFF at *; omega) (by unfold OFF_PB0 OFF_B_ORIG; omega)
    rw [hsc_eq idx hidx, hP_a8, hBorigEq]
  have hme_sc_s : MemExcept s sc (PhaseWritten sb outPtr m k) := fun a ha hn => by
    rw [hmosc a ha (by by_contra hIn; push Not at hIn; apply hn; exact Or.inl ⟨by unfold OFF_PB0 at *; omega, by unfold OFF_PB0 OFF_B_ORIG at *; omega⟩)]
    unfold rdW MachineState.getMem; rw [hma8]
  have hsc_outPB0 : ∀ a, a < 2 ^ 64 → (a < sb + OFF_PB0 ∨ sb + OFF_PB0 + 32 * (m * k) ≤ a) → rdW sc a = rdW s a :=
    fun a ha hd => by rw [hmosc a ha hd]; unfold rdW MachineState.getMem; rw [hma8]
  have hsav_sc_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → sc.getReg r = s.getReg r := fun r hr h1 h22 =>
    (hsav_sc r hr).trans (hsav_a8 r hr h1 h22)
  have hx22_sc : sc.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) := (hsav_sc .x22 (by decide)).trans hx22_a8
  -- 2. `[55..63]`: setup & call `samplePsi` (`9` steps + `samplePsi_spec` `m * 845 + 30` cyc)
  obtain ⟨b0, rb0, hpcb0, hmb0, hx11_b0, hrb0⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 55) (by rw [runPhaseCode_length]; decide) hpcsc) hpcsc (by decide)
  obtain ⟨b1, rb1, hpcb1, hmb1, hx11_b1, hrb1⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 56) (by rw [runPhaseCode_length]; decide) hpcb0) hpcb0 (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ :=
    step_addi_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 57) (by rw [runPhaseCode_length]; decide) hpcb1) hpcb1 (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx12_b3, hrb3⟩ :=
    step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 58) (by rw [runPhaseCode_length]; decide) hpcb2) hpcb2 (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx5_b4, hrb4⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 59) (by rw [runPhaseCode_length]; decide) hpcb3) hpcb3 (by decide)
  obtain ⟨b5, rb5, hpcb5, hmb5, hx5_b5, hrb5⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 60) (by rw [runPhaseCode_length]; decide) hpcb4) hpcb4 (by decide)
  have hSpBuf : BufOk regs image (sb + OFF_S_P_SHIFT) 1 false :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_S_P_SHIFT; decide)
      (by unfold OFF_S_P_SHIFT REGION_C_OFF; omega)
  have hx5_b5eq : b5.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
    rw [hx5_b5, hrb4 .x27 (by decide), hrb3 .x27 (by decide), hrb2 .x27 (by decide),
        hrb1 .x27 (by decide), hrb0 .x27 (by decide), hsav_sc_s .x27 (by decide) (by decide) (by decide),
        hR.2.2.2.2.2.2.2.2.2.2.2, hx5_b4, trial_lui_465, bv64_add]
  obtain ⟨b6, rb6, hpcb6, hmb6, hx13_b6, hrb6⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 61) (by rw [runPhaseCode_length]; decide) hpcb5) hpcb5 hSpBuf
      (i := 0) (by decide) (by rw [hx5_b5eq, ← bv64_add, BitVec.add_assoc, trial_add_465_sp, Nat.mul_zero, Nat.add_zero, bv64_add]) (by decide)
  obtain ⟨b7, rb7, hpcb7, hmb7, hx13_b7, hrb7⟩ :=
    step_addi_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 62) (by rw [runPhaseCode_length]; decide) hpcb6) hpcb6 (by decide)
  obtain ⟨b8, rb8, hpcb8, hmb8, hx1_b8, hrb8⟩ :=
    step_jal_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 63) (by rw [runPhaseCode_length]; decide) hpcb7) hpcb7
      (pcAt_jl_abs_tl (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hS.hSmall.2.2.2.2.2.2.2.1) (by decide)
  have rb08 := (((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8
  have hmb8 : b8.mem = sc.mem :=
    hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0)))))))
  have hsav_b8 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → b8.getReg r = s.getReg r := fun r hr h1 h22 => by
    have hne := isBabaiSaved_ne_tl hr
    exact (hrb8 r h1).trans ((hrb7 r hne.2.2.2.2.2.2.1).trans ((hrb6 r hne.2.2.2.2.2.2.1).trans
      ((hrb5 r hne.1).trans ((hrb4 r hne.1).trans ((hrb3 r hne.2.2.2.2.2.1).trans
        ((hrb2 r hne.2.2.2.1).trans ((hrb1 r hne.2.2.2.2.1).trans ((hrb0 r hne.2.2.2.2.1).trans
          (hsav_sc_s r hr h1 h22)))))))))
  have hx22_b8 : b8.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) :=
    (hrb8 .x22 (by decide)).trans ((hrb7 .x22 (by decide)).trans ((hrb6 .x22 (by decide)).trans
      ((hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans
        ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((hrb0 .x22 (by decide)).trans hx22_sc))))))))
  have hPsiBuf : BufOk regs image (sb + OFF_PSI_ARR) (4 * m) true :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_PSI_ARR; decide)
      (by unfold OFF_PSI_ARR REGION_C_OFF; omega)
  have hP_b8 : getU b8 (sb + OFF_P_LIMBS) 4 = e.val :=
    (getU_congr fun i hi => by
      unfold rdW MachineState.getMem; rw [hmb8]
      exact hsc_outPB0 _ (by unfold OFF_P_LIMBS REGION_C_OFF at *; omega)
        (by unfold OFF_PB0 OFF_P_LIMBS; omega)).trans hInv.hPLimbs
  have hx11_b1eq : b1.getReg .x11 = BitVec.ofNat 64 (sb + OFF_P_LIMBS) := by
    rw [hx11_b1, hrb0 .x27 (by decide), hsav_sc_s .x27 (by decide) (by decide) (by decide),
        hR.2.2.2.2.2.2.2.2.2.2.2, hx11_b0, trial_lui_464, bv64_add]
  obtain ⟨μPsi, hPsiFst, hPsiRc, hPsiSupp⟩ :=
    samplePsi_spec (regions := regs) (ret := pb + 64) (Lp := Lp) hS.hSamplePsi hPsiBuf hPBuf
      (Or.inr (by unfold OFF_P_LIMBS OFF_PSI_ARR; omega)) (by omega) (by omega) (by omega)
      (by unfold rdW MachineState.getMem; rw [hmb8]
          exact (hsc_outPB0 _ (by unfold OFF_P_LIMBS REGION_C_OFF at *; omega) (by unfold OFF_PB0 OFF_P_LIMBS; omega)).trans hInv.hP3Zero)
      (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hpcb8
      (by rw [hx1_b8])
      (by rw [hrb8 .x10 (by decide), hrb7 .x10 (by decide), hrb6 .x10 (by decide), hrb5 .x10 (by decide),
              hrb4 .x10 (by decide), hrb3 .x10 (by decide), hx10_b2, hx11_b1eq, Common.bv64_add_sext12_nat (by decide)]
          exact congrArg (BitVec.ofNat 64) (by dsimp only [OFF_P_LIMBS, OFF_PSI_ARR]))
      (by rw [hrb8 .x11 (by decide), hrb7 .x11 (by decide), hrb6 .x11 (by decide), hrb5 .x11 (by decide),
              hrb4 .x11 (by decide), hrb3 .x11 (by decide), hrb2 .x11 (by decide), hx11_b1eq])
      (by rw [hrb8 .x12 (by decide), hrb7 .x12 (by decide), hrb6 .x12 (by decide), hrb5 .x12 (by decide),
              hrb4 .x12 (by decide), hx12_b3, hrb2 .x23 (by decide), hrb1 .x23 (by decide), hrb0 .x23 (by decide),
              hsav_sc_s .x23 (by decide) (by decide) (by decide), hR.2.2.2.2.2.2.2.1])
      (by rw [hrb8 .x13 (by decide), hx13_b7, hx13_b6, Nat.mul_zero, Nat.add_zero]
          have hm5 : b5.mem = sc.mem := hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0))))
          have hrd : rdW b5 (sb + OFF_S_P_SHIFT) = BitVec.ofNat 64 sp := by
            have h1 : rdW b5 (sb + OFF_S_P_SHIFT) = rdW sc (sb + OFF_S_P_SHIFT) := by
              unfold rdW MachineState.getMem; rw [hm5]
            rw [h1]
            exact (hsc_outPB0 _ (by unfold OFF_S_P_SHIFT REGION_C_OFF at *; omega)
              (by unfold OFF_PB0 OFF_S_P_SHIFT; omega)).trans hInv.hSpMem
          rw [hrd, Common.bv64_add_sext12_nat (by decide)])
  rw [hP_b8] at hPsiFst hPsiSupp
  let jPsi : ProbComp ((State × Nat × Nat) × Option (List Nat)) := (fun t => (t.2, t.1)) <$> μPsi
  have hPsiRc' : RandCps image (some regs) b8 (Prod.fst <$> jPsi) (m * 845 + 30) (m * 845 + 30) := by
    have : (Prod.fst <$> jPsi) = (Prod.snd <$> μPsi) := by simp only [jPsi, Functor.map_map]
    rw [this]; exact hPsiRc
  have hPsiPeq : ProbEq (Prod.snd <$> jPsi) (drawPsiCoords e.val Lp m) := by
    have : (Prod.snd <$> jPsi) = (Prod.fst <$> μPsi) := by simp only [jPsi, Functor.map_map]
    rw [this]; exact ProbEq.of_eq hPsiFst
  -- 3. Continuation from `pb + 64` after `samplePsi` returns `(stPsi, oxs)`:
  let afterPsiMdl (oxs : Option (List Nat)) : ProbComp (Nat × Nat) :=
    match oxs with
    | none => pure (0, q)
    | some xs =>
      if ∃ x ∈ xs, x ≠ 0 then
        match C.step1Outcome m isHeavy pIdx s0Fp32 xs with
        | .hit => pure (1, q)
        | .abort => pure (0, q)
        | .ready M_b D_b dShift M_k P_k isShort =>
          afterStep1ReadyModel m k hm1 isHeavy sb sTopSq dShift n1Out n1In q M_b D_b M_k P_k isShort
      else
        pure (0, q)
  set remDet := STEP1_MAX_CYC + 1300000 + maxTowerRunDetCyc m isHeavy n1Out n1In
  have hAfterPsi : ∀ pP ∈ support jPsi,
      ∃ jA : ProbComp ((State × Nat × Nat) × (Nat × Nat)),
        RandCps image (some regs) pP.1.1 (Prod.fst <$> jA) (remDet + 28 * q) (remDet + 28 * q) ∧
        ProbEq (Prod.snd <$> jA) (afterPsiMdl pP.2) ∧
        ∀ res ∈ support jA,
          let st' := res.1.1; let cy := res.1.2.2; let code := res.2.1; let q' := res.2.2
          MemExcept pP.1.1 st' (PhaseWritten sb outPtr m k) ∧
          rdW st' (sb + OFF_TRIAL_RA) = rdW pP.1.1 (sb + OFF_TRIAL_RA) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x22 → st'.getReg r = s.getReg r) ∧
          st'.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) ∧
          q' ≤ q ∧ res.1.2.1 ≤ remDet + 28 * (q - q') ∧ cy ≤ remDet + 28 * (q - q') ∧
          (code = 0 →
            st'.pc = pcAt (pb + 110) ∧
            TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + 1) q' isHeavy st' ∧
            TrialLoopRegs isHeavy trialRem pEnd pIdx s0Fp32 n1TblPtr (curEpoch + 1) m k outPtr db sb st') ∧
          (code = 1 →
            st'.pc = pcAt (pb + 117) ∧ st'.getReg .x10 = 1#64 ∧
            HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec st' outPtr k)) ∧
          (code = 2 → st'.pc = pcAt (pb + 117) ∧ st'.getReg .x10 = 2#64) ∧
          (code = 0 ∨ code = 1 ∨ code = 2) := by
    intro pP hpP
    simp only [jPsi, support_map, Set.mem_image] at hpP
    rcases hpP with ⟨⟨oxs, stP, stN, cyN⟩, hmemP, hEqP⟩
    subst hEqP; dsimp only
    obtain ⟨hpc64, hmoP, hsavP, hMatchP⟩ := hPsiSupp oxs stP stN cyN hmemP
    have hsavP_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → stP.getReg r = s.getReg r := fun r hr h1 h22 =>
      (hsavP r hr).trans (hsav_b8 r hr h1 h22)
    have hx22_P : stP.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) := (hsavP .x22 (by decide)).trans hx22_b8
    have hP_nonWrite : ∀ a, a < 2 ^ 64 →
        (a < sb + OFF_PB0 ∨ sb + OFF_PB0 + 32 * (m * k) ≤ a) →
        (a < sb + OFF_PSI_ARR ∨ sb + OFF_PSI_ARR + 32 * m ≤ a) →
        rdW stP a = rdW s a := fun a ha h1 h2 => by
      rw [hmoP a ha h2]; unfold rdW MachineState.getMem; rw [hmb8]; exact hsc_outPB0 a ha h1
    have hInvP : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In curEpoch q isHeavy stP :=
      trialMemInv_update hInv
        (fun a ha => by
          have ha' : InRange a sb (sb + 16) ∨
              InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * m * k) ∨
              InRange a (sb + OFF_LEVEL_DESC) (sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES) ∨
              InRange a (sb + OFF_P_LIMBS) (sb + OFF_P_LIMBS + 32) ∨
              InRange a (sb + OFF_T_SQ) (sb + OFF_T_SQ + 16) ∨
              InRange a (sb + OFF_S_P_SHIFT) (sb + OFF_S_TOP_SQ + 16) ∨
              InRange a db (2 ^ 64) := ha
          have haLt : a < 2 ^ 64 := by
            rcases ha' with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact lt_of_lt_of_le h2 (by dsimp only [REGION_C_OFF] at *; omega)
            · exact lt_of_lt_of_le h2 (by dsimp only [OFF_B_ORIG, REGION_C_OFF] at *; omega)
            · exact lt_of_lt_of_le h2 (by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, REGION_C_OFF] at *; omega)
            · exact lt_of_lt_of_le h2 (by dsimp only [OFF_P_LIMBS, REGION_C_OFF] at *; omega)
            · exact lt_of_lt_of_le h2 (by dsimp only [OFF_T_SQ, REGION_C_OFF] at *; omega)
            · exact lt_of_lt_of_le h2 (by dsimp only [OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at *; omega)
            · exact h2
          have hmk32' : 32 * (m * k) ≤ 135200 := by rw [← Nat.mul_assoc]; exact hmk32
          have h32m : 32 * m ≤ 2080 := by omega
          exact hP_nonWrite a haLt
            (by rcases ha' with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_PB0]; omega))
                · exact Or.inr (le_trans (by dsimp only [OFF_PB0, OFF_B_ORIG]; omega) h1)
                · exact Or.inr (le_trans (by dsimp only [OFF_PB0, OFF_LEVEL_DESC]; omega) h1)
                · exact Or.inr (le_trans (by dsimp only [OFF_PB0, OFF_P_LIMBS]; omega) h1)
                · exact Or.inr (le_trans (by dsimp only [OFF_PB0, OFF_T_SQ]; omega) h1)
                · exact Or.inr (le_trans (by dsimp only [OFF_PB0, OFF_S_P_SHIFT]; omega) h1)
                · exact Or.inr (le_trans (by dsimp only [OFF_PB0, REGION_C_OFF]; omega : sb + OFF_PB0 + 32 * (m * k) ≤ sb + REGION_C_OFF) (hSbDb.trans h1)))
            (by rcases ha' with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_PSI_ARR]; omega))
                · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_PSI_ARR, OFF_B_ORIG]; omega))
                · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_PSI_ARR, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES]; omega))
                · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_PSI_ARR, OFF_P_LIMBS]; omega))
                · exact Or.inr (le_trans (by dsimp only [OFF_PSI_ARR, OFF_T_SQ]; omega) h1)
                · exact Or.inr (le_trans (by dsimp only [OFF_PSI_ARR, OFF_S_P_SHIFT]; omega) h1)
                · exact Or.inr (le_trans (by dsimp only [OFF_PSI_ARR, REGION_C_OFF]; omega : sb + OFF_PSI_ARR + 32 * m ≤ sb + REGION_C_OFF) (hSbDb.trans h1))))
        (by have hmk32' : 32 * (m * k) ≤ 135200 := by rw [← Nat.mul_assoc]; exact hmk32
            have hq : ∀ off, off < 32 → rdW stP (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho =>
              hP_nonWrite _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                (Or.inr (by dsimp only [OFF_PB0, OFF_QCNT256]; omega)) (Or.inr (by dsimp only [OFF_PSI_ARR, OFF_QCNT256]; omega))
            dsimp only; rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hInv.hQcnt)
        (regionCEpochsLe_of_nonArena hm40 (by omega) hInv.hEpochs fun a h1 h2 => by
          have h1' : sb + REGION_C_OFF ≤ a := h1
          have h2' : a < sb + REGION_C_OFF + arenaTotalBytes m := h2
          have hmk32' : 32 * (m * k) ≤ 135200 := by rw [← Nat.mul_assoc]; exact hmk32
          exact hP_nonWrite a (lt_of_lt_of_le h2' (hSbArenaDb.trans hDb64))
            (Or.inr (le_trans (by dsimp only [OFF_PB0, REGION_C_OFF]; omega) h1'))
            (Or.inr (le_trans (by dsimp only [OFF_PSI_ARR, REGION_C_OFF]; omega) h1')))
    have hAbortAt64 : stP.getReg .x10 = 0#64 →
        ∃ jA : ProbComp ((State × Nat × Nat) × (Nat × Nat)),
          RandCps image (some regs) stP (Prod.fst <$> jA) (remDet + 28 * q) (remDet + 28 * q) ∧
          ProbEq (Prod.snd <$> jA) (pure (0, q)) ∧
          ∀ res ∈ support jA,
            let st' := res.1.1; let cy := res.1.2.2; let code := res.2.1; let q' := res.2.2
            MemExcept stP st' (PhaseWritten sb outPtr m k) ∧
            rdW st' (sb + OFF_TRIAL_RA) = rdW stP (sb + OFF_TRIAL_RA) ∧
            (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x22 → st'.getReg r = s.getReg r) ∧
            st'.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) ∧
            q' ≤ q ∧ res.1.2.1 ≤ remDet + 28 * (q - q') ∧ cy ≤ remDet + 28 * (q - q') ∧
            (code = 0 →
              st'.pc = pcAt (pb + 110) ∧
              TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + 1) q' isHeavy st' ∧
              TrialLoopRegs isHeavy trialRem pEnd pIdx s0Fp32 n1TblPtr (curEpoch + 1) m k outPtr db sb st') ∧
            (code = 1 →
              st'.pc = pcAt (pb + 117) ∧ st'.getReg .x10 = 1#64 ∧
              HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec st' outPtr k)) ∧
            (code = 2 → st'.pc = pcAt (pb + 117) ∧ st'.getReg .x10 = 2#64) ∧
            (code = 0 ∨ code = 1 ∨ code = 2) := fun hx10 => by
      obtain ⟨e0, re0, hpce0, hme0, hre0⟩ :=
        step_beq_taken_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 64) (by rw [runPhaseCode_length]; decide) hpc64) hpc64
          (by rw [hx10, getReg_x0]) (pcAt_br_tl pb rfl (by decide) (by decide))
      have hJ := joint_of_guardedRuns (0, q) re0
      refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
      have hInvE : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + 1) q isHeavy e0 :=
        trialMemInv_update hInvP
          (fun _ _ => by unfold rdW MachineState.getMem; rw [hme0])
          (by unfold rdW MachineState.getMem; rw [hme0]; exact hInvP.hQcnt)
          (regionCEpochsLe_mono (by omega) (regionCEpochsLe_of_nonArena hm40 (by omega) hInvP.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hme0]))
      refine ⟨MemExcept.of_mem_eq hme0 _, by unfold rdW MachineState.getMem; rw [hme0],
        fun r hr h1 h22 => (hre0 r).trans (hsavP_s r (isBabaiSaved_of_calleeSaved hr) h1 h22), (hre0 .x22).trans hx22_P,
        le_refl _, by omega, by omega, fun _ => ⟨hpce0, hInvE,
          (hre0 .x8).trans ((hsavP_s .x8 (by decide) (by decide) (by decide)).trans hR.1),
          (hre0 .x9).trans ((hsavP_s .x9 (by decide) (by decide) (by decide)).trans hR.2.1),
          (hre0 .x18).trans ((hsavP_s .x18 (by decide) (by decide) (by decide)).trans hR.2.2.1),
          (hre0 .x19).trans ((hsavP_s .x19 (by decide) (by decide) (by decide)).trans hR.2.2.2.1),
          (hre0 .x20).trans ((hsavP_s .x20 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.1),
          (hre0 .x21).trans ((hsavP_s .x21 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.1),
          (hre0 .x22).trans hx22_P,
          (hre0 .x23).trans ((hsavP_s .x23 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1),
          (hre0 .x24).trans ((hsavP_s .x24 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.1),
          (hre0 .x25).trans ((hsavP_s .x25 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.1),
          (hre0 .x26).trans ((hsavP_s .x26 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.2.1),
          (hre0 .x27).trans ((hsavP_s .x27 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.2.2)⟩,
        (fun h => by cases h), (fun h => by cases h), Or.inl rfl⟩
    cases oxs with
    | none => dsimp only [afterPsiMdl]; exact hAbortAt64 hMatchP
    | some xs =>
      dsimp only [afterPsiMdl]
      rcases hMatchP with ⟨hxsLen, hxsMem, hx10P⟩
      by_cases hnz : ∃ x ∈ xs, x ≠ 0
      · simp only [hnz, ↓reduceIte] at hx10P ⊢
        -- `[64..68]`: BEQ nt + call `injectSuperRowLast` (`≤ 450,000` cyc)
        obtain ⟨c0, rc0, hpcc0, hmc0, hrc0⟩ :=
          step_beq_nt_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 64) (by rw [runPhaseCode_length]; decide) hpc64) hpc64
            (by rw [hx10P, getReg_x0]; decide)
        obtain ⟨sr0, rsr0, hpcsr0, hmsr0, hx10_sr0, hrsr0⟩ :=
          step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 65) (by rw [runPhaseCode_length]; decide) hpcc0) hpcc0 (by decide)
        obtain ⟨sr1, rsr1, hpcsr1, hmsr1, hx11_sr1, hrsr1⟩ :=
          step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 66) (by rw [runPhaseCode_length]; decide) hpcsr0) hpcsr0 (by decide)
        obtain ⟨sr2, rsr2, hpcsr2, hmsr2, hx12_sr2, hrsr2⟩ :=
          step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 67) (by rw [runPhaseCode_length]; decide) hpcsr1) hpcsr1 (by decide)
        obtain ⟨sr3, rsr3, hpcsr3, hmsr3, hx1_sr3, hrsr3⟩ :=
          step_jal_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 68) (by rw [runPhaseCode_length]; decide) hpcsr2) hpcsr2
            (pcAt_jl_abs_tl (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) (by have := hS.hSuperRowSmall; omega)) (by decide)
        have rsrAll := (((rc0.thenDo rsr0).thenDo rsr1).thenDo rsr2).thenDo rsr3
        have hmsr3_P : sr3.mem = stP.mem := hmsr3.trans (hmsr2.trans (hmsr1.trans (hmsr0.trans hmc0)))
        have hsav_sr3 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → sr3.getReg r = s.getReg r := fun r hr h1 h22 => by
          have hne := isBabaiSaved_ne_tl hr
          exact (hrsr3 r h1).trans ((hrsr2 r hne.2.2.2.2.2.1).trans ((hrsr1 r hne.2.2.2.2.1).trans
            ((hrsr0 r hne.2.2.2.1).trans ((hrc0 r).trans (hsavP_s r hr h1 h22)))))
        have hx22_sr3 : sr3.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) :=
          (hrsr3 .x22 (by decide)).trans ((hrsr2 .x22 (by decide)).trans ((hrsr1 .x22 (by decide)).trans
            ((hrsr0 .x22 (by decide)).trans ((hrc0 .x22).trans hx22_P))))
        have hSaveBuf : BufOk regs image (sb + SUPER_SAVE_OFF) 7 true :=
          scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold SUPER_SAVE_OFF; decide)
            (by unfold SUPER_SAVE_OFF REGION_C_OFF; omega)
        have hTmpBuf : BufOk regs image (sb + SUPER_TMP_OFF) (4 * k) true :=
          scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold SUPER_TMP_OFF; decide)
            (by unfold SUPER_TMP_OFF REGION_C_OFF; omega)
        have hPB0LastBuf : BufOk regs image (sb + 0x001000 + 32 * (m - 1) * k) (4 * k) true := by
          have h1 := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk
            (off := 0x001000 + 32 * (m - 1) * k) (words := 4 * k) (w := true)
            (by rw [show 0x001000 + 32 * (m - 1) * k = 8 * (512 + 4 * (m - 1) * k) by ring]; exact Nat.mul_mod_right 8 _) (by
              have hmk1 : 32 * (m - 1) * k + 8 * (4 * k) = 32 * m * k := by
                rw [show 32 * (m - 1) * k + 8 * (4 * k) = 32 * ((m - 1) + 1) * k by ring, Nat.sub_add_cancel hm1]
              unfold REGION_C_OFF; omega)
          simpa only [Nat.add_assoc] using h1
        have hBOrigBufSR : BufOk regs image (sb + 0x030000) (4 * m * k) false := by
          simpa only [OFF_B_ORIG, Nat.mul_assoc] using hBOrigBuf
        have hPsiBufSR : BufOk regs image (sb + 0x464020) (4 * m) true := hPsiBuf
        have hsb64 : sb + 0x500000 < 2 ^ 64 := lt_of_le_of_lt (by unfold REGION_C_OFF at hSbDb; omega) hDbLt
        have hpbHi : pb + 121 < 2 ^ 17 := by
          have h1 := hS.hSmall.1; unfold TRIAL_TOTAL_LEN at h1; dsimp only [pb]; unfold TRIAL_OFF_PHASE; clear * - h1; omega
        obtain ⟨sSup, rsSup, hpcsSup, hme_sSup, hSupLast, hSupPsi, hsav_sSup⟩ :=
          injectSuperRowLast_spec (regions := regs) (ret := pb + 69) hS.hSuperRow hS.hScalePB0
            (by have := hS.hSuperRowSmall; have := hS.hSmall.2.2.2.2.2.2.1; omega)
            (by have := hS.hSuperRowSmall; have := hS.hSmall.2.2.2.2.2.2.1; omega)
            hS.hSuperRowSmall hm1 (by omega) hk (by omega) hSaveBuf hTmpBuf hPB0LastBuf hBOrigBufSR hPsiBufSR hsb64
            (fun j hj => by unfold rdW MachineState.getMem; rw [hmsr3_P]; exact (hxsMem j (by omega)).2.2)
            (by clear * - hpbHi; omega)
            hpcsr3 (by rw [hx1_sr3])
            (by rw [hrsr3 .x10 (by decide), hrsr2 .x10 (by decide), hrsr1 .x10 (by decide), hx10_sr0,
                    hrc0 .x27, hsavP_s .x27 (by decide) (by decide) (by decide), hR.2.2.2.2.2.2.2.2.2.2.2])
            (by rw [hrsr3 .x11 (by decide), hrsr2 .x11 (by decide), hx11_sr1, hrsr0 .x23 (by decide),
                    hrc0 .x23, hsavP_s .x23 (by decide) (by decide) (by decide), hR.2.2.2.2.2.2.2.1])
            (by rw [hrsr3 .x12 (by decide), hx12_sr2, hrsr1 .x24 (by decide), hrsr0 .x24 (by decide),
                    hrc0 .x24, hsavP_s .x24 (by decide) (by decide) (by decide), hR.2.2.2.2.2.2.2.2.1])
        have hme_sSup_P : MemExcept stP sSup (PhaseWritten sb outPtr m k) :=
          (MemExcept.of_mem_eq hmsr3_P _).trans
            (fun a ha hn => hme_sSup a ha fun hw => hn (superRowWritten_sub_phaseWritten (by omega) (by omega) hw))
        have hsav_sSup_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → sSup.getReg r = s.getReg r := fun r hr h1 h22 =>
          (hsav_sSup r hr h1).trans (hsav_sr3 r hr h1 h22)
        have hx22_sSup : sSup.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) :=
          (hsav_sSup .x22 (by decide) (by decide)).trans hx22_sr3
        -- `[69..73]`: setup & call `Step1Trial`
        obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ :=
          step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 69) (by rw [runPhaseCode_length]; decide) hpcsSup) hpcsSup (by decide)
        obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ :=
          step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 70) (by rw [runPhaseCode_length]; decide) hpcc1) hpcc1 (by decide)
        obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ :=
          step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 71) (by rw [runPhaseCode_length]; decide) hpcc2) hpcc2 (by decide)
        obtain ⟨c4, rc4, hpcc4, hmc4, hx13_c4, hrc4⟩ :=
          step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 72) (by rw [runPhaseCode_length]; decide) hpcc3) hpcc3 (by decide)
        obtain ⟨c5, rc5, hpcc5, hmc5, hx1_c5, hrc5⟩ :=
          step_jal_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 73) (by rw [runPhaseCode_length]; decide) hpcc4) hpcc4
            (pcAt_jl_abs_tl (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hS.hSmall.2.2.1) (by decide)
        have rc15 := (((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5
        have hmc5 : c5.mem = sSup.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))
        have hsav_c5 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → c5.getReg r = s.getReg r := fun r hr h1 h22 => by
          have hne := isBabaiSaved_ne_tl hr
          exact (hrc5 r h1).trans ((hrc4 r hne.2.2.2.2.2.2.1).trans ((hrc3 r hne.2.2.2.2.2.1).trans
            ((hrc2 r hne.2.2.2.2.1).trans ((hrc1 r hne.2.2.2.1).trans (hsav_sSup_s r hr h1 h22)))))
        have hx22_c5 : c5.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) :=
          (hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans
            ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hx22_sSup))))
        have hc5_notSR : ∀ a, a < 2 ^ 64 → ¬SuperRowWritten sb m k a → rdW c5 a = rdW stP a := fun a ha hnot => by
          have h1 : rdW c5 a = rdW sSup a := by unfold rdW MachineState.getMem; rw [hmc5]
          rw [h1, hme_sSup.rdW_eq ha hnot]; unfold rdW MachineState.getMem; rw [hmsr3_P]
        have hNotSR_of_range : ∀ a, (sb ≤ a ∧ a < sb + 0x100) ∨ (sb + 0x030000 ≤ a ∧ a < sb + 0x464020) ∨
            (sb + 0x464840 ≤ a) → ¬SuperRowWritten sb m k a := fun a h hW => by
          unfold SuperRowWritten at hW
          rcases hW with ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨w1, w2⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 <;> omega
        have hmk4225 : m * k ≤ 4225 := Nat.mul_le_mul (by omega : m ≤ 65) (by omega : k ≤ 65)
        have h32mk : 32 * m * k ≤ 135200 := by rw [Nat.mul_assoc]; clear * - hmk4225; omega
        have hm1k_le : (m - 1) * k ≤ 4225 := le_trans (Nat.mul_le_mul_right k (Nat.sub_le m 1)) hmk4225
        obtain ⟨s1, rs1, hpcs1, hme_s1, hsav_s1, hOutS1⟩ :=
          C.step1_spec (isHeavy := isHeavy) (psi := xs) (ret := pb + 74) (detSqFp32 := detSqFp32) (s0Fp32 := s0Fp32)
            hpIdx hInv.hpMode hm40 hmk
            (C.step0Post_congr (fun a ha => hc5_notSR a
              (by change (sb ≤ a ∧ a < sb + 16) ∨ (sb + OFF_B_ORIG ≤ a ∧ a < sb + OFF_B_ORIG + 32 * m * k) ∨
                    (sb + OFF_T_SQ ≤ a ∧ a < sb + OFF_T_SQ + 16) at ha
                  rcases ha with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                  · clear * - hsb64 h2; omega
                  · unfold OFF_B_ORIG at h2; clear * - hsb64 h32mk h2; omega
                  · unfold OFF_T_SQ at h2; clear * - hsb64 h2; omega)
              (hNotSR_of_range a (by
                  change (sb ≤ a ∧ a < sb + 16) ∨ (sb + OFF_B_ORIG ≤ a ∧ a < sb + OFF_B_ORIG + 32 * m * k) ∨
                    (sb + OFF_T_SQ ≤ a ∧ a < sb + OFF_T_SQ + 16) at ha
                  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨h1, by clear * - h2; omega⟩
                  · unfold OFF_B_ORIG at h1 h2; exact Or.inr (Or.inl ⟨h1, by clear * - h32mk h2; omega⟩)
                  · unfold OFF_T_SQ at h1; exact Or.inr (Or.inr (by clear * - h1; omega))))) hInvP.hStep0)
            hs0Lo hs0Hi hdetLo hdetHi
            ((hc5_notSR _ (by change sb + 0 < 2 ^ 64; clear * - hsb64; omega)
              (hNotSR_of_range _ (Or.inl (by change sb ≤ sb + 0 ∧ sb + 0 < sb + 0x100; omega)))).trans hInvP.hDetLo)
            ((hc5_notSR _ (by change sb + 8 < 2 ^ 64; clear * - hsb64; omega)
              (hNotSR_of_range _ (Or.inl (by change sb ≤ sb + 8 ∧ sb + 8 < sb + 0x100; omega)))).trans hInvP.hDetHi)
            ((getU_congr fun t ht => hc5_notSR _ (by change sb + OFF_P_LIMBS + 8 * t < 2 ^ 64; unfold OFF_P_LIMBS; clear * - hsb64 ht; omega)
              (hNotSR_of_range _ (Or.inr (Or.inl (by change sb + 0x030000 ≤ sb + OFF_P_LIMBS + 8 * t ∧ sb + OFF_P_LIMBS + 8 * t < sb + 0x464020; unfold OFF_P_LIMBS; clear * - ht; omega))))).trans hInvP.hPLimbs)
            ((hc5_notSR _ (by change sb + OFF_P_LIMBS + 24 < 2 ^ 64; unfold OFF_P_LIMBS; clear * - hsb64; omega)
              (hNotSR_of_range _ (Or.inr (Or.inl (by change sb + 0x030000 ≤ sb + OFF_P_LIMBS + 24 ∧ sb + OFF_P_LIMBS + 24 < sb + 0x464020; unfold OFF_P_LIMBS; clear * -; omega))))).trans hInvP.hP3Zero)
            ((hc5_notSR _ (by change sb + OFF_S_P_SHIFT < 2 ^ 64; unfold OFF_S_P_SHIFT; clear * - hsb64; omega)
              (hNotSR_of_range _ (Or.inr (Or.inr (by change sb + 0x464840 ≤ sb + OFF_S_P_SHIFT; unfold OFF_S_P_SHIFT; clear * -; omega))))).trans hInvP.hSpMem)
            ((hc5_notSR _ (by change sb + OFF_S_TOP_SQ < 2 ^ 64; unfold OFF_S_TOP_SQ; clear * - hsb64; omega)
              (hNotSR_of_range _ (Or.inr (Or.inr (by change sb + 0x464840 ≤ sb + OFF_S_TOP_SQ; unfold OFF_S_TOP_SQ; clear * -; omega))))).trans hInvP.hSTopLo)
            ((hc5_notSR _ (by change sb + OFF_S_TOP_SQ + 8 < 2 ^ 64; unfold OFF_S_TOP_SQ; clear * - hsb64; omega)
              (hNotSR_of_range _ (Or.inr (Or.inr (by change sb + 0x464840 ≤ sb + OFF_S_TOP_SQ + 8; unfold OFF_S_TOP_SQ; clear * -; omega))))).trans hInvP.hSTopHi)
            (fun r c hr hc => by
              have hidx_lt : r * k + c < (m - 1) * k := by
                have h1 : (r + 1) * k ≤ (m - 1) * k := Nat.mul_le_mul_right k hr
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              have h1 : getU c5 (sb + OFF_PB0 + 32 * (r * k + c)) 4 = getU sc (sb + OFF_PB0 + 32 * (r * k + c)) 4 :=
                getU_congr fun t ht => by
                  rw [hc5_notSR _ (by unfold OFF_PB0; clear * - hsb64 hm1k_le hidx_lt ht; omega) (by
                    unfold SuperRowWritten OFF_PB0
                    have h32 : 32 * (m - 1) * k = 32 * ((m - 1) * k) := by ring
                    rintro (⟨_, w2⟩ | ⟨w1, _⟩ | ⟨w1, _⟩)
                    · clear * - w2; omega
                    · clear * - h32 hidx_lt ht w1; omega
                    · clear * - hm1k_le hidx_lt ht w1; omega)]
                  rw [hmoP _ (by unfold OFF_PB0; clear * - hsb64 hm1k_le hidx_lt ht; omega) (by unfold OFF_PB0 OFF_PSI_ARR; clear * - hm1k_le hidx_lt ht; omega)]
                  unfold rdW MachineState.getMem; rw [hmb8]
              have h2 : getU c5 (sb + OFF_B_ORIG + 32 * (r * k + c)) 4 = getU sc (sb + OFF_B_ORIG + 32 * (r * k + c)) 4 :=
                getU_congr fun t ht => by
                  rw [hc5_notSR _ (by unfold OFF_B_ORIG; clear * - hsb64 hm1k_le hidx_lt ht; omega)
                    (hNotSR_of_range _ (Or.inr (Or.inl (by unfold OFF_B_ORIG; clear * - hm1k_le hidx_lt ht; omega))))]
                  rw [hmoP _ (by unfold OFF_B_ORIG; clear * - hsb64 hm1k_le hidx_lt ht; omega) (by unfold OFF_B_ORIG OFF_PSI_ARR; clear * - hm1k_le hidx_lt ht; omega)]
                  unfold rdW MachineState.getMem; rw [hmb8]
              rw [h1, h2]; exact hsc_pb0 (r * k + c) (by have : (m - 1) * k ≤ m * k := Nat.mul_le_mul_right k (Nat.sub_le m 1); omega))
            (fun c hc => by
              have hEqL : getU c5 (sb + OFF_PB0 + 32 * ((m - 1) * k + c)) 4 = getU sSup (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 :=
                getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc5]
              rw [hEqL, hSupLast c hc]
              have hB_eq : ∀ r, r < m → getU sr3 (sb + 0x030000 + 32 * (r * k + c)) 4 = getU c5 (sb + OFF_B_ORIG + 32 * (r * k + c)) 4 := fun r hr =>
                getU_congr fun t ht => by
                  have hrc : r * k + c < m * k := by
                    have h1 : (r + 1) * k ≤ m * k := Nat.mul_le_mul_right k hr
                    rw [Nat.add_mul, Nat.one_mul] at h1; omega
                  rw [hc5_notSR _ (by clear * - hsb64 hmk4225 hrc ht; omega)
                    (hNotSR_of_range _ (Or.inr (Or.inl (by change sb + 0x030000 ≤ sb + 0x030000 + 32 * (r * k + c) + 8 * t ∧ sb + 0x030000 + 32 * (r * k + c) + 8 * t < sb + 0x464020; clear * - hmk4225 hrc ht; omega))))]
                  unfold rdW MachineState.getMem; rw [hmsr3_P]
              rw [hB_eq (m - 1) (by omega)]
              congr 2; refine Finset.sum_congr rfl fun j hj => ?_
              have hjm1 : j < m - 1 := Finset.mem_range.mp hj
              rw [hB_eq j (by omega)]
              have hpsi_eq : getU sr3 (sb + 0x464020 + 32 * j) 4 = xs.getD j 0 := by
                have h1 : getU sr3 (sb + 0x464020 + 32 * j) 4 = getU stP (sb + OFF_PSI_ARR + 32 * j) 4 :=
                  getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmsr3_P]
                rw [h1, (hxsMem j (by omega)).1]
                simp only [List.getD, List.getElem?_eq_getElem (by omega : j < xs.length), Option.getD_some]
              rw [hpsi_eq])
            hxsLen hnz
            (fun j hj => (hxsMem j (by omega)).2.1)
            (fun j hj => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc5]).trans (hSupPsi j hj))
            (by clear * - hpbHi; omega) hpcc5 (by rw [hx1_c5])
            (by rw [hrc5 .x10 (by decide), hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide),
                    hx10_c1, hsav_sSup_s .x24 (by decide) (by decide) (by decide), hR.2.2.2.2.2.2.2.2.1])
            (by rw [hrc5 .x11 (by decide), hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_c2,
                    hrc1 .x23 (by decide), hsav_sSup_s .x23 (by decide) (by decide) (by decide), hR.2.2.2.2.2.2.2.1])
            (by rw [hrc5 .x12 (by decide), hrc4 .x12 (by decide), hx12_c3, hrc2 .x25 (by decide),
                    hrc1 .x25 (by decide), hsav_sSup_s .x25 (by decide) (by decide) (by decide), hR.2.2.2.2.2.2.2.2.2.1])
            (by rw [hrc5 .x13 (by decide), hx13_c4, hrc3 .x27 (by decide), hrc2 .x27 (by decide),
                    hrc1 .x27 (by decide), hsav_sSup_s .x27 (by decide) (by decide) (by decide), hR.2.2.2.2.2.2.2.2.2.2.2])
        have hme_s1_P : MemExcept stP s1 (PhaseWritten sb outPtr m k) :=
          hme_sSup_P.trans ((MemExcept.of_mem_eq hmc5 _).trans (fun a ha hn => hme_s1 a ha fun hw => hn (step1Written_sub_phaseWritten hw)))
        have hsav_s1_s : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x22 → s1.getReg r = s.getReg r := fun r hr h1 h22 =>
          (hsav_s1 r hr).trans (hsav_c5 r (isBabaiSaved_of_calleeSaved hr) h1 h22)
        have hx22_s1 : s1.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) := (hsav_s1 .x22 (by decide)).trans hx22_c5
        have hStep1NotOff : ∀ off, off < 256 → OFF_TRIAL_SCALARS ≤ off + OFF_QCNT256 → ¬Step1Written sb outPtr k (sb + (off + OFF_QCNT256)) := by
          intro off ho hge hw
          change InRange _ (sb + 0x100) (sb + OFF_B_ORIG) ∨ InRange _ (sb + 0x052000) (sb + REGION_A_BYTES) ∨
            InRange _ (sb + OFF_M_KLEIN) (sb + OFF_KLEIN_META + SIZE_KLEIN_META) ∨
            InRange _ (sb + OFF_PSI_ARR) (sb + OFF_PSI_ARR + 2080) ∨
            InRange _ (sb + OFF_D_BABAI_SHIFT) (sb + OFF_D_BABAI_SHIFT + 8) ∨ InRange _ outPtr (outPtr + 8 * k) at hw
          rcases hw with ⟨_, w2⟩ | ⟨_, w2⟩ | ⟨_, w2⟩ | ⟨_, w2⟩ | ⟨_, w2⟩ | ⟨_, w2⟩
          · dsimp only [OFF_QCNT256, OFF_B_ORIG] at w2; omega
          · dsimp only [OFF_QCNT256, REGION_A_BYTES] at w2; omega
          · dsimp only [OFF_QCNT256, OFF_M_KLEIN, OFF_KLEIN_META, SIZE_KLEIN_META] at w2; omega
          · dsimp only [OFF_QCNT256, OFF_PSI_ARR] at w2; omega
          · dsimp only [OFF_TRIAL_SCALARS, OFF_QCNT256, OFF_D_BABAI_SHIFT] at hge w2; omega
          · omega
        have hRa_s1 : rdW s1 (sb + OFF_TRIAL_RA) = rdW stP (sb + OFF_TRIAL_RA) := by
          have hNotRa : ¬Step1Written sb outPtr k (sb + OFF_TRIAL_RA) := by
            have := hStep1NotOff (OFF_TRIAL_RA - OFF_QCNT256) (by dsimp only [OFF_TRIAL_RA, OFF_TRIAL_SCALARS, OFF_QCNT256]; decide)
              (by dsimp only [OFF_TRIAL_RA, OFF_TRIAL_SCALARS, OFF_QCNT256]; decide)
            simpa only [show OFF_TRIAL_RA - OFF_QCNT256 + OFF_QCNT256 = OFF_TRIAL_RA by decide] using this
          rw [hme_s1.rdW_eq (by dsimp only [OFF_TRIAL_RA, OFF_TRIAL_SCALARS, REGION_C_OFF] at *; omega) hNotRa]
          exact hc5_notSR _ (by dsimp only [OFF_TRIAL_RA, OFF_TRIAL_SCALARS, REGION_C_OFF] at *; omega)
            (hNotSR_of_range _ (Or.inr (Or.inr (by dsimp only [OFF_TRIAL_RA, OFF_TRIAL_SCALARS]; omega))))
        have hInvS1 : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In curEpoch q isHeavy s1 :=
          trialMemInv_update hInvP
            (fun a ha => by
              have ha' : InRange a sb (sb + 16) ∨
                  InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * m * k) ∨
                  InRange a (sb + OFF_LEVEL_DESC) (sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES) ∨
                  InRange a (sb + OFF_P_LIMBS) (sb + OFF_P_LIMBS + 32) ∨
                  InRange a (sb + OFF_T_SQ) (sb + OFF_T_SQ + 16) ∨
                  InRange a (sb + OFF_S_P_SHIFT) (sb + OFF_S_TOP_SQ + 16) ∨
                  InRange a db (2 ^ 64) := ha
              have hCoreLt : a < sb + REGION_C_OFF ∨ db ≤ a := by
                rcases ha' with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨hge, _⟩
                · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [REGION_C_OFF]; omega))
                · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_B_ORIG, REGION_C_OFF] at h2 ⊢; omega))
                · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, REGION_C_OFF] at h2 ⊢; omega))
                · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_P_LIMBS, REGION_C_OFF] at h2 ⊢; omega))
                · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_T_SQ, REGION_C_OFF] at h2 ⊢; omega))
                · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at h2 ⊢; omega))
                · exact Or.inr hge
              have hCoreLt64 : a < 2 ^ 64 := by
                rcases hCoreLt with hltC | _
                · omega
                · rcases ha' with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, hlt⟩ <;>
                    dsimp only [OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;> omega
              have hNotW : ¬Step1Written sb outPtr k a := by
                unfold Step1Written InRange
                rintro (⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨w1, w2⟩)
                · rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                    dsimp only [OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;> omega
                · rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                    dsimp only [REGION_A_BYTES, OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;> omega
                · rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                    dsimp only [OFF_M_KLEIN, OFF_KLEIN_META, SIZE_KLEIN_META, OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;> omega
                · rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                    dsimp only [OFF_PSI_ARR, OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;> omega
                · rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                    dsimp only [OFF_D_BABAI_SHIFT, OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;> omega
                · have hltSb : a < sb := lt_of_lt_of_le w2 hOutLe
                  rcases ha' with ⟨hge, _⟩ | ⟨hge, _⟩ | ⟨hge, _⟩ | ⟨hge, _⟩ | ⟨hge, _⟩ | ⟨hge, _⟩ | ⟨hge, _⟩ <;> omega
              rw [hme_s1.rdW_eq hCoreLt64 hNotW]
              exact hc5_notSR a hCoreLt64 (hNotSR_of_range a (by
                rcases ha' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ <;>
                  dsimp only [OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;>
                  [left; (right; left); (right; left); (right; left); (right; right); (right; right); (right; right)] <;> omega)))
            (by have hq : ∀ off, off < 32 → rdW s1 (sb + OFF_QCNT256 + off) = rdW stP (sb + OFF_QCNT256 + off) := fun off ho => by
                  have hNotQ : ¬Step1Written sb outPtr k (sb + OFF_QCNT256 + off) := by
                    intro hw
                    rcases hw with ⟨_, w2⟩ | ⟨_, w2⟩ | ⟨_, w2⟩ | ⟨_, w2⟩ | ⟨w1, _⟩ | ⟨_, w2⟩
                    · exact not_lt_of_ge (le_trans (by dsimp only [OFF_QCNT256, OFF_B_ORIG]; omega : sb + OFF_B_ORIG ≤ sb + OFF_QCNT256 + off) (Nat.le_refl _)) w2
                    · exact not_lt_of_ge (by dsimp only [OFF_QCNT256, REGION_A_BYTES]; omega : sb + REGION_A_BYTES ≤ sb + OFF_QCNT256 + off) w2
                    · exact not_lt_of_ge (by dsimp only [OFF_QCNT256, OFF_M_KLEIN, OFF_KLEIN_META, SIZE_KLEIN_META]; omega : sb + OFF_KLEIN_META + SIZE_KLEIN_META ≤ sb + OFF_QCNT256 + off) w2
                    · exact not_lt_of_ge (by dsimp only [OFF_QCNT256, OFF_PSI_ARR]; omega : sb + OFF_PSI_ARR + 2080 ≤ sb + OFF_QCNT256 + off) w2
                    · dsimp only [OFF_QCNT256, OFF_D_BABAI_SHIFT] at w1; omega
                    · exact not_lt_of_ge (le_trans hOutLe (by omega : sb ≤ sb + OFF_QCNT256 + off)) w2
                  rw [hme_s1.rdW_eq (by dsimp only [OFF_QCNT256, REGION_C_OFF] at *; omega) hNotQ]
                  exact hc5_notSR _ (by dsimp only [OFF_QCNT256, REGION_C_OFF] at *; omega)
                    (hNotSR_of_range _ (Or.inr (Or.inr (by dsimp only [OFF_QCNT256]; omega))))
                dsimp only; rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hInvP.hQcnt)
            (regionCEpochsLe_of_nonArena hm40 (by omega) hInvP.hEpochs fun a h1 h2 => by
              have h1' : sb + REGION_C_OFF ≤ a := h1
              have h2' : a < sb + REGION_C_OFF + arenaTotalBytes m := h2
              have hNotA : ¬Step1Written sb outPtr k a := by
                intro hw
                rcases hw with ⟨_, w2⟩ | ⟨_, w2⟩ | ⟨_, w2⟩ | ⟨_, w2⟩ | ⟨_, w2⟩ | ⟨_, w2⟩
                · exact not_lt_of_ge (le_trans (by dsimp only [OFF_B_ORIG, REGION_C_OFF]; omega : sb + OFF_B_ORIG ≤ sb + REGION_C_OFF) h1') w2
                · exact not_lt_of_ge (le_trans (by dsimp only [REGION_A_BYTES, REGION_C_OFF]; omega : sb + REGION_A_BYTES ≤ sb + REGION_C_OFF) h1') w2
                · exact not_lt_of_ge (le_trans (by dsimp only [OFF_M_KLEIN, OFF_KLEIN_META, SIZE_KLEIN_META, REGION_C_OFF]; omega : sb + OFF_KLEIN_META + SIZE_KLEIN_META ≤ sb + REGION_C_OFF) h1') w2
                · exact not_lt_of_ge (le_trans (by dsimp only [OFF_PSI_ARR, REGION_C_OFF]; omega : sb + OFF_PSI_ARR + 2080 ≤ sb + REGION_C_OFF) h1') w2
                · exact not_lt_of_ge (le_trans (by dsimp only [OFF_D_BABAI_SHIFT, REGION_C_OFF]; omega : sb + OFF_D_BABAI_SHIFT + 8 ≤ sb + REGION_C_OFF) h1') w2
                · exact not_lt_of_ge (le_trans hOutLe (le_trans (Nat.le_add_right _ _) h1')) w2
              rw [hme_s1.rdW_eq (lt_of_lt_of_le h2' (hSbArenaDb.trans hDb64)) hNotA]
              exact hc5_notSR a (lt_of_lt_of_le h2' (hSbArenaDb.trans hDb64))
                (hNotSR_of_range a (Or.inr (Or.inr (by dsimp only [REGION_C_OFF] at h1'; omega)))))
        have hPreS1 : GuardedRunsLe regs image stP s1 (5 + 450000 + 5 + STEP1_MAX_CYC) (5 + 450000 + 5 + STEP1_MAX_CYC) :=
          (((GuardedRunsLe.of_exact rsrAll).thenDo rsSup).thenDo (GuardedRunsLe.of_exact rc15)).thenDo rs1
        -- `[74..76]`: dispatch on `C.step1Outcome`!
        obtain ⟨d0, rd0, hpcd0, hmd0, hx5_d0, hrd0⟩ :=
          step_li12_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 74) (by rw [runPhaseCode_length]; decide) hpcs1) hpcs1 (by decide)
        cases hS1Out : C.step1Outcome m isHeavy pIdx s0Fp32 xs with
        | hit =>
          rw [hS1Out] at hOutS1
          obtain ⟨d1, rd1, hpcd1, hmd1, hrd1⟩ :=
            step_beq_taken_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 75) (by rw [runPhaseCode_length]; decide) hpcd0) hpcd0
              (by rw [hrd0 .x10 (by decide), hOutS1.1, hx5_d0]; decide) (pcAt_br_tl pb rfl (by decide) (by decide))
          obtain ⟨d2, rd2, hpcd2, hmd2, hx10_d2, hrd2⟩ :=
            step_li12_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 116) (by rw [runPhaseCode_length]; decide) hpcd1) hpcd1 (by decide)
          have rHit := hPreS1.thenDo (GuardedRunsLe.of_exact ((rd0.thenDo rd1).thenDo rd2))
          rcases rHit with ⟨stH, cyH, hstH, hcyH, hrunH⟩
          have hJ := joint_of_guardedRuns (1, q) hrunH
          refine ⟨_, hJ.1.mono (by dsimp only [remDet]; omega) (by dsimp only [remDet]; omega), hJ.2, fun res hres => ?_⟩
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
          have hmd2_s1 : d2.mem = s1.mem := hmd2.trans (hmd1.trans hmd0)
          refine ⟨hme_s1_P.trans (MemExcept.of_mem_eq hmd2_s1 _),
            by unfold rdW MachineState.getMem; rw [hmd2_s1]; exact hRa_s1,
            fun r hr h1 h22 => (hrd2 r (isCalleeSaved_ne_tl hr).2.2.2.1).trans ((hrd1 r).trans ((hrd0 r (isCalleeSaved_ne_tl hr).1).trans (hsav_s1_s r hr h1 h22))),
            (hrd2 .x22 (by decide)).trans ((hrd1 .x22).trans ((hrd0 .x22 (by decide)).trans hx22_s1)),
            le_refl _, by dsimp only [remDet]; omega, by dsimp only [remDet]; omega,
            (fun h => by cases h),
            (fun _ => ⟨hpcd2, by rw [hx10_d2]; decide, by
              have : readOutVec d2 outPtr k = readOutVec s1 outPtr k :=
                funext fun i => by unfold readOutVec rdW MachineState.getMem; rw [hmd2_s1]
              rw [this]; exact hOutS1.2⟩),
            (fun h => by cases h), Or.inr (Or.inl rfl)⟩
        | abort =>
          rw [hS1Out] at hOutS1
          obtain ⟨d1, rd1, hpcd1, hmd1, hrd1⟩ :=
            step_beq_nt_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 75) (by rw [runPhaseCode_length]; decide) hpcd0) hpcd0
              (by rw [hrd0 .x10 (by decide), hOutS1, hx5_d0]; decide)
          obtain ⟨d2, rd2, hpcd2, hmd2, hrd2⟩ :=
            step_bne_taken_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 76) (by rw [runPhaseCode_length]; decide) hpcd1) hpcd1
              (by rw [hrd1 .x10, hrd0 .x10 (by decide), hOutS1, getReg_x0]; decide) (pcAt_br_tl pb rfl (by decide) (by decide))
          have rAb := hPreS1.thenDo (GuardedRunsLe.of_exact ((rd0.thenDo rd1).thenDo rd2))
          rcases rAb with ⟨stA, cyA, hstA, hcyA, hrunA⟩
          have hJ := joint_of_guardedRuns (0, q) hrunA
          refine ⟨_, hJ.1.mono (by dsimp only [remDet]; omega) (by dsimp only [remDet]; omega), hJ.2, fun res hres => ?_⟩
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
          have hmd2_s1 : d2.mem = s1.mem := hmd2.trans (hmd1.trans hmd0)
          have hInvD2 : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + 1) q isHeavy d2 :=
            trialMemInv_update hInvS1
              (fun _ _ => by unfold rdW MachineState.getMem; rw [hmd2_s1])
              (by unfold rdW MachineState.getMem; rw [hmd2_s1]; exact hInvS1.hQcnt)
              (regionCEpochsLe_mono (by omega) (regionCEpochsLe_of_nonArena hm40 (by omega) hInvS1.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmd2_s1]))
          have hsav_d2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x22 → d2.getReg r = s.getReg r := fun r hr h1 h22 =>
            (hrd2 r).trans ((hrd1 r).trans ((hrd0 r (isCalleeSaved_ne_tl hr).1).trans (hsav_s1_s r hr h1 h22)))
          have hx22_d2 : d2.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) :=
            (hrd2 .x22).trans ((hrd1 .x22).trans ((hrd0 .x22 (by decide)).trans hx22_s1))
          refine ⟨hme_s1_P.trans (MemExcept.of_mem_eq hmd2_s1 _),
            by unfold rdW MachineState.getMem; rw [hmd2_s1]; exact hRa_s1,
            hsav_d2, hx22_d2, le_refl _, by dsimp only [remDet]; omega, by dsimp only [remDet]; omega,
            fun _ => ⟨hpcd2, hInvD2,
              (hsav_d2 .x8 (by decide) (by decide) (by decide)).trans hR.1,
              (hsav_d2 .x9 (by decide) (by decide) (by decide)).trans hR.2.1,
              (hsav_d2 .x18 (by decide) (by decide) (by decide)).trans hR.2.2.1,
              (hsav_d2 .x19 (by decide) (by decide) (by decide)).trans hR.2.2.2.1,
              (hsav_d2 .x20 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.1,
              (hsav_d2 .x21 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.1,
              hx22_d2,
              (hsav_d2 .x23 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1,
              (hsav_d2 .x24 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.1,
              (hsav_d2 .x25 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.1,
              (hsav_d2 .x26 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.2.1,
              (hsav_d2 .x27 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.2.2⟩,
            (fun h => by cases h), (fun h => by cases h), Or.inl rfl⟩
        | ready M_b D_b dShift M_k P_k isShort =>
          rw [hS1Out] at hOutS1
          rcases hOutS1 with ⟨hx10_s1, hdShLt, hCap, hdShMem, hDMem, hMMem, hKlMem, hBabW, hIsShEq, hVerHSVP⟩
          obtain ⟨d1, rd1, hpcd1, hmd1, hrd1⟩ :=
            step_beq_nt_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 75) (by rw [runPhaseCode_length]; decide) hpcd0) hpcd0
              (by rw [hrd0 .x10 (by decide), hx10_s1, hx5_d0]; decide)
          obtain ⟨d2, rd2, hpcd2, hmd2, hrd2⟩ :=
            step_bne_nt_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 76) (by rw [runPhaseCode_length]; decide) hpcd1) hpcd1
              (by rw [hrd1 .x10, hrd0 .x10 (by decide), hx10_s1, getReg_x0])
          have hmd2_s1 : d2.mem = s1.mem := hmd2.trans (hmd1.trans hmd0)
          have hsav_d2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x22 → d2.getReg r = s.getReg r := fun r hr h1 h22 =>
            (hrd2 r).trans ((hrd1 r).trans ((hrd0 r (isCalleeSaved_ne_tl hr).1).trans (hsav_s1_s r hr h1 h22)))
          have hx22_d2 : d2.getReg .x22 = BitVec.ofNat 64 (curEpoch + 1) :=
            (hrd2 .x22).trans ((hrd1 .x22).trans ((hrd0 .x22 (by decide)).trans hx22_s1))
          have hInvD2 : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In curEpoch q isHeavy d2 :=
            trialMemInv_update hInvS1
              (fun _ _ => by unfold rdW MachineState.getMem; rw [hmd2_s1])
              (by unfold rdW MachineState.getMem; rw [hmd2_s1]; exact hInvS1.hQcnt)
              (regionCEpochsLe_of_nonArena hm40 (by omega) hInvS1.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmd2_s1])
          have hRD2 : TrialLoopRegs isHeavy trialRem pEnd pIdx s0Fp32 n1TblPtr (curEpoch + 1) m k outPtr db sb d2 :=
            ⟨(hsav_d2 .x8 (by decide) (by decide) (by decide)).trans hR.1,
             (hsav_d2 .x9 (by decide) (by decide) (by decide)).trans hR.2.1,
             (hsav_d2 .x18 (by decide) (by decide) (by decide)).trans hR.2.2.1,
             (hsav_d2 .x19 (by decide) (by decide) (by decide)).trans hR.2.2.2.1,
             (hsav_d2 .x20 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.1,
             (hsav_d2 .x21 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.1,
             hx22_d2,
             (hsav_d2 .x23 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1,
             (hsav_d2 .x24 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.1,
             (hsav_d2 .x25 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.1,
             (hsav_d2 .x26 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.2.1,
             (hsav_d2 .x27 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2.2.2.2⟩
          obtain ⟨jRdy, hrcRdy, hpeqRdy, hsuppRdy⟩ :=
            runPhase_afterStep1Ready_spec hS C himg hdata hk hkp hp hm40 hmk hm1 hEpLt hN1Out hN1In hN1Pos
              hInvD2 hpcd2 hRD2 hsTopBd.2 hdShLt hCap
              (by unfold rdW MachineState.getMem; rw [hmd2_s1]; exact hdShMem)
              (fun j => by unfold rdW MachineState.getMem; rw [hmd2_s1]; exact hDMem j)
              (fun r j hrj => by unfold rdW MachineState.getMem; rw [hmd2_s1]; exact hMMem r j hrj)
              (fun l hl => kleinNDMemValid_of_rdW_eq (hKlMem l hl) fun _ _ => by unfold rdW MachineState.getMem; rw [hmd2_s1])
              hBabW
              (by have hP : getU d2 (sb + OFF_P_LIMBS) 4 = getU s1 (sb + OFF_P_LIMBS) 4 := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd2_s1]
                  have hT0 : rdW d2 (sb + OFF_T_SQ) = rdW s1 (sb + OFF_T_SQ) := by unfold rdW MachineState.getMem; rw [hmd2_s1]
                  have hT8 : rdW d2 (sb + OFF_T_SQ + 8) = rdW s1 (sb + OFF_T_SQ + 8) := by unfold rdW MachineState.getMem; rw [hmd2_s1]
                  have hPsi : ∀ j : Fin m, getS d2 (sb + OFF_PSI_ARR + 32 * j.val) 4 = getS s1 (sb + OFF_PSI_ARR + 32 * j.val) 4 :=
                    fun _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd2_s1]
                  have hPB : ∀ (i : Fin k) (j : Fin m), getS d2 (sb + OFF_PB0 + 32 * i.val + j.val * (32 * k)) 4 =
                      getS s1 (sb + OFF_PB0 + 32 * i.val + j.val * (32 * k)) 4 :=
                    fun _ _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd2_s1]
                  have hEqS : step3IsShort d2 sb k m = step3IsShort s1 sb k m := by
                    funext w; unfold step3IsShort
                    have hIff : (∃ v, Step3VerifiedVec d2 sb k m w v) ↔ (∃ v, Step3VerifiedVec s1 sb k m w v) :=
                      exists_congr fun v => by unfold Step3VerifiedVec; rw [hP, hT0, hT8]; simp only [hPsi, hPB]
                    exact decide_eq_decide.mpr hIff
                  exact hEqS.trans hIsShEq)
              (fun wOut v hVer => hVerHSVP wOut v (by
                unfold Step3VerifiedVec getS getU rdW MachineState.getMem at hVer ⊢
                rw [hmd2_s1] at hVer; exact hVer))
          have hDetTo77 : GuardedRunsLe regs image stP d2 (5 + 450000 + 5 + STEP1_MAX_CYC + 3) (5 + 450000 + 5 + STEP1_MAX_CYC + 3) :=
            hPreS1.thenDo (GuardedRunsLe.of_exact ((rd0.thenDo rd1).thenDo rd2))
          obtain ⟨jPreRdy, hrcPreRdy, hpeqPreRdy, hsuppPreRdy⟩ := joint_det_pre_le hDetTo77 hrcRdy hpeqRdy
          refine ⟨jPreRdy, hrcPreRdy.mono (by dsimp only [remDet]; omega) (by dsimp only [remDet]; omega),
            hpeqPreRdy, fun res hres => ?_⟩
          obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq, _⟩ := hsuppPreRdy res hres
          have hsp := hsuppRdy q0 hq0
          rw [h1eq, h2eq]
          have hStR : res.1.2.1 ≤ remDet + 28 * (q - q0.2.2) := by
            have h1 : q0.1.2.1 ≤ 820000 + maxTowerRunDetCyc m isHeavy n1Out n1In + 28 * (q - q0.2.2) := hsp.2.2.2.2.1
            dsimp only [remDet]
            exact le_trans hsteq (by omega)
          have hCyR : res.1.2.2 ≤ remDet + 28 * (q - q0.2.2) := by
            have h1 : q0.1.2.2 ≤ 820000 + maxTowerRunDetCyc m isHeavy n1Out n1In + 28 * (q - q0.2.2) := hsp.2.2.2.2.2.1
            dsimp only [remDet]
            exact le_trans hcyeq (by omega)
          refine ⟨hme_s1_P.trans ((MemExcept.of_mem_eq hmd2_s1 _).trans hsp.1),
            hsp.2.1.trans (by unfold rdW MachineState.getMem; rw [hmd2_s1]; exact hRa_s1),
            fun r hr h1 h22 => (hsp.2.2.1 r (isBabaiSaved_of_calleeSaved hr) h1).trans (hsav_d2 r hr h1 h22),
            (hsp.2.2.1 .x22 (by decide) (by decide)).trans hx22_d2,
            hsp.2.2.2.1, hStR, hCyR,
            hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2⟩
      · simp only [hnz, ↓reduceIte] at hx10P ⊢
        exact hAbortAt64 hx10P
  -- 4. Bind `jPsi` with `hAfterPsi` and prepend `ra08 + rsc + rb08`!
  let pickP (stP : State) (oxs : Option (List Nat)) : ProbComp ((State × Nat × Nat) × (Nat × Nat)) :=
    if h : ∃ pP ∈ support jPsi, pP.1.1 = stP ∧ pP.2 = oxs then (hAfterPsi h.choose h.choose_spec.1).choose
    else pure ((stP, 0, 0), (0, q))
  have hBPsi := joint_bind_tight (regions := regs) (image := image)
    (stTot := (m * 845 + 30) + (remDet + 28 * q)) (cyTot := (m * 845 + 30) + (remDet + 28 * q))
    (st2 := fun _ _ => remDet + 28 * q) (cy2 := fun _ _ => remDet + 28 * q)
    (joint2 := pickP) (mdl2 := afterPsiMdl)
    hPsiRc' (by omega) hPsiPeq
    (fun pP hpP => by
      have hex : ∃ p0 ∈ support jPsi, p0.1.1 = pP.1.1 ∧ p0.2 = pP.2 := ⟨pP, hpP, rfl, rfl⟩
      dsimp only [pickP]; simp only [hex, ↓reduceDIte]
      have hsp := (hAfterPsi hex.choose hex.choose_spec.1).choose_spec.1
      exact Eq.mp (congrArg (fun x => RandCps image (some regs) x _ (remDet + 28 * q) (remDet + 28 * q)) hex.choose_spec.2.1) hsp)
    (fun pP hpP => by
      have hex : ∃ p0 ∈ support jPsi, p0.1.1 = pP.1.1 ∧ p0.2 = pP.2 := ⟨pP, hpP, rfl, rfl⟩
      dsimp only [pickP]; simp only [hex, ↓reduceDIte]
      have hpe := (hAfterPsi hex.choose hex.choose_spec.1).choose_spec.2.1
      exact Eq.mp (congrArg (fun m => ProbEq _ (afterPsiMdl m)) hex.choose_spec.2.2) hpe)
    (fun pP hpP => by
      have hb := hPsiRc'.1 pP.1 (by simp only [support_map, Set.mem_image]; exact ⟨pP, hpP, rfl⟩)
      exact ⟨by omega, by omega⟩)
  have hPreScale : GuardedRunsLe regs image s b8 (9 + (50 * (m * k) + 5) + 9) (10 + (66 * (m * k) + 5) + 9) :=
    (((GuardedRunsLe.of_exact ra08).thenDo rsc).thenDo (GuardedRunsLe.of_exact rb08)).mono (by omega) (by omega)
  obtain ⟨jPreAll, hrcPreAll, hpeqPreAll, hsuppPreAll⟩ := joint_det_pre_le hPreScale hBPsi.1 hBPsi.2.1
  have hMdlEq : (drawPsiCoords e.val Lp m >>= afterPsiMdl) =
      oneTrialModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In q := by
    unfold oneTrialModel; dsimp only [afterPsiMdl]; rw [heGetD]; rfl
  refine ⟨jPreAll, hrcPreAll.mono (by unfold maxOneTrialDetCyc; dsimp only [remDet]; omega)
      (by unfold maxOneTrialDetCyc; dsimp only [remDet]; omega),
    hpeqPreAll.trans (ProbEq.of_eq hMdlEq), fun res hres => ?_⟩
  obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq, _⟩ := hsuppPreAll res hres
  obtain ⟨pP, hpP, rA, hrA, rfl⟩ := hBPsi.2.2 q0 hq0
  have hex : ∃ p0 ∈ support jPsi, p0.1.1 = pP.1.1 ∧ p0.2 = pP.2 := ⟨pP, hpP, rfl, rfl⟩
  dsimp only [pickP] at hrA; simp only [hex, ↓reduceDIte] at hrA
  have hspA := (hAfterPsi hex.choose hex.choose_spec.1).choose_spec.2.2 rA hrA
  have hmeA : MemExcept pP.1.1 rA.1.1 (PhaseWritten sb outPtr m k) :=
    Eq.mp (congrArg (fun x => MemExcept x rA.1.1 (PhaseWritten sb outPtr m k)) hex.choose_spec.2.1) hspA.1
  have hRaA : rdW rA.1.1 (sb + OFF_TRIAL_RA) = rdW pP.1.1 (sb + OFF_TRIAL_RA) :=
    Eq.mp (congrArg (fun x => rdW rA.1.1 (sb + OFF_TRIAL_RA) = rdW x (sb + OFF_TRIAL_RA)) hex.choose_spec.2.1) hspA.2.1
  have hPsiSub : MemExcept s pP.1.1 (PhaseWritten sb outPtr m k) := by
    simp only [jPsi, support_map, Set.mem_image] at hpP
    rcases hpP with ⟨⟨oxs0, st0, stN0, cyN0⟩, hmem0, hEq0⟩
    have hmo0 := (hPsiSupp oxs0 st0 stN0 cyN0 hmem0).2.1
    have hstEq : st0 = pP.1.1 := congrArg (fun x => x.1.1) hEq0
    rw [hstEq] at hmo0
    exact hme_sc_s.trans ((MemExcept.of_mem_eq hmb8 _).trans fun a ha hn =>
      hmo0 a ha (by
        by_contra hIn; push Not at hIn; apply hn; right; right; left
        have h32m : 32 * m ≤ 2080 := by omega
        exact ⟨le_trans (by dsimp only [OFF_BABAI_STATES, OFF_PSI_ARR]; omega : sb + OFF_BABAI_STATES ≤ sb + OFF_PSI_ARR) hIn.1,
               lt_of_lt_of_le hIn.2 (by dsimp only [OFF_PSI_ARR, OFF_T_SQ]; omega)⟩))
  have hRa_pP : rdW pP.1.1 (sb + OFF_TRIAL_RA) = rdW s (sb + OFF_TRIAL_RA) := by
    simp only [jPsi, support_map, Set.mem_image] at hpP
    rcases hpP with ⟨⟨oxs0, st0, stN0, cyN0⟩, hmem0, hEq0⟩
    have hmo0 := (hPsiSupp oxs0 st0 stN0 cyN0 hmem0).2.1
    have hstEq : st0 = pP.1.1 := congrArg (fun x => x.1.1) hEq0
    rw [hstEq] at hmo0
    rw [hmo0 _ (by unfold OFF_TRIAL_RA OFF_TRIAL_SCALARS REGION_C_OFF at *; omega)
        (by unfold OFF_PSI_ARR OFF_TRIAL_RA OFF_TRIAL_SCALARS; omega)]
    have : rdW b8 (sb + OFF_TRIAL_RA) = rdW sc (sb + OFF_TRIAL_RA) := by unfold rdW MachineState.getMem; rw [hmb8]
    rw [this]; exact hsc_outPB0 _ (by unfold OFF_TRIAL_RA OFF_TRIAL_SCALARS REGION_C_OFF at *; omega)
      (by unfold OFF_PB0 OFF_TRIAL_RA OFF_TRIAL_SCALARS; omega)
  have hPsiBd := hPsiRc'.1 pP.1 (by simp only [support_map, Set.mem_image]; exact ⟨pP, hpP, rfl⟩)
  have hStBd := hspA.2.2.2.2.2.1
  have hCyBd := hspA.2.2.2.2.2.2.1
  have hStFin : res.1.2.1 ≤ maxOneTrialDetCyc m isHeavy n1Out n1In + 28 * (q - rA.2.2) := by
    have hsteq' : res.1.2.1 ≤ (9 + (50 * (m * k) + 5) + 9) + (pP.1.2.1 + rA.1.2.1) := hsteq
    have hStBd' : rA.1.2.1 ≤ remDet + 28 * (q - rA.2.2) := hStBd
    have hP1 : pP.1.2.1 ≤ m * 845 + 30 := hPsiBd.1
    unfold maxOneTrialDetCyc; dsimp only [remDet] at hStBd'
    exact le_trans hsteq' (by have := hmk65; omega)
  have hCyFin : res.1.2.2 ≤ maxOneTrialDetCyc m isHeavy n1Out n1In + 28 * (q - rA.2.2) := by
    have hcyeq' : res.1.2.2 ≤ (10 + (66 * (m * k) + 5) + 9) + (pP.1.2.2 + rA.1.2.2) := hcyeq
    have hCyBd' : rA.1.2.2 ≤ remDet + 28 * (q - rA.2.2) := hCyBd
    have hP2 : pP.1.2.2 ≤ m * 845 + 30 := hPsiBd.2
    unfold maxOneTrialDetCyc; dsimp only [remDet] at hCyBd'
    exact le_trans hcyeq' (by have := hmk65; omega)
  rw [h1eq, h2eq]
  exact ⟨hPsiSub.trans hmeA, hRaA.trans hRa_pP,
    hspA.2.2.1, hspA.2.2.2.1, hspA.2.2.2.2.1, hStFin, hCyFin,
    hspA.2.2.2.2.2.2.2.1, hspA.2.2.2.2.2.2.2.2.1, hspA.2.2.2.2.2.2.2.2.2.1, hspA.2.2.2.2.2.2.2.2.2.2⟩

end Submission.Tower
