import Submission.Tower.FullStep0Bridge
import Submission.Tower.FullStep1Valid
import Submission.Tower.TrialLoopSpec
import Submission.Tower.FullProgramProb

/-!
# End-to-End Certified `dim-65` RV64IM Solver Assembly (`FullProgram`)

Assembles the complete `HermiteSVP.RiscvPrefixCertificate 65 fullImage W_CLAIM S_CLAIM GAMMA_NUM GAMMA_DEN`:
1. **`fullStep0_canon`:** Executes the deterministic 6-instruction entry prelude `[0..5]` of
   `trialEntryCode 0 fullTrialBases` from `riscvDimensionInitial` and invokes
   `FullStep0Bridge.fullStep0_run_spec` once per `(p, k, basis)`.
2. **`fullContract_exists`:** Instantiates `Step0Step1Contract p k fullImage fullTrialBases basis`
   using `FullStep0Bridge.fullStep0_run_spec` + `FullStep1ValidSub.fullStep1_trial_contract_spec`
   and proves `Step0Step1MathValid` using `FullStep1Valid.fullStep1_outcome_valid`.
3. **`fullProgram_certificate`:** Combines `Layout.dimensionLayoutValid_all`,
   `TrialLoopSpec.riscvDimensionSolvesWithin_of_contract`, and
   `FullProgramProb.fullSweepModel_prob_ge` across all `1 ≤ k ≤ p ≤ 65`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `unsafe`, zero `partial`,
zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Math.ProthPrimes

-- =====================================================================
-- Section 1: Determinism & Handoff Congruence Helpers
-- =====================================================================

private theorem guardedRuns_state_unique {regs : MemoryRegions} {image : Image}
    {s0 s1 s2 : State} {steps cycles : Nat}
    (h1 : GuardedRuns regs image s0 s1 steps cycles)
    (h2 : GuardedRuns regs image s0 s2 steps cycles) : s1 = s2 := by
  have heq := congrArg Execution.state ((h1 0).symm.trans (h2 0))
  simpa only [execute, Execution.charge] using heq

private theorem step0HandoffData_congr {p k m detSqFp32 : Nat} {image : Image} {basis : Basis k}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ} {s s' : State}
    (hEq : ∀ a,
      InRange a (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + 16) ∨
      InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_B_ORIG)
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_B_ORIG + 32 * m * k) ∨
      InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_T_SQ)
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_T_SQ + 16) →
      rdW s' a = rdW s a)
    (h : Step0HandoffData p k m detSqFp32 image basis B_act D_s0 η_s0 s) :
    Step0HandoffData p k m detSqFp32 image basis B_act D_s0 η_s0 s' :=
  { hm40 := h.hm40, hmk := h.hmk, hk1 := h.hk1, hk65 := h.hk65
    hB_lat := h.hB_lat, hB_det := h.hB_det
    hB_orig := fun j hj c hc => (getS_congr fun w hw => hEq _ (Or.inr (Or.inl ⟨by omega, by
      have hjc : j * k + c < m * k := by
        have h1 : (j + 1) * k ≤ m * k := Nat.mul_le_mul_right k hj
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have h32 : 32 * (j * k + c) + 8 * w < 32 * m * k := by
        rw [Nat.mul_assoc]; omega
      omega⟩))).trans (h.hB_orig j hj c hc)
    hB_gs := h.hB_gs, hB_row := h.hB_row, hdet2m_le := h.hdet2m_le, hB_bmax := h.hB_bmax
    hsuf_prod := h.hsuf_prod, hpref := h.hpref
    hdet_lo := h.hdet_lo, hdet_hi := h.hdet_hi
    hdet_m := (getU_congr fun w hw => hEq _ (Or.inl ⟨by omega, by omega⟩)).trans h.hdet_m
    hdet_lb := h.hdet_lb, hdet_ub := h.hdet_ub
    hη_0 := h.hη_0, hη_1 := h.hη_1, hD_pos := h.hD_pos, hD_hi := h.hD_hi
    hT_eq := (getU_congr fun w hw => hEq _ (Or.inr (Or.inr ⟨by omega, by omega⟩))).trans h.hT_eq
    hT_lt := by
      have heq : getU s' ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_T_SQ) 2 =
          getU s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_T_SQ) 2 :=
        getU_congr fun w hw => hEq _ (Or.inr (Or.inr ⟨by omega, by omega⟩))
      rw [heq]; exact h.hT_lt }

private theorem getU_two_eq_of_lo_hi {s : State} {addr x : Nat}
    (hx : x < 2 ^ 128)
    (hlo : rdW s (addr + 0) = BitVec.ofNat 64 (x % 2 ^ 64))
    (hhi : rdW s (addr + 8) = BitVec.ofNat 64 (x / 2 ^ 64)) :
    getU s addr 2 = x := by
  rw [getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one,
      Nat.pow_zero, Nat.mul_one, show 64 * 1 = 64 by decide]
  rw [hlo, hhi, bv64_toNat_eq (Nat.mod_lt _ (Nat.two_pow_pos 64)),
      bv64_toNat_eq (by omega : x / 2 ^ 64 < 2 ^ 64), Nat.mul_comm]
  exact Nat.mod_add_div x (2 ^ 64)

private theorem prothPrimeTable_getElem_eq_getD {pIdx : Nat} (hpIdx : pIdx < 144) :
    prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx) =
      prothPrimeTable.getD pIdx ⟨1, 6, 3⟩ := by
  simp only [List.getD, List.getElem?_eq_getElem (by rw [prothPrimeTable_length]; exact hpIdx),
    Option.getD_some]

-- =====================================================================
-- Section 2: Canonical Step-0 Execution & `Step0Step1Contract` Assembly
-- =====================================================================

private theorem fullStep0_canon {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    (basis : Basis k) (hIn : RiscvDimensionInput p basis) :
    let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let outPtr := regs.output.1
    ∃ (s0_canon sf : State),
      GuardedRuns regs fullImage
        (riscvDimensionInitial p fullImage basis S_CLAIM GAMMA_NUM GAMMA_DEN) s0_canon 6 6 ∧
      GuardedRunsLe regs fullImage s0_canon sf STEP0_MAX_CYC STEP0_MAX_CYC ∧
      sf.pc = pcAt 6 ∧
      MemExcept s0_canon sf (Step0Written sb outPtr k) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0_canon.getReg r) ∧
      ((sf.getReg .x10 = 1#64 ∧
        HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec sf outPtr k)) ∨
       (∃ m detSqFp32,
        sf.getReg .x10 = 0#64 ∧ sf.getReg .x11 = BitVec.ofNat 64 m ∧
        40 ≤ m ∧ m ≤ k ∧
        2 ^ 32 ≤ detSqFp32 ∧ detSqFp32 < 2 ^ 105 ∧
        rdW sf (sb + 0) = BitVec.ofNat 64 (detSqFp32 % 2 ^ 64) ∧
        rdW sf (sb + 8) = BitVec.ofNat 64 (detSqFp32 / 2 ^ 64) ∧
        ∃ B_act D_s0 η_s0,
          Step0HandoffData p k m detSqFp32 fullImage basis B_act D_s0 η_s0 sf ∧
          (∀ i < m, (1 - η_s0) * gsSqR B_act i ≤ (D_s0 i : ℝ) / (2 : ℝ) ^ 384))) := by
  intro regs sb outPtr
  set sInit := riscvDimensionInitial p fullImage basis S_CLAIM GAMMA_NUM GAMMA_DEN
  have hS := fullImage_trialLoopAllSlices
  have hE : SliceAt fullImage 0 (trialEntryCode 0 fullTrialBases) := by
    simpa only [TRIAL_OFF_ENTRY, Nat.add_zero] using hS.hTrial.entry
  have hpc0 : sInit.pc = pcAt 0 := rfl
  have hx10 : sInit.getReg .x10 = BitVec.ofNat 64 regs.input.1 := rfl
  have hx11 : sInit.getReg .x11 = BitVec.ofNat 64 outPtr := rfl
  have hx12 : sInit.getReg .x12 = BitVec.ofNat 64 k := rfl
  have hx15 : sInit.getReg .x15 = BitVec.ofNat 64 sb := rfl
  have hBasis0 := initial_input_basis (image := fullImage) hk hkp hp hIn
  obtain ⟨a0, ra0, hpca0, hma0, _, hra0⟩ :=
    step_mv_ex (regions := regs) (fetch_of_slice hE (k := 0) (by rw [trialEntryCode_length]; decide)
      (by simpa only [Nat.add_zero] using hpc0)) (by simpa only [Nat.add_zero] using hpc0) (by decide)
  obtain ⟨a1, ra1, hpca1, hma1, _, hra1⟩ :=
    step_mv_ex (regions := regs) (fetch_of_slice hE (k := 1) (by rw [trialEntryCode_length]; decide) hpca0) hpca0 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, _, hra2⟩ :=
    step_mv_ex (regions := regs) (fetch_of_slice hE (k := 2) (by rw [trialEntryCode_length]; decide) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, _, hra3⟩ :=
    step_mv_ex (regions := regs) (fetch_of_slice hE (k := 3) (by rw [trialEntryCode_length]; decide) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ :=
    step_mv_ex (regions := regs) (fetch_of_slice hE (k := 4) (by rw [trialEntryCode_length]; decide) hpca3) hpca3 (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx1_a5, hra5⟩ :=
    step_jal_ex (regions := regs) (fetch_of_slice hE (k := 5) (by rw [trialEntryCode_length]; decide) hpca4) hpca4
      (show pcAt (0 + 1 + 1 + 1 + 1 + 1) + signExtend21 (relJalOff 5 fullTrialBases.step0Run) = pcAt fullTrialBases.step0Run by decide)
      (by decide)
  have ra05 : GuardedRuns regs fullImage sInit a5 6 6 :=
    ((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5
  have hma5 : a5.mem = sInit.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))
  have hBasis5 : ∀ i j : Fin k, (rdW a5 (regs.input.1 + 8 * (1 + i.val * k + j.val))).toInt = basis i j := fun i j => by
    unfold rdW MachineState.getMem; rw [hma5]; exact hBasis0 i j
  have hx10_5 : a5.getReg .x10 = BitVec.ofNat 64 regs.input.1 :=
    (hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans
      ((hra2 .x10 (by decide)).trans ((hra1 .x10 (by decide)).trans ((hra0 .x10 (by decide)).trans hx10)))))
  have hx11_5 : a5.getReg .x11 = BitVec.ofNat 64 outPtr :=
    (hra5 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans
      ((hra2 .x11 (by decide)).trans ((hra1 .x11 (by decide)).trans ((hra0 .x11 (by decide)).trans hx11)))))
  have hx12_5 : a5.getReg .x12 = BitVec.ofNat 64 k :=
    (hra5 .x12 (by decide)).trans ((hra4 .x12 (by decide)).trans ((hra3 .x12 (by decide)).trans
      ((hra2 .x12 (by decide)).trans ((hra1 .x12 (by decide)).trans ((hra0 .x12 (by decide)).trans hx12)))))
  have hx13_5 : a5.getReg .x13 = BitVec.ofNat 64 sb :=
    (hra5 .x13 (by decide)).trans (hx13_a4.trans ((hra3 .x15 (by decide)).trans
      ((hra2 .x15 (by decide)).trans ((hra1 .x15 (by decide)).trans ((hra0 .x15 (by decide)).trans hx15)))))
  obtain ⟨sf, rsf, hpcf, hmemf, hcsf, hpost⟩ :=
    fullStep0_run_spec (ret := 6) hk hkp hp hIn hBasis5 (by decide) hpca5
      (by simpa only [Nat.zero_add] using hx1_a5) hx10_5 hx11_5 hx12_5 hx13_5
  exact ⟨a5, sf, ra05, rsf, hpcf, hmemf, hcsf, hpost⟩

/-- Constructs a verified `Step0Step1Contract` satisfying `Step0Step1MathValid` for every
challenge dimension `1 ≤ k ≤ p ≤ 65` and every eligible input basis. -/
theorem fullContract_exists {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    (basis : Basis k) (hIn : RiscvDimensionInput p basis) :
    ∃ C : Step0Step1Contract p k fullImage fullTrialBases basis,
      Step0Step1MathValid C := by
  obtain ⟨s0_canon, sf_canon, ra05, rSt0, hpcf, hmemf, hcsf, hcase⟩ :=
    fullStep0_canon hk hkp hp basis hIn
  rcases hcase with hSolved |
      ⟨m0, detSqFp32_0, hx10_0, hx11_0, hm40, hmk, hdetLo, hdetHi, hDetLo, hDetHi,
       B_act, D_s0, η_s0, H0, hD_lo⟩
  · -- Branch 1: Step 0 already returned a certified Hermite-short vector!
    refine ⟨{
      step0Outcome := .solved
      step1Outcome := fun _ _ _ _ _ => .abort
      Step0Post := fun _ _ => False
      step0Post_congr := fun _ h => False.elim h
      step0_spec := fun hRun _ _ _ _ _ _ _ _ _ _ => by
        have hEq := guardedRuns_state_unique hRun ra05
        subst hEq
        exact ⟨sf_canon, rSt0, hpcf, hmemf, hcsf, hSolved⟩
      step1_spec := fun _ _ _ _ hPost => False.elim hPost
    }, trivial⟩
  · -- Branch 2: Active reduced prefix `(m0, detSqFp32_0)` with fixed `(B_act, D_s0, η_s0)`!
    let C : Step0Step1Contract p k fullImage fullTrialBases basis := {
      step0Outcome := .active m0 detSqFp32_0
      step1Outcome := fun m isHeavy pIdx s0Fp32 psi =>
        fullStep1Outcome B_act D_s0 detSqFp32_0 m isHeavy pIdx s0Fp32 psi
      Step0Post := fun s m =>
        m = m0 ∧ Step0HandoffData p k m0 detSqFp32_0 fullImage basis B_act D_s0 η_s0 s
      step0Post_congr := by rintro s s' m hEq ⟨rfl, hH⟩; exact ⟨rfl, step0HandoffData_congr hEq hH⟩
      step0_spec := fun hRun _ _ _ _ _ _ _ _ _ _ => by
        have hEq := guardedRuns_state_unique hRun ra05
        subst hEq
        exact ⟨sf_canon, rSt0, hpcf, hmemf, hcsf,
          hx10_0, hx11_0, hm40, hmk, hdetLo, hdetHi, hDetLo, hDetHi, rfl, H0⟩
      step1_spec := fun {m pIdx s0Fp32 detSqFp32 ret isHeavy psi s} hpIdx hpMode hm40' hmk'
          hPost hs0Lo hs0Hi hdetLo' hdetHi' hDetLo' hDetHi' hP_mem _ hSp_mem hSTopLo hSTopHi
          hPB0_pref hPB0_last hpsiLen _ hpsiLt hpsiBasis hret hpc hra hx10 hx11 hx12 hx13 => by
        rcases hPost with ⟨rfl, hH⟩
        have hdetEq : detSqFp32 = detSqFp32_0 :=
          (getU_two_eq_of_lo_hi (lt_trans hdetHi' (by decide)) hDetLo' hDetHi').symm.trans hH.hdet_m
        subst hdetEq
        have he_eq := prothPrimeTable_getElem_eq_getD hpIdx
        rw [he_eq] at hP_mem hSp_mem hSTopLo hSTopHi hPB0_pref hpsiLt ⊢
        exact fullStep1_trial_contract_spec hk hkp hp hpIdx hpMode hm40' hmk' hH
          hs0Lo hs0Hi hP_mem hSp_mem hSTopLo hSTopHi hPB0_pref hPB0_last hpsiLen hpsiLt hpsiBasis
          hret hpc hra hx10 hx11 hx12 hx13
    }
    have hM : Step0MathData k m0 detSqFp32_0 basis B_act D_s0 η_s0 :=
      { hm40 := H0.hm40, hmk := H0.hmk, hk1 := H0.hk1, hk65 := H0.hk65
        hB_lat := H0.hB_lat, hB_det := H0.hB_det, hB_gs := H0.hB_gs, hB_row := H0.hB_row
        hdet2m_le := H0.hdet2m_le, hB_bmax := H0.hB_bmax, hsuf_prod := H0.hsuf_prod, hpref := H0.hpref
        hdet_lo := H0.hdet_lo, hdet_hi := H0.hdet_hi, hdet_lb := H0.hdet_lb, hdet_ub := H0.hdet_ub
        hη_0 := H0.hη_0, hη_1 := H0.hη_1, hD_pos := H0.hD_pos, hD_hi := H0.hD_hi
        hT_lt := H0.hT_eq ▸ H0.hT_lt }
    have hStep1All : ∀ (isHeavy : Bool) (pIdx s0Fp32 : Nat) (psi : List Nat),
        pIdx < 144 → (isHeavy = false → pIdx < 18) →
        (dimParams m0).s0LightFp32 ≤ s0Fp32 → s0Fp32 < (if m0 ≤ 52 then 27 else 23) * 2 ^ 28 →
        psi.length = m0 → (∀ x ∈ psi, x < (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val) →
        Step1OutcomeValid (detSqFp32 := detSqFp32_0) hmk B_act isHeavy pIdx s0Fp32 psi
          (fullStep1Outcome B_act D_s0 detSqFp32_0 m0 isHeavy pIdx s0Fp32 psi) :=
      fun _ _ _ _ hpIdx hpMode hs0Light hs0Hi hpsiLen hpsiLt =>
        fullStep1_outcome_valid hkp hp hpIdx hpMode hM hD_lo hs0Light hs0Hi hpsiLen hpsiLt
    have hval := dimensionLayoutValid_all fullImage_byteSize_lt fullImage_data_le hk hkp hp
    have ⟨hsbAl, _⟩ := scratch_base_aligned (image := fullImage) hk hkp hp
    have hfit := arena_fits_scratch fullImage_byteSize_lt hk hkp hp hm40 (by omega)
    have hDbLt : Riscv.dataBase fullImage < 2 ^ 64 := by
      have h3 : 0 < fullImage.data.length := by rw [fullImage_data_eq, fullRodata_length]; decide
      unfold Riscv.dataBase MEMORY_BYTES; omega
    have hArena64 : (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
        REGION_C_OFF + arenaTotalBytes m0 < 2 ^ 64 := by
      have h1 := hval.2.2; omega
    have hCTV : ContractTowerValid C m0 detSqFp32_0 := by
      refine ⟨hm40, hmk, by omega, hsbAl, hArena64, ?_⟩
      intro isHeavy pIdx s0Fp32 xs M_b D_b dShift M_k P_k isShort hpIdx hpMode hs0Light hs0Hi hReady
      change fullStep1Outcome B_act D_s0 detSqFp32_0 m0 isHeavy pIdx s0Fp32 xs =
        .ready M_b D_b dShift M_k P_k isShort at hReady
      obtain ⟨hpsiLen, hpsiLt⟩ := fullStep1Outcome_ready_psi_ok hReady
      have hv := hStep1All isHeavy pIdx s0Fp32 xs hpIdx hpMode hs0Light hs0Hi hpsiLen hpsiLt
      rw [hReady] at hv
      exact ⟨hv.1, hv.2.2.2.2.1, fun _ _ => hv.2.2.2.2.2.1⟩
    refine ⟨C, ?_⟩
    unfold Step0Step1MathValid; dsimp only [C]
    exact ⟨hmk, hkp, hp, hCTV, B_act, D_s0, η_s0, hM,
      fun isHeavy pIdx s0Fp32 psi hpIdx hpMode hs0Light hs0Hi hpsiLen _ hpsiLt =>
        hStep1All isHeavy pIdx s0Fp32 psi hpIdx hpMode hs0Light hs0Hi hpsiLen hpsiLt⟩

-- =====================================================================
-- Section 3: Final `dim-65` `RiscvPrefixCertificate`
-- =====================================================================

/-- **Master `dim-65` Prefix Certificate (`fullProgram_certificate`):**
Certifies `fullImage` (`35,528` B) across all `1 ≤ k ≤ p ≤ 65` within cycle budget `W_CLAIM`,
space budget `S_CLAIM`, and Hermite factor `GAMMA_NUM / GAMMA_DEN = 2.951135` with
`≥ 99/100` success probability and all-paths resource confinement. -/
theorem fullProgram_certificate :
    RiscvPrefixCertificate 65 fullImage W_CLAIM S_CLAIM GAMMA_NUM GAMMA_DEN := by
  refine ⟨by unfold SupportedDimension; decide,
    fullImage_code_pos,
    by unfold W_CLAIM MAX_CYCLES; norm_num,
    by unfold GAMMA_NUM GAMMA_DEN; decide, ?_⟩
  intro p k hk hkp hp
  refine ⟨dimensionLayoutValid_all fullImage_byteSize_lt fullImage_data_le hk hkp hp, ?_⟩
  refine riscvDimensionSolvesWithin_of_contract fullImage_trialLoopAllSlices
    fullImage_byteSize_lt fullImage_data_eq hk hkp hp ?_
  intro basis hIn
  obtain ⟨C, hV⟩ := fullContract_exists hk hkp hp basis hIn
  exact ⟨C, fullSweepModel_prob_ge C hV⟩

end Submission.Tower
