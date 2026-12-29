import Submission.Klein.Klein1DCode

/-!
# `dim-65` Klein 1D Randomized `RandCps` Proofs (`Klein1DRand`)

Proves exact `RandCps` and distributional `ProbEq` specifications for all 4 randomized loops
of `klein1DCode`:
1. `klein1DBernE_randCps`: integer `Bern(1/e)^{E_int}` (`1` tick/iter ≤ `28` cyc)
2. `klein1DBernK_randCps`: `Bern(1/k)` (`3 ≤ k < 64`, `2` ticks/iter ≤ `56` cyc)
3. `klein1DVN_randCps`: Von Neumann `Bern(exp(-p_frac))` (`1` tick/iter ≤ `28` cyc, `k < 64` cap)
4. `klein1D_randCps`: complete 1D discrete Gaussian sampler matching `klein1DModel` with
   strict worst-case cycle bound `cy ≤ 28 * (q - q') + (if accepted then 0 else 10)`.

Zero `sorry`, zero `native_decide`, zero `RiscvArtifact` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Submission.Klein

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Rand
open OracleComp MeasureTheory ProbabilityTheory

instance instDecQcntSubPreserved (r : Reg) : Decidable (QcntSubPreserved r) := by
  unfold QcntSubPreserved; infer_instance

/-- Left congruence for `ProbEq` under monadic bind (discrete `evalDist` extensionality). -/
theorem ProbEq.bind_congr_left {α β : Type} {mx my : ProbComp α} (h : ProbEq mx my)
    (f : α → ProbComp β) : ProbEq (mx >>= f) (my >>= f) := by
  refine ⟨?_, ?_⟩
  · simp only [support_bind, h.1]
  · intro P
    let _ : MeasurableSpace α := ⊤
    let _ : MeasurableSpace β := ⊤
    have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
    have hmeas : 𝒟[mx] = 𝒟[my] := by
      ext s _
      simpa only [prEvent_eq_evalDist_of_discrete, Set.setOf_mem_eq] using h.2 (fun x => x ∈ s)
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete, hmeas]

/-- Tight sequential composition of two `RandCps` blocks with state-dependent second-stage bounds. -/
theorem randCps_bind_tight {image : Image} {regions : Option MemoryRegions}
    {s : State} {comp1 : ProbComp (State × Nat × Nat)} {st1 cy1 stTot cyTot : Nat}
    {st2 cy2 : State → Nat}
    {comp2 : State → ProbComp (State × Nat × Nat)}
    (h1 : RandCps image regions s comp1 st1 cy1)
    (hle1 : st1 ≤ stTot)
    (h2 : ∀ r1 ∈ support comp1, RandCps image regions r1.1 (comp2 r1.1) (st2 r1.1) (cy2 r1.1))
    (hbound : ∀ r1 ∈ support comp1, r1.2.1 + st2 r1.1 ≤ stTot ∧ r1.2.2 + cy2 r1.1 ≤ cyTot) :
    RandCps image regions s
      (do
        let r1 ← comp1
        let r2 ← comp2 r1.1
        pure (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2))
      stTot cyTot := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hres
    rcases hres with ⟨r1, hr1, r2, hr2, rfl⟩
    have hb2 := (h2 r1 hr1).1 r2 hr2
    have hbd := hbound r1 hr1
    dsimp only
    exact ⟨by omega, by omega⟩
  · intro totalSteps hle
    refine (h1.2 totalSteps (by omega)).trans ?_
    simp only [bind_assoc]
    refine ProbEq.bind_congr_right comp1 _ _ fun r1 hr1 => ?_
    have hbd := hbound r1 hr1
    have hstep2 := (h2 r1 hr1).2 (totalSteps - r1.2.1) (by omega)
    have hmap := hstep2.map (fun r : Execution => r.charge r1.2.2)
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind] at hmap
    refine hmap.trans ?_
    refine ProbEq.bind_congr_right (comp2 r1.1) _ _ fun r2 _ => ?_
    apply ProbEq.of_eq
    have hsub : totalSteps - r1.2.1 - r2.2.1 = totalSteps - (r1.2.1 + r2.2.1) := by omega
    rw [hsub]
    congr 1; funext r
    simp only [Function.comp_apply, Execution.charge]
    congr 1; congr 1; omega

/-- Transport a state-indexed `RandCps` bound along a state equality (avoids dependent `rw`). -/
theorem RandCps.cast_state {image : Image} {regions : Option MemoryRegions}
    {s1 s2 : State} {comp : ProbComp (State × Nat × Nat)} {stF cyF : State → Nat}
    (heq : s1 = s2) (h : RandCps image regions s1 comp (stF s1) (cyF s1)) :
    RandCps image regions s2 comp (stF s2) (cyF s2) := by
  subst heq; exact h

-- =====================================================================
-- Section 1: Distinct PC Helper & `Bern(1/e)` Loop (`klein1DBernE_randCps`)
-- =====================================================================

/-- Two distinct offsets inside `klein1DCode` have distinct `pcAt` values. -/
theorem pcAt_k1d_ne {image : Image} {base a b : Nat}
    (hslice : SliceAt image base klein1DCode) (ha : a ≤ 192) (hb : b ≤ 192) (hne : a ≠ b) :
    pcAt (base + a) ≠ pcAt (base + b) := by
  intro h
  have hbound := hslice.bound
  rw [klein1DCode_length] at hbound
  have hnat := congrArg BitVec.toNat h
  unfold pcAt at hnat
  rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at hnat
  omega

/-- Extract `(Option Bool, q')` for `Bern(1/e)` from exit PC (`129` ok, `0` reject, `191` abort). -/
def bernEExtract (base : Nat) (s : State) : Option Bool × Nat :=
  let q' := qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23)
  (if s.pc = pcAt (base + K1D_VNSTART_IDX) then some true
   else if s.pc = pcAt (base + K1D_OUTER_IDX) then some false
   else none, q')

/-- Exact `RandCps` spec of `klein1DBernECode` (`107..128`), by induction on `e`. -/
theorem klein1DBernE_randCps {regions : MemoryRegions} {image : Image} {base : Nat}
    (hslice : SliceAt image base klein1DCode) :
    ∀ (e : Nat) (s : State) (pFrac : BitVec 64),
      e < 96 →
      (e = 0 → s.pc = pcAt (base + K1D_VNSTART_IDX)) →
      (0 < e → s.pc = pcAt (base + K1D_BERNE_IDX) ∧
        s.getReg .x13 = BitVec.ofNat 64 e ∧
        s.getReg .x14 = BitVec.ofNat 64 INV_E_LO ∧
        s.getReg .x15 = BitVec.ofNat 64 INV_E_HI) →
      s.getReg .x12 = pFrac →
      let q := qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23)
      ∃ comp : ProbComp (State × Nat × Nat),
        RandCps image (some regions) s comp (28 * q + 10) (28 * q + 10) ∧
        (∀ res ∈ support comp,
          res.1.mem = s.mem ∧
          (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
          res.1.getReg .x12 = pFrac ∧ res.1.getReg .x17 = s.getReg .x17 ∧
          (res.1.pc = pcAt (base + K1D_VNSTART_IDX) ∨
           res.1.pc = pcAt (base + K1D_OUTER_IDX) ∨
           res.1.pc = pcAt (base + K1D_ABORT_IDX)) ∧
          let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
          q' ≤ q ∧ res.2.1 ≤ res.2.2 ∧
          res.2.2 ≤ 28 * (q - q') + (if res.1.pc = pcAt (base + K1D_ABORT_IDX) then 9 else 0)) ∧
        ProbEq ((fun r : State × Nat × Nat => bernEExtract base r.1) <$> comp) (klein1DBernE e q) := by
  intro e
  induction e with
  | zero =>
    intro s pFrac _ hpc0 _ hx12
    refine ⟨pure (s, 0, 0), (RandCps.of_guardedRuns (GuardedRuns.zero regions image s)).mono (by omega) (by omega),
      ?_, ?_⟩
    · intro res hres
      simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
      exact ⟨rfl, fun _ _ => rfl, hx12, rfl, Or.inl (hpc0 rfl), le_rfl, le_rfl, by dsimp only; omega⟩
    · apply ProbEq.of_eq
      simp only [map_pure, bernEExtract, hpc0 rfl, ↓reduceIte, klein1DBernE]
  | succ e ih =>
    intro s pFrac he _ hpre hx12
    obtain ⟨hpc, hx13, hx14, hx15⟩ := hpre (Nat.succ_pos e)
    set q := qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23)
    have hq_def : qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23) = q := rfl
    have hqsub := qcntSub_spec (regions := regions) (delta := 1) (abortRel := K1D_ABORT_IDX - K1D_BERNE_IDX)
      (by decide) (by decide) (by decide) (slice_k1d_qsub1_e hslice) hpc
    dsimp only at hqsub
    rw [hq_def] at hqsub
    by_cases hq : q < 1
    · have hnot : ¬(1 ≤ q) := by omega
      simp only [hnot, ↓reduceIte] at hqsub
      obtain ⟨sa, ra, hpca, hma, hra⟩ := hqsub
      have hpc_ab : sa.pc = pcAt (base + K1D_ABORT_IDX) := by
        unfold K1D_ABORT_IDX; rw [hpca]; unfold K1D_BERNE_IDX; congr 1
      have hqa : qcnt256Val (sa.getReg .x20) (sa.getReg .x21) (sa.getReg .x22) (sa.getReg .x23) = q := by
        rw [hra .x20 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x22 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x23 (by decide) (by decide) (by decide) (by decide) (by decide)]
      refine ⟨pure (sa, 9, 9), (RandCps.of_guardedRuns ra).mono (by omega) (by omega), ?_, ?_⟩
      · intro res hres
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
        refine ⟨hma, fun r hp => by
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact hra _ (by decide) (by decide) (by decide) (by decide) (by decide),
          (hra .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12,
          hra .x17 (by decide) (by decide) (by decide) (by decide) (by decide),
          Or.inr (Or.inr hpc_ab), by rw [hqa], le_rfl, by dsimp only; rw [hqa, hpc_ab, if_pos rfl]; omega⟩
      · apply ProbEq.of_eq
        have hne1 := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_VNSTART_IDX) (by decide) (by decide) (by decide)
        have hne2 := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_OUTER_IDX) (by decide) (by decide) (by decide)
        simp only [map_pure, bernEExtract, hpc_ab, hqa, hne1, hne2, ↓reduceIte, klein1DBernE, hq]
    · have hge1 : 1 ≤ q := by omega
      simp only [hge1, ↓reduceIte] at hqsub
      obtain ⟨s1, r1, hpc1, hm1, hq1, hr1⟩ := hqsub
      have hpc1' : s1.pc = pcAt (base + 120) := by rw [hpc1]; try congr 1
      obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
        step_li12_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 13) (by decide) hpc1') hpc1' (by decide)
      have hpc2' : s2.pc = pcAt (base + 121) := by rw [hpc2]; try congr 1
      have hx5_2 : s2.getReg .x5 = 2#64 := by rw [hv2]; rfl
      have h121_lt : base + 121 < 2 ^ 40 := hslice.idx_lt (by rw [klein1DCode_length]; decide)
      have h123_lt : base + 123 < 2 ^ 40 := hslice.idx_lt (by rw [klein1DCode_length]; decide)
      have hcode121 : (image.code[base + 121]?).bind decodeInstruction = some (.base .ECALL) :=
        decoded_k1d_at (slice_k1d_bernE hslice) (k := 14) (by decide)
      have hcode123 : (image.code[base + 123]?).bind decodeInstruction = some (.base .ECALL) :=
        decoded_k1d_at (slice_k1d_bernE hslice) (k := 16) (by decide)
      have hcont : ∀ (uLo uHi : BitVec 64) (s4 : State),
          s4.getReg .x11 = uLo →
          (∀ r, QcntSubPreserved r → r ≠ .x10 → r ≠ .x11 → s4.getReg r = s.getReg r) →
          qcnt256Val (s4.getReg .x20) (s4.getReg .x21) (s4.getReg .x22) (s4.getReg .x23) = q - 1 →
          s4.mem = s.mem →
          let s5 := ((s4.setReg .x10 uHi).setPC (pcAt (base + 124)))
          ∃ comp : ProbComp (State × Nat × Nat),
            RandCps image (some regions) s5 comp (28 * (q - 1) + 16) (28 * (q - 1) + 16) ∧
            (∀ res ∈ support comp,
              res.1.mem = s.mem ∧
              (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
              res.1.getReg .x12 = pFrac ∧ res.1.getReg .x17 = s.getReg .x17 ∧
              (res.1.pc = pcAt (base + K1D_VNSTART_IDX) ∨
               res.1.pc = pcAt (base + K1D_OUTER_IDX) ∨
               res.1.pc = pcAt (base + K1D_ABORT_IDX)) ∧
              let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
              q' ≤ q - 1 ∧ res.2.1 ≤ res.2.2 ∧
              res.2.2 ≤ 28 * (q - 1 - q') + 5 + (if res.1.pc = pcAt (base + K1D_ABORT_IDX) then 9 else 0)) ∧
            ProbEq ((fun r : State × Nat × Nat => bernEExtract base r.1) <$> comp)
              (if uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128 then klein1DBernE e (q - 1)
               else pure (some false, q - 1)) := by
        intro uLo uHi s4 h4_11 h4_oth h4_q h4_mem
        set s5 := (s4.setReg .x10 uHi).setPC (pcAt (base + 124))
        have h5_10 : s5.getReg .x10 = uHi := by rw [getReg_setPC, getReg_setReg_eq_ne (by decide)]
        have h5_11 : s5.getReg .x11 = uLo := by
          rw [getReg_setPC, getReg_setReg_other (by decide), h4_11]
        have h5_oth : ∀ r, QcntSubPreserved r → r ≠ .x10 → r ≠ .x11 → s5.getReg r = s.getReg r :=
          fun r hp h10 h11 => by
            rw [getReg_setPC, getReg_setReg_other h10, h4_oth r hp h10 h11]
        have h5_q : qcnt256Val (s5.getReg .x20) (s5.getReg .x21) (s5.getReg .x22) (s5.getReg .x23) = q - 1 := by
          rw [getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide),
              getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide), h4_q]
        have h5_12 : s5.getReg .x12 = pFrac := (h5_oth .x12 (by decide) (by decide) (by decide)).trans hx12
        have h5_13 : s5.getReg .x13 = BitVec.ofNat 64 (e + 1) :=
          (h5_oth .x13 (by decide) (by decide) (by decide)).trans hx13
        have h5_14 : s5.getReg .x14 = BitVec.ofNat 64 INV_E_LO :=
          (h5_oth .x14 (by decide) (by decide) (by decide)).trans hx14
        have h5_15 : s5.getReg .x15 = BitVec.ofNat 64 INV_E_HI :=
          (h5_oth .x15 (by decide) (by decide) (by decide)).trans hx15
        have h5_mem : s5.mem = s.mem := by
          dsimp only [s5]; rw [mem_setPC, mem_setReg, h4_mem]
        have h5_pc : s5.pc = pcAt (base + 124) := rfl
        have hhi_nat : (BitVec.ofNat 64 INV_E_HI).toNat = INV_E_HI :=
          bv64_toNat_eq (by unfold INV_E_HI; decide)
        have hlo_nat : (BitVec.ofNat 64 INV_E_LO).toNat = INV_E_LO :=
          bv64_toNat_eq (by unfold INV_E_LO; decide)
        have h128_iff : uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128 ↔
            uHi.toNat < INV_E_HI ∨ (uHi.toNat = INV_E_HI ∧ uLo.toNat < INV_E_LO) := by
          unfold INV_E_128; have := uLo.isLt; have : INV_E_LO < 2 ^ 64 := by unfold INV_E_LO; decide
          omega
        by_cases hacc : uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128
        · have hreach127 : ∃ s6 : State, GuardedRunsLe regions image s5 s6 3 3 ∧
              s6.pc = pcAt (base + 127) ∧ s6.mem = s5.mem ∧ (∀ r, s6.getReg r = s5.getReg r) := by
            rcases h128_iff.mp hacc with hlt_hi | ⟨heq_hi, hlt_lo⟩
            · obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
                step_bltu_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 17) (by decide) h5_pc) h5_pc
                  (by rw [h5_10, h5_15, hhi_nat]; exact hlt_hi)
                  (pcAt_add_signExtend13_rel (by decide) (by decide))
              exact ⟨s6, (GuardedRunsLe.of_exact r6).mono (by decide) (by decide), hpc6, hm6, hr6⟩
            · obtain ⟨s6a, r6a, hpc6a, hm6a, hr6a⟩ :=
                step_bltu_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 17) (by decide) h5_pc) h5_pc
                  (by rw [h5_10, h5_15, hhi_nat]; omega)
              have hpc6a' : s6a.pc = pcAt (base + 125) := by rw [hpc6a]; try congr 1
              obtain ⟨s6b, r6b, hpc6b, hm6b, hr6b⟩ :=
                step_bne_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 18) (by decide) hpc6a') hpc6a'
                  (by rw [hr6a .x10, hr6a .x15, h5_10, h5_15]; apply BitVec.eq_of_toNat_eq; rw [heq_hi, hhi_nat])
              have hpc6b' : s6b.pc = pcAt (base + 126) := by rw [hpc6b]; try congr 1
              obtain ⟨s6c, r6c, hpc6c, hm6c, hr6c⟩ :=
                step_bgeu_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 19) (by decide) hpc6b') hpc6b'
                  (by rw [hr6b .x11, hr6a .x11, h5_11, hr6b .x14, hr6a .x14, h5_14, hlo_nat]; exact hlt_lo)
              exact ⟨s6c, GuardedRunsLe.of_exact ((r6a.thenDo r6b).thenDo r6c), by rw [hpc6c]; try congr 1,
                by rw [hm6c, hm6b, hm6a], fun r => (hr6c r).trans ((hr6b r).trans (hr6a r))⟩
          obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := hreach127
          obtain ⟨s7, r7, hpc7, hm7, hv7, hr7⟩ :=
            step_addi_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 20) (by decide) hpc6) hpc6 (by decide)
          have hpc7' : s7.pc = pcAt (base + 128) := by rw [hpc7]; try congr 1
          have h7_13 : s7.getReg .x13 = BitVec.ofNat 64 e := by
            rw [hv7, hr6 .x13, h5_13, bv64_sub_one (Nat.succ_pos e) (by omega)]; rfl
          have hstep8 : ∃ s8 : State, GuardedRuns regions image s7 s8 1 1 ∧ s8.mem = s7.mem ∧
              (∀ r, s8.getReg r = s7.getReg r) ∧
              (e = 0 → s8.pc = pcAt (base + K1D_VNSTART_IDX)) ∧
              (0 < e → s8.pc = pcAt (base + K1D_BERNE_IDX)) := by
            cases e with
            | zero =>
              obtain ⟨s8, r8, hpc8, hm8, hr8⟩ :=
                step_bne_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 21) (by decide) hpc7') hpc7'
                  (by rw [h7_13, getReg_x0])
              exact ⟨s8, r8, hm8, hr8, fun _ => by rw [hpc8]; try congr 1, fun h => by omega⟩
            | succ e' =>
              have hne0 : s7.getReg .x13 ≠ s7.getReg .x0 := by
                rw [h7_13, getReg_x0]; intro h; have := congrArg BitVec.toNat h
                rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
              obtain ⟨s8, r8, hpc8, hm8, hr8⟩ :=
                step_bne_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 21) (by decide) hpc7') hpc7'
                  hne0 (pcAt_add_signExtend13_rel (by decide) (by decide))
              exact ⟨s8, r8, hm8, hr8, fun h => by omega, fun _ => hpc8⟩
          obtain ⟨s8, r8, hm8, hr8, hpc8_0, hpc8_pos⟩ := hstep8
          have h8_q : qcnt256Val (s8.getReg .x20) (s8.getReg .x21) (s8.getReg .x22) (s8.getReg .x23) = q - 1 := by
            rw [hr8 .x20, hr7 .x20 (by decide), hr6 .x20, hr8 .x21, hr7 .x21 (by decide), hr6 .x21,
                hr8 .x22, hr7 .x22 (by decide), hr6 .x22, hr8 .x23, hr7 .x23 (by decide), hr6 .x23, h5_q]
          obtain ⟨comp_rec, hrc_rec, hsupp_rec, hpeq_rec⟩ :=
            ih s8 pFrac (by omega) hpc8_0
              (fun hpos => ⟨hpc8_pos hpos, by rw [hr8 .x13, h7_13],
                by rw [hr8 .x14, hr7 .x14 (by decide), hr6 .x14, h5_14],
                by rw [hr8 .x15, hr7 .x15 (by decide), hr6 .x15, h5_15]⟩)
              (by rw [hr8 .x12, hr7 .x12 (by decide), hr6 .x12, h5_12])
          rw [h8_q] at hrc_rec hsupp_rec hpeq_rec
          rcases r6 with ⟨a6, c6, ha6, hc6, hr6_run⟩
          have ha6_le_c6 : a6 ≤ c6 := guardedRuns_steps_le_cycles hr6_run
          have hpre_run : GuardedRuns regions image s5 s8 (a6 + 2) (c6 + 2) :=
            (hr6_run.thenDo r7).thenDo r8
          obtain ⟨comp, hrc, hcomp_supp, hcomp_map⟩ := randCps_pre_exact hpre_run hrc_rec
          refine ⟨comp, hrc.mono (by omega) (by omega), ?_, ?_⟩
          · intro res hres
            obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hcomp_supp res hres
            obtain ⟨hm', hpr', h12', h17', hpc', hq', hle', hcy'⟩ := hsupp_rec r1' hr1'
            refine ⟨by rw [hr1_eq, hm', hm8, hm7, hm6, h5_mem],
              fun r hp => by
                rw [hr1_eq, hpr' r hp, hr8 r,
                    hr7 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hr6 r]
                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact h5_oth _ (by decide) (by decide) (by decide),
              by rw [hr1_eq, h12'],
              by rw [hr1_eq, h17', hr8 .x17, hr7 .x17 (by decide), hr6 .x17, h5_oth .x17 (by decide) (by decide) (by decide)],
              by rw [hr1_eq]; exact hpc', by rw [hr1_eq]; exact hq',
              by omega, by rw [hr1_eq, hcy_eq]; omega⟩
          · rw [if_pos hacc, hcomp_map]; exact hpeq_rec
        · have hrej : ∃ k, k ≤ 3 ∧ ∃ s6 : State, GuardedRuns regions image s5 s6 k k ∧
              s6.pc = pcAt (base + K1D_OUTER_IDX) ∧ s6.mem = s5.mem ∧ (∀ r, s6.getReg r = s5.getReg r) := by
            have hge_hi : INV_E_HI ≤ uHi.toNat := by
              by_contra hlt; exact hacc (h128_iff.mpr (Or.inl (Nat.lt_of_not_ge hlt)))
            obtain ⟨s6a, r6a, hpc6a, hm6a, hr6a⟩ :=
              step_bltu_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 17) (by decide) h5_pc) h5_pc
                (by rw [h5_10, h5_15, hhi_nat]; exact hge_hi)
            have hpc6a' : s6a.pc = pcAt (base + 125) := by rw [hpc6a]; try congr 1
            by_cases heq_hi : uHi.toNat = INV_E_HI
            · have hge_lo : INV_E_LO ≤ uLo.toNat := by
                by_contra hlt; exact hacc (h128_iff.mpr (Or.inr ⟨heq_hi, Nat.lt_of_not_ge hlt⟩))
              obtain ⟨s6b, r6b, hpc6b, hm6b, hr6b⟩ :=
                step_bne_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 18) (by decide) hpc6a') hpc6a'
                  (by rw [hr6a .x10, hr6a .x15, h5_10, h5_15]; apply BitVec.eq_of_toNat_eq; rw [heq_hi, hhi_nat])
              have hpc6b' : s6b.pc = pcAt (base + 126) := by rw [hpc6b]; try congr 1
              obtain ⟨s6c, r6c, hpc6c, hm6c, hr6c⟩ :=
                step_bgeu_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 19) (by decide) hpc6b') hpc6b'
                  (by rw [hr6b .x11, hr6a .x11, h5_11, hr6b .x14, hr6a .x14, h5_14, hlo_nat]; exact hge_lo)
                  (pcAt_add_signExtend13_rel (by decide) (by decide))
              exact ⟨3, le_rfl, s6c, (r6a.thenDo r6b).thenDo r6c, hpc6c, by rw [hm6c, hm6b, hm6a],
                fun r => (hr6c r).trans ((hr6b r).trans (hr6a r))⟩
            · have hne_hi : s6a.getReg .x10 ≠ s6a.getReg .x15 := by
                rw [hr6a .x10, hr6a .x15, h5_10, h5_15]
                intro h; have := congrArg BitVec.toNat h; rw [hhi_nat] at this; exact heq_hi this
              obtain ⟨s6b, r6b, hpc6b, hm6b, hr6b⟩ :=
                step_bne_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 18) (by decide) hpc6a') hpc6a'
                  hne_hi (pcAt_add_signExtend13_rel (by decide) (by decide))
              exact ⟨2, by decide, s6b, r6a.thenDo r6b, hpc6b, by rw [hm6b, hm6a],
                fun r => (hr6b r).trans (hr6a r)⟩
          obtain ⟨k, hk3, s6, r6, hpc6, hm6, hr6⟩ := hrej
          have h6_q : qcnt256Val (s6.getReg .x20) (s6.getReg .x21) (s6.getReg .x22) (s6.getReg .x23) = q - 1 := by
            rw [hr6 .x20, hr6 .x21, hr6 .x22, hr6 .x23, h5_q]
          refine ⟨pure (s6, k, k), (RandCps.of_guardedRuns r6).mono (by omega) (by omega), ?_, ?_⟩
          · intro res hres
            simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
            refine ⟨hm6.trans h5_mem,
              fun r hp => by
                rw [hr6 r]
                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact h5_oth _ (by decide) (by decide) (by decide),
              (hr6 .x12).trans h5_12,
              (hr6 .x17).trans (h5_oth .x17 (by decide) (by decide) (by decide)),
              Or.inr (Or.inl hpc6), by rw [h6_q], le_rfl, by dsimp only; rw [h6_q]; omega⟩
          · apply ProbEq.of_eq
            have hne_vn := pcAt_k1d_ne hslice (a := K1D_OUTER_IDX) (b := K1D_VNSTART_IDX) (by decide) (by decide) (by decide)
            simp only [map_pure, bernEExtract, hpc6, h6_q, hne_vn, ↓reduceIte, if_neg hacc]
      have hrand2 : ∀ uLo : BitVec 64,
          let s3 := (s2.setReg .x10 uLo).setPC (pcAt (base + 122))
          ∃ compU : ProbComp (State × Nat × Nat),
            RandCps image (some regions) s3 compU (28 * (q - 1) + 18) (28 * (q - 1) + 18) ∧
            (∀ res ∈ support compU,
              res.1.mem = s.mem ∧
              (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
              res.1.getReg .x12 = pFrac ∧ res.1.getReg .x17 = s.getReg .x17 ∧
              (res.1.pc = pcAt (base + K1D_VNSTART_IDX) ∨
               res.1.pc = pcAt (base + K1D_OUTER_IDX) ∨
               res.1.pc = pcAt (base + K1D_ABORT_IDX)) ∧
              let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
              q' ≤ q - 1 ∧ res.2.1 ≤ res.2.2 ∧
              res.2.2 ≤ 28 * (q - 1 - q') + 7 + (if res.1.pc = pcAt (base + K1D_ABORT_IDX) then 9 else 0)) ∧
            ProbEq ((fun r : State × Nat × Nat => bernEExtract base r.1) <$> compU)
              (do let uHi ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                  if uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128 then klein1DBernE e (q - 1)
                  else pure (some false, q - 1)) := by
        intro uLo
        set s3 := (s2.setReg .x10 uLo).setPC (pcAt (base + 122))
        have h3_pc : s3.pc = pcAt (base + 122) := rfl
        obtain ⟨s4, hmv, hpc4, hm4, hv4, hr4⟩ :=
          step_mv_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernE hslice) (k := 15) (by decide) h3_pc) h3_pc (by decide)
        have h4_pc : s4.pc = pcAt (base + 123) := by rw [hpc4]; try congr 1
        have h4_11 : s4.getReg .x11 = uLo := by rw [hv4, getReg_setPC, getReg_setReg_eq_ne (by decide)]
        have h4_oth : ∀ r, QcntSubPreserved r → r ≠ .x10 → r ≠ .x11 → s4.getReg r = s.getReg r :=
          fun r hp h10 h11 => by rw [hr4 r h11, getReg_setPC, getReg_setReg_other h10, hr2 r hp.1, hr1 r hp]
        have h4_q : qcnt256Val (s4.getReg .x20) (s4.getReg .x21) (s4.getReg .x22) (s4.getReg .x23) = q - 1 := by
          rw [hr4 .x20 (by decide), hr4 .x21 (by decide), hr4 .x22 (by decide), hr4 .x23 (by decide),
              getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide),
              getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide),
              hr2 .x20 (by decide), hr2 .x21 (by decide), hr2 .x22 (by decide), hr2 .x23 (by decide), hq1]
        have h4_mem : s4.mem = s.mem := by rw [hm4]; dsimp only [s3]; rw [mem_setPC, mem_setReg, hm2, hm1]
        have hx5_4 : s4.getReg .x5 = 2#64 := by
          rw [hr4 .x5 (by decide), getReg_setPC, getReg_setReg_other (by decide), hx5_2]
        have hcont_uLo := fun uHi : BitVec 64 => hcont uLo uHi s4 h4_11 h4_oth h4_q h4_mem
        choose compF hrcF hsuppF hpeqF using hcont_uLo
        have hrc_uHi := randCps_rand64_bind (regions := regions) h123_lt h4_pc hcode123 hx5_4 hrcF
        obtain ⟨compU, hrcU, hsuppU, hmapU⟩ := randCps_pre_exact hmv hrc_uHi
        refine ⟨compU, hrcU.mono (by omega) (by omega), ?_, ?_⟩
        · intro res hres
          obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsuppU res hres
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr1'
          rcases hr1' with ⟨uHi, _, r2', hr2', rfl⟩
          dsimp only at hr1_eq hst_eq hcy_eq
          obtain ⟨hm', hpr', h12', h17', hpc', hq', hle', hcy'⟩ := hsuppF uHi r2' hr2'
          exact ⟨hr1_eq ▸ hm', fun r hp => hr1_eq ▸ hpr' r hp, hr1_eq ▸ h12', hr1_eq ▸ h17',
            hr1_eq ▸ hpc', hr1_eq ▸ hq', by omega, by rw [hr1_eq, hcy_eq]; omega⟩
        · rw [hmapU]
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
          refine ProbEq.bind_congr_right ($ᵗ BitVec 64) _ _ fun uHi _ => ?_
          rw [show (compF uHi >>= fun x => pure (bernEExtract base x.1)) =
              (fun r : State × Nat × Nat => bernEExtract base r.1) <$> compF uHi
              from by rw [map_eq_bind_pure_comp]; rfl]
          exact hpeqF uHi
      choose compU hrcU hsuppU hpeqU using hrand2
      have hrc_uLo := randCps_rand64_bind (regions := regions) h121_lt hpc2' hcode121 hx5_2 hrcU
      obtain ⟨compAll, hrcAll, hsuppAll, hmapAll⟩ := randCps_pre_exact (r1.thenDo r2) hrc_uLo
      refine ⟨compAll, hrcAll.mono (by omega) (by omega), ?_, ?_⟩
      · intro res hres
        obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsuppAll res hres
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr1'
        rcases hr1' with ⟨uLo, _, r2', hr2', rfl⟩
        dsimp only at hr1_eq hst_eq hcy_eq
        obtain ⟨hm', hpr', h12', h17', hpc', hq', hle', hcy'⟩ := hsuppU uLo r2' hr2'
        refine ⟨hr1_eq ▸ hm', fun r hp => hr1_eq ▸ hpr' r hp, hr1_eq ▸ h12', hr1_eq ▸ h17',
          hr1_eq ▸ hpc', by rw [hr1_eq]; omega, by omega, ?_⟩
        rw [hr1_eq, hcy_eq]
        have : 28 * (q - 1 - qcnt256Val (r2'.1.getReg .x20) (r2'.1.getReg .x21) (r2'.1.getReg .x22) (r2'.1.getReg .x23)) + 22 ≤
            28 * (q - qcnt256Val (r2'.1.getReg .x20) (r2'.1.getReg .x21) (r2'.1.getReg .x22) (r2'.1.getReg .x23)) := by omega
        split_ifs at hcy' ⊢ <;> omega
      · rw [hmapAll]
        unfold klein1DBernE
        simp only [hq, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        refine ProbEq.bind_congr_right ($ᵗ BitVec 64) _ _ fun uLo _ => ?_
        rw [show (compU uLo >>= fun x => pure (bernEExtract base x.1)) =
            (fun r : State × Nat × Nat => bernEExtract base r.1) <$> compU uLo
            from by rw [map_eq_bind_pure_comp]; rfl]
        exact hpeqU uLo

-- =====================================================================
-- Section 2: `Bern(1/k)` Sub-Loop (`klein1DBernK_randCps`, `3 ≤ k < 64`)
-- =====================================================================

/-- Extract `(Option Bool, q')` for `Bern(1/k)` from exit PC (`130` true, `182` false, `191` abort). -/
def bernKExtract (base : Nat) (s : State) : Option Bool × Nat :=
  let q' := qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23)
  (if s.pc = pcAt (base + K1D_VNLOOP_IDX) then some true
   else if s.pc = pcAt (base + K1D_VNDONE_IDX) then some false
   else none, q')

/-- Exact `RandCps` spec of `klein1DBernKCode` (`159..181`), by strong induction on `q`.
On non-abort exits (`130` or `182`), proves sharp slack `cy + 27 ≤ 28 * (q - q')`! -/
theorem klein1DBernK_randCps {regions : MemoryRegions} {image : Image} {base : Nat}
    (hslice : SliceAt image base klein1DCode) :
    ∀ (q : Nat) (k : Nat) (s : State) (pFrac : BitVec 64),
      3 ≤ k → k < 64 →
      s.pc = pcAt (base + K1D_BERNK_IDX) →
      s.getReg .x12 = pFrac →
      s.getReg .x15 = BitVec.ofNat 64 k →
      qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23) = q →
      ∃ comp : ProbComp (State × Nat × Nat),
        RandCps image (some regions) s comp (28 * q + 10) (28 * q + 10) ∧
        (∀ res ∈ support comp,
          res.1.mem = s.mem ∧
          (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
          res.1.getReg .x12 = pFrac ∧ res.1.getReg .x17 = s.getReg .x17 ∧
          (res.1.pc = pcAt (base + K1D_VNLOOP_IDX) ∨
           res.1.pc = pcAt (base + K1D_VNDONE_IDX) ∨
           res.1.pc = pcAt (base + K1D_ABORT_IDX)) ∧
          (res.1.pc = pcAt (base + K1D_VNLOOP_IDX) → res.1.getReg .x15 = BitVec.ofNat 64 (k + 1)) ∧
          (res.1.pc = pcAt (base + K1D_VNDONE_IDX) → res.1.getReg .x15 = BitVec.ofNat 64 k) ∧
          let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
          q' ≤ q ∧ res.2.1 ≤ res.2.2 ∧
          (res.1.pc = pcAt (base + K1D_ABORT_IDX) → res.2.2 ≤ 28 * (q - q') + 9) ∧
          (res.1.pc ≠ pcAt (base + K1D_ABORT_IDX) → q' + 2 ≤ q ∧ res.2.2 + 27 ≤ 28 * (q - q'))) ∧
        ProbEq ((fun r : State × Nat × Nat => bernKExtract base r.1) <$> comp) (klein1DBernK k q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro k s pFrac hk3 hk64 hpc hx12 hx15 hq_eq
    have hqsub := qcntSub_spec (regions := regions) (delta := 2) (abortRel := K1D_ABORT_IDX - K1D_BERNK_IDX)
      (by decide) (by decide) (by decide) (slice_k1d_qsub2_bk hslice) hpc
    dsimp only at hqsub
    rw [hq_eq] at hqsub
    by_cases hq2 : q < 2
    · have hnot : ¬(2 ≤ q) := by omega
      simp only [hnot, ↓reduceIte] at hqsub
      obtain ⟨sa, ra, hpca, hma, hra⟩ := hqsub
      have hpc_ab : sa.pc = pcAt (base + K1D_ABORT_IDX) := by
        unfold K1D_ABORT_IDX; rw [hpca]; unfold K1D_BERNK_IDX; congr 1
      have hqa : qcnt256Val (sa.getReg .x20) (sa.getReg .x21) (sa.getReg .x22) (sa.getReg .x23) = q := by
        rw [hra .x20 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x22 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x23 (by decide) (by decide) (by decide) (by decide) (by decide), hq_eq]
      have hne1 := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_VNLOOP_IDX) (by decide) (by decide) (by decide)
      have hne2 := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_VNDONE_IDX) (by decide) (by decide) (by decide)
      refine ⟨pure (sa, 9, 9), (RandCps.of_guardedRuns ra).mono (by omega) (by omega), ?_, ?_⟩
      · intro res hres
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
        exact ⟨hma, fun r hp => by
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact hra _ (by decide) (by decide) (by decide) (by decide) (by decide),
          (hra .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12,
          hra .x17 (by decide) (by decide) (by decide) (by decide) (by decide),
          Or.inr (Or.inr hpc_ab), fun h => absurd (hpc_ab.symm.trans h) hne1,
          fun h => absurd (hpc_ab.symm.trans h) hne2,
          by rw [hqa], le_rfl, fun _ => by dsimp only; rw [hqa]; omega, fun h => absurd hpc_ab h⟩
      · apply ProbEq.of_eq
        unfold klein1DBernK
        simp only [hq2, ↓reduceDIte, map_pure, bernKExtract, hpc_ab, hqa, hne1, hne2, ↓reduceIte]
    · have hge2 : 2 ≤ q := by omega
      simp only [hge2, ↓reduceIte] at hqsub
      obtain ⟨s1, r1, hpc1, hm1, hq1, hr1⟩ := hqsub
      have hpc1' : s1.pc = pcAt (base + 172) := by rw [hpc1]; try congr 1
      -- Steps 172..175 (4 steps, 7 cycles): lim = (2^64 - 1) - (2^64 - 1) % k, x5 = 2
      obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
        step_li12_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernK hslice) (k := 13) (by decide) hpc1') hpc1' (by decide)
      have hpc2' : s2.pc = pcAt (base + 173) := by rw [hpc2]; try congr 1
      obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
        step_remu_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernK hslice) (k := 14) (by decide) hpc2') hpc2' (by decide)
      have hpc3' : s3.pc = pcAt (base + 174) := by rw [hpc3]; try congr 1
      obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
        step_sub_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernK hslice) (k := 15) (by decide) hpc3') hpc3' (by decide)
      have hpc4' : s4.pc = pcAt (base + 175) := by rw [hpc4]; try congr 1
      obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
        step_li12_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernK hslice) (k := 16) (by decide) hpc4') hpc4' (by decide)
      have hpc5' : s5.pc = pcAt (base + 176) := by rw [hpc5]; try congr 1
      have h1_15 : s1.getReg .x15 = BitVec.ofNat 64 k := (hr1 .x15 (by decide)).trans hx15
      have hk_ne0 : BitVec.ofNat 64 k ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
      have h2_6 : s2.getReg .x6 = BitVec.ofInt 64 (-1) := by rw [hv2, sext12_neg1]
      have h2_6_nat : (s2.getReg .x6).toNat = 2 ^ 64 - 1 := by rw [h2_6]; decide
      have h3_7_nat : (s3.getReg .x7).toNat = (2 ^ 64 - 1) % k := by
        rw [hv3, hr2 .x15 (by decide), h1_15, rv64_remu_eq hk_ne0, h2_6_nat, bv64_toNat_eq (by omega)]
      have h4_7_nat : (s4.getReg .x7).toNat = kleinBernKLim k := by
        rw [hv4, hr3 .x6 (by decide), BitVec.toNat_sub, h2_6_nat, h3_7_nat]
        have hrem_lt : (2 ^ 64 - 1) % k < k := Nat.mod_lt _ (by omega)
        unfold kleinBernKLim; omega
      have hx5_5 : s5.getReg .x5 = 2#64 := by rw [hv5]; rfl
      have h5_7_nat : (s5.getReg .x7).toNat = kleinBernKLim k := by
        rw [hr5 .x7 (by decide), h4_7_nat]
      have h5_oth : ∀ r, QcntSubPreserved r → s5.getReg r = s.getReg r := fun r hp =>
        (hr5 r hp.1).trans ((hr4 r hp.2.2.1).trans ((hr3 r hp.2.2.1).trans ((hr2 r hp.2.1).trans (hr1 r hp))))
      have h5_q : qcnt256Val (s5.getReg .x20) (s5.getReg .x21) (s5.getReg .x22) (s5.getReg .x23) = q - 2 := by
        rw [hr5 .x20 (by decide), hr4 .x20 (by decide), hr3 .x20 (by decide), hr2 .x20 (by decide),
            hr5 .x21 (by decide), hr4 .x21 (by decide), hr3 .x21 (by decide), hr2 .x21 (by decide),
            hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22 (by decide), hr2 .x22 (by decide),
            hr5 .x23 (by decide), hr4 .x23 (by decide), hr3 .x23 (by decide), hr2 .x23 (by decide), hq1]
      have h5_mem : s5.mem = s.mem := by rw [hm5, hm4, hm3, hm2, hm1]
      have hpre_run : GuardedRuns regions image s s5 17 20 :=
        (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
      have h176_lt : base + 176 < 2 ^ 40 := hslice.idx_lt (by rw [klein1DCode_length]; decide)
      have hcode176 : (image.code[base + 176]?).bind decodeInstruction = some (.base .ECALL) :=
        decoded_k1d_at (slice_k1d_bernK hslice) (k := 17) (by decide)
      have hcont : ∀ u2 : BitVec 64,
          let s6 := (s5.setReg .x10 u2).setPC (pcAt (base + 177))
          ∃ comp : ProbComp (State × Nat × Nat),
            RandCps image (some regions) s6 comp (28 * (q - 2) + 12) (28 * (q - 2) + 12) ∧
            (∀ res ∈ support comp,
              res.1.mem = s.mem ∧
              (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
              res.1.getReg .x12 = pFrac ∧ res.1.getReg .x17 = s.getReg .x17 ∧
              (res.1.pc = pcAt (base + K1D_VNLOOP_IDX) ∨
               res.1.pc = pcAt (base + K1D_VNDONE_IDX) ∨
               res.1.pc = pcAt (base + K1D_ABORT_IDX)) ∧
              (res.1.pc = pcAt (base + K1D_VNLOOP_IDX) → res.1.getReg .x15 = BitVec.ofNat 64 (k + 1)) ∧
              (res.1.pc = pcAt (base + K1D_VNDONE_IDX) → res.1.getReg .x15 = BitVec.ofNat 64 k) ∧
              let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
              q' ≤ q - 2 ∧ res.2.1 ≤ res.2.2 ∧
              (res.1.pc = pcAt (base + K1D_ABORT_IDX) → res.2.2 ≤ 28 * (q - 2 - q') + 10) ∧
              (res.1.pc ≠ pcAt (base + K1D_ABORT_IDX) → res.2.2 ≤ 28 * (q - 2 - q') + 8)) ∧
            ProbEq ((fun r : State × Nat × Nat => bernKExtract base r.1) <$> comp)
              (if kleinBernKLim k ≤ u2.toNat then klein1DBernK k (q - 2)
               else if u2.toNat % k = 0 then pure (some true, q - 2)
               else pure (some false, q - 2)) := by
        intro u2
        set s6 := (s5.setReg .x10 u2).setPC (pcAt (base + 177))
        have h6_pc : s6.pc = pcAt (base + 177) := rfl
        have h6_10 : s6.getReg .x10 = u2 := by rw [getReg_setPC, getReg_setReg_eq_ne (by decide)]
        have h6_7_nat : (s6.getReg .x7).toNat = kleinBernKLim k := by
          rw [getReg_setPC, getReg_setReg_other (by decide), h5_7_nat]
        have h6_oth : ∀ r, QcntSubPreserved r → r ≠ .x10 → s6.getReg r = s.getReg r :=
          fun r hp h10 => by rw [getReg_setPC, getReg_setReg_other h10]; exact h5_oth r hp
        have h6_q : qcnt256Val (s6.getReg .x20) (s6.getReg .x21) (s6.getReg .x22) (s6.getReg .x23) = q - 2 := by
          rw [getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide),
              getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide), h5_q]
        have h6_12 : s6.getReg .x12 = pFrac := (h6_oth .x12 (by decide) (by decide)).trans hx12
        have h6_15 : s6.getReg .x15 = BitVec.ofNat 64 k := (h6_oth .x15 (by decide) (by decide)).trans hx15
        have h6_mem : s6.mem = s.mem := by dsimp only [s6]; rw [mem_setPC, mem_setReg, h5_mem]
        by_cases hretry : kleinBernKLim k ≤ u2.toNat
        · obtain ⟨s7, r7, hpc7, hm7, hr7⟩ :=
            step_bgeu_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernK hslice) (k := 18) (by decide) h6_pc) h6_pc
              (by rw [h6_10, h6_7_nat]; exact hretry) (pcAt_add_signExtend13_rel (by decide) (by decide))
          obtain ⟨comp_r, hrc_r, hsupp_r, hpeq_r⟩ :=
            ih (q - 2) (by omega) k s7 pFrac hk3 hk64 hpc7
              ((hr7 .x12).trans h6_12) ((hr7 .x15).trans h6_15)
              (by rw [hr7 .x20, hr7 .x21, hr7 .x22, hr7 .x23, h6_q])
          obtain ⟨comp, hrc, hsupp, hmap⟩ := randCps_pre_exact r7 hrc_r
          refine ⟨comp, hrc.mono (by omega) (by omega), ?_, ?_⟩
          · intro res hres
            obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsupp res hres
            obtain ⟨hm', hpr', h12', h17', hpc', h15a, h15b, hq', hle', hab', hna'⟩ := hsupp_r r1' hr1'
            refine ⟨by rw [hr1_eq, hm', hm7, h6_mem],
              fun r hp => by
                rw [hr1_eq, hpr' r hp, hr7 r]
                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact h6_oth _ (by decide) (by decide),
              by rw [hr1_eq, h12'],
              by rw [hr1_eq, h17', hr7 .x17, h6_oth .x17 (by decide) (by decide)],
              by rw [hr1_eq]; exact hpc', by rw [hr1_eq]; exact h15a, by rw [hr1_eq]; exact h15b,
              by rw [hr1_eq]; exact hq', by omega,
              fun hab => by have := hab' (hr1_eq ▸ hab); rw [hr1_eq, hcy_eq]; omega,
              fun hna => by have := hna' (hr1_eq ▸ hna); rw [hr1_eq, hcy_eq]; omega⟩
          · rw [if_pos hretry, hmap]; exact hpeq_r
        · obtain ⟨s7, r7, hpc7, hm7, hr7⟩ :=
            step_bgeu_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernK hslice) (k := 18) (by decide) h6_pc) h6_pc
              (by rw [h6_10, h6_7_nat]; omega)
          have hpc7' : s7.pc = pcAt (base + 178) := by rw [hpc7]; try congr 1
          obtain ⟨s8, r8, hpc8, hm8, hv8, hr8⟩ :=
            step_remu_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernK hslice) (k := 19) (by decide) hpc7') hpc7' (by decide)
          have hpc8' : s8.pc = pcAt (base + 179) := by rw [hpc8]; try congr 1
          have h8_6_nat : (s8.getReg .x6).toNat = u2.toNat % k := by
            rw [hv8, hr7 .x10, hr7 .x15, h6_10, h6_15, rv64_remu_eq hk_ne0, bv64_toNat_eq (by omega)]
          have h8_q : qcnt256Val (s8.getReg .x20) (s8.getReg .x21) (s8.getReg .x22) (s8.getReg .x23) = q - 2 := by
            rw [hr8 .x20 (by decide), hr7 .x20, hr8 .x21 (by decide), hr7 .x21,
                hr8 .x22 (by decide), hr7 .x22, hr8 .x23 (by decide), hr7 .x23, h6_q]
          by_cases hrem0 : u2.toNat % k = 0
          · have hx6_0 : s8.getReg .x6 = s8.getReg .x0 := by
              rw [getReg_x0]; apply BitVec.eq_of_toNat_eq; rw [h8_6_nat, hrem0]; rfl
            obtain ⟨s9, r9, hpc9, hm9, hr9⟩ :=
              step_bne_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernK hslice) (k := 20) (by decide) hpc8') hpc8' hx6_0
            have hpc9' : s9.pc = pcAt (base + 180) := by rw [hpc9]; try congr 1
            obtain ⟨s10, r10, hpc10, hm10, hv10, hr10⟩ :=
              step_addi_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernK hslice) (k := 21) (by decide) hpc9') hpc9' (by decide)
            have hpc10' : s10.pc = pcAt (base + 181) := by rw [hpc10]; try congr 1
            obtain ⟨s11, r11, hpc11, hm11, hr11⟩ :=
              step_j_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernK hslice) (k := 22) (by decide) hpc10') hpc10'
                (pcAt_add_signExtend21_rel (by decide) (by decide))
            have h11_15 : s11.getReg .x15 = BitVec.ofNat 64 (k + 1) := by
              rw [hr11 .x15, hv10, hr9 .x15, hr8 .x15 (by decide), hr7 .x15, h6_15, sext12_one, bv64_add]
            have h11_q : qcnt256Val (s11.getReg .x20) (s11.getReg .x21) (s11.getReg .x22) (s11.getReg .x23) = q - 2 := by
              rw [hr11 .x20, hr10 .x20 (by decide), hr9 .x20, hr11 .x21, hr10 .x21 (by decide), hr9 .x21,
                  hr11 .x22, hr10 .x22 (by decide), hr9 .x22, hr11 .x23, hr10 .x23 (by decide), hr9 .x23, h8_q]
            have hrun : GuardedRuns regions image s6 s11 5 8 :=
              (((r7.thenDo r8).thenDo r9).thenDo r10).thenDo r11
            have hne_dn := pcAt_k1d_ne hslice (a := K1D_VNLOOP_IDX) (b := K1D_VNDONE_IDX) (by decide) (by decide) (by decide)
            have hne_ab := pcAt_k1d_ne hslice (a := K1D_VNLOOP_IDX) (b := K1D_ABORT_IDX) (by decide) (by decide) (by decide)
            refine ⟨pure (s11, 5, 8), (RandCps.of_guardedRuns hrun).mono (by omega) (by omega), ?_, ?_⟩
            · intro res hres
              simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
              exact ⟨by rw [hm11, hm10, hm9, hm8, hm7, h6_mem],
                fun r hp => by
                  rw [hr11 r, hr10 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                      hr9 r, hr8 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hr7 r]
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    exact h6_oth _ (by decide) (by decide),
                by rw [hr11 .x12, hr10 .x12 (by decide), hr9 .x12, hr8 .x12 (by decide), hr7 .x12, h6_12],
                by rw [hr11 .x17, hr10 .x17 (by decide), hr9 .x17, hr8 .x17 (by decide), hr7 .x17, h6_oth .x17 (by decide) (by decide)],
                Or.inl hpc11, fun _ => h11_15, fun h => absurd (hpc11.symm.trans h) hne_dn,
                by rw [h11_q], by dsimp only; decide, fun h => absurd (hpc11.symm.trans h) hne_ab, fun _ => by dsimp only; omega⟩
            · apply ProbEq.of_eq
              simp only [if_neg hretry, if_pos hrem0, map_pure, bernKExtract, hpc11, h11_q, ↓reduceIte]
          · have hx6_ne : s8.getReg .x6 ≠ s8.getReg .x0 := by
              rw [getReg_x0]; intro h; have := congrArg BitVec.toNat h
              rw [h8_6_nat, show (0#64).toNat = 0 from rfl] at this; exact hrem0 this
            obtain ⟨s9, r9, hpc9, hm9, hr9⟩ :=
              step_bne_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_bernK hslice) (k := 20) (by decide) hpc8') hpc8'
                hx6_ne (pcAt_add_signExtend13_rel (by decide) (by decide))
            have h9_15 : s9.getReg .x15 = BitVec.ofNat 64 k := by
              rw [hr9 .x15, hr8 .x15 (by decide), hr7 .x15, h6_15]
            have h9_q : qcnt256Val (s9.getReg .x20) (s9.getReg .x21) (s9.getReg .x22) (s9.getReg .x23) = q - 2 := by
              rw [hr9 .x20, hr9 .x21, hr9 .x22, hr9 .x23, h8_q]
            have hrun : GuardedRuns regions image s6 s9 3 6 := (r7.thenDo r8).thenDo r9
            have hne_lp := pcAt_k1d_ne hslice (a := K1D_VNDONE_IDX) (b := K1D_VNLOOP_IDX) (by decide) (by decide) (by decide)
            have hne_ab := pcAt_k1d_ne hslice (a := K1D_VNDONE_IDX) (b := K1D_ABORT_IDX) (by decide) (by decide) (by decide)
            refine ⟨pure (s9, 3, 6), (RandCps.of_guardedRuns hrun).mono (by omega) (by omega), ?_, ?_⟩
            · intro res hres
              simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
              exact ⟨by rw [hm9, hm8, hm7, h6_mem],
                fun r hp => by
                  rw [hr9 r, hr8 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hr7 r]
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    exact h6_oth _ (by decide) (by decide),
                by rw [hr9 .x12, hr8 .x12 (by decide), hr7 .x12, h6_12],
                by rw [hr9 .x17, hr8 .x17 (by decide), hr7 .x17, h6_oth .x17 (by decide) (by decide)],
                Or.inr (Or.inl hpc9), fun h => absurd (hpc9.symm.trans h) hne_lp, fun _ => h9_15,
                by rw [h9_q], by dsimp only; decide, fun h => absurd (hpc9.symm.trans h) hne_ab, fun _ => by dsimp only; omega⟩
            · apply ProbEq.of_eq
              simp only [if_neg hretry, if_neg hrem0, map_pure, bernKExtract, hpc9, h9_q, hne_lp, ↓reduceIte]
      choose compF hrcF hsuppF hpeqF using hcont
      have hrc_u2 := randCps_rand64_bind (regions := regions) h176_lt hpc5' hcode176 hx5_5 hrcF
      obtain ⟨compAll, hrcAll, hsuppAll, hmapAll⟩ := randCps_pre_exact hpre_run hrc_u2
      refine ⟨compAll, hrcAll.mono (by omega) (by omega), ?_, ?_⟩
      · intro res hres
        obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsuppAll res hres
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr1'
        rcases hr1' with ⟨u2, _, r2', hr2', rfl⟩
        dsimp only at hr1_eq hst_eq hcy_eq
        obtain ⟨hm', hpr', h12', h17', hpc', h15a, h15b, hq', hle', hab', hna'⟩ := hsuppF u2 r2' hr2'
        refine ⟨hr1_eq ▸ hm', fun r hp => hr1_eq ▸ hpr' r hp, hr1_eq ▸ h12', hr1_eq ▸ h17',
          hr1_eq ▸ hpc', hr1_eq ▸ h15a, hr1_eq ▸ h15b, by rw [hr1_eq]; omega, by omega,
          fun hab => by have := hab' (hr1_eq ▸ hab); rw [hr1_eq, hcy_eq]; omega,
          fun hna => by have := hna' (hr1_eq ▸ hna); rw [hr1_eq, hcy_eq]; exact ⟨by omega, by omega⟩⟩
      · rw [hmapAll]
        unfold klein1DBernK
        simp only [hq2, ↓reduceDIte, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        refine ProbEq.bind_congr_right ($ᵗ BitVec 64) _ _ fun u2 _ => ?_
        rw [show (compF u2 >>= fun x => pure (bernKExtract base x.1)) =
            (fun r : State × Nat × Nat => bernKExtract base r.1) <$> compF u2
            from by rw [map_eq_bind_pure_comp]; rfl]
        exact hpeqF u2

-- =====================================================================
-- Section 3: Von Neumann Loop (`klein1DVN_randCps`, `130..183`)
-- =====================================================================

/-- Extract `(Option Bool, q')` for Von Neumann loop (`184` true, `0` false, `191` abort). -/
def vnExtract (base : Nat) (s : State) : Option Bool × Nat :=
  let q' := qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23)
  (if s.pc = pcAt (base + K1D_VNACCEPT_IDX) then some true
   else if s.pc = pcAt (base + K1D_OUTER_IDX) then some false
   else none, q')

/-- Deterministic parity dispatch at `vn_done` (`182..183`, 2 steps, 2 cycles). -/
private theorem vnDone_parity_spec {regions : MemoryRegions} {image : Image} {base k : Nat} {s : State}
    (hslice : SliceAt image base klein1DCode)
    (hpc : s.pc = pcAt (base + K1D_VNDONE_IDX))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 k) (hk : k ≤ 64) :
    ∃ s' : State, GuardedRuns regions image s s' 2 2 ∧ s'.mem = s.mem ∧
      (∀ r, r ≠ .x6 → s'.getReg r = s.getReg r) ∧
      (if k % 2 = 1 then s'.pc = pcAt (base + K1D_VNACCEPT_IDX)
       else s'.pc = pcAt (base + K1D_OUTER_IDX)) := by
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_andi_ex (regions := regions) (fetch_k1d_at (slice_k1d_done hslice) (k := 0) (by decide) hpc) hpc (by decide)
  have hpc1' : s1.pc = pcAt (base + 183) := by rw [hpc1]; try congr 1
  have h1_6 : s1.getReg .x6 = BitVec.ofNat 64 (k % 2) := by
    rw [hv1, hx15, sext12_one]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv64_toNat_eq (by omega), show (1#64).toNat = 1 from rfl,
        Nat.and_one_is_mod, bv64_toNat_eq (by omega)]
  by_cases hodd : k % 2 = 1
  · have hne0 : s1.getReg .x6 ≠ s1.getReg .x0 := by rw [h1_6, hodd, getReg_x0]; decide
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_done hslice) (k := 1) (by decide) hpc1') hpc1' hne0
    exact ⟨s2, r1.thenDo r2, hm2.trans hm1, fun r h6 => (hr2 r).trans (hr1 r h6),
      by rw [if_pos hodd, hpc2]; congr 1⟩
  · have h0 : k % 2 = 0 := by omega
    have heq0 : s1.getReg .x6 = s1.getReg .x0 := by rw [h1_6, h0, getReg_x0]
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_done hslice) (k := 1) (by decide) hpc1') hpc1'
        heq0 (pcAt_add_signExtend13_rel (by decide) (by decide))
    exact ⟨s2, r1.thenDo r2, hm2.trans hm1, fun r h6 => (hr2 r).trans (hr1 r h6),
      by rw [if_neg hodd]; exact hpc2⟩

/-- Exact `RandCps` spec of `klein1DVNCode` + `vn_done` (`130..183`), by strong induction on `q`.
On `some true` (`pc = 184`), leaves `7` cycles of slack (`cy + 7 ≤ 28 * (q - q')`) for `vnAccept_spec`! -/
theorem klein1DVN_randCps {regions : MemoryRegions} {image : Image} {base : Nat}
    (hslice : SliceAt image base klein1DCode) :
    ∀ (q : Nat) (k : Nat) (s : State) (pFrac : BitVec 64),
      1 ≤ k → k ≤ 64 →
      s.pc = pcAt (base + K1D_VNLOOP_IDX) →
      s.getReg .x12 = pFrac →
      s.getReg .x15 = BitVec.ofNat 64 k →
      qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23) = q →
      ∃ comp : ProbComp (State × Nat × Nat),
        RandCps image (some regions) s comp (28 * q + 10) (28 * q + 10) ∧
        (∀ res ∈ support comp,
          res.1.mem = s.mem ∧
          (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
          res.1.getReg .x17 = s.getReg .x17 ∧
          (res.1.pc = pcAt (base + K1D_VNACCEPT_IDX) ∨
           res.1.pc = pcAt (base + K1D_OUTER_IDX) ∨
           res.1.pc = pcAt (base + K1D_ABORT_IDX)) ∧
          let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
          q' ≤ q ∧ res.2.1 ≤ res.2.2 ∧
          (res.1.pc = pcAt (base + K1D_ABORT_IDX) → res.2.2 ≤ 28 * (q - q') + 9) ∧
          (res.1.pc = pcAt (base + K1D_OUTER_IDX) → q' + 1 ≤ q ∧ res.2.2 ≤ 28 * (q - q')) ∧
          (res.1.pc = pcAt (base + K1D_VNACCEPT_IDX) → q' + 1 ≤ q ∧ res.2.2 + 7 ≤ 28 * (q - q'))) ∧
        ProbEq ((fun r : State × Nat × Nat => vnExtract base r.1) <$> comp) (klein1DVN pFrac.toNat k q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro k s pFrac hk1 hk64 hpc hx12 hx15 hq_eq
    have hqsub := qcntSub_spec (regions := regions) (delta := 1) (abortRel := K1D_ABORT_IDX - K1D_VNLOOP_IDX)
      (by decide) (by decide) (by decide) (slice_k1d_qsub1_vn hslice) hpc
    dsimp only at hqsub
    rw [hq_eq] at hqsub
    have hne_ab_acc := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_VNACCEPT_IDX) (by decide) (by decide) (by decide)
    have hne_ab_out := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_OUTER_IDX) (by decide) (by decide) (by decide)
    have hne_out_acc := pcAt_k1d_ne hslice (a := K1D_OUTER_IDX) (b := K1D_VNACCEPT_IDX) (by decide) (by decide) (by decide)
    by_cases hq1 : q < 1
    · have hnot : ¬(1 ≤ q) := by omega
      simp only [hnot, ↓reduceIte] at hqsub
      obtain ⟨sa, ra, hpca, hma, hra⟩ := hqsub
      have hpc_ab : sa.pc = pcAt (base + K1D_ABORT_IDX) := by
        unfold K1D_ABORT_IDX; rw [hpca]; unfold K1D_VNLOOP_IDX; congr 1
      have hqa : qcnt256Val (sa.getReg .x20) (sa.getReg .x21) (sa.getReg .x22) (sa.getReg .x23) = q := by
        rw [hra .x20 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x22 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra .x23 (by decide) (by decide) (by decide) (by decide) (by decide), hq_eq]
      refine ⟨pure (sa, 9, 9), (RandCps.of_guardedRuns ra).mono (by omega) (by omega), ?_, ?_⟩
      · intro res hres
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
        exact ⟨hma, fun r hp => by
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact hra _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hra .x17 (by decide) (by decide) (by decide) (by decide) (by decide),
          Or.inr (Or.inr hpc_ab), by rw [hqa], le_rfl,
          fun _ => by dsimp only; rw [hqa]; omega,
          fun h => absurd (hpc_ab.symm.trans h) hne_ab_out,
          fun h => absurd (hpc_ab.symm.trans h) hne_ab_acc⟩
      · apply ProbEq.of_eq
        unfold klein1DVN
        simp only [hq1, ↓reduceDIte, map_pure, vnExtract, hpc_ab, hqa, hne_ab_acc, hne_ab_out, ↓reduceIte]
    · have hge1 : 1 ≤ q := by omega
      simp only [hge1, ↓reduceIte] at hqsub
      obtain ⟨s1, r1, hpc1, hm1, hq1_val, hr1⟩ := hqsub
      have hpc1' : s1.pc = pcAt (base + 143) := by rw [hpc1]; try congr 1
      obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
        step_li12_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 14) (by decide) hpc1') hpc1' (by decide)
      have hpc2' : s2.pc = pcAt (base + 144) := by rw [hpc2]; try congr 1
      have hx5_2 : s2.getReg .x5 = 2#64 := by rw [hv2]; rfl
      have h144_lt : base + 144 < 2 ^ 40 := hslice.idx_lt (by rw [klein1DCode_length]; decide)
      have hcode144 : (image.code[base + 144]?).bind decodeInstruction = some (.base .ECALL) :=
        decoded_k1d_at (slice_k1d_vn hslice) (k := 15) (by decide)
      have hcont : ∀ u1 : BitVec 64,
          let s3 := (s2.setReg .x10 u1).setPC (pcAt (base + 145))
          ∃ comp : ProbComp (State × Nat × Nat),
            RandCps image (some regions) s3 comp (28 * (q - 1) + 20) (28 * (q - 1) + 20) ∧
            (∀ res ∈ support comp,
              res.1.mem = s.mem ∧
              (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
              res.1.getReg .x17 = s.getReg .x17 ∧
              (res.1.pc = pcAt (base + K1D_VNACCEPT_IDX) ∨
               res.1.pc = pcAt (base + K1D_OUTER_IDX) ∨
               res.1.pc = pcAt (base + K1D_ABORT_IDX)) ∧
              let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
              q' ≤ q - 1 ∧ res.2.1 ≤ res.2.2 ∧
              (res.1.pc = pcAt (base + K1D_ABORT_IDX) → res.2.2 ≤ 28 * (q - 1 - q') + 22) ∧
              (res.1.pc = pcAt (base + K1D_OUTER_IDX) → res.2.2 ≤ 28 * (q - 1 - q') + 13) ∧
              (res.1.pc = pcAt (base + K1D_VNACCEPT_IDX) → res.2.2 + 7 ≤ 28 * (q - 1 - q') + 13)) ∧
            ProbEq ((fun r : State × Nat × Nat => vnExtract base r.1) <$> comp)
              (if pFrac.toNat ≤ u1.toNat then pure (some (decide (k % 2 = 1)), q - 1)
               else if k = 1 then klein1DVN pFrac.toNat 2 (q - 1)
               else if k = 2 then do
                 let u2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                 if u2.toNat % 2 = 1 then pure (some false, q - 1)
                 else klein1DVN pFrac.toNat 3 (q - 1)
               else if 64 ≤ k then pure (some false, q - 1)
               else do
                 let res ← klein1DBernK k (q - 1)
                 match res.1 with
                 | none => pure (none, res.2)
                 | some false => pure (some (decide (k % 2 = 1)), res.2)
                 | some true => klein1DVN pFrac.toNat (k + 1) (min res.2 (q - 1))) := by
        intro u1
        set s3 := (s2.setReg .x10 u1).setPC (pcAt (base + 145))
        have h3_pc : s3.pc = pcAt (base + 145) := rfl
        have h3_10 : s3.getReg .x10 = u1 := by rw [getReg_setPC, getReg_setReg_eq_ne (by decide)]
        have h3_5 : s3.getReg .x5 = 2#64 := by rw [getReg_setPC, getReg_setReg_other (by decide), hx5_2]
        have h3_oth : ∀ r, QcntSubPreserved r → r ≠ .x10 → s3.getReg r = s.getReg r :=
          fun r hp h10 => by rw [getReg_setPC, getReg_setReg_other h10, hr2 r hp.1, hr1 r hp]
        have h3_q : qcnt256Val (s3.getReg .x20) (s3.getReg .x21) (s3.getReg .x22) (s3.getReg .x23) = q - 1 := by
          rw [getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide),
              getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide),
              hr2 .x20 (by decide), hr2 .x21 (by decide), hr2 .x22 (by decide), hr2 .x23 (by decide), hq1_val]
        have h3_12 : s3.getReg .x12 = pFrac := (h3_oth .x12 (by decide) (by decide)).trans hx12
        have h3_15 : s3.getReg .x15 = BitVec.ofNat 64 k := (h3_oth .x15 (by decide) (by decide)).trans hx15
        have h3_mem : s3.mem = s.mem := by dsimp only [s3]; rw [mem_setPC, mem_setReg, hm2, hm1]
        by_cases hu1 : pFrac.toNat ≤ u1.toNat
        · -- u1 >= p_frac: BGEU taken to 182 (1 cyc) + vnDone_parity (2 cyc) = 3 cyc!
          obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
            step_bgeu_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 16) (by decide) h3_pc) h3_pc
              (by rw [h3_10, h3_12]; exact hu1) (pcAt_add_signExtend13_rel (by decide) (by decide))
          obtain ⟨s5, r5, hm5, hr5, hpc5⟩ :=
            vnDone_parity_spec (regions := regions) hslice hpc4 ((hr4 .x15).trans h3_15) hk64
          have h5_q : qcnt256Val (s5.getReg .x20) (s5.getReg .x21) (s5.getReg .x22) (s5.getReg .x23) = q - 1 := by
            rw [hr5 .x20 (by decide), hr4 .x20, hr5 .x21 (by decide), hr4 .x21,
                hr5 .x22 (by decide), hr4 .x22, hr5 .x23 (by decide), hr4 .x23, h3_q]
          refine ⟨pure (s5, 3, 3), (RandCps.of_guardedRuns (r4.thenDo r5)).mono (by omega) (by omega), ?_, ?_⟩
          · intro res hres
            simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
            refine ⟨by rw [hm5, hm4, h3_mem],
              fun r hp => by
                rw [hr5 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hr4 r]
                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact h3_oth _ (by decide) (by decide),
              by rw [hr5 .x17 (by decide), hr4 .x17, h3_oth .x17 (by decide) (by decide)],
              ?_, by rw [h5_q], le_rfl,
              fun _ => by dsimp only; omega, fun _ => by dsimp only; omega, fun _ => by dsimp only; omega⟩
            by_cases hodd : k % 2 = 1
            · rw [if_pos hodd] at hpc5; exact Or.inl hpc5
            · rw [if_neg hodd] at hpc5; exact Or.inr (Or.inl hpc5)
          · apply ProbEq.of_eq
            rw [if_pos hu1]
            by_cases hodd : k % 2 = 1
            · rw [if_pos hodd] at hpc5
              simp only [map_pure, vnExtract, hpc5, h5_q, hodd, decide_true, ↓reduceIte]
            · rw [if_neg hodd] at hpc5
              simp only [map_pure, vnExtract, hpc5, h5_q, hodd, decide_false, hne_out_acc, ↓reduceIte]
        · -- u1 < p_frac: BGEU not taken (1 cyc) + ADDI x6=1 (1 cyc)
          obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
            step_bgeu_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 16) (by decide) h3_pc) h3_pc
              (by rw [h3_10, h3_12]; omega)
          have hpc4' : s4.pc = pcAt (base + 146) := by rw [hpc4]; try congr 1
          obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
            step_li12_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 17) (by decide) hpc4') hpc4' (by decide)
          have hpc5' : s5.pc = pcAt (base + 147) := by rw [hpc5]; try congr 1
          have h5_6 : s5.getReg .x6 = 1#64 := by rw [hv5, sext12_one]
          have h5_15 : s5.getReg .x15 = BitVec.ofNat 64 k := by rw [hr5 .x15 (by decide), hr4 .x15, h3_15]
          have h5_q : qcnt256Val (s5.getReg .x20) (s5.getReg .x21) (s5.getReg .x22) (s5.getReg .x23) = q - 1 := by
            rw [hr5 .x20 (by decide), hr4 .x20, hr5 .x21 (by decide), hr4 .x21,
                hr5 .x22 (by decide), hr4 .x22, hr5 .x23 (by decide), hr4 .x23, h3_q]
          by_cases hk_eq1 : k = 1
          · -- k == 1: BNE nt (147), ADDI x15=2 (148), JAL 130 (149) -> 5 steps total!
            obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
              step_bne_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 18) (by decide) hpc5') hpc5'
                (by rw [h5_15, hk_eq1, h5_6])
            have hpc6' : s6.pc = pcAt (base + 148) := by rw [hpc6]; try congr 1
            obtain ⟨s7, r7, hpc7, hm7, hv7, hr7⟩ :=
              step_li12_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 19) (by decide) hpc6') hpc6' (by decide)
            have hpc7' : s7.pc = pcAt (base + 149) := by rw [hpc7]; try congr 1
            obtain ⟨s8, r8, hpc8, hm8, hr8⟩ :=
              step_j_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 20) (by decide) hpc7') hpc7'
                (pcAt_add_signExtend21_rel (by decide) (by decide))
            have h8_q : qcnt256Val (s8.getReg .x20) (s8.getReg .x21) (s8.getReg .x22) (s8.getReg .x23) = q - 1 := by
              rw [hr8 .x20, hr7 .x20 (by decide), hr6 .x20, hr8 .x21, hr7 .x21 (by decide), hr6 .x21,
                  hr8 .x22, hr7 .x22 (by decide), hr6 .x22, hr8 .x23, hr7 .x23 (by decide), hr6 .x23, h5_q]
            obtain ⟨comp_r, hrc_r, hsupp_r, hpeq_r⟩ :=
              ih (q - 1) (by omega) 2 s8 pFrac (by decide) (by decide) hpc8
                (by rw [hr8 .x12, hr7 .x12 (by decide), hr6 .x12, hr5 .x12 (by decide), hr4 .x12, h3_12])
                (by rw [hr8 .x15, hv7]; rfl) h8_q
            have hpre5 : GuardedRuns regions image s3 s8 5 5 :=
              (((r4.thenDo r5).thenDo r6).thenDo r7).thenDo r8
            obtain ⟨comp, hrc, hsupp, hmap⟩ := randCps_pre_exact hpre5 hrc_r
            refine ⟨comp, hrc.mono (by omega) (by omega), ?_, ?_⟩
            · intro res hres
              obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsupp res hres
              obtain ⟨hm', hpr', h17', hpc', hq', hle', hab', hout', hacc'⟩ := hsupp_r r1' hr1'
              refine ⟨by rw [hr1_eq, hm', hm8, hm7, hm6, hm5, hm4, h3_mem],
                fun r hp => by
                  rw [hr1_eq, hpr' r hp, hr8 r,
                      hr7 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                      hr6 r,
                      hr5 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                      hr4 r]
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    exact h3_oth _ (by decide) (by decide),
                by rw [hr1_eq, h17', hr8 .x17, hr7 .x17 (by decide), hr6 .x17, hr5 .x17 (by decide), hr4 .x17, h3_oth .x17 (by decide) (by decide)],
                by rw [hr1_eq]; exact hpc', by rw [hr1_eq]; exact hq', by omega,
                fun h => by have := hab' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; omega,
                fun h => by have := hout' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; omega,
                fun h => by have := hacc' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; omega⟩
            · rw [if_neg hu1, if_pos hk_eq1, hmap]; exact hpeq_r
          · -- k != 1: BNE taken (147 -> 150), ADDI x6=2 (150) (4 steps so far)
            have hne1 : s5.getReg .x15 ≠ s5.getReg .x6 := by
              rw [h5_15, h5_6]; intro h; have := congrArg BitVec.toNat h
              rw [bv64_toNat_eq (by omega), show (1#64).toNat = 1 from rfl] at this; exact hk_eq1 this
            obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
              step_bne_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 18) (by decide) hpc5') hpc5'
                hne1 (pcAt_add_signExtend13_rel (by decide) (by decide))
            obtain ⟨s7, r7, hpc7, hm7, hv7, hr7⟩ :=
              step_li12_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 21) (by decide) hpc6) hpc6 (by decide)
            have hpc7' : s7.pc = pcAt (base + 151) := by rw [hpc7]; try congr 1
            have h7_6 : s7.getReg .x6 = 2#64 := by rw [hv7]; rfl
            have h7_15 : s7.getReg .x15 = BitVec.ofNat 64 k := by rw [hr7 .x15 (by decide), hr6 .x15, h5_15]
            have h7_q : qcnt256Val (s7.getReg .x20) (s7.getReg .x21) (s7.getReg .x22) (s7.getReg .x23) = q - 1 := by
              rw [hr7 .x20 (by decide), hr6 .x20, hr7 .x21 (by decide), hr6 .x21,
                  hr7 .x22 (by decide), hr6 .x22, hr7 .x23 (by decide), hr6 .x23, h5_q]
            have h7_oth : ∀ r, QcntSubPreserved r → r ≠ .x10 → s7.getReg r = s.getReg r :=
              fun r hp h10 => (hr7 r hp.2.1).trans ((hr6 r).trans ((hr5 r hp.2.1).trans ((hr4 r).trans (h3_oth r hp h10))))
            have hrun4 : GuardedRuns regions image s3 s7 4 4 := ((r4.thenDo r5).thenDo r6).thenDo r7
            have hmem7 : s7.mem = s.mem := by rw [hm7, hm6, hm5, hm4, h3_mem]
            by_cases hk_eq2 : k = 2
            · -- k == 2: BNE nt (151 -> 152), ECALL u2 (152), ANDI 1 (153), BNE 0 / ADDI 3 + JAL 130
              obtain ⟨s8, r8, hpc8, hm8, hr8⟩ :=
                step_bne_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 22) (by decide) hpc7') hpc7'
                  (by rw [h7_15, hk_eq2, h7_6])
              have hpc8' : s8.pc = pcAt (base + 152) := by rw [hpc8]; try congr 1
              have hx5_8 : s8.getReg .x5 = 2#64 := by
                rw [hr8 .x5, hr7 .x5 (by decide), hr6 .x5, hr5 .x5 (by decide), hr4 .x5, h3_5]
              have h152_lt : base + 152 < 2 ^ 40 := hslice.idx_lt (by rw [klein1DCode_length]; decide)
              have hcode152 : (image.code[base + 152]?).bind decodeInstruction = some (.base .ECALL) :=
                decoded_k1d_at (slice_k1d_vn hslice) (k := 23) (by decide)
              have hcont2 : ∀ u2 : BitVec 64,
                  let s9 := (s8.setReg .x10 u2).setPC (pcAt (base + 153))
                  ∃ comp2 : ProbComp (State × Nat × Nat),
                    RandCps image (some regions) s9 comp2 (28 * (q - 1) + 14) (28 * (q - 1) + 14) ∧
                    (∀ res ∈ support comp2,
                      res.1.mem = s.mem ∧
                      (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
                      res.1.getReg .x17 = s.getReg .x17 ∧
                      (res.1.pc = pcAt (base + K1D_VNACCEPT_IDX) ∨
                       res.1.pc = pcAt (base + K1D_OUTER_IDX) ∨
                       res.1.pc = pcAt (base + K1D_ABORT_IDX)) ∧
                      let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
                      q' ≤ q - 1 ∧ res.2.1 ≤ res.2.2 ∧
                      (res.1.pc = pcAt (base + K1D_ABORT_IDX) → res.2.2 ≤ 28 * (q - 1 - q') + 13) ∧
                      (res.1.pc = pcAt (base + K1D_OUTER_IDX) → res.2.2 ≤ 28 * (q - 1 - q') + 4) ∧
                      (res.1.pc = pcAt (base + K1D_VNACCEPT_IDX) → res.2.2 + 7 ≤ 28 * (q - 1 - q') + 4)) ∧
                    ProbEq ((fun r : State × Nat × Nat => vnExtract base r.1) <$> comp2)
                      (if u2.toNat % 2 = 1 then pure (some false, q - 1) else klein1DVN pFrac.toNat 3 (q - 1)) := by
                intro u2
                set s9 := (s8.setReg .x10 u2).setPC (pcAt (base + 153))
                have h9_pc : s9.pc = pcAt (base + 153) := rfl
                have h9_10 : s9.getReg .x10 = u2 := by rw [getReg_setPC, getReg_setReg_eq_ne (by decide)]
                have h9_oth : ∀ r, QcntSubPreserved r → r ≠ .x10 → s9.getReg r = s.getReg r :=
                  fun r hp h10 => by rw [getReg_setPC, getReg_setReg_other h10, hr8 r]; exact h7_oth r hp h10
                have h9_q : qcnt256Val (s9.getReg .x20) (s9.getReg .x21) (s9.getReg .x22) (s9.getReg .x23) = q - 1 := by
                  rw [getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide),
                      getReg_setPC, getReg_setReg_other (by decide), getReg_setPC, getReg_setReg_other (by decide),
                      hr8 .x20, hr8 .x21, hr8 .x22, hr8 .x23, h7_q]
                have h9_mem : s9.mem = s.mem := by dsimp only [s9]; rw [mem_setPC, mem_setReg, hm8, hmem7]
                obtain ⟨s10, r10, hpc10, hm10, hv10, hr10⟩ :=
                  step_andi_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 24) (by decide) h9_pc) h9_pc (by decide)
                have hpc10' : s10.pc = pcAt (base + 154) := by rw [hpc10]; try congr 1
                have h10_6 : s10.getReg .x6 = BitVec.ofNat 64 (u2.toNat % 2) := by
                  rw [hv10, h9_10, sext12_one]; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, bv64_toNat_eq (by omega)]
                by_cases hodd2 : u2.toNat % 2 = 1
                · have hne0 : s10.getReg .x6 ≠ s10.getReg .x0 := by rw [h10_6, hodd2, getReg_x0]; decide
                  obtain ⟨s11, r11, hpc11, hm11, hr11⟩ :=
                    step_bne_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 25) (by decide) hpc10') hpc10'
                      hne0 (pcAt_add_signExtend13_rel (by decide) (by decide))
                  have h11_q : qcnt256Val (s11.getReg .x20) (s11.getReg .x21) (s11.getReg .x22) (s11.getReg .x23) = q - 1 := by
                    rw [hr11 .x20, hr10 .x20 (by decide), hr11 .x21, hr10 .x21 (by decide),
                        hr11 .x22, hr10 .x22 (by decide), hr11 .x23, hr10 .x23 (by decide), h9_q]
                  refine ⟨pure (s11, 2, 2), (RandCps.of_guardedRuns (r10.thenDo r11)).mono (by omega) (by omega), ?_, ?_⟩
                  · intro res hres
                    simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
                    exact ⟨by rw [hm11, hm10, h9_mem],
                      fun r hp => by
                        rw [hr11 r, hr10 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
                        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                          exact h9_oth _ (by decide) (by decide),
                      by rw [hr11 .x17, hr10 .x17 (by decide), h9_oth .x17 (by decide) (by decide)],
                      Or.inr (Or.inl hpc11), by rw [h11_q], le_rfl,
                      fun _ => by dsimp only; omega, fun _ => by dsimp only; omega,
                      fun h => absurd (hpc11.symm.trans h) hne_out_acc⟩
                  · apply ProbEq.of_eq
                    simp only [if_pos hodd2, map_pure, vnExtract, hpc11, h11_q, hne_out_acc, ↓reduceIte]
                · have h0 : u2.toNat % 2 = 0 := by omega
                  have heq0 : s10.getReg .x6 = s10.getReg .x0 := by rw [h10_6, h0, getReg_x0]
                  obtain ⟨s11, r11, hpc11, hm11, hr11⟩ :=
                    step_bne_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 25) (by decide) hpc10') hpc10' heq0
                  have hpc11' : s11.pc = pcAt (base + 155) := by rw [hpc11]; try congr 1
                  obtain ⟨s12, r12, hpc12, hm12, hv12, hr12⟩ :=
                    step_li12_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 26) (by decide) hpc11') hpc11' (by decide)
                  have hpc12' : s12.pc = pcAt (base + 156) := by rw [hpc12]; try congr 1
                  obtain ⟨s13, r13, hpc13, hm13, hr13⟩ :=
                    step_j_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 27) (by decide) hpc12') hpc12'
                      (pcAt_add_signExtend21_rel (by decide) (by decide))
                  have h13_q : qcnt256Val (s13.getReg .x20) (s13.getReg .x21) (s13.getReg .x22) (s13.getReg .x23) = q - 1 := by
                    rw [hr13 .x20, hr12 .x20 (by decide), hr11 .x20, hr10 .x20 (by decide),
                        hr13 .x21, hr12 .x21 (by decide), hr11 .x21, hr10 .x21 (by decide),
                        hr13 .x22, hr12 .x22 (by decide), hr11 .x22, hr10 .x22 (by decide),
                        hr13 .x23, hr12 .x23 (by decide), hr11 .x23, hr10 .x23 (by decide), h9_q]
                  obtain ⟨comp_r, hrc_r, hsupp_r, hpeq_r⟩ :=
                    ih (q - 1) (by omega) 3 s13 pFrac (by decide) (by decide) hpc13
                      (by rw [hr13 .x12, hr12 .x12 (by decide), hr11 .x12, hr10 .x12 (by decide), h9_oth .x12 (by decide) (by decide), hx12])
                      (by rw [hr13 .x15, hv12]; rfl) h13_q
                  obtain ⟨comp2, hrc2, hsupp2, hmap2⟩ :=
                    randCps_pre_exact (((r10.thenDo r11).thenDo r12).thenDo r13) hrc_r
                  refine ⟨comp2, hrc2.mono (by omega) (by omega), ?_, ?_⟩
                  · intro res hres
                    obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsupp2 res hres
                    obtain ⟨hm', hpr', h17', hpc', hq', hle', hab', hout', hacc'⟩ := hsupp_r r1' hr1'
                    refine ⟨by rw [hr1_eq, hm', hm13, hm12, hm11, hm10, h9_mem],
                      fun r hp => by
                        rw [hr1_eq, hpr' r hp, hr13 r,
                            hr12 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                            hr11 r,
                            hr10 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
                        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                          exact h9_oth _ (by decide) (by decide),
                      by rw [hr1_eq, h17', hr13 .x17, hr12 .x17 (by decide), hr11 .x17, hr10 .x17 (by decide), h9_oth .x17 (by decide) (by decide)],
                      by rw [hr1_eq]; exact hpc', by rw [hr1_eq]; exact hq', by omega,
                      fun h => by have := hab' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; omega,
                      fun h => by have := hout' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; omega,
                      fun h => by have := hacc' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; omega⟩
                  · rw [if_neg hodd2, hmap2]; exact hpeq_r
              choose comp2F hrc2F hsupp2F hpeq2F using hcont2
              have hrc_u2 := randCps_rand64_bind (regions := regions) h152_lt hpc8' hcode152 hx5_8 hrc2F
              obtain ⟨comp, hrc, hsupp, hmap⟩ := randCps_pre_exact (hrun4.thenDo r8) hrc_u2
              refine ⟨comp, hrc.mono (by omega) (by omega), ?_, ?_⟩
              · intro res hres
                obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsupp res hres
                simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr1'
                rcases hr1' with ⟨u2, _, r2', hr2', rfl⟩
                dsimp only at hr1_eq hst_eq hcy_eq
                obtain ⟨hm', hpr', h17', hpc', hq', hle', hab', hout', hacc'⟩ := hsupp2F u2 r2' hr2'
                exact ⟨hr1_eq ▸ hm', fun r hp => hr1_eq ▸ hpr' r hp, hr1_eq ▸ h17', hr1_eq ▸ hpc',
                  hr1_eq ▸ hq', by omega,
                  fun h => by have := hab' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; omega,
                  fun h => by have := hout' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; omega,
                  fun h => by have := hacc' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; omega⟩
              · rw [if_neg hu1, if_neg hk_eq1, if_pos hk_eq2, hmap]
                simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
                refine ProbEq.bind_congr_right ($ᵗ BitVec 64) _ _ fun u2 _ => ?_
                rw [show (comp2F u2 >>= fun x => pure (vnExtract base x.1)) =
                    (fun r : State × Nat × Nat => vnExtract base r.1) <$> comp2F u2
                    from by rw [map_eq_bind_pure_comp]; rfl]
                exact hpeq2F u2
            · -- k >= 3: BNE taken (151 -> 157), SLTIU 64 (157), BEQ (158)
              have hne2 : s7.getReg .x15 ≠ s7.getReg .x6 := by
                rw [h7_15, h7_6]; intro h; have := congrArg BitVec.toNat h
                rw [bv64_toNat_eq (by omega), show (2#64).toNat = 2 from rfl] at this; exact hk_eq2 this
              obtain ⟨s8, r8, hpc8, hm8, hr8⟩ :=
                step_bne_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 22) (by decide) hpc7') hpc7'
                  hne2 (pcAt_add_signExtend13_rel (by decide) (by decide))
              obtain ⟨s9, r9, hpc9, hm9, hv9, hr9⟩ :=
                step_sltiu_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 28) (by decide) hpc8) hpc8 (by decide)
              have hpc9' : s9.pc = pcAt (base + 158) := by rw [hpc9]; try congr 1
              have h9_6 : s9.getReg .x6 = if k < 64 then 1#64 else 0#64 := by
                have hk_nat : (BitVec.ofNat 64 k).toNat = k := bv64_toNat_eq (by omega)
                rw [hv9, hr8 .x15, h7_15, show signExtend12 (64 : BitVec 12) = 64#64 from rfl]
                simp only [BitVec.ult_iff_toNat_lt, hk_nat, show (64#64).toNat = 64 from rfl]
              have h9_q : qcnt256Val (s9.getReg .x20) (s9.getReg .x21) (s9.getReg .x22) (s9.getReg .x23) = q - 1 := by
                rw [hr9 .x20 (by decide), hr8 .x20, hr9 .x21 (by decide), hr8 .x21,
                    hr9 .x22 (by decide), hr8 .x22, hr9 .x23 (by decide), hr8 .x23, h7_q]
              by_cases hk_ge64 : 64 ≤ k
              · have hx6_0 : s9.getReg .x6 = s9.getReg .x0 := by rw [h9_6, if_neg (by omega), getReg_x0]
                obtain ⟨s10, r10, hpc10, hm10, hr10⟩ :=
                  step_beq_taken_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 29) (by decide) hpc9') hpc9'
                    hx6_0 (pcAt_add_signExtend13_rel (by decide) (by decide))
                have h10_q : qcnt256Val (s10.getReg .x20) (s10.getReg .x21) (s10.getReg .x22) (s10.getReg .x23) = q - 1 := by
                  rw [hr10 .x20, hr10 .x21, hr10 .x22, hr10 .x23, h9_q]
                refine ⟨pure (s10, 7, 7),
                  (RandCps.of_guardedRuns (((hrun4.thenDo r8).thenDo r9).thenDo r10)).mono (by omega) (by omega), ?_, ?_⟩
                · intro res hres
                  simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
                  exact ⟨by rw [hm10, hm9, hm8, hmem7],
                    fun r hp => by
                      rw [hr10 r, hr9 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hr8 r]
                      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                        exact h7_oth _ (by decide) (by decide),
                    by rw [hr10 .x17, hr9 .x17 (by decide), hr8 .x17, h7_oth .x17 (by decide) (by decide)],
                    Or.inr (Or.inl hpc10), by rw [h10_q], le_rfl,
                    fun _ => by dsimp only; omega, fun _ => by dsimp only; omega,
                    fun h => absurd (hpc10.symm.trans h) hne_out_acc⟩
                · apply ProbEq.of_eq
                  simp only [if_neg hu1, if_neg hk_eq1, if_neg hk_eq2, if_pos hk_ge64,
                    map_pure, vnExtract, hpc10, h10_q, hne_out_acc, ↓reduceIte]
              · -- 3 <= k < 64: BEQ nt (158 -> 159 = bern_k_loop), invoke klein1DBernK_randCps!
                have hx6_1 : s9.getReg .x6 ≠ s9.getReg .x0 := by rw [h9_6, if_pos (by omega), getReg_x0]; decide
                obtain ⟨s10, r10, hpc10, hm10, hr10⟩ :=
                  step_beq_nt_ex (regions := regions) (fetch_k1d_at (slice_k1d_vn hslice) (k := 29) (by decide) hpc9') hpc9' hx6_1
                have hpc10' : s10.pc = pcAt (base + K1D_BERNK_IDX) := by rw [hpc10]; try congr 1
                have h10_q : qcnt256Val (s10.getReg .x20) (s10.getReg .x21) (s10.getReg .x22) (s10.getReg .x23) = q - 1 := by
                  rw [hr10 .x20, hr10 .x21, hr10 .x22, hr10 .x23, h9_q]
                obtain ⟨compBK, hrcBK, hsuppBK, hpeqBK⟩ :=
                  klein1DBernK_randCps (regions := regions) hslice (q - 1) k s10 pFrac (by omega) (by omega) hpc10'
                    (by rw [hr10 .x12, hr9 .x12 (by decide), hr8 .x12, h7_oth .x12 (by decide) (by decide), hx12])
                    (by rw [hr10 .x15, hr9 .x15 (by decide), hr8 .x15, h7_15]) h10_q
                -- Continuation after BernK returns to 130 (true), 182 (false), or 191 (abort):
                let capBK : State → Nat := fun st =>
                  let q2 := qcnt256Val (st.getReg .x20) (st.getReg .x21) (st.getReg .x22) (st.getReg .x23)
                  if st.pc = pcAt (base + K1D_ABORT_IDX) then 0
                  else if st.pc = pcAt (base + K1D_VNDONE_IDX) then 2
                  else 28 * q2 + 10
                have hcontBK : ∀ rbk ∈ support compBK,
                    ∃ compC : ProbComp (State × Nat × Nat),
                      RandCps image (some regions) rbk.1 compC (capBK rbk.1) (capBK rbk.1) ∧
                      (∀ res ∈ support compC,
                        res.1.mem = s.mem ∧
                        (∀ r, Klein1DPreserved r → res.1.getReg r = s.getReg r) ∧
                        res.1.getReg .x17 = s.getReg .x17 ∧
                        (res.1.pc = pcAt (base + K1D_VNACCEPT_IDX) ∨
                         res.1.pc = pcAt (base + K1D_OUTER_IDX) ∨
                         res.1.pc = pcAt (base + K1D_ABORT_IDX)) ∧
                        let q2 := qcnt256Val (rbk.1.getReg .x20) (rbk.1.getReg .x21) (rbk.1.getReg .x22) (rbk.1.getReg .x23)
                        let q' := qcnt256Val (res.1.getReg .x20) (res.1.getReg .x21) (res.1.getReg .x22) (res.1.getReg .x23)
                        q' ≤ q2 ∧ res.2.1 ≤ res.2.2 ∧
                        (rbk.1.pc = pcAt (base + K1D_ABORT_IDX) →
                          res.1.pc = pcAt (base + K1D_ABORT_IDX) ∧ res.2.2 = 0) ∧
                        (res.1.pc = pcAt (base + K1D_ABORT_IDX) → res.2.2 ≤ 28 * (q2 - q') + 9) ∧
                        (res.1.pc = pcAt (base + K1D_OUTER_IDX) → res.2.2 ≤ 28 * (q2 - q') + 2) ∧
                        (res.1.pc = pcAt (base + K1D_VNACCEPT_IDX) → res.2.2 + 7 ≤ 28 * (q2 - q') + 9)) ∧
                      ProbEq ((fun r : State × Nat × Nat => vnExtract base r.1) <$> compC)
                        (match (bernKExtract base rbk.1).1 with
                         | none => pure (none, (bernKExtract base rbk.1).2)
                         | some false => pure (some (decide (k % 2 = 1)), (bernKExtract base rbk.1).2)
                         | some true => klein1DVN pFrac.toNat (k + 1) (min (bernKExtract base rbk.1).2 (q - 1))) := by
                  intro rbk hrbk
                  obtain ⟨hmbk, hprbk, h12bk, h17bk, hpcbk, h15a, h15b, hqbk, _, _, _⟩ := hsuppBK rbk hrbk
                  set q2 := qcnt256Val (rbk.1.getReg .x20) (rbk.1.getReg .x21) (rbk.1.getReg .x22) (rbk.1.getReg .x23)
                  have hmbk' : rbk.1.mem = s.mem := by rw [hmbk, hm10, hm9, hm8, hmem7]
                  have hprbk' : ∀ r, Klein1DPreserved r → rbk.1.getReg r = s.getReg r := fun r hp => by
                    rw [hprbk r hp, hr10 r,
                        hr9 r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hr8 r]
                    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      exact h7_oth _ (by decide) (by decide)
                  have h17bk' : rbk.1.getReg .x17 = s.getReg .x17 := by
                    rw [h17bk, hr10 .x17, hr9 .x17 (by decide), hr8 .x17, h7_oth .x17 (by decide) (by decide)]
                  rcases hpcbk with hlp | hdn | hab
                  · -- some true: pc = 130, x15 = k + 1 <= 64, recurse ih at q2 <= q - 1 < q!
                    have hne_lp_ab := pcAt_k1d_ne hslice (a := K1D_VNLOOP_IDX) (b := K1D_ABORT_IDX) (by decide) (by decide) (by decide)
                    have hne_lp_dn := pcAt_k1d_ne hslice (a := K1D_VNLOOP_IDX) (b := K1D_VNDONE_IDX) (by decide) (by decide) (by decide)
                    obtain ⟨comp_r, hrc_r, hsupp_r, hpeq_r⟩ :=
                      ih q2 (by omega) (k + 1) rbk.1 pFrac (by omega) (by omega) hlp h12bk (h15a hlp) rfl
                    have hcap_lp : capBK rbk.1 = 28 * q2 + 10 := by
                      dsimp only [capBK]; rw [hlp, if_neg hne_lp_ab, if_neg hne_lp_dn]
                    refine ⟨comp_r, hrc_r.mono (by rw [hcap_lp]) (by rw [hcap_lp]), ?_, ?_⟩
                    · intro res hres
                      obtain ⟨hm', hpr', h17', hpc', hq', hle', hab', hout', hacc'⟩ := hsupp_r res hres
                      exact ⟨hm'.trans hmbk', fun r hp => (hpr' r hp).trans (hprbk' r hp),
                        h17'.trans h17bk', hpc', hq', hle',
                        fun h => absurd (hlp.symm.trans h) hne_lp_ab, hab',
                        fun h => (hout' h).2.trans (by omega), fun h => by have := (hacc' h).2; omega⟩
                    · simp only [bernKExtract, hlp, ↓reduceIte]
                      change ProbEq _ (klein1DVN pFrac.toNat (k + 1) (min q2 (q - 1)))
                      rw [Nat.min_eq_left hqbk]
                      exact hpeq_r
                  · -- some false: pc = 182, run vnDone_parity (2 steps/cyc)!
                    have hne_dn_ab := pcAt_k1d_ne hslice (a := K1D_VNDONE_IDX) (b := K1D_ABORT_IDX) (by decide) (by decide) (by decide)
                    obtain ⟨sf, rf, hmf, hrf, hpcf⟩ := vnDone_parity_spec (regions := regions) hslice hdn (h15b hdn) hk64
                    have hqf : qcnt256Val (sf.getReg .x20) (sf.getReg .x21) (sf.getReg .x22) (sf.getReg .x23) = q2 := by
                      rw [hrf .x20 (by decide), hrf .x21 (by decide), hrf .x22 (by decide), hrf .x23 (by decide)]
                    have hne_dn_lp := pcAt_k1d_ne hslice (a := K1D_VNDONE_IDX) (b := K1D_VNLOOP_IDX) (by decide) (by decide) (by decide)
                    have hcap_dn : capBK rbk.1 = 2 := by
                      dsimp only [capBK]; rw [hdn, if_neg hne_dn_ab, if_pos rfl]
                    refine ⟨pure (sf, 2, 2), (RandCps.of_guardedRuns rf).mono (by rw [hcap_dn]) (by rw [hcap_dn]), ?_, ?_⟩
                    · intro res hres
                      simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
                      refine ⟨hmf.trans hmbk',
                        fun r hp => (hrf r (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hprbk' r hp),
                        (hrf .x17 (by decide)).trans h17bk', ?_, by rw [hqf], le_rfl,
                        fun h => absurd (hdn.symm.trans h) hne_dn_ab,
                        fun _ => by dsimp only; omega, fun _ => by dsimp only; omega, fun _ => by dsimp only; omega⟩
                      by_cases hodd : k % 2 = 1
                      · rw [if_pos hodd] at hpcf; exact Or.inl hpcf
                      · rw [if_neg hodd] at hpcf; exact Or.inr (Or.inl hpcf)
                    · apply ProbEq.of_eq
                      simp only [bernKExtract, hdn, hne_dn_lp, ↓reduceIte, map_pure]
                      by_cases hodd : k % 2 = 1
                      · rw [if_pos hodd] at hpcf
                        simp only [vnExtract, hpcf, hqf, hodd, decide_true, ↓reduceIte]; rfl
                      · rw [if_neg hodd] at hpcf
                        simp only [vnExtract, hpcf, hqf, hodd, decide_false, hne_out_acc, ↓reduceIte]; rfl
                  · -- none (abort at 191): stay at 191 in 0 steps!
                    have hne_ab_lp := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_VNLOOP_IDX) (by decide) (by decide) (by decide)
                    have hne_ab_dn := pcAt_k1d_ne hslice (a := K1D_ABORT_IDX) (b := K1D_VNDONE_IDX) (by decide) (by decide) (by decide)
                    have hcap_ab : capBK rbk.1 = 0 := by
                      dsimp only [capBK]; rw [hab, if_pos rfl]
                    refine ⟨pure (rbk.1, 0, 0),
                      (RandCps.of_guardedRuns (GuardedRuns.zero regions image rbk.1)).mono (by rw [hcap_ab]) (by rw [hcap_ab]), ?_, ?_⟩
                    · intro res hres
                      simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres
                      exact ⟨hmbk', hprbk', h17bk', Or.inr (Or.inr hab), le_rfl, le_rfl,
                        fun _ => ⟨hab, rfl⟩,
                        fun _ => by dsimp only; omega, fun h => absurd (hab.symm.trans h) hne_ab_out,
                        fun h => absurd (hab.symm.trans h) hne_ab_acc⟩
                    · apply ProbEq.of_eq
                      simp only [bernKExtract, hab, hne_ab_lp, hne_ab_dn, ↓reduceIte, map_pure, vnExtract,
                        hne_ab_acc, hne_ab_out]
                -- Bind compBK with continuation compC via tight RandCps bind:
                classical
                let compC : State → ProbComp (State × Nat × Nat) := fun st =>
                  if h : ∃ rbk ∈ support compBK, rbk.1 = st then
                    (hcontBK h.choose h.choose_spec.1).choose
                  else pure (st, 0, 0)
                have hbind := randCps_bind_tight
                  (stTot := 28 * (q - 1) + 10) (cyTot := 28 * (q - 1) + 10)
                  (st2 := capBK) (cy2 := capBK) (comp2 := compC) hrcBK le_rfl
                  (fun rbk hrbk => by
                    have hex : ∃ r' ∈ support compBK, r'.1 = rbk.1 := ⟨rbk, hrbk, rfl⟩
                    dsimp only [compC]; rw [dif_pos hex]
                    exact RandCps.cast_state (stF := capBK) (cyF := capBK) hex.choose_spec.2
                      (hcontBK hex.choose hex.choose_spec.1).choose_spec.1)
                  (fun rbk hrbk => by
                    have hbk_s := hsuppBK rbk hrbk
                    have hq2_le := hbk_s.2.2.2.2.2.2.2.1
                    have hle_bk := hbk_s.2.2.2.2.2.2.2.2.1
                    dsimp only [capBK]
                    by_cases hab : rbk.1.pc = pcAt (base + K1D_ABORT_IDX)
                    · rw [if_pos hab]
                      have hcy_ab := hbk_s.2.2.2.2.2.2.2.2.2.1 hab
                      exact ⟨by omega, by omega⟩
                    · rw [if_neg hab]
                      have ⟨_, hcy_na⟩ := hbk_s.2.2.2.2.2.2.2.2.2.2 hab
                      split_ifs <;> exact ⟨by omega, by omega⟩)
                obtain ⟨comp, hrc, hsupp, hmap⟩ :=
                  randCps_pre_exact (((hrun4.thenDo r8).thenDo r9).thenDo r10) hbind
                refine ⟨comp, hrc.mono (by omega) (by omega), ?_, ?_⟩
                · intro res hres
                  obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsupp res hres
                  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr1'
                  rcases hr1' with ⟨rbk, hrbk, r2', hr2', rfl⟩
                  dsimp only at hr1_eq hst_eq hcy_eq
                  have hex : ∃ r' ∈ support compBK, r'.1 = rbk.1 := ⟨rbk, hrbk, rfl⟩
                  dsimp only [compC] at hr2'; rw [dif_pos hex] at hr2'
                  have hbk_spec := hsuppBK rbk hrbk
                  have hc_spec := (hcontBK hex.choose hex.choose_spec.1).choose_spec.2.1 r2' hr2'
                  have hst_ch : hex.choose.1 = rbk.1 := hex.choose_spec.2
                  have hq2_eq : qcnt256Val (hex.choose.1.getReg .x20) (hex.choose.1.getReg .x21)
                      (hex.choose.1.getReg .x22) (hex.choose.1.getReg .x23) =
                      qcnt256Val (rbk.1.getReg .x20) (rbk.1.getReg .x21) (rbk.1.getReg .x22) (rbk.1.getReg .x23) := by
                    rw [hst_ch]
                  obtain ⟨hm', hpr', h17', hpc', hq', hle', hbk_ab_stay, hab', hout', hacc'⟩ := hc_spec
                  rw [hst_ch] at hbk_ab_stay
                  rw [hq2_eq] at hq' hab' hout' hacc'
                  have hq_rbk := hbk_spec.2.2.2.2.2.2.2.1
                  refine ⟨hr1_eq ▸ hm', fun r hp => hr1_eq ▸ hpr' r hp, hr1_eq ▸ h17', hr1_eq ▸ hpc',
                    by rw [hr1_eq]; exact hq'.trans hq_rbk,
                    by have := hbk_spec.2.2.2.2.2.2.2.2.1; omega, ?_, ?_, ?_⟩
                  · intro hab
                    rw [hr1_eq, hcy_eq]
                    by_cases hbk_ab : rbk.1.pc = pcAt (base + K1D_ABORT_IDX)
                    · have h1 := hbk_spec.2.2.2.2.2.2.2.2.2.1 hbk_ab
                      have h2 := (hbk_ab_stay hbk_ab).2
                      omega
                    · have h1 := (hbk_spec.2.2.2.2.2.2.2.2.2.2 hbk_ab).2
                      have h2 := hab' (hr1_eq ▸ hab)
                      omega
                  · intro hout
                    rw [hr1_eq, hcy_eq]
                    by_cases hbk_ab : rbk.1.pc = pcAt (base + K1D_ABORT_IDX)
                    · exfalso
                      have hpc_ab := (hbk_ab_stay hbk_ab).1
                      exact hne_ab_out (hpc_ab.symm.trans (hr1_eq ▸ hout))
                    · have h1 := (hbk_spec.2.2.2.2.2.2.2.2.2.2 hbk_ab).2
                      have h2 := hout' (hr1_eq ▸ hout)
                      omega
                  · intro hacc
                    rw [hr1_eq, hcy_eq]
                    by_cases hbk_ab : rbk.1.pc = pcAt (base + K1D_ABORT_IDX)
                    · exfalso
                      have hpc_ab := (hbk_ab_stay hbk_ab).1
                      exact hne_ab_acc (hpc_ab.symm.trans (hr1_eq ▸ hacc))
                    · have h1 := (hbk_spec.2.2.2.2.2.2.2.2.2.2 hbk_ab).2
                      have h2 := hacc' (hr1_eq ▸ hacc)
                      omega
                · rw [if_neg hu1, if_neg hk_eq1, if_neg hk_eq2, if_neg hk_ge64, hmap, map_fst_randCps_bind]
                  have hstep_peq :
                      ProbEq
                        (do let r1 ← compBK
                            (fun r2 : State × Nat × Nat => vnExtract base r2.1) <$> compC r1.1)
                        (do let r1 ← compBK
                            match (bernKExtract base r1.1).1 with
                            | none => pure (none, (bernKExtract base r1.1).2)
                            | some false => pure (some (decide (k % 2 = 1)), (bernKExtract base r1.1).2)
                            | some true => klein1DVN pFrac.toNat (k + 1) (min (bernKExtract base r1.1).2 (q - 1))) := by
                    refine ProbEq.bind_congr_right compBK _ _ fun rbk hrbk => ?_
                    have hex : ∃ r' ∈ support compBK, r'.1 = rbk.1 := ⟨rbk, hrbk, rfl⟩
                    dsimp only [compC]; rw [dif_pos hex]
                    have hst_ch : hex.choose.1 = rbk.1 := hex.choose_spec.2
                    simpa only [hst_ch] using (hcontBK hex.choose hex.choose_spec.1).choose_spec.2.2
                  refine hstep_peq.trans ?_
                  have hbind_map :
                      (do let r1 ← compBK
                          match (bernKExtract base r1.1).1 with
                          | none => pure (none, (bernKExtract base r1.1).2)
                          | some false => pure (some (decide (k % 2 = 1)), (bernKExtract base r1.1).2)
                          | some true => klein1DVN pFrac.toNat (k + 1) (min (bernKExtract base r1.1).2 (q - 1))) =
                      (do let res ← (fun r : State × Nat × Nat => bernKExtract base r.1) <$> compBK
                          match res.1 with
                          | none => pure (none, res.2)
                          | some false => pure (some (decide (k % 2 = 1)), res.2)
                          | some true => klein1DVN pFrac.toNat (k + 1) (min res.2 (q - 1))) := by
                    simp only [bind_map_left]
                  rw [hbind_map]
                  exact ProbEq.bind_congr_left hpeqBK _
      choose compF hrcF hsuppF hpeqF using hcont
      have hrc_u1 := randCps_rand64_bind (regions := regions) h144_lt hpc2' hcode144 hx5_2 hrcF
      obtain ⟨compAll, hrcAll, hsuppAll, hmapAll⟩ := randCps_pre_exact (r1.thenDo r2) hrc_u1
      refine ⟨compAll, hrcAll.mono (by omega) (by omega), ?_, ?_⟩
      · intro res hres
        obtain ⟨r1', hr1', hr1_eq, hst_eq, hcy_eq⟩ := hsuppAll res hres
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr1'
        rcases hr1' with ⟨u1, _, r2', hr2', rfl⟩
        dsimp only at hr1_eq hst_eq hcy_eq
        obtain ⟨hm', hpr', h17', hpc', hq', hle', hab', hout', hacc'⟩ := hsuppF u1 r2' hr2'
        exact ⟨hr1_eq ▸ hm', fun r hp => hr1_eq ▸ hpr' r hp, hr1_eq ▸ h17', hr1_eq ▸ hpc',
          by rw [hr1_eq]; omega, by omega,
          fun h => by have := hab' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; omega,
          fun h => by have := hout' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; exact ⟨by omega, by omega⟩,
          fun h => by have := hacc' (hr1_eq ▸ h); rw [hr1_eq, hcy_eq]; exact ⟨by omega, by omega⟩⟩
      · rw [hmapAll]
        unfold klein1DVN
        simp only [hq1, ↓reduceDIte, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        refine ProbEq.bind_congr_right ($ᵗ BitVec 64) _ _ fun u1 _ => ?_
        rw [show (compF u1 >>= fun x => pure (vnExtract base x.1)) =
            (fun r : State × Nat × Nat => vnExtract base r.1) <$> compF u1
            from by rw [map_eq_bind_pure_comp]; rfl]
        exact hpeqF u1


end Submission.Klein
