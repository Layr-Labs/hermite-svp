import Submission.Tower.Layout
import Submission.Tower.FlagTableCode
import Submission.Tower.Step3VecNormCode

/-!
# Relocatable Multi-Cycle `S12` Flag-Table Sampler (`TrialFlagCode`)

100% relocatable `30`-instruction RV64IM routine `flagSampleAllCode` (`nCycles ∈ {2, 3}`,
zero hardcoded PCs, zero `sorry`, zero `by simp`, preserves ALL `IsBabaiSaved` registers),
invoking compiled `flagSampleTableCode` verbatim with exact `RandCps` correspondence to
independent uniform `(BitVec 64 × BitVec 64)^nCycles` (`drawFlagPairs`)!
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Rand OracleComp

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl_small {a src tgt : Nat} (ha : a = src) (hsrc : src < 2 ^ 18) (htgt : tgt < 2 ^ 18) :
    pcAt a + signExtend21 (relJalOff src tgt) = pcAt tgt := by
  rw [ha]
  simpa only [Nat.zero_add] using
    pcAt_add_signExtend21_rel (base := 0) (fromIdx := src) (toIdx := tgt) (by omega) (by omega)

private theorem probComp_support_nonempty {α : Type} (m : ProbComp α) :
    (support m).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have hzero : 𝒟[m] Set.univ = 0 := by
    have hae := evalDist.ae_of_forall_mem_support m (fun _ => False) MeasurableSet.of_discrete
      (fun x hx => by rw [h] at hx; exact hx)
    simpa only [MeasureTheory.ae_iff, not_false_eq_true, Set.ofPred_true] using hae
  have hone : 𝒟[m] Set.univ = 1 := MeasureTheory.measure_univ
  rw [hzero] at hone
  exact zero_ne_one hone

private theorem randCps_of_det_map_const {α : Type} {regions : MemoryRegions} {image : Image}
    {s t : State} {st cy : Nat} (m : ProbComp α)
    (h : GuardedRuns regions image s t st cy) :
    RandCps image (some regions) s ((fun _ => (t, st, cy)) <$> m) st cy := by
  have hbase := RandCps.of_guardedRuns h
  have hne := probComp_support_nonempty m
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_map, Set.mem_image] at hres
    rcases hres with ⟨_, _, rfl⟩
    exact ⟨le_rfl, le_rfl⟩
  · intro totalSteps hle
    refine (hbase.2 totalSteps hle).trans ?_
    simp only [pure_bind, bind_map_left]
    refine ⟨?_, ?_⟩
    · ext y
      simp only [support_bind, Set.mem_iUnion]
      constructor
      · intro hy; obtain ⟨a, ha⟩ := hne; exact ⟨a, ha, hy⟩
      · rintro ⟨_, _, hy⟩; exact hy
    · intro P
      let _ : MeasurableSpace α := ⊤
      let _ : MeasurableSpace Execution := ⊤
      have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
      have : DiscreteMeasurableSpace Execution := ⟨fun _ => trivial⟩
      symm
      rw [prEvent_bind_eq_lintegral_of_discrete, MeasureTheory.lintegral_const,
          show 𝒟[m] Set.univ = 1 from by simp only [MeasureTheory.measure_univ]]
      exact mul_one _

-- =====================================================================
-- Section 3: Relocatable `flagSampleAllCyclesCode` (`32` Instrs, `RandCps`)
-- =====================================================================

/-- Relocatable 30-instruction multi-cycle `S12` flag-table sampler (`nCycles ∈ {2, 3}`).
Inputs: `a0 = flagBasePtr` (`sb + OFF_FLAGS`), `a1 = m` (`40..65`), `a2 = polyLow`,
`a3 = nCycles` (`2` Light / `3` Heavy), `a4 = savePtr` (writable `6` words), `ra = pcAt ret`.
Calls `flagSampleTableCode` for `cyc = 0..nCycles-1`. Returns `a0 = 1` iff ALL cycles draw
`α_cyc ≠ 0` (independent uniform `FlagTableMem`), else `a0 = 0`! -/
def flagSampleAllCode (myBase flagSampleBase : Nat) : List Instruction :=
  [ .base (.SD   .x14 .x1  (0 : BitVec 12))          -- 0
  , .base (.SD   .x14 .x8  (BitVec.ofNat 12 8))      -- 1
  , .base (.SD   .x14 .x9  (BitVec.ofNat 12 16))     -- 2
  , .base (.SD   .x14 .x18 (BitVec.ofNat 12 24))     -- 3
  , .base (.SD   .x14 .x19 (BitVec.ofNat 12 32))     -- 4
  , .base (.SD   .x14 .x20 (BitVec.ofNat 12 40))     -- 5
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))          -- 6:  s0 = curFlagPtr
  , .base (.ADDI .x9  .x11 (0 : BitVec 12))          -- 7:  s1 = m
  , .base (.ADDI .x18 .x12 (0 : BitVec 12))          -- 8:  s2 = polyLow
  , .base (.ADDI .x19 .x13 (0 : BitVec 12))          -- 9:  s3 = rem = nCycles
  , .base (.ADDI .x20 .x14 (0 : BitVec 12))          -- 10: s4 = savePtr
  , .base (.BEQ  .x19 .x0  (relBranchOff 11 22))     -- 11: if rem == 0 goto ok (22)
  , .base (.ADDI .x10 .x8  (0 : BitVec 12))          -- 12: a0 = curFlagPtr
  , .base (.ADDI .x13 .x9  (0 : BitVec 12))          -- 13: a3 = m
  , .base (.ADDI .x14 .x18 (0 : BitVec 12))          -- 14: a4 = polyLow
  , .base (.JAL  .x1  (relJalOff (myBase + 15) flagSampleBase)) -- 15: call flagSampleTableCode
  , .base (.BEQ  .x10 .x0  (relBranchOff 16 23))     -- 16: if a0 == 0 goto restore (23)
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 1))      -- 17: 1
  , .base (.SLLI .x5  .x5  (11 : BitVec 6))          -- 18: 2048 = FLAG_CYCLE_STRIDE
  , .base (.ADD  .x8  .x8  .x5)                      -- 19: curFlagPtr += 0x800
  , .base (.ADDI .x19 .x19 (BitVec.ofInt 12 (-1)))   -- 20: rem -= 1
  , .base (.BNE  .x19 .x0  (relBranchOff 21 12))     -- 21: if rem != 0 goto 12
  , .base (.ADDI .x10 .x0  (BitVec.ofNat 12 1))      -- 22: a0 = 1
  , .base (.LD   .x1  .x20 (0 : BitVec 12))          -- 23
  , .base (.LD   .x8  .x20 (BitVec.ofNat 12 8))      -- 24
  , .base (.LD   .x9  .x20 (BitVec.ofNat 12 16))     -- 25
  , .base (.LD   .x18 .x20 (BitVec.ofNat 12 24))     -- 26
  , .base (.LD   .x19 .x20 (BitVec.ofNat 12 32))     -- 27
  , .base (.LD   .x20 .x20 (BitVec.ofNat 12 40))     -- 28
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 29: ret
  ]

theorem flagSampleAllCode_length (myBase flagSampleBase : Nat) :
    (flagSampleAllCode myBase flagSampleBase).length = 30 := rfl

theorem flagSampleAllCode_encodable (myBase flagSampleBase : Nat) :
    (flagSampleAllCode myBase flagSampleBase).all isEncodable = true := by
  simp only [flagSampleAllCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

/-- Exact i.i.d. `ProbComp` drawing `n` pairs `(r0, r1) ∈ (BitVec 64 × BitVec 64)`! -/
def drawFlagPairs : Nat → ProbComp (List (BitVec 64 × BitVec 64))
  | 0 => pure []
  | n + 1 => do
    let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
    let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
    let rest ← drawFlagPairs n
    pure ((r0, r1) :: rest)

/-- Helper: Epilogue `[23..29] → ret` (`7` steps) of `flagSampleAllCode`. -/
private theorem flagSampleAll_epilogue {regions : MemoryRegions} {image : Image}
    {myBase flagSampleBase savePtr ret : Nat} {sOrig sEnd : State} {retVal : BitVec 64}
    (hslice : SliceAt image myBase (flagSampleAllCode myBase flagSampleBase))
    (hSave : BufOk regions image savePtr 6 false)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hraOrig : sOrig.getReg .x1 = pcAt ret)
    (hpc : sEnd.pc = pcAt (myBase + 23))
    (hx10 : sEnd.getReg .x10 = retVal)
    (hx20 : sEnd.getReg .x20 = BitVec.ofNat 64 savePtr)
    (hSaved :
      rdW sEnd (savePtr + 0) = sOrig.getReg .x1 ∧ rdW sEnd (savePtr + 8) = sOrig.getReg .x8 ∧
      rdW sEnd (savePtr + 16) = sOrig.getReg .x9 ∧ rdW sEnd (savePtr + 24) = sOrig.getReg .x18 ∧
      rdW sEnd (savePtr + 32) = sOrig.getReg .x19 ∧ rdW sEnd (savePtr + 40) = sOrig.getReg .x20)
    (hOther : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 →
      sEnd.getReg r = sOrig.getReg r) :
    ∃ sf : State, GuardedRuns regions image sEnd sf 7 7 ∧
      sf.pc = pcAt ret ∧ sf.mem = sEnd.mem ∧ sf.getReg .x10 = retVal ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = sOrig.getReg r) := by
  obtain ⟨u1, r1, hpc1, hm1, hx1_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by rw [flagSampleAllCode_length]; decide) hpc) hpc hSave (i := 0) (by decide)
      (by rw [hx20, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx8_2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by rw [flagSampleAllCode_length]; decide) hpc1) hpc1 hSave (i := 1) (by decide)
      (by rw [hr1 .x20 (by decide), hx20, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx9_3, hr3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by rw [flagSampleAllCode_length]; decide) hpc2) hpc2 hSave (i := 2) (by decide)
      (by rw [hr2 .x20 (by decide), hr1 .x20 (by decide), hx20, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx18_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by rw [flagSampleAllCode_length]; decide) hpc3) hpc3 hSave (i := 3) (by decide)
      (by rw [hr3 .x20 (by decide), hr2 .x20 (by decide), hr1 .x20 (by decide), hx20, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u5, r5, hpc5, hm5, hx19_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by rw [flagSampleAllCode_length]; decide) hpc4) hpc4 hSave (i := 4) (by decide)
      (by rw [hr4 .x20 (by decide), hr3 .x20 (by decide), hr2 .x20 (by decide), hr1 .x20 (by decide), hx20, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u6, r6, hpc6, hm6, hx20_6, hr6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by rw [flagSampleAllCode_length]; decide) hpc5) hpc5 hSave (i := 5) (by decide)
      (by rw [hr5 .x20 (by decide), hr4 .x20 (by decide), hr3 .x20 (by decide), hr2 .x20 (by decide), hr1 .x20 (by decide), hx20, bv64_add_sext12_nat (by decide)]) (by decide)
  have hm6_eq : u6.mem = sEnd.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hra6 : u6.getReg .x1 = pcAt ret := by
    rw [hr6 .x1 (by decide), hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide),
        hx1_1, Nat.mul_zero, hSaved.1, hraOrig]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by rw [flagSampleAllCode_length]; decide) hpc6) hpc6 hra6 hret
  refine ⟨sf, (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo rf, hpcf, hmf.trans hm6_eq,
    (hrf .x10).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans
      ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))))),
    fun r hr => ?_⟩
  rw [hrf r]
  by_cases h1 : r = .x1
  · subst h1; exact hra6.trans hraOrig.symm
  by_cases h8 : r = .x8
  · subst h8; rw [hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hx8_2]; unfold rdW MachineState.getMem; rw [hm1]; exact hSaved.2.1
  by_cases h9 : r = .x9
  · subst h9; rw [hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hx9_3]; unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hSaved.2.2.1
  by_cases h18 : r = .x18
  · subst h18; rw [hr6 .x18 (by decide), hr5 .x18 (by decide), hx18_4]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]; exact hSaved.2.2.2.1
  by_cases h19 : r = .x19
  · subst h19; rw [hr6 .x19 (by decide), hx19_5]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]; exact hSaved.2.2.2.2.1
  by_cases h20 : r = .x20
  · subst h20; rw [hx20_6]; unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1]; exact hSaved.2.2.2.2.2
  exact (hr6 r h20).trans ((hr5 r h19).trans ((hr4 r h18).trans ((hr3 r h9).trans ((hr2 r h8).trans ((hr1 r h1).trans (hOther r hr h1 h8 h9 h18 h19 h20))))))

/-- Helper 1: Prologue `[0..11] → (if nCycles = 0 then 22 else 12)` (`12` steps). -/
private theorem flagSampleAll_prologue {regions : MemoryRegions} {image : Image}
    {myBase flagSampleBase flagBasePtr m polyLow nCycles savePtr : Nat} {s : State}
    (hslice : SliceAt image myBase (flagSampleAllCode myBase flagSampleBase))
    (hSave : BufOk regions image savePtr 6 true)
    (hCycLe : nCycles ≤ 3)
    (hpc : s.pc = pcAt myBase)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 flagBasePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 polyLow)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 nCycles)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 savePtr) :
    ∃ v6 : State, GuardedRuns regions image s v6 12 12 ∧
      v6.pc = (if nCycles = 0 then pcAt (myBase + 22) else pcAt (myBase + 12)) ∧
      MemOnlyIn s v6 savePtr (savePtr + 48) ∧
      (rdW v6 (savePtr + 0) = s.getReg .x1 ∧ rdW v6 (savePtr + 8) = s.getReg .x8 ∧
       rdW v6 (savePtr + 16) = s.getReg .x9 ∧ rdW v6 (savePtr + 24) = s.getReg .x18 ∧
       rdW v6 (savePtr + 32) = s.getReg .x19 ∧ rdW v6 (savePtr + 40) = s.getReg .x20) ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 →
        v6.getReg r = s.getReg r) ∧
      v6.getReg .x8 = BitVec.ofNat 64 (flagBasePtr + 0 * FLAG_CYCLE_STRIDE) ∧
      v6.getReg .x9 = BitVec.ofNat 64 m ∧ v6.getReg .x18 = BitVec.ofNat 64 polyLow ∧
      v6.getReg .x19 = BitVec.ofNat 64 nCycles ∧ v6.getReg .x20 = BitVec.ofNat 64 savePtr := by
  have hSaveLt := hSave.lt_pow64
  have hpc0 : s.pc = pcAt (myBase + 0) := hpc
  obtain ⟨u1, r1, hpc1, hrd1, hoth1, hr1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [flagSampleAllCode_length]; decide) hpc0) hpc0 hSave (i := 0) (by decide)
      (by rw [hx14, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨u2, r2, hpc2, hrd2, hoth2, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [flagSampleAllCode_length]; decide) hpc1) hpc1 hSave (i := 1) (by decide)
      (by rw [hr1 .x14, hx14, bv64_add_sext12_nat (by decide)])
  obtain ⟨u3, r3, hpc3, hrd3, hoth3, hr3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by rw [flagSampleAllCode_length]; decide) hpc2) hpc2 hSave (i := 2) (by decide)
      (by rw [hr2 .x14, hr1 .x14, hx14, bv64_add_sext12_nat (by decide)])
  obtain ⟨u4, r4, hpc4, hrd4, hoth4, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by rw [flagSampleAllCode_length]; decide) hpc3) hpc3 hSave (i := 3) (by decide)
      (by rw [hr3 .x14, hr2 .x14, hr1 .x14, hx14, bv64_add_sext12_nat (by decide)])
  obtain ⟨u5, r5, hpc5, hrd5, hoth5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by rw [flagSampleAllCode_length]; decide) hpc4) hpc4 hSave (i := 4) (by decide)
      (by rw [hr4 .x14, hr3 .x14, hr2 .x14, hr1 .x14, hx14, bv64_add_sext12_nat (by decide)])
  obtain ⟨u6, r6, hpc6, hrd6, hoth6, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by rw [flagSampleAllCode_length]; decide) hpc5) hpc5 hSave (i := 5) (by decide)
      (by rw [hr5 .x14, hr4 .x14, hr3 .x14, hr2 .x14, hr1 .x14, hx14, bv64_add_sext12_nat (by decide)])
  have hr6s : ∀ r, u6.getReg r = s.getReg r := fun r =>
    (hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r)))))
  obtain ⟨v1, rv1, hpc7, hm7, hx8_1, hr7⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by rw [flagSampleAllCode_length]; decide) hpc6) hpc6 (by decide)
  obtain ⟨v2, rv2, hpc8, hm8, hx9_2, hr8⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by rw [flagSampleAllCode_length]; decide) hpc7) hpc7 (by decide)
  obtain ⟨v3, rv3, hpc9, hm9, hx18_3, hr9⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by rw [flagSampleAllCode_length]; decide) hpc8) hpc8 (by decide)
  obtain ⟨v4, rv4, hpc10, hm10, hx19_4, hr10⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by rw [flagSampleAllCode_length]; decide) hpc9) hpc9 (by decide)
  obtain ⟨v5, rv5, hpc11, hm11, hx20_5, hr11⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by rw [flagSampleAllCode_length]; decide) hpc10) hpc10 (by decide)
  have rPro := (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo
    ((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5)
  have hmo_step : ∀ {sA sB : State} {i : Nat}, i < 6 →
      (∀ a < 2 ^ 64, a ≠ savePtr + 8 * i → rdW sB a = rdW sA a) →
      MemOnlyIn sA sB savePtr (savePtr + 48) := fun hi h a ha hd => h a ha (by omega)
  have hmoPro : MemOnlyIn s v5 savePtr (savePtr + 48) :=
    ((hmo_step (by decide) hoth1).trans ((hmo_step (by decide) hoth2).trans
      ((hmo_step (by decide) hoth3).trans ((hmo_step (by decide) hoth4).trans
        ((hmo_step (by decide) hoth5).trans (hmo_step (by decide) hoth6)))))).trans
      (MemOnlyIn.of_mem_eq (hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))) _ _)
  have hSav_v5 : rdW v5 (savePtr + 0) = s.getReg .x1 ∧ rdW v5 (savePtr + 8) = s.getReg .x8 ∧
      rdW v5 (savePtr + 16) = s.getReg .x9 ∧ rdW v5 (savePtr + 24) = s.getReg .x18 ∧
      rdW v5 (savePtr + 32) = s.getReg .x19 ∧ rdW v5 (savePtr + 40) = s.getReg .x20 := by
    have hmv5 : v5.mem = u6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
    have hrd : ∀ a, rdW v5 a = rdW u6 a := fun a => by unfold rdW MachineState.getMem; rw [hmv5]
    refine ⟨by rw [hrd, hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega),
                   hoth3 _ (by omega) (by omega), hoth2 _ (by omega) (by omega), show savePtr + 0 = savePtr + 8 * 0 by omega, hrd1],
      by rw [hrd, hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega),
             hoth3 _ (by omega) (by omega), show savePtr + 8 = savePtr + 8 * 1 by omega, hrd2, hr1 .x8],
      by rw [hrd, hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega),
             show savePtr + 16 = savePtr + 8 * 2 by omega, hrd3, hr2 .x9, hr1 .x9],
      by rw [hrd, hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega),
             show savePtr + 24 = savePtr + 8 * 3 by omega, hrd4, hr3 .x18, hr2 .x18, hr1 .x18],
      by rw [hrd, hoth6 _ (by omega) (by omega), show savePtr + 32 = savePtr + 8 * 4 by omega, hrd5, hr4 .x19, hr3 .x19, hr2 .x19, hr1 .x19],
      by rw [hrd, show savePtr + 40 = savePtr + 8 * 5 by omega, hrd6, hr5 .x20, hr4 .x20, hr3 .x20, hr2 .x20, hr1 .x20]⟩
  have hOth_v5 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 →
      v5.getReg r = s.getReg r := fun r _ _ h8 h9 h18 h19 h20 =>
    (hr11 r h20).trans ((hr10 r h19).trans ((hr9 r h18).trans ((hr8 r h9).trans ((hr7 r h8).trans (hr6s r)))))
  have hx8_v5 : v5.getReg .x8 = BitVec.ofNat 64 flagBasePtr :=
    (hr11 .x8 (by decide)).trans ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans (hx8_1.trans ((hr6s .x10).trans hx10)))))
  have hx9_v5 : v5.getReg .x9 = BitVec.ofNat 64 m :=
    (hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans (hx9_2.trans ((hr7 .x11 (by decide)).trans ((hr6s .x11).trans hx11)))))
  have hx18_v5 : v5.getReg .x18 = BitVec.ofNat 64 polyLow :=
    (hr11 .x18 (by decide)).trans ((hr10 .x18 (by decide)).trans (hx18_3.trans ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans ((hr6s .x12).trans hx12)))))
  have hx19_v5 : v5.getReg .x19 = BitVec.ofNat 64 nCycles :=
    (hr11 .x19 (by decide)).trans (hx19_4.trans ((hr9 .x13 (by decide)).trans ((hr8 .x13 (by decide)).trans ((hr7 .x13 (by decide)).trans ((hr6s .x13).trans hx13)))))
  have hx20_v5 : v5.getReg .x20 = BitVec.ofNat 64 savePtr :=
    hx20_5.trans ((hr10 .x14 (by decide)).trans ((hr9 .x14 (by decide)).trans ((hr8 .x14 (by decide)).trans ((hr7 .x14 (by decide)).trans ((hr6s .x14).trans hx14)))))
  by_cases hn0 : nCycles = 0
  · obtain ⟨v6, rv6, hpc22, hmv6, hrv6⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by rw [flagSampleAllCode_length]; decide) hpc11) hpc11
        (by rw [hx19_v5, hn0, getReg_x0]) (pcAt_br myBase (by omega) (by decide) (by decide))
    exact ⟨v6, rPro.thenDo rv6, by simp only [hn0, ↓reduceIte]; exact hpc22,
      hmoPro.trans (MemOnlyIn.of_mem_eq hmv6 _ _),
      ⟨by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.1,
       by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.2.1,
       by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.2.2.1,
       by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.2.2.2.1,
       by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.2.2.2.2.1,
       by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.2.2.2.2.2⟩,
      fun r hr h1 h8 h9 h18 h19 h20 => (hrv6 r).trans (hOth_v5 r hr h1 h8 h9 h18 h19 h20),
      by rw [hrv6 .x8, hx8_v5, Nat.zero_mul, Nat.add_zero], (hrv6 .x9).trans hx9_v5,
      (hrv6 .x18).trans hx18_v5, (hrv6 .x19).trans hx19_v5, (hrv6 .x20).trans hx20_v5⟩
  · obtain ⟨v6, rv6, hpc12, hmv6, hrv6⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by rw [flagSampleAllCode_length]; decide) hpc11) hpc11
        (by rw [hx19_v5, getReg_x0]; intro h; have := congrArg BitVec.toNat h
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact hn0 this)
    exact ⟨v6, rPro.thenDo rv6, by simp only [hn0, ↓reduceIte]; exact hpc12,
      hmoPro.trans (MemOnlyIn.of_mem_eq hmv6 _ _),
      ⟨by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.1,
       by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.2.1,
       by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.2.2.1,
       by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.2.2.2.1,
       by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.2.2.2.2.1,
       by unfold rdW MachineState.getMem; rw [hmv6]; exact hSav_v5.2.2.2.2.2⟩,
      fun r hr h1 h8 h9 h18 h19 h20 => (hrv6 r).trans (hOth_v5 r hr h1 h8 h9 h18 h19 h20),
      by rw [hrv6 .x8, hx8_v5, Nat.zero_mul, Nat.add_zero], (hrv6 .x9).trans hx9_v5,
      (hrv6 .x18).trans hx18_v5, (hrv6 .x19).trans hx19_v5, (hrv6 .x20).trans hx20_v5⟩

/-- Helper 2: Loop post-step `[16..21] → (if r = 0 then 22 else 12)` (`6` steps) after `a0 = 1#64`. -/
private theorem flagSampleAll_postOk {regions : MemoryRegions} {image : Image}
    {myBase flagSampleBase flagBasePtr m polyLow savePtr done r : Nat} {sOrig sA : State}
    (hslice : SliceAt image myBase (flagSampleAllCode myBase flagSampleBase))
    (hrLe : r < 3)
    (hpc16 : sA.pc = pcAt (myBase + 16))
    (hx10 : sA.getReg .x10 = 1#64)
    (hx8 : sA.getReg .x8 = BitVec.ofNat 64 (flagBasePtr + done * FLAG_CYCLE_STRIDE))
    (hx9 : sA.getReg .x9 = BitVec.ofNat 64 m)
    (hx18 : sA.getReg .x18 = BitVec.ofNat 64 polyLow)
    (hx19 : sA.getReg .x19 = BitVec.ofNat 64 (r + 1))
    (hx20 : sA.getReg .x20 = BitVec.ofNat 64 savePtr)
    (hOth : ∀ r', IsBabaiSaved r' → r' ≠ .x1 → r' ≠ .x8 → r' ≠ .x9 → r' ≠ .x18 → r' ≠ .x19 → r' ≠ .x20 →
      sA.getReg r' = sOrig.getReg r') :
    ∃ d6 : State, GuardedRuns regions image sA d6 6 6 ∧
      d6.pc = (if r = 0 then pcAt (myBase + 22) else pcAt (myBase + 12)) ∧ d6.mem = sA.mem ∧
      d6.getReg .x8 = BitVec.ofNat 64 (flagBasePtr + (done + 1) * FLAG_CYCLE_STRIDE) ∧
      d6.getReg .x9 = BitVec.ofNat 64 m ∧ d6.getReg .x18 = BitVec.ofNat 64 polyLow ∧
      d6.getReg .x19 = BitVec.ofNat 64 r ∧ d6.getReg .x20 = BitVec.ofNat 64 savePtr ∧
      (∀ r', IsBabaiSaved r' → r' ≠ .x1 → r' ≠ .x8 → r' ≠ .x9 → r' ≠ .x18 → r' ≠ .x19 → r' ≠ .x20 →
        d6.getReg r' = sOrig.getReg r') := by
  obtain ⟨d1, rd1, hpc17, hmd1, hrd1⟩ :=
    step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by rw [flagSampleAllCode_length]; decide) hpc16) hpc16
      (by rw [hx10, getReg_x0]; decide)
  obtain ⟨d2, rd2, hpc18, hmd2, hx5_2, hrd2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by rw [flagSampleAllCode_length]; decide) hpc17) hpc17 (by decide)
  obtain ⟨d3, rd3, hpc19, hmd3, hx5_3, hrd3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by rw [flagSampleAllCode_length]; decide) hpc18) hpc18 (by decide)
  obtain ⟨d4, rd4, hpc20, hmd4, hx8_4, hrd4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by rw [flagSampleAllCode_length]; decide) hpc19) hpc19 (by decide)
  obtain ⟨d5, rd5, hpc21, hmd5, hx19_5, hrd5⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by rw [flagSampleAllCode_length]; decide) hpc20) hpc20 (by decide)
  have hmd5A : d5.mem = sA.mem := hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))
  have hx8_d5 : d5.getReg .x8 = BitVec.ofNat 64 (flagBasePtr + (done + 1) * FLAG_CYCLE_STRIDE) := by
    have hx5_2048 : d3.getReg .x5 = BitVec.ofNat 64 FLAG_CYCLE_STRIDE := by
      rw [hx5_3, hx5_2, sext12_ofNat (by decide)]; decide
    rw [hrd5 .x8 (by decide), hx8_4, hrd3 .x8 (by decide), hrd2 .x8 (by decide), hrd1 .x8,
        hx8, hx5_2048, bv64_add]
    congr 1; ring
  have hx19_d5 : d5.getReg .x19 = BitVec.ofNat 64 r := by
    rw [hx19_5, hrd4 .x19 (by decide), hrd3 .x19 (by decide), hrd2 .x19 (by decide), hrd1 .x19, hx19]
    apply BitVec.eq_of_toNat_eq
    have hse : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
    rw [hse, BitVec.toNat_add, BitVec.toNat_allOnes, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  have rd15 := (((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5
  have hkeep_d5 : ∀ r', IsBabaiSaved r' → r' ≠ .x1 → r' ≠ .x8 → r' ≠ .x19 → d5.getReg r' = sA.getReg r' := fun r' hr' _ h8 h19 =>
    (hrd5 r' h19).trans ((hrd4 r' h8).trans ((hrd3 r' (isBabaiSaved_ne_s3Temps hr').1).trans
      ((hrd2 r' (isBabaiSaved_ne_s3Temps hr').1).trans (hrd1 r'))))
  by_cases hr0 : r = 0
  · obtain ⟨d6, rd6, hpc22, hmd6, hrd6⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by rw [flagSampleAllCode_length]; decide) hpc21) hpc21
        (by rw [hx19_d5, hr0, getReg_x0])
    exact ⟨d6, rd15.thenDo rd6, by simp only [hr0, ↓reduceIte]; exact hpc22, hmd6.trans hmd5A,
      (hrd6 .x8).trans hx8_d5, (hrd6 .x9).trans ((hkeep_d5 .x9 (by decide) (by decide) (by decide) (by decide)).trans hx9),
      (hrd6 .x18).trans ((hkeep_d5 .x18 (by decide) (by decide) (by decide) (by decide)).trans hx18),
      (hrd6 .x19).trans hx19_d5, (hrd6 .x20).trans ((hkeep_d5 .x20 (by decide) (by decide) (by decide) (by decide)).trans hx20),
      fun r' hr' h1 h8 h9 h18 h19 h20 => (hrd6 r').trans ((hkeep_d5 r' hr' h1 h8 h19).trans (hOth r' hr' h1 h8 h9 h18 h19 h20))⟩
  · obtain ⟨d6, rd6, hpc12', hmd6, hrd6⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by rw [flagSampleAllCode_length]; decide) hpc21) hpc21
        (by rw [hx19_d5, getReg_x0]; intro h; have := congrArg BitVec.toNat h
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact hr0 this)
        (pcAt_br myBase (by omega) (by decide) (by decide))
    exact ⟨d6, rd15.thenDo rd6, by simp only [hr0, ↓reduceIte]; exact hpc12', hmd6.trans hmd5A,
      (hrd6 .x8).trans hx8_d5, (hrd6 .x9).trans ((hkeep_d5 .x9 (by decide) (by decide) (by decide) (by decide)).trans hx9),
      (hrd6 .x18).trans ((hkeep_d5 .x18 (by decide) (by decide) (by decide) (by decide)).trans hx18),
      (hrd6 .x19).trans hx19_d5, (hrd6 .x20).trans ((hkeep_d5 .x20 (by decide) (by decide) (by decide) (by decide)).trans hx20),
      fun r' hr' h1 h8 h9 h18 h19 h20 => (hrd6 r').trans ((hkeep_d5 r' hr' h1 h8 h19).trans (hOth r' hr' h1 h8 h9 h18 h19 h20))⟩

private theorem flagSampleAll_cons_post {α : Type} (f : α → Nat) (P : Nat → Nat → Prop) (Q R : Prop)
    (p : α) (rest : List α) {done r : Nat}
    (hlen : (p :: rest).length = r + 1) (hlen_r : rest.length = r)
    (hC : if f p ≠ 0 ∧ ∀ i (hi : i < r), (rest.map f)[i]'(by rw [List.length_map, hlen_r]; exact hi) ≠ 0 then
            Q ∧ P done (f p) ∧
            ∀ i (hi : i < r), P (done + 1 + i) ((rest.map f)[i]'(by rw [List.length_map, hlen_r]; exact hi))
          else R) :
    if ∀ i (hi : i < r + 1), ((p :: rest).map f)[i]'(by rw [List.length_map, hlen]; exact hi) ≠ 0 then
      Q ∧ ∀ i (hi : i < r + 1), P (done + i) (((p :: rest).map f)[i]'(by rw [List.length_map, hlen]; exact hi))
    else R := by
  have hall_iff :
      (∀ i (hi : i < r + 1), ((p :: rest).map f)[i]'(by rw [List.length_map, hlen]; exact hi) ≠ 0) ↔
      (f p ≠ 0 ∧ ∀ i (hi : i < r), (rest.map f)[i]'(by rw [List.length_map, hlen_r]; exact hi) ≠ 0) := by
    constructor
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · simpa only [List.map_cons, List.getElem_cons_zero] using h 0 (Nat.zero_lt_succ r)
      · simpa only [List.map_cons, List.getElem_cons_succ] using h (i + 1) (Nat.succ_lt_succ hi)
    · rintro ⟨h0, hr⟩ i hi
      cases i with
      | zero => simpa only [List.map_cons, List.getElem_cons_zero] using h0
      | succ j => simpa only [List.map_cons, List.getElem_cons_succ] using hr j (Nat.lt_of_succ_lt_succ hi)
  split_ifs at hC with hcond
  · split_ifs with hgoal
    · refine ⟨hC.1, fun i hi => ?_⟩
      cases i with
      | zero => simpa only [Nat.add_zero, List.map_cons, List.getElem_cons_zero] using hC.2.1
      | succ j =>
        have hj := hC.2.2 j (Nat.lt_of_succ_lt_succ hi)
        rw [show done + (j + 1) = done + 1 + j by omega]
        simpa only [List.map_cons, List.getElem_cons_succ] using hj
    · exact absurd (hall_iff.mpr hcond) hgoal
  · split_ifs with hgoal
    · exact absurd (hall_iff.mp hgoal) hcond
    · exact hC

/-- Helper 3: Inductive multi-cycle sampling loop over remaining cycles `rem`. -/
private theorem flagSampleAll_loop {regions : MemoryRegions} {image : Image}
    {myBase flagSampleBase flagBasePtr m polyLow nCycles savePtr ret : Nat} {s : State}
    (hslice : SliceAt image myBase (flagSampleAllCode myBase flagSampleBase))
    (hFlag : SliceAt image flagSampleBase flagSampleTableCode)
    (hBaseSmall : myBase < 2 ^ 17 ∧ flagSampleBase < 2 ^ 17)
    (hFlagBuf : ∀ c, c < nCycles → BufOk regions image (flagBasePtr + c * FLAG_CYCLE_STRIDE) (2 * m) true)
    (hFlagEnd : flagBasePtr + nCycles * FLAG_CYCLE_STRIDE < 2 ^ 64)
    (hSave : BufOk regions image savePtr 6 true)
    (hDisjSave : savePtr + 48 ≤ flagBasePtr ∨ flagBasePtr + nCycles * FLAG_CYCLE_STRIDE ≤ savePtr)
    (hm40 : 40 ≤ m) (hm65 : m ≤ 65) (hpoly : polyLow < 2 ^ 30) (hCycLe : nCycles ≤ 3)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hra : s.getReg .x1 = pcAt ret)
    (rem done : Nat) (st : State)
    (hsum : done + rem = nCycles)
    (hpcst : st.pc = (if rem = 0 then pcAt (myBase + 22) else pcAt (myBase + 12)))
    (hmest : MemExcept s st (fun a =>
      (flagBasePtr ≤ a ∧ a < flagBasePtr + nCycles * FLAG_CYCLE_STRIDE) ∨
      (savePtr ≤ a ∧ a < savePtr + 48)))
    (hsavst :
      rdW st (savePtr + 0) = s.getReg .x1 ∧ rdW st (savePtr + 8) = s.getReg .x8 ∧
      rdW st (savePtr + 16) = s.getReg .x9 ∧ rdW st (savePtr + 24) = s.getReg .x18 ∧
      rdW st (savePtr + 32) = s.getReg .x19 ∧ rdW st (savePtr + 40) = s.getReg .x20)
    (hothst : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 →
      st.getReg r = s.getReg r)
    (hx8st : st.getReg .x8 = BitVec.ofNat 64 (flagBasePtr + done * FLAG_CYCLE_STRIDE))
    (hx9st : st.getReg .x9 = BitVec.ofNat 64 m)
    (hx18st : st.getReg .x18 = BitVec.ofNat 64 polyLow)
    (hx19st : st.getReg .x19 = BitVec.ofNat 64 rem)
    (hx20st : st.getReg .x20 = BitVec.ofNat 64 savePtr) :
    ∃ (runR : List (BitVec 64 × BitVec 64) → State × Nat × Nat),
      RandCps image (some regions) st (runR <$> drawFlagPairs rem)
        (rem * (20 * m + 38) + 8) (rem * (20 * m + 38) + 8) ∧
      ∀ (ps : List (BitVec 64 × BitVec 64)) (hlen : ps.length = rem),
        let sf := (runR ps).1
        let alphas := ps.map fun p => (p.1.toNat + p.2.toNat * 2 ^ 64) % 2 ^ m
        sf.pc = pcAt ret ∧
        MemExcept s sf (fun a =>
          (flagBasePtr ≤ a ∧ a < flagBasePtr + nCycles * FLAG_CYCLE_STRIDE) ∨
          (savePtr ≤ a ∧ a < savePtr + 48)) ∧
        (∀ c, c < done → ∀ j, j < 2 * m →
          rdW sf (flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j) =
          rdW st (flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j)) ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
        (if ∀ i (hi : i < rem), alphas[i]'(by rw [List.length_map, hlen]; exact hi) ≠ 0 then
            sf.getReg .x10 = 1#64 ∧
            ∀ i (hi : i < rem),
              FlagTableMem sf (flagBasePtr + (done + i) * FLAG_CYCLE_STRIDE) m polyLow
                (alphas[i]'(by rw [List.length_map, hlen]; exact hi))
         else sf.getReg .x10 = 0#64) := by
  have hSaveLt := hSave.lt_pow64
  induction rem generalizing done st with
  | zero =>
    have hpc22 : st.pc = pcAt (myBase + 22) := by simpa only [↓reduceIte] using hpcst
    obtain ⟨w1, rw1, hpc23, hmw1, hx10_1, hrw1⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by rw [flagSampleAllCode_length]; decide) hpc22) hpc22 (by decide)
    obtain ⟨sf, rEpi, hpcf, hmf, hx10f, hsavf⟩ :=
      flagSampleAll_epilogue (regions := regions) hslice hSave.toRead hret hra hpc23
        (hx10_1.trans (sext12_ofNat (by decide))) ((hrw1 .x20 (by decide)).trans hx20st)
        ⟨by unfold rdW MachineState.getMem; rw [hmw1]; exact hsavst.1,
         by unfold rdW MachineState.getMem; rw [hmw1]; exact hsavst.2.1,
         by unfold rdW MachineState.getMem; rw [hmw1]; exact hsavst.2.2.1,
         by unfold rdW MachineState.getMem; rw [hmw1]; exact hsavst.2.2.2.1,
         by unfold rdW MachineState.getMem; rw [hmw1]; exact hsavst.2.2.2.2.1,
         by unfold rdW MachineState.getMem; rw [hmw1]; exact hsavst.2.2.2.2.2⟩
        (fun r hr h1 h8 h9 h18 h19 h20 => (hrw1 r (isBabaiSaved_ne_s3Temps hr).2.2.2.1).trans (hothst r hr h1 h8 h9 h18 h19 h20))
    have hmf_st : sf.mem = st.mem := hmf.trans hmw1
    refine ⟨fun _ => (sf, 8, 8), ?_, fun ps hlen => ?_⟩
    · change RandCps image (some regions) st (pure (sf, 8, 8)) _ _
      exact (RandCps.of_guardedRuns (rw1.thenDo rEpi)).mono (by omega) (by omega)
    · refine ⟨hpcf, hmest.trans (MemExcept.of_mem_eq hmf_st _),
        fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmf_st], hsavf, ?_⟩
      split_ifs with h
      · exact ⟨hx10f, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      · exact absurd (fun i hi => absurd hi (Nat.not_lt_zero i)) h
  | succ r ih =>
    have hpc12 : st.pc = pcAt (myBase + 12) := by simpa only [Nat.succ_ne_zero, ↓reduceIte] using hpcst
    obtain ⟨c1, rc1, hpc13, hmc1, hx10_1, hrc1⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by rw [flagSampleAllCode_length]; decide) hpc12) hpc12 (by decide)
    obtain ⟨c2, rc2, hpc14, hmc2, hx13_2, hrc2⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by rw [flagSampleAllCode_length]; decide) hpc13) hpc13 (by decide)
    obtain ⟨c3, rc3, hpc15, hmc3, hx14_3, hrc3⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by rw [flagSampleAllCode_length]; decide) hpc14) hpc14 (by decide)
    obtain ⟨c4, rc4, hpcJal, hmc4, hx1_4, hrc4⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by rw [flagSampleAllCode_length]; decide) hpc15) hpc15
        (pcAt_jl_small (by omega) (by omega) (by omega)) (by decide)
    have rCallPre := ((rc1.thenDo rc2).thenDo rc3).thenDo rc4
    have hmc4_st : c4.mem = st.mem := hmc4.trans (hmc3.trans (hmc2.trans hmc1))
    have hcs : FLAG_CYCLE_STRIDE = 2048 := rfl
    have hdone1_mul : (done + 1) * FLAG_CYCLE_STRIDE ≤ nCycles * FLAG_CYCLE_STRIDE :=
      Nat.mul_le_mul_right _ (by omega)
    have hdone_add : done * FLAG_CYCLE_STRIDE + FLAG_CYCLE_STRIDE ≤ nCycles * FLAG_CYCLE_STRIDE := by
      simpa only [Nat.add_mul, Nat.one_mul] using hdone1_mul
    have h16m_le : 16 * m ≤ FLAG_CYCLE_STRIDE := by rw [hcs]; omega
    have hFlagEnd_d : flagBasePtr + done * FLAG_CYCLE_STRIDE + 16 * m < 2 ^ 64 := by omega
    obtain ⟨runOne, hOneCps, hOneSpec⟩ :=
      flagSampleTable_spec (regions := regions) (ret := myBase + 16)
        hFlag (hFlagBuf done (by omega)) hFlagEnd_d hm40 hm65 hpoly (by omega)
        hpcJal (hx1_4.trans (by congr 1))
        ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans (hx10_1.trans hx8st))))
        ((hrc4 .x13 (by decide)).trans ((hrc3 .x13 (by decide)).trans (hx13_2.trans ((hrc1 .x9 (by decide)).trans hx9st))))
        ((hrc4 .x14 (by decide)).trans (hx14_3.trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans hx18st))))
    have hcont : ∀ p : BitVec 64 × BitVec 64,
        ∃ runRest : List (BitVec 64 × BitVec 64) → State × Nat × Nat,
          RandCps image (some regions) (runOne p).1 (runRest <$> drawFlagPairs r)
            (r * (20 * m + 38) + 14) (r * (20 * m + 38) + 14) ∧
          ∀ ps (hlen : ps.length = r),
            let sf := (runRest ps).1
            let a0 := (p.1.toNat + p.2.toNat * 2 ^ 64) % 2 ^ m
            let restAlphas := ps.map fun q => (q.1.toNat + q.2.toNat * 2 ^ 64) % 2 ^ m
            sf.pc = pcAt ret ∧
            MemExcept s sf (fun a =>
              (flagBasePtr ≤ a ∧ a < flagBasePtr + nCycles * FLAG_CYCLE_STRIDE) ∨
              (savePtr ≤ a ∧ a < savePtr + 48)) ∧
            (∀ c, c < done → ∀ j, j < 2 * m →
              rdW sf (flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j) =
              rdW st (flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j)) ∧
            (∀ r', IsBabaiSaved r' → sf.getReg r' = s.getReg r') ∧
            (if a0 ≠ 0 ∧ ∀ i (hi : i < r), restAlphas[i]'(by rw [List.length_map, hlen]; exact hi) ≠ 0 then
                sf.getReg .x10 = 1#64 ∧
                FlagTableMem sf (flagBasePtr + done * FLAG_CYCLE_STRIDE) m polyLow a0 ∧
                ∀ i (hi : i < r),
                  FlagTableMem sf (flagBasePtr + (done + 1 + i) * FLAG_CYCLE_STRIDE) m polyLow
                    (restAlphas[i]'(by rw [List.length_map, hlen]; exact hi))
             else sf.getReg .x10 = 0#64) := by
      intro p
      have h1 := hOneSpec p.1 p.2
      set sA := (runOne p).1
      set a0 := (p.1.toNat + p.2.toNat * 2 ^ 64) % 2 ^ m
      have hpc16 : sA.pc = pcAt (myBase + 16) := h1.1
      have hmoA : MemOnlyIn c4 sA (flagBasePtr + done * FLAG_CYCLE_STRIDE)
          (flagBasePtr + done * FLAG_CYCLE_STRIDE + 16 * m) := h1.2.1
      have hsavA : ∀ r', IsBabaiSaved r' → sA.getReg r' = c4.getReg r' := h1.2.2.1
      have hresA := h1.2.2.2
      have hmeA : MemExcept s sA (fun a =>
          (flagBasePtr ≤ a ∧ a < flagBasePtr + nCycles * FLAG_CYCLE_STRIDE) ∨
          (savePtr ≤ a ∧ a < savePtr + 48)) := by
        intro a ha hnW
        have hdisj : a < flagBasePtr + done * FLAG_CYCLE_STRIDE ∨
            flagBasePtr + done * FLAG_CYCLE_STRIDE + 16 * m ≤ a := by
          by_contra h; apply hnW; left; omega
        rw [hmoA a ha hdisj]; have : rdW c4 a = rdW st a := by unfold rdW MachineState.getMem; rw [hmc4_st]
        rw [this]; exact hmest a ha hnW
      have hkeepA : ∀ r', IsBabaiSaved r' → r' ≠ .x1 → sA.getReg r' = st.getReg r' := fun r' hr' hne1 => by
        have hne := isBabaiSaved_ne_s3Temps hr'
        exact (hsavA r' hr').trans ((hrc4 r' hne1).trans ((hrc3 r' hne.2.2.2.2.2.2.2.1).trans
          ((hrc2 r' hne.2.2.2.2.2.2.1).trans (hrc1 r' hne.2.2.2.1))))
      have hsaveA : rdW sA (savePtr + 0) = s.getReg .x1 ∧ rdW sA (savePtr + 8) = s.getReg .x8 ∧
          rdW sA (savePtr + 16) = s.getReg .x9 ∧ rdW sA (savePtr + 24) = s.getReg .x18 ∧
          rdW sA (savePtr + 32) = s.getReg .x19 ∧ rdW sA (savePtr + 40) = s.getReg .x20 := by
        have hrdS : ∀ off, off < 48 → rdW sA (savePtr + off) = rdW st (savePtr + off) := fun off hoff => by
          have hd : savePtr + off < flagBasePtr + done * FLAG_CYCLE_STRIDE ∨
              flagBasePtr + done * FLAG_CYCLE_STRIDE + 16 * m ≤ savePtr + off := by omega
          rw [hmoA _ (by omega) hd]; unfold rdW MachineState.getMem; rw [hmc4_st]
        exact ⟨(hrdS 0 (by decide)).trans hsavst.1, (hrdS 8 (by decide)).trans hsavst.2.1,
          (hrdS 16 (by decide)).trans hsavst.2.2.1, (hrdS 24 (by decide)).trans hsavst.2.2.2.1,
          (hrdS 32 (by decide)).trans hsavst.2.2.2.2.1, (hrdS 40 (by decide)).trans hsavst.2.2.2.2.2⟩
      have hprevA : ∀ c, c < done → ∀ j, j < 2 * m →
          rdW sA (flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j) =
          rdW st (flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j) := fun c hc j hj => by
        have hcmul : (c + 1) * FLAG_CYCLE_STRIDE ≤ done * FLAG_CYCLE_STRIDE :=
          Nat.mul_le_mul_right _ hc
        have hcadd : c * FLAG_CYCLE_STRIDE + FLAG_CYCLE_STRIDE ≤ done * FLAG_CYCLE_STRIDE := by
          simpa only [Nat.add_mul, Nat.one_mul] using hcmul
        have h8j : 8 * j < FLAG_CYCLE_STRIDE := by rw [hcs]; omega
        have hd : flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j < flagBasePtr + done * FLAG_CYCLE_STRIDE ∨
            flagBasePtr + done * FLAG_CYCLE_STRIDE + 16 * m ≤ flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j :=
          Or.inl (by omega)
        rw [hmoA _ (by omega) hd]; unfold rdW MachineState.getMem; rw [hmc4_st]
      by_cases ha0 : a0 = 0
      · simp only [ha0, ↓reduceIte] at hresA
        obtain ⟨e1, re1, hpc23, hme1, hre1⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by rw [flagSampleAllCode_length]; decide) hpc16) hpc16
            (by rw [hresA.1, getReg_x0]) (pcAt_br myBase (by omega) (by decide) (by decide))
        obtain ⟨sf, rEpi, hpcf, hmf, hx10f, hsavf⟩ :=
          flagSampleAll_epilogue (regions := regions) hslice hSave.toRead hret hra hpc23
            ((hre1 .x10).trans hresA.1) ((hre1 .x20).trans ((hkeepA .x20 (by decide) (by decide)).trans hx20st))
            ⟨by unfold rdW MachineState.getMem; rw [hme1]; exact hsaveA.1,
             by unfold rdW MachineState.getMem; rw [hme1]; exact hsaveA.2.1,
             by unfold rdW MachineState.getMem; rw [hme1]; exact hsaveA.2.2.1,
             by unfold rdW MachineState.getMem; rw [hme1]; exact hsaveA.2.2.2.1,
             by unfold rdW MachineState.getMem; rw [hme1]; exact hsaveA.2.2.2.2.1,
             by unfold rdW MachineState.getMem; rw [hme1]; exact hsaveA.2.2.2.2.2⟩
            (fun r' hr' h1 h8 h9 h18 h19 h20 => (hre1 r').trans ((hkeepA r' hr' h1).trans (hothst r' hr' h1 h8 h9 h18 h19 h20)))
        have hmfA : sf.mem = sA.mem := hmf.trans hme1
        refine ⟨fun _ => (sf, 8, 8), ?_, fun ps _ => ?_⟩
        · exact (randCps_of_det_map_const (drawFlagPairs r) (re1.thenDo rEpi)).mono (by omega) (by omega)
        · refine ⟨hpcf, hmeA.trans (MemExcept.of_mem_eq hmfA _),
            fun c hc j hj => by have : rdW sf (flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j) =
                                  rdW sA (flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j) := by unfold rdW MachineState.getMem; rw [hmfA]
                                rw [this]; exact hprevA c hc j hj,
            hsavf, ?_⟩
          split_ifs with h
          · exact absurd ha0 h.1
          · exact hx10f
      · simp only [ha0, ↓reduceIte] at hresA
        obtain ⟨d6, rd6, hpc6, hmd6, hx8_6, hx9_6, hx18_6, hx19_6, hx20_6, hoth6⟩ :=
          flagSampleAll_postOk (regions := regions) hslice (by omega) hpc16 hresA.1
            ((hkeepA .x8 (by decide) (by decide)).trans hx8st)
            ((hkeepA .x9 (by decide) (by decide)).trans hx9st)
            ((hkeepA .x18 (by decide) (by decide)).trans hx18st)
            ((hkeepA .x19 (by decide) (by decide)).trans hx19st)
            ((hkeepA .x20 (by decide) (by decide)).trans hx20st)
            (fun r' hr' h1 h8 h9 h18 h19 h20 => (hkeepA r' hr' h1).trans (hothst r' hr' h1 h8 h9 h18 h19 h20))
        obtain ⟨runR, hCpsR, hSpecR⟩ :=
          ih (done + 1) d6 (by omega) hpc6 (hmeA.trans (MemExcept.of_mem_eq hmd6 _))
            ⟨by unfold rdW MachineState.getMem; rw [hmd6]; exact hsaveA.1,
             by unfold rdW MachineState.getMem; rw [hmd6]; exact hsaveA.2.1,
             by unfold rdW MachineState.getMem; rw [hmd6]; exact hsaveA.2.2.1,
             by unfold rdW MachineState.getMem; rw [hmd6]; exact hsaveA.2.2.2.1,
             by unfold rdW MachineState.getMem; rw [hmd6]; exact hsaveA.2.2.2.2.1,
             by unfold rdW MachineState.getMem; rw [hmd6]; exact hsaveA.2.2.2.2.2⟩
            hoth6 hx8_6 hx9_6 hx18_6 hx19_6 hx20_6
        refine ⟨fun ps => ((runR ps).1, 6 + (runR ps).2.1, 6 + (runR ps).2.2), ?_, fun ps hlen => ?_⟩
        · exact (randCps_det_pre rd6 hCpsR).mono (by omega) (by omega)
        · have hR := hSpecR ps hlen
          refine ⟨hR.1, hR.2.1, fun c hc j hj => ?_, hR.2.2.2.1, ?_⟩
          · rw [hR.2.2.1 c (by omega) j hj]
            have : rdW d6 (flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j) =
                rdW sA (flagBasePtr + c * FLAG_CYCLE_STRIDE + 8 * j) := by unfold rdW MachineState.getMem; rw [hmd6]
            rw [this]; exact hprevA c hc j hj
          · have hR_res := hR.2.2.2.2
            split_ifs at hR_res with hR_cond
            · split_ifs with hgoal
              · refine ⟨hR_res.1, ?_, hR_res.2⟩
                have hft_d6 : FlagTableMem d6 (flagBasePtr + done * FLAG_CYCLE_STRIDE) m polyLow a0 := by
                  intro j hj; unfold rdW MachineState.getMem; rw [hmd6]; exact hresA.2 j hj
                intro j hj
                have heq0 := hR.2.2.1 done (by omega) (2 * j) (by omega)
                have heq1 := hR.2.2.1 done (by omega) (2 * j + 1) (by omega)
                have hpair := hft_d6 j hj
                have haddr0 : flagBasePtr + done * FLAG_CYCLE_STRIDE + 16 * j =
                    flagBasePtr + done * FLAG_CYCLE_STRIDE + 8 * (2 * j) := by omega
                have haddr1 : flagBasePtr + done * FLAG_CYCLE_STRIDE + 16 * j + 8 =
                    flagBasePtr + done * FLAG_CYCLE_STRIDE + 8 * (2 * j + 1) := by omega
                dsimp only
                rw [haddr1, haddr0, heq0, heq1, ← haddr0, ← haddr1]
                exact hpair
              · exact absurd ⟨ha0, hR_cond⟩ hgoal
            · split_ifs with hgoal
              · exact absurd hgoal.2 hR_cond
              · exact hR_res
    obtain ⟨contFun, hContSpec⟩ := Classical.axiomOfChoice hcont
    let runAll : List (BitVec 64 × BitVec 64) → State × Nat × Nat
      | [] => (st, 0, 0)
      | p :: ps =>
        let r1 := runOne p; let r2 := contFun p ps
        (r2.1, 4 + r1.2.1 + r2.2.1, 4 + r1.2.2 + r2.2.2)
    refine ⟨runAll, ?_, fun ps hlen => ?_⟩
    · have hpairCps : RandCps image (some regions) st
          ((fun p => ((runOne p).1, 4 + (runOne p).2.1, 4 + (runOne p).2.2)) <$>
            (do let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                pure (r0, r1)))
          (20 * m + 32) (20 * m + 32) :=
        (randCps_det_pre rCallPre hOneCps).mono (by omega) (by omega)
      have hbind := randCps_bind_map hpairCps (fun p _ => (hContSpec p).1)
      have hmap_eq :
          ((fun q : (BitVec 64 × BitVec 64) × List (BitVec 64 × BitVec 64) =>
              ((contFun q.1 q.2).1, 4 + (runOne q.1).2.1 + (contFun q.1 q.2).2.1,
               4 + (runOne q.1).2.2 + (contFun q.1 q.2).2.2)) <$>
            (do let p ← (do let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                            let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                            pure (r0, r1))
                let ps ← drawFlagPairs r
                pure (p, ps))) =
          (runAll <$> drawFlagPairs (r + 1)) := by
        conv_rhs => rw [drawFlagPairs]
        simp only [bind_assoc, pure_bind, map_bind, map_pure]
        rfl
      rw [hmap_eq] at hbind
      have hstep_le : (20 * m + 32) + (r * (20 * m + 38) + 14) ≤ (r + 1) * (20 * m + 38) + 8 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact hbind.mono hstep_le hstep_le
    · cases ps with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons p rest =>
        have hlen_r : rest.length = r := by simp only [List.length_cons] at hlen; omega
        have hC := (hContSpec p).2 rest hlen_r
        dsimp only [runAll]
        refine ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, ?_⟩
        exact flagSampleAll_cons_post
          (f := fun q : BitVec 64 × BitVec 64 => (q.1.toNat + q.2.toNat * 2 ^ 64) % 2 ^ m)
          (P := fun idx a => FlagTableMem (contFun p rest).1 (flagBasePtr + idx * FLAG_CYCLE_STRIDE) m polyLow a)
          (Q := (contFun p rest).1.getReg .x10 = 1#64)
          (R := (contFun p rest).1.getReg .x10 = 0#64)
          p rest hlen hlen_r hC.2.2.2.2

/-- **Exact `RandCps` Specification of `flagSampleAllCode`:**
Draws `nCycles` independent `(BitVec 64 × BitVec 64)` pairs (`nCycles ≤ 3`), sampling
`α_c = (r0 + r1 * 2^64) % 2^m` for `c = 0..nCycles-1`:
- If ALL `α_c ≠ 0`, returns `a0 = 1#64` with exact `FlagTableMem sf (flagBasePtr + c * 0x800) m polyLow α_c`
  for every `c < nCycles`!
- If ANY `α_c = 0` (`Pr ≤ nCycles * 2^{-m}`), returns `a0 = 0#64` cleanly! -/
theorem flagSampleAll_spec {regions : MemoryRegions} {image : Image}
    {myBase flagSampleBase flagBasePtr m polyLow nCycles savePtr ret : Nat} {s : State}
    (hslice : SliceAt image myBase (flagSampleAllCode myBase flagSampleBase))
    (hFlag : SliceAt image flagSampleBase flagSampleTableCode)
    (hBaseSmall : myBase < 2 ^ 17 ∧ flagSampleBase < 2 ^ 17)
    (hFlagBuf : ∀ c, c < nCycles → BufOk regions image (flagBasePtr + c * FLAG_CYCLE_STRIDE) (2 * m) true)
    (hFlagEnd : flagBasePtr + nCycles * FLAG_CYCLE_STRIDE < 2 ^ 64)
    (hSave : BufOk regions image savePtr 6 true)
    (hDisjSave : savePtr + 48 ≤ flagBasePtr ∨ flagBasePtr + nCycles * FLAG_CYCLE_STRIDE ≤ savePtr)
    (hm40 : 40 ≤ m) (hm65 : m ≤ 65) (hpoly : polyLow < 2 ^ 30) (hCycLe : nCycles ≤ 3)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt myBase) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 flagBasePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 polyLow)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 nCycles)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 savePtr) :
    ∃ (run : List (BitVec 64 × BitVec 64) → State × Nat × Nat),
      RandCps image (some regions) s (run <$> drawFlagPairs nCycles)
        (nCycles * (20 * m + 38) + 20) (nCycles * (20 * m + 38) + 20) ∧
      ∀ (ps : List (BitVec 64 × BitVec 64)) (hlen : ps.length = nCycles),
        let sf := (run ps).1
        let alphas := ps.map fun p => (p.1.toNat + p.2.toNat * 2 ^ 64) % 2 ^ m
        sf.pc = pcAt ret ∧
        MemExcept s sf (fun a =>
          (flagBasePtr ≤ a ∧ a < flagBasePtr + nCycles * FLAG_CYCLE_STRIDE) ∨
          (savePtr ≤ a ∧ a < savePtr + 48)) ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
        (if ∀ c (hc : c < nCycles), alphas[c]'(by rw [List.length_map, hlen]; exact hc) ≠ 0 then
            sf.getReg .x10 = 1#64 ∧
            ∀ c (hc : c < nCycles),
              FlagTableMem sf (flagBasePtr + c * FLAG_CYCLE_STRIDE) m polyLow
                (alphas[c]'(by rw [List.length_map, hlen]; exact hc))
         else sf.getReg .x10 = 0#64) := by
  obtain ⟨v6, rv6, hpc6, hmo6, hsav6, hoth6, hx8_6, hx9_6, hx18_6, hx19_6, hx20_6⟩ :=
    flagSampleAll_prologue (regions := regions) hslice hSave hCycLe hpc hx10 hx11 hx12 hx13 hx14
  have hme6 : MemExcept s v6 (fun a =>
      (flagBasePtr ≤ a ∧ a < flagBasePtr + nCycles * FLAG_CYCLE_STRIDE) ∨
      (savePtr ≤ a ∧ a < savePtr + 48)) :=
    MemExcept.of_memOnlyIn hmo6 fun _ h1 h2 => Or.inr ⟨h1, h2⟩
  obtain ⟨runR, hCpsR, hSpecR⟩ :=
    flagSampleAll_loop (regions := regions) hslice hFlag hBaseSmall hFlagBuf hFlagEnd hSave hDisjSave
      hm40 hm65 hpoly hCycLe hret hra nCycles 0 v6 (Nat.zero_add _) hpc6 hme6 hsav6 hoth6
      hx8_6 hx9_6 hx18_6 hx19_6 hx20_6
  refine ⟨fun ps => ((runR ps).1, 12 + (runR ps).2.1, 12 + (runR ps).2.2), ?_, fun ps hlen => ?_⟩
  · exact (randCps_det_pre rv6 hCpsR).mono (by omega) (by omega)
  · have hR := hSpecR ps hlen
    refine ⟨hR.1, hR.2.1, hR.2.2.2.1, ?_⟩
    have hres := hR.2.2.2.2
    split_ifs at hres ⊢ with h
    · exact ⟨hres.1, fun c hc => by have hc_mem := hres.2 c hc; rw [Nat.zero_add] at hc_mem; exact hc_mem⟩
    · exact hres

end Submission.Tower
