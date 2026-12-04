import RiscvCandidate.ProgramDivSeedHead

namespace HermiteSVP.RiscvCandidate.PackedDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
open ProgramDivSeed (pcSet regZero regSetReg ordinary_load wordLess wordNat)

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private inductive Dispatch where
  | wideDivisor
  | wideNumerator
  | packed

private def dispatchInstructions (path : Dispatch) : List Instr :=
  [.LD .x5 .x18 8, .ADDI .x6 .x0 2, .BLTU .x6 .x5 16] ++
    match path with
    | .wideDivisor => [.JAL .x0 244]
    | .wideNumerator => [.ADDI .x7 .x0 64, .BLTU .x7 .x20 156]
    | .packed => [.ADDI .x7 .x0 64, .BLTU .x7 .x20 156, .JAL .x0 8]

private def dispatchPositions (path : Dispatch) : List Nat :=
  match path with
  | .wideDivisor => [1001,1002,1003,1007]
  | .wideNumerator => [1001,1002,1003,1004,1005]
  | .packed => [1001,1002,1003,1004,1005,1006]

private def dispatchTarget (path : Dispatch) : Nat :=
  match path with
  | .packed => 1008
  | .wideNumerator => 1044
  | .wideDivisor => 1068

private def dispatchD : Dispatch → Bool
  | .wideDivisor => true
  | _ => false

private def dispatchN : Dispatch → Bool
  | .packed => false
  | _ => true

private def dispatchEnd (s : State) (path : Dispatch) : State :=
  (dispatchInstructions path).foldl execInstrBr s

private theorem dispatch_cmp {n d : Nat} (nRoom : n ≤ 256) (dRoom : d ≤ 256) :
    (2#64).ult (BitVec.ofNat 64 d) = decide (2<d) ∧
    (64#64).ult (BitVec.ofNat 64 (32*n)) = decide (2<n) := by
  refine ⟨wordLess (by decide) dRoom,?_⟩
  have exactCount := wordNat (show 32*n < 2^64 by omega)
  unfold BitVec.ult
  rw [exactCount]
  change decide (64<32*n) = decide (2<n)
  congr 1
  apply propext
  omega

private theorem dispatch_fields (s : State) (path : Dispatch)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1001))
    (cmpD : (2#64).ult (s.getMem (s.getReg .x18+8#64)) =
      dispatchD path)
    (cmpN : (64#64).ult (s.getReg .x20) =
      dispatchN path ∨ path=.wideDivisor) :
    (dispatchEnd s path).pc = BitVec.ofNat 64 (4096+4*dispatchTarget path) ∧
    (dispatchEnd s path).getReg .x5 = s.getMem (s.getReg .x18+8) ∧
    (dispatchEnd s path).getReg .x6 = 2#64 ∧
    (path=.packed → (dispatchEnd s path).getReg .x7 = 64#64) ∧
    (∀ reg, reg≠.x5 → reg≠.x6 → reg≠.x7 → (dispatchEnd s path).getReg reg = s.getReg reg) ∧
    (∀ address, (dispatchEnd s path).getMem address = s.getMem address) := by
  cases path
  case wideDivisor =>
    simp [dispatchEnd,dispatchInstructions,dispatchTarget,execInstrBr,regSetReg,regZero,pcSet,pc,
      MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
      MachineState.pc_setReg,signExtend12,signExtend13,signExtend21,cmpD,dispatchD]
    intro reg h5 h6 h7
    simp [h5,h6]
  all_goals
    rcases cmpN with cmpN | h <;> try contradiction
    simp [dispatchEnd,dispatchInstructions,dispatchTarget,execInstrBr,regSetReg,regZero,pcSet,pc,
      MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
      MachineState.pc_setReg,signExtend12,signExtend13,signExtend21,cmpD,cmpN,dispatchD,dispatchN]
    intro reg h5 h6 h7
    simp [h5,h6,h7]

private theorem run_dispatch (s : State) (path : Dispatch)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1001))
    (cmpD : (2#64).ult (s.getMem (s.getReg .x18+8#64)) =
      dispatchD path)
    (cmpN : (64#64).ult (s.getReg .x20) =
      dispatchN path ∨ path=.wideDivisor)
    (safe : SlotSafe (s.getReg .x18)) :
    Runs Program.image s (dispatchEnd s path) (dispatchInstructions path).length (dispatchInstructions path).length := by
  have actualCmpN : path ≠ .wideDivisor →
      (64#64).ult (s.getReg .x20) = dispatchN path := by
    intro notWide
    exact cmpN.resolve_right notWide
  apply run_path (dispatchInstructions path) (dispatchPositions path) s (by cases path <;> rfl)
  · intro i; cases path <;> fin_cases i <;> rfl
  · intro i
    cases path
    · fin_cases i <;> simp [dispatchPositions,dispatchInstructions,execInstrBr,regSetReg,
        regZero,pcSet,pc,cmpD,MachineState.getReg_setPC,MachineState.getMem_setPC,
        MachineState.getMem_setReg,MachineState.pc_setReg,signExtend12,signExtend13,dispatchD]
    all_goals
      have cls := actualCmpN (by intro h; contradiction)
      fin_cases i <;>
        simp [dispatchPositions,dispatchInstructions,execInstrBr,regSetReg,regZero,pcSet,pc,cmpD,cls,
          MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
          MachineState.pc_setReg,signExtend12,signExtend13,dispatchD,dispatchN]
  · intro i; cases path <;> fin_cases i <;> norm_num [dispatchPositions]
  · intro i; cases path <;> fin_cases i <;> try rfl
    all_goals exact ordinary_load s .x5 .x18 8 (slotWord_access safe 1 (by decide))
  · intro i; cases path <;> fin_cases i <;> rfl

structure DispatchResult (entry ready : State) (numLength denLength : Nat) : Prop where
  pc : ready.pc = BitVec.ofNat 64 (4096+4*(if 2<denLength then 1068 else if 2<numLength then 1044 else 1008))
  denLengthReg : ready.getReg .x5 = BitVec.ofNat 64 denLength
  denLimit : ready.getReg .x6 = 2#64
  numLimit : denLength≤2 ∧ numLength≤2 → ready.getReg .x7 = 64#64
  preserved : ∀ reg, reg≠.x5 → reg≠.x6 → reg≠.x7 → ready.getReg reg = entry.getReg reg
  memory : ∀ address, ready.getMem address = entry.getMem address

theorem run_selector (entry : State) (numLength denLength : Nat)
    (pc : entry.pc = BitVec.ofNat 64 (4096+4*1001))
    (counter : entry.getReg .x20 = BitVec.ofNat 64 (32*numLength))
    (denLengthMem : entry.getMem (entry.getReg .x18+8#64) = BitVec.ofNat 64 denLength)
    (numRoom : numLength≤256) (denRoom : denLength≤256)
    (safe : SlotSafe (entry.getReg .x18)) :
    ∃ ready steps, Runs Program.image entry ready steps steps ∧ steps ≤ (if 2<denLength then 4 else if 2<numLength then 5 else 6) ∧
      DispatchResult entry ready numLength denLength := by
  let path : Dispatch := if 2<denLength then .wideDivisor
    else if 2<numLength then .wideNumerator else .packed
  have compare := dispatch_cmp numRoom denRoom
  have cmpD : (2#64).ult (entry.getMem (entry.getReg .x18+8#64)) = dispatchD path := by
    rw [denLengthMem,compare.1]
    by_cases wideD : 2<denLength <;> by_cases wideN : 2<numLength <;> simp [path,wideD,wideN,dispatchD]
  have cmpN : (64#64).ult (entry.getReg .x20) = dispatchN path ∨ path=.wideDivisor := by
    rw [counter,compare.2]
    by_cases wideD : 2<denLength <;> by_cases wideN : 2<numLength <;> simp [path,wideD,wideN,dispatchN]
  obtain ⟨nextPc,nextD,nextLimitD,nextLimitN,regs,mem⟩ := dispatch_fields entry path pc cmpD cmpN
  have equal : dispatchTarget path = if 2<denLength then 1068 else if 2<numLength then 1044 else 1008 := by
    by_cases wideD : 2<denLength <;> by_cases wideN : 2<numLength <;>
      simp [path,wideD,wideN,dispatchTarget,not_le.mpr,not_lt.mp]
  have packed : denLength≤2 ∧ numLength≤2 → path=.packed := by
    rintro ⟨d,n⟩
    simp [path,not_lt.mpr d,not_lt.mpr n]
  refine ⟨_,_,run_dispatch entry path pc cmpD cmpN safe,?_,?_,nextD.trans denLengthMem,nextLimitD,
    fun h => nextLimitN (packed h),regs,mem⟩
  · by_cases wideD : 2<denLength <;> by_cases wideN : 2<numLength <;>
      simp [path,wideD,wideN,dispatchInstructions,not_le.mpr,not_lt.mp]
  · rwa [equal] at nextPc

/-- Route a two-limb divisor with a longer numerator to the normalized estimate. -/
theorem run_rejectSingleLimb (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*1044)) (notSingle : state.getReg .x5 ≠ 1#64) :
    ∃ ready, Runs Program.image state ready 2 2 ∧
      ready.pc = BitVec.ofNat 64 (4096+4*1068) ∧
      (∀ reg, reg≠.x6 → ready.getReg reg = state.getReg reg) ∧
      (∀ address, ready.getMem address=state.getMem address) := by
  let instrs := [Instr.ADDI .x6 .x0 1,.BNE .x5 .x6 92]
  have run : Runs Program.image state (instrs.foldl execInstrBr state) 2 2 := by
    apply run_path instrs [1044,1045] state rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [instrs,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  refine ⟨_,run,?_,?_,?_⟩
  · simp [instrs,execInstrBr,regSetReg,regZero,pcSet,pc,MachineState.getReg_setPC,signExtend12,
      signExtend13,bne_iff_ne,notSingle]
  · intro reg h6
    simp [instrs,execInstrBr,regSetReg,regZero,MachineState.getReg_setPC,h6,bne_iff_ne,signExtend12,notSingle]
  · intro address
    simp [instrs,execInstrBr,regSetReg,regZero,MachineState.getReg_setPC,
      MachineState.getMem_setPC,MachineState.getMem_setReg,bne_iff_ne,signExtend12,notSingle]

end HermiteSVP.RiscvCandidate.PackedDivision
