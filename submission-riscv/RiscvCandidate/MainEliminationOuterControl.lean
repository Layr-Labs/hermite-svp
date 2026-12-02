import RiscvCandidate.MainEliminationColumn
import RiscvCandidate.FoldProjection

/-! Entry, last-column decision, and back edge of the Bareiss outer loop. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Elimination

inductive OuterBlock | begin | decision | advance | finish deriving DecidableEq

def outerIndex : OuterBlock → Nat
  | .begin => 81 | .decision => 113 | .advance => 167 | .finish => 169

def outerInstructions : OuterBlock → List Instr
  | .begin => [.ADDI .x19 .x0 0]
  | .decision => [.ADDI .x20 .x19 1, .BGEU .x20 .x18 220]
  | .advance => [.ADDI .x19 .x19 1, .JAL .x0 2096808]
  | .finish => [.ADDI .x19 .x0 1, .LUI .x23 7, .ADDI .x23 .x23 3432]

def outerEnd (phase : OuterBlock) (state : State) : State :=
  (outerInstructions phase).foldl execInstrBr state

theorem run_outerBlock (phase : OuterBlock) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*outerIndex phase)) :
    Runs Program.image state (outerEnd phase state)
      (outerInstructions phase).length (outerInstructions phase).length := by
  apply run_path (outerInstructions phase)
    ((List.range (outerInstructions phase).length).map (outerIndex phase+·)) state (by simp)
  · intro index; cases phase <;> fin_cases index <;> rfl
  · intro index; cases phase <;> fin_cases index <;>
      simp [outerInstructions,outerIndex,execInstrBr,MachineState.setPC,pc]
  · intro index; cases phase <;> fin_cases index <;> decide
  · intro index; cases phase <;> fin_cases index <;> rfl
  · intro index; cases phase <;> fin_cases index <;> rfl

private theorem reg_set (state : State) (dst reg : Reg) (word : BitVec 64) :
    (state.setReg dst word).getReg reg =
      if reg = .x0 then 0 else if reg = dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg,MachineState.getReg]
private theorem reg_pc (state : State) (word : BitVec 64) (reg : Reg) :
    (state.setPC word).getReg reg = state.getReg reg := rfl
private theorem reg_zero (state : State) : state.getReg .x0 = 0#64 := rfl
private theorem mem_set (state : State) (dst : Reg) (word address : BitVec 64) :
    (state.setReg dst word).getMem address = state.getMem address := by
  cases dst <;> rfl
private theorem mem_pc (state : State) (word address : BitVec 64) :
    (state.setPC word).getMem address = state.getMem address := rfl

def outerRegisters : OuterBlock → List Reg
  | .begin | .advance => [.x19] | .decision => [.x20] | .finish => [.x19,.x23]

private theorem mem_addi (state : State) (dst src : Reg) (imm : BitVec 12) (address : BitVec 64) :
    (execInstrBr state (.ADDI dst src imm)).getMem address=state.getMem address := by
  change ((state.setReg dst (state.getReg src+signExtend12 imm)).setPC _).getMem address=_
  rw [mem_pc,mem_set]
private theorem mem_lui (state : State) (dst : Reg) (imm : BitVec 20) (address : BitVec 64) :
    (execInstrBr state (.LUI dst imm)).getMem address=state.getMem address := by
  change ((state.setReg dst _).setPC _).getMem address=_
  rw [mem_pc,mem_set]
private theorem mem_jal (state : State) (dst : Reg) (imm : BitVec 21) (address : BitVec 64) :
    (execInstrBr state (.JAL dst imm)).getMem address=state.getMem address := by
  change ((state.setReg dst _).setPC _).getMem address=_
  rw [mem_pc,mem_set]
private theorem mem_branch (state : State) (test : Bool) (yes no address : BitVec 64) :
    (if ¬test then state.setPC yes else state.setPC no).getMem address=state.getMem address := by
  split <;> rfl
private theorem mem_bgeu (state : State) (lhs rhs : Reg) (imm : BitVec 13) (address : BitVec 64) :
    (execInstrBr state (.BGEU lhs rhs imm)).getMem address=state.getMem address :=
  mem_branch state ((state.getReg lhs).ult (state.getReg rhs)) _ _ address

private def memorySafe : Instr → Prop
  | .ADDI .. | .LUI .. | .JAL .. | .BGEU .. => True
  | _ => False
private theorem safeInstruction_mem (instruction : Instr) (safe : memorySafe instruction)
    (state : State) (address : BitVec 64) :
    (execInstrBr state instruction).getMem address=state.getMem address := by
  cases instruction <;> simp only [memorySafe] at safe
  all_goals try contradiction
  case ADDI dst src imm => exact mem_addi state dst src imm address
  case LUI dst imm => exact mem_lui state dst imm address
  case JAL dst imm => exact mem_jal state dst imm address
  case BGEU lhs rhs imm => exact mem_bgeu state lhs rhs imm address

private def registerSafe (reg : Reg) : Instr → Prop
  | .ADDI dst .. | .LUI dst .. | .JAL dst .. => reg≠dst
  | .BGEU .. => True
  | _ => False
private theorem reg_branch (state : State) (test : Bool) (yes no : BitVec 64) (reg : Reg) :
    (if ¬test then state.setPC yes else state.setPC no).getReg reg=state.getReg reg := by
  split <;> rfl
private theorem safeInstruction_reg (instruction : Instr) (reg : Reg) (nz : reg≠.x0)
    (safe : registerSafe reg instruction) (state : State) :
    (execInstrBr state instruction).getReg reg=state.getReg reg := by
  cases instruction <;> simp only [registerSafe] at safe
  all_goals try contradiction
  case ADDI dst src imm => simp only [execInstrBr,reg_pc,reg_set,nz,safe,ite_false]
  case LUI dst imm => simp only [execInstrBr,reg_pc,reg_set,nz,safe,ite_false]
  case JAL dst imm => simp only [execInstrBr,reg_pc,reg_set,nz,safe,ite_false]
  case BGEU lhs rhs imm => exact reg_branch state ((state.getReg lhs).ult (state.getReg rhs)) _ _ reg

private theorem outerInstructions_memorySafe (phase : OuterBlock) (instruction : Instr)
    (member : instruction∈outerInstructions phase) : memorySafe instruction := by
  cases phase <;> simp only [outerInstructions,List.mem_cons,List.not_mem_nil] at member
  all_goals rcases member with rfl | rest
  all_goals try contradiction
  all_goals try (rcases rest with rfl | rest)
  all_goals try contradiction
  all_goals try (rcases rest with rfl | rest)
  all_goals try contradiction
  all_goals trivial

private theorem outerInstructions_registerSafe (phase : OuterBlock) (instruction : Instr) (reg : Reg)
    (nz : reg≠.x0) (outside : reg∉outerRegisters phase)
    (member : instruction∈outerInstructions phase) : registerSafe reg instruction := by
  cases phase <;> simp only [outerInstructions,List.mem_cons,List.not_mem_nil] at member
  all_goals rcases member with rfl | rest
  all_goals try contradiction
  all_goals try (rcases rest with rfl | rest)
  all_goals try contradiction
  all_goals try (rcases rest with rfl | rest)
  all_goals try contradiction
  all_goals simp_all only [outerRegisters,List.mem_cons,List.not_mem_nil,not_or,registerSafe]
  all_goals first | exact outside.1 | exact outside.2.1 | exact nz | trivial

theorem outerEnd_effect (phase : OuterBlock) (state : State) :
    LoopEffect state (outerEnd phase state) (outerRegisters phase) [] := by
  constructor
  · intro reg saved outside
    have nz : reg≠.x0 := by intro equal;subst reg;simpa [MainRegister] using saved
    exact foldl_projection execInstrBr (fun state=>state.getReg reg) (outerInstructions phase) state
      (fun instruction member current=>safeInstruction_reg instruction reg nz
        (outerInstructions_registerSafe phase instruction reg nz outside member) current)
  · intro index inside outside offset room
    exact foldl_projection execInstrBr (fun state=>state.getMem (workSlot index+BitVec.ofNat 64 offset))
      (outerInstructions phase) state (fun instruction member current=>safeInstruction_mem instruction
        (outerInstructions_memorySafe phase instruction member) current _)

theorem outerBegin_fields (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*81)) :
    (outerEnd .begin state).pc = BitVec.ofNat 64 (4096+4*82) ∧
    (outerEnd .begin state).getReg .x19 = 0#64 := by
  simp [outerEnd,outerInstructions,execInstrBr,MachineState.setPC,
    MachineState.getReg,MachineState.setReg,signExtend12,pc]

theorem outerAdvance_fields (state : State) (k : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*167))
    (pivot : state.getReg .x19 = BitVec.ofNat 64 k) :
    (outerEnd .advance state).pc = BitVec.ofNat 64 (4096+4*82) ∧
    (outerEnd .advance state).getReg .x19 = BitVec.ofNat 64 (k+1) := by
  simp only [outerEnd,outerInstructions,List.foldl_cons,List.foldl_nil,
    execInstrBr,reg_pc,reg_set,reg_zero,reduceCtorEq,↓reduceIte,
    MachineState.setPC,pivot,pc]
  constructor
  · rfl
  · change BitVec.ofNat 64 k + BitVec.ofNat 64 1 = _
    rw [← BitVec.ofNat_add]

theorem outerFinish_fields (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*169)) :
    (outerEnd .finish state).pc = BitVec.ofNat 64 (4096+4*172) ∧
    (outerEnd .finish state).getReg .x19 = 1#64 ∧
    (outerEnd .finish state).getReg .x23 = BitVec.ofNat 64 28008 := by
  simp only [outerEnd,outerInstructions,List.foldl_cons,List.foldl_nil,
    execInstrBr,reg_pc,reg_set,reg_zero,reduceCtorEq,↓reduceIte,
    MachineState.setPC,pc]
  refine ⟨rfl,rfl,?_⟩
  simp [MachineState.getReg, MachineState.setReg, signExtend12]

theorem outerDecision_fields (state : State) (n k : Nat) (nle : n ≤ 8) (kle : k ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*113))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (pivot : state.getReg .x19 = BitVec.ofNat 64 k) :
    (outerEnd .decision state).pc =
      BitVec.ofNat 64 (4096+4*(if k+1<n then 115 else 169)) ∧
    (outerEnd .decision state).getReg .x20 = BitVec.ofNat 64 (k+1) := by
  have test : (state.getReg .x19+1#64).ult (state.getReg .x18) = decide (k+1<n) := by
    rw [dimension,pivot]
    change (BitVec.ofNat 64 k+BitVec.ofNat 64 1).ult (BitVec.ofNat 64 n) = _
    rw [← BitVec.ofNat_add]
    simp only [BitVec.ult,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show k+1<2^64 by omega),
      Nat.mod_eq_of_lt (show n<2^64 by omega)]
  have increment : state.getReg .x19+1#64 = BitVec.ofNat 64 (k+1) := by
    rw [pivot]; exact (BitVec.ofNat_add k 1).symm
  simp only [outerEnd,outerInstructions,List.foldl_cons,List.foldl_nil,
    execInstrBr,reg_pc,reg_set,reg_zero,reduceCtorEq,↓reduceIte] at *
  by_cases again : k+1<n <;>
    simp_all [MachineState.setPC,MachineState.getReg,MachineState.setReg,
      signExtend12,signExtend13] <;> split_ifs <;> first | omega | rfl

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
