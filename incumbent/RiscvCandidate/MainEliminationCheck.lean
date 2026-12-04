import RiscvCandidate.MainElimination
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
namespace Elimination
def checkInstructions : List Instr :=
  [.SLLI .x5 .x20 12,.LUI .x15 448,.ADD .x5 .x5 .x15,.LD .x6 .x5 8,
   .BEQ .x6 .x0 1672,.LD .x6 .x5 0,.BNE .x6 .x0 1664,.ADDI .x20 .x19 0]
def checkEnd (state : State) : State := checkInstructions.foldl execInstrBr state

theorem run_check (state : State) (k : Nat) (pivot : Int)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*92))
    (counter : state.getReg .x20=BitVec.ofNat 64 (k+1))
    (stored : StoresInt state (determinantSlot (k+1)) pivot) (positive : 0<pivot)
    (safe : SlotSafe (determinantSlot (k+1))) :
    Runs Program.image state (checkEnd state) 8 8 := by
  have address : state.regs .x20 <<< 12 + 1835008#64=determinantSlot (k+1) := by
    change (state.getReg .x20 <<< 12)+BitVec.ofNat 64 Program.determinantsBase=_
    rw [counter]
    exact indexedAddress_calc _ _
  have header := stored.positive_headers positive
  have sign : state.mem (state.regs .x20 <<< 12 + 1835008#64)=0#64 := by
    rw [address];exact header.1
  have count : state.mem (state.regs .x20 <<< 12 + 1835008#64 + 8#64)≠0#64 := by
    rw [address];exact header.2
  have access0 : accessValid (state.regs .x20 <<< 12 + 1835008#64) 8=true := by
    rw [address]
    simpa only [wordAddress,Nat.mul_zero,BitVec.add_zero] using slotWord_access safe 0 (by decide)
  have access8 : accessValid (state.regs .x20 <<< 12 + 1835008#64 + 8#64) 8=true := by
    rw [address]
    exact slotWord_access safe 1 (by decide)
  apply run_path checkInstructions [92,93,94,95,96,97,98,99] state rfl
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;>
      simp [checkInstructions,execInstrBr,MachineState.setReg,MachineState.getReg,MachineState.setPC,
        MachineState.getMem,pc,sign,count,signExtend12]
  · intro i;fin_cases i <;> decide
  · intro i;fin_cases i <;>
      simp [checkInstructions,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,MachineState.setReg,MachineState.getReg,MachineState.setPC,MachineState.getMem,
      sign,count,signExtend12,access0,access8]
  · intro i;fin_cases i <;> rfl

theorem checkEnd_fields (state : State) (k : Nat) (pivot : Int)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*92))
    (counter : state.getReg .x20=BitVec.ofNat 64 (k+1))
    (stored : StoresInt state (determinantSlot (k+1)) pivot) (positive : 0<pivot) :
    (checkEnd state).pc=BitVec.ofNat 64 (4096+4*100) ∧
    (checkEnd state).getReg .x20=state.getReg .x19 ∧
    (∀ address,(checkEnd state).getMem address=state.getMem address) ∧
    (∀ reg : Reg,reg≠.x5 → reg≠.x6 → reg≠.x15 → reg≠.x20 →
      (checkEnd state).getReg reg=state.getReg reg) := by
  have address : state.regs .x20 <<< 12 + 1835008#64=determinantSlot (k+1) := by
    change (state.getReg .x20 <<< 12)+BitVec.ofNat 64 Program.determinantsBase=_
    rw [counter]
    exact indexedAddress_calc _ _
  have header := stored.positive_headers positive
  have sign : state.mem (state.regs .x20 <<< 12 + 1835008#64)=0#64 := by
    rw [address];exact header.1
  have count : state.mem (state.regs .x20 <<< 12 + 1835008#64 + 8#64)≠0#64 := by
    rw [address];exact header.2
  refine ⟨?_,?_,?_,?_⟩
  · simp [checkEnd,checkInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.getMem,pc,sign,count,signExtend12]
  · simp [checkEnd,checkInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.getMem,pc,sign,count,signExtend12]
  · intro address
    simp [checkEnd,checkInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.getMem,pc,sign,count,signExtend12]
  · intro reg h5 h6 h15 h20
    cases reg <;> simp_all [checkEnd,checkInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.getMem,signExtend12]

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
