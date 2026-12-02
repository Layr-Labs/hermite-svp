import RiscvCandidate.ProgramDivInplacePair

namespace HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize
open ProgramDivSeed (wordZero ordinary_load ordinary_store regSetReg regSetMem memSetMem regZero pcSet)

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

private def headerPrefix : List Instr :=
  [.ADDI .x10 .x11 0, .LD .x6 .x12 8, .SD .x10 .x6 8, .ADDI .x5 .x0 0,
   .ADDI .x7 .x10 0, .ADDI .x8 .x12 0, .ADDI .x9 .x0 0]
private def headerInstructions : List Instr := headerPrefix ++ [.BEQ .x6 .x0 52]

def headerEnd (state : State) : State :=
  headerInstructions.foldl execInstrBr state

theorem run_header (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*950))
    (remainderSafe : SlotSafe (state.getReg .x11))
    (divisorSafe : SlotSafe (state.getReg .x12)) :
    Runs Program.image state (headerEnd state) 8 8 := by
  apply run_path headerInstructions [950,951,952,953,954,955,956,957] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [headerInstructions,headerPrefix,execInstrBr,MachineState.pc_setReg,MachineState.pc_setMem,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    · apply ordinary_load _ .x6 .x12 8
      simpa [headerInstructions,headerPrefix,execInstrBr,MachineState.getReg_setPC,
        regSetReg,signExtend12,wordAddress] using slotWord_access divisorSafe 1 (by decide)
    · apply ordinary_store _ .x10 .x6 8
      simpa [headerInstructions,headerPrefix,execInstrBr,MachineState.getReg_setPC,
        regSetReg,signExtend12,wordAddress] using slotWord_access remainderSafe 1 (by decide)
  · intro i; fin_cases i <;> rfl

private theorem header_branch (state : State) :
    execInstrBr state (.BEQ .x6 .x0 52) =
      state.setPC (state.pc + (if state.getReg .x6 = 0#64 then 52 else 4)) := by
  by_cases zero : state.getReg .x6 = 0#64 <;>
    simp [execInstrBr,regZero,beq_iff_eq,zero,signExtend13]

theorem header_fields (state : State) (count : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*950))
    (length : state.getMem (state.getReg .x12 + 8) = BitVec.ofNat 64 count)
    (capacity : count ≤ 256) :
    (headerEnd state).pc = BitVec.ofNat 64 (4096+4*(if count=0 then 970 else 958)) ∧
    (headerEnd state).getReg .x6 = BitVec.ofNat 64 count ∧
    (headerEnd state).getReg .x10 = state.getReg .x11 ∧
    (headerEnd state).getReg .x7 = state.getReg .x11 ∧
    (headerEnd state).getReg .x8 = state.getReg .x12 ∧
    (headerEnd state).getReg .x9 = 0 ∧ Preserved state (headerEnd state) ∧
    (∀ address, (headerEnd state).getMem address =
      if address = state.getReg .x11 + 8 then BitVec.ofNat 64 count else state.getMem address) := by
  have zero : BitVec.ofNat 64 count = 0#64 ↔ count = 0 := wordZero capacity
  have countWord : state.getMem (state.getReg .x12 + 8#64) = BitVec.ofNat 64 count := length
  have off0 : signExtend12 0#12 = 0#64 := by decide
  have off8 : signExtend12 8#12 = 8#64 := by decide
  simp only [headerEnd,headerInstructions,List.foldl_append,List.foldl_cons,List.foldl_nil,
    header_branch,MachineState.getReg_setPC,MachineState.getMem_setPC,pcSet]
  by_cases empty : count = 0 <;>
    simp [headerPrefix,execInstrBr,regSetMem,regSetReg,memSetMem,regZero,pcSet,
      MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
      MachineState.pc_setMem,MachineState.pc_setReg,off0,off8,countWord,zero,empty,pc,Preserved]
  all_goals
    intro reg member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


def normalizeCallEnd (state : State) : State := execInstrBr state (.JAL .x1 (-1672))
def jumpBitEnd (state : State) : State := execInstrBr state (.JAL .x0 (-320))

theorem run_normalizeCall (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*970)) :
    Runs Program.image state (normalizeCallEnd state) 1 1 :=
  Runs.ordinary (fetch_of_code Program.image state 970 _ (by decide) pc (by rfl)) (by rfl)

theorem run_jumpBit (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*971)) :
    Runs Program.image state (jumpBitEnd state) 1 1 :=
  Runs.ordinary (fetch_of_code Program.image state 971 _ (by decide) pc (by rfl)) (by rfl)

theorem normalizeCall_fields (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*970)) :
    (normalizeCallEnd state).pc = BitVec.ofNat 64 (4096+4*552) ∧
    (normalizeCallEnd state).getReg .x1 = BitVec.ofNat 64 (4096+4*971) ∧
    (∀ reg, reg ≠ .x1 → (normalizeCallEnd state).getReg reg = state.getReg reg) ∧
    (∀ address, (normalizeCallEnd state).getMem address = state.getMem address) := by
  simp [normalizeCallEnd,execInstrBr,regSetReg,pcSet,MachineState.getReg_setPC,
    MachineState.pc_setReg,MachineState.getMem_setPC,MachineState.getMem_setReg,signExtend21,pc]
  intro reg different equal
  exact (different equal).elim

theorem jumpBit_fields (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*971)) :
    (jumpBitEnd state).pc = BitVec.ofNat 64 (4096+4*891) ∧
    (∀ reg, (jumpBitEnd state).getReg reg = state.getReg reg) ∧
    (∀ address, (jumpBitEnd state).getMem address = state.getMem address) := by
  simp [jumpBitEnd,execInstrBr,regSetReg,pcSet,MachineState.getReg_setPC,
    MachineState.pc_setReg,MachineState.getMem_setPC,MachineState.getMem_setReg,signExtend21,pc]

attribute [irreducible] headerEnd normalizeCallEnd jumpBitEnd

end HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace
