import RiscvCandidate.ProgramRadixCommon

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (regSetReg regSetMem regZero pcSet)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def normalRInstruction : Instr := .JAL .x1 (-3028)
private def normalREnd (s : State) : State := execInstrBr s normalRInstruction

theorem run_normalR (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1309)) :
    ∃ t, Runs Program.image s t 1 1 ∧ t.pc=BitVec.ofNat 64 (4096+4*552) ∧
      t.getReg .x1=BitVec.ofNat 64 (4096+4*1310) ∧
      (∀ reg, reg≠.x1 → t.getReg reg=s.getReg reg) ∧ (∀ addr, t.getMem addr=s.getMem addr) := by
  have run : Runs Program.image s (normalREnd s) 1 1 := by
    apply ProgramNormalize.run_path [normalRInstruction] [1309] s rfl
    · intro i; fin_cases i; rfl
    · intro i; fin_cases i; exact pc
    · intro i; fin_cases i; decide
    · intro i; fin_cases i; rfl
    · intro i; fin_cases i; rfl
  refine ⟨_,run,?_,?_,?_,?_⟩
  · simp [normalREnd,normalRInstruction,execInstrBr,pcSet,pc,signExtend21]
  · simp [normalREnd,normalRInstruction,execInstrBr,MachineState.getReg_setPC,regSetReg,pc]
  · intro reg other
    simp [normalREnd,normalRInstruction,execInstrBr,MachineState.getReg_setPC,regSetReg,other]
  · intro addr; rfl

private def normalQInstructions : List Instr := [.ADDI .x27 .x10 0,.ADDI .x10 .x16 0,.JAL .x1 (-3040)]
private def normalQEnd (s : State) : State := normalQInstructions.foldl execInstrBr s

structure NormalQ (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*552)
  ret : t.getReg .x1=BitVec.ofNat 64 (4096+4*1313)
  saved : t.getReg .x27=s.getReg .x10
  quotient : t.getReg .x10=s.getReg .x16
  stable : ∀ reg, reg≠.x1 → reg≠.x10 → reg≠.x27 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

theorem run_normalQ (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1310)) :
    ∃ t, Runs Program.image s t 3 3 ∧ NormalQ s t := by
  have run : Runs Program.image s (normalQEnd s) 3 3 := by
    apply ProgramNormalize.run_path normalQInstructions [1310,1311,1312] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [normalQInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  refine ⟨_,run,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [normalQEnd,normalQInstructions,execInstrBr,pcSet,pc,signExtend21,
    MachineState.getReg_setPC,regSetReg,signExtend12]
  intro reg a b c
  simp [a,b,c]

private def finishInstructions : List Instr := [.ADDI .x10 .x27 0,.ADDI .x20 .x0 0,.JAL .x0 (-1788)]
private def finishEnd (s : State) : State := finishInstructions.foldl execInstrBr s

structure RadixExit (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*868)
  counter : t.getReg .x20=0
  destination : t.getReg .x10=s.getReg .x27
  stable : ∀ reg, reg≠.x10 → reg≠.x20 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

theorem run_radixExit (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1313)) :
    ∃ t, Runs Program.image s t 3 3 ∧ RadixExit s t := by
  have run : Runs Program.image s (finishEnd s) 3 3 := by
    apply ProgramNormalize.run_path finishInstructions [1313,1314,1315] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [finishInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  refine ⟨_,run,?_,?_,?_,?_,?_⟩
  all_goals simp [finishEnd,finishInstructions,execInstrBr,pcSet,pc,signExtend21,
    MachineState.getReg_setPC,regSetReg,regZero,signExtend12]
  intro reg a b
  simp [a,b]

end HermiteSVP.RiscvCandidate.RadixDivision
