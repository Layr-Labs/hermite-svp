import RiscvCandidate.ProgramDivInplacePair

namespace HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize
open ProgramDivSeed (ordinary_load regSetReg regZero pcSet)

set_option maxRecDepth 20000
set_option maxHeartbeats 1100000

inductive WidthCase | unequal | equalZero | equalGreater

def leftCount (s : State) : Word := s.getMem (s.getReg .x11+8#64)
def rightCount (s : State) : Word := s.getMem (s.getReg .x12+8#64)

def Choice (s : State) : WidthCase → Prop
  | .unequal => rightCount s ≠ leftCount s
  | .equalZero => rightCount s = leftCount s ∧ s.getReg .x13=0#64
  | .equalGreater => rightCount s = leftCount s ∧ s.getReg .x13≠0#64

def widthWord (s : State) : WidthCase → Word
  | .unequal => rightCount s
  | .equalZero => 0
  | .equalGreater => s.getReg .x5+1

private def loadInstructions : List Instr :=
  [.LD .x14 .x12 8, .LD .x15 .x11 8]

private def chooseInstructions (kind : WidthCase) : List Instr :=
  .BNE .x14 .x15 20 :: match kind with
  | .unequal => [.JAL .x0 (-200)]
  | .equalZero => [.BEQ .x13 .x0 12,.ADDI .x14 .x0 0,.JAL .x0 (-200)]
  | .equalGreater => [.BEQ .x13 .x0 12,.ADDI .x14 .x5 1,.JAL .x0 (-192)]

private def choosePositions : WidthCase → List Nat
  | .unequal => [995,1000]
  | .equalZero => [995,996,999,1000]
  | .equalGreater => [995,996,997,998]

private def loadEnd (s : State) : State := loadInstructions.foldl execInstrBr s

def chooseEnd (s : State) (kind : WidthCase) : State :=
  (chooseInstructions kind).foldl execInstrBr (loadEnd s)

private theorem run_load (s : State)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*993))
    (leftSafe : SlotSafe (s.getReg .x11)) (rightSafe : SlotSafe (s.getReg .x12)) :
    Runs Program.image s (loadEnd s) 2 2 := by
  apply run_path loadInstructions [993,994] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [loadInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact ordinary_load _ .x14 .x12 8 (by
        simpa [wordAddress,signExtend12] using slotWord_access rightSafe 1 (by decide))
    · apply ordinary_load _ .x15 .x11 8
      simpa [loadInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,
        wordAddress,signExtend12] using slotWord_access leftSafe 1 (by decide)
  · intro i; fin_cases i <;> rfl

private def TailChoice (s : State) : WidthCase → Prop
  | .unequal => s.getReg .x14 ≠ s.getReg .x15
  | .equalZero => s.getReg .x14 = s.getReg .x15 ∧ s.getReg .x13=0#64
  | .equalGreater => s.getReg .x14 = s.getReg .x15 ∧ s.getReg .x13≠0#64

private theorem run_tail (s : State) (kind : WidthCase)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*995)) (choice : TailChoice s kind) :
    Runs Program.image s ((chooseInstructions kind).foldl execInstrBr s)
      (chooseInstructions kind).length (chooseInstructions kind).length := by
  apply run_path (chooseInstructions kind) (choosePositions kind) s (by cases kind <;> rfl)
  · intro i; cases kind <;> fin_cases i <;> rfl
  · intro i
    cases kind with
    | unequal =>
      have unequal : s.getReg .x14 ≠ s.getReg .x15 := choice
      fin_cases i <;> simp [chooseInstructions,choosePositions,execInstrBr,pcSet,
        bne_iff_ne,signExtend13,pc,unequal]
    | equalZero =>
      obtain ⟨equal,zero⟩ := choice
      fin_cases i <;> simp [chooseInstructions,choosePositions,execInstrBr,pcSet,regZero,
        regSetReg,MachineState.getReg_setPC,bne_iff_ne,beq_iff_eq,signExtend13,pc,equal,zero]
    | equalGreater =>
      obtain ⟨equal,nonzero⟩ := choice
      fin_cases i <;> simp [chooseInstructions,choosePositions,execInstrBr,pcSet,regZero,
        regSetReg,MachineState.getReg_setPC,bne_iff_ne,beq_iff_eq,signExtend13,pc,equal,nonzero]
  · intro i
    cases kind <;> fin_cases i <;> simp [choosePositions] <;> decide
  · intro i; cases kind <;> fin_cases i <;> rfl
  · intro i; cases kind <;> fin_cases i <;> rfl

private theorem run_choose (s : State) (kind : WidthCase)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*993)) (choice : Choice s kind)
    (leftSafe : SlotSafe (s.getReg .x11)) (rightSafe : SlotSafe (s.getReg .x12)) :
    Runs Program.image s (chooseEnd s kind)
      (2+(chooseInstructions kind).length) (2+(chooseInstructions kind).length) := by
  have ready : (loadEnd s).pc = BitVec.ofNat 64 (4096+4*995) := by
    simp [loadEnd,loadInstructions,execInstrBr,pcSet,pc]
  have right : (loadEnd s).getReg .x14 = rightCount s := by
    simp [loadEnd,loadInstructions,rightCount,execInstrBr,regSetReg,
      MachineState.getReg_setPC,signExtend12]
  have left : (loadEnd s).getReg .x15 = leftCount s := by
    simp [loadEnd,loadInstructions,leftCount,execInstrBr,regSetReg,
      MachineState.getReg_setPC,MachineState.getMem_setReg,MachineState.getMem_setPC,signExtend12]
  have order : (loadEnd s).getReg .x13 = s.getReg .x13 := by
    simp [loadEnd,loadInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC]
  have selected : TailChoice (loadEnd s) kind := by
    cases kind <;> simpa only [TailChoice,Choice,right,left,order] using choice
  exact (run_load s pc leftSafe rightSafe).thenDo (run_tail _ kind ready selected)

theorem run_choose_bounded (s : State) (kind : WidthCase)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*993)) (choice : Choice s kind)
    (leftSafe : SlotSafe (s.getReg .x11)) (rightSafe : SlotSafe (s.getReg .x12)) :
    ∃ steps, Runs Program.image s (chooseEnd s kind) steps steps ∧ steps ≤ 6 :=
  ⟨_, run_choose s kind pc choice leftSafe rightSafe, by cases kind <;> decide⟩

structure ChoiceFields (start finish : State) (kind : WidthCase) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*950)
  width : finish.getReg .x14 = widthWord start kind
  registers : ∀ reg, reg≠.x14 → reg≠.x15 → finish.getReg reg=start.getReg reg
  memory : ∀ address, finish.getMem address = start.getMem address

theorem choose_fields (s : State) (kind : WidthCase)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*993)) (choice : Choice s kind) :
    ChoiceFields s (chooseEnd s kind) kind := by
  cases kind with
  | unequal =>
    have diff := (choice : rightCount s ≠ leftCount s)
    change s.getMem (s.getReg .x12+8#64) ≠ s.getMem (s.getReg .x11+8#64) at diff
    have simplify : ChoiceFields s (chooseEnd s .unequal) .unequal := by
      refine ⟨?_,?_,?_,?_⟩
      all_goals
        simp [chooseEnd,chooseInstructions,loadEnd,loadInstructions,widthWord,rightCount,execInstrBr,
          regSetReg,pcSet,MachineState.getReg_setPC,MachineState.getMem_setPC,
          MachineState.getMem_setReg,signExtend12,signExtend13,signExtend21,bne_iff_ne,diff,pc]
      intro reg a b
      simp [a,b]
    exact simplify
  | equalZero =>
    obtain ⟨equal,zero⟩ := choice
    change s.getMem (s.getReg .x12+8#64) = s.getMem (s.getReg .x11+8#64) at equal
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      simp [chooseEnd,chooseInstructions,loadEnd,loadInstructions,widthWord,execInstrBr,
        regSetReg,regZero,pcSet,MachineState.getReg_setPC,MachineState.getMem_setPC,
        MachineState.getMem_setReg,signExtend12,signExtend13,signExtend21,bne_iff_ne,
        beq_iff_eq,equal,zero,pc]
    intro reg a b
    simp [a,b]
  | equalGreater =>
    obtain ⟨equal,positive⟩ := choice
    change s.getMem (s.getReg .x12+8#64) = s.getMem (s.getReg .x11+8#64) at equal
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      simp [chooseEnd,chooseInstructions,loadEnd,loadInstructions,widthWord,execInstrBr,
        regSetReg,regZero,pcSet,MachineState.getReg_setPC,MachineState.getMem_setPC,
        MachineState.getMem_setReg,signExtend12,signExtend13,signExtend21,bne_iff_ne,
        beq_iff_eq,equal,positive,pc]
    intro reg a b
    simp [a,b]

attribute [irreducible] chooseEnd

end HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace
