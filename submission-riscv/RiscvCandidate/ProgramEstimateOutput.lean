import RiscvCandidate.ProgramEstimateCommon
import RiscvCandidate.ProgramEstimateMath

namespace HermiteSVP.RiscvCandidate.QuotientEstimate

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub wordShift wordReadCount regSetReg regSetMem memSetMem
  regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def headerInstructions : List Instr :=
  [.SD .x16 .x0 0,.SLTU .x5 .x0 .x21,.SD .x16 .x5 8,.SD .x16 .x21 16,
    .SD .x10 .x0 0,.ADDI .x5 .x23 1,.SD .x10 .x5 8,.JAL .x1 (-2504)]

private def headerEnd (s : State) : State := headerInstructions.foldl execInstrBr s
def indicator (w : Word) : Word := if (0#64).ult w then 1#64 else 0#64

theorem indicator_nat (n : Nat) (small : n < limbBase) :
    indicator (BitVec.ofNat 64 n) = BitVec.ofNat 64 (if n=0 then 0 else 1) := by
  unfold indicator
  have compare : (0#64).ult (BitVec.ofNat 64 n)=decide (0<n) := by
    unfold BitVec.ult
    rw [wordNat (small.trans (by decide : limbBase<2^64))]
    rfl
  rw [compare]
  by_cases zero : n=0
  · simp [zero]
  · have positive : 0<n := Nat.pos_of_ne_zero zero
    simp [zero,positive]

private theorem run_header (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1171))
    (q : SlotSafe (s.getReg .x16)) (r : SlotSafe (s.getReg .x10)) :
    Runs Program.image s (headerEnd s) 8 8 := by
  apply ProgramNormalize.run_path headerInstructions [1171,1172,1173,1174,1175,1176,1177,1178] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [headerInstructions,execInstrBr,pcSet,pc,MachineState.pc_setMem]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact ordinary_store s .x16 .x0 0 (by simpa [wordAddress,signExtend12] using slotWord_access q 0 (by decide))
    · rfl
    · apply ordinary_store
      simpa [headerInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,signExtend12,wordAddress]
        using slotWord_access q 1 (by decide)
    · apply ordinary_store
      simpa [headerInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,signExtend12,wordAddress]
        using slotLimb_access q 0 (by decide)
    · apply ordinary_store
      simpa [headerInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,signExtend12,wordAddress]
        using slotWord_access r 0 (by decide)
    · rfl
    · apply ordinary_store
      simpa [headerInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,signExtend12,wordAddress]
        using slotWord_access r 1 (by decide)
    · rfl
  · intro i; fin_cases i <;> rfl

structure HeaderResult (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*552)
  ret : t.getReg .x1=BitVec.ofNat 64 (4096+4*1179)
  stable : ∀ reg, reg≠.x1 → reg≠.x5 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address =
    if address=s.getReg .x10+8 then s.getReg .x23+1 else
    if address=s.getReg .x10 then 0 else
    if address=s.getReg .x16+16 then s.getReg .x21 else
    if address=s.getReg .x16+8 then indicator (s.getReg .x21) else
    if address=s.getReg .x16 then 0 else s.getMem address

private theorem header_fields (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1171)) :
    HeaderResult s (headerEnd s) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [headerEnd,headerInstructions,execInstrBr,pcSet,pc,signExtend21,MachineState.pc_setMem,MachineState.pc_setReg]
  · simp [headerEnd,headerInstructions,execInstrBr,pcSet,pc,MachineState.getReg_setPC,regSetReg]
  · intro reg h1 h5
    simp [headerEnd,headerInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,h1,h5]
  · intro address
    simp [headerEnd,headerInstructions,execInstrBr,MachineState.getReg_setPC,MachineState.getMem_setPC,
      MachineState.getMem_setReg,regSetReg,regSetMem,memSetMem,regZero,signExtend12,indicator]

theorem run_outputHeaders (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1171))
    (q : SlotSafe (s.getReg .x16)) (r : SlotSafe (s.getReg .x10)) :
    ∃ t, Runs Program.image s t 8 8 ∧ HeaderResult s t :=
  ⟨_,run_header s pc q r,header_fields s pc⟩

private def exitInstructions : List Instr := [.ADDI .x20 .x0 0,.JAL .x0 (-1248)]
private def exitEnd (s : State) : State := exitInstructions.foldl execInstrBr s

structure ExitResult (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*868)
  counter : t.getReg .x20=0#64
  stable : ∀ reg, reg≠.x20 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=s.getMem address

theorem run_exitEstimate (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1179)) :
    ∃ t, Runs Program.image s t 2 2 ∧ ExitResult s t := by
  have run : Runs Program.image s (exitEnd s) 2 2 := by
    apply ProgramNormalize.run_path exitInstructions [1179,1180] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [exitInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  refine ⟨_,run,?_,?_,?_,?_⟩
  · simp [exitEnd,exitInstructions,execInstrBr,pcSet,pc,signExtend21]
  · simp [exitEnd,exitInstructions,execInstrBr,regSetReg,regZero,MachineState.getReg_setPC,signExtend12]
  · intro reg h20
    simp [exitEnd,exitInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,h20]
  · intro address; rfl

end HermiteSVP.RiscvCandidate.QuotientEstimate
