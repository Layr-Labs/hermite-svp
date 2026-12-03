import RiscvCandidate.ProgramLeafShiftLoop
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.LeafShift

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize
open ProgramDivSeed (wordZero ordinary_load ordinary_store regSetReg regSetMem memSetMem regZero pcSet)

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private def entryPrefix : List Instr :=
  [.LD .x5 .x10 8, .ADDI .x6 .x11 0, .ADDI .x7 .x10 0, .ADDI .x9 .x5 0,
   .ADDI .x15 .x0 (-1), .SRLI .x15 .x15 32]
private def entryInstructions : List Instr := entryPrefix ++ [.BEQ .x5 .x0 40]

def entryEnd (s : State) : State := entryInstructions.foldl execInstrBr s

private theorem entryBranch (s : State) :
    execInstrBr s (.BEQ .x5 .x0 40) =
      s.setPC (s.pc + (if s.getReg .x5 = 0#64 then 40 else 4)) := by
  by_cases zero : s.getReg .x5 = 0#64 <;>
    simp [execInstrBr,regZero,beq_iff_eq,zero,signExtend13]

theorem run_entry (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*972))
    (slot : SlotSafe (s.getReg .x10)) : Runs Program.image s (entryEnd s) 7 7 := by
  apply run_path entryInstructions [972,973,974,975,976,977,978] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [entryInstructions,entryPrefix,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    exact ordinary_load _ .x5 .x10 8 (by
      simpa [wordAddress,signExtend12] using slotWord_access slot 1 (by decide))
  · intro i; fin_cases i <;> rfl

structure EntryFields (start finish : State) (count : Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*loopIndex count)
  counter : finish.getReg .x5 = BitVec.ofNat 64 count
  pointer : finish.getReg .x7 = start.getReg .x10
  carry : finish.getReg .x6 = start.getReg .x11
  mask : finish.getReg .x15 = 4294967295#64
  lengthReg : finish.getReg .x9 = BitVec.ofNat 64 count
  stable : Stable start finish
  memory : ∀ address, finish.getMem address = start.getMem address

theorem entry_fields (s : State) (count : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*972))
    (length : s.getMem (s.getReg .x10+8) = BitVec.ofNat 64 count) (cap : count ≤ 256) :
    EntryFields s (entryEnd s) count := by
  have len : s.getMem (s.getReg .x10+8#64) = BitVec.ofNat 64 count := length
  have zero : BitVec.ofNat 64 count = 0#64 ↔ count = 0 := wordZero cap
  have off0 : signExtend12 0#12 = 0#64 := by decide
  have off8 : signExtend12 8#12 = 8#64 := by decide
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try
    simp only [entryEnd,entryInstructions,List.foldl_append,List.foldl_cons,List.foldl_nil,
      entryBranch,MachineState.getReg_setPC,MachineState.getMem_setPC,pcSet]
    by_cases empty : count=0 <;>
      simp [entryPrefix,execInstrBr,regSetReg,regZero,pcSet,MachineState.getReg_setPC,
        MachineState.getMem_setPC,MachineState.getMem_setReg,off0,off8,loopIndex,len,zero,empty,pc]
  all_goals first
    | decide
    | (intro reg member
       simp only [List.mem_cons,List.not_mem_nil,or_false] at member
       rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
         simp [regSetReg,MachineState.getReg_setPC])
    | (intro address
       simp only [entryEnd,entryInstructions,List.foldl_append,List.foldl_cons,List.foldl_nil,
         entryBranch,MachineState.getMem_setPC]
       simp [entryPrefix,execInstrBr,MachineState.getMem_setPC,MachineState.getMem_setReg])

private def carryBranch (s : State) : State := execInstrBr s (.BEQ .x6 .x0 16)
private def carryInstructions : List Instr :=
  [.SD .x7 .x6 16, .ADDI .x9 .x9 1, .SD .x10 .x9 8]
private def carryEnd (s : State) : State := carryInstructions.foldl execInstrBr s
private def returnEnd (s : State) : State := execInstrBr s (.JALR .x0 .x1 0)

def footerEnd (s : State) : State :=
  returnEnd (if s.getReg .x6 = 0#64 then carryBranch s else carryEnd (carryBranch s))

def footerCycles (s : State) : Nat := if s.getReg .x6 = 0#64 then 2 else 5

private theorem branch_fields (s : State) :
    carryBranch s = s.setPC (s.pc+(if s.getReg .x6=0#64 then 16 else 4)) := by
  by_cases zero : s.getReg .x6=0#64 <;>
    simp [carryBranch,execInstrBr,regZero,beq_iff_eq,zero,signExtend13]

private theorem branch_run (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*988)) :
    Runs Program.image s (carryBranch s) 1 1 :=
  Runs.ordinary (fetch_fast Program.image s 988 _ (by decide) pc (by rfl)) (by rfl)

private theorem carry_run (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*989))
    (digit : accessValid (s.getReg .x7+16) 8 = true)
    (header : accessValid (s.getReg .x10+8) 8 = true) :
    Runs Program.image s (carryEnd s) 3 3 := by
  apply run_path carryInstructions [989,990,991] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [carryInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    · exact ordinary_store _ .x7 .x6 16 (by simpa [signExtend12] using digit)
    · apply ordinary_store _ .x10 .x9 8
      simpa [carryInstructions,execInstrBr,regSetMem,regSetReg,MachineState.getReg_setPC,
        signExtend12] using header
  · intro i; fin_cases i <;> rfl

private theorem return_run (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*992)) :
    Runs Program.image s (returnEnd s) 1 1 :=
  Runs.ordinary (fetch_fast Program.image s 992 _ (by decide) pc (by rfl)) (by rfl)

private theorem carry_pc (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*989)) :
    (carryEnd s).pc = BitVec.ofNat 64 (4096+4*992) := by
  simp [carryEnd,carryInstructions,execInstrBr,pcSet,pc]

theorem run_footer (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*988))
    (digit : accessValid (s.getReg .x7+16) 8 = true)
    (header : accessValid (s.getReg .x10+8) 8 = true) :
    Runs Program.image s (footerEnd s) (footerCycles s) (footerCycles s) := by
  have reg (r : Reg) : (carryBranch s).getReg r = s.getReg r := by
    rw [branch_fields,MachineState.getReg_setPC]
  by_cases zero : s.getReg .x6=0#64
  · have nextPc : (carryBranch s).pc = BitVec.ofNat 64 (4096+4*992) := by
      have z : s.getReg .x6=0#64 := zero
      simp [branch_fields,pcSet,pc,z]
    simpa only [footerEnd,footerCycles,if_pos zero] using
      (branch_run s pc).thenDo (return_run _ nextPc)
  · have nextPc : (carryBranch s).pc = BitVec.ofNat 64 (4096+4*989) := by
      have z : s.getReg .x6≠0#64 := zero
      simp [branch_fields,pcSet,pc,z]
    have run := carry_run (carryBranch s) nextPc
      (by rwa [reg .x7]) (by rwa [reg .x10])
    simpa only [footerEnd,footerCycles,if_neg zero] using
      ((branch_run s pc).thenDo run).thenDo (return_run _ (carry_pc _ nextPc))

theorem footer_fields (s : State) :
    (footerEnd s).pc = s.getReg .x1 &&& ~~~(1 : Word) ∧
      Stable s (footerEnd s) ∧
      ∀ address, (footerEnd s).getMem address =
        if s.getReg .x6=0#64 then s.getMem address
        else if address=s.getReg .x10+8 then s.getReg .x9+1
        else if address=s.getReg .x7+16 then s.getReg .x6 else s.getMem address := by
  by_cases zero : s.getReg .x6=0#64 <;>
    simp [footerEnd,zero,returnEnd,branch_fields,carryEnd,carryInstructions,execInstrBr,
      regSetReg,regSetMem,memSetMem,regZero,MachineState.getReg_setPC,
      MachineState.getMem_setPC,MachineState.getMem_setReg,pcSet,signExtend12,Stable]
  all_goals try
    intro reg member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

attribute [irreducible] entryEnd footerEnd

end HermiteSVP.RiscvCandidate.LeafShift
