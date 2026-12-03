import RiscvCandidate.ProgramDivBodyCommon
import RiscvCandidate.ProgramDivSeedHead
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize
open ProgramDivSeed (wordSub wordZero ordinary_load ordinary_store regSetReg regSetMem memSetMem regZero pcSet)

set_option maxRecDepth 20000
set_option maxHeartbeats 900000

private def loadInstructions : List Instr :=
  [.LD .x13 .x7 16, .LD .x14 .x8 16]
private def computeInstructions : List Instr :=
  [.ADD .x14 .x14 .x9, .SLTU .x9 .x13 .x14, .SUB .x13 .x13 .x14,
   .SLLI .x13 .x13 32, .SRLI .x13 .x13 32]
private def storeInstructions : List Instr :=
  [.SD .x7 .x13 16, .ADDI .x7 .x7 8, .ADDI .x8 .x8 8, .ADDI .x6 .x6 (-1)]

private def loadEnd (s : State) : State := loadInstructions.foldl execInstrBr s
private def computeEnd (s : State) : State := computeInstructions.foldl execInstrBr s
private def storeEnd (s : State) : State := storeInstructions.foldl execInstrBr s
private def branch (s : State) : State := execInstrBr s (.BNE .x6 .x0 (-44))

private theorem branch_fields (s : State) :
    branch s = s.setPC (s.pc + (if s.getReg .x6 = 0#64 then 4 else signExtend13 (-44))) := by
  by_cases zero : s.getReg .x6 = 0#64 <;> simp [branch,execInstrBr,regZero,bne_iff_ne,zero]

private theorem load_pc (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*958)) :
    (loadEnd s).pc = BitVec.ofNat 64 (4096+4*960) := by
  simp [loadEnd,loadInstructions,execInstrBr,MachineState.pc_setReg,pcSet,pc]
private theorem compute_pc (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*960)) :
    (computeEnd s).pc = BitVec.ofNat 64 (4096+4*965) := by
  simp [computeEnd,computeInstructions,execInstrBr,MachineState.pc_setReg,pcSet,pc]
private theorem store_pc (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*965)) :
    (storeEnd s).pc = BitVec.ofNat 64 (4096+4*969) := by
  simp [storeEnd,storeInstructions,execInstrBr,MachineState.pc_setReg,MachineState.pc_setMem,pcSet,pc]

private theorem run_load (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*958))
    (r : accessValid (s.getReg .x7 + 16) 8 = true) (d : accessValid (s.getReg .x8 + 16) 8 = true) :
    Runs Program.image s (loadEnd s) 2 2 := by
  apply run_path loadInstructions [958,959] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [loadInstructions,execInstrBr,MachineState.pc_setReg,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · exact ordinary_load _ .x13 .x7 16 (by simpa [signExtend12] using r)
    · apply ordinary_load _ .x14 .x8 16
      simpa [loadInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12] using d
  · intro i; fin_cases i <;> rfl

private theorem run_compute (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*960)) :
    Runs Program.image s (computeEnd s) 5 5 := by
  apply run_path computeInstructions [960,961,962,963,964] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [computeInstructions,execInstrBr,MachineState.pc_setReg,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

private theorem run_store (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*965))
    (r : accessValid (s.getReg .x7+16) 8 = true) :
    Runs Program.image s (storeEnd s) 4 4 := by
  apply run_path storeInstructions [965,966,967,968] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [storeInstructions,execInstrBr,MachineState.pc_setReg,MachineState.pc_setMem,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i <;> try rfl
    exact ordinary_store _ .x7 .x13 16 (by simpa [signExtend12] using r)
  · intro i; fin_cases i <;> rfl

private theorem run_branch (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*969)) :
    Runs Program.image s (branch s) 1 1 :=
  Runs.ordinary (fetch_fast Program.image s 969 _ (by decide) pc (by rfl)) (by rfl)

def leftWord (s : State) : Word := s.getMem (s.getReg .x7 + 16)
def rightWord (s : State) : Word := s.getMem (s.getReg .x8 + 16)
def adjustedWord (s : State) : Word := rightWord s + s.getReg .x9
def resultWord (s : State) : Word := ((leftWord s - adjustedWord s) <<< 32) >>> 32
def resultBorrow (s : State) : Word := if (leftWord s).ult (adjustedWord s) then 1 else 0

private theorem load_words (s : State) :
    (loadEnd s).getReg .x13 = leftWord s ∧ (loadEnd s).getReg .x14 = rightWord s := by
  simp [loadEnd,loadInstructions,leftWord,rightWord,execInstrBr,regSetReg,
    MachineState.getReg_setPC,MachineState.getMem_setReg,MachineState.getMem_setPC,signExtend12]

private theorem load_regs (s : State) (reg : Reg) (h13 : reg ≠ .x13) (h14 : reg ≠ .x14) :
    (loadEnd s).getReg reg = s.getReg reg := by
  simp [loadEnd,loadInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,h13,h14]

private theorem calc_regs (s : State) (reg : Reg)
    (h9 : reg ≠ .x9) (h13 : reg ≠ .x13) (h14 : reg ≠ .x14) :
    (computeEnd s).getReg reg = s.getReg reg := by
  simp [computeEnd,computeInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,h9,h13,h14]

private theorem calc_words (s : State) :
    (computeEnd s).getReg .x13 = ((s.getReg .x13 - (s.getReg .x14 + s.getReg .x9)) <<< 32) >>> 32 ∧
    (computeEnd s).getReg .x9 = (if (s.getReg .x13).ult (s.getReg .x14+s.getReg .x9) then 1 else 0) := by
  simp [computeEnd,computeInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,
    BitVec.sub_eq_add_neg]

private theorem load_mem (s : State) (address : Word) :
    (loadEnd s).getMem address = s.getMem address := by
  simp [loadEnd,loadInstructions,execInstrBr,MachineState.getMem_setReg,MachineState.getMem_setPC]

private theorem calc_mem (s : State) (address : Word) :
    (computeEnd s).getMem address = s.getMem address := by
  simp [computeEnd,computeInstructions,execInstrBr,MachineState.getMem_setReg,MachineState.getMem_setPC]

private theorem store_mem (s : State) (address : Word) :
    (storeEnd s).getMem address =
      if address = s.getReg .x7 + 16 then s.getReg .x13 else s.getMem address := by
  simp [storeEnd,storeInstructions,execInstrBr,MachineState.getMem_setReg,MachineState.getMem_setPC,
    memSetMem,signExtend12]

private theorem store_regs (s : State) (reg : Reg)
    (h6 : reg ≠ .x6) (h7 : reg ≠ .x7) (h8 : reg ≠ .x8) :
    (storeEnd s).getReg reg = s.getReg reg := by
  simp [storeEnd,storeInstructions,execInstrBr,regSetReg,regSetMem,
    MachineState.getReg_setPC,h6,h7,h8]

private theorem store_ptrs (s : State) :
    (storeEnd s).getReg .x7 = s.getReg .x7 + 8 ∧
    (storeEnd s).getReg .x8 = s.getReg .x8 + 8 ∧
    (storeEnd s).getReg .x6 = s.getReg .x6 - 1 := by
  simp [storeEnd,storeInstructions,execInstrBr,regSetReg,regSetMem,
    MachineState.getReg_setPC,signExtend12,BitVec.sub_eq_add_neg]

private def core (s : State) : State := computeEnd (loadEnd s)

private theorem core_regs (s : State) (reg : Reg)
    (h9 : reg ≠ .x9) (h13 : reg ≠ .x13) (h14 : reg ≠ .x14) :
    (core s).getReg reg = s.getReg reg := by
  rw [core,calc_regs _ _ h9 h13 h14,load_regs _ _ h13 h14]

private theorem core_words (s : State) :
    (core s).getReg .x13 = resultWord s ∧ (core s).getReg .x9 = resultBorrow s := by
  change (computeEnd (loadEnd s)).getReg .x13 = _ ∧ (computeEnd (loadEnd s)).getReg .x9 = _
  have words := calc_words (loadEnd s)
  rw [(load_words s).1, (load_words s).2, load_regs s .x9 (by decide) (by decide)] at words
  exact words

def pairedEnd (s : State) : State := branch (storeEnd (core s))

theorem run_paired (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*958))
    (r : accessValid (s.getReg .x7+16) 8 = true) (d : accessValid (s.getReg .x8+16) 8 = true) :
    Runs Program.image s (pairedEnd s) 12 12 := by
  have loaded := load_pc s pc
  have computed : (core s).pc = BitVec.ofNat 64 (4096+4*965) := compute_pc _ loaded
  have coreAccess : accessValid ((core s).getReg .x7 + 16) 8 = true := by
    rwa [core_regs s .x7 (by decide) (by decide) (by decide)]
  exact (((run_load s pc r d).thenDo (run_compute _ loaded)).thenDo
    (run_store (core s) computed coreAccess)).thenDo (run_branch _ (store_pc _ computed))

theorem paired_registers (s : State) :
    (pairedEnd s).getReg .x7 = s.getReg .x7 + 8 ∧
    (pairedEnd s).getReg .x8 = s.getReg .x8 + 8 ∧
    (pairedEnd s).getReg .x6 = s.getReg .x6 - 1 ∧
    (pairedEnd s).getReg .x5 = s.getReg .x5 ∧
    (pairedEnd s).getReg .x10 = s.getReg .x10 ∧
    (pairedEnd s).getReg .x9 = resultBorrow s ∧
    Preserved s (pairedEnd s) := by
  simp only [pairedEnd,branch_fields,MachineState.getReg_setPC]
  have ptrs := store_ptrs (core s)
  have stable (reg : Reg) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7) (h8 : reg ≠ .x8)
      (h9 : reg ≠ .x9) (h13 : reg ≠ .x13) (h14 : reg ≠ .x14) :
      (storeEnd (core s)).getReg reg = s.getReg reg :=
    (store_regs _ _ h6 h7 h8).trans (core_regs _ _ h9 h13 h14)
  refine ⟨?_,?_,?_,stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),?_,?_⟩
  · rw [ptrs.1,core_regs _ _ (by decide) (by decide) (by decide)]
  · rw [ptrs.2.1,core_regs _ _ (by decide) (by decide) (by decide)]
  · rw [ptrs.2.2,core_regs _ _ (by decide) (by decide) (by decide)]
  · rw [store_regs _ _ (by decide) (by decide) (by decide),(core_words s).2]
  · intro reg member
    simp only [pairedEnd,branch_fields,MachineState.getReg_setPC]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem paired_memory (s : State) (address : Word) :
    (pairedEnd s).getMem address =
      if address = s.getReg .x7 + 16 then resultWord s else s.getMem address := by
  rw [pairedEnd,branch_fields,MachineState.getMem_setPC,store_mem,
    core_regs s .x7 (by decide) (by decide) (by decide),(core_words s).1,core,calc_mem,load_mem]

theorem paired_pc (s : State) (left : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*958))
    (counter : s.getReg .x6 = BitVec.ofNat 64 (left+1))
    (bound : left+1 ≤ 256) :
    (pairedEnd s).pc = BitVec.ofNat 64 (4096+4*(if left=0 then 970 else 958)) := by
  have sub : BitVec.ofNat 64 (left+1) - (1 : Word) = BitVec.ofNat 64 left := by
    change BitVec.ofNat 64 (left+1) - BitVec.ofNat 64 1 = _
    rw [wordSub (by omega) (by omega),Nat.add_sub_cancel]
  have computed : (core s).pc = BitVec.ofNat 64 (4096+4*965) := compute_pc _ (load_pc s pc)
  have zero : BitVec.ofNat 64 left = 0#64 ↔ left=0 := wordZero (by omega)
  rw [pairedEnd,branch_fields,pcSet,store_pc _ computed,(store_ptrs _).2.2,
    core_regs _ .x6 (by decide) (by decide) (by decide),counter,sub]
  by_cases empty : left = 0 <;> simp [zero,empty,signExtend13]

theorem paired_exact (s : State) (l : (leftWord s).toNat < limbBase)
    (r : (rightWord s).toNat < limbBase) (carry : (s.getReg .x9).toNat < 2) :
    (resultWord s).toNat =
      (subLimb (leftWord s).toNat (rightWord s).toNat (s.getReg .x9).toNat).1 ∧
    (resultBorrow s).toNat =
      (subLimb (leftWord s).toNat (rightWord s).toNat (s.getReg .x9).toNat).2 := by
  have words := subLimb_word_exact (leftWord s) (rightWord s) (s.getReg .x9) l r carry
  refine ⟨words.1, ?_⟩
  unfold resultBorrow adjustedWord
  split <;> simpa [*] using words.2

attribute [irreducible] pairedEnd

end HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace
