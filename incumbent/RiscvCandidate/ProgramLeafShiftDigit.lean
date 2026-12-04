import RiscvCandidate.ProgramDivSeedHead
import RiscvCandidate.ProgramLeafShiftMath
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.LeafShift

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize
open ProgramDivSeed (wordSub wordZero ordinary_load ordinary_store regSetReg regSetMem memSetMem regZero pcSet)

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def Stable (start finish : State) : Prop :=
  ∀ reg ∈ [Reg.x1,.x2,.x10,.x11,.x16,.x17,.x18,.x19,.x20],
    finish.getReg reg = start.getReg reg

theorem Stable.refl (state : State) : Stable state state := fun _ _ => rfl

theorem Stable.trans {a b c : State} (ab : Stable a b) (bc : Stable b c) : Stable a c :=
  fun reg member => (bc reg member).trans (ab reg member)

private def load (s : State) : State := execInstrBr s (.LD .x8 .x7 16)
private def calcInstructions : List Instr :=
  [.SLLI .x8 .x8 1, .ADD .x8 .x8 .x6, .SRLI .x6 .x8 32, .AND .x8 .x8 .x15]
private def writeInstructions : List Instr :=
  [.SD .x7 .x8 16, .ADDI .x7 .x7 8, .ADDI .x5 .x5 (-1)]
private def calcEnd (s : State) : State := calcInstructions.foldl execInstrBr s
private def writeEnd (s : State) : State := writeInstructions.foldl execInstrBr s
private def branch (s : State) : State := execInstrBr s (.BNE .x5 .x0 (-32))

private theorem branch_only_pc (s : State) :
    branch s = s.setPC (s.pc + (if s.getReg .x5 = 0#64 then 4 else signExtend13 (-32))) := by
  by_cases zero : s.getReg .x5 = 0#64 <;>
    simp [branch,execInstrBr,regZero,bne_iff_ne,zero]

private theorem load_run (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*979))
    (access : accessValid (s.getReg .x7+16) 8 = true) :
    Runs Program.image s (load s) 1 1 :=
  Runs.ordinary (fetch_fast Program.image s 979 _ (by decide) pc (by rfl))
    (ordinary_load _ .x8 .x7 16 (by simpa [signExtend12] using access))

private theorem calc_run (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*980)) :
    Runs Program.image s (calcEnd s) 4 4 := by
  apply run_path calcInstructions [980,981,982,983] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [calcInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

private theorem write_run (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*984))
    (access : accessValid (s.getReg .x7+16) 8 = true) :
    Runs Program.image s (writeEnd s) 3 3 := by
  apply run_path writeInstructions [984,985,986] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [writeInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    exact ordinary_store _ .x7 .x8 16 (by simpa [signExtend12] using access)
  · intro i; fin_cases i <;> rfl

private theorem branch_run (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*987)) :
    Runs Program.image s (branch s) 1 1 :=
  Runs.ordinary (fetch_fast Program.image s 987 _ (by decide) pc (by rfl)) (by rfl)

private theorem load_pc (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*979)) :
    (load s).pc = BitVec.ofNat 64 (4096+4*980) := by
  simp [load,execInstrBr,pcSet,pc]

private theorem calc_pc (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*980)) :
    (calcEnd s).pc = BitVec.ofNat 64 (4096+4*984) := by
  simp [calcEnd,calcInstructions,execInstrBr,pcSet,pc]

private theorem write_pc (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*984)) :
    (writeEnd s).pc = BitVec.ofNat 64 (4096+4*987) := by
  simp [writeEnd,writeInstructions,execInstrBr,pcSet,pc]

private theorem load_frame (s : State) (reg : Reg) (h8 : reg ≠ .x8) :
    (load s).getReg reg = s.getReg reg := by
  simp [load,execInstrBr,regSetReg,MachineState.getReg_setPC,h8]

private theorem calc_frame (s : State) (reg : Reg) (h6 : reg ≠ .x6) (h8 : reg ≠ .x8) :
    (calcEnd s).getReg reg = s.getReg reg := by
  simp [calcEnd,calcInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,h6,h8]

private theorem write_frame (s : State) (reg : Reg) (h5 : reg ≠ .x5) (h7 : reg ≠ .x7) :
    (writeEnd s).getReg reg = s.getReg reg := by
  simp [writeEnd,writeInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,h5,h7]

private theorem write_pointers (s : State) :
    (writeEnd s).getReg .x5 = s.getReg .x5 - (1 : Word) ∧
    (writeEnd s).getReg .x7 = s.getReg .x7 + (8 : Word) := by
  simp [writeEnd,writeInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,
    signExtend12,BitVec.sub_eq_add_neg]

private theorem write_memory (s : State) (address : Word) :
    (writeEnd s).getMem address =
      if address = s.getReg .x7 + (16 : Word) then s.getReg .x8 else s.getMem address := by
  simp [writeEnd,writeInstructions,execInstrBr,MachineState.getMem_setPC,
    MachineState.getMem_setReg,memSetMem,signExtend12]

private def core (s : State) : State := calcEnd (load s)
def digitEnd (s : State) : State := branch (writeEnd (core s))

def inputDigit (s : State) : Word := s.getMem (s.getReg .x7 + 16)
def totalWord (s : State) : Word := (inputDigit s <<< (1 : Nat)) + s.getReg .x6

private theorem core_frame (s : State) (reg : Reg) (h6 : reg ≠ .x6) (h8 : reg ≠ .x8) :
    (core s).getReg reg = s.getReg reg :=
  (calc_frame _ _ h6 h8).trans (load_frame _ _ h8)

private theorem core_memory (s : State) (address : Word) :
    (core s).getMem address = s.getMem address := by
  simp [core,calcEnd,calcInstructions,load,execInstrBr,MachineState.getMem_setPC,
    MachineState.getMem_setReg]

private theorem core_values (s : State) :
    (core s).getReg .x6 = totalWord s >>> (32 : Nat) ∧
      (core s).getReg .x8 = totalWord s &&& s.getReg .x15 := by
  simp [core,calcEnd,calcInstructions,load,totalWord,inputDigit,execInstrBr,
    MachineState.getReg_setPC,regSetReg,signExtend12]

theorem digit_run (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*979))
    (access : accessValid (s.getReg .x7+16) 8 = true) :
    Runs Program.image s (digitEnd s) 9 9 := by
  have loaded := load_pc s pc
  have computed : (core s).pc = BitVec.ofNat 64 (4096+4*984) := calc_pc _ loaded
  have coreAccess : accessValid ((core s).getReg .x7+16) 8 = true := by
    rwa [core_frame _ _ (by decide) (by decide)]
  exact (((load_run s pc access).thenDo (calc_run _ loaded)).thenDo
    (write_run (core s) computed coreAccess)).thenDo (branch_run _ (write_pc _ computed))

theorem digit_stable (s : State) : Stable s (digitEnd s) := by
  intro reg member
  simp only [digitEnd,branch_only_pc,MachineState.getReg_setPC]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact (write_frame _ _ (by decide) (by decide)).trans (core_frame _ _ (by decide) (by decide))

theorem digit_unchanged (s : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7) (h8 : reg ≠ .x8) :
    (digitEnd s).getReg reg = s.getReg reg := by
  simp only [digitEnd,branch_only_pc,MachineState.getReg_setPC]
  exact (write_frame _ _ h5 h7).trans (core_frame _ _ h6 h8)

theorem digit_regs (s : State) :
    (digitEnd s).getReg .x5 = s.getReg .x5 - (1 : Word) ∧
      (digitEnd s).getReg .x7 = s.getReg .x7 + (8 : Word) ∧
      (digitEnd s).getReg .x6 = totalWord s >>> (32 : Nat) := by
  simp only [digitEnd,branch_only_pc,MachineState.getReg_setPC]
  rw [(write_pointers _).1,(write_pointers _).2,
    core_frame _ .x5 (by decide) (by decide),core_frame _ .x7 (by decide) (by decide),
    write_frame _ .x6 (by decide) (by decide),(core_values s).1]
  exact ⟨rfl,rfl,rfl⟩

theorem digit_memory (s : State) (address : Word) :
    (digitEnd s).getMem address =
      if address = s.getReg .x7 + 16 then totalWord s &&& s.getReg .x15 else s.getMem address := by
  rw [digitEnd,branch_only_pc,MachineState.getMem_setPC,write_memory,
    core_frame _ .x7 (by decide) (by decide),(core_values s).2,core_memory]

theorem digit_pc (s : State) (count : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*979))
    (counter : s.getReg .x5 = BitVec.ofNat 64 (count+1)) (cap : count+1 ≤ 256) :
    (digitEnd s).pc = BitVec.ofNat 64 (4096+4*(if count=0 then 988 else 979)) := by
  have computed : (core s).pc = BitVec.ofNat 64 (4096+4*984) := calc_pc _ (load_pc s pc)
  have sub : BitVec.ofNat 64 (count+1) - (1 : Word) = BitVec.ofNat 64 count := by
    change BitVec.ofNat 64 (count+1) - BitVec.ofNat 64 1 = _
    rw [wordSub (by omega) (by omega),Nat.add_sub_cancel]
  have zero : BitVec.ofNat 64 count = 0#64 ↔ count=0 := wordZero (by omega)
  rw [digitEnd,branch_only_pc,pcSet,write_pc _ computed,(write_pointers _).1,
    core_frame _ .x5 (by decide) (by decide),counter,sub]
  by_cases empty : count=0 <;> simp [zero,empty,signExtend13]

attribute [irreducible] digitEnd

end HermiteSVP.RiscvCandidate.LeafShift
