import Submission.Digit32FloorEntryBase
import Submission.Digit32MemoryLists

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.Digit32FloorEntry.Compare
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution Digit32 LimbMemory

def loadBlock : List Instr := [.LD .x2 .x5 0,.LD .x3 .x6 0]
def loaded (s : State) : State := runBlock loadBlock s
def first (s : State) : State := execInstrBr (loaded s) (.BLTU .x2 .x3 32)
def second (s : State) : State := execInstrBr (first s) (.BLTU .x3 .x2 64)
def downBlock : List Instr := [.ADDI .x5 .x5 (-8),.ADDI .x6 .x6 (-8),.ADDI .x7 .x7 (-1)]
def down (s : State) : State := runBlock downBlock (second s)
def equalState (s : State) : State := execInstrBr (down s) (.BNE .x7 .x0 (-28))

theorem loaded_memory (s : State) : (loaded s).mem=s.mem := rfl
theorem loaded_digits (s : State) : (loaded s).getReg .x2=s.getMem (s.getReg .x5) ∧
    (loaded s).getReg .x3=s.getMem (s.getReg .x6) := by
  simp [loaded,loadBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,MachineState.getMem,signExtend12]
theorem loaded_register (s : State) (r : Reg) (apart : r≠.x2 ∧ r≠.x3) :
    (loaded s).getReg r=s.getReg r := by cases r <;> simp_all [loaded,loadBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
theorem first_data (s : State) : MachineData.DataEq (first s) (loaded s) := bltu_data _ _ _ _
theorem second_data (s : State) : MachineData.DataEq (second s) (loaded s) :=
  (bltu_data _ _ _ _).trans (first_data s)
theorem first_memory (s : State) : (first s).mem=s.mem := (first_data s).mem.trans (loaded_memory s)
theorem second_memory (s : State) : (second s).mem=s.mem := (second_data s).mem.trans (loaded_memory s)
theorem first_register (s : State) (r : Reg) (apart : r≠.x2 ∧ r≠.x3) :
    (first s).getReg r=s.getReg r := ((first_data s).getReg r).trans (loaded_register s r apart)
theorem second_register (s : State) (r : Reg) (apart : r≠.x2 ∧ r≠.x3) :
    (second s).getReg r=s.getReg r := ((second_data s).getReg r).trans (loaded_register s r apart)
theorem first_digits (s : State) : (first s).getReg .x2=s.getMem (s.getReg .x5) ∧
    (first s).getReg .x3=s.getMem (s.getReg .x6) :=
  ⟨((first_data s).getReg .x2).trans (loaded_digits s).1,((first_data s).getReg .x3).trans (loaded_digits s).2⟩
theorem down_memory (s : State) : (down s).mem=s.mem := second_memory s
theorem down_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x5,.x6,.x7]) :
    (down s).getReg r=s.getReg r := by
  have same : (runBlock downBlock (second s)).getReg r=(second s).getReg r := by
    cases r <;> simp at apart <;> simp [downBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
  exact same.trans (second_register s r (by simp_all))
theorem down_pointers (s : State) : (down s).getReg .x5=s.getReg .x5-8 ∧
    (down s).getReg .x6=s.getReg .x6-8 ∧ (down s).getReg .x7=s.getReg .x7-1 := by
  have a : (down s).getReg .x5=(second s).getReg .x5+signExtend12 (-8) := rfl
  have b : (down s).getReg .x6=(second s).getReg .x6+signExtend12 (-8) := rfl
  have c : (down s).getReg .x7=(second s).getReg .x7+signExtend12 (-1) := rfl
  rw [second_register s .x5 (by decide)] at a
  rw [second_register s .x6 (by decide)] at b
  rw [second_register s .x7 (by decide)] at c
  simpa only [BitVec.sub_eq_add_neg] using (show (down s).getReg .x5=s.getReg .x5+(-8) ∧
    (down s).getReg .x6=s.getReg .x6+(-8) ∧ (down s).getReg .x7=s.getReg .x7+(-1) from ⟨a,b,c⟩)
theorem equal_data (s : State) : MachineData.DataEq (equalState s) (down s) := MachineData.branch_data _ _ _ _
theorem equal_memory (s : State) : (equalState s).mem=s.mem := (equal_data s).mem.trans (down_memory s)
theorem equal_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x5,.x6,.x7]) :
    (equalState s).getReg r=s.getReg r := ((equal_data s).getReg r).trans (down_register s r apart)
theorem equal_pointers (s : State) : (equalState s).getReg .x5=s.getReg .x5-8 ∧
    (equalState s).getReg .x6=s.getReg .x6-8 ∧ (equalState s).getReg .x7=s.getReg .x7-1 :=
  ⟨((equal_data s).getReg .x5).trans (down_pointers s).1,
    ((equal_data s).getReg .x6).trans (down_pointers s).2.1,
    ((equal_data s).getReg .x7).trans (down_pointers s).2.2⟩

private theorem bltu_pc (s : State) (rs rt : Reg) (off : BitVec 13) :
    (execInstrBr s (.BLTU rs rt off)).pc=
      if (s.getReg rs).toNat<(s.getReg rt).toNat then s.pc+signExtend13 off else s.pc+4 := by
  simp only [execInstrBr,BitVec.ult_eq_decide,decide_eq_true_eq]
  split <;> rfl

theorem first_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 18) :
    (first s).pc=if (s.getMem (s.getReg .x5)).toNat<(s.getMem (s.getReg .x6)).toNat
      then pcAt start 28 else pcAt start 21 := by
  have loadedPc : (loaded s).pc=pcAt start 20 :=
    block_index loadBlock (SignedControl.advances_of_all _ (by rfl)) _ start 18 pc
  rw [first,bltu_pc,(loaded_digits s).1,(loaded_digits s).2,loadedPc]
  split
  · exact pcAt_add start 20 8
  · exact pcAt_add start 20 1

theorem second_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 18)
    (notLess : ¬(s.getMem (s.getReg .x5)).toNat<(s.getMem (s.getReg .x6)).toNat) :
    (second s).pc=if (s.getMem (s.getReg .x6)).toNat<(s.getMem (s.getReg .x5)).toNat
      then pcAt start 37 else pcAt start 22 := by
  rw [second,bltu_pc,(first_digits s).1,(first_digits s).2,first_pc s start pc,ite_eq_right notLess]
  split
  · exact pcAt_add start 21 16
  · exact pcAt_add start 21 1

theorem down_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 18)
    (equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)) : (down s).pc=pcAt start 25 := by
  have testedPc : (second s).pc=pcAt start 22 := by
    rw [second_pc s start pc (by rw [equal];omega),equal,ite_eq_right (by omega)]
  exact block_index downBlock (SignedControl.advances_of_all _ (by rfl)) _ start 22 testedPc

private theorem bne_zero_pc (s : State) (off : BitVec 13) :
    (execInstrBr s (.BNE .x7 .x0 off)).pc=
      if s.getReg .x7=0 then s.pc+4 else s.pc+signExtend13 off := by
  change (if s.getReg .x7 != 0 then s.setPC (s.pc+signExtend13 off) else s.setPC (s.pc+4)).pc=_
  by_cases zero : s.getReg .x7=0
  · simp only [zero,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true]
    rfl
  · have nonzero : (s.getReg .x7 != 0)=true := by simpa only [bne_iff_ne] using zero
    simp only [nonzero,zero,ite_true,ite_false]
    rfl

theorem equal_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 18)
    (equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)) :
    (equalState s).pc=if s.getReg .x7=1 then pcAt start 26 else pcAt start 18 := by
  have countZero : s.getReg .x7-1=0 ↔ s.getReg .x7=1 := by bv_omega
  rw [equalState,bne_zero_pc,(down_pointers s).2.2]
  simp only [countZero,down_pc s start pc equal]
  split
  · exact pcAt_add start 25 1
  · have forward : pcAt start 18+28=pcAt start 25 := pcAt_add start 18 7
    rw [← forward]
    change (pcAt start 18+28)+18446744073709551588#64=pcAt start 18
    bv_omega

theorem loaded_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 18) (a : Read whole regions (s.getReg .x5))
    (b : Read whole regions (s.getReg .x6)) : Cps whole regions s (loaded s) 2 := by
  have h0 := load_ok whole regions s .x2 .x5 0 (by simpa [signExtend12] using a)
  let next := execInstrBr s (.LD .x2 .x5 0)
  have pointer : next.getReg .x6=s.getReg .x6 := rfl
  have h1 := load_ok whole regions next .x3 .x6 0 (by rw [pointer];simpa [signExtend12] using b)
  exact block_cps whole start bounded placed 18 loadBlock (by decide)
    (by intro j hj;change j<2 at hj;interval_cases j <;> rfl)
    (SignedControl.advances_of_all _ (by rfl)) rfl regions s pc ⟨h0.1,h0.2,h1.1,h1.2,True.intro⟩

theorem first_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 18) (a : Read whole regions (s.getReg .x5))
    (b : Read whole regions (s.getReg .x6)) : Cps whole regions s (first s) 3 := by
  have loadedPc : (loaded s).pc=pcAt start 20 :=
    block_index loadBlock (SignedControl.advances_of_all _ (by rfl)) _ start 18 pc
  exact (loaded_cps whole start bounded placed regions s pc a b).trans
    (instruction_cps whole start bounded placed 20 (by decide) (.BLTU .x2 .x3 32) rfl rfl
      regions (loaded s) loadedPc (by cases regions <;> rfl) (by rfl))

theorem second_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 18) (a : Read whole regions (s.getReg .x5))
    (b : Read whole regions (s.getReg .x6))
    (notLess : ¬(s.getMem (s.getReg .x5)).toNat<(s.getMem (s.getReg .x6)).toNat) :
    Cps whole regions s (second s) 4 := by
  have firstPc : (first s).pc=pcAt start 21 := by rw [first_pc s start pc,ite_eq_right notLess]
  exact (first_cps whole start bounded placed regions s pc a b).trans
    (instruction_cps whole start bounded placed 21 (by decide) (.BLTU .x3 .x2 64) rfl rfl
      regions (first s) firstPc (by cases regions <;> rfl) (by rfl))

theorem equal_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 18) (a : Read whole regions (s.getReg .x5))
    (b : Read whole regions (s.getReg .x6)) (equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)) :
    Cps whole regions s (equalState s) 8 := by
  have testedPc : (second s).pc=pcAt start 22 := by
    rw [second_pc s start pc (by rw [equal];omega),equal,ite_eq_right (by omega)]
  have h0 := FixedMemorySafety.pure_ok whole regions (second s) (.ADDI .x5 .x5 (-8)) rfl
  let s1 := execInstrBr (second s) (.ADDI .x5 .x5 (-8))
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADDI .x6 .x6 (-8)) rfl
  let s2 := execInstrBr s1 (.ADDI .x6 .x6 (-8))
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADDI .x7 .x7 (-1)) rfl
  have moved := block_cps whole start bounded placed 22 downBlock (by decide)
    (by intro j hj;change j<3 at hj;interval_cases j <;> rfl)
    (SignedControl.advances_of_all _ (by rfl)) rfl regions (second s) testedPc
    ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,True.intro⟩
  have branched := instruction_cps whole start bounded placed 25 (by decide) (.BNE .x7 .x0 (-28)) rfl rfl
    regions (down s) (down_pc s start pc equal) (by cases regions <;> rfl) (by rfl)
  exact ((second_cps whole start bounded placed regions s pc a b (by rw [equal];omega)).trans moved).trans branched

end HermiteSVP.Lll.Digit32FloorEntry.Compare
