import Submission.Digit32SignedAddRuns

namespace HermiteSVP.Lll.Digit32SignedAdd.Compare
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def loadBlock : List Instr := [.LD .x2 .x5 0,.LD .x3 .x6 0]
def loaded (s : State) : State := runBlock loadBlock s
def tested (s : State) : State := execInstrBr (loaded s) (.BNE .x2 .x3 36)
def downBlock : List Instr := [.ADDI .x5 .x5 (-8),.ADDI .x6 .x6 (-8)]
def down (s : State) : State := runBlock downBlock s
def equalState (s : State) : State := execInstrBr (down (tested s)) (.BGEU .x5 .x18 (-20))

theorem loaded_memory (s : State) : (loaded s).mem=s.mem := rfl

theorem loaded_digits (s : State) : (loaded s).getReg .x2=s.getMem (s.getReg .x5) ∧
    (loaded s).getReg .x3=s.getMem (s.getReg .x6) := by
  simp [loaded,loadBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.getMem,MachineState.setPC,signExtend12]

theorem loaded_register (s : State) (r : Reg) (apart : r∉[.x2,.x3]) : (loaded s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem loaded_pc (s : State) : (loaded s).pc=s.pc+8 := by
  simp [loaded,loadBlock,runBlock,execInstrBr,MachineState.setPC,BitVec.add_assoc]

theorem tested_memory (s : State) : (tested s).mem=s.mem :=
  (MachineData.branch_data (loaded s) .x2 .x3 36).mem.trans (loaded_memory s)

theorem tested_digits (s : State) : (tested s).getReg .x2=s.getMem (s.getReg .x5) ∧
    (tested s).getReg .x3=s.getMem (s.getReg .x6) := by
  exact ⟨((MachineData.branch_data (loaded s) .x2 .x3 36).getReg .x2).trans (loaded_digits s).1,
    ((MachineData.branch_data (loaded s) .x2 .x3 36).getReg .x3).trans (loaded_digits s).2⟩

theorem tested_register (s : State) (r : Reg) (apart : r∉[.x2,.x3]) : (tested s).getReg r=s.getReg r :=
  ((MachineData.branch_data (loaded s) .x2 .x3 36).getReg r).trans (loaded_register s r apart)

private theorem bne_equal_pc (s : State) (equal : s.getReg .x2=s.getReg .x3) :
    (execInstrBr s (.BNE .x2 .x3 36)).pc=s.pc+4 := by
  change (if s.getReg .x2 != s.getReg .x3 then s.setPC (s.pc+signExtend13 36) else s.setPC (s.pc+4)).pc=_
  rw [equal]
  simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
  rfl

private theorem bne_different_pc (s : State) (different : s.getReg .x2≠s.getReg .x3) :
    (execInstrBr s (.BNE .x2 .x3 36)).pc=s.pc+36 := by
  have cond : (s.getReg .x2 != s.getReg .x3)=true := by simpa only [bne_iff_ne] using different
  change (if s.getReg .x2 != s.getReg .x3 then s.setPC (s.pc+signExtend13 36) else s.setPC (s.pc+4)).pc=_
  rw [cond]
  rfl

theorem tested_equal_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 56)
    (equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)) : (tested s).pc=pcAt start 59 := by
  have eq : (loaded s).getReg .x2=(loaded s).getReg .x3 := (loaded_digits s).1.trans (equal.trans (loaded_digits s).2.symm)
  rw [tested,bne_equal_pc (loaded s) eq,loaded_pc,pc]
  unfold pcAt
  bv_omega

theorem tested_different_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 56)
    (different : s.getMem (s.getReg .x5)≠s.getMem (s.getReg .x6)) : (tested s).pc=pcAt start 67 := by
  have ne : (loaded s).getReg .x2≠(loaded s).getReg .x3 := by
    intro eq
    exact different ((loaded_digits s).1.symm.trans (eq.trans (loaded_digits s).2))
  rw [tested,bne_different_pc (loaded s) ne,loaded_pc,pc]
  unfold pcAt
  bv_omega

theorem down_memory (s : State) : (down s).mem=s.mem := rfl

theorem down_pc (s : State) : (down s).pc=s.pc+8 := by
  simp [down,downBlock,runBlock,execInstrBr,MachineState.setPC,BitVec.add_assoc]

theorem down_register (s : State) (r : Reg) (apart : r∉[.x5,.x6]) : (down s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem down_pointers (s : State) : (down s).getReg .x5=s.getReg .x5-8 ∧ (down s).getReg .x6=s.getReg .x6-8 := by
  constructor <;> change _+signExtend12 (-8)=_-8 <;> rw [BitVec.sub_eq_add_neg] <;> rfl

private theorem bgeu_memory (s : State) (offset : BitVec 13) : (execInstrBr s (.BGEU .x5 .x18 offset)).mem=s.mem := by
  simp only [execInstrBr]
  split <;> rfl

private theorem bgeu_register (s : State) (offset : BitVec 13) (r : Reg) : (execInstrBr s (.BGEU .x5 .x18 offset)).getReg r=s.getReg r := by
  simp only [execInstrBr]
  split <;> rfl

theorem equal_memory (s : State) : (equalState s).mem=s.mem :=
  (bgeu_memory (down (tested s)) (-20)).trans ((down_memory (tested s)).trans (tested_memory s))

theorem equal_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x5,.x6]) : (equalState s).getReg r=s.getReg r := by
  exact (bgeu_register (down (tested s)) (-20) r).trans
    ((down_register (tested s) r (by simp_all)).trans (tested_register s r (by simp_all)))

theorem equal_pointers (s : State) : (equalState s).getReg .x5=s.getReg .x5-8 ∧
    (equalState s).getReg .x6=s.getReg .x6-8 := by
  constructor
  · exact (bgeu_register (down (tested s)) (-20) .x5).trans
      ((down_pointers (tested s)).1.trans (congrArg (fun w : Word => w-8) (tested_register s .x5 (by simp))))
  · exact (bgeu_register (down (tested s)) (-20) .x6).trans
      ((down_pointers (tested s)).2.trans (congrArg (fun w : Word => w-8) (tested_register s .x6 (by simp))))

private theorem bgeu_pc (s : State) :
    (execInstrBr s (.BGEU .x5 .x18 (-20))).pc=
      if (s.getReg .x5).toNat<(s.getReg .x18).toNat then s.pc+4 else s.pc-20 := by
  simp only [execInstrBr,BitVec.ult_eq_decide,decide_eq_true_eq]
  by_cases h : (s.getReg .x5).toNat<(s.getReg .x18).toNat
  · simp only [h,not_true_eq_false,ite_false,ite_true];rfl
  · simp only [h,not_false_eq_true,ite_true,ite_false]
    change s.pc+signExtend13 (-20)=s.pc-20
    rw [BitVec.sub_eq_add_neg]
    rfl

theorem equal_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 56)
    (equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)) :
    (equalState s).pc=if (s.getReg .x5-8).toNat<(s.getReg .x18).toNat then pcAt start 62 else pcAt start 56 := by
  rw [equalState,bgeu_pc,(down_pointers (tested s)).1,tested_register s .x5 (by simp),
    down_register (tested s) .x18 (by simp),tested_register s .x18 (by simp),
    down_pc,tested_equal_pc s start pc equal]
  split <;> unfold pcAt <;> bv_omega

private theorem load_ok (image : Image) (regions : Option MemoryRegions) (s : State)
    (rd rs : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) false=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions image s (.base (.LD rd rs offset))=true ∧
    ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align]
    rfl

theorem loaded_cps (whole : Image) (start : Nat) (bounded : start+121<2^40) (placed : Placed whole start)
    (regions : Option MemoryRegions) (s : State) (pc : s.pc=pcAt start 56)
    (allowA : MemoryCopy.allows regions whole (s.getReg .x5) false=true)
    (allowB : MemoryCopy.allows regions whole (s.getReg .x6) false=true)
    (alignA : accessValid (s.getReg .x5) 8=true) (alignB : accessValid (s.getReg .x6) 8=true) :
    Cps whole regions s (loaded s) 2 := by
  intro fuel
  apply block_at loadBlock (SignedControl.advances_of_all _ (by rfl)) whole (start+56) (by change start+56+2<2^40;omega)
  · intro i hi
    have small : i<2 := hi
    rw [show start+56+i=start+(56+i) by omega,placed (56+i) (by omega)]
    interval_cases i <;> rfl
  · exact pc
  · have h0 := load_ok whole regions s .x2 .x5 0 (by simpa [signExtend12] using allowA) (by simpa [signExtend12] using alignA)
    let t := execInstrBr s (.LD .x2 .x5 0)
    have ptr : t.getReg .x6=s.getReg .x6 := rfl
    have h1 := load_ok whole regions t .x3 .x6 0 (by rw [ptr];simpa [signExtend12] using allowB) (by rw [ptr];simpa [signExtend12] using alignB)
    exact ⟨h0.1,h0.2,h1.1,h1.2,True.intro⟩

theorem tested_cps (whole : Image) (start : Nat) (bounded : start+121<2^40) (placed : Placed whole start)
    (regions : Option MemoryRegions) (s : State) (pc : s.pc=pcAt start 56)
    (allowA : MemoryCopy.allows regions whole (s.getReg .x5) false=true)
    (allowB : MemoryCopy.allows regions whole (s.getReg .x6) false=true)
    (alignA : accessValid (s.getReg .x5) 8=true) (alignB : accessValid (s.getReg .x6) 8=true) :
    Cps whole regions s (tested s) 3 := by
  apply Cps.trans (b:=1) (loaded_cps whole start bounded placed regions s pc allowA allowB alignA alignB)
  intro fuel
  have loadPC : (loaded s).pc=pcAt start 58 := by rw [loaded_pc,pc];unfold pcAt;bv_omega
  have h := ordinary_step whole (loaded s) fuel regions (.BNE .x2 .x3 36)
    (fetch_of_code whole (loaded s) (start+58) _ (by omega) loadPC (by rw [placed 58 (by decide)];rfl))
    (by cases regions <;> rfl) rfl
  simpa only [Nat.add_comm,show instructionCycles (.base (.BNE .x2 .x3 36))=1 from rfl,tested] using h

theorem equal_cps (whole : Image) (start : Nat) (bounded : start+121<2^40) (placed : Placed whole start)
    (regions : Option MemoryRegions) (s : State) (pc : s.pc=pcAt start 56)
    (allowA : MemoryCopy.allows regions whole (s.getReg .x5) false=true)
    (allowB : MemoryCopy.allows regions whole (s.getReg .x6) false=true)
    (alignA : accessValid (s.getReg .x5) 8=true) (alignB : accessValid (s.getReg .x6) 8=true)
    (equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)) : Cps whole regions s (equalState s) 6 := by
  have downCps : Cps whole regions (tested s) (down (tested s)) 2 := by
    intro fuel
    exact registerBlock_at downBlock (by simp [downBlock,pureRegister]) whole (start+59)
      (by change start+59+2<2^40;omega)
      (by intro i hi;have small : i<2 := hi;rw [show start+59+i=start+(59+i) by omega,placed (59+i) (by omega)];interval_cases i <;> rfl)
      (tested s) (tested_equal_pc s start pc equal) fuel regions
  have branchCps : Cps whole regions (down (tested s)) (equalState s) 1 := by
    intro fuel
    have here : (down (tested s)).pc=pcAt start 61 := by rw [down_pc,tested_equal_pc s start pc equal];unfold pcAt;bv_omega
    have h := ordinary_step whole (down (tested s)) fuel regions (.BGEU .x5 .x18 (-20))
      (fetch_of_code whole (down (tested s)) (start+61) _ (by omega) here (by rw [placed 61 (by decide)];rfl))
      (by cases regions <;> rfl) rfl
    simpa only [Nat.add_comm,show instructionCycles (.base (.BGEU .x5 .x18 (-20)))=1 from rfl,equalState] using h
  exact (tested_cps whole start bounded placed regions s pc allowA allowB alignA alignB).trans (downCps.trans branchCps)

end HermiteSVP.Lll.Digit32SignedAdd.Compare
