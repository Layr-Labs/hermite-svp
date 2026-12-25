import Submission.WideOutputBlocks

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.WideOutput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic ControlLoop64 Digit32MemorySplice StraightExecution

variable {whole : Image} {regions : Option MemoryRegions} {leaf : Nat}
variable (bounded : leaf+29<2^40) (placed : Placed whole leaf)

def first (s : State) : State := execInstrBr (zeroLow s) (.BGEU .x10 .x6 28)
def second (s : State) : State := execInstrBr (low s) (.BGEU .x12 .x6 16)
def KeepPack (s t : State) : Prop := t.mem=s.mem ∧ ∀ r,r∉[.x11,.x12] → t.getReg r=s.getReg r
theorem KeepPack.trans {s t u : State} (h : KeepPack s t) (g : KeepPack t u) : KeepPack s u :=
  ⟨g.1.trans h.1,fun r kept => (g.2 r kept).trans (h.2 r kept)⟩
theorem first_keep (s : State) : KeepPack s (first s) := by
  have data := Digit32FloorEntry.bgeu_data (zeroLow s) .x10 .x6 28
  exact ⟨data.mem.trans (zeroLow_mem s),fun r h => (data.getReg r).trans (zeroLow_reg s r (by simp_all))⟩
theorem second_keep (s : State) : KeepPack s (second s) := by
  have data := Digit32FloorEntry.bgeu_data (low s) .x12 .x6 16
  exact ⟨data.mem.trans (low_mem s),fun r h => (data.getReg r).trans (low_reg s r h)⟩
theorem first_word (s : State) : (first s).getReg .x11=0 :=
  (Digit32FloorEntry.bgeu_data (zeroLow s) .x10 .x6 28).getReg .x11
theorem second_word (s : State) : (second s).getReg .x11=s.getMem (s.getReg .x9) := by
  rw [second,(Digit32FloorEntry.bgeu_data (low s) .x12 .x6 16).getReg]
  simp [low,lowBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]
theorem high_word (s : State) : (high s).getReg .x11=s.getReg .x11 ||| (s.getMem (s.getReg .x9+8) <<< 32) := by
  simp [high,highBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]

theorem branch_pc (s : State) (r : Reg) (off : BitVec 13) :
    (execInstrBr s (.BGEU r .x6 off)).pc=
      if (s.getReg r).toNat<(s.getReg .x6).toNat then s.pc+4 else s.pc+signExtend13 off := by
  simp only [execInstrBr,BitVec.ult_eq_decide,decide_eq_true_eq]
  split <;> simp_all [MachineState.setPC]

include bounded placed in
theorem first_at (s : State) (pc : s.pc=pcAt (leaf+13)) :
    Cps whole regions s (first s) 2 2 ∧
    (first s).pc=if (s.getReg .x10).toNat<(s.getReg .x6).toNat then pcAt (leaf+15) else pcAt (leaf+21) := by
  have ready : (zeroLow s).pc=pcAt (leaf+14) := by rw [zeroLow_pc,pc];exact pc_add (leaf+13) 1
  constructor
  · exact (zeroLow_at bounded placed (regions:=regions) s pc).trans
      (instruction_at whole regions (leaf+14) (by omega) (.BGEU .x10 .x6 28)
        (by rw [placed 14 (by decide)];rfl) rfl (zeroLow s) ready (by cases regions <;> rfl) rfl)
  · rw [first,branch_pc,zeroLow_reg s .x10 (by decide),zeroLow_reg s .x6 (by decide),ready]
    split
    · exact pc_add (leaf+14) 1
    · exact pc_add (leaf+14) 7

include bounded placed in
theorem second_at (s : State) (pc : s.pc=pcAt (leaf+15))
    (access : Digit32FloorEntry.Read whole regions (s.getReg .x9)) :
    Cps whole regions s (second s) 3 3 ∧
    (second s).pc=if (s.getReg .x10+1).toNat<(s.getReg .x6).toNat then pcAt (leaf+18) else pcAt (leaf+21) := by
  have ready : (low s).pc=pcAt (leaf+17) := by rw [low_pc,pc];exact pc_add (leaf+15) 2
  constructor
  · exact (low_at bounded placed s pc access).trans
      (instruction_at whole regions (leaf+17) (by omega) (.BGEU .x12 .x6 16)
        (by rw [placed 17 (by decide)];rfl) rfl (low s) ready (by cases regions <;> rfl) rfl)
  · rw [second,branch_pc,show (low s).getReg .x12=s.getReg .x10+1 from rfl,low_reg s .x6 (by decide),ready]
    split
    · exact pc_add (leaf+17) 1
    · exact pc_add (leaf+17) 4

theorem offset_succ (p : Word) (i : Nat) : atOffset p (i+1)=atOffset p i+8 := by
  simp only [atOffset,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

include bounded placed in
theorem pack_at (s : State) (pc : s.pc=pcAt (leaf+13)) (p : Word) (i used : Nat) (index : i+1<2^64)
    (source : s.getReg .x9=atOffset p i) (position : s.getReg .x10=BitVec.ofNat 64 i)
    (length : (s.getReg .x6).toNat=used)
    (access : ∀j<used,Digit32FloorEntry.Read whole regions (atOffset p j)) :
    ∃t steps,Cps whole regions s t steps steps ∧ steps≤8 ∧ t.pc=pcAt (leaf+21) ∧ KeepPack s t ∧
      t.getReg .x11=pair ((s.readWords p used).drop i) := by
  rw [read_pair]
  obtain ⟨run1,pc1⟩ := first_at bounded placed (regions:=regions) s pc
  rw [length,position,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i<2^64)] at pc1
  by_cases haveLow : i<used
  · rw [ite_eq_left haveLow] at pc1 ⊢
    have keep1 := first_keep s
    have src1 := (keep1.2 .x9 (by decide)).trans source
    obtain ⟨run2,pc2⟩ := second_at bounded placed (regions:=regions) (first s) pc1
      (by rw [src1];exact access i haveLow)
    rw [keep1.2 .x10 (by decide),keep1.2 .x6 (by decide),length,position,
      show BitVec.ofNat 64 i+1=BitVec.ofNat 64 (i+1) by rw [BitVec.ofNat_add];rfl,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt index] at pc2
    have keep2 := keep1.trans (second_keep (first s))
    have word2 : (second (first s)).getReg .x11=s.getMem (atOffset p i) := by
      rw [second_word,src1]
      exact congrFun keep1.1 _
    by_cases haveHigh : i+1<used
    · rw [ite_eq_left haveHigh] at pc2 ⊢
      have src2 := (keep2.2 .x9 (by decide)).trans source
      have run3 := high_at bounded placed (regions:=regions) (second (first s)) pc2
        (by rw [src2,←offset_succ];exact access _ haveHigh)
      refine ⟨_,8,(run1.trans run2).trans run3,by decide,?_,
        keep2.trans ⟨high_mem _,high_reg _⟩,?_⟩
      · rw [high_pc,pc2];exact pc_add (leaf+18) 3
      · rw [high_word,word2,src2,←offset_succ,show (second (first s)).getMem (atOffset p (i+1))=
          s.getMem (atOffset p (i+1)) from congrFun keep2.1 _]
    · rw [ite_eq_right haveHigh] at pc2 ⊢
      refine ⟨_,5,run1.trans run2,by decide,pc2,keep2,?_⟩
      simp [word2]
  · rw [ite_eq_right haveLow,ite_eq_right (by omega : ¬i+1<used)]
    rw [ite_eq_right haveLow] at pc1
    refine ⟨_,2,run1,by decide,pc1,first_keep s,?_⟩
    simp [first_word]

end HermiteSVP.Lll.WideOutput
