import Submission.Digit32MultiplyRows

namespace HermiteSVP.Lll.Digit32MultiplyRow
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 StraightExecution
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

private theorem bne_pc (s : State) (r1 r2 : Reg) (d : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 d)).pc=
      if s.getReg r1 != s.getReg r2 then s.pc+signExtend13 d else s.pc+4 := by
  simp only [execInstrBr]
  split <;> rfl

theorem advance_counter (s : State) : (advance s).getReg .x22=s.getReg .x22-1 := by
  change s.getReg .x22+signExtend12 (-1)=s.getReg .x22-1
  rw [BitVec.sub_eq_add_neg]
  rfl

def rowsPC (offset count : Nat) : Word :=
  if count=0 then BitVec.ofNat 64 (4096+4*(offset+40)) else BitVec.ofNat 64 (4096+4*(offset+17))

theorem finish_pc (s : State) (offset count : Nat) (bound : count<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 (count+1))
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+35))) :
    (finish s).pc=rowsPC offset count := by
  have countEq : (advance s).getReg .x22=BitVec.ofNat 64 count := by
    rw [advance_counter,counter,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have nextPC : (advance s).pc=BitVec.ofNat 64 (4096+4*(offset+39)) := by
    rw [advance_pc,pc]
    have eq : 4096+4*(offset+35)+16=4096+4*(offset+39) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  rw [finish,bne_pc,countEq]
  change (if BitVec.ofNat 64 count != (0 : Word) then (advance s).pc+signExtend13 (-88)
    else (advance s).pc+4)=_
  by_cases zero : count=0
  · subst count
    change (advance s).pc+4=rowsPC offset 0
    rw [nextPC,rowsPC,if_pos rfl]
    have eq : 4096+4*(offset+39)+4=4096+4*(offset+40) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  · have nonzero : (BitVec.ofNat 64 count : Word)≠0 := by
      intro same
      have equal := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at equal
      exact zero equal
    have unequal : ((BitVec.ofNat 64 count : Word) != 0)=true := by simpa only [bne_iff_ne] using nonzero
    rw [unequal,rowsPC,if_neg zero,nextPC]
    change BitVec.ofNat 64 (4096+4*(offset+39))+(-88 : Word)=_
    have eq : 4096+4*(offset+17)+88=4096+4*(offset+39) := by omega
    rw [←eq,BitVec.ofNat_add,BitVec.add_assoc,show (88#64)+(-88 : Word)=0#64 by decide,BitVec.add_zero]

theorem row_counter (n : Nat) (s : State) (count : Nat)
    (counter : s.getReg .x22=BitVec.ofNat 64 (count+1)) :
    (row n s).getReg .x22=BitVec.ofNat 64 count := by
  rw [(row_pointers n s).2.2,counter,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem row_pc (s : State) (offset n count : Nat) (positive : 0<n) (nBound : n<2^64)
    (bound : count<2^64) (counter : s.getReg .x22=BitVec.ofNat 64 (count+1))
    (length : s.getReg .x23=BitVec.ofNat 64 n)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+17))) :
    (row n s).pc=rowsPC offset count := by
  have counterCore : (core n s).getReg .x22=BitVec.ofNat 64 (count+1) := by
    rw [core,Digit32Loop.repeat_register .mac n (setup s) .x22 (by simp),setup_register s .x22 (by simp),counter]
  have startPC : (setup s).pc=BitVec.ofNat 64 (4096+4*(offset+22)) := by
    rw [setup_pc,pc]
    have eq : 4096+4*(offset+17)+20=4096+4*(offset+22) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  have corePC : (core n s).pc=BitVec.ofNat 64 (4096+4*(offset+35)) := by
    have h := Digit32Loop.repeat_pc .mac (offset+22) n nBound (setup s)
      ((setup_inputs s).2.2.2.2.trans length)
      (by simpa only [Digit32Loop.loopPC,show n≠0 by omega,ite_false] using startPC)
    simpa only [core,Digit32Loop.Kind.steps,show offset+22+9+4=offset+35 by omega] using h
  exact finish_pc (core n s) offset count bound counterCore corePC

def RowsAccess (image : Image) (regions : Option MemoryRegions) (a b output : Word) (m n : Nat) : Prop :=
  ∀ i < m,
    MemoryCopy.allows regions image (a+BitVec.ofNat 64 (8*i)) false=true ∧
    accessValid (a+BitVec.ofNat 64 (8*i)) 8=true ∧
    Digit32Loop.Access image regions b (output+BitVec.ofNat 64 (8*i)) n ∧
    MemoryCopy.allows regions image ((output+BitVec.ofNat 64 (8*i))+BitVec.ofNat 64 (8*n)) true=true ∧
    accessValid ((output+BitVec.ofNat 64 (8*i))+BitVec.ofNat 64 (8*n)) 8=true

theorem rows_at (image : Image) (offset : Nat) (bounded : offset+53<2^40)
    (codeAt : ∀ j < 53,image.code[offset+j]?=Digit32FullMultiply.image.code[j]?)
    (regions : Option MemoryRegions) (m n : Nat) (positive : 0<n) (nBound : n<2^64) (mBound : m<2^64)
    (s : State) (counter : s.getReg .x22=BitVec.ofNat 64 m) (length : s.getReg .x23=BitVec.ofNat 64 n)
    (pc : s.pc=rowsPC offset m)
    (access : RowsAccess image regions (s.getReg .x24) (s.getReg .x25) (s.getReg .x27) m n) (fuel : Nat) :
    execute image ((13*n+10)*m+fuel) s regions=
      (execute image fuel (rows m n s) regions).charge ((14*n+10)*m) := by
  induction m generalizing s with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,rows_zero] using (charge_zero (execute image fuel s regions)).symm
  | succ m ih =>
    have startPC : s.pc=BitVec.ofNat 64 (4096+4*(offset+17)) := by
      simpa only [rowsPC,show m+1≠0 by omega,ite_false] using pc
    have nextLength : (row n s).getReg .x23=BitVec.ofNat 64 n :=
      (row_register n s .x23 (by simp)).trans length
    have nextAccess : RowsAccess image regions ((row n s).getReg .x24) ((row n s).getReg .x25)
        ((row n s).getReg .x27) m n := by
      intro i hi
      rw [(row_pointers n s).1,(row_pointers n s).2.1,row_register n s .x25 (by simp),
        Digit32Loop.address_next,Digit32Loop.address_next]
      exact access (i+1) (by omega)
    have recur := ih (by omega) (row n s) (row_counter n s m counter) nextLength
      (row_pc s offset n m positive nBound (by omega) counter length startPC) nextAccess
    have first := access 0 (by omega)
    simp only [Nat.mul_zero,BitVec.add_zero] at first
    rw [show (13*n+10)*(m+1)+fuel=13*n+10+((13*n+10)*m+fuel) by rw [Nat.mul_succ];omega,
      row_at image offset bounded codeAt s n positive nBound length startPC _ regions
        first.1 first.2.1 first.2.2.1 first.2.2.2.1 first.2.2.2.2,recur,charge_add]
    simp only [rows_succ,Nat.mul_succ,Nat.add_comm]

theorem rows_counter (m n : Nat) (s : State) (counter : s.getReg .x22=BitVec.ofNat 64 m) :
    (rows m n s).getReg .x22=0 := by
  induction m generalizing s with
  | zero => exact counter
  | succ m ih => rw [rows_succ];exact ih (row n s) (row_counter n s m counter)

theorem rows_pc (offset m n : Nat) (positive : 0<n) (nBound : n<2^64) (mBound : m<2^64)
    (s : State) (counter : s.getReg .x22=BitVec.ofNat 64 m) (length : s.getReg .x23=BitVec.ofNat 64 n)
    (pc : s.pc=rowsPC offset m) :
    (rows m n s).pc=BitVec.ofNat 64 (4096+4*(offset+40)) := by
  induction m generalizing s with
  | zero => exact pc
  | succ m ih =>
    have startPC : s.pc=BitVec.ofNat 64 (4096+4*(offset+17)) := by
      simpa only [rowsPC,show m+1≠0 by omega,ite_false] using pc
    rw [rows_succ]
    exact ih (by omega) (row n s) (row_counter n s m counter)
      ((row_register n s .x23 (by simp)).trans length)
      (row_pc s offset n m positive nBound (by omega) counter length startPC)

end HermiteSVP.Lll.Digit32MultiplyRow
