import Submission.WideInputMath
import Submission.Digit32TrimBinding

/-! The highest nonzero digit index plus one is tracked as the words arrive.
The empty prefix starts with length one, the canonical representation of zero. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
namespace HermiteSVP.Lll.WideInput
open RiscvZkvm.Rv64 Riscv WordArithmetic Digit32
open Digit32Cell (normalize trim)

def nz (w : Word) : Word := if (0:Word).ult w then 1 else 0
def update (length index w : Word) : Word := length+((index+nz (high w))-length)*nz w
def used (xs : List Word) : Word := BitVec.ofNat 64 (normalize xs).length

theorem nz_zero : nz 0=0 := rfl
theorem nz_one (w : Word) (ne : w≠0) : nz w=1 := by
  have positive : 0 < w.toNat := Nat.pos_of_ne_zero (fun h => ne (BitVec.eq_of_toNat_eq h))
  simp only [nz,BitVec.ult_eq_decide,decide_eq_true_eq,show (0:Word).toNat=0 from rfl,
    positive,ite_true]

theorem trim_tail_zero (xs : List Word) : trim (xs++[0])=trim xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,trim,ih]

theorem trim_tail_nonzero (xs : List Word) (w : Word) (nonzero : w≠0) :
    trim (xs++[w])=xs++[w] := by
  induction xs with
  | nil => simp only [List.nil_append,trim,nonzero,and_false,ite_false]
  | cons x xs ih => simp [trim,ih]

theorem used_tail_zero (xs : List Word) : used (xs++[0])=used xs := by
  simp only [used,Digit32Cell.normalize,trim_tail_zero]
theorem used_tail_nonzero (xs : List Word) (w : Word) (nonzero : w≠0) :
    used (xs++[w])=BitVec.ofNat 64 (xs.length+1) := by
  simp [used,Digit32Cell.normalize,trim_tail_nonzero xs w nonzero]

theorem append_pair (xs : List Word) (w : Word) :
    update (used xs) (BitVec.ofNat 64 (xs.length+1)) w=used (xs++pair w) := by
  have shape : xs++pair w=(xs++[low w])++[high w] := by simp [pair]
  rw [shape,update]
  by_cases zero : w=0
  · subst w
    rw [nz_zero,show low 0=0 from rfl,show high 0=0 from rfl,used_tail_zero,used_tail_zero]
    rw [show (0:Word)=0#64 from rfl,BitVec.mul_zero,BitVec.add_zero]
  · rw [nz_one w zero,show (1:Word)=1#64 from rfl,BitVec.mul_one,BitVec.add_comm (used xs),
      BitVec.sub_add_cancel]
    by_cases top : high w=0
    · have bottom : low w≠0 := by
        intro empty
        have val := pair_value w
        simp only [pair,value,top,empty,show (0:Word).toNat=0 from rfl,Nat.mul_zero,Nat.add_zero] at val
        exact zero (BitVec.eq_of_toNat_eq val.symm)
      rw [top,nz_zero,show (0:Word)=0#64 from rfl,BitVec.add_zero]
      exact (used_tail_nonzero xs _ bottom).symm.trans (used_tail_zero _).symm
    · rw [nz_one _ top,used_tail_nonzero _ _ top,List.length_append,List.length_singleton,
        BitVec.ofNat_add (xs.length+1) 1]
      rfl

end HermiteSVP.Lll.WideInput
