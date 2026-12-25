import Submission.Digit32Cell
import Submission.NativeInput
import SignedEncoding

/-! A signed, little-endian sequence of RV64 words is converted to normalized
base-2^32 magnitude digits. The incoming carry represents a pending plus one
for a negative entry. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option Elab.async false
namespace HermiteSVP.Lll.WideInput
open RiscvZkvm.Rv64 Riscv WordArithmetic Digit32
open Digit32Cell (normalize trim)

def flag (neg : Bool) : Word := BitVec.ofNat 64 neg.toNat
def mask (neg : Bool) : Word := 0-flag neg
def flip (neg : Bool) (w : Word) : Word := w ^^^ mask neg
def part (neg : Bool) (w c : Word) : Word := flip neg w+c
def next (neg : Bool) (w c : Word) : Word := carry (flip neg w) c
def pair (w : Word) : List Word := [low w,high w]
def magnitude (neg : Bool) : Nat → Word → (Nat → Word) → List Word
  | 0,_,_ => []
  | n+1,c,f => pair (part neg (f 0) c) ++ magnitude neg n (next neg (f 0) c) (fun k => f (k+1))

theorem pair_value (w : Word) : value (pair w)=w.toNat := by
  simp only [pair,value,Nat.mul_zero,Nat.add_zero,low_toNat,high_toNat,Nat.mod_add_div]

theorem magnitude_digits (neg : Bool) (n : Nat) (c : Word) (f : Nat → Word) :
    Digits (magnitude neg n c f) := by
  induction n generalizing c f with
  | zero => simp [Digits,magnitude]
  | succ n ih =>
    intro w hw
    simp only [magnitude,pair,List.cons_append,List.nil_append,List.mem_cons] at hw
    rcases hw with rfl|rfl|entry
    · exact low_digit _
    · exact high_digit _
    · exact ih _ _ w entry

theorem magnitude_value (neg : Bool) (n : Nat) (c : Word) (f : Nat → Word) :
    (value (magnitude neg (n+1) c f) : Int)=(part neg (f 0) c).toNat+
      (2:Int)^64*value (magnitude neg n (next neg (f 0) c) (fun i => f (i+1))) := by
  rw [magnitude,value_append,pair_value,Nat.cast_add,Nat.cast_mul]
  rw [show (↑(base^(pair (part neg (f 0) c)).length):Int)=(2:Int)^64 from by change (↑(base^2):Int)=_;norm_num [base]]

theorem magnitude_pos (n : Nat) (f : Nat → Word) (positive : 0<n) (top : (f (n-1)).msb=false) :
    (value (magnitude false n 0 f):Int)=decodeSigned n f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  clear positive
  have p (w : Word) : part false w 0=w := by
    change (w ^^^ 0#64)+0#64=w
    rw [BitVec.xor_zero,BitVec.add_zero]
  have c0 (w : Word) : next false w 0=0 := by
    unfold next carry
    simp only [show (0:Word)=0#64 from rfl,BitVec.add_zero,BitVec.ult_eq_decide,decide_eq_true_eq,lt_self_iff_false,ite_false]
  induction k generalizing f with
  | zero =>
    change (f 0).msb=false at top
    rw [magnitude_value,p,decodeSigned,BitVec.toInt_eq_msb_cond,top]
    simp [magnitude,value]
  | succ k ih =>
    have top2 : ((fun i => f (i+1)) (k+1-1)).msb=false := top
    rw [magnitude_value,p,c0,decodeSigned,ih (fun i => f (i+1)) top2]

theorem neg_part (w c : Word) (_small : c.toNat≤1) :
    ((part true w c).toNat:Int)+(2:Int)^64*(next true w c).toNat=
      (2:Int)^64-1-w.toNat+c.toNat := by
  have eq := add_exact (flip true w) c
  have bound := w.isLt
  unfold flip mask flag at eq
  rw [show (0-BitVec.ofNat 64 true.toNat : Word)=BitVec.allOnes 64 from rfl] at eq
  change (↑((w ^^^ BitVec.allOnes 64)+c).toNat:Int)+(2:Int)^64*(carry (w ^^^ BitVec.allOnes 64) c).toNat=_
  rw [BitVec.xor_allOnes] at eq ⊢
  rw [BitVec.toNat_not] at eq
  unfold radix at eq
  omega

theorem magnitude_neg (n : Nat) (c : Word) (f : Nat → Word) (positive : 0<n)
    (top : (f (n-1)).msb=true) (small : c.toNat≤1) :
    (value (magnitude true n c f):Int)= -decodeSigned n f+c.toNat-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  clear positive
  induction k generalizing c f with
  | zero =>
    change (f 0).msb=true at top
    have bound := BitVec.toNat_ge_of_msb_true top
    have eq := neg_part (f 0) c small
    rw [magnitude_value,decodeSigned,BitVec.toInt_eq_msb_cond,top]
    simp only [magnitude,value,Nat.cast_zero,ite_true]
    norm_num at bound ⊢
    omega
  | succ k ih =>
    have eq := neg_part (f 0) c small
    have top2 : ((fun i => f (i+1)) (k+1-1)).msb=true := top
    rw [magnitude_value,decodeSigned,ih (next true (f 0) c) (fun i => f (i+1)) (carry_le_one _ _) top2]
    simp only [Nat.succ_eq_add_one]
    omega

theorem magnitude_correct (n : Nat) (f : Nat → Word) (positive : 0<n)
    (neg : Bool) (top : (f (n-1)).msb=neg) :
    Digit32Cell.signedValue neg (magnitude neg n (flag neg) f)=decodeSigned n f := by
  cases neg
  · exact magnitude_pos n f positive top
  · have result := magnitude_neg n 1 f positive top (by decide)
    change -(value (magnitude true n 1 f):Int)=_
    change (value (magnitude true n 1 f):Int)= -decodeSigned n f+1-1 at result
    omega

end HermiteSVP.Lll.WideInput
