import Submission.WideInputLoop
import Submission.CellIo64Address
import Submission.CellIo64Model
import Submission.NormalizedEstimateMath

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.WideInput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellControl64 CellIo64
open Digit32MemorySplice (atOffset)

def stride (s : State) := rv64_divu
  (s.getMem (s.getReg .x29+8)-(s.getMem (s.getReg .x29)+8)) (s.getReg .x30*s.getReg .x30)
def source (s : State) := ((s.getReg .x18-(s.getMem (s.getReg .x29)+8)) >>> 3)*stride s+
  (s.getMem (s.getReg .x29)+8)
def limit (s : State) := source s+stride s
def top (s : State) := s.getMem (limit s+signExtend12 (-8))

theorem stride_eq (s : State) (heap base n limbs : Nat)
    (global : s.getReg .x29=BitVec.ofNat 64 heap) (size : s.getReg .x30=BitVec.ofNat 64 n)
    (start : s.getMem (s.getReg .x29)=BitVec.ofNat 64 base)
    (stop : s.getMem (slotAddress heap 1)=BitVec.ofNat 64 (base+8+8*n*n*limbs))
    (positive : 0<n) (small : n≤1024) (narrow : limbs≤5) :
    stride s=BitVec.ofNat 64 (8*limbs) := by
  have address : s.getReg .x29+8=slotAddress heap 1 := by rw [global,slotAddress,BitVec.ofNat_add];rfl
  rw [stride,start,address,stop,size,←BitVec.ofNat_mul,BitVec.ofNat_add (base+8),BitVec.ofNat_add base 8,
    BitVec.add_comm,show BitVec.ofNat 64 8=(8:Word) from rfl,BitVec.add_sub_cancel]
  have square : n*n≤1024*1024 := Nat.mul_le_mul small small
  have squarePos := Nat.mul_pos positive positive
  have lim : 8*n*n*limbs<2^64 := by
    have bound := Nat.mul_le_mul (Nat.mul_le_mul_left 8 square) narrow
    rw [←Nat.mul_assoc] at bound
    omega
  have exactSquare : (BitVec.ofNat 64 (n*n)).toNat=n*n := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [NormalizedEstimate.divu_value _ _ (by rw [exactSquare];exact squarePos),exactSquare,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim,Nat.mod_eq_of_lt (by omega : 8*limbs<2^64),
    show 8*n*n*limbs=8*limbs*(n*n) from by ring,Nat.mul_div_cancel _ squarePos]

theorem source_eq (s : State) (base n limbs i j : Nat)
    (start : s.getMem (s.getReg .x29)=BitVec.ofNat 64 base) (ptr : s.getReg .x18=inputAddress base n i j)
    (strideEq : stride s=BitVec.ofNat 64 (8*limbs)) (inside : n*j+i<n*n) (small : n≤1024) :
    source s=inputWideAddress base n limbs i j 0 := by
  have square := Nat.mul_le_mul small small
  have dec : inputAddress base n i j=BitVec.ofNat 64 (8*(n*j+i))+(BitVec.ofNat 64 base+8) := by
    unfold inputAddress
    rw [show base+8*(1+n*j+i)=8*(n*j+i)+(base+8) by omega,BitVec.ofNat_add,BitVec.ofNat_add base]
    rfl
  have shift : (BitVec.ofNat 64 (8*(n*j+i)) >>> 3)=BitVec.ofNat 64 (n*j+i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8*(n*j+i)<2^64),Nat.mod_eq_of_lt (by omega : n*j+i<2^64)]
    exact Nat.mul_div_cancel_left _ (by decide : 0<8)
  rw [source,start,ptr,dec,BitVec.add_sub_cancel,shift,strideEq,←BitVec.ofNat_mul,
    show (8:Word)=BitVec.ofNat 64 8 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_add,inputWideAddress]
  congr 1
  ring

theorem limit_eq (s : State) (base n limbs i j : Nat)
    (src : source s=inputWideAddress base n limbs i j 0)
    (strideEq : stride s=BitVec.ofNat 64 (8*limbs)) :
    limit s=inputWideAddress base n limbs i j limbs := by
  rw [limit,src,strideEq,inputWideAddress,inputWideAddress,←BitVec.ofNat_add]
  congr 1
  omega

theorem top_eq (s : State) (base n limbs i j : Nat) (positive : 0<limbs)
    (endAddr : limit s=inputWideAddress base n limbs i j limbs) :
    limit s+signExtend12 (-8)=inputWideAddress base n limbs i j (limbs-1) := by
  rw [endAddr,inputWideAddress,inputWideAddress,
    show base+8*(1+(n*j+i)*limbs+limbs)=base+8*(1+(n*j+i)*limbs+(limbs-1))+8 by omega,
    BitVec.ofNat_add,BitVec.add_assoc,show BitVec.ofNat 64 8+signExtend12 (-8)=0#64 from rfl,BitVec.add_zero]

theorem inside_index (n i j : Nat) (row : i<n) (col : j<n) : n*j+i<n*n := by
  have bound := Nat.mul_le_mul_left n col
  change n*(j+1)≤n*n at bound
  rw [Nat.mul_succ] at bound
  omega

end HermiteSVP.Lll.WideInput
