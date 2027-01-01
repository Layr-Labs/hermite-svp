import Submission.Digit32SignedAddMagnitudeComplete
import Submission.Digit32CompareComplete

set_option autoImplicit false
namespace HermiteSVP.Lll.Digit32SignedAdd.Dispatch
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbArithmetic

def entryIndex (subtract : Bool) : Nat := if subtract then 2 else 0
def Reserved (r : Reg) : Prop := r∉[.x2,.x3,.x5,.x6,.x10,.x12,.x13,.x14,.x18,.x19,.x23,.x28]

structure Input (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (subtract : Bool) (s : State) (m n : Nat) (sa sb : Bool) : Prop where
  pc : s.pc=pcAt start (entryIndex subtract)
  positiveA : 0<m
  positiveB : 0<n
  lengthA : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m
  lengthB : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n
  signA : s.getMem (s.getReg .x18-8)=bitWord sa
  signB : s.getMem (s.getReg .x19-8)=bitWord sb
  roomA : 16≤(s.getReg .x18).toNat
  roomB : 16≤(s.getReg .x19).toNat
  spaceA : (s.getReg .x18).toNat+8*m≤2^64
  spaceB : (s.getReg .x19).toNat+8*n≤2^64
  accessA : Compare.Access whole regions (s.getReg .x18) m
  accessB : Compare.Access whole regions (s.getReg .x19) n
  headersA : ∀ offset∈[16,8],MemoryCopy.allows regions whole (s.getReg .x18-BitVec.ofNat 64 offset) false=true ∧ accessValid (s.getReg .x18-BitVec.ofNat 64 offset) 8=true
  headersB : ∀ offset∈[16,8],MemoryCopy.allows regions whole (s.getReg .x19-BitVec.ofNat 64 offset) false=true ∧ accessValid (s.getReg .x19-BitVec.ofNat 64 offset) 8=true
  digitsA : Digits (s.readWords (s.getReg .x18) m)
  digitsB : Digits (s.readWords (s.getReg .x19) n)
  canonicalA : Digit32Cell.Canonical (s.readWords (s.getReg .x18) m)
  canonicalB : Digit32Cell.Canonical (s.readWords (s.getReg .x19) n)

structure Ordered (start : Nat) (s t : State) (m n : Nat) (sa sb : Bool) (subtract swap : Bool) : Prop where
  pc : t.pc=pcAt start (Arithmetic.prepIndex subtract)
  pointerA : t.getReg .x18=if swap then s.getReg .x19 else s.getReg .x18
  pointerB : t.getReg .x19=if swap then s.getReg .x18 else s.getReg .x19
  lengthA : t.getReg .x12=BitVec.ofNat 64 (max m n)
  lengthB : t.getReg .x13=BitVec.ofNat 64 (min m n)
  chosenA : (if swap then n else m)=max m n
  chosenB : (if swap then m else n)=min m n
  sign : t.getReg .x28=bitWord (if swap then sb else sa)
  operation : subtract=(sa != sb)
  larger : subtract=true →
    Digit32.value (t.readWords (t.getReg .x19) (min m n))≤Digit32.value (t.readWords (t.getReg .x18) (max m n))

structure Result (start : Nat) (s t : State) (m n : Nat) (sa sb : Bool) : Prop where
  memory : t.mem=s.mem
  registers : ∀ r,Reserved r → t.getReg r=s.getReg r
  saved : t.getReg .x23=s.getReg .x20
  route : (∃ subtract swap,Ordered start s t m n sa sb subtract swap) ∨
    (t.pc=pcAt start 62 ∧ sa≠sb ∧ Digit32.value (s.readWords (s.getReg .x18) m)=Digit32.value (s.readWords (s.getReg .x19) n))

end HermiteSVP.Lll.Digit32SignedAdd.Dispatch
