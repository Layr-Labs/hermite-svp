import Submission.Digit32FloorEntryMemory
import Submission.Digit32FloorEntrySafety
import Submission.Digit32FloorEntryCompareComplete
import Submission.Digit32FloorEntryScan
import Submission.Digit32FloorGeometry
import Submission.Digit32FloorMath

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbArithmetic LimbMemory Digit32MemorySplice

def magnitudeA (s : State) (n : Nat) : Nat := Digit32.value (s.readWords (s.getReg .x18) n)
def magnitudeD (s : State) (m : Nat) : Nat := Digit32.value (s.readWords (s.getReg .x19) m)
def topD (s : State) (m : Nat) : Word := s.getMem (atOffset (s.getReg .x19) (m-1))

structure Input (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (s : State) (heap n m : Nat) (negative : Bool) : Prop where
  pc : s.pc=pcAt start 0
  base : s.getReg .x17=BitVec.ofNat 64 heap
  fits : Digit32FloorGeometry.Fits heap
  nPositive : 0<n
  mPositive : 0<m
  nCapacity : n≤18022400
  mCapacity : m≤18022400
  nWord : inputN s=BitVec.ofNat 64 n
  mWord : inputM s=BitVec.ofNat 64 m
  sign : inputSign s=bitWord negative
  nSpace : (s.getReg .x18).toNat+8*n≤2^64
  mSpace : (s.getReg .x19).toNat+8*m≤2^64
  nRead : Compare.Access whole regions (s.getReg .x18) n
  mRead : Compare.Access whole regions (s.getReg .x19) m
  nHeader : Read whole regions (s.getReg .x18-16)
  mHeader : Read whole regions (s.getReg .x19-16)
  signHeader : Read whole regions (s.getReg .x18-8)
  workspace : Digit32FloorGeometry.Access whole regions heap
  sourceA : Digit32FloorGeometry.OutsideScratch heap (s.getReg .x18) n
  sourceD : Digit32FloorGeometry.OutsideScratch heap (s.getReg .x19) m
  outA : ∀i<n,s.getReg .x20≠atOffset (s.getReg .x18) i
  outD : ∀i<m,s.getReg .x20≠atOffset (s.getReg .x19) i
  outRoom : 16≤(s.getReg .x20).toNat
  outSpace : (s.getReg .x20).toNat+8*n≤2^64
  output : Digit32FloorGeometry.OutsideScratch heap (s.getReg .x20) n
  outRead : ∀i<n,Read whole regions (atOffset (s.getReg .x20) i)
  outWrite : ∀i<n,Write whole regions (atOffset (s.getReg .x20) i)
  outLength : Write whole regions (s.getReg .x20-16)
  outSign : Write whole regions (s.getReg .x20-8)
  aDigits : Digits (s.readWords (s.getReg .x18) n)
  dDigits : Digits (s.readWords (s.getReg .x19) m)
  aCanonical : Digit32Cell.Canonical (s.readWords (s.getReg .x18) n)
  dCanonical : Digit32Cell.Canonical (s.readWords (s.getReg .x19) m)
  dPositive : 0<magnitudeD s m

def Kept (r : Reg) : Prop := r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x22,.x23,.x28]

structure Basic (s t : State) (n m : Nat) (negative : Bool) : Prop where
  keep : ∀r,Kept r → t.getReg r=s.getReg r
  numerator : t.getReg .x22=BitVec.ofNat 64 n
  denominator : t.getReg .x23=BitVec.ofNat 64 m
  sign : t.getReg .x28=bitWord negative
  frame : Frame s t (s.getReg .x17) (s.getReg .x20)
  spills : ∀i<6,t.getMem (control s (8*i))=savedValue s i

structure Common (s t : State) (n m : Nat) (negative : Bool) : Prop where
  registers : ∀r,r∈[.x1,.x17,.x29,.x30] → t.getReg r=s.getReg r
  sign : t.getReg .x28=bitWord negative
  frame : Frame s t (s.getReg .x17) (s.getReg .x20)
  sourceA : t.readWords (s.getReg .x18) n=s.readWords (s.getReg .x18) n
  sourceD : t.readWords (s.getReg .x19) m=s.readWords (s.getReg .x19) m
  spills : ∀i<6,t.getMem (control s (8*i))=savedValue s i

structure Direct (start : Nat) (s t : State) (n m : Nat) (negative : Bool) : Prop extends Common s t n m negative where
  pc : t.pc=pcAt start 238
  count : t.getReg .x31=1
  destination : t.getReg .x19=s.getReg .x20
  output : t.getReg .x20=s.getReg .x20
  digit : Digit (t.getMem (s.getReg .x20))
  magnitude : (t.getMem (s.getReg .x20)).toNat=Digit32FloorMath.magnitude negative (magnitudeA s n) (magnitudeD s m)

structure Greater (start : Nat) (s t : State) (n m : Nat) (negative : Bool) : Prop extends Common s t n m negative where
  pc : t.pc=pcAt start 63
  greater : magnitudeD s m<magnitudeA s n
  ordered : m≤n
  source : t.getReg .x18=s.getReg .x18
  count : t.getReg .x21=BitVec.ofNat 64 n
  numerator : t.getReg .x22=BitVec.ofNat 64 n
  denominator : t.getReg .x23=BitVec.ofNat 64 m
  destination : t.getReg .x20=uPointer s
  u : t.getReg .x24=uPointer s
  v : t.getReg .x25=vPointer s
  q : t.getReg .x26=qPointer s
  shift : t.getReg .x10=BitVec.ofNat 64 (normalizationShift (topD s m).toNat)
  small : (t.getReg .x10).toNat≤31
  zero : t.getReg .x11=0
  shiftSpill : t.getMem (control s 48)=t.getReg .x10
  uSpill : t.getMem (control s 64)=uPointer s
  vSpill : t.getMem (control s 72)=vPointer s
  qSpill : t.getMem (control s 80)=qPointer s

end HermiteSVP.Lll.Digit32FloorEntry
