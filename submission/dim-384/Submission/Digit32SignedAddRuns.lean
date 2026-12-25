import Submission.Digit32SignedAddImage
import Submission.Digit32CompareMath

namespace HermiteSVP.Lll.Digit32SignedAdd
open RiscvZkvm.Rv64 Riscv RiscvCandidate StraightExecution

/-- Continuation equality for paths whose instructions all cost one cycle. -/
def Cps (image : Image) (regions : Option MemoryRegions) (s t : State) (cycles : Nat) : Prop :=
  ∀fuel,execute image (cycles+fuel) s regions=(execute image fuel t regions).charge cycles

theorem Cps.zero (image : Image) (regions : Option MemoryRegions) (s : State) : Cps image regions s s 0 := by
  intro fuel
  rw [Nat.zero_add,charge_zero]

theorem Cps.trans {image : Image} {regions : Option MemoryRegions} {s t u : State} {a b : Nat}
    (first : Cps image regions s t a) (second : Cps image regions t u b) : Cps image regions s u (a+b) := by
  intro fuel
  rw [Nat.add_assoc,first,second,charge_add]

/-- Placement of the complete fixed signed arithmetic image inside a larger image. -/
def Placed (whole : Image) (start : Nat) : Prop :=
  ∀i<121,whole.code[start+i]?=image.code[i]?

def pcAt (start index : Nat) : Word := BitVec.ofNat 64 (4096+4*(start+index))

theorem pcAt_add (start i j : Nat) : pcAt start i+BitVec.ofNat 64 (4*j)=pcAt start (i+j) := by
  have equal : 4096+4*(start+i)+4*j=4096+4*(start+(i+j)) := by omega
  simpa only [pcAt,BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) equal

end HermiteSVP.Lll.Digit32SignedAdd
