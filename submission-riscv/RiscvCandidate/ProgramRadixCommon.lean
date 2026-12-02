import RiscvCandidate.ProgramDivLoop
import RiscvCandidate.ProgramDivPacked

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub wordShift wordReadCount regSetReg regSetMem memSetMem
  regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def DigitsFrom (s : State) (base : Word) (start : Nat) (digits : List Nat) : Prop :=
  ∀ j < digits.length, s.getMem (limbAddress base (start+j)) = BitVec.ofNat 64 (digits[j]?.getD 0)

def FusedStable (s t : State) : Prop :=
  ∀ reg ∈ [Reg.x2,.x6,.x10,.x11,.x12,.x13,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x27],
    t.getReg reg=s.getReg reg

theorem FusedStable.trans {a b c : State} (first : FusedStable a b) (second : FusedStable b c) :
    FusedStable a c := fun reg member => (second reg member).trans (first reg member)

theorem pointer_limb (base : Word) (i : Nat) :
    wordAddress base (8*i)+16=limbAddress base i := by
  unfold wordAddress limbAddress
  change base+BitVec.ofNat 64 (8*i)+BitVec.ofNat 64 16 = _
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_comm (8*i) 16]

theorem pointer_next (base : Word) (i : Nat) :
    wordAddress base (8*i)+8#64=wordAddress base (8*(i+1)) := by
  unfold wordAddress
  change base+BitVec.ofNat 64 (8*i)+BitVec.ofNat 64 8 = _
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.mul_succ]

theorem read_next_window
    {s t : State} {base dest : Word} {head : Nat} {digits : List Nat} {start : Nat}
    (prior : DigitsFrom s base start (head::digits))
    (memory : ∀ address, address ≠ limbAddress dest start → t.getMem address=s.getMem address)
    (source : SlotSafe base) (output : SlotSafe dest) (apart : base=dest ∨ SlotsDisjoint base dest)
    (capacity : start+digits.length+1 ≤ 256) :
    DigitsFrom t base (start+1) digits := by
  intro i inside
  have disjoint : limbAddress base (start+1+i) ≠ limbAddress dest start := by
    rcases apart with rfl | separate
    · exact slotLimb_distinct source _ _ (by unfold Program.limbCapacity; omega)
        (by unfold Program.limbCapacity; omega) (by omega)
    · exact wordAddress_separate source output separate (16+8*(start+1+i)) (16+8*start)
        (by unfold Program.integerBytes; omega) (by unfold Program.integerBytes; omega)
  rw [memory _ disjoint]
  simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 i] using
    prior (i+1) (by simp; omega)

end HermiteSVP.RiscvCandidate.RadixDivision
