import Submission.Digit32SignedAddMagnitudeComplete
import Submission.Digit32SignedAddEqual

namespace HermiteSVP.Lll.Digit32SignedAdd
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbArithmetic LimbMemory SignedMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Complete callable result, including initialization capacity and caller data frame. -/
structure Outcome (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (source target : State) (capacity maximum cycles : Nat) (expected : Int) : Prop where
  execution : Cps whole regions source target cycles
  cycleBound : cycles≤26*maximum+80
  pc : target.pc=pcAt start 121
  value : Digit32Cell.value target (source.getReg .x20)=expected
  valid : Digit32Cell.Valid target (source.getReg .x20) capacity
  pointer : target.getReg .x20=source.getReg .x20
  reserved : ∀r,r=.x1 ∨ r=.x29 ∨ r=.x30 → target.getReg r=source.getReg r
  frame : ∀address,(∀i<capacity,address≠source.getReg .x20+BitVec.ofNat 64 (8*i)) →
    address≠source.getReg .x20-16 → address≠source.getReg .x20-8 → target.getMem address=source.getMem address

theorem complete_regular (subtract : Bool) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (source dispatch : State)
    (count tail capacity prefixCycles : Nat) (negative : Bool) (expected : Int)
    (fits : count+tail+1≤capacity) (prefixBound : prefixCycles≤6*(count+tail)+61)
    (before : Cps whole regions source dispatch prefixCycles)
    (memory : dispatch.mem=source.mem) (output : dispatch.getReg .x20=source.getReg .x20)
    (reserved : ∀r,r=.x1 ∨ r=.x29 ∨ r=.x30 → dispatch.getReg r=source.getReg r)
    (input : Arithmetic.Input whole regions start subtract count tail dispatch)
    (values : Arithmetic.ValueInput subtract count tail dispatch negative)
    (meaning : Digit32Cell.signedValue negative (dispatch.readWords (dispatch.getReg .x18) (count+tail))+
      Digit32Cell.signedValue (if subtract then !negative else negative) (dispatch.readWords (dispatch.getReg .x19) count)=expected) :
    Outcome whole regions start source (Arithmetic.completed subtract count tail dispatch) capacity (count+tail)
      (prefixCycles+Arithmetic.completeSteps subtract count tail dispatch) expected := by
  constructor
  · exact before.trans (Arithmetic.completed_cps subtract whole regions start bounded placed count tail dispatch input)
  · have bound := Arithmetic.completeSteps_bound subtract count tail dispatch input.positive
    omega
  · exact Arithmetic.completed_pc subtract whole regions start count tail dispatch input
  · have h := (Arithmetic.completed_semantic subtract count tail dispatch negative values).trans meaning
    rw [output] at h
    exact h
  · have h := Arithmetic.completed_valid subtract count tail capacity dispatch negative values fits
    rw [output] at h
    exact h
  · exact (Arithmetic.completed_pointer subtract count tail input.positive dispatch input.lenA input.saved).trans output
  · intro r hr
    exact (Arithmetic.completed_register subtract count tail dispatch r
      (by rcases hr with rfl|rfl|rfl <;> simp)).trans (reserved r hr)
  · intro address outside lengthApart signApart
    have h := Arithmetic.completed_frame subtract count tail dispatch negative values address
      (by intro i hi;rw [output];exact outside i (by omega))
      (by rw [output];exact lengthApart) (by rw [output];exact signApart)
    exact h.trans (congrFun memory address)

theorem complete_equal (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (source dispatch : State)
    (maximum capacity prefixCycles : Nat) (fits : maximum+1≤capacity) (prefixBound : prefixCycles≤6*maximum+61)
    (before : Cps whole regions source dispatch prefixCycles)
    (memory : dispatch.mem=source.mem) (output : dispatch.getReg .x20=source.getReg .x20)
    (reserved : ∀r,r=.x1 ∨ r=.x29 ∨ r=.x30 → dispatch.getReg r=source.getReg r)
    (pc : dispatch.pc=pcAt start 62) (saved : dispatch.getReg .x23=dispatch.getReg .x20)
    (room : 16≤(source.getReg .x20).toNat) (space : (source.getReg .x20).toNat+8≤2^64)
    (permit : MemoryCopy.allows regions whole (source.getReg .x20) true=true)
    (read : MemoryCopy.allows regions whole (source.getReg .x20) false=true)
    (align : accessValid (source.getReg .x20) 8=true)
    (lengthPermit : MemoryCopy.allows regions whole (source.getReg .x20-16) true=true)
    (signPermit : MemoryCopy.allows regions whole (source.getReg .x20-8) true=true)
    (lengthAligned : accessValid (source.getReg .x20-16) 8=true)
    (signAligned : accessValid (source.getReg .x20-8) 8=true) :
    Outcome whole regions start source (Equal.completed dispatch) capacity maximum
      (prefixCycles+Equal.steps dispatch) 0 := by
  constructor
  · apply before.trans
    apply Equal.completed_cps whole regions start bounded placed dispatch pc saved
    · rw [output];exact permit
    · rw [output];exact read
    · rw [output];exact align
    · rw [output];exact lengthPermit
    · rw [output];exact signPermit
    · rw [output];exact lengthAligned
    · rw [output];exact signAligned
  · have h := Equal.steps_bound dispatch
    omega
  · exact Equal.completed_pc dispatch saved start pc
  · have h := Equal.completed_value dispatch saved (by rw [output];exact room) (by rw [output];exact space)
    rw [output] at h
    exact h
  · have h := Equal.completed_valid dispatch capacity (by omega) saved (by rw [output];exact room) (by rw [output];exact space)
    rw [output] at h
    exact h
  · exact (Equal.completed_pointer dispatch saved).trans output
  · intro r hr
    exact (Equal.completed_register dispatch r (by rcases hr with rfl|rfl|rfl <;> simp)).trans (reserved r hr)
  · intro address outside lengthApart signApart
    have apart : address≠dispatch.getReg .x20 := by
      rw [output]
      simpa only [Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using outside 0 (by omega)
    have h := Equal.completed_frame dispatch saved address apart
      (by rw [output];exact lengthApart) (by rw [output];exact signApart)
    exact h.trans (congrFun memory address)

end HermiteSVP.Lll.Digit32SignedAdd
