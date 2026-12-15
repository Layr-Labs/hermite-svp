import Submission.Digit32FloorEntryAdapter
import Submission.Digit32FloorEntryComplete

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.Digit32Floor
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory Digit32MemorySplice
open Digit32FloorEntry

/-- Covers entry dispatch, normalization, exact division, rounding, and canonicalization. -/
def budget (n m : Nat) : Nat := 19*n+16*m+(n-m+1)*(30*m+87)+225

structure Completion (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (s result : State) (heap n m : Nat) (negative : Bool) (steps cycles : Nat) : Prop where
  pc : result.pc=pcAt start 251
  registers : ∀r,r∈[.x1,.x17,.x29,.x30] → result.getReg r=s.getReg r
  pointer : result.getReg .x20=s.getReg .x20
  value : Digit32Cell.value result (s.getReg .x20)=
    (Digit32FloorMath.signedNat negative (magnitudeA s n)).fdiv (magnitudeD s m : Int)
  valid : Digit32Cell.Valid result (s.getReg .x20) n
  frame : ∀ address,(address.toNat<heap ∨ heap+Digit32FloorGeometry.bytes≤address.toNat) →
    address≠s.getReg .x20-16 → address≠s.getReg .x20-8 →
    (∀i<n,address≠atOffset (s.getReg .x20) i) → result.getMem address=s.getMem address
  execution : ∀fuel,execute whole (steps+fuel) s regions=(execute whole fuel result regions).charge cycles
  steps_bound : steps≤budget n m
  cycles_bound : cycles≤budget n m

variable {whole : Image} {regions : Option MemoryRegions} {start : Nat} {s t result : State}
  {heap n m steps cycles : Nat} {negative : Bool}

theorem Completion.cell_value (input : Input whole regions start s heap n m negative)
    (completed : Completion whole regions start s result heap n m negative steps cycles)
    (positive : 0<Digit32Cell.value s (s.getReg .x19)) :
    Digit32Cell.value result (s.getReg .x20)=
      (Digit32Cell.value s (s.getReg .x18)).fdiv (Digit32Cell.value s (s.getReg .x19)) := by
  rw [input.aValue,input.dValue positive]
  exact completed.value

theorem complete_direct (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start)
    (exit : Direct start s t n m negative) (headSteps : Nat) (headBound : headSteps≤8*n+170)
    (entry : Cps whole regions s t headSteps) :
    Completion whole regions start s (directRun t) heap n m negative
      (headSteps+directSteps t) (headSteps+directSteps t) := by
  have direct := exit.input input
  refine ⟨direct.run_pc start exit.pc,?_,direct.run_pointer,direct.run_value,direct.run_valid,?_,?_,?_,?_⟩
  · intro r kept
    have reserved : r=.x1 ∨ r=.x17 ∨ r=.x29 ∨ r=.x30 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using kept
    exact (direct_register t r reserved).trans (exit.registers r kept)
  · intro address outside len sign apart
    have zero := apart 0 input.nPositive
    simp only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] at zero
    exact (direct.run_frame address len sign).trans (exit.toCommon.outside_frame input address outside zero)
  · intro fuel
    have read := input.outRead 0 input.nPositive
    simp only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] at read
    rw [Nat.add_assoc,entry,direct_at whole start bounded placed regions t (s.getReg .x20) n negative _
      direct exit.pc read input.outLength input.outSign fuel,charge_add]
  · have bound:=direct_steps_bound t
    unfold budget
    omega
  · have bound:=direct_steps_bound t
    unfold budget
    omega

theorem complete_greater (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start)
    (exit : Greater start s t n m negative) (headSteps : Nat) (headBound : headSteps≤8*n+170)
    (entry : Cps whole regions s t headSteps) :
    Completion whole regions start s (body n m t) heap n m negative
      (headSteps+bodySteps n m t) (headSteps+bodyCycles n m t) := by
  have values := exit.value_input input
  have output := exit.output_input input
  have ports := exit.ports input
  refine ⟨body_pc values output start exit.pc,?_,body_pointer values output,
    body_value values output,body_valid values output,?_,?_,?_,?_⟩
  · intro r kept
    have reserved : r=.x1 ∨ r=.x17 ∨ r=.x29 ∨ r=.x30 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using kept
    exact (body_register n m t r reserved).trans (exit.registers r kept)
  · intro address outside len sign apart
    have zero := apart 0 input.nPositive
    simp only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] at zero
    exact (body_frame values output address outside len sign apart).trans
      (exit.toCommon.outside_frame input address outside zero)
  · intro fuel
    rw [Nat.add_assoc,entry,body_at whole start bounded placed regions t heap n m _ _ (s.getReg .x20)
      negative values output ports exit.pc fuel,charge_add]
  · have bound:=body_steps_bound values output
    have scale : (n-m+1)*(29*m+81)≤(n-m+1)*(30*m+87) := Nat.mul_le_mul_left _ (by omega)
    unfold budget
    omega
  · have bound:=body_cycles_bound values output
    unfold budget
    omega

theorem complete_from_entry (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start)
    (entry : ∃t headSteps,headSteps≤8*n+170 ∧ (Direct start s t n m negative ∨ Greater start s t n m negative) ∧
      Cps whole regions s t headSteps) :
    ∃result steps cycles,Completion whole regions start s result heap n m negative steps cycles := by
  obtain ⟨t,headSteps,bound,exit,cps⟩ := entry
  rcases exit with direct|greater
  · exact ⟨directRun t,headSteps+directSteps t,headSteps+directSteps t,complete_direct input bounded placed direct headSteps bound cps⟩
  · exact ⟨body n m t,headSteps+bodySteps n m t,headSteps+bodyCycles n m t,complete_greater input bounded placed greater headSteps bound cps⟩

/-- The entire literal 251-instruction routine, with no conditional execution or arithmetic premise. -/
theorem complete_at (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start) :
    ∃result steps cycles,Completion whole regions start s result heap n m negative steps cycles :=
  complete_from_entry input bounded placed (Digit32FloorEntry.complete input bounded placed)

/-- Signed floor division by a positive Numcell, expressed directly on the caller's input values. -/
theorem callable (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start)
    (positive : 0<Digit32Cell.value s (s.getReg .x19)) :
    ∃result steps cycles,Completion whole regions start s result heap n m negative steps cycles ∧
      Digit32Cell.value result (s.getReg .x20)=
        (Digit32Cell.value s (s.getReg .x18)).fdiv (Digit32Cell.value s (s.getReg .x19)) := by
  obtain ⟨result,steps,cycles,completed⟩ := complete_at input bounded placed
  exact ⟨result,steps,cycles,completed,completed.cell_value input positive⟩

end HermiteSVP.Lll.Digit32Floor
