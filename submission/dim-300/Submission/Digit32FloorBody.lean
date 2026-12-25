import Submission.Digit32FloorMiddleCore
import Submission.Digit32FloorMiddleExecution
import Submission.Digit32FloorPostExecution

namespace HermiteSVP.Lll.Digit32Floor
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory Digit32MemorySplice
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def coreState (n m : Nat) (s : State) : State := NormalizedCore.state (Middle.state n m s) n m

theorem core_register (n m : Nat) (s : State) (r : Reg) (reserved : r=.x1 ∨ r=.x17 ∨ r=.x29 ∨ r=.x30) :
    (coreState n m s).getReg r=s.getReg r :=
  (NormalizedCore.state_register _ n m r (by rcases reserved with rfl|rfl|rfl|rfl <;> simp [NormalizedCore.Reserved])).trans
    (Middle.state_register n m s r reserved)

theorem core_frame {s : State} {heap n m a d : Nat} (input : Middle.ValueInput s heap n m a d)
    (address : Word) (outsideU : ∀i<n+1,address≠atOffset (Digit32FloorGeometry.u heap) i)
    (outsideQ : ∀i<n-m+1,address≠atOffset (Digit32FloorGeometry.q heap) i) :
    (coreState n m s).getMem address=(Middle.state n m s).getMem address :=
  NormalizedCore.state_frame input.core_input address outsideU outsideQ

theorem core_control {s : State} {heap n m a d index : Nat} (input : Middle.ValueInput s heap n m a d)
    (inside : index<16) (different : index≠11) :
    (coreState n m s).getMem (Digit32FloorGeometry.control heap index)=s.getMem (Digit32FloorGeometry.control heap index) := by
  have first := core_frame input (Digit32FloorGeometry.control heap index)
    (fun i hi => Digit32FloorGeometry.control_u input.fits inside (by have h:=input.capacity;omega))
    (fun i hi => Digit32FloorGeometry.control_q input.fits inside (by have h:=input.capacity;have ord:=input.ordered;have pos:=input.positive;omega))
  exact first.trans (Middle.controls_preserved input.fits input.workspace input.capacity input.positive input.ordered inside different)

private theorem afterV_saved (s : State) :
    (Middle.afterV s).getMem (s.getReg .x17+88)=s.getReg .x22-s.getReg .x23+1 := by
  change (Middle.afterV s).mem (s.getReg .x17+88)=_
  rw [Middle.afterV_memory]
  exact MachineState.getMem_setMem_eq

theorem core_count {s : State} {heap n m a d : Nat} (input : Middle.ValueInput s heap n m a d) :
    (coreState n m s).getMem (Digit32FloorGeometry.control heap 11)=BitVec.ofNat 64 (n-m+1) := by
  have written : (Middle.qInitial n m s).getMem (Digit32FloorGeometry.control heap 11)=
      (Middle.qInitial n m s).getReg .x21 := by
    rw [Middle.qInitial,(Middle.afterV_fields _).1]
    have addr : (Middle.vState n m s).getReg .x17+88=Digit32FloorGeometry.control heap 11 := by
      rw [Middle.vState_register n m s .x17 (by simp)]
      exact input.workspace.control_address
    rw [← addr]
    exact afterV_saved _
  rw [Middle.qInitial_counter n m s input.registers input.ordered] at written
  have qFrame := Middle.qState_suffix_frame n m s (Digit32FloorGeometry.control heap 11)
    (by
      rw [input.workspace.quotient]
      intro i hi
      exact Digit32FloorGeometry.control_q input.fits (by decide) (by have h:=input.capacity;have ord:=input.ordered;have pos:=input.positive;omega))
  have middle := (Middle.state_suffix_frame n m s _).trans (qFrame.trans written)
  exact (core_frame input _
    (fun i hi => Digit32FloorGeometry.control_u input.fits (by decide) (by have h:=input.capacity;omega))
    (fun i hi => Digit32FloorGeometry.control_q input.fits (by decide) (by have h:=input.capacity;have ord:=input.ordered;have pos:=input.positive;omega))).trans middle

theorem core_quotient {s : State} {heap n m a d : Nat} (input : Middle.ValueInput s heap n m a d) :
    Digits ((coreState n m s).readWords (Digit32FloorGeometry.q heap) (n-m+1)) ∧
    value ((coreState n m s).readWords (Digit32FloorGeometry.q heap) (n-m+1))=a/d := by
  have exact := (NormalizedCore.state_exact input.core_input).1
  rw [input.uValues.2,input.vValues.2,(normalization_recover a d (s.getReg .x10).toNat).1] at exact
  exact ⟨(NormalizedCore.state_digits input.core_input).1,exact⟩

theorem core_remainder {s : State} {heap n m a d : Nat} (input : Middle.ValueInput s heap n m a d) :
    value ((coreState n m s).readWords (Digit32FloorGeometry.u heap) m)=(a%d)*2^(s.getReg .x10).toNat := by
  have exact := (NormalizedCore.state_exact input.core_input).2
  rw [← coreState] at exact
  rw [input.uValues.2,input.vValues.2] at exact
  have denominatorPositive : 0<d*2^(s.getReg .x10).toNat := by
    have leading : 0<base^(m-1) := pow_pos (by decide) _
    have positive : 0<d := lt_of_lt_of_le leading input.dLeading
    exact Nat.mul_pos positive (pow_pos (by decide) _)
  have small : value ((coreState n m s).readWords (Digit32FloorGeometry.u heap) (n+1))<base^m :=
    lt_of_lt_of_le (by rw [exact];exact Nat.mod_lt _ denominatorPositive) (Nat.le_of_lt input.dFits)
  have low := prefix_mod (coreState n m s) (Digit32FloorGeometry.u heap) (n+1) m
    (by have h:=input.ordered;omega) (NormalizedCore.state_digits input.core_input).2
  rw [Nat.mod_eq_of_lt small,exact,(normalization_divmod a d (2^(s.getReg .x10).toNat) (pow_pos (by decide) _)).2] at low
  exact low

theorem core_remainder_zero {s : State} {heap n m a d : Nat} (input : Middle.ValueInput s heap n m a d) :
    value ((coreState n m s).readWords (Digit32FloorGeometry.u heap) m)=0 ↔ a%d=0 := by
  rw [core_remainder input,Nat.mul_eq_zero]
  simp only [pow_ne_zero _ (by decide : (2 : Nat)≠0),or_false]

structure OutputInput (s : State) (heap n m : Nat) (output : Word) (negative : Bool) : Prop where
  outputHeader : s.getMem (Digit32FloorGeometry.control heap 2)=output
  mHeader : s.getMem (Digit32FloorGeometry.control heap 4)=BitVec.ofNat 64 m
  signHeader : s.getMem (Digit32FloorGeometry.control heap 5)=LimbArithmetic.bitWord negative
  uHeader : s.getMem (Digit32FloorGeometry.control heap 8)=Digit32FloorGeometry.u heap
  qHeader : s.getMem (Digit32FloorGeometry.control heap 10)=Digit32FloorGeometry.q heap
  room : 16≤output.toNat
  space : output.toNat+8*n≤2^64
  outside : Digit32FloorGeometry.OutsideScratch heap output n

theorem core_control_address {s : State} {heap n m a d : Nat} (input : Middle.ValueInput s heap n m a d) (index : Nat) :
    (coreState n m s).getReg .x17+BitVec.ofNat 64 (8*index)=Digit32FloorGeometry.control heap index := by
  rw [core_register n m s .x17 (by simp),input.workspace.base]
  exact (BitVec.ofNat_add heap (8*index)).symm

theorem output_pointer {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative) :
    Post.out (coreState n m s)=output := by
  rw [Post.out,show (16 : Word)=BitVec.ofNat 64 (8*2) from rfl,core_control_address input 2,
    core_control input (by decide) (by decide),out.outputHeader]

end HermiteSVP.Lll.Digit32Floor
