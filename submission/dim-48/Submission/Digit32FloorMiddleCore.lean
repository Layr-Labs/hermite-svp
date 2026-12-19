import Submission.Digit32FloorMiddleValues
import Submission.Digit32FloorMiddleFrame

namespace HermiteSVP.Lll.Digit32Floor.Middle
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory Digit32MemorySplice
open Digit32ShiftMemory
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def divisorSource (s : State) : Word := s.getMem (s.getReg .x17+8)

structure ValueInput (s : State) (heap n m a d : Nat) : Prop where
  registers : Registers s n m
  workspace : Workspace s heap
  fits : Digit32FloorGeometry.Fits heap
  positive : 0<m
  ordered : m≤n
  capacity : n≤18022400
  sourceA : Digit32FloorGeometry.OutsideScratch heap (s.getReg .x18) n
  sourceD : Digit32FloorGeometry.OutsideScratch heap (divisorSource s) m
  aDigits : Digits (s.readWords (s.getReg .x18) n)
  dDigits : Digits (s.readWords (divisorSource s) m)
  aValue : value (s.readWords (s.getReg .x18) n)=a
  dValue : value (s.readWords (divisorSource s) m)=d
  aFits : a<base^n
  dLeading : base^(m-1)≤d
  small : (s.getReg .x10).toNat≤31
  zero : s.getReg .x11=0
  dFits : d*2^(s.getReg .x10).toNat<base^m
  dNormalized : base/2≤(d*2^(s.getReg .x10).toNat)/base^(m-1)

theorem ValueInput.u24 {s : State} {heap n m a d : Nat} (input : ValueInput s heap n m a d) :
    s.getReg .x24=Digit32FloorGeometry.u heap := input.registers.destination.symm.trans input.workspace.numerator

theorem ValueInput.control8 {s : State} {heap n m a d : Nat} (input : ValueInput s heap n m a d) :
    s.getReg .x17+8=Digit32FloorGeometry.control heap 1 := by
  rw [input.workspace.base]
  exact (BitVec.ofNat_add heap 8).symm

theorem ValueInput.divisor_pointer {s : State} {heap n m a d : Nat} (input : ValueInput s heap n m a d) :
    (vInitial n s).getReg .x18=divisorSource s := by
  rw [vInitial,(afterU_fields _).1,uState_register n s .x17 (by simp)]
  have guard : s.getReg .x17+8≠(uState n s).getReg .x20 := by
    rw [uState_end n m s input.registers,input.u24,input.control8]
    exact Digit32FloorGeometry.control_u input.fits (by decide) (by have h:=input.capacity;omega)
  rw [MachineState.getMem_setMem_ne guard]
  apply uState_frame
  intro i hi
  rw [input.workspace.numerator,input.control8]
  exact Digit32FloorGeometry.control_u input.fits (by decide) (by have h:=input.capacity;omega)

theorem ValueInput.divisor_read {s : State} {heap n m a d : Nat} (input : ValueInput s heap n m a d) :
    (vInitial n s).readWords ((vInitial n s).getReg .x18) m=s.readWords (divisorSource s) m := by
  rw [input.divisor_pointer]
  apply readWords_of_frame
  intro i hi
  apply vInitial_frame
  intro j hj
  rw [input.workspace.numerator]
  exact (Digit32FloorGeometry.outside_u input.fits input.sourceD (by have h:=input.capacity;omega) hi).symm

theorem ValueInput.uValues {s : State} {heap n m a d : Nat} (input : ValueInput s heap n m a d) :
    Digits ((state n m s).readWords (Digit32FloorGeometry.u heap) (n+1)) ∧
    value ((state n m s).readWords (Digit32FloorGeometry.u heap) (n+1))=a*2^(s.getReg .x10).toNat := by
  rw [numerator_preserved input.fits input.workspace input.positive input.ordered input.capacity]
  have layout := Digit32FloorGeometry.layout input.fits input.positive input.ordered input.capacity
  have source := vInitial_uValues n m s input.registers
    (by
      rw [input.u24]
      have h:=layout.uFits
      have ord:=input.ordered
      have size : m+(n-m+1)=n+1 := by omega
      simpa only [size] using h)
    (by rw [input.u24];intro i hi j hj;exact Digit32FloorGeometry.outside_u input.fits input.sourceA (by have h:=input.capacity;omega) hj)
    input.small input.aDigits input.zero
  rw [input.u24,input.aValue] at source
  exact source

theorem ValueInput.vValues {s : State} {heap n m a d : Nat} (input : ValueInput s heap n m a d) :
    Digits ((state n m s).readWords (Digit32FloorGeometry.v heap) m) ∧
    value ((state n m s).readWords (Digit32FloorGeometry.v heap) m)=d*2^(s.getReg .x10).toNat := by
  rw [divisor_preserved input.fits input.workspace input.positive input.ordered input.capacity]
  have layout := Digit32FloorGeometry.layout input.fits input.positive input.ordered input.capacity
  have source := vState_values n m s (by rw [input.workspace.divisor];exact layout.vFits)
    (by rw [input.workspace.divisor,input.divisor_pointer];intro i hi j hj;exact Digit32FloorGeometry.outside_v input.fits input.sourceD (by have h:=input.capacity;have ord:=input.ordered;omega) hj)
    input.small (by rw [input.divisor_read];exact input.dDigits)
    (by rw [input.divisor_read,input.dValue];exact input.dFits)
  rw [input.workspace.divisor,input.divisor_read,input.dValue] at source
  exact ⟨source.1,source.2.2⟩

theorem top_value (s : State) (pointer : Word) (m : Nat) (positive : 0<m)
    (digits : Digits (s.readWords pointer m)) :
    (s.getMem (atOffset pointer (m-1))).toNat=value (s.readWords pointer m)/base^(m-1) := by
  have top := suffix_div s pointer m (m-1) (by omega) digits
  rw [show m-(m-1)=1 by omega] at top
  exact top

theorem ValueInput.core_input {s : State} {heap n m a d : Nat} (input : ValueInput s heap n m a d) :
    NormalizedCore.Input (state n m s) (Digit32FloorGeometry.u heap) (Digit32FloorGeometry.v heap)
      (Digit32FloorGeometry.q heap) n m := by
  have layout := Digit32FloorGeometry.layout input.fits input.positive input.ordered input.capacity
  have qZero := state_qArray n m s (by rw [input.workspace.quotient];exact layout.qFits)
  rw [input.workspace.quotient] at qZero
  refine ⟨layout,?_,input.ordered,input.uValues.1,input.vValues.1,?_,?_,?_,?_⟩
  · have fields := state_fields n m s input.registers
    rw [input.u24,input.workspace.divisor,input.workspace.quotient] at fields
    exact ⟨fields.1,fields.2.1,fields.2.2.1,fields.2.2.2.1,fields.2.2.2.2⟩
  · rw [qZero]
    intro w h
    have zero : w=0 := (List.mem_replicate.mp h).2
    subst w
    change (0 : Nat)<base
    decide
  · rw [qZero,Digit32Cell.value_zeroes]
  · rw [top_value _ _ m input.positive input.vValues.1,input.vValues.2]
    exact input.dNormalized
  · rw [input.uValues.2,input.vValues.2]
    exact Digit32FloorMath.window_bound a d n m _ input.positive input.ordered input.aFits input.dLeading

end HermiteSVP.Lll.Digit32Floor.Middle
