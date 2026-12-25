import Submission.Digit32FloorMiddleState
import Submission.Digit32FloorGeometry

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HermiteSVP.Lll.Digit32Floor.Middle
open RiscvZkvm.Rv64 Riscv RiscvCandidate Digit32MemorySplice LimbMemory SignedMemory
open Digit32ShiftMemory

theorem afterU_frame (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (afterU s).getMem address=s.getMem address := by
  change (afterU s).mem address=s.mem address
  rw [afterU_memory]
  simp [MachineState.setMem,apart]
theorem afterV_frame (s : State) (address : Word) (apart : address≠s.getReg .x17+88) :
    (afterV s).getMem address=s.getMem address := by
  change (afterV s).mem address=s.mem address
  rw [afterV_memory]
  change (if address==s.getReg .x17+88 then s.getReg .x22-s.getReg .x23+1 else s.mem address)=s.mem address
  rw [show (address==s.getReg .x17+88)=false from beq_eq_false_iff_ne.mpr apart]
  rfl

theorem uState_frame (n : Nat) (s : State) (address : Word)
    (outside : ∀ i<n,address≠atOffset (s.getReg .x20) i) :
    (uState n s).getMem address=s.getMem address :=
  Loop.repeat_frame .left n s address outside
theorem vInitial_frame (n : Nat) (s : State) (address : Word)
    (outside : ∀ i<n+1,address≠atOffset (s.getReg .x20) i) :
    (vInitial n s).getMem address=s.getMem address := by
  have guard : address≠(uState n s).getReg .x20 := by
    rw [uState,(Loop.repeat_pointers .left n s).2]
    exact outside n (by omega)
  exact (afterU_frame (uState n s) address guard).trans (uState_frame n s address (fun i hi => outside i (by omega)))

theorem vState_suffix_frame (n m : Nat) (s : State) (address : Word)
    (outside : ∀ i<m,address≠atOffset (s.getReg .x25) i) :
    (vState n m s).getMem address=(vInitial n s).getMem address := by
  apply Loop.repeat_frame .left m (vInitial n s) address
  rw [vInitial_out]
  exact outside
theorem qInitial_suffix_frame (n m : Nat) (s : State) (address : Word)
    (apart : address≠s.getReg .x17+88) :
    (qInitial n m s).getMem address=(vState n m s).getMem address := by
  apply afterV_frame (vState n m s) address
  rw [vState_register n m s .x17 (by simp)]
  exact apart
theorem qState_suffix_frame (n m : Nat) (s : State) (address : Word)
    (outside : ∀ i<n-m+1,address≠atOffset (s.getReg .x26) i) :
    (qState n m s).getMem address=(qInitial n m s).getMem address := by
  apply Digit32FloorZero.run_frame (n-m+1) (qInitial n m s) address
  rw [qInitial_out]
  exact outside
theorem state_suffix_frame (n m : Nat) (s : State) (address : Word) :
    (state n m s).getMem address=(qState n m s).getMem address :=
  congrArg (fun memory => memory address) (coreSetup_memory (qState n m s))

theorem from_vState_frame (n m : Nat) (s : State) (address : Word)
    (outsideQ : ∀ i<n-m+1,address≠atOffset (s.getReg .x26) i)
    (apartControl : address≠s.getReg .x17+88) :
    (state n m s).getMem address=(vState n m s).getMem address :=
  (state_suffix_frame n m s address).trans ((qState_suffix_frame n m s address outsideQ).trans
    (qInitial_suffix_frame n m s address apartControl))
theorem from_vInitial_frame (n m : Nat) (s : State) (address : Word)
    (outsideV : ∀ i<m,address≠atOffset (s.getReg .x25) i)
    (outsideQ : ∀ i<n-m+1,address≠atOffset (s.getReg .x26) i)
    (apartControl : address≠s.getReg .x17+88) :
    (state n m s).getMem address=(vInitial n s).getMem address :=
  (from_vState_frame n m s address outsideQ apartControl).trans (vState_suffix_frame n m s address outsideV)
theorem state_frame (n m : Nat) (s : State) (address : Word)
    (outsideU : ∀ i<n+1,address≠atOffset (s.getReg .x20) i)
    (outsideV : ∀ i<m,address≠atOffset (s.getReg .x25) i)
    (outsideQ : ∀ i<n-m+1,address≠atOffset (s.getReg .x26) i)
    (apartControl : address≠s.getReg .x17+88) :
    (state n m s).getMem address=s.getMem address :=
  (from_vInitial_frame n m s address outsideV outsideQ apartControl).trans
    (vInitial_frame n s address outsideU)

structure Workspace (s : State) (heap : Nat) : Prop where
  base : s.getReg .x17=BitVec.ofNat 64 heap
  numerator : s.getReg .x20=Digit32FloorGeometry.u heap
  divisor : s.getReg .x25=Digit32FloorGeometry.v heap
  quotient : s.getReg .x26=Digit32FloorGeometry.q heap

theorem Workspace.control_address {s : State} {heap : Nat} (workspace : Workspace s heap) :
    s.getReg .x17+88=Digit32FloorGeometry.control heap 11 := by
  rw [workspace.base]
  exact (BitVec.ofNat_add heap 88).symm

theorem numerator_preserved {s : State} {heap n m : Nat} (fits : Digit32FloorGeometry.Fits heap)
    (workspace : Workspace s heap) (positive : 0<m) (ordered : m≤n) (capacity : n≤18022400) :
    (state n m s).readWords (Digit32FloorGeometry.u heap) (n+1)=
      (vInitial n s).readWords (Digit32FloorGeometry.u heap) (n+1) := by
  have layout := Digit32FloorGeometry.layout fits positive ordered capacity
  have size : m+(n-m+1)=n+1 := by omega
  apply readWords_of_frame
  intro i hi
  apply from_vInitial_frame
  · intro j hj
    rw [workspace.divisor]
    exact layout.uv i (by omega) j hj
  · intro j hj
    rw [workspace.quotient]
    exact (layout.qu j hj i (by omega)).symm
  · rw [workspace.control_address]
    exact (Digit32FloorGeometry.control_u fits (by decide) (by omega)).symm

theorem divisor_preserved {s : State} {heap n m : Nat} (fits : Digit32FloorGeometry.Fits heap)
    (workspace : Workspace s heap) (positive : 0<m) (ordered : m≤n) (capacity : n≤18022400) :
    (state n m s).readWords (Digit32FloorGeometry.v heap) m=
      (vState n m s).readWords (Digit32FloorGeometry.v heap) m := by
  have layout := Digit32FloorGeometry.layout fits positive ordered capacity
  apply readWords_of_frame
  intro i hi
  apply from_vState_frame
  · intro j hj
    rw [workspace.quotient]
    exact (layout.qv j hj i hi).symm
  · rw [workspace.control_address]
    exact (Digit32FloorGeometry.control_v fits (by decide) (by omega)).symm

theorem outside_scratch_frame {s : State} {heap n m : Nat} {pointer : Word} {count i : Nat}
    (fits : Digit32FloorGeometry.Fits heap) (workspace : Workspace s heap)
    (capacity : n≤18022400) (positive : 0<m) (ordered : m≤n)
    (outside : Digit32FloorGeometry.OutsideScratch heap pointer count) (inside : i<count) :
    (state n m s).getMem (atOffset pointer i)=s.getMem (atOffset pointer i) := by
  apply state_frame
  · intro j hj
    rw [workspace.numerator]
    exact (Digit32FloorGeometry.outside_u fits outside (by omega) inside).symm
  · intro j hj
    rw [workspace.divisor]
    exact (Digit32FloorGeometry.outside_v fits outside (by omega) inside).symm
  · intro j hj
    rw [workspace.quotient]
    exact (Digit32FloorGeometry.outside_q fits outside (by omega) inside).symm
  · rw [workspace.control_address]
    exact (Digit32FloorGeometry.outside_control fits outside (by decide) inside).symm

theorem controls_preserved {s : State} {heap n m index : Nat}
    (fits : Digit32FloorGeometry.Fits heap) (workspace : Workspace s heap)
    (capacity : n≤18022400) (positive : 0<m) (ordered : m≤n) (inside : index<16) (apart : index≠11) :
    (state n m s).getMem (Digit32FloorGeometry.control heap index)=s.getMem (Digit32FloorGeometry.control heap index) := by
  apply state_frame
  · intro j hj
    rw [workspace.numerator]
    exact Digit32FloorGeometry.control_u fits inside (by omega)
  · intro j hj
    rw [workspace.divisor]
    exact Digit32FloorGeometry.control_v fits inside (by omega)
  · intro j hj
    rw [workspace.quotient]
    exact Digit32FloorGeometry.control_q fits inside (by omega)
  · rw [workspace.control_address]
    exact Digit32FloorGeometry.controls_apart fits inside (by decide) apart

end HermiteSVP.Lll.Digit32Floor.Middle
