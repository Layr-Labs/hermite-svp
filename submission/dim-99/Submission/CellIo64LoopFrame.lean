import Submission.CellIo64Address
import Submission.CellCall64
import Submission.ControlLoop64Complete

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace HermiteSVP.Lll.CellIo64.Loops
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64

def ControlsExcept (origin s : State) (heap : Nat) (changed : List Nat) : Prop :=
  ∀slot<64,slot∉changed → s.getMem (slotAddress heap slot)=origin.getMem (slotAddress heap slot)
def ExternalFrame (origin s : State) (heap : Nat) : Prop :=
  ∀address,External heap address → s.getMem address=origin.getMem address
structure Persistent (origin s : State) (heap : Nat) (changed : List Nat) : Prop where
  registers : ∀r,r=.x29 ∨ r=.x30 → s.getReg r=origin.getReg r
  controls : ControlsExcept origin s heap changed

theorem read_memory {s t : State} (memory : t.mem=s.mem) (address : Word) : t.getMem address=s.getMem address :=
  congrArg (fun mem => mem address) memory
theorem ControlsExcept.refl (s : State) (heap : Nat) (changed : List Nat) : ControlsExcept s s heap changed := fun _ _ _ => rfl
theorem ControlsExcept.trans {s t u : State} {heap : Nat} {changed : List Nat}
    (left : ControlsExcept s t heap changed) (right : ControlsExcept t u heap changed) : ControlsExcept s u heap changed :=
  fun slot inside kept => (right slot inside kept).trans (left slot inside kept)
theorem ControlsExcept.of_memory {s t : State} (memory : t.mem=s.mem) (heap : Nat) (changed : List Nat) :
    ControlsExcept s t heap changed := fun slot _ _ => read_memory memory _
theorem ControlsExcept.of_all {s t : State} {heap : Nat} (frame : ControlFrame s t heap) (changed : List Nat) :
    ControlsExcept s t heap changed := fun slot inside _ => frame slot inside
theorem ExternalFrame.refl (s : State) (heap : Nat) : ExternalFrame s s heap := fun _ _ => rfl
theorem ExternalFrame.trans {s t u : State} {heap : Nat} (left : ExternalFrame s t heap) (right : ExternalFrame t u heap) :
    ExternalFrame s u heap := fun address outside => (right address outside).trans (left address outside)
theorem ExternalFrame.of_memory {s t : State} (memory : t.mem=s.mem) (heap : Nat) : ExternalFrame s t heap :=
  fun address _ => read_memory memory address
theorem Persistent.refl (s : State) (heap : Nat) (changed : List Nat) : Persistent s s heap changed :=
  ⟨fun _ _ => rfl,ControlsExcept.refl s heap changed⟩
theorem Persistent.trans {s t u : State} {heap : Nat} {changed : List Nat}
    (left : Persistent s t heap changed) (right : Persistent t u heap changed) : Persistent s u heap changed :=
  ⟨fun r kept => (right.registers r kept).trans (left.registers r kept),left.controls.trans right.controls⟩
theorem Persistent.of_memory {s t : State} (memory : t.mem=s.mem)
    (registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) (heap : Nat) (changed : List Nat) :
    Persistent s t heap changed := ⟨registers,ControlsExcept.of_memory memory heap changed⟩
theorem Persistent.of_call {whole : Image} {regions : Option MemoryRegions} {caller heap : Nat}
    {s t : State} {values : Heap} {steps cycles : Nat}
    (result : CellCall64.Result whole regions caller heap s t values steps cycles) (changed : List Nat) :
    Persistent s t heap changed := ⟨result.registers,ControlsExcept.of_all result.controls changed⟩

theorem ports (whole : Image) (regions : Option MemoryRegions) (heap index bound : Nat)
    (access : CellPorts64.Access whole regions heap) (space : heap+scratchBytes≤2^64)
    (indexSmall : index<64) (boundSmall : bound<64) (different : index≠bound) : Ports whole regions heap index bound := by
  have readIndex := control_read access index indexSmall
  have readBound := control_read access bound boundSmall
  have write := access.words (8*index) (by unfold scratchBytes;omega) (by omega)
  exact ⟨readIndex,readBound,write.2,slots_apart heap index bound space indexSmall boundSmall different⟩

theorem control_relative (s : State) (heap slot : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    s.getReg .x29+BitVec.ofNat 64 (8*slot)=slotAddress heap slot := by
  rw [base,← BitVec.ofNat_add]
  rfl

theorem stored_frame {s t : State} {heap index : Nat} {value : Word}
    (memory : t.mem=(s.setMem (slotAddress heap index) value).mem) (address : Word)
    (apart : address≠slotAddress heap index) : t.getMem address=s.getMem address := by
  rw [read_memory memory]
  exact MachineState.getMem_setMem_ne apart
theorem stored_controls {s t : State} {heap index : Nat} {value : Word}
    (memory : t.mem=(s.setMem (slotAddress heap index) value).mem)
    (space : heap+scratchBytes≤2^64) (indexSmall : index<64) (changed : List Nat) (member : index∈changed) :
    ControlsExcept s t heap changed := by
  intro slot inside kept
  apply stored_frame memory
  apply slots_apart heap slot index space inside indexSmall
  intro same
  subst slot
  exact kept member
theorem stored_external {s t : State} {heap index : Nat} {value : Word}
    (memory : t.mem=(s.setMem (slotAddress heap index) value).mem)
    (space : heap+scratchBytes≤2^64) (indexSmall : index<64) : ExternalFrame s t heap := by
  intro address outside
  exact stored_frame memory address (external_control heap address outside space index indexSmall)
theorem stored_realizes {s t : State} {heap index : Nat} {value : Word} {values : Heap}
    (memory : t.mem=(s.setMem (slotAddress heap index) value).mem)
    (space : heap+scratchBytes≤2^64) (indexSmall : index<64) (realizes : Realizes s heap values) : Realizes t heap values := by
  intro cell placed
  have unchanged : Frame s t heap cell := by
    intro i inside
    exact stored_frame memory _ (cell_apart heap index cell space indexSmall placed i inside).symm
  have prior := realizes cell placed
  exact ⟨unchanged.valid prior.1,(unchanged.value prior.1).trans prior.2⟩

theorem tail_store (index : Nat) (back : BitVec 21) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (small : index<64) :
    (tail index back s).mem=(s.setMem (slotAddress heap index) (s.getMem (slotAddress heap index)+1)).mem := by
  rw [tail_memory,slot_address s heap index base small]
theorem tail_persistent (index : Nat) (back : BitVec 21) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (space : heap+scratchBytes≤2^64) (small : index<64)
    (changed : List Nat) (member : index∈changed) : Persistent s (tail index back s) heap changed :=
  ⟨fun r kept => tail_register index back s r (by rcases kept with rfl|rfl <;> decide),
    stored_controls (tail_store index back s heap base small) space small changed member⟩
theorem header_persistent (index bound : Nat) (s : State) (heap : Nat) (changed : List Nat) :
    Persistent s (header index bound s) heap changed :=
  Persistent.of_memory (header_memory index bound s)
    (fun r kept => header_register index bound s r (by rcases kept with rfl|rfl <;> decide)) heap changed
theorem terminal_persistent (index bound : Nat) (exitOffset : BitVec 21) (s : State) (heap : Nat) (changed : List Nat) :
    Persistent s (terminal index bound exitOffset s) heap changed :=
  Persistent.of_memory (terminal_memory index bound exitOffset s)
    (fun r kept => terminal_register index bound exitOffset s r (by rcases kept with rfl|rfl <;> decide)) heap changed

theorem cost_constant (body : State → State) (price index bound : Nat) (back : BitVec 21) (remaining : Nat) (s : State) :
    cost body (fun _ => price) index bound back remaining s=remaining*(price+7)+4 := by
  induction remaining generalizing s with
  | zero => simp only [cost,Nat.zero_mul,Nat.zero_add]
  | succ remaining ih =>
    rw [cost,ih,Nat.succ_mul]
    omega

end HermiteSVP.Lll.CellIo64.Loops
