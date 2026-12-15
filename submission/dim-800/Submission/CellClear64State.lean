import Submission.CellClear64Image
import Submission.CellSetSmall64Safety
import Submission.CellHeap64

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellClear64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 Digit32MemorySplice

def addressed (kind : Kind) (s : State) : State := CellAddress64.state kind .destination s
def written (kind : Kind) (s : State) : State := CellSetSmall64.state (addressed kind s)
def increment (s : State) : State := execInstrBr s (.ADDI .x21 .x21 1)
def branch (s : State) : State := execInstrBr s (.BLTU .x21 .x22 (-64))
def advanced (kind : Kind) (s : State) : State := increment (written kind s)
def round (kind : Kind) (s : State) : State := branch (advanced kind s)
def repeatRounds (kind : Kind) (count : Nat) (s : State) : State := (round kind)^[count] s
def setupState (kind : Kind) (s : State) : State := runBlock (setup kind) s

def Ready (s : State) (heap : Nat) (cell : Cell) : Prop :=
  Digit32Cell.Valid s (cell.pointer heap) cell.kind.capacity ∧ CellHeap64.value s heap cell=0

theorem kind_count_positive (kind : Kind) : 0<kind.count := by cases kind <;> decide
theorem kind_count_bound (kind : Kind) : kind.count≤1048576 := by cases kind <;> decide
theorem kind_capacity_positive (kind : Kind) : 0<kind.capacity := by cases kind <;> decide

theorem frame_of_memory {s t : State} (same : t.mem=s.mem) (heap : Nat) (cell : Cell) : Frame s t heap cell := by
  intro i hi
  exact congrFun same _

theorem frame_trans {s t u : State} {heap : Nat} {cell : Cell}
    (first : Frame s t heap cell) (second : Frame t u heap cell) : Frame s u heap cell := by
  intro i hi
  exact (second i hi).trans (first i hi)

theorem frame_ready {s t : State} {heap : Nat} {cell : Cell} (frame : Frame s t heap cell)
    (ready : Ready s heap cell) : Ready t heap cell := ⟨frame.valid ready.1,(frame.value ready.1).trans ready.2⟩

theorem increment_memory (s : State) : (increment s).mem=s.mem := rfl
theorem increment_register (s : State) (r : Reg) (apart : r≠.x21) : (increment s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem increment_counter (s : State) : (increment s).getReg .x21=s.getReg .x21+1 := by
  simp [increment,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]
theorem increment_pc (s : State) : (increment s).pc=s.pc+4 := rfl

private theorem bltu_data (s : State) (offset : BitVec 13) :
    MachineData.DataEq (execInstrBr s (.BLTU .x21 .x22 offset)) s := by
  simp only [execInstrBr]
  split <;> exact ⟨rfl,rfl⟩

theorem branch_memory (s : State) : (branch s).mem=s.mem := (bltu_data s (-64)).mem
theorem branch_register (s : State) (r : Reg) : (branch s).getReg r=s.getReg r := (bltu_data s (-64)).getReg r

theorem written_register (kind : Kind) (s : State) (r : Reg) (apart : r∉[.x2,.x20,.x31]) :
    (written kind s).getReg r=s.getReg r := by
  rw [written,CellSetSmall64.state_register _ r (by simp_all),addressed]
  exact CellAddress64.state_register kind .destination s r (by simpa only [CellAddress64.Argument.reg] using (show r≠.x20 ∧ r≠.x31 by simp_all))

theorem round_memory (kind : Kind) (s : State) : (round kind s).mem=(written kind s).mem := by
  rw [round,branch_memory,advanced,increment_memory]

theorem round_register (kind : Kind) (s : State) (r : Reg) (apart : r∉[.x2,.x20,.x21,.x31]) :
    (round kind s).getReg r=s.getReg r := by
  rw [round,branch_register,advanced,increment_register _ r (by simp_all)]
  exact written_register kind s r (by simp_all)

theorem round_counter (kind : Kind) (s : State) : (round kind s).getReg .x21=s.getReg .x21+1 := by
  rw [round,branch_register,advanced,increment_counter,written_register kind s .x21 (by simp)]

theorem round_index (kind : Kind) (s : State) (index : Nat) (counter : s.getReg .x21=BitVec.ofNat 64 index) :
    (round kind s).getReg .x21=BitVec.ofNat 64 (index+1) := by
  rw [round_counter,counter,BitVec.ofNat_add]
  rfl

theorem advanced_pc (kind : Kind) (s : State) : (advanced kind s).pc=s.pc+64 := by
  rw [advanced,increment_pc,written,CellSetSmall64.state_pc,addressed,CellAddress64.state_pc]
  rw [BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem repeat_zero (kind : Kind) (s : State) : repeatRounds kind 0 s=s := rfl
theorem repeat_succ (kind : Kind) (count : Nat) (s : State) : repeatRounds kind (count+1) s=repeatRounds kind count (round kind s) :=
  Function.iterate_succ_apply (round kind) count s

theorem repeat_register (kind : Kind) (count : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x20,.x21,.x31]) :
    (repeatRounds kind count s).getReg r=s.getReg r := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    rw [repeat_succ]
    exact (ih (round kind s)).trans (round_register kind s r apart)

theorem repeat_index (kind : Kind) (count : Nat) (s : State) (index : Nat)
    (counter : s.getReg .x21=BitVec.ofNat 64 index) : (repeatRounds kind count s).getReg .x21=BitVec.ofNat 64 (index+count) := by
  induction count generalizing s index with
  | zero => simpa only [repeat_zero,Nat.add_zero] using counter
  | succ count ih =>
    rw [repeat_succ,ih (round kind s) (index+1) (round_index kind s index counter)]
    congr 1
    omega

theorem setup_memory (kind : Kind) (s : State) : (setupState kind s).mem=s.mem := rfl
theorem setup_register (kind : Kind) (s : State) (r : Reg) (apart : r≠.x21 ∧ r≠.x22) :
    (setupState kind s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl
theorem setup_values (kind : Kind) (s : State) :
    (setupState kind s).getReg .x21=0 ∧ (setupState kind s).getReg .x22=BitVec.ofNat 64 kind.count := by
  cases kind <;> simp [setupState,setup,CellAddress64.constantBlock,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12,Kind.count]

theorem setup_pure (kind : Kind) : ∀i∈setup kind,pureRegister i=true := by
  simp [setup,CellAddress64.constantBlock,pureRegister]
theorem setup_pc (kind : Kind) (s : State) : (setupState kind s).pc=s.pc+24 :=
  StraightExecution.block_pc (setup kind) (fun i hi => pureRegister_pc i (setup_pure kind i hi)) s

theorem written_ready (kind : Kind) (s : State) (heap index : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (counter : s.getReg .x21=BitVec.ofNat 64 index)
    (zero : s.getReg .x10=0) : Ready (written kind s) heap ⟨kind,index⟩ := by
  have pointer := CellAddress64.cell_pointer kind .destination s heap index base counter
  change (addressed kind s).getReg .x20=(Cell.mk kind index).pointer heap at pointer
  have digitZero : (addressed kind s).getReg .x10=0 :=
    (CellAddress64.state_register kind .destination s .x10 (by decide)).trans zero
  have valid := CellSetSmall64.state_valid (addressed kind s) kind.capacity (kind_capacity_positive kind)
    (by rw [digitZero];change (0 : Nat)<Digit32.base;decide)
  have value := CellSetSmall64.state_value (addressed kind s)
  rw [pointer] at valid value
  rw [digitZero] at value
  exact ⟨valid,value⟩

theorem round_ready (kind : Kind) (s : State) (heap index : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (counter : s.getReg .x21=BitVec.ofNat 64 index)
    (zero : s.getReg .x10=0) : Ready (round kind s) heap ⟨kind,index⟩ :=
  frame_ready (frame_of_memory (round_memory kind s) heap ⟨kind,index⟩) (written_ready kind s heap index base counter zero)

theorem round_frame (kind : Kind) (s : State) (heap index : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (counter : s.getReg .x21=BitVec.ofNat 64 index)
    (address : Word) (digit : address≠(Cell.mk kind index).pointer heap)
    (sign : address≠(Cell.mk kind index).pointer heap-8)
    (len : address≠(Cell.mk kind index).pointer heap-16) : (round kind s).getMem address=s.getMem address := by
  have pointer := CellAddress64.cell_pointer kind .destination s heap index base counter
  change (addressed kind s).getReg .x20=(Cell.mk kind index).pointer heap at pointer
  have wrote := CellSetSmall64.state_frame (addressed kind s) address
    (by rw [pointer];exact digit) (by rw [pointer];exact sign) (by rw [pointer];exact len)
  exact (congrFun (round_memory kind s) address).trans
    (wrote.trans (congrFun (CellAddress64.state_memory kind .destination s) address))

theorem round_cell_frame (kind : Kind) (s : State) (heap index : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (counter : s.getReg .x21=BitVec.ofNat 64 index)
    (inside : index<kind.count) (space : heap+scratchBytes≤2^64) (cell : Cell) (placed : cell.placed)
    (different : cell≠⟨kind,index⟩) : Frame s (round kind s) heap cell := by
  apply frame_of_output (target:=Cell.mk kind index) space inside placed different
  intro address outside len sign
  apply round_frame kind s heap index base counter address
  · have apart := outside 0 (kind_capacity_positive kind)
    simpa only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using apart
  · exact sign
  · exact len

end HermiteSVP.Lll.CellClear64
