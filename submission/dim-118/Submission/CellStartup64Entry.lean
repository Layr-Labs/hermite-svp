import Submission.CellImage64Decoded
import Submission.CellIo64LoopFrame

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellStartup64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64 CellIo64.Loops

def entryBlock : List Instr := [.ADDI .x29 .x15 0,.ADDI .x30 .x12 0,
  .SD .x29 .x10 0,.SD .x29 .x11 8,.SD .x29 .x30 16,.ADDI .x17 .x29 512,.ADDI .x10 .x0 0]
def entryState (s : State) : State := runBlock entryBlock s
def entryMemory (s : State) : State :=
  ((s.setMem (s.getReg .x15) (s.getReg .x10)).setMem (s.getReg .x15+8) (s.getReg .x11)).setMem
    (s.getReg .x15+16) (s.getReg .x12)

theorem entry_register (s : State) (r : Reg) (apart : r∉[.x10,.x17,.x29,.x30]) : (entryState s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem entry_values (s : State) : (entryState s).getReg .x29=s.getReg .x15 ∧
    (entryState s).getReg .x30=s.getReg .x12 ∧ (entryState s).getReg .x17=s.getReg .x15+512 ∧
    (entryState s).getReg .x10=0 := by
  simp [entryState,entryBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,MachineState.setMem,signExtend12]
theorem entry_pc (s : State) : (entryState s).pc=s.pc+28 :=
  block_pc entryBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem entry_memory (s : State) : (entryState s).mem=(entryMemory s).mem := by
  simp [entryState,entryBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,
    MachineState.setMem,entryMemory,signExtend12]

theorem entry_frame (s : State) (address : Word)
    (first : address≠s.getReg .x15) (second : address≠s.getReg .x15+8) (third : address≠s.getReg .x15+16) :
    (entryState s).getMem address=s.getMem address := by
  change (entryState s).mem address=s.mem address
  rw [entry_memory]
  simp only [entryMemory,MachineState.setMem]
  rw [show (address==s.getReg .x15+16)=false from beq_eq_false_iff_ne.mpr third,
    show (address==s.getReg .x15+8)=false from beq_eq_false_iff_ne.mpr second,
    show (address==s.getReg .x15)=false from beq_eq_false_iff_ne.mpr first]
  rfl

theorem entry_controls (s : State) (heap : Nat) (global : s.getReg .x15=BitVec.ofNat 64 heap) :
    (entryState s).getMem (slotAddress heap 0)=s.getReg .x10 ∧
    (entryState s).getMem (slotAddress heap 1)=s.getReg .x11 ∧
    (entryState s).getMem (slotAddress heap 2)=s.getReg .x12 := by
  have low : slotAddress heap 0=s.getReg .x15 := by rw [global];rfl
  have mid : slotAddress heap 1=s.getReg .x15+8 := by rw [global];exact BitVec.ofNat_add _ _
  have top : slotAddress heap 2=s.getReg .x15+16 := by rw [global];exact BitVec.ofNat_add _ _
  have a : s.getReg .x15≠s.getReg .x15+8 := by bv_omega
  have b : s.getReg .x15≠s.getReg .x15+16 := by bv_omega
  have c : s.getReg .x15+8≠s.getReg .x15+16 := by bv_omega
  simp only [low,mid,top,MachineState.getMem,entry_memory,entryMemory,MachineState.setMem]
  simp only [beq_iff_eq,a,b,c,ite_false,ite_true]
  trivial

theorem entry_external (s : State) (heap : Nat) (global : s.getReg .x15=BitVec.ofNat 64 heap)
    (space : heap+scratchBytes≤2^64) : ExternalFrame s (entryState s) heap := by
  intro address outside
  apply entry_frame
  · rw [global]
    exact external_control heap address outside space 0 (by decide)
  · rw [global]
    have apart := external_control heap address outside space 1 (by decide)
    simpa only [slotAddress,show 8*1=8 from rfl,BitVec.ofNat_add,show (8:Word)=8#64 from rfl] using apart
  · rw [global]
    have apart := external_control heap address outside space 2 (by decide)
    simpa only [slotAddress,show 8*2=16 from rfl,BitVec.ofNat_add,show (16:Word)=16#64 from rfl] using apart

theorem entry_safe (whole : Image) (regions : Option MemoryRegions) (s : State) (heap : Nat)
    (global : s.getReg .x15=BitVec.ofNat 64 heap) (ports : CellPorts64.Access whole regions heap) : Safe whole regions entryBlock s := by
  let s1 := execInstrBr s (.ADDI .x29 .x15 0)
  let s2 := execInstrBr s1 (.ADDI .x30 .x12 0)
  let s3 := execInstrBr s2 (.SD .x29 .x10 0)
  let s4 := execInstrBr s3 (.SD .x29 .x11 8)
  let s5 := execInstrBr s4 (.SD .x29 .x30 16)
  have h0 := FixedMemorySafety.pure_ok whole regions s (.ADDI .x29 .x15 0) rfl
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADDI .x30 .x12 0) rfl
  have p2 : s2.getReg .x29=BitVec.ofNat 64 heap := by
    change s.getReg .x15+0=_
    simpa only [show (0:Word)=0#64 from rfl,BitVec.add_zero] using global
  have write (index : Nat) (inside : index<64) : CellSetSmall64Safety.Write whole regions (slotAddress heap index) :=
    (ports.words (8*index) (by unfold scratchBytes;omega) (by omega)).2
  have h2 := CellSetSmall64Safety.store_ok whole regions s2 .x29 .x10 0
    (by rw [p2];simpa [signExtend12,slotAddress] using write 0 (by decide))
  have h3 := CellSetSmall64Safety.store_ok whole regions s3 .x29 .x11 8
    (by change CellSetSmall64Safety.Write whole regions (s2.getReg .x29+signExtend12 (8#12))
        rw [p2];simpa [signExtend12,slotAddress,BitVec.ofNat_add] using write 1 (by decide))
  have h4 := CellSetSmall64Safety.store_ok whole regions s4 .x29 .x30 16
    (by change CellSetSmall64Safety.Write whole regions (s2.getReg .x29+signExtend12 (16#12))
        rw [p2];simpa [signExtend12,slotAddress,BitVec.ofNat_add] using write 2 (by decide))
  have final := FixedMemorySafety.pure_safe whole regions s5 [.ADDI .x17 .x29 512,.ADDI .x10 .x0 0] rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,final⟩

theorem entry_at (regions : Option MemoryRegions) (s : State) (heap : Nat)
    (pc : s.pc=pcAt 0) (global : s.getReg .x15=BitVec.ofNat 64 heap)
    (ports : CellPorts64.Access CellImage64.image regions heap) : Cps CellImage64.image regions s (entryState s) 7 7 := by
  intro fuel
  exact block_at entryBlock (SignedControl.advances_of_all _ (by rfl)) CellImage64.image 0 (by decide)
    (CellImage64.decoded_slice CellImage64.image 0 entryBlock (by rfl)) s pc fuel regions (entry_safe _ _ s heap global ports)

end HermiteSVP.Lll.CellStartup64
