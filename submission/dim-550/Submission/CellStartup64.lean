import Submission.CellStartup64Constants

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellStartup64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64 CellIo64.Loops

def state (s : State) : State := constantsState (CellClear64.state (entryState s))
def initialValues : Heap := constantsValues (fun _ => 0)

structure Result (regions : Option MemoryRegions) (origin : State) (heap : Nat) : Prop where
  execution : Cps CellImage64.image regions origin (state origin) 53530015 56678835
  pc : (state origin).pc=pcAt 293
  realizes : Realizes (state origin) heap initialValues
  global : (state origin).getReg .x29=BitVec.ofNat 64 heap
  dimension : (state origin).getReg .x30=origin.getReg .x12
  source : (state origin).getMem (slotAddress heap 0)=origin.getReg .x10
  destination : (state origin).getMem (slotAddress heap 1)=origin.getReg .x11
  size : (state origin).getMem (slotAddress heap 2)=origin.getReg .x12
  external : ExternalFrame origin (state origin) heap

theorem complete_at (regions : Option MemoryRegions) (s : State) (heap : Nat)
    (pc : s.pc=pcAt 0) (global : s.getReg .x15=BitVec.ofNat 64 heap)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access CellImage64.image regions heap) :
    Result regions s heap := by
  have entry := entry_at regions s heap pc global ports
  have entryPC : (entryState s).pc=pcAt 7 := by rw [entry_pc,pc];rfl
  have entryBase := (entry_values s).1.trans global
  have cleared := CellClear64.complete_at CellImage64.image regions 7 (by decide) CellImage64.clear_placed
    (entryState s) heap entryBase (entry_values s).2.2.2 space entryPC ports.clear
  have clearBase := (cleared.2.2.2.1 .x29 (by decide)).trans entryBase
  have constant := constants_at regions (CellClear64.state (entryState s)) heap (fun _ => 0)
    cleared.2.2.1 cleared.2.1 clearBase space ports
  have control : ControlFrame (entryState s) (CellClear64.state (entryState s)) heap := by
    intro slot inside
    apply cleared.2.2.2.2
    left
    rw [address_nat heap slot space inside]
    omega
  have clearExternal : ExternalFrame (entryState s) (CellClear64.state (entryState s)) heap := by
    intro address outside
    apply cleared.2.2.2.2
    unfold External at outside
    omega
  have fullControl := control.trans constant.controls
  have controls := entry_controls s heap global
  refine ⟨(entry.trans cleared.1).trans constant.execution,constant.pc,constant.realizes,
    (constant.registers .x29 (Or.inl rfl)).trans clearBase,?_,
    (fullControl 0 (by decide)).trans controls.1,(fullControl 1 (by decide)).trans controls.2.1,
    (fullControl 2 (by decide)).trans controls.2.2,?_⟩
  · exact (constant.registers .x30 (Or.inr rfl)).trans
      ((cleared.2.2.2.1 .x30 (by decide)).trans (entry_values s).2.1)
  · exact ((entry_external s heap global space).trans clearExternal).trans
      (constants_external regions (CellClear64.state (entryState s)) heap (fun _ => 0)
        cleared.2.2.1 cleared.2.1 clearBase space ports)

theorem initial_values (cell : Cell) : initialValues cell=if cell.kind=.constant ∧ cell.index<4 then (constantAt cell.index : Int) else 0 :=
  constants_values (fun _ => 0) cell

end HermiteSVP.Lll.CellStartup64
