import Submission.CellPhase64Execution
import Submission.CellSizeColumn64Execution

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellPhase64Executable
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellInitializerSafety64 CellCallChain64

theorem run_at (regions : Option MemoryRegions) (heap n k : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1012) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (small : n ≤ 1024) (inside : k < n)
    (storedK : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (storedNext : s.getMem (slotAddress heap 10)=BitVec.ofNat 64 (k+1))
    (storedPrevious : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap+scratchBytes ≤ 2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe (CellPhaseSafety64.phaseCalls values n k) values)
    (lovaszSafe : AllSafe (CellLovasz64.plan k) (CellReductionRow64.phase values n k)) :
    ∃t steps cycles,CellBody64.Result CellImage64.image regions 2056 heap s t
        (CellLovasz64.state (CellReductionRow64.phase values n k) k) steps cycles ∧
      steps ≤ CellPhase64Execution.budget stepLimit (CellSizeColumn64Execution.budget stepLimit n) n k ∧
      cycles ≤ CellPhase64Execution.budget cycleLimit (CellSizeColumn64Execution.budget cycleLimit n) n k := by
  apply CellPhase64Execution.run_at regions heap n k values s pc base small inside storedK storedNext storedPrevious
    storedN realizes space access safe lovaszSafe (fun _ _ => True)
    (CellSizeColumn64Execution.budget stepLimit n) (CellSizeColumn64Execution.budget cycleLimit n) (by intros;trivial)
  intro before j t bound _ entryPC baseT dimension storedJ storedJ1 currentRealizes currentSafe
  exact CellSizeColumn64Execution.run_at regions heap n j before t entryPC baseT small (by omega)
    storedJ storedJ1 dimension currentRealizes space access currentSafe

end HermiteSVP.Lll.CellPhase64Executable
