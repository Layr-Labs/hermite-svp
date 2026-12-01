import RiscvCandidate.MainOuterIteration

/-! The complete RV64 LLL outer loop, with exact terminal native state. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem run_outerLoop {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (stored : OuterStored state basis hn 0) :
    ∃ finish instructions cycles, Runs Program.image state finish instructions cycles ∧
      cycles≤42188080000001 ∧ OuterFinished finish basis hn := by
  exact run_outerRemaining_of_step basis hn nle fits independent
    (fun state processed within running stored =>
      run_outerIteration state basis hn nle fits independent processed within running stored)
    16808 state 0 (by decide) stored

theorem run_outerLoop_of_initial {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*172))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (index : state.getReg .x19 = 1#64)
    (fuel : state.getReg .x23 = BitVec.ofNat 64 16808)
    (stack : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (native : NativeStored state (LLLState.ofBasis basis)) (constants : ProgramConstants state) :
    ∃ finish instructions cycles, Runs Program.image state finish instructions cycles ∧
      cycles≤42188080000001 ∧ OuterFinished finish basis hn := by
  apply run_outerLoop state basis hn nle fits independent
  exact ⟨pc,dimension,index,fuel,native,constants,stack⟩

end HermiteSVP.RiscvCandidate.MainExecution
