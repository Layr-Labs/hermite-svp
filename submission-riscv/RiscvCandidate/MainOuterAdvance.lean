import RiscvCandidate.MainOuterTest

/-! The successful Lovász branch is the exact native index advance. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal MainLovasz
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem run_outerAdvance {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8) (processed : Nat)
    (running : (nativeOuter basis hn processed).index<n)
    (tested : OuterTestResult state basis hn processed running)
    (passes : ¬leftValue ((nativeOuter basis hn processed).state.sizeReduce
      (nativeOuter basis hn processed).index) (currentRow _ running) <
      rightValue ((nativeOuter basis hn processed).state.sizeReduce
      (nativeOuter basis hn processed).index) (currentRow _ running)) :
    Runs Program.image state (advanceEnd state) 2 2 ∧
      OuterStored (advanceEnd state) basis hn (processed+1) ∧
      (advanceEnd state).pc = BitVec.ofNat 64 (4096+4*172) := by
  let position := nativeOuter basis hn processed
  let k : Fin n := currentRow position running
  have pc : state.pc = BitVec.ofNat 64 (4096+4*337) := by
    simpa only [passes,ite_false] using tested.pc
  have fields := advanceEnd_fields state k.val pc tested.control.index
  have next := nativeOuter_succ basis hn processed _ (nativeNext_advance position running passes)
  have nextNative : NativeStored (advanceEnd state) (nativeOuter basis hn (processed+1)).state := by
    rw [next]
    exact tested.native.workFrame nle (fun _ _ _ _ => fields.2.2.1 _)
  refine ⟨run_advance state pc,⟨Or.inl fields.1,?_,?_,?_,nextNative,?_,?_⟩,fields.1⟩
  · exact (fields.2.2.2 .x18 (by decide)).trans tested.dimension
  · rw [next]
    exact fields.2.1
  · exact (fields.2.2.2 .x23 (by decide)).trans tested.fuel
  · intro i
    exact (tested.constants i).frame (fun _ _ => fields.2.2.1 _)
  · exact (fields.2.2.2 .x2 (by decide)).trans tested.control.stack

end HermiteSVP.RiscvCandidate.MainExecution
