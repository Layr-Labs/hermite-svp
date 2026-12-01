import RiscvCandidate.NativeOuterStep
import RiscvCandidate.MainOutput

/-! The proved finite LLL result is serialized by the actual program and HALTs. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem vector_read {n : Nat} (value : _root_.Vector Int n) (index : Fin n) :
    HexMatrixTheory.vectorEquiv value index=value.get index := by
  rw [HexMatrixTheory.vectorEquiv_apply,Fin.getElem_fin]
  rfl

/-- The terminal machine basis contains the proved bounded LLL answer. -/
theorem final_row_stored {n : Nat} (basis : Basis n) (input : RiscvInput basis) (state : State)
    (stored : NativeStored state (nativeOuter (hexBasis basis) input.1 baselineIterations).state) :
    MainOutput.RowStored state (boundedVector basis input.1) := by
  have rows := stored.basis
  rw [nativeOuter_boundedBasis basis input.1] at rows
  intro i
  simpa only [boundedVector,fromHexVector,Hex.Matrix.row,vector_read] using rows ⟨0,input.1⟩ i

theorem boundedVector_natAbs_bound {n : Nat} (basis : Basis n) (input : RiscvInput basis)
    (i : Fin n) : (boundedVector basis input.1 i).natAbs≤2^24 := by
  have bound := boundedVector_coordinate_bound basis input i
  apply Int.ofNat_le.mp
  simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using bound

/-- Execute every output instruction and the successful HALT. The result has
all three required mathematical properties for the supplied input basis. -/
theorem execute_finalOutput {n : Nat} (basis : Basis n) (input : RiscvInput basis) (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*489))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (stored : NativeStored state (nativeOuter (hexBasis basis) input.1 baselineIterations).state) :
    ∃ finish cycles,
      (∀ extra,execute Program.image (cycles+extra) state=
        {exit:=.success,state:=finish,cycles:=cycles}) ∧
      cycles≤158 ∧ ShortVector basis (riscvOutput finish) := by
  obtain ⟨finish,cycles,run,_linear,budget,output,_frame⟩ := MainOutput.execute_output state n
    (boundedVector basis input.1) input.1 input.2.1 pc dimension
    (final_row_stored basis input state stored) (boundedVector_natAbs_bound basis input)
  refine ⟨finish,cycles,run,budget,?_⟩
  rw [output]
  exact boundedVector_shortVector basis input

end HermiteSVP.RiscvCandidate.MainExecution
