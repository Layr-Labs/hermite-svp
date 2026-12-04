import RiscvCandidate.NativeOuterStep
import RiscvCandidate.MainOutput
import RiscvCandidate.ShadowOut

/-! The proved finite LLL result is serialized by the actual program and HALTs. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem vector_read {n : Nat} (value : _root_.Vector Int n) (index : Fin n) :
    HexMatrixTheory.vectorEquiv value index=value.get index := by
  rw [HexMatrixTheory.vectorEquiv_apply,Fin.getElem_fin]
  rfl

theorem boundedVector_natAbs_bound {n : Nat} (basis : Basis n) (input : RiscvInput basis)
    (i : Fin n) : (boundedVector basis input.1 i).natAbs≤2^24 := by
  have bound := boundedVector_coordinate_bound basis input i
  apply Int.ofNat_le.mp
  simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using bound

/-- Convert the first row back to canonical integers, execute every output
instruction and the successful HALT. The result has all three required
mathematical properties for the supplied input basis. -/
theorem execute_finalOutput {n : Nat} (basis : Basis n) (input : RiscvInput basis) (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*178))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (stored : NativeStored state (nativeOuter (hexBasis basis) input.1 baselineIterations).state) :
    ∃ finish cycles,
      (∀ extra,execute Program.image (cycles+extra) state=
        {exit:=.success,state:=finish,cycles:=cycles}) ∧
      cycles≤158+136 ∧ ShortVector basis (riscvOutput finish) := by
  have nle : n ≤ 8 := input.2.1
  let v : Nat → Int := fun c => if h : c < n then boundedVector basis input.1 ⟨c,h⟩ else 0
  have rows := stored.basis
  rw [nativeOuter_boundedBasis basis input.1] at rows
  have shadow : ∀ c, c < n → state.getMem (workSlot c) = BitVec.ofInt 64 (v c) := by
    intro c hc
    have h := rows ⟨0,input.1⟩ ⟨c,hc⟩
    simp only [basisSlot_work, Nat.mul_zero, Nat.zero_add] at h
    rw [h]
    simp only [v, hc, dif_pos, boundedVector, fromHexVector, Hex.Matrix.row, vector_read]
  have small : ∀ c, c < n → (v c).natAbs < 2 ^ 63 := by
    intro c hc
    have b := boundedVector_natAbs_bound basis input ⟨c,hc⟩
    simp only [v, hc, dif_pos]
    have : (2:Nat)^24 < 2^63 := by norm_num
    omega
  obtain ⟨mid,runO,pcO,dimO,storesO⟩ :=
    ShadowOut.run_shadowOut state n v input.1 nle pc dimension shadow small
  have rowStored : MainOutput.RowStored mid (boundedVector basis input.1) := by
    intro i
    have h := storesO i.val i.isLt
    simpa only [basisSlot_work, Nat.mul_zero, Nat.zero_add, v, i.isLt, dif_pos] using h
  obtain ⟨finish,cycles,run,_linear,budget,output,_frame⟩ := MainOutput.execute_output mid n
    (boundedVector basis input.1) input.1 nle pcO dimO rowStored (boundedVector_natAbs_bound basis input)
  refine ⟨finish,ShadowOut.shadowOutCycles n+cycles,fun extra => ?_,?_,?_⟩
  · rw [Nat.add_assoc, runO (cycles+extra), run extra]
    simp [Riscv.Execution.charge, Nat.add_comm]
  · have : ShadowOut.shadowOutCycles n ≤ 136 := by unfold ShadowOut.shadowOutCycles; omega
    omega
  · rw [output]
    exact boundedVector_shortVector basis input

end HermiteSVP.RiscvCandidate.MainExecution
