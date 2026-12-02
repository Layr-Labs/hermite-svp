import RiscvCandidate.MainReducePivotBlocks

/-! The concrete final coefficient update of one size-reduction column. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem pivotReturn (stage : ReduceRowStage) :
    BitVec.ofNat 64 (4096+4*(pivotIndex stage+pivotCount stage)) &&& ~~~(1#64) =
      BitVec.ofNat 64 (4096+4*(pivotIndex stage+pivotCount stage)) := by
  cases stage <;> decide

structure PivotResult (start finish : State) (k j : Nat) (value : Int) : Prop where
  stored : StoresInt finish (coefficientSlot k j) value
  pc : finish.pc = BitVec.ofNat 64 (4096+4*288)
  effect : WorkEffect start finish [259,260,reduceRowWork true k j]

theorem run_pivot (state : State) (k j index : Nat) (quotient divisor target : Int)
    (divisorBits updateBits : Nat) (divisorCap : divisorBits ≤ 245) (updateCap : updateBits ≤ 274)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*267))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 index)
    (hk : k < 8) (hj : j < 8) (hi : index ≤ 8)
    (qStored : StoresInt state (workSlot 272) quotient)
    (dStored : StoresInt state (workSlot (192+index)) divisor)
    (targetStored : StoresInt state (coefficientSlot k j) target)
    (qBound : quotient.natAbs ≤ 2^29) (dBound : divisor.natAbs ≤ 2^divisorBits)
    (targetBound : target.natAbs ≤ 2^updateBits) (productBound : (quotient*divisor).natAbs ≤ 2^updateBits)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ pivotCycleBudget divisorBits updateBits ∧
      PivotResult state finish k j (target-quotient*divisor) := by
  obtain ⟨finish, steps, cycles, run, cost, stored, fpc, effect⟩ :=
    Axpy.run_axpyPivot state k j index quotient divisor target (max divisorBits updateBits)
      pc rk rj rnext hk hj hi qStored dStored targetStored qBound
      (dBound.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)))
      (targetBound.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))) (by omega)
  refine ⟨finish, steps, cycles, run, by unfold pivotCycleBudget; omega, stored, fpc, ?_⟩
  exact ⟨effect.main, fun index bound outside =>
    effect.memory index bound (fun h => outside (by simp at h; simp [h]))⟩

end HermiteSVP.RiscvCandidate.MainExecution
