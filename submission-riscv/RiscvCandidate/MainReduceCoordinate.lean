import RiscvCandidate.ReductionCycles
import RiscvCandidate.MainReduceBlocks
import RiscvCandidate.MainWorkCalls
import RiscvCandidate.MainReduceBasisFast
import RiscvCandidate.AxpyRun

/-! The actual multiply/subtract/copy update of one row coordinate during
LLL size reduction, for either the basis or the scaled coefficients. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem reduceRowSetup_effect (coefficients : Bool) (stage : ReduceRowStage) (state : State) :
    WorkEffect state (reduceRowSetup coefficients stage state) [] :=
  WorkEffect.of_memory (reduceRowSetup_main coefficients stage state)
    (reduceRowSetup_memory coefficients stage state)

private theorem setupReturn (coefficients : Bool) (stage : ReduceRowStage) :
    BitVec.ofNat 64 (4096 + 4 * (reduceRowIndex coefficients stage + reduceRowCount stage)) &&&
      ~~~(1#64) =
    BitVec.ofNat 64 (4096 + 4 * (reduceRowIndex coefficients stage + reduceRowCount stage)) := by
  cases coefficients <;> cases stage <;> decide

structure ReduceCoordinateResult (start finish : State) (coefficients : Bool)
    (k i : Nat) (value : Int) : Prop where
  stored : StoresInt finish (reduceRowSlot coefficients k i) value
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * (reduceRowIndex coefficients .copy + 7))
  effect : WorkEffect start finish [259,260,reduceRowWork coefficients k i]

private theorem run_reduceCoordinateCalls (coefficients : Bool) (state : State)
    (k j i : Nat) (quotient source target : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * reduceRowIndex coefficients .multiply))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (ri : state.getReg .x21 = BitVec.ofNat 64 i)
    (hk : k < 8) (hj : j < 8) (hi : i < 8) (different : j ≠ k)
    (qStored : StoresInt state (temporarySlot 16) quotient)
    (sourceStored : StoresInt state (reduceRowSlot coefficients j i) source)
    (targetStored : StoresInt state (reduceRowSlot coefficients k i) target)
    (qBound : quotient.natAbs ≤ 2^29) (sourceBound : source.natAbs ≤ 2^coordinateSourceBits coefficients i)
    (targetBound : target.natAbs ≤ 2^coordinateUpdateBits coefficients i)
    (live : coefficients = true) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ coordinateCycleBudget coefficients i ∧
      ReduceCoordinateResult state finish coefficients k i (target-quotient*source) := by
  subst live
  obtain ⟨finish, steps, cycles, run, cost, stored, fpc, effect⟩ :=
    Axpy.run_axpyNu state k j i quotient source target (coordinateUpdateBits true i)
      (by simpa [reduceRowIndex] using pc) rk rj ri hk hj hi different
      (by simpa only [temporarySlot_work] using qStored) sourceStored targetStored qBound
      (sourceBound.trans (Nat.pow_le_pow_right (by norm_num)
        (by simp [coordinateSourceBits, coordinateUpdateBits])))
      targetBound (by simp [coordinateUpdateBits]; omega)
  refine ⟨finish, steps, cycles, run, by simpa [coordinateCycleBudget] using cost, stored, ?_, ?_⟩
  · rw [fpc]; rfl
  · exact ⟨effect.main, fun index bound outside =>
      effect.memory index bound (fun h => outside (by simp at h; simp [h]))⟩

theorem run_reduceCoordinate (coefficients : Bool) (state : State)
    (k j i : Nat) (quotient source target : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * reduceRowIndex coefficients .multiply))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (ri : state.getReg .x21 = BitVec.ofNat 64 i)
    (hk : k < 8) (hj : j < 8) (hi : i < 8) (different : j ≠ k)
    (qStored : StoresInt state (temporarySlot 16) quotient)
    (sourceStored : StoresInt state (reduceRowSlot coefficients j i) source)
    (targetStored : StoresInt state (reduceRowSlot coefficients k i) target)
    (qBound : quotient.natAbs ≤ 2^29) (sourceBound : source.natAbs ≤ 2^coordinateSourceBits coefficients i)
    (targetBound : target.natAbs ≤ 2^coordinateUpdateBits coefficients i) (productBound : (quotient*source).natAbs ≤ 2^coordinateUpdateBits coefficients i)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ coordinateCycleBudget coefficients i ∧
      ReduceCoordinateResult state finish coefficients k i (target-quotient*source) := by
  cases coefficients with
  | true =>
    exact run_reduceCoordinateCalls true state k j i quotient source target pc rk rj ri hk hj hi different
      qStored sourceStored targetStored qBound sourceBound targetBound rfl
  | false =>
    obtain ⟨finish, steps, cycles, run, cost, stored, finishPc, effect⟩ :=
      run_reduceCoordinateFast state k j i quotient source target pc rk rj ri hk hj hi
        qStored sourceStored targetStored qBound sourceBound targetBound productBound
    refine ⟨finish, steps, cycles, run, by simpa [coordinateCycleBudget] using cost,
      ⟨stored, finishPc, ?_⟩⟩
    exact ⟨effect.main, fun index bound outside =>
      effect.memory index bound (fun h => outside (by simp at h; simp [h]))⟩

end HermiteSVP.RiscvCandidate.MainExecution
