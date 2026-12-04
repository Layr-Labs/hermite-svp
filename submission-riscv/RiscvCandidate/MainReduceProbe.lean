import RiscvCandidate.ReductionCycles
import RiscvCandidate.MainReduceProbeBlocks
import RiscvCandidate.ProbeCode

/-! Execution of the exact native size-reduction test 2*abs(ν[k,j]) > d[j+1]. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure ProbeResult (start finish : State) (a : Int) (d : Nat) (index : Nat) : Prop where
  doubled : StoresInt finish (workSlot 256) (2*a)
  pc : finish.pc = BitVec.ofNat 64 (4096+4*1893)
  x3 : finish.getReg .x3 = finish.getMem (workSlot 256 + 8)
  x4 : finish.getReg .x4 = finish.getMem (workSlot (192 + index) + 8)
  x10 : finish.getReg .x10 = workSlot 256
  x11 : finish.getReg .x11 = workSlot (192 + index)
  effect : WorkEffect start finish [256]

theorem run_probe (state : State) (k j : Nat) (a : Int) (d : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*2194))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 (j+1))
    (hk : k < 8) (hj : j < 8)
    (aStored : StoresInt state (coefficientSlot k j) a)
    (dStored : StoresInt state (determinantSlot (j+1)) (d:Int))
    (aBound : a.natAbs ≤ 2^reductionCoefficientBits k (j+1))
    (_dBound : d ≤ 2^(35*(j+1)))
    (_sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ reductionProbeBudget k (j+1) ∧ ProbeResult state finish a d (j+1) := by
  obtain ⟨sA, dA, aSt, aVal⟩ := aStored
  obtain ⟨sD, dD, dSt, dVal⟩ := dStored
  rw [coefficientSlot_work] at aSt
  rw [determinantSlot_work] at dSt
  have lenA : dA.length ≤ reductionCoefficientBits k (j+1) / 32 + 1 :=
    LimbCapacity.stored_length_le state _ sA dA _ aSt (by rw [aVal]; exact aBound)
  have cap : reductionCoefficientBits k (j+1) / 32 + 1 ≤ 254 := by
    unfold reductionCoefficientBits reductionPrefixBits reductionInitialBits reductionGrowthBits
    omega
  obtain ⟨fin, st, cy, run, cost, ⟨wl, wSt, wVal, wx3⟩, fx4, fx10, fx11, fpc, fmem, fregs⟩ :=
    Probe.run_pb state k j sA sD dA dD (by omega) hj (by omega) pc rk rj rnext aSt dSt
  have aAbs : a.natAbs = limbValue dA := by rw [← aVal, signedLimbValue_natAbs]
  have dAbs : limbValue dD = d := by
    simpa [signedLimbValue_natAbs] using congrArg Int.natAbs dVal
  have dLen : fin.getMem (workSlot (192 + (j+1)) + 8) = BitVec.ofNat 64 dD.length := by
    rw [fmem _ (fun off o => ?_)]
    · exact dSt.2.1
    · have := ExactDiv.slots_ne (192 + (j+1)) 256 8 off (by omega) (by norm_num) (by omega) o (by omega)
      simpa [wordAddress] using this
  refine ⟨fin, st, cy, run, by unfold reductionProbeBudget; omega,
    ⟨⟨sA, wl, wSt, ?_⟩, fpc, by rw [wx3, wSt.2.1], by rw [fx4, dLen], fx10, fx11, ?_⟩⟩
  · rw [← aVal]; unfold signedLimbValue
    cases sA <;> simp only [wVal, Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;> ring
  · refine ⟨fregs, fun index hi hn offset ho => fmem _ (fun off o => ?_)⟩
    exact ExactDiv.slots_ne index 256 offset off hi (by norm_num) ho o (by simpa using hn)

end HermiteSVP.RiscvCandidate.MainExecution
