import RiscvCandidate.MainSwapRowsBlocks

namespace HermiteSVP.RiscvCandidate.MainSwapRows

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem rowSlot_bound (region : Section) (k j : Nat) (hk : k<8) (hj : j<8) :
    rowSlot region k j < 128 := by
  cases region <;> simp [rowSlot,offset] <;> omega

theorem rowSlot_injective (region : Section) (k j r c : Nat) (hj : j<8) (hc : c<8) :
    rowSlot region k j = rowSlot region r c ↔ k=r ∧ j=c := by
  simp only [rowSlot]
  omega

/-- Three actual calls copy one coordinate through a distinct temporary slot.
The source values are preserved until their final destinations have been written. -/
theorem run_swapCell (region : Section) (state : State) (n k j : Nat) (top bottom : Int)
    (positive : 0<k) (bound : k<8) (columnBound : j<8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*startIndex region))
    (control : Control state n k j)
    (topStored : StoresInt state (workSlot (rowSlot region k j)) top)
    (bottomStored : StoresInt state (workSlot (rowSlot region (k-1) j)) bottom)
    (topSmall : top.natAbs ≤ 2^cellBits region) (bottomSmall : bottom.natAbs ≤ 2^cellBits region) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 25 + 3 * copyCallBudget (cellBits region) ∧
      finish.pc = BitVec.ofNat 64 (4096+4*(startIndex region+25)) ∧
      Control finish n k j ∧
      StoresInt finish (workSlot (rowSlot region k j)) bottom ∧
      StoresInt finish (workSlot (rowSlot region (k-1) j)) top ∧
      WorkEffect state finish [265,rowSlot region k j,rowSlot region (k-1) j] := by
  have topBound := rowSlot_bound region k j bound columnBound
  have bottomBound := rowSlot_bound region (k-1) j (by omega) columnBound
  have distinct : rowSlot region k j ≠ rowSlot region (k-1) j := by
    rw [ne_eq,rowSlot_injective region k j (k-1) j columnBound columnBound]
    omega
  obtain ⟨s1,t1,run1,budget1,result1⟩ :=
    run_copyCall region .save state n k j top positive bound columnBound pc control topStored topSmall
  have bottom1 : StoresInt s1 (workSlot (rowSlot region (k-1) j)) bottom :=
    result1.effect.frame _ (by omega) (by simp [destination]; omega) bottomStored
  obtain ⟨s2,t2,run2,budget2,result2⟩ :=
    run_copyCall region .first s1 n k j bottom positive bound columnBound
      (by simpa [returnIndex,callIndex,blockOffset,instructions] using result1.pc)
      (control.after result1.effect.main) bottom1 bottomSmall
  have top2 : StoresInt s2 (workSlot 265) top :=
    result2.effect.frame _ (by decide) (by simp [destination]; omega) result1.stored
  have effect12 := result1.effect.trans result2.effect
  obtain ⟨s3,t3,run3,budget3,result3⟩ :=
    run_copyCall region .second s2 n k j top positive bound columnBound
      (by simpa [returnIndex,callIndex,blockOffset,instructions] using result2.pc)
      (control.after effect12.main) top2 topSmall
  have bottom3 : StoresInt s3 (workSlot (rowSlot region k j)) bottom :=
    result3.effect.frame _ (by omega) (by simpa [destination] using distinct) result2.stored
  have effect := effect12.trans result3.effect
  have lengths : (instructions region .save).length + (instructions region .first).length +
      (instructions region .second).length = 25 := by cases region <;> rfl
  refine ⟨s3,t1+t2+t3,(run1.thenDo run2).thenDo run3,by omega,?_,
    control.after effect.main,bottom3,result3.stored,?_⟩
  · simpa [returnIndex,callIndex,blockOffset,instructions,Nat.add_assoc] using result3.pc
  · simpa [destination] using effect

end HermiteSVP.RiscvCandidate.MainSwapRows
