import RiscvCandidate.ProgramDivFinishDispatch

namespace HermiteSVP.RiscvCandidate.ProgramDivFinish

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv ProgramDivBody

set_option maxRecDepth 4096

/-- The exact division footer converts the unsigned quotient to Lean's floor
division convention.  Its endpoint is instruction 911, before the common
saved-register return sequence. -/
theorem run_footer (state : State) (negative : Bool) (quotient remainder : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 896))
    (sign : state.getReg .x19 = if negative then 1#64 else 0#64)
    (quotientStored : Stores state (state.getReg .x16) false quotient)
    (remainderStored : Stores state remainderAddress false remainder)
    (oneStored : Stores state oneAddress false [1])
    (room : quotient.length < 256)
    (quotientSafe : SlotSafe (state.getReg .x16))
    (scratchSafe : SlotSafe scratchAddress) (oneSafe : SlotSafe oneAddress)
    (quotientScratch : SlotsDisjoint (state.getReg .x16) scratchAddress)
    (oneScratch : SlotsDisjoint oneAddress scratchAddress)
    (stack : RegionSafe (ProgramFrame144.frameBase state) 144)
    (quotientStack : RegionsDisjoint (state.getReg .x16) 4096
      (ProgramFrame144.frameBase state) 144)
    (scratchStack : RegionsDisjoint scratchAddress 4096 (ProgramFrame144.frameBase state) 144)
    (oneStack : RegionsDisjoint oneAddress 4096 (ProgramFrame144.frameBase state) 144) :
    ∃ finish steps outSign output, Runs Program.image state finish steps steps ∧
      steps ≤ 43 * max quotient.length 1 + 125 ∧ finish.pc = BitVec.ofNat 64 (4096 + 4 * 911) ∧
      Stores finish (state.getReg .x16) outSign output ∧
      signedLimbValue outSign output =
        RestoringDivision.signedQuotient negative (limbValue quotient) (limbValue remainder) ∧
      Preserved state finish ∧
      (∀ address, OutsideSlot address (state.getReg .x16) → OutsideSlot address scratchAddress →
        OutsideStack state address → finish.getMem address = state.getMem address) := by
  obtain ⟨dispatched, dispatchSteps, dispatchRun, dispatchBudget, dispatchPC,
      dispatchPreserved, dispatchMemory⟩ :=
    run_dispatch state negative remainder pc sign remainderStored
  have dispatchQ : Stores dispatched (dispatched.getReg .x16) false quotient := by
    rw [dispatchPreserved.q]
    exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ quotientStored dispatchMemory
  have dispatchSafe : SlotSafe (dispatched.getReg .x16) := by
    rw [dispatchPreserved.q]
    exact quotientSafe
  cases negative with
  | false =>
    refine ⟨dispatched, dispatchSteps, false, quotient, dispatchRun, by omega,
      dispatchPC, ?_, rfl, dispatchPreserved, ?_⟩
    · rwa [dispatchPreserved.q] at dispatchQ
    · intro address _ _ _
      exact dispatchMemory address
  | true =>
    by_cases empty : remainder = []
    · have startPC : dispatched.pc = BitVec.ofNat 64 (4096 + 4 * 907) := by
        simpa [empty] using dispatchPC
      obtain ⟨finish, steps, outSign, run, budget, finishPC, stored, value, preserved, memory⟩ :=
        run_negativeSign dispatched quotient startPC dispatchSafe dispatchQ
      refine ⟨finish, dispatchSteps + steps, outSign, quotient, dispatchRun.thenDo run,
        by omega, finishPC, ?_, ?_, dispatchPreserved.trans preserved, ?_⟩
      · rwa [dispatchPreserved.q] at stored
      · rw [value]
        simp [RestoringDivision.signedQuotient, empty, limbValue]
      · intro address outsideQ _ _
        have outside : address ≠ dispatched.getReg .x16 := by
          rw [dispatchPreserved.q]
          simpa [wordAddress] using outsideQ 0 (by decide)
        rw [memory address outside, dispatchMemory]
    · have startPC : dispatched.pc = BitVec.ofNat 64 (4096 + 4 * 900) := by
        simpa [empty] using dispatchPC
      have dispatchOne : Stores dispatched oneAddress false [1] :=
        ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ oneStored dispatchMemory
      obtain ⟨incremented, incrementSteps, output, incrementRun, incrementBudget, incrementPC,
          incrementStored, incrementValue, incrementPreserved, incrementMemory⟩ :=
        run_incrementCall dispatched quotient startPC dispatchQ dispatchOne room dispatchSafe
          scratchSafe oneSafe (by rw [dispatchPreserved.q]; exact quotientScratch)
          oneScratch (by rw [dispatchPreserved.frame]; exact stack)
          (by rw [dispatchPreserved.q, dispatchPreserved.frame]; exact quotientStack)
          (by rw [dispatchPreserved.frame]; exact scratchStack)
          (by rw [dispatchPreserved.frame]; exact oneStack)
      have incrementQ : Stores incremented (incremented.getReg .x16) false output := by
        rw [incrementPreserved.q]
        exact incrementStored
      have incrementSafe : SlotSafe (incremented.getReg .x16) := by
        rw [incrementPreserved.q]
        exact dispatchSafe
      obtain ⟨finish, steps, outSign, run, budget, finishPC, stored, value, preserved, memory⟩ :=
        run_negativeSign incremented output incrementPC incrementSafe incrementQ
      refine ⟨finish, dispatchSteps + incrementSteps + steps, outSign, output,
        (dispatchRun.thenDo incrementRun).thenDo run, by omega, finishPC, ?_, ?_,
        (dispatchPreserved.trans incrementPreserved).trans preserved, ?_⟩
      · rwa [incrementPreserved.q, dispatchPreserved.q] at stored
      · have positive : 0 < limbValue remainder :=
          ProgramCompare.value_lt_of_length_lt [] remainder (by simp [ValidLimbs])
            remainderStored.2.2.2.2.2.1 (List.length_pos_iff.mpr empty)
        rw [value, incrementValue]
        simp [RestoringDivision.signedQuotient, ne_of_gt positive]
        omega
      · intro address outsideQ outsideScratch outsideFrame
        have outside : address ≠ incremented.getReg .x16 := by
          rw [incrementPreserved.q, dispatchPreserved.q]
          simpa [wordAddress] using outsideQ 0 (by decide)
        have incrementMemory' : incremented.getMem address = dispatched.getMem address := by
          apply incrementMemory address
          · rw [dispatchPreserved.q]
            exact outsideQ
          · exact outsideScratch
          · change Outside address (ProgramFrame144.frameBase dispatched) 144
            rw [dispatchPreserved.frame]
            exact outsideFrame
        rw [memory address outside, incrementMemory', dispatchMemory]

end HermiteSVP.RiscvCandidate.ProgramDivFinish
