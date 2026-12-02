import RiscvCandidate.ProgramDivBodyRemainder
import RiscvCandidate.ProgramDivBodyQuotient

/-! The real division loop body: conditional remainder subtraction and the next
quotient bit, with canonical integer storage and an explicit instruction cost. -/

namespace HermiteSVP.RiscvCandidate.ProgramDivBody

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

structure Layout (state : State) : Prop where
  quotientSafe : SlotSafe (state.getReg .x16)
  remainderSafe : SlotSafe remainderAddress
  scratchSafe : SlotSafe scratchAddress
  divisorSafe : SlotSafe (state.getReg .x18)
  quotientRemainder : SlotsDisjoint (state.getReg .x16) remainderAddress
  quotientScratch : SlotsDisjoint (state.getReg .x16) scratchAddress
  quotientDivisor : SlotsDisjoint (state.getReg .x16) (state.getReg .x18)
  remainderScratch : SlotsDisjoint remainderAddress scratchAddress
  divisorRemainder : SlotsDisjoint (state.getReg .x18) remainderAddress
  divisorScratch : SlotsDisjoint (state.getReg .x18) scratchAddress
  stackSafe : RegionSafe (ProgramFrame144.frameBase state) 144
  quotientStack : RegionsDisjoint (state.getReg .x16) 4096
    (ProgramFrame144.frameBase state) 144
  remainderStack : RegionsDisjoint remainderAddress 4096 (ProgramFrame144.frameBase state) 144
  scratchStack : RegionsDisjoint scratchAddress 4096 (ProgramFrame144.frameBase state) 144
  divisorStack : RegionsDisjoint (state.getReg .x18) 4096 (ProgramFrame144.frameBase state) 144

theorem Layout.of_registers {start finish : State} (layout : Layout start)
    (sp : finish.getReg .x2 = start.getReg .x2)
    (q : finish.getReg .x16 = start.getReg .x16)
    (d : finish.getReg .x18 = start.getReg .x18) : Layout finish := by
  have frame : ProgramFrame144.frameBase finish = ProgramFrame144.frameBase start :=
    congrArg (fun value => value + signExtend12 (-144)) sp
  constructor
  · simpa only [q] using layout.quotientSafe
  · exact layout.remainderSafe
  · exact layout.scratchSafe
  · simpa only [d] using layout.divisorSafe
  · simpa only [q] using layout.quotientRemainder
  · simpa only [q] using layout.quotientScratch
  · simpa only [q, d] using layout.quotientDivisor
  · exact layout.remainderScratch
  · simpa only [d] using layout.divisorRemainder
  · simpa only [d] using layout.divisorScratch
  · simpa only [frame] using layout.stackSafe
  · simpa only [q, frame] using layout.quotientStack
  · simpa only [frame] using layout.remainderStack
  · simpa only [frame] using layout.scratchStack
  · simpa only [d, frame] using layout.divisorStack

theorem run_body (state : State) (quotient remainder divisor : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 879))
    (quotientStored : Stores state (state.getReg .x16) false quotient)
    (remainderStored : Stores state remainderAddress false remainder)
    (divisorStored : Stores state (state.getReg .x18) false divisor)
    (quotientRoom : quotient.length < 256)
    (remainderRoom : remainder.length < 256) (divisorRoom : divisor.length < 256)
    (layout : Layout state) :
    ∃ finish steps outputQ outputR,
      Runs Program.image state finish steps steps ∧
      steps ≤ 12 * quotient.length + (if remainder.length < divisor.length then 43
        else if limbValue remainder < limbValue divisor then 43 + 10 * max remainder.length divisor.length
        else 53 * max remainder.length divisor.length + 155) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 868) ∧
      Stores finish (state.getReg .x16) false outputQ ∧
      Stores finish remainderAddress false outputR ∧
      Stores finish (state.getReg .x18) false divisor ∧
      limbValue outputQ =
        2 * limbValue quotient + quotientBit (limbValue remainder) (limbValue divisor) ∧
      limbValue outputR = reducedRemainder (limbValue remainder) (limbValue divisor) ∧
      outputQ.length ≤ quotient.length + 1 ∧ outputR.length ≤ remainder.length ∧
      Preserved state finish ∧
      (∀ address, OutsideSlot address (state.getReg .x16) →
        OutsideSlot address remainderAddress → OutsideSlot address scratchAddress →
        OutsideStack state address → finish.getMem address = state.getMem address) := by
  obtain ⟨reduced, rSteps, outputR, rRun, rCost, rPC, rStored, rValue, rLength,
    rBit, rRegs, rMemory⟩ :=
    run_remainderStage state remainder divisor pc remainderStored divisorStored
      remainderRoom divisorRoom layout.remainderSafe layout.scratchSafe layout.divisorSafe
      layout.remainderScratch layout.divisorScratch layout.stackSafe
      layout.remainderStack layout.scratchStack layout.divisorStack
  have reducedQ : Stores reduced (reduced.getReg .x16) false quotient := by
    rw [rRegs.q]
    apply stores_of_slot_memory state reduced _ false quotient quotientStored
    intro offset inside
    apply rMemory
    · exact outside_of_disjoint layout.quotientSafe layout.remainderSafe
        layout.quotientRemainder offset inside
    · exact outside_of_disjoint layout.quotientSafe layout.scratchSafe
        layout.quotientScratch offset inside
    · exact outside_of_disjoint layout.quotientSafe layout.stackSafe
        layout.quotientStack offset inside
  have bit : (reduced.getReg .x21).toNat < 2 := by
    rw [rBit, quotientBit]
    split <;> omega
  obtain ⟨finish, qSteps, outputQ, qRun, qCost, qPC, qStored, qValue, qLength,
    qRegs, qMemory⟩ :=
    run_quotientStage reduced quotient rPC reducedQ quotientRoom bit
      (by rw [rRegs.q]; exact layout.quotientSafe)
      (by rw [rRegs.frame]; exact layout.stackSafe)
      (by rw [rRegs.q, rRegs.frame]; exact layout.quotientStack)
  have memory (address : BitVec 64) (outsideQ : OutsideSlot address (state.getReg .x16))
      (outsideR : OutsideSlot address remainderAddress)
      (outsideS : OutsideSlot address scratchAddress) (outsideFrame : OutsideStack state address) :
      finish.getMem address = state.getMem address := by
    rw [qMemory address ?_ ?_, rMemory address outsideR outsideS outsideFrame]
    · rw [rRegs.q]
      exact outsideQ
    · change Outside address (ProgramFrame144.frameBase reduced) 144
      rw [rRegs.frame]
      exact outsideFrame
  refine ⟨finish, rSteps + qSteps, outputQ, outputR, rRun.thenDo qRun,
    by
      by_cases smaller : remainder.length < divisor.length
      · simp only [if_pos smaller] at rCost ⊢
        omega
      · by_cases less : limbValue remainder < limbValue divisor <;>
          simp [smaller,less] at rCost ⊢ <;> omega, qPC, ?_, ?_, ?_, ?_, rValue, qLength, rLength, rRegs.trans qRegs, memory⟩
  · rw [← rRegs.q]
    exact qStored
  · apply stores_of_slot_memory reduced finish _ false outputR rStored
    intro offset inside
    apply qMemory
    · rw [rRegs.q]
      exact outside_of_disjoint layout.remainderSafe layout.quotientSafe
        layout.quotientRemainder.symm offset inside
    · change Outside _ (ProgramFrame144.frameBase reduced) 144
      rw [rRegs.frame]
      exact outside_of_disjoint layout.remainderSafe layout.stackSafe
        layout.remainderStack offset inside
  · apply stores_of_slot_memory state finish _ false divisor divisorStored
    intro offset inside
    apply memory
    · exact outside_of_disjoint layout.divisorSafe layout.quotientSafe
        layout.quotientDivisor.symm offset inside
    · exact outside_of_disjoint layout.divisorSafe layout.remainderSafe
        layout.divisorRemainder offset inside
    · exact outside_of_disjoint layout.divisorSafe layout.scratchSafe
        layout.divisorScratch offset inside
    · exact outside_of_disjoint layout.divisorSafe layout.stackSafe layout.divisorStack offset inside
  · simpa only [rBit] using qValue

/-- After the preceding remainder shift, the machine body's pair of values is
exactly the abstract restoring-division step. -/
theorem values_step (q r d shifted : Nat) (bit : Bool)
    (shiftedValue : shifted = 2 * r + bit.toNat) :
    (2 * q + quotientBit shifted d, reducedRemainder shifted d) =
      RestoringDivision.step d (q, r) bit := by
  subst shifted
  simp only [quotientBit, reducedRemainder, RestoringDivision.step]
  split <;> simp_all

theorem body_budget (qLength rLength dLength : Nat)
    (hq : qLength < 256) (hr : rLength < 256) (hd : dLength < 256) :
    12 * qLength + 53 * max rLength dLength + 155 ≤ 16730 := by
  omega

end HermiteSVP.RiscvCandidate.ProgramDivBody
