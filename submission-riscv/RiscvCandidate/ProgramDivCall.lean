import RiscvCandidate.ProgramDivCallPrefix
import RiscvCandidate.ProgramDivFinish

/-! Complete callable refinement for the submitted signed floor-division
routine, including every instruction from its prologue through its return. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDivBody

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

structure CallResult (start finish : State) (negative : Bool)
    (numerator divisor : List Nat) : Prop where
  output : ∃ outSign digits, Stores finish (start.getReg .x10) outSign digits ∧
    signedLimbValue outSign digits =
      signedLimbValue negative numerator / (limbValue divisor : Int)
  numeratorStored : Stores finish (start.getReg .x11) negative numerator
  divisorStored : Stores finish (start.getReg .x12) false divisor
  oneStored : Stores finish oneAddress false [1]
  pc : finish.pc = start.getReg .x1 &&& ~~~(1 : Word)
  sp : finish.getReg .x2 = start.getReg .x2
  saved : ∀ i : Fin 17,
    finish.getReg (ProgramFrame144.savedReg i.val) = start.getReg (ProgramFrame144.savedReg i.val)
  memory : ∀ address, OutsideSlot address (start.getReg .x10) →
    OutsideSlot address remainderAddress → OutsideSlot address scratchAddress →
    OutsideCallStack start address → finish.getMem address = start.getMem address

def divisionCallBudgetWithQuotient (numeratorBits divisorBits quotientBits : Nat) : Nat :=
  selectedLoopBudget numeratorBits divisorBits quotientBits + 43 * (quotientBits / 32 + 1) + 194 + 6 * (divisorBits / 32 + 1)

def divisionCallBudget (numeratorBits divisorBits : Nat) : Nat :=
  divisionCallBudgetWithQuotient numeratorBits divisorBits numeratorBits

theorem run_callable (state : State) (negative : Bool) (numerator divisor : List Nat)
    (numeratorBits divisorBits quotientBits : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 836))
    (numeratorStored : Stores state (state.getReg .x11) negative numerator)
    (divisorStored : Stores state (state.getReg .x12) false divisor)
    (oneStored : Stores state oneAddress false [1])
    (numeratorBound : limbValue numerator ≤ 2 ^ numeratorBits)
    (divisorBound : limbValue divisor ≤ 2 ^ divisorBits)
    (quotientBound : limbValue numerator / limbValue divisor ≤ 2 ^ quotientBits)
    (numRoom : numeratorBits ≤ 5506) (denRoom : divisorBits ≤ 5506) (positive : 0 < limbValue divisor)
    (layout : CallLayout state) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ divisionCallBudgetWithQuotient numeratorBits divisorBits quotientBits ∧ CallResult state finish negative numerator divisor := by
  obtain ⟨ready, prefixSteps, prefixCycles, quotient, remainder, prefixRun, prefixCost, result⟩ :=
    run_prefix state negative numerator divisor numeratorBits divisorBits quotientBits pc numeratorStored divisorStored oneStored
      numeratorBound divisorBound quotientBound numRoom denRoom positive layout
  have frame := nestedFrame_of_sp state ready result.sp
  have quotientLength : quotient.length ≤ quotientBits / 32 + 1 := by
    apply LimbCapacity.length_le_of_le_pow quotient _ result.quotientStored.2.2.2.2.2.1
    rwa [result.quotientValue]
  have quotientRoom : quotient.length < 256 := by
    apply LimbCapacity.length_lt_256 quotient result.quotientStored.2.2.2.2.2.1
    rw [result.quotientValue]
    exact (Nat.div_le_self _ _).trans
      (numeratorBound.trans (Nat.pow_le_pow_right (by decide) numRoom))
  have readyQ : Stores ready (ready.getReg .x16) false quotient := by
    rw [result.q]
    exact result.quotientStored
  obtain ⟨beforeReturn, footerSteps, outSign, digits, footerRun, footerCost, footerPC,
    footerStored, footerValue, footerRegs, footerMemory⟩ :=
    ProgramDivFinish.run_footer ready negative quotient remainder result.pc result.sign
      readyQ result.remainderStored result.oneStored quotientRoom
      (by rw [result.q]; exact layout.safe .quotient)
      (layout.safe .scratch) (layout.safe .one)
      (by rw [result.q]; exact layout.separate .quotient .scratch trivial (by decide))
      (layout.separate .scratch .one trivial (by decide)).symm
      (by rw [frame]; exact layout.innerSafe state)
      (by rw [result.q, frame]; exact layout.innerSeparate state .quotient)
      (by rw [frame]; exact layout.innerSeparate state .scratch)
      (by rw [frame]; exact layout.innerSeparate state .one)
  have intact : ProgramFrame144.Intact state beforeReturn := by
    refine ⟨footerRegs.sp.trans result.sp, ?_⟩
    intro i
    rw [footerMemory _ ?_ ?_ ?_]
    · exact result.intact.saved i
    · rw [result.q]
      exact layout.savedOutsideSlot state .quotient i
    · exact layout.savedOutsideSlot state .scratch i
    · change Outside _ (ProgramFrame144.frameBase ready) 144
      rw [frame]
      exact layout.savedOutsideInner state i
  have returnRun := ProgramFrame144.run_return beforeReturn 911 (Or.inr (Or.inr rfl))
    footerPC (by rw [intact.sp]; exact layout.outerSafe state)
  have memory (address : Word) (outsideQ : OutsideSlot address (state.getReg .x10))
      (outsideR : OutsideSlot address remainderAddress)
      (outsideS : OutsideSlot address scratchAddress) (outsideFrame : OutsideCallStack state address) :
      (ProgramFrame144.returnEnd beforeReturn).getMem address = state.getMem address := by
    rw [ProgramAddSub.returnEnd_getMem, footerMemory address ?_ outsideS ?_,
      result.memory address outsideQ outsideR outsideS outsideFrame]
    · rw [result.q]
      exact outsideQ
    · change Outside address (ProgramFrame144.frameBase ready) 144
      rw [frame]
      exact fun offset inside => outsideFrame offset (by omega)
  have footerLength : max quotient.length 1 ≤ quotientBits / 32 + 1 :=
    max_le quotientLength (by omega)
  have exactDivision :
      signedLimbValue outSign digits =
        signedLimbValue negative numerator / (limbValue divisor : Int) := by
    rw [footerValue]
    apply RestoringDivision.signedQuotient_correct negative (limbValue numerator)
      (limbValue divisor) (limbValue quotient) (limbValue remainder) positive
    · rw [result.quotientValue, result.remainderValue]
      exact Nat.div_add_mod _ _
    · rw [result.remainderValue]
      exact Nat.mod_lt _ positive
  refine ⟨ProgramFrame144.returnEnd beforeReturn, prefixSteps + footerSteps + 19,prefixCycles+footerSteps+19,
    (prefixRun.thenDo footerRun).thenDo returnRun, by unfold divisionCallBudgetWithQuotient; omega, ?_⟩
  refine ⟨⟨outSign, digits, ?_, exactDivision⟩, ?_, ?_, ?_,
    ProgramFrame144.intact_return_pc state beforeReturn intact,
    ProgramFrame144.intact_return_sp state beforeReturn intact,
    ProgramFrame144.intact_return_saved state beforeReturn intact, memory⟩
  · rw [← result.q]
    exact ProgramAddSubFrame.stores_mem_eq beforeReturn (ProgramFrame144.returnEnd beforeReturn)
      _ outSign digits footerStored (ProgramAddSub.returnEnd_getMem beforeReturn)
  · exact layout.sourceStored state _ .numerator (by simp [CallSlot.written])
      negative numerator numeratorStored memory
  · exact layout.sourceStored state _ .divisor (by simp [CallSlot.written])
      false divisor divisorStored memory
  · exact layout.sourceStored state _ .one (by simp [CallSlot.written])
      false [1] oneStored memory

end HermiteSVP.RiscvCandidate.ProgramDiv
