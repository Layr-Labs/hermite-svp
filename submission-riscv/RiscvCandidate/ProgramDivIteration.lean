import RiscvCandidate.ProgramDivHead
import RiscvCandidate.ProgramDivBody

/-! A complete checked restoring-division iteration over the submitted image. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDivBody

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

structure LoopLayout (state : State) : Prop extends ProgramDivBody.Layout state where
  numeratorSafe : SlotSafe (state.getReg .x17)
  numeratorQuotient : SlotsDisjoint (state.getReg .x17) (state.getReg .x16)
  numeratorRemainder : SlotsDisjoint (state.getReg .x17) remainderAddress
  numeratorScratch : SlotsDisjoint (state.getReg .x17) scratchAddress
  numeratorStack : RegionsDisjoint (state.getReg .x17) 4096
    (ProgramFrame144.frameBase state) 144

def LoopPreserved (start finish : State) : Prop :=
  ∀ reg ∈ [Reg.x2, .x16, .x17, .x18, .x19], finish.getReg reg = start.getReg reg

theorem LoopPreserved.trans {first second third : State}
    (left : LoopPreserved first second) (right : LoopPreserved second third) :
    LoopPreserved first third := fun reg member => (right reg member).trans (left reg member)

theorem LoopPreserved.frame {start finish : State} (preserved : LoopPreserved start finish) :
    ProgramFrame144.frameBase finish = ProgramFrame144.frameBase start :=
  congrArg (fun value => value + signExtend12 (-144)) (preserved .x2 (by simp))

theorem LoopLayout.of_registers {start finish : State} (layout : LoopLayout start)
    (preserved : LoopPreserved start finish) : LoopLayout finish := by
  have q := preserved .x16 (by simp)
  have n := preserved .x17 (by simp)
  refine ⟨layout.toLayout.of_registers (preserved .x2 (by simp)) q
    (preserved .x18 (by simp)), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [n] using layout.numeratorSafe
  · simpa only [n, q] using layout.numeratorQuotient
  · simpa only [n] using layout.numeratorRemainder
  · simpa only [n] using layout.numeratorScratch
  · simpa only [n, preserved.frame] using layout.numeratorStack

structure IterationResult (start finish : State) (negative : Bool)
    (numerator quotient remainder divisor outputQ outputR : List Nat) (bit : Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * 868)
  quotientStored : Stores finish (start.getReg .x16) false outputQ
  remainderStored : Stores finish remainderAddress false outputR
  numeratorStored : Stores finish (start.getReg .x17) negative numerator
  divisorStored : Stores finish (start.getReg .x18) false divisor
  values : (limbValue outputQ, limbValue outputR) =
    RestoringDivision.step (limbValue divisor) (limbValue quotient, limbValue remainder)
      (Nat.testBit (limbValue numerator) bit)
  registers : LoopPreserved start finish
  counter : finish.getReg .x20 = BitVec.ofNat 64 bit
  memory : ∀ address, OutsideSlot address (start.getReg .x16) →
    OutsideSlot address remainderAddress → OutsideSlot address scratchAddress →
    OutsideStack start address → finish.getMem address = start.getMem address

theorem run_iteration (state : State) (negative : Bool)
    (numerator quotient remainder divisor : List Nat) (bit : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 868))
    (numeratorStored : Stores state (state.getReg .x17) negative numerator)
    (quotientStored : Stores state (state.getReg .x16) false quotient)
    (remainderStored : Stores state remainderAddress false remainder)
    (divisorStored : Stores state (state.getReg .x18) false divisor)
    (counter : state.getReg .x20 = BitVec.ofNat 64 (bit + 1))
    (inside : bit < 32 * numerator.length)
    (quotientRoom : quotient.length < 256)
    (remainderRoom : remainder.length < 256)
    (remainderSmall : limbValue remainder < limbValue divisor)
    (layout : LoopLayout state) :
    ∃ finish steps outputQ outputR, Runs Program.image state finish steps steps ∧
      steps ≤ 12 * remainder.length + 12 * quotient.length +
        (if (headDigits state remainder).length < divisor.length then 81
         else if limbValue (headDigits state remainder) < limbValue divisor then
           81 + 10 * divisor.length
         else 106 + 30 * divisor.length) ∧
      IterationResult state finish negative numerator quotient remainder divisor outputQ outputR bit := by
  have frameSafe := smallFrame_safe state layout.stackSafe
  have frameDisjoint := smallFrame_disjoint state remainderAddress layout.stackSafe layout.remainderStack
  have headRun := run_head state numerator remainder negative bit pc numeratorStored remainderStored
    counter inside remainderRoom layout.numeratorSafe layout.remainderSafe frameSafe frameDisjoint
  have running : state.getReg .x20 ≠ 0 := by
    rw [counter]
    intro equal
    have bound := numeratorStored.2.2.1
    have small : bit + 1 < 2 ^ 64 := by change numerator.length ≤ 256 at bound; omega
    have value := congrArg BitVec.toNat equal
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at value
    change bit + 1 = 0 at value
    omega
  have headRegs : LoopPreserved state (headEnd state remainder) := by
    intro reg member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;>
      exact headEnd_registers state remainder remainderRoom layout.remainderSafe frameSafe frameDisjoint
        _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have headMemory (address : Word) (outsideR : OutsideSlot address remainderAddress)
      (outsideFrame : OutsideStack state address) :
      (headEnd state remainder).getMem address = state.getMem address :=
    headEnd_memory state remainder remainderRoom address outsideR
      (outside_smallFrame state address outsideFrame)
  have keep (base : Word) (sign : Bool) (digits : List Nat)
      (stored : Stores state base sign digits) (safe : SlotSafe base)
      (separate : SlotsDisjoint base remainderAddress)
      (stack : RegionsDisjoint base 4096 (ProgramFrame144.frameBase state) 144) :
      Stores (headEnd state remainder) base sign digits := by
    apply stores_of_slot_memory state _ base sign digits stored
    intro offset offsetBound
    exact headMemory _ (outside_of_disjoint safe layout.remainderSafe separate offset offsetBound)
      (outside_of_disjoint safe layout.stackSafe stack offset offsetBound)
  have headQ : Stores (headEnd state remainder)
      ((headEnd state remainder).getReg .x16) false quotient := by
    rw [headRegs .x16 (by simp)]
    exact keep _ false quotient quotientStored layout.quotientSafe layout.quotientRemainder layout.quotientStack
  have headD : Stores (headEnd state remainder)
      ((headEnd state remainder).getReg .x18) false divisor := by
    rw [headRegs .x18 (by simp)]
    exact keep _ false divisor divisorStored layout.divisorSafe layout.divisorRemainder layout.divisorStack
  have shiftedSmall : limbValue (headDigits state remainder) < 2 * limbValue divisor := by
    rw [headDigits_value state numerator remainder negative bit numeratorStored remainderStored counter inside]
    have bitBound : (Nat.testBit (limbValue numerator) bit).toNat ≤ 1 := by cases Nat.testBit (limbValue numerator) bit <;> decide
    omega
  obtain ⟨finish, bodySteps, outputQ, outputR, bodyRun, bodyCost, finalPC, finalQ, finalR,
    finalD, qValue, rValue, qLength, rLength, bodyRegs, bodyMemory⟩ :=
    run_body (headEnd state remainder) quotient (headDigits state remainder) divisor
      (headEnd_pc state remainder pc running remainderRoom layout.remainderSafe frameSafe frameDisjoint)
      headQ (headEnd_stores state remainder remainderStored remainderRoom layout.remainderSafe
        frameSafe frameDisjoint) headD shiftedSmall quotientRoom
      (layout.toLayout.of_registers (headRegs .x2 (by simp)) (headRegs .x16 (by simp))
        (headRegs .x18 (by simp)))
  have memory (address : Word) (outsideQ : OutsideSlot address (state.getReg .x16))
      (outsideR : OutsideSlot address remainderAddress)
      (outsideS : OutsideSlot address scratchAddress) (outsideFrame : OutsideStack state address) :
      finish.getMem address = state.getMem address := by
    rw [bodyMemory address ?_ outsideR outsideS ?_, headMemory address outsideR outsideFrame]
    · rw [headRegs .x16 (by simp)]
      exact outsideQ
    · change Outside _ (ProgramFrame144.frameBase (headEnd state remainder)) 144
      rw [headRegs.frame]
      exact outsideFrame
  refine ⟨finish, headCycles state remainder + bodySteps, outputQ, outputR,
    headRun.thenDo bodyRun, ?_, finalPC, ?_, finalR, ?_, ?_, ?_, ?_, ?_, memory⟩
  · have headCost := headCycles_bound state remainder
    by_cases smaller : (headDigits state remainder).length < divisor.length
    · simp only [if_pos smaller] at bodyCost ⊢
      omega
    · by_cases less : limbValue (headDigits state remainder) < limbValue divisor <;>
        simp [smaller,less] at bodyCost ⊢ <;> omega
  · simpa only [headRegs .x16 (by simp)] using finalQ
  · apply stores_of_slot_memory state finish _ negative numerator numeratorStored
    intro offset offsetBound
    exact memory _
      (outside_of_disjoint layout.numeratorSafe layout.quotientSafe layout.numeratorQuotient offset offsetBound)
      (outside_of_disjoint layout.numeratorSafe layout.remainderSafe layout.numeratorRemainder offset offsetBound)
      (outside_of_disjoint layout.numeratorSafe layout.scratchSafe layout.numeratorScratch offset offsetBound)
      (outside_of_disjoint layout.numeratorSafe layout.stackSafe layout.numeratorStack offset offsetBound)
  · simpa only [headRegs .x18 (by simp)] using finalD
  · rw [qValue, rValue]
    exact values_step _ _ _ _ _ (headDigits_value state numerator remainder negative bit
      numeratorStored remainderStored counter inside)
  · intro reg member
    have bodyMember : reg ∈ [Reg.x2, .x16, .x17, .x18, .x19, .x20] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      tauto
    exact (bodyRegs reg bodyMember).trans (headRegs reg member)
  · rw [bodyRegs .x20 (by simp),
      headEnd_counter state remainder remainderRoom layout.remainderSafe frameSafe frameDisjoint,
      bitIndex_eq state bit counter]

end HermiteSVP.RiscvCandidate.ProgramDiv
