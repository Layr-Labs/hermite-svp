import RiscvCandidate.ProgramEstimateSelect

namespace HermiteSVP.RiscvCandidate.QuotientEstimate

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDiv (remainderAddress LoopLayout LoopPreserved)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

theorem run_completeEstimate {s : State} {negative : Bool} {numerator divisor : List Nat} {guess : Nat}
    (entered : EstimateInputs s numerator divisor guess)
    (num : Stores s (s.getReg .x17) negative numerator)
    (den : Stores s (s.getReg .x18) false divisor)
    (destination : s.getReg .x10=remainderAddress)
    (positiveLength : 0<divisor.length) (width : divisor.length<256) (positive : 0<limbValue divisor)
    (layout : LoopLayout s) (normalize : EstimateNormalizer) :
    ∃ finish steps cycles q r, Runs Program.image s finish steps cycles ∧ cycles≤38*divisor.length+48 ∧
      ProgramDiv.LoopResult s finish negative numerator divisor q r := by
  have fused : FusedLayout (s.getReg .x17) (s.getReg .x18) (s.getReg .x10) := by
    rw [destination]
    exact ⟨layout.numeratorSafe,layout.divisorSafe,layout.remainderSafe,
      layout.numeratorRemainder,layout.divisorRemainder⟩
  obtain ⟨raw,rawSteps,rawCycles,rawDigits,rawRun,rawCost,body⟩ :=
    run_estimateBody s negative numerator divisor guess entered num den positiveLength width positive fused
  have qp := body.stable .x16 (by decide)
  have rp := (body.stable .x10 (by decide)).trans destination
  obtain ⟨finish,footerSteps,q,r,footerRun,footerCost,footer⟩ :=
    run_finishEstimate body (entered.around.1.trans_lt entered.factorFits) width
      (by rw [qp]; exact layout.quotientSafe) (by rw [rp]; exact layout.remainderSafe)
      (by rw [qp,rp]; exact layout.quotientRemainder) normalize
  have memory (address : Word) (qOut : OutsideSlot address (s.getReg .x16))
      (rOut : OutsideSlot address remainderAddress) : finish.getMem address=s.getMem address := by
    rw [footer.memory address (by rwa [qp]) (by rwa [rp]),body.memory address (by rwa [destination])]
  refine ⟨finish,_,_,q,r,rawRun.thenDo footerRun,by omega,footer.pc,?_,?_,?_,?_,
    footer.quotientValue,footer.remainderValue,?_,footer.counter,fun addr qOut rOut _ _ => memory addr qOut rOut⟩
  · simpa only [qp] using footer.quotientStored
  · simpa only [rp] using footer.remainderStored
  · apply stores_of_slot_memory s finish _ _ _ num
    intro offset inside
    exact memory _ (outside_of_disjoint layout.numeratorSafe layout.quotientSafe layout.numeratorQuotient offset inside)
      (outside_of_disjoint layout.numeratorSafe layout.remainderSafe layout.numeratorRemainder offset inside)
  · apply stores_of_slot_memory s finish _ _ _ den
    intro offset inside
    exact memory _ (outside_of_disjoint layout.divisorSafe layout.quotientSafe layout.quotientDivisor.symm offset inside)
      (outside_of_disjoint layout.divisorSafe layout.remainderSafe layout.divisorRemainder offset inside)
  · intro reg member
    have one : reg∈[Reg.x2,.x10,.x16,.x17,.x18,.x19] := by fin_cases member <;> decide
    have two : reg∈[Reg.x2,.x10,.x16,.x17,.x18,.x19,.x20] := by fin_cases member <;> decide
    exact (footer.stable reg one).trans (body.stable reg two)

end HermiteSVP.RiscvCandidate.QuotientEstimate
