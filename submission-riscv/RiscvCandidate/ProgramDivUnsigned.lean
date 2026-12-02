import RiscvCandidate.ProgramDivSeededScan
import RiscvCandidate.ProgramDivPacked
import RiscvCandidate.ProgramDivSelector
import RiscvCandidate.ProgramDivDispatchBudget

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDivBody

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Run the selected unsigned divider and rejoin at the common signed footer. -/
theorem run_unsigned (entry : State) (negative : Bool) (numerator divisor : List Nat)
    (numeratorBits divisorBits quotientBits : Nat)
    (pc : entry.pc = BitVec.ofNat 64 (4096+4*1001))
    (returnPc : entry.getReg .x1 = BitVec.ofNat 64 (4096+4*868))
    (destination : entry.getReg .x10 = remainderAddress)
    (counter : entry.getReg .x20 = BitVec.ofNat 64 (32*numerator.length))
    (ns : Stores entry (entry.getReg .x17) negative numerator)
    (ds : Stores entry (entry.getReg .x18) false divisor)
    (qs : Stores entry (entry.getReg .x16) false [])
    (numBound : limbValue numerator ≤ 2 ^ numeratorBits)
    (denBound : limbValue divisor ≤ 2 ^ divisorBits)
    (quoBound : limbValue numerator / limbValue divisor ≤ 2 ^ quotientBits)
    (numRoom : numeratorBits≤5506) (denRoom : divisorBits≤5506)
    (positive : 0 < limbValue divisor) (layout : LoopLayout entry) :
    ∃ finish steps cycles outputQ outputR, Runs Program.image entry finish steps cycles ∧
      cycles ≤ selectedLoopBudget numeratorBits divisorBits quotientBits + 14 + 6*(divisorBits/32+1) ∧
      LoopResult entry finish negative numerator divisor outputQ outputR := by
  obtain ⟨ready, prefixSteps, prefixRun, prefixCost, selector⟩ :=
    PackedDivision.run_selector entry numerator.length divisor.length pc counter ds.2.1
      ns.2.2.1 ds.2.2.1 layout.divisorSafe
  have kept : LoopPreserved entry ready := by
    intro reg member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl <;> exact selector.preserved _ (by decide) (by decide) (by decide)
  have readyLayout := layout.of_registers kept
  have ns' : Stores ready (ready.getReg .x17) negative numerator := by
    rw [kept .x17 (by simp)]
    exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ ns selector.memory
  have ds' : Stores ready (ready.getReg .x18) false divisor := by
    rw [kept .x18 (by simp)]
    exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ ds selector.memory
  have qs' : Stores ready (ready.getReg .x16) false [] := by
    rw [kept .x16 (by simp)]
    exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ qs selector.memory
  have readyCounter := (selector.preserved .x20 (by decide) (by decide) (by decide)).trans counter
  have readyReturn := (selector.preserved .x1 (by decide) (by decide) (by decide)).trans returnPc
  have readyDest := (selector.preserved .x10 (by decide) (by decide) (by decide)).trans destination
  have lenDen := LimbCapacity.length_le_of_le_pow divisor divisorBits ds.2.2.2.2.2.1 denBound
  have denPositive : 0 < divisor.length := by
    apply List.length_pos_of_ne_nil
    intro empty
    simp [empty,limbValue] at positive
  have selected := selected_le_loop (numeratorBits:=numeratorBits) (quotientBits:=quotientBits) lenDen denPositive
  have keepResult {finish : State} {outQ outR : List Nat}
      (result : LoopResult ready finish negative numerator divisor outQ outR) :
      LoopResult entry finish negative numerator divisor outQ outR := by
    refine ⟨result.pc,?_,result.remainderStored,?_,?_,result.quotientValue,result.remainderValue,
      kept.trans result.registers,result.counter,?_⟩
    · simpa only [kept .x16 (by simp)] using result.quotientStored
    · simpa only [kept .x17 (by simp)] using result.numeratorStored
    · simpa only [kept .x18 (by simp)] using result.divisorStored
    · intro address q r scratch frame
      have qReady : OutsideSlot address (ready.getReg .x16) := by
        simpa only [kept .x16 (by simp)] using q
      have frameReady : OutsideStack ready address := by
        change Outside address (ProgramFrame144.frameBase ready) 144
        simpa only [kept.frame] using frame
      exact (result.memory address qReady r scratch frameReady).trans (selector.memory address)
  by_cases short : divisor.length≤2 ∧ numerator.length≤2
  · obtain ⟨finish, steps, cycles, outQ, outR, run, cost, result⟩ :=
      PackedDivision.run_packed ready negative numerator divisor (by simpa only [if_pos short] using selector.pc)
        readyCounter selector.denLengthReg selector.denLimit (selector.numLimit short) readyDest
        ns' ds' positive short.2 short.1 readyLayout
    have packedCost := selected_packed numeratorBits quotientBits divisor.length short.1
    rw [if_pos short.1] at prefixCost
    refine ⟨finish,prefixSteps+steps,prefixSteps+cycles,outQ,outR,prefixRun.thenDo run,?_,keepResult result⟩
    unfold selectedLoopBudget
    omega
  · obtain ⟨finish, steps, outQ, outR, run, cost, result⟩ :=
      run_seededScan ready negative numerator divisor numeratorBits divisorBits quotientBits
        (by simpa only [if_neg short] using selector.pc) readyReturn readyDest readyCounter ns' ds' qs'
        numBound denBound quoBound numRoom denRoom positive readyLayout
    have maxN : numerator.length ≤ phaseNumeratorCap numeratorBits quotientBits divisor.length :=
      le_min (LimbCapacity.length_le_of_le_pow numerator _ ns.2.2.2.2.2.1 numBound)
        (numerator_length_from_quotient numerator divisor _ ns.2.2.2.2.2.1 ds.2.2.2.1 positive quoBound)
    have binaryCost := selected_fallback maxN (by omega : 2<divisor.length ∨ 2<numerator.length)
    change prefixSteps ≤ fallbackDispatchBudget divisor.length at prefixCost
    refine ⟨finish,prefixSteps+steps,prefixSteps+steps,outQ,outR,prefixRun.thenDo run,?_,keepResult result⟩
    unfold selectedLoopBudget
    omega

end HermiteSVP.RiscvCandidate.ProgramDiv
