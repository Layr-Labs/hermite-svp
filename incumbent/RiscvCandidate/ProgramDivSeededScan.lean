import RiscvCandidate.ProgramDivSeed
import RiscvCandidate.ProgramDivLoop

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDivBody

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Common unsigned continuation for argument widths that use binary division. -/
theorem run_seededScan (entry : State) (negative : Bool) (numerator divisor : List Nat)
    (numeratorBits divisorBits quotientBits : Nat)
    (pc : entry.pc = BitVec.ofNat 64 (4096 + 4 * 930))
    (returnPc : entry.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 868))
    (destination : entry.getReg .x10 = remainderAddress)
    (counter : entry.getReg .x20 = BitVec.ofNat 64 (32*numerator.length))
    (numStored : Stores entry (entry.getReg .x17) negative numerator)
    (denStored : Stores entry (entry.getReg .x18) false divisor)
    (quotientZero : Stores entry (entry.getReg .x16) false [])
    (numeratorBound : limbValue numerator ≤ 2 ^ numeratorBits)
    (divisorBound : limbValue divisor ≤ 2 ^ divisorBits)
    (quotientBound : limbValue numerator / limbValue divisor ≤ 2 ^ quotientBits)
    (numRoom : numeratorBits ≤ 5506) (denRoom : divisorBits ≤ 5506) (positive : 0 < limbValue divisor)
    (layout : LoopLayout entry) :
    ∃ finish steps outputQ outputR, Runs Program.image entry finish steps steps ∧
      steps ≤ phaseBudget numerator.length divisor.length numeratorBits quotientBits
          (widthCutoff numerator.length divisor.length) + 3*(quotientBits/32+1) + 14+6*(divisorBits/32+1) ∧
      LoopResult entry finish negative numerator divisor outputQ outputR := by
  have divisorHasLimb : 0 < divisor.length := by
    apply List.length_pos_of_ne_nil
    intro empty
    simp [empty, limbValue] at positive
  obtain ⟨seeded, seedSteps, seedRun, seedCost, seed⟩ :=
    ProgramDivSeed.run_seed entry numerator divisor negative pc returnPc counter numStored denStored
      divisorHasLimb layout.numeratorSafe layout.divisorSafe
      (by rw [destination]; exact layout.remainderSafe)
      (by rw [destination]; exact layout.numeratorRemainder)
      (by rw [destination]; exact layout.divisorRemainder)
  have seedRegs : LoopPreserved entry seeded := by
    intro reg member
    apply seed.stable
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto
  have seedMemory (address : Word) (outside : OutsideSlot address remainderAddress) :
      seeded.getMem address = entry.getMem address :=
    seed.memory address (by rwa [destination])
  have kept (base : Word) (sign : Bool) (digits : List Nat)
      (stored : Stores entry base sign digits) (safe : SlotSafe base)
      (apart : SlotsDisjoint base remainderAddress) : Stores seeded base sign digits := by
    apply stores_of_slot_memory entry seeded _ sign digits stored
    intro offset inside
    exact seedMemory _ (outside_of_disjoint safe layout.remainderSafe apart offset inside)
  have seedN : Stores seeded (seeded.getReg .x17) negative numerator := by
    rw [seedRegs .x17 (by simp)]
    exact kept _ _ _ numStored layout.numeratorSafe layout.numeratorRemainder
  have seedD : Stores seeded (seeded.getReg .x18) false divisor := by
    rw [seedRegs .x18 (by simp)]
    exact kept _ _ _ denStored layout.divisorSafe layout.divisorRemainder
  have seedQ : Stores seeded (seeded.getReg .x16) false [] := by
    rw [seedRegs .x16 (by simp)]
    exact kept _ _ _ quotientZero layout.quotientSafe layout.quotientRemainder
  have seedR : Stores seeded remainderAddress false (seedDigits numerator divisor) := by
    simpa only [destination] using seed.stored
  obtain ⟨looped, loopSteps, outputQ, outputR, loopRun, loopCost, result⟩ :=
    run_divisionLoop seeded negative numerator divisor numeratorBits divisorBits quotientBits seed.pc seedN seedQ
      seedR seedD seed.counter numeratorBound divisorBound quotientBound numRoom denRoom positive
      (layout.of_registers seedRegs)
  have seedCap : seedCount numerator divisor ≤ divisorBits/32+1 := by
    have len := LimbCapacity.length_le_of_le_pow divisor divisorBits denStored.2.2.2.2.2.1 divisorBound
    exact (min_le_right _ _).trans ((Nat.sub_le _ _).trans len)
  refine ⟨looped,seedSteps+loopSteps,outputQ,outputR,seedRun.thenDo loopRun,by omega,?_⟩
  refine ⟨result.pc,?_,result.remainderStored,?_,?_,result.quotientValue,result.remainderValue,
    seedRegs.trans result.registers,result.counter,?_⟩
  · simpa only [seedRegs .x16 (by simp)] using result.quotientStored
  · simpa only [seedRegs .x17 (by simp)] using result.numeratorStored
  · simpa only [seedRegs .x18 (by simp)] using result.divisorStored
  · intro address q r scratch stack
    rw [result.memory address ?_ r scratch ?_,seedMemory address r]
    · simpa only [seedRegs .x16 (by simp)] using q
    · change Outside _ (ProgramFrame144.frameBase seeded) 144
      rw [seedRegs.frame]
      exact stack

end HermiteSVP.RiscvCandidate.ProgramDiv
