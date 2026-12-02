import RiscvCandidate.ProgramDivSeededScan
import RiscvCandidate.ProgramDivPacked
import RiscvCandidate.ProgramDivOneLimb
import RiscvCandidate.ProgramDivSelector
import RiscvCandidate.ProgramDivDispatchBudget
import RiscvCandidate.ProgramEstimateComplete

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDivBody QuotientEstimate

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
  have keepResult {before finish : State} {outQ outR : List Nat}
      (stable : LoopPreserved entry before)
      (mem : ∀ address, before.getMem address = entry.getMem address)
      (result : LoopResult before finish negative numerator divisor outQ outR) :
      LoopResult entry finish negative numerator divisor outQ outR := by
    refine ⟨result.pc,?_,result.remainderStored,?_,?_,result.quotientValue,result.remainderValue,
      stable.trans result.registers,result.counter,?_⟩
    · simpa only [stable .x16 (by simp)] using result.quotientStored
    · simpa only [stable .x17 (by simp)] using result.numeratorStored
    · simpa only [stable .x18 (by simp)] using result.divisorStored
    · intro address q r scratch frame
      have qReady : OutsideSlot address (before.getReg .x16) := by
        simpa only [stable .x16 (by simp)] using q
      have frameReady : OutsideStack before address := by
        change Outside address (ProgramFrame144.frameBase before) 144
        simpa only [stable.frame] using frame
      exact (result.memory address qReady r scratch frameReady).trans (mem address)
  by_cases short : divisor.length≤2 ∧ numerator.length≤2
  · obtain ⟨finish, steps, cycles, outQ, outR, run, cost, result⟩ :=
      PackedDivision.run_packed ready negative numerator divisor (by simpa only [Nat.not_lt.mpr short.1,Nat.not_lt.mpr short.2,if_false] using selector.pc)
        readyCounter selector.denLengthReg selector.denLimit (selector.numLimit short) readyDest
        ns' ds' positive short.2 short.1 readyLayout
    have packedCost := selected_packed numeratorBits quotientBits divisor.length short.1
    simp only [Nat.not_lt.mpr short.1,Nat.not_lt.mpr short.2,if_false] at prefixCost
    refine ⟨finish,prefixSteps+steps,prefixSteps+cycles,outQ,outR,prefixRun.thenDo run,?_,keepResult kept selector.memory result⟩
    unfold selectedLoopBudget
    omega
  · have maxN : numerator.length ≤ phaseNumeratorCap numeratorBits quotientBits divisor.length :=
      le_min (LimbCapacity.length_le_of_le_pow numerator _ ns.2.2.2.2.2.1 numBound)
        (numerator_length_from_quotient numerator divisor _ ns.2.2.2.2.2.1 ds.2.2.2.1 positive quoBound)
    have wide : 2<divisor.length ∨ 2<numerator.length := by omega
    by_cases single : divisor.length=1
    · have wideN : 2<numerator.length := by omega
      obtain ⟨digit,singleton⟩ : ∃ digit, divisor=[digit] := by
        cases divisor with
        | nil => simp at single
        | cons digit rest =>
          cases rest with
          | nil => exact ⟨digit,rfl⟩
          | cons _ _ => simp at single
      subst divisor
      have singleD : ¬2<([digit] : List Nat).length := by simp
      have readyPC : ready.pc = BitVec.ofNat 64 (4096+4*1044) := by
        simpa only [singleD,wideN,if_false,if_true] using selector.pc
      have digitPositive : 0<digit := by simpa [limbValue] using positive
      obtain ⟨finish,steps,cycles,outQ,outR,run,cost,result⟩ :=
        OneLimbDivision.run_one_limb ready negative numerator digit readyPC selector.denLengthReg
          readyCounter readyDest ns' ds' qs' digitPositive wideN readyLayout
      have longCost := selected_long maxN wideN
      change selectedWidthBudget numeratorBits quotientBits 1 ≤ _ at selected
      simp only [singleD,wideN,if_false,if_true] at prefixCost
      refine ⟨finish,prefixSteps+steps,prefixSteps+cycles,outQ,outR,prefixRun.thenDo run,?_,
        keepResult kept selector.memory result⟩
      unfold selectedLoopBudget longSingleLimbBudget at *
      omega
    · have branch : ∃ binary steps, Runs Program.image ready binary steps steps ∧
          binary.pc = BitVec.ofNat 64 (4096+4*1068) ∧
          (∀ reg, reg≠.x6 → binary.getReg reg = ready.getReg reg) ∧
          (∀ address, binary.getMem address = ready.getMem address) ∧
          prefixSteps+steps ≤ fallbackDispatchBudget divisor.length := by
        by_cases wideD : 2<divisor.length
        · have atSeed : ready.pc = BitVec.ofNat 64 (4096+4*1068) := by
            simpa only [if_pos wideD] using selector.pc
          refine ⟨ready,0,Runs.zero _ _,atSeed,fun _ _ => rfl,fun _ => rfl,?_⟩
          simp only [if_pos wideD] at prefixCost
          simpa [fallbackDispatchBudget,Nat.not_le.mpr wideD] using prefixCost
        · have wideN : 2<numerator.length := by omega
          have atCheck : ready.pc = BitVec.ofNat 64 (4096+4*1044) := by
            simpa only [if_neg wideD,if_pos wideN] using selector.pc
          have denNotOne : ready.getReg .x5 ≠ 1#64 := by
            rw [selector.denLengthReg]
            intro equal
            have h := congrArg BitVec.toNat equal
            have len : divisor.length ≤ 256 := ds.2.2.1
            rw [ProgramDivSeed.wordNat (by omega : divisor.length < 2^64)] at h
            exact single h
          obtain ⟨binary,run,atSeed,reg,mem⟩ := PackedDivision.run_rejectSingleLimb ready atCheck denNotOne
          refine ⟨binary,2,run,atSeed,reg,mem,?_⟩
          simp only [if_neg wideD,if_pos wideN] at prefixCost
          simp only [fallbackDispatchBudget,if_pos (Nat.not_lt.mp wideD)]
          omega
      obtain ⟨binary,branchSteps,branchRun,binaryPC,branchReg,branchMem,branchCost⟩ := branch
      have binaryKept : LoopPreserved ready binary := by
        intro reg member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl|rfl|rfl|rfl <;> exact branchReg _ (by decide)
      have num : Stores binary (binary.getReg .x17) negative numerator := by
        rw [binaryKept .x17 (by simp)]
        exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ ns' branchMem
      have den : Stores binary (binary.getReg .x18) false divisor := by
        rw [binaryKept .x18 (by simp)]
        exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ ds' branchMem
      have quo : Stores binary (binary.getReg .x16) false [] := by
        rw [binaryKept .x16 (by simp)]
        exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ qs' branchMem
      have atLeastTwo : 2≤divisor.length := by omega
      have count := (branchReg .x5 (by decide)).trans selector.denLengthReg
      have binaryCounter := (branchReg .x20 (by decide)).trans readyCounter
      have binaryDest := (branchReg .x10 (by decide)).trans readyDest
      have binaryReturn := (branchReg .x1 (by decide)).trans readyReturn
      have binaryLayout := readyLayout.of_registers binaryKept
      obtain ⟨estimate,eSteps,eCycles,eRun,eCost,eRegisters,eMemory,outcome⟩ :=
        run_selectEstimate binary negative numerator divisor binaryPC binaryCounter count
          num den atLeastTwo positive binaryLayout.numeratorSafe binaryLayout.divisorSafe
      have localKept : LoopPreserved binary estimate := by
        intro reg member
        exact eRegisters reg (by fin_cases member <;> decide)
      have estimateLayout := binaryLayout.of_registers localKept
      have numEstimate : Stores estimate (estimate.getReg .x17) negative numerator := by
        rw [localKept .x17 (by simp)]
        exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ num eMemory
      have denEstimate : Stores estimate (estimate.getReg .x18) false divisor := by
        rw [localKept .x18 (by simp)]
        exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ den eMemory
      have estimateDest := (eRegisters .x10 (by decide)).trans binaryDest
      have stable := (kept.trans binaryKept).trans localKept
      have prefixMemory (address : Word) : estimate.getMem address=entry.getMem address :=
        (eMemory address).trans ((branchMem address).trans (selector.memory address))
      have selectedRun := (prefixRun.thenDo branchRun).thenDo eRun
      rcases outcome with ⟨guess,entered⟩ | ⟨seedPC,shortFallback⟩
      · have denSpace : divisor.length<256 := by omega
        obtain ⟨finish,steps,cycles,outQ,outR,run,cost,result⟩ :=
          run_completeEstimate entered numEstimate denEstimate estimateDest denPositive denSpace positive estimateLayout
            (fun state digits pc raw safe => ProgramNormalize.run_normalize state false digits pc raw safe)
        have normalizedCost := selected_normalized maxN wide single
        have branchBound : fallbackDispatchBudget divisor.length≤7 := by
          unfold fallbackDispatchBudget
          split <;> omega
        unfold normalizedEstimateBudget at normalizedCost
        refine ⟨finish,_,_,outQ,outR,selectedRun.thenDo run,?_,keepResult stable prefixMemory result⟩
        unfold selectedLoopBudget
        omega
      · have quoEstimate : Stores estimate (estimate.getReg .x16) false [] := by
          rw [localKept .x16 (by simp)]
          exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ quo eMemory
        obtain ⟨finish,steps,outQ,outR,run,cost,result⟩ :=
          run_seededScan estimate negative numerator divisor numeratorBits divisorBits quotientBits seedPC
            ((eRegisters .x1 (by decide)).trans binaryReturn) estimateDest
            ((eRegisters .x20 (by decide)).trans binaryCounter) numEstimate denEstimate quoEstimate
            numBound denBound quoBound numRoom denRoom positive estimateLayout
        have binaryCost := selected_fallback maxN wide single (fun small =>
          shortFallback (quoBound.trans (Nat.pow_le_pow_right (by decide) small)))
        refine ⟨finish,_,_,outQ,outR,selectedRun.thenDo run,?_,keepResult stable prefixMemory result⟩
        unfold selectedLoopBudget
        omega

end HermiteSVP.RiscvCandidate.ProgramDiv
