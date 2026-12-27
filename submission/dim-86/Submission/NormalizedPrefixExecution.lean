import Submission.NormalizedPrefix

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.NormalizedPrefix
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
open NormalizedEstimate

theorem advance_index (pc : Word) (start relative count : Nat)
    (atIndex : pc=BitVec.ofNat 64 (4096+4*(start+relative))) :
    pc+BitVec.ofNat 64 (4*count)=BitVec.ofNat 64 (4096+4*(start+(relative+count))) := by
  rw [atIndex]
  have eq : 4096+4*(start+relative)+4*count=4096+4*(start+(relative+count)) := by omega
  simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq

theorem prepared_pc (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) :
    (prepareState s).pc=BitVec.ofNat 64 (4096+4*(start+20)) :=
  (prepare_pc s).trans (advance_index s.pc start 13 7 pc)
theorem capped_pc (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) :
    (capState (prepareState s)).pc=BitVec.ofNat 64 (4096+4*(start+22)) :=
  (cap_pc _).trans (advance_index _ start 20 2 (prepared_pc s start pc))
theorem estimated_pc (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) :
    (estimated s).pc=BitVec.ofNat 64 (4096+4*(start+25)) :=
  (remainder_pc _).trans (advance_index _ start 22 3 (capped_pc s start pc))

theorem branched_pc_single (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) (one : single s=true) :
    (branched s).pc=BitVec.ofNat 64 (4096+4*(start+42)) := by
  have effect : (branched s).pc=(estimated s).pc+68 := by
    change (if (estimated s).getReg .x22==(estimated s).getReg .x2 then
      (estimated s).setPC ((estimated s).pc+68) else (estimated s).setPC ((estimated s).pc+4)).pc=_
    change ((estimated s).getReg .x22==(estimated s).getReg .x2)=true at one
    rw [if_pos one]
    rfl
  exact effect.trans (advance_index _ start 25 17 (estimated_pc s start pc))

theorem branched_pc_many (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) (many : ¬single s=true) :
    (branched s).pc=BitVec.ofNat 64 (4096+4*(start+26)) := by
  have effect : (branched s).pc=(estimated s).pc+4 := by
    change (if (estimated s).getReg .x22==(estimated s).getReg .x2 then
      (estimated s).setPC ((estimated s).pc+68) else (estimated s).setPC ((estimated s).pc+4)).pc=_
    change ¬((estimated s).getReg .x22==(estimated s).getReg .x2)=true at many
    rw [if_neg many]
    rfl
  exact effect.trans (advance_index _ start 25 1 (estimated_pc s start pc))

theorem first_corrected_pc (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) (many : ¬single s=true)
    (more : NormalizedCorrection.needsCorrection (branched s)=true) :
    (firstCorrection s).pc=BitVec.ofNat 64 (4096+4*(start+34)) := by
  have effect := NormalizedCorrection.state_pc (branched s) false
  change (firstCorrection s).pc=(if NormalizedCorrection.needsCorrection (branched s) then
    (branched s).pc+32 else (branched s).pc+signExtend13 (64 : BitVec 13)) at effect
  rw [if_pos more] at effect
  exact effect.trans (advance_index _ start 26 8 (branched_pc_many s start pc many))

theorem state_pc (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) :
    (state s).pc=BitVec.ofNat 64 (4096+4*(start+42)) := by
  unfold state
  split
  · rename_i one
    exact branched_pc_single s start pc one
  · rename_i many
    split
    · rename_i more
      have effect := NormalizedCorrection.state_pc (firstCorrection s) true
      change (secondCorrection s).pc=(if NormalizedCorrection.needsCorrection (firstCorrection s) then
        (firstCorrection s).pc+32 else (firstCorrection s).pc+signExtend13 (32 : BitVec 13)) at effect
      have uniform : (secondCorrection s).pc=(firstCorrection s).pc+32 := by
        simpa [signExtend13] using effect
      exact uniform.trans (advance_index _ start 34 8 (first_corrected_pc s start pc many more))
    · rename_i done
      have effect := NormalizedCorrection.state_pc (branched s) false
      change (firstCorrection s).pc=(if NormalizedCorrection.needsCorrection (branched s) then
        (branched s).pc+32 else (branched s).pc+signExtend13 (64 : BitVec 13)) at effect
      rw [if_neg done] at effect
      exact effect.trans (advance_index _ start 26 16 (branched_pc_many s start pc many))

theorem estimated_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe image regions prepareBlock s) :
    execute image (7+capSteps (prepareState s)+3+fuel) s regions=
      (execute image fuel (estimated s) regions).charge (10+capSteps (prepareState s)+4) := by
  have runPrepare (more : Nat) := prepare_at image start bounded codeAt s pc more regions safe
  have runCap (more : Nat) := cap_at image start bounded codeAt (prepareState s)
    (prepared_pc s start pc) more regions
  have runRemainder := remainder_at image start bounded codeAt (capState (prepareState s))
    (capped_pc s start pc) fuel regions
  rw [show 7+capSteps (prepareState s)+3+fuel=7+(capSteps (prepareState s)+(3+fuel)) by omega,
    runPrepare,runCap,runRemainder,charge_add,charge_add]
  congr 1

theorem prefix_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) (fuel : Nat)
    (regions : Option MemoryRegions) (prepareSafe : Safe image regions prepareBlock s)
    (firstSafe : ¬single s=true → ¬((branched s).getReg .x25).ult ((branched s).getReg .x26)=true →
      Safe image regions NormalizedCorrection.testBlock (NormalizedCorrection.firstState (branched s) 64))
    (secondSafe : ¬single s=true → NormalizedCorrection.needsCorrection (branched s)=true →
      ¬((firstCorrection s).getReg .x25).ult ((firstCorrection s).getReg .x26)=true →
      Safe image regions NormalizedCorrection.testBlock (NormalizedCorrection.firstState (firstCorrection s) 32)) :
    execute image (steps s+fuel) s regions=
      (execute image fuel (state s) regions).charge (cycles s) := by
  have runEstimate (more : Nat) := estimated_at image start bounded codeAt s pc more regions prepareSafe
  have found : fetch image (estimated s)=some (.base (.BEQ .x22 .x2 68)) :=
    fetch_of_code image _ (start+25) _ (by omega) (estimated_pc s start pc)
      (by rw [codeAt 25 (by decide)];rfl)
  have runBranch (more : Nat) : execute image (1+more) (estimated s) regions=
      (execute image more (branched s) regions).charge 1 := by
    rw [show 1+more=more+1 by omega]
    exact ordinary_step image _ more regions (.BEQ .x22 .x2 68) found
      (by cases regions <;> rfl) (by rfl)
  by_cases one : single s=true
  · simp only [steps,cycles,correctionSteps,correctionCycles,state,one,ite_true]
    rw [show 7+capSteps (prepareState s)+3+1+0+fuel=
        7+capSteps (prepareState s)+3+(1+fuel) by omega,
      runEstimate,runBranch,charge_add]
  · have runFirst (more : Nat) :
        execute image (NormalizedCorrection.steps (branched s)+more) (branched s) regions=
          (execute image more (firstCorrection s) regions).charge (NormalizedCorrection.cycles (branched s)) :=
      NormalizedCorrection.correction_at image start bounded codeAt
        (branched s) false (branched_pc_many s start pc one) more regions (firstSafe one)
    by_cases further : NormalizedCorrection.needsCorrection (branched s)=true
    · have runSecond :
          execute image (NormalizedCorrection.steps (firstCorrection s)+fuel) (firstCorrection s) regions=
            (execute image fuel (secondCorrection s) regions).charge (NormalizedCorrection.cycles (firstCorrection s)) :=
        NormalizedCorrection.correction_at image start bounded codeAt
          (firstCorrection s) true (first_corrected_pc s start pc one further) fuel regions (secondSafe one further)
      simp only [steps,cycles,correctionSteps,correctionCycles,state,one,further,
        Bool.false_eq_true,ite_false,ite_true]
      rw [show 7+capSteps (prepareState s)+3+1+
          (NormalizedCorrection.steps (branched s)+NormalizedCorrection.steps (firstCorrection s))+fuel=
          7+capSteps (prepareState s)+3+
            (1+(NormalizedCorrection.steps (branched s)+(NormalizedCorrection.steps (firstCorrection s)+fuel))) by omega,
        runEstimate,runBranch,runFirst]
      change (((execute image (NormalizedCorrection.steps (firstCorrection s)+fuel)
        (firstCorrection s) regions).charge (NormalizedCorrection.cycles (branched s))).charge 1).charge
        (10+capSteps (prepareState s)+4) = _
      rw [runSecond,charge_add,charge_add,charge_add]
      exact congrArg (fun cost => (execute image fuel (secondCorrection s) regions).charge cost)
        (by omega)
    · simp only [steps,cycles,correctionSteps,correctionCycles,state,one,further,
        Bool.false_eq_true,ite_false]
      rw [show 7+capSteps (prepareState s)+3+1+(NormalizedCorrection.steps (branched s)+0)+fuel=
        7+capSteps (prepareState s)+3+(1+(NormalizedCorrection.steps (branched s)+fuel)) by omega,
        runEstimate,runBranch,runFirst,charge_add,charge_add]
      exact congrArg (fun cost => (execute image fuel (firstCorrection s) regions).charge cost)
        (by omega)

end HermiteSVP.Lll.NormalizedPrefix

#print axioms HermiteSVP.Lll.NormalizedPrefix.state_pc
#print axioms HermiteSVP.Lll.NormalizedPrefix.estimated_at
#print axioms HermiteSVP.Lll.NormalizedPrefix.prefix_at
