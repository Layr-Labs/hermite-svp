import Submission.NormalizedQuotient

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.NormalizedQuotient
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic

structure Access (image : Image) (regions : Option MemoryRegions) (s : State) (m : Nat) : Prop where
  prepare : StraightExecution.Safe image regions NormalizedEstimate.prepareBlock s
  first : ¬NormalizedPrefix.single s=true →
    ¬((NormalizedPrefix.branched s).getReg .x25).ult ((NormalizedPrefix.branched s).getReg .x26)=true →
    StraightExecution.Safe image regions NormalizedCorrection.testBlock
      (NormalizedCorrection.firstState (NormalizedPrefix.branched s) 64)
  second : ¬NormalizedPrefix.single s=true →
    NormalizedCorrection.needsCorrection (NormalizedPrefix.branched s)=true →
    ¬((NormalizedPrefix.firstCorrection s).getReg .x25).ult ((NormalizedPrefix.firstCorrection s).getReg .x26)=true →
    StraightExecution.Safe image regions NormalizedCorrection.testBlock
      (NormalizedCorrection.firstState (NormalizedPrefix.firstCorrection s) 32)
  digits : Digit32Loop.Access image regions (s.getReg .x19) (s.getReg .x24) m
  setup : StraightExecution.Safe image regions NormalizedRound.setupBlock (NormalizedPrefix.state s)
  top : StraightExecution.Safe image regions NormalizedRound.topBlock (NormalizedRound.multiplied (NormalizedPrefix.state s) m)
  negative : NormalizedRound.needsAddBack (NormalizedPrefix.state s) m=true →
    StraightExecution.Safe image regions NormalizedRound.negativeBlock
      (NormalizedRound.topBranch (NormalizedRound.topState (NormalizedRound.multiplied (NormalizedPrefix.state s) m)))
  finish : NormalizedRound.needsAddBack (NormalizedPrefix.state s) m=true →
    StraightExecution.Safe image regions NormalizedRound.finishBlock
      (NormalizedRound.addedBack
        (NormalizedRound.topBranch (NormalizedRound.topState (NormalizedRound.multiplied (NormalizedPrefix.state s) m))) m)

theorem prefix_count (s : State) (m : Nat) (count : s.getReg .x22=BitVec.ofNat 64 m) :
    (NormalizedPrefix.state s).getReg .x22=BitVec.ofNat 64 m :=
  (NormalizedPrefix.state_reserved s .x22 (by decide)).trans count

theorem reduced_pc (s : State) (m start : Nat) (positive : 0<m) (bound : m<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) :
    (reducedState s m).pc=BitVec.ofNat 64 (4096+4*(start+97)) :=
  NormalizedRound.state_pc (NormalizedPrefix.state s) m start positive bound
    (prefix_count s m counter) (NormalizedPrefix.state_pc s start pc)

theorem state_pc (s : State) (m start : Nat) (positive : 0<m) (bound : m<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) :
    (state s m).pc=BitVec.ofNat 64 (4096+4*(start+(if s.getReg .x23==0 then 101 else 13))) := by
  have result := NormalizedTail.state_pc (reducedState s m) start (reduced_pc s m start positive bound counter pc)
  rw [done_input] at result
  exact result

theorem quotient_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (m : Nat) (positive : 0<m) (bound : m<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) (fuel : Nat)
    (regions : Option MemoryRegions) (access : Access image regions s m) :
    execute image (steps s m+fuel) s regions=
      (execute image fuel (state s m) regions).charge (cycles s m) := by
  have runPrefix (more : Nat) := NormalizedPrefix.prefix_at image start bounded codeAt s pc more regions
    access.prepare access.first access.second
  have digits : Digit32Loop.Access image regions ((NormalizedPrefix.state s).getReg .x19)
      ((NormalizedPrefix.state s).getReg .x24) m := by
    rw [NormalizedPrefix.state_reserved s .x19 (by decide),NormalizedPrefix.state_reserved s .x24 (by decide)]
    exact access.digits
  have runRound (more : Nat) :
      execute image (NormalizedRound.steps (NormalizedPrefix.state s) m+more) (NormalizedPrefix.state s) regions=
        (execute image more (reducedState s m) regions).charge (NormalizedRound.cycles (NormalizedPrefix.state s) m) :=
    NormalizedRound.round_at image start bounded codeAt (NormalizedPrefix.state s) m positive bound
      (prefix_count s m counter) (NormalizedPrefix.state_pc s start pc) more regions digits
      access.setup access.top access.negative access.finish
  have runTail : execute image (NormalizedTail.steps (reducedState s m)+fuel) (reducedState s m) regions=
      (execute image fuel (state s m) regions).charge (NormalizedTail.steps (reducedState s m)) :=
    NormalizedTail.tail_at image start bounded codeAt (reducedState s m)
      (reduced_pc s m start positive bound counter pc) fuel regions
  unfold steps cycles
  rw [show NormalizedPrefix.steps s+NormalizedRound.steps (NormalizedPrefix.state s) m+
      NormalizedTail.steps (reducedState s m)+fuel=
      NormalizedPrefix.steps s+(NormalizedRound.steps (NormalizedPrefix.state s) m+
        (NormalizedTail.steps (reducedState s m)+fuel)) by omega,
    runPrefix,runRound,runTail,charge_add,charge_add]

end HermiteSVP.Lll.NormalizedQuotient

#print axioms HermiteSVP.Lll.NormalizedQuotient.state_pc
#print axioms HermiteSVP.Lll.NormalizedQuotient.quotient_at
