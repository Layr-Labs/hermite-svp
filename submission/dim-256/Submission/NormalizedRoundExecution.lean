import Submission.NormalizedRound

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.NormalizedRound
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution Digit32Loop
open NormalizedPrefix (advance_index)

theorem setup_advances : ∀ i∈setupBlock, Advances i :=
  SignedControl.advances_of_all _ (by rfl)
theorem setup_pc (s : State) : (setupState s).pc=s.pc+28 :=
  block_pc setupBlock setup_advances s

theorem setup_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+42))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe image regions setupBlock s) :
    execute image (7+fuel) s regions=(execute image fuel (setupState s) regions).charge 7 := by
  exact block_at setupBlock setup_advances image (start+42)
    (by change start+42+7<2^40;omega)
    (by intro j hj;change j<7 at hj
        rw [show start+42+j=start+(42+j) by omega,codeAt (42+j) (by omega)]
        interval_cases j <;> rfl)
    s pc fuel regions safe

theorem top_advances : ∀ i∈topBlock, Advances i :=
  SignedControl.advances_of_all _ (by rfl)
theorem top_pc (s : State) : (topState s).pc=s.pc+20 :=
  block_pc topBlock top_advances s

theorem top_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+66))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe image regions topBlock s) :
    execute image (5+fuel) s regions=(execute image fuel (topState s) regions).charge 5 := by
  exact block_at topBlock top_advances image (start+66)
    (by change start+66+5<2^40;omega)
    (by intro j hj;change j<5 at hj
        rw [show start+66+j=start+(66+j) by omega,codeAt (66+j) (by omega)]
        interval_cases j <;> rfl)
    s pc fuel regions safe

theorem negative_advances : ∀ i∈negativeBlock, Advances i :=
  SignedControl.advances_of_all _ (by rfl)
theorem negative_pc (s : State) : (negativeState s).pc=s.pc+36 :=
  block_pc negativeBlock negative_advances s

theorem negative_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+72))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe image regions negativeBlock s) :
    execute image (9+fuel) s regions=(execute image fuel (negativeState s) regions).charge 9 := by
  exact block_at negativeBlock negative_advances image (start+72)
    (by change start+72+9<2^40;omega)
    (by intro j hj;change j<9 at hj
        rw [show start+72+j=start+(72+j) by omega,codeAt (72+j) (by omega)]
        interval_cases j <;> rfl)
    s pc fuel regions safe

theorem finish_advances : ∀ i∈finishBlock, Advances i :=
  SignedControl.advances_of_all _ (by rfl)
theorem finish_pc (s : State) : (finishState s).pc=s.pc+16 :=
  block_pc finishBlock finish_advances s

theorem finish_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+93))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe image regions finishBlock s) :
    execute image (4+fuel) s regions=(execute image fuel (finishState s) regions).charge 4 := by
  exact block_at finishBlock finish_advances image (start+93)
    (by change start+93+4<2^40;omega)
    (by intro j hj;change j<4 at hj
        rw [show start+93+j=start+(93+j) by omega,codeAt (93+j) (by omega)]
        interval_cases j <;> rfl)
    s pc fuel regions safe

theorem branch_preserved (s : State) (m : Nat) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x11,.x18,.x20,.x26]) :
    (topBranch (topState (multiplied s m))).getReg r=s.getReg r := by
  rw [topBranch_getReg,top_reserved _ _ (by simp_all),multiplied,
    repeat_register _ _ _ _ apart,setup_reserved _ _ (by simp_all)]

theorem setup_index (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+42))) :
    (setupState s).pc=BitVec.ofNat 64 (4096+4*(start+49)) :=
  (setup_pc s).trans (advance_index _ start 42 7 pc)

theorem multiplied_pc (s : State) (m start : Nat) (positive : 0<m) (bound : m<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+42))) :
    (multiplied s m).pc=BitVec.ofNat 64 (4096+4*(start+66)) := by
  have count : (setupState s).getReg .x26=BitVec.ofNat 64 m := (setup_pointers s).2.2.2.trans counter
  have result := repeat_pc .mulSub (start+49) m bound (setupState s) count (by
    simpa only [loopPC,show m≠0 by omega,ite_false] using setup_index s start pc)
  simpa only [multiplied,Kind.steps,show start+49+13+4=start+66 by omega] using result

theorem top_index (s : State) (m start : Nat) (positive : 0<m) (bound : m<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+42))) :
    (topState (multiplied s m)).pc=BitVec.ofNat 64 (4096+4*(start+71)) :=
  (top_pc _).trans (advance_index _ start 66 5 (multiplied_pc s m start positive bound counter pc))

theorem branch_pc_skip (s : State) (zero : s.getReg .x3=0) :
    (topBranch s).pc=s.pc+104 := by
  change (if s.getReg .x3==0 then s.setPC (s.pc+104) else s.setPC (s.pc+4)).pc=_
  rw [if_pos (by simpa only [beq_iff_eq] using zero)]
  rfl
theorem branch_pc_add (s : State) (nonzero : s.getReg .x3≠0) :
    (topBranch s).pc=s.pc+4 := by
  change (if s.getReg .x3==0 then s.setPC (s.pc+104) else s.setPC (s.pc+4)).pc=_
  rw [if_neg (by simpa only [beq_iff_eq] using nonzero)]
  rfl

theorem negative_index (s : State) (m start : Nat) (positive : 0<m) (bound : m<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+42))) (negative : needsAddBack s m=true) :
    (topBranch (topState (multiplied s m))).pc=BitVec.ofNat 64 (4096+4*(start+72)) := by
  have nonzero : (topState (multiplied s m)).getReg .x3≠0 := by
    simpa only [needsAddBack,bne_iff_ne] using negative
  exact (branch_pc_add _ nonzero).trans
    (advance_index _ start 71 1 (top_index s m start positive bound counter pc))

theorem addback_index (s : State) (m start : Nat) (positive : 0<m) (bound : m<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+42))) (negative : needsAddBack s m=true) :
    (negativeState (topBranch (topState (multiplied s m)))).pc=
      BitVec.ofNat 64 (4096+4*(start+81)) :=
  (negative_pc _).trans (advance_index _ start 72 9 (negative_index s m start positive bound counter pc negative))

theorem addedBack_pc (s : State) (m start : Nat) (positive : 0<m) (bound : m<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+42))) (negative : needsAddBack s m=true) :
    (addedBack (topBranch (topState (multiplied s m))) m).pc=
      BitVec.ofNat 64 (4096+4*(start+93)) := by
  have count : (negativeState (topBranch (topState (multiplied s m)))).getReg .x26=BitVec.ofNat 64 m := by
    rw [(negative_pointers _).2.2.2,branch_preserved s m .x22 (by decide),counter]
  have result := repeat_pc .addBack (start+81) m bound _ count (by
    simpa only [loopPC,show m≠0 by omega,ite_false] using addback_index s m start positive bound counter pc negative)
  simpa only [addedBack,Kind.steps,show start+81+8+4=start+93 by omega] using result

theorem state_pc (s : State) (m start : Nat) (positive : 0<m) (bound : m<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+42))) :
    (state s m).pc=BitVec.ofNat 64 (4096+4*(start+97)) := by
  unfold state
  split
  · rename_i negative
    exact (finish_pc _).trans (advance_index _ start 93 4 (addedBack_pc s m start positive bound counter pc negative))
  · rename_i nonnegative
    have zero : (topState (multiplied s m)).getReg .x3=0 := by
      simpa only [needsAddBack,bne_iff_ne,not_not] using nonnegative
    exact (branch_pc_skip _ zero).trans
      (advance_index _ start 71 26 (top_index s m start positive bound counter pc))

theorem prelude_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (m : Nat) (positive : 0<m) (bound : m<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+42))) (fuel : Nat)
    (regions : Option MemoryRegions)
    (access : Access image regions (s.getReg .x19) (s.getReg .x24) m)
    (setupSafe : Safe image regions setupBlock s)
    (topSafe : Safe image regions topBlock (multiplied s m)) :
    execute image (13+17*m+fuel) s regions=
      (execute image fuel (topBranch (topState (multiplied s m))) regions).charge (13+18*m) := by
  have runSetup (more : Nat) := setup_at image start bounded codeAt s pc more regions setupSafe
  have count : (setupState s).getReg .x26=BitVec.ofNat 64 m := (setup_pointers s).2.2.2.trans counter
  have loopAccess : Access image regions ((setupState s).getReg .x18) ((setupState s).getReg .x20) m := by
    rw [(setup_pointers s).1,(setup_pointers s).2.1]
    exact access
  have runMultiply (more : Nat) : execute image (17*m+more) (setupState s) regions=
      (execute image more (multiplied s m) regions).charge (18*m) :=
    mulSub_loop_at image start bounded codeAt (setupState s) m positive bound count
      (setup_index s start pc) more regions loopAccess
  have runTop (more : Nat) := top_at image start bounded codeAt (multiplied s m)
    (multiplied_pc s m start positive bound counter pc) more regions topSafe
  have found : fetch image (topState (multiplied s m))=some (.base (.BEQ .x3 .x0 104)) :=
    fetch_of_code image _ (start+71) _ (by omega) (top_index s m start positive bound counter pc)
      (by rw [codeAt 71 (by decide)];rfl)
  have runBranch : execute image (1+fuel) (topState (multiplied s m)) regions=
      (execute image fuel (topBranch (topState (multiplied s m))) regions).charge 1 := by
    rw [show 1+fuel=fuel+1 by omega]
    exact ordinary_step image _ fuel regions (.BEQ .x3 .x0 104) found (by cases regions <;> rfl) (by rfl)
  rw [show 13+17*m+fuel=7+(17*m+(5+(1+fuel))) by omega,
    runSetup,runMultiply,runTop,runBranch,charge_add,charge_add,charge_add]
  exact congrArg (fun cost => (execute image fuel (topBranch (topState (multiplied s m))) regions).charge cost)
    (by omega)

theorem round_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (m : Nat) (positive : 0<m) (bound : m<2^64)
    (counter : s.getReg .x22=BitVec.ofNat 64 m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+42))) (fuel : Nat)
    (regions : Option MemoryRegions)
    (access : Access image regions (s.getReg .x19) (s.getReg .x24) m)
    (setupSafe : Safe image regions setupBlock s)
    (topSafe : Safe image regions topBlock (multiplied s m))
    (negativeSafe : needsAddBack s m=true →
      Safe image regions negativeBlock (topBranch (topState (multiplied s m))))
    (finishSafe : needsAddBack s m=true →
      Safe image regions finishBlock (addedBack (topBranch (topState (multiplied s m))) m)) :
    execute image (steps s m+fuel) s regions=
      (execute image fuel (state s m) regions).charge (cycles s m) := by
  have runPrelude (more : Nat) := prelude_at image start bounded codeAt s m positive bound counter pc more regions
    access setupSafe topSafe
  by_cases negative : needsAddBack s m=true
  · have runNegative (more : Nat) := negative_at image start bounded codeAt
      (topBranch (topState (multiplied s m))) (negative_index s m start positive bound counter pc negative)
      more regions (negativeSafe negative)
    have count : (negativeState (topBranch (topState (multiplied s m)))).getReg .x26=BitVec.ofNat 64 m := by
      rw [(negative_pointers _).2.2.2,branch_preserved s m .x22 (by decide),counter]
    have loopAccess : Access image regions
        ((negativeState (topBranch (topState (multiplied s m)))).getReg .x18)
        ((negativeState (topBranch (topState (multiplied s m)))).getReg .x20) m := by
      rw [(negative_pointers _).1,(negative_pointers _).2.1,
        branch_preserved s m .x19 (by decide),branch_preserved s m .x24 (by decide)]
      exact access
    have runAdd (more : Nat) :
        execute image (12*m+more) (negativeState (topBranch (topState (multiplied s m)))) regions=
          (execute image more (addedBack (topBranch (topState (multiplied s m))) m) regions).charge (12*m) :=
      addBack_loop_at image start bounded codeAt _ m positive bound count
        (addback_index s m start positive bound counter pc negative) more regions loopAccess
    have runFinish := finish_at image start bounded codeAt (addedBack (topBranch (topState (multiplied s m))) m)
      (addedBack_pc s m start positive bound counter pc negative) fuel regions (finishSafe negative)
    simp only [steps,cycles,state,negative,ite_true]
    rw [show 7+17*m+5+1+(9+12*m+4)+fuel=13+17*m+(9+(12*m+(4+fuel))) by omega,
      runPrelude,runNegative,runAdd,runFinish,charge_add,charge_add,charge_add]
    exact congrArg (fun cost =>
      (execute image fuel (finishState (addedBack (topBranch (topState (multiplied s m))) m)) regions).charge cost)
      (by omega)
  · simp only [steps,cycles,state,negative,Bool.false_eq_true,ite_false]
    rw [show 7+17*m+5+1+0+fuel=13+17*m+fuel by omega,runPrelude]
    exact congrArg (fun cost => (execute image fuel (topBranch (topState (multiplied s m))) regions).charge cost)
      (by omega)

end HermiteSVP.Lll.NormalizedRound

#print axioms HermiteSVP.Lll.NormalizedRound.state_pc
#print axioms HermiteSVP.Lll.NormalizedRound.prelude_at
#print axioms HermiteSVP.Lll.NormalizedRound.round_at
