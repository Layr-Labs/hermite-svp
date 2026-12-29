import Submission.NormalizedCorrection

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.NormalizedCorrection
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

def index (second : Bool) : Nat := if second then 34 else 26
def offset (second : Bool) : BitVec 13 := if second then 32 else 64

theorem test_advances : ∀ i∈testBlock, Advances i := by
  intro i member
  simp only [testBlock,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl <;> intro s <;> rfl
theorem test_pc (s : State) : (testState s).pc=s.pc+16 := block_pc testBlock test_advances s
theorem decrement_advances : ∀ i∈decrementBlock, Advances i :=
  SignedControl.advances_of_all _ (by rfl)
theorem decrement_pc (s : State) : (decrementState s).pc=s.pc+8 :=
  block_pc decrementBlock decrement_advances s

theorem first_pc_inspect (s : State) (off : BitVec 13)
    (inspect : ¬(s.getReg .x25).ult (s.getReg .x26)=true) :
    (firstState s off).pc=s.pc+4 := by simp [firstState,execInstrBr,inspect,MachineState.setPC]
theorem first_pc_skip (s : State) (off : BitVec 13)
    (skip : (s.getReg .x25).ult (s.getReg .x26)=true) :
    (firstState s off).pc=s.pc+signExtend13 off := by simp [firstState,execInstrBr,skip,MachineState.setPC]
theorem first_testRhs (s : State) (off : BitVec 13) : testRhs (firstState s off)=testRhs s := by
  simp [testRhs,branch_getReg,MachineState.getMem,branch_memory]

theorem second_pc (s : State) (off : BitVec 13)
    (inspect : ¬(s.getReg .x25).ult (s.getReg .x26)=true) :
    (secondState s off).pc=
      if (testRhs s).ult (s.getReg .x10*s.getReg .x28) then s.pc+24
      else s.pc+20+signExtend13 (off-20) := by
  have beforePc : (testState (firstState s off)).pc=s.pc+20 := by
    rw [test_pc,first_pc_inspect s off inspect]
    bv_omega
  have rhs : (testState (firstState s off)).getReg .x3=testRhs s := by
    rw [test_rhs,first_testRhs]
  have product : (testState (firstState s off)).getReg .x2=s.getReg .x10*s.getReg .x28 := by
    rw [test_product,branch_getReg,branch_getReg]
  unfold secondState
  simp only [execInstrBr,rhs,product]
  split <;> simp_all [MachineState.setPC]
  bv_omega

theorem state_pc (s : State) (second : Bool) :
    (state s (offset second)).pc=
      if needsCorrection s then s.pc+32 else s.pc+signExtend13 (offset second) := by
  unfold state needsCorrection
  split
  · rename_i skip
    simp [skip,first_pc_skip s _ skip]
  · rename_i inspect
    split <;> rename_i comparison
    · simp [inspect,comparison,decrement_pc,second_pc s _ inspect]
      bv_omega
    · simp [inspect,comparison,second_pc s _ inspect]
      cases second <;> simp [offset,signExtend13] <;> bv_omega

private theorem pc_add (s : State) (start relative count : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+relative))) :
    s.pc+BitVec.ofNat 64 (4*count)=BitVec.ofNat 64 (4096+4*(start+(relative+count))) := by
  rw [pc]
  have eq : 4096+4*(start+relative)+4*count=4096+4*(start+(relative+count)) := by omega
  simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq

theorem correction_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (second : Bool)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+index second))) (fuel : Nat)
    (regions : Option MemoryRegions)
    (safe : ¬(s.getReg .x25).ult (s.getReg .x26)=true →
      Safe image regions testBlock (firstState s (offset second))) :
    execute image (steps s+fuel) s regions=
      (execute image fuel (state s (offset second)) regions).charge (cycles s) := by
  have indexSmall : index second+8<101 := by cases second <;> decide
  have foundFirst : fetch image s=some (.base (.BLTU .x25 .x26 (offset second))) :=
    fetch_of_code image s (start+index second) _ (by omega) pc
      (by rw [codeAt (index second) (by omega)];cases second <;> rfl)
  have runFirst (more : Nat) : execute image (1+more) s regions=
      (execute image more (firstState s (offset second)) regions).charge 1 := by
    rw [show 1+more=more+1 by omega]
    exact ordinary_step image s more regions (.BLTU .x25 .x26 (offset second))
      foundFirst (by cases regions <;> rfl) (by rfl)
  by_cases inspect : (s.getReg .x25).ult (s.getReg .x26)=true
  · simp only [steps,cycles,state,inspect,ite_true]
    exact runFirst fuel
  · have firstPc : (firstState s (offset second)).pc=
        BitVec.ofNat 64 (4096+4*(start+(index second+1))) := by
      rw [first_pc_inspect s _ inspect]
      exact pc_add s start (index second) 1 pc
    have runTest (more : Nat) :
        execute image (4+more) (firstState s (offset second)) regions=
          (execute image more (testState (firstState s (offset second))) regions).charge 5 := by
      exact block_at testBlock test_advances image (start+(index second+1))
        (by change start+(index second+1)+4<2^40;omega)
        (by intro j hj;change j<4 at hj
            rw [show start+(index second+1)+j=start+(index second+1+j) by omega,
              codeAt (index second+1+j) (by omega)]
            cases second <;> interval_cases j <;> rfl)
        _ firstPc more regions (safe inspect)
    have testPc : (testState (firstState s (offset second))).pc=
        BitVec.ofNat 64 (4096+4*(start+(index second+5))) := by
      rw [test_pc]
      exact pc_add _ start (index second+1) 4 firstPc
    have foundSecond : fetch image (testState (firstState s (offset second)))=
        some (.base (.BGEU .x3 .x2 (offset second-20))) :=
      fetch_of_code image _ (start+(index second+5)) _ (by omega) testPc
        (by rw [codeAt (index second+5) (by omega)];cases second <;> rfl)
    have runSecond (more : Nat) :
        execute image (1+more) (testState (firstState s (offset second))) regions=
          (execute image more (secondState s (offset second)) regions).charge 1 := by
      rw [show 1+more=more+1 by omega]
      exact ordinary_step image _ more regions (.BGEU .x3 .x2 (offset second-20))
        foundSecond (by cases regions <;> rfl) (by rfl)
    by_cases correct : (testRhs s).ult (s.getReg .x10*s.getReg .x28)=true
    · have secondPc : (secondState s (offset second)).pc=
          BitVec.ofNat 64 (4096+4*(start+(index second+6))) := by
        rw [second_pc s _ inspect,if_pos correct]
        exact pc_add s start (index second) 6 pc
      have runDecrement : execute image (2+fuel) (secondState s (offset second)) regions=
          (execute image fuel (decrementState (secondState s (offset second))) regions).charge 2 := by
        exact registerBlock_at decrementBlock
          (by intro i member;simp only [decrementBlock,List.mem_cons,List.not_mem_nil,or_false] at member
              rcases member with rfl|rfl <;> rfl)
          image (start+(index second+6))
          (by change start+(index second+6)+2<2^40;omega)
          (by intro j hj;change j<2 at hj
              rw [show start+(index second+6)+j=start+(index second+6+j) by omega,
                codeAt (index second+6+j) (by omega)]
              cases second <;> interval_cases j <;> rfl)
          _ secondPc fuel regions
      simp only [steps,cycles,state,inspect,correct,Bool.false_eq_true,ite_false,ite_true]
      rw [show 8+fuel=1+(4+(1+(2+fuel))) by omega,runFirst,runTest,runSecond,runDecrement,
        charge_add,charge_add,charge_add]
    · simp only [steps,cycles,state,inspect,correct,Bool.false_eq_true,ite_false]
      rw [show 6+fuel=1+(4+(1+fuel)) by omega,runFirst,runTest,runSecond,charge_add,charge_add]

end HermiteSVP.Lll.NormalizedCorrection

#print axioms HermiteSVP.Lll.NormalizedCorrection.state_pc
#print axioms HermiteSVP.Lll.NormalizedCorrection.correction_at
