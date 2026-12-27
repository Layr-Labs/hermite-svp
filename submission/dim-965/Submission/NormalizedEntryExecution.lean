import Submission.NormalizedEntry

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.NormalizedEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
open NormalizedPrefix (advance_index)

theorem block_advances : ∀ i∈block, Advances i := SignedControl.advances_of_all _ (by rfl)
theorem prepared_pc (s : State) : (prepared s).pc=s.pc+44 := block_pc block block_advances s
theorem prepared_index (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (prepared s).pc=BitVec.ofNat 64 (4096+4*(start+11)) := by
  exact (prepared_pc s).trans (advance_index _ start 0 11 (by simpa using pc))
theorem comparison (s : State) : ((prepared s).getReg .x22==(prepared s).getReg .x2)=single s := by
  rw [prepared_one,prepared_reserved s .x22 (by decide)]
  rfl
theorem branch_pc (s : State) : (branched s).pc=
    if single s then (prepared s).pc+8 else (prepared s).pc+4 := by
  change (if (prepared s).getReg .x22==(prepared s).getReg .x2 then
    (prepared s).setPC ((prepared s).pc+8) else (prepared s).setPC ((prepared s).pc+4)).pc=_
  rw [comparison]
  split <;> rfl
theorem branch_index_more (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (more : ¬single s=true) :
    (branched s).pc=BitVec.ofNat 64 (4096+4*(start+12)) := by
  rw [branch_pc,if_neg more]
  exact advance_index _ start 11 1 (prepared_index s start pc)
theorem state_pc (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (state s).pc=BitVec.ofNat 64 (4096+4*(start+13)) := by
  unfold state
  split
  · rename_i one
    rw [branch_pc,if_pos one]
    exact advance_index _ start 11 2 (prepared_index s start pc)
  · rename_i more
    change (branched s).pc+4=_
    exact advance_index _ start 12 1 (branch_index_more s start pc more)

theorem prepared_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe image regions block s) :
    execute image (11+fuel) s regions=(execute image fuel (prepared s) regions).charge 11 := by
  exact block_at block block_advances image start (by change start+11<2^40;omega)
    (by intro j hj;change j<11 at hj;rw [codeAt j (by omega)];interval_cases j <;> rfl)
    s pc fuel regions safe

private theorem load_allowed (image : Image) (regions : Option MemoryRegions) (s : State)
    (permit : MemoryCopy.allows regions image (s.getReg .x31+signExtend12 (-16 : BitVec 12)) false=true)
    (align : accessValid (s.getReg .x31+signExtend12 (-16 : BitVec 12)) 8=true) :
    instructionMemoryAllowed regions image s (.base (.LD .x28 .x31 (-16)))=true ∧
    ordinaryStep s (.base (.LD .x28 .x31 (-16)))=some (execInstrBr s (.LD .x28 .x31 (-16))) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg .x31+signExtend12 (-16 : BitVec 12)) 8 then some _ else none)=_
    rw [align]
    rfl

theorem entry_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe image regions block s)
    (moreSafe : ¬single s=true →
      MemoryCopy.allows regions image (highAddress s+signExtend12 (-16 : BitVec 12)) false=true ∧
      accessValid (highAddress s+signExtend12 (-16 : BitVec 12)) 8=true) :
    execute image (steps s+fuel) s regions=
      (execute image fuel (state s) regions).charge (steps s) := by
  have runPrepared (more : Nat) := prepared_at image start bounded codeAt s pc more regions safe
  have found : fetch image (prepared s)=some (.base (.BEQ .x22 .x2 8)) :=
    fetch_of_code image _ (start+11) _ (by omega) (prepared_index s start pc)
      (by rw [codeAt 11 (by decide)];rfl)
  have runBranch (more : Nat) : execute image (1+more) (prepared s) regions=
      (execute image more (branched s) regions).charge 1 := by
    rw [show 1+more=more+1 by omega]
    exact ordinary_step image _ more regions (.BEQ .x22 .x2 8) found (by cases regions <;> rfl) (by rfl)
  by_cases one : single s=true
  · simp only [steps,state,one,ite_true]
    rw [show 12+fuel=11+(1+fuel) by omega,runPrepared,runBranch,charge_add]
  · have foundLoad : fetch image (branched s)=some (.base (.LD .x28 .x31 (-16))) :=
      fetch_of_code image _ (start+12) _ (by omega) (branch_index_more s start pc one)
        (by rw [codeAt 12 (by decide)];rfl)
    have pointer : (branched s).getReg .x31=highAddress s := (branch_getReg s .x31).trans (prepared_address s)
    have allowed := load_allowed image regions (branched s)
      (by rw [pointer];exact (moreSafe one).1) (by rw [pointer];exact (moreSafe one).2)
    have runLoad : execute image (1+fuel) (branched s) regions=
        (execute image fuel (execInstrBr (branched s) (.LD .x28 .x31 (-16))) regions).charge 1 := by
      rw [show 1+fuel=fuel+1 by omega]
      exact ordinary_step image _ fuel regions (.LD .x28 .x31 (-16)) foundLoad allowed.1 allowed.2
    simp only [steps,state,one,Bool.false_eq_true,ite_false]
    rw [show 13+fuel=11+(1+(1+fuel)) by omega,runPrepared,runBranch,runLoad,charge_add,charge_add]

end HermiteSVP.Lll.NormalizedEntry

#print axioms HermiteSVP.Lll.NormalizedEntry.state_pc
#print axioms HermiteSVP.Lll.NormalizedEntry.entry_at
