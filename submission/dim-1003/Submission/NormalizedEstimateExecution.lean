import Submission.NormalizedEstimate

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.NormalizedEstimate
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

theorem prepare_advances : ∀ i∈prepareBlock, Advances i := by
  intro i member
  simp only [prepareBlock,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> rfl

theorem prepare_pc (s : State) : (prepareState s).pc=s.pc+28 :=
  block_pc prepareBlock prepare_advances s

theorem remainder_advances : ∀ i∈remainderBlock, Advances i :=
  SignedControl.advances_of_all _ (by rfl)

theorem remainder_pc (s : State) : (remainderState s).pc=s.pc+12 :=
  block_pc remainderBlock remainder_advances s

private theorem load_ok (image : Image) (regions : Option MemoryRegions) (s : State)
    (rd rs : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) false=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions image s (.base (.LD rd rs offset))=true ∧
    ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align]
    rfl

theorem prepare_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (permitHigh : MemoryCopy.allows regions image (pairAddress s) false=true)
    (permitLow : MemoryCopy.allows regions image (pairAddress s+signExtend12 (-8 : BitVec 12)) false=true)
    (alignHigh : accessValid (pairAddress s) 8=true)
    (alignLow : accessValid (pairAddress s+signExtend12 (-8 : BitVec 12)) 8=true) :
    Safe image regions prepareBlock s := by
  let s1 := execInstrBr s (.SLLI .x31 .x22 3)
  let s2 := execInstrBr s1 (.ADD .x31 .x31 .x24)
  let s3 := execInstrBr s2 (.LD .x2 .x31 0)
  let s4 := execInstrBr s3 (.SLLI .x2 .x2 32)
  let s5 := execInstrBr s4 (.LD .x3 .x31 (-8))
  let s6 := execInstrBr s5 (.OR .x4 .x2 .x3)
  have h0 := FixedMemorySafety.pure_ok image regions s (.SLLI .x31 .x22 3) rfl
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.ADD .x31 .x31 .x24) rfl
  have p2 : s2.getReg .x31=pairAddress s := rfl
  have p4 : s4.getReg .x31=pairAddress s := rfl
  have h2 := load_ok image regions s2 .x2 .x31 0
    (by rw [p2];simpa [signExtend12] using permitHigh)
    (by rw [p2];simpa [signExtend12] using alignHigh)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.SLLI .x2 .x2 32) rfl
  have h4 := load_ok image regions s4 .x3 .x31 (-8)
    (by rw [p4];exact permitLow) (by rw [p4];exact alignLow)
  have h5 := FixedMemorySafety.pure_ok image regions s5 (.OR .x4 .x2 .x3) rfl
  have h6 : instructionMemoryAllowed regions image s6 (.base (.DIVU .x10 .x4 .x27))=true ∧
      ordinaryStep s6 (.base (.DIVU .x10 .x4 .x27))=some (execInstrBr s6 (.DIVU .x10 .x4 .x27)) := by
    constructor
    · cases regions <;> rfl
    · rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,True.intro⟩

theorem prepare_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+13))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe image regions prepareBlock s) :
    execute image (7+fuel) s regions=(execute image fuel (prepareState s) regions).charge 10 := by
  exact block_at prepareBlock prepare_advances image (start+13)
    (by change start+13+7<2^40;omega)
    (by intro j hj;rw [show start+13+j=start+(13+j) by omega,codeAt (13+j) (by change j<7 at hj;omega)]
        change j<7 at hj;interval_cases j <;> rfl)
    s pc fuel regions safe

theorem cap_pc (s : State) : (capState s).pc=s.pc+8 := by
  unfold capState
  split <;> simp_all [execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,signExtend12,signExtend13]
  bv_omega

theorem cap_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+20))) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute image (capSteps s+fuel) s regions=
      (execute image fuel (capState s) regions).charge (capSteps s) := by
  let branched := execInstrBr s (.BGEU .x25 .x10 8)
  have found : fetch image s=some (.base (.BGEU .x25 .x10 8)) :=
    fetch_of_code image s (start+20) _ (by omega) pc (by rw [codeAt 20 (by decide)];rfl)
  have branchRun (rest : Nat) : execute image (1+rest) s regions=
      (execute image rest branched regions).charge 1 := by
    rw [show 1+rest=rest+1 by omega]
    exact ordinary_step image s rest regions (.BGEU .x25 .x10 8) found
      (by cases regions <;> rfl) (by rfl)
  unfold capSteps capState
  split
  · rename_i exceeds
    have bpc : branched.pc=BitVec.ofNat 64 (4096+4*(start+21)) := by
      have h : branched.pc=s.pc+4 := by
        simp [branched,execInstrBr,exceeds,MachineState.setPC]
      rw [h,pc]
      have eq : 4096+4*(start+20)+4=4096+4*(start+21) := by omega
      simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
    have foundAdd : fetch image branched=some (.base (.ADDI .x10 .x25 0)) :=
      fetch_of_code image branched (start+21) _ (by omega) bpc (by rw [codeAt 21 (by decide)];rfl)
    rw [show 2+fuel=1+(1+fuel) by omega,branchRun,
      show 1+fuel=fuel+1 by omega,
      ordinary_step image branched fuel regions (.ADDI .x10 .x25 0) foundAdd
        (by cases regions <;> rfl) (by rfl),charge_add]
    rfl
  · rw [branchRun]

theorem remainder_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+22))) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute image (3+fuel) s regions=(execute image fuel (remainderState s) regions).charge 4 := by
  exact registerBlock_at remainderBlock
    (by intro i member;simp only [remainderBlock,List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl|rfl <;> rfl)
    image (start+22) (by change start+22+3<2^40;omega)
    (by intro j hj;rw [show start+22+j=start+(22+j) by omega,codeAt (22+j) (by change j<3 at hj;omega)]
        change j<3 at hj;interval_cases j <;> rfl)
    s pc fuel regions

end HermiteSVP.Lll.NormalizedEstimate

#print axioms HermiteSVP.Lll.NormalizedEstimate.prepare_at
#print axioms HermiteSVP.Lll.NormalizedEstimate.cap_at
#print axioms HermiteSVP.Lll.NormalizedEstimate.remainder_at
