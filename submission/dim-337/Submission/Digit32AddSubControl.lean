import Submission.Digit32AddSubMemory

namespace HermiteSVP.Lll.Digit32AddSubControl
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 StraightExecution
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

inductive Kind where | add | sub | addTail | subTail deriving DecidableEq

def Kind.block : Kind → List Instr
  | .add => Digit32AddSubMemory.addBlock | .sub => Digit32AddSubMemory.subBlock
  | .addTail => Digit32AddSubMemory.addTailBlock | .subTail => Digit32AddSubMemory.subTailBlock

def Kind.image : Kind → Image
  | .add => Digit32AddSubMemory.addImage | .sub => Digit32AddSubMemory.subImage
  | .addTail => Digit32AddSubMemory.addTailImage | .subTail => Digit32AddSubMemory.subTailImage

def Kind.binary : Kind → Bool | .add | .sub => true | .addTail | .subTail => false

def Kind.steps : Kind → Nat | .add | .sub => 8 | .addTail | .subTail => 6
def Kind.back : Kind → BitVec 13 | .add | .sub => -48 | .addTail | .subTail => -40

def Kind.out (kind : Kind) (u v carryIn : Word) : Word := match kind with
  | .add => addBackOut u v carryIn | .sub => subOut u v carryIn
  | .addTail => addBackOut u 0 carryIn | .subTail => subOut u 0 carryIn

def Kind.carry (kind : Kind) (u v carryIn : Word) : Word := match kind with
  | .add => addBackCarry u v carryIn | .sub => subCarry u v carryIn
  | .addTail => addBackCarry u 0 carryIn | .subTail => subCarry u 0 carryIn

def advanceBlock : List Instr :=
  [.ADDI .x18 .x18 8,.ADDI .x19 .x19 8,.ADDI .x20 .x20 8,.ADDI .x21 .x21 (-1)]
def leaf (kind : Kind) (s : State) : State := runBlock kind.block s
def advanced (kind : Kind) (s : State) : State := runBlock advanceBlock (leaf kind s)
def round (kind : Kind) (s : State) : State := execInstrBr (advanced kind s) (.BNE .x21 .x0 kind.back)
def repeatRounds (kind : Kind) (count : Nat) (s : State) : State := (round kind)^[count] s

theorem repeatRounds_zero (kind : Kind) (s : State) : repeatRounds kind 0 s=s := rfl
theorem repeatRounds_succ (kind : Kind) (count : Nat) (s : State) :
    repeatRounds kind (count+1) s=repeatRounds kind count (round kind s) :=
  Function.iterate_succ_apply (round kind) count s

theorem leaf_memory (kind : Kind) (s : State) :
    (leaf kind s).mem=(s.setMem (s.getReg .x20)
      (kind.out (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x19)) (s.getReg .x11))).mem := by
  cases kind
  · exact Digit32AddSubMemory.add_memory s
  · exact Digit32AddSubMemory.sub_memory s
  · exact Digit32AddSubMemory.addTail_memory s
  · exact Digit32AddSubMemory.subTail_memory s

theorem leaf_register (kind : Kind) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x8,.x11]) : (leaf kind s).getReg r=s.getReg r := by
  cases kind
  · exact Digit32AddSubMemory.add_register s r apart
  · exact Digit32AddSubMemory.sub_register s r apart
  · exact Digit32AddSubMemory.addTail_register s r apart
  · exact Digit32AddSubMemory.subTail_register s r apart

theorem leaf_carry (kind : Kind) (s : State) :
    (leaf kind s).getReg .x11=kind.carry (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x19)) (s.getReg .x11) := by
  cases kind
  · exact Digit32AddSubMemory.add_carry s
  · exact Digit32AddSubMemory.sub_carry s
  · exact Digit32AddSubMemory.addTail_carry s
  · exact Digit32AddSubMemory.subTail_carry s

theorem leaf_pc (kind : Kind) (s : State) : (leaf kind s).pc=s.pc+BitVec.ofNat 64 (4*kind.steps) := by
  cases kind
  · exact Digit32AddSubMemory.add_pc s
  · exact Digit32AddSubMemory.sub_pc s
  · exact Digit32AddSubMemory.addTail_pc s
  · exact Digit32AddSubMemory.subTail_pc s

theorem advance_memory (s : State) : (runBlock advanceBlock s).mem=s.mem := rfl

theorem advance_pc (s : State) : (runBlock advanceBlock s).pc=s.pc+16 := by
  simp [advanceBlock,runBlock,execInstrBr,MachineState.setPC,BitVec.add_assoc]

theorem advance_register (s : State) (r : Reg) (apart : r∉[.x18,.x19,.x20,.x21]) :
    (runBlock advanceBlock s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem advance_pointers (s : State) :
    (runBlock advanceBlock s).getReg .x18=s.getReg .x18+8 ∧
    (runBlock advanceBlock s).getReg .x19=s.getReg .x19+8 ∧
    (runBlock advanceBlock s).getReg .x20=s.getReg .x20+8 ∧
    (runBlock advanceBlock s).getReg .x21=s.getReg .x21-1 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change s.getReg .x21+signExtend12 (-1)=s.getReg .x21-1
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem bne_memory (s : State) (offset : BitVec 13) :
    (execInstrBr s (.BNE .x21 .x0 offset)).mem=s.mem :=
  (MachineData.branch_data s .x21 .x0 offset).mem

theorem bne_register (s : State) (offset : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE .x21 .x0 offset)).getReg r=s.getReg r :=
  (MachineData.branch_data s .x21 .x0 offset).getReg r

theorem round_memory (kind : Kind) (s : State) :
    (round kind s).mem=(s.setMem (s.getReg .x20)
      (kind.out (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x19)) (s.getReg .x11))).mem := by
  rw [round,bne_memory,advanced,advance_memory,leaf_memory]

theorem round_register (kind : Kind) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x8,.x11,.x18,.x19,.x20,.x21]) :
    (round kind s).getReg r=s.getReg r := by
  rw [round,bne_register,advanced,advance_register _ r (by simp_all),leaf_register kind s r (by simp_all)]

theorem round_pointers (kind : Kind) (s : State) :
    (round kind s).getReg .x18=s.getReg .x18+8 ∧
    (round kind s).getReg .x19=s.getReg .x19+8 ∧
    (round kind s).getReg .x20=s.getReg .x20+8 ∧
    (round kind s).getReg .x21=s.getReg .x21-1 := by
  simp only [round,bne_register]
  have args := advance_pointers (leaf kind s)
  simp only [leaf_register kind s .x18 (by simp),leaf_register kind s .x19 (by simp),
    leaf_register kind s .x20 (by simp),leaf_register kind s .x21 (by simp)] at args
  exact args

theorem round_carry (kind : Kind) (s : State) :
    (round kind s).getReg .x11=kind.carry (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x19)) (s.getReg .x11) := by
  rw [round,bne_register,advanced,advance_register _ .x11 (by simp),leaf_carry]

structure Fragment (kind : Kind) (image : Image) (start : Nat) : Prop where
  leafCode : ∀i<kind.steps,image.code[start+i]?=kind.image.code[i]?
  advances : ∀j (hj : j<4),
    (image.code[start+kind.steps+j]?).bind decodeInstruction=some (.base advanceBlock[j])
  branch : (image.code[start+kind.steps+4]?).bind decodeInstruction=some (.base (.BNE .x21 .x0 kind.back))

theorem leaf_at (kind : Kind) (image : Image) (start : Nat) (bounded : start+kind.steps<2^40)
    (codeAt : ∀i<kind.steps,image.code[start+i]?=kind.image.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions)
    (loadA : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadB : kind.binary=true → MemoryCopy.allows regions image (s.getReg .x19) false=true)
    (storeOut : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedA : accessValid (s.getReg .x18) 8=true)
    (alignedB : kind.binary=true → accessValid (s.getReg .x19) 8=true)
    (alignedOut : accessValid (s.getReg .x20) 8=true) :
    execute image (kind.steps+fuel) s regions=(execute image fuel (leaf kind s) regions).charge kind.steps := by
  cases kind
  · exact Digit32AddSubMemory.add_at image start bounded codeAt s pc fuel regions loadA (loadB rfl) storeOut alignedA (alignedB rfl) alignedOut
  · exact Digit32AddSubMemory.sub_at image start bounded codeAt s pc fuel regions loadA (loadB rfl) storeOut alignedA (alignedB rfl) alignedOut
  · exact Digit32AddSubMemory.addTail_at image start bounded codeAt s pc fuel regions loadA storeOut alignedA alignedOut
  · exact Digit32AddSubMemory.subTail_at image start bounded codeAt s pc fuel regions loadA storeOut alignedA alignedOut

theorem advanced_pc (kind : Kind) (s : State) (start : Nat) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (advanced kind s).pc=BitVec.ofNat 64 (4096+4*(start+kind.steps+4)) := by
  rw [advanced,advance_pc,leaf_pc,pc]
  have eq : 4096+4*start+4*kind.steps+16=4096+4*(start+kind.steps+4) := by omega
  simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq

theorem round_at (kind : Kind) (image : Image) (start : Nat) (bounded : start+kind.steps+5<2^40)
    (fragment : Fragment kind image start)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions)
    (loadA : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadB : kind.binary=true → MemoryCopy.allows regions image (s.getReg .x19) false=true)
    (storeOut : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedA : accessValid (s.getReg .x18) 8=true)
    (alignedB : kind.binary=true → accessValid (s.getReg .x19) 8=true)
    (alignedOut : accessValid (s.getReg .x20) 8=true) :
    execute image (kind.steps+5+fuel) s regions=
      (execute image fuel (round kind s) regions).charge (kind.steps+5) := by
  have leafPC : (leaf kind s).pc=BitVec.ofNat 64 (4096+4*(start+kind.steps)) := by
    rw [leaf_pc,pc]
    have eq : 4096+4*start+4*kind.steps=4096+4*(start+kind.steps) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  have advanceAt (f : Nat) : execute image (4+f) (leaf kind s) regions=
      (execute image f (advanced kind s) regions).charge 4 := by
    exact registerBlock_at advanceBlock (by simp [advanceBlock,pureRegister]) image (start+kind.steps)
      (by change start+kind.steps+4<2^40;omega)
      (by intro j hj;exact fragment.advances j hj) (leaf kind s) leafPC f regions
  have branchAt (f : Nat) : execute image (1+f) (advanced kind s) regions=
      (execute image f (round kind s) regions).charge 1 := by
    have h := ordinary_step image (advanced kind s) f regions (.BNE .x21 .x0 kind.back)
      (fetch_of_code image (advanced kind s) (start+kind.steps+4) _ (by omega)
        (advanced_pc kind s start pc) fragment.branch) (by cases regions <;> rfl) rfl
    simpa only [Nat.add_comm,show instructionCycles (.base (.BNE .x21 .x0 kind.back))=1 from rfl,round] using h
  rw [show kind.steps+5+fuel=kind.steps+(4+(1+fuel)) by omega,
    leaf_at kind image start (by omega) fragment.leafCode s pc _ regions loadA loadB storeOut alignedA alignedB alignedOut,
    advanceAt,branchAt,charge_add,charge_add] <;> congr 1 <;> omega

end HermiteSVP.Lll.Digit32AddSubControl
