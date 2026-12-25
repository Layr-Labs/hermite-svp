import Submission.Digit32Memory
import Submission.Digit32Arrays
import Submission.Digit32MacMemory

namespace HermiteSVP.Lll.Digit32Loop
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 StraightExecution
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

inductive Kind where | mulSub | addBack | mac deriving DecidableEq

def Kind.block : Kind → List Instr
  | .mulSub => Digit32Memory.mulSubBlock
  | .addBack => Digit32Memory.addBackBlock
  | .mac => Digit32MacMemory.macBlock

def Kind.image : Kind → Image
  | .mulSub => Digit32Memory.mulSubImage
  | .addBack => Digit32Memory.addBackImage
  | .mac => Digit32MacMemory.macImage

def Kind.steps : Kind → Nat | .mulSub => 13 | .addBack => 8 | .mac => 9
def Kind.cycles : Kind → Nat | .mulSub => 14 | .addBack => 8 | .mac => 10
def Kind.back : Kind → BitVec 13 | .mulSub => -64 | .addBack => -44 | .mac => -48

def Kind.out (kind : Kind) (q u v carryIn : Word) : Word :=
  match kind with | .mulSub => mulSubOut q u v carryIn | .addBack => addBackOut u v carryIn | .mac => macOut q v u carryIn

def Kind.carry (kind : Kind) (q u v carryIn : Word) : Word :=
  match kind with | .mulSub => mulSubCarry q u v carryIn | .addBack => addBackCarry u v carryIn | .mac => Digit32.macCarry q v u carryIn

def Kind.array (kind : Kind) (q : Word) (us vs : List Word) (carryIn : Word) : List Word × Word :=
  match kind with | .mulSub => mulSubDigits q us vs carryIn | .addBack => addBackDigits us vs carryIn | .mac => macDigits q vs us carryIn

def advanceBlock : List Instr := [.ADDI .x18 .x18 8,.ADDI .x20 .x20 8,.ADDI .x26 .x26 (-1)]
def leaf (kind : Kind) (s : State) : State := runBlock kind.block s
def advanced (kind : Kind) (s : State) : State := runBlock advanceBlock (leaf kind s)
def round (kind : Kind) (s : State) : State := execInstrBr (advanced kind s) (.BNE .x26 .x0 kind.back)

def repeatRounds (kind : Kind) (count : Nat) (s : State) : State :=
  (round kind)^[count] s

theorem repeatRounds_zero (kind : Kind) (s : State) : repeatRounds kind 0 s=s := rfl

theorem repeatRounds_succ (kind : Kind) (count : Nat) (s : State) :
    repeatRounds kind (count+1) s=repeatRounds kind count (round kind s) :=
  Function.iterate_succ_apply (round kind) count s

theorem leaf_memory (kind : Kind) (s : State) :
    (leaf kind s).mem=(s.setMem (s.getReg .x20)
      (kind.out (s.getReg .x10) (s.getMem (s.getReg .x20)) (s.getMem (s.getReg .x18)) (s.getReg .x11))).mem := by
  cases kind
  · exact Digit32Memory.mulSub_memory s
  · exact Digit32Memory.addBack_memory s
  · exact Digit32MacMemory.mac_memory s

theorem leaf_register (kind : Kind) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x11]) :
    (leaf kind s).getReg r=s.getReg r := by
  cases kind
  · exact Digit32Memory.mulSub_register s r apart
  · apply Digit32Memory.addBack_register
    simp_all
  · apply Digit32MacMemory.mac_register
    simp_all

theorem leaf_carry (kind : Kind) (s : State) :
    (leaf kind s).getReg .x11=
      kind.carry (s.getReg .x10) (s.getMem (s.getReg .x20)) (s.getMem (s.getReg .x18)) (s.getReg .x11) := by
  cases kind
  · exact Digit32Memory.mulSub_carry s
  · exact Digit32Memory.addBack_carry s
  · exact Digit32MacMemory.mac_carry s

theorem leaf_pc (kind : Kind) (s : State) :
    (leaf kind s).pc=s.pc+BitVec.ofNat 64 (4*kind.steps) := by
  cases kind
  · exact Digit32Memory.mulSub_pc s
  · exact Digit32Memory.addBack_pc s
  · exact Digit32MacMemory.mac_pc s

theorem advance_memory (s : State) : (runBlock advanceBlock s).mem=s.mem := rfl

theorem advance_pc (s : State) : (runBlock advanceBlock s).pc=s.pc+12 := by
  simp [advanceBlock,runBlock,execInstrBr,MachineState.setPC,BitVec.add_assoc]

theorem advance_register (s : State) (r : Reg) (apart : r∉[.x18,.x20,.x26]) :
    (runBlock advanceBlock s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem advance_pointers (s : State) :
    (runBlock advanceBlock s).getReg .x18=s.getReg .x18+8 ∧
    (runBlock advanceBlock s).getReg .x20=s.getReg .x20+8 ∧
    (runBlock advanceBlock s).getReg .x26=s.getReg .x26-1 := by
  refine ⟨rfl,rfl,?_⟩
  change s.getReg .x26+signExtend12 (-1)=s.getReg .x26-1
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem bne_memory (s : State) (offset : BitVec 13) :
    (execInstrBr s (.BNE .x26 .x0 offset)).mem=s.mem := by
  simp only [execInstrBr]
  split <;> rfl

theorem bne_register (s : State) (offset : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE .x26 .x0 offset)).getReg r=s.getReg r := by
  simp only [execInstrBr]
  split <;> rfl

theorem round_memory (kind : Kind) (s : State) :
    (round kind s).mem=(s.setMem (s.getReg .x20)
      (kind.out (s.getReg .x10) (s.getMem (s.getReg .x20)) (s.getMem (s.getReg .x18)) (s.getReg .x11))).mem := by
  rw [round,bne_memory,advanced,advance_memory,leaf_memory]

theorem round_register (kind : Kind) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x11,.x18,.x20,.x26]) :
    (round kind s).getReg r=s.getReg r := by
  rw [round,bne_register,advanced,advance_register _ r (by simp_all),leaf_register kind s r (by simp_all)]

theorem round_pointers (kind : Kind) (s : State) :
    (round kind s).getReg .x18=s.getReg .x18+8 ∧
    (round kind s).getReg .x20=s.getReg .x20+8 ∧
    (round kind s).getReg .x26=s.getReg .x26-1 := by
  simp only [round,bne_register]
  have args := advance_pointers (leaf kind s)
  simp only [leaf_register kind s .x18 (by simp),leaf_register kind s .x20 (by simp),
    leaf_register kind s .x26 (by simp)] at args
  exact args

theorem round_carry (kind : Kind) (s : State) :
    (round kind s).getReg .x11=
      kind.carry (s.getReg .x10) (s.getMem (s.getReg .x20)) (s.getMem (s.getReg .x18)) (s.getReg .x11) := by
  rw [round,bne_register,advanced,advance_register _ .x11 (by simp),leaf_carry]

structure Fragment (kind : Kind) (image : Image) (start : Nat) : Prop where
  leafCode : ∀ i<kind.steps,image.code[start+i]?=kind.image.code[i]?
  advances : ∀ j (hj : j<3),
    (image.code[start+kind.steps+j]?).bind decodeInstruction=some (.base advanceBlock[j])
  branch : (image.code[start+kind.steps+3]?).bind decodeInstruction=some (.base (.BNE .x26 .x0 kind.back))

theorem leaf_at (kind : Kind) (image : Image) (start : Nat) (bounded : start+kind.steps<2^40)
    (codeAt : ∀ i<kind.steps,image.code[start+i]?=kind.image.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadV : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadU : MemoryCopy.allows regions image (s.getReg .x20) false=true)
    (storeU : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedV : accessValid (s.getReg .x18) 8=true)
    (alignedU : accessValid (s.getReg .x20) 8=true) :
    execute image (kind.steps+fuel) s regions=(execute image fuel (leaf kind s) regions).charge kind.cycles := by
  cases kind
  · exact Digit32Memory.mulSub_at image start bounded codeAt s pc fuel regions loadV loadU storeU alignedV alignedU
  · exact Digit32Memory.addBack_at image start bounded codeAt s pc fuel regions loadV loadU storeU alignedV alignedU
  · exact Digit32MacMemory.mac_at image start bounded codeAt s pc fuel regions loadV loadU storeU alignedV alignedU

theorem advanced_pc (kind : Kind) (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (advanced kind s).pc=BitVec.ofNat 64 (4096+4*(start+kind.steps+3)) := by
  rw [advanced,advance_pc,leaf_pc,pc]
  have eq : 4096+4*start+4*kind.steps+12=4096+4*(start+kind.steps+3) := by omega
  simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq

theorem round_at (kind : Kind) (image : Image) (start : Nat) (bounded : start+kind.steps+4<2^40)
    (fragment : Fragment kind image start)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadV : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadU : MemoryCopy.allows regions image (s.getReg .x20) false=true)
    (storeU : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedV : accessValid (s.getReg .x18) 8=true)
    (alignedU : accessValid (s.getReg .x20) 8=true) :
    execute image (kind.steps+4+fuel) s regions=
      (execute image fuel (round kind s) regions).charge (kind.cycles+4) := by
  have leafPC : (leaf kind s).pc=BitVec.ofNat 64 (4096+4*(start+kind.steps)) := by
    rw [leaf_pc,pc]
    have eq : 4096+4*start+4*kind.steps=4096+4*(start+kind.steps) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  have advanceAt (f : Nat) : execute image (3+f) (leaf kind s) regions=
      (execute image f (advanced kind s) regions).charge 3 := by
    exact registerBlock_at advanceBlock (by simp [advanceBlock,pureRegister]) image (start+kind.steps)
      (by change start+kind.steps+3<2^40;omega)
      (by intro j hj;exact fragment.advances j hj) (leaf kind s) leafPC f regions
  have branchAt (f : Nat) : execute image (1+f) (advanced kind s) regions=
      (execute image f (round kind s) regions).charge 1 := by
    have h := ordinary_step image (advanced kind s) f regions (.BNE .x26 .x0 kind.back)
      (fetch_of_code image (advanced kind s) (start+kind.steps+3) _ (by omega)
        (advanced_pc kind s start pc) fragment.branch) (by cases regions <;> rfl) rfl
    simpa only [Nat.add_comm,show instructionCycles (.base (.BNE .x26 .x0 kind.back))=1 from rfl,round] using h
  rw [show kind.steps+4+fuel=kind.steps+(3+(1+fuel)) by omega,
    leaf_at kind image start (by omega) fragment.leafCode s pc _ regions loadV loadU storeU alignedV alignedU,
    advanceAt,branchAt,charge_add,charge_add] <;> congr 1 <;> omega

end HermiteSVP.Lll.Digit32Loop
