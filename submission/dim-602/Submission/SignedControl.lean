import Submission.SignedAddImages
import Submission.StraightExecution
import Submission.MachineData

/-! Straight segments and exact control-word layout of the signed add/sub images. -/
namespace HermiteSVP.Lll.SignedControl
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

structure Config where
  L : Nat
  block : List Instr
  image : Image
  length : block.length=3*L+30
  decode : image.code.map decodeInstruction=block.map (fun i => some (.base i))

def segment (c : Config) (start size : Nat) : List Instr := (c.block.drop start).take size
def prelude (c : Config) := segment c 0 5
def sameBlock (c : Config) := segment c 6 (c.L+5)
def trialBlock (c : Config) := segment c (c.L+12) (c.L+1)
def forwardBlock (c : Config) := segment c (2*c.L+14) 4
def reverseBlock (c : Config) := segment c (2*c.L+19) (c.L+11)

def firstInstr (c : Config) : Instr := .BNE .x10 .x11 (BitVec.ofNat 13 (4*(c.L+7)))
def sameJump (c : Config) : Instr := .JAL .x0 (BitVec.ofNat 21 (4*(2*c.L+19)))
def borrowInstr : Instr := .BNE .x12 .x0 24
def forwardJump (c : Config) : Instr := .JAL .x0 (BitVec.ofNat 21 (4*(c.L+12)))

theorem segment_length (c : Config) (start size : Nat) (inside : start+size≤c.block.length) :
    (segment c start size).length=size := by
  simp only [segment,List.length_take,List.length_drop]
  omega

@[simp] theorem prefix_length (c : Config) : (prelude c).length=5 :=
  segment_length c 0 5 (by rw [c.length]; omega)
@[simp] theorem same_length (c : Config) : (sameBlock c).length=c.L+5 :=
  segment_length c 6 (c.L+5) (by rw [c.length]; omega)
@[simp] theorem trial_length (c : Config) : (trialBlock c).length=c.L+1 :=
  segment_length c (c.L+12) (c.L+1) (by rw [c.length]; omega)
@[simp] theorem forward_length (c : Config) : (forwardBlock c).length=4 :=
  segment_length c (2*c.L+14) 4 (by rw [c.length]; omega)
@[simp] theorem reverse_length (c : Config) : (reverseBlock c).length=c.L+11 :=
  segment_length c (2*c.L+19) (c.L+11) (by rw [c.length]; omega)

structure Good (c : Config) : Prop where
  prefixValid : (prelude c).all sequentialInstruction=true
  sameValid : (sameBlock c).all sequentialInstruction=true
  trialValid : (trialBlock c).all sequentialInstruction=true
  forwardValid : (forwardBlock c).all sequentialInstruction=true
  reverseValid : (reverseBlock c).all sequentialInstruction=true
  prefixPrice : ((prelude c).map fun i => instructionCycles (.base i)).sum=5
  samePrice : ((sameBlock c).map fun i => instructionCycles (.base i)).sum=c.L+5
  trialPrice : ((trialBlock c).map fun i => instructionCycles (.base i)).sum=c.L+1
  forwardPrice : ((forwardBlock c).map fun i => instructionCycles (.base i)).sum=4
  reversePrice : ((reverseBlock c).map fun i => instructionCycles (.base i)).sum=c.L+11
  firstAt : c.block[5]'(by rw [c.length]; omega)=firstInstr c
  sameJumpAt : c.block[c.L+11]'(by rw [c.length]; omega)=sameJump c
  borrowAt : c.block[2*c.L+13]'(by rw [c.length]; omega)=borrowInstr
  forwardJumpAt : c.block[2*c.L+18]'(by rw [c.length]; omega)=forwardJump c
  firstDelta : signExtend13 (BitVec.ofNat 13 (4*(c.L+7)))=BitVec.ofNat 64 (4*(c.L+7))
  sameDelta : signExtend21 (BitVec.ofNat 21 (4*(2*c.L+19)))=BitVec.ofNat 64 (4*(2*c.L+19))
  forwardDelta : signExtend21 (BitVec.ofNat 21 (4*(c.L+12)))=BitVec.ofNat 64 (4*(c.L+12))

theorem advances_of_all (block : List Instr) (all : block.all sequentialInstruction=true) :
    ∀ i∈block, Advances i := by
  intro i hi s
  exact sequentialInstruction_pc i ((List.all_eq_true.1 all) i hi) s

theorem decoded (c : Config) (i : Nat) (inside : i<c.block.length) :
    (c.image.code[i]?).bind decodeInstruction=some (.base c.block[i]) := by
  have hlen : c.image.code.length=c.block.length := by
    have h := congrArg List.length c.decode
    simpa only [List.length_map] using h
  have hi : i<c.image.code.length := by rw [hlen]; exact inside
  have h := congrArg (fun xs => xs[i]?) c.decode
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem inside,Option.map_some] at h
  simpa only [List.getElem?_eq_getElem hi,Option.bind_some] using Option.some.inj h

theorem segment_code (c : Config) (image : Image) (start pos size : Nat)
    (inside : pos+size≤c.block.length)
    (codeAt : ∀ i<c.block.length, image.code[start+i]?=c.image.code[i]?)
    (j : Nat) (hj : j<(segment c pos size).length) :
    (image.code[(start+pos)+j]?).bind decodeInstruction=some (.base (segment c pos size)[j]) := by
  have hj' : j<size := by simpa only [segment_length c pos size inside] using hj
  rw [show (start+pos)+j=start+(pos+j) by omega,codeAt (pos+j) (by omega),decoded c (pos+j) (by omega)]
  simp only [segment,List.getElem_take,List.getElem_drop]

def preState (c : Config) (s : State) := runBlock (prelude c) s
def branchState (c : Config) (s : State) := execInstrBr (preState c s) (firstInstr c)
def sameState (c : Config) (s : State) := execInstrBr (runBlock (sameBlock c) (branchState c s)) (sameJump c)
def trialState (c : Config) (s : State) := runBlock (trialBlock c) (branchState c s)
def borrowState (c : Config) (s : State) := execInstrBr (trialState c s) borrowInstr
def forwardState (c : Config) (s : State) := execInstrBr (runBlock (forwardBlock c) (borrowState c s)) (forwardJump c)
def reverseState (c : Config) (s : State) := runBlock (reverseBlock c) (borrowState c s)
def sameSigns (c : Config) (s : State) := (preState c s).getReg .x10 == (preState c s).getReg .x11
def noBorrow (c : Config) (s : State) := (trialState c s).getReg .x12 == 0

def finalState (c : Config) (s : State) :=
  if sameSigns c s then sameState c s else if noBorrow c s then forwardState c s else reverseState c s

def cycles (c : Config) (s : State) : Nat :=
  if sameSigns c s then c.L+12 else if noBorrow c s then c.L+13 else 2*c.L+19

theorem cycles_bound (c : Config) (s : State) : cycles c s≤2*c.L+19 := by
  unfold cycles
  split
  · omega
  · split <;> omega

structure SafePaths (c : Config) (image : Image) (regions : Option MemoryRegions) (s : State) : Prop where
  prelude : Safe image regions (prelude c) s
  same : Safe image regions (sameBlock c) (branchState c s)
  trial : Safe image regions (trialBlock c) (branchState c s)
  forward : Safe image regions (forwardBlock c) (borrowState c s)
  reverse : Safe image regions (reverseBlock c) (borrowState c s)

def add4 : Config := ⟨44,SignedAddImages.add4Block,SignedAddImages.add4Image,rfl,SignedAddImages.add4_decode⟩
theorem add4_good : Good add4 where
  prefixValid := by rfl
  sameValid := by rfl
  trialValid := by rfl
  forwardValid := by rfl
  reverseValid := by rfl
  prefixPrice := by rfl
  samePrice := by rfl
  trialPrice := by rfl
  forwardPrice := by rfl
  reversePrice := by rfl
  firstAt := by rfl
  sameJumpAt := by rfl
  borrowAt := by rfl
  forwardJumpAt := by rfl
  firstDelta := by rfl
  sameDelta := by rfl
  forwardDelta := by rfl

def sub4 : Config := ⟨44,SignedAddImages.sub4Block,SignedAddImages.sub4Image,rfl,SignedAddImages.sub4_decode⟩
theorem sub4_good : Good sub4 where
  prefixValid := by rfl
  sameValid := by rfl
  trialValid := by rfl
  forwardValid := by rfl
  reverseValid := by rfl
  prefixPrice := by rfl
  samePrice := by rfl
  trialPrice := by rfl
  forwardPrice := by rfl
  reversePrice := by rfl
  firstAt := by rfl
  sameJumpAt := by rfl
  borrowAt := by rfl
  forwardJumpAt := by rfl
  firstDelta := by rfl
  sameDelta := by rfl
  forwardDelta := by rfl

def add8 : Config := ⟨88,SignedAddImages.add8Block,SignedAddImages.add8Image,rfl,SignedAddImages.add8_decode⟩
theorem add8_good : Good add8 where
  prefixValid := by rfl
  sameValid := by rfl
  trialValid := by rfl
  forwardValid := by rfl
  reverseValid := by rfl
  prefixPrice := by rfl
  samePrice := by rfl
  trialPrice := by rfl
  forwardPrice := by rfl
  reversePrice := by rfl
  firstAt := by rfl
  sameJumpAt := by rfl
  borrowAt := by rfl
  forwardJumpAt := by rfl
  firstDelta := by rfl
  sameDelta := by rfl
  forwardDelta := by rfl

def sub8 : Config := ⟨88,SignedAddImages.sub8Block,SignedAddImages.sub8Image,rfl,SignedAddImages.sub8_decode⟩
theorem sub8_good : Good sub8 where
  prefixValid := by rfl
  sameValid := by rfl
  trialValid := by rfl
  forwardValid := by rfl
  reverseValid := by rfl
  prefixPrice := by rfl
  samePrice := by rfl
  trialPrice := by rfl
  forwardPrice := by rfl
  reversePrice := by rfl
  firstAt := by rfl
  sameJumpAt := by rfl
  borrowAt := by rfl
  forwardJumpAt := by rfl
  firstDelta := by rfl
  sameDelta := by rfl
  forwardDelta := by rfl

end HermiteSVP.Lll.SignedControl

#print axioms HermiteSVP.Lll.SignedControl.add4_good
#print axioms HermiteSVP.Lll.SignedControl.sub4_good
#print axioms HermiteSVP.Lll.SignedControl.add8_good
#print axioms HermiteSVP.Lll.SignedControl.sub8_good
