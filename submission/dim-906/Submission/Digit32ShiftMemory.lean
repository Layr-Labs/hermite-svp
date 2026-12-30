import Submission.Digit32Normalization
import Submission.StraightExecution
import Submission.SignedControl
import Submission.FixedMemorySafety

namespace HermiteSVP.Lll.Digit32ShiftMemory
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 StraightExecution
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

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

private theorem store_ok (image : Image) (regions : Option MemoryRegions) (s : State)
    (rs rt : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) true=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions image s (.base (.SD rs rt offset))=true ∧
    ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align]
    rfl

private theorem sll_ok (image : Image) (regions : Option MemoryRegions) (s : State)
    (rd rs rt : Reg) : instructionMemoryAllowed regions image s (.base (.SLL rd rs rt))=true ∧
      ordinaryStep s (.base (.SLL rd rs rt))=some (execInstrBr s (.SLL rd rs rt)) := by
  constructor
  · cases regions <;> rfl
  · rfl

def leftProduct (w carry shift : Word) : Word := (w <<< (shift.toNat%64))+carry
def leftOut (w carry shift : Word) : Word := low (leftProduct w carry shift)
def leftCarry (w carry shift : Word) : Word := high (leftProduct w carry shift)
def rightCombined (w carry : Word) : Word := (carry <<< 32) ||| w
def rightOut (w carry shift : Word) : Word := rightCombined w carry >>> (shift.toNat%64)
def rightCarry (w carry shift : Word) : Word := rightCombined w carry-(rightOut w carry shift <<< (shift.toNat%64))

def leftBlock : List Instr := [
  .LD .x2 .x18 0,
  .SLL .x4 .x2 .x10,
  .ADD .x4 .x4 .x11,
  .SRLI .x11 .x4 32,
  .SLLI .x8 .x4 32,
  .SRLI .x8 .x8 32,
  .SD .x20 .x8 0]
def leftImage : Image := {code := [0x93103,0xa11233,0xb20233,0x2025593,0x2021413,0x2045413,0x8a3023],data := []}
theorem left_decoded : leftImage.code.map decodeInstruction=leftBlock.map (fun i => some (.base i)) := by rfl

theorem left_memory (s : State) :
    (runBlock leftBlock s).mem=(s.setMem (s.getReg .x20)
      (leftOut (s.getMem (s.getReg .x18)) (s.getReg .x11) (s.getReg .x10))).mem := by
  simp [runBlock,leftBlock,leftOut,leftProduct,low,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]

theorem left_carry (s : State) :
    (runBlock leftBlock s).getReg .x11=leftCarry (s.getMem (s.getReg .x18)) (s.getReg .x11) (s.getReg .x10) := by
  simp [runBlock,leftBlock,leftCarry,leftOut,leftProduct,high,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]

theorem left_out (s : State) :
    (runBlock leftBlock s).getMem (s.getReg .x20)=leftOut (s.getMem (s.getReg .x18)) (s.getReg .x11) (s.getReg .x10) := by
  simpa [MachineState.getMem,MachineState.setMem] using congrArg (fun m => m (s.getReg .x20)) (left_memory s)

theorem left_frame (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (runBlock leftBlock s).getMem address=s.getMem address := by
  simpa [MachineState.getMem,MachineState.setMem,apart] using congrArg (fun m => m address) (left_memory s)

theorem left_register (s : State) (r : Reg) (apart : r∉[.x2,.x4,.x8,.x11]) :
    (runBlock leftBlock s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem left_advances : ∀ i∈leftBlock, Advances i := by
  intro i member
  simp [leftBlock] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> rfl

theorem left_pc (s : State) : (runBlock leftBlock s).pc=s.pc+28 :=
  block_pc leftBlock left_advances s

theorem left_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (loadAllowed : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (storeAllowed : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (loadAligned : accessValid (s.getReg .x18) 8=true)
    (storeAligned : accessValid (s.getReg .x20) 8=true) : Safe image regions leftBlock s := by
  let s1 := execInstrBr s (.LD .x2 .x18 0)
  have h0 := load_ok image regions s .x2 .x18 0
    (by simpa [signExtend12] using loadAllowed) (by simpa [signExtend12] using loadAligned)
  let s2 := execInstrBr s1 (.SLL .x4 .x2 .x10)
  have h1 := sll_ok image regions s1 .x4 .x2 .x10
  let s3 := execInstrBr s2 (.ADD .x4 .x4 .x11)
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.ADD .x4 .x4 .x11) rfl
  let s4 := execInstrBr s3 (.SRLI .x11 .x4 32)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.SRLI .x11 .x4 32) rfl
  let s5 := execInstrBr s4 (.SLLI .x8 .x4 32)
  have h4 := FixedMemorySafety.pure_ok image regions s4 (.SLLI .x8 .x4 32) rfl
  let s6 := execInstrBr s5 (.SRLI .x8 .x8 32)
  have h5 := FixedMemorySafety.pure_ok image regions s5 (.SRLI .x8 .x8 32) rfl
  have pointer6 : s6.getReg .x20=s.getReg .x20 := rfl
  have h6 := store_ok image regions s6 .x20 .x8 0
    (by rw [pointer6];simpa [signExtend12] using storeAllowed)
    (by rw [pointer6];simpa [signExtend12] using storeAligned)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,True.intro⟩

theorem left_at (image : Image) (start : Nat) (bounded : start+7<2^40)
    (codeAt : ∀ i<7,image.code[start+i]?=leftImage.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAllowed : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (storeAllowed : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (loadAligned : accessValid (s.getReg .x18) 8=true)
    (storeAligned : accessValid (s.getReg .x20) 8=true) :
    execute image (7+fuel) s regions=(execute image fuel (runBlock leftBlock s) regions).charge 7 := by
  exact block_at leftBlock left_advances image start bounded
    (by intro j hj;have bound : j<7 := hj;rw [codeAt j bound];interval_cases j <;> rfl) s pc fuel regions
    (left_safe image regions s loadAllowed storeAllowed loadAligned storeAligned)

def rightBlock : List Instr := [
  .LD .x2 .x18 0,
  .SLLI .x4 .x11 32,
  .OR .x4 .x4 .x2,
  .SRL .x8 .x4 .x10,
  .SLL .x2 .x8 .x10,
  .SUB .x11 .x4 .x2,
  .SD .x20 .x8 0]
def rightImage : Image := {code := [0x93103,0x2059213,0x226233,0xa25433,0xa41133,0x402205b3,0x8a3023],data := []}
theorem right_decoded : rightImage.code.map decodeInstruction=rightBlock.map (fun i => some (.base i)) := by rfl

theorem right_memory (s : State) :
    (runBlock rightBlock s).mem=(s.setMem (s.getReg .x20)
      (rightOut (s.getMem (s.getReg .x18)) (s.getReg .x11) (s.getReg .x10))).mem := by
  simp [runBlock,rightBlock,rightOut,rightCombined,low,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]

theorem right_carry (s : State) :
    (runBlock rightBlock s).getReg .x11=rightCarry (s.getMem (s.getReg .x18)) (s.getReg .x11) (s.getReg .x10) := by
  simp [runBlock,rightBlock,rightCarry,rightOut,rightCombined,high,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]

theorem right_out (s : State) :
    (runBlock rightBlock s).getMem (s.getReg .x20)=rightOut (s.getMem (s.getReg .x18)) (s.getReg .x11) (s.getReg .x10) := by
  simpa [MachineState.getMem,MachineState.setMem] using congrArg (fun m => m (s.getReg .x20)) (right_memory s)

theorem right_frame (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (runBlock rightBlock s).getMem address=s.getMem address := by
  simpa [MachineState.getMem,MachineState.setMem,apart] using congrArg (fun m => m address) (right_memory s)

theorem right_register (s : State) (r : Reg) (apart : r∉[.x2,.x4,.x8,.x11]) :
    (runBlock rightBlock s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem right_advances : ∀ i∈rightBlock, Advances i := by
  intro i member
  simp [rightBlock] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> rfl

theorem right_pc (s : State) : (runBlock rightBlock s).pc=s.pc+28 :=
  block_pc rightBlock right_advances s

theorem right_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (loadAllowed : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (storeAllowed : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (loadAligned : accessValid (s.getReg .x18) 8=true)
    (storeAligned : accessValid (s.getReg .x20) 8=true) : Safe image regions rightBlock s := by
  let s1 := execInstrBr s (.LD .x2 .x18 0)
  have h0 := load_ok image regions s .x2 .x18 0
    (by simpa [signExtend12] using loadAllowed) (by simpa [signExtend12] using loadAligned)
  let s2 := execInstrBr s1 (.SLLI .x4 .x11 32)
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.SLLI .x4 .x11 32) rfl
  let s3 := execInstrBr s2 (.OR .x4 .x4 .x2)
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.OR .x4 .x4 .x2) rfl
  let s4 := execInstrBr s3 (.SRL .x8 .x4 .x10)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.SRL .x8 .x4 .x10) rfl
  let s5 := execInstrBr s4 (.SLL .x2 .x8 .x10)
  have h4 := sll_ok image regions s4 .x2 .x8 .x10
  let s6 := execInstrBr s5 (.SUB .x11 .x4 .x2)
  have h5 := FixedMemorySafety.pure_ok image regions s5 (.SUB .x11 .x4 .x2) rfl
  have pointer6 : s6.getReg .x20=s.getReg .x20 := rfl
  have h6 := store_ok image regions s6 .x20 .x8 0
    (by rw [pointer6];simpa [signExtend12] using storeAllowed)
    (by rw [pointer6];simpa [signExtend12] using storeAligned)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,True.intro⟩

theorem right_at (image : Image) (start : Nat) (bounded : start+7<2^40)
    (codeAt : ∀ i<7,image.code[start+i]?=rightImage.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAllowed : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (storeAllowed : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (loadAligned : accessValid (s.getReg .x18) 8=true)
    (storeAligned : accessValid (s.getReg .x20) 8=true) :
    execute image (7+fuel) s regions=(execute image fuel (runBlock rightBlock s) regions).charge 7 := by
  exact block_at rightBlock right_advances image start bounded
    (by intro j hj;have bound : j<7 := hj;rw [codeAt j bound];interval_cases j <;> rfl) s pc fuel regions
    (right_safe image regions s loadAllowed storeAllowed loadAligned storeAligned)

theorem leftProduct_toNat (w carry shift : Word) (small : shift.toNat≤31)
    (digit : Digit w) (carrySmall : carry.toNat<2^shift.toNat) :
    (leftProduct w carry shift).toNat=w.toNat*2^shift.toNat+carry.toNat := by
  have count : shift.toNat%64=shift.toNat := Nat.mod_eq_of_lt (by omega)
  have fit := shift_product_fit w.toNat carry.toNat shift.toNat digit (by omega) carrySmall
  unfold leftProduct
  rw [count,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : w.toNat*2^shift.toNat<2^64),Nat.mod_eq_of_lt fit]

theorem left_spec (w carry shift : Word) (small : shift.toNat≤31)
    (digit : Digit w) (carrySmall : carry.toNat<2^shift.toNat) :
    Digit (leftOut w carry shift) ∧ (leftCarry w carry shift).toNat<2^shift.toNat ∧
      (leftOut w carry shift).toNat=(w.toNat*2^shift.toNat+carry.toNat)%base ∧
      (leftCarry w carry shift).toNat=(w.toNat*2^shift.toNat+carry.toNat)/base := by
  have number := leftProduct_toNat w carry shift small digit carrySmall
  have product : w.toNat*2^shift.toNat+carry.toNat<2^shift.toNat*base := by
    have bound : w.toNat<base := digit
    nlinarith
  refine ⟨low_digit _,?_,?_,?_⟩
  · rw [leftCarry,high_toNat,number]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<base)).mpr product
  · rw [leftOut,low_toNat,number]
  · rw [leftCarry,high_toNat,number]

/-- OR concatenates two valid32-bit digits exactly inside one64-bit word. -/
theorem rightCombined_toNat (w carry : Word) (digit : Digit w) (carryDigit : Digit carry) :
    (rightCombined w carry).toNat=w.toNat+base*carry.toNat := by
  have fit : carry.toNat*2^32<2^64 := by
    have bound := Nat.mul_lt_mul_of_pos_right carryDigit (by decide : 0<base)
    exact bound
  unfold rightCombined
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt fit]
  rw [Nat.mul_comm carry.toNat,← Nat.two_pow_add_eq_or_of_lt digit]
  change base*carry.toNat+w.toNat=w.toNat+base*carry.toNat
  omega

theorem right_spec (w carry shift : Word) (small : shift.toNat≤31)
    (digit : Digit w) (carrySmall : carry.toNat<2^shift.toNat) :
    Digit (rightOut w carry shift) ∧ (rightCarry w carry shift).toNat<2^shift.toNat ∧
      (rightOut w carry shift).toNat=(w.toNat+base*carry.toNat)/2^shift.toNat ∧
      (rightCarry w carry shift).toNat=(w.toNat+base*carry.toNat)%2^shift.toNat := by
  have scale : 2^shift.toNat≤base := pow_le_pow_right₀ (by decide) (by omega)
  have carryDigit : Digit carry := carrySmall.trans_le scale
  have count : shift.toNat%64=shift.toNat := Nat.mod_eq_of_lt (by omega)
  have combined := rightCombined_toNat w carry digit carryDigit
  have positive : 0<2^shift.toNat := pow_pos (by decide) _
  have output : (rightOut w carry shift).toNat=(w.toNat+base*carry.toNat)/2^shift.toNat := by
    rw [rightOut,BitVec.toNat_ushiftRight,count,Nat.shiftRight_eq_div_pow,combined]
  have productBound : w.toNat+base*carry.toNat<base*2^shift.toNat := by
    have bound : w.toNat<base := digit
    nlinarith
  have wide : w.toNat+base*carry.toNat<2^64 := by
    exact productBound.trans_le (Nat.mul_le_mul_left base scale)
  have shiftBack : (rightOut w carry shift <<< (shift.toNat%64)).toNat=
      (w.toNat+base*carry.toNat)/2^shift.toNat*2^shift.toNat := by
    rw [BitVec.toNat_shiftLeft,count,Nat.shiftLeft_eq,output]
    exact Nat.mod_eq_of_lt ((Nat.div_mul_le_self _ _).trans_lt wide)
  have subtractSafe : rightOut w carry shift <<< (shift.toNat%64)≤rightCombined w carry := by
    rw [BitVec.le_def,shiftBack,combined]
    exact Nat.div_mul_le_self _ _
  have carryValue : (rightCarry w carry shift).toNat=(w.toNat+base*carry.toNat)%2^shift.toNat := by
    rw [rightCarry,BitVec.toNat_sub_of_le subtractSafe,combined,shiftBack]
    have split := Nat.mod_add_div (w.toNat+base*carry.toNat) (2^shift.toNat)
    rw [Nat.mul_comm (2^shift.toNat)] at split
    omega
  exact ⟨by rw [Digit,output];exact (Nat.div_lt_iff_lt_mul positive).mpr productBound,
    by rw [carryValue];exact Nat.mod_lt _ positive,output,carryValue⟩

theorem left_exact (s : State) (small : (s.getReg .x10).toNat≤31)
    (digit : Digit (s.getMem (s.getReg .x18)))
    (carrySmall : (s.getReg .x11).toNat<2^(s.getReg .x10).toNat) :
    let t := runBlock leftBlock s
    (t.getMem (s.getReg .x20)).toNat=
      ((s.getMem (s.getReg .x18)).toNat*2^(s.getReg .x10).toNat+(s.getReg .x11).toNat)%base ∧
    (t.getReg .x11).toNat=
      ((s.getMem (s.getReg .x18)).toNat*2^(s.getReg .x10).toNat+(s.getReg .x11).toNat)/base := by
  dsimp only
  rw [left_out,left_carry]
  exact (left_spec _ _ _ small digit carrySmall).2.2

theorem right_exact (s : State) (small : (s.getReg .x10).toNat≤31)
    (digit : Digit (s.getMem (s.getReg .x18)))
    (carrySmall : (s.getReg .x11).toNat<2^(s.getReg .x10).toNat) :
    let t := runBlock rightBlock s
    (t.getMem (s.getReg .x20)).toNat=
      ((s.getMem (s.getReg .x18)).toNat+base*(s.getReg .x11).toNat)/2^(s.getReg .x10).toNat ∧
    (t.getReg .x11).toNat=
      ((s.getMem (s.getReg .x18)).toNat+base*(s.getReg .x11).toNat)%2^(s.getReg .x10).toNat := by
  dsimp only
  rw [right_out,right_carry]
  exact (right_spec _ _ _ small digit carrySmall).2.2

namespace Loop
inductive Kind where | left | right deriving DecidableEq

def Kind.block : Kind → List Instr | .left => leftBlock | .right => rightBlock
def Kind.image : Kind → Image | .left => leftImage | .right => rightImage
def Kind.delta : Kind → BitVec 12 | .left => 8 | .right => -8
def Kind.offset (kind : Kind) (i : Nat) : Word :=
  match kind with | .left => BitVec.ofNat 64 (8*i) | .right => -BitVec.ofNat 64 (8*i)
def Kind.out : Kind → Word → Word → Word → Word | .left => leftOut | .right => rightOut
def Kind.carry : Kind → Word → Word → Word → Word | .left => leftCarry | .right => rightCarry

def leaf (kind : Kind) (s : State) : State := runBlock kind.block s
def advanceBlock (kind : Kind) : List Instr :=
  [.ADDI .x18 .x18 kind.delta,.ADDI .x20 .x20 kind.delta,.ADDI .x21 .x21 (-1)]
def advanced (kind : Kind) (s : State) : State := runBlock (advanceBlock kind) (leaf kind s)
def round (kind : Kind) (s : State) : State := execInstrBr (advanced kind s) (.BNE .x21 .x0 (-40))
def repeatRounds (kind : Kind) (count : Nat) (s : State) : State := (round kind)^[count] s

theorem repeatRounds_zero (kind : Kind) (s : State) : repeatRounds kind 0 s=s := rfl
theorem repeatRounds_succ (kind : Kind) (count : Nat) (s : State) :
    repeatRounds kind (count+1) s=repeatRounds kind count (round kind s) :=
  Function.iterate_succ_apply (round kind) count s

theorem leaf_register (kind : Kind) (s : State) (r : Reg) (apart : r∉[.x2,.x4,.x8,.x11]) :
    (leaf kind s).getReg r=s.getReg r := by
  cases kind
  · exact left_register s r apart
  · exact right_register s r apart

theorem leaf_memory (kind : Kind) (s : State) :
    (leaf kind s).mem=(s.setMem (s.getReg .x20)
      (kind.out (s.getMem (s.getReg .x18)) (s.getReg .x11) (s.getReg .x10))).mem := by
  cases kind
  · exact left_memory s
  · exact right_memory s

theorem leaf_carry (kind : Kind) (s : State) :
    (leaf kind s).getReg .x11=kind.carry (s.getMem (s.getReg .x18)) (s.getReg .x11) (s.getReg .x10) := by
  cases kind
  · exact left_carry s
  · exact right_carry s

theorem leaf_pc (kind : Kind) (s : State) : (leaf kind s).pc=s.pc+28 := by
  cases kind
  · exact left_pc s
  · exact right_pc s

theorem advance_memory (kind : Kind) (s : State) : (runBlock (advanceBlock kind) s).mem=s.mem := rfl

theorem advance_pc (kind : Kind) (s : State) : (runBlock (advanceBlock kind) s).pc=s.pc+12 := by
  simp [advanceBlock,runBlock,execInstrBr,MachineState.setPC,BitVec.add_assoc]

theorem advance_register (kind : Kind) (s : State) (r : Reg) (apart : r∉[.x18,.x20,.x21]) :
    (runBlock (advanceBlock kind) s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem advance_pointers (kind : Kind) (s : State) :
    (runBlock (advanceBlock kind) s).getReg .x18=s.getReg .x18+kind.offset 1 ∧
    (runBlock (advanceBlock kind) s).getReg .x20=s.getReg .x20+kind.offset 1 ∧
    (runBlock (advanceBlock kind) s).getReg .x21=s.getReg .x21-1 := by
  cases kind <;> refine ⟨rfl,rfl,?_⟩
  all_goals change s.getReg .x21+signExtend12 (-1)=s.getReg .x21-1
  all_goals rw [BitVec.sub_eq_add_neg];rfl

theorem bne_memory (s : State) : (execInstrBr s (.BNE .x21 .x0 (-40))).mem=s.mem :=
  (MachineData.branch_data s .x21 .x0 (-40)).mem

theorem bne_register (s : State) (r : Reg) :
    (execInstrBr s (.BNE .x21 .x0 (-40))).getReg r=s.getReg r :=
  (MachineData.branch_data s .x21 .x0 (-40)).getReg r

theorem round_memory (kind : Kind) (s : State) :
    (round kind s).mem=(s.setMem (s.getReg .x20)
      (kind.out (s.getMem (s.getReg .x18)) (s.getReg .x11) (s.getReg .x10))).mem := by
  rw [round,bne_memory,advanced,advance_memory,leaf_memory]

theorem round_register (kind : Kind) (s : State) (r : Reg)
    (apart : r∉[.x2,.x4,.x8,.x11,.x18,.x20,.x21]) :
    (round kind s).getReg r=s.getReg r := by
  rw [round,bne_register,advanced,advance_register kind _ r (by simp_all),leaf_register kind s r (by simp_all)]

theorem round_pointers (kind : Kind) (s : State) :
    (round kind s).getReg .x18=s.getReg .x18+kind.offset 1 ∧
    (round kind s).getReg .x20=s.getReg .x20+kind.offset 1 ∧
    (round kind s).getReg .x21=s.getReg .x21-1 := by
  simp only [round,bne_register]
  have args := advance_pointers kind (leaf kind s)
  simp only [leaf_register kind s .x18 (by simp),leaf_register kind s .x20 (by simp),
    leaf_register kind s .x21 (by simp)] at args
  exact args

theorem round_carry (kind : Kind) (s : State) :
    (round kind s).getReg .x11=kind.carry (s.getMem (s.getReg .x18)) (s.getReg .x11) (s.getReg .x10) := by
  rw [round,bne_register,advanced,advance_register kind _ .x11 (by simp),leaf_carry]

structure Fragment (kind : Kind) (image : Image) (start : Nat) : Prop where
  leafCode : ∀ i<7,image.code[start+i]?=kind.image.code[i]?
  advances : ∀ j (hj : j<3),
    (image.code[start+7+j]?).bind decodeInstruction=some (.base (advanceBlock kind)[j])
  branch : (image.code[start+10]?).bind decodeInstruction=some (.base (.BNE .x21 .x0 (-40)))

theorem leaf_at (kind : Kind) (image : Image) (start : Nat) (bounded : start+7<2^40)
    (codeAt : ∀ i<7,image.code[start+i]?=kind.image.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAllowed : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (storeAllowed : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (loadAligned : accessValid (s.getReg .x18) 8=true)
    (storeAligned : accessValid (s.getReg .x20) 8=true) :
    execute image (7+fuel) s regions=(execute image fuel (leaf kind s) regions).charge 7 := by
  cases kind
  · exact left_at image start bounded codeAt s pc fuel regions loadAllowed storeAllowed loadAligned storeAligned
  · exact right_at image start bounded codeAt s pc fuel regions loadAllowed storeAllowed loadAligned storeAligned

theorem advanced_pc (kind : Kind) (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (advanced kind s).pc=BitVec.ofNat 64 (4096+4*(start+10)) := by
  rw [advanced,advance_pc,leaf_pc,pc]
  have eq : 4096+4*start+28+12=4096+4*(start+10) := by omega
  simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq

theorem round_at (kind : Kind) (image : Image) (start : Nat) (bounded : start+11<2^40)
    (fragment : Fragment kind image start)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadAllowed : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (storeAllowed : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (loadAligned : accessValid (s.getReg .x18) 8=true)
    (storeAligned : accessValid (s.getReg .x20) 8=true) :
    execute image (11+fuel) s regions=(execute image fuel (round kind s) regions).charge 11 := by
  have leafPC : (leaf kind s).pc=BitVec.ofNat 64 (4096+4*(start+7)) := by
    rw [leaf_pc,pc]
    have eq : 4096+4*start+28=4096+4*(start+7) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  have advanceAt (f : Nat) : execute image (3+f) (leaf kind s) regions=
      (execute image f (advanced kind s) regions).charge 3 := by
    exact registerBlock_at (advanceBlock kind) (by simp [advanceBlock,pureRegister]) image (start+7)
      (by change start+7+3<2^40;omega) fragment.advances (leaf kind s) leafPC f regions
  have branchAt (f : Nat) : execute image (1+f) (advanced kind s) regions=
      (execute image f (round kind s) regions).charge 1 := by
    have h := ordinary_step image (advanced kind s) f regions (.BNE .x21 .x0 (-40))
      (fetch_of_code image (advanced kind s) (start+10) _ (by omega)
        (advanced_pc kind s start pc) fragment.branch) (by cases regions <;> rfl) rfl
    simpa only [Nat.add_comm,show instructionCycles (.base (.BNE .x21 .x0 (-40)))=1 from rfl,round] using h
  rw [show 11+fuel=7+(3+(1+fuel)) by omega,
    leaf_at kind image start (by omega) fragment.leafCode s pc _ regions loadAllowed storeAllowed loadAligned storeAligned,
    advanceAt,branchAt,charge_add,charge_add]

def loopPC (start count : Nat) : Word :=
  if count=0 then BitVec.ofNat 64 (4096+4*(start+11)) else BitVec.ofNat 64 (4096+4*start)

theorem round_counter (kind : Kind) (s : State) (count : Nat)
    (counter : s.getReg .x21=BitVec.ofNat 64 (count+1)) :
    (round kind s).getReg .x21=BitVec.ofNat 64 count := by
  rw [(round_pointers kind s).2.2,counter,BitVec.ofNat_add]
  bv_omega

theorem branch_pc (s : State) (start count : Nat) (bound : count<2^64)
    (counter : s.getReg .x21=BitVec.ofNat 64 count)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+10))) :
    (execInstrBr s (.BNE .x21 .x0 (-40))).pc=loopPC start count := by
  change (if s.getReg .x21 != 0 then s.setPC (s.pc+signExtend13 (-40))
    else s.setPC (s.pc+4)).pc=_
  rw [counter]
  by_cases zero : count=0
  · subst count
    change s.pc+4=loopPC start 0
    rw [pc,loopPC,ite_eq_left rfl]
    have eq : 4096+4*(start+10)+4=4096+4*(start+11) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  · have nonzero : (BitVec.ofNat 64 count : Word)≠0 := by
      intro same
      have equal := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at equal
      exact zero equal
    have unequal : ((BitVec.ofNat 64 count : Word) != 0)=true := by
      simpa only [bne_iff_ne] using nonzero
    rw [unequal]
    change s.pc+signExtend13 (-40)=loopPC start count
    rw [pc,loopPC,ite_eq_right zero]
    have eq : 4096+4*start+40=4096+4*(start+10) := by omega
    change BitVec.ofNat 64 (4096+4*(start+10))+(-40 : Word)=_
    rw [← eq,BitVec.ofNat_add]
    bv_omega

theorem round_pc (kind : Kind) (s : State) (start count : Nat) (bound : count<2^64)
    (counter : s.getReg .x21=BitVec.ofNat 64 (count+1))
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (round kind s).pc=loopPC start count := by
  apply branch_pc (advanced kind s) start count bound
  · have eq := round_counter kind s count counter
    simpa only [round,bne_register] using eq
  · exact advanced_pc kind s start pc

def Access (kind : Kind) (image : Image) (regions : Option MemoryRegions) (src dst : Word) (count : Nat) : Prop :=
  ∀ i<count, MemoryCopy.allows regions image (src+kind.offset i) false=true ∧
    MemoryCopy.allows regions image (dst+kind.offset i) true=true ∧
    accessValid (src+kind.offset i) 8=true ∧ accessValid (dst+kind.offset i) 8=true

theorem address_next (kind : Kind) (base : Word) (i : Nat) :
    (base+kind.offset 1)+kind.offset i=base+kind.offset (i+1) := by
  have eq : 8*(i+1)=8+8*i := by omega
  cases kind <;> simp only [Kind.offset,eq,BitVec.ofNat_add]
  all_goals bv_omega

theorem address_zero (kind : Kind) (base : Word) : base+kind.offset 0=base := by
  cases kind <;> simp only [Kind.offset] <;> bv_omega

theorem Access.tail (kind : Kind) (image : Image) (regions : Option MemoryRegions) (src dst : Word) (count : Nat)
    (access : Access kind image regions src dst (count+1)) :
    Access kind image regions (src+kind.offset 1) (dst+kind.offset 1) count := by
  intro i hi
  have h := access (i+1) (Nat.succ_lt_succ hi)
  have eq := congrArg₂ (fun a b : Word =>
    MemoryCopy.allows regions image a false=true ∧
    MemoryCopy.allows regions image b true=true ∧
    accessValid a 8=true ∧ accessValid b 8=true)
    (address_next kind src i) (address_next kind dst i)
  exact eq.mpr h

private theorem traversal_cps (image : Image) (regions : Option MemoryRegions)
    (step : State → State) (repeater : Nat → State → State)
    (zero : ∀s,repeater 0 s=s)
    (succ : ∀n s,repeater (n+1) s=repeater n (step s))
    (Ready : Nat → State → Prop)
    (next : ∀n s,Ready (n+1) s → Ready n (step s))
    (one : ∀n s,Ready (n+1) s → ∀fuel,execute image (11+fuel) s regions=
      (execute image fuel (step s) regions).charge 11)
    (count : Nat) (s : State) (ready : Ready count s) (fuel : Nat) :
    execute image (11*count+fuel) s regions=
      (execute image fuel (repeater count s) regions).charge (11*count) := by
  induction count generalizing s with
  | zero => rw [Nat.mul_zero,Nat.zero_add,zero,charge_zero]
  | succ count ih =>
    have recur := ih (step s) (next count s ready)
    calc
      execute image (11*(count+1)+fuel) s regions=
        (execute image (11*count+fuel) (step s) regions).charge 11 := by
          rw [show 11*(count+1)+fuel=11+(11*count+fuel) by omega]
          exact one count s ready (11*count+fuel)
      _ = ((execute image fuel (repeater count (step s)) regions).charge (11*count)).charge 11 :=
        congrArg (fun result => result.charge 11) recur
      _ = (execute image fuel (repeater (count+1) s) regions).charge (11*(count+1)) := by
        rw [succ,charge_add,Nat.mul_succ,Nat.add_comm 11 (11*count)]

/-- Complete forward or backward normalization loop with exact11cycles per digit. -/
theorem loop_at (kind : Kind) (image : Image) (start : Nat) (bounded : start+11<2^40)
    (fragment : Fragment kind image start) (regions : Option MemoryRegions)
    (count : Nat) (countBound : count<2^64) (s : State)
    (counter : s.getReg .x21=BitVec.ofNat 64 count) (pc : s.pc=loopPC start count)
    (access : Access kind image regions (s.getReg .x18) (s.getReg .x20) count) (fuel : Nat) :
    execute image (11*count+fuel) s regions=
      (execute image fuel (repeatRounds kind count s) regions).charge (11*count) := by
  let Ready : Nat → State → Prop := fun n state => n<2^64 ∧
    state.getReg .x21=BitVec.ofNat 64 n ∧ state.pc=loopPC start n ∧
    Access kind image regions (state.getReg .x18) (state.getReg .x20) n
  apply traversal_cps image regions (round kind) (repeatRounds kind)
    (repeatRounds_zero kind) (repeatRounds_succ kind) Ready ?_ ?_ count s
    (show Ready count s from ⟨countBound,counter,pc,access⟩) fuel
  · intro n state ready
    rcases ready with ⟨bound,counter,pc,access⟩
    have startPC : state.pc=BitVec.ofNat 64 (4096+4*start) := by
      simpa only [loopPC,show n+1≠0 by omega,ite_false] using pc
    refine ⟨by omega,round_counter kind state n counter,round_pc kind state start n (by omega) counter startPC,?_⟩
    have pointers := round_pointers kind state
    have eq := congrArg₂ (fun a b => Access kind image regions a b n) pointers.1 pointers.2.1
    exact eq.mpr (Access.tail kind image regions _ _ n access)
  · intro n state ready rest
    rcases ready with ⟨bound,counter,pc,access⟩
    have startPC : state.pc=BitVec.ofNat 64 (4096+4*start) := by
      simpa only [loopPC,show n+1≠0 by omega,ite_false] using pc
    have first := access 0 (Nat.zero_lt_succ n)
    have eq := congrArg₂ (fun a b : Word => MemoryCopy.allows regions image a false=true ∧
      MemoryCopy.allows regions image b true=true ∧ accessValid a 8=true ∧ accessValid b 8=true)
      (address_zero kind (state.getReg .x18)) (address_zero kind (state.getReg .x20))
    have first := eq.mp first
    exact round_at kind image start bounded fragment state startPC rest regions
      first.1 first.2.1 first.2.2.1 first.2.2.2

theorem repeat_register (kind : Kind) (count : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x4,.x8,.x11,.x18,.x20,.x21]) :
    (repeatRounds kind count s).getReg r=s.getReg r := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    rw [repeatRounds_succ]
    exact (ih (round kind s)).trans (round_register kind s r apart)

theorem repeat_pointers (kind : Kind) (count : Nat) (s : State) :
    (repeatRounds kind count s).getReg .x18=s.getReg .x18+kind.offset count ∧
    (repeatRounds kind count s).getReg .x20=s.getReg .x20+kind.offset count := by
  induction count generalizing s with
  | zero =>
    rw [repeatRounds_zero]
    exact ⟨(address_zero kind (s.getReg .x18)).symm,(address_zero kind (s.getReg .x20)).symm⟩
  | succ count ih =>
    rw [repeatRounds_succ]
    have next := ih (round kind s)
    have pointers := round_pointers kind s
    exact ⟨next.1.trans ((congrArg (fun p => p+kind.offset count) pointers.1).trans
      (address_next kind (s.getReg .x18) count)),
      next.2.trans ((congrArg (fun p => p+kind.offset count) pointers.2.1).trans
      (address_next kind (s.getReg .x20) count))⟩

theorem repeat_counter (kind : Kind) (count : Nat) (s : State)
    (counter : s.getReg .x21=BitVec.ofNat 64 count) : (repeatRounds kind count s).getReg .x21=0 := by
  induction count generalizing s with
  | zero => exact counter
  | succ count ih =>
    rw [repeatRounds_succ]
    exact ih (round kind s) (round_counter kind s count counter)

theorem repeat_pc (kind : Kind) (start count : Nat) (bound : count<2^64) (s : State)
    (counter : s.getReg .x21=BitVec.ofNat 64 count) (pc : s.pc=loopPC start count) :
    (repeatRounds kind count s).pc=BitVec.ofNat 64 (4096+4*(start+11)) := by
  induction count generalizing s with
  | zero => exact pc
  | succ count ih =>
    rw [repeatRounds_succ]
    have startPC : s.pc=BitVec.ofNat 64 (4096+4*start) := by
      simpa only [loopPC,show count+1≠0 by omega,ite_false] using pc
    exact ih (by omega) (round kind s) (round_counter kind s count counter)
      (round_pc kind s start count (by omega) counter startPC)

private theorem memory_frame (s t : State) (dst val address : Word)
    (memory : t.mem=(s.setMem dst val).mem) (apart : address≠dst) :
    t.getMem address=s.getMem address := by
  change t.mem address=s.mem address
  rw [memory]
  simp [MachineState.setMem,apart]

theorem repeat_frame (kind : Kind) (count : Nat) (s : State) (address : Word)
    (outside : ∀ i<count,address≠s.getReg .x20+kind.offset i) :
    (repeatRounds kind count s).getMem address=s.getMem address := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    rw [repeatRounds_succ]
    have nextOutside : ∀i<count,address≠(round kind s).getReg .x20+kind.offset i := by
      intro i hi equal
      have eq := (congrArg (fun p => p+kind.offset i) (round_pointers kind s).2.1).trans
        (address_next kind (s.getReg .x20) i)
      exact outside (i+1) (Nat.succ_lt_succ hi) (equal.trans eq)
    have tail := ih (round kind s) nextOutside
    have first := outside 0 (Nat.zero_lt_succ count)
    have apart : address≠s.getReg .x20 := by
      intro eq
      exact first (eq.trans (address_zero kind (s.getReg .x20)).symm)
    exact tail.trans (memory_frame s (round kind s) _ _ address (round_memory kind s) apart)

end Loop
end HermiteSVP.Lll.Digit32ShiftMemory
