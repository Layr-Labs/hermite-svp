import Submission.Digit32AddSub
import Submission.StraightExecution
import Submission.SignedControl
import Submission.FixedMemorySafety

/-! Eight-instruction binary and six-instruction one-source radix-2^32 leaves.
Both inputs are read before the output is written; cell routines require disjoint output storage. -/
namespace HermiteSVP.Lll.Digit32AddSubMemory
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

def addBlock : List Instr := [
  .LD .x2 .x18 0,
  .LD .x3 .x19 0,
  .ADD .x4 .x2 .x3,
  .ADD .x4 .x4 .x11,
  .SRLI .x11 .x4 32,
  .SLLI .x8 .x4 32,
  .SRLI .x8 .x8 32,
  .SD .x20 .x8 0]
def addImage : Image := {code := [0x93103,0x9b183,0x310233,0xb20233,0x2025593,0x2021413,0x2045413,0x8a3023],data := []}
theorem add_decoded : addImage.code.map decodeInstruction=addBlock.map (fun i => some (.base i)) := by rfl
theorem add_memory (s : State) : (runBlock addBlock s).mem=(s.setMem (s.getReg .x20) (addBackOut (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x19)) (s.getReg .x11))).mem := by
  simp [runBlock,addBlock,addBackOut,addBackSum,low,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]
theorem add_carry (s : State) : (runBlock addBlock s).getReg .x11=addBackCarry (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x19)) (s.getReg .x11) := by
  simp [runBlock,addBlock,addBackCarry,addBackSum,high,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]
theorem add_out (s : State) : (runBlock addBlock s).getMem (s.getReg .x20)=addBackOut (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x19)) (s.getReg .x11) := by
  simpa [MachineState.getMem,MachineState.setMem] using congrArg (fun m => m (s.getReg .x20)) (add_memory s)
theorem add_frame (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (runBlock addBlock s).getMem address=s.getMem address := by
  simpa [MachineState.getMem,MachineState.setMem,apart] using congrArg (fun m => m address) (add_memory s)
theorem add_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x4,.x8,.x11]) :
    (runBlock addBlock s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem add_pc (s : State) : (runBlock addBlock s).pc=s.pc+32 := by
  exact block_pc addBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem add_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (loadA : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadB : MemoryCopy.allows regions image (s.getReg .x19) false=true)
    (storeOut : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedA : accessValid (s.getReg .x18) 8=true)
    (alignedB : accessValid (s.getReg .x19) 8=true)
    (alignedOut : accessValid (s.getReg .x20) 8=true) : Safe image regions addBlock s := by
  have pointer0 : s.getReg .x18=s.getReg .x18 := rfl
  have h0 := load_ok image regions s .x2 .x18 0
    (by rw [pointer0]; simpa [signExtend12] using loadA)
    (by rw [pointer0]; simpa [signExtend12] using alignedA)
  let s1 := execInstrBr s (.LD .x2 .x18 0)
  have pointer1 : s1.getReg .x19=s.getReg .x19 := rfl
  have h1 := load_ok image regions s1 .x3 .x19 0
    (by rw [pointer1]; simpa [signExtend12] using loadB)
    (by rw [pointer1]; simpa [signExtend12] using alignedB)
  let s2 := execInstrBr s1 (.LD .x3 .x19 0)
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.ADD .x4 .x2 .x3) rfl
  let s3 := execInstrBr s2 (.ADD .x4 .x2 .x3)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.ADD .x4 .x4 .x11) rfl
  let s4 := execInstrBr s3 (.ADD .x4 .x4 .x11)
  have h4 := FixedMemorySafety.pure_ok image regions s4 (.SRLI .x11 .x4 32) rfl
  let s5 := execInstrBr s4 (.SRLI .x11 .x4 32)
  have h5 := FixedMemorySafety.pure_ok image regions s5 (.SLLI .x8 .x4 32) rfl
  let s6 := execInstrBr s5 (.SLLI .x8 .x4 32)
  have h6 := FixedMemorySafety.pure_ok image regions s6 (.SRLI .x8 .x8 32) rfl
  let s7 := execInstrBr s6 (.SRLI .x8 .x8 32)
  have pointer7 : s7.getReg .x20=s.getReg .x20 := rfl
  have h7 := store_ok image regions s7 .x20 .x8 0
    (by rw [pointer7]; simpa [signExtend12] using storeOut)
    (by rw [pointer7]; simpa [signExtend12] using alignedOut)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,True.intro⟩
theorem add_at (image : Image) (start : Nat) (bounded : start+8<2^40)
    (codeAt : ∀i<8,image.code[start+i]?=addImage.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadA : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadB : MemoryCopy.allows regions image (s.getReg .x19) false=true)
    (storeOut : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedA : accessValid (s.getReg .x18) 8=true)
    (alignedB : accessValid (s.getReg .x19) 8=true)
    (alignedOut : accessValid (s.getReg .x20) 8=true) :
    execute image (8+fuel) s regions=(execute image fuel (runBlock addBlock s) regions).charge 8 := by
  exact block_at addBlock (SignedControl.advances_of_all _ (by rfl)) image start bounded
    (by intro j hj; have small : j<8 := hj; rw [codeAt j small]; interval_cases j <;> rfl)
    s pc fuel regions (add_safe image regions s loadA loadB storeOut alignedA alignedB alignedOut)

def subBlock : List Instr := [
  .LD .x2 .x18 0,
  .LD .x3 .x19 0,
  .ADD .x3 .x3 .x11,
  .SLTU .x11 .x2 .x3,
  .SUB .x4 .x2 .x3,
  .SLLI .x8 .x4 32,
  .SRLI .x8 .x8 32,
  .SD .x20 .x8 0]
def subImage : Image := {code := [0x93103,0x9b183,0xb181b3,0x3135b3,0x40310233,0x2021413,0x2045413,0x8a3023],data := []}
theorem sub_decoded : subImage.code.map decodeInstruction=subBlock.map (fun i => some (.base i)) := by rfl
theorem sub_memory (s : State) : (runBlock subBlock s).mem=(s.setMem (s.getReg .x20) (subOut (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x19)) (s.getReg .x11))).mem := by
  simp [runBlock,subBlock,subOut,subSum,low,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]
theorem sub_carry (s : State) : (runBlock subBlock s).getReg .x11=subCarry (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x19)) (s.getReg .x11) := by
  simp [runBlock,subBlock,subCarry,subSum,borrow,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]
  rfl
theorem sub_out (s : State) : (runBlock subBlock s).getMem (s.getReg .x20)=subOut (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x19)) (s.getReg .x11) := by
  simpa [MachineState.getMem,MachineState.setMem] using congrArg (fun m => m (s.getReg .x20)) (sub_memory s)
theorem sub_frame (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (runBlock subBlock s).getMem address=s.getMem address := by
  simpa [MachineState.getMem,MachineState.setMem,apart] using congrArg (fun m => m address) (sub_memory s)
theorem sub_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x4,.x8,.x11]) :
    (runBlock subBlock s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem sub_pc (s : State) : (runBlock subBlock s).pc=s.pc+32 := by
  exact block_pc subBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem sub_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (loadA : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadB : MemoryCopy.allows regions image (s.getReg .x19) false=true)
    (storeOut : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedA : accessValid (s.getReg .x18) 8=true)
    (alignedB : accessValid (s.getReg .x19) 8=true)
    (alignedOut : accessValid (s.getReg .x20) 8=true) : Safe image regions subBlock s := by
  have pointer0 : s.getReg .x18=s.getReg .x18 := rfl
  have h0 := load_ok image regions s .x2 .x18 0
    (by rw [pointer0]; simpa [signExtend12] using loadA)
    (by rw [pointer0]; simpa [signExtend12] using alignedA)
  let s1 := execInstrBr s (.LD .x2 .x18 0)
  have pointer1 : s1.getReg .x19=s.getReg .x19 := rfl
  have h1 := load_ok image regions s1 .x3 .x19 0
    (by rw [pointer1]; simpa [signExtend12] using loadB)
    (by rw [pointer1]; simpa [signExtend12] using alignedB)
  let s2 := execInstrBr s1 (.LD .x3 .x19 0)
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.ADD .x3 .x3 .x11) rfl
  let s3 := execInstrBr s2 (.ADD .x3 .x3 .x11)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.SLTU .x11 .x2 .x3) rfl
  let s4 := execInstrBr s3 (.SLTU .x11 .x2 .x3)
  have h4 := FixedMemorySafety.pure_ok image regions s4 (.SUB .x4 .x2 .x3) rfl
  let s5 := execInstrBr s4 (.SUB .x4 .x2 .x3)
  have h5 := FixedMemorySafety.pure_ok image regions s5 (.SLLI .x8 .x4 32) rfl
  let s6 := execInstrBr s5 (.SLLI .x8 .x4 32)
  have h6 := FixedMemorySafety.pure_ok image regions s6 (.SRLI .x8 .x8 32) rfl
  let s7 := execInstrBr s6 (.SRLI .x8 .x8 32)
  have pointer7 : s7.getReg .x20=s.getReg .x20 := rfl
  have h7 := store_ok image regions s7 .x20 .x8 0
    (by rw [pointer7]; simpa [signExtend12] using storeOut)
    (by rw [pointer7]; simpa [signExtend12] using alignedOut)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,True.intro⟩
theorem sub_at (image : Image) (start : Nat) (bounded : start+8<2^40)
    (codeAt : ∀i<8,image.code[start+i]?=subImage.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadA : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadB : MemoryCopy.allows regions image (s.getReg .x19) false=true)
    (storeOut : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedA : accessValid (s.getReg .x18) 8=true)
    (alignedB : accessValid (s.getReg .x19) 8=true)
    (alignedOut : accessValid (s.getReg .x20) 8=true) :
    execute image (8+fuel) s regions=(execute image fuel (runBlock subBlock s) regions).charge 8 := by
  exact block_at subBlock (SignedControl.advances_of_all _ (by rfl)) image start bounded
    (by intro j hj; have small : j<8 := hj; rw [codeAt j small]; interval_cases j <;> rfl)
    s pc fuel regions (sub_safe image regions s loadA loadB storeOut alignedA alignedB alignedOut)

def addTailBlock : List Instr := [
  .LD .x2 .x18 0,
  .ADD .x4 .x2 .x11,
  .SRLI .x11 .x4 32,
  .SLLI .x8 .x4 32,
  .SRLI .x8 .x8 32,
  .SD .x20 .x8 0]
def addTailImage : Image := {code := [0x93103,0xb10233,0x2025593,0x2021413,0x2045413,0x8a3023],data := []}
theorem addTail_decoded : addTailImage.code.map decodeInstruction=addTailBlock.map (fun i => some (.base i)) := by rfl
theorem addTail_memory (s : State) : (runBlock addTailBlock s).mem=(s.setMem (s.getReg .x20) (addBackOut (s.getMem (s.getReg .x18)) 0 (s.getReg .x11))).mem := by
  simp [runBlock,addTailBlock,addBackOut,addBackSum,low,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]
theorem addTail_carry (s : State) : (runBlock addTailBlock s).getReg .x11=addBackCarry (s.getMem (s.getReg .x18)) 0 (s.getReg .x11) := by
  simp [runBlock,addTailBlock,addBackCarry,addBackSum,high,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]
theorem addTail_out (s : State) : (runBlock addTailBlock s).getMem (s.getReg .x20)=addBackOut (s.getMem (s.getReg .x18)) 0 (s.getReg .x11) := by
  simpa [MachineState.getMem,MachineState.setMem] using congrArg (fun m => m (s.getReg .x20)) (addTail_memory s)
theorem addTail_frame (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (runBlock addTailBlock s).getMem address=s.getMem address := by
  simpa [MachineState.getMem,MachineState.setMem,apart] using congrArg (fun m => m address) (addTail_memory s)
theorem addTail_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x4,.x8,.x11]) :
    (runBlock addTailBlock s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem addTail_pc (s : State) : (runBlock addTailBlock s).pc=s.pc+24 := by
  exact block_pc addTailBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem addTail_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (loadA : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (storeOut : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedA : accessValid (s.getReg .x18) 8=true)
    (alignedOut : accessValid (s.getReg .x20) 8=true) : Safe image regions addTailBlock s := by
  have pointer0 : s.getReg .x18=s.getReg .x18 := rfl
  have h0 := load_ok image regions s .x2 .x18 0
    (by rw [pointer0]; simpa [signExtend12] using loadA)
    (by rw [pointer0]; simpa [signExtend12] using alignedA)
  let s1 := execInstrBr s (.LD .x2 .x18 0)
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.ADD .x4 .x2 .x11) rfl
  let s2 := execInstrBr s1 (.ADD .x4 .x2 .x11)
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.SRLI .x11 .x4 32) rfl
  let s3 := execInstrBr s2 (.SRLI .x11 .x4 32)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.SLLI .x8 .x4 32) rfl
  let s4 := execInstrBr s3 (.SLLI .x8 .x4 32)
  have h4 := FixedMemorySafety.pure_ok image regions s4 (.SRLI .x8 .x8 32) rfl
  let s5 := execInstrBr s4 (.SRLI .x8 .x8 32)
  have pointer5 : s5.getReg .x20=s.getReg .x20 := rfl
  have h5 := store_ok image regions s5 .x20 .x8 0
    (by rw [pointer5]; simpa [signExtend12] using storeOut)
    (by rw [pointer5]; simpa [signExtend12] using alignedOut)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,True.intro⟩
theorem addTail_at (image : Image) (start : Nat) (bounded : start+6<2^40)
    (codeAt : ∀i<6,image.code[start+i]?=addTailImage.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadA : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (storeOut : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedA : accessValid (s.getReg .x18) 8=true)
    (alignedOut : accessValid (s.getReg .x20) 8=true) :
    execute image (6+fuel) s regions=(execute image fuel (runBlock addTailBlock s) regions).charge 6 := by
  exact block_at addTailBlock (SignedControl.advances_of_all _ (by rfl)) image start bounded
    (by intro j hj; have small : j<6 := hj; rw [codeAt j small]; interval_cases j <;> rfl)
    s pc fuel regions (addTail_safe image regions s loadA storeOut alignedA alignedOut)

def subTailBlock : List Instr := [
  .LD .x2 .x18 0,
  .SUB .x4 .x2 .x11,
  .SLTU .x11 .x2 .x11,
  .SLLI .x8 .x4 32,
  .SRLI .x8 .x8 32,
  .SD .x20 .x8 0]
def subTailImage : Image := {code := [0x93103,0x40b10233,0xb135b3,0x2021413,0x2045413,0x8a3023],data := []}
theorem subTail_decoded : subTailImage.code.map decodeInstruction=subTailBlock.map (fun i => some (.base i)) := by rfl
theorem subTail_memory (s : State) : (runBlock subTailBlock s).mem=(s.setMem (s.getReg .x20) (subOut (s.getMem (s.getReg .x18)) 0 (s.getReg .x11))).mem := by
  simp [runBlock,subTailBlock,subOut,subSum,low,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]
theorem subTail_carry (s : State) : (runBlock subTailBlock s).getReg .x11=subCarry (s.getMem (s.getReg .x18)) 0 (s.getReg .x11) := by
  simp [runBlock,subTailBlock,subCarry,subSum,borrow,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,signExtend12]
theorem subTail_out (s : State) : (runBlock subTailBlock s).getMem (s.getReg .x20)=subOut (s.getMem (s.getReg .x18)) 0 (s.getReg .x11) := by
  simpa [MachineState.getMem,MachineState.setMem] using congrArg (fun m => m (s.getReg .x20)) (subTail_memory s)
theorem subTail_frame (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (runBlock subTailBlock s).getMem address=s.getMem address := by
  simpa [MachineState.getMem,MachineState.setMem,apart] using congrArg (fun m => m address) (subTail_memory s)
theorem subTail_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x4,.x8,.x11]) :
    (runBlock subTailBlock s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem subTail_pc (s : State) : (runBlock subTailBlock s).pc=s.pc+24 := by
  exact block_pc subTailBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem subTail_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (loadA : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (storeOut : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedA : accessValid (s.getReg .x18) 8=true)
    (alignedOut : accessValid (s.getReg .x20) 8=true) : Safe image regions subTailBlock s := by
  have pointer0 : s.getReg .x18=s.getReg .x18 := rfl
  have h0 := load_ok image regions s .x2 .x18 0
    (by rw [pointer0]; simpa [signExtend12] using loadA)
    (by rw [pointer0]; simpa [signExtend12] using alignedA)
  let s1 := execInstrBr s (.LD .x2 .x18 0)
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.SUB .x4 .x2 .x11) rfl
  let s2 := execInstrBr s1 (.SUB .x4 .x2 .x11)
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.SLTU .x11 .x2 .x11) rfl
  let s3 := execInstrBr s2 (.SLTU .x11 .x2 .x11)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.SLLI .x8 .x4 32) rfl
  let s4 := execInstrBr s3 (.SLLI .x8 .x4 32)
  have h4 := FixedMemorySafety.pure_ok image regions s4 (.SRLI .x8 .x8 32) rfl
  let s5 := execInstrBr s4 (.SRLI .x8 .x8 32)
  have pointer5 : s5.getReg .x20=s.getReg .x20 := rfl
  have h5 := store_ok image regions s5 .x20 .x8 0
    (by rw [pointer5]; simpa [signExtend12] using storeOut)
    (by rw [pointer5]; simpa [signExtend12] using alignedOut)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,True.intro⟩
theorem subTail_at (image : Image) (start : Nat) (bounded : start+6<2^40)
    (codeAt : ∀i<6,image.code[start+i]?=subTailImage.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadA : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (storeOut : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedA : accessValid (s.getReg .x18) 8=true)
    (alignedOut : accessValid (s.getReg .x20) 8=true) :
    execute image (6+fuel) s regions=(execute image fuel (runBlock subTailBlock s) regions).charge 6 := by
  exact block_at subTailBlock (SignedControl.advances_of_all _ (by rfl)) image start bounded
    (by intro j hj; have small : j<6 := hj; rw [codeAt j small]; interval_cases j <;> rfl)
    s pc fuel regions (subTail_safe image regions s loadA storeOut alignedA alignedOut)

end HermiteSVP.Lll.Digit32AddSubMemory
