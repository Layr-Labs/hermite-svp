import Submission.Digit32
import Submission.StraightExecution
import Submission.SignedControl
import Submission.FixedMemorySafety

/-! Actual RV64 digit leaves for Knuth division. Each digit occupies one64-bit word.
The source and destination may coincide; both loads precede the only store. -/
namespace HermiteSVP.Lll.Digit32Memory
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

def mulSubBlock : List Instr := [
  .LD .x2 .x18 0,
  .LD .x3 .x20 0,
  .MUL .x4 .x10 .x2,
  .ADD .x4 .x4 .x11,
  .SRLI .x5 .x4 32,
  .SLLI .x6 .x4 32,
  .SRLI .x6 .x6 32,
  .SLTU .x7 .x3 .x6,
  .ADD .x11 .x5 .x7,
  .SUB .x8 .x3 .x6,
  .SLLI .x8 .x8 32,
  .SRLI .x8 .x8 32,
  .SD .x20 .x8 0]
def mulSubImage : Image := {code := [0x93103,0xa3183,0x2250233,0xb20233,0x2025293,0x2021313,0x2035313,0x61b3b3,0x7285b3,0x40618433,0x2041413,0x2045413,0x8a3023],data := []}

theorem mulSub_decoded : mulSubImage.code.map decodeInstruction=mulSubBlock.map (fun i => some (.base i)) := by rfl

theorem mulSub_memory (s : State) :
    (runBlock mulSubBlock s).mem=(s.setMem (s.getReg .x20) (mulSubOut (s.getReg .x10) (s.getMem (s.getReg .x20)) (s.getMem (s.getReg .x18)) (s.getReg .x11))).mem := by
  simp [runBlock,mulSubBlock,mulSubOut,mulSubProduct,low,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,
    signExtend12]

theorem mulSub_carry (s : State) :
    (runBlock mulSubBlock s).getReg .x11=mulSubCarry (s.getReg .x10) (s.getMem (s.getReg .x20)) (s.getMem (s.getReg .x18)) (s.getReg .x11) := by
  simp [runBlock,mulSubBlock,mulSubCarry,mulSubProduct,low,high,borrow,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,
    signExtend12]

theorem mulSub_out (s : State) :
    (runBlock mulSubBlock s).getMem (s.getReg .x20)=mulSubOut (s.getReg .x10) (s.getMem (s.getReg .x20)) (s.getMem (s.getReg .x18)) (s.getReg .x11) := by
  simpa [MachineState.getMem,MachineState.setMem] using congrArg (fun m => m (s.getReg .x20)) (mulSub_memory s)

theorem mulSub_frame (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (runBlock mulSubBlock s).getMem address=s.getMem address := by
  have effect := congrArg (fun m => m address) (mulSub_memory s)
  simpa [MachineState.getMem,MachineState.setMem,apart] using effect

theorem mulSub_reserved (s : State) :
    (runBlock mulSubBlock s).getReg .x1=s.getReg .x1 ∧
    (runBlock mulSubBlock s).getReg .x10=s.getReg .x10 ∧
    (runBlock mulSubBlock s).getReg .x18=s.getReg .x18 ∧
    (runBlock mulSubBlock s).getReg .x19=s.getReg .x19 ∧
    (runBlock mulSubBlock s).getReg .x20=s.getReg .x20 ∧
    (runBlock mulSubBlock s).getReg .x21=s.getReg .x21 ∧
    (runBlock mulSubBlock s).getReg .x29=s.getReg .x29 ∧
    (runBlock mulSubBlock s).getReg .x30=s.getReg .x30 ∧
    (runBlock mulSubBlock s).getReg .x31=s.getReg .x31 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mulSub_register (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x11]) :
    (runBlock mulSubBlock s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem mulSub_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (loadV : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadU : MemoryCopy.allows regions image (s.getReg .x20) false=true)
    (storeU : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedV : accessValid (s.getReg .x18) 8=true)
    (alignedU : accessValid (s.getReg .x20) 8=true) : Safe image regions mulSubBlock s := by
  let s1 := execInstrBr s (.LD .x2 .x18 0)
  have h0 := load_ok image regions s .x2 .x18 0
    (by simpa [signExtend12] using loadV) (by simpa [signExtend12] using alignedV)
  let s2 := execInstrBr s1 (.LD .x3 .x20 0)
  have pointer1 : s1.getReg .x20=s.getReg .x20 := rfl
  have h1 := load_ok image regions s1 .x3 .x20 0
    (by rw [pointer1]; simpa [signExtend12] using loadU) (by rw [pointer1]; simpa [signExtend12] using alignedU)
  let s3 := execInstrBr s2 (.MUL .x4 .x10 .x2)
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.MUL .x4 .x10 .x2) rfl
  let s4 := execInstrBr s3 (.ADD .x4 .x4 .x11)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.ADD .x4 .x4 .x11) rfl
  let s5 := execInstrBr s4 (.SRLI .x5 .x4 32)
  have h4 := FixedMemorySafety.pure_ok image regions s4 (.SRLI .x5 .x4 32) rfl
  let s6 := execInstrBr s5 (.SLLI .x6 .x4 32)
  have h5 := FixedMemorySafety.pure_ok image regions s5 (.SLLI .x6 .x4 32) rfl
  let s7 := execInstrBr s6 (.SRLI .x6 .x6 32)
  have h6 := FixedMemorySafety.pure_ok image regions s6 (.SRLI .x6 .x6 32) rfl
  let s8 := execInstrBr s7 (.SLTU .x7 .x3 .x6)
  have h7 := FixedMemorySafety.pure_ok image regions s7 (.SLTU .x7 .x3 .x6) rfl
  let s9 := execInstrBr s8 (.ADD .x11 .x5 .x7)
  have h8 := FixedMemorySafety.pure_ok image regions s8 (.ADD .x11 .x5 .x7) rfl
  let s10 := execInstrBr s9 (.SUB .x8 .x3 .x6)
  have h9 := FixedMemorySafety.pure_ok image regions s9 (.SUB .x8 .x3 .x6) rfl
  let s11 := execInstrBr s10 (.SLLI .x8 .x8 32)
  have h10 := FixedMemorySafety.pure_ok image regions s10 (.SLLI .x8 .x8 32) rfl
  let s12 := execInstrBr s11 (.SRLI .x8 .x8 32)
  have h11 := FixedMemorySafety.pure_ok image regions s11 (.SRLI .x8 .x8 32) rfl
  have pointer12 : s12.getReg .x20=s.getReg .x20 := rfl
  have h12 := store_ok image regions s12 .x20 .x8 0
    (by rw [pointer12]; simpa [signExtend12] using storeU) (by rw [pointer12]; simpa [signExtend12] using alignedU)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,h11.1,h11.2,h12.1,h12.2,True.intro⟩

theorem mulSub_at (image : Image) (start : Nat) (bounded : start+13<2^40)
    (codeAt : ∀ i<13,image.code[start+i]?=mulSubImage.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadV : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadU : MemoryCopy.allows regions image (s.getReg .x20) false=true)
    (storeU : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedV : accessValid (s.getReg .x18) 8=true)
    (alignedU : accessValid (s.getReg .x20) 8=true) :
    execute image (13+fuel) s regions=(execute image fuel (runBlock mulSubBlock s) regions).charge 14 := by
  exact block_at mulSubBlock (SignedControl.advances_of_all _ (by rfl)) image start bounded
    (by
      intro j hj
      have small : j<13 := hj
      rw [codeAt j small]
      interval_cases j <;> rfl)
    s pc fuel regions (mulSub_safe image regions s loadV loadU storeU alignedV alignedU)

theorem mulSub_pc (s : State) : (runBlock mulSubBlock s).pc=s.pc+52 := by
  exact block_pc mulSubBlock (SignedControl.advances_of_all _ (by rfl)) s

def addBackBlock : List Instr := [
  .LD .x2 .x18 0,
  .LD .x3 .x20 0,
  .ADD .x4 .x3 .x2,
  .ADD .x4 .x4 .x11,
  .SRLI .x11 .x4 32,
  .SLLI .x8 .x4 32,
  .SRLI .x8 .x8 32,
  .SD .x20 .x8 0]
def addBackImage : Image := {code := [0x93103,0xa3183,0x218233,0xb20233,0x2025593,0x2021413,0x2045413,0x8a3023],data := []}

theorem addBack_decoded : addBackImage.code.map decodeInstruction=addBackBlock.map (fun i => some (.base i)) := by rfl

theorem addBack_memory (s : State) :
    (runBlock addBackBlock s).mem=(s.setMem (s.getReg .x20) (addBackOut (s.getMem (s.getReg .x20)) (s.getMem (s.getReg .x18)) (s.getReg .x11))).mem := by
  simp [runBlock,addBackBlock,addBackOut,addBackSum,low,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,
    signExtend12]

theorem addBack_carry (s : State) :
    (runBlock addBackBlock s).getReg .x11=addBackCarry (s.getMem (s.getReg .x20)) (s.getMem (s.getReg .x18)) (s.getReg .x11) := by
  simp [runBlock,addBackBlock,addBackCarry,addBackSum,low,high,borrow,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,
    signExtend12]

theorem addBack_out (s : State) :
    (runBlock addBackBlock s).getMem (s.getReg .x20)=addBackOut (s.getMem (s.getReg .x20)) (s.getMem (s.getReg .x18)) (s.getReg .x11) := by
  simpa [MachineState.getMem,MachineState.setMem] using congrArg (fun m => m (s.getReg .x20)) (addBack_memory s)

theorem addBack_frame (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (runBlock addBackBlock s).getMem address=s.getMem address := by
  have effect := congrArg (fun m => m address) (addBack_memory s)
  simpa [MachineState.getMem,MachineState.setMem,apart] using effect

theorem addBack_reserved (s : State) :
    (runBlock addBackBlock s).getReg .x1=s.getReg .x1 ∧
    (runBlock addBackBlock s).getReg .x10=s.getReg .x10 ∧
    (runBlock addBackBlock s).getReg .x18=s.getReg .x18 ∧
    (runBlock addBackBlock s).getReg .x19=s.getReg .x19 ∧
    (runBlock addBackBlock s).getReg .x20=s.getReg .x20 ∧
    (runBlock addBackBlock s).getReg .x21=s.getReg .x21 ∧
    (runBlock addBackBlock s).getReg .x29=s.getReg .x29 ∧
    (runBlock addBackBlock s).getReg .x30=s.getReg .x30 ∧
    (runBlock addBackBlock s).getReg .x31=s.getReg .x31 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem addBack_register (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x8,.x11]) :
    (runBlock addBackBlock s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem addBack_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (loadV : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadU : MemoryCopy.allows regions image (s.getReg .x20) false=true)
    (storeU : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedV : accessValid (s.getReg .x18) 8=true)
    (alignedU : accessValid (s.getReg .x20) 8=true) : Safe image regions addBackBlock s := by
  let s1 := execInstrBr s (.LD .x2 .x18 0)
  have h0 := load_ok image regions s .x2 .x18 0
    (by simpa [signExtend12] using loadV) (by simpa [signExtend12] using alignedV)
  let s2 := execInstrBr s1 (.LD .x3 .x20 0)
  have pointer1 : s1.getReg .x20=s.getReg .x20 := rfl
  have h1 := load_ok image regions s1 .x3 .x20 0
    (by rw [pointer1]; simpa [signExtend12] using loadU) (by rw [pointer1]; simpa [signExtend12] using alignedU)
  let s3 := execInstrBr s2 (.ADD .x4 .x3 .x2)
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.ADD .x4 .x3 .x2) rfl
  let s4 := execInstrBr s3 (.ADD .x4 .x4 .x11)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.ADD .x4 .x4 .x11) rfl
  let s5 := execInstrBr s4 (.SRLI .x11 .x4 32)
  have h4 := FixedMemorySafety.pure_ok image regions s4 (.SRLI .x11 .x4 32) rfl
  let s6 := execInstrBr s5 (.SLLI .x8 .x4 32)
  have h5 := FixedMemorySafety.pure_ok image regions s5 (.SLLI .x8 .x4 32) rfl
  let s7 := execInstrBr s6 (.SRLI .x8 .x8 32)
  have h6 := FixedMemorySafety.pure_ok image regions s6 (.SRLI .x8 .x8 32) rfl
  have pointer7 : s7.getReg .x20=s.getReg .x20 := rfl
  have h7 := store_ok image regions s7 .x20 .x8 0
    (by rw [pointer7]; simpa [signExtend12] using storeU) (by rw [pointer7]; simpa [signExtend12] using alignedU)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,True.intro⟩

theorem addBack_at (image : Image) (start : Nat) (bounded : start+8<2^40)
    (codeAt : ∀ i<8,image.code[start+i]?=addBackImage.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadV : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadU : MemoryCopy.allows regions image (s.getReg .x20) false=true)
    (storeU : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedV : accessValid (s.getReg .x18) 8=true)
    (alignedU : accessValid (s.getReg .x20) 8=true) :
    execute image (8+fuel) s regions=(execute image fuel (runBlock addBackBlock s) regions).charge 8 := by
  exact block_at addBackBlock (SignedControl.advances_of_all _ (by rfl)) image start bounded
    (by
      intro j hj
      have small : j<8 := hj
      rw [codeAt j small]
      interval_cases j <;> rfl)
    s pc fuel regions (addBack_safe image regions s loadV loadU storeU alignedV alignedU)

theorem addBack_pc (s : State) : (runBlock addBackBlock s).pc=s.pc+32 := by
  exact block_pc addBackBlock (SignedControl.advances_of_all _ (by rfl)) s

theorem mulSub_exact (s : State)
    (hq : Digit (s.getReg .x10)) (hu : Digit (s.getMem (s.getReg .x20)))
    (hv : Digit (s.getMem (s.getReg .x18))) (hc : (s.getReg .x11).toNat≤(s.getReg .x10).toNat) :
    Digit ((runBlock mulSubBlock s).getMem (s.getReg .x20)) ∧
    ((runBlock mulSubBlock s).getReg .x11).toNat≤(s.getReg .x10).toNat ∧
    ((runBlock mulSubBlock s).getMem (s.getReg .x20)).toNat+
        (s.getReg .x10).toNat*(s.getMem (s.getReg .x18)).toNat+(s.getReg .x11).toNat=
      (s.getMem (s.getReg .x20)).toNat+base*((runBlock mulSubBlock s).getReg .x11).toNat := by
  rw [mulSub_out,mulSub_carry]
  exact mulSub_spec _ _ _ _ hq hu hv hc

theorem addBack_exact (s : State)
    (hu : Digit (s.getMem (s.getReg .x20))) (hv : Digit (s.getMem (s.getReg .x18)))
    (hc : (s.getReg .x11).toNat≤1) :
    Digit ((runBlock addBackBlock s).getMem (s.getReg .x20)) ∧
    ((runBlock addBackBlock s).getReg .x11).toNat≤1 ∧
    ((runBlock addBackBlock s).getMem (s.getReg .x20)).toNat+
        base*((runBlock addBackBlock s).getReg .x11).toNat=
      (s.getMem (s.getReg .x20)).toNat+(s.getMem (s.getReg .x18)).toNat+(s.getReg .x11).toNat := by
  rw [addBack_out,addBack_carry]
  exact addBack_spec _ _ _ hu hv hc

end HermiteSVP.Lll.Digit32Memory
