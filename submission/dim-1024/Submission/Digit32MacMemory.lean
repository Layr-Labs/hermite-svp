import Submission.Digit32Multiply
import Submission.StraightExecution
import Submission.SignedControl
import Submission.FixedMemorySafety

/-! Actual RV64 digit leaves for Knuth division. Each digit occupies one64-bit word.
The source and destination may coincide; both loads precede the only store. -/
namespace HermiteSVP.Lll.Digit32MacMemory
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

def macBlock : List Instr := [
  .LD .x2 .x18 0,
  .LD .x3 .x20 0,
  .MUL .x4 .x10 .x2,
  .ADD .x4 .x4 .x3,
  .ADD .x4 .x4 .x11,
  .SRLI .x11 .x4 32,
  .SLLI .x8 .x4 32,
  .SRLI .x8 .x8 32,
  .SD .x20 .x8 0]
def macImage : Image := {code := [0x93103,0xa3183,0x2250233,0x320233,0xb20233,0x2025593,0x2021413,0x2045413,0x8a3023],data := []}

theorem mac_decoded : macImage.code.map decodeInstruction=macBlock.map (fun i => some (.base i)) := by rfl

theorem mac_memory (s : State) :
    (runBlock macBlock s).mem=(s.setMem (s.getReg .x20) (macOut (s.getReg .x10) (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x20)) (s.getReg .x11))).mem := by
  simp [runBlock,macBlock,macOut,macProduct,low,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,
    signExtend12]

theorem mac_carry (s : State) :
    (runBlock macBlock s).getReg .x11=Digit32.macCarry (s.getReg .x10) (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x20)) (s.getReg .x11) := by
  simp [runBlock,macBlock,Digit32.macCarry,macProduct,low,high,borrow,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,
    signExtend12]

theorem mac_out (s : State) :
    (runBlock macBlock s).getMem (s.getReg .x20)=macOut (s.getReg .x10) (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x20)) (s.getReg .x11) := by
  simpa [MachineState.getMem,MachineState.setMem] using congrArg (fun m => m (s.getReg .x20)) (mac_memory s)

theorem mac_frame (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (runBlock macBlock s).getMem address=s.getMem address := by
  have effect := congrArg (fun m => m address) (mac_memory s)
  simpa [MachineState.getMem,MachineState.setMem,apart] using effect

theorem mac_reserved (s : State) :
    (runBlock macBlock s).getReg .x1=s.getReg .x1 ∧
    (runBlock macBlock s).getReg .x10=s.getReg .x10 ∧
    (runBlock macBlock s).getReg .x18=s.getReg .x18 ∧
    (runBlock macBlock s).getReg .x19=s.getReg .x19 ∧
    (runBlock macBlock s).getReg .x20=s.getReg .x20 ∧
    (runBlock macBlock s).getReg .x21=s.getReg .x21 ∧
    (runBlock macBlock s).getReg .x29=s.getReg .x29 ∧
    (runBlock macBlock s).getReg .x30=s.getReg .x30 ∧
    (runBlock macBlock s).getReg .x31=s.getReg .x31 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mac_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (loadV : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadU : MemoryCopy.allows regions image (s.getReg .x20) false=true)
    (storeU : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedV : accessValid (s.getReg .x18) 8=true)
    (alignedU : accessValid (s.getReg .x20) 8=true) : Safe image regions macBlock s := by
  let s1 := execInstrBr s (.LD .x2 .x18 0)
  have h0 := load_ok image regions s .x2 .x18 0
    (by simpa [signExtend12] using loadV) (by simpa [signExtend12] using alignedV)
  let s2 := execInstrBr s1 (.LD .x3 .x20 0)
  have pointer1 : s1.getReg .x20=s.getReg .x20 := rfl
  have h1 := load_ok image regions s1 .x3 .x20 0
    (by rw [pointer1]; simpa [signExtend12] using loadU) (by rw [pointer1]; simpa [signExtend12] using alignedU)
  let s3 := execInstrBr s2 (.MUL .x4 .x10 .x2)
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.MUL .x4 .x10 .x2) rfl
  let s4 := execInstrBr s3 (.ADD .x4 .x4 .x3)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.ADD .x4 .x4 .x3) rfl
  let s5 := execInstrBr s4 (.ADD .x4 .x4 .x11)
  have h4 := FixedMemorySafety.pure_ok image regions s4 (.ADD .x4 .x4 .x11) rfl
  let s6 := execInstrBr s5 (.SRLI .x11 .x4 32)
  have h5 := FixedMemorySafety.pure_ok image regions s5 (.SRLI .x11 .x4 32) rfl
  let s7 := execInstrBr s6 (.SLLI .x8 .x4 32)
  have h6 := FixedMemorySafety.pure_ok image regions s6 (.SLLI .x8 .x4 32) rfl
  let s8 := execInstrBr s7 (.SRLI .x8 .x8 32)
  have h7 := FixedMemorySafety.pure_ok image regions s7 (.SRLI .x8 .x8 32) rfl
  have pointer8 : s8.getReg .x20=s.getReg .x20 := rfl
  have h8 := store_ok image regions s8 .x20 .x8 0
    (by rw [pointer8]; simpa [signExtend12] using storeU) (by rw [pointer8]; simpa [signExtend12] using alignedU)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,True.intro⟩

theorem mac_at (image : Image) (start : Nat) (bounded : start+9<2^40)
    (codeAt : ∀ i<9,image.code[start+i]?=macImage.code[i]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadV : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (loadU : MemoryCopy.allows regions image (s.getReg .x20) false=true)
    (storeU : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (alignedV : accessValid (s.getReg .x18) 8=true)
    (alignedU : accessValid (s.getReg .x20) 8=true) :
    execute image (9+fuel) s regions=(execute image fuel (runBlock macBlock s) regions).charge 10 := by
  exact block_at macBlock (SignedControl.advances_of_all _ (by rfl)) image start bounded
    (by
      intro j hj
      have small : j<9 := hj
      rw [codeAt j small]
      interval_cases j <;> rfl)
    s pc fuel regions (mac_safe image regions s loadV loadU storeU alignedV alignedU)

theorem mac_pc (s : State) : (runBlock macBlock s).pc=s.pc+36 := by
  exact block_pc macBlock (SignedControl.advances_of_all _ (by rfl)) s

theorem mac_exact (s : State)
    (ha : Digit (s.getReg .x10)) (hb : Digit (s.getMem (s.getReg .x18)))
    (ho : Digit (s.getMem (s.getReg .x20))) (hc : Digit (s.getReg .x11)) :
    Digit ((runBlock macBlock s).getMem (s.getReg .x20)) ∧
    Digit ((runBlock macBlock s).getReg .x11) ∧
    ((runBlock macBlock s).getMem (s.getReg .x20)).toNat+
        base*((runBlock macBlock s).getReg .x11).toNat=
      (s.getReg .x10).toNat*(s.getMem (s.getReg .x18)).toNat+
        (s.getMem (s.getReg .x20)).toNat+(s.getReg .x11).toNat := by
  rw [mac_out,mac_carry]
  exact mac_spec _ _ _ _ ha hb ho hc

theorem mac_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x4,.x8,.x11]) :
    (runBlock macBlock s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

end HermiteSVP.Lll.Digit32MacMemory
