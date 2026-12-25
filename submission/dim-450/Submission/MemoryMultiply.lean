import Submission.LimbMultiplyAcc
import Submission.MemoryView
import Submission.WordPlacement
import Submission.MemoryCopy

/-! Exact 256×256→512-bit schoolbook product. All source words are loaded before
any output write, so arbitrary input/output overlap is supported. Internal
accumulators use x6–x9 and x25–x28. x1/x18–x21/x29–x31 are preserved. -/
namespace HermiteSVP.Lll.MemoryMultiply
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbArithmetic
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def mul4Block : List Instr := [
  .LD .x2 .x18 0,
  .LD .x3 .x18 8,
  .LD .x4 .x18 16,
  .LD .x5 .x18 24,
  .LD .x17 .x19 0,
  .LD .x22 .x19 8,
  .LD .x23 .x19 16,
  .LD .x24 .x19 24,
  .ADDI .x6 .x0 0,
  .ADDI .x7 .x0 0,
  .ADDI .x8 .x0 0,
  .ADDI .x9 .x0 0,
  .ADDI .x10 .x2 0,
  .ADDI .x12 .x0 0,
  .ADDI .x11 .x17 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x6,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x6 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x22 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x7,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x7 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x23 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x8,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x8 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x24 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x9,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x9 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x25 .x12 0,
  .ADDI .x10 .x3 0,
  .ADDI .x12 .x0 0,
  .ADDI .x11 .x17 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x7,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x7 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x22 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x8,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x8 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x23 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x9,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x9 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x24 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x25,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x25 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x26 .x12 0,
  .ADDI .x10 .x4 0,
  .ADDI .x12 .x0 0,
  .ADDI .x11 .x17 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x8,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x8 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x22 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x9,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x9 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x23 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x25,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x25 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x24 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x26,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x26 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x27 .x12 0,
  .ADDI .x10 .x5 0,
  .ADDI .x12 .x0 0,
  .ADDI .x11 .x17 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x9,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x9 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x22 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x25,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x25 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x23 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x26,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x26 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x11 .x24 0,
  .MUL .x13 .x10 .x11,
  .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12,
  .SLTU .x16 .x15 .x13,
  .ADD .x14 .x14 .x16,
  .ADD .x13 .x15 .x27,
  .SLTU .x16 .x13 .x15,
  .ADD .x14 .x14 .x16,
  .ADDI .x27 .x13 0,
  .ADDI .x12 .x14 0,
  .ADDI .x28 .x12 0,
  .SD .x20 .x6 0,
  .SD .x20 .x7 8,
  .SD .x20 .x8 16,
  .SD .x20 .x9 24,
  .SD .x20 .x25 32,
  .SD .x20 .x26 40,
  .SD .x20 .x27 48,
  .SD .x20 .x28 56]
def mul4Image : Image := {code := [0x93103, 0x893183, 0x1093203, 0x1893283, 0x9b883, 0x89bb03, 0x109bb83, 0x189bc03, 0x313, 0x393, 0x413, 0x493, 0x10513, 0x613, 0x88593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x6786b3, 0xf6b833, 0x1070733, 0x68313, 0x70613, 0xb0593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x7786b3, 0xf6b833, 0x1070733, 0x68393, 0x70613, 0xb8593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x8786b3, 0xf6b833, 0x1070733, 0x68413, 0x70613, 0xc0593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x9786b3, 0xf6b833, 0x1070733, 0x68493, 0x70613, 0x60c93, 0x18513, 0x613, 0x88593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x7786b3, 0xf6b833, 0x1070733, 0x68393, 0x70613, 0xb0593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x8786b3, 0xf6b833, 0x1070733, 0x68413, 0x70613, 0xb8593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x9786b3, 0xf6b833, 0x1070733, 0x68493, 0x70613, 0xc0593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x19786b3, 0xf6b833, 0x1070733, 0x68c93, 0x70613, 0x60d13, 0x20513, 0x613, 0x88593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x8786b3, 0xf6b833, 0x1070733, 0x68413, 0x70613, 0xb0593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x9786b3, 0xf6b833, 0x1070733, 0x68493, 0x70613, 0xb8593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x19786b3, 0xf6b833, 0x1070733, 0x68c93, 0x70613, 0xc0593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x1a786b3, 0xf6b833, 0x1070733, 0x68d13, 0x70613, 0x60d93, 0x28513, 0x613, 0x88593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x9786b3, 0xf6b833, 0x1070733, 0x68493, 0x70613, 0xb0593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x19786b3, 0xf6b833, 0x1070733, 0x68c93, 0x70613, 0xb8593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x1a786b3, 0xf6b833, 0x1070733, 0x68d13, 0x70613, 0xc0593, 0x2b506b3, 0x2b53733, 0xc687b3, 0xd7b833, 0x1070733, 0x1b786b3, 0xf6b833, 0x1070733, 0x68d93, 0x70613, 0x60e13, 0x6a3023, 0x7a3423, 0x8a3823, 0x9a3c23, 0x39a3023, 0x3aa3423, 0x3ba3823, 0x3ca3c23], data := []}

def productWords (s : State) : List Word :=
  fourProduct (s.getMem (s.getReg .x18))
    (s.getMem (s.getReg .x18+8)) (s.getMem (s.getReg .x18+16))
    (s.getMem (s.getReg .x18+24)) (s.readWords (s.getReg .x19) 4)

theorem productWords_length (s : State) : (productWords s).length=8 := by
  rw [productWords, fourProduct_length, LimbMemory.readWords_length]

theorem productWords_exact (s : State) :
    value (productWords s)=value (s.readWords (s.getReg .x18) 4)*value (s.readWords (s.getReg .x19) 4) := by
  rw [productWords, fourProduct_exact]
  have h : value (s.readWords (s.getReg .x18) 4)=
      (s.getMem (s.getReg .x18)).toNat+radix*(s.getMem (s.getReg .x18+8)).toNat+
      radix^2*(s.getMem (s.getReg .x18+16)).toNat+radix^3*(s.getMem (s.getReg .x18+24)).toNat := by
    simp [MachineState.readWords, value, BitVec.add_assoc]
    ring
  rw [h]

theorem mul4_preserves (s : State) :
    (runBlock mul4Block s).getReg .x1=s.getReg .x1 ∧
    (runBlock mul4Block s).getReg .x18=s.getReg .x18 ∧
    (runBlock mul4Block s).getReg .x19=s.getReg .x19 ∧
    (runBlock mul4Block s).getReg .x20=s.getReg .x20 ∧
    (runBlock mul4Block s).getReg .x21=s.getReg .x21 ∧
    (runBlock mul4Block s).getReg .x29=s.getReg .x29 ∧
    (runBlock mul4Block s).getReg .x30=s.getReg .x30 ∧
    (runBlock mul4Block s).getReg .x31=s.getReg .x31 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mul4_memory (s : State) :
    (runBlock mul4Block s).mem=(s.writeWords (s.getReg .x20) (productWords s)).mem := by
  simp [runBlock, mul4Block, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem,
    MachineState.readWords, MachineState.writeWords, signExtend12, BitVec.add_assoc,
    productWords, fourProduct, fullMac, macWords, macCarry, mulAddCarry, carry]

theorem mul4_array (s : State) (noWrap : (s.getReg .x20).toNat+64≤2^64) :
    (runBlock mul4Block s).readWords (s.getReg .x20) 8=productWords s := by
  have he := LimbMemory.readWords_of_write_effect s (runBlock mul4Block s) (s.getReg .x20)
    _ (mul4_memory s) (by rw [productWords_length]; exact noWrap)
  simpa only [productWords_length] using he

theorem mul4_exact (s : State) (noWrap : (s.getReg .x20).toNat+64≤2^64) :
    value ((runBlock mul4Block s).readWords (s.getReg .x20) 8)=
      value (s.readWords (s.getReg .x18) 4)*value (s.readWords (s.getReg .x19) 4) := by
  rw [mul4_array s noWrap, productWords_exact]

end HermiteSVP.Lll.MemoryMultiply

#print axioms HermiteSVP.Lll.MemoryMultiply.productWords_exact
#print axioms HermiteSVP.Lll.MemoryMultiply.mul4_memory
#print axioms HermiteSVP.Lll.MemoryMultiply.mul4_exact
