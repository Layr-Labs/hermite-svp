import Submission.CellIo64Geometry
import Submission.CellIndex64Pointer

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution CellLayout64 CellControl64

theorem control_read {whole : Image} {regions : Option MemoryRegions} {heap : Nat}
    (ports : CellPorts64.Access whole regions heap) (slot : Nat) (inside : slot<64) :
    NormalizedQuotientSafety.Read whole regions (slotAddress heap slot) := by
  have port := ports.words (8*slot) (by unfold scratchBytes;omega) (by omega)
  exact ⟨port.1,port.2.2⟩

namespace Address
def inputBlock : List Instr := [
  .LD .x18 .x29 0,.LD .x21 .x29 56,.MUL .x21 .x21 .x30,.LD .x31 .x29 48,
  .ADD .x21 .x21 .x31,.ADDI .x21 .x21 1,.SLLI .x21 .x21 3,.ADD .x18 .x18 .x21]
def outputBlock : List Instr := [.LD .x20 .x29 8,.LD .x21 .x29 56,.SLLI .x21 .x21 3,.ADD .x20 .x20 .x21]
def inputState (s : State) : State := runBlock inputBlock s
def outputState (s : State) : State := runBlock outputBlock s

theorem input_memory (s : State) : (inputState s).mem=s.mem := rfl
theorem output_memory (s : State) : (outputState s).mem=s.mem := rfl
theorem input_register (s : State) (r : Reg) (apart : r∉[.x18,.x21,.x31]) : (inputState s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem output_register (s : State) (r : Reg) (apart : r∉[.x20,.x21]) : (outputState s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem input_pc (s : State) : (inputState s).pc=s.pc+32 :=
  block_pc inputBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem output_pc (s : State) : (outputState s).pc=s.pc+16 :=
  block_pc outputBlock (SignedControl.advances_of_all _ (by rfl)) s

theorem input_value (s : State) : (inputState s).getReg .x18=
    s.getMem (s.getReg .x29)+((s.getMem (s.getReg .x29+56)*s.getReg .x30+s.getMem (s.getReg .x29+48)+1) <<< 3) := by
  simp [inputState,inputBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.getMem,signExtend12]
theorem output_value (s : State) : (outputState s).getReg .x20=
    s.getMem (s.getReg .x29+8)+(s.getMem (s.getReg .x29+56) <<< 3) := by
  simp [outputState,outputBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.getMem,signExtend12]

theorem input_exact (s : State) (base n i j : Nat)
    (source : s.getMem (s.getReg .x29)=BitVec.ofNat 64 base)
    (dimension : s.getReg .x30=BitVec.ofNat 64 n)
    (row : s.getMem (s.getReg .x29+48)=BitVec.ofNat 64 i)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j) :
    (inputState s).getReg .x18=inputAddress base n i j := by
  rw [input_value,source,dimension,row,column,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 base+((BitVec.ofNat 64 j*BitVec.ofNat 64 n+BitVec.ofNat 64 i+BitVec.ofNat 64 1)*BitVec.ofNat 64 8)=_
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,← BitVec.ofNat_add,← BitVec.ofNat_mul,← BitVec.ofNat_add]
  unfold inputAddress
  congr 1
  ring

theorem output_exact (s : State) (base j : Nat)
    (destination : s.getMem (s.getReg .x29+8)=BitVec.ofNat 64 base)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j) :
    (outputState s).getReg .x20=outputAddress base j := by
  rw [output_value,destination,column,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 base+BitVec.ofNat 64 j*BitVec.ofNat 64 8=_
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]
  unfold outputAddress
  congr 1
  omega

private theorem load_ok (whole : Image) (regions : Option MemoryRegions) (s : State) (target : Reg) (offset : BitVec 12)
    (access : NormalizedQuotientSafety.Read whole regions (s.getReg .x29+signExtend12 offset)) :
    instructionMemoryAllowed regions whole s (.base (.LD target .x29 offset))=true ∧
    ordinaryStep s (.base (.LD target .x29 offset))=some (execInstrBr s (.LD target .x29 offset)) := by
  constructor
  · cases regions <;> exact access.1
  · change (if accessValid (s.getReg .x29+signExtend12 offset) 8 then some _ else none)=_
    rw [access.2]
    rfl

theorem input_safe (whole : Image) (regions : Option MemoryRegions) (heap : Nat) (s : State)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (ports : CellPorts64.Access whole regions heap) : Safe whole regions inputBlock s := by
  have read (offset : BitVec 12) (slot : Nat) (inside : slot<64) (address : signExtend12 offset=BitVec.ofNat 64 (8*slot)) :
      NormalizedQuotientSafety.Read whole regions (s.getReg .x29+signExtend12 offset) := by
    rw [base,address,← BitVec.ofNat_add]
    exact control_read ports slot inside
  let s1 := execInstrBr s (.LD .x18 .x29 0)
  let s2 := execInstrBr s1 (.LD .x21 .x29 56)
  let s3 := execInstrBr s2 (.MUL .x21 .x21 .x30)
  have h0 := load_ok whole regions s .x18 0 (read 0 0 (by decide) rfl)
  have h1 := load_ok whole regions s1 .x21 56 (read 56 7 (by decide) rfl)
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.MUL .x21 .x21 .x30) rfl
  have h3 := load_ok whole regions s3 .x31 48 (read 48 6 (by decide) rfl)
  have tail := FixedMemorySafety.pure_safe whole regions (execInstrBr s3 (.LD .x31 .x29 48))
    [.ADD .x21 .x21 .x31,.ADDI .x21 .x21 1,.SLLI .x21 .x21 3,.ADD .x18 .x18 .x21] rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,tail⟩

theorem output_safe (whole : Image) (regions : Option MemoryRegions) (heap : Nat) (s : State)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (ports : CellPorts64.Access whole regions heap) : Safe whole regions outputBlock s := by
  have read (offset : BitVec 12) (slot : Nat) (inside : slot<64) (address : signExtend12 offset=BitVec.ofNat 64 (8*slot)) :
      NormalizedQuotientSafety.Read whole regions (s.getReg .x29+signExtend12 offset) := by
    rw [base,address,← BitVec.ofNat_add]
    exact control_read ports slot inside
  let s1 := execInstrBr s (.LD .x20 .x29 8)
  let s2 := execInstrBr s1 (.LD .x21 .x29 56)
  have h0 := load_ok whole regions s .x20 8 (read 8 1 (by decide) rfl)
  have h1 := load_ok whole regions s1 .x21 56 (read 56 7 (by decide) rfl)
  have tail := FixedMemorySafety.pure_safe whole regions s2 [.SLLI .x21 .x21 3,.ADD .x20 .x20 .x21] rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,tail⟩

theorem input_at (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (bounded : start+8<2^40) (placed : ∀i (inside : i<8),
      (whole.code[start+i]?).bind decodeInstruction=some (.base inputBlock[i]))
    (s : State) (pc : s.pc=ControlLoop64.pcAt start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (ports : CellPorts64.Access whole regions heap) : ControlLoop64.Cps whole regions s (inputState s) 8 9 := by
  intro fuel
  exact block_at inputBlock (SignedControl.advances_of_all _ (by rfl)) whole start bounded placed s pc fuel regions
    (input_safe whole regions heap s base ports)

theorem output_at (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (bounded : start+4<2^40) (placed : ∀i (inside : i<4),
      (whole.code[start+i]?).bind decodeInstruction=some (.base outputBlock[i]))
    (s : State) (pc : s.pc=ControlLoop64.pcAt start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (ports : CellPorts64.Access whole regions heap) : ControlLoop64.Cps whole regions s (outputState s) 4 4 := by
  intro fuel
  exact block_at outputBlock (SignedControl.advances_of_all _ (by rfl)) whole start bounded placed s pc fuel regions
    (output_safe whole regions heap s base ports)

end Address
end HermiteSVP.Lll.CellIo64
