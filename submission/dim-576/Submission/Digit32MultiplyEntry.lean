import Submission.Digit32ZeroLoop
import Submission.Digit32MultiplyRowsExecution

namespace HermiteSVP.Lll.Digit32FullMultiply
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution SignedMemory SignedMultiply LimbArithmetic
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def entryBlock : List Instr := [
  .LD .x22 .x18 (-16),.LD .x23 .x19 (-16),.LD .x24 .x18 (-8),.LD .x25 .x19 (-8),
  .SLTU .x24 .x0 .x24,.SLTU .x25 .x0 .x25,.XOR .x28 .x24 .x25,
  .ADDI .x24 .x18 0,.ADDI .x25 .x19 0,.ADDI .x19 .x20 0,.ADDI .x27 .x20 0,
  .ADD .x31 .x22 .x23,.ADDI .x26 .x31 0]
def entryState (s : State) : State := runBlock entryBlock s

theorem entry_memory (s : State) : (entryState s).mem=s.mem := rfl

theorem entry_register (s : State) (r : Reg) (apart : r∉[.x19,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x31]) :
    (entryState s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem entry_pointers (s : State) :
    (entryState s).getReg .x24=s.getReg .x18 ∧ (entryState s).getReg .x25=s.getReg .x19 ∧
    (entryState s).getReg .x19=s.getReg .x20 ∧ (entryState s).getReg .x27=s.getReg .x20 := by
  simp [entryState,entryBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]

theorem entry_counts (s : State) :
    (entryState s).getReg .x22=s.getMem (s.getReg .x18-16) ∧
    (entryState s).getReg .x23=s.getMem (s.getReg .x19-16) ∧
    (entryState s).getReg .x31=s.getMem (s.getReg .x18-16)+s.getMem (s.getReg .x19-16) ∧
    (entryState s).getReg .x26=s.getMem (s.getReg .x18-16)+s.getMem (s.getReg .x19-16) := by
  simp [entryState,entryBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.getMem,
    MachineState.setReg,MachineState.setPC,signExtend12,BitVec.sub_eq_add_neg]

theorem entry_sign (s : State) : (entryState s).getReg .x28=
    bitWord (wordSign (s.getMem (s.getReg .x18-8)) ^^ wordSign (s.getMem (s.getReg .x19-8))) := by
  have raw : (entryState s).getReg .x28=
      (if (0 : Word).ult (s.getMem (s.getReg .x18-8)) then 1 else 0) ^^^
      (if (0 : Word).ult (s.getMem (s.getReg .x19-8)) then 1 else 0) := by
    simp [entryState,entryBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.getMem,
      MachineState.setReg,MachineState.setPC,signExtend12,BitVec.sub_eq_add_neg]
  rw [normalized_sign,normalized_sign,bitWord_xor] at raw
  exact raw

theorem entry_pc (s : State) : (entryState s).pc=s.pc+52 := by
  simp [entryState,entryBlock,runBlock,execInstrBr,MachineState.setPC,BitVec.add_assoc]

private theorem load_ok (outer : Image) (regions : Option MemoryRegions) (s : State)
    (rd rs : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions outer (s.getReg rs+signExtend12 offset) false=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions outer s (.base (.LD rd rs offset))=true ∧
    ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align]
    rfl

def HeaderAccess (outer : Image) (regions : Option MemoryRegions) (pointer : Word) : Prop :=
  MemoryCopy.allows regions outer (pointer-16) false=true ∧ accessValid (pointer-16) 8=true ∧
  MemoryCopy.allows regions outer (pointer-8) false=true ∧ accessValid (pointer-8) 8=true

theorem entry_safe (outer : Image) (regions : Option MemoryRegions) (s : State)
    (a : HeaderAccess outer regions (s.getReg .x18)) (b : HeaderAccess outer regions (s.getReg .x19)) :
    Safe outer regions entryBlock s := by
  have h0 := load_ok outer regions s .x22 .x18 (-16)
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using a.1)
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using a.2.1)
  let s1 := execInstrBr s (.LD .x22 .x18 (-16))
  have r1 : s1.getReg .x19=s.getReg .x19 := rfl
  have h1 := load_ok outer regions s1 .x23 .x19 (-16)
    (by rw [r1];simpa [signExtend12,BitVec.sub_eq_add_neg] using b.1)
    (by rw [r1];simpa [signExtend12,BitVec.sub_eq_add_neg] using b.2.1)
  let s2 := execInstrBr s1 (.LD .x23 .x19 (-16))
  have r2 : s2.getReg .x18=s.getReg .x18 := rfl
  have h2 := load_ok outer regions s2 .x24 .x18 (-8)
    (by rw [r2];simpa [signExtend12,BitVec.sub_eq_add_neg] using a.2.2.1)
    (by rw [r2];simpa [signExtend12,BitVec.sub_eq_add_neg] using a.2.2.2)
  let s3 := execInstrBr s2 (.LD .x24 .x18 (-8))
  have r3 : s3.getReg .x19=s.getReg .x19 := rfl
  have h3 := load_ok outer regions s3 .x25 .x19 (-8)
    (by rw [r3];simpa [signExtend12,BitVec.sub_eq_add_neg] using b.2.2.1)
    (by rw [r3];simpa [signExtend12,BitVec.sub_eq_add_neg] using b.2.2.2)
  let s4 := execInstrBr s3 (.LD .x25 .x19 (-8))
  have h4 := FixedMemorySafety.pure_ok outer regions s4 (.SLTU .x24 .x0 .x24) rfl
  let s5 := execInstrBr s4 (.SLTU .x24 .x0 .x24)
  have h5 := FixedMemorySafety.pure_ok outer regions s5 (.SLTU .x25 .x0 .x25) rfl
  let s6 := execInstrBr s5 (.SLTU .x25 .x0 .x25)
  have h6 := FixedMemorySafety.pure_ok outer regions s6 (.XOR .x28 .x24 .x25) rfl
  let s7 := execInstrBr s6 (.XOR .x28 .x24 .x25)
  have h7 := FixedMemorySafety.pure_ok outer regions s7 (.ADDI .x24 .x18 0) rfl
  let s8 := execInstrBr s7 (.ADDI .x24 .x18 0)
  have h8 := FixedMemorySafety.pure_ok outer regions s8 (.ADDI .x25 .x19 0) rfl
  let s9 := execInstrBr s8 (.ADDI .x25 .x19 0)
  have h9 := FixedMemorySafety.pure_ok outer regions s9 (.ADDI .x19 .x20 0) rfl
  let s10 := execInstrBr s9 (.ADDI .x19 .x20 0)
  have h10 := FixedMemorySafety.pure_ok outer regions s10 (.ADDI .x27 .x20 0) rfl
  let s11 := execInstrBr s10 (.ADDI .x27 .x20 0)
  have h11 := FixedMemorySafety.pure_ok outer regions s11 (.ADD .x31 .x22 .x23) rfl
  let s12 := execInstrBr s11 (.ADD .x31 .x22 .x23)
  have h12 := FixedMemorySafety.pure_ok outer regions s12 (.ADDI .x26 .x31 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,
    h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,h11.1,h11.2,h12.1,h12.2,True.intro⟩

theorem entry_at (outer : Image) (start : Nat) (bounded : start+53<2^40)
    (codeAt : ∀ j<53,outer.code[start+j]?=image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions)
    (a : HeaderAccess outer regions (s.getReg .x18)) (b : HeaderAccess outer regions (s.getReg .x19)) :
    execute outer (13+fuel) s regions=(execute outer fuel (entryState s) regions).charge 13 := by
  apply block_at entryBlock (by intro i h;simp [entryBlock] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro t <;> rfl)
    outer start (by change start+13<2^40;omega)
  · intro j hj
    change j<13 at hj
    rw [codeAt j (by omega)]
    interval_cases j <;> rfl
  · exact pc
  · exact entry_safe outer regions s a b

end HermiteSVP.Lll.Digit32FullMultiply
