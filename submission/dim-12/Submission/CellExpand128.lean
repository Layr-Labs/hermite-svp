import Submission.CellIo64Address
import Submission.CellImage64Decoded
import Submission.ControlLoop64Execution
import Submission.NativeInput
import SignedEncoding

/-! A backwards expansion of the compact output row. At the beginning of iteration i,
the compact prefix through i has yet to be read. Its suffix occupies disjoint pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellExpand128
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution ControlLoop64 CellIo64
open CellImage64 (image)

def upper (w : Word) : Word := 0-NativeInput.signBit w

theorem decode_two (w : Word) (fetchWord : Nat → Word) (low : fetchWord 0=w) (high : fetchWord 1=upper w) :
    decodeSigned 2 fetchWord=w.toInt := by
  change (fetchWord 0).toNat+(2:Int)^64*(fetchWord 1).toInt=_
  rw [low,high,upper,NativeInput.signBit_eq,BitVec.toInt_eq_msb_cond w]
  cases w.msb
  · change (w.toNat:Int)+(2:Int)^64*(0:Int)=w.toNat
    ring
  · change (w.toNat:Int)+(2:Int)^64*(-1:Int)=(w.toNat:Int)-(2:Int)^64
    ring

def compactAddr (base i : Nat) := outputAddress base i
def pairAddr (base i : Nat) := outputAddress base (i*2)
def upperAddr (base i : Nat) := outputAddress base (i*2+1)
theorem previous (base i : Nat) :
    compactAddr base (i+1)+signExtend12 (-8)=compactAddr base i := by
  unfold compactAddr outputAddress
  rw [show base+8*(i+1)=base+8*i+8 by omega,BitVec.ofNat_add]
  rw [BitVec.add_assoc,show (BitVec.ofNat 64 8+signExtend12 (-8))=0#64 by rfl,BitVec.add_zero]
theorem prevLow (base i : Nat) :
    pairAddr base (i+1)+signExtend12 (-16)=pairAddr base i := by
  unfold pairAddr outputAddress
  rw [show base+8*((i+1)*2)=base+8*(i*2)+16 by omega,BitVec.ofNat_add]
  rw [BitVec.add_assoc,show (BitVec.ofNat 64 16+signExtend12 (-16))=0#64 by rfl,BitVec.add_zero]
theorem prevHigh (base i : Nat) :
    pairAddr base (i+1)+signExtend12 (-8)=upperAddr base i := by
  unfold pairAddr upperAddr outputAddress
  rw [show base+8*((i+1)*2)=base+8*(i*2+1)+8 by omega,BitVec.ofNat_add]
  rw [BitVec.add_assoc,show (BitVec.ofNat 64 8+signExtend12 (-8))=0#64 by rfl,BitVec.add_zero]

def body : List Instr := [
  .LD .x13 .x11 (-8),.SRLI .x14 .x13 63,.SUB .x14 .x0 .x14,
  .SD .x12 .x13 (-16),.SD .x12 .x14 (-8),.ADDI .x11 .x11 (-8),.ADDI .x12 .x12 (-16)]

def executed (s : State) : State := runBlock body s
def advance (s : State) : State := execInstrBr (executed s) (.BNE .x11 .x10 (-28))
def pairMemory (s : State) (lo hi value : Word) : State := (s.setMem lo value).setMem hi (upper value)
def Ports (regions : Option MemoryRegions) (base n : Nat) :=
  ∀j<n,NormalizedQuotientSafety.ReadWrite image regions (outputAddress base j)

theorem branch_preserved (s : State) : MachineData.DataEq (advance s) (executed s) :=
  MachineData.branch_data (executed s) .x11 .x10 (-28)

theorem step_memory (s : State) (base i : Nat)
    (a : s.getReg .x11=compactAddr base (i+1)) (b : s.getReg .x12=pairAddr base (i+1)) :
    (advance s).mem=(pairMemory s (pairAddr base i) (upperAddr base i) (s.getMem (compactAddr base i))).mem := by
  rw [(branch_preserved s).mem]
  have mem : (executed s).mem=(pairMemory s (s.getReg .x12+signExtend12 (-16))
      (s.getReg .x12+signExtend12 (-8)) (s.getMem (s.getReg .x11+signExtend12 (-8)))).mem := by
    simp [executed,body,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setMem,
      MachineState.getMem,MachineState.setPC,pairMemory,upper,NativeInput.signBit,signExtend12]
  rw [mem,a,b,previous,prevLow,prevHigh]

theorem step_registers (s : State) (base i : Nat)
    (a : s.getReg .x11=compactAddr base (i+1)) (b : s.getReg .x12=pairAddr base (i+1)) :
    (advance s).getReg .x10=s.getReg .x10 ∧
    (advance s).getReg .x11=compactAddr base i ∧ (advance s).getReg .x12=pairAddr base i := by
  rw [(branch_preserved s).getReg,(branch_preserved s).getReg,(branch_preserved s).getReg]
  refine ⟨rfl,?_,?_⟩
  · change s.getReg .x11+signExtend12 (-8)=_
    rw [a,previous]
  · change s.getReg .x12+signExtend12 (-16)=_
    rw [b,prevLow]

theorem step_pc (s : State) (base i : Nat) (start : s.pc=pcAt 3513)
    (first : s.getReg .x10=compactAddr base 0) (a : s.getReg .x11=compactAddr base (i+1))
    (b : s.getReg .x12=pairAddr base (i+1)) (space : base+8*(i+1)≤2^64) :
    (advance s).pc=if i=0 then pcAt 3521 else pcAt 3513 := by
  have pc := block_pc body (SignedControl.advances_of_all _ (by rfl)) s
  change (executed s).pc=s.pc+28 at pc
  rw [start] at pc
  have regs := step_registers s base i a b
  have left : (executed s).getReg .x11=compactAddr base i :=
    ((branch_preserved s).getReg .x11).symm.trans regs.2.1
  have right : (executed s).getReg .x10=compactAddr base 0 :=
    ((branch_preserved s).getReg .x10).symm.trans (regs.1.trans first)
  by_cases zero : i=0
  · simp only [advance,execInstrBr,left,right,zero,bne_self_eq_false,Bool.false_eq_true,ite_false,
      ite_true,MachineState.setPC,pc]
    <;> rfl
  · have neq : compactAddr base i≠compactAddr base 0 :=
      outputAddress_apart base (i+1) i 0 space (by omega) (by omega) zero
    simp only [advance,execInstrBr,left,right,bne_iff_ne,zero,ite_false,MachineState.setPC,pc]
    rw [ite_eq_left neq];rfl

theorem step_at (regions : Option MemoryRegions) (s : State) (base i n : Nat)
    (ports : Ports regions base (n*2)) (inside : i<n)
    (pc : s.pc=pcAt 3513)
    (a : s.getReg .x11=compactAddr base (i+1)) (b : s.getReg .x12=pairAddr base (i+1)) :
    Cps image regions s (advance s) 8 8 := by
  have read := ports i (by omega)
  have low := ports (i*2) (by omega)
  have high := ports (i*2+1) (by omega)
  have safe : Safe image regions body s := by
    have h0 := Digit32FloorEntry.load_ok image regions s .x13 .x11 (-8)
      (by rw [a,previous];exact ⟨read.1,read.2.2⟩)
    let s1 := execInstrBr s (.LD .x13 .x11 (-8))
    have h1 := FixedMemorySafety.pure_ok image regions s1 (.SRLI .x14 .x13 63) rfl
    let s2 := execInstrBr s1 (.SRLI .x14 .x13 63)
    have h2 := FixedMemorySafety.pure_ok image regions s2 (.SUB .x14 .x0 .x14) rfl
    let s3 := execInstrBr s2 (.SUB .x14 .x0 .x14)
    have h3 := Digit32FloorEntry.store_ok image regions s3 .x12 .x13 (-16)
      (by rw [show s3.getReg .x12=s.getReg .x12 from rfl,b,prevLow];exact low.2)
    let s4 := execInstrBr s3 (.SD .x12 .x13 (-16))
    have h4 := Digit32FloorEntry.store_ok image regions s4 .x12 .x14 (-8)
      (by rw [show s4.getReg .x12=s.getReg .x12 from rfl,b,prevHigh];exact high.2)
    let s5 := execInstrBr s4 (.SD .x12 .x14 (-8))
    have tail := FixedMemorySafety.pure_safe image regions s5 [.ADDI .x11 .x11 (-8),.ADDI .x12 .x12 (-16)] rfl
    exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,tail⟩
  have action : Cps image regions s (executed s) 7 7 := by
    intro fuel
    exact block_at body (SignedControl.advances_of_all _ (by rfl)) image 3513 (by decide)
      (CellImage64.decoded_slice image 3513 body (by rfl)) s pc fuel regions safe
  have nextPC : (executed s).pc=pcAt 3520 := by
    rw [executed,block_pc _ (SignedControl.advances_of_all _ (by rfl)),pc];rfl
  exact action.trans (instruction_at image regions 3520 (by decide) (.BNE .x11 .x10 (-28))
    rfl rfl _ nextPC (by cases regions <;> rfl) rfl)

end HermiteSVP.Lll.CellExpand128
