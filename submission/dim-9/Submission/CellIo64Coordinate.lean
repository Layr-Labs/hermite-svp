import Submission.CellIo64Prefix
import Submission.CellIo64Input
import Submission.CellIo64Output

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 CellStaging64

structure InputCode (whole : Image) (start leaf : Nat) (offset : BitVec 21) : Prop where
  bounded : start+24<2^40
  leafBounded : leaf+14<2^40
  setup : ∀i (inside : i<23),(whole.code[start+i]?).bind decodeInstruction=some (.base inputPrefixBlock[i])
  call : (whole.code[start+23]?).bind decodeInstruction=some (.base (.JAL .x1 offset))
  ret : (whole.code[leaf+14]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0))
  body : ∀i<14,whole.code[leaf+i]?=Digit32InputWord.image.code[i]?
  lands : ControlLoop64.pcAt (start+23)+signExtend21 offset=ControlLoop64.pcAt leaf

structure OutputCode (whole : Image) (start leaf : Nat) (offset : BitVec 21) : Prop where
  bounded : start+20<2^40
  leafBounded : leaf+11<2^40
  setup : ∀i (inside : i<19),(whole.code[start+i]?).bind decodeInstruction=some (.base outputPrefixBlock[i])
  call : (whole.code[start+19]?).bind decodeInstruction=some (.base (.JAL .x1 offset))
  ret : (whole.code[leaf+11]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0))
  body : Digit32OutputWord.Placed whole leaf
  lands : ControlLoop64.pcAt (start+19)+signExtend21 offset=ControlLoop64.pcAt leaf

def inputCoordinate (offset : BitVec 21) (s : State) : State := inputState offset (inputPrepared s)
def outputCoordinate (offset : BitVec 21) (s : State) : State := outputState offset (outputPrepared s)

theorem basis_placed (i j : Nat) (row : i<128) (column : j<128) : (basis i j).placed := by
  change 128*i+j<16384
  omega

private theorem memory_read {s t : State} (same : t.mem=s.mem) (address : Word) : t.getMem address=s.getMem address :=
  congrArg (fun mem => mem address) same

theorem input_coordinate_at (whole : Image) (regions : Option MemoryRegions) (start leaf heap base n i j : Nat)
    (offset : BitVec 21) (code : InputCode whole start leaf offset) (s : State)
    (pc : s.pc=ControlLoop64.pcAt start) (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (source : s.getMem (s.getReg .x29)=BitVec.ofNat 64 base)
    (dimension : s.getReg .x30=BitVec.ofNat 64 n)
    (row : s.getMem (s.getReg .x29+48)=BitVec.ofNat 64 i)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j)
    (cutoff : n≤128) (insideRow : i<n) (insideColumn : j<n)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap)
    (read : NormalizedQuotientSafety.Read whole regions (inputAddress base n i j))
    (small : (s.getMem (inputAddress base n i j)).abs.toNat<2^48) :
    CellCall64.Result whole regions (start+23) heap s (inputCoordinate offset s)
      (CellHeap64.assign values (basis i j) (s.getMem (inputAddress base n i j)).toInt) 39 41 := by
  have pointers := inputPrepared_pointers s heap base n i j global source dimension row column
  have preparedPC : (inputPrepared s).pc=ControlLoop64.pcAt (start+23) := by
    rw [inputPrepared_pc,pc]
    exact ControlLoop64.pc_add start 23
  have before : Realizes (inputPrepared s) heap values := realizes_of_memory realizes (inputPrepared_memory s)
  have preparedRead : (inputPrepared s).getMem ((inputPrepared s).getReg .x18)=s.getMem (inputAddress base n i j) := by
    rw [pointers.1]
    exact memory_read (inputPrepared_memory s) _
  have front := inputPrefix_at whole regions start heap (by have h:=code.bounded;omega) code.setup s pc global ports
  have leafRun := input_at whole regions (start+23) leaf heap (by have h:=code.bounded;omega) code.leafBounded offset
    code.call code.ret code.body (inputPrepared s) preparedPC code.lands values before space ports (basis i j)
    (basis_placed i j (by omega) (by omega)) (by change 2≤2;decide) pointers.2 (by rw [pointers.1];exact read) (by rw [preparedRead];exact small)
  rw [preparedRead] at leafRun
  refine ⟨front.trans leafRun.execution,leafRun.pc,leafRun.realizes,
    (of_memory (inputPrepared_memory s)).trans leafRun.controls,?_⟩
  intro r kept
  exact (leafRun.registers r kept).trans (inputPrepared_register s r (by rcases kept with rfl|rfl <;> decide))

theorem input_coordinate_frame (offset : BitVec 21) (s : State) (heap base n i j : Nat)
    (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (source : s.getMem (s.getReg .x29)=BitVec.ofNat 64 base)
    (dimension : s.getReg .x30=BitVec.ofNat 64 n)
    (row : s.getMem (s.getReg .x29+48)=BitVec.ofNat 64 i)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j)
    (cutoff : n≤128) (insideRow : i<n) (insideColumn : j<n) (space : heap+scratchBytes≤2^64)
    (address : Word) (external : External heap address) :
    (inputCoordinate offset s).getMem address=s.getMem address := by
  have pointers := inputPrepared_pointers s heap base n i j global source dimension row column
  have placed := basis_placed i j (by omega) (by omega)
  have digit : address≠(basis i j).pointer heap := by
    have apart := external_cell heap address external space (basis i j) placed 2 (by change 2<4;decide)
    rw [← Cell.word_digit heap (basis i j) 0] at apart
    simpa only [Digit32MemorySplice.atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using apart
  have upper : address≠(basis i j).pointer heap+8 := by
    have apart := external_cell heap address external space (basis i j) placed 3 (by change 3<4;decide)
    rw [← Cell.word_digit heap (basis i j) 1] at apart
    exact apart
  have len := external_cell heap address external space (basis i j) placed 0 (by change 0<4;decide)
  have sign := external_cell heap address external space (basis i j) placed 1 (by change 1<4;decide)
  rw [length_address] at len
  rw [sign_address] at sign
  have frame := input_frame offset (inputPrepared s) address (by rw [pointers.2];exact digit)
    (by rw [pointers.2];exact upper) (by rw [pointers.2];exact sign) (by rw [pointers.2];exact len)
  exact frame.trans (memory_read (inputPrepared_memory s) address)

theorem output_coordinate_at (whole : Image) (regions : Option MemoryRegions) (start leaf heap base j : Nat)
    (offset : BitVec 21) (code : OutputCode whole start leaf offset) (s : State)
    (pc : s.pc=ControlLoop64.pcAt start) (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (destination : s.getMem (s.getReg .x29+8)=BitVec.ofNat 64 base)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j) (inside : j<128)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap)
    (write : Digit32OutputWord.Write whole regions (outputAddress base j))
    (external : External heap (outputAddress base j)) :
    CellCall64.Result whole regions (start+19) heap s (outputCoordinate offset s) values
      (19+outputCycles offset (outputPrepared s)) (20+outputCycles offset (outputPrepared s)) ∧
    19+outputCycles offset (outputPrepared s)≤32 ∧ 20+outputCycles offset (outputPrepared s)≤33 ∧
    (outputCoordinate offset s).getMem (outputAddress base j)=BitVec.ofInt 64 (values (basis 0 j)) := by
  have pointers := outputPrepared_pointers s heap base j global destination column
  have preparedPC : (outputPrepared s).pc=ControlLoop64.pcAt (start+19) := by
    rw [outputPrepared_pc,pc]
    exact ControlLoop64.pc_add start 19
  have before : Realizes (outputPrepared s) heap values := realizes_of_memory realizes (outputPrepared_memory s)
  have sourcePlaced := basis_placed 0 j (by decide) inside
  have small : Digit32Cell.usedLength (outputPrepared s) ((basis 0 j).pointer heap)≤2 := (before _ sourcePlaced).1.fits
  have front := outputPrefix_at whole regions start heap (by have h:=code.bounded;omega) code.setup s pc global ports
  have leafRun := output_at whole regions (start+19) leaf heap (by have h:=code.bounded;omega) code.leafBounded offset
    code.call code.ret code.body (outputPrepared s) preparedPC code.lands values before space ports (basis 0 j)
    sourcePlaced pointers.1 small (by rw [pointers.2];exact write) (by rw [pointers.2];exact external)
  refine ⟨⟨front.trans leafRun.1.execution,leafRun.1.pc,leafRun.1.realizes,
    (of_memory (outputPrepared_memory s)).trans leafRun.1.controls,?_⟩,by omega,by omega,?_⟩
  · intro r kept
    exact (leafRun.1.registers r kept).trans (outputPrepared_register s r (by rcases kept with rfl|rfl <;> decide))
  · have written := leafRun.2.2
    rw [pointers.2] at written
    exact written

theorem output_coordinate_frame (offset : BitVec 21) (s : State) (heap base j : Nat)
    (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (destination : s.getMem (s.getReg .x29+8)=BitVec.ofNat 64 base)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j)
    (address : Word) (outside : address≠outputAddress base j) :
    (outputCoordinate offset s).getMem address=s.getMem address := by
  have pointers := outputPrepared_pointers s heap base j global destination column
  have frame := output_frame offset (outputPrepared s) address (by rw [pointers.2];exact outside)
  exact frame.trans (memory_read (outputPrepared_memory s) address)

end HermiteSVP.Lll.CellIo64
