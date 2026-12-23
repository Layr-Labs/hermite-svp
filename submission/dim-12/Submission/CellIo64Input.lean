import Submission.CellIo64Geometry
import Submission.CellCall64
import Submission.Digit32InputWordSafety

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 16384
set_option Elab.async false
namespace HermiteSVP.Lll.CellIo64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 Digit32MemorySplice

def inputState (offset : BitVec 21) (s : State) : State :=
  CallExecution.returnState (Digit32InputWord.state (CallExecution.callState offset s))

private theorem return_read (s : State) (address : Word) : (CallExecution.returnState s).getMem address=s.getMem address := rfl

theorem input_frame (offset : BitVec 21) (s : State) (address : Word)
    (digit : address≠s.getReg .x20) (upper : address≠s.getReg .x20+8) (sign : address≠s.getReg .x20-8) (len : address≠s.getReg .x20-16) :
    (inputState offset s).getMem address=s.getMem address := by
  unfold inputState
  rw [return_read]
  exact Digit32InputWord.state_frame (CallExecution.callState offset s) address digit upper sign len

theorem input_access (whole : Image) (regions : Option MemoryRegions) (heap : Nat) (s : State)
    (ports : CellPorts64.Access whole regions heap) (target : Cell) (placed : target.placed)
    (room : 2≤target.kind.capacity) (output : s.getReg .x20=target.pointer heap)
    (read : NormalizedQuotientSafety.Read whole regions (s.getReg .x18)) :
    Digit32InputWord.Access whole regions s := by
  have writes : ∀offset∈[0,8,16],CellSetSmall64Safety.Write whole regions (s.getReg .x20-BitVec.ofNat 64 offset) := by
    intro offset member
    rw [output]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · have first := (ports.digit target placed 0 (CellPorts64.capacity_positive target.kind)).2
      simpa only [CellSetSmall64Safety.Write,atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,
        BitVec.add_zero,BitVec.sub_zero] using first
    · exact (ports.sign target placed).2
    · exact (ports.length target placed).2
  have top := (ports.digit target placed 1 room).2
  rw [←output] at top
  exact ⟨read.1,read.2,top,fun offset member => (writes offset member).1,fun offset member => (writes offset member).2⟩

theorem input_at (whole : Image) (regions : Option MemoryRegions) (caller start heap : Nat)
    (callerBound : caller<2^40) (bounded : start+14<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+14]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (placed : ∀j<14,whole.code[start+j]?=Digit32InputWord.image.code[j]?) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (lands : BitVec.ofNat 64 (4096+4*caller)+signExtend21 offset=BitVec.ofNat 64 (4096+4*start))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap) (target : Cell) (targetPlaced : target.placed)
    (room : 2≤target.kind.capacity) (output : s.getReg .x20=target.pointer heap)
    (read : NormalizedQuotientSafety.Read whole regions (s.getReg .x18))
    (small : (s.getMem (s.getReg .x18)).abs.toNat<2^48) :
    CellCall64.Result whole regions caller heap s (inputState offset s)
      (CellHeap64.assign values target (s.getMem (s.getReg .x18)).toInt) 16 16 := by
  let entered := CallExecution.callState offset s
  have before : Realizes entered heap values := call_realizes offset realizes
  have outputPointer : entered.getReg .x20=target.pointer heap := output
  have inputPC : entered.pc=BitVec.ofNat 64 (4096+4*start) := CallExecution.call_pc offset s caller start pc lands
  have access := input_access whole regions heap entered ports target targetPlaced room outputPointer read
  have completed := Digit32InputWord.callable whole start bounded placed entered inputPC regions access
    target.kind.capacity room
  have valid := completed.2.2.1
  have value := completed.2.1
  rw [outputPointer] at valid value
  have frame : ∀address,(∀i<target.kind.capacity,address≠atOffset (target.pointer heap) i) →
      address≠target.pointer heap-16 → address≠target.pointer heap-8 →
      (Digit32InputWord.state entered).getMem address=entered.getMem address := by
    intro address outside len sign
    apply Digit32InputWord.state_frame
    · rw [outputPointer]
      have first := outside 0 (CellPorts64.capacity_positive target.kind)
      simpa only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using first
    · rw [outputPointer];exact outside 1 room
    · rw [outputPointer];exact sign
    · rw [outputPointer];exact len
  have updated := before.assign target _ valid value
    (fun cell allocated different => frame_of_output space targetPlaced allocated different frame)
  exact CellCall64.returned whole regions caller (start+14) heap callerBound bounded offset callWord returnWord
    s (Digit32InputWord.state entered) pc _ 14 14 completed.1 completed.2.2.2.1 updated
    (of_output space targetPlaced frame) (fun r kept => completed.2.2.2.2 r
      (by rcases kept with rfl|rfl|rfl <;> decide))

end HermiteSVP.Lll.CellIo64
