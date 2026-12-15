import Submission.CellIo64Geometry
import Submission.CellCall64
import Submission.Digit32OutputWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 Digit32MemorySplice

def outputState (offset : BitVec 21) (s : State) : State :=
  CallExecution.returnState (Digit32OutputWord.state (CallExecution.callState offset s))
def outputCycles (offset : BitVec 21) (s : State) : Nat := Digit32OutputWord.cycles (CallExecution.callState offset s)+2

theorem output_frame (offset : BitVec 21) (s : State) (address : Word) (apart : address≠s.getReg .x20) :
    (outputState offset s).getMem address=s.getMem address :=
  Digit32OutputWord.state_frame (CallExecution.callState offset s) address apart

theorem output_access (whole : Image) (regions : Option MemoryRegions) (heap : Nat) (s : State)
    (ports : CellPorts64.Access whole regions heap) (source : Cell) (placed : source.placed)
    (pointer : s.getReg .x18=source.pointer heap) (valid : Digit32Cell.Valid s (source.pointer heap) source.kind.capacity)
    (write : Digit32OutputWord.Write whole regions (s.getReg .x20)) :
    Digit32OutputWord.Access whole regions (Digit32OutputWord.isWide s) (s.getReg .x18) (s.getReg .x20) := by
  have length := ports.length source placed
  have sign := ports.sign source placed
  have low := ports.digit source placed 0 (by have h:=valid.positive;have f:=valid.fits;omega)
  refine ⟨?_,?_,?_,?_,write⟩
  · rw [pointer];exact ⟨length.1,length.2.2⟩
  · rw [pointer];exact ⟨sign.1,sign.2.2⟩
  · rw [pointer]
    simpa only [NormalizedQuotientSafety.Read,Digit32OutputWord.Read,atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using
      (show NormalizedQuotientSafety.Read whole regions (atOffset (source.pointer heap) 0) from ⟨low.1,low.2.2⟩)
  · intro wide
    have used : Digit32Cell.usedLength s (source.pointer heap)=2 := by
      simpa only [Digit32OutputWord.isWide,pointer,beq_iff_eq] using wide
    have high := ports.digit source placed 1 (by have f:=valid.fits;omega)
    rw [pointer]
    simpa only [NormalizedQuotientSafety.Read,Digit32OutputWord.Read,atOffset,Nat.mul_one,
      show BitVec.ofNat 64 8=(8 : Word) from rfl] using
      (show NormalizedQuotientSafety.Read whole regions (atOffset (source.pointer heap) 1) from ⟨high.1,high.2.2⟩)

theorem output_at (whole : Image) (regions : Option MemoryRegions) (caller start heap : Nat)
    (callerBound : caller<2^40) (bounded : start+11<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+11]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (placed : Digit32OutputWord.Placed whole start) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (lands : BitVec.ofNat 64 (4096+4*caller)+signExtend21 offset=BitVec.ofNat 64 (4096+4*start))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap) (source : Cell) (sourcePlaced : source.placed)
    (pointer : s.getReg .x18=source.pointer heap)
    (small : Digit32Cell.usedLength s (source.pointer heap)≤2)
    (write : Digit32OutputWord.Write whole regions (s.getReg .x20))
    (external : External heap (s.getReg .x20)) :
    CellCall64.Result whole regions caller heap s (outputState offset s) values
      (outputCycles offset s) (outputCycles offset s) ∧ outputCycles offset s≤13 ∧
      (outputState offset s).getMem (s.getReg .x20)=BitVec.ofInt 64 (values source) := by
  let entered := CallExecution.callState offset s
  have before : Realizes entered heap values := call_realizes offset realizes
  have sourcePointer : entered.getReg .x18=source.pointer heap := pointer
  have sourceValid := (before source sourcePlaced).1
  have sourceValue := (before source sourcePlaced).2
  have inputPC : entered.pc=Digit32SignedAdd.pcAt start 0 := by
    simpa only [Digit32SignedAdd.pcAt,Nat.add_zero] using CallExecution.call_pc offset s caller start pc lands
  have access := output_access whole regions heap entered ports source sourcePlaced sourcePointer sourceValid write
  have completed := Digit32OutputWord.callable whole regions start bounded placed entered inputPC source.kind.capacity
    (by rw [sourcePointer];exact sourceValid) (by rw [sourcePointer];exact small) access
  have updated : Realizes (Digit32OutputWord.state entered) heap values := by
    intro cell allocated
    have unchanged : Frame entered (Digit32OutputWord.state entered) heap cell := by
      intro i inside
      apply Digit32OutputWord.state_frame
      exact (external_cell heap (s.getReg .x20) external space cell allocated i inside).symm
    have old := before cell allocated
    exact ⟨unchanged.valid old.1,(unchanged.value old.1).trans old.2⟩
  have controls : ControlFrame entered (Digit32OutputWord.state entered) heap := by
    intro slot inside
    apply Digit32OutputWord.state_frame
    exact (external_control heap (s.getReg .x20) external space slot inside).symm
  have returned := CellCall64.returned whole regions caller (start+11) heap callerBound bounded offset callWord returnWord
    s (Digit32OutputWord.state entered) pc values (Digit32OutputWord.cycles entered) (Digit32OutputWord.cycles entered)
    completed.1 completed.2.2.2.1 updated controls
    (fun r kept => completed.2.2.2.2.1 r (by rcases kept with rfl|rfl|rfl <;> decide))
  refine ⟨returned,by have bound:=completed.2.1;change Digit32OutputWord.cycles entered+2≤13;omega,?_⟩
  change (Digit32OutputWord.state entered).getMem (entered.getReg .x20)=_
  rw [completed.2.2.1,sourcePointer]
  exact congrArg (BitVec.ofInt 64) sourceValue

theorem output_toInt (offset : BitVec 21) (s : State) (value : Int)
    (written : (outputState offset s).getMem (s.getReg .x20)=BitVec.ofInt 64 value)
    (bounded : |value|<(2:Int)^63) : ((outputState offset s).getMem (s.getReg .x20)).toInt=value := by
  rw [written]
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · have bounds := abs_lt.mp bounded
    norm_num
    omega
  · have bounds := abs_lt.mp bounded
    norm_num
    exact bounds.2

end HermiteSVP.Lll.CellIo64
