import Submission.CellInputs64
import Submission.CellCall64

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellInvoke64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 Digit32MemorySplice

theorem signed_add_sub (whole : Image) (regions : Option MemoryRegions) (caller start heap : Nat)
    (callerBound : caller<2^40) (bounded : start+121<2^40) (offset : BitVec 21) (subtract : Bool)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+121]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (placed : Digit32SignedAdd.Placed whole start) (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (lands : BitVec.ofNat 64 (4096+4*caller)+signExtend21 offset=
      BitVec.ofNat 64 (4096+4*(start+Digit32SignedAdd.Dispatch.entryIndex subtract)))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap) (a b target : Cell)
    (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed) (differentA : target≠a) (differentB : target≠b)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap) (output : s.getReg .x20=target.pointer heap)
    (m n : Nat) (lengthA : Digit32Cell.usedLength s (a.pointer heap)=m)
    (lengthB : Digit32Cell.usedLength s (b.pointer heap)=n) (fits : max m n+1≤target.kind.capacity) :
    ∃t steps cycles,CellCall64.Result whole regions caller heap s t
      (CellHeap64.assign values target (if subtract then values a-values b else values a+values b)) steps cycles ∧
      steps=cycles ∧ cycles≤26*max m n+82 := by
  let entered := CallExecution.callState offset s
  have before : Realizes entered heap values := call_realizes offset realizes
  have entryPC : entered.pc=Digit32SignedAdd.pcAt start (Digit32SignedAdd.Dispatch.entryIndex subtract) :=
    CallExecution.call_pc offset s caller (start+Digit32SignedAdd.Dispatch.entryIndex subtract) pc lands
  have input := CellInputs64.add_input subtract before space ports aPlaced bPlaced sourceA sourceB m n lengthA lengthB entryPC
  have out := CellInputs64.add_output before space ports aPlaced bPlaced targetPlaced differentA differentB
    sourceA sourceB output m n lengthA lengthB fits
  obtain ⟨leaf,cycles,completed⟩ := Digit32SignedAdd.callable whole regions start subtract bounded placed entered m n target.kind.capacity
    (Digit32Cell.sign entered (a.pointer heap)) (Digit32Cell.sign entered (b.pointer heap)) input out
  have returned := CellCall64.signed_add_sub whole regions caller start heap callerBound bounded offset callWord returnWord
    s leaf pc values realizes space a b target aPlaced bPlaced targetPlaced sourceA sourceB output subtract (max m n) cycles completed
  exact ⟨CallExecution.returnState leaf,cycles+2,cycles+2,returned,rfl,by have h:=completed.cycleBound;omega⟩

theorem floor (whole : Image) (regions : Option MemoryRegions) (caller start heap : Nat)
    (callerBound : caller<2^40) (bounded : start+251<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+251]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (placed : Digit32FloorEntry.Placed whole start) (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (lands : BitVec.ofNat 64 (4096+4*caller)+signExtend21 offset=BitVec.ofNat 64 (4096+4*start))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap) (a b target : Cell)
    (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed) (differentA : target≠a) (differentB : target≠b)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap) (output : s.getReg .x20=target.pointer heap)
    (workspace : s.getReg .x17=BitVec.ofNat 64 (heap+512)) (n m : Nat)
    (lengthA : Digit32Cell.usedLength s (a.pointer heap)=n) (lengthB : Digit32Cell.usedLength s (b.pointer heap)=m)
    (fits : n≤target.kind.capacity) (positive : 0<values b) :
    ∃t steps cycles,CellCall64.Result whole regions caller heap s t
      (CellHeap64.assign values target ((values a).fdiv (values b))) steps cycles ∧
      steps≤Digit32Floor.budget n m+2 ∧ cycles≤Digit32Floor.budget n m+2 := by
  let entered := CallExecution.callState offset s
  have before : Realizes entered heap values := call_realizes offset realizes
  have entryPC : entered.pc=Digit32FloorEntry.pcAt start 0 := by
    simpa only [Digit32FloorEntry.pcAt,Nat.add_zero] using CallExecution.call_pc offset s caller start pc lands
  have input := CellInputs64.floor_input before space ports aPlaced bPlaced targetPlaced differentA differentB
    sourceA sourceB output workspace n m lengthA lengthB fits positive entryPC
  obtain ⟨leaf,steps,cycles,completed⟩ := Digit32Floor.complete_at input bounded placed
  have returned := CellCall64.floor whole regions caller start heap callerBound bounded offset callWord returnWord
    s leaf pc values realizes space a b target aPlaced bPlaced targetPlaced sourceA sourceB output n m steps cycles
    (Digit32Cell.sign entered (a.pointer heap)) fits positive input completed
  exact ⟨CallExecution.returnState leaf,steps+2,cycles+2,returned,
    Nat.add_le_add_right completed.steps_bound 2,Nat.add_le_add_right completed.cycles_bound 2⟩

theorem copy (whole : Image) (regions : Option MemoryRegions) (caller start heap : Nat)
    (callerBound : caller<2^40) (bounded : start+12<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+12]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (placed : Digit32CellCopy.Placed whole start) (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (lands : BitVec.ofNat 64 (4096+4*caller)+signExtend21 offset=BitVec.ofNat 64 (4096+4*start))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap) (a target : Cell) (aPlaced : a.placed) (targetPlaced : target.placed)
    (source : s.getReg .x18=a.pointer heap) (output : s.getReg .x20=target.pointer heap)
    (count : Nat) (length : Digit32Cell.usedLength s (a.pointer heap)=count) (fits : count≤target.kind.capacity) :
    CellCall64.Result whole regions caller heap s
      (CallExecution.returnState (Digit32CellCopy.run count (CallExecution.callState offset s)))
      (CellHeap64.assign values target (values a)) (6*count+8) (6*count+8) := by
  have sourceFits : count≤a.kind.capacity := by rw [← length];exact (realizes a aPlaced).1.fits
  apply CellCall64.copy whole regions caller start heap callerBound bounded offset callWord returnWord placed s pc lands
    values realizes space a target aPlaced targetPlaced source output count length fits
  · intro offset member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact ⟨(ports.length a aPlaced).1,(ports.length target targetPlaced).2.1,
        (ports.length a aPlaced).2.2,(ports.length target targetPlaced).2.2⟩
    · exact ⟨(ports.sign a aPlaced).1,(ports.sign target targetPlaced).2.1,
        (ports.sign a aPlaced).2.2,(ports.sign target targetPlaced).2.2⟩
  · intro i hi
    have ar := ports.digit a aPlaced i (by omega)
    have ow := ports.digit target targetPlaced i (by omega)
    exact ⟨ar.1,ow.2.1,ar.2.2,ow.2.2⟩

theorem multiply_rows {whole : Image} {regions : Option MemoryRegions} {heap : Nat}
    (ports : CellPorts64.Access whole regions heap) (a b target : Cell)
    (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed) (m n : Nat)
    (aFits : m≤a.kind.capacity) (bFits : n≤b.kind.capacity) (fits : m+n≤target.kind.capacity) :
    Digit32MultiplyRow.RowsAccess whole regions (a.pointer heap) (b.pointer heap) (target.pointer heap) m n := by
  intro i hi
  have ai := ports.digit a aPlaced i (by omega)
  refine ⟨ai.1,ai.2.2,?_,?_⟩
  · intro j hj
    have bj := ports.digit b bPlaced j (by omega)
    have out := ports.digit target targetPlaced (i+j) (by omega)
    simpa only [atOffset,Digit32SignedAdd.Arithmetic.offset_add] using
      (show MemoryCopy.allows regions whole (atOffset (b.pointer heap) j) false=true ∧
        MemoryCopy.allows regions whole (atOffset (target.pointer heap) (i+j)) false=true ∧
        MemoryCopy.allows regions whole (atOffset (target.pointer heap) (i+j)) true=true ∧
        accessValid (atOffset (b.pointer heap) j) 8=true ∧ accessValid (atOffset (target.pointer heap) (i+j)) 8=true from
        ⟨bj.1,out.1,out.2.1,bj.2.2,out.2.2⟩)
  · have out := ports.digit target targetPlaced (i+n) (by omega)
    simpa only [atOffset,Digit32SignedAdd.Arithmetic.offset_add] using out.2

theorem multiply (whole : Image) (regions : Option MemoryRegions) (caller start heap : Nat)
    (callerBound : caller<2^40) (bounded : start+53<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+53]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (placed : ∀j<53,whole.code[start+j]?=Digit32FullMultiply.image.code[j]?) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (lands : BitVec.ofNat 64 (4096+4*caller)+signExtend21 offset=BitVec.ofNat 64 (4096+4*start))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap) (a b target : Cell)
    (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed) (differentA : target≠a) (differentB : target≠b)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap) (output : s.getReg .x20=target.pointer heap)
    (m n : Nat) (lengthA : Digit32Cell.usedLength s (a.pointer heap)=m)
    (lengthB : Digit32Cell.usedLength s (b.pointer heap)=n) (fits : m+n≤target.kind.capacity) :
    CellCall64.Result whole regions caller heap s
      (CallExecution.returnState (Digit32FullMultiply.run m n (CallExecution.callState offset s)))
      (CellHeap64.assign values target (values a*values b))
      (Digit32FullMultiply.runSteps m n (CallExecution.callState offset s)+2)
      (Digit32FullMultiply.runCycles m n (CallExecution.callState offset s)+2) ∧
      Digit32FullMultiply.runCycles m n (CallExecution.callState offset s)+2≤14*m*n+21*m+11*n+18 := by
  have aFits : m≤a.kind.capacity := by rw [← lengthA];exact (realizes a aPlaced).1.fits
  have bFits : n≤b.kind.capacity := by rw [← lengthB];exact (realizes b bPlaced).1.fits
  constructor
  · apply CellCall64.multiply whole regions caller start heap callerBound bounded offset callWord returnWord placed s pc lands
      values realizes space a b target aPlaced bPlaced targetPlaced differentA differentB sourceA sourceB output m n lengthA lengthB fits
    · exact ⟨(ports.length a aPlaced).1,(ports.length a aPlaced).2.2,(ports.sign a aPlaced).1,(ports.sign a aPlaced).2.2⟩
    · exact ⟨(ports.length b bPlaced).1,(ports.length b bPlaced).2.2,(ports.sign b bPlaced).1,(ports.sign b bPlaced).2.2⟩
    · exact ports.write target targetPlaced _ fits
    · exact multiply_rows ports a b target aPlaced bPlaced targetPlaced m n aFits bFits fits
    · exact ports.read target targetPlaced _ fits
    · exact (ports.length target targetPlaced).2.1
    · exact (ports.sign target targetPlaced).2.1
    · exact (ports.length target targetPlaced).2.2
    · exact (ports.sign target targetPlaced).2.2
  · have mp : 0<m := by rw [← lengthA];exact (realizes a aPlaced).1.positive
    have bound := Digit32FullMultiply.cycles_bound m n (by omega) (CallExecution.callState offset s)
    omega

end HermiteSVP.Lll.CellInvoke64
