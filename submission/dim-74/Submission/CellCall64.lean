import Submission.CellArithmetic64
import Submission.CellControl64

/-! Returning arithmetic calls retain the abstract integer heap and persistent
controller state. These wrappers include the actual JAL and JALR instructions. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellCall64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64

structure Result (whole : Image) (regions : Option MemoryRegions) (caller heap : Nat)
    (s t : State) (values : Heap) (steps cycles : Nat) : Prop where
  execution : ∀fuel,execute whole (steps+fuel) s regions=(execute whole fuel t regions).charge cycles
  pc : t.pc=BitVec.ofNat 64 (4096+4*(caller+1))
  realizes : Realizes t heap values
  controls : ControlFrame s t heap
  registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r

theorem returned (whole : Image) (regions : Option MemoryRegions) (caller exitIndex heap : Nat)
    (callerBound : caller<2^40) (exitBound : exitIndex<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[exitIndex]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (s leaf : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*caller)) (values : Heap) (steps cycles : Nat)
    (execution : ∀fuel,execute whole (steps+fuel) (CallExecution.callState offset s) regions=
      (execute whole fuel leaf regions).charge cycles)
    (leafPC : leaf.pc=BitVec.ofNat 64 (4096+4*exitIndex))
    (realizes : Realizes leaf heap values)
    (controls : ControlFrame (CallExecution.callState offset s) leaf heap)
    (registers : ∀r,r=.x1 ∨ r=.x29 ∨ r=.x30 →
      leaf.getReg r=(CallExecution.callState offset s).getReg r) :
    Result whole regions caller heap s (CallExecution.returnState leaf) values (steps+2) (cycles+2) := by
  refine ⟨?_,?_,return_realizes realizes,CellControl64.call_frame offset controls,?_⟩
  · exact CallExecution.call_at whole caller exitIndex callerBound exitBound offset callWord returnWord
      s leaf pc steps cycles regions execution leafPC
  · exact CallExecution.call_return_pc offset s leaf caller pc (registers .x1 (Or.inl rfl))
  · intro r kept
    have notLink : r≠.x1 := by rcases kept with rfl|rfl <;> decide
    exact CallExecution.call_preserved_register offset s leaf r notLink (registers r (Or.inr kept))

theorem copy (whole : Image) (regions : Option MemoryRegions) (caller start heap : Nat)
    (callerBound : caller<2^40) (bounded : start+12<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+12]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (placed : Digit32CellCopy.Placed whole start)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (lands : BitVec.ofNat 64 (4096+4*caller)+signExtend21 offset=BitVec.ofNat 64 (4096+4*start))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (a target : Cell) (aPlaced : a.placed) (targetPlaced : target.placed)
    (source : s.getReg .x18=a.pointer heap) (output : s.getReg .x20=target.pointer heap)
    (count : Nat) (length : Digit32Cell.usedLength s (a.pointer heap)=count) (fits : count≤target.kind.capacity)
    (headAccess : Digit32CellCopy.HeaderAccess whole regions (a.pointer heap) (target.pointer heap))
    (access : Digit32CellCopy.Access whole regions (a.pointer heap) (target.pointer heap) count) :
    Result whole regions caller heap s
      (CallExecution.returnState (Digit32CellCopy.run count (CallExecution.callState offset s)))
      (CellHeap64.assign values target (values a)) (6*count+8) (6*count+8) := by
  let entered := CallExecution.callState offset s
  have before : Realizes entered heap values := call_realizes offset realizes
  have aPointer : entered.getReg .x18=a.pointer heap := source
  have outPointer : entered.getReg .x20=target.pointer heap := output
  have len : Digit32Cell.usedLength entered (a.pointer heap)=count := length
  have aValid := (before a aPlaced).1
  have positive : 0<count := by rw [← len];exact aValid.positive
  have sourceFits : count≤a.kind.capacity := by rw [← len];exact aValid.fits
  have countBound : count<2^64 := by have bound:=CellArithmetic64.capacity_bound a.kind;omega
  have inputPC : entered.pc=Digit32SignedAdd.pcAt start 0 := by
    simpa only [Digit32SignedAdd.pcAt,Nat.add_zero] using CallExecution.call_pc offset s caller start pc lands
  have execution := Digit32CellCopy.run_cps whole regions start bounded placed count positive countBound entered
    (by rw [aPointer];exact len) inputPC (by rw [aPointer,outPointer];exact headAccess)
    (by rw [aPointer,outPointer];exact access)
  have resultHeap := CellArithmetic64.copy before space aPlaced targetPlaced aPointer outPointer count len fits
  have separation : Digit32CellCopy.CellAlias (entered.getReg .x20) (entered.getReg .x18) count := by
    rw [outPointer,aPointer]
    exact CellArithmetic64.copy_alias space a target aPlaced targetPlaced count sourceFits fits
  have controls : ControlFrame entered (Digit32CellCopy.run count entered) heap := by
    apply of_output space targetPlaced
    intro address outside apartLength apartSign
    apply Digit32CellCopy.run_frame count entered separation address
    · rw [outPointer];intro i hi;exact outside i (by omega)
    · rw [outPointer];exact apartLength
    · rw [outPointer];exact apartSign
  have result := returned whole regions caller (start+12) heap callerBound bounded offset callWord returnWord
    s (Digit32CellCopy.run count entered) pc _ (6*count+6) (6*count+6) execution.1 execution.2
    resultHeap controls (fun r kept => Digit32CellCopy.run_register count entered r
      (by rcases kept with rfl|rfl|rfl <;> simp))
  simpa only [show 6*count+6+2=6*count+8 by omega] using result

theorem multiply (whole : Image) (regions : Option MemoryRegions) (caller start heap : Nat)
    (callerBound : caller<2^40) (bounded : start+53<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+53]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (placed : ∀ j<53,whole.code[start+j]?=Digit32FullMultiply.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (lands : BitVec.ofNat 64 (4096+4*caller)+signExtend21 offset=BitVec.ofNat 64 (4096+4*start))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (a b target : Cell) (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed)
    (differentA : target≠a) (differentB : target≠b)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap)
    (output : s.getReg .x20=target.pointer heap) (m n : Nat)
    (lengthA : Digit32Cell.usedLength s (a.pointer heap)=m)
    (lengthB : Digit32Cell.usedLength s (b.pointer heap)=n) (fits : m+n≤target.kind.capacity)
    (aAccess : Digit32FullMultiply.HeaderAccess whole regions (a.pointer heap))
    (bAccess : Digit32FullMultiply.HeaderAccess whole regions (b.pointer heap))
    (zeroAccess : Digit32ZeroLoop.Access whole regions (target.pointer heap) (m+n))
    (rowAccess : Digit32MultiplyRow.RowsAccess whole regions (a.pointer heap) (b.pointer heap) (target.pointer heap) m n)
    (readOutput : Digit32TrimCell.ReadAccess whole regions (target.pointer heap) (m+n))
    (lengthPermit : MemoryCopy.allows regions whole (target.pointer heap-16) true=true)
    (signPermit : MemoryCopy.allows regions whole (target.pointer heap-8) true=true)
    (lengthAligned : accessValid (target.pointer heap-16) 8=true)
    (signAligned : accessValid (target.pointer heap-8) 8=true) :
    Result whole regions caller heap s
      (CallExecution.returnState (Digit32FullMultiply.run m n (CallExecution.callState offset s)))
      (CellHeap64.assign values target (values a*values b))
      (Digit32FullMultiply.runSteps m n (CallExecution.callState offset s)+2)
      (Digit32FullMultiply.runCycles m n (CallExecution.callState offset s)+2) := by
  let entered := CallExecution.callState offset s
  have before : Realizes entered heap values := call_realizes offset realizes
  have aPointer : entered.getReg .x18=a.pointer heap := sourceA
  have bPointer : entered.getReg .x19=b.pointer heap := sourceB
  have outPointer : entered.getReg .x20=target.pointer heap := output
  have aLen : Digit32Cell.usedLength entered (a.pointer heap)=m := lengthA
  have bLen : Digit32Cell.usedLength entered (b.pointer heap)=n := lengthB
  have av := (before a aPlaced).1
  have bv := (before b bPlaced).1
  have mp : 0<m := by rw [← aLen];exact av.positive
  have np : 0<n := by rw [← bLen];exact bv.positive
  have countBound : m+n<2^64 := by have bound:=CellArithmetic64.capacity_bound target.kind;omega
  have am : entered.getMem (entered.getReg .x18-16)=BitVec.ofNat 64 m := by
    rw [aPointer];exact CellArithmetic64.header_of_length entered _ m aLen
  have bn : entered.getMem (entered.getReg .x19-16)=BitVec.ofNat 64 n := by
    rw [bPointer];exact CellArithmetic64.header_of_length entered _ n bLen
  have inputPC : entered.pc=BitVec.ofNat 64 (4096+4*start) :=
    CallExecution.call_pc offset s caller start pc lands
  have resultHeap := CellArithmetic64.multiply before space aPlaced bPlaced targetPlaced differentA differentB
    aPointer bPointer outPointer m n aLen bLen fits
  have bFits : n≤b.kind.capacity := by rw [← bLen];exact bv.fits
  have apartB : Digit32MultiplyRow.Apart (entered.getReg .x20) (m+n) (entered.getReg .x19) n := by
    rw [outPointer,bPointer]
    intro i hi j hj
    exact CellArithmetic64.digit_apart space target b targetPlaced bPlaced differentB i j (by omega) (by omega)
  have outSpace : (entered.getReg .x20).toNat+8*(m+n)≤2^64 := by
    rw [outPointer];have bound:=(pointer_space heap target targetPlaced space).2;omega
  have controls : ControlFrame entered (Digit32FullMultiply.run m n entered) heap := by
    apply of_output space targetPlaced
    intro address outside apartLength apartSign
    apply Digit32FullMultiply.run_frame m n (by omega) entered am bn outSpace apartB address
    · rw [outPointer];intro i hi;exact outside i (by omega)
    · rw [outPointer];exact apartLength
    · rw [outPointer];exact apartSign
  apply returned whole regions caller (start+53) heap callerBound bounded offset callWord returnWord s _ pc _
    (Digit32FullMultiply.runSteps m n entered) (Digit32FullMultiply.runCycles m n entered) ?_
    (Digit32FullMultiply.run_pc m n mp np countBound entered am bn start inputPC)
    resultHeap controls (fun r kept => Digit32FullMultiply.run_register m n entered r kept)
  intro fuel
  apply Digit32FullMultiply.run_at whole start bounded placed m n mp np countBound entered am bn inputPC fuel regions
  · rw [aPointer];exact aAccess
  · rw [bPointer];exact bAccess
  · rw [outPointer];exact zeroAccess
  · rw [aPointer,bPointer,outPointer];exact rowAccess
  · rw [outPointer];exact readOutput
  · rw [outPointer];exact lengthPermit
  · rw [outPointer];exact signPermit
  · rw [outPointer];exact lengthAligned
  · rw [outPointer];exact signAligned

theorem signed_add_sub (whole : Image) (regions : Option MemoryRegions) (caller start heap : Nat)
    (callerBound : caller<2^40) (bounded : start+121<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+121]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (s t : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (a b target : Cell) (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap)
    (output : s.getReg .x20=target.pointer heap) (subtract : Bool) (maximum cycles : Nat)
    (completed : Digit32SignedAdd.Outcome whole regions start (CallExecution.callState offset s) t
      target.kind.capacity maximum cycles (Digit32SignedAdd.Dispatch.expected subtract (CallExecution.callState offset s))) :
    Result whole regions caller heap s (CallExecution.returnState t)
      (CellHeap64.assign values target (if subtract then values a-values b else values a+values b))
      (cycles+2) (cycles+2) := by
  have before := call_realizes offset realizes
  have resultHeap := CellArithmetic64.signed_add_sub subtract before space aPlaced bPlaced targetPlaced
    sourceA sourceB output completed
  have controls : ControlFrame (CallExecution.callState offset s) t heap := by
    apply of_output space targetPlaced
    intro address outside len sign
    apply completed.frame address
    · change ∀i<target.kind.capacity,address≠s.getReg .x20+BitVec.ofNat 64 (8*i)
      rw [output];exact outside
    · change address≠s.getReg .x20-16;rw [output];exact len
    · change address≠s.getReg .x20-8;rw [output];exact sign
  exact returned whole regions caller (start+121) heap callerBound bounded offset callWord returnWord s t pc _
    cycles cycles completed.execution completed.pc resultHeap controls completed.reserved

theorem floor (whole : Image) (regions : Option MemoryRegions) (caller start heap : Nat)
    (callerBound : caller<2^40) (bounded : start+251<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+251]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (s t : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (a b target : Cell) (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap)
    (output : s.getReg .x20=target.pointer heap) (n m steps cycles : Nat) (negative : Bool)
    (fits : n≤target.kind.capacity) (positive : 0<values b)
    (input : Digit32FloorEntry.Input whole regions start (CallExecution.callState offset s) (heap+512) n m negative)
    (completed : Digit32Floor.Completion whole regions start (CallExecution.callState offset s) t
      (heap+512) n m negative steps cycles) :
    Result whole regions caller heap s (CallExecution.returnState t)
      (CellHeap64.assign values target ((values a).fdiv (values b))) (steps+2) (cycles+2) := by
  have before := call_realizes offset realizes
  have resultHeap := CellArithmetic64.floor before space aPlaced bPlaced targetPlaced
    sourceA sourceB output fits positive input completed
  have controls : ControlFrame (CallExecution.callState offset s) t heap := by
    apply of_floor space targetPlaced fits
    intro address outside len sign digits
    apply completed.frame address outside
    · change address≠s.getReg .x20-16;rw [output];exact len
    · change address≠s.getReg .x20-8;rw [output];exact sign
    · change ∀i<n,address≠Digit32MemorySplice.atOffset (s.getReg .x20) i
      rw [output];exact digits
  apply returned whole regions caller (start+251) heap callerBound bounded offset callWord returnWord s t pc _
    steps cycles completed.execution completed.pc resultHeap controls
  intro r kept
  exact completed.registers r (by rcases kept with rfl|rfl|rfl <;> simp)

end HermiteSVP.Lll.CellCall64
