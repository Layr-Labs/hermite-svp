import Submission.CellInvoke64

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellInvoke64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 Digit32MemorySplice

/-- Set one cell to the small nonnegative value in x10, including the actual JAL and return. -/
theorem set_small (whole : Image) (regions : Option MemoryRegions) (caller start heap : Nat)
    (callerBound : caller<2^40) (bounded : start+4<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+4]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (placed : ∀j<4,whole.code[start+j]?=CellSetSmall64.image.code[j]?) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (lands : BitVec.ofNat 64 (4096+4*caller)+signExtend21 offset=BitVec.ofNat 64 (4096+4*start))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap) (target : Cell) (targetPlaced : target.placed)
    (output : s.getReg .x20=target.pointer heap) (small : Digit32.Digit (s.getReg .x10)) :
    CellCall64.Result whole regions caller heap s
      (CallExecution.returnState (CellSetSmall64.state (CallExecution.callState offset s)))
      (CellHeap64.assign values target ((s.getReg .x10).toNat : Int)) 6 6 := by
  let entered := CallExecution.callState offset s
  let leaf := CellSetSmall64.state entered
  have before : Realizes entered heap values := call_realizes offset realizes
  have outputPointer : entered.getReg .x20=target.pointer heap := output
  have inputPC : entered.pc=BitVec.ofNat 64 (4096+4*start) := CallExecution.call_pc offset s caller start pc lands
  have valid := CellSetSmall64.state_valid entered target.kind.capacity (CellPorts64.capacity_positive target.kind) small
  have result := CellSetSmall64.state_value entered
  rw [outputPointer] at valid result
  have frame : ∀address,(∀i<target.kind.capacity,address≠atOffset (target.pointer heap) i) →
      address≠target.pointer heap-16 → address≠target.pointer heap-8 → leaf.getMem address=entered.getMem address := by
    intro address outside len sign
    apply CellSetSmall64.state_frame entered address
    · rw [outputPointer]
      have first := outside 0 (CellPorts64.capacity_positive target.kind)
      simpa only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using first
    · rw [outputPointer];exact sign
    · rw [outputPointer];exact len
  have updated : Realizes leaf heap (CellHeap64.assign values target ((s.getReg .x10).toNat : Int)) :=
    before.assign target _ valid result (fun cell placed different => frame_of_output space targetPlaced placed different frame)
  have controls : ControlFrame entered leaf heap := of_output space targetPlaced frame
  have leafPC : leaf.pc=BitVec.ofNat 64 (4096+4*(start+4)) := by
    change (CellSetSmall64.state entered).pc=_
    rw [CellSetSmall64.state_pc,inputPC]
    change BitVec.ofNat 64 (4096+4*start)+BitVec.ofNat 64 16=_
    rw [← BitVec.ofNat_add]
    congr 1
  have execution : ∀fuel,execute whole (4+fuel) entered regions=(execute whole fuel leaf regions).charge 4 := by
    intro fuel
    apply CellSetSmall64.run_at whole start bounded placed entered inputPC fuel regions
    apply CellSetSmall64Safety.safe
    rw [outputPointer]
    refine ⟨(ports.length target targetPlaced).2,(ports.sign target targetPlaced).2,?_⟩
    have first := (ports.digit target targetPlaced 0 (CellPorts64.capacity_positive target.kind)).2
    simpa only [CellSetSmall64Safety.Write,atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using first
  exact CellCall64.returned whole regions caller (start+4) heap callerBound bounded offset callWord returnWord
    s leaf pc _ 4 4 execution leafPC updated controls
    (fun r kept => CellSetSmall64.state_register entered r (by rcases kept with rfl|rfl|rfl <;> decide))

end HermiteSVP.Lll.CellInvoke64
