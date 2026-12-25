import Submission.CellMachineCall64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellMachineCall64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64

/-- A state-independent ceiling. More precise semantic widths may replace it
when composing the main controller's weighted work bound. -/
def Call.maxLeafBudget : Call → Nat
  | .small _ _ => 6
  | .copy _ source => 6*source.kind.capacity+8
  | .mul _ left right => 14*left.kind.capacity*right.kind.capacity+21*left.kind.capacity+11*right.kind.capacity+18
  | .add _ left right | .sub _ left right => 26*max left.kind.capacity right.kind.capacity+82
  | .floor _ left right => 19*left.kind.capacity+16*right.kind.capacity+(left.kind.capacity+1)*(30*right.kind.capacity+87)+227
  | .abs _ => 1

theorem Operand.length_bound (operand : Operand) {s : State} {heap : Nat} {values : Heap}
    (realizes : Realizes s heap values) (placed : (operand.cell s).placed) :
    operand.length s heap≤operand.kind.capacity := (realizes (operand.cell s) placed).1.fits

theorem Call.leafBudget_bound (call : Call) (s : State) (heap : Nat) (values : Heap)
    (realizes : Realizes s heap values) (input : call.Input s heap values) :
    call.leafBudget s heap≤call.maxLeafBudget := by
  cases call with
  | small target value | abs target => exact Nat.le_refl _
  | copy target source =>
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 (source.length_bound realizes input.fits.1)) 8
  | mul target left right =>
    have leftBound := left.length_bound realizes input.fits.1
    have rightBound := right.length_bound realizes input.fits.2.1
    dsimp only [Call.leafBudget,Call.maxLeafBudget]
    gcongr
  | add target left right | sub target left right =>
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 26
      (max_le_max (left.length_bound realizes input.fits.1) (right.length_bound realizes input.fits.2.1))) 82
  | floor target left right =>
    have leftBound := left.length_bound realizes input.fits.1
    have rightBound := right.length_bound realizes input.fits.2.1
    have widthBound : left.length s heap-right.length s heap+1≤left.kind.capacity+1 := by omega
    have perDigitBound : 30*right.length s heap+87≤30*right.kind.capacity+87 := by omega
    have product := Nat.mul_le_mul widthBound perDigitBound
    dsimp only [Call.leafBudget,Call.maxLeafBudget,Digit32Floor.budget]
    omega

theorem call_at_bounded (call : Call) (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (site : call.Site whole start) (s : State) (pc : s.pc=ControlLoop64.pcAt start)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (values : Heap) (realizes : Realizes s heap values)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access whole regions heap)
    (input : call.Input s heap values) :
    ∃t steps cycles,CellCall64.Result whole regions (start+call.steps) heap s t
      (CellPlan64.executeCall values (call.concrete s)) steps cycles ∧
      steps≤call.steps+call.maxLeafBudget ∧ cycles≤call.cycles+call.maxLeafBudget := by
  obtain ⟨t,steps,cycles,result,stepBound,cycleBound⟩ := call_at call whole regions start heap site s pc base values realizes space ports input
  have bound := call.leafBudget_bound s heap values realizes input
  exact ⟨t,steps,cycles,result,stepBound.trans (Nat.add_le_add_left bound _),cycleBound.trans (Nat.add_le_add_left bound _)⟩

end HermiteSVP.Lll.CellMachineCall64
