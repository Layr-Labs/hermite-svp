import Submission.CellMachineCall64
import Submission.CellSafety64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellSafetyInput64
open RiscvZkvm.Rv64 Riscv RiscvCandidate
open CellLayout64 CellHeap64 CellMachineCall64

theorem length_le {s : State} {heap : Nat} {values : Heap} (realizes : Realizes s heap values)
    (cell : Cell) (placed : cell.placed) (width : Nat) (digits : CellSafety64.Digits (values cell) width) :
    Digit32Cell.usedLength s (cell.pointer heap)≤width := by
  have before := realizes cell placed
  have fits : TargetOperandBounds.Fits (Digit32Cell.value s (cell.pointer heap)) (32*width) := by
    change TargetOperandBounds.Fits (CellHeap64.value s heap cell) (32*width)
    rw [before.2]
    exact digits.2
  have natBound : (Digit32Cell.value s (cell.pointer heap)).natAbs<2^(32*width) := by
    unfold TargetOperandBounds.Fits at fits
    rw [← Int.natCast_natAbs] at fits
    exact_mod_cast fits
  exact (Digit32Capacity.valid_shrink_bits s (cell.pointer heap) cell.kind.capacity width (32*width)
    before.1 digits.1 (Nat.le_refl _) natBound).fits

theorem input (call : Call) (s : State) (heap : Nat) (values : Heap) (realizes : Realizes s heap values)
    (safe : CellSafety64.CallSafe (call.concrete s) values) : call.Input s heap values := by
  cases call with
  | small target value => exact ⟨safe.targetPlaced,safe.fits⟩
  | copy target source =>
    exact ⟨safe.targetPlaced,safe.fits.1,length_le realizes (source.cell s) safe.fits.1 _ safe.fits.2⟩
  | mul target left right =>
    obtain ⟨leftPlaced,rightPlaced,apartLeft,apartRight,m,n,leftDigits,rightDigits,room⟩ := safe.fits
    exact ⟨safe.targetPlaced,leftPlaced,rightPlaced,apartLeft,apartRight,
      (Nat.add_le_add (length_le realizes (left.cell s) leftPlaced m leftDigits)
        (length_le realizes (right.cell s) rightPlaced n rightDigits)).trans room⟩
  | add target left right | sub target left right =>
    obtain ⟨leftPlaced,rightPlaced,apartLeft,apartRight,m,n,leftDigits,rightDigits,room⟩ := safe.fits
    exact ⟨safe.targetPlaced,leftPlaced,rightPlaced,apartLeft,apartRight,
      (Nat.add_le_add_right (max_le_max (length_le realizes (left.cell s) leftPlaced m leftDigits)
        (length_le realizes (right.cell s) rightPlaced n rightDigits)) 1).trans room⟩
  | floor target left right =>
    obtain ⟨leftPlaced,rightPlaced,apartLeft,apartRight,leftDigits,positive⟩ := safe.fits
    exact ⟨safe.targetPlaced,leftPlaced,rightPlaced,apartLeft,apartRight,
      length_le realizes (left.cell s) leftPlaced _ leftDigits,positive⟩
  | abs target => exact ⟨safe.targetPlaced,True.intro⟩

theorem call_at (call : Call) (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (site : call.Site whole start) (s : State) (pc : s.pc=ControlLoop64.pcAt start)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (values : Heap) (realizes : Realizes s heap values)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access whole regions heap)
    (safe : CellSafety64.CallSafe (call.concrete s) values) :
    ∃t steps cycles,CellCall64.Result whole regions (start+call.steps) heap s t
      (CellPlan64.executeCall values (call.concrete s)) steps cycles ∧
      steps≤call.steps+call.leafBudget s heap ∧ cycles≤call.cycles+call.leafBudget s heap :=
  CellMachineCall64.call_at call whole regions start heap site s pc base values realizes space ports
    (input call s heap values realizes safe)

end HermiteSVP.Lll.CellSafetyInput64
