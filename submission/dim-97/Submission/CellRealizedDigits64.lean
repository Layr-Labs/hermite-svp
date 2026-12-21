import Submission.CellSafetyInput64

set_option autoImplicit false
namespace HermiteSVP.Lll.CellRealizedDigits64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellHeap64 CellLayout64

theorem realized_digits (s : State) (heap : Nat) (values : Heap) (realizes : Realizes s heap values)
    (cell : Cell) (placed : cell.placed) : CellSafety64.Digits (values cell) cell.kind.capacity := by
  obtain ⟨valid,equal⟩ := realizes cell placed
  have magnitude := Digit32.value_bound (Digit32Cell.words s (cell.pointer heap)) valid.digits
  have length : (Digit32Cell.words s (cell.pointer heap)).length≤cell.kind.capacity := by
    simpa only [Digit32Cell.words,LimbMemory.readWords_length] using valid.fits
  have bound := magnitude.trans_le (Nat.pow_le_pow_right (show 1≤Digit32.base by decide) length)
  rw [Digit32Capacity.base_power] at bound
  have signed : (Digit32Cell.value s (cell.pointer heap)).natAbs < 2^(32*cell.kind.capacity) := by
    simpa only [Digit32Cell.value,Digit32Capacity.signed_natAbs] using bound
  refine ⟨valid.positive.trans_le valid.fits,?_⟩
  unfold TargetOperandBounds.Fits
  rw [←equal,←Int.natCast_natAbs]
  exact_mod_cast signed

end HermiteSVP.Lll.CellRealizedDigits64
