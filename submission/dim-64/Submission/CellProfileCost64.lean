import Submission.CellRealizedDigits64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellProfileCost64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64
open CellSafety64 (Digits)

/-- Effective magnitude digits, independent of the allocated cell capacity. -/
structure Widths where
  left : Nat
  right : Nat := 0
  quotient : Nat := 0

def Profile (call : CellPlan64.Call) (values : Heap) (widths : Widths) : Prop := match call with
  | .small _ _ | .abs _ => True
  | .copy _ source => Digits (values source) widths.left
  | .mul _ left right | .add _ left right | .sub _ left right =>
      Digits (values left) widths.left ∧ Digits (values right) widths.right
  | .floor _ left right => Digits (values left) widths.left ∧ Digits (values right) widths.right ∧
      Digits ((values left).fdiv (values right)) widths.quotient

/-- Includes the leaf's JAL/RET cost; the caller's address setup is separate. -/
def budget (call : CellPlan64.Call) (widths : Widths) : Nat := match call with
  | .small _ _ => 6
  | .copy _ _ => 6*widths.left+8
  | .mul _ _ _ => 14*widths.left*widths.right+21*widths.left+11*widths.right+18
  | .add _ _ _ | .sub _ _ _ => 26*max widths.left widths.right+82
  | .floor _ _ _ => 19*widths.left+16*widths.right+(widths.quotient+1)*(30*widths.right+87)+227
  | .abs _ => 1

theorem natAbs_bound {value : Int} {width : Nat} (digits : Digits value width) :
    value.natAbs < Digit32.base^width := by
  have fits := digits.2
  unfold TargetOperandBounds.Fits at fits
  rw [←Int.natCast_natAbs] at fits
  rw [Digit32Capacity.base_power]
  exact_mod_cast fits

theorem signed_unsigned_quotient (a b : Int) (positive : 0 < b) :
    a.natAbs/b.natAbs ≤ (a.fdiv b).natAbs := by
  have cast : (b.natAbs : Int)=b := by rw [Int.natCast_natAbs,abs_of_pos positive]
  have natPositive : 0 < b.natAbs := by
    have nonzero : b.natAbs≠0 := by intro zero;have eq := Int.natAbs_eq_zero.mp zero;omega
    omega
  simpa only [cast] using TargetBudget.unsigned_quotient_le_floor a b.natAbs natPositive

theorem floor_windows (s : State) (heap : Nat) (values : Heap) (realizes : Realizes s heap values)
    (a b : Cell) (aPlaced : a.placed) (bPlaced : b.placed) (positive : 0 < values b)
    (q : Nat) (quotient : Digits ((values a).fdiv (values b)) q) :
    Digit32Cell.usedLength s (a.pointer heap)-Digit32Cell.usedLength s (b.pointer heap)+1 ≤ q+1 := by
  have aValid := (realizes a aPlaced).1
  have bValid := (realizes b bPlaced).1
  have aValue : Digit32.value (Digit32Cell.words s (a.pointer heap))=(values a).natAbs := by
    rw [←Digit32Capacity.signed_natAbs (Digit32Cell.sign s (a.pointer heap))]
    exact congrArg Int.natAbs (realizes a aPlaced).2
  have bValue : Digit32.value (Digit32Cell.words s (b.pointer heap))=(values b).natAbs := by
    rw [←Digit32Capacity.signed_natAbs (Digit32Cell.sign s (b.pointer heap))]
    exact congrArg Int.natAbs (realizes b bPlaced).2
  have bPositive : 0 < Digit32.value (Digit32Cell.words s (b.pointer heap)) := by
    rw [bValue]
    have ne : (values b).natAbs≠0 := by intro zero;have eq := Int.natAbs_eq_zero.mp zero;omega
    omega
  have small : Digit32.value (Digit32Cell.words s (a.pointer heap))/Digit32.value (Digit32Cell.words s (b.pointer heap)) < Digit32.base^q := by
    rw [aValue,bValue]
    exact (signed_unsigned_quotient _ _ positive).trans_lt (natAbs_bound quotient)
  have bound := TargetOperandBounds.canonical_windows (Digit32Cell.words s (a.pointer heap))
    (Digit32Cell.words s (b.pointer heap)) q aValid.canonical bValid.digits bPositive small
  simpa only [Digit32Cell.words,LimbMemory.readWords_length] using bound

theorem leafBudget_profile (call : CellMachineCall64.Call) (s : State) (heap : Nat) (values : Heap)
    (widths : Widths) (realizes : Realizes s heap values)
    (safe : CellSafety64.CallSafe (call.concrete s) values)
    (profile : Profile (call.concrete s) values widths) :
    call.leafBudget s heap ≤ budget (call.concrete s) widths := by
  cases call with
  | small target value | abs target => exact Nat.le_refl _
  | copy target source =>
    have length := CellSafetyInput64.length_le realizes (source.cell s) safe.fits.1 widths.left profile
    change 6*(source.length s heap)+8≤6*widths.left+8
    dsimp only [CellMachineCall64.Operand.length]
    omega
  | mul target left right =>
    have l := CellSafetyInput64.length_le realizes (left.cell s) safe.fits.1 widths.left profile.1
    have r := CellSafetyInput64.length_le realizes (right.cell s) safe.fits.2.1 widths.right profile.2
    change 14*left.length s heap*right.length s heap+21*left.length s heap+11*right.length s heap+18≤_
    dsimp only [budget,CellMachineCall64.Call.concrete]
    dsimp only [CellMachineCall64.Operand.length]
    gcongr
  | add target left right | sub target left right =>
    have l := CellSafetyInput64.length_le realizes (left.cell s) safe.fits.1 widths.left profile.1
    have r := CellSafetyInput64.length_le realizes (right.cell s) safe.fits.2.1 widths.right profile.2
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 26 (max_le_max l r)) 82
  | floor target left right =>
    have l := CellSafetyInput64.length_le realizes (left.cell s) safe.fits.1 widths.left profile.1
    have r := CellSafetyInput64.length_le realizes (right.cell s) safe.fits.2.1 widths.right profile.2.1
    have windows := floor_windows s heap values realizes (left.cell s) (right.cell s)
      safe.fits.1 safe.fits.2.1 safe.fits.2.2.2.2.2 widths.quotient profile.2.2
    have core := Nat.mul_le_mul windows (show 30*right.length s heap+87≤30*widths.right+87 by dsimp only [CellMachineCall64.Operand.length];omega)
    change (19*left.length s heap+16*right.length s heap+
      (left.length s heap-right.length s heap+1)*(30*right.length s heap+87)+225)+2≤_
    dsimp only [budget,CellMachineCall64.Call.concrete]
    dsimp only [CellMachineCall64.Operand.length] at *
    omega

end HermiteSVP.Lll.CellProfileCost64
