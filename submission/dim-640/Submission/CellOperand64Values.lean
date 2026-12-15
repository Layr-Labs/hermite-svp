import Submission.CellMachinePrepare64

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace HermiteSVP.Lll.CellOperand64Values
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellControl64 CellIndex64 CellMachineCall64

theorem literal (value : Nat) (small : value≤5) (s : State) :
    (Scalar.literal (BitVec.ofNat 12 value)).evalWord s=BitVec.ofNat 64 value := by
  interval_cases value <;> rfl

theorem control (slot : Fin 64) (delta : BitVec 12) (s : State) (heap value : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (stored : s.getMem (slotAddress heap slot.val)=BitVec.ofNat 64 value) :
    (Scalar.control slot delta).evalWord s=BitVec.ofNat 64 value+signExtend12 delta := by
  rw [Scalar.evalWord,ControlLoop64.slot_address s heap slot.val base slot.isLt,stored]

theorem control_zero (slot : Fin 64) (s : State) (heap value : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (stored : s.getMem (slotAddress heap slot.val)=BitVec.ofNat 64 value) :
    (Scalar.control slot 0#12).evalWord s=BitVec.ofNat 64 value := by
  rw [control slot 0#12 s heap value base stored]
  exact BitVec.add_zero _

theorem control_one (slot : Fin 64) (s : State) (heap value : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (stored : s.getMem (slotAddress heap slot.val)=BitVec.ofNat 64 value) :
    (Scalar.control slot 1#12).evalWord s=BitVec.ofNat 64 (value+1) := by
  rw [control slot 1#12 s heap value base stored]
  change BitVec.ofNat 64 value+BitVec.ofNat 64 1=_
  rw [← BitVec.ofNat_add]

theorem control_minus_one (slot : Fin 64) (s : State) (heap value : Nat) (positive : 0<value)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (stored : s.getMem (slotAddress heap slot.val)=BitVec.ofNat 64 value) :
    (Scalar.control slot (-1#12)).evalWord s=BitVec.ofNat 64 (value-1) := by
  rw [control slot (-1#12) s heap value base stored,
    show signExtend12 (-1#12)= -(1#64) from rfl,← BitVec.sub_eq_add_neg]
  have split : BitVec.ofNat 64 value=BitVec.ofNat 64 (value-1)+1#64 := by
    change _=BitVec.ofNat 64 (value-1)+BitVec.ofNat 64 1
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  rw [split,BitVec.add_sub_cancel]

theorem scalar_cell (kind : Kind) (atom : Scalar) (s : State) (value : Nat) (small : value<2^64)
    (evaluation : atom.evalWord s=BitVec.ofNat 64 value) :
    (Operand.mk kind (.scalar atom)).cell s=⟨kind,value⟩ :=
  Operand.cell_eq _ s value small evaluation

theorem literal_cell (kind : Kind) (value : Nat) (small : value≤5) (s : State) :
    (Operand.mk kind (.scalar (.literal (BitVec.ofNat 12 value)))).cell s=⟨kind,value⟩ :=
  scalar_cell kind _ s value (by omega) (literal value small s)

theorem matrix_cell (kind : Kind) (row col : Scalar) (s : State) (i j : Nat)
    (rowSmall : i<1024) (colSmall : j<1024)
    (rowValue : row.evalWord s=BitVec.ofNat 64 i) (colValue : col.evalWord s=BitVec.ofNat 64 j) :
    (Operand.mk kind (.matrix row col)).cell s=⟨kind,1024*i+j⟩ :=
  Operand.cell_eq _ s (1024*i+j) (by omega) (Index.matrix_nat row col s i j rowValue colValue)

end HermiteSVP.Lll.CellOperand64Values
