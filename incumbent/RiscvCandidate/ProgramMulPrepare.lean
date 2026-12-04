import RiscvCandidate.ProgramMulHeader
import RiscvCandidate.ProgramMulResult

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

def prepareEnd (state : State) : State := headerEnd (capacityEnd (nonzeroEnd (loadEnd state)))

structure Prepared (initial current : State) (leftSign rightSign : Bool)
    (leftDigits rightDigits : List Nat) : Prop where
  pc : current.pc = BitVec.ofNat 64 (4096 + 4 * 742)
  destination : current.getReg .x16 = initial.getReg .x10
  left : current.getReg .x17 = initial.getReg .x11
  right : current.getReg .x18 = initial.getReg .x12
  sp : current.getReg .x2 = initial.getReg .x2
  pointer : current.getReg .x5 = wordAddress (current.getReg .x16) 16
  counter : current.getReg .x6 = BitVec.ofNat 64 (leftDigits.length + rightDigits.length)
  leftLength : current.getReg .x19 = BitVec.ofNat 64 leftDigits.length
  rightLength : current.getReg .x20 = BitVec.ofNat 64 rightDigits.length
  leftStored : Stores current (current.getReg .x17) leftSign leftDigits
  rightStored : Stores current (current.getReg .x18) rightSign rightDigits
  sign : current.getMem (current.getReg .x16) = if Bool.xor leftSign rightSign then 1 else 0
  length : current.getMem (current.getReg .x16 + 8) =
    BitVec.ofNat 64 (leftDigits.length + rightDigits.length)
  frame : ∀ address, address ≠ initial.getReg .x10 → address ≠ initial.getReg .x10 + 8#64 →
    current.getMem address = initial.getMem address

theorem natWord_nonzero (n : Nat) (positive : 0 < n) (bounded : n ≤ 256) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro equal
  have equal := congrArg BitVec.toNat equal
  change n % 2^64 = 0 at equal
  rw [Nat.mod_eq_of_lt (by omega)] at equal
  omega

/-- Decode both operand headers, take the nonzero path and the capacity check,
and write the product sign and allocated output length. -/
theorem run_prepare (state : State) (leftSign rightSign : Bool)
    (leftDigits rightDigits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 725))
    (leftPositive : 0 < leftDigits.length) (rightPositive : 0 < rightDigits.length)
    (fit : leftDigits.length + rightDigits.length ≤ Program.limbCapacity)
    (destinationSafe : SlotSafe (state.getReg .x10))
    (leftSafe : SlotSafe (state.getReg .x11))
    (rightSafe : SlotSafe (state.getReg .x12))
    (leftDisjoint : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightDisjoint : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (leftStored : Stores state (state.getReg .x11) leftSign leftDigits)
    (rightStored : Stores state (state.getReg .x12) rightSign rightDigits) :
    Runs Program.image state (prepareEnd state) 17 17 ∧
      Prepared state (prepareEnd state) leftSign rightSign leftDigits rightDigits := by
  have capacity : leftDigits.length + rightDigits.length ≤ 256 := fit
  let loaded := loadEnd state
  let guarded := nonzeroEnd loaded
  let header := capacityEnd guarded
  have loadRegs := loadEnd_registers state
  have leftLength : loaded.getReg .x19 = BitVec.ofNat 64 leftDigits.length :=
    loadRegs.2.2.2.1.trans leftStored.2.1
  have rightLength : loaded.getReg .x20 = BitVec.ofNat 64 rightDigits.length :=
    loadRegs.2.2.2.2.trans rightStored.2.1
  have leftNonzero : loaded.getReg .x19 ≠ 0#64 := by
    rw [leftLength]
    exact natWord_nonzero _ leftPositive (by omega)
  have rightNonzero : loaded.getReg .x20 ≠ 0#64 := by
    rw [rightLength]
    exact natWord_nonzero _ rightPositive (by omega)
  have loadedPC : loaded.pc = BitVec.ofNat 64 (4096 + 4 * 730) := by
    rw [loadEnd_pc, pc]
    rfl
  have guardedPC : guarded.pc = BitVec.ofNat 64 (4096 + 4 * 732) := by
    rw [nonzeroEnd_pc loaded leftNonzero rightNonzero, loadedPC]
    rfl
  have sameReg (reg : Reg) (h5 : reg ≠ .x5) (h21 : reg ≠ .x21) :
      header.getReg reg = loaded.getReg reg := by
    rw [capacityEnd_register_frame guarded reg h5 h21, nonzeroEnd_registers]
  have destination : header.getReg .x16 = state.getReg .x10 :=
    (sameReg .x16 (by decide) (by decide)).trans loadRegs.1
  have left : header.getReg .x17 = state.getReg .x11 :=
    (sameReg .x17 (by decide) (by decide)).trans loadRegs.2.1
  have right : header.getReg .x18 = state.getReg .x12 :=
    (sameReg .x18 (by decide) (by decide)).trans loadRegs.2.2.1
  have count : header.getReg .x21 = BitVec.ofNat 64 (leftDigits.length + rightDigits.length) := by
    rw [capacityEnd_registers, nonzeroEnd_registers, nonzeroEnd_registers,
      leftLength, rightLength, ← BitVec.ofNat_add]
  have headerPC : header.pc = BitVec.ofNat 64 (4096 + 4 * 735) := by
    rw [capacityEnd_pc leftDigits.length rightDigits.length guarded capacity
      ((nonzeroEnd_registers _ _).trans leftLength)
      ((nonzeroEnd_registers _ _).trans rightLength), guardedPC]
    rfl
  have headerMemory (address : BitVec 64) : header.getMem address = state.getMem address := by
    rw [capacityEnd_memory, nonzeroEnd_memory, loadEnd_memory]
  have other (base : BitVec 64) (safe : SlotSafe base)
      (disjoint : SlotsDisjoint base (state.getReg .x10))
      (offset : Nat) (inside : offset < Program.integerBytes) :
      wordAddress base offset ≠ state.getReg .x10 ∧
      wordAddress base offset ≠ state.getReg .x10 + 8#64 :=
    (outside_slot_from_disjoint safe destinationSafe disjoint offset inside).header
  have leftHeader : header.getReg .x17 ≠ header.getReg .x16 + 8#64 := by
    rw [left, destination]
    simpa [wordAddress] using
      (other _ leftSafe leftDisjoint 0 (by decide)).2
  have rightHeader : header.getReg .x18 ≠ header.getReg .x16 + 8#64 := by
    rw [right, destination]
    simpa [wordAddress] using
      (other _ rightSafe rightDisjoint 0 (by decide)).2
  have finalReg (reg : Reg) (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) :
      (prepareEnd state).getReg reg = header.getReg reg :=
    headerEnd_register_frame header reg h5 h6
  have memory (address : BitVec 64) :
      (prepareEnd state).getMem address =
        if address = state.getReg .x10 then
          state.getMem (state.getReg .x11) ^^^ state.getMem (state.getReg .x12)
        else if address = state.getReg .x10 + 8#64 then
          BitVec.ofNat 64 (leftDigits.length + rightDigits.length)
        else state.getMem address := by
    rw [show (prepareEnd state).getMem address =
        (headerEnd header).getMem address from rfl,
      headerEnd_memory header address leftHeader rightHeader,
      destination, left, right, count, headerMemory, headerMemory, headerMemory]
  have memoryFrame (address : BitVec 64) (h0 : address ≠ state.getReg .x10)
      (h8 : address ≠ state.getReg .x10 + 8#64) :
      (prepareEnd state).getMem address = state.getMem address := by
    rw [memory, if_neg h0, if_neg h8]
  have headerDifference : state.getReg .x10 + 8#64 ≠ state.getReg .x10 := by
    intro equal
    have injection := wordAddress_injective destinationSafe 8 0 (by decide) (by decide)
    have contradiction : 8 = 0 := injection.mp (by simpa [wordAddress] using equal)
    omega
  refine ⟨(((run_load state pc leftSafe rightSafe).thenDo (run_nonzero loaded loadedPC leftNonzero)).thenDo
    (run_capacity guarded guardedPC)).thenDo (run_header header headerPC
      (by rw [left]; exact leftSafe) (by rw [right]; exact rightSafe)
      (by rw [destination]; exact destinationSafe)),
    ?_, (finalReg .x16 (by decide) (by decide)).trans destination,
    (finalReg .x17 (by decide) (by decide)).trans left,
    (finalReg .x18 (by decide) (by decide)).trans right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, memoryFrame⟩
  · rw [show (prepareEnd state).pc = (headerEnd header).pc from rfl, headerEnd_pc, headerPC]
    rfl
  · exact ((finalReg .x2 (by decide) (by decide)).trans
      (sameReg .x2 (by decide) (by decide))).trans
      (loadEnd_register_frame state .x2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · rw [finalReg .x16 (by decide) (by decide)]
    exact (headerEnd_registers header).1
  · exact (headerEnd_registers header).2.trans count
  · exact ((finalReg .x19 (by decide) (by decide)).trans
      (sameReg .x19 (by decide) (by decide))).trans leftLength
  · exact ((finalReg .x20 (by decide) (by decide)).trans
      (sameReg .x20 (by decide) (by decide))).trans rightLength
  · rw [finalReg .x17 (by decide) (by decide), left]
    apply stored_frame leftStored
    intro offset inside
    exact memoryFrame _ (other _ leftSafe leftDisjoint offset inside).1
      (other _ leftSafe leftDisjoint offset inside).2
  · rw [finalReg .x18 (by decide) (by decide), right]
    apply stored_frame rightStored
    intro offset inside
    exact memoryFrame _ (other _ rightSafe rightDisjoint offset inside).1
      (other _ rightSafe rightDisjoint offset inside).2
  · rw [finalReg .x16 (by decide) (by decide), destination, memory, if_pos rfl,
      leftStored.1, rightStored.1, sign_word_xor]
  · rw [finalReg .x16 (by decide) (by decide), destination]
    change (prepareEnd state).getMem (state.getReg .x10 + 8#64) = _
    rw [memory, if_neg headerDifference, if_pos rfl]

end HermiteSVP.RiscvCandidate.ProgramMul
