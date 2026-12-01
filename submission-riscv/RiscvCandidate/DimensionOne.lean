import Challenge
import RiscvCandidate.Execution

/-!
# Verified one-dimensional RISC-V base case

The actual instruction image loads the sole matrix entry, stores it in the
output buffer, and halts successfully. The theorem checks the protected input
and output codecs and the exact five-cycle execution for every admitted signed
entry. This module is a building block; a full submission must also solve
dimensions two through eight with the same image.
-/

namespace HermiteSVP.RiscvCandidate.DimensionOne

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 4000

def copyImage : Image :=
  { code := [0x00853303, 0x0065b023, 0x00100293, 0x00000513, 0x00000073], data := [] }

theorem copyImage_valid : copyImage.Valid riscvBuffers := by decide

theorem sum_bytes (word count : Nat) :
    (∑ i ∈ Finset.range count, (word / 2^(8*i) % 2^8) * 2^(8*i)) =
      word % 2^(8*count) := by
  induction count with
  | zero => simp [Nat.mod_one]
  | succ count ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mod_mul]
    rw [Nat.mul_comm (2^(8*count))]

theorem from_bytes (word : BitVec 64) :
    BitVec.ofNat 64 (∑ i ∈ Finset.range 8,
      (word.extractLsb' (8 * i) 8).toNat * 2 ^ (8 * i)) = word := by
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [sum_bytes]
  change BitVec.ofNat 64 (word.toNat % 2^64) = word
  rw [Nat.mod_eq_of_lt word.isLt, BitVec.ofNat_toNat]
  simp

theorem input_word (basis : Basis 1) :
    (riscvInitial copyImage basis).getMem 0x10008 = BitVec.ofInt 64 (basis 0 0) := by
  simp only [riscvInitial, MachineState.getMem_setReg]
  change BitVec.ofNat 64 _ = _
  apply Eq.trans ?_ (from_bytes (BitVec.ofInt 64 (basis 0 0)))
  apply congrArg (BitVec.ofNat 64)
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < 8 := Finset.mem_range.mp hi
  have address : riscvInputBase ≤ (0x10008 : BitVec 64).toNat + i ∧
      (0x10008 : BitVec 64).toNat + i < riscvInputBase + 8 * (1 + 1 * 1) := by
    change 65536 ≤ 65544 + i ∧ 65544 + i < 65552
    omega
  simp only [address]
  have offset : (0x10008 : BitVec 64).toNat + i - riscvInputBase = 8 + i := by
    change 65544 + i - 65536 = 8 + i
    omega
  rw [offset]
  have div : (8 + i) / 8 = 1 := by omega
  have mod : (8 + i) % 8 = i := by omega
  simp [riscvInputByte, riscvInputWords, List.finRange_succ, div, mod]

theorem output_word (state : State) :
    readBuffer state 0x20000 8 = state.getMem 0x20000 := by
  unfold readBuffer
  exact from_bytes (state.getMem 0x20000)

theorem sole_column_short (basis : Basis 1) (nonsingular : basis.det ≠ 0) :
    ShortVector basis (fun _ => basis 0 0) := by
  refine ⟨?_, ⟨fun _ => 1, ?_⟩, ?_⟩
  · intro zero
    have atZero := congrFun zero 0
    exact nonsingular (by simpa using atZero)
  · intro i
    fin_cases i
    simp
  · simp [LengthBound, squaredNorm]

theorem decode_entry (basis : Basis 1) (fits : EntriesFit riscvEntryBits basis) :
    (BitVec.ofInt 64 (basis 0 0)).toInt = basis 0 0 := by
  have bounded := fits 0 0
  apply BitVec.toInt_ofInt_eq_self (by decide) <;>
    norm_num [riscvEntryBits] at * <;> omega

theorem decoded_output (basis : Basis 1) (fits : EntriesFit riscvEntryBits basis) :
    riscvOutput (n := 1) (copyOneEnd (riscvInitial copyImage basis)) =
      fun _ => basis 0 0 := by
  have copied := copyOneEnd_output (riscvInitial copyImage basis)
  change (copyOneEnd (riscvInitial copyImage basis)).getMem 0x20000 =
    (riscvInitial copyImage basis).getMem 0x10008 at copied
  funext i
  fin_cases i
  change (readBuffer _ 0x20000 8).toInt = _
  rw [output_word, copied, input_word, decode_entry basis fits]

theorem copy_runs (basis : Basis 1) (extra : Nat) :
    execute copyImage (5 + extra) (riscvInitial copyImage basis) =
      { exit := .success, state := copyOneEnd (riscvInitial copyImage basis),
        cycles := 5 } := by
  apply execute_copy_one copyImage (riscvInitial copyImage basis) [] rfl rfl
  · change accessValid (0x10008 : BitVec 64) 8 = true
    decide
  · change accessValid (0x20000 : BitVec 64) 8 = true
    decide

/-- Every admissible one-dimensional basis is solved in exactly five modeled
cycles. The general challenge still requires every dimension through eight. -/
theorem solves_dimension_one (basis : Basis 1) (input : RiscvInput basis) :
    let result := execute copyImage 5 (riscvInitial copyImage basis)
    result.exit = .success ∧ ShortVector basis (riscvOutput result.state) ∧
      result.cycles = 5 := by
  have run := copy_runs basis 0
  dsimp at run ⊢
  rw [run]
  refine ⟨rfl, ?_, rfl⟩
  rw [decoded_output basis input.2.2.2]
  exact sole_column_short basis input.2.2.1

end HermiteSVP.RiscvCandidate.DimensionOne
