import InputLayout
import RiscvCandidate.ProgramInitialInput

namespace HermiteSVP.Starter

open Riscv RiscvZkvm.Rv64
open RiscvCandidate

/-- Assemble one word strictly inside the input buffer from its serialized bytes. -/
private theorem unpackInput {n : Nat} (hn : n ≤ 1024) (index : Nat) (hi : index < 1 + n * n)
    (wordAt : Nat → BitVec 64) (outside : Nat → BitVec 8) :
    let base := BitVec.ofNat 64 (riscvInputBase + 8 * index)
    let byteAt := fun a => if riscvInputBase ≤ a ∧ a < riscvInputBase + 8 * (1 + n * n) then
      (wordAt ((a - riscvInputBase) / 8)).extractLsb' (8 * ((a - riscvInputBase) % 8)) 8
      else outside a
    BitVec.ofNat 64 (∑ j ∈ Finset.range 8, (byteAt (base.toNat + j)).toNat * 2 ^ (8 * j)) =
      wordAt index := by
  have hsize := Nat.mul_le_mul hn hn
  have hbase : (BitVec.ofNat 64 (riscvInputBase + 8 * index)).toNat = riscvInputBase + 8 * index := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    unfold riscvInputBase
    omega
  apply Eq.trans ?_ (DimensionOne.from_bytes (wordAt index))
  apply congrArg (BitVec.ofNat 64)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hin : riscvInputBase ≤ riscvInputBase + 8 * index + j ∧
      riscvInputBase + 8 * index + j < riscvInputBase + 8 * (1 + n * n) := by omega
  have hoff : riscvInputBase + 8 * index + j - riscvInputBase = 8 * index + j := by omega
  have hdiv : (8 * index + j) / 8 = index := by omega
  have hmod : (8 * index + j) % 8 = j := by omega
  simp only [hbase, if_pos hin, hoff, hdiv, hmod]

/-- A doubleword load at the start of row `i` reads the signed first-column entry,
under either input layout used by the challenge. -/
theorem initial_firstColumn {n : Nat} (image : Image) (basis : Basis n) (hn : n ≤ 1024)
    (i : Fin n) : (riscvDimensionInitial image basis).getMem
      (BitVec.ofNat 64 (riscvInputBase + 8 * (1 + n * i.val))) =
        BitVec.ofInt 64 (basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) := by
  let j : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hi := ProgramInitialInput.entry_index i j
  have hindex : 1 + n * i.val < 1 + n * n := by simpa [j] using hi
  let outside := fun (a : Nat) => if dataBase image ≤ a then image.data[a - dataBase image]?.getD 0 else 0
  unfold riscvDimensionInitial
  split
  · exact (unpackInput hn _ hindex (fun k => (riscvInputWords basis)[k]?.getD 0) outside).trans
      (by
        have hword := ProgramInitialInput.input_words_entry basis i j
        simp only [j, Nat.add_zero] at hword
        rw [hword]
        rfl)
  · exact (unpackInput hn _ hindex (riscvIndexedInputWord basis) outside).trans
      (by simpa [j, Nat.add_comm 1] using riscvIndexedInputWord_entry basis i j)

/-- Registers supplied by the evaluator when the copy loop starts. -/
theorem initial_registers {n : Nat} (image : Image) (basis : Basis n) :
    let s := riscvDimensionInitial image basis
    s.pc = 0x1000 ∧ s.getReg .x10 = BitVec.ofNat 64 riscvInputBase ∧
      s.getReg .x11 = BitVec.ofNat 64 (riscvDimensionOutputBase n) ∧
      s.getReg .x12 = BitVec.ofNat 64 n := by
  unfold riscvDimensionInitial
  split
  · rename_i h
    simp only [riscvDimensionOutputBase, if_pos h]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- The judge's eight byte reads decode the doubleword stored at an aligned address. -/
theorem readBuffer_word (state : State) (address : Nat) (aligned : address % 8 = 0)
    (bound : address + 8 ≤ 2 ^ 64) :
    readBuffer state address 8 = state.getMem (BitVec.ofNat 64 address) := by
  unfold readBuffer
  apply Eq.trans ?_ (DimensionOne.from_bytes _)
  apply congrArg (BitVec.ofNat 64)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hbase : (BitVec.ofNat 64 address).toNat = address := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let pointer := BitVec.ofNat 64 (address + j)
  have hp : pointer.toNat = address + j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have offset : byteOffset pointer = j := by
    unfold byteOffset
    rw [BitVec.toNat_and, hp]
    change (address + j) &&& (2 ^ 3 - 1) = j
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have wordAddress : alignToDword pointer = BitVec.ofNat 64 address := by
    have high : (alignToDword pointer).toNat / 2 ^ 3 = address / 8 := by
      rw [alignToDword, BitVec.toNat_and, Nat.and_div_two_pow, hp]
      change (address + j) / 8 &&& (2 ^ 61 - 1) = address / 8
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    have low : (alignToDword pointer).toNat % 2 ^ 3 = 0 := by
      rw [alignToDword, BitVec.toNat_and, Nat.and_mod_two_pow]
      exact Nat.and_zero _
    apply BitVec.eq_of_toNat_eq
    omega
  change (state.getByte pointer).toNat * _ = _
  rw [MachineState.getByte, wordAddress, offset, extractByte, Nat.mul_comm j 8]
  rfl

end HermiteSVP.Starter
