import Challenge

/-! Row-major input encoding and validity of the dimension-dependent buffers. -/

namespace HermiteSVP

/-- The one-based row-major payload holds exactly the signed encoding of each entry. -/
theorem riscvIndexedInputWord_entry {n : Nat} (basis : Basis n) (i j : Fin n) :
    riscvIndexedInputWord basis (n * i.val + j.val + 1) = BitVec.ofInt 64 (basis i j) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  simp [riscvIndexedInputWord, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt,
    Nat.mod_eq_of_lt j.isLt, i.isLt, j.isLt]

/-- Every image that fits in the program-size budget leaves room for aligned,
disjoint input and output buffers at every supported dimension. -/
theorem riscvDimensionBuffers_valid {n : Nat} (hn : n ≤ 1024) {image : Riscv.Image}
    (hsize : image.byteSize < Riscv.MAX_PROGRAM_BYTES) : image.Valid (riscvDimensionBuffers n) := by
  have hsq := Nat.mul_le_mul hn hn
  have hdata : 0x1000000 + 8 * 1024 ≤ Riscv.dataBase image := by
    unfold Riscv.Image.byteSize Riscv.MAX_PROGRAM_BYTES at hsize
    unfold Riscv.dataBase Riscv.MEMORY_BYTES
    omega
  have hsep : riscvInputBase + 8 * (1 + n * n) ≤ riscvDimensionOutputBase n := by
    by_cases hsmall : n ≤ riscvMaxDimension
    · have hs := Nat.mul_le_mul hsmall hsmall
      simp only [riscvDimensionOutputBase, if_pos hsmall, riscvInputBase, riscvOutputBase]
      unfold riscvMaxDimension at hs
      omega
    · simp [riscvDimensionOutputBase, hsmall, riscvInputBase]
      omega
  have hout : riscvDimensionOutputBase n ≤ 0x1000000 := by
    unfold riscvDimensionOutputBase
    split <;> decide
  refine ⟨hsize, ?_, ?_⟩
  · intro buffer hbuf
    simp [riscvDimensionBuffers] at hbuf
    rcases hbuf with rfl | rfl
    · refine ⟨by change riscvInputBase % 8 = 0; decide, ?_⟩
      change riscvInputBase + 8 * (1 + n * n) ≤ _
      omega
    · refine ⟨?_, ?_⟩
      · change riscvDimensionOutputBase n % 8 = 0
        unfold riscvDimensionOutputBase
        split <;> decide
      · change riscvDimensionOutputBase n + 8 * n ≤ _
        omega
  · simp [riscvDimensionBuffers, Riscv.DisjointBuffers, hsep]

end HermiteSVP
