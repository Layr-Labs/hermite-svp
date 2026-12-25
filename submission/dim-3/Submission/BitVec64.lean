import RiscvMachine
import Submission.Math3D

/-!
# Exact 64-Bit Signed BitVec Arithmetic Bridge (`BitVec 64` ↔ `Int`)

Pure standard-axiom proofs (`propext`, `Classical.choice`, `Quot.sound` only — zero `bv_decide`)
connecting RV64IM 64-bit register operations (`ADD`, `SUB`, `MUL`, `ADDI`, `SRLI`, `SRAI`,
`XOR`, `DIV`, `BEQ`, `BNE`, `BLT`, `BGE`) to exact `Int` operations under `Fits64`.
-/

namespace HermiteSVP.Dim3

open RiscvZkvm.Rv64

abbrev W64 (x : Int) : Word := BitVec.ofInt 64 x

def Fits64 (x : Int) : Prop := -(2 : Int) ^ 63 ≤ x ∧ x < (2 : Int) ^ 63

theorem toInt_W64 {x : Int} (h : Fits64 x) : (W64 x).toInt = x :=
  BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

theorem W64_add (a b : Int) : W64 a + W64 b = W64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

theorem W64_neg (a : Int) : -W64 a = W64 (-a) :=
  BitVec.ofInt_neg.symm

theorem W64_sub (a b : Int) : W64 a - W64 b = W64 (a - b) := by
  calc W64 a - W64 b = W64 a + (-W64 b) := BitVec.sub_eq_add_neg _ _
    _ = W64 a + W64 (-b) := by rw [W64_neg]
    _ = W64 (a + -b) := W64_add a (-b)
    _ = W64 (a - b) := by rw [← sub_eq_add_neg]

theorem W64_mul (a b : Int) : W64 a * W64 b = W64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

theorem W64_zero : W64 0 = 0#64 := rfl

theorem W64_eq_iff {a b : Int} (ha : Fits64 a) (hb : Fits64 b) :
    (W64 a == W64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toInt heq
    rw [toInt_W64 ha, toInt_W64 hb] at this
    exact h this

theorem W64_ne_iff {a b : Int} (ha : Fits64 a) (hb : Fits64 b) :
    (W64 a != W64 b) = decide (a ≠ b) := by
  simp only [bne, W64_eq_iff ha hb]
  by_cases h : a = b <;> simp [h]

theorem W64_slt_iff {a b : Int} (ha : Fits64 a) (hb : Fits64 b) :
    BitVec.slt (W64 a) (W64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide, toInt_W64 ha, toInt_W64 hb]

theorem W64_dot3 (u v : Vec3) :
    W64 u.1 * W64 v.1 + W64 u.2.1 * W64 v.2.1 + W64 u.2.2 * W64 v.2.2 = W64 (dot3 u v) := by
  simp only [W64_mul, W64_add, dot3]

theorem W64_signExtend12_neg1 : signExtend12 (-1) = W64 (-1) := by decide
theorem W64_signExtend12_zero : signExtend12 0 = W64 0 := by decide
theorem W64_signExtend12_one : signExtend12 1 = W64 1 := by decide
theorem W64_signExtend12_two : signExtend12 2 = W64 2 := by decide

theorem W64_srli_1 {x : Int} (hx0 : 0 ≤ x) (hx : x < 2 ^ 63) :
    W64 x >>> (1 : BitVec 6).toNat = W64 (x / 2) := by
  have h1 : (1 : BitVec 6).toNat = 1 := rfl
  rw [h1]
  have hnat : W64 x = BitVec.ofNat 64 x.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [W64, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hxmod : x % (2 ^ 64 : Nat) = x := Int.emod_eq_of_lt hx0 (by omega)
    rw [hxmod]; omega
  have hnat2 : W64 (x / 2) = BitVec.ofNat 64 (x.toNat / 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [W64, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hd0 : 0 ≤ x / 2 := by omega
    have hdmod : (x / 2) % (2 ^ 64 : Nat) = x / 2 := Int.emod_eq_of_lt hd0 (by omega)
    rw [hdmod]; omega
  rw [hnat, hnat2]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight]
  omega

theorem W64_srai_63 {x : Int} (hx : Fits64 x) :
    BitVec.sshiftRight (W64 x) (63 : BitVec 6).toNat =
      if 0 ≤ x then 0#64 else BitVec.allOnes 64 := by
  have h63 : (63 : BitVec 6).toNat = 63 := rfl
  rw [h63]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_W64 hx]
  split_ifs with h
  · have : x / (2 : Int) ^ 63 = 0 := Int.ediv_eq_zero_of_lt h hx.2
    simpa [Int.shiftRight_eq_div_pow] using this
  · have hlt : x < 0 := not_le.mp h
    have : x / (2 : Int) ^ 63 = -1 := by
      have hlo := hx.1
      omega
    simpa [Int.shiftRight_eq_div_pow] using this

theorem W64_xor_zero (w : Word) : w ^^^ 0#64 = w := by simp

theorem W64_xor_allOnes_sub_allOnes (x : Int) :
    (W64 x ^^^ BitVec.allOnes 64) - BitVec.allOnes 64 = W64 (-x) := by
  rw [← W64_neg]
  have h1 : W64 x ^^^ BitVec.allOnes 64 = ~~~(W64 x) := BitVec.xor_allOnes
  have h2 : BitVec.allOnes 64 = -1#64 := by decide
  have h3 : ~~~(W64 x) + 1#64 = -(W64 x) := (BitVec.neg_eq_not_add (W64 x)).symm
  rw [h1, h2]
  calc ~~~W64 x - -1#64 = ~~~W64 x + (-(-1#64)) := BitVec.sub_eq_add_neg _ _
    _ = ~~~W64 x + 1#64 := by rw [show -(-1#64) = 1#64 by decide]
    _ = -W64 x := h3

theorem tdiv_bounds {num den : Int}
    (hnum : -(2 : Int) ^ 62 ≤ num ∧ num < 2 ^ 62)
    (hden : 0 < den ∧ den < 2 ^ 62) :
    -(2 : Int) ^ 62 ≤ num.tdiv den ∧ num.tdiv den < 2 ^ 62 := by
  by_cases h0 : 0 ≤ num
  · rw [Int.tdiv_eq_ediv_of_nonneg h0]
    have h1 : 0 ≤ num / den := Int.ediv_nonneg h0 hden.1.le
    have h2 : num / den ≤ num := Int.ediv_le_self den h0
    omega
  · have hlt : num < 0 := not_le.mp h0
    have hneg : num.tdiv den = -((-num) / den) := by
      have h1 : (-num).tdiv den = (-num) / den := Int.tdiv_eq_ediv_of_nonneg (by omega)
      have h2 : (-num).tdiv den = -(num.tdiv den) := Int.neg_tdiv num den
      omega
    rw [hneg]
    have h1 : 0 ≤ (-num) / den := Int.ediv_nonneg (by omega) hden.1.le
    have h2 : (-num) / den ≤ -num := Int.ediv_le_self den (by omega)
    omega

theorem W64_rv64_div {num den : Int}
    (hnum : -(2 : Int) ^ 62 ≤ num ∧ num < 2 ^ 62)
    (hden : 0 < den ∧ den < 2 ^ 62) :
    rv64_div (W64 num) (W64 den) = W64 (num.tdiv den) := by
  unfold rv64_div
  have hne : (W64 den == 0#64) = false := by
    rw [← W64_zero, W64_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
    simp [show den ≠ 0 by omega]
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toInt_eq
  have hnumF : Fits64 num := ⟨by omega, by omega⟩
  have hdenF : Fits64 den := ⟨by omega, by omega⟩
  have hqb := tdiv_bounds hnum hden
  have hqF : Fits64 (num.tdiv den) := ⟨by omega, by omega⟩
  rw [BitVec.toInt_sdiv, toInt_W64 hnumF, toInt_W64 hdenF, toInt_W64 hqF]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- Exact 7-instruction branchless `round_tz` theorem in `BitVec 64`! -/
theorem W64_roundTZ {g den : Int}
    (hg : -(2 : Int) ^ 60 ≤ g ∧ g < 2 ^ 60)
    (hden : 0 < den ∧ den < 2 ^ 60) :
    let h := (W64 den + signExtend12 (-1)) >>> (1 : BitVec 6).toNat
    let mask := BitVec.sshiftRight (W64 g) (63 : BitVec 6).toNat
    let sh := (h ^^^ mask) - mask
    let num := W64 g + sh
    rv64_div num (W64 den) = W64 (roundTZ g den) := by
  dsimp only
  rw [W64_signExtend12_neg1, W64_add]
  rw [W64_srli_1 (by omega) (by omega)]
  rw [W64_srai_63 ⟨by omega, by omega⟩]
  unfold roundTZ
  have heq_sub : den + -1 = den - 1 := by ring
  rw [heq_sub]
  split_ifs with h
  · rw [W64_xor_zero, BitVec.sub_zero, W64_add]
    exact W64_rv64_div ⟨by omega, by omega⟩ ⟨hden.1, by omega⟩
  · rw [W64_xor_allOnes_sub_allOnes, W64_add, show g + -((den - 1) / 2) = g - (den - 1) / 2 by ring]
    exact W64_rv64_div ⟨by omega, by omega⟩ ⟨hden.1, by omega⟩

end HermiteSVP.Dim3
