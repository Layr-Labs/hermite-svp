import InputLayout
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

namespace HermiteSVP

private theorem det_root_le_dimension_mul {p n : Nat} (hn : 0 < n) (B : Basis n)
    (hB : RiscvDimensionInput p B) : (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) ≤ n * 2 ^ riscvDimensionEntryBits p := by
  have hentry (i j : Fin n) : AbsoluteValue.abs (B i j) ≤ (2 : Int) ^ riscvDimensionEntryBits p := by
    change |B i j| ≤ _
    rw [← Int.natCast_natAbs]
    exact_mod_cast (hB.2 i j).le
  have hd := Matrix.det_le hentry
  simp only [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
  have hdR : (|B.det| : ℝ) ≤ (n.factorial : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p)^n := by exact_mod_cast hd
  have hpow : (|B.det| : ℝ) ≤ ((n : ℝ) * 2 ^ riscvDimensionEntryBits p)^n := by
    rw [mul_pow]
    have fact : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast n.factorial_le_pow
    exact hdR.trans (mul_le_mul_of_nonneg_right fact (by positivity))
  have hr := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
  simpa only [Real.pow_rpow_inv_natCast (show 0 ≤ (n : ℝ) * 2 ^ riscvDimensionEntryBits p by positivity) (show n ≠ 0 by omega)] using hr

private theorem coord_le_norm {n : Nat} (v : Vector n) (i : Fin n) :
    (|(v i : ℝ)|) ≤ Real.sqrt (squaredNorm v : ℝ) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact_mod_cast (Finset.single_le_sum (f := fun j : Fin n => v j ^ 2) (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))

/-- Any vector meeting the determinant-relative length bound on an eligible input fits in
all the signed coordinate slots specified by the output ABI. -/
theorem hermite_output_fits {p n a b : Nat} (hn : 0 < n) (hkp : n ≤ p) (hp : p ≤ 1024) (hb : 0 < b)
    {B : Basis n} (hB : RiscvDimensionInput p B) {v : Vector n} (hv : HermiteLengthBound a b B v)
    (i : Fin n) : (v i).natAbs < 2 ^ (64 * outputLimbs p a b - 1) := by
  let c := a ⌈/⌉ b
  have hceil : a ≤ c * b := mul_comm b c ▸ (gc_mul_ceilDiv hb).le_u_l a
  have hq : (a : ℝ)/(b : ℝ) ≤ (c : ℝ) := (div_le_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast hceil)
  have hdet := det_root_le_dimension_mul hn B hB
  have hcoord : |(v i : ℝ)| ≤ (c : ℝ) * (n : ℝ) * (2 : ℝ)^riscvDimensionEntryBits p := calc
    _ ≤ _ := (coord_le_norm v i).trans hv
    _ ≤ (c : ℝ) * ((n : ℝ) * (2 : ℝ)^riscvDimensionEntryBits p) :=
      mul_le_mul hq hdet (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm
  have hnat : (v i).natAbs ≤ c * n * 2^riscvDimensionEntryBits p := by
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs] using hcoord
  have hdim : n ≤ 2 ^ OUTPUT_DIMENSION_BITS := (hkp.trans hp).trans (by decide)
  have hc : c < 2 ^ (c.log2 + 1) := Nat.lt_log2_self
  let magnitude := riscvDimensionEntryBits p + OUTPUT_DIMENSION_BITS + (c.log2 + 1)
  have room : magnitude + SIGN_BIT_COUNT ≤ WORD_BITS * outputLimbs p a b :=
    (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _
  have hslots : magnitude ≤ 64 * outputLimbs p a b - 1 := by
    simp only [WORD_BITS, SIGN_BIT_COUNT] at room
    omega
  calc
    _ ≤ c * 2^OUTPUT_DIMENSION_BITS * 2^riscvDimensionEntryBits p := hnat.trans (by gcongr)
    _ < 2^(c.log2+1) * 2^OUTPUT_DIMENSION_BITS * 2^riscvDimensionEntryBits p := by gcongr
    _ = 2^magnitude := by simp only [magnitude, pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hslots

/-- Encoding a qualifying coordinate in its output slot recovers the exact integer. -/
theorem hermite_output_roundTrip {p n a b : Nat} (hn : 0 < n) (hkp : n ≤ p) (hp : p ≤ 1024) (hb : 0 < b)
    {B : Basis n} (hB : RiscvDimensionInput p B) {v : Vector n} (hv : HermiteLengthBound a b B v)
    (i : Fin n) : decodeSigned (outputLimbs p a b) (signedLimb (v i)) = v i := by
  have h := hermite_output_fits hn hkp hp hb hB hv i
  have hsign : |v i| < (2 : Int) ^ (64 * outputLimbs p a b - 1) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have positive : 0 < outputLimbs p a b := by
    by_contra! empty
    have room := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mp empty
    simp [SIGN_BIT_COUNT] at room
  exact decodeSigned_signedLimb positive (v i) (abs_lt.mp hsign).1.le (abs_lt.mp hsign).2

end HermiteSVP
