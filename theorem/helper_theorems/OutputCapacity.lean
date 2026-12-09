import InputLayout
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

namespace HermiteSVP

private theorem radius_le_dimension {n : Nat} (hn : 2 ≤ n) : gaussianRadius n ≤ n := by
  have hn₂ : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hG : Real.Gamma ((n : ℝ) / 2 + 1) ≤ (n : ℝ) ^ n := calc
    _ ≤ Real.Gamma ((n : ℝ) + 1) := Real.Gamma_strictMonoOn_Ici.monotoneOn
        (show (2 : ℝ) ≤ (n : ℝ) / 2 + 1 by linarith)
        (show (2 : ℝ) ≤ (n : ℝ) + 1 by linarith) (by linarith)
    _ = _ := Real.Gamma_nat_eq_factorial n
    (n.factorial : ℝ) ≤ _ := by exact_mod_cast n.factorial_le_pow
  have hroot := Real.rpow_le_rpow (Real.Gamma_pos_of_pos (by positivity)).le hG
      (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hroot
  have hπ : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  exact (div_le_self (Real.rpow_nonneg (Real.Gamma_pos_of_pos (by positivity)).le _) hπ).trans hroot

private theorem det_root_le_dimension_mul {n : Nat} (hn : 2 ≤ n) (B : Basis n)
    (hB : RiscvDimensionInput B) : (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) ≤ n * 2 ^ riscvDimensionEntryBits n := by
  have hentry (i j : Fin n) : AbsoluteValue.abs (B i j) ≤ (2 : Int) ^ riscvDimensionEntryBits n := by
    change |B i j| ≤ _
    rw [← Int.natCast_natAbs]
    exact_mod_cast (hB.2 i j).le
  have hd := Matrix.det_le hentry
  simp only [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
  have hdR : (|B.det| : ℝ) ≤ (n.factorial : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits n)^n := by exact_mod_cast hd
  have hpow : (|B.det| : ℝ) ≤ ((n : ℝ) * 2 ^ riscvDimensionEntryBits n)^n := by
    rw [mul_pow]
    have fact : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast n.factorial_le_pow
    exact hdR.trans (mul_le_mul_of_nonneg_right fact (by positivity))
  have hr := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
  simpa only [Real.pow_rpow_inv_natCast (show 0 ≤ (n : ℝ) * 2 ^ riscvDimensionEntryBits n by positivity) (show n ≠ 0 by omega)] using hr

private theorem coord_le_norm {n : Nat} (v : Vector n) (i : Fin n) :
    (|(v i : ℝ)|) ≤ Real.sqrt (squaredNorm v : ℝ) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact_mod_cast (Finset.single_le_sum (f := fun j : Fin n => v j ^ 2) (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))

/-- Any vector meeting the Gaussian radius bound on an eligible input fits in
all the signed coordinate slots specified by the output ABI. -/
theorem gaussian_output_fits {n a b : Nat} (hn : SupportedDimension n) (ha : 0 < a) (hb : 0 < b)
    {B : Basis n} (hB : RiscvDimensionInput B) {v : Vector n} (hv : GaussianLengthBound a b B v)
    (i : Fin n) : (v i).natAbs < 2 ^ (64 * outputLimbs n a b - 1) := by
  let c := a ⌈/⌉ b
  have hceil : a ≤ c * b := mul_comm b c ▸ (gc_mul_ceilDiv hb).le_u_l a
  have hq : (a : ℝ)/(b : ℝ) ≤ (c : ℝ) := (div_le_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast hceil)
  have hrad := radius_le_dimension hn.1
  have scaledRadius : (a : ℝ) / b * gaussianRadius n ≤ c * (n : ℝ) := calc
    _ ≤ (a : ℝ) / b * n := mul_le_mul_of_nonneg_left hrad
      (div_nonneg (Nat.cast_pos.mpr ha).le (Nat.cast_pos.mpr hb).le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hq n.cast_nonneg
  have hdet := det_root_le_dimension_mul hn.1 B hB
  have hcoord : |(v i : ℝ)| ≤ (c : ℝ) * (n:ℝ)^2 * (2:ℝ)^riscvDimensionEntryBits n := calc
    _ ≤ _ := (coord_le_norm v i).trans hv
    _ ≤ ((c : ℝ) * (n : ℝ)) * ((n : ℝ) * (2:ℝ) ^ riscvDimensionEntryBits n) := by
      exact mul_le_mul scaledRadius hdet (by positivity) (by positivity)
    _ = _ := by ring
  have hnat : (v i).natAbs ≤ c * n^2 * 2^riscvDimensionEntryBits n := by
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs] using hcoord
  have hdim : n ^ 2 ≤ 2 ^ OUTPUT_DIMENSION_BITS := (Nat.pow_le_pow_left hn.2 2).trans (by decide)
  have hc : c < 2 ^ (c.log2 + 1) := Nat.lt_log2_self
  let magnitude := riscvDimensionEntryBits n + OUTPUT_DIMENSION_BITS + (c.log2 + 1)
  have room : magnitude + SIGN_BIT_COUNT ≤ WORD_BITS * outputLimbs n a b :=
    (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _
  have hslots : magnitude ≤ 64 * outputLimbs n a b - 1 := by
    simp only [WORD_BITS, SIGN_BIT_COUNT] at room
    omega
  calc
    _ ≤ c * 2^OUTPUT_DIMENSION_BITS * 2^riscvDimensionEntryBits n := hnat.trans (by gcongr)
    _ < 2^(c.log2+1) * 2^OUTPUT_DIMENSION_BITS * 2^riscvDimensionEntryBits n := by gcongr
    _ = 2^magnitude := by simp only [magnitude, pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hslots

/-- Encoding a qualifying coordinate in its output slot recovers the exact integer. -/
theorem gaussian_output_roundTrip {n a b : Nat} (hn : SupportedDimension n) (ha : 0 < a) (hb : 0 < b)
    {B : Basis n} (hB : RiscvDimensionInput B) {v : Vector n} (hv : GaussianLengthBound a b B v)
    (i : Fin n) : decodeSigned (outputLimbs n a b) (signedLimb (v i)) = v i := by
  have h := gaussian_output_fits hn ha hb hB hv i
  have hsign : |v i| < (2 : Int) ^ (64 * outputLimbs n a b - 1) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have positive : 0 < outputLimbs n a b := by
    by_contra! empty
    have room := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mp empty
    simp [SIGN_BIT_COUNT] at room
  exact decodeSigned_signedLimb positive (v i) (abs_lt.mp hsign).1.le (abs_lt.mp hsign).2

end HermiteSVP
