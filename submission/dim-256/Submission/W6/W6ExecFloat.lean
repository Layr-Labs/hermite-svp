import Submission.W6.W6AluFast

/-!
# Wave-6 High-Precision Floating-Point & 192-bit Division Subroutines (`W6ExecFloat`)

Certifies all 5 functions of `blkFloatMath` (`3859..4017`, 159 instructions):
1. `w6_extract_top192_at` (`3859`): extracts top 192 bits of any `Digit32Cell.Valid` integer cell
   with exact canonical zero detection and `< 2^{-160}` relative truncation error!
2. `w6_div192_to_128_at` (`3911`): 128-step restoring division computing `u128(q_hi, q_lo) =
   floor(2^{128} * (num / 2) / den)` with `< 2^{-125}` relative error!
3. `w6_f64_mul_at` (`3952`): normalized 64-bit float multiplication with relative error `< 2^{-62}`!
4. `w6_f64_pow_at` (`3960`): binary exponentiation `(m * 2^e)^r` (`1 ≤ r ≤ 180`) with exact upper bound
   `≤ v^r` and lower bound `≥ (1 - 2^{-54}) * v^r`!
5. `w6_f64_rth_root_at` (`3989`): 50-bit binary search for `(target_m * 2^{target_e})^{1/r}` with
   relative error in `(-2^{-49}, +2^{-53}]`!

All 5 functions are 100% read-only (`t.mem = s.mem`) and preserve `x28, x29, x30`.
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecFloat

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64 CellControl64 ControlLoop64 StraightExecution
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase HermiteSVP.W6.AluFast

/-! ## Section 0: Explicit Short Instruction Slices of `blkFloatMath` (O(1) Kernel Simplification) -/

private abbrev sf_3_5 : List Instr := [.ADDI .x10 .x0 (BitVec.ofNat 12 0), .ADDI .x11 .x0 (BitVec.ofNat 12 0), .ADDI .x12 .x0 (BitVec.ofNat 12 0), .ADDI .x13 .x0 (BitVec.ofNat 12 0), .ADDI .x14 .x0 (BitVec.ofNat 12 0)]
private theorem sf_3_5_eq : (blkFloatMath.drop 3).take 5 = sf_3_5 := rfl
private abbrev sf_9_3 : List Instr := [.ADDI .x2 .x15 (BitVec.ofNat 12 4095), .SLLI .x3 .x2 (BitVec.ofNat 6 3), .ADD .x3 .x10 .x3]
private theorem sf_9_3_eq : (blkFloatMath.drop 9).take 3 = sf_9_3 := rfl
private abbrev sf_14_3 : List Instr := [.SLLI .x16 .x16 (BitVec.ofNat 6 32), .ADDI .x11 .x0 (BitVec.ofNat 12 0), .ADDI .x12 .x0 (BitVec.ofNat 12 0)]
private theorem sf_14_3_eq : (blkFloatMath.drop 14).take 3 = sf_14_3 := rfl
private abbrev sf_19_2 : List Instr := [.OR .x16 .x16 .x4, .ADDI .x2 .x2 (BitVec.ofNat 12 4095)]
private theorem sf_19_2_eq : (blkFloatMath.drop 19).take 2 = sf_19_2 := rfl
private abbrev sf_23_2 : List Instr := [.SLLI .x11 .x4 (BitVec.ofNat 6 32), .ADDI .x2 .x2 (BitVec.ofNat 12 4095)]
private theorem sf_23_2_eq : (blkFloatMath.drop 23).take 2 = sf_23_2 := rfl
private abbrev sf_27_2 : List Instr := [.OR .x11 .x11 .x4, .ADDI .x2 .x2 (BitVec.ofNat 12 4095)]
private theorem sf_27_2_eq : (blkFloatMath.drop 27).take 2 = sf_27_2 := rfl
private abbrev sf_31_2 : List Instr := [.SLLI .x12 .x4 (BitVec.ofNat 6 32), .ADDI .x2 .x2 (BitVec.ofNat 12 4095)]
private theorem sf_31_2_eq : (blkFloatMath.drop 31).take 2 = sf_31_2 := rfl
private abbrev sf_38_8 : List Instr := [.SLLI .x16 .x16 (BitVec.ofNat 6 1), .SRLI .x6 .x11 (BitVec.ofNat 6 63), .OR .x16 .x16 .x6, .SLLI .x11 .x11 (BitVec.ofNat 6 1), .SRLI .x6 .x12 (BitVec.ofNat 6 63), .OR .x11 .x11 .x6, .SLLI .x12 .x12 (BitVec.ofNat 6 1), .ADDI .x5 .x5 (BitVec.ofNat 12 1)]
private theorem sf_38_8_eq : (blkFloatMath.drop 38).take 8 = sf_38_8 := rfl
private abbrev sf_47_4 : List Instr := [.ADDI .x10 .x16 (BitVec.ofNat 12 0), .SLLI .x13 .x15 (BitVec.ofNat 6 5), .ADDI .x13 .x13 (BitVec.ofNat 12 3904), .SUB .x13 .x13 .x5]
private theorem sf_47_4_eq : (blkFloatMath.drop 47).take 4 = sf_47_4 := rfl
private abbrev sf_52_10 : List Instr := [.SRLI .x4 .x12 (BitVec.ofNat 6 1), .SLLI .x5 .x11 (BitVec.ofNat 6 63), .OR .x4 .x4 .x5, .SRLI .x3 .x11 (BitVec.ofNat 6 1), .SLLI .x5 .x10 (BitVec.ofNat 6 63), .OR .x3 .x3 .x5, .SRLI .x2 .x10 (BitVec.ofNat 6 1), .ADDI .x10 .x0 (BitVec.ofNat 12 0), .ADDI .x11 .x0 (BitVec.ofNat 12 0), .ADDI .x16 .x0 (BitVec.ofNat 12 128)]
private theorem sf_52_10_eq : (blkFloatMath.drop 52).take 10 = sf_52_10 := rfl
private abbrev sf_62_12 : List Instr := [.SRLI .x17 .x2 (BitVec.ofNat 6 63), .SLLI .x2 .x2 (BitVec.ofNat 6 1), .SRLI .x5 .x3 (BitVec.ofNat 6 63), .OR .x2 .x2 .x5, .SLLI .x3 .x3 (BitVec.ofNat 6 1), .SRLI .x5 .x4 (BitVec.ofNat 6 63), .OR .x3 .x3 .x5, .SLLI .x4 .x4 (BitVec.ofNat 6 1), .SLLI .x10 .x10 (BitVec.ofNat 6 1), .SRLI .x5 .x11 (BitVec.ofNat 6 63), .OR .x10 .x10 .x5, .SLLI .x11 .x11 (BitVec.ofNat 6 1)]
private theorem sf_62_12_eq : (blkFloatMath.drop 62).take 12 = sf_62_12 := rfl
private abbrev sf_80_10 : List Instr := [.SLTU .x5 .x4 .x15, .SUB .x4 .x4 .x15, .SLTU .x6 .x3 .x14, .SUB .x7 .x3 .x14, .SLTU .x8 .x7 .x5, .SUB .x3 .x7 .x5, .ADD .x6 .x6 .x8, .SUB .x2 .x2 .x13, .SUB .x2 .x2 .x6, .ORI .x11 .x11 (BitVec.ofNat 12 1)]
private theorem sf_80_10_eq : (blkFloatMath.drop 80).take 10 = sf_80_10 := rfl
private abbrev sf_93_3 : List Instr := [.MULHU .x2 .x10 .x12, .ADD .x11 .x11 .x13, .ADDI .x11 .x11 (BitVec.ofNat 12 64)]
private theorem sf_93_3_eq : (blkFloatMath.drop 93).take 3 = sf_93_3 := rfl
private abbrev sf_97_3 : List Instr := [.SLLI .x2 .x2 (BitVec.ofNat 6 1), .ADDI .x11 .x11 (BitVec.ofNat 12 4095), .ADDI .x10 .x2 (BitVec.ofNat 12 0)]
private theorem sf_97_3_eq : (blkFloatMath.drop 97).take 3 = sf_97_3 := rfl
private abbrev sf_101_6 : List Instr := [.ADDI .x18 .x10 (BitVec.ofNat 12 0), .ADDI .x19 .x11 (BitVec.ofNat 12 0), .ADDI .x20 .x12 (BitVec.ofNat 12 0), .ADDI .x21 .x0 (BitVec.ofNat 12 1), .SLLI .x21 .x21 (BitVec.ofNat 6 63), .ADDI .x22 .x0 (BitVec.ofNat 12 4033)]
private theorem sf_101_6_eq : (blkFloatMath.drop 101).take 6 = sf_101_6 := rfl
private abbrev sf_110_3 : List Instr := [.MULHU .x3 .x21 .x18, .ADD .x22 .x22 .x19, .ADDI .x22 .x22 (BitVec.ofNat 12 64)]
private theorem sf_110_3_eq : (blkFloatMath.drop 110).take 3 = sf_110_3 := rfl
private abbrev sf_114_3 : List Instr := [.SLLI .x3 .x3 (BitVec.ofNat 6 1), .ADDI .x22 .x22 (BitVec.ofNat 12 4095), .ADDI .x21 .x3 (BitVec.ofNat 12 0)]
private theorem sf_114_3_eq : (blkFloatMath.drop 114).take 3 = sf_114_3 := rfl
private abbrev sf_119_3 : List Instr := [.MULHU .x3 .x18 .x18, .ADD .x19 .x19 .x19, .ADDI .x19 .x19 (BitVec.ofNat 12 64)]
private theorem sf_119_3_eq : (blkFloatMath.drop 119).take 3 = sf_119_3 := rfl
private abbrev sf_123_3 : List Instr := [.SLLI .x3 .x3 (BitVec.ofNat 6 1), .ADDI .x19 .x19 (BitVec.ofNat 12 4095), .ADDI .x18 .x3 (BitVec.ofNat 12 0)]
private theorem sf_123_3_eq : (blkFloatMath.drop 123).take 3 = sf_123_3 := rfl
private abbrev sf_127_2 : List Instr := [.ADDI .x10 .x21 (BitVec.ofNat 12 0), .ADDI .x11 .x22 (BitVec.ofNat 12 0)]
private theorem sf_127_2_eq : (blkFloatMath.drop 127).take 2 = sf_127_2 := rfl
private abbrev sf_130_7 : List Instr := [.ADDI .x23 .x1 (BitVec.ofNat 12 0), .ADDI .x24 .x10 (BitVec.ofNat 12 0), .ADDI .x25 .x11 (BitVec.ofNat 12 0), .ADDI .x26 .x12 (BitVec.ofNat 12 0), .ADDI .x2 .x25 (BitVec.ofNat 12 63), .DIV .x3 .x2 .x26, .REM .x4 .x2 .x26]
private theorem sf_130_7_eq : (blkFloatMath.drop 130).take 7 = sf_130_7 := rfl
private abbrev sf_139_6 : List Instr := [.ADDI .x15 .x3 (BitVec.ofNat 12 4033), .ADDI .x14 .x0 (BitVec.ofNat 12 1), .SLLI .x14 .x14 (BitVec.ofNat 6 63), .ADDI .x16 .x0 (BitVec.ofNat 12 1), .SLLI .x16 .x16 (BitVec.ofNat 6 62), .ADDI .x17 .x0 (BitVec.ofNat 12 50)]
private theorem sf_139_6_eq : (blkFloatMath.drop 139).take 6 = sf_139_6 := rfl
private abbrev sf_145_3 : List Instr := [.OR .x10 .x14 .x16, .ADDI .x11 .x15 (BitVec.ofNat 12 0), .ADDI .x12 .x26 (BitVec.ofNat 12 0)]
private theorem sf_145_3_eq : (blkFloatMath.drop 145).take 3 = sf_145_3 := rfl
private abbrev sf_153_2 : List Instr := [.SRLI .x16 .x16 (BitVec.ofNat 6 1), .ADDI .x17 .x17 (BitVec.ofNat 12 4095)]
private theorem sf_153_2_eq : (blkFloatMath.drop 153).take 2 = sf_153_2 := rfl
private abbrev sf_156_2 : List Instr := [.ADDI .x10 .x14 (BitVec.ofNat 12 0), .ADDI .x11 .x15 (BitVec.ofNat 12 0)]
private theorem sf_156_2_eq : (blkFloatMath.drop 156).take 2 = sf_156_2 := rfl

/-! ## Section 1: Pure `f64` Arithmetic Helpers -/

private theorem u192_lt (w2 w1 w0 : Word) : u192 w2 w1 w0 < 2 ^ 192 := by
  unfold u192
  have h2 : w2.toNat + 1 ≤ 2 ^ 64 := w2.isLt
  have h1 : w1.toNat + 1 ≤ 2 ^ 64 := w1.isLt
  have h0 : w0.toNat < 2 ^ 64 := w0.isLt
  have hlo : w1.toNat * 2 ^ 64 + w0.toNat < 2 ^ 128 := by
    calc w1.toNat * 2 ^ 64 + w0.toNat
        < w1.toNat * 2 ^ 64 + 2 ^ 64 := Nat.add_lt_add_left h0 _
      _ = (w1.toNat + 1) * 2 ^ 64 := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ h1
      _ = 2 ^ 128 := by rw [← Nat.pow_add]
  calc w2.toNat * 2 ^ 128 + w1.toNat * 2 ^ 64 + w0.toNat
      = w2.toNat * 2 ^ 128 + (w1.toNat * 2 ^ 64 + w0.toNat) := by rw [Nat.add_assoc]
    _ < w2.toNat * 2 ^ 128 + 2 ^ 128 := Nat.add_lt_add_left hlo _
    _ = (w2.toNat + 1) * 2 ^ 128 := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ h2
    _ = 2 ^ 192 := by rw [← Nat.pow_add]

private theorem f64Val_pos {m e : Word} (hm : 2 ^ 63 ≤ m.toNat) : 0 < f64Val m e := by
  unfold f64Val
  exact mul_pos (Nat.cast_pos.mpr (by omega)) (zpow_pos (by norm_num : (0 : ℝ) < 2) _)

/-- Exact normalized `f64` single multiplication step (`MULHU` + optional 1-bit left normalize). -/
private theorem f64_mul_step_bounds (m1 e1 m2 e2 : Word)
    (hm1 : 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ^ 63 ≤ m2.toNat)
    (he1 : |e1.toInt| ≤ 2 ^ 50) (he2 : |e2.toInt| ≤ 2 ^ 50) :
    let p := rv64_mulhu m1 m2
    let e0 := (e1 + e2) + signExtend12 (BitVec.ofNat 12 64)
    let m' := if BitVec.slt p 0#64 then p else p <<< 1
    let e' := if BitVec.slt p 0#64 then e0 else e0 + signExtend12 (BitVec.ofNat 12 4095)
    2 ^ 63 ≤ m'.toNat ∧
    e'.toInt ∈ Set.Icc (e1.toInt + e2.toInt + 63) (e1.toInt + e2.toInt + 64) ∧
    (1 - (2 : ℝ) ^ (-62 : Int)) * (f64Val m1 e1 * f64Val m2 e2) ≤ f64Val m' e' ∧
    f64Val m' e' ≤ f64Val m1 e1 * f64Val m2 e2 := by
  intro p e0 m' e'
  have hp_nat : p.toNat = (m1.toNat * m2.toNat) / 2 ^ 64 := rv64_mulhu_toNat m1 m2
  have hm1_lt := m1.isLt; have hm2_lt := m2.isLt
  have hp_lo : 2 ^ 62 ≤ p.toNat := by
    rw [hp_nat]; exact (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 64)).mpr (by nlinarith)
  have hp_hi : p.toNat < 2 ^ 64 := p.isLt
  have h64_int : (signExtend12 (BitVec.ofNat 12 64)).toInt = 64 := by decide
  have hm1_int : (signExtend12 (BitVec.ofNat 12 4095)).toInt = -1 := by decide
  have he1_b := abs_le.mp he1; have he2_b := abs_le.mp he2
  have he12_int : (e1 + e2).toInt = e1.toInt + e2.toInt := by
    rw [BitVec.toInt_add, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  have he0_int : e0.toInt = e1.toInt + e2.toInt + 64 := by
    dsimp only [e0]; rw [BitVec.toInt_add, he12_int, h64_int, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  have hprod_div : (p.toNat : ℝ) * (2 : ℝ) ^ (64 : Int) ≤ (m1.toNat : ℝ) * (m2.toNat : ℝ) ∧
      (m1.toNat : ℝ) * (m2.toNat : ℝ) - (2 : ℝ) ^ (64 : Int) ≤ (p.toNat : ℝ) * (2 : ℝ) ^ (64 : Int) := by
    have hdm := Nat.div_add_mod (m1.toNat * m2.toNat) (2 ^ 64)
    have hml := Nat.mod_lt (m1.toNat * m2.toNat) (by decide : 0 < 2 ^ 64)
    rw [← hp_nat] at hdm
    have h1 : p.toNat * 2 ^ 64 ≤ m1.toNat * m2.toNat := by omega
    have h2 : m1.toNat * m2.toNat ≤ p.toNat * 2 ^ 64 + 2 ^ 64 := by omega
    constructor
    · exact_mod_cast h1
    · have h2r : (m1.toNat : ℝ) * (m2.toNat : ℝ) ≤ (p.toNat : ℝ) * (2 : ℝ) ^ (64 : Int) + (2 : ℝ) ^ (64 : Int) := by
        exact_mod_cast h2
      linarith
  have hrel : (1 - (2 : ℝ) ^ (-62 : Int)) * ((m1.toNat : ℝ) * (m2.toNat : ℝ)) ≤ (p.toNat : ℝ) * (2 : ℝ) ^ (64 : Int) := by
    have hge : (2 : ℝ) ^ (126 : Int) ≤ (m1.toNat : ℝ) * (m2.toNat : ℝ) := by
      have : 2 ^ 126 ≤ m1.toNat * m2.toNat := by nlinarith
      exact_mod_cast this
    have hmul : (2 : ℝ) ^ (64 : Int) ≤ (2 : ℝ) ^ (-62 : Int) * ((m1.toNat : ℝ) * (m2.toNat : ℝ)) := by
      have h1 : (2 : ℝ) ^ (64 : Int) = (2 : ℝ) ^ (-62 : Int) * (2 : ℝ) ^ (126 : Int) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_left hge (by positivity)
    linarith [hprod_div.2]
  have hval_eq : f64Val m' e' = (p.toNat : ℝ) * (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ (e1.toInt + e2.toInt) := by
    unfold f64Val
    by_cases hneg : BitVec.slt p 0#64 = true
    · simp only [m', e', hneg, ↓reduceIte, he0_int]
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    · have hlt : p.toNat < 2 ^ 63 := (word_slt_zero_false_iff p).mp (Bool.eq_false_iff.mpr hneg)
      have hm'_nat : (p <<< 1).toNat = 2 * p.toNat := by
        rw [word_shl1_toNat, Nat.mod_eq_of_lt (by omega)]
      have he'_int : (e0 + signExtend12 (BitVec.ofNat 12 4095)).toInt = e1.toInt + e2.toInt + 63 := by
        rw [BitVec.toInt_add, he0_int, hm1_int, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]; ring
      rw [show m' = p <<< 1 by simp only [m', if_neg hneg], show e' = e0 + signExtend12 (BitVec.ofNat 12 4095) by simp only [e', if_neg hneg],
        hm'_nat, he'_int]
      push_cast
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have h2 : (2 : ℝ) * (2 : ℝ) ^ (63 : Int) = (2 : ℝ) ^ (64 : Int) := by norm_num
      linarith [show (2 : ℝ) * (p.toNat : ℝ) * ((2 : ℝ) ^ (e1.toInt + e2.toInt) * (2 : ℝ) ^ (63 : Int)) =
        (p.toNat : ℝ) * ((2 : ℝ) * (2 : ℝ) ^ (63 : Int)) * (2 : ℝ) ^ (e1.toInt + e2.toInt) by ring,
        congrArg (fun x => (p.toNat : ℝ) * x * (2 : ℝ) ^ (e1.toInt + e2.toInt)) h2]
  have hprod_val : f64Val m1 e1 * f64Val m2 e2 = (m1.toNat : ℝ) * (m2.toNat : ℝ) * (2 : ℝ) ^ (e1.toInt + e2.toInt) := by
    unfold f64Val; rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hneg : BitVec.slt p 0#64 = true
    · simp only [m', hneg, ↓reduceIte]; exact (word_slt_zero_iff p).mp hneg
    · have hlt : p.toNat < 2 ^ 63 := (word_slt_zero_false_iff p).mp (Bool.eq_false_iff.mpr hneg)
      rw [show m' = p <<< 1 by simp only [m', if_neg hneg], word_shl1_toNat, Nat.mod_eq_of_lt (by omega : 2 * p.toNat < 2 ^ 64)]
      omega
  · by_cases hneg : BitVec.slt p 0#64 = true
    · simp only [e', hneg, ↓reduceIte, he0_int, Set.mem_Icc]; omega
    · have he'_int : (e0 + signExtend12 (BitVec.ofNat 12 4095)).toInt = e1.toInt + e2.toInt + 63 := by
        rw [BitVec.toInt_add, he0_int, hm1_int, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]; ring
      rw [show e' = e0 + signExtend12 (BitVec.ofNat 12 4095) by simp only [e', if_neg hneg], Set.mem_Icc, he'_int]; omega
  · rw [hval_eq, hprod_val, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrel (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  · rw [hval_eq, hprod_val]
    exact mul_le_mul_of_nonneg_right hprod_div.1 (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le

/-- Lexicographic order on normalized `(m, e)` pairs (`2^63 ≤ m < 2^64`) is IFF `f64Val` order! -/
theorem f64_cmp_iff (m1 e1 m2 e2 : Word) (hm1 : 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ^ 63 ≤ m2.toNat) :
    (e1.toInt < e2.toInt ∨ (e1.toInt = e2.toInt ∧ m1.toNat ≤ m2.toNat)) ↔
      f64Val m1 e1 ≤ f64Val m2 e2 := by
  have hm1_lt := m1.isLt; have hm2_lt := m2.isLt
  unfold f64Val
  constructor
  · rintro (hlt | ⟨heq, hle⟩)
    · have h2 : (2 : ℝ) ^ (e1.toInt + 1) ≤ (2 : ℝ) ^ e2.toInt :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have h1 : (m1.toNat : ℝ) * (2 : ℝ) ^ e1.toInt ≤ (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ e1.toInt :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm1_lt.le) (by positivity)
      have h3 : (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ e2.toInt ≤ (m2.toNat : ℝ) * (2 : ℝ) ^ e2.toInt :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) (by positivity)
      have hmid : (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ e1.toInt = (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ (e1.toInt + 1) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      have hstep : (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ (e1.toInt + 1) ≤ (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ e2.toInt :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · rw [heq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  · intro hle
    rcases lt_trichotomy e1.toInt e2.toInt with hlt | heq | hgt
    · exact Or.inl hlt
    · rw [heq] at hle
      have hpos : (0 : ℝ) < (2 : ℝ) ^ e2.toInt := zpow_pos (by norm_num) _
      have hm_le : (m1.toNat : ℝ) ≤ (m2.toNat : ℝ) := le_of_mul_le_mul_right hle hpos
      exact Or.inr ⟨heq, by exact_mod_cast hm_le⟩
    · exfalso
      have h2 : (2 : ℝ) ^ (e2.toInt + 1) ≤ (2 : ℝ) ^ e1.toInt :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have h1 : (m2.toNat : ℝ) * (2 : ℝ) ^ e2.toInt < (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ e2.toInt :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hm2_lt) (by positivity)
      have h3 : (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ e1.toInt ≤ (m1.toNat : ℝ) * (2 : ℝ) ^ e1.toInt :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm1) (by positivity)
      have hmid : (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ e2.toInt = (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ (e2.toInt + 1) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      have hstep : (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ (e2.toInt + 1) ≤ (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ e1.toInt :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith

/-! ## Section 2: `w6_extract_top192_at` (`LBL_fn_extract_top192 = 3859`) -/

private theorem digit32_value_lt_pow (ws : List Word) (hd : Digit32.Digits ws) :
    Digit32.value ws < 2 ^ (32 * ws.length) := by
  induction ws with
  | nil => simp [Digit32.value]
  | cons w rest ih =>
    have hw : w.toNat < 2 ^ 32 := hd w (by simp)
    have hr : Digit32.value rest < 2 ^ (32 * rest.length) :=
      ih (fun x hx => hd x (by simp [hx]))
    simp only [Digit32.value, List.length_cons]
    have hp : 2 ^ (32 * (rest.length + 1)) = 2 ^ 32 * 2 ^ (32 * rest.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hp]
    have : Digit32.base = 2 ^ 32 := rfl
    rw [this]; nlinarith

private theorem readWords_getElem (s : State) (ptr : Word) (n i : Nat) (hi : i < n) :
    (s.readWords ptr n)[i]'(by rw [LimbMemory.readWords_length]; exact hi) =
      s.getMem (ptr + BitVec.ofNat 64 (8 * i)) := by
  induction n generalizing ptr i with
  | zero => omega
  | succ k ih =>
    unfold MachineState.readWords
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [ih (ptr + 8) j (by omega)]
      congr 1
      rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      have : 8 + 8 * j = 8 * (j + 1) := by omega
      rw [this]

/-- Complete execution & accuracy specification of `fn_extract_top192` (`LBL_fn_extract_top192 = 3859`). -/
theorem w6_extract_top192_at {cfg : W6Config} {regs : Option MemoryRegions}
    (s : State) (ptr retPC : Word) (cap : Nat)
    (hpc : s.pc = pcAt LBL_fn_extract_top192)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx10 : s.getReg .x10 = ptr)
    (hvalid : Digit32Cell.Valid s ptr cap)
    (hlen_bd : Digit32Cell.usedLength s ptr ≤ 2 ^ 20)
    (hrw_len : NormalizedQuotientSafety.ReadWrite (w6Image cfg) regs (ptr - 16))
    (hrw_sgn : NormalizedQuotientSafety.ReadWrite (w6Image cfg) regs (ptr - 8))
    (hrw_limb : ∀ i < Digit32Cell.usedLength s ptr,
      NormalizedQuotientSafety.ReadWrite (w6Image cfg) regs (ptr + BitVec.ofNat 64 (8 * i))) :
    ∃ t steps cycles,
      Cps (w6Image cfg) regs s t steps cycles ∧
      t.pc = retPC ∧
      t.mem = s.mem ∧
      (∀ r, r = .x1 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (if Digit32Cell.value s ptr = 0 then
        t.getReg .x10 = 0#64 ∧ t.getReg .x11 = 0#64 ∧ t.getReg .x12 = 0#64 ∧
        t.getReg .x13 = 0#64 ∧ t.getReg .x14 = 0#64
      else
        let mag : Nat := Digit32.value (Digit32Cell.words s ptr)
        2 ^ 63 ≤ (t.getReg .x10).toNat ∧
        |((t.getReg .x13).toInt)| ≤ 2 ^ 26 ∧
        t.getReg .x14 = (if Digit32Cell.value s ptr < 0 then 1#64 else 0#64) ∧
        (1 - (2 : ℝ) ^ (-160 : Int)) * (mag : ℝ) ≤
          (u192 (t.getReg .x10) (t.getReg .x11) (t.getReg .x12) : ℝ) * (2 : ℝ) ^ (t.getReg .x13).toInt ∧
        (u192 (t.getReg .x10) (t.getReg .x11) (t.getReg .x12) : ℝ) * (2 : ℝ) ^ (t.getReg .x13).toInt ≤ (mag : ℝ)) ∧
      steps ≤ 450 ∧ cycles ≤ 450 := by
  let len := Digit32Cell.usedLength s ptr
  have hlen_pos : 0 < len := hvalid.positive
  have hlen_w : s.getMem (ptr - 16) = BitVec.ofNat 64 len := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have hlen_ne0 : BitVec.ofNat 64 len ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at this; omega
  have hm16 : ptr + signExtend12 (BitVec.ofNat 12 4080) = ptr - 16 := by rw [BitVec.sub_eq_add_neg]; rfl
  have hm8 : ptr + signExtend12 (BitVec.ofNat 12 4088) = ptr - 8 := by rw [BitVec.sub_eq_add_neg]; rfl
  -- Step 0..2: load `x15 = len`, `x14 = sgn`, branch to `3868` (`ext_nz`)
  have c0 := w6_step_ld (regions := regs) (by decide) .x15 .x10 _
    (w6_code_floatMath_at cfg 3859 0 rfl (by decide) _ rfl) s hpc (by rw [hx10]; exact hm16) hrw_len hlen_w
  let s01 := (s.setReg .x15 (BitVec.ofNat 64 len)).setPC (pcAt 3860)
  have c1 := w6_step_ld (regions := regs) (by decide) .x14 .x10 _
    (w6_code_floatMath_at cfg 3860 1 rfl (by decide) _ rfl) s01 rfl
    (by simp only [s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx10]; exact hm8) hrw_sgn
    (val := s.getMem (ptr - 8)) (by simp only [s01, getMem_setPC, getMem_setReg])
  let s02 := (s01.setReg .x14 (s.getMem (ptr - 8))).setPC (pcAt 3861)
  have c2 := w6_step_bne_ne (regions := regs) (target := 3868) (by decide) .x15 .x0 _
    (w6_code_floatMath_at cfg 3861 2 rfl (by decide) _ rfl) s02 rfl
    (by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hlen_ne0)
    (by decide)
  -- Step 3..5 (`3868..3870`): ALU slice `x2 := x15 - 1; x3 := x2 <<< 3; x3 := x10 + x3`
  have c3 := w6_cps_alu_slice (regions := regs) (sf_9_3) (by decide)
    (w6_code_slice_floatMath cfg 9 3 (by decide) sf_9_3 sf_9_3_eq) (by decide) (s02.setPC (pcAt 3868)) rfl
  let sA := (execAluList ((s.setReg .x15 (BitVec.ofNat 64 len)).setReg .x14 (s.getMem (ptr - 8))) (sf_9_3)).setPC (pcAt 3871)
  have c03 : Cps (w6Image cfg) regs s sA 6 6 := by
    have p1 := cps_chain c0 c1 rfl
    have p2 := cps_chain p1 c2 rfl
    exact cps_finish (cps_chain p2 c3 rfl) (by simp only [sA, s02, s01, setPC_setReg_comm, setPC_overwrite, execAluList_setPC_comm]; rfl) rfl rfl
  have hsA_mem : sA.mem = s.mem := by
    simp only [sA, mem_setPC, mem_execAluList, mem_setReg_eq]
  have hsA_x2 : sA.getReg .x2 = BitVec.ofNat 64 (len - 1) := by
    simp only [sA, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hm1 : (signExtend12 (BitVec.ofNat 12 4095)).toNat = 2 ^ 64 - 1 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len - 1 < 2 ^ 64)]
    have : len + (2 ^ 64 - 1) = (len - 1) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsA_x3 : sA.getReg .x3 = ptr + BitVec.ofNat 64 (8 * (len - 1)) := by
    simp only [sA, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hx10]
    apply congrArg (ptr + ·)
    have h1 : BitVec.ofNat 64 len + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (len - 1) := by
      apply BitVec.eq_of_toNat_eq
      have hm1 : (signExtend12 (BitVec.ofNat 12 4095)).toNat = 2 ^ 64 - 1 := by decide
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len - 1 < 2 ^ 64)]
      have : len + (2 ^ 64 - 1) = (len - 1) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    have h3 : (BitVec.ofNat 6 3).toNat = 3 := by decide
    rw [h3, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : len - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * (len - 1) < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have hsA_keep : ∀ r, r = .x1 ∨ r = .x14 ∨ r = .x15 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 →
      sA.getReg r = ((s.setReg .x15 (BitVec.ofNat 64 len)).setReg .x14 (s.getMem (ptr - 8))).getReg r := by
    intro r hr; simp only [sA, getReg_setPC]
    apply getReg_execAluList_not_mem
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  -- Load `x16 = d[len - 1]` at `3871`
  let topLimb := s.getMem (ptr + BitVec.ofNat 64 (8 * (len - 1)))
  have c4 := w6_step_ld (regions := regs) (by decide) .x16 .x3 _
    (w6_code_floatMath_at cfg 3871 12 rfl (by decide) _ rfl) sA rfl
    (by rw [hsA_x3, signExtend12_ofNat_small (by decide), BitVec.add_zero])
    (hrw_limb (len - 1) (by omega)) (val := topLimb) (by simp only [MachineState.getMem, hsA_mem, topLimb])
  -- Helper: topLimb = (words s ptr)[len - 1]
  have htop_eq : topLimb = (Digit32Cell.words s ptr)[len - 1]'(by rw [Digit32Cell.words, LimbMemory.readWords_length]; omega) :=
    (readWords_getElem s ptr len (len - 1) (by omega)).symm
  have htop_last : (Digit32Cell.words s ptr).getLast? = some topLimb := by
    rw [List.getLast?_eq_getElem?]
    have hl : (Digit32Cell.words s ptr).length = len := by rw [Digit32Cell.words, LimbMemory.readWords_length]
    rw [hl, List.getElem?_eq_getElem (by rw [hl]; omega), htop_eq]
  -- Case split on `topLimb = 0#64` (iff `Digit32Cell.value s ptr = 0`!)
  by_cases hzero : topLimb = 0#64
  · -- Canonical zero!
    have hws0 : Digit32Cell.words s ptr = [0#64] := by
      rcases hvalid.canonical with h1 | ⟨_, hne⟩
      · exact h1
      · exfalso; exact hne (by rw [htop_last, hzero]; rfl)
    have hval0 : Digit32Cell.value s ptr = 0 := by
      unfold Digit32Cell.value Digit32Cell.signedValue; rw [hws0]; simp [Digit32.value]
    let sA1 := (sA.setReg .x16 topLimb).setPC (pcAt 3872)
    have c5 := w6_step_beq_eq (regions := regs) (target := 3862) (by decide) .x16 .x0 _
      (w6_code_floatMath_at cfg 3872 13 rfl (by decide) _ rfl) sA1 rfl
      (by simp only [sA1, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hzero) (by decide)
    have c6 := w6_cps_alu_slice (regions := regs) (sf_3_5) (by decide)
      (w6_code_slice_floatMath cfg 3 5 (by decide) sf_3_5 sf_3_5_eq) (by decide) (sA1.setPC (pcAt 3862)) rfl
    have c7 := w6_step_jalr_x0 (regions := regs) (by decide) .x1
      (w6_code_floatMath_at cfg 3867 8 rfl (by decide) _ rfl) ((execAluList (sA1.setPC (pcAt 3862)) sf_3_5).setPC (pcAt 3867)) rfl
      (by
        rw [getReg_setPC, getReg_execAluList_not_mem _ _ .x1 (by decide),
          getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide),
          hsA_keep .x1 (Or.inl rfl), getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), hx1])
      hret_even
    have cAll := ((c03.trans c4).trans c5).trans (cps_chain c6 c7 rfl)
    refine ⟨_, _, _, cAll, rfl, ?_, ?_, ?_, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
    · simp only [sA1, mem_setPC, mem_execAluList, mem_setReg_eq, hsA_mem]
    · intro r hr
      rw [getReg_setPC, getReg_setPC, getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl | rfl <;> decide),
        getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide),
        hsA_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp),
        getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide),
        getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide)]
    · rw [if_pos hval0]
      simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
      refine ⟨rfl, rfl, rfl, rfl, rfl⟩
  · -- Nonzero case: `topLimb ≠ 0` and `0 < topLimb.toNat < 2^32`!
    have htop_lt : topLimb.toNat < 2 ^ 32 := by
      have hm : topLimb ∈ Digit32Cell.words s ptr := by rw [htop_eq]; exact List.getElem_mem _
      exact hvalid.digits topLimb hm
    have htop_pos : 0 < topLimb.toNat := by
      by_contra h0; apply hzero; apply BitVec.eq_of_toNat_eq; simp; omega
    have hmag_pos : 0 < Digit32.value (Digit32Cell.words s ptr) := by
      have hne : Digit32Cell.words s ptr ≠ [] := by
        intro h; have := congrArg List.length h
        rw [Digit32Cell.words, LimbMemory.readWords_length] at this; change len = 0 at this; omega
      have hlow := Digit32CompareMath.nonzero_last_lower (Digit32Cell.words s ptr) hne
        (by rw [htop_last]; intro h; exact hzero (Option.some.inj h))
      have hp : 0 < Digit32.base ^ ((Digit32Cell.words s ptr).length - 1) := by rw [Digit32.base]; positivity
      omega
    have hval_ne0 : Digit32Cell.value s ptr ≠ 0 := by
      unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign
      rcases hvalid.signBit with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega
    have hsgn_eq : s.getMem (ptr - 8) = (if Digit32Cell.value s ptr < 0 then 1#64 else 0#64) := by
      rcases hvalid.signBit with h0 | h1
      · have hv0 : Digit32Cell.value s ptr = (Digit32.value (Digit32Cell.words s ptr) : Int) := by
          unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign; rw [h0]; simp
        change s.getMem (ptr - 8) = 0#64 at h0
        rw [h0, hv0, if_neg (by omega)]
      · have hv1 : Digit32Cell.value s ptr = -(Digit32.value (Digit32Cell.words s ptr) : Int) := by
          unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign; rw [h1]; simp
        change s.getMem (ptr - 8) = 1#64 at h1
        rw [h1, hv1, if_pos (by omega)]
    -- Step `3872` (`BEQ` not taken) + `3873..3875` (`x16 := topLimb <<< 32, x11 := 0, x12 := 0`)
    let sA1 := (sA.setReg .x16 topLimb).setPC (pcAt 3872)
    have c5 := w6_step_beq_ne (regions := regs) (by decide) .x16 .x0 _
      (w6_code_floatMath_at cfg 3872 13 rfl (by decide) _ rfl) sA1 rfl
      (by simp only [sA1, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hzero)
    have c6 := w6_cps_alu_slice (regions := regs) (sf_14_3) (by decide)
      (w6_code_slice_floatMath cfg 14 3 (by decide) sf_14_3 sf_14_3_eq) (by decide) (sA1.setPC (pcAt 3873)) rfl
    let sB0 := (execAluList (sA.setReg .x16 topLimb) (sf_14_3)).setPC (pcAt 3876)
    have c06_0 : Cps (w6Image cfg) regs s sB0 11 11 := by
      have p := (c03.trans c4).trans c5
      exact cps_finish (cps_chain p c6 rfl) (by simp only [sB0, sA1, execAluList_setPC_comm, setPC_overwrite]; rfl) rfl rfl
    have hsB_ex : ∃ (sB : State), Cps (w6Image cfg) regs s sB 11 11 ∧ sB.pc = pcAt 3876 ∧ sB.mem = s.mem ∧
        sB.getReg .x16 = topLimb <<< 32 ∧ sB.getReg .x11 = 0#64 ∧ sB.getReg .x12 = 0#64 ∧
        sB.getReg .x2 = BitVec.ofNat 64 (len - 1) ∧ sB.getReg .x3 = ptr + BitVec.ofNat 64 (8 * (len - 1)) ∧
        sB.getReg .x14 = s.getMem (ptr - 8) ∧ sB.getReg .x15 = BitVec.ofNat 64 len ∧
        (∀ r, r = .x1 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → sB.getReg r = s.getReg r) := by
      have hsB0_keep : ∀ r, r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x14 ∨ r = .x15 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → sB0.getReg r = sA.getReg r := fun r hr => by
        simp only [sB0, getReg_setPC]
        rw [getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
          getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
      refine ⟨sB0, c06_0, rfl, by simp only [sB0, mem_setPC, mem_execAluList, mem_setReg_eq, hsA_mem],
        by simp only [sB0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl,
        by simp only [sB0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide,
        by simp only [sB0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide,
        (hsB0_keep .x2 (by simp)).trans hsA_x2, (hsB0_keep .x3 (by simp)).trans hsA_x3,
        (hsB0_keep .x14 (by simp)).trans ((hsA_keep .x14 (by simp)).trans (getReg_setReg_self _ _ (by decide) _)),
        (hsB0_keep .x15 (by simp)).trans ((hsA_keep .x15 (by simp)).trans ((getReg_setReg_ne _ _ _ (by decide) _).trans (getReg_setReg_self _ _ (by decide) _))),
        fun r hr => (hsB0_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans ((hsA_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans ((getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide) _).trans (getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide) _)))⟩
    obtain ⟨sB, c06, hsB_pc, hsB_mem, hsB_x16, hsB_x11, hsB_x12, hsB_x2, hsB_x3, hsB_x14, hsB_x15, hsB_orig⟩ := hsB_ex
    -- Helper: limb `d(k)` for `k < len`
    let d (k : Nat) : Word := s.getMem (ptr + BitVec.ofNat 64 (8 * k))
    have hd_lt : ∀ k < len, (d k).toNat < 2 ^ 32 := fun k hk => by
      have heq := readWords_getElem s ptr len k hk
      exact hvalid.digits (d k) (by unfold Digit32Cell.words; change s.getMem (ptr + BitVec.ofNat 64 (8 * k)) ∈ s.readWords ptr len; rw [← heq]; exact List.getElem_mem _)
    have hptr_sub (m : Nat) (hm : m ≤ 5) (hml : m ≤ len - 1) :
        (ptr + BitVec.ofNat 64 (8 * (len - 1))) + signExtend12 (BitVec.ofNat 12 (4096 - 8 * m)) =
          ptr + BitVec.ofNat 64 (8 * (len - 1 - m)) := by
      have hs : signExtend12 (BitVec.ofNat 12 (4096 - 8 * m)) = - BitVec.ofNat 64 (8 * m) := by
        interval_cases m <;> decide
      rw [hs, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
      apply congrArg (ptr + ·); apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 * (len - 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * m < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * (len - 1 - m) < 2 ^ 64)]
      have : 2 ^ 64 - 8 * m + 8 * (len - 1) = 2 ^ 64 + 8 * (len - 1 - m) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    -- Pack top up to 6 limbs reaching `pcAt 3895` (`ext_norm`)!
    have hpack : ∃ sN stN cyN,
        Cps (w6Image cfg) regs sB sN stN cyN ∧
        sN.pc = pcAt 3895 ∧
        sN.mem = s.mem ∧
        sN.getReg .x15 = BitVec.ofNat 64 len ∧
        sN.getReg .x14 = s.getMem (ptr - 8) ∧
        (∀ r, r = .x1 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → sN.getReg r = s.getReg r) ∧
        (let top6 := u192 (sN.getReg .x16) (sN.getReg .x11) (sN.getReg .x12)
         2 ^ 160 ≤ top6 ∧
         top6 = if len ≤ 6 then Digit32.value (Digit32Cell.words s ptr) * 2 ^ (32 * (6 - len))
                else Digit32.value (Digit32Cell.words s ptr) / 2 ^ (32 * (len - 6))) ∧
        stN ≤ 25 ∧ cyN ≤ 25 := by

      -- Helper: pack two 32-bit limbs `(hi <<< 32) ||| lo`
      have hsh32 (w : Word) (hw : w.toNat < 2 ^ 32) : (w <<< 32).toNat = w.toNat * 2 ^ 32 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      have hpack2 (a b : Word) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
          ((a <<< 32) ||| b).toNat = a.toNat * 2 ^ 32 + b.toNat := by
        have hand : (a <<< 32) &&& b = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
          by_cases h32 : i < 32
          · rw [BitVec.getLsbD_shiftLeft]; simp [show ¬ 32 ≤ i by omega]
          · have hb0 : b.getLsbD i = false := by
              change b.toNat.testBit i = false
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
            rw [hb0, Bool.and_false]
        rw [word_or_disjoint_toNat hand, hsh32 a ha]
      -- Value decomposition of `Digit32.value (words s ptr)` by top `min len 6` limbs!
      have hdec_val : ∀ k ≤ len,
          Digit32.value (Digit32Cell.words s ptr) =
            Digit32.value ((Digit32Cell.words s ptr).take k) +
              2 ^ (32 * k) * Digit32.value ((Digit32Cell.words s ptr).drop k) := by
        intro k hk
        conv_lhs => rw [← List.take_append_drop k (Digit32Cell.words s ptr)]
        rw [Digit32.value_append]
        have hlen_tk : ((Digit32Cell.words s ptr).take k).length = k := by
          rw [List.length_take, Digit32Cell.words, LimbMemory.readWords_length]; omega
        rw [hlen_tk]; change _ = _ + 2 ^ (32 * k) * _; rw [Digit32.base, ← Nat.pow_mul]
      have hdrop_elem (k j : Nat) (hkj : k + j < len) :
          ((Digit32Cell.words s ptr).drop k)[j]'(by
            rw [List.length_drop, Digit32Cell.words, LimbMemory.readWords_length]; omega) = d (k + j) := by
        rw [List.getElem_drop]; exact readWords_getElem s ptr len (k + j) hkj
      have hdec_step (u : State) (k : Nat) (hk : 1 ≤ k) (hk_lt : k < len)
          (h_pc : u.pc = pcAt (3876 + 4 * (len - 1 - k))) :
          u.getReg .x2 = BitVec.ofNat 64 k →
          u.getReg .x2 ≠ 0#64 := by
        intro h2 heq; rw [heq] at h2
        have := congrArg BitVec.toNat h2
        simp only [BitVec.toNat_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at this; omega
      have hdec1 (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < len) :
          BitVec.ofNat 64 k + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (k - 1) := by
        apply BitVec.eq_of_toNat_eq
        have hm1 : (signExtend12 (BitVec.ofNat 12 4095)).toNat = 2 ^ 64 - 1 := by decide
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)]
        have : k + (2 ^ 64 - 1) = (k - 1) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      -- Step through the 5 optional limb loads sequentially via clean helper states `u0..u5`!
      -- Wait: case split directly on `len = 1`, `len = 2`, `len = 3`, `len = 4`, `len = 5`, `len ≥ 6`!

      have htop160 : 2 ^ 160 ≤ topLimb.toNat * 2 ^ 160 := by
        calc 2 ^ 160 = 1 * 2 ^ 160 := (Nat.one_mul _).symm
          _ ≤ topLimb.toNat * 2 ^ 160 := Nat.mul_le_mul_right _ htop_pos
      obtain ⟨B, hB⟩ : ∃ b : Nat, b = 2 ^ 32 := ⟨_, rfl⟩
      have hB0 : Digit32.base = B := hB.symm
      have hB1 : (2 : Nat) ^ 32 = B := hB.symm
      have hB2 : (2 : Nat) ^ 64 = B ^ 2 :=
        (congrArg (2 ^ ·) (by decide : 64 = 32 * 2)).trans ((Nat.pow_mul 2 32 2).trans (congrArg (· ^ 2) hB.symm))
      have hB3 : (2 : Nat) ^ 96 = B ^ 3 :=
        (congrArg (2 ^ ·) (by decide : 96 = 32 * 3)).trans ((Nat.pow_mul 2 32 3).trans (congrArg (· ^ 3) hB.symm))
      have hB4 : (2 : Nat) ^ 128 = B ^ 4 :=
        (congrArg (2 ^ ·) (by decide : 128 = 32 * 4)).trans ((Nat.pow_mul 2 32 4).trans (congrArg (· ^ 4) hB.symm))
      have hB5 : (2 : Nat) ^ 160 = B ^ 5 :=
        (congrArg (2 ^ ·) (by decide : 160 = 32 * 5)).trans ((Nat.pow_mul 2 32 5).trans (congrArg (· ^ 5) hB.symm))
      by_cases hL1 : len = 1
      · have cb := w6_step_beq_eq (regions := regs) (target := 3895) (by decide) .x2 .x0 _
          (w6_code_floatMath_at cfg 3876 17 rfl (by decide) _ rfl) sB hsB_pc
          (by rw [hsB_x2, hL1, getReg_x0]) (by decide)
        refine ⟨sB.setPC (pcAt 3895), 1, 1, cb, rfl, by simp only [mem_setPC]; exact hsB_mem, by rw [getReg_setPC]; exact hsB_x15, by rw [getReg_setPC]; exact hsB_x14, fun r hr => by rw [getReg_setPC]; exact hsB_orig r hr, ?_, by omega, by omega⟩
        dsimp only
        rw [getReg_setPC, getReg_setPC, getReg_setPC, hsB_x16, hsB_x11, hsB_x12]
        have hu : u192 (topLimb <<< 32) 0#64 0#64 = topLimb.toNat * 2 ^ 160 := by
          unfold u192; rw [hsh32 topLimb htop_lt]; simp only [BitVec.toNat_zero, Nat.zero_mul, Nat.add_zero, hB1, hB2, hB4, hB5]; ring
        have hws : Digit32Cell.words s ptr = [topLimb] := by
          apply List.ext_getElem
          · rw [Digit32Cell.words, LimbMemory.readWords_length]; change len = 1; exact hL1
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp at hi2; omega
            subst hi0; simp [htop_eq, hL1]
        rw [hu, if_pos (by omega : len ≤ 6), hws, hL1, show 32 * (6 - 1) = 160 by decide]
        refine ⟨htop160, ?_⟩
        rw [hB5]; simp only [Digit32.value, Nat.mul_zero, Nat.add_zero]
      -- `len ≥ 2`: step `3876` (not taken) + load `d(len - 2)` (`3877..3879`)
      have hne1 : BitVec.ofNat 64 (len - 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : len - 1 < 2 ^ 64)] at this; omega
      have cb1 := w6_step_beq_ne (regions := regs) (by decide) .x2 .x0 _
        (w6_code_floatMath_at cfg 3876 17 rfl (by decide) _ rfl) sB hsB_pc (by rw [hsB_x2, getReg_x0]; exact hne1)
      have cl1 := w6_step_ld (regions := regs) (by decide) .x4 .x3 _
        (w6_code_floatMath_at cfg 3877 18 rfl (by decide) _ rfl) (sB.setPC (pcAt 3877)) rfl
        (by rw [getReg_setPC, hsB_x3]; exact hptr_sub 1 (by omega) (by omega))
        (hrw_limb (len - 2) (by omega)) (val := d (len - 2)) (by simp [MachineState.getMem, hsB_mem, d])
      have ca1 := w6_cps_alu_slice (regions := regs) (sf_19_2) (by decide)
        (w6_code_slice_floatMath cfg 19 2 (by decide) sf_19_2 sf_19_2_eq) (by decide) (((sB.setPC (pcAt 3877)).setReg .x4 (d (len - 2))).setPC (pcAt 3878)) rfl
      obtain ⟨u1, cU1, hu1_pc, hu1_mem, hu1_keep, hu1_x16, hu1_x2⟩ : ∃ u1 : State,
          Cps (w6Image cfg) regs sB u1 4 4 ∧ u1.pc = pcAt 3880 ∧ u1.mem = s.mem ∧
          (∀ r, r = .x1 ∨ r = .x3 ∨ r = .x11 ∨ r = .x12 ∨ r = .x14 ∨ r = .x15 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → u1.getReg r = sB.getReg r) ∧
          u1.getReg .x16 = (topLimb <<< 32) ||| d (len - 2) ∧ u1.getReg .x2 = BitVec.ofNat 64 (len - 2) := by
        let u1 := (execAluList (sB.setReg .x4 (d (len - 2))) (sf_19_2)).setPC (pcAt 3880)
        refine ⟨u1, cps_finish (cps_chain (cps_chain cb1 cl1 rfl) ca1 rfl) (by simp only [u1, setPC_setReg_comm, execAluList_setPC_comm, setPC_overwrite]; rfl) rfl rfl,
          rfl, by simp only [u1, mem_setPC, mem_execAluList, mem_setReg_eq, hsB_mem],
          fun r hr => by simp only [u1, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
          by simp only [u1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hsB_x16],
          by simp only [u1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hsB_x2]; exact hdec1 (len - 1) (by omega) (by omega)⟩
      by_cases hL2 : len = 2
      · have cb := w6_step_beq_eq (regions := regs) (target := 3895) (by decide) .x2 .x0 _
          (w6_code_floatMath_at cfg 3880 21 rfl (by decide) _ rfl) u1 hu1_pc
          (by rw [hu1_x2, hL2, getReg_x0]) (by decide)
        refine ⟨u1.setPC (pcAt 3895), 5, 5, cU1.trans cb, rfl, by simp only [mem_setPC]; exact hu1_mem,
          by rw [getReg_setPC]; exact (hu1_keep .x15 (by simp)).trans hsB_x15,
          by rw [getReg_setPC]; exact (hu1_keep .x14 (by simp)).trans hsB_x14,
          fun r hr => by rw [getReg_setPC]; exact (hu1_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans (hsB_orig r hr), ?_, by omega, by omega⟩
        dsimp only
        rw [getReg_setPC, getReg_setPC, getReg_setPC, hu1_x16, (hu1_keep .x11 (by simp)).trans hsB_x11, (hu1_keep .x12 (by simp)).trans hsB_x12]
        have hu : u192 ((topLimb <<< 32) ||| d (len - 2)) 0#64 0#64 = (topLimb.toNat * 2 ^ 32 + (d 0).toNat) * 2 ^ 128 := by
          unfold u192; rw [hpack2 topLimb (d (len - 2)) htop_lt (hd_lt _ (by omega)), hL2, show (2 - 2 : Nat) = 0 by decide]
          simp only [BitVec.toNat_zero, Nat.zero_mul, Nat.add_zero, hB1, hB2, hB4]
        have hws : Digit32Cell.words s ptr = [d 0, topLimb] := by
          apply List.ext_getElem
          · rw [Digit32Cell.words, LimbMemory.readWords_length]; change len = 2; exact hL2
          · intro i hi1 hi2; have : i = 0 ∨ i = 1 := by simp at hi2; omega
            rcases this with rfl | rfl
            · exact readWords_getElem s ptr len 0 (by omega)
            · simp [htop_eq, hL2]
        rw [hu, if_pos (by omega : len ≤ 6), hws, hL2, show 32 * (6 - 2) = 128 by decide]
        refine ⟨?_, by rw [hB1, hB4]; simp only [Digit32.value, Nat.mul_zero, Nat.add_zero, hB0]; ring⟩
        calc 2 ^ 160 ≤ topLimb.toNat * 2 ^ 160 := htop160
          _ = topLimb.toNat * (2 ^ 32 * 2 ^ 128) := congrArg (topLimb.toNat * ·) ((congrArg (2 ^ ·) (by decide : 160 = 32 + 128)).trans (Nat.pow_add 2 32 128))
          _ ≤ (topLimb.toNat * 2 ^ 32 + (d 0).toNat) * 2 ^ 128 := by rw [Nat.add_mul, Nat.mul_assoc]; exact Nat.le_add_right _ _
      -- `len ≥ 3`: step `3880` (not taken) + load `d(len - 3)` (`3881..3883`)
      have hne2 : BitVec.ofNat 64 (len - 2) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : len - 2 < 2 ^ 64)] at this; omega
      have cb2 := w6_step_beq_ne (regions := regs) (by decide) .x2 .x0 _
        (w6_code_floatMath_at cfg 3880 21 rfl (by decide) _ rfl) u1 hu1_pc (by rw [hu1_x2, getReg_x0]; exact hne2)
      have cl2 := w6_step_ld (regions := regs) (by decide) .x4 .x3 _
        (w6_code_floatMath_at cfg 3881 22 rfl (by decide) _ rfl) (u1.setPC (pcAt 3881)) rfl
        (by rw [getReg_setPC, hu1_keep .x3 (by simp), hsB_x3]; exact hptr_sub 2 (by omega) (by omega))
        (hrw_limb (len - 3) (by omega)) (val := d (len - 3)) (by simp [MachineState.getMem, hu1_mem, d])
      have ca2 := w6_cps_alu_slice (regions := regs) (sf_23_2) (by decide)
        (w6_code_slice_floatMath cfg 23 2 (by decide) sf_23_2 sf_23_2_eq) (by decide) (((u1.setPC (pcAt 3881)).setReg .x4 (d (len - 3))).setPC (pcAt 3882)) rfl
      obtain ⟨u2, cU2, hu2_pc, hu2_mem, hu2_keep, hu2_x11, hu2_x2⟩ : ∃ u2 : State,
          Cps (w6Image cfg) regs sB u2 8 8 ∧ u2.pc = pcAt 3884 ∧ u2.mem = s.mem ∧
          (∀ r, r = .x1 ∨ r = .x3 ∨ r = .x12 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → u2.getReg r = u1.getReg r) ∧
          u2.getReg .x11 = d (len - 3) <<< 32 ∧ u2.getReg .x2 = BitVec.ofNat 64 (len - 3) := by
        let u2 := (execAluList (u1.setReg .x4 (d (len - 3))) (sf_23_2)).setPC (pcAt 3884)
        refine ⟨u2, cU1.trans (cps_finish (cps_chain (cps_chain cb2 cl2 rfl) ca2 rfl) (by simp only [u2, setPC_setReg_comm, execAluList_setPC_comm, setPC_overwrite]; rfl) rfl rfl),
          rfl, by simp only [u2, mem_setPC, mem_execAluList, mem_setReg_eq, hu1_mem],
          fun r hr => by simp only [u2, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
          by simp only [u2, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl,
          by simp only [u2, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu1_x2]; exact hdec1 (len - 2) (by omega) (by omega)⟩
      by_cases hL3 : len = 3
      · have cb := w6_step_beq_eq (regions := regs) (target := 3895) (by decide) .x2 .x0 _
          (w6_code_floatMath_at cfg 3884 25 rfl (by decide) _ rfl) u2 hu2_pc (by rw [hu2_x2, hL3, getReg_x0]) (by decide)
        refine ⟨u2.setPC (pcAt 3895), 9, 9, cU2.trans cb, rfl, by simp only [mem_setPC]; exact hu2_mem,
          by rw [getReg_setPC]; exact (hu2_keep .x15 (by simp)).trans ((hu1_keep .x15 (by simp)).trans hsB_x15),
          by rw [getReg_setPC]; exact (hu2_keep .x14 (by simp)).trans ((hu1_keep .x14 (by simp)).trans hsB_x14),
          fun r hr => by rw [getReg_setPC]; exact (hu2_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans ((hu1_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans (hsB_orig r hr)), ?_, by omega, by omega⟩
        dsimp only
        rw [getReg_setPC, getReg_setPC, getReg_setPC, (hu2_keep .x16 (by simp)).trans hu1_x16, hu2_x11,
          (hu2_keep .x12 (by simp)).trans ((hu1_keep .x12 (by simp)).trans hsB_x12)]
        have hu : u192 ((topLimb <<< 32) ||| d (len - 2)) (d (len - 3) <<< 32) 0#64 =
            (topLimb.toNat * 2 ^ 64 + (d 1).toNat * 2 ^ 32 + (d 0).toNat) * 2 ^ 96 := by
          unfold u192; rw [hpack2 topLimb (d (len - 2)) htop_lt (hd_lt _ (by omega)), hsh32 _ (hd_lt _ (by omega)), hL3,
            show (3 - 2 : Nat) = 1 by decide, show (3 - 3 : Nat) = 0 by decide]
          simp only [BitVec.toNat_zero, Nat.add_zero, hB1, hB2, hB3, hB4]; ring
        have hws : Digit32Cell.words s ptr = [d 0, d 1, topLimb] := by
          apply List.ext_getElem
          · rw [Digit32Cell.words, LimbMemory.readWords_length]; change len = 3; exact hL3
          · intro i hi1 hi2; have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi2; omega
            rcases this with rfl | rfl | rfl
            · exact readWords_getElem s ptr len 0 (by omega)
            · exact readWords_getElem s ptr len 1 (by omega)
            · simp [htop_eq, hL3]
        rw [hu, if_pos (by omega : len ≤ 6), hws, hL3, show 32 * (6 - 3) = 96 by decide]
        refine ⟨?_, by rw [hB1, hB2, hB3]; simp only [Digit32.value, Nat.mul_zero, Nat.add_zero, hB0]; ring⟩
        calc 2 ^ 160 ≤ topLimb.toNat * 2 ^ 160 := htop160
          _ = topLimb.toNat * (2 ^ 64 * 2 ^ 96) := congrArg (topLimb.toNat * ·) ((congrArg (2 ^ ·) (by decide : 160 = 64 + 96)).trans (Nat.pow_add 2 64 96))
          _ ≤ (topLimb.toNat * 2 ^ 64 + (d 1).toNat * 2 ^ 32 + (d 0).toNat) * 2 ^ 96 := by
              rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]; exact Nat.le_add_right _ _
      -- `len ≥ 4`: step `3884` + load `d(len - 4)` (`3885..3887`)
      have hne3 : BitVec.ofNat 64 (len - 3) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : len - 3 < 2 ^ 64)] at this; omega
      have cb3 := w6_step_beq_ne (regions := regs) (by decide) .x2 .x0 _
        (w6_code_floatMath_at cfg 3884 25 rfl (by decide) _ rfl) u2 hu2_pc (by rw [hu2_x2, getReg_x0]; exact hne3)
      have cl3 := w6_step_ld (regions := regs) (by decide) .x4 .x3 _
        (w6_code_floatMath_at cfg 3885 26 rfl (by decide) _ rfl) (u2.setPC (pcAt 3885)) rfl
        (by rw [getReg_setPC, hu2_keep .x3 (by simp), hu1_keep .x3 (by simp), hsB_x3]; exact hptr_sub 3 (by omega) (by omega))
        (hrw_limb (len - 4) (by omega)) (val := d (len - 4)) (by simp [MachineState.getMem, hu2_mem, d])
      have ca3 := w6_cps_alu_slice (regions := regs) (sf_27_2) (by decide)
        (w6_code_slice_floatMath cfg 27 2 (by decide) sf_27_2 sf_27_2_eq) (by decide) (((u2.setPC (pcAt 3885)).setReg .x4 (d (len - 4))).setPC (pcAt 3886)) rfl
      obtain ⟨u3, cU3, hu3_pc, hu3_mem, hu3_keep, hu3_x11, hu3_x2⟩ : ∃ u3 : State,
          Cps (w6Image cfg) regs sB u3 12 12 ∧ u3.pc = pcAt 3888 ∧ u3.mem = s.mem ∧
          (∀ r, r = .x1 ∨ r = .x3 ∨ r = .x12 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → u3.getReg r = u2.getReg r) ∧
          u3.getReg .x11 = (d (len - 3) <<< 32) ||| d (len - 4) ∧ u3.getReg .x2 = BitVec.ofNat 64 (len - 4) := by
        let u3 := (execAluList (u2.setReg .x4 (d (len - 4))) (sf_27_2)).setPC (pcAt 3888)
        refine ⟨u3, cU2.trans (cps_finish (cps_chain (cps_chain cb3 cl3 rfl) ca3 rfl) (by simp only [u3, setPC_setReg_comm, execAluList_setPC_comm, setPC_overwrite]; rfl) rfl rfl),
          rfl, by simp only [u3, mem_setPC, mem_execAluList, mem_setReg_eq, hu2_mem],
          fun r hr => by simp only [u3, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
          by simp only [u3, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu2_x11],
          by simp only [u3, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu2_x2]; exact hdec1 (len - 3) (by omega) (by omega)⟩
      by_cases hL4 : len = 4
      · have cb := w6_step_beq_eq (regions := regs) (target := 3895) (by decide) .x2 .x0 _
          (w6_code_floatMath_at cfg 3888 29 rfl (by decide) _ rfl) u3 hu3_pc (by rw [hu3_x2, hL4, getReg_x0]) (by decide)
        refine ⟨u3.setPC (pcAt 3895), 13, 13, cU3.trans cb, rfl, by simp only [mem_setPC]; exact hu3_mem,
          by rw [getReg_setPC]; exact (hu3_keep .x15 (by simp)).trans ((hu2_keep .x15 (by simp)).trans ((hu1_keep .x15 (by simp)).trans hsB_x15)),
          by rw [getReg_setPC]; exact (hu3_keep .x14 (by simp)).trans ((hu2_keep .x14 (by simp)).trans ((hu1_keep .x14 (by simp)).trans hsB_x14)),
          fun r hr => by rw [getReg_setPC]; exact (hu3_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans ((hu2_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans ((hu1_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans (hsB_orig r hr))),
          ?_, by omega, by omega⟩
        dsimp only
        rw [getReg_setPC, getReg_setPC, getReg_setPC,
          (hu3_keep .x16 (by simp)).trans ((hu2_keep .x16 (by simp)).trans hu1_x16), hu3_x11,
          (hu3_keep .x12 (by simp)).trans ((hu2_keep .x12 (by simp)).trans ((hu1_keep .x12 (by simp)).trans hsB_x12))]
        have hu : u192 ((topLimb <<< 32) ||| d (len - 2)) ((d (len - 3) <<< 32) ||| d (len - 4)) 0#64 =
            (topLimb.toNat * 2 ^ 96 + (d 2).toNat * 2 ^ 64 + (d 1).toNat * 2 ^ 32 + (d 0).toNat) * 2 ^ 64 := by
          unfold u192; rw [hpack2 topLimb _ htop_lt (hd_lt _ (by omega)), hpack2 _ _ (hd_lt _ (by omega)) (hd_lt _ (by omega)), hL4,
            show (4 - 2 : Nat) = 2 by decide, show (4 - 3 : Nat) = 1 by decide, show (4 - 4 : Nat) = 0 by decide]
          simp only [BitVec.toNat_zero, Nat.add_zero, hB1, hB2, hB3, hB4]; ring
        have hws : Digit32Cell.words s ptr = [d 0, d 1, d 2, topLimb] := by
          apply List.ext_getElem
          · rw [Digit32Cell.words, LimbMemory.readWords_length]; change len = 4; exact hL4
          · intro i hi1 hi2; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi2; omega
            rcases this with rfl | rfl | rfl | rfl
            · exact readWords_getElem s ptr len 0 (by omega)
            · exact readWords_getElem s ptr len 1 (by omega)
            · exact readWords_getElem s ptr len 2 (by omega)
            · simp [htop_eq, hL4]
        rw [hu, if_pos (by omega : len ≤ 6), hws, hL4, show 32 * (6 - 4) = 64 by decide]
        refine ⟨?_, by rw [hB1, hB2, hB3]; simp only [Digit32.value, Nat.mul_zero, Nat.add_zero, hB0]; ring⟩
        calc 2 ^ 160 ≤ topLimb.toNat * 2 ^ 160 := htop160
          _ = topLimb.toNat * (2 ^ 96 * 2 ^ 64) := congrArg (topLimb.toNat * ·) ((congrArg (2 ^ ·) (by decide : 160 = 96 + 64)).trans (Nat.pow_add 2 96 64))
          _ ≤ (topLimb.toNat * 2 ^ 96 + (d 2).toNat * 2 ^ 64 + (d 1).toNat * 2 ^ 32 + (d 0).toNat) * 2 ^ 64 := by
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_assoc]; exact Nat.le_add_right _ _
      -- `len ≥ 5`: step `3888` + load `d(len - 5)` (`3889..3891`)
      have hne4 : BitVec.ofNat 64 (len - 4) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : len - 4 < 2 ^ 64)] at this; omega
      have cb4 := w6_step_beq_ne (regions := regs) (by decide) .x2 .x0 _
        (w6_code_floatMath_at cfg 3888 29 rfl (by decide) _ rfl) u3 hu3_pc (by rw [hu3_x2, getReg_x0]; exact hne4)
      have cl4 := w6_step_ld (regions := regs) (by decide) .x4 .x3 _
        (w6_code_floatMath_at cfg 3889 30 rfl (by decide) _ rfl) (u3.setPC (pcAt 3889)) rfl
        (by rw [getReg_setPC, hu3_keep .x3 (by simp), hu2_keep .x3 (by simp), hu1_keep .x3 (by simp), hsB_x3]; exact hptr_sub 4 (by omega) (by omega))
        (hrw_limb (len - 5) (by omega)) (val := d (len - 5)) (by simp [MachineState.getMem, hu3_mem, d])
      have ca4 := w6_cps_alu_slice (regions := regs) (sf_31_2) (by decide)
        (w6_code_slice_floatMath cfg 31 2 (by decide) sf_31_2 sf_31_2_eq) (by decide) (((u3.setPC (pcAt 3889)).setReg .x4 (d (len - 5))).setPC (pcAt 3890)) rfl
      obtain ⟨u4, cU4, hu4_pc, hu4_mem, hu4_keep, hu4_x12, hu4_x2⟩ : ∃ u4 : State,
          Cps (w6Image cfg) regs sB u4 16 16 ∧ u4.pc = pcAt 3892 ∧ u4.mem = s.mem ∧
          (∀ r, r = .x1 ∨ r = .x3 ∨ r = .x11 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → u4.getReg r = u3.getReg r) ∧
          u4.getReg .x12 = d (len - 5) <<< 32 ∧ u4.getReg .x2 = BitVec.ofNat 64 (len - 5) := by
        let u4 := (execAluList (u3.setReg .x4 (d (len - 5))) (sf_31_2)).setPC (pcAt 3892)
        refine ⟨u4, cU3.trans (cps_finish (cps_chain (cps_chain cb4 cl4 rfl) ca4 rfl) (by simp only [u4, setPC_setReg_comm, execAluList_setPC_comm, setPC_overwrite]; rfl) rfl rfl),
          rfl, by simp only [u4, mem_setPC, mem_execAluList, mem_setReg_eq, hu3_mem],
          fun r hr => by simp only [u4, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
          by simp only [u4, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl,
          by simp only [u4, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu3_x2]; exact hdec1 (len - 4) (by omega) (by omega)⟩
      by_cases hL5 : len = 5
      · have cb := w6_step_beq_eq (regions := regs) (target := 3895) (by decide) .x2 .x0 _
          (w6_code_floatMath_at cfg 3892 33 rfl (by decide) _ rfl) u4 hu4_pc (by rw [hu4_x2, hL5, getReg_x0]) (by decide)
        refine ⟨u4.setPC (pcAt 3895), 17, 17, cU4.trans cb, rfl, by simp only [mem_setPC]; exact hu4_mem,
          by rw [getReg_setPC]; exact (hu4_keep .x15 (by simp)).trans ((hu3_keep .x15 (by simp)).trans ((hu2_keep .x15 (by simp)).trans ((hu1_keep .x15 (by simp)).trans hsB_x15))),
          by rw [getReg_setPC]; exact (hu4_keep .x14 (by simp)).trans ((hu3_keep .x14 (by simp)).trans ((hu2_keep .x14 (by simp)).trans ((hu1_keep .x14 (by simp)).trans hsB_x14))),
          fun r hr => by rw [getReg_setPC]; exact (hu4_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans ((hu3_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans ((hu2_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans ((hu1_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans (hsB_orig r hr)))),
          ?_, by omega, by omega⟩
        dsimp only
        rw [getReg_setPC, getReg_setPC, getReg_setPC,
          (hu4_keep .x16 (by simp)).trans ((hu3_keep .x16 (by simp)).trans ((hu2_keep .x16 (by simp)).trans hu1_x16)),
          (hu4_keep .x11 (by simp)).trans hu3_x11, hu4_x12]
        have hu : u192 ((topLimb <<< 32) ||| d (len - 2)) ((d (len - 3) <<< 32) ||| d (len - 4)) (d (len - 5) <<< 32) =
            (topLimb.toNat * 2 ^ 128 + (d 3).toNat * 2 ^ 96 + (d 2).toNat * 2 ^ 64 + (d 1).toNat * 2 ^ 32 + (d 0).toNat) * 2 ^ 32 := by
          unfold u192; rw [hpack2 topLimb _ htop_lt (hd_lt _ (by omega)), hpack2 _ _ (hd_lt _ (by omega)) (hd_lt _ (by omega)), hsh32 _ (hd_lt _ (by omega)), hL5,
            show (5 - 2 : Nat) = 3 by decide, show (5 - 3 : Nat) = 2 by decide, show (5 - 4 : Nat) = 1 by decide, show (5 - 5 : Nat) = 0 by decide]
          simp only [hB1, hB2, hB3, hB4]; ring
        have hws : Digit32Cell.words s ptr = [d 0, d 1, d 2, d 3, topLimb] := by
          apply List.ext_getElem
          · rw [Digit32Cell.words, LimbMemory.readWords_length]; change len = 5; exact hL5
          · intro i hi1 hi2; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hi2; omega
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact readWords_getElem s ptr len 0 (by omega)
            · exact readWords_getElem s ptr len 1 (by omega)
            · exact readWords_getElem s ptr len 2 (by omega)
            · exact readWords_getElem s ptr len 3 (by omega)
            · simp [htop_eq, hL5]
        rw [hu, if_pos (by omega : len ≤ 6), hws, hL5, show 32 * (6 - 5) = 32 by decide]
        refine ⟨?_, by rw [hB1, hB2, hB3, hB4]; simp only [Digit32.value, Nat.mul_zero, Nat.add_zero, hB0]; ring⟩
        calc 2 ^ 160 ≤ topLimb.toNat * 2 ^ 160 := htop160
          _ = topLimb.toNat * (2 ^ 128 * 2 ^ 32) := congrArg (topLimb.toNat * ·) ((congrArg (2 ^ ·) (by decide : 160 = 128 + 32)).trans (Nat.pow_add 2 128 32))
          _ ≤ (topLimb.toNat * 2 ^ 128 + (d 3).toNat * 2 ^ 96 + (d 2).toNat * 2 ^ 64 + (d 1).toNat * 2 ^ 32 + (d 0).toNat) * 2 ^ 32 := by
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact Nat.le_add_right _ _
      -- `len ≥ 6`: step `3892` (not taken) + load `d(len - 6)` (`3893..3894`)
      have hne5 : BitVec.ofNat 64 (len - 5) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : len - 5 < 2 ^ 64)] at this; omega
      have cb5 := w6_step_beq_ne (regions := regs) (by decide) .x2 .x0 _
        (w6_code_floatMath_at cfg 3892 33 rfl (by decide) _ rfl) u4 hu4_pc (by rw [hu4_x2, getReg_x0]; exact hne5)
      have cl5 := w6_step_ld (regions := regs) (by decide) .x4 .x3 _
        (w6_code_floatMath_at cfg 3893 34 rfl (by decide) _ rfl) (u4.setPC (pcAt 3893)) rfl
        (by rw [getReg_setPC, hu4_keep .x3 (by simp), hu3_keep .x3 (by simp), hu2_keep .x3 (by simp), hu1_keep .x3 (by simp), hsB_x3]; exact hptr_sub 5 (by omega) (by omega))
        (hrw_limb (len - 6) (by omega)) (val := d (len - 6)) (by simp [MachineState.getMem, hu4_mem, d])
      have co5 := w6_step_or (regions := regs) (by decide) .x12 .x12 .x4
        (w6_code_floatMath_at cfg 3894 35 rfl (by decide) _ rfl) (((u4.setPC (pcAt 3893)).setReg .x4 (d (len - 6))).setPC (pcAt 3894)) rfl
        (val := (d (len - 5) <<< 32) ||| d (len - 6))
        (by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu4_x12])
      have cU5 : Cps (w6Image cfg) regs sB (((u4.setReg .x4 (d (len - 6))).setReg .x12 ((d (len - 5) <<< 32) ||| d (len - 6))).setPC (pcAt 3895)) 19 19 :=
        cU4.trans (cps_finish (cps_chain (cps_chain cb5 cl5 rfl) co5 rfl)
          (by simp only [setPC_setReg_comm, setPC_overwrite]) rfl rfl)
      refine ⟨_, 19, 19, cU5, rfl, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
      · simp only [mem_setPC, mem_setReg_eq, hu4_mem]
      · rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide),
          hu4_keep .x15 (by simp), hu3_keep .x15 (by simp), hu2_keep .x15 (by simp), hu1_keep .x15 (by simp), hsB_x15]
      · rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide),
          hu4_keep .x14 (by simp), hu3_keep .x14 (by simp), hu2_keep .x14 (by simp), hu1_keep .x14 (by simp), hsB_x14]
      · intro r hr
        rw [getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide),
          getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide),
          hu4_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp),
          hu3_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp),
          hu2_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp),
          hu1_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp), hsB_orig r hr]
      · dsimp only
        rw [getReg_setPC, getReg_setPC, getReg_setPC,
          getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide),
          hu4_keep .x16 (by simp), hu3_keep .x16 (by simp), hu2_keep .x16 (by simp), hu1_x16,
          getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide),
          hu4_keep .x11 (by simp), hu3_x11, getReg_setReg_self _ _ (by decide)]
        have hu : u192 ((topLimb <<< 32) ||| d (len - 2)) ((d (len - 3) <<< 32) ||| d (len - 4)) ((d (len - 5) <<< 32) ||| d (len - 6)) =
            topLimb.toNat * 2 ^ 160 + (d (len - 2)).toNat * 2 ^ 128 + (d (len - 3)).toNat * 2 ^ 96 +
            (d (len - 4)).toNat * 2 ^ 64 + (d (len - 5)).toNat * 2 ^ 32 + (d (len - 6)).toNat := by
          unfold u192
          rw [hpack2 topLimb _ htop_lt (hd_lt _ (by omega)), hpack2 _ _ (hd_lt _ (by omega)) (hd_lt _ (by omega)),
            hpack2 _ _ (hd_lt _ (by omega)) (hd_lt _ (by omega))]
          simp only [hB1, hB2, hB3, hB4, hB5]; ring
        have hdrop6 : (Digit32Cell.words s ptr).drop (len - 6) =
            [d (len - 6), d (len - 5), d (len - 4), d (len - 3), d (len - 2), topLimb] := by
          apply List.ext_getElem
          · rw [List.length_drop, Digit32Cell.words, LimbMemory.readWords_length]; change len - (len - 6) = 6; omega
          · intro i hi1 hi2
            have hi6 : i < 6 := by simp at hi2; omega
            rw [List.getElem_drop]
            have hidx : len - 6 + i < len := by omega
            have hrw := readWords_getElem s ptr len (len - 6 + i) hidx
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrw
            · exact hrw.trans (by dsimp only [d]; rw [show len - 6 + 1 = len - 5 by omega]; rfl)
            · exact hrw.trans (by dsimp only [d]; rw [show len - 6 + 2 = len - 4 by omega]; rfl)
            · exact hrw.trans (by dsimp only [d]; rw [show len - 6 + 3 = len - 3 by omega]; rfl)
            · exact hrw.trans (by dsimp only [d]; rw [show len - 6 + 4 = len - 2 by omega]; rfl)
            · exact hrw.trans (by dsimp only [topLimb]; rw [show len - 6 + 5 = len - 1 by omega]; rfl)
        have hval_drop6 : Digit32.value ((Digit32Cell.words s ptr).drop (len - 6)) =
            topLimb.toNat * 2 ^ 160 + (d (len - 2)).toNat * 2 ^ 128 + (d (len - 3)).toNat * 2 ^ 96 +
            (d (len - 4)).toNat * 2 ^ 64 + (d (len - 5)).toNat * 2 ^ 32 + (d (len - 6)).toNat := by
          rw [hdrop6]; simp only [Digit32.value, Nat.mul_zero, Nat.add_zero, hB0, hB1, hB2, hB3, hB4, hB5]; ring
        have hlow_lt : Digit32.value ((Digit32Cell.words s ptr).take (len - 6)) < 2 ^ (32 * (len - 6)) := by
          have hd_tk : Digit32.Digits ((Digit32Cell.words s ptr).take (len - 6)) :=
            fun w hw => hvalid.digits w (List.mem_of_mem_take hw)
          have hl_tk : ((Digit32Cell.words s ptr).take (len - 6)).length = len - 6 := by
            rw [List.length_take, Digit32Cell.words, LimbMemory.readWords_length]; change min (len - 6) len = len - 6; omega
          simpa only [hl_tk] using digit32_value_lt_pow _ hd_tk
        have hdiv_eq : Digit32.value (Digit32Cell.words s ptr) / 2 ^ (32 * (len - 6)) =
            Digit32.value ((Digit32Cell.words s ptr).drop (len - 6)) := by
          rw [hdec_val (len - 6) (by omega), Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
        rw [hu]
        refine ⟨htop160.trans (by simp only [Nat.add_assoc]; exact Nat.le_add_right _ _), ?_⟩
        by_cases h6 : len = 6
        · rw [if_pos (by omega : len ≤ 6), h6]
          rw [h6] at hdiv_eq hval_drop6
          simp only [Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.div_one] at hdiv_eq ⊢
          rw [hdiv_eq, hval_drop6]
        · rw [if_neg (by omega : ¬ len ≤ 6), hdiv_eq, hval_drop6]
    obtain ⟨sN, stN, cyN, cN, hsN_pc, hsN_mem, hsN_x15, hsN_x14, hsN_orig, ⟨htop6_lo, htop6_eq⟩, hstN, hcyN⟩ := hpack
    -- Initialize `x5 := 0` at `3895`, then run `ext_clz_loop` (`3896..3905`)!
    have cInit5 := w6_step_addi (regions := regs) (by decide) .x5 .x0 _
      (w6_code_floatMath_at cfg 3895 36 rfl (by decide) _ rfl) sN hsN_pc (val := 0#64) rfl
    let top6 := u192 (sN.getReg .x16) (sN.getReg .x11) (sN.getReg .x12)
    change 2 ^ 160 ≤ top6 at htop6_lo
    change top6 = if len ≤ 6 then Digit32.value (Digit32Cell.words s ptr) * 2 ^ (32 * (6 - len))
      else Digit32.value (Digit32Cell.words s ptr) / 2 ^ (32 * (len - 6)) at htop6_eq
    -- Loop induction from `3896` with `rem = 32 - clz`!
    have hclz : ∀ (rem clz : Nat) (u : State),
        clz + rem = 32 →
        u.pc = pcAt 3896 →
        u.getReg .x5 = BitVec.ofNat 64 clz →
        u192 (u.getReg .x16) (u.getReg .x11) (u.getReg .x12) = top6 * 2 ^ clz →
        u192 (u.getReg .x16) (u.getReg .x11) (u.getReg .x12) < 2 ^ 192 →
        ∃ (v : State) (clz' sv cv : Nat),
          Cps (w6Image cfg) regs u v sv cv ∧
          v.pc = pcAt 3906 ∧
          v.mem = u.mem ∧
          (∀ r, r = .x1 ∨ r = .x14 ∨ r = .x15 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → v.getReg r = u.getReg r) ∧
          clz' ≤ 31 ∧
          v.getReg .x5 = BitVec.ofNat 64 clz' ∧
          2 ^ 63 ≤ (v.getReg .x16).toNat ∧
          u192 (v.getReg .x16) (v.getReg .x11) (v.getReg .x12) = top6 * 2 ^ clz' ∧
          sv ≤ 10 * rem + 1 ∧ cv ≤ 10 * rem + 1 := by
      intro rem
      induction rem with
      | zero =>
        intro clz u hsum hupc hx5 hu192 hlt192
        exfalso
        have h32 : clz = 32 := by omega
        have h192 : (2 : Nat) ^ 192 = 2 ^ 160 * 2 ^ 32 :=
          (congrArg (2 ^ ·) (by decide : 192 = 160 + 32)).trans (Nat.pow_add 2 160 32)
        have hge : 2 ^ 192 ≤ top6 * 2 ^ clz := by
          rw [h32, h192]
          exact Nat.mul_le_mul_right _ htop6_lo
        rw [hu192] at hlt192
        exact Nat.not_le_of_lt hlt192 hge
      | succ r ih =>
        intro clz u hsum hupc hx5 hu192 hlt192
        by_cases hbit : 2 ^ 63 ≤ (u.getReg .x16).toNat
        · have cDone := w6_step_blt_lt (regions := regs) (target := 3906) (by decide) .x16 .x0 _
            (w6_code_floatMath_at cfg 3896 37 rfl (by decide) _ rfl) u hupc
            (by rw [getReg_x0]; exact (word_slt_zero_iff _).mpr hbit) (by decide)
          exact ⟨u.setPC (pcAt 3906), clz, 1, 1, cDone, rfl, mem_setPC _ _, fun _ _ => getReg_setPC _ _ _, by omega, by rw [getReg_setPC]; exact hx5, by rw [getReg_setPC]; exact hbit, by simp only [getReg_setPC]; exact hu192, by omega, by omega⟩
        · have hlt63 : (u.getReg .x16).toNat < 2 ^ 63 := by omega
          have cNo := w6_step_blt_ge (regions := regs) (by decide) .x16 .x0 _
            (w6_code_floatMath_at cfg 3896 37 rfl (by decide) _ rfl) u hupc
            (by rw [getReg_x0]; exact (word_slt_zero_false_iff _).mpr hlt63)
          have cSh := w6_cps_alu_slice (regions := regs) (sf_38_8) (by decide)
            (w6_code_slice_floatMath cfg 38 8 (by decide) sf_38_8 sf_38_8_eq) (by decide) (u.setPC (pcAt 3897)) rfl
          have cJmp := w6_step_jal_x0 (regions := regs) (target := 3896) (by decide) _
            (w6_code_floatMath_at cfg 3905 46 rfl (by decide) _ rfl) ((execAluList (u.setPC (pcAt 3897)) sf_38_8).setPC (pcAt 3905)) rfl (by decide)
          let u' := (execAluList u (sf_38_8)).setPC (pcAt 3896)
          have cStep : Cps (w6Image cfg) regs u u' 10 10 :=
            cps_finish (cps_chain (cps_chain cNo cSh rfl) cJmp rfl)
              (by rw [execAluList_setPC_comm, setPC_overwrite, setPC_overwrite]) rfl rfl
          have hu'_mem : u'.mem = u.mem := by simp only [u', mem_setPC, mem_execAluList]
          have hu'_keep : ∀ reg, reg = .x1 ∨ reg = .x14 ∨ reg = .x15 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 →
              u'.getReg reg = u.getReg reg := fun reg hreg => by
            simp only [u', getReg_setPC]
            exact getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          have hu'_x5 : u'.getReg .x5 = BitVec.ofNat 64 (clz + 1) := by
            simp only [u', getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
            rw [hx5, signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add]
          have hu'_x16 : u'.getReg .x16 = (u.getReg .x16 <<< 1) ||| (u.getReg .x11 >>> 63) := by
            simp only [u', getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
          have hu'_x11 : u'.getReg .x11 = (u.getReg .x11 <<< 1) ||| (u.getReg .x12 >>> 63) := by
            simp only [u', getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
          have hu'_x12 : u'.getReg .x12 = u.getReg .x12 <<< 1 := by
            simp only [u', getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
          have hu'_192 : u192 (u'.getReg .x16) (u'.getReg .x11) (u'.getReg .x12) = top6 * 2 ^ (clz + 1) := by
            rw [hu'_x16, hu'_x11, hu'_x12]
            have hsh := u192_shl1 (u.getReg .x16) (u.getReg .x11) (u.getReg .x12)
            have hc0 : (u.getReg .x16 >>> 63).toNat = 0 := by rw [word_shr63_toNat]; exact Nat.div_eq_of_lt hlt63
            rw [hc0, Nat.zero_mul, Nat.zero_add, hu192] at hsh
            rw [hsh, pow_succ]; ring
          have hu'_lt : u192 (u'.getReg .x16) (u'.getReg .x11) (u'.getReg .x12) < 2 ^ 192 :=
            u192_lt _ _ _
          obtain ⟨v, clz', sv, cv, cRest, hv_pc, hv_mem, hv_keep, hclz', hv_x5, hv_b, hv_192, hsv, hcv⟩ :=
            ih (clz + 1) u' (by omega) rfl hu'_x5 hu'_192 hu'_lt
          exact ⟨v, clz', 10 + sv, 10 + cv, cStep.trans cRest, hv_pc, hv_mem.trans hu'_mem,
            fun reg hreg => (hv_keep reg hreg).trans (hu'_keep reg hreg), hclz', hv_x5, hv_b, hv_192, by omega, by omega⟩
    have hsN_lt192 : top6 < 2 ^ 192 := u192_lt _ _ _
    obtain ⟨v, clz', sv, cv, cClz, hv_pc, hv_mem, hv_keep, hclz', hv_x5, hv_b, hv_192, hsv, hcv⟩ :=
      hclz 32 0 ((sN.setReg .x5 0#64).setPC (pcAt 3896)) rfl rfl (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
        (by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x5 ≠ .x16), getReg_setReg_ne _ _ _ (by decide : Reg.x5 ≠ .x11), getReg_setReg_ne _ _ _ (by decide : Reg.x5 ≠ .x12), Nat.pow_zero, Nat.mul_one]; rfl)
        (by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x5 ≠ .x16), getReg_setReg_ne _ _ _ (by decide : Reg.x5 ≠ .x11), getReg_setReg_ne _ _ _ (by decide : Reg.x5 ≠ .x12)]; exact hsN_lt192)
    -- Epilogue `3906..3909` (4 ALU instrs) + `3910` (`JALR x0, x1, 0`)
    have cEpi := w6_cps_alu_slice (regions := regs) (sf_47_4) (by decide)
      (w6_code_slice_floatMath cfg 47 4 (by decide) sf_47_4 sf_47_4_eq) (by decide) v hv_pc
    have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x1
      (w6_code_floatMath_at cfg 3910 51 rfl (by decide) _ rfl) ((execAluList v sf_47_4).setPC (pcAt 3910)) rfl
      (by
        rw [getReg_setPC, getReg_execAluList_not_mem _ _ .x1 (by decide),
          hv_keep .x1 (Or.inl rfl), getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hsN_orig .x1 (Or.inl rfl), hx1])
      hret_even
    have cTot := (((c06.trans cN).trans cInit5).trans cClz).trans (cEpi.trans cRet)
    -- Final register values and real-number accuracy proof!
    let t := ((execAluList v (sf_47_4)).setPC (pcAt 3910)).setPC retPC
    have ht_x10 : t.getReg .x10 = v.getReg .x16 := by
      simp only [t, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
      rw [signExtend12_ofNat_small (by decide), BitVec.add_zero]
    have ht_x11 : t.getReg .x11 = v.getReg .x11 := by
      simp only [t, getReg_setPC]; exact getReg_execAluList_not_mem _ _ .x11 (by decide)
    have ht_x12 : t.getReg .x12 = v.getReg .x12 := by
      simp only [t, getReg_setPC]; exact getReg_execAluList_not_mem _ _ .x12 (by decide)
    have ht_x14 : t.getReg .x14 = (if Digit32Cell.value s ptr < 0 then 1#64 else 0#64) := by
      rw [show t.getReg .x14 = v.getReg .x14 from by simp only [t, getReg_setPC]; exact getReg_execAluList_not_mem _ _ .x14 (by decide)]
      rw [hv_keep .x14 (by simp), getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hsN_x14, hsgn_eq]
    have ht_x13_int : (t.getReg .x13).toInt = (32 * len : Int) - 192 - clz' := by
      have hv15 : v.getReg .x15 = BitVec.ofNat 64 len :=
        (hv_keep .x15 (by simp)).trans (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hsN_x15)
      have heq : t.getReg .x13 = ((BitVec.ofNat 64 len <<< 5) + signExtend12 (BitVec.ofNat 12 3904)) - BitVec.ofNat 64 clz' := by
        simp only [t, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
        rw [hv15, hv_x5]; rfl
      rw [heq]
      have hsh : (BitVec.ofNat 64 len <<< 5).toInt = (32 * len : Int) := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : len * 2 ^ 5 < 2 ^ 64), if_pos (by omega)]; push_cast; ring
      have hm192 : (signExtend12 (BitVec.ofNat 12 3904)).toInt = -192 := by decide
      have hclz_i : (BitVec.ofNat 64 clz').toInt = (clz' : Int) := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
      have hadd : ((BitVec.ofNat 64 len <<< 5) + signExtend12 (BitVec.ofNat 12 3904)).toInt = (32 * len : Int) - 192 := by
        rw [BitVec.toInt_add, hsh, hm192, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]; ring
      rw [BitVec.toInt_sub, hadd, hclz_i, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    refine ⟨t, _, _, cTot, rfl, ?_, ?_, ?_, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
    · simp only [t, mem_setPC, mem_execAluList]; rw [hv_mem]; exact hsN_mem
    · intro r hr
      simp only [t, getReg_setPC]
      rw [getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl | rfl <;> decide),
        hv_keep r (by rcases hr with rfl | rfl | rfl | rfl <;> simp),
        getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide),
        hsN_orig r hr]
    · rw [if_neg hval_ne0]
      dsimp only
      have hval_bds : (1 - (2 : ℝ) ^ (-160 : Int)) * (Digit32.value (Digit32Cell.words s ptr) : ℝ) ≤
            (u192 (t.getReg .x10) (t.getReg .x11) (t.getReg .x12) : ℝ) * (2 : ℝ) ^ (t.getReg .x13).toInt ∧
          (u192 (t.getReg .x10) (t.getReg .x11) (t.getReg .x12) : ℝ) * (2 : ℝ) ^ (t.getReg .x13).toInt ≤
            (Digit32.value (Digit32Cell.words s ptr) : ℝ) := by
        rw [ht_x10, ht_x11, ht_x12, hv_192, ht_x13_int]
        set mag := Digit32.value (Digit32Cell.words s ptr)
        have hcast : ((top6 * 2 ^ clz' : Nat) : ℝ) * (2 : ℝ) ^ ((32 * len : Int) - 192 - clz') =
            (top6 : ℝ) * (2 : ℝ) ^ ((32 * len : Int) - 192) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) clz',
            mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
          apply congrArg ((top6 : ℝ) * ·); apply congrArg ((2 : ℝ) ^ ·); omega
        rw [hcast]
        by_cases h6 : len ≤ 6
        · rw [if_pos h6] at htop6_eq
          rw [htop6_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← zpow_natCast (2 : ℝ) (32 * (6 - len)),
            mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
            show ((32 * (6 - len) : Nat) : Int) + ((32 * len : Int) - 192) = 0 by omega,
            zpow_zero, mul_one]
          have hnn : 0 ≤ (2 : ℝ) ^ (-160 : Int) * (mag : ℝ) :=
            mul_nonneg (zpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
          exact ⟨by linarith, le_rfl⟩
        · rw [if_neg h6] at htop6_eq
          have hexp : ((32 * len : Int) - 192) = ((32 * (len - 6) : Nat) : Int) := by omega
          rw [hexp, zpow_natCast, htop6_eq]
          have hdm := Nat.div_add_mod mag (2 ^ (32 * (len - 6)))
          have hml := Nat.mod_lt mag (Nat.pow_pos (n := 32 * (len - 6)) (by decide : 0 < 2))
          have hle_mag : (mag / 2 ^ (32 * (len - 6))) * 2 ^ (32 * (len - 6)) ≤ mag :=
            Nat.div_mul_le_self mag (2 ^ (32 * (len - 6)))
          have hgt_mag : mag ≤ (mag / 2 ^ (32 * (len - 6))) * 2 ^ (32 * (len - 6)) + 2 ^ (32 * (len - 6)) := by
            rw [Nat.mul_comm] at hdm; omega
          have hhi : ((mag / 2 ^ (32 * (len - 6)) : Nat) : ℝ) * (2 : ℝ) ^ (32 * (len - 6)) ≤ (mag : ℝ) := by
            have := (Nat.cast_le (α := ℝ)).mpr hle_mag
            simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
          have h1 : (mag : ℝ) - (2 : ℝ) ^ (32 * (len - 6)) ≤
              ((mag / 2 ^ (32 * (len - 6)) : Nat) : ℝ) * (2 : ℝ) ^ (32 * (len - 6)) := by
            have h := (Nat.cast_le (α := ℝ)).mpr hgt_mag
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
            linarith
          have h2 : (2 : ℝ) ^ (32 * (len - 6)) ≤ (2 : ℝ) ^ (-160 : Int) * (mag : ℝ) := by
            have ht6_ge : 2 ^ 160 ≤ mag / 2 ^ (32 * (len - 6)) := by rw [← htop6_eq]; exact htop6_lo
            have hmag_ge : 2 ^ 160 * 2 ^ (32 * (len - 6)) ≤ mag := (Nat.mul_le_mul_right _ ht6_ge).trans hle_mag
            have hmag_ge_r : (2 : ℝ) ^ (160 : Int) * (2 : ℝ) ^ (32 * (len - 6)) ≤ (mag : ℝ) := by
              have h := (Nat.cast_le (α := ℝ)).mpr hmag_ge
              simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) 160] using h
            have hmul := mul_le_mul_of_nonneg_left hmag_ge_r (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-160 : Int))
            rw [← mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), show (-160 : Int) + 160 = 0 from rfl, zpow_zero, one_mul] at hmul
            exact hmul
          exact ⟨by rw [sub_mul, one_mul]; exact (sub_le_sub_left h2 (mag : ℝ)).trans h1, hhi⟩
      have hexp_abs : |(t.getReg .x13).toInt| ≤ 2 ^ 26 := by
        rw [ht_x13_int, abs_le]
        have hlen_i : (len : Int) ≤ 2 ^ 20 := by exact_mod_cast hlen_bd
        have hclz_i : (clz' : Int) ≤ 31 := by exact_mod_cast hclz'
        have hlen_nn : (0 : Int) ≤ (len : Int) := Int.natCast_nonneg _
        have hclz_nn : (0 : Int) ≤ (clz' : Int) := Int.natCast_nonneg _
        constructor <;> linarith
      exact ⟨by rw [ht_x10]; exact hv_b, hexp_abs, ht_x14, hval_bds.1, hval_bds.2⟩

/-! ## Section 3: `w6_div192_to_128_at` (`LBL_fn_div192_to_128 = 3911`) -/

/-- Exact 128-step restoring division `fn_div192_to_128` (`LBL_fn_div192_to_128 = 3911`). -/
theorem w6_div192_to_128_at {cfg : W6Config} {regs : Option MemoryRegions}
    (s : State) (n2 n1 n0 d2 d1 d0 retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_div192_to_128)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hn2 : s.getReg .x10 = n2) (hn1 : s.getReg .x11 = n1) (hn0 : s.getReg .x12 = n0)
    (hd2 : s.getReg .x13 = d2) (hd1 : s.getReg .x14 = d1) (hd0 : s.getReg .x15 = d0)
    (hnorm_n : 2 ^ 63 ≤ n2.toNat) (hnorm_d : 2 ^ 63 ≤ d2.toNat) :
    let N := u192 n2 n1 n0
    let D := u192 d2 d1 d0
    ∃ t steps cycles,
      Cps (w6Image cfg) regs s t steps cycles ∧
      t.pc = retPC ∧
      t.mem = s.mem ∧
      (∀ r, r = .x1 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      u128 (t.getReg .x10) (t.getReg .x11) = (2 ^ 128 * (N / 2)) / D ∧
      2 ^ 126 ≤ u128 (t.getReg .x10) (t.getReg .x11) ∧
      ((2 : ℝ) ^ 127 * (N : ℝ)) / (D : ℝ) - 2 ≤ (u128 (t.getReg .x10) (t.getReg .x11) : ℝ) ∧
      (u128 (t.getReg .x10) (t.getReg .x11) : ℝ) ≤ ((2 : ℝ) ^ 127 * (N : ℝ)) / (D : ℝ) ∧
      steps ≤ 4200 ∧ cycles ≤ 4200 := by
  let N := u192 n2 n1 n0
  let D := u192 d2 d1 d0
  have hN_lo : 2 ^ 191 ≤ N := by unfold N u192; nlinarith
  have hN_hi : N < 2 ^ 192 := by unfold N u192; have := n2.isLt; have := n1.isLt; have := n0.isLt; omega
  have hD_lo : 2 ^ 191 ≤ D := by unfold D u192; nlinarith
  have hD_hi : D < 2 ^ 192 := by unfold D u192; have := d2.isLt; have := d1.isLt; have := d0.isLt; omega
  -- Init slice `3911..3920` (`off 52..61`, 10 ALU instrs)
  have cInit := w6_cps_alu_slice (regions := regs) (sf_52_10) (by decide)
    (w6_code_slice_floatMath cfg 52 10 (by decide) sf_52_10 sf_52_10_eq) (by decide) s hpc
  let s0 := (execAluList s (sf_52_10)).setPC (pcAt 3921)
  have hs0_mem : s0.mem = s.mem := by simp only [s0, mem_setPC, mem_execAluList]
  have hs0_keep : ∀ r, r = .x1 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → s0.getReg r = s.getReg r := fun r hr => by
    simp only [s0, getReg_setPC]
    exact getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hs0_r : u192 (s0.getReg .x2) (s0.getReg .x3) (s0.getReg .x4) = N / 2 := by
    have h2 : s0.getReg .x2 = n2 >>> 1 := by
      simp only [s0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
      rw [hn2]; rfl
    have h3 : s0.getReg .x3 = (n1 >>> 1) ||| (n2 <<< 63) := by
      simp only [s0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
      rw [hn1, hn2]; rfl
    have h4 : s0.getReg .x4 = (n0 >>> 1) ||| (n1 <<< 63) := by
      simp only [s0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
      rw [hn0, hn1]; rfl
    rw [h2, h3, h4]; exact u192_shr1 n2 n1 n0
  have hs0_q : u128 (s0.getReg .x10) (s0.getReg .x11) = 0 := by
    have h10 : s0.getReg .x10 = 0#64 := by
      simp only [s0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
      rfl
    have h11 : s0.getReg .x11 = 0#64 := by
      simp only [s0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
      rfl
    rw [h10, h11]; rfl
  have hs0_cnt : s0.getReg .x16 = BitVec.ofNat 64 128 := by
    simp only [s0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
  -- Loop induction: `rem` iterations left (`rem = 128 - k`, `1 ≤ rem ≤ 128`)!
  have hloop : ∀ (rem k : Nat) (u : State),
      k + rem = 128 → 1 ≤ rem →
      u.pc = pcAt 3921 →
      u.getReg .x16 = BitVec.ofNat 64 rem →
      u.getReg .x13 = d2 → u.getReg .x14 = d1 → u.getReg .x15 = d0 →
      2 ^ k * (N / 2) = u128 (u.getReg .x10) (u.getReg .x11) * D + u192 (u.getReg .x2) (u.getReg .x3) (u.getReg .x4) →
      u192 (u.getReg .x2) (u.getReg .x3) (u.getReg .x4) < D →
      ∃ v sv cv,
        Cps (w6Image cfg) regs u v sv cv ∧
        v.pc = pcAt 3951 ∧
        v.mem = u.mem ∧
        (∀ r, r = .x1 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → v.getReg r = u.getReg r) ∧
        2 ^ 128 * (N / 2) = u128 (v.getReg .x10) (v.getReg .x11) * D + u192 (v.getReg .x2) (v.getReg .x3) (v.getReg .x4) ∧
        u192 (v.getReg .x2) (v.getReg .x3) (v.getReg .x4) < D ∧
        sv ≤ 30 * rem ∧ cv ≤ 30 * rem := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1; omega
    | succ r ih =>
      intro k u hsum _ hupc hx16 hu13 hu14 hu15 hinv hrlt
      -- `q < 2^k ≤ 2^127` so `q_hi < 2^63`!
      have hq_lt : u128 (u.getReg .x10) (u.getReg .x11) < 2 ^ 127 := by
        have h1 : u128 (u.getReg .x10) (u.getReg .x11) * D ≤ 2 ^ k * (N / 2) := by omega
        have h2 : 2 ^ k * (N / 2) < 2 ^ 127 * D := by
          have hk127 : 2 ^ k ≤ 2 ^ 127 := Nat.pow_le_pow_right (by decide) (by omega)
          have hN2 : N / 2 < D := by omega
          have := Nat.mul_lt_mul_of_pos_left hN2 (by positivity : 0 < 2 ^ k)
          have := Nat.mul_le_mul_right D hk127
          omega
        nlinarith
      have hqhi_lt : (u.getReg .x10).toNat < 2 ^ 63 := by unfold u128 at hq_lt; omega
      -- Step 1 (`3921..3932`, 12 ALU instrs): shift `r` and `q` left 1
      have cSh := w6_cps_alu_slice (regions := regs) (sf_62_12) (by decide)
        (w6_code_slice_floatMath cfg 62 12 (by decide) sf_62_12 sf_62_12_eq) (by decide) u hupc
      let u1 := (execAluList u (sf_62_12)).setPC (pcAt 3933)
      have hu1_mem : u1.mem = u.mem := by simp only [u1, mem_setPC, mem_execAluList]
      have hu1_keep : ∀ reg, reg = .x1 ∨ reg = .x13 ∨ reg = .x14 ∨ reg = .x15 ∨ reg = .x16 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 →
          u1.getReg reg = u.getReg reg := fun reg hreg => by
        simp only [u1, getReg_setPC]
        exact getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hu1_r17 : (u1.getReg .x17).toNat * 2 ^ 192 + u192 (u1.getReg .x2) (u1.getReg .x3) (u1.getReg .x4) =
          2 * u192 (u.getReg .x2) (u.getReg .x3) (u.getReg .x4) := by
        have h17 : u1.getReg .x17 = u.getReg .x2 >>> 63 := by
          simp only [u1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
        have h2 : u1.getReg .x2 = (u.getReg .x2 <<< 1) ||| (u.getReg .x3 >>> 63) := by
          simp only [u1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
        have h3 : u1.getReg .x3 = (u.getReg .x3 <<< 1) ||| (u.getReg .x4 >>> 63) := by
          simp only [u1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
        have h4 : u1.getReg .x4 = u.getReg .x4 <<< 1 := by
          simp only [u1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
        rw [h17, h2, h3, h4]; exact u192_shl1 _ _ _
      have hu1_17_le : (u1.getReg .x17).toNat ≤ 1 := by
        have h17 : u1.getReg .x17 = u.getReg .x2 >>> 63 := by
          simp only [u1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
        rw [h17, word_shr63_toNat]; have := (u.getReg .x2).isLt; omega
      have hu1_q : u128 (u1.getReg .x10) (u1.getReg .x11) = 2 * u128 (u.getReg .x10) (u.getReg .x11) := by
        have h10 : u1.getReg .x10 = (u.getReg .x10 <<< 1) ||| (u.getReg .x11 >>> 63) := by
          simp only [u1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
        have h11 : u1.getReg .x11 = u.getReg .x11 <<< 1 := by
          simp only [u1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
        rw [h10, h11]; exact u128_shl1_of_lt _ _ hqhi_lt
      have hu1_qlo_even : (u1.getReg .x11).toNat % 2 = 0 := by
        have h11 : u1.getReg .x11 = u.getReg .x11 <<< 1 := by
          simp only [u1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
        rw [h11, word_shl1_toNat]; omega
      -- Step 2 (`3933..3948`): compare `R' = (x17, r2, r1, r0)` against `D = (0, d2, d1, d0)` and conditionally subtract!
      let R' := (u1.getReg .x17).toNat * 2 ^ 192 + u192 (u1.getReg .x2) (u1.getReg .x3) (u1.getReg .x4)
      have hcmp : ∃ u2 s2 c2,
          Cps (w6Image cfg) regs u1 u2 s2 c2 ∧
          u2.pc = pcAt 3949 ∧
          u2.mem = u.mem ∧
          (∀ reg, reg = .x1 ∨ reg = .x13 ∨ reg = .x14 ∨ reg = .x15 ∨ reg = .x16 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 →
            u2.getReg reg = u.getReg reg) ∧
          2 ^ (k + 1) * (N / 2) = u128 (u2.getReg .x10) (u2.getReg .x11) * D + u192 (u2.getReg .x2) (u2.getReg .x3) (u2.getReg .x4) ∧
          u192 (u2.getReg .x2) (u2.getReg .x3) (u2.getReg .x4) < D ∧
          s2 ≤ 16 ∧ c2 ≤ 16 := by
        have hu1_13 : u1.getReg .x13 = d2 := (hu1_keep .x13 (by simp)).trans hu13
        have hu1_14 : u1.getReg .x14 = d1 := (hu1_keep .x14 (by simp)).trans hu14
        have hu1_15 : u1.getReg .x15 = d0 := (hu1_keep .x15 (by simp)).trans hu15
        -- Helper: subtract block (`3939..3948`, 10 ALU instrs) when `R' ≥ D`!
        have hsub_block : ∀ (uS : State), uS.pc = pcAt 3939 → uS.regs = u1.regs → uS.mem = u1.mem → D ≤ R' →
            ∃ u2, Cps (w6Image cfg) regs uS u2 10 10 ∧ u2.pc = pcAt 3949 ∧ u2.mem = u.mem ∧
              (∀ reg, reg = .x1 ∨ reg = .x13 ∨ reg = .x14 ∨ reg = .x15 ∨ reg = .x16 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 →
                u2.getReg reg = u.getReg reg) ∧
              2 ^ (k + 1) * (N / 2) = u128 (u2.getReg .x10) (u2.getReg .x11) * D + u192 (u2.getReg .x2) (u2.getReg .x3) (u2.getReg .x4) ∧
              u192 (u2.getReg .x2) (u2.getReg .x3) (u2.getReg .x4) < D := by
          intro uS hSpc hSreg hSmem hDR
          have huS_reg : ∀ r, uS.getReg r = u1.getReg r := fun r => by simp only [MachineState.getReg, hSreg]
          have cSub := w6_cps_alu_slice (regions := regs) (sf_80_10) (by decide)
            (w6_code_slice_floatMath cfg 80 10 (by decide) sf_80_10 sf_80_10_eq) (by decide) uS hSpc
          let u2 := (execAluList uS (sf_80_10)).setPC (pcAt 3949)
          have hu2_r : u192 (u2.getReg .x2) (u2.getReg .x3) (u2.getReg .x4) = R' - D := by
            have hsub := u192_sub_exact (u1.getReg .x17).toNat (u1.getReg .x2) (u1.getReg .x3) (u1.getReg .x4) d2 d1 d0
              hu1_17_le hDR (by omega)
            have h2 : u2.getReg .x2 = (u1.getReg .x2 - d2) - ((if BitVec.ult (u1.getReg .x3) d1 then 1#64 else 0#64) +
                (if BitVec.ult (u1.getReg .x3 - d1) (if BitVec.ult (u1.getReg .x4) d0 then 1#64 else 0#64) then 1#64 else 0#64)) := by
              simp only [u2, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
              rw [huS_reg .x2, huS_reg .x3, huS_reg .x4, huS_reg .x13, huS_reg .x14, huS_reg .x15, hu1_13, hu1_14, hu1_15]
            have h3 : u2.getReg .x3 = (u1.getReg .x3 - d1) - (if BitVec.ult (u1.getReg .x4) d0 then 1#64 else 0#64) := by
              simp only [u2, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
              rw [huS_reg .x3, huS_reg .x4, huS_reg .x14, huS_reg .x15, hu1_14, hu1_15]
            have h4 : u2.getReg .x4 = u1.getReg .x4 - d0 := by
              simp only [u2, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
              rw [huS_reg .x4, huS_reg .x15, hu1_15]
            rw [h2, h3, h4]; exact hsub
          have hu2_q : u128 (u2.getReg .x10) (u2.getReg .x11) = u128 (u1.getReg .x10) (u1.getReg .x11) + 1 := by
            have h10 : u2.getReg .x10 = u1.getReg .x10 := by
              simp only [u2, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ .x10 (by decide), huS_reg]
            have h11 : u2.getReg .x11 = u1.getReg .x11 ||| 1#64 := by
              simp only [u2, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
              rw [huS_reg .x11, signExtend12_ofNat_small (by decide)]
            have hand : u1.getReg .x11 &&& 1#64 = 0#64 := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_zero]
              change (u1.getReg .x11).toNat &&& 1 = 0; rw [Nat.and_one_is_mod]; exact hu1_qlo_even
            unfold u128; rw [h10, h11, word_or_disjoint_toNat hand]; simp; ring
          refine ⟨u2, cSub, rfl, by simp only [u2, mem_setPC, mem_execAluList, hSmem, hu1_mem], ?_, ?_, ?_⟩
          · intro reg hreg; simp only [u2, getReg_setPC]
            rw [getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
              huS_reg, hu1_keep reg hreg]
          · have hR'_eq : R' = 2 * u192 (u.getReg .x2) (u.getReg .x3) (u.getReg .x4) := hu1_r17
            rw [hu2_q, hu2_r, hu1_q, hR'_eq, pow_succ', mul_assoc, hinv]
            rw [hR'_eq] at hDR; zify [hDR]; ring
          · rw [hu2_r]; omega
        -- Now walk the 6-branch unsigned 193-bit comparison `3933..3938`!
        by_cases h17 : u1.getReg .x17 ≠ 0#64
        · have cb := w6_step_bne_ne (regions := regs) (target := 3939) (by decide) .x17 .x0 _
            (w6_code_floatMath_at cfg 3933 74 rfl (by decide) _ rfl) u1 rfl (by rw [getReg_x0]; exact h17) (by decide)
          have h17_1 : (u1.getReg .x17).toNat = 1 := by
            have hnz : (u1.getReg .x17).toNat ≠ 0 := fun h => h17 (BitVec.eq_of_toNat_eq (by simpa using h))
            omega
          obtain ⟨u2, cSub, h1, h2, h3, h4, h5⟩ := hsub_block (u1.setPC (pcAt 3939)) rfl (by simp [MachineState.setPC]) (mem_setPC _ _) (by unfold R'; rw [h17_1]; omega)
          exact ⟨u2, _, _, cb.trans cSub, h1, h2, h3, h4, h5, by omega, by omega⟩
        · push_neg at h17
          have h17_0 : (u1.getReg .x17).toNat = 0 := by rw [h17]; rfl
          have cb0 := w6_step_bne_eq (regions := regs) (by decide) .x17 .x0 _
            (w6_code_floatMath_at cfg 3933 74 rfl (by decide) _ rfl) u1 rfl (by rw [getReg_x0]; exact h17)
          by_cases h2lt : (u1.getReg .x2).toNat < d2.toNat
          · have cb1 := w6_step_bltu_lt (regions := regs) (target := 3949) (by decide) .x2 .x13 _
              (w6_code_floatMath_at cfg 3934 75 rfl (by decide) _ rfl) (u1.setPC (pcAt 3934)) rfl
              (by simp only [getReg_setPC, hu1_13]; exact BitVec.ult_iff_toNat_lt.mpr h2lt) (by decide)
            have hr_ltD : u192 (u1.getReg .x2) (u1.getReg .x3) (u1.getReg .x4) < D := by
              unfold D u192; have := (u1.getReg .x3).isLt; have := (u1.getReg .x4).isLt; omega
            refine ⟨_, _, _, cb0.trans cb1, rfl, by simp only [mem_setPC]; exact hu1_mem, by intro reg hreg; simp only [getReg_setPC]; exact hu1_keep reg hreg, ?_, by simp only [getReg_setPC]; exact hr_ltD, by omega, by omega⟩
            simp only [getReg_setPC, hu1_q]
            have hR0 : u192 (u1.getReg .x2) (u1.getReg .x3) (u1.getReg .x4) = 2 * u192 (u.getReg .x2) (u.getReg .x3) (u.getReg .x4) := by
              simpa [h17_0] using hu1_r17
            rw [hR0, pow_succ', mul_assoc, hinv]; ring
          · have cb1 := w6_step_bltu_ge (regions := regs) (by decide) .x2 .x13 _
              (w6_code_floatMath_at cfg 3934 75 rfl (by decide) _ rfl) (u1.setPC (pcAt 3934)) rfl
              (by simp only [getReg_setPC, hu1_13]; exact Bool.eq_false_iff.mpr (fun hc => h2lt (BitVec.ult_iff_toNat_lt.mp hc)))
            by_cases h2ne : u1.getReg .x2 ≠ d2
            · have h2gt : d2.toNat < (u1.getReg .x2).toNat := by
                have : (u1.getReg .x2).toNat ≠ d2.toNat := fun h => h2ne (BitVec.eq_of_toNat_eq h)
                omega
              have cb2 := w6_step_bne_ne (regions := regs) (target := 3939) (by decide) .x2 .x13 _
                (w6_code_floatMath_at cfg 3935 76 rfl (by decide) _ rfl) ((u1.setPC (pcAt 3934)).setPC (pcAt 3935)) rfl
                (by simp only [getReg_setPC, hu1_13]; exact h2ne) (by decide)
              have hDR : D ≤ R' := by unfold D R' u192; have := d1.isLt; have := d0.isLt; omega
              obtain ⟨u2, cSub, h1, h2, h3, h4, h5⟩ := hsub_block (((u1.setPC (pcAt 3934)).setPC (pcAt 3935)).setPC (pcAt 3939)) rfl (by simp [MachineState.setPC]) (by simp only [mem_setPC]) hDR
              exact ⟨u2, _, _, ((cb0.trans cb1).trans cb2).trans cSub, h1, h2, h3, h4, h5, by omega, by omega⟩
            · push_neg at h2ne
              have cb2 := w6_step_bne_eq (regions := regs) (by decide) .x2 .x13 _
                (w6_code_floatMath_at cfg 3935 76 rfl (by decide) _ rfl) ((u1.setPC (pcAt 3934)).setPC (pcAt 3935)) rfl
                (by simp only [getReg_setPC, hu1_13]; exact h2ne)
              by_cases h3lt : (u1.getReg .x3).toNat < d1.toNat
              · have cb3 := w6_step_bltu_lt (regions := regs) (target := 3949) (by decide) .x3 .x14 _
                  (w6_code_floatMath_at cfg 3936 77 rfl (by decide) _ rfl) (((u1.setPC (pcAt 3934)).setPC (pcAt 3935)).setPC (pcAt 3936)) rfl
                  (by simp only [getReg_setPC, hu1_14]; exact BitVec.ult_iff_toNat_lt.mpr h3lt) (by decide)
                have hr_ltD : u192 (u1.getReg .x2) (u1.getReg .x3) (u1.getReg .x4) < D := by
                  unfold D u192; rw [h2ne]; have := (u1.getReg .x4).isLt; omega
                refine ⟨_, _, _, ((cb0.trans cb1).trans cb2).trans cb3, rfl, by simp only [mem_setPC]; exact hu1_mem, by intro reg hreg; simp only [getReg_setPC]; exact hu1_keep reg hreg, ?_, by simp only [getReg_setPC]; exact hr_ltD, by omega, by omega⟩
                simp only [getReg_setPC, hu1_q]
                have hR0 : u192 (u1.getReg .x2) (u1.getReg .x3) (u1.getReg .x4) = 2 * u192 (u.getReg .x2) (u.getReg .x3) (u.getReg .x4) := by
                  simpa [h17_0] using hu1_r17
                rw [hR0, pow_succ', mul_assoc, hinv]; ring
              · have cb3 := w6_step_bltu_ge (regions := regs) (by decide) .x3 .x14 _
                  (w6_code_floatMath_at cfg 3936 77 rfl (by decide) _ rfl) (((u1.setPC (pcAt 3934)).setPC (pcAt 3935)).setPC (pcAt 3936)) rfl
                  (by simp only [getReg_setPC, hu1_14]; exact Bool.eq_false_iff.mpr (fun hc => h3lt (BitVec.ult_iff_toNat_lt.mp hc)))
                by_cases h3ne : u1.getReg .x3 ≠ d1
                · have h3gt : d1.toNat < (u1.getReg .x3).toNat := by
                    have : (u1.getReg .x3).toNat ≠ d1.toNat := fun h => h3ne (BitVec.eq_of_toNat_eq h)
                    omega
                  have cb4 := w6_step_bne_ne (regions := regs) (target := 3939) (by decide) .x3 .x14 _
                    (w6_code_floatMath_at cfg 3937 78 rfl (by decide) _ rfl) ((((u1.setPC (pcAt 3934)).setPC (pcAt 3935)).setPC (pcAt 3936)).setPC (pcAt 3937)) rfl
                    (by simp only [getReg_setPC, hu1_14]; exact h3ne) (by decide)
                  have hDR : D ≤ R' := by unfold D R' u192; rw [h2ne]; have := d0.isLt; omega
                  obtain ⟨u2, cSub, h1, h2, h3, h4, h5⟩ := hsub_block (((((u1.setPC (pcAt 3934)).setPC (pcAt 3935)).setPC (pcAt 3936)).setPC (pcAt 3937)).setPC (pcAt 3939)) rfl (by simp [MachineState.setPC]) (by simp only [mem_setPC]) hDR
                  exact ⟨u2, _, _, ((((cb0.trans cb1).trans cb2).trans cb3).trans cb4).trans cSub, h1, h2, h3, h4, h5, by omega, by omega⟩
                · push_neg at h3ne
                  have cb4 := w6_step_bne_eq (regions := regs) (by decide) .x3 .x14 _
                    (w6_code_floatMath_at cfg 3937 78 rfl (by decide) _ rfl) ((((u1.setPC (pcAt 3934)).setPC (pcAt 3935)).setPC (pcAt 3936)).setPC (pcAt 3937)) rfl
                    (by simp only [getReg_setPC, hu1_14]; exact h3ne)
                  by_cases h4lt : (u1.getReg .x4).toNat < d0.toNat
                  · have cb5 := w6_step_bltu_lt (regions := regs) (target := 3949) (by decide) .x4 .x15 _
                      (w6_code_floatMath_at cfg 3938 79 rfl (by decide) _ rfl) (((((u1.setPC (pcAt 3934)).setPC (pcAt 3935)).setPC (pcAt 3936)).setPC (pcAt 3937)).setPC (pcAt 3938)) rfl
                      (by simp only [getReg_setPC, hu1_15]; exact BitVec.ult_iff_toNat_lt.mpr h4lt) (by decide)
                    have hr_ltD : u192 (u1.getReg .x2) (u1.getReg .x3) (u1.getReg .x4) < D := by
                      unfold D u192; rw [h2ne, h3ne]; omega
                    refine ⟨_, _, _, ((((cb0.trans cb1).trans cb2).trans cb3).trans cb4).trans cb5, rfl, by simp only [mem_setPC]; exact hu1_mem, by intro reg hreg; simp only [getReg_setPC]; exact hu1_keep reg hreg, ?_, by simp only [getReg_setPC]; exact hr_ltD, by omega, by omega⟩
                    simp only [getReg_setPC, hu1_q]
                    have hR0 : u192 (u1.getReg .x2) (u1.getReg .x3) (u1.getReg .x4) = 2 * u192 (u.getReg .x2) (u.getReg .x3) (u.getReg .x4) := by
                      simpa [h17_0] using hu1_r17
                    rw [hR0, pow_succ', mul_assoc, hinv]; ring
                  · have cb5 := w6_step_bltu_ge (regions := regs) (by decide) .x4 .x15 _
                      (w6_code_floatMath_at cfg 3938 79 rfl (by decide) _ rfl) (((((u1.setPC (pcAt 3934)).setPC (pcAt 3935)).setPC (pcAt 3936)).setPC (pcAt 3937)).setPC (pcAt 3938)) rfl
                      (by simp only [getReg_setPC, hu1_15]; exact Bool.eq_false_iff.mpr (fun hc => h4lt (BitVec.ult_iff_toNat_lt.mp hc)))
                    have hDR : D ≤ R' := by unfold D R' u192; rw [h2ne, h3ne]; omega
                    obtain ⟨u2, cSub, h1, h2, h3, h4, h5⟩ := hsub_block ((((((u1.setPC (pcAt 3934)).setPC (pcAt 3935)).setPC (pcAt 3936)).setPC (pcAt 3937)).setPC (pcAt 3938)).setPC (pcAt 3939)) rfl (by simp [MachineState.setPC]) (by simp only [mem_setPC]) hDR
                    exact ⟨u2, _, _, (((((cb0.trans cb1).trans cb2).trans cb3).trans cb4).trans cb5).trans cSub, h1, h2, h3, h4, h5, by omega, by omega⟩
      obtain ⟨u2, s2, c2, cCmp, hu2_pc, hu2_mem, hu2_keep, hu2_inv, hu2_rlt, hs2, hc2⟩ := hcmp
      -- Decrement `x16` (`3949`) and branch (`3950`)
      have hdec_r : BitVec.ofNat 64 (r + 1) + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 r := by
        apply BitVec.eq_of_toNat_eq
        have hm1 : (signExtend12 (BitVec.ofNat 12 4095)).toNat = 2 ^ 64 - 1 := by decide
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, Nat.mod_eq_of_lt (by omega : r + 1 < 2 ^ 64),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]
        have : r + 1 + (2 ^ 64 - 1) = r + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have cDec := w6_step_addi (regions := regs) (by decide) .x16 .x16 _
        (w6_code_floatMath_at cfg 3949 90 rfl (by decide) _ rfl) u2 hu2_pc
        (val := BitVec.ofNat 64 r) (by rw [hu2_keep .x16 (by simp), hx16]; exact hdec_r)
      cases r with
      | zero =>
        have cEnd := w6_step_bne_eq (regions := regs) (by decide) .x16 .x0 _
          (w6_code_floatMath_at cfg 3950 91 rfl (by decide) _ rfl) ((u2.setReg .x16 (BitVec.ofNat 64 0)).setPC (pcAt 3950)) rfl
          (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; rfl)
        have hk128 : k + 1 = 128 := by omega
        refine ⟨_, _, _, ((cSh.trans cCmp).trans cDec).trans cEnd, rfl, ?_, ?_, ?_, ?_, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
        · simp only [mem_setPC, mem_setReg_eq, hu2_mem]
        · intro reg hreg
          rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
            hu2_keep reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
        · rw [← hk128]
          simpa only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte] using hu2_inv
        · simpa only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte] using hu2_rlt
      | succ r' =>
        have hne0 : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : r' + 1 < 2 ^ 64)] at this; omega
        have cBack := w6_step_bne_ne (regions := regs) (target := 3921) (by decide) .x16 .x0 _
          (w6_code_floatMath_at cfg 3950 91 rfl (by decide) _ rfl) ((u2.setReg .x16 (BitVec.ofNat 64 (r' + 1))).setPC (pcAt 3950)) rfl
          (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), getReg_x0]; exact hne0) (by decide)
        obtain ⟨v, sv, cv, cRest, hv_pc, hv_mem, hv_keep, hv_inv, hv_rlt, hsv, hcv⟩ :=
          ih (k + 1) (((u2.setReg .x16 (BitVec.ofNat 64 (r' + 1))).setPC (pcAt 3950)).setPC (pcAt 3921)) (by omega) (by omega) rfl (by rw [getReg_setPC, getReg_setPC, getReg_setReg_self _ _ (by decide)])
            (by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hu2_keep .x13 (by simp), hu13])
            (by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hu2_keep .x14 (by simp), hu14])
            (by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hu2_keep .x15 (by simp), hu15])
            (by simpa only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte] using hu2_inv)
            (by simpa only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte] using hu2_rlt)
        refine ⟨v, _, _, (((cSh.trans cCmp).trans cDec).trans cBack).trans cRest, hv_pc, ?_, ?_, hv_inv, hv_rlt, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
        · rw [hv_mem]; simp only [mem_setPC, mem_setReg_eq, hu2_mem]
        · intro reg hreg
          rw [hv_keep reg hreg, getReg_setPC, getReg_setPC,
            getReg_setReg_ne _ _ _ (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
            hu2_keep reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
  obtain ⟨v, sv, cv, cLoop, hv_pc, hv_mem, hv_keep, hv_inv, hv_rlt, hsv, hcv⟩ :=
    hloop 128 0 s0 rfl (by decide) rfl hs0_cnt
      ((hs0_keep .x13 (by simp)).trans hd2) ((hs0_keep .x14 (by simp)).trans hd1) ((hs0_keep .x15 (by simp)).trans hd0)
      (by rw [hs0_q, hs0_r]; simp) (by rw [hs0_r]; omega)
  have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x1
    (w6_code_floatMath_at cfg 3951 92 rfl (by decide) _ rfl) v hv_pc
    ((hv_keep .x1 (Or.inl rfl)).trans ((hs0_keep .x1 (Or.inl rfl)).trans hx1)) hret_even
  have hq_exact : u128 (v.getReg .x10) (v.getReg .x11) = (2 ^ 128 * (N / 2)) / D := by
    rw [hv_inv, Nat.mul_comm _ D, Nat.mul_add_div (by omega : 0 < D), Nat.div_eq_of_lt hv_rlt, Nat.add_zero]
  have hq_ge : 2 ^ 126 ≤ u128 (v.getReg .x10) (v.getReg .x11) := by
    rw [hq_exact]
    have h1 : 2 ^ 126 * D ≤ 2 ^ 126 * 2 ^ 192 := Nat.mul_le_mul_left _ hD_hi.le
    have h2 : 2 ^ 128 * 2 ^ 190 ≤ 2 ^ 128 * (N / 2) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 ^ 126 * 2 ^ 192 = 2 ^ 128 * 2 ^ 190 := by norm_num
    exact (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by omega)
  have hq_bounds : ((2 : ℝ) ^ 127 * (N : ℝ)) / (D : ℝ) - 2 ≤ (u128 (v.getReg .x10) (v.getReg .x11) : ℝ) ∧
      (u128 (v.getReg .x10) (v.getReg .x11) : ℝ) ≤ ((2 : ℝ) ^ 127 * (N : ℝ)) / (D : ℝ) := by
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_2 : 2 * (N / 2) ≤ N ∧ N ≤ 2 * (N / 2) + 1 := ⟨Nat.mul_div_le N 2, by omega⟩
    have hlo_nat : 2 ^ 127 * N ≤ u128 (v.getReg .x10) (v.getReg .x11) * D + 2 * D := by
      have : 2 ^ 128 * (N / 2) = 2 ^ 127 * (2 * (N / 2)) := by ring
      omega
    have hhi_nat : u128 (v.getReg .x10) (v.getReg .x11) * D ≤ 2 ^ 127 * N := by
      have h1 : 2 ^ 128 * (N / 2) = 2 ^ 127 * (2 * (N / 2)) := by ring
      have h2 : 2 ^ 127 * (2 * (N / 2)) ≤ 2 ^ 127 * N := Nat.mul_le_mul_left _ hN_2.1
      omega
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ hDpos]
      have : (2 : ℝ) ^ 127 * (N : ℝ) ≤ (u128 (v.getReg .x10) (v.getReg .x11) : ℝ) * (D : ℝ) + 2 * (D : ℝ) := by
        exact_mod_cast hlo_nat
      linarith
    · rw [le_div_iff₀ hDpos]; exact_mod_cast hhi_nat
  refine ⟨_, _, _, (cInit.trans cLoop).trans cRet, rfl, by simp only [mem_setPC]; exact hv_mem.trans hs0_mem,
    fun r hr => by rw [getReg_setPC]; exact (hv_keep r hr).trans (hs0_keep r hr), by simp only [getReg_setPC]; exact hq_exact, by simp only [getReg_setPC]; exact hq_ge, by simp only [getReg_setPC]; exact hq_bounds.1, by simp only [getReg_setPC]; exact hq_bounds.2, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩

/-! ## Section 4: `w6_f64_mul_at` (`3952`) and `w6_f64_pow_at` (`3960`) -/

/-- Exact normalized 64-bit float multiply `fn_f64_mul` (`LBL_fn_f64_mul = 3952`). -/
theorem w6_f64_mul_at {cfg : W6Config} {regs : Option MemoryRegions}
    (s : State) (m1 e1 m2 e2 retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_f64_mul)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hm1_r : s.getReg .x10 = m1) (he1_r : s.getReg .x11 = e1)
    (hm2_r : s.getReg .x12 = m2) (he2_r : s.getReg .x13 = e2)
    (hm1 : 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ^ 63 ≤ m2.toNat)
    (he1 : |e1.toInt| ≤ 2 ^ 50) (he2 : |e2.toInt| ≤ 2 ^ 50) :
    ∃ t steps cycles,
      Cps (w6Image cfg) regs s t steps cycles ∧
      t.pc = retPC ∧
      t.mem = s.mem ∧
      (∀ r, r ≠ .x2 → r ≠ .x10 → r ≠ .x11 → t.getReg r = s.getReg r) ∧
      2 ^ 63 ≤ (t.getReg .x10).toNat ∧
      (t.getReg .x11).toInt ∈ Set.Icc (e1.toInt + e2.toInt + 63) (e1.toInt + e2.toInt + 64) ∧
      (1 - (2 : ℝ) ^ (-62 : Int)) * (f64Val m1 e1 * f64Val m2 e2) ≤ f64Val (t.getReg .x10) (t.getReg .x11) ∧
      f64Val (t.getReg .x10) (t.getReg .x11) ≤ f64Val m1 e1 * f64Val m2 e2 ∧
      steps ≤ 8 ∧ cycles ≤ 9 := by
  have c0 := w6_cps_alu_slice (regions := regs) (sf_93_3) (by decide)
    (w6_code_slice_floatMath cfg 93 3 (by decide) sf_93_3 sf_93_3_eq) (by decide) s hpc
  let s1 := (execAluList s (sf_93_3)).setPC (pcAt 3955)
  let p := rv64_mulhu m1 m2
  let e0 := (e1 + e2) + signExtend12 (BitVec.ofNat 12 64)
  have hs1_x2 : s1.getReg .x2 = p := by
    simp only [s1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    rw [hm1_r, hm2_r]
  have hs1_x11 : s1.getReg .x11 = e0 := by
    simp only [s1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    rw [he1_r, he2_r]
  have hs1_other : ∀ r, r ≠ .x2 → r ≠ .x11 → s1.getReg r = s.getReg r := fun r h2 h11 => by
    simp only [s1, getReg_setPC]
    exact getReg_execAluList_not_mem _ _ r (by simp [aluDestReg, h2, h11])
  have hbd := f64_mul_step_bounds m1 e1 m2 e2 hm1 hm2 he1 he2
  by_cases hneg : BitVec.slt p 0#64 = true
  · have c1 := w6_step_blt_lt (regions := regs) (target := 3958) (by decide) .x2 .x0 _
      (w6_code_floatMath_at cfg 3955 96 rfl (by decide) _ rfl) s1 rfl (by rw [hs1_x2, getReg_x0]; exact hneg) (by decide)
    have c2 := w6_step_addi (regions := regs) (by decide) .x10 .x2 _
      (w6_code_floatMath_at cfg 3958 99 rfl (by decide) _ rfl) (s1.setPC (pcAt 3958)) rfl
      (val := p) (by rw [getReg_setPC, hs1_x2, signExtend12_ofNat_small (by decide), BitVec.add_zero])
    have c3 := w6_step_jalr_x0 (regions := regs) (by decide) .x1
      (w6_code_floatMath_at cfg 3959 100 rfl (by decide) _ rfl) (((s1.setPC (pcAt 3958)).setReg .x10 p).setPC (pcAt 3959)) rfl
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hs1_other .x1 (by decide) (by decide), hx1]) hret_even
    dsimp only [p] at hneg; simp only [hneg, ↓reduceIte] at hbd
    refine ⟨_, _, _, ((c0.trans c1).trans c2).trans c3, rfl, ?_, ?_, ?_, ?_, ?_, ?_, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
    · simp only [mem_setPC, mem_setReg_eq, s1, mem_execAluList]
    · intro r h2 h10 h11
      rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ h10.symm, getReg_setPC, hs1_other r h2 h11]
    · rw [getReg_setPC, getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact hbd.1
    · rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hs1_x11]; exact hbd.2.1
    · rw [getReg_setPC, getReg_setPC, getReg_setReg_self _ _ (by decide),
        getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hs1_x11]; exact hbd.2.2.1
    · rw [getReg_setPC, getReg_setPC, getReg_setReg_self _ _ (by decide),
        getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hs1_x11]; exact hbd.2.2.2
  · have hfal : BitVec.slt p 0#64 = false := Bool.eq_false_iff.mpr hneg
    have c1 := w6_step_blt_ge (regions := regs) (by decide) .x2 .x0 _
      (w6_code_floatMath_at cfg 3955 96 rfl (by decide) _ rfl) s1 rfl (by rw [hs1_x2, getReg_x0]; exact hfal)
    have c2 := w6_cps_alu_slice (regions := regs) (sf_97_3) (by decide)
      (w6_code_slice_floatMath cfg 97 3 (by decide) sf_97_3 sf_97_3_eq) (by decide) (s1.setPC (pcAt 3956)) rfl
    let s2 := (execAluList (s1.setPC (pcAt 3956)) (sf_97_3)).setPC (pcAt 3959)
    have hs2_x10 : s2.getReg .x10 = p <<< 1 := by
      simp only [s2, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
      rw [hs1_x2, signExtend12_ofNat_small (by decide), BitVec.add_zero]; rfl
    have hs2_x11 : s2.getReg .x11 = e0 + signExtend12 (BitVec.ofNat 12 4095) := by
      simp only [s2, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
      rw [hs1_x11]
    have hs2_other : ∀ r, r ≠ .x2 → r ≠ .x10 → r ≠ .x11 → s2.getReg r = s.getReg r := fun r h2 h10 h11 => by
      simp only [s2, getReg_setPC]
      rw [getReg_execAluList_not_mem _ _ r (by simp [aluDestReg, h2, h10, h11]),
        getReg_setPC, hs1_other r h2 h11]
    have c3 := w6_step_jalr_x0 (regions := regs) (by decide) .x1
      (w6_code_floatMath_at cfg 3959 100 rfl (by decide) _ rfl) s2 rfl
      ((hs2_other .x1 (by decide) (by decide) (by decide)).trans hx1) hret_even
    dsimp only [p] at hneg; simp only [hneg, ↓reduceIte] at hbd
    refine ⟨_, _, _, ((c0.trans c1).trans c2).trans c3, rfl, ?_, ?_, ?_, ?_, ?_, ?_, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
    · simp only [mem_setPC, s2, mem_execAluList, s1]
    · intro r h2 h10 h11; rw [getReg_setPC]; exact hs2_other r h2 h10 h11
    · rw [getReg_setPC, hs2_x10]; exact hbd.1
    · rw [getReg_setPC, hs2_x11]; exact hbd.2.1
    · rw [getReg_setPC, hs2_x10, getReg_setPC, hs2_x11]; exact hbd.2.2.1
    · rw [getReg_setPC, hs2_x10, getReg_setPC, hs2_x11]; exact hbd.2.2.2

/-- Exact binary exponentiation `fn_f64_pow` (`LBL_fn_f64_pow = 3960`) for `1 ≤ r ≤ 180`! -/
theorem w6_f64_pow_at {cfg : W6Config} {regs : Option MemoryRegions}
    (s : State) (m e retPC : Word) (r : Nat)
    (hpc : s.pc = pcAt LBL_fn_f64_pow)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hm_r : s.getReg .x10 = m) (he_r : s.getReg .x11 = e) (hr_r : s.getReg .x12 = BitVec.ofNat 64 r)
    (hm : 2 ^ 63 ≤ m.toNat) (he : |e.toInt| ≤ 2 ^ 30) (hr1 : 1 ≤ r) (hr2 : r ≤ 180) :
    ∃ t steps cycles,
      Cps (w6Image cfg) regs s t steps cycles ∧
      t.pc = retPC ∧
      t.mem = s.mem ∧
      (∀ reg, reg = .x1 ∨ reg = .x14 ∨ reg = .x15 ∨ reg = .x16 ∨ reg = .x17 ∨
              reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 →
        t.getReg reg = s.getReg reg) ∧
      2 ^ 63 ≤ (t.getReg .x10).toNat ∧
      (1 - (2 : ℝ) ^ (-54 : Int)) * (f64Val m e) ^ r ≤ f64Val (t.getReg .x10) (t.getReg .x11) ∧
      f64Val (t.getReg .x10) (t.getReg .x11) ≤ (f64Val m e) ^ r ∧
      steps ≤ 250 ∧ cycles ≤ 300 := by
  have cInit := w6_cps_alu_slice (regions := regs) (sf_101_6) (by decide)
    (w6_code_slice_floatMath cfg 101 6 (by decide) sf_101_6 sf_101_6_eq) (by decide) s hpc
  let s0 := (execAluList s (sf_101_6)).setPC (pcAt 3966)
  have hs0_mem : s0.mem = s.mem := by simp only [s0, mem_setPC, mem_execAluList]
  have hs0_keep : ∀ reg, reg = .x1 ∨ reg = .x14 ∨ reg = .x15 ∨ reg = .x16 ∨ reg = .x17 ∨
      reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 →
      s0.getReg reg = s.getReg reg := fun reg hreg => by
    simp only [s0, getReg_setPC]
    exact getReg_execAluList_not_mem _ _ reg
      (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  -- Loop induction on `exp` (at most 9 iterations since `r ≤ 180 < 2^8`)!
  let v0 : ℝ := f64Val m e
  have hv0_pos : 0 < v0 := f64Val_pos hm
  have h1m_pos : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-62 : Int) := by norm_num
  have hloop : ∀ (fuel exp errCnt : Nat) (u : State) (bm be rm re : Word),
      exp < 2 ^ fuel → fuel ≤ 9 →
      u.pc = pcAt 3966 →
      u.getReg .x18 = bm → u.getReg .x19 = be → u.getReg .x20 = BitVec.ofNat 64 exp →
      u.getReg .x21 = rm → u.getReg .x22 = re →
      2 ^ 63 ≤ bm.toNat → 2 ^ 63 ≤ rm.toNat →
      |be.toInt| ≤ 2 ^ (31 + (9 - fuel)) - 64 → |re.toInt| ≤ 2 ^ (40 + (9 - fuel)) →
      (1 - (2 : ℝ) ^ (-62 : Int)) ^ errCnt * v0 ^ r ≤ f64Val rm re * (f64Val bm be) ^ exp →
      f64Val rm re * (f64Val bm be) ^ exp ≤ v0 ^ r →
      errCnt + exp ≤ 180 →
      ∃ v sv cv,
        Cps (w6Image cfg) regs u v sv cv ∧
        v.pc = pcAt 3986 ∧
        v.mem = u.mem ∧
        (∀ reg, reg = .x1 ∨ reg = .x14 ∨ reg = .x15 ∨ reg = .x16 ∨ reg = .x17 ∨
                reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 →
          v.getReg reg = u.getReg reg) ∧
        2 ^ 63 ≤ (v.getReg .x21).toNat ∧
        (1 - (2 : ℝ) ^ (-62 : Int)) ^ 180 * v0 ^ r ≤ f64Val (v.getReg .x21) (v.getReg .x22) ∧
        f64Val (v.getReg .x21) (v.getReg .x22) ≤ v0 ^ r ∧
        sv ≤ 24 * fuel + 1 ∧ cv ≤ 28 * fuel + 1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro exp errCnt u bm be rm re hexp _ hupc _ _ hx20 hx21 hx22 _ hrm _ _ hlo hhi herr
      have h0 : exp = 0 := by omega
      subst h0
      have cDone := w6_step_beq_eq (regions := regs) (target := 3986) (by decide) .x20 .x0 _
        (w6_code_floatMath_at cfg 3966 107 rfl (by decide) _ rfl) u hupc (by rw [hx20]; rfl) (by decide)
      simp only [pow_zero, mul_one] at hlo hhi
      have hpow_le : (1 - (2 : ℝ) ^ (-62 : Int)) ^ 180 ≤ (1 - (2 : ℝ) ^ (-62 : Int)) ^ errCnt :=
        pow_le_pow_of_le_one h1m_pos (by norm_num) (by omega)
      refine ⟨u.setPC (pcAt 3986), 1, 1, cDone, rfl, mem_setPC _ _, fun _ _ => getReg_setPC _ _ _, by rw [getReg_setPC, hx21]; exact hrm, ?_, ?_, by omega, by omega⟩
      · rw [getReg_setPC, hx21, getReg_setPC, hx22]
        exact (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hv0_pos.le r)).trans hlo
      · rw [getReg_setPC, hx21, getReg_setPC, hx22]; exact hhi
    | succ fl ih =>
      intro exp errCnt u bm be rm re hexp hfl9 hupc hx18 hx19 hx20 hx21 hx22 hbm hrm hbe hre hlo hhi herr
      by_cases hexp0 : exp = 0
      · subst hexp0
        have cDone := w6_step_beq_eq (regions := regs) (target := 3986) (by decide) .x20 .x0 _
          (w6_code_floatMath_at cfg 3966 107 rfl (by decide) _ rfl) u hupc (by rw [hx20]; rfl) (by decide)
        simp only [pow_zero, mul_one] at hlo hhi
        have hpow_le : (1 - (2 : ℝ) ^ (-62 : Int)) ^ 180 ≤ (1 - (2 : ℝ) ^ (-62 : Int)) ^ errCnt :=
          pow_le_pow_of_le_one h1m_pos (by norm_num) (by omega)
        refine ⟨u.setPC (pcAt 3986), 1, 1, cDone, rfl, mem_setPC _ _, fun _ _ => getReg_setPC _ _ _, by rw [getReg_setPC, hx21]; exact hrm, ?_, ?_, by omega, by omega⟩
        · rw [getReg_setPC, hx21, getReg_setPC, hx22]
          exact (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hv0_pos.le r)).trans hlo
        · rw [getReg_setPC, hx21, getReg_setPC, hx22]; exact hhi
      · have hexp_lt64 : exp < 2 ^ 64 := by have : 2 ^ (fl + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hfl9; omega
        have hx20_ne : BitVec.ofNat 64 exp ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt hexp_lt64] at this; omega
        have cNz := w6_step_beq_ne (regions := regs) (by decide) .x20 .x0 _
          (w6_code_floatMath_at cfg 3966 107 rfl (by decide) _ rfl) u hupc (by rw [hx20, getReg_x0]; exact hx20_ne)
        have cAnd := w6_step_andi (regions := regs) (by decide) .x2 .x20 _
          (w6_code_floatMath_at cfg 3967 108 rfl (by decide) _ rfl) (u.setPC (pcAt 3967)) rfl
          (val := BitVec.ofNat 64 (exp % 2)) (by
            rw [getReg_setPC, hx20, signExtend12_ofNat_small (by decide)]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hexp_lt64, Nat.mod_eq_of_lt (by omega : exp % 2 < 2 ^ 64)]
            exact Nat.and_one_is_mod exp)
        -- Step A (`3968..3976`): if `exp % 2 == 1`, multiply `res *= base`!
        let uAnd := (u.setReg .x2 (BitVec.ofNat 64 (exp % 2))).setPC (pcAt 3968)
        have hpartA : ∃ (uA : State) (rm' re' : Word) (errA sA cA : Nat),
            Cps (w6Image cfg) regs uAnd uA sA cA ∧
            uA.pc = pcAt 3976 ∧ uA.mem = u.mem ∧
            uA.getReg .x18 = bm ∧ uA.getReg .x19 = be ∧ uA.getReg .x20 = BitVec.ofNat 64 exp ∧
            uA.getReg .x21 = rm' ∧ uA.getReg .x22 = re' ∧
            (∀ reg, reg = .x1 ∨ reg = .x14 ∨ reg = .x15 ∨ reg = .x16 ∨ reg = .x17 ∨
                    reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 →
              uA.getReg reg = u.getReg reg) ∧
            2 ^ 63 ≤ rm'.toNat ∧ |re'.toInt| ≤ 2 ^ (40 + (9 - (fl + 1))) + 2 ^ (31 + (9 - (fl + 1))) ∧
            errA = errCnt + exp % 2 ∧
            (1 - (2 : ℝ) ^ (-62 : Int)) ^ errA * v0 ^ r ≤ f64Val rm' re' * (f64Val bm be) ^ (2 * (exp / 2)) ∧
            f64Val rm' re' * (f64Val bm be) ^ (2 * (exp / 2)) ≤ v0 ^ r ∧
            sA ≤ 8 ∧ cA ≤ 9 := by
          rcases Nat.mod_two_eq_zero_or_one exp with hev | hod
          · have cSk := w6_step_beq_eq (regions := regs) (target := 3976) (by decide) .x2 .x0 _
              (w6_code_floatMath_at cfg 3968 109 rfl (by decide) _ rfl) uAnd rfl
              (by simp only [uAnd, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte, hev]) (by decide)
            have hexp_eq : 2 * (exp / 2) = exp := by omega
            refine ⟨_, rm, re, errCnt, 1, 1, cSk, rfl, by simp [uAnd, mem_setPC, mem_setReg_eq],
              by simp only [uAnd, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx18,
              by simp only [uAnd, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx19,
              by simp only [uAnd, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx20,
              by simp only [uAnd, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx21,
              by simp only [uAnd, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx22,
              fun reg hreg => by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
              hrm, by have : (0 : Int) ≤ 2 ^ (31 + (9 - (fl + 1))) := pow_nonneg (by decide) _; linarith [hre], by omega, by rw [hexp_eq]; exact hlo, by rw [hexp_eq]; exact hhi, by omega, by omega⟩
          · have cTk := w6_step_beq_ne (regions := regs) (by decide) .x2 .x0 _
              (w6_code_floatMath_at cfg 3968 109 rfl (by decide) _ rfl) uAnd rfl
              (by simp only [uAnd, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte, hod]; decide)
            have cM := w6_cps_alu_slice (regions := regs) (sf_110_3) (by decide)
              (w6_code_slice_floatMath cfg 110 3 (by decide) sf_110_3 sf_110_3_eq) (by decide) (uAnd.setPC (pcAt 3969)) rfl
            let p := rv64_mulhu rm bm
            let e0 := (re + be) + signExtend12 (BitVec.ofNat 12 64)
            have hbe50 : |be.toInt| ≤ 2 ^ 50 := hbe.trans (by
              have : (2 : Int) ^ (31 + (9 - (fl + 1))) ≤ 2 ^ 39 := pow_le_pow_right₀ (by decide) (by omega)
              linarith [show (2 : Int) ^ 39 ≤ 2 ^ 50 by decide])
            have hre50 : |re.toInt| ≤ 2 ^ 50 := hre.trans (by
              have : 2 ^ (40 + (9 - (fl + 1))) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) (by omega)
              exact_mod_cast (this.trans (by decide : 2 ^ 48 ≤ 2 ^ 50)))
            have hmb := f64_mul_step_bounds rm re bm be hrm hbm hre50 hbe50
            have hpow_sp : (f64Val bm be) ^ exp = f64Val bm be * (f64Val bm be) ^ (2 * (exp / 2)) := by
              conv_lhs => rw [show exp = 2 * (exp / 2) + 1 by omega, pow_succ']
            let sM := (execAluList (uAnd.setPC (pcAt 3969)) (sf_110_3)).setPC (pcAt 3972)
            have hsM_x3 : sM.getReg .x3 = p := by
              simp only [sM, uAnd, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hx21, hx18]; rfl
            have hsM_x22 : sM.getReg .x22 = e0 := by
              simp only [sM, uAnd, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hx22, hx19]; rfl
            have hsM_other : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → reg ≠ .x22 → sM.getReg reg = u.getReg reg := fun reg h2 h3 h22 => by
              simp only [sM, uAnd, getReg_setPC]
              rw [getReg_execAluList_not_mem _ _ reg (by simp [aluDestReg, h3, h22]),
                getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ h2.symm]
            by_cases hneg : BitVec.slt p 0#64 = true
            · have cB := w6_step_blt_lt (regions := regs) (target := 3975) (by decide) .x3 .x0 _
                (w6_code_floatMath_at cfg 3972 113 rfl (by decide) _ rfl) sM rfl (by rw [hsM_x3, getReg_x0]; exact hneg) (by decide)
              have cMv := w6_step_addi (regions := regs) (by decide) .x21 .x3 _
                (w6_code_floatMath_at cfg 3975 116 rfl (by decide) _ rfl) (sM.setPC (pcAt 3975)) rfl
                (val := p) (by rw [getReg_setPC, hsM_x3, signExtend12_ofNat_small (by decide), BitVec.add_zero])
              dsimp only at hmb; dsimp only [p] at hneg; simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hmb
              refine ⟨_, p, e0, errCnt + 1, _, _, ((cTk.trans cM).trans cB).trans cMv, rfl,
                by simp only [mem_setPC, mem_setReg_eq, sM, uAnd, mem_execAluList],
                by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hsM_other .x18 (by decide) (by decide) (by decide), hx18],
                by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hsM_other .x19 (by decide) (by decide) (by decide), hx19],
                by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hsM_other .x20 (by decide) (by decide) (by decide), hx20],
                by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)],
                by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hsM_x22],
                fun reg hreg => by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), getReg_setPC, hsM_other reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
                hmb.1, by have hm := hmb.2.1; simp only [Set.mem_Icc] at hm; have := abs_le.mp hbe; have := abs_le.mp hre; dsimp only [e0]; rw [abs_le]; constructor <;> linarith, by omega, ?_, ?_, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
              · rw [pow_succ', mul_assoc]
                have h1 := mul_le_mul_of_nonneg_left hlo h1m_pos
                have h1' : (1 - (2 : ℝ) ^ (-62 : Int)) * ((1 - (2 : ℝ) ^ (-62 : Int)) ^ errCnt * v0 ^ r) ≤
                    ((1 - (2 : ℝ) ^ (-62 : Int)) * (f64Val rm re * f64Val bm be)) * (f64Val bm be) ^ (2 * (exp / 2)) := by
                  rw [hpow_sp] at h1; linarith
                exact h1'.trans (mul_le_mul_of_nonneg_right hmb.2.2.1 (pow_nonneg (f64Val_pos hbm).le (2 * (exp / 2))))
              · have h1 : _ * (f64Val bm be) ^ (2 * (exp / 2)) ≤ (f64Val rm re * f64Val bm be) * (f64Val bm be) ^ (2 * (exp / 2)) := mul_le_mul_of_nonneg_right hmb.2.2.2 (pow_nonneg (f64Val_pos hbm).le (2 * (exp / 2)))
                rw [mul_assoc, ← hpow_sp] at h1; exact h1.trans hhi
            · have hfal : BitVec.slt p 0#64 = false := Bool.eq_false_iff.mpr hneg
              have cB := w6_step_blt_ge (regions := regs) (by decide) .x3 .x0 _
                (w6_code_floatMath_at cfg 3972 113 rfl (by decide) _ rfl) sM rfl (by rw [hsM_x3, getReg_x0]; exact hfal)
              have cN := w6_cps_alu_slice (regions := regs) (sf_114_3) (by decide)
                (w6_code_slice_floatMath cfg 114 3 (by decide) sf_114_3 sf_114_3_eq) (by decide) (sM.setPC (pcAt 3973)) rfl
              let sN := (execAluList (sM.setPC (pcAt 3973)) (sf_114_3)).setPC (pcAt 3976)
              dsimp only at hmb; dsimp only [p] at hfal; simp only [hfal, Bool.false_eq_true, ↓reduceIte] at hmb
              refine ⟨sN, p <<< 1, e0 + signExtend12 (BitVec.ofNat 12 4095), errCnt + 1, _, _,
                ((cTk.trans cM).trans cB).trans cN, rfl,
                by simp only [sN, mem_setPC, mem_setReg_eq, mem_execAluList, sM, uAnd],
                by simp only [sN, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ .x18 (by decide), getReg_setPC, hsM_other .x18 (by decide) (by decide) (by decide), hx18],
                by simp only [sN, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ .x19 (by decide), getReg_setPC, hsM_other .x19 (by decide) (by decide) (by decide), hx19],
                by simp only [sN, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ .x20 (by decide), getReg_setPC, hsM_other .x20 (by decide) (by decide) (by decide), hx20],
                by simp only [sN, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
                   rw [hsM_x3, signExtend12_ofNat_small (by decide), BitVec.add_zero]; rfl,
                by simp only [sN, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
                   rw [hsM_x22],
                fun reg hreg => by
                  simp only [sN, getReg_setPC]
                  rw [getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                    getReg_setPC, hsM_other reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
                hmb.1, by have hm := hmb.2.1; simp only [Set.mem_Icc] at hm; have := abs_le.mp hbe; have := abs_le.mp hre; dsimp only [e0]; rw [abs_le]; constructor <;> linarith, by omega, ?_, ?_, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
              · rw [pow_succ', mul_assoc]
                have h1 := mul_le_mul_of_nonneg_left hlo h1m_pos
                have h1' : (1 - (2 : ℝ) ^ (-62 : Int)) * ((1 - (2 : ℝ) ^ (-62 : Int)) ^ errCnt * v0 ^ r) ≤
                    ((1 - (2 : ℝ) ^ (-62 : Int)) * (f64Val rm re * f64Val bm be)) * (f64Val bm be) ^ (2 * (exp / 2)) := by
                  rw [hpow_sp] at h1; linarith
                exact h1'.trans (mul_le_mul_of_nonneg_right hmb.2.2.1 (pow_nonneg (f64Val_pos hbm).le (2 * (exp / 2))))
              · have h1 : _ * (f64Val bm be) ^ (2 * (exp / 2)) ≤ (f64Val rm re * f64Val bm be) * (f64Val bm be) ^ (2 * (exp / 2)) := mul_le_mul_of_nonneg_right hmb.2.2.2 (pow_nonneg (f64Val_pos hbm).le (2 * (exp / 2)))
                rw [mul_assoc, ← hpow_sp] at h1; exact h1.trans hhi
        obtain ⟨uA, rm', re', errA, sA, cA, cPA, huA_pc, huA_mem, huA18, huA19, huA20, huA21, huA22, huA_keep, hrm', hre', herrA, hloA, hhiA, hsA, hcA⟩ := hpartA
        -- Shift `x20 >>> 1` (`3976`) and test `BEQ x20, x0` (`3977`)
        have cSh20 := w6_step_srli (regions := regs) (by decide) .x20 .x20 _
          (w6_code_floatMath_at cfg 3976 117 rfl (by decide) _ rfl) uA huA_pc
          (val := BitVec.ofNat 64 (exp / 2)) (by
            rw [huA20]; apply BitVec.eq_of_toNat_eq
            rw [show (BitVec.ofNat 6 1).toNat = 1 from rfl, word_shr1_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hexp_lt64, Nat.mod_eq_of_lt (by omega)])
        let uA1 := (uA.setReg .x20 (BitVec.ofNat 64 (exp / 2))).setPC (pcAt 3977)
        by_cases hhalf0 : exp / 2 = 0
        · have cEx := w6_step_beq_eq (regions := regs) (target := 3986) (by decide) .x20 .x0 _
            (w6_code_floatMath_at cfg 3977 118 rfl (by decide) _ rfl) uA1 rfl
            (by simp only [uA1, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte, hhalf0]) (by decide)
          simp only [hhalf0, Nat.mul_zero, pow_zero, mul_one] at hloA hhiA
          have hpow_le : (1 - (2 : ℝ) ^ (-62 : Int)) ^ 180 ≤ (1 - (2 : ℝ) ^ (-62 : Int)) ^ errA :=
            pow_le_pow_of_le_one h1m_pos (by norm_num) (by omega)
          have cPreA : Cps (w6Image cfg) regs u uAnd 2 2 :=
            cps_finish (cNz.trans cAnd) (by simp only [uAnd, setPC_setReg_comm, setPC_overwrite]) rfl rfl
          refine ⟨_, _, _, ((cPreA.trans cPA).trans cSh20).trans cEx, rfl,
            by simp only [uA1, mem_setPC, mem_setReg_eq, huA_mem],
            fun reg hreg => by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), huA_keep reg hreg],
            by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), huA21]; exact hrm',
            by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), huA21,
              getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), huA22]
               exact (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hv0_pos.le r)).trans hloA,
            by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), huA21,
              getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), huA22]; exact hhiA,
            by omega, by omega⟩
        · have hneH : BitVec.ofNat 64 (exp / 2) ≠ 0#64 := by
            intro h; have := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : exp / 2 < 2 ^ 64)] at this; omega
          have cNoEx := w6_step_beq_ne (regions := regs) (by decide) .x20 .x0 _
            (w6_code_floatMath_at cfg 3977 118 rfl (by decide) _ rfl) uA1 rfl
            (by simp only [uA1, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hneH)
          -- Square `base := base * base` (`3978..3984`) and jump back to `3966` (`3985`)
          have cSq := w6_cps_alu_slice (regions := regs) (sf_119_3) (by decide)
            (w6_code_slice_floatMath cfg 119 3 (by decide) sf_119_3 sf_119_3_eq) (by decide) (uA1.setPC (pcAt 3978)) rfl
          let q := rv64_mulhu bm bm
          let be0 := (be + be) + signExtend12 (BitVec.ofNat 12 64)
          have hbe50 : |be.toInt| ≤ 2 ^ 50 := hbe.trans (by
            have : (2 : Int) ^ (31 + (9 - (fl + 1))) ≤ 2 ^ 39 := pow_le_pow_right₀ (by decide) (by omega)
            linarith [show (2 : Int) ^ 39 ≤ 2 ^ 50 by decide])
          have hsb := f64_mul_step_bounds bm be bm be hbm hbm hbe50 hbe50
          let uSq := (execAluList (uA1.setPC (pcAt 3978)) (sf_119_3)).setPC (pcAt 3981)
          have huSq_x3 : uSq.getReg .x3 = q := by
            simp only [uSq, uA1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, huA18]; rfl
          have huSq_x19 : uSq.getReg .x19 = be0 := by
            simp only [uSq, uA1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, huA19]; rfl
          have huSq_other : ∀ reg, reg ≠ .x3 → reg ≠ .x19 → reg ≠ .x20 → uSq.getReg reg = uA.getReg reg := fun reg h3 h19 h20 => by
            simp only [uSq, uA1, getReg_setPC]
            rw [getReg_execAluList_not_mem _ _ reg (by simp [aluDestReg, h3, h19]),
              getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ h20.symm]
          have huSq_x20 : uSq.getReg .x20 = BitVec.ofNat 64 (exp / 2) := by
            simp only [uSq, uA1, getReg_setPC]
            rw [getReg_execAluList_not_mem _ _ .x20 (by decide), getReg_setPC, getReg_setPC, getReg_setReg_self _ _ (by decide)]
          have hpartB : ∃ (uB : State) (bm' be' : Word) (sB cB : Nat),
              Cps (w6Image cfg) regs uSq uB sB cB ∧ uB.pc = pcAt 3966 ∧ uB.mem = u.mem ∧
              uB.getReg .x18 = bm' ∧ uB.getReg .x19 = be' ∧ uB.getReg .x20 = BitVec.ofNat 64 (exp / 2) ∧
              uB.getReg .x21 = rm' ∧ uB.getReg .x22 = re' ∧
              (∀ reg, reg = .x1 ∨ reg = .x14 ∨ reg = .x15 ∨ reg = .x16 ∨ reg = .x17 ∨
                      reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 →
                uB.getReg reg = u.getReg reg) ∧
              2 ^ 63 ≤ bm'.toNat ∧ |be'.toInt| ≤ 2 ^ (31 + (9 - fl)) - 64 ∧
              (1 - (2 : ℝ) ^ (-62 : Int)) * (f64Val bm be * f64Val bm be) ≤ f64Val bm' be' ∧
              f64Val bm' be' ≤ f64Val bm be * f64Val bm be ∧ sB ≤ 6 ∧ cB ≤ 6 := by
            have hbe_next : ∀ z : Int, z ∈ Set.Icc (be.toInt + be.toInt + 63) (be.toInt + be.toInt + 64) →
                |z| ≤ 2 ^ (31 + (9 - fl)) - 64 := by
              intro z hz
              have h1 : 31 + (9 - fl) = (31 + (9 - (fl + 1))) + 1 := by omega
              simp only [Set.mem_Icc] at hz; have hb := abs_le.mp hbe
              rw [h1, pow_succ', abs_le]; constructor <;> linarith
            by_cases hneg : BitVec.slt q 0#64 = true
            · have cB := w6_step_blt_lt (regions := regs) (target := 3984) (by decide) .x3 .x0 _
                (w6_code_floatMath_at cfg 3981 122 rfl (by decide) _ rfl) uSq rfl (by rw [huSq_x3, getReg_x0]; exact hneg) (by decide)
              have cMv := w6_step_addi (regions := regs) (by decide) .x18 .x3 _
                (w6_code_floatMath_at cfg 3984 125 rfl (by decide) _ rfl) (uSq.setPC (pcAt 3984)) rfl
                (val := q) (by rw [getReg_setPC, huSq_x3, signExtend12_ofNat_small (by decide), BitVec.add_zero])
              have cJp := w6_step_jal_x0 (regions := regs) (target := 3966) (by decide) _
                (w6_code_floatMath_at cfg 3985 126 rfl (by decide) _ rfl) (((uSq.setPC (pcAt 3984)).setReg .x18 q).setPC (pcAt 3985)) rfl (by decide)
              dsimp only at hsb; dsimp only [q] at hneg; simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hsb
              refine ⟨_, q, be0, 3, 3, (cB.trans cMv).trans cJp, rfl,
                by simp only [mem_setPC, mem_setReg_eq, uSq, uA1, mem_execAluList, huA_mem],
                by rw [getReg_setPC, getReg_setPC, getReg_setReg_self _ _ (by decide)],
                by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, huSq_x19],
                by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, huSq_x20],
                by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, huSq_other .x21 (by decide) (by decide) (by decide), huA21],
                by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, huSq_other .x22 (by decide) (by decide) (by decide), huA22],
                fun reg hreg => by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), getReg_setPC, huSq_other reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), huA_keep reg hreg],
                hsb.1, hbe_next _ hsb.2.1, hsb.2.2.1, hsb.2.2.2, by omega, by omega⟩
            · have hfal : BitVec.slt q 0#64 = false := Bool.eq_false_iff.mpr hneg
              have cB := w6_step_blt_ge (regions := regs) (by decide) .x3 .x0 _
                (w6_code_floatMath_at cfg 3981 122 rfl (by decide) _ rfl) uSq rfl (by rw [huSq_x3, getReg_x0]; exact hfal)
              have cN := w6_cps_alu_slice (regions := regs) (sf_123_3) (by decide)
                (w6_code_slice_floatMath cfg 123 3 (by decide) sf_123_3 sf_123_3_eq) (by decide) (uSq.setPC (pcAt 3982)) rfl
              let uN := (execAluList (uSq.setPC (pcAt 3982)) (sf_123_3)).setPC (pcAt 3985)
              have cJp := w6_step_jal_x0 (regions := regs) (target := 3966) (by decide) _
                (w6_code_floatMath_at cfg 3985 126 rfl (by decide) _ rfl) uN rfl (by decide)
              dsimp only at hsb; dsimp only [q] at hfal; simp only [hfal, Bool.false_eq_true, ↓reduceIte] at hsb
              refine ⟨_, q <<< 1, be0 + signExtend12 (BitVec.ofNat 12 4095), _, _, (cB.trans cN).trans cJp, rfl,
                by simp only [uN, mem_setPC, mem_setReg_eq, mem_execAluList, uSq, uA1, huA_mem],
                by simp only [uN, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
                   rw [huSq_x3, signExtend12_ofNat_small (by decide), BitVec.add_zero]; rfl,
                by simp only [uN, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
                   rw [huSq_x19],
                by simp only [uN, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ .x20 (by decide), getReg_setPC, huSq_x20],
                by simp only [uN, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ .x21 (by decide), getReg_setPC, huSq_other .x21 (by decide) (by decide) (by decide), huA21],
                by simp only [uN, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ .x22 (by decide), getReg_setPC, huSq_other .x22 (by decide) (by decide) (by decide), huA22],
                fun reg hreg => by
                  simp only [uN, getReg_setPC]
                  rw [getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                    getReg_setPC, huSq_other reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), huA_keep reg hreg],
                hsb.1, hbe_next _ hsb.2.1, hsb.2.2.1, hsb.2.2.2, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
          obtain ⟨uB, bm', be', sB, cB, cPB, huB_pc, huB_mem, huB18, huB19, huB20, huB21, huB22, huB_keep, hbm', hbe', hsq_lo, hsq_hi, hsB, hcB⟩ := hpartB
          have hpow2 : (f64Val bm be) ^ (2 * (exp / 2)) = (f64Val bm be * f64Val bm be) ^ (exp / 2) := by
            rw [pow_mul, sq]
          have hre_next : |re'.toInt| ≤ 2 ^ (40 + (9 - fl)) := by
            have h1 : 40 + (9 - fl) = (40 + (9 - (fl + 1))) + 1 := by omega
            have h2 : (2 : Int) ^ (31 + (9 - (fl + 1))) ≤ 2 ^ (40 + (9 - (fl + 1))) :=
              pow_le_pow_right₀ (by decide) (by omega)
            rw [h1, pow_succ']; linarith [hre', h2]
          have hloB : (1 - (2 : ℝ) ^ (-62 : Int)) ^ (errA + exp / 2) * v0 ^ r ≤ f64Val rm' re' * (f64Val bm' be') ^ (exp / 2) := by
            rw [pow_add, mul_assoc]
            have h1 := mul_le_mul_of_nonneg_left hloA (pow_nonneg h1m_pos (exp / 2))
            have h2 : (1 - (2 : ℝ) ^ (-62 : Int)) ^ (exp / 2) * (f64Val bm be * f64Val bm be) ^ (exp / 2) ≤ (f64Val bm' be') ^ (exp / 2) := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (mul_nonneg h1m_pos (mul_nonneg (f64Val_pos (e := be) hbm).le (f64Val_pos (e := be) hbm).le)) hsq_lo _
            have h3 := mul_le_mul_of_nonneg_left h2 (f64Val_pos (e := re') hrm').le
            rw [hpow2] at h1
            linarith [show (1 - (2 : ℝ) ^ (-62 : Int)) ^ (exp / 2) * (f64Val rm' re' * (f64Val bm be * f64Val bm be) ^ (exp / 2)) =
              f64Val rm' re' * ((1 - (2 : ℝ) ^ (-62 : Int)) ^ (exp / 2) * (f64Val bm be * f64Val bm be) ^ (exp / 2)) by ring]
          have hhiB : f64Val rm' re' * (f64Val bm' be') ^ (exp / 2) ≤ v0 ^ r := by
            have h1 : (f64Val bm' be') ^ (exp / 2) ≤ (f64Val bm be * f64Val bm be) ^ (exp / 2) :=
              pow_le_pow_left₀ (f64Val_pos (e := be') hbm').le hsq_hi _
            have h2 := mul_le_mul_of_nonneg_left h1 (f64Val_pos (e := re') hrm').le
            rw [← hpow2] at h2; exact h2.trans hhiA
          obtain ⟨v, sv, cv, cRest, hv_pc, hv_mem, hv_keep, hv21, hv_lo, hv_hi, hsv, hcv⟩ :=
            ih (exp / 2) (errA + exp / 2) uB bm' be' rm' re' (by omega) (by omega) huB_pc huB18 huB19 huB20 huB21 huB22
              hbm' hrm' hbe' hre_next hloB hhiB (by omega)
          have cPreA : Cps (w6Image cfg) regs u uAnd 2 2 :=
            cps_finish (cNz.trans cAnd) (by simp only [uAnd, setPC_setReg_comm, setPC_overwrite]) rfl rfl
          exact ⟨v, _, _, (((((cPreA.trans cPA).trans cSh20).trans cNoEx).trans cSq).trans cPB).trans cRest,
            hv_pc, hv_mem.trans huB_mem, fun reg hreg => (hv_keep reg hreg).trans (huB_keep reg hreg),
            hv21, hv_lo, hv_hi, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
  have h1_val : f64Val ((1#64 : Word) <<< 63) (signExtend12 (BitVec.ofNat 12 4033)) = 1 := by
    unfold f64Val
    have h1 : ((1#64 : Word) <<< 63).toNat = 2 ^ 63 := by decide
    have h2 : (signExtend12 (BitVec.ofNat 12 4033)).toInt = -63 := by decide
    rw [h1, h2]; norm_num
  have h1_lo : 2 ^ 63 ≤ ((1#64 : Word) <<< 63).toNat := by rw [show ((1#64 : Word) <<< 63).toNat = 2 ^ 63 by decide]
  have h1_e : |(signExtend12 (BitVec.ofNat 12 4033)).toInt| ≤ 2 ^ (40 + (9 - 9)) := by
    have : (signExtend12 (BitVec.ofNat 12 4033)).toInt = -63 := by decide
    rw [this]; norm_num
  obtain ⟨v, sv, cv, cLoop, hv_pc, hv_mem, hv_keep, hv21, hv_lo, hv_hi, hsv, hcv⟩ :=
    hloop 9 r 0 s0 m e ((1#64 : Word) <<< 63) (signExtend12 (BitVec.ofNat 12 4033)) (by omega) (le_refl _) rfl
      (by simp only [s0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
          rw [hm_r, signExtend12_ofNat_small (by decide), BitVec.add_zero])
      (by simp only [s0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
          rw [he_r, signExtend12_ofNat_small (by decide), BitVec.add_zero])
      (by simp only [s0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
          rw [hr_r, signExtend12_ofNat_small (by decide), BitVec.add_zero])
      (by simp only [s0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [s0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl)
      hm h1_lo (by have h30 : (2 : Int) ^ 30 ≤ 2 ^ (31 + (9 - 9)) - 64 := (by norm_num); linarith [he, h30]) h1_e (by rw [h1_val]; simp [v0]) (by rw [h1_val]; simp [v0]) (by omega)
  have cEpi := w6_cps_alu_slice (regions := regs) (sf_127_2) (by decide)
    (w6_code_slice_floatMath cfg 127 2 (by decide) sf_127_2 sf_127_2_eq) (by decide) v hv_pc
  have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x1
    (w6_code_floatMath_at cfg 3988 129 rfl (by decide) _ rfl) ((execAluList v sf_127_2).setPC (pcAt 3988)) rfl
    (by rw [getReg_setPC, getReg_execAluList_not_mem _ _ .x1 (by decide), hv_keep .x1 (Or.inl rfl), hs0_keep .x1 (Or.inl rfl), hx1])
    hret_even
  have hbernoulli : (1 : ℝ) - (2 : ℝ) ^ (-54 : Int) ≤ (1 - (2 : ℝ) ^ (-62 : Int)) ^ 180 := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -((2 : ℝ) ^ (-62 : Int))) 180
    push_cast at hb
    have hnum : (1 : ℝ) - (2 : ℝ) ^ (-54 : Int) ≤ 1 + (180 : ℝ) * -((2 : ℝ) ^ (-62 : Int)) := by norm_num
    rw [show (1 : ℝ) + -((2 : ℝ) ^ (-62 : Int)) = 1 - (2 : ℝ) ^ (-62 : Int) by ring] at hb
    linarith
  refine ⟨_, _, _, (cInit.trans cLoop).trans (cEpi.trans cRet), rfl,
    by simp only [mem_setPC, mem_execAluList, hv_mem, hs0_mem],
    fun reg hreg => by
      rw [getReg_setPC, getReg_setPC, getReg_execAluList_not_mem _ _ reg
        (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        hv_keep reg hreg, hs0_keep reg hreg],
    ?_, ?_, ?_, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
  · have h10 : (((execAluList v (sf_127_2)).setPC (pcAt 3988)).setPC retPC).getReg .x10 = v.getReg .x21 := by
      simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero]
    rw [h10]; exact hv21
  · have h10 : (((execAluList v (sf_127_2)).setPC (pcAt 3988)).setPC retPC).getReg .x10 = v.getReg .x21 := by
      simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero]
    have h11 : (((execAluList v (sf_127_2)).setPC (pcAt 3988)).setPC retPC).getReg .x11 = v.getReg .x22 := by
      simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero]
    rw [h10, h11]
    exact (mul_le_mul_of_nonneg_right hbernoulli (pow_nonneg hv0_pos.le r)).trans hv_lo
  · have h10 : (((execAluList v (sf_127_2)).setPC (pcAt 3988)).setPC retPC).getReg .x10 = v.getReg .x21 := by
      simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero]
    have h11 : (((execAluList v (sf_127_2)).setPC (pcAt 3988)).setPC retPC).getReg .x11 = v.getReg .x22 := by
      simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero]
    rw [h10, h11]; exact hv_hi

/-! ## Section 5: `w6_f64_rth_root_at` (`LBL_fn_f64_rth_root = 3989`) -/

/-- Exact 50-bit binary-search `r`-th root `fn_f64_rth_root` (`LBL_fn_f64_rth_root = 3989`)! -/
theorem w6_f64_rth_root_at {cfg : W6Config} {regs : Option MemoryRegions}
    (s : State) (tm te retPC : Word) (r : Nat)
    (hpc : s.pc = pcAt LBL_fn_f64_rth_root)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (htm_r : s.getReg .x10 = tm) (hte_r : s.getReg .x11 = te) (hr_r : s.getReg .x12 = BitVec.ofNat 64 r)
    (htm : 2 ^ 63 ≤ tm.toNat) (hte : |te.toInt| ≤ 2 ^ 27) (hr1 : 1 ≤ r) (hr2 : r ≤ 180) :
    ∃ t steps cycles,
      Cps (w6Image cfg) regs s t steps cycles ∧
      t.pc = retPC ∧
      t.mem = s.mem ∧
      (∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → t.getReg reg = s.getReg reg) ∧
      2 ^ 63 ≤ (t.getReg .x10).toNat ∧
      |(t.getReg .x11).toInt| ≤ 2 ^ 28 ∧
      (1 - (2 : ℝ) ^ (-49 : Int)) * (f64Val tm te) ^ ((1 : ℝ) / (r : ℝ)) ≤ f64Val (t.getReg .x10) (t.getReg .x11) ∧
      f64Val (t.getReg .x10) (t.getReg .x11) ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * (f64Val tm te) ^ ((1 : ℝ) / (r : ℝ)) ∧
      steps ≤ 14000 ∧ cycles ≤ 18000 := by
  -- Step 1 (`3989..3995`, 7 ALU instrs): save args & compute `DIV`/`REM` of `te + 63` by `r`
  have c0 := w6_cps_alu_slice (regions := regs) (sf_130_7) (by decide)
    (w6_code_slice_floatMath cfg 130 7 (by decide) sf_130_7 sf_130_7_eq) (by decide) s hpc
  let s1 := (execAluList s (sf_130_7)).setPC (pcAt 3996)
  have hreal_int : (te + signExtend12 (BitVec.ofNat 12 63)).toInt = te.toInt + 63 := by
    have h63 : (signExtend12 (BitVec.ofNat 12 63)).toInt = 63 := by decide
    have hb := abs_le.mp hte
    rw [BitVec.toInt_add, h63, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  have hfdiv := rv64_floor_div_exact (te + signExtend12 (BitVec.ofNat 12 63)) r hr1 (by omega)
    (by rw [hreal_int, abs_lt]; have := abs_le.mp hte; omega)
  let qRaw := rv64_div (te + signExtend12 (BitVec.ofNat 12 63)) (BitVec.ofNat 64 r)
  let remRaw := rv64_rem (te + signExtend12 (BitVec.ofNat 12 63)) (BitVec.ofNat 64 r)
  let qFloor := if BitVec.slt remRaw 0#64 then qRaw + signExtend12 (BitVec.ofNat 12 4095) else qRaw
  have hs1_x23 : s1.getReg .x23 = retPC := by
    simp only [s1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    rw [hx1, signExtend12_ofNat_small (by decide), BitVec.add_zero]
  have hs1_x24 : s1.getReg .x24 = tm := by
    simp only [s1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    rw [htm_r, signExtend12_ofNat_small (by decide), BitVec.add_zero]
  have hs1_x25 : s1.getReg .x25 = te := by
    simp only [s1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    rw [hte_r, signExtend12_ofNat_small (by decide), BitVec.add_zero]
  have hs1_x26 : s1.getReg .x26 = BitVec.ofNat 64 r := by
    simp only [s1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    rw [hr_r, signExtend12_ofNat_small (by decide), BitVec.add_zero]
  have hs1_x3 : s1.getReg .x3 = qRaw := by
    simp only [s1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    rw [hte_r, hr_r, signExtend12_ofNat_small (by decide), BitVec.add_zero, BitVec.add_zero]
  have hs1_x4 : s1.getReg .x4 = remRaw := by
    simp only [s1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    rw [hte_r, hr_r, signExtend12_ofNat_small (by decide), BitVec.add_zero, BitVec.add_zero]
  have hs1_other : ∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → s1.getReg reg = s.getReg reg := fun reg hreg => by
    simp only [s1, getReg_setPC]
    exact getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl | rfl | rfl <;> decide)
  -- Step 2 (`3996..3997`): floor adjustment to `qFloor`
  have hadj : ∃ uF sF cF,
      Cps (w6Image cfg) regs s1 uF sF cF ∧ uF.pc = pcAt 3998 ∧ uF.mem = s.mem ∧
      uF.getReg .x3 = qFloor ∧ uF.getReg .x23 = retPC ∧ uF.getReg .x24 = tm ∧
      uF.getReg .x25 = te ∧ uF.getReg .x26 = BitVec.ofNat 64 r ∧
      (∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → uF.getReg reg = s.getReg reg) ∧ sF ≤ 2 ∧ cF ≤ 2 := by
    by_cases hlt : BitVec.slt remRaw 0#64 = true
    · have cB := w6_step_bge_lt (regions := regs) (by decide) .x4 .x0 _
        (w6_code_floatMath_at cfg 3996 137 rfl (by decide) _ rfl) s1 rfl (by rw [hs1_x4, getReg_x0]; exact hlt)
      have cDec := w6_step_addi (regions := regs) (by decide) .x3 .x3 _
        (w6_code_floatMath_at cfg 3997 138 rfl (by decide) _ rfl) (s1.setPC (pcAt 3997)) rfl
        (val := qRaw + signExtend12 (BitVec.ofNat 12 4095)) (by rw [getReg_setPC, hs1_x3])
      refine ⟨_, 2, 2, cB.trans cDec, rfl,
        by simp [mem_setPC, mem_setReg_eq, s1, mem_execAluList],
        by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; simp [qFloor, hlt],
        by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hs1_x23],
        by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hs1_x24],
        by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hs1_x25],
        by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hs1_x26],
        fun reg hreg => by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hreg with rfl | rfl | rfl <;> decide), getReg_setPC, hs1_other reg hreg],
        by omega, by omega⟩
    · have hge : BitVec.slt remRaw 0#64 = false := Bool.eq_false_iff.mpr hlt
      have cB := w6_step_bge_ge (regions := regs) (target := 3998) (by decide) .x4 .x0 _
        (w6_code_floatMath_at cfg 3996 137 rfl (by decide) _ rfl) s1 rfl (by rw [hs1_x4, getReg_x0]; exact hge) (by decide)
      refine ⟨_, 1, 1, cB, rfl, by simp [mem_setPC, s1, mem_execAluList],
        by rw [getReg_setPC, hs1_x3]; simp [qFloor, hlt],
        by rw [getReg_setPC, hs1_x23], by rw [getReg_setPC, hs1_x24],
        by rw [getReg_setPC, hs1_x25], by rw [getReg_setPC, hs1_x26],
        fun reg hreg => by rw [getReg_setPC, hs1_other reg hreg], by omega, by omega⟩
  obtain ⟨uF, sF, cF, cAdj, huF_pc, huF_mem, huF3, huF23, huF24, huF25, huF26, huF_other, hsF, hcF⟩ := hadj
  -- Step 3 (`3998..4003`, 6 ALU instrs): initialize `cand_e`, `cand_m = 2^63`, `bit = 2^62`, `cnt = 50`
  have cInit := w6_cps_alu_slice (regions := regs) (sf_139_6) (by decide)
    (w6_code_slice_floatMath cfg 139 6 (by decide) sf_139_6 sf_139_6_eq) (by decide) uF huF_pc
  let sL0 := (execAluList uF (sf_139_6)).setPC (pcAt 4004)
  obtain ⟨candE, hcandE_def⟩ : ∃ w : Word, w = qFloor + signExtend12 (BitVec.ofNat 12 4033) := ⟨_, rfl⟩
  have hqFloor_bd : |qFloor.toInt| ≤ 2 ^ 27 + 64 := by
    have hlo := hfdiv.2.1; have hhi := hfdiv.2.2; rw [hreal_int] at hlo hhi
    have hb := abs_le.mp hte
    have hr1_i : (1 : Int) ≤ (r : Int) := by exact_mod_cast hr1
    rw [abs_le]; constructor <;> nlinarith
  have hcandE_int : candE.toInt = qFloor.toInt - 63 := by
    rw [hcandE_def]
    have hm63 : (signExtend12 (BitVec.ofNat 12 4033)).toInt = -63 := by decide
    have hb := abs_le.mp hqFloor_bd
    rw [BitVec.toInt_add, hm63, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]; ring
  have hcandE_bd : |candE.toInt| ≤ 2 ^ 28 := by rw [hcandE_int, abs_le]; have := abs_le.mp hqFloor_bd; omega
  let target : ℝ := f64Val tm te
  have htarget_pos : 0 < target := f64Val_pos htm
  -- Initial binary-search brackets:
  have hinit_lo : (f64Val ((1#64 : Word) <<< 63) candE) ^ r ≤ target := by
    unfold target f64Val
    have h63 : ((1#64 : Word) <<< 63).toNat = 2 ^ 63 := by decide
    rw [h63, hcandE_int]
    have hpow_l : ((2 ^ 63 : Nat) : ℝ) * (2 : ℝ) ^ (qFloor.toInt - 63) = (2 : ℝ) ^ qFloor.toInt := by
      have h2 : ((2 ^ 63 : Nat) : ℝ) = (2 : ℝ) ^ (63 : Int) := by rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; rfl
      rw [h2, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      apply congrArg ((2 : ℝ) ^ ·); omega
    rw [hpow_l, ← zpow_natCast, ← zpow_mul]
    have hq_le : qFloor.toInt * (r : Int) ≤ te.toInt + 63 := by
      have := hfdiv.2.1; rw [hreal_int] at this; linarith
    have h1 : (2 : ℝ) ^ (qFloor.toInt * (r : Int)) ≤ (2 : ℝ) ^ (te.toInt + 63) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq_le
    have h2 : (2 : ℝ) ^ (te.toInt + 63) = (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ te.toInt := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have h3 : (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ te.toInt ≤ (tm.toNat : ℝ) * (2 : ℝ) ^ te.toInt :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast htm) (by positivity)
    linarith
  have hinit_hi : target < (((2 ^ 64 : Nat) : ℝ) * (2 : ℝ) ^ candE.toInt) ^ r := by
    unfold target f64Val
    rw [hcandE_int]
    have hpow_u : ((2 ^ 64 : Nat) : ℝ) * (2 : ℝ) ^ (qFloor.toInt - 63) = (2 : ℝ) ^ (qFloor.toInt + 1) := by
      have h2 : ((2 ^ 64 : Nat) : ℝ) = (2 : ℝ) ^ (64 : Int) := by rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; rfl
      rw [h2, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      apply congrArg ((2 : ℝ) ^ ·); omega
    rw [hpow_u, ← zpow_natCast, ← zpow_mul]
    have hq_gt : te.toInt + 64 ≤ (qFloor.toInt + 1) * (r : Int) := by
      have := hfdiv.2.2; rw [hreal_int] at this; linarith
    have h1 : (2 : ℝ) ^ (te.toInt + 64) ≤ (2 : ℝ) ^ ((qFloor.toInt + 1) * (r : Int)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq_gt
    have h2 : (2 : ℝ) ^ (te.toInt + 64) = (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ te.toInt := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have h3 : (tm.toNat : ℝ) * (2 : ℝ) ^ te.toInt < (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ te.toInt :=
      mul_lt_mul_of_pos_right (by exact_mod_cast tm.isLt) (by positivity)
    linarith
  -- 50-iteration binary-search loop induction (`4004..4014`)!
  have hbs : ∀ (rem j : Nat) (u : State) (candM : Word),
      j + rem = 50 → 1 ≤ rem →
      u.pc = pcAt 4004 → u.mem = s.mem →
      u.getReg .x14 = candM → u.getReg .x15 = candE →
      u.getReg .x16 = BitVec.ofNat 64 (2 ^ (62 - j)) → u.getReg .x17 = BitVec.ofNat 64 rem →
      u.getReg .x23 = retPC → u.getReg .x24 = tm → u.getReg .x25 = te → u.getReg .x26 = BitVec.ofNat 64 r →
      (∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → u.getReg reg = s.getReg reg) →
      2 ^ 63 ≤ candM.toNat → candM.toNat % 2 ^ (63 - j) = 0 →
      (1 - (2 : ℝ) ^ (-54 : Int)) * (f64Val candM candE) ^ r ≤ target →
      target < (((candM.toNat + 2 ^ (63 - j) : Nat) : ℝ) * (2 : ℝ) ^ candE.toInt) ^ r →
      ∃ v sv cv,
        Cps (w6Image cfg) regs u v sv cv ∧ v.pc = pcAt 4015 ∧ v.mem = s.mem ∧
        v.getReg .x15 = candE ∧ v.getReg .x23 = retPC ∧
        (∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → v.getReg reg = s.getReg reg) ∧
        2 ^ 63 ≤ (v.getReg .x14).toNat ∧
        (1 - (2 : ℝ) ^ (-54 : Int)) * (f64Val (v.getReg .x14) candE) ^ r ≤ target ∧
        target < ((((v.getReg .x14).toNat + 2 ^ 13 : Nat) : ℝ) * (2 : ℝ) ^ candE.toInt) ^ r ∧
        sv ≤ 265 * rem ∧ cv ≤ 315 * rem := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ h1; omega
    | succ k ih =>
      intro j u candM hsum _ hupc humem hx14 hx15 hx16 hx17 hx23 hx24 hx25 hx26 hother hcand_lo hcand_mod hlo hhi
      -- `testM = candM ||| 2^(62 - j)` has `testM.toNat = candM.toNat + 2^(62 - j)`!
      let bitW : Word := BitVec.ofNat 64 (2 ^ (62 - j))
      let testM : Word := candM ||| bitW
      have hbit_lt : 2 ^ (62 - j) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hand0 : candM &&& bitW = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases heq : i = 62 - j
        · subst heq
          have hc0 : candM.getLsbD (62 - j) = false := by
            change candM.toNat.testBit (62 - j) = false
            have hdvd : 2 ^ (63 - j) ∣ candM.toNat := Nat.dvd_of_mod_eq_zero hcand_mod
            obtain ⟨q, hq⟩ := hdvd
            rw [hq, Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hpow : 2 ^ (63 - j) = 2 * 2 ^ (62 - j) := by rw [show 63 - j = (62 - j) + 1 by omega, pow_succ']
            rw [hpow, show 2 * 2 ^ (62 - j) * q = (2 * q) * 2 ^ (62 - j) by ring, Nat.mul_div_cancel _ (by positivity)]
            simp
          rw [hc0, Bool.false_and]
        · have hb0 : bitW.getLsbD i = false := by
            dsimp only [bitW]
            rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm heq)
          rw [hb0, Bool.and_false]
      have htest_nat : testM.toNat = candM.toNat + 2 ^ (62 - j) := by
        rw [word_or_disjoint_toNat hand0]
        simp only [bitW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbit_lt]
      have htest_lo : 2 ^ 63 ≤ testM.toNat := by rw [htest_nat]; exact Nat.le_add_right_of_le hcand_lo
      have htest_mod : testM.toNat % 2 ^ (62 - j) = 0 := by
        have hpow : 2 ^ (63 - j) = 2 * 2 ^ (62 - j) := by rw [show 63 - j = (62 - j) + 1 by omega, pow_succ']
        have : 2 ^ (62 - j) ∣ candM.toNat := (dvd_trans ⟨2, by omega⟩ (Nat.dvd_of_mod_eq_zero hcand_mod))
        rw [htest_nat]; exact Nat.mod_eq_zero_of_dvd (dvd_add this (dvd_refl _))
      have hcand_mod' : candM.toNat % 2 ^ (62 - j) = 0 := by
        have hpow : 2 ^ (63 - j) = 2 * 2 ^ (62 - j) := by rw [show 63 - j = (62 - j) + 1 by omega, pow_succ']
        exact Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2, by omega⟩ (Nat.dvd_of_mod_eq_zero hcand_mod))
      -- Prep args (`4004..4006`) + call `fn_f64_pow` (`4007`)!
      have cPrep := w6_cps_alu_slice (regions := regs) (sf_145_3) (by decide)
        (w6_code_slice_floatMath cfg 145 3 (by decide) sf_145_3 sf_145_3_eq) (by decide) u hupc
      have cCall := w6_step_jal_x1 (regions := regs) (target := 3960) (by decide) _
        (w6_code_floatMath_at cfg 4007 148 rfl (by decide) _ rfl) ((execAluList u sf_145_3).setPC (pcAt 4007)) rfl (by decide)
      let uC := ((execAluList u (sf_145_3)).setReg .x1 (pcAt 4008)).setPC (pcAt 3960)
      have cPre : Cps (w6Image cfg) regs u uC 4 4 :=
        cps_finish (cPrep.trans cCall) (by simp only [uC, setPC_setReg_comm, setPC_overwrite]) rfl rfl
      have huC_keep : ∀ reg, reg = .x14 ∨ reg = .x15 ∨ reg = .x16 ∨ reg = .x17 ∨
          reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 →
          uC.getReg reg = u.getReg reg := fun reg hreg => by
        simp only [uC, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
        exact getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      obtain ⟨uP, sP, cP, cPow, huP_pc, huP_mem, huP_keep, hpm_lo, hpow_lo, hpow_hi, hsP, hcP⟩ :=
        w6_f64_pow_at (cfg := cfg) (regs := regs) uC testM candE (pcAt 4008) r rfl
          (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]) (pcAt_even 4008)
          (by simp only [uC, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
              rw [hx14, hx16])
          (by simp only [uC, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
              rw [hx15, signExtend12_ofNat_small (by decide), BitVec.add_zero])
          (by simp only [uC, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
              rw [hx26, signExtend12_ofNat_small (by decide), BitVec.add_zero])
          htest_lo (hcandE_bd.trans (by norm_num)) hr1 hr2
      have huP_reg : ∀ reg, reg = .x14 ∨ reg = .x15 ∨ reg = .x16 ∨ reg = .x17 ∨
          reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 →
          uP.getReg reg = u.getReg reg := fun reg hreg =>
        (huP_keep reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)).trans (huC_keep reg hreg)
      have huP_mem' : uP.mem = s.mem := by
        rw [huP_mem]; simp only [uC, mem_setPC, mem_setReg_eq, mem_execAluList]; exact humem
      -- Compare `(pm, pe) ≤ (tm, te)` (`4008..4011`) and update `candM` if `≤`!
      let pm := uP.getReg .x10; let pe := uP.getReg .x11
      have hcmp := f64_cmp_iff pm pe tm te hpm_lo htm
      have hupd : ∃ (uU : State) (candM' : Word) (sU cU : Nat),
          Cps (w6Image cfg) regs uP uU sU cU ∧ uU.pc = pcAt 4012 ∧ uU.mem = s.mem ∧
          uU.getReg .x14 = candM' ∧
          (∀ reg, reg = .x15 ∨ reg = .x16 ∨ reg = .x17 ∨ reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨
                  reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → uU.getReg reg = u.getReg reg) ∧
          2 ^ 63 ≤ candM'.toNat ∧ candM'.toNat % 2 ^ (62 - j) = 0 ∧
          (1 - (2 : ℝ) ^ (-54 : Int)) * (f64Val candM' candE) ^ r ≤ target ∧
          target < (((candM'.toNat + 2 ^ (62 - j) : Nat) : ℝ) * (2 : ℝ) ^ candE.toInt) ^ r ∧
          sU ≤ 4 ∧ cU ≤ 4 := by
        have htake_at : ∀ (uT : State), uT.pc = pcAt 4011 → uT.regs = uP.regs → uT.mem = uP.mem →
            f64Val pm pe ≤ target →
            ∃ uU, Cps (w6Image cfg) regs uT uU 1 1 ∧ uU.pc = pcAt 4012 ∧ uU.mem = s.mem ∧
              uU.getReg .x14 = testM ∧
              (∀ reg, reg = .x15 ∨ reg = .x16 ∨ reg = .x17 ∨ reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨
                      reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → uU.getReg reg = u.getReg reg) ∧
              2 ^ 63 ≤ testM.toNat ∧ testM.toNat % 2 ^ (62 - j) = 0 ∧
              (1 - (2 : ℝ) ^ (-54 : Int)) * (f64Val testM candE) ^ r ≤ target ∧
              target < (((testM.toNat + 2 ^ (62 - j) : Nat) : ℝ) * (2 : ℝ) ^ candE.toInt) ^ r := by
          intro uT hTpc hTreg hTmem hle_t
          have hTr : ∀ reg, uT.getReg reg = uP.getReg reg := fun reg => by simp only [MachineState.getReg, hTreg]
          have cOr := w6_step_or (regions := regs) (by decide) .x14 .x14 .x16
            (w6_code_floatMath_at cfg 4011 152 rfl (by decide) _ rfl) uT hTpc
            (val := testM) (by rw [hTr .x14, hTr .x16, huP_reg .x14 (by simp), huP_reg .x16 (by simp), hx14, hx16])
          have hsum_pow : testM.toNat + 2 ^ (62 - j) = candM.toNat + 2 ^ (63 - j) := by
            rw [htest_nat, show 2 ^ (63 - j) = 2 ^ (62 - j) + 2 ^ (62 - j) by
              have : 63 - j = (62 - j) + 1 := by omega
              rw [this, pow_succ]; omega]
            omega
          refine ⟨_, cOr, rfl, by simp [mem_setPC, mem_setReg_eq, hTmem, huP_mem'],
            by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)],
            fun reg hreg => by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hTr reg, huP_reg reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)],
            htest_lo, htest_mod, hpow_lo.trans hle_t, by rw [hsum_pow]; exact hhi⟩
        have hskip_hi : target < f64Val pm pe →
            target < (((candM.toNat + 2 ^ (62 - j) : Nat) : ℝ) * (2 : ℝ) ^ candE.toInt) ^ r := by
          intro hgt; rw [← htest_nat]; exact lt_of_lt_of_le hgt hpow_hi
        by_cases h1 : te.toInt < pe.toInt
        · have cB := w6_step_blt_lt (regions := regs) (target := 4012) (by decide) .x25 .x11 _
            (w6_code_floatMath_at cfg 4008 149 rfl (by decide) _ rfl) uP huP_pc
            (by rw [huP_reg .x25 (by simp), hx25]; exact BitVec.slt_iff_toInt_lt.mpr h1) (by decide)
          have hgt : target < f64Val pm pe := by
            by_contra hle; push_neg at hle
            rcases hcmp.mpr hle with h | ⟨h, _⟩ <;> omega
          exact ⟨_, candM, 1, 1, cB, rfl, by simp only [mem_setPC]; exact huP_mem', by rw [getReg_setPC, huP_reg .x14 (by simp), hx14],
            fun reg hreg => by rw [getReg_setPC, huP_reg reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)],
            hcand_lo, hcand_mod', hlo, hskip_hi hgt, by omega, by omega⟩
        · have cB1 := w6_step_blt_ge (regions := regs) (by decide) .x25 .x11 _
            (w6_code_floatMath_at cfg 4008 149 rfl (by decide) _ rfl) uP huP_pc
            (by rw [huP_reg .x25 (by simp), hx25]; exact Bool.eq_false_iff.mpr (fun hc => h1 (BitVec.slt_iff_toInt_lt.mp hc)))
          by_cases h2 : pe.toInt < te.toInt
          · have cB2 := w6_step_blt_lt (regions := regs) (target := 4011) (by decide) .x11 .x25 _
              (w6_code_floatMath_at cfg 4009 150 rfl (by decide) _ rfl) (uP.setPC (pcAt 4009)) rfl
              (by simp only [getReg_setPC, huP_reg .x25 (by simp), hx25]; exact BitVec.slt_iff_toInt_lt.mpr h2) (by decide)
            obtain ⟨uU, cOr, a1, a2, a3, a4, a5, a6, a7, a8⟩ := htake_at ((uP.setPC (pcAt 4009)).setPC (pcAt 4011)) rfl (by simp [MachineState.setPC]) (by simp only [mem_setPC]) (hcmp.mp (Or.inl h2))
            exact ⟨uU, testM, 3, 3, (cB1.trans cB2).trans cOr, a1, a2, a3, a4, a5, a6, a7, a8, by omega, by omega⟩
          · have heq_e : pe.toInt = te.toInt := by omega
            have cB2 := w6_step_blt_ge (regions := regs) (by decide) .x11 .x25 _
              (w6_code_floatMath_at cfg 4009 150 rfl (by decide) _ rfl) (uP.setPC (pcAt 4009)) rfl
              (by simp only [getReg_setPC, huP_reg .x25 (by simp), hx25]; exact Bool.eq_false_iff.mpr (fun hc => h2 (BitVec.slt_iff_toInt_lt.mp hc)))
            by_cases h3 : tm.toNat < pm.toNat
            · have cB3 := w6_step_bltu_lt (regions := regs) (target := 4012) (by decide) .x24 .x10 _
                (w6_code_floatMath_at cfg 4010 151 rfl (by decide) _ rfl) ((uP.setPC (pcAt 4009)).setPC (pcAt 4010)) rfl
                (by simp only [getReg_setPC, huP_reg .x24 (by simp), hx24]; exact BitVec.ult_iff_toNat_lt.mpr h3) (by decide)
              have hgt : target < f64Val pm pe := by
                by_contra hle; push_neg at hle
                rcases hcmp.mpr hle with h | ⟨_, h⟩ <;> omega
              exact ⟨_, candM, 3, 3, (cB1.trans cB2).trans cB3, rfl, by simp only [mem_setPC]; exact huP_mem',
                by simp only [getReg_setPC, huP_reg .x14 (by simp), hx14],
                fun reg hreg => by simp only [getReg_setPC]; exact huP_reg reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp),
                hcand_lo, hcand_mod', hlo, hskip_hi hgt, by omega, by omega⟩
            · have cB3 := w6_step_bltu_ge (regions := regs) (by decide) .x24 .x10 _
                (w6_code_floatMath_at cfg 4010 151 rfl (by decide) _ rfl) ((uP.setPC (pcAt 4009)).setPC (pcAt 4010)) rfl
                (by simp only [getReg_setPC, huP_reg .x24 (by simp), hx24]; exact Bool.eq_false_iff.mpr (fun hc => h3 (BitVec.ult_iff_toNat_lt.mp hc)))
              obtain ⟨uU, cOr, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
                htake_at (((uP.setPC (pcAt 4009)).setPC (pcAt 4010)).setPC (pcAt 4011)) rfl (by simp [MachineState.setPC]) (by simp only [mem_setPC]) (hcmp.mp (Or.inr ⟨heq_e, by omega⟩))
              exact ⟨uU, testM, 4, 4, ((cB1.trans cB2).trans cB3).trans cOr, a1, a2, a3, a4, a5, a6, a7, a8, by omega, by omega⟩
      obtain ⟨uU, candM', sU, cU, cUpd, huU_pc, huU_mem, huU14, huU_keep, hcm'_lo, hcm'_mod, hlo', hhi', hsU, hcU⟩ := hupd
      -- Advance `x16 >>> 1`, `x17 -= 1` (`4012..4013`) and branch (`4014`)
      have cAdv := w6_cps_alu_slice (regions := regs) (sf_153_2) (by decide)
        (w6_code_slice_floatMath cfg 153 2 (by decide) sf_153_2 sf_153_2_eq) (by decide) uU huU_pc
      let uN := (execAluList uU (sf_153_2)).setPC (pcAt 4014)
      have huN17 : uN.getReg .x17 = BitVec.ofNat 64 k := by
        simp only [uN, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, huU_keep .x17 (by simp), hx17]
        apply BitVec.eq_of_toNat_eq
        have hm1 : (signExtend12 (BitVec.ofNat 12 4095)).toNat = 2 ^ 64 - 1 := by decide
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        have : k + 1 + (2 ^ 64 - 1) = k + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have huN16 : uN.getReg .x16 = BitVec.ofNat 64 (2 ^ (62 - (j + 1))) := by
        simp only [uN, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, huU_keep .x16 (by simp), hx16]
        apply BitVec.eq_of_toNat_eq
        rw [show (BitVec.ofNat 6 1).toNat = 1 from rfl, word_shr1_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbit_lt,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
        have hp : 2 ^ (62 - j) = 2 * 2 ^ (62 - (j + 1)) := by rw [show 62 - j = (62 - (j + 1)) + 1 by omega, pow_succ']
        rw [hp, Nat.mul_div_right _ (by decide)]
      have huN_keep : ∀ reg, reg = .x14 ∨ reg = .x15 ∨ reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨
          reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → uN.getReg reg = uU.getReg reg := fun reg hreg => by
        simp only [uN, getReg_setPC]
        exact getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      cases k with
      | zero =>
        have hj49 : j = 49 := by omega
        have cEnd := w6_step_bne_eq (regions := regs) (by decide) .x17 .x0 _
          (w6_code_floatMath_at cfg 4014 155 rfl (by decide) _ rfl) uN rfl (by rw [huN17]; rfl)
        refine ⟨_, _, _, (((cPre.trans cPow).trans cUpd).trans cAdv).trans cEnd, rfl,
          by simp [mem_setPC, uN, mem_execAluList, huU_mem],
          by rw [getReg_setPC, huN_keep .x15 (by simp), huU_keep .x15 (by simp), hx15],
          by rw [getReg_setPC, huN_keep .x23 (by simp), huU_keep .x23 (by simp), hx23],
          fun reg hreg => by rw [getReg_setPC, huN_keep reg (by rcases hreg with rfl | rfl | rfl <;> simp), huU_keep reg (by rcases hreg with rfl | rfl | rfl <;> simp), hother reg hreg],
          by rw [getReg_setPC, huN_keep .x14 (by simp), huU14]; exact hcm'_lo,
          by rw [getReg_setPC, huN_keep .x14 (by simp), huU14]; exact hlo',
          by rw [getReg_setPC, huN_keep .x14 (by simp), huU14]; simpa [hj49] using hhi',
          by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
      | succ k' =>
        have hne0 : BitVec.ofNat 64 (k' + 1) ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 64)] at this; omega
        have cBack := w6_step_bne_ne (regions := regs) (target := 4004) (by decide) .x17 .x0 _
          (w6_code_floatMath_at cfg 4014 155 rfl (by decide) _ rfl) uN rfl (by rw [huN17, getReg_x0]; exact hne0) (by decide)
        obtain ⟨v, sv, cv, cRest, hv_pc, hv_mem, hv15, hv23, hv_oth, hv14_lo, hv_lo, hv_hi, hsv, hcv⟩ :=
          ih (j + 1) (uN.setPC (pcAt 4004)) candM' (by omega) (by omega) rfl (by simp [mem_setPC, uN, mem_execAluList, huU_mem])
            (by rw [getReg_setPC, huN_keep .x14 (by simp), huU14])
            (by rw [getReg_setPC, huN_keep .x15 (by simp), huU_keep .x15 (by simp), hx15])
            (by rw [getReg_setPC, huN16]) (by rw [getReg_setPC, huN17])
            (by rw [getReg_setPC, huN_keep .x23 (by simp), huU_keep .x23 (by simp), hx23])
            (by rw [getReg_setPC, huN_keep .x24 (by simp), huU_keep .x24 (by simp), hx24])
            (by rw [getReg_setPC, huN_keep .x25 (by simp), huU_keep .x25 (by simp), hx25])
            (by rw [getReg_setPC, huN_keep .x26 (by simp), huU_keep .x26 (by simp), hx26])
            (fun reg hreg => by rw [getReg_setPC, huN_keep reg (by rcases hreg with rfl | rfl | rfl <;> simp), huU_keep reg (by rcases hreg with rfl | rfl | rfl <;> simp), hother reg hreg])
            hcm'_lo (by simpa [show 63 - (j + 1) = 62 - j by omega] using hcm'_mod) hlo'
            (by simpa [show 63 - (j + 1) = 62 - j by omega] using hhi')
        exact ⟨v, _, _, ((((cPre.trans cPow).trans cUpd).trans cAdv).trans cBack).trans cRest,
          hv_pc, hv_mem, hv15, hv23, hv_oth, hv14_lo, hv_lo, hv_hi, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩
  obtain ⟨v, sv, cv, cBs, hv_pc, hv_mem, hv15, hv23, hv_oth, hv14_lo, hv_lo, hv_hi, hsv, hcv⟩ :=
    hbs 50 0 sL0 ((1#64 : Word) <<< 63) rfl (by decide) rfl
      (by simp [sL0, mem_setPC, mem_execAluList, huF_mem])
      (by simp only [sL0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [sL0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rw [huF3, hcandE_def])
      (by simp only [sL0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide)
      (by simp only [sL0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [sL0, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ .x23 (by decide), huF23])
      (by simp only [sL0, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ .x24 (by decide), huF24])
      (by simp only [sL0, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ .x25 (by decide), huF25])
      (by simp only [sL0, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ .x26 (by decide), huF26])
      (fun reg hreg => by simp only [sL0, getReg_setPC]; rw [getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl | rfl | rfl <;> decide), huF_other reg hreg])
      (by rw [show ((1#64 : Word) <<< 63).toNat = 2 ^ 63 by decide]) (by rw [show ((1#64 : Word) <<< 63).toNat = 2 ^ 63 by decide]; exact Nat.mod_self _)
      (by have h1 : (1 - (2 : ℝ) ^ (-54 : Int)) * (f64Val ((1#64 : Word) <<< 63) candE) ^ r ≤ (f64Val ((1#64 : Word) <<< 63) candE) ^ r := by
            have hp : 0 ≤ (f64Val ((1#64 : Word) <<< 63) candE) ^ r := pow_nonneg (f64Val_pos (by rw [show ((1#64 : Word) <<< 63).toNat = 2 ^ 63 by decide])).le _
            have hle1 : (1 : ℝ) - (2 : ℝ) ^ (-54 : Int) ≤ 1 := by
              have : (0 : ℝ) < (2 : ℝ) ^ (-54 : Int) := by positivity
              linarith
            have hmul := mul_le_mul_of_nonneg_right hle1 hp
            rw [one_mul] at hmul; exact hmul
          exact h1.trans hinit_lo)
      (by simpa [show ((1#64 : Word) <<< 63).toNat + 2 ^ 63 = 2 ^ 64 by rw [show ((1#64 : Word) <<< 63).toNat = 2 ^ 63 by decide]; omega] using hinit_hi)
  -- Epilogue (`4015..4016`, 2 ALU instrs) + return (`4017`: `JALR x0, x23, 0`)!
  have cEpi := w6_cps_alu_slice (regions := regs) (sf_156_2) (by decide)
    (w6_code_slice_floatMath cfg 156 2 (by decide) sf_156_2 sf_156_2_eq) (by decide) v hv_pc
  have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x23
    (w6_code_floatMath_at cfg 4017 158 rfl (by decide) _ rfl) ((execAluList v sf_156_2).setPC (pcAt 4017)) rfl
    (by rw [getReg_setPC, getReg_execAluList_not_mem _ _ .x23 (by decide), hv23]) hret_even
  -- Convert `(1 - 2^-54) * x^r ≤ target < ((1 + 2^-50) * x)^r` into `r`-th root bounds!
  have hx_pos : 0 < f64Val (v.getReg .x14) candE := f64Val_pos (m := v.getReg .x14) (e := candE) hv14_lo
  set x : ℝ := f64Val (v.getReg .x14) candE
  have hhr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hroot_lo : (1 - (2 : ℝ) ^ (-49 : Int)) * target ^ ((1 : ℝ) / (r : ℝ)) ≤ x := by
    -- `target < ((1 + 2^-50) * x)^r` ⇒ `target^(1/r) ≤ (1 + 2^-50) * x` ⇒ `(1 - 2^-49) * target^(1/r) ≤ x`!
    have h250_pos : (0 : ℝ) < (2 : ℝ) ^ (-50 : Int) := zpow_pos (by norm_num : (0 : ℝ) < 2) _
    have h249_eq : (2 : ℝ) ^ (-49 : Int) = 2 * (2 : ℝ) ^ (-50 : Int) := by
      rw [show (-49 : Int) = 1 + (-50 : Int) by rfl, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one]
    have h249_le1 : (2 : ℝ) ^ (-49 : Int) ≤ 1 := by
      rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) (by decide)
    have h1 : (((v.getReg .x14).toNat + 2 ^ 13 : Nat) : ℝ) * (2 : ℝ) ^ candE.toInt ≤ (1 + (2 : ℝ) ^ (-50 : Int)) * x := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      have h213 : (2 : ℝ) ^ 13 ≤ (2 : ℝ) ^ (-50 : Int) * ((v.getReg .x14).toNat : ℝ) := by
        have hge : (2 : ℝ) ^ 63 ≤ ((v.getReg .x14).toNat : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr hv14_lo
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
        have hmul := mul_le_mul_of_nonneg_left hge h250_pos.le
        have hpow : (2 : ℝ) ^ (-50 : Int) * (2 : ℝ) ^ 63 = (2 : ℝ) ^ 13 := by
          rw [← zpow_natCast (2 : ℝ) 63, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
            show (-50 : Int) + (63 : Nat) = (13 : Nat) by rfl, zpow_natCast]
        linarith
      have he : 0 ≤ (2 : ℝ) ^ candE.toInt := zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
      have hmul := mul_le_mul_of_nonneg_right
        (show ((v.getReg .x14).toNat : ℝ) + (2 : ℝ) ^ 13 ≤ (1 + (2 : ℝ) ^ (-50 : Int)) * ((v.getReg .x14).toNat : ℝ) by linarith) he
      have hx_eq : x = ((v.getReg .x14).toNat : ℝ) * (2 : ℝ) ^ candE.toInt := rfl
      rw [hx_eq, ← mul_assoc]; exact hmul
    have hpow_le : target ≤ ((1 + (2 : ℝ) ^ (-50 : Int)) * x) ^ r :=
      hv_hi.le.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _)) h1 r)
    have h1p_nn : (0 : ℝ) ≤ (1 + (2 : ℝ) ^ (-50 : Int)) * x := mul_nonneg (by linarith) hx_pos.le
    have hrt := Real.rpow_le_rpow htarget_pos.le hpow_le (div_nonneg zero_le_one hhr_pos.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1p_nn, mul_one_div_cancel hhr_pos.ne', Real.rpow_one] at hrt
    have hinv : (1 - (2 : ℝ) ^ (-49 : Int)) * (1 + (2 : ℝ) ^ (-50 : Int)) ≤ 1 := by
      have hsq : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ (-50 : Int)) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      rw [h249_eq]
      linarith [show (1 - 2 * (2 : ℝ) ^ (-50 : Int)) * (1 + (2 : ℝ) ^ (-50 : Int)) =
        1 - (2 : ℝ) ^ (-50 : Int) - 2 * ((2 : ℝ) ^ (-50 : Int)) ^ 2 by ring]
    have hm1 := mul_le_mul_of_nonneg_left hrt (by linarith : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-49 : Int))
    have hm2 := mul_le_mul_of_nonneg_right hinv hx_pos.le
    rw [one_mul] at hm2; rw [← mul_assoc] at hm1
    exact hm1.trans hm2
  have hroot_hi : x ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * target ^ ((1 : ℝ) / (r : ℝ)) := by
    -- `((1 - 2^-54) * x)^r ≤ (1 - 2^-54) * x^r ≤ target` (since `r ≥ 1` and `0 < 1 - 2^-54 ≤ 1`!)
    have h254_pos : (0 : ℝ) < (2 : ℝ) ^ (-54 : Int) := zpow_pos (by norm_num : (0 : ℝ) < 2) _
    have h254_le_half : (2 : ℝ) ^ (-54 : Int) ≤ (1 : ℝ) / 2 := by
      rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : Int) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by decide)
    have h253_eq : (2 : ℝ) ^ (-53 : Int) = 2 * (2 : ℝ) ^ (-54 : Int) := by
      rw [show (-53 : Int) = 1 + (-54 : Int) by rfl, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one]
    have h1m_nn : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-54 : Int) := sub_nonneg.mpr (h254_le_half.trans (by norm_num))
    have hpow_le : ((1 - (2 : ℝ) ^ (-54 : Int)) * x) ^ r ≤ target := by
      rw [mul_pow]
      have h1 : (1 - (2 : ℝ) ^ (-54 : Int)) ^ r ≤ (1 - (2 : ℝ) ^ (-54 : Int)) ^ 1 :=
        pow_le_pow_of_le_one h1m_nn (sub_le_self 1 h254_pos.le) hr1
      rw [pow_one] at h1
      exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hx_pos.le r)).trans hv_lo
    have hrt := Real.rpow_le_rpow (pow_nonneg (mul_nonneg h1m_nn hx_pos.le) r) hpow_le (div_nonneg zero_le_one hhr_pos.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg h1m_nn hx_pos.le),
      mul_one_div_cancel hhr_pos.ne', Real.rpow_one] at hrt
    have hinv : 1 ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * (1 - (2 : ℝ) ^ (-54 : Int)) := by
      have hsq : 2 * ((2 : ℝ) ^ (-54 : Int)) ^ 2 ≤ (2 : ℝ) ^ (-54 : Int) := by
        have hm := mul_le_mul_of_nonneg_left h254_le_half h254_pos.le
        calc 2 * ((2 : ℝ) ^ (-54 : Int)) ^ 2
            = 2 * ((2 : ℝ) ^ (-54 : Int) * (2 : ℝ) ^ (-54 : Int)) := by ring
          _ ≤ 2 * ((2 : ℝ) ^ (-54 : Int) * ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hm (by norm_num)
          _ = (2 : ℝ) ^ (-54 : Int) := by ring
      rw [h253_eq]
      linarith [show (1 + 2 * (2 : ℝ) ^ (-54 : Int)) * (1 - (2 : ℝ) ^ (-54 : Int)) =
        1 + (2 : ℝ) ^ (-54 : Int) - 2 * ((2 : ℝ) ^ (-54 : Int)) ^ 2 by ring]
    have h253_pos : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-53 : Int) := by
      have := zpow_pos (by norm_num : (0 : ℝ) < 2) (-53 : Int); linarith
    have hm1 := mul_le_mul_of_nonneg_left hrt h253_pos
    have hm2 := mul_le_mul_of_nonneg_right hinv hx_pos.le
    rw [one_mul] at hm2; rw [← mul_assoc] at hm1
    exact hm2.trans hm1
  have ht10 : (((execAluList v (sf_156_2)).setPC (pcAt 4017)).setPC retPC).getReg .x10 = v.getReg .x14 := by
    simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero]
  have ht11 : (((execAluList v (sf_156_2)).setPC (pcAt 4017)).setPC retPC).getReg .x11 = candE := by
    simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hv15]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero]
  refine ⟨_, _, _, (((c0.trans cAdj).trans cInit).trans cBs).trans (cEpi.trans cRet), rfl,
    by simp only [mem_setPC, mem_execAluList, hv_mem],
    fun reg hreg => by
      rw [getReg_setPC, getReg_setPC, getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl | rfl | rfl <;> decide), hv_oth reg hreg],
    by rw [ht10]; exact hv14_lo, by rw [ht11]; exact hcandE_bd,
    by rw [ht10, ht11]; exact hroot_lo, by rw [ht10, ht11]; exact hroot_hi, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega, by simp only [aluCycles, aluCycles1, List.length_cons, List.length_nil]; omega⟩

#print axioms w6_extract_top192_at
#print axioms w6_div192_to_128_at
#print axioms w6_f64_mul_at
#print axioms w6_f64_pow_at
#print axioms w6_f64_rth_root_at

end HermiteSVP.W6.ExecFloat
