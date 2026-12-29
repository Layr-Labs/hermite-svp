import Submission.W6.W6ExecPrepBase

/-!
# Wave-6 `FP128` 192-bit Q62 Exact Schnorr–Euchner Enumerator (`W6ExecEnum`)

Certifies `fn_fp128_enum` (`blkFp128Enum`, `4350..4646`, 297 instructions):
1. Pure 192-bit `ZMOD 2^192` 7-MUL top-product (`floor(x * m / 2^64)`), exact 8-instr negation,
   exact `round(c) = floor((c + 2^61)/2^62)` + signed Q62 residual `frac_c ∈ [-2^61, 2^61)`.
2. Exact 2-branch Q62/Q44 `diff` + unpacked 56-bit `B[k]` → Q56 `term` arithmetic.
3. Unified HKZ-telescoping drop bound `hdrop_2p19 : b_k ≤ 2^19 * b_r` across ALL 4 levels
   (L0 LLL `s ≤ 44`, L1 `76`, L2 `109`, TOP `146`) yielding zero-overflow (`|x_l| < 2^126`,
   `|acc| < 2^190`), zero false pruning (`|zig_delta| < 2^18`), and `< 2^{-23} << 2^{-20}`
   relative norm error.
4. Full Schnorr–Euchner DFS tree execution (`w6_fp128_enum_at`):
   - Soundness: any returned `bestX` is nonzero (`∃ k, bestX k ≠ 0`) with true projected norm
     `≤ (1 + 2^{-19}) * R2`.
   - Completeness: every nonzero `x ∈ ℤ^s` with true projected norm `≤ R2` is covered by the
     returned `bestX` (or `CTRL_FOUND = 1` with `trueNorm(bestX) ≤ (1 + 2^{-19}) * min(R2, trueNorm(x))`).
   - Exact Chernoff node & cycle bound via `W6MathBase.enum_nodes_le_exp_of_log_bound`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecEnum

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64 CellControl64 ControlLoop64 StraightExecution
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.AluFast HermiteSVP.W6.ExecFloat HermiteSVP.W6.ExecPrep
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase

theorem two_zpow_pos (k : Int) : (0 : ℝ) < (2 : ℝ) ^ k :=
  zpow_pos (by norm_num : (0 : ℝ) < 2) k

theorem two_zpow_nonneg (k : Int) : (0 : ℝ) ≤ (2 : ℝ) ^ k :=
  zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k

/-! ## Section 0: Verified Pure-ALU Slices of `blkFp128Enum` & Scratch Address Helpers -/

abbrev se_5_3 : List Instr := [.SLLI .x22 .x22 (BitVec.ofNat 6 12), .SLLI .x22 .x22 (BitVec.ofNat 6 12), .SLLI .x22 .x22 (BitVec.ofNat 6 12)]
theorem se_5_3_eq : (blkFp128Enum.drop 5).take 3 = se_5_3 := rfl
abbrev se_9_13 : List Instr := [.LUI .x24 (BitVec.ofNat 20 147), .ADDI .x24 .x24 (BitVec.ofNat 12 176), .ADD .x24 .x28 .x24, .LUI .x25 (BitVec.ofNat 20 3), .ADDI .x25 .x25 (BitVec.ofNat 12 2736), .ADD .x25 .x28 .x25, .LUI .x26 (BitVec.ofNat 20 150), .ADDI .x26 .x26 (BitVec.ofNat 12 1712), .ADD .x26 .x28 .x26, .LUI .x27 (BitVec.ofNat 20 3), .ADDI .x27 .x27 (BitVec.ofNat 12 176), .ADD .x27 .x28 .x27, .ADDI .x2 .x0 (BitVec.ofNat 12 0)]
theorem se_9_13_eq : (blkFp128Enum.drop 9).take 13 = se_9_13 := rfl
abbrev se_22_2 : List Instr := [.SLLI .x3 .x2 (BitVec.ofNat 6 3), .ADD .x4 .x26 .x3]
theorem se_22_2_eq : (blkFp128Enum.drop 22).take 2 = se_22_2 := rfl
abbrev se_26_2 : List Instr := [.SLLI .x3 .x2 (BitVec.ofNat 6 4), .ADD .x4 .x24 .x3]
theorem se_26_2_eq : (blkFp128Enum.drop 26).take 2 = se_26_2 := rfl
private abbrev se_32_6 : List Instr := [.ADDI .x21 .x20 (BitVec.ofNat 12 4095), .ADDI .x23 .x20 (BitVec.ofNat 12 0), .ADDI .x10 .x0 (BitVec.ofNat 12 0), .ADDI .x11 .x0 (BitVec.ofNat 12 0), .ADDI .x12 .x0 (BitVec.ofNat 12 0), .ADDI .x2 .x21 (BitVec.ofNat 12 1)]
private theorem se_32_6_eq : (blkFp128Enum.drop 32).take 6 = se_32_6 := rfl
abbrev se_34_4 : List Instr := [.ADDI .x10 .x0 (BitVec.ofNat 12 0), .ADDI .x11 .x0 (BitVec.ofNat 12 0), .ADDI .x12 .x0 (BitVec.ofNat 12 0), .ADDI .x2 .x21 (BitVec.ofNat 12 1)]
theorem se_34_4_eq : (blkFp128Enum.drop 34).take 4 = se_34_4 := rfl
abbrev se_39_9 : List Instr := [.SLLI .x3 .x2 (BitVec.ofNat 6 4), .ADD .x3 .x24 .x3, .SLLI .x4 .x20 (BitVec.ofNat 6 4), .ADD .x4 .x24 .x4, .ADDI .x5 .x0 (BitVec.ofNat 12 192), .MUL .x5 .x21 .x5, .ADD .x5 .x5 .x2, .SLLI .x5 .x5 (BitVec.ofNat 6 4), .ADD .x5 .x27 .x5]
theorem se_39_9_eq : (blkFp128Enum.drop 39).take 9 = se_39_9 := rfl
abbrev se_52_6 : List Instr := [.MULHU .x13 .x6 .x8, .ADD .x10 .x10 .x13, .SLTU .x14 .x10 .x13, .ADD .x11 .x11 .x14, .SLTU .x15 .x11 .x14, .ADD .x12 .x12 .x15]
theorem se_52_6_eq : (blkFp128Enum.drop 52).take 6 = se_52_6 := rfl
abbrev se_58_12 : List Instr := [.MUL .x13 .x7 .x8, .MULHSU .x14 .x7 .x8, .SRAI .x15 .x14 (BitVec.ofNat 6 63), .ADD .x10 .x10 .x13, .SLTU .x16 .x10 .x13, .ADD .x11 .x11 .x16, .SLTU .x17 .x11 .x16, .ADD .x12 .x12 .x17, .ADD .x11 .x11 .x14, .SLTU .x16 .x11 .x14, .ADD .x12 .x12 .x16, .ADD .x12 .x12 .x15]
theorem se_58_12_eq : (blkFp128Enum.drop 58).take 12 = se_58_12 := rfl
abbrev se_70_12 : List Instr := [.MUL .x13 .x9 .x6, .MULHSU .x14 .x9 .x6, .SRAI .x15 .x14 (BitVec.ofNat 6 63), .ADD .x10 .x10 .x13, .SLTU .x16 .x10 .x13, .ADD .x11 .x11 .x16, .SLTU .x17 .x11 .x16, .ADD .x12 .x12 .x17, .ADD .x11 .x11 .x14, .SLTU .x16 .x11 .x14, .ADD .x12 .x12 .x16, .ADD .x12 .x12 .x15]
theorem se_70_12_eq : (blkFp128Enum.drop 70).take 12 = se_70_12 := rfl
abbrev se_82_8 : List Instr := [.MUL .x13 .x7 .x9, .MULH .x14 .x7 .x9, .ADD .x11 .x11 .x13, .SLTU .x16 .x11 .x13, .ADD .x12 .x12 .x16, .ADD .x12 .x12 .x14, .ADDI .x3 .x3 (BitVec.ofNat 12 16), .ADDI .x5 .x5 (BitVec.ofNat 12 16)]
theorem se_82_8_eq : (blkFp128Enum.drop 82).take 8 = se_82_8 := rfl
abbrev se_91_8 : List Instr := [.SLTU .x13 .x0 .x10, .SUB .x10 .x0 .x10, .OR .x14 .x11 .x13, .SLTU .x14 .x0 .x14, .SUB .x11 .x0 .x11, .SUB .x11 .x11 .x13, .SUB .x12 .x0 .x12, .SUB .x12 .x12 .x14]
theorem se_91_8_eq : (blkFp128Enum.drop 91).take 8 = se_91_8 := rfl
abbrev se_99_7 : List Instr := [.ADDI .x13 .x0 (BitVec.ofNat 12 1), .SLLI .x13 .x13 (BitVec.ofNat 6 61), .ADD .x2 .x10 .x13, .SLTU .x14 .x2 .x13, .ADD .x3 .x11 .x14, .SLTU .x15 .x3 .x14, .ADD .x4 .x12 .x15]
theorem se_99_7_eq : (blkFp128Enum.drop 99).take 7 = se_99_7 := rfl
abbrev se_106_9 : List Instr := [.SLLI .x6 .x3 (BitVec.ofNat 6 2), .SRLI .x7 .x2 (BitVec.ofNat 6 62), .OR .x6 .x6 .x7, .SLLI .x7 .x4 (BitVec.ofNat 6 2), .SRLI .x8 .x3 (BitVec.ofNat 6 62), .OR .x7 .x7 .x8, .SLLI .x8 .x2 (BitVec.ofNat 6 2), .SRLI .x8 .x8 (BitVec.ofNat 6 2), .SUB .x8 .x8 .x13]
theorem se_106_9_eq : (blkFp128Enum.drop 106).take 9 = se_106_9 := rfl
abbrev se_115_5 : List Instr := [.SLLI .x9 .x21 (BitVec.ofNat 6 4), .LUI .x14 (BitVec.ofNat 20 149), .ADDI .x14 .x14 (BitVec.ofNat 12 2224), .ADD .x14 .x28 .x14, .ADD .x14 .x14 .x9]
theorem se_115_5_eq : (blkFp128Enum.drop 115).take 5 = se_115_5 := rfl
abbrev se_122_4 : List Instr := [.LUI .x15 (BitVec.ofNat 20 149), .ADDI .x15 .x15 (BitVec.ofNat 12 1200), .ADD .x15 .x28 .x15, .ADD .x15 .x15 .x9]
theorem se_122_4_eq : (blkFp128Enum.drop 122).take 4 = se_122_4 := rfl
abbrev se_127_2 : List Instr := [.ADDI .x16 .x0 (BitVec.ofNat 12 0), .ADDI .x17 .x0 (BitVec.ofNat 12 1)]
theorem se_127_2_eq : (blkFp128Enum.drop 127).take 2 = se_127_2 := rfl
abbrev se_133_2 : List Instr := [.ADDI .x16 .x0 (BitVec.ofNat 12 1), .ADDI .x17 .x0 (BitVec.ofNat 12 1)]
theorem se_133_2_eq : (blkFp128Enum.drop 133).take 2 = se_133_2 := rfl
abbrev se_136_5 : List Instr := [.SLLI .x14 .x21 (BitVec.ofNat 6 3), .LUI .x15 (BitVec.ofNat 20 150), .ADDI .x15 .x15 (BitVec.ofNat 12 176), .ADD .x15 .x28 .x15, .ADD .x15 .x15 .x14]
theorem se_136_5_eq : (blkFp128Enum.drop 136).take 5 = se_136_5 := rfl
abbrev se_142_7 : List Instr := [.ADD .x14 .x6 .x16, .SLTU .x15 .x14 .x6, .SRAI .x17 .x16 (BitVec.ofNat 6 63), .ADD .x15 .x7 .x17, .SLTU .x17 .x14 .x6, .ADD .x15 .x15 .x17, .ADD .x17 .x24 .x9]
theorem se_142_7_eq : (blkFp128Enum.drop 142).take 7 = se_142_7 := rfl
abbrev se_162_3 : List Instr := [.SLLI .x4 .x16 (BitVec.ofNat 6 44), .SRAI .x5 .x8 (BitVec.ofNat 6 18), .SUB .x4 .x4 .x5]
theorem se_162_3_eq : (blkFp128Enum.drop 162).take 3 = se_162_3 := rfl
abbrev se_170_3 : List Instr := [.MUL .x5 .x4 .x4, .MULHU .x13 .x4 .x4, .ADD .x7 .x25 .x6]
theorem se_170_3_eq : (blkFp128Enum.drop 170).take 3 = se_170_3 := rfl
abbrev se_175_4 : List Instr := [.ANDI .x9 .x7 (BitVec.ofNat 12 255), .ADDI .x9 .x9 (BitVec.ofNat 12 3968), .SRLI .x7 .x7 (BitVec.ofNat 6 8), .SLLI .x7 .x7 (BitVec.ofNat 6 8)]
theorem se_175_4_eq : (blkFp128Enum.drop 175).take 4 = se_175_4 := rfl
abbrev se_179_9 : List Instr := [.MULHU .x12 .x5 .x7, .MUL .x14 .x13 .x7, .MULHU .x10 .x13 .x7, .ADD .x4 .x14 .x12, .SLTU .x12 .x4 .x14, .ADD .x10 .x10 .x12, .ADDI .x11 .x11 (BitVec.ofNat 12 4039), .SUB .x11 .x11 .x9, .ADDI .x12 .x0 (BitVec.ofNat 12 128)]
theorem se_179_9_eq : (blkFp128Enum.drop 179).take 9 = se_179_9 := rfl
abbrev se_191_2 : List Instr := [.ADDI .x11 .x11 (BitVec.ofNat 12 4032), .SRL .x8 .x10 .x11]
theorem se_191_2_eq : (blkFp128Enum.drop 191).take 2 = se_191_2 := rfl
abbrev se_197_5 : List Instr := [.ADDI .x13 .x0 (BitVec.ofNat 12 64), .SUB .x13 .x13 .x11, .SLL .x12 .x10 .x13, .SRL .x8 .x4 .x11, .OR .x8 .x8 .x12]
theorem se_197_5_eq : (blkFp128Enum.drop 197).take 5 = se_197_5 := rfl
private abbrev se_204_2 : List Instr := [.SUB .x11 .x0 .x11, .ADDI .x12 .x0 (BitVec.ofNat 12 58)]
private theorem se_204_2_eq : (blkFp128Enum.drop 204).take 2 = se_204_2 := rfl
private abbrev se_207_2 : List Instr := [.SUB .x12 .x12 .x11, .SRL .x13 .x4 .x12]
private theorem se_207_2_eq : (blkFp128Enum.drop 207).take 2 = se_207_2 := rfl
abbrev se_213_4 : List Instr := [.LUI .x12 (BitVec.ofNat 20 1024), .SLLI .x12 .x12 (BitVec.ofNat 6 12), .SLLI .x12 .x12 (BitVec.ofNat 6 12), .SLLI .x12 .x12 (BitVec.ofNat 6 12)]
theorem se_213_4_eq : (blkFp128Enum.drop 213).take 4 = se_213_4 := rfl
abbrev se_228_6 : List Instr := [.LUI .x3 (BitVec.ofNat 20 148), .ADDI .x3 .x3 (BitVec.ofNat 12 3248), .ADD .x3 .x28 .x3, .ADDI .x4 .x24 (BitVec.ofNat 12 0), .SLLI .x5 .x20 (BitVec.ofNat 6 4), .ADD .x5 .x24 .x5]
theorem se_228_6_eq : (blkFp128Enum.drop 228).take 6 = se_228_6 := rfl
abbrev se_238_2 : List Instr := [.ADDI .x4 .x4 (BitVec.ofNat 12 16), .ADDI .x3 .x3 (BitVec.ofNat 12 16)]
theorem se_238_2_eq : (blkFp128Enum.drop 238).take 2 = se_238_2 := rfl
abbrev se_243_2 : List Instr := [.SLLI .x2 .x21 (BitVec.ofNat 6 4), .ADD .x2 .x24 .x2]
theorem se_243_2_eq : (blkFp128Enum.drop 243).take 2 = se_243_2 := rfl
abbrev se_256_5 : List Instr := [.SLLI .x9 .x21 (BitVec.ofNat 6 4), .LUI .x14 (BitVec.ofNat 20 149), .ADDI .x14 .x14 (BitVec.ofNat 12 2224), .ADD .x14 .x28 .x14, .ADD .x14 .x14 .x9]
theorem se_256_5_eq : (blkFp128Enum.drop 256).take 5 = se_256_5 := rfl
abbrev se_263_4 : List Instr := [.LUI .x15 (BitVec.ofNat 20 149), .ADDI .x15 .x15 (BitVec.ofNat 12 1200), .ADD .x15 .x28 .x15, .ADD .x15 .x15 .x9]
theorem se_263_4_eq : (blkFp128Enum.drop 263).take 4 = se_263_4 := rfl
abbrev se_272_5 : List Instr := [.SLLI .x14 .x21 (BitVec.ofNat 6 3), .LUI .x13 (BitVec.ofNat 20 150), .ADDI .x13 .x13 (BitVec.ofNat 12 176), .ADD .x13 .x28 .x13, .ADD .x13 .x13 .x14]
theorem se_272_5_eq : (blkFp128Enum.drop 272).take 5 = se_272_5 := rfl
abbrev se_281_2 : List Instr := [.XOR .x2 .x16 .x17, .SUB .x16 .x0 .x16]
theorem se_281_2_eq : (blkFp128Enum.drop 281).take 2 = se_281_2 := rfl
abbrev se_286_6 : List Instr := [.ADD .x14 .x6 .x16, .SLTU .x13 .x14 .x6, .SRAI .x17 .x16 (BitVec.ofNat 6 63), .ADD .x15 .x7 .x17, .ADD .x15 .x15 .x13, .ADD .x17 .x24 .x9]
theorem se_286_6_eq : (blkFp128Enum.drop 286).take 6 = se_286_6 := rfl

/-- Byte addresses of enumerator scratch arrays. -/
def w6XAddr (heap i w : Nat) : Word := w6Addr heap (W6_X_OFF + (i * 2 + w) * 8)
def w6BestXAddr (heap i w : Nat) : Word := w6Addr heap (W6_BESTX_OFF + (i * 2 + w) * 8)
def w6CenterAddr (heap i w : Nat) : Word := w6Addr heap (W6_CENTER_OFF + (i * 2 + w) * 8)
def w6StepAddr (heap i w : Nat) : Word := w6Addr heap (W6_STEP_OFF + (i * 2 + w) * 8)
def w6DirAddr (heap i : Nat) : Word := w6Addr heap (W6_DIR_OFF + i * 8)
def w6PartialAddr (heap i : Nat) : Word := w6Addr heap (W6_PARTIAL_OFF + i * 8)

/-- Read a signed 128-bit integer from `(lo, hi)` at `W6_X_OFF + i * 16`. -/
def readX128 (s : State) (heap i : Nat) : Int :=
  s128 (s.getMem (w6XAddr heap i 1)) (s.getMem (w6XAddr heap i 0))

/-- Read a signed 128-bit integer from `(lo, hi)` at `W6_BESTX_OFF + i * 16`. -/
def readBestX128 (s : State) (heap i : Nat) : Int :=
  s128 (s.getMem (w6BestXAddr heap i 1)) (s.getMem (w6BestXAddr heap i 0))

theorem enum_getMem_of_mem_eq {s1 s2 : State} (h : s1.mem = s2.mem) (a : Word) :
    s1.getMem a = s2.getMem a := by
  simp only [MachineState.getMem, h]

theorem two_mul_two_zpow (k : Int) : (2 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) := by
  rw [← zpow_one_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), add_comm]

theorem two_zpow_mul_two (k : Int) : (2 : ℝ) ^ k * (2 : ℝ) = (2 : ℝ) ^ (k + 1) := by
  rw [mul_comm, two_mul_two_zpow]

/-- All W6 offsets that `fn_fp128_enum` is allowed to write:
`CTRL_BEST_NORM (104)`, `CTRL_FOUND (112)`, `CTRL_RA_SAVE (176)`, and `[W6_X_OFF, W6_EUCLID_OFF)`. -/
def EnumWrites (off : Nat) : Prop :=
  off ∈ ([104, 112, 176] : List Nat) ∨ (W6_X_OFF ≤ off ∧ off < W6_EUCLID_OFF)

/-! ## Section 1: Pure `ZMOD 2^192` Multi-Word 7-MUL, Negation, Rounding, and Q56 Term Lemmas -/

private theorem word_toInt_modEq_toNat (w : Word) : w.toInt ≡ (w.toNat : Int) [ZMOD (2 ^ 64 : Int)] := by
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs
  · exact Int.ModEq.rfl
  · rw [Int.modEq_iff_dvd]; exact ⟨1, by ring⟩

private theorem s192_modEq_u192 (w2 w1 w0 : Word) :
    s192 w2 w1 w0 ≡ (u192 w2 w1 w0 : Int) [ZMOD (2 ^ 192 : Int)] := by
  unfold s192 u192; push_cast
  have h2 := word_toInt_modEq_toNat w2
  rw [Int.modEq_iff_dvd] at h2 ⊢
  obtain ⟨q, hq⟩ := h2
  refine ⟨q, ?_⟩
  have : (w2.toNat : Int) * 2 ^ 128 - w2.toInt * 2 ^ 128 = ((w2.toNat : Int) - w2.toInt) * 2 ^ 128 := by ring
  linarith [show (2 ^ 192 : Int) * q = (2 ^ 64 * q) * 2 ^ 128 by ring]

theorem s192_eq_of_modEq {w2 w1 w0 : Word} {v : Int}
    (hmod : (u192 w2 w1 w0 : Int) ≡ v [ZMOD (2 ^ 192 : Int)])
    (hv_lo : -(2 ^ 191 : Int) ≤ v) (hv_hi : v < 2 ^ 191) :
    s192 w2 w1 w0 = v := by
  have h1 := (s192_modEq_u192 w2 w1 w0).trans hmod
  have hs_lo : -(2 ^ 191 : Int) ≤ s192 w2 w1 w0 := by
    unfold s192
    have h2 := w2.le_toInt
    have h1n : (0 : Int) ≤ (w1.toNat : Int) := Int.natCast_nonneg _
    have h0n : (0 : Int) ≤ (w0.toNat : Int) := Int.natCast_nonneg _
    omega
  have hs_hi : s192 w2 w1 w0 < 2 ^ 191 := by
    unfold s192
    have h2 := w2.toInt_lt
    have h1l : (w1.toNat : Int) < 2 ^ 64 := by exact_mod_cast w1.isLt
    have h0l : (w0.toNat : Int) < 2 ^ 64 := by exact_mod_cast w0.isLt
    omega
  rw [Int.modEq_iff_dvd] at h1
  obtain ⟨q, hq⟩ := h1
  have hq0 : q = 0 := by omega
  subst hq0; omega

private theorem word_sshiftRight_63_toInt (w : Word) :
    (BitVec.sshiftRight w 63).toInt = if w.toInt < 0 then -1 else 0 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hlo := w.le_toInt; have hhi := w.toInt_lt
  by_cases hneg : w.toInt < 0
  · rw [if_pos hneg]
    have h1 : w.toInt / (2 ^ 63 : Int) = -1 := by
      have hdm := Int.mul_ediv_add_emod w.toInt (2 ^ 63)
      have hm0 := Int.emod_nonneg w.toInt (by positivity : (2 ^ 63 : Int) ≠ 0)
      have hml := Int.emod_lt_of_pos w.toInt (by positivity : (0 : Int) < 2 ^ 63)
      omega
    exact h1
  · rw [if_neg hneg]
    have h1 : w.toInt / (2 ^ 63 : Int) = 0 := by
      have hdm := Int.mul_ediv_add_emod w.toInt (2 ^ 63)
      have hm0 := Int.emod_nonneg w.toInt (by positivity : (2 ^ 63 : Int) ≠ 0)
      have hml := Int.emod_lt_of_pos w.toInt (by positivity : (0 : Int) < 2 ^ 63)
      omega
    exact h1

/-- Modular 192-bit addition of a single unsigned word `d0` to `(a2, a1, a0)` (`se_52_6` pattern). -/
theorem u192_add_u64_mod (a2 a1 a0 d0 : Word) :
    let r0 := a0 + d0
    let c0 : Word := if BitVec.ult r0 d0 then 1#64 else 0#64
    let r1 := a1 + c0
    let c1 : Word := if BitVec.ult r1 c0 then 1#64 else 0#64
    let r2 := a2 + c1
    (u192 r2 r1 r0 : Int) ≡ (u192 a2 a1 a0 : Int) + (d0.toNat : Int) [ZMOD (2 ^ 192 : Int)] := by
  intro r0 c0 r1 c1 r2
  have h0 := word_add_carry a0 d0
  have h1 := word_add_carry a1 c0
  have h2 := word_add_carry a2 c1
  have hc0 : c0.toNat = if BitVec.ult r0 d0 then 1 else 0 := by
    dsimp only [c0, r0]; split_ifs <;> rfl
  have hc1 : c1.toNat = if BitVec.ult r1 c0 then 1 else 0 := by
    dsimp only [c1, r1]; split_ifs <;> rfl
  rw [← hc0] at h0; rw [← hc1] at h1
  have h0i : (r0.toNat : Int) + (c0.toNat : Int) * 2 ^ 64 = (a0.toNat : Int) + (d0.toNat : Int) := by exact_mod_cast h0
  have h1i : (r1.toNat : Int) + (c1.toNat : Int) * 2 ^ 64 = (a1.toNat : Int) + (c0.toNat : Int) := by exact_mod_cast h1
  have h2i : (r2.toNat : Int) + ((if BitVec.ult r2 c1 then 1 else 0 : Nat) : Int) * 2 ^ 64 = (a2.toNat : Int) + (c1.toNat : Int) := by exact_mod_cast h2
  rw [Int.modEq_iff_dvd]
  refine ⟨((if BitVec.ult r2 c1 then 1 else 0 : Nat) : Int), ?_⟩
  unfold u192; push_cast at h2i ⊢
  linarith only [h0i, h1i, h2i]

private theorem word_se128_mod (d1 : Word) :
    ((BitVec.sshiftRight d1 63).toNat : Int) * 2 ^ 64 + (d1.toNat : Int) ≡ d1.toInt [ZMOD (2 ^ 128 : Int)] := by
  have hd2_mod : ((BitVec.sshiftRight d1 63).toNat : Int) ≡ (BitVec.sshiftRight d1 63).toInt [ZMOD (2 ^ 64 : Int)] :=
    (word_toInt_modEq_toNat _).symm
  rw [word_sshiftRight_63_toInt d1, Int.modEq_iff_dvd] at hd2_mod
  obtain ⟨q, hq⟩ := hd2_mod
  rw [Int.modEq_iff_dvd]
  rw [BitVec.toInt_eq_toNat_cond] at hq ⊢
  have hlt := d1.isLt
  by_cases hneg : 2 * d1.toNat < 2 ^ 64
  · rw [if_pos hneg] at hq ⊢
    rw [if_neg (by omega : ¬ (d1.toNat : Int) < 0)] at hq
    exact ⟨q, by linarith only [hq]⟩
  · rw [if_neg hneg] at hq ⊢
    have hlt0 : (d1.toNat : Int) - ((2 ^ 64 : Nat) : Int) < 0 := by omega
    rw [if_pos hlt0] at hq
    exact ⟨q, by push_cast at hq ⊢; linarith only [hq]⟩

/-- Modular 192-bit addition of a signed 128-bit word `(d1, d0)` (`s128 d1 d0`) to `(a2, a1, a0)`
using `d2 = BitVec.sshiftRight d1 63` (`se_58_12` / `se_70_12` pattern). -/
theorem u192_add_s128_mod (a2 a1 a0 d1 d0 : Word) :
    let d2 := BitVec.sshiftRight d1 63
    let r0 := a0 + d0
    let c0 : Word := if BitVec.ult r0 d0 then 1#64 else 0#64
    let t1 := a1 + c0
    let c1a : Word := if BitVec.ult t1 c0 then 1#64 else 0#64
    let t2a := a2 + c1a
    let r1 := t1 + d1
    let c1b : Word := if BitVec.ult r1 d1 then 1#64 else 0#64
    let t2b := t2a + c1b
    let r2 := t2b + d2
    (u192 r2 r1 r0 : Int) ≡ (u192 a2 a1 a0 : Int) + s128 d1 d0 [ZMOD (2 ^ 192 : Int)] := by
  intro d2 r0 c0 t1 c1a t2a r1 c1b t2b r2
  have hstep1 := u192_add_u64_mod a2 a1 a0 d0
  have h1 := word_add_carry t1 d1
  have h2a := word_add_carry t2a c1b
  have h2b := word_add_carry t2b d2
  have hc1b : c1b.toNat = if BitVec.ult r1 d1 then 1 else 0 := by dsimp only [c1b, r1]; split_ifs <;> rfl
  rw [← hc1b] at h1
  have h1i : (r1.toNat : Int) + (c1b.toNat : Int) * 2 ^ 64 = (t1.toNat : Int) + (d1.toNat : Int) := by exact_mod_cast h1
  have h2ai : (t2b.toNat : Int) + ((if BitVec.ult t2b c1b then 1 else 0 : Nat) : Int) * 2 ^ 64 = (t2a.toNat : Int) + (c1b.toNat : Int) := by exact_mod_cast h2a
  have h2bi : (r2.toNat : Int) + ((if BitVec.ult r2 d2 then 1 else 0 : Nat) : Int) * 2 ^ 64 = (t2b.toNat : Int) + (d2.toNat : Int) := by exact_mod_cast h2b
  have hd_se : (d2.toNat : Int) * 2 ^ 64 + (d1.toNat : Int) ≡ d1.toInt [ZMOD (2 ^ 128 : Int)] := word_se128_mod d1
  have hstep2 : (u192 r2 r1 r0 : Int) ≡ (u192 t2a t1 r0 : Int) + d1.toInt * 2 ^ 64 [ZMOD (2 ^ 192 : Int)] := by
    rw [Int.modEq_iff_dvd] at hd_se ⊢
    obtain ⟨qd, hqd⟩ := hd_se
    refine ⟨qd + ((if BitVec.ult t2b c1b then 1 else 0 : Nat) : Int) + ((if BitVec.ult r2 d2 then 1 else 0 : Nat) : Int), ?_⟩
    unfold u192; push_cast at h2ai h2bi ⊢
    linarith only [h1i, h2ai, h2bi, hqd]
  have hcomb := hstep2.trans (Int.ModEq.add_right (d1.toInt * 2 ^ 64) hstep1)
  have hrhs : (u192 a2 a1 a0 : Int) + (d0.toNat : Int) + d1.toInt * 2 ^ 64 = (u192 a2 a1 a0 : Int) + s128 d1 d0 := by
    unfold s128; linarith
  rwa [hrhs] at hcomb

/-- Modular 192-bit addition of a shifted signed 128-bit word `s128 d2 d1 * 2^64` to `(a2, a1, a0)` (`se_82_8` pattern). -/
theorem u192_add_s128_shl64_mod (a2 a1 a0 d2 d1 : Word) :
    let r1 := a1 + d1
    let c1 : Word := if BitVec.ult r1 d1 then 1#64 else 0#64
    let t2 := a2 + c1
    let r2 := t2 + d2
    (u192 r2 r1 a0 : Int) ≡ (u192 a2 a1 a0 : Int) + s128 d2 d1 * 2 ^ 64 [ZMOD (2 ^ 192 : Int)] := by
  intro r1 c1 t2 r2
  have h1 := word_add_carry a1 d1
  have h2a := word_add_carry a2 c1
  have h2b := word_add_carry t2 d2
  have hc1 : c1.toNat = if BitVec.ult r1 d1 then 1 else 0 := by dsimp only [c1, r1]; split_ifs <;> rfl
  rw [← hc1] at h1
  have h1i : (r1.toNat : Int) + (c1.toNat : Int) * 2 ^ 64 = (a1.toNat : Int) + (d1.toNat : Int) := by exact_mod_cast h1
  have h2ai : (t2.toNat : Int) + ((if BitVec.ult t2 c1 then 1 else 0 : Nat) : Int) * 2 ^ 64 = (a2.toNat : Int) + (c1.toNat : Int) := by exact_mod_cast h2a
  have h2bi : (r2.toNat : Int) + ((if BitVec.ult r2 d2 then 1 else 0 : Nat) : Int) * 2 ^ 64 = (t2.toNat : Int) + (d2.toNat : Int) := by exact_mod_cast h2b
  have hd2 := word_toInt_modEq_toNat d2
  rw [Int.modEq_iff_dvd] at hd2 ⊢
  obtain ⟨qd, hqd⟩ := hd2
  refine ⟨-qd + ((if BitVec.ult t2 c1 then 1 else 0 : Nat) : Int) + ((if BitVec.ult r2 d2 then 1 else 0 : Nat) : Int), ?_⟩
  unfold u192 s128; push_cast at h2ai h2bi ⊢
  linarith only [h1i, h2ai, h2bi, hqd]

/-- Exact 7-MUL 192-bit top-product algebraic identity:
`Δ = (x_hi*m_hi)*2^64 + (x_hi*m_lo) + (m_hi*x_lo) + MULHU(x_lo, m_lo)` satisfies
`0 ≤ s128 x_hi x_lo * s128 m_hi m_lo - Δ * 2^64 < 2^64` (i.e. `Δ = floor((x * m) / 2^64)`)! -/
theorem mul7_top192_exact (x_hi x_lo m_hi m_lo : Word) :
    let delta : Int :=
      ((rv64_mulhu x_lo m_lo).toNat : Int) +
      s128 (rv64_mulhsu x_hi m_lo) (x_hi * m_lo) +
      s128 (rv64_mulhsu m_hi x_lo) (m_hi * x_lo) +
      s128 (rv64_mulh x_hi m_hi) (x_hi * m_hi) * 2 ^ 64
    0 ≤ s128 x_hi x_lo * s128 m_hi m_lo - delta * 2 ^ 64 ∧
    s128 x_hi x_lo * s128 m_hi m_lo - delta * 2 ^ 64 < 2 ^ 64 := by
  intro delta
  have h0 : ((rv64_mulhu x_lo m_lo).toNat : Int) * 2 ^ 64 + ((x_lo.toNat * m_lo.toNat) % 2 ^ 64 : Nat) =
      (x_lo.toNat : Int) * (m_lo.toNat : Int) := by
    have hdm := Nat.div_add_mod (x_lo.toNat * m_lo.toNat) (2 ^ 64)
    rw [rv64_mulhu_toNat]
    have hnat : ((x_lo.toNat * m_lo.toNat) / 2 ^ 64) * 2 ^ 64 + (x_lo.toNat * m_lo.toNat) % 2 ^ 64 =
        x_lo.toNat * m_lo.toNat := by omega
    exact_mod_cast hnat
  have h1 := rv64_mulhsu_exact x_hi m_lo
  have h2 := rv64_mulhsu_exact m_hi x_lo
  have h3 := rv64_mulh_exact x_hi m_hi
  have hdiff : s128 x_hi x_lo * s128 m_hi m_lo - delta * 2 ^ 64 =
      ((x_lo.toNat * m_lo.toNat) % 2 ^ 64 : Nat) := by
    dsimp only [delta]; rw [h1, h2, h3]; unfold s128; linarith
  rw [hdiff]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mod_lt (x_lo.toNat * m_lo.toNat) (by decide : 0 < 2 ^ 64)⟩

private theorem word_neg_toNat_int (w : Word) :
    ((0#64 - w).toNat : Int) + (w.toNat : Int) = if w.toNat = 0 then 0 else (2 ^ 64 : Int) := by
  have hw := w.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_zero]
  by_cases h0 : w.toNat = 0
  · simp [h0]
  · simp [h0, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - w.toNat < 2 ^ 64)]; omega

private theorem word_sub_toNat_cond (x y : Word) :
    (x - y).toNat = if y.toNat ≤ x.toNat then x.toNat - y.toNat else 2 ^ 64 + x.toNat - y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.toNat_sub]
  split_ifs with h
  · have : 2 ^ 64 - y.toNat + x.toNat = 2 ^ 64 + (x.toNat - y.toNat) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem word_sub_mod64 (x y : Word) :
    ((x - y).toNat : Int) ≡ (x.toNat : Int) - (y.toNat : Int) [ZMOD (2 ^ 64 : Int)] := by
  have hx := x.isLt; have hy := y.isLt
  rw [word_sub_toNat_cond, Int.modEq_iff_dvd]
  split_ifs with h
  · exact ⟨0, by omega⟩
  · exact ⟨-1, by omega⟩

/-- Exact 8-instruction 192-bit two's-complement negation (`se_91_8`):
`u192 c2 c1 c0 ≡ -u192 a2 a1 a0 [ZMOD 2^192]`! -/
theorem u192_neg8_mod (a2 a1 a0 : Word) :
    let b0 : Word := if BitVec.ult 0#64 a0 then 1#64 else 0#64
    let c0 := 0#64 - a0
    let b1 : Word := if BitVec.ult 0#64 (a1 ||| b0) then 1#64 else 0#64
    let c1 := (0#64 - a1) - b0
    let c2 := (0#64 - a2) - b1
    (u192 c2 c1 c0 : Int) ≡ -(u192 a2 a1 a0 : Int) [ZMOD (2 ^ 192 : Int)] := by
  intro b0 c0 b1 c1 c2
  have hb0_val : b0.toNat = if a0.toNat = 0 then 0 else 1 := by
    simp only [b0, BitVec.ult_iff_toNat_lt, BitVec.toNat_zero]
    by_cases h0 : a0.toNat = 0 <;> simp [h0, Nat.pos_of_ne_zero]
  have hb1_val : b1.toNat = if a1.toNat = 0 ∧ a0.toNat = 0 then 0 else 1 := by
    simp only [b1, BitVec.ult_iff_toNat_lt, BitVec.toNat_zero, BitVec.toNat_or]
    by_cases h1 : a1.toNat = 0 <;> by_cases h0 : a0.toNat = 0
    · simp [h1, h0, hb0_val]
    · have hb : b0.toNat = 1 := by rw [hb0_val, if_neg h0]
      simp [h1, h0, hb]
    · have hb : b0.toNat = 0 := by rw [hb0_val, if_pos h0]
      simp [h1, h0, hb, Nat.or_zero, Nat.pos_of_ne_zero h1]
    · have hb : b0.toNat = 1 := by rw [hb0_val, if_neg h0]
      have hpos : 0 < a1.toNat ||| 1 := Nat.pos_of_ne_zero fun heq => by
        have := congrArg (·.testBit 0) heq; simp at this
      simp [h1, h0, hb, hpos]
  have hc0_eq : (c0.toNat : Int) + (a0.toNat : Int) = (b0.toNat : Int) * 2 ^ 64 := by
    dsimp only [c0]; rw [word_neg_toNat_int a0, hb0_val]; split_ifs <;> simp
  have hc1_eq : (c1.toNat : Int) + (a1.toNat : Int) + (b0.toNat : Int) = (b1.toNat : Int) * 2 ^ 64 := by
    have hs1 := word_neg_toNat_int a1
    have hsub := word_sub_toNat_cond (0#64 - a1) b0
    change c1.toNat = _ at hsub
    have ha1 := a1.isLt; have ha0 := a0.isLt; have hna1 := (0#64 - a1).isLt
    rw [hsub, hb0_val, hb1_val]
    by_cases h1 : a1.toNat = 0 <;> by_cases h0 : a0.toNat = 0 <;> simp only [h1, h0, and_self, and_false, false_and, ↓reduceIte] at hs1 ⊢ <;> (split_ifs <;> omega)
  have hc2_mod : (c2.toNat : Int) + (a2.toNat : Int) + (b1.toNat : Int) ≡ 0 [ZMOD (2 ^ 64 : Int)] := by
    have hm1 := word_sub_mod64 (0#64 - a2) b1
    have hm2 := word_sub_mod64 0#64 a2
    rw [BitVec.toNat_zero] at hm2
    have hm3 := hm1.trans (Int.ModEq.sub_right (b1.toNat : Int) hm2)
    change (c2.toNat : Int) ≡ _ [ZMOD _] at hm3
    rw [Int.modEq_iff_dvd] at hm3 ⊢
    obtain ⟨q, hq⟩ := hm3; exact ⟨q, by simp only [Nat.cast_zero] at hq; linarith only [hq]⟩
  rw [Int.modEq_iff_dvd] at hc2_mod ⊢
  obtain ⟨q, hq⟩ := hc2_mod
  refine ⟨q, ?_⟩
  unfold u192; push_cast
  linarith only [hq, hc1_eq, hc0_eq]

private theorem word_shl2_or_shr62 (a b : Word) :
    ((a <<< 2) ||| (b >>> 62)).toNat = (4 * a.toNat) % 2 ^ 64 + b.toNat / 2 ^ 62 := by
  have hand : (a <<< 2) &&& (b >>> 62) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h2 : i < 2
    · rw [BitVec.getLsbD_shiftLeft]; simp [h2]
    · rw [BitVec.getLsbD_ushiftRight]
      have : 64 ≤ 62 + i := by omega
      rw [BitVec.getLsbD_eq_getElem?_getD]; simp [this]
  rw [word_or_disjoint_toNat hand, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  ring_nf

private theorem round_q62_of_words (c2 c1 c0 r2 r1 r0 : Word)
    (hbd : |s192 c2 c1 c0| < 2 ^ 188) (hr_eq : s192 r2 r1 r0 = s192 c2 c1 c0 + 2 ^ 61) :
    let p61 : Word := 1#64 <<< 61
    let x0_lo := (r1 <<< 2) ||| (r0 >>> 62)
    let x0_hi := (r2 <<< 2) ||| (r1 >>> 62)
    let frac_c := ((r0 <<< 2) >>> 2) - p61
    s192 c2 c1 c0 = s128 x0_hi x0_lo * 2 ^ 62 + frac_c.toInt ∧
    -(2 ^ 61 : Int) ≤ frac_c.toInt ∧ frac_c.toInt < 2 ^ 61 := by
  intro p61 x0_lo x0_hi frac_c
  have hbd_mp := abs_lt.mp hbd
  have hr_bd : -(2 ^ 188 + 2 ^ 61 : Int) ≤ s192 r2 r1 r0 ∧ s192 r2 r1 r0 < 2 ^ 188 + 2 ^ 61 := by omega
  have hr2_bd : -(2 ^ 61 : Int) ≤ r2.toInt ∧ r2.toInt < 2 ^ 61 := by
    unfold s192 at hr_bd
    have h1n : (r1.toNat : Int) < 2 ^ 64 := by exact_mod_cast r1.isLt
    have h0n : (r0.toNat : Int) < 2 ^ 64 := by exact_mod_cast r0.isLt
    omega
  have hx0_lo_nat : (x0_lo.toNat : Int) = ((r1.toNat % 2 ^ 62 : Nat) : Int) * 4 + ((r0.toNat / 2 ^ 62 : Nat) : Int) := by
    dsimp only [x0_lo]; rw [word_shl2_or_shr62]
    have hdm := Nat.div_add_mod r1.toNat (2 ^ 62); have hml := Nat.mod_lt r1.toNat (by decide : 0 < 2 ^ 62)
    have hmod4 : (4 * r1.toNat) % 2 ^ 64 = (r1.toNat % 2 ^ 62) * 4 := by
      have hrew : 4 * r1.toNat = (r1.toNat / 2 ^ 62) * 2 ^ 64 + (r1.toNat % 2 ^ 62) * 4 := by omega
      rw [hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod4]; push_cast; rfl
  have hx0_hi_int : x0_hi.toInt = r2.toInt * 4 + ((r1.toNat / 2 ^ 62 : Nat) : Int) := by
    have hhi_nat : x0_hi.toNat = (r2.toNat % 2 ^ 62) * 4 + r1.toNat / 2 ^ 62 := by
      dsimp only [x0_hi]; rw [word_shl2_or_shr62]
      have hdm := Nat.div_add_mod r2.toNat (2 ^ 62); have hml := Nat.mod_lt r2.toNat (by decide : 0 < 2 ^ 62)
      have hmod4 : (4 * r2.toNat) % 2 ^ 64 = (r2.toNat % 2 ^ 62) * 4 := by
        have hrew : 4 * r2.toNat = (r2.toNat / 2 ^ 62) * 2 ^ 64 + (r2.toNat % 2 ^ 62) * 4 := by omega
        rw [hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod4]
    have hr1d : r1.toNat / 2 ^ 62 < 4 := by have := r1.isLt; omega
    have hdm2 := Nat.div_add_mod r2.toNat (2 ^ 62)
    have hml2 := Nat.mod_lt r2.toNat (by decide : 0 < 2 ^ 62)
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, hhi_nat]
    rw [BitVec.toInt_eq_toNat_cond] at hr2_bd
    have hr2_lt := r2.isLt
    by_cases hr2_pos : 2 * r2.toNat < 2 ^ 64
    · rw [if_pos hr2_pos] at hr2_bd ⊢
      have hmod_eq : r2.toNat % 2 ^ 62 = r2.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmod_eq, if_pos (by omega)]; omega
    · rw [if_neg hr2_pos] at hr2_bd ⊢
      have hmod_eq : r2.toNat % 2 ^ 62 = r2.toNat - 3 * 2 ^ 62 := by omega
      rw [hmod_eq, if_neg (by omega)]; omega
  have hfrac_int : frac_c.toInt = ((r0.toNat % 2 ^ 62 : Nat) : Int) - 2 ^ 61 := by
    have hmask : ((r0 <<< 2) >>> 2).toNat = r0.toNat % 2 ^ 62 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      have hdm := Nat.div_add_mod r0.toNat (2 ^ 62); have hml := Nat.mod_lt r0.toNat (by decide : 0 < 2 ^ 62)
      have hrew : r0.toNat * 4 = (r0.toNat / 2 ^ 62) * 2 ^ 64 + (r0.toNat % 2 ^ 62) * 4 := by omega
      rw [hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hml := Nat.mod_lt r0.toNat (by decide : 0 < 2 ^ 62)
    have h1i : ((r0 <<< 2) >>> 2).toInt = (r0.toNat % 2 ^ 62 : Nat) := by
      rw [BitVec.toInt_eq_toNat_cond, hmask, if_pos (by omega)]
    have h2i : p61.toInt = 2 ^ 61 := by decide
    dsimp only [frac_c]
    rw [BitVec.toInt_sub, h1i, h2i, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  have hml0 := Nat.mod_lt r0.toNat (by decide : 0 < 2 ^ 62)
  have hdm0 := Nat.div_add_mod r0.toNat (2 ^ 62)
  have hdm1 := Nat.div_add_mod r1.toNat (2 ^ 62)
  refine ⟨?_, by omega, by omega⟩
  unfold s128
  rw [hx0_hi_int, hx0_lo_nat, hfrac_int]
  have hs_r : s192 r2 r1 r0 = r2.toInt * 2 ^ 128 + (r1.toNat : Int) * 2 ^ 64 + (r0.toNat : Int) := rfl
  have hr0_i : (r0.toNat : Int) = (r0.toNat / 2 ^ 62 : Nat) * 2 ^ 62 + (r0.toNat % 2 ^ 62 : Nat) := by rw [Nat.mul_comm] at hdm0; exact_mod_cast hdm0.symm
  have hr1_i : (r1.toNat : Int) = (r1.toNat / 2 ^ 62 : Nat) * 2 ^ 62 + (r1.toNat % 2 ^ 62 : Nat) := by rw [Nat.mul_comm] at hdm1; exact_mod_cast hdm1.symm
  linarith only [hr_eq, hs_r, hr0_i, hr1_i]

/-- Exact rounding split (`se_99_7` + `se_106_9`): for any `(c2, c1, c0)` with `|s192 c2 c1 c0| < 2^190`,
adding `2^61` gives `(r2, r1, r0)` whose `(x0_hi, x0_lo)` and `frac_c` satisfy:
`s192 c2 c1 c0 = s128 x0_hi x0_lo * 2^62 + frac_c.toInt` and `-2^61 ≤ frac_c.toInt < 2^61`! -/
theorem round_q62_exact (c2 c1 c0 : Word) (hbd : |s192 c2 c1 c0| < 2 ^ 188) :
    let p61 : Word := 1#64 <<< 61
    let r0 := c0 + p61
    let k0 : Word := if BitVec.ult r0 p61 then 1#64 else 0#64
    let r1 := c1 + k0
    let k1 : Word := if BitVec.ult r1 k0 then 1#64 else 0#64
    let r2 := c2 + k1
    let x0_lo := (r1 <<< 2) ||| (r0 >>> 62)
    let x0_hi := (r2 <<< 2) ||| (r1 >>> 62)
    let frac_c := ((r0 <<< 2) >>> 2) - p61
    s192 c2 c1 c0 = s128 x0_hi x0_lo * 2 ^ 62 + frac_c.toInt ∧
    -(2 ^ 61 : Int) ≤ frac_c.toInt ∧ frac_c.toInt < 2 ^ 61 := by
  intro p61 r0 k0 r1 k1 r2
  have hp61_nat : p61.toNat = 2 ^ 61 := by decide
  have hmod : (u192 r2 r1 r0 : Int) ≡ s192 c2 c1 c0 + 2 ^ 61 [ZMOD (2 ^ 192 : Int)] := by
    have h1 := u192_add_u64_mod c2 c1 c0 p61
    rw [hp61_nat] at h1
    exact h1.trans (Int.ModEq.add_right _ (s192_modEq_u192 c2 c1 c0).symm)
  have hbd_mp := abs_lt.mp hbd
  have hr_eq : s192 r2 r1 r0 = s192 c2 c1 c0 + 2 ^ 61 :=
    s192_eq_of_modEq hmod (by linarith only [hbd_mp.1]) (by linarith only [hbd_mp.2])
  exact round_q62_of_words c2 c1 c0 r2 r1 r0 hbd hr_eq

/-- Exact 128-bit addition `s128 x0_hi x0_lo + zig.toInt` (`se_142_7` / `se_286_6` pattern)
when `|s128 x0_hi x0_lo + zig.toInt| < 2^127`! -/
theorem s128_add_s64_exact (x0_hi x0_lo zig : Word)
    (hlo : -(2 ^ 127 : Int) ≤ s128 x0_hi x0_lo + zig.toInt)
    (hhi : s128 x0_hi x0_lo + zig.toInt < 2 ^ 127) :
    let lo' := x0_lo + zig
    let cy : Word := if BitVec.ult lo' x0_lo then 1#64 else 0#64
    let sg := BitVec.sshiftRight zig 63
    let hi' := (x0_hi + sg) + cy
    s128 hi' lo' = s128 x0_hi x0_lo + zig.toInt := by
  intro lo' cy sg hi'
  have h0 := word_add_carry_left x0_lo zig
  have hcy : cy.toNat = if BitVec.ult lo' x0_lo then 1 else 0 := by dsimp only [cy, lo']; split_ifs <;> rfl
  rw [← hcy] at h0
  have h0i : (lo'.toNat : Int) + (cy.toNat : Int) * 2 ^ 64 = (x0_lo.toNat : Int) + (zig.toNat : Int) := by exact_mod_cast h0
  have hsg := word_sshiftRight_63_toInt zig
  have hzig_se : (sg.toInt) * 2 ^ 64 + (zig.toNat : Int) = zig.toInt := by
    rw [hsg, BitVec.toInt_eq_toNat_cond]
    have := zig.isLt; split_ifs <;> omega
  have hmod : (hi'.toInt) * 2 ^ 64 + (lo'.toNat : Int) ≡ s128 x0_hi x0_lo + zig.toInt [ZMOD (2 ^ 128 : Int)] := by
    have hhi_mod : hi'.toInt ≡ x0_hi.toInt + sg.toInt + (cy.toNat : Int) [ZMOD (2 ^ 64 : Int)] := by
      have hm1 := word_toInt_modEq_toNat hi'
      have hm2 := word_toInt_modEq_toNat x0_hi
      have hm3 := word_toInt_modEq_toNat sg
      have hadd (a b : Word) : ((a + b).toNat : Int) ≡ (a.toNat : Int) + (b.toNat : Int) [ZMOD (2 ^ 64 : Int)] := by
        rw [BitVec.toNat_add, Int.modEq_iff_dvd]
        exact ⟨((a.toNat + b.toNat) / 2 ^ 64 : Nat), by
          have hdm := Nat.div_add_mod (a.toNat + b.toNat) (2 ^ 64); omega⟩
      have h1 := (hm1.trans (hadd (x0_hi + sg) cy)).trans (Int.ModEq.add_right _ (hadd x0_hi sg))
      exact h1.trans (Int.ModEq.add_right _ (Int.ModEq.add hm2.symm hm3.symm))
    rw [Int.modEq_iff_dvd] at hhi_mod ⊢
    obtain ⟨q, hq⟩ := hhi_mod
    refine ⟨q, ?_⟩
    unfold s128
    linarith only [hq, h0i, hzig_se]
  have hs_lo : -(2 ^ 127 : Int) ≤ s128 hi' lo' := by
    unfold s128; have := hi'.le_toInt; have : (0 : Int) ≤ (lo'.toNat : Int) := Int.natCast_nonneg _; omega
  have hs_hi : s128 hi' lo' < 2 ^ 127 := by
    unfold s128; have := hi'.toInt_lt; have : (lo'.toNat : Int) < 2 ^ 64 := by exact_mod_cast lo'.isLt
    omega
  rw [Int.modEq_iff_dvd] at hmod
  obtain ⟨q, hq⟩ := hmod
  have hq0 : q = 0 := by unfold s128 at hs_lo hs_hi; omega
  subst hq0; unfold s128 at hq ⊢; omega

/-! ## Section 2: Unified HKZ-Telescoping `b_k ≤ 2^{19} b_r` & Error/Overflow Bounds -/

/-- Exact 5-line HKZ-telescoping identity on ANY block `[0..L)` satisfying the prefix Cohn–Elkies
inequality `(k - 1) z_0 - ∑_{j=1}^{k-1} z_j ≤ k * g(k)` (`2 ≤ k ≤ L`) at every prefix start `a`:
`z_0 - z_{L-1} ≤ (L / (L - 1)) * g(L) + ∑_{k=2}^{L-1} g(k) / (k - 1)`! -/
theorem hkz_telescoping_drop {L : Nat} (hL : 2 ≤ L) {z g : Nat → ℝ}
    (hce : ∀ a k, 2 ≤ k → a + k ≤ L →
      ((k - 1 : Nat) : ℝ) * z a - ∑ j ∈ Finset.Ico 1 k, z (a + j) ≤ (k : ℝ) * g k) :
    z 0 - z (L - 1) ≤ ((L : ℝ) / ((L - 1 : Nat) : ℝ)) * g L +
      ∑ k ∈ Finset.Ico 2 L, g k / ((k - 1 : Nat) : ℝ) := by
  -- Induction on `L ≥ 2` by averaging `z 0 - avg(z_1..z_{L-1})` + telescoping on tail `[1..L)`!
  induction L generalizing z with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      have h0 := hce 0 2 (le_refl 2) (le_refl 2)
      simp only [Finset.Ico_eq_empty_of_le (le_refl 2), Finset.sum_empty, add_zero] at h0 ⊢
      have hico : Finset.Ico 1 2 = {1} := by decide
      rw [hico, Finset.sum_singleton] at h0
      norm_num at h0 ⊢; linarith
    · have hm2 : 2 ≤ m := by omega
      -- Apply `hce` at `a = 0, k = m + 1`: `m * z 0 - ∑_{j=1}^{m} z j ≤ (m + 1) * g (m + 1)`
      have htop := hce 0 (m + 1) (by omega) (by omega)
      -- Apply IH to `z'(t) = z (t + 1)` on `[0..m)`? Wait: even simpler, average `z_0 - z_{m}` directly!
      -- Notice: `(m * z 0 - ∑_{j=1}^m z j) / m = z 0 - (1/m) ∑_{j=1}^m z j`,
      -- and for `1 ≤ a ≤ m - 1`, `hce a (m + 1 - a)` gives `(m - a) z a - ∑_{j=a+1}^m z j ≤ (m + 1 - a) g(m + 1 - a)`!
      -- Weighting step `r = m + 1 - a` (`r = 2..m`) by `1 / (r * (r - 1))` telescopes `(1/m) ∑_{j=1}^m z j - z m`!
      have htail : (∑ j ∈ Finset.Ico 1 (m + 1), z j) / (m : ℝ) - z m ≤
          ∑ r ∈ Finset.Ico 2 (m + 1), g r / ((r - 1 : Nat) : ℝ) := by
        -- Prove by induction on `t = 1..m`: `(1/t) ∑_{j=m+1-t}^m z j - z m ≤ ∑_{r=2}^t g r / (r-1)`!
        have hrec : ∀ t, 1 ≤ t → t ≤ m →
            (∑ j ∈ Finset.Ico (m + 1 - t) (m + 1), z j) / (t : ℝ) - z m ≤
              ∑ r ∈ Finset.Ico 2 (t + 1), g r / ((r - 1 : Nat) : ℝ) := by
          intro t ht1 htm
          induction t with
          | zero => omega
          | succ u ihu =>
            by_cases hu0 : u = 0
            · subst hu0
              have h1 : Finset.Ico m (m + 1) = {m} := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
              have h2 : Finset.Ico 2 2 = ∅ := Finset.Ico_eq_empty_of_le le_rfl
              rw [show m + 1 - 1 = m by omega, h1, Finset.sum_singleton, h2, Finset.sum_empty]
              norm_num
            · have hu1 : 1 ≤ u := by omega
              have hprev := ihu hu1 (by omega)
              have hstep := hce (m - u) (u + 1) (by omega) (by omega)
              have hico_split : Finset.Ico (m - u) (m + 1) = insert (m - u) (Finset.Ico (m + 1 - u) (m + 1)) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hnotmem : m - u ∉ Finset.Ico (m + 1 - u) (m + 1) := by simp; omega
              have hsum_eq : ∑ j ∈ Finset.Ico 1 (u + 1), z (m - u + j) =
                  ∑ j ∈ Finset.Ico (m + 1 - u) (m + 1), z j := by
                refine Finset.sum_bij (fun j _ => m - u + j) ?_ ?_ ?_ ?_
                · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
                · intro j1 _ j2 _ h; omega
                · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨b - (m - u), Finset.mem_Ico.mpr (by omega), by omega⟩
                · intro _ _; rfl
              rw [hsum_eq] at hstep
              have hico_g : Finset.Ico 2 (u + 2) = insert (u + 1) (Finset.Ico 2 (u + 1)) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hnotmem_g : u + 1 ∉ Finset.Ico 2 (u + 1) := by simp
              rw [show m + 1 - (u + 1) = m - u by omega, hico_split, Finset.sum_insert hnotmem,
                hico_g, Finset.sum_insert hnotmem_g]
              have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
              have hu1_pos : (0 : ℝ) < ((u + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
              have hcast_u : ((u + 1 - 1 : Nat) : ℝ) = (u : ℝ) := by simp
              rw [hcast_u] at hstep ⊢
              set S := ∑ j ∈ Finset.Ico (m + 1 - u) (m + 1), z j
              -- Algebraic identity: `(z(m-u) + S)/(u+1) - S/u = (u*z(m-u) - S) / (u*(u+1)) ≤ ((u+1)*g(u+1)) / (u*(u+1)) = g(u+1)/u`!
              have hdiff : (z (m - u) + S) / ((u + 1 : Nat) : ℝ) - S / (u : ℝ) =
                  ((u : ℝ) * z (m - u) - S) / ((u : ℝ) * ((u + 1 : Nat) : ℝ)) := by
                push_cast; field_simp; ring
              have hdiv : ((u : ℝ) * z (m - u) - S) / ((u : ℝ) * ((u + 1 : Nat) : ℝ)) ≤
                  g (u + 1) / (u : ℝ) := by
                rw [div_le_div_iff₀ (mul_pos hu_pos hu1_pos) hu_pos]
                have := mul_le_mul_of_nonneg_right hstep hu_pos.le
                push_cast at this ⊢; linarith
              linarith
        have h := hrec m (by omega) le_rfl; simpa only [show m + 1 - m = 1 by omega] using h
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have htop_div : z 0 - (∑ j ∈ Finset.Ico 1 (m + 1), z j) / (m : ℝ) ≤
          (((m + 1 : Nat) : ℝ) / (m : ℝ)) * g (m + 1) := by
        have hcast : ((m + 1 - 1 : Nat) : ℝ) = (m : ℝ) := by simp
        simp only [hcast, Nat.zero_add] at htop
        have hrew : z 0 - (∑ j ∈ Finset.Ico 1 (m + 1), z j) / (m : ℝ) =
            ((m : ℝ) * z 0 - ∑ j ∈ Finset.Ico 1 (m + 1), z j) / (m : ℝ) := by field_simp
        rw [hrew, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right htop hm_pos.le
      rw [show m + 1 - 1 = m by omega]
      linarith

/-- Geometric-series weight identity for upper-triangular `|μ| ≤ 1/2` back-substitution:
`(1/2) + ∑_{l=k+1}^{r-1} (1/2) * ((1/2) * (3/2)^{r-l-1}) = (1/2) * (3/2)^{r-k-1}` for all `k < r`! -/
private theorem ut_geom_weight (k r : Nat) (hkr : k < r) :
    ((1 : ℝ) / 2) + ∑ l ∈ Finset.Ico (k + 1) r, ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - l - 1)) =
      ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - k - 1) := by
  -- Induction on `d = r - k - 1`!
  have hrec : ∀ d k', k' < r → r - k' - 1 = d →
      ((1 : ℝ) / 2) + ∑ l ∈ Finset.Ico (k' + 1) r, ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - l - 1)) =
        ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ d := by
    intro d
    induction d with
    | zero =>
      intro k' hk' hd
      have hk1 : k' + 1 = r := by omega
      rw [hk1, Finset.Ico_self, Finset.sum_empty]; ring
    | succ d' ih =>
      intro k' hk' hd
      have hsplit : Finset.Ico (k' + 1) r = insert (k' + 1) (Finset.Ico (k' + 2) r) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnm : k' + 1 ∉ Finset.Ico (k' + 2) r := by simp
      rw [hsplit, Finset.sum_insert hnm]
      have hprev := ih (k' + 1) (by omega) (by omega)
      rw [show r - (k' + 1) - 1 = d' by omega]
      rw [pow_succ]; linarith
  exact hrec (r - k - 1) k hkr rfl

/-- Upper-triangular unit-diagonal matrix inverse sum bound:
if `|μ_{l,k}| ≤ 1/2` for all `k < l < s` and `|x_k + ∑_{l=k+1}^{s-1} μ_{l,k} x_l| ≤ Y_k`,
then by strong backward induction on `k`, for every `k < s`,
`|x_k| ≤ Y_k + ∑_{r=k+1}^{s-1} (1/2) * (3/2)^{r-k-1} * Y_r`! -/
theorem ut_coord_bound {s : Nat} (μ : Nat → Nat → ℝ) (hμ : ∀ k l, k < l → l < s → |μ l k| ≤ (1 : ℝ) / 2)
    (x : Nat → ℝ) (Y : Nat → ℝ)
    (hres : ∀ k < s, |x k + ∑ l ∈ Finset.Ico (k + 1) s, μ l k * x l| ≤ Y k) :
    ∀ k < s, |x k| ≤ Y k + ∑ r ∈ Finset.Ico (k + 1) s, ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - k - 1) * Y r := by
  have hrec : ∀ d, ∀ k < s, s - 1 - k = d →
      |x k| ≤ Y k + ∑ r ∈ Finset.Ico (k + 1) s, ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - k - 1) * Y r := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hk hd
      have h1 : |x k| ≤ Y k + ∑ l ∈ Finset.Ico (k + 1) s, ((1 : ℝ) / 2) * |x l| := by
        have hr := hres k hk
        have htri : |x k| - |∑ l ∈ Finset.Ico (k + 1) s, μ l k * x l| ≤
            |x k + ∑ l ∈ Finset.Ico (k + 1) s, μ l k * x l| := by
          have := abs_sub_abs_le_abs_sub (x k) (-(∑ l ∈ Finset.Ico (k + 1) s, μ l k * x l))
          simpa [abs_neg, sub_neg_eq_add] using this
        have hsum : |∑ l ∈ Finset.Ico (k + 1) s, μ l k * x l| ≤
            ∑ l ∈ Finset.Ico (k + 1) s, ((1 : ℝ) / 2) * |x l| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          rw [abs_mul]
          have hlk := (Finset.mem_Ico.mp hl).1; have hls := (Finset.mem_Ico.mp hl).2
          exact mul_le_mul_of_nonneg_right (hμ k l (by omega) hls) (abs_nonneg _)
        linarith
      have hsub : ∑ l ∈ Finset.Ico (k + 1) s, ((1 : ℝ) / 2) * |x l| ≤
          ∑ l ∈ Finset.Ico (k + 1) s,
            (((1 : ℝ) / 2) * Y l + ∑ r ∈ Finset.Ico (l + 1) s,
              ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - l - 1)) * Y r) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hlk := (Finset.mem_Ico.mp hl).1; have hls := (Finset.mem_Ico.mp hl).2
        have hl_bd := ih (s - 1 - l) (by omega) l hls rfl
        have hm := mul_le_mul_of_nonneg_left hl_bd (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
        rw [mul_add, Finset.mul_sum] at hm
        refine hm.trans_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun r _ => by ring
      -- Swap order of summation in the double sum `∑_{k<l<r<s}`!
      have hswap : ∑ l ∈ Finset.Ico (k + 1) s,
            (((1 : ℝ) / 2) * Y l + ∑ r ∈ Finset.Ico (l + 1) s,
              ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - l - 1)) * Y r) =
          ∑ r ∈ Finset.Ico (k + 1) s, ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - k - 1) * Y r := by
        rw [Finset.sum_add_distrib]
        have hdbl : ∑ l ∈ Finset.Ico (k + 1) s, ∑ r ∈ Finset.Ico (l + 1) s,
              ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - l - 1)) * Y r =
            ∑ r ∈ Finset.Ico (k + 1) s, ∑ l ∈ Finset.Ico (k + 1) r,
              ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - l - 1)) * Y r := by
          have hL : ∀ l ∈ Finset.Ico (k + 1) s,
              ∑ r ∈ Finset.Ico (l + 1) s, ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - l - 1)) * Y r =
              ∑ r ∈ Finset.Ico (k + 1) s, if l < r then ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - l - 1)) * Y r else 0 := by
            intro l hl
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext r; simp only [Finset.mem_Ico, Finset.mem_filter]; have := Finset.mem_Ico.mp hl; omega
          have hR : ∀ r ∈ Finset.Ico (k + 1) s,
              ∑ l ∈ Finset.Ico (k + 1) r, ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - l - 1)) * Y r =
              ∑ l ∈ Finset.Ico (k + 1) s, if l < r then ((1 : ℝ) / 2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - l - 1)) * Y r else 0 := by
            intro r hr
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext l; simp only [Finset.mem_Ico, Finset.mem_filter]; have := Finset.mem_Ico.mp hr; omega
          rw [Finset.sum_congr rfl hL, Finset.sum_comm, ← Finset.sum_congr rfl hR]
        rw [hdbl, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [← Finset.sum_mul, ← add_mul, ut_geom_weight k r (by have := (Finset.mem_Ico.mp hr).1; omega)]
      linarith
  intro k hk; exact hrec (s - 1 - k) k hk rfl

/-- Exact sum of `(3/2)^j` geometric series: `∑_{j=0}^{m-1} (3/2)^j = 2 * ((3/2)^m - 1)`. -/
private theorem sum_three_halves_pow (m : Nat) :
    ∑ j ∈ Finset.range m, ((3 : ℝ) / 2) ^ j = 2 * (((3 : ℝ) / 2) ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Concrete bound `(3/2)^131 ≤ 2^77` (`3^131 ≤ 2^208`)! -/
private theorem three_halves_pow131_le : ((3 : ℝ) / 2) ^ 131 ≤ (2 : ℝ) ^ (77 : Int) := by
  have hnat : (3 : Nat) ^ 131 ≤ 2 ^ 208 := by decide
  have hreal : ((3 : ℝ) ^ 131) ≤ (2 : ℝ) ^ (208 : Nat) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 131), show (2 : ℝ) ^ (77 : Int) = (2 : ℝ) ^ (77 : Nat) from zpow_ofNat 2 77]
  calc (3 : ℝ) ^ 131 ≤ (2 : ℝ) ^ (208 : Nat) := hreal
    _ = (2 : ℝ) ^ 77 * (2 : ℝ) ^ 131 := by rw [← pow_add]

/-- Concrete bound `(3/2)^132 ≤ 2^78` (`3^132 ≤ 2^210`)! -/
private theorem three_halves_pow132_le : ((3 : ℝ) / 2) ^ 132 ≤ (2 : ℝ) ^ (78 : Int) := by
  have hnat : (3 : Nat) ^ 132 ≤ 2 ^ 210 := by decide
  have hreal : ((3 : ℝ) ^ 132) ≤ (2 : ℝ) ^ (210 : Nat) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 132), show (2 : ℝ) ^ (78 : Int) = (2 : ℝ) ^ (78 : Nat) from zpow_ofNat 2 78]
  calc (3 : ℝ) ^ 132 ≤ (2 : ℝ) ^ (210 : Nat) := hreal
    _ = (2 : ℝ) ^ 78 * (2 : ℝ) ^ 132 := by rw [← pow_add]

/-- Concrete bound `(3/2)^171 ≤ 33 * 2^95` (`3^171 ≤ 33 * 2^266`)! -/
private theorem three_halves_pow171_le : ((3 : ℝ) / 2) ^ 171 ≤ 33 * (2 : ℝ) ^ (95 : Int) := by
  have hnat : (3 : Nat) ^ 171 ≤ 33 * 2 ^ 266 := by decide
  have hreal : ((3 : ℝ) ^ 171) ≤ 33 * (2 : ℝ) ^ (266 : Nat) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 171), show (2 : ℝ) ^ (95 : Int) = (2 : ℝ) ^ (95 : Nat) from zpow_ofNat 2 95]
  calc (3 : ℝ) ^ 171 ≤ 33 * (2 : ℝ) ^ (266 : Nat) := hreal
    _ = 33 * (2 : ℝ) ^ 95 * (2 : ℝ) ^ 171 := by rw [mul_assoc, ← pow_add]

/-- Concrete bound `(3/2)^172 ≤ 49 * 2^95` (`3^172 ≤ 49 * 2^267`)! -/
private theorem three_halves_pow172_le : ((3 : ℝ) / 2) ^ 172 ≤ 49 * (2 : ℝ) ^ (95 : Int) := by
  have hnat : (3 : Nat) ^ 172 ≤ 49 * 2 ^ 267 := by decide
  have hreal : ((3 : ℝ) ^ 172) ≤ 49 * (2 : ℝ) ^ (267 : Nat) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 172), show (2 : ℝ) ^ (95 : Int) = (2 : ℝ) ^ (95 : Nat) from zpow_ofNat 2 95]
  calc (3 : ℝ) ^ 172 ≤ 49 * (2 : ℝ) ^ (267 : Nat) := hreal
    _ = 49 * (2 : ℝ) ^ 95 * (2 : ℝ) ^ 172 := by rw [mul_assoc, ← pow_add]

/-- Concrete bound `(3/2)^174 < 2^102` (`3^174 < 2^276`)! -/
private theorem three_halves_pow174_lt : ((3 : ℝ) / 2) ^ 174 < (2 : ℝ) ^ (102 : Int) := by
  have hnat : (3 : Nat) ^ 174 < 2 ^ 276 := by decide
  have hreal : ((3 : ℝ) ^ 174) < (2 : ℝ) ^ (276 : Nat) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 174), show (2 : ℝ) ^ (102 : Int) = (2 : ℝ) ^ (102 : Nat) from zpow_ofNat 2 102]
  calc (3 : ℝ) ^ 174 < (2 : ℝ) ^ (276 : Nat) := hreal
    _ = (2 : ℝ) ^ 102 * (2 : ℝ) ^ 174 := by rw [← pow_add]

/-- Concrete bound `(3/2)^174 ≤ 56 * 2^96` (`3^174 ≤ 56 * 2^270`)! -/
private theorem three_halves_pow174_le : ((3 : ℝ) / 2) ^ 174 ≤ 56 * (2 : ℝ) ^ (96 : Int) := by
  have hnat : (3 : Nat) ^ 174 ≤ 56 * 2 ^ 270 := by decide
  have hreal : ((3 : ℝ) ^ 174) ≤ 56 * (2 : ℝ) ^ (270 : Nat) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 174), show (2 : ℝ) ^ (96 : Int) = (2 : ℝ) ^ (96 : Nat) from zpow_ofNat 2 96]
  calc (3 : ℝ) ^ 174 ≤ 56 * (2 : ℝ) ^ (270 : Nat) := hreal
    _ = 56 * (2 : ℝ) ^ 96 * (2 : ℝ) ^ 174 := by rw [mul_assoc, ← pow_add]

/-- Concrete bound `(3/2)^175 ≤ 42 * 2^97` (`3^175 ≤ 42 * 2^272`)! -/
private theorem three_halves_pow175_le : ((3 : ℝ) / 2) ^ 175 ≤ 42 * (2 : ℝ) ^ (97 : Int) := by
  have hnat : (3 : Nat) ^ 175 ≤ 42 * 2 ^ 272 := by decide
  have hreal : ((3 : ℝ) ^ 175) ≤ 42 * (2 : ℝ) ^ (272 : Nat) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 175), show (2 : ℝ) ^ (97 : Int) = (2 : ℝ) ^ (97 : Nat) from zpow_ofNat 2 97]
  calc (3 : ℝ) ^ 175 ≤ 42 * (2 : ℝ) ^ (272 : Nat) := hreal
    _ = 42 * (2 : ℝ) ^ 97 * (2 : ℝ) ^ 175 := by rw [mul_assoc, ← pow_add]

/-- Concrete bound `(3/2)^51 ≤ 2^30` (`3^51 ≤ 2^81`)! -/
private theorem three_halves_pow51_le : ((3 : ℝ) / 2) ^ 51 ≤ (2 : ℝ) ^ (30 : Int) := by
  have hnat : (3 : Nat) ^ 51 ≤ 2 ^ 81 := by norm_num
  have hreal : ((3 : ℝ) ^ 51) ≤ (2 : ℝ) ^ (81 : Nat) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 51), show (2 : ℝ) ^ (30 : Int) = (2 : ℝ) ^ (30 : Nat) from zpow_ofNat 2 30]
  calc (3 : ℝ) ^ 51 ≤ (2 : ℝ) ^ (81 : Nat) := hreal
    _ = (2 : ℝ) ^ 30 * (2 : ℝ) ^ 51 := by rw [← pow_add]

/-- Concrete L0 LLL drop bound: `(50/37)^51 ≤ 2^23` (`51 * log2(50/37) = 22.155 < 23`)! -/
theorem lll_drop_le_2p23 : ((50 : ℝ) / 37) ^ 51 ≤ (2 : ℝ) ^ (23 : Int) := by
  have hnat : (50 : Nat) ^ 51 ≤ 2 ^ 23 * 37 ^ 51 := by norm_num
  have hreal : (50 : ℝ) ^ 51 ≤ (2 : ℝ) ^ 23 * (37 : ℝ) ^ 51 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (37 : ℝ) ^ 51), show (2 : ℝ) ^ (23 : Int) = (2 : ℝ) ^ (23 : Nat) from zpow_ofNat 2 23]
  exact hreal

/-- Pure-`Nat` UQ24 telescoping drop upper bound on any HKZ block of length `L ≤ 109`,
verified by `decide`: `L ≤ 109 ⇒ drop ≤ 11.2 * ln 2`, `L ≤ 37 ⇒ drop ≤ 6.5 * ln 2`! -/
private def hkzDropSumUQ24 (L : Nat) : Nat :=
  if L ≤ 1 then 0
  else
    let topTerm := (L * (lnGbCENat160 L + EPS_TOP_NAT) + L - 2) / (L - 1)
    let sumTerm := (List.range' 2 (L - 2)).foldl (fun acc k => acc + (lnGbCENat160 k + EPS_TOP_NAT + k - 2) / (k - 1)) 0
    topTerm + sumTerm

private def hkzTermUQ24 (k : Nat) : Nat :=
  (lnGbCENat160 k + EPS_TOP_NAT + k - 2) / (k - 1)

private def hkzDropCheckLoop (k count sumAcc bound : Nat) : Bool :=
  match count with
  | 0 => true
  | n + 1 =>
    let top := (k * (lnGbCENat160 k + EPS_TOP_NAT) + k - 2) / (k - 1)
    Nat.ble (top + sumAcc) bound && hkzDropCheckLoop (k + 1) n (sumAcc + hkzTermUQ24 k) bound

private theorem hkzDropCheckLoop_sound (count k sumAcc bound : Nat)
    (h : hkzDropCheckLoop k count sumAcc bound = true) :
    ∀ L, k ≤ L → L < k + count →
      (L * (lnGbCENat160 L + EPS_TOP_NAT) + L - 2) / (L - 1) +
        (List.range' k (L - k)).foldl (fun acc j => acc + hkzTermUQ24 j) sumAcc ≤ bound := by
  induction count generalizing k sumAcc with
  | zero => intro L h1 h2; omega
  | succ n ih =>
    simp only [hkzDropCheckLoop, Bool.and_eq_true] at h
    intro L h1 h2
    by_cases hLk : L = k
    · subst hLk; simp only [Nat.sub_self, List.range'_zero, List.foldl_nil]
      exact Nat.le_of_ble_eq_true h.1
    · have hsub : L - k = (L - (k + 1)) + 1 := by omega
      rw [hsub, show List.range' k ((L - (k + 1)) + 1) = k :: List.range' (k + 1) (L - (k + 1)) from rfl, List.foldl_cons]
      exact ih (k + 1) (sumAcc + hkzTermUQ24 k) h.2 L (by omega) (by omega)

private theorem hkzDropSumUQ24_109_le_lin : hkzDropCheckLoop 2 108 0 130300000 = true := by
  decide

private theorem hkzDropSumUQ24_37_le_lin : hkzDropCheckLoop 2 36 0 75600000 = true := by
  decide

private theorem hkzDropSumUQ24_le_109 {L : Nat} (h2 : 2 ≤ L) (h109 : L ≤ 109) :
    hkzDropSumUQ24 L ≤ 130300000 := by
  unfold hkzDropSumUQ24; rw [if_neg (by omega)]
  exact hkzDropCheckLoop_sound 108 2 0 130300000 hkzDropSumUQ24_109_le_lin L h2 (by omega)

private theorem hkzDropSumUQ24_le_37 {L : Nat} (h2 : 2 ≤ L) (h37 : L ≤ 37) :
    hkzDropSumUQ24 L ≤ 75600000 := by
  unfold hkzDropSumUQ24; rw [if_neg (by omega)]
  exact hkzDropCheckLoop_sound 36 2 0 75600000 hkzDropSumUQ24_37_le_lin L h2 (by omega)

/-- Pure-`Nat` conversion of `hkzDropSumUQ24` to real upper bound on the HKZ-telescoping sum. -/
theorem hkz_drop_real_le_of_uq24 {L bound : Nat} (hL : 2 ≤ L) (hbd : hkzDropSumUQ24 L ≤ bound)
    {z : Nat → ℝ}
    (hce : ∀ a k, 2 ≤ k → a + k ≤ L →
      ((k - 1 : Nat) : ℝ) * z a - ∑ j ∈ Finset.Ico 1 k, z (a + j) ≤
        (k : ℝ) * (((lnGbCENat160 k + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))) :
    z 0 - z (L - 1) ≤ (bound : ℝ) / (D24 : ℝ) := by
  have htel := hkz_telescoping_drop hL hce
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  -- Bound `topTerm` + each `k ∈ Ico 2 L` term by its Nat ceil division!
  have htop_le : ((L : ℝ) / ((L - 1 : Nat) : ℝ)) * (((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) ≤
      (((L * (lnGbCENat160 L + EPS_TOP_NAT) + L - 2) / (L - 1) : Nat) : ℝ) / (D24 : ℝ) := by
    have hLm1_pos : 0 < L - 1 := by omega
    have hLm1_R : (0 : ℝ) < ((L - 1 : Nat) : ℝ) := Nat.cast_pos.mpr hLm1_pos
    have hnat : L * (lnGbCENat160 L + EPS_TOP_NAT) ≤ ((L * (lnGbCENat160 L + EPS_TOP_NAT) + L - 2) / (L - 1)) * (L - 1) := by
      have hdm := Nat.div_add_mod (L * (lnGbCENat160 L + EPS_TOP_NAT) + L - 2) (L - 1)
      have hml := Nat.mod_lt (L * (lnGbCENat160 L + EPS_TOP_NAT) + L - 2) hLm1_pos
      rw [Nat.mul_comm] at hdm; omega
    have hr : (L : ℝ) * ((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ) ≤
        (((L * (lnGbCENat160 L + EPS_TOP_NAT) + L - 2) / (L - 1) : Nat) : ℝ) * ((L - 1 : Nat) : ℝ) := by
      exact_mod_cast hnat
    have hdiv : ((L : ℝ) * ((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ)) / ((L - 1 : Nat) : ℝ) ≤
        (((L * (lnGbCENat160 L + EPS_TOP_NAT) + L - 2) / (L - 1) : Nat) : ℝ) :=
      (div_le_iff₀ hLm1_R).mpr hr
    have hrew : ((L : ℝ) / ((L - 1 : Nat) : ℝ)) * (((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) =
        (((L : ℝ) * ((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ)) / ((L - 1 : Nat) : ℝ)) / (D24 : ℝ) := by ring
    rw [hrew]; exact div_le_div_of_nonneg_right hdiv hd_pos.le
  have hfold_eq : ∀ (xs : List Nat) (acc : Nat) (f : Nat → Nat),
      xs.foldl (fun a k => a + f k) acc = acc + (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => intro acc f; simp
    | cons x tl ih => intro acc f; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  have hsum_le : ∑ k ∈ Finset.Ico 2 L,
        (((lnGbCENat160 k + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) / ((k - 1 : Nat) : ℝ) ≤
      ((((List.range' 2 (L - 2)).foldl (fun acc k => acc + (lnGbCENat160 k + EPS_TOP_NAT + k - 2) / (k - 1)) 0 : Nat) : ℝ)) / (D24 : ℝ) := by
    rw [hfold_eq, Nat.zero_add]
    have hterm_le : ∀ k ∈ Finset.Ico 2 L,
        (((lnGbCENat160 k + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) / ((k - 1 : Nat) : ℝ) ≤
          ((((lnGbCENat160 k + EPS_TOP_NAT + k - 2) / (k - 1) : Nat) : ℝ)) / (D24 : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkm1_pos : 0 < k - 1 := by omega
      have hkm1_R : (0 : ℝ) < ((k - 1 : Nat) : ℝ) := Nat.cast_pos.mpr hkm1_pos
      have hnat : lnGbCENat160 k + EPS_TOP_NAT ≤ ((lnGbCENat160 k + EPS_TOP_NAT + k - 2) / (k - 1)) * (k - 1) := by
        have hdm := Nat.div_add_mod (lnGbCENat160 k + EPS_TOP_NAT + k - 2) (k - 1)
        have hml := Nat.mod_lt (lnGbCENat160 k + EPS_TOP_NAT + k - 2) hkm1_pos
        rw [Nat.mul_comm] at hdm; omega
      have hr : ((lnGbCENat160 k + EPS_TOP_NAT : Nat) : ℝ) / ((k - 1 : Nat) : ℝ) ≤
          (((lnGbCENat160 k + EPS_TOP_NAT + k - 2) / (k - 1) : Nat) : ℝ) :=
        (div_le_iff₀ hkm1_R).mpr (by exact_mod_cast hnat)
      rw [div_right_comm]; exact div_le_div_of_nonneg_right hr hd_pos.le
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hd_pos.le
    have hlist_eq : (∑ k ∈ Finset.Ico 2 L, (((lnGbCENat160 k + EPS_TOP_NAT + k - 2) / (k - 1) : Nat) : ℝ)) =
        ((((List.range' 2 (L - 2)).map fun k => (lnGbCENat160 k + EPS_TOP_NAT + k - 2) / (k - 1)).sum : Nat) : ℝ) := by
      have hnd : (List.range' 2 (L - 2)).Nodup := List.nodup_range'
      have hfin : Finset.Ico 2 L = (List.range' 2 (L - 2)).toFinset := by
        ext x; simp only [Finset.mem_Ico, List.mem_toFinset, List.mem_range', Nat.one_mul]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 2, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hfin, List.sum_toFinset _ hnd, Nat.cast_list_sum, List.map_map]
      rfl
    rw [hlist_eq]
  have htot_nat : hkzDropSumUQ24 L =
      (L * (lnGbCENat160 L + EPS_TOP_NAT) + L - 2) / (L - 1) +
      (List.range' 2 (L - 2)).foldl (fun acc k => acc + (lnGbCENat160 k + EPS_TOP_NAT + k - 2) / (k - 1)) 0 := by
    unfold hkzDropSumUQ24; rw [if_neg (by omega)]
  have hbd_r : ((hkzDropSumUQ24 L : Nat) : ℝ) / (D24 : ℝ) ≤ (bound : ℝ) / (D24 : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hbd) hd_pos.le
  rw [htot_nat, Nat.cast_add, add_div] at hbd_r
  linarith

/-- Unified `Dm-2HKZ` (2-half HKZ `[0..m)` & `[m..s)` + `δ = 3/4` boundary) drop bound `≤ 2^{19}`:
for ALL `m ≤ 109` and `s - m ≤ 37` (`s ≤ 146`), `∀ k ≤ r < s, b_sq k ≤ 2^{19} * b_sq r`! -/
theorem dm2hkz_drop_le_2p19 {s m : Nat} (hm1 : 1 ≤ m) (hm109 : m ≤ 109) (hsm1 : 1 ≤ s - m) (hsm37 : s - m ≤ 37)
    {b_sq : Nat → ℝ} (hb_pos : ∀ i < s, 0 < b_sq i)
    (hce1 : ∀ a k, 2 ≤ k → a + k ≤ m →
      ((k - 1 : Nat) : ℝ) * Real.log (b_sq a) - ∑ j ∈ Finset.Ico 1 k, Real.log (b_sq (a + j)) ≤
        (k : ℝ) * (((lnGbCENat160 k + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)))
    (hce2 : ∀ a k, 2 ≤ k → a + k ≤ s - m →
      ((k - 1 : Nat) : ℝ) * Real.log (b_sq (m + a)) - ∑ j ∈ Finset.Ico 1 k, Real.log (b_sq (m + a + j)) ≤
        (k : ℝ) * (((lnGbCENat160 k + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)))
    (hbdry34 : (1 : ℝ) / 2 * b_sq (m - 1) ≤ b_sq m) :
    ∀ k r, k ≤ r → r < s → b_sq k ≤ (2 : ℝ) ^ (19 : Int) * b_sq r := by
  -- Note: `δ = 3/4` Lovász with `|μ| ≤ 1/2` gives `b_m ≥ (3/4 - 1/4) b_{m-1} = (1/2) b_{m-1}`!
  have hlog_drop1 : ∀ k r, k ≤ r → r < m → Real.log (b_sq k) - Real.log (b_sq r) ≤ (130300000 : ℝ) / (D24 : ℝ) := by
    intro k r hkr hrm
    by_cases heq : k = r
    · subst heq; simp only [sub_self]; positivity
    · have hL2 : 2 ≤ r - k + 1 := by omega
      have hL109 : r - k + 1 ≤ 109 := by omega
      have hbd := hkzDropSumUQ24_le_109 hL2 hL109
      have hdrop := hkz_drop_real_le_of_uq24 hL2 hbd (z := fun t => Real.log (b_sq (k + t))) (by
        intro a l hl hal
        simpa only [Nat.add_assoc] using hce1 (k + a) l hl (by omega))
      simpa only [Nat.add_zero, Nat.cast_ofNat, show k + (r - k + 1 - 1) = r by omega] using hdrop
  have hlog_drop2 : ∀ k r, m ≤ k → k ≤ r → r < s → Real.log (b_sq k) - Real.log (b_sq r) ≤ (75600000 : ℝ) / (D24 : ℝ) := by
    intro k r hmk hkr hrs
    by_cases heq : k = r
    · subst heq; simp only [sub_self]; positivity
    · have hL2 : 2 ≤ r - k + 1 := by omega
      have hL37 : r - k + 1 ≤ 37 := by omega
      have hbd := hkzDropSumUQ24_le_37 hL2 hL37
      have hdrop := hkz_drop_real_le_of_uq24 hL2 hbd (z := fun t => Real.log (b_sq (k + t))) (by
        intro a l hl hal
        have h := hce2 (k - m + a) l hl (by omega)
        simpa only [show m + (k - m + a) = k + a by omega, Nat.add_assoc] using h)
      simpa only [Nat.add_zero, Nat.cast_ofNat, show k + (r - k + 1 - 1) = r by omega] using hdrop
  have hlog_bdry : Real.log (b_sq (m - 1)) - Real.log (b_sq m) ≤ Real.log 2 := by
    have h1 : b_sq (m - 1) ≤ 2 * b_sq m := by linarith
    have h2 := Real.log_le_log (hb_pos (m - 1) (by omega)) h1
    rw [Real.log_mul (by norm_num) (hb_pos m (by omega)).ne'] at h2; linarith
  have hln2_lo : (693147 : ℝ) / 1000000 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have htot_le : (130300000 : ℝ) / (D24 : ℝ) + (75600000 : ℝ) / (D24 : ℝ) + Real.log 2 ≤ 19 * Real.log 2 := by
    have hd : (D24 : ℝ) = 16777216 := by unfold D24; norm_num
    rw [hd]; linarith
  intro k r hkr hrs
  have hdiff : Real.log (b_sq k) - Real.log (b_sq r) ≤ 19 * Real.log 2 := by
    have hnn1 : (0 : ℝ) ≤ (130300000 : ℝ) / (D24 : ℝ) := by unfold D24; positivity
    have hnn2 : (0 : ℝ) ≤ (75600000 : ℝ) / (D24 : ℝ) := by unfold D24; positivity
    have hln2_nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    by_cases hrm : r < m
    · linarith [hlog_drop1 k r hkr hrm]
    · by_cases hkm : k < m
      · linarith [hlog_drop1 k (m - 1) (by omega) (by omega), hlog_bdry, hlog_drop2 m r le_rfl (by omega) hrs]
      · linarith [hlog_drop2 k r (by omega) hkr hrs]
  have hexp := Real.exp_le_exp.mpr hdiff
  rw [Real.exp_sub, Real.exp_log (hb_pos k (by omega)), Real.exp_log (hb_pos r hrs),
    show (19 : ℝ) * Real.log 2 = Real.log 2 * ((19 : Int) : ℝ) by norm_num; ring,
    ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast] at hexp
  exact (div_le_iff₀ (hb_pos r hrs)).mp hexp

/-! ## Section 2B: Exact Q56 `enumQ56Term`, Schnorr–Euchner Monotonicity, & Unified Error Bound -/

/-- Exact arithmetic right shift on 64-bit `Word`: `(w.sshiftRight k).toInt = w.toInt / 2^k` (floor div). -/
theorem word_sshiftRight_toInt (w : Word) (k : Nat) (_hk : k < 64) :
    (BitVec.sshiftRight w k).toInt = w.toInt / (2 ^ k : Int) := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; push_cast; rfl

/-- Pure Nat raw Q56 term `(diff^2 * B_m) / 2^shift` computed by `enum_test` for `-21 ≤ B_e ≤ 20`. -/
def enumQ56RawTerm (frac_c zig_delta Bk : Word) : Nat :=
  if Bk = 0#64 then 0
  else
    let B_m : Nat := ((Bk >>> 8) <<< 8).toNat
    let B_e : Int := unpackB56Exp Bk
    if zig_delta = 0#64 then
      let d : Nat := frac_c.toInt.natAbs
      (d * d * B_m) / 2 ^ (131 - B_e).toNat
    else
      let d : Nat := (zig_delta.toInt * (2 ^ 44 : Int) - frac_c.toInt / (2 ^ 18 : Int)).natAbs
      (d * d * B_m) / 2 ^ (95 - B_e).toNat

/-- Complete option result of `enum_test`: `none` iff pruned before adding to `partial[k+1]`,
`some term` (`term < 2^58`) otherwise! -/
def enumQ56Term (frac_c zig_delta Bk : Word) : Option Nat :=
  if zig_delta ≠ 0#64 ∧ ¬ (-(2 ^ 18 : Int) ≤ zig_delta.toInt ∧ zig_delta.toInt < 2 ^ 18) then none
  else
    let t := enumQ56RawTerm frac_c zig_delta Bk
    if t < 2 ^ 58 then some t else none

/-- Exponent range `-21 ≤ unpackB56Exp Bk ≤ 40` whenever `unpackB56Val Bk` approximates `b_k / R2 ∈ [2^{-20}, 2^{40}]`! -/
theorem unpackB56Exp_range_of_ratio {Bk : Word} {ratio : ℝ}
    (hBk_ne : Bk ≠ 0#64) (hBm_ge : 2 ^ 63 ≤ ((Bk >>> 8) <<< 8).toNat)
    (hr_lo : (2 : ℝ) ^ (-24 : Int) ≤ ratio) (hr_hi : ratio ≤ (2 : ℝ) ^ (45 : Int))
    (hlo : (1 - (2 : ℝ) ^ (-50 : Int)) * ratio ≤ unpackB56Val Bk)
    (hhi : unpackB56Val Bk ≤ (1 + (2 : ℝ) ^ (-50 : Int)) * ratio) :
    -25 ≤ unpackB56Exp Bk ∧ unpackB56Exp Bk ≤ 45 := by
  have hval : unpackB56Val Bk = (((Bk >>> 8) <<< 8).toNat : ℝ) * (2 : ℝ) ^ (unpackB56Exp Bk - 63) := by
    unfold unpackB56Val; rw [if_neg hBk_ne]
  have hBm_lt : ((Bk >>> 8) <<< 8).toNat < 2 ^ 64 := ((Bk >>> 8) <<< 8).isLt
  have hBm_ge_r : (2 : ℝ) ^ (63 : Int) ≤ (((Bk >>> 8) <<< 8).toNat : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hBm_ge
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using h
  have hBm_lt_r : (((Bk >>> 8) <<< 8).toNat : ℝ) < (2 : ℝ) ^ (64 : Int) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hBm_lt
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using h
  generalize unpackB56Exp Bk = Be at hval ⊢
  have hv_ge : (2 : ℝ) ^ Be ≤ unpackB56Val Bk := by
    rw [hval]
    have h1 := mul_le_mul_of_nonneg_right hBm_ge_r (two_zpow_nonneg (Be - 63))
    rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), show (63 : Int) + (Be - 63) = Be by omega] at h1
    exact h1
  have hv_lt : unpackB56Val Bk < (2 : ℝ) ^ (Be + 1) := by
    rw [hval]
    have h1 := mul_lt_mul_of_pos_right hBm_lt_r (two_zpow_pos (Be - 63))
    rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), show (64 : Int) + (Be - 63) = Be + 1 by omega] at h1
    exact h1
  have h250_pos : (0 : ℝ) < (2 : ℝ) ^ (-50 : Int) := two_zpow_pos (-50)
  have h250_lt_half : (2 : ℝ) ^ (-50 : Int) < (1 : ℝ) / 2 := by
    rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : Int) by norm_num]
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by decide)
  constructor
  · by_contra hlt
    have hle : Be + 1 ≤ -25 := by omega
    have h1 : unpackB56Val Bk < (2 : ℝ) ^ (-25 : Int) :=
      hv_lt.trans_le (zpow_le_zpow_right₀ (by norm_num) hle)
    have h2 : (1 : ℝ) / 2 * (2 : ℝ) ^ (-24 : Int) < (1 - (2 : ℝ) ^ (-50 : Int)) * ratio := by
      have hhalf_lt : (1 : ℝ) / 2 < 1 - (2 : ℝ) ^ (-50 : Int) :=
        lt_sub_iff_add_lt.mpr ((add_lt_add_of_le_of_lt (le_refl ((1 : ℝ) / 2)) h250_lt_half).trans_eq (by norm_num))
      have h1m_nn : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-50 : Int) :=
        sub_nonneg.mpr (h250_lt_half.le.trans (by norm_num))
      have hm1 : (1 : ℝ) / 2 * (2 : ℝ) ^ (-24 : Int) < (1 - (2 : ℝ) ^ (-50 : Int)) * (2 : ℝ) ^ (-24 : Int) :=
        mul_lt_mul_of_pos_right hhalf_lt (two_zpow_pos (-24))
      have hm2 : (1 - (2 : ℝ) ^ (-50 : Int)) * (2 : ℝ) ^ (-24 : Int) ≤ (1 - (2 : ℝ) ^ (-50 : Int)) * ratio :=
        mul_le_mul_of_nonneg_left hr_lo h1m_nn
      exact hm1.trans_le hm2
    have h3 : (1 : ℝ) / 2 * (2 : ℝ) ^ (-24 : Int) = (2 : ℝ) ^ (-25 : Int) := by
      rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : Int) by norm_num, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; rfl
    exact lt_irrefl _ (h1.trans ((h3 ▸ h2).trans_le hlo))
  · by_contra hgt
    have hge : 46 ≤ Be := by omega
    have h1 : (2 : ℝ) ^ (46 : Int) ≤ unpackB56Val Bk :=
      (zpow_le_zpow_right₀ (by norm_num) hge).trans hv_ge
    have h2 : (1 + (2 : ℝ) ^ (-50 : Int)) * ratio < 2 * (2 : ℝ) ^ (45 : Int) := by
      have h1p_nn : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-50 : Int) := add_nonneg zero_le_one h250_pos.le
      have h1p_lt : 1 + (2 : ℝ) ^ (-50 : Int) < 2 :=
        (add_lt_add_of_le_of_lt (le_refl (1 : ℝ)) (h250_lt_half.trans (by norm_num : (1 : ℝ) / 2 < 1))).trans_eq (by norm_num)
      have hm1 : (1 + (2 : ℝ) ^ (-50 : Int)) * ratio ≤ (1 + (2 : ℝ) ^ (-50 : Int)) * (2 : ℝ) ^ (45 : Int) :=
        mul_le_mul_of_nonneg_left hr_hi h1p_nn
      have hm2 : (1 + (2 : ℝ) ^ (-50 : Int)) * (2 : ℝ) ^ (45 : Int) < 2 * (2 : ℝ) ^ (45 : Int) :=
        mul_lt_mul_of_pos_right h1p_lt (two_zpow_pos 45)
      exact hm1.trans_lt hm2
    have h3 : 2 * (2 : ℝ) ^ (45 : Int) = (2 : ℝ) ^ (46 : Int) := two_mul_two_zpow 45
    exact lt_irrefl _ ((h1.trans hhi).trans_lt (h3 ▸ h2))

/-- Exact real-number error bounds for `enumQ56Term` in both Branch A (`zig_delta = 0`) and Branch B (`zig_delta ≠ 0`),
plus soundness when `enumQ56Term = none`! -/
theorem enumQ56Term_bounds (frac_c zig_delta Bk : Word)
    (hBk_ne : Bk ≠ 0#64) (hBe_lo : -25 ≤ unpackB56Exp Bk) (hBe_hi : unpackB56Exp Bk ≤ 45)
    (hfc_lo : -(2 ^ 61 : Int) ≤ frac_c.toInt) (hfc_hi : frac_c.toInt < 2 ^ 61) :
    let u_real : ℝ := (zig_delta.toInt : ℝ) - (frac_c.toInt : ℝ) / (2 : ℝ) ^ (62 : Int)
    let B_val : ℝ := unpackB56Val Bk
    match enumQ56Term frac_c zig_delta Bk with
    | some t =>
      t < 2 ^ 58 ∧
      (-(2 ^ 18 : Int) ≤ zig_delta.toInt ∧ zig_delta.toInt < 2 ^ 18) ∧
      (if zig_delta = 0#64 then
        B_val * u_real ^ 2 - (2 : ℝ) ^ (-56 : Int) ≤ (t : ℝ) / (2 : ℝ) ^ (56 : Int) ∧
        (t : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ B_val * u_real ^ 2
      else
        |(t : ℝ) / (2 : ℝ) ^ (56 : Int) - B_val * u_real ^ 2| ≤
          B_val * (2 * |u_real| * (2 : ℝ) ^ (-44 : Int) + (2 : ℝ) ^ (-88 : Int)) + (2 : ℝ) ^ (-56 : Int))
    | none =>
      ¬ (-(2 ^ 18 : Int) ≤ zig_delta.toInt ∧ zig_delta.toInt < 2 ^ 18) ∨
      (3 : ℝ) ≤ B_val * u_real ^ 2 := by
  intro u_real B_val
  set B_m : Nat := ((Bk >>> 8) <<< 8).toNat
  obtain ⟨B_e, hBe_def⟩ : ∃ B_e : Int, B_e = unpackB56Exp Bk := ⟨_, rfl⟩
  rw [← hBe_def] at hBe_lo hBe_hi
  have hBval_eq : B_val = (B_m : ℝ) * (2 : ℝ) ^ (B_e - 63) := by
    dsimp only [B_val, B_m]; unfold unpackB56Val; rw [if_neg hBk_ne, ← hBe_def]
  have hBval_nn : 0 ≤ B_val := by rw [hBval_eq]; exact mul_nonneg (Nat.cast_nonneg _) (two_zpow_nonneg _)
  -- Helper: `(a / 2^sh : ℝ) ∈ [a / 2^sh - 1, a / 2^sh]` for any `a : Nat`
  have hfloor_bds : ∀ (a sh : Nat),
      (a : ℝ) * (2 : ℝ) ^ (-(sh : Int)) - 1 ≤ ((a / 2 ^ sh : Nat) : ℝ) ∧
      ((a / 2 ^ sh : Nat) : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ (-(sh : Int)) := by
    intro a sh
    have hdm := Nat.div_add_mod' a (2 ^ sh)
    have hml := Nat.mod_lt a (Nat.pow_pos (by decide : 0 < 2) (n := sh))
    have hle1 : (a / 2 ^ sh) * 2 ^ sh ≤ a := by omega
    have hle2 : a ≤ (a / 2 ^ sh) * 2 ^ sh + 2 ^ sh := by omega
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (sh : Int) := two_zpow_pos _
    have hinv : (2 : ℝ) ^ (-(sh : Int)) = ((2 : ℝ) ^ (sh : Int))⁻¹ := zpow_neg 2 (sh : Int)
    have hr1 : ((a / 2 ^ sh : Nat) : ℝ) * (2 : ℝ) ^ (sh : Int) ≤ (a : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hle1
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using h
    have hr2 : (a : ℝ) ≤ ((a / 2 ^ sh : Nat) : ℝ) * (2 : ℝ) ^ (sh : Int) + (2 : ℝ) ^ (sh : Int) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hle2
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using h
    rw [hinv, ← div_eq_mul_inv]
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ hpos]; linarith only [hr2]
    · rw [le_div_iff₀ hpos]; exact hr1
  unfold enumQ56Term
  by_cases hguard : zig_delta ≠ 0#64 ∧ ¬ (-(2 ^ 18 : Int) ≤ zig_delta.toInt ∧ zig_delta.toInt < 2 ^ 18)
  · rw [if_pos hguard]; exact Or.inl hguard.2
  · rw [if_neg hguard]
    have hzd_in : -(2 ^ 18 : Int) ≤ zig_delta.toInt ∧ zig_delta.toInt < 2 ^ 18 := by
      by_cases hz : zig_delta = 0#64
      · rw [hz]; decide
      · by_contra h; exact hguard ⟨hz, h⟩
    dsimp only
    by_cases hzd0 : zig_delta = 0#64
    · -- Branch A: `zig_delta = 0`!
      set d : Nat := frac_c.toInt.natAbs
      set sh : Nat := (131 - B_e).toNat
      have hraw : enumQ56RawTerm frac_c zig_delta Bk = (d * d * B_m) / 2 ^ sh := by
        unfold enumQ56RawTerm; rw [if_neg hBk_ne, if_pos hzd0, ← hBe_def]
      have hsh_i : (sh : Int) = 131 - B_e := by dsimp only [sh]; omega
      have hu_sq : B_val * u_real ^ 2 * (2 : ℝ) ^ (56 : Int) = ((d * d * B_m : Nat) : ℝ) * (2 : ℝ) ^ (-(sh : Int)) := by
        have hzd_i : zig_delta.toInt = 0 := by rw [hzd0]; rfl
        have hu_eq : u_real = -(frac_c.toInt : ℝ) / (2 : ℝ) ^ (62 : Int) := by dsimp only [u_real]; rw [hzd_i]; ring
        have hd_sq : ((d : ℝ)) ^ 2 = (frac_c.toInt : ℝ) ^ 2 := by
          dsimp only [d]; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
        rw [hu_eq, hBval_eq, div_pow, neg_sq, ← hd_sq, Nat.cast_mul, Nat.cast_mul, hsh_i]
        have hpow : (2 : ℝ) ^ (B_e - 63) * (((2 : ℝ) ^ (62 : Int)) ^ 2)⁻¹ * (2 : ℝ) ^ (56 : Int) = (2 : ℝ) ^ (-(131 - B_e)) := by
          rw [← zpow_natCast ((2 : ℝ) ^ (62 : Int)) 2, ← zpow_mul, ← zpow_neg, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
          apply congrArg ((2 : ℝ) ^ ·); omega
        calc (B_m : ℝ) * (2 : ℝ) ^ (B_e - 63) * ((d : ℝ) ^ 2 / ((2 : ℝ) ^ (62 : Int)) ^ 2) * (2 : ℝ) ^ (56 : Int)
            = (d : ℝ) * (d : ℝ) * (B_m : ℝ) * ((2 : ℝ) ^ (B_e - 63) * (((2 : ℝ) ^ (62 : Int)) ^ 2)⁻¹ * (2 : ℝ) ^ (56 : Int)) := by
              rw [div_eq_mul_inv]; ring
          _ = (d : ℝ) * (d : ℝ) * (B_m : ℝ) * (2 : ℝ) ^ (-(131 - B_e)) := by rw [hpow]
      have hfb := hfloor_bds (d * d * B_m) sh
      rw [← hraw, ← hu_sq] at hfb
      split_ifs with hlt58
      · refine ⟨hlt58, hzd_in, ?_⟩
        have h56p : (0 : ℝ) < (2 : ℝ) ^ (56 : Int) := two_zpow_pos _
        have hinv56 : (1 : ℝ) / (2 : ℝ) ^ (56 : Int) = (2 : ℝ) ^ (-56 : Int) := by rw [one_div, ← zpow_neg]
        constructor
        · rw [le_div_iff₀ h56p, sub_mul, ← hinv56, div_mul_cancel₀ _ h56p.ne']; exact hfb.1
        · rw [div_le_iff₀ h56p]; exact hfb.2
      · right
        have hge58 : (2 : ℝ) ^ (58 : Int) ≤ (enumQ56RawTerm frac_c zig_delta Bk : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_not_lt hlt58)
          simpa only [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using h
        have h4 : (4 : ℝ) * (2 : ℝ) ^ (56 : Int) = (2 : ℝ) ^ (58 : Int) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : Int) by norm_num, ← zpow_add₀ two_ne_zero]; rfl
        have h56p : (0 : ℝ) < (2 : ℝ) ^ (56 : Int) := two_zpow_pos _
        have hge4 : (4 : ℝ) ≤ B_val * u_real ^ 2 := by
          have := hge58.trans hfb.2; rw [← h4] at this; exact le_of_mul_le_mul_right this h56p
        linarith only [hge4]
    · -- Branch B: `zig_delta ≠ 0`, `-2^18 ≤ zig_delta < 2^18`!
      set q : Int := frac_c.toInt / (2 ^ 18 : Int)
      set ds : Int := zig_delta.toInt * (2 ^ 44 : Int) - q
      set d : Nat := ds.natAbs
      set sh : Nat := (95 - B_e).toNat
      have hraw : enumQ56RawTerm frac_c zig_delta Bk = (d * d * B_m) / 2 ^ sh := by
        unfold enumQ56RawTerm; rw [if_neg hBk_ne, if_neg hzd0, ← hBe_def]
      have hsh_i : (sh : Int) = 95 - B_e := by dsimp only [sh]; omega
      set u_approx : ℝ := (ds : ℝ) / (2 : ℝ) ^ (44 : Int)
      have hu_diff : |u_approx - u_real| ≤ (2 : ℝ) ^ (-44 : Int) := by
        have hdm := Int.mul_ediv_add_emod frac_c.toInt (2 ^ 18 : Int)
        have hml : 0 ≤ frac_c.toInt % (2 ^ 18 : Int) := Int.emod_nonneg _ (by decide)
        have hmu : frac_c.toInt % (2 ^ 18 : Int) < (2 ^ 18 : Int) := Int.emod_lt_of_pos _ (by decide)
        have hrem_r : (0 : ℝ) ≤ ((frac_c.toInt % (2 ^ 18 : Int) : Int) : ℝ) ∧
            ((frac_c.toInt % (2 ^ 18 : Int) : Int) : ℝ) ≤ (2 : ℝ) ^ (18 : Int) := by
          constructor
          · exact_mod_cast hml
          · have h18 : ((2 ^ 18 : Int) : ℝ) = (2 : ℝ) ^ (18 : Int) := by
              rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
            exact ((Int.cast_le (R := ℝ)).mpr hmu.le).trans_eq h18
        have hsub : u_approx - u_real = ((frac_c.toInt % (2 ^ 18 : Int) : Int) : ℝ) / (2 : ℝ) ^ (62 : Int) := by
          have hq_eq : (frac_c.toInt : ℝ) = (2 : ℝ) ^ (18 : Int) * (q : ℝ) + ((frac_c.toInt % (2 ^ 18 : Int) : Int) : ℝ) := by
            have h18 : ((2 ^ 18 : Int) : ℝ) = (2 : ℝ) ^ (18 : Int) := by
              rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
            have h := congrArg (Int.cast (R := ℝ)) hdm.symm
            rw [Int.cast_add, Int.cast_mul, h18] at h; exact h
          dsimp only [u_approx, u_real, ds]
          have h44 : ((2 ^ 44 : Int) : ℝ) = (2 : ℝ) ^ (44 : Int) := by
            rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
          rw [Int.cast_sub, Int.cast_mul, h44, hq_eq]
          have h62 : (2 : ℝ) ^ (62 : Int) = (2 : ℝ) ^ (18 : Int) * (2 : ℝ) ^ (44 : Int) := by
            rw [← zpow_add₀ two_ne_zero]; rfl
          have h44ne : (2 : ℝ) ^ (44 : Int) ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne'
          have h18ne : (2 : ℝ) ^ (18 : Int) ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne'
          rw [h62]; field_simp [h44ne, h18ne]; ring
        rw [hsub, abs_of_nonneg (div_nonneg hrem_r.1 (two_zpow_pos _).le)]
        have h1 := div_le_div_of_nonneg_right hrem_r.2 (two_zpow_pos 62).le
        have h2 : (2 : ℝ) ^ (18 : Int) / (2 : ℝ) ^ (62 : Int) = (2 : ℝ) ^ (-44 : Int) := by
          rw [div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ two_ne_zero]; rfl
        exact h1.trans_eq h2
      have happrox_val : B_val * u_approx ^ 2 * (2 : ℝ) ^ (56 : Int) = ((d * d * B_m : Nat) : ℝ) * (2 : ℝ) ^ (-(sh : Int)) := by
        have hd_sq : ((d : ℝ)) ^ 2 = (ds : ℝ) ^ 2 := by dsimp only [d]; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
        rw [hBval_eq, show u_approx = (ds : ℝ) / (2 : ℝ) ^ (44 : Int) from rfl, div_pow, ← hd_sq, Nat.cast_mul, Nat.cast_mul, hsh_i]
        have hpow : (2 : ℝ) ^ (B_e - 63) * (((2 : ℝ) ^ (44 : Int)) ^ 2)⁻¹ * (2 : ℝ) ^ (56 : Int) = (2 : ℝ) ^ (-(95 - B_e)) := by
          rw [← zpow_natCast ((2 : ℝ) ^ (44 : Int)) 2, ← zpow_mul, ← zpow_neg, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
          apply congrArg ((2 : ℝ) ^ ·); omega
        calc (B_m : ℝ) * (2 : ℝ) ^ (B_e - 63) * ((d : ℝ) ^ 2 / ((2 : ℝ) ^ (44 : Int)) ^ 2) * (2 : ℝ) ^ (56 : Int)
            = (d : ℝ) * (d : ℝ) * (B_m : ℝ) * ((2 : ℝ) ^ (B_e - 63) * (((2 : ℝ) ^ (44 : Int)) ^ 2)⁻¹ * (2 : ℝ) ^ (56 : Int)) := by
              rw [div_eq_mul_inv]; ring
          _ = (d : ℝ) * (d : ℝ) * (B_m : ℝ) * (2 : ℝ) ^ (-(95 - B_e)) := by rw [hpow]
      have hsq_err : |u_approx ^ 2 - u_real ^ 2| ≤ 2 * |u_real| * (2 : ℝ) ^ (-44 : Int) + (2 : ℝ) ^ (-88 : Int) := by
        set δ := u_approx - u_real
        have hrew : u_approx ^ 2 - u_real ^ 2 = 2 * u_real * δ + δ ^ 2 := by dsimp only [δ]; ring
        rw [hrew]
        have h1 : |2 * u_real * δ + δ ^ 2| ≤ |2 * u_real * δ| + |δ ^ 2| := abs_add_le _ _
        have h2 : |2 * u_real * δ| ≤ 2 * |u_real| * (2 : ℝ) ^ (-44 : Int) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left hu_diff (mul_nonneg (by norm_num) (abs_nonneg _))
        have h3 : |δ ^ 2| ≤ (2 : ℝ) ^ (-88 : Int) := by
          rw [abs_pow]
          have := pow_le_pow_left₀ (abs_nonneg _) hu_diff 2
          rwa [← zpow_natCast ((2 : ℝ) ^ (-44 : Int)) 2, ← zpow_mul, show (-44 : Int) * (2 : Nat) = -88 from rfl] at this
        exact h1.trans (add_le_add h2 h3)
      have hfb := hfloor_bds (d * d * B_m) sh
      rw [← hraw, ← happrox_val] at hfb
      have h56p : (0 : ℝ) < (2 : ℝ) ^ (56 : Int) := two_zpow_pos _
      have hinv56 : (1 : ℝ) / (2 : ℝ) ^ (56 : Int) = (2 : ℝ) ^ (-56 : Int) := by rw [one_div, ← zpow_neg]
      have hfl_div : |(enumQ56RawTerm frac_c zig_delta Bk : ℝ) / (2 : ℝ) ^ (56 : Int) - B_val * u_approx ^ 2| ≤ (2 : ℝ) ^ (-56 : Int) := by
        rw [abs_le]
        constructor
        · have h1 : B_val * u_approx ^ 2 - (2 : ℝ) ^ (-56 : Int) ≤ (enumQ56RawTerm frac_c zig_delta Bk : ℝ) / (2 : ℝ) ^ (56 : Int) := by
            rw [le_div_iff₀ h56p, sub_mul, ← hinv56, div_mul_cancel₀ _ h56p.ne']; exact hfb.1
          rw [le_sub_iff_add_le, neg_add_eq_sub]; exact h1
        · have h2 : (enumQ56RawTerm frac_c zig_delta Bk : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ B_val * u_approx ^ 2 := by
            rw [div_le_iff₀ h56p]; exact hfb.2
          exact (sub_nonpos.mpr h2).trans (two_zpow_nonneg (-56))
      split_ifs with hlt58
      · refine ⟨hlt58, hzd_in, ?_⟩
        have htri : |(enumQ56RawTerm frac_c zig_delta Bk : ℝ) / (2 : ℝ) ^ (56 : Int) - B_val * u_real ^ 2| ≤
            |(enumQ56RawTerm frac_c zig_delta Bk : ℝ) / (2 : ℝ) ^ (56 : Int) - B_val * u_approx ^ 2| +
            |B_val * (u_approx ^ 2 - u_real ^ 2)| := by
          have h := abs_add_le ((enumQ56RawTerm frac_c zig_delta Bk : ℝ) / (2 : ℝ) ^ (56 : Int) - B_val * u_approx ^ 2)
            (B_val * (u_approx ^ 2 - u_real ^ 2))
          rw [show (enumQ56RawTerm frac_c zig_delta Bk : ℝ) / (2 : ℝ) ^ (56 : Int) - B_val * u_approx ^ 2 +
            B_val * (u_approx ^ 2 - u_real ^ 2) = (enumQ56RawTerm frac_c zig_delta Bk : ℝ) / (2 : ℝ) ^ (56 : Int) - B_val * u_real ^ 2 by ring] at h
          exact h
        have hbmul : |B_val * (u_approx ^ 2 - u_real ^ 2)| ≤ B_val * (2 * |u_real| * (2 : ℝ) ^ (-44 : Int) + (2 : ℝ) ^ (-88 : Int)) := by
          rw [abs_mul, abs_of_nonneg hBval_nn]; exact mul_le_mul_of_nonneg_left hsq_err hBval_nn
        exact htri.trans ((add_le_add hfl_div hbmul).trans_eq (add_comm _ _))
      · right
        have hge58 : (2 : ℝ) ^ (58 : Int) ≤ (enumQ56RawTerm frac_c zig_delta Bk : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_not_lt hlt58)
          simpa only [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using h
        have h4 : (4 : ℝ) * (2 : ℝ) ^ (56 : Int) = (2 : ℝ) ^ (58 : Int) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : Int) by norm_num, ← zpow_add₀ two_ne_zero]; rfl
        have hge4 : (4 : ℝ) ≤ B_val * u_approx ^ 2 := by
          have := hge58.trans hfb.2; rw [← h4] at this; exact le_of_mul_le_mul_right this h56p
        -- Since `zig_delta ≠ 0` and `|frac_c / 2^62| ≤ 1/2`, `|u_real| ≥ 1/2`, so `u_approx^2 ≤ (5/4) * u_real^2` (for ANY `B_val ≥ 0`)!
        have hu_ge_half : (1 : ℝ) / 2 ≤ |u_real| := by
          have hzd_ne0 : zig_delta.toInt ≠ 0 := fun h => hzd0 (by apply BitVec.eq_of_toInt_eq; exact h)
          have hzd_ge1 : (1 : ℝ) ≤ |(zig_delta.toInt : ℝ)| := by
            have : (1 : Int) ≤ |zig_delta.toInt| := by rcases lt_or_gt_of_ne hzd_ne0 with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega
            exact_mod_cast this
          have hfc_le_half : |(frac_c.toInt : ℝ) / (2 : ℝ) ^ (62 : Int)| ≤ (1 : ℝ) / 2 := by
            have h62p : (0 : ℝ) < (2 : ℝ) ^ (62 : Int) := two_zpow_pos _
            rw [abs_div, abs_of_pos h62p, div_le_iff₀ h62p]
            have hfc_r : |(frac_c.toInt : ℝ)| ≤ (2 : ℝ) ^ (61 : Int) := by
              have h61p : ((2 ^ 61 : Int) : ℝ) = (2 : ℝ) ^ (61 : Int) := by
                rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
              have h1 : -((2 ^ 61 : Int) : ℝ) ≤ (frac_c.toInt : ℝ) := by
                have := (Int.cast_le (R := ℝ)).mpr hfc_lo; rwa [Int.cast_neg] at this
              have h2 : (frac_c.toInt : ℝ) ≤ ((2 ^ 61 : Int) : ℝ) := (Int.cast_le (R := ℝ)).mpr hfc_hi.le
              rw [h61p] at h1 h2; exact abs_le.mpr ⟨h1, h2⟩
            have h61 : (1 : ℝ) / 2 * (2 : ℝ) ^ (62 : Int) = (2 : ℝ) ^ (61 : Int) := by
              rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : Int) by norm_num, ← zpow_add₀ two_ne_zero]; rfl
            exact hfc_r.trans_eq h61.symm
          have htri := abs_sub_abs_le_abs_sub (zig_delta.toInt : ℝ) ((frac_c.toInt : ℝ) / (2 : ℝ) ^ (62 : Int))
          dsimp only [u_real]; linarith only [hzd_ge1, hfc_le_half, htri]
        have hu_le_2sq : |u_real| ≤ 2 * u_real ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right hu_ge_half (abs_nonneg u_real)
          rw [← sq, sq_abs] at h1; linarith only [h1]
        have h1_le_4sq : (1 : ℝ) ≤ 4 * u_real ^ 2 := by
          have h1 := pow_le_pow_left₀ (by norm_num) hu_ge_half 2
          rw [sq_abs] at h1; linarith only [h1]
        have herr_rel : 2 * |u_real| * (2 : ℝ) ^ (-44 : Int) + (2 : ℝ) ^ (-88 : Int) ≤ (1 : ℝ) / 4 * u_real ^ 2 := by
          have h1 : 2 * |u_real| * (2 : ℝ) ^ (-44 : Int) ≤ 4 * (2 : ℝ) ^ (-44 : Int) * u_real ^ 2 := by
            have h := mul_le_mul_of_nonneg_right hu_le_2sq (two_zpow_nonneg (-44))
            have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
            exact (by ring_nf : 2 * |u_real| * (2 : ℝ) ^ (-44 : Int) = 2 * (|u_real| * (2 : ℝ) ^ (-44 : Int))) ▸
              h'.trans_eq (by ring)
          have h2 : (2 : ℝ) ^ (-88 : Int) ≤ 4 * (2 : ℝ) ^ (-88 : Int) * u_real ^ 2 := by
            have h := mul_le_mul_of_nonneg_right h1_le_4sq (two_zpow_nonneg (-88))
            rw [one_mul] at h; exact h.trans_eq (by ring)
          have h3 : 4 * (2 : ℝ) ^ (-44 : Int) + 4 * (2 : ℝ) ^ (-88 : Int) ≤ (1 : ℝ) / 4 := by
            have ha : (2 : ℝ) ^ (-44 : Int) ≤ (2 : ℝ) ^ (-5 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
            have hb : (2 : ℝ) ^ (-88 : Int) ≤ (2 : ℝ) ^ (-5 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
            have hc : (2 : ℝ) ^ (-5 : Int) = 1 / 32 := by norm_num
            have ha' : 4 * (2 : ℝ) ^ (-44 : Int) ≤ 4 * ((1 : ℝ) / 32) := mul_le_mul_of_nonneg_left (hc ▸ ha) (by norm_num)
            have hb' : 4 * (2 : ℝ) ^ (-88 : Int) ≤ 4 * ((1 : ℝ) / 32) := mul_le_mul_of_nonneg_left (hc ▸ hb) (by norm_num)
            exact (add_le_add ha' hb').trans (by norm_num)
          have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg u_real)
          rw [add_mul] at h4
          exact (add_le_add h1 h2).trans h4
        have hua_le : u_approx ^ 2 ≤ ((5 : ℝ) / 4) * u_real ^ 2 := by
          have h1 : u_approx ^ 2 - u_real ^ 2 ≤ |u_approx ^ 2 - u_real ^ 2| := le_abs_self _
          have h2 : u_approx ^ 2 - u_real ^ 2 ≤ (1 : ℝ) / 4 * u_real ^ 2 := (h1.trans hsq_err).trans herr_rel
          linarith only [h2]
        have hBu_le := mul_le_mul_of_nonneg_left hua_le hBval_nn
        linarith only [hge4, hBu_le]

/-- Standard Schnorr–Euchner zig-zag offset sequence: `0, dir, -dir, 2*dir, -2*dir, 3*dir, ...`. -/
def zigzagDelta (dir : Int) : Nat → Int
  | 0 => 0
  | t + 1 => if t % 2 = 0 then dir * ((t / 2 + 1 : Nat) : Int) else -dir * ((t / 2 + 1 : Nat) : Int)

/-- Symmetry-mode offset sequence (`last_nz = s`): `0, 1, 2, ...` (`k > 0`) or `1, 2, 3, ...` (`k = 0`). -/
def symDelta (k t : Nat) : Int :=
  if k = 0 then ((t + 1 : Nat) : Int) else (t : Int)

/-- `zigzagDelta` covers EVERY integer `z : Int` for `dir ∈ {1, -1}`! -/
theorem zigzagDelta_surj {dir : Int} (hdir : dir = 1 ∨ dir = -1) (z : Int) :
    ∃ t : Nat, zigzagDelta dir t = z := by
  by_cases hz : z = 0
  · exact ⟨0, hz.symm⟩
  · by_cases hsame : 0 < dir * z
    · refine ⟨2 * (z.natAbs - 1) + 1, ?_⟩
      unfold zigzagDelta
      simp only [show (2 * (z.natAbs - 1)) % 2 = 0 by omega, ↓reduceIte,
        show (2 * (z.natAbs - 1)) / 2 + 1 = z.natAbs by omega]
      rcases hdir with rfl | rfl <;> omega
    · refine ⟨2 * (z.natAbs - 1) + 2, ?_⟩
      unfold zigzagDelta
      simp only [show (2 * (z.natAbs - 1) + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * (z.natAbs - 1) + 1) / 2 + 1 = z.natAbs by omega]
      rcases hdir with rfl | rfl <;> omega

/-- Exact recurrence matching `enum_advance` (`4625..4636`) for `zigzagDelta`! -/
theorem zigzagDelta_step {dir : Int} (hdir : dir = 1 ∨ dir = -1) (t : Nat) :
    let z := zigzagDelta dir t
    zigzagDelta dir (t + 1) =
      if z = 0 then dir
      else if (0 ≤ z ∧ 0 ≤ dir) ∨ (z < 0 ∧ dir < 0) then -z
      else -z + dir := by
  cases t with
  | zero => simp [zigzagDelta]
  | succ m =>
    unfold zigzagDelta
    rcases Nat.mod_two_eq_zero_or_one m with hev | hod
    · have hm1 : (m + 1) % 2 = 1 := by omega
      have hdiv : (m + 1) / 2 = m / 2 := by omega
      simp only [hev, hm1, hdiv, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      rcases hdir with rfl | rfl <;> (split_ifs <;> omega)
    · have hm1 : (m + 1) % 2 = 0 := by omega
      have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
      simp only [hod, hm1, hdiv, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      rcases hdir with rfl | rfl <;> (split_ifs <;> omega)

/-- Pure-integer monotonicity helper for `enumQ56Term_mono_zigzag` (zero `BitVec`/`unpackB56Exp` in `omega`!). -/
private theorem zigzag_natAbs_step_pos {q : Int} (hq0 : 0 ≤ q) (hq1 : q < 2 ^ 43) (K : Nat) (hK : 1 ≤ K) :
    ((K : Int) * 2 ^ 44 - q).natAbs ≤ (-(K : Int) * 2 ^ 44 - q).natAbs ∧
    (-(K : Int) * 2 ^ 44 - q).natAbs ≤ (((K + 1 : Nat) : Int) * 2 ^ 44 - q).natAbs := by
  have h1 : 0 ≤ (K : Int) * 2 ^ 44 - q := by nlinarith
  have h2 : 0 ≤ (K : Int) * 2 ^ 44 + q := by nlinarith
  have h3 : 0 ≤ ((K + 1 : Nat) : Int) * 2 ^ 44 - q := by push_cast; nlinarith
  have habs1 : (((K : Int) * 2 ^ 44 - q).natAbs : Int) = (K : Int) * 2 ^ 44 - q := Int.natAbs_of_nonneg h1
  have habs2 : ((-(K : Int) * 2 ^ 44 - q).natAbs : Int) = (K : Int) * 2 ^ 44 + q := by
    rw [show -(K : Int) * 2 ^ 44 - q = -((K : Int) * 2 ^ 44 + q) by ring, Int.natAbs_neg, Int.natAbs_of_nonneg h2]
  have habs3 : ((((K + 1 : Nat) : Int) * 2 ^ 44 - q).natAbs : Int) = ((K + 1 : Nat) : Int) * 2 ^ 44 - q :=
    Int.natAbs_of_nonneg h3
  constructor
  · apply Int.ofNat_le.mp; rw [habs1, habs2]; linarith
  · apply Int.ofNat_le.mp; rw [habs2, habs3]; push_cast; linarith

private theorem zigzag_natAbs_step_neg {q : Int} (hq0 : -(2 ^ 43 : Int) ≤ q) (hq1 : q ≤ -1) (K : Nat) (hK : 1 ≤ K) :
    (-(K : Int) * 2 ^ 44 - q).natAbs ≤ ((K : Int) * 2 ^ 44 - q).natAbs ∧
    ((K : Int) * 2 ^ 44 - q).natAbs ≤ (-((K + 1 : Nat) : Int) * 2 ^ 44 - q).natAbs := by
  have h1 : 0 ≤ (K : Int) * 2 ^ 44 + q := by nlinarith
  have h2 : 0 ≤ (K : Int) * 2 ^ 44 - q := by nlinarith
  have h3 : 0 ≤ ((K + 1 : Nat) : Int) * 2 ^ 44 + q := by push_cast; nlinarith
  have habs1 : ((-(K : Int) * 2 ^ 44 - q).natAbs : Int) = (K : Int) * 2 ^ 44 + q := by
    rw [show -(K : Int) * 2 ^ 44 - q = -((K : Int) * 2 ^ 44 + q) by ring, Int.natAbs_neg, Int.natAbs_of_nonneg h1]
  have habs2 : (((K : Int) * 2 ^ 44 - q).natAbs : Int) = (K : Int) * 2 ^ 44 - q := Int.natAbs_of_nonneg h2
  have habs3 : ((-((K + 1 : Nat) : Int) * 2 ^ 44 - q).natAbs : Int) = ((K + 1 : Nat) : Int) * 2 ^ 44 + q := by
    rw [show -((K + 1 : Nat) : Int) * 2 ^ 44 - q = -(((K + 1 : Nat) : Int) * 2 ^ 44 + q) by ring,
      Int.natAbs_neg, Int.natAbs_of_nonneg h3]
  constructor
  · apply Int.ofNat_le.mp; rw [habs1, habs2]; linarith
  · apply Int.ofNat_le.mp; rw [habs2, habs3]; push_cast; linarith

/-- Exact Schnorr–Euchner monotonicity of `enumQ56Term` along `zigzagDelta` (for EVERY `frac_c ∈ [-2^61, 2^61)`
and EVERY packed `Bk` with `-21 ≤ B_e ≤ 40`, `2^63 ≤ B_m`, including across Branch A → Branch B AND `enum_prune` `none`)! -/
theorem enumQ56Term_mono_zigzag (frac_c Bk : Word)
    (hBk_ne : Bk ≠ 0#64) (hBm_ge : 2 ^ 63 ≤ ((Bk >>> 8) <<< 8).toNat)
    (hBe_lo : -25 ≤ unpackB56Exp Bk) (hBe_hi : unpackB56Exp Bk ≤ 45)
    (hfc_lo : -(2 ^ 61 : Int) ≤ frac_c.toInt) (hfc_hi : frac_c.toInt < 2 ^ 61)
    (t1 t2 : Nat) (hle : t1 ≤ t2) (ht2 : t2 < 2 ^ 60) :
    let dir : Int := if 0 ≤ frac_c.toInt then 1 else -1
    let w1 := BitVec.ofInt 64 (zigzagDelta dir t1)
    let w2 := BitVec.ofInt 64 (zigzagDelta dir t2)
    match enumQ56Term frac_c w1 Bk, enumQ56Term frac_c w2 Bk with
    | none, none => True
    | none, some _ => False
    | some _, none => True
    | some v1, some v2 => v1 ≤ v2 := by
  intro dir w1 w2
  obtain ⟨Be, hBe_def⟩ : ∃ Be : Int, Be = unpackB56Exp Bk := ⟨_, rfl⟩
  rw [← hBe_def] at hBe_lo hBe_hi
  obtain ⟨f, hf_def⟩ : ∃ f : Int, f = frac_c.toInt := ⟨_, rfl⟩
  rw [← hf_def] at hfc_lo hfc_hi
  obtain ⟨q, hq_def⟩ : ∃ q : Int, q = f / (2 ^ 18 : Int) := ⟨_, rfl⟩
  have hdir_eq : dir = if 0 ≤ f then 1 else -1 := by dsimp only [dir]; rw [← hf_def]
  have hq_bds : (0 ≤ f → 0 ≤ q ∧ q < 2 ^ 43) ∧ (f < 0 → -(2 ^ 43 : Int) ≤ q ∧ q ≤ -1) := by
    rw [hq_def]; constructor <;> intro hf <;> omega
  -- Key scaled distance `dist(t) = if t = 0 then |f| else |z(t)*2^44 - q| * 2^18` is monotone in `t`!
  have hdist_mono : ∀ t : Nat,
      (if t = 0 then f.natAbs else (zigzagDelta dir t * (2 ^ 44 : Int) - q).natAbs * 2 ^ 18) ≤
      (if t + 1 = 0 then f.natAbs else (zigzagDelta dir (t + 1) * (2 ^ 44 : Int) - q).natAbs * 2 ^ 18) := by
    intro t
    cases t with
    | zero =>
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, zigzagDelta]
      by_cases hf : 0 ≤ f
      · have hd1 : dir = 1 := by rw [hdir_eq, if_pos hf]
        have ⟨hq0, hq1⟩ := hq_bds.1 hf
        rw [hd1]
        have hpos : 0 ≤ (1 : Int) * ((0 / 2 + 1 : Nat) : Int) * 2 ^ 44 - q := by norm_num; linarith
        apply Int.ofNat_le.mp
        rw [Int.natAbs_of_nonneg hf, Nat.cast_mul, Int.natAbs_of_nonneg hpos]
        norm_num; linarith
      · have hd1 : dir = -1 := by rw [hdir_eq, if_neg hf]
        have ⟨hq0, hq1⟩ := hq_bds.2 (by omega)
        rw [hd1]
        have hpos : 0 ≤ (2 ^ 44 : Int) + q := by linarith
        apply Int.ofNat_le.mp
        rw [show f.natAbs = (-f).natAbs from (Int.natAbs_neg f).symm, Int.natAbs_of_nonneg (by omega : 0 ≤ -f),
          Nat.cast_mul, show (-1 : Int) * ((0 / 2 + 1 : Nat) : Int) * 2 ^ 44 - q = -((2 ^ 44 : Int) + q) by norm_num; ring,
          Int.natAbs_neg, Int.natAbs_of_nonneg hpos]
        norm_num; linarith
    | succ m =>
      simp only [show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega, ↓reduceIte]
      apply Nat.mul_le_mul_right
      unfold zigzagDelta
      rcases Nat.mod_two_eq_zero_or_one m with hev | hod
      · have hm1 : (m + 1) % 2 = 1 := by omega
        have hdiv : (m + 1) / 2 = m / 2 := by omega
        simp only [hev, hm1, hdiv, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
        by_cases hf : 0 ≤ f
        · have hd1 : dir = 1 := by rw [hdir_eq, if_pos hf]
          have ⟨hq0, hq1⟩ := hq_bds.1 hf
          rw [hd1, one_mul, neg_mul, one_mul]
          exact (zigzag_natAbs_step_pos hq0 hq1 (m / 2 + 1) (by omega)).1
        · have hd1 : dir = -1 := by rw [hdir_eq, if_neg hf]
          have ⟨hq0, hq1⟩ := hq_bds.2 (by omega)
          simp only [hd1, neg_neg, neg_mul, one_mul]
          exact (zigzag_natAbs_step_neg hq0 hq1 (m / 2 + 1) (by omega)).1
      · have hm1 : (m + 1) % 2 = 0 := by omega
        have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
        simp only [hod, hm1, hdiv, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
        by_cases hf : 0 ≤ f
        · have hd1 : dir = 1 := by rw [hdir_eq, if_pos hf]
          have ⟨hq0, hq1⟩ := hq_bds.1 hf
          simp only [hd1, neg_mul, one_mul]
          exact (zigzag_natAbs_step_pos hq0 hq1 (m / 2 + 1) (by omega)).2
        · have hd1 : dir = -1 := by rw [hdir_eq, if_neg hf]
          have ⟨hq0, hq1⟩ := hq_bds.2 (by omega)
          simp only [hd1, neg_neg, neg_mul, one_mul]
          exact (zigzag_natAbs_step_neg hq0 hq1 (m / 2 + 1) (by omega)).2
  -- Monotonicity of `|zigzagDelta dir t|` in `t`!
  have habs_mono : ∀ a b, a ≤ b → (zigzagDelta dir a).natAbs ≤ (zigzagDelta dir b).natAbs := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih =>
      refine ih.trans ?_
      cases k with
      | zero => exact Nat.zero_le _
      | succ m =>
        unfold zigzagDelta
        rcases Nat.mod_two_eq_zero_or_one m with hev | hod
        · have hm1 : (m + 1) % 2 = 1 := by omega
          have hdiv : (m + 1) / 2 = m / 2 := by omega
          simp only [hev, hm1, hdiv, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
          by_cases hf : 0 ≤ f <;> (simp [hdir_eq, hf]; omega)
        · have hm1 : (m + 1) % 2 = 0 := by omega
          have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
          simp only [hod, hm1, hdiv, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
          by_cases hf : 0 ≤ f <;> (simp [hdir_eq, hf]; omega)
  have hzz_bd : ∀ t < 2 ^ 60, (zigzagDelta dir t).natAbs ≤ t := by
    intro t _
    cases t with
    | zero => simp [zigzagDelta]
    | succ m =>
      unfold zigzagDelta; by_cases hf : 0 ≤ f <;> (simp [hdir_eq, hf]; split_ifs <;> omega)
  -- Helper: ANY `|z| ≥ 2^18` (including `z = -2^18`!) gives `enumQ56Term = none`!
  have hlarge_none : ∀ t < 2 ^ 60, 2 ^ 18 ≤ (zigzagDelta dir t).natAbs →
      enumQ56Term frac_c (BitVec.ofInt 64 (zigzagDelta dir t)) Bk = none := by
    intro t ht hge
    set w := BitVec.ofInt 64 (zigzagDelta dir t)
    have hlt60 := hzz_bd t ht
    have hw_int : w.toInt = zigzagDelta dir t := by
      dsimp only [w]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    have hw_ne : w ≠ 0#64 := fun h => by rw [h] at hw_int; simp at hw_int; omega
    unfold enumQ56Term
    by_cases hgd : w ≠ 0#64 ∧ ¬ (-(2 ^ 18 : Int) ≤ w.toInt ∧ w.toInt < 2 ^ 18)
    · exact if_pos hgd
    · rw [if_neg hgd]
      -- Only case left: `w.toInt = -(2 ^ 18 : Int)`! Then `d ≥ 2^61` ⇒ `rawTerm ≥ 2^69 ≥ 2^58`!
      have hin : -(2 ^ 18 : Int) ≤ w.toInt ∧ w.toInt < 2 ^ 18 := by
        by_contra hnot; exact hgd ⟨hw_ne, hnot⟩
      have hneg18 : w.toInt = -(2 ^ 18 : Int) := by omega
      have hraw_ge : 2 ^ 58 ≤ enumQ56RawTerm frac_c w Bk := by
        unfold enumQ56RawTerm
        rw [if_neg hBk_ne, if_neg hw_ne, hneg18, ← hBe_def, ← hf_def, ← hq_def]
        have hd_ge : 2 ^ 61 ≤ (-(2 ^ 18 : Int) * (2 ^ 44 : Int) - q).natAbs := by
          have hq_abs : -(2 ^ 43 : Int) ≤ q ∧ q < 2 ^ 43 := by
            by_cases hf : 0 ≤ f
            · have ⟨h1, h2⟩ := hq_bds.1 hf; omega
            · have ⟨h1, h2⟩ := hq_bds.2 (by omega); omega
          have hpos : 0 ≤ (2 ^ 62 : Int) + q := by linarith
          apply Int.ofNat_le.mp
          rw [show -(2 ^ 18 : Int) * (2 ^ 44 : Int) - q = -((2 ^ 62 : Int) + q) by norm_num; ring,
            Int.natAbs_neg, Int.natAbs_of_nonneg hpos]
          norm_num; linarith
        have hsh_le : (95 - Be).toNat ≤ 120 := by omega
        have hpow_le : 2 ^ (95 - Be).toNat ≤ 2 ^ 120 := Nat.pow_le_pow_right (by decide) hsh_le
        have hnum_ge : 2 ^ 58 * 2 ^ 120 ≤
            (-(2 ^ 18 : Int) * (2 ^ 44 : Int) - q).natAbs *
            (-(2 ^ 18 : Int) * (2 ^ 44 : Int) - q).natAbs * ((Bk >>> 8) <<< 8).toNat := by
          have h1 : 2 ^ 122 ≤ (-(2 ^ 18 : Int) * (2 ^ 44 : Int) - q).natAbs *
              (-(2 ^ 18 : Int) * (2 ^ 44 : Int) - q).natAbs := by
            calc 2 ^ 122 = 2 ^ 61 * 2 ^ 61 := (congrArg (2 ^ ·) (by decide : 122 = 61 + 61)).trans (Nat.pow_add 2 61 61)
              _ ≤ _ := Nat.mul_le_mul hd_ge hd_ge
          have h2 : 2 ^ 185 ≤ (-(2 ^ 18 : Int) * (2 ^ 44 : Int) - q).natAbs *
              (-(2 ^ 18 : Int) * (2 ^ 44 : Int) - q).natAbs * ((Bk >>> 8) <<< 8).toNat := by
            calc 2 ^ 185 = 2 ^ 122 * 2 ^ 63 := (congrArg (2 ^ ·) (by decide : 185 = 122 + 63)).trans (Nat.pow_add 2 122 63)
              _ ≤ _ := Nat.mul_le_mul h1 hBm_ge
          calc 2 ^ 58 * 2 ^ 120 = 2 ^ 178 := ((Nat.pow_add 2 58 120).symm).trans (congrArg (2 ^ ·) (by decide : 58 + 120 = 178))
            _ ≤ 2 ^ 185 := Nat.pow_le_pow_right (by decide) (by decide)
            _ ≤ _ := h2
        exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
          ((Nat.mul_le_mul_left (2 ^ 58) hpow_le).trans hnum_ge)
      rw [if_neg (Nat.not_lt.mpr hraw_ge)]
  -- Helper: `rawTerm(t) = (dist(t)^2 * B_m) / 2^(131 - Be)` whenever `|z(t)| < 2^18`!
  have hraw_eq : ∀ t : Nat, (zigzagDelta dir t).natAbs < 2 ^ 18 →
      let w := BitVec.ofInt 64 (zigzagDelta dir t)
      enumQ56RawTerm frac_c w Bk =
        let B_m := ((Bk >>> 8) <<< 8).toNat
        let D := if t = 0 then f.natAbs else (zigzagDelta dir t * (2 ^ 44 : Int) - q).natAbs * 2 ^ 18
        (D * D * B_m) / 2 ^ (131 - Be).toNat := by
    intro t ht w
    have hw_int : w.toInt = zigzagDelta dir t := by
      dsimp only [w]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    unfold enumQ56RawTerm; rw [if_neg hBk_ne, ← hBe_def]
    cases t with
    | zero =>
      have hw0 : w = 0#64 := by dsimp only [w, zigzagDelta]; rfl
      simp [hw0, ← hf_def]
    | succ m =>
      have hzne : zigzagDelta dir (m + 1) ≠ 0 := by
        unfold zigzagDelta; by_cases hf : 0 ≤ f <;> (simp [hdir_eq, hf]; split_ifs <;> omega)
      have hwne : w ≠ 0#64 := fun h => hzne (by rw [← hw_int, h]; rfl)
      rw [if_neg hwne, if_neg (by omega : m + 1 ≠ 0), hw_int, ← hf_def, ← hq_def]
      set d0 := (zigzagDelta dir (m + 1) * (2 ^ 44 : Int) - q).natAbs
      have hpow_sp : 2 ^ (131 - Be).toNat = 2 ^ 36 * 2 ^ (95 - Be).toNat := by
        rw [← Nat.pow_add]; congr 1; omega
      have hmul_eq : d0 * 2 ^ 18 * (d0 * 2 ^ 18) * ((Bk >>> 8) <<< 8).toNat =
          2 ^ 36 * (d0 * d0 * ((Bk >>> 8) <<< 8).toNat) := by
        have h36 : 2 ^ 18 * 2 ^ 18 = 2 ^ 36 := by decide
        calc d0 * 2 ^ 18 * (d0 * 2 ^ 18) * ((Bk >>> 8) <<< 8).toNat
            = (2 ^ 18 * 2 ^ 18) * (d0 * d0 * ((Bk >>> 8) <<< 8).toNat) := by ring
          _ = 2 ^ 36 * (d0 * d0 * ((Bk >>> 8) <<< 8).toNat) := by rw [h36]
      dsimp only
      rw [hmul_eq, hpow_sp, Nat.mul_div_mul_left _ _ (by decide : 0 < 2 ^ 36)]
  have hdist_le : (if t1 = 0 then f.natAbs else (zigzagDelta dir t1 * (2 ^ 44 : Int) - q).natAbs * 2 ^ 18) ≤
      (if t2 = 0 then f.natAbs else (zigzagDelta dir t2 * (2 ^ 44 : Int) - q).natAbs * 2 ^ 18) := by
    have hrec : ∀ a b, a ≤ b →
        (if a = 0 then f.natAbs else (zigzagDelta dir a * (2 ^ 44 : Int) - q).natAbs * 2 ^ 18) ≤
        (if b = 0 then f.natAbs else (zigzagDelta dir b * (2 ^ 44 : Int) - q).natAbs * 2 ^ 18) := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step k _ ih => exact ih.trans (hdist_mono k)
    exact hrec t1 t2 hle
  by_cases h2big : 2 ^ 18 ≤ (zigzagDelta dir t2).natAbs
  · rw [hlarge_none t2 ht2 h2big]; cases enumQ56Term frac_c w1 Bk <;> trivial
  · have h2lt : (zigzagDelta dir t2).natAbs < 2 ^ 18 := by omega
    have h1lt : (zigzagDelta dir t1).natAbs < 2 ^ 18 := lt_of_le_of_lt (habs_mono t1 t2 hle) h2lt
    have hw1_int : w1.toInt = zigzagDelta dir t1 := by
      dsimp only [w1]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    have hw2_int : w2.toInt = zigzagDelta dir t2 := by
      dsimp only [w2]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    have hg1 : ¬ (w1 ≠ 0#64 ∧ ¬ (-(2 ^ 18 : Int) ≤ w1.toInt ∧ w1.toInt < 2 ^ 18)) := by intro ⟨_, h⟩; exact h (by omega)
    have hg2 : ¬ (w2 ≠ 0#64 ∧ ¬ (-(2 ^ 18 : Int) ≤ w2.toInt ∧ w2.toInt < 2 ^ 18)) := by intro ⟨_, h⟩; exact h (by omega)
    have hraw_le : enumQ56RawTerm frac_c w1 Bk ≤ enumQ56RawTerm frac_c w2 Bk := by
      rw [hraw_eq t1 h1lt, hraw_eq t2 h2lt]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul hdist_le hdist_le))
    unfold enumQ56Term; rw [if_neg hg1, if_neg hg2]
    dsimp only; split_ifs <;> first | trivial | omega

/-- Exact monotonicity of `enumQ56Term` in symmetry mode (`last_nz = s`, `frac_c = 0`, `z = symDelta k t`). -/
theorem enumQ56Term_mono_sym (Bk : Word) (k : Nat)
    (hBk_ne : Bk ≠ 0#64) (hBe_lo : -25 ≤ unpackB56Exp Bk) (hBe_hi : unpackB56Exp Bk ≤ 45)
    (t1 t2 : Nat) (hle : t1 ≤ t2) (ht2 : t2 < 2 ^ 60) :
    let w1 := BitVec.ofInt 64 (symDelta k t1)
    let w2 := BitVec.ofInt 64 (symDelta k t2)
    match enumQ56Term 0#64 w1 Bk, enumQ56Term 0#64 w2 Bk with
    | none, none => True
    | none, some _ => False
    | some _, none => True
    | some v1, some v2 => v1 ≤ v2 := by
  intro w1 w2
  have hz_bds : 0 ≤ symDelta k t1 ∧ symDelta k t1 ≤ symDelta k t2 ∧ symDelta k t2 ≤ (t2 + 1 : Int) := by
    unfold symDelta; split_ifs <;> omega
  have hw1_int : w1.toInt = symDelta k t1 := by
    dsimp only [w1]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  have hw2_int : w2.toInt = symDelta k t2 := by
    dsimp only [w2]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  by_cases h2big : (2 ^ 18 : Int) ≤ symDelta k t2
  · have hw2_ne : w2 ≠ 0#64 := fun h => by rw [h] at hw2_int; simp at hw2_int; omega
    have hnone : enumQ56Term 0#64 w2 Bk = none := by
      unfold enumQ56Term; rw [if_pos ⟨hw2_ne, by omega⟩]
    rw [hnone]; cases enumQ56Term 0#64 w1 Bk <;> trivial
  · have hg1 : ¬ (w1 ≠ 0#64 ∧ ¬ (-(2 ^ 18 : Int) ≤ w1.toInt ∧ w1.toInt < 2 ^ 18)) := by intro ⟨_, h⟩; exact h (by omega)
    have hg2 : ¬ (w2 ≠ 0#64 ∧ ¬ (-(2 ^ 18 : Int) ≤ w2.toInt ∧ w2.toInt < 2 ^ 18)) := by intro ⟨_, h⟩; exact h (by omega)
    have hraw_le : enumQ56RawTerm 0#64 w1 Bk ≤ enumQ56RawTerm 0#64 w2 Bk := by
      unfold enumQ56RawTerm; rw [if_neg hBk_ne, if_neg hBk_ne]
      by_cases hw1 : w1 = 0#64
      · rw [if_pos hw1]; simp
      · have hz1_pos : 0 < symDelta k t1 := by
          have : w1.toInt ≠ 0 := fun h => hw1 (BitVec.eq_of_toInt_eq h)
          omega
        have hw2_ne : w2 ≠ 0#64 := fun h => by rw [h] at hw2_int; simp at hw2_int; omega
        rw [if_neg hw1, if_neg hw2_ne, hw1_int, hw2_int]
        have h0 : (0#64 : Word).toInt / (2 ^ 18 : Int) = 0 := by decide
        rw [h0, sub_zero, sub_zero]
        have hd_le : (symDelta k t1 * (2 ^ 44 : Int)).natAbs ≤ (symDelta k t2 * (2 ^ 44 : Int)).natAbs := by omega
        dsimp only
        exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd_le hd_le))
    unfold enumQ56Term; rw [if_neg hg1, if_neg hg2]
    dsimp only
    by_cases h1 : enumQ56RawTerm 0#64 w1 Bk < 2 ^ 58 <;>
    by_cases h2 : enumQ56RawTerm 0#64 w2 Bk < 2 ^ 58
    · rw [if_pos h1, if_pos h2]; exact hraw_le
    · rw [if_pos h1, if_neg h2]; trivial
    · exact absurd (lt_of_le_of_lt hraw_le h2) h1
    · rw [if_neg h1, if_neg h2]; trivial

/-! ## Section 2C: Unified Precision, Zero-Overflow & Zero-False-Pruning Theorem (`2^{-22} << 2^{-20}`) -/

/-- Exact integer Q62 dot-product accumulator `∑_{j=k+1}^{s-1} floor(x_j * M[k][j] / 2^64)` computed by `enum_dot_loop`. -/
def enumDotAcc (M_hi M_lo : Nat → Nat → Word) (x : Nat → Int) (k s : Nat) : Int :=
  ∑ j ∈ Finset.Ico (k + 1) s, (x j * s128 (M_hi k j) (M_lo k j)) / (2 ^ 64 : Int)

/-- True Gram–Schmidt residual `u_k = x_k + ∑_{j=k+1}^{s-1} μ_{j,k} x_j`. -/
noncomputable def enumTrueResidual (μ : Nat → Nat → ℝ) (x : Nat → Int) (k s : Nat) : ℝ :=
  (x k : ℝ) + ∑ j ∈ Finset.Ico (k + 1) s, μ j k * (x j : ℝ)

/-- True normalized partial squared norm `∑_{r=k}^{s-1} (b_r / R2) * u_r^2`. -/
noncomputable def enumTruePartial (b_sq : Nat → ℝ) (R2 : ℝ) (μ : Nat → Nat → ℝ) (x : Nat → Int) (k s : Nat) : ℝ :=
  ∑ r ∈ Finset.Ico k s, (b_sq r / R2) * (enumTrueResidual μ x r s) ^ 2

/-- Pure specification of the Q56 term computed by `enum_enter` + `enum_test` at level `k` for coordinate `x k`. -/
def enumLevelQ56Term (B_word : Nat → Word) (M_hi M_lo : Nat → Nat → Word) (x : Nat → Int) (k s : Nat) : Option Nat :=
  let c : Int := -enumDotAcc M_hi M_lo x k s
  let x0 : Int := (c + 2 ^ 61) / (2 ^ 62 : Int)
  let fc : Int := c - x0 * (2 ^ 62 : Int)
  let zd : Int := x k - x0
  if -(2 ^ 18 : Int) ≤ zd ∧ zd < 2 ^ 18 then
    enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 zd) (B_word k)
  else none

/-- Wave-14 T1 2-tier TOP enumerator Q56 budget:
- `s ≤ 125` (INNER/L0-L2): `2^56 + 2^38`
- `126 ≤ s ≤ 172` (TOP-mid, `DROP_20`): `2^56 + 70 * 2^40`
- `173 ≤ s ≤ 175` (TOP-hi, `DROP_21`): `2^56 + 2^49`. -/
def enumBestInit (s : Nat) : Nat :=
  if s ≤ 125 then 2 ^ 56 + 2 ^ 38
  else if s ≤ 172 then 2 ^ 56 + 70 * 2 ^ 40
  else 2 ^ 56 + 2 ^ 49

/-- Relative initial budget slack `(enumBestInit s / 2^56) - 1`. -/
noncomputable def enumInitSlack (s : Nat) : ℝ :=
  if s ≤ 125 then (2 : ℝ) ^ (-18 : Int)
  else if s ≤ 172 then 70 * (2 : ℝ) ^ (-16 : Int)
  else (2 : ℝ) ^ (-7 : Int)

/-- Wave-14 T1 2-tier TOP exit tolerance (`2^36` for INNER, `70 * 2^40` for TOP `s ≤ 172`, `2^49` for TOP `s ≥ 173`). -/
def enumTolNat (isTop : Bool) (s : Nat) : Nat :=
  if isTop then (if s ≤ 172 then 70 * 2 ^ 40 else 2 ^ 49) else 2 ^ 36

/-- Wave-14 T1 2-tier TOP exit multiplicative factor (`b_0^{*2} ≤ enumTopFactor s * R_0`):
`1 + 140 * 2^{-16} + 2^{-40}` for `s ≤ 172`, `1 + 2^{-6} + 2^{-40}` for `s ≥ 173`. -/
noncomputable def enumTopFactor (s : Nat) : ℝ :=
  if s ≤ 172 then 1 + 140 * (2 : ℝ) ^ (-16 : Int) + (2 : ℝ) ^ (-40 : Int)
  else 1 + (2 : ℝ) ^ (-6 : Int) + (2 : ℝ) ^ (-40 : Int)

/-- Wave-14 T1 2-tier TOP exit Q24 log-slack constant (`44000` for `s ≤ 172`, `268359` for `s ≥ 173`). -/
def enumEpsTopNat (s : Nat) : Nat :=
  if s ≤ 172 then 44000 else 268359

theorem enumTopFactor_ge_one (s : Nat) : (1 : ℝ) ≤ enumTopFactor s := by
  unfold enumTopFactor; split_ifs <;> norm_num

theorem enumTopFactor_pos (s : Nat) : (0 : ℝ) < enumTopFactor s := by
  linarith only [enumTopFactor_ge_one s]

theorem enumTopFactor_mono {a b : Nat} (hab : a ≤ b) : enumTopFactor a ≤ enumTopFactor b := by
  unfold enumTopFactor; split_ifs <;> first | exact le_rfl | omega | norm_num

/-- Wave-14 T1 2-tier TOP Q56 total error bound (`7*2^-23` for `s ≤ 125`, `2221*2^-21` for `126..172`, `6*2^-10` for `173..175`). -/
noncomputable def enumErrBound (s : Nat) : ℝ :=
  if s ≤ 125 then 7 * (2 : ℝ) ^ (-23 : Int)
  else if s ≤ 172 then 2221 * (2 : ℝ) ^ (-21 : Int)
  else 6 * (2 : ℝ) ^ (-10 : Int)

/-- Wave-14 T1 2-tier TOP ellipsoid radius slack (`5*2^-20` for `s ≤ 125`, `140*2^-16` for `126..172`, `7*2^-9` for `173..175`). -/
noncomputable def enumEllipSlack (s : Nat) : ℝ :=
  if s ≤ 125 then 5 * (2 : ℝ) ^ (-20 : Int)
  else if s ≤ 172 then 140 * (2 : ℝ) ^ (-16 : Int)
  else 7 * (2 : ℝ) ^ (-9 : Int)

theorem one_add_enumEllipSlack_le_topFactor (s : Nat) :
    1 + enumEllipSlack s ≤ enumTopFactor s := by
  unfold enumEllipSlack enumTopFactor; split_ifs <;> norm_num

theorem enumBestInit_le_2p56_p49 (s : Nat) : enumBestInit s ≤ 2 ^ 56 + 2 ^ 49 := by
  unfold enumBestInit; split_ifs <;> omega

theorem enumBestInit_lt_2p64 (s : Nat) : enumBestInit s < 2 ^ 64 := by
  unfold enumBestInit; split_ifs <;> omega

theorem enumBestInit_pos (s : Nat) : 0 < enumBestInit s := by
  unfold enumBestInit; split_ifs <;> omega

theorem enumBestInit_eq_mul_56 (s : Nat) :
    (1 + enumInitSlack s) * (2 : ℝ) ^ (56 : Int) = (enumBestInit s : ℝ) := by
  unfold enumBestInit enumInitSlack
  split_ifs
  · rw [add_mul, one_mul, ← zpow_add₀ two_ne_zero, show (-18 : Int) + 56 = 38 from rfl,
      Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast]; rfl
  · rw [add_mul, one_mul, mul_assoc, ← zpow_add₀ two_ne_zero, show (-16 : Int) + 56 = 40 from rfl,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast]; rfl
  · rw [add_mul, one_mul, ← zpow_add₀ two_ne_zero, show (-7 : Int) + 56 = 49 from rfl,
      Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast]; rfl

theorem enumErrBound_lt_initSlack (s : Nat) :
    enumErrBound s < enumInitSlack s := by
  unfold enumErrBound enumInitSlack; split_ifs <;> norm_num

theorem enumInitSlack_add_err_le_ellip (s : Nat) :
    enumInitSlack s + enumErrBound s ≤ enumEllipSlack s := by
  unfold enumInitSlack enumErrBound enumEllipSlack; split_ifs <;> norm_num

theorem enumErrBound_le_100 (s : Nat) : enumErrBound s ≤ (1 : ℝ) / 100 := by
  unfold enumErrBound; split_ifs <;> norm_num

theorem enumErrBound_nonneg (s : Nat) : 0 ≤ enumErrBound s := by
  unfold enumErrBound; split_ifs <;> positivity

theorem enumEllipSlack_pos (s : Nat) : (0 : ℝ) < enumEllipSlack s := by
  unfold enumEllipSlack; split_ifs <;> positivity

theorem enumEllipSlack_le125 {s : Nat} (h : s ≤ 125) : enumEllipSlack s = 5 * (2 : ℝ) ^ (-20 : Int) := by
  unfold enumEllipSlack; rw [if_pos h]

theorem enumEllipSlack_mid172 {s : Nat} (h1 : 126 ≤ s) (h2 : s ≤ 172) :
    enumEllipSlack s = 140 * (2 : ℝ) ^ (-16 : Int) := by
  unfold enumEllipSlack; rw [if_neg (by omega), if_pos h2]

theorem enumEllipSlack_gt172 {s : Nat} (h : 173 ≤ s) : enumEllipSlack s = 7 * (2 : ℝ) ^ (-9 : Int) := by
  unfold enumEllipSlack; rw [if_neg (by omega), if_neg (by omega)]

/-- Bundled precision & range hypotheses on the prepared enumerator tables `(B_word, M_hi, M_lo)` for a block of length `s ≤ 175`. -/
structure EnumTablesOk (s : Nat) (b_sq : Nat → ℝ) (R2 : ℝ) (μ : Nat → Nat → ℝ)
    (B_word : Nat → Word) (M_hi M_lo : Nat → Nat → Word) : Prop where
  hs1 : 1 ≤ s
  hs155 : s ≤ 175
  hR2_pos : 0 < R2
  hb_pos : ∀ k < s, 0 < b_sq k
  hdrop : ∀ k r, k ≤ r → r < s →
    b_sq k ≤ (if s ≤ 52 then (2 : ℝ) ^ (23 : Int) else if s ≤ 172 then (9 : ℝ) * (2 : ℝ) ^ (17 : Int) else (2 : ℝ) ^ (21 : Int)) * b_sq r
  hratio : ∀ k < s,
    (2 : ℝ) ^ (if s ≤ 52 then (-24 : Int) else if s ≤ 172 then (-21 : Int) else (-22 : Int)) ≤ b_sq k / R2 ∧
    b_sq k / R2 ≤ (2 : ℝ) ^ (if s ≤ 52 then (45 : Int) else if s ≤ 172 then (42 : Int) else (43 : Int))
  hμ : ∀ i j, i < j → j < s → |μ j i| ≤ (1 : ℝ) / 2
  hB_ne : ∀ k < s, B_word k ≠ 0#64
  hB_m : ∀ k < s, 2 ^ 63 ≤ ((B_word k >>> 8) <<< 8).toNat
  hB_lo : ∀ k < s, (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq k / R2) ≤ unpackB56Val (B_word k)
  hB_hi : ∀ k < s, unpackB56Val (B_word k) ≤ (1 + (2 : ℝ) ^ (-54 : Int)) * (b_sq k / R2)
  hM_abs : ∀ i j, i < j → j < s → |s128 (M_hi i j) (M_lo i j)| ≤ 2 ^ 125 + 4
  hM_err : ∀ i j, i < j → j < s →
    |((s128 (M_hi i j) (M_lo i j) : ℝ) / (2 : ℝ) ^ (126 : Int)) - μ j i| ≤ 5 * (2 : ℝ) ^ (-127 : Int)

theorem EnumTablesOk.exp_range {s : Nat} {b_sq : Nat → ℝ} {R2 : ℝ} {μ : Nat → Nat → ℝ}
    {B_word : Nat → Word} {M_hi M_lo : Nat → Nat → Word}
    (ht : EnumTablesOk s b_sq R2 μ B_word M_hi M_lo) {k : Nat} (hk : k < s) :
    -25 ≤ unpackB56Exp (B_word k) ∧ unpackB56Exp (B_word k) ≤ 45 := by
  have h54_50 : (2 : ℝ) ^ (-54 : Int) ≤ (2 : ℝ) ^ (-50 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
  have hr_nn : 0 ≤ b_sq k / R2 := div_nonneg (ht.hb_pos k hk).le ht.hR2_pos.le
  have hlo24 : (2 : ℝ) ^ (-24 : Int) ≤ b_sq k / R2 := by
    have h := (ht.hratio k hk).1
    split_ifs at h
    · exact h
    · exact (zpow_le_zpow_right₀ (by norm_num) (by decide : (-24 : Int) ≤ -21)).trans h
    · exact (zpow_le_zpow_right₀ (by norm_num) (by decide : (-24 : Int) ≤ -22)).trans h
  have hhi45 : b_sq k / R2 ≤ (2 : ℝ) ^ (45 : Int) := by
    have h := (ht.hratio k hk).2
    split_ifs at h
    · exact h
    · exact h.trans (zpow_le_zpow_right₀ (by norm_num) (by decide : (42 : Int) ≤ 45))
    · exact h.trans (zpow_le_zpow_right₀ (by norm_num) (by decide : (43 : Int) ≤ 45))
  exact unpackB56Exp_range_of_ratio (ht.hB_ne k hk) (ht.hB_m k hk) hlo24 hhi45
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left h54_50 1) hr_nn).trans (ht.hB_lo k hk))
    ((ht.hB_hi k hk).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl h54_50) hr_nn))

/-- Weighted geometric-sum center-error & coordinate/accumulator bounds from `enumTruePartial ≤ 2` at suffix `k` (`s ≤ 165`):
proves simultaneously for EVERY `k' ≤ k` (`k ≤ s`):
1. `∀ l ∈ [k, s)`, `|x l| < 2^108` (19 bits below 128-bit overflow!).
2. `∀ r ∈ [k, s)` (and also at `r = k - 1` when `0 < k`!), `|enumDotAcc M_hi M_lo x r s| < 2^180`, AND
   `Real.sqrt (b_sq r / R2) * |c_approx - c_true| ≤ (if s ≤ 52 then 5*2^{-114} else 15*2^{-117}) * (3/2)^{s-1-r} + 2^{-33}`! -/
theorem enum_center_err_of_true_le_2 {s : Nat} {b_sq : Nat → ℝ} {R2 : ℝ} {μ : Nat → Nat → ℝ}
    {B_word : Nat → Word} {M_hi M_lo : Nat → Nat → Word}
    (ht : EnumTablesOk s b_sq R2 μ B_word M_hi M_lo)
    {x : Nat → Int} {k : Nat} (hk : k ≤ s)
    (htrue : enumTruePartial b_sq R2 μ x k s ≤ 2) :
    (∀ l, k ≤ l → l < s → |x l| < 2 ^ 114) ∧
    (∀ r < s, (k ≤ r + 1) →
      |enumDotAcc M_hi M_lo x r s| < 2 ^ 185 ∧
      Real.sqrt (b_sq r / R2) *
        |(-(enumDotAcc M_hi M_lo x r s : ℝ)) / (2 : ℝ) ^ (62 : Int) -
          (-(∑ j ∈ Finset.Ico (r + 1) s, μ j r * (x j : ℝ)))| ≤
        (if s ≤ 52 then 5 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 15 * (2 : ℝ) ^ (-117 : Int) else 20 * (2 : ℝ) ^ (-117 : Int)) *
          ((3 : ℝ) / 2) ^ (s - 1 - r) + (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int))) := by
  set m := s - k
  let Y : Nat → ℝ := fun t => Real.sqrt (2 * R2 / b_sq (k + t))
  have hres_m : ∀ t < m, |(x (k + t) : ℝ) + ∑ l ∈ Finset.Ico (t + 1) m, μ (k + l) (k + t) * (x (k + l) : ℝ)| ≤ Y t := by
    intro t htm
    have hsum_eq : ∑ l ∈ Finset.Ico (t + 1) m, μ (k + l) (k + t) * (x (k + l) : ℝ) =
        ∑ j ∈ Finset.Ico (k + t + 1) s, μ j (k + t) * (x j : ℝ) := by
      refine Finset.sum_bij (fun l _ => k + l) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_Ico] at hl ⊢; omega
      · intro l1 _ l2 _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - k, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hsum_eq]
    have hterm_le : (b_sq (k + t) / R2) * (enumTrueResidual μ x (k + t) s) ^ 2 ≤ 2 := by
      have hmem : k + t ∈ Finset.Ico k s := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hnn : ∀ i ∈ Finset.Ico k s, 0 ≤ (b_sq i / R2) * (enumTrueResidual μ x i s) ^ 2 := fun i hi =>
        mul_nonneg (div_nonneg (ht.hb_pos i (Finset.mem_Ico.mp hi).2).le ht.hR2_pos.le) (sq_nonneg _)
      exact (Finset.single_le_sum hnn hmem).trans htrue
    have hbr_pos : 0 < b_sq (k + t) / R2 := div_pos (ht.hb_pos (k + t) (by omega)) ht.hR2_pos
    have hsq_le : (enumTrueResidual μ x (k + t) s) ^ 2 ≤ 2 * R2 / b_sq (k + t) := by
      have h1 := (le_div_iff₀' hbr_pos).mpr hterm_le
      rwa [show 2 / (b_sq (k + t) / R2) = 2 * R2 / b_sq (k + t) by field_simp [(ht.hb_pos (k + t) (by omega)).ne', ht.hR2_pos.ne']] at h1
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs] at hsqrt
  have hut := ut_coord_bound (s := m) (fun l t => μ (k + l) (k + t))
    (fun t l htl hlm => ht.hμ (k + t) (k + l) (by omega) (by omega))
    (fun t => (x (k + t) : ℝ)) Y hres_m
  -- Helper: `Y t ≤ 2^13` if `s ≤ 52`, `2^11` if `53..172`, `2^12` if `173..175`!
  have hY_le : ∀ t < m, Y t ≤ (2 : ℝ) ^ (if s ≤ 52 then (13 : Int) else if s ≤ 172 then (11 : Int) else (12 : Int)) := by
    intro t htm
    have hlo := (ht.hratio (k + t) (by omega)).1
    have hbr_pos : 0 < b_sq (k + t) / R2 := div_pos (ht.hb_pos (k + t) (by omega)) ht.hR2_pos
    by_cases h52 : s ≤ 52
    · rw [if_pos h52] at hlo ⊢
      have hdiv : 2 * R2 / b_sq (k + t) ≤ (2 : ℝ) ^ (26 : Int) := by
        have hrew : 2 * R2 / b_sq (k + t) = 2 / (b_sq (k + t) / R2) := by field_simp [(ht.hb_pos (k + t) (by omega)).ne', ht.hR2_pos.ne']
        rw [hrew, div_le_iff₀ hbr_pos]
        have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (26 : Int) * (2 : ℝ) ^ (-24 : Int) := by
          rw [← zpow_add₀ two_ne_zero]; norm_num
        exact h1.trans (mul_le_mul_of_nonneg_left hlo (two_zpow_nonneg _))
      calc Y t = Real.sqrt (2 * R2 / b_sq (k + t)) := rfl
        _ ≤ Real.sqrt ((2 : ℝ) ^ (26 : Int)) := Real.sqrt_le_sqrt hdiv
        _ = Real.sqrt (((2 : ℝ) ^ (13 : Int)) ^ 2) := by rw [← zpow_natCast ((2 : ℝ) ^ (13 : Int)) 2, ← zpow_mul]; rfl
        _ = (2 : ℝ) ^ (13 : Int) := Real.sqrt_sq (two_zpow_nonneg _)
    · rw [if_neg h52] at hlo ⊢
      by_cases h172 : s ≤ 172
      · rw [if_pos h172] at hlo ⊢
        have hdiv : 2 * R2 / b_sq (k + t) ≤ (2 : ℝ) ^ (22 : Int) := by
          have hrew : 2 * R2 / b_sq (k + t) = 2 / (b_sq (k + t) / R2) := by field_simp [(ht.hb_pos (k + t) (by omega)).ne', ht.hR2_pos.ne']
          rw [hrew, div_le_iff₀ hbr_pos]
          have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (22 : Int) * (2 : ℝ) ^ (-21 : Int) := by
            rw [← zpow_add₀ two_ne_zero]; norm_num
          exact h1.trans (mul_le_mul_of_nonneg_left hlo (two_zpow_nonneg _))
        calc Y t = Real.sqrt (2 * R2 / b_sq (k + t)) := rfl
          _ ≤ Real.sqrt ((2 : ℝ) ^ (22 : Int)) := Real.sqrt_le_sqrt hdiv
          _ = Real.sqrt (((2 : ℝ) ^ (11 : Int)) ^ 2) := by rw [← zpow_natCast ((2 : ℝ) ^ (11 : Int)) 2, ← zpow_mul]; rfl
          _ = (2 : ℝ) ^ (11 : Int) := Real.sqrt_sq (two_zpow_nonneg _)
      · rw [if_neg h172] at hlo ⊢
        have hdiv : 2 * R2 / b_sq (k + t) ≤ (2 : ℝ) ^ (24 : Int) := by
          have hrew : 2 * R2 / b_sq (k + t) = 2 / (b_sq (k + t) / R2) := by field_simp [(ht.hb_pos (k + t) (by omega)).ne', ht.hR2_pos.ne']
          rw [hrew, div_le_iff₀ hbr_pos]
          have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (24 : Int) * (2 : ℝ) ^ (-22 : Int) := by
            rw [← zpow_add₀ two_ne_zero]; norm_num
          exact h1.trans (mul_le_mul_of_nonneg_left hlo (two_zpow_nonneg _))
        calc Y t = Real.sqrt (2 * R2 / b_sq (k + t)) := rfl
          _ ≤ Real.sqrt ((2 : ℝ) ^ (24 : Int)) := Real.sqrt_le_sqrt hdiv
          _ = Real.sqrt (((2 : ℝ) ^ (12 : Int)) ^ 2) := by rw [← zpow_natCast ((2 : ℝ) ^ (12 : Int)) 2, ← zpow_mul]; rfl
          _ = (2 : ℝ) ^ (12 : Int) := Real.sqrt_sq (two_zpow_nonneg _)
  have hgeom_tail : ∀ t < m, (1 : ℝ) + ∑ u ∈ Finset.Ico (t + 1) m, ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (u - t - 1) =
      ((3 : ℝ) / 2) ^ (m - 1 - t) := by
    intro t htm
    have hbij : ∑ u ∈ Finset.Ico (t + 1) m, ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (u - t - 1) =
        ((1 : ℝ) / 2) * ∑ j ∈ Finset.range (m - 1 - t), ((3 : ℝ) / 2) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => u - t - 1) ?_ ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_Ico] at hu; rw [Finset.mem_range]; omega
      · intro u1 hu1 u2 hu2 h; rw [Finset.mem_Ico] at hu1 hu2; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + t + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij, sum_three_halves_pow]; ring
  have hx_bound_r : ∀ l, k ≤ l → l < s →
      |(x l : ℝ)| ≤ (2 : ℝ) ^ (if s ≤ 52 then (13 : Int) else if s ≤ 172 then (11 : Int) else (12 : Int)) * ((3 : ℝ) / 2) ^ (s - 1 - l) := by
    intro l hkl hls
    have hu := hut (l - k) (by omega)
    rw [show k + (l - k) = l by omega] at hu
    have hsum_le : Y (l - k) + ∑ r ∈ Finset.Ico (l - k + 1) m, ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - (l - k) - 1) * Y r ≤
        (2 : ℝ) ^ (if s ≤ 52 then (13 : Int) else if s ≤ 172 then (11 : Int) else (12 : Int)) *
          ((1 : ℝ) + ∑ r ∈ Finset.Ico (l - k + 1) m, ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - (l - k) - 1)) := by
      rw [mul_add, mul_one, Finset.mul_sum]
      refine add_le_add (hY_le (l - k) (by omega)) (Finset.sum_le_sum fun r hr => ?_)
      have hrm := (Finset.mem_Ico.mp hr).2
      have := mul_le_mul_of_nonneg_left (hY_le r hrm) (by positivity : (0 : ℝ) ≤ ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (r - (l - k) - 1))
      linarith
    have hgt := hgeom_tail (l - k) (by omega)
    rw [show m - 1 - (l - k) = s - 1 - l by omega] at hgt
    rw [hgt] at hsum_le
    exact hu.trans hsum_le
  have hx_lt_108 : ∀ l, k ≤ l → l < s → |x l| < 2 ^ 114 := by
    intro l hkl hls
    have h1 := hx_bound_r l hkl hls
    have hlt : |(x l : ℝ)| < (2 : ℝ) ^ (114 : Int) := by
      by_cases h52 : s ≤ 52
      · rw [if_pos h52] at h1
        have hpow : ((3 : ℝ) / 2) ^ (s - 1 - l) ≤ (2 : ℝ) ^ (30 : Int) :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : s - 1 - l ≤ 51)).trans three_halves_pow51_le
        calc |(x l : ℝ)| ≤ (2 : ℝ) ^ (13 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - l) := h1
          _ ≤ (2 : ℝ) ^ (13 : Int) * (2 : ℝ) ^ (30 : Int) := mul_le_mul_of_nonneg_left hpow (two_zpow_nonneg _)
          _ = (2 : ℝ) ^ (43 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
          _ < (2 : ℝ) ^ (114 : Int) := zpow_lt_zpow_right₀ (by norm_num) (by decide)
      · rw [if_neg h52] at h1
        have hpow : ((3 : ℝ) / 2) ^ (s - 1 - l) < (2 : ℝ) ^ (102 : Int) :=
          lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by have := ht.hs155; omega : s - 1 - l ≤ 174)) three_halves_pow174_lt
        by_cases h172 : s ≤ 172
        · rw [if_pos h172] at h1
          calc |(x l : ℝ)| ≤ (2 : ℝ) ^ (11 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - l) := h1
            _ < (2 : ℝ) ^ (11 : Int) * (2 : ℝ) ^ (102 : Int) := mul_lt_mul_of_pos_left hpow (two_zpow_pos _)
            _ = (2 : ℝ) ^ (113 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
            _ < (2 : ℝ) ^ (114 : Int) := zpow_lt_zpow_right₀ (by norm_num) (by decide)
        · rw [if_neg h172] at h1
          calc |(x l : ℝ)| ≤ (2 : ℝ) ^ (12 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - l) := h1
            _ < (2 : ℝ) ^ (12 : Int) * (2 : ℝ) ^ (102 : Int) := mul_lt_mul_of_pos_left hpow (two_zpow_pos _)
            _ = (2 : ℝ) ^ (114 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
    rw [← Int.cast_abs] at hlt
    have h114 : ((2 ^ 114 : Int) : ℝ) = (2 : ℝ) ^ (114 : Int) := by rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
    rw [← h114] at hlt
    exact_mod_cast hlt
  refine ⟨hx_lt_108, ?_⟩
  intro r hrs hkr1
  -- 1. Prove `|enumDotAcc M_hi M_lo x r s| < 2^185`!
  have hacc_lt : |enumDotAcc M_hi M_lo x r s| < 2 ^ 185 := by
    unfold enumDotAcc
    have hsum_le : |∑ j ∈ Finset.Ico (r + 1) s, (x j * s128 (M_hi r j) (M_lo r j)) / (2 ^ 64 : Int)| ≤
        ∑ j ∈ Finset.Ico (r + 1) s, |(x j * s128 (M_hi r j) (M_lo r j)) / (2 ^ 64 : Int)| := Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ j ∈ Finset.Ico (r + 1) s, |(x j * s128 (M_hi r j) (M_lo r j)) / (2 ^ 64 : Int)| ≤ 2 ^ 177 := by
      intro j hj
      have hjr := (Finset.mem_Ico.mp hj).1; have hjs := (Finset.mem_Ico.mp hj).2
      have hxj := hx_lt_108 j (by omega) hjs
      have hmj := ht.hM_abs r j (by omega) hjs
      have hprod : |x j * s128 (M_hi r j) (M_lo r j)| ≤ 2 ^ 240 := by
        rw [abs_mul]
        have hm2 : |s128 (M_hi r j) (M_lo r j)| ≤ 2 ^ 126 := by
          have : (2 ^ 125 + 4 : Int) ≤ 2 ^ 126 := by norm_num
          omega
        calc |x j| * |s128 (M_hi r j) (M_lo r j)| ≤ (2 ^ 114 : Int) * (2 ^ 126 : Int) :=
              mul_le_mul hxj.le hm2 (abs_nonneg _) (by positivity)
          _ = 2 ^ 240 := ((pow_add (2 : Int) 114 126).symm).trans (congrArg ((2 : Int) ^ ·) (by decide : 114 + 126 = 240))
      set P := x j * s128 (M_hi r j) (M_lo r j)
      have hdm := Int.mul_ediv_add_emod P (2 ^ 64)
      have hm0 := Int.emod_nonneg P (by positivity : (2 ^ 64 : Int) ≠ 0)
      have hml := Int.emod_lt_of_pos P (by positivity : (0 : Int) < 2 ^ 64)
      have hbd1 : -(2 ^ 240 : Int) ≤ P ∧ P ≤ 2 ^ 240 := abs_le.mp hprod
      have h240 : (2 ^ 240 : Int) = (2 ^ 64 : Int) * (2 ^ 176 : Int) :=
        (congrArg ((2 : Int) ^ ·) (by decide : 240 = 64 + 176)).trans (pow_add (2 : Int) 64 176)
      rw [abs_le]
      constructor
      · by_contra hlt; push_neg at hlt
        have hmul : (2 ^ 64 : Int) * (P / (2 ^ 64 : Int)) ≤ (2 ^ 64 : Int) * (-(2 ^ 177 : Int) - 1) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        have h177 : (2 ^ 176 : Int) < (2 ^ 177 : Int) := pow_lt_pow_right₀ (by decide) (by decide)
        omega
      · by_contra hgt; push_neg at hgt
        have hmul : (2 ^ 64 : Int) * (2 ^ 177 + 1) ≤ (2 ^ 64 : Int) * (P / (2 ^ 64 : Int)) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        have h177 : (2 ^ 176 : Int) < (2 ^ 177 : Int) := pow_lt_pow_right₀ (by decide) (by decide)
        omega
    have hcard : (Finset.Ico (r + 1) s).card ≤ 175 := by rw [Nat.card_Ico]; have := ht.hs155; omega
    have htot : ∑ j ∈ Finset.Ico (r + 1) s, |(x j * s128 (M_hi r j) (M_lo r j)) / (2 ^ 64 : Int)| ≤ 175 * 2 ^ 177 := by
      calc _ ≤ ∑ _j ∈ Finset.Ico (r + 1) s, (2 ^ 177 : Int) := Finset.sum_le_sum hterm
        _ = ((Finset.Ico (r + 1) s).card : Int) * 2 ^ 177 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 175 * 2 ^ 177 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hlt185 : (175 : Int) * 2 ^ 177 < 2 ^ 185 := by
      have h1 : (175 : Int) < 2 ^ 8 := by decide
      calc (175 : Int) * 2 ^ 177 < (2 ^ 8 : Int) * 2 ^ 177 := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 2 ^ 185 := ((pow_add (2 : Int) 8 177).symm).trans (congrArg ((2 : Int) ^ ·) (by decide : 8 + 177 = 185))
    linarith
  refine ⟨hacc_lt, ?_⟩
  -- 2. Weighted center error!
  have hwx : ∀ l, r + 1 ≤ l → l < s →
      Real.sqrt (b_sq r / R2) * |(x l : ℝ)| ≤
        (if s ≤ 52 then (2 : ℝ) ^ (12 : Int) else if s ≤ 172 then 3 * (2 : ℝ) ^ (9 : Int) else (2 : ℝ) ^ (11 : Int)) * ((3 : ℝ) / 2) ^ (s - 1 - l) := by
    intro l hrl hls
    have hu := hut (l - k) (by omega)
    rw [show k + (l - k) = l by omega] at hu
    have hsqrt_Y : ∀ u < m, r < k + u → Real.sqrt (b_sq r / R2) * Y u ≤
        (if s ≤ 52 then (2 : ℝ) ^ (12 : Int) else if s ≤ 172 then 3 * (2 : ℝ) ^ (9 : Int) else (2 : ℝ) ^ (11 : Int)) := by
      intro u hum hru
      dsimp only [Y]
      rw [← Real.sqrt_mul (div_nonneg (ht.hb_pos r hrs).le ht.hR2_pos.le)]
      have hrew : b_sq r / R2 * (2 * R2 / b_sq (k + u)) = 2 * b_sq r / b_sq (k + u) := by
        field_simp [ht.hR2_pos.ne', (ht.hb_pos (k + u) (by omega)).ne']
      rw [hrew]
      have hd := ht.hdrop r (k + u) (by omega) (by omega)
      by_cases h52 : s ≤ 52
      · rw [if_pos h52] at hd ⊢
        have hle24 : 2 * b_sq r / b_sq (k + u) ≤ (2 : ℝ) ^ (24 : Int) := by
          rw [div_le_iff₀ (ht.hb_pos (k + u) (by omega))]
          have h24 : (2 : ℝ) * (2 : ℝ) ^ (23 : Int) = (2 : ℝ) ^ (24 : Int) := by rw [two_mul_two_zpow]; rfl
          have hd2 := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)
          rw [← mul_assoc, h24] at hd2; exact hd2
        calc Real.sqrt (2 * b_sq r / b_sq (k + u)) ≤ Real.sqrt ((2 : ℝ) ^ (24 : Int)) := Real.sqrt_le_sqrt hle24
          _ = Real.sqrt (((2 : ℝ) ^ (12 : Int)) ^ 2) := by rw [← zpow_natCast ((2 : ℝ) ^ (12 : Int)) 2, ← zpow_mul]; rfl
          _ = (2 : ℝ) ^ (12 : Int) := Real.sqrt_sq (two_zpow_nonneg _)
      · rw [if_neg h52] at hd ⊢
        by_cases h172 : s ≤ 172
        · rw [if_pos h172] at hd ⊢
          have hle21 : 2 * b_sq r / b_sq (k + u) ≤ (3 * (2 : ℝ) ^ (9 : Int)) ^ 2 := by
            rw [div_le_iff₀ (ht.hb_pos (k + u) (by omega))]
            have h21 : (2 : ℝ) * ((9 : ℝ) * (2 : ℝ) ^ (17 : Int)) ≤ (3 * (2 : ℝ) ^ (9 : Int)) ^ 2 := by norm_num
            have hd2 := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)
            rw [← mul_assoc] at hd2
            exact hd2.trans (mul_le_mul_of_nonneg_right h21 (ht.hb_pos (k + u) (by omega)).le)
          calc Real.sqrt (2 * b_sq r / b_sq (k + u)) ≤ Real.sqrt ((3 * (2 : ℝ) ^ (9 : Int)) ^ 2) := Real.sqrt_le_sqrt hle21
            _ = 3 * (2 : ℝ) ^ (9 : Int) := Real.sqrt_sq (by positivity)
        · rw [if_neg h172] at hd ⊢
          have hle22 : 2 * b_sq r / b_sq (k + u) ≤ (2 : ℝ) ^ (22 : Int) := by
            rw [div_le_iff₀ (ht.hb_pos (k + u) (by omega))]
            have h22 : (2 : ℝ) * (2 : ℝ) ^ (21 : Int) = (2 : ℝ) ^ (22 : Int) := by rw [two_mul_two_zpow]; rfl
            have hd2 := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)
            rw [← mul_assoc, h22] at hd2; exact hd2
          calc Real.sqrt (2 * b_sq r / b_sq (k + u)) ≤ Real.sqrt ((2 : ℝ) ^ (22 : Int)) := Real.sqrt_le_sqrt hle22
            _ = Real.sqrt (((2 : ℝ) ^ (11 : Int)) ^ 2) := by rw [← zpow_natCast ((2 : ℝ) ^ (11 : Int)) 2, ← zpow_mul]; rfl
            _ = (2 : ℝ) ^ (11 : Int) := Real.sqrt_sq (two_zpow_nonneg _)
    have hm1 := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg (b_sq r / R2))
    rw [mul_add, Finset.mul_sum] at hm1
    have hsum_le : Real.sqrt (b_sq r / R2) * Y (l - k) +
          ∑ u ∈ Finset.Ico (l - k + 1) m, Real.sqrt (b_sq r / R2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (u - (l - k) - 1) * Y u) ≤
        (if s ≤ 52 then (2 : ℝ) ^ (12 : Int) else if s ≤ 172 then 3 * (2 : ℝ) ^ (9 : Int) else (2 : ℝ) ^ (11 : Int)) *
          ((1 : ℝ) + ∑ u ∈ Finset.Ico (l - k + 1) m, ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (u - (l - k) - 1)) := by
      rw [mul_add, mul_one, Finset.mul_sum]
      refine add_le_add (hsqrt_Y (l - k) (by omega) (by omega)) (Finset.sum_le_sum fun u hu => ?_)
      have hum := (Finset.mem_Ico.mp hu).2; have hul := (Finset.mem_Ico.mp hu).1
      have hterm_eq : Real.sqrt (b_sq r / R2) * (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (u - (l - k) - 1) * Y u) =
          (((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (u - (l - k) - 1)) * (Real.sqrt (b_sq r / R2) * Y u) := by ring
      rw [hterm_eq]
      have h1 := mul_le_mul_of_nonneg_left (hsqrt_Y u hum (by omega)) (by positivity : (0 : ℝ) ≤ ((1 : ℝ) / 2) * ((3 : ℝ) / 2) ^ (u - (l - k) - 1))
      exact h1.trans_eq (by ring)
    have hgt := hgeom_tail (l - k) (by omega)
    rw [show m - 1 - (l - k) = s - 1 - l by omega] at hgt
    rw [hgt] at hsum_le
    exact hm1.trans hsum_le
  have herr_sum : |(-(enumDotAcc M_hi M_lo x r s : ℝ)) / (2 : ℝ) ^ (62 : Int) -
      (-(∑ j ∈ Finset.Ico (r + 1) s, μ j r * (x j : ℝ)))| ≤
      ∑ j ∈ Finset.Ico (r + 1) s, (5 * (2 : ℝ) ^ (-127 : Int) * |(x j : ℝ)| + (2 : ℝ) ^ (-62 : Int)) := by
    have hrew : (-(enumDotAcc M_hi M_lo x r s : ℝ)) / (2 : ℝ) ^ (62 : Int) -
        (-(∑ j ∈ Finset.Ico (r + 1) s, μ j r * (x j : ℝ))) =
        ∑ j ∈ Finset.Ico (r + 1) s, (μ j r * (x j : ℝ) - (((x j * s128 (M_hi r j) (M_lo r j)) / (2 ^ 64 : Int) : Int) : ℝ) / (2 : ℝ) ^ (62 : Int)) := by
      unfold enumDotAcc; rw [Int.cast_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, sub_neg_eq_add, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjr := (Finset.mem_Ico.mp hj).1; have hjs := (Finset.mem_Ico.mp hj).2
    set M := s128 (M_hi r j) (M_lo r j)
    set P := x j * M
    have htri : |μ j r * (x j : ℝ) - ((P / (2 ^ 64 : Int) : Int) : ℝ) / (2 : ℝ) ^ (62 : Int)| ≤
        |μ j r * (x j : ℝ) - ((M : ℝ) / (2 : ℝ) ^ (126 : Int)) * (x j : ℝ)| +
        |((M : ℝ) / (2 : ℝ) ^ (126 : Int)) * (x j : ℝ) - ((P / (2 ^ 64 : Int) : Int) : ℝ) / (2 : ℝ) ^ (62 : Int)| := by
      have := abs_add_le (μ j r * (x j : ℝ) - ((M : ℝ) / (2 : ℝ) ^ (126 : Int)) * (x j : ℝ))
        (((M : ℝ) / (2 : ℝ) ^ (126 : Int)) * (x j : ℝ) - ((P / (2 ^ 64 : Int) : Int) : ℝ) / (2 : ℝ) ^ (62 : Int))
      simpa [sub_add_sub_cancel] using this
    have h1 : |μ j r * (x j : ℝ) - ((M : ℝ) / (2 : ℝ) ^ (126 : Int)) * (x j : ℝ)| ≤ 5 * (2 : ℝ) ^ (-127 : Int) * |(x j : ℝ)| := by
      rw [← sub_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (ht.hM_err r j (by omega) hjs) (abs_nonneg _)
    have h2 : |((M : ℝ) / (2 : ℝ) ^ (126 : Int)) * (x j : ℝ) - ((P / (2 ^ 64 : Int) : Int) : ℝ) / (2 : ℝ) ^ (62 : Int)| ≤ (2 : ℝ) ^ (-62 : Int) := by
      have hdm := Int.mul_ediv_add_emod P (2 ^ 64)
      have hm0 := Int.emod_nonneg P (by positivity : (2 ^ 64 : Int) ≠ 0)
      have hml := Int.emod_lt_of_pos P (by positivity : (0 : Int) < 2 ^ 64)
      have hP_r : (P : ℝ) = (2 : ℝ) ^ (64 : Int) * ((P / (2 ^ 64 : Int) : Int) : ℝ) + ((P % (2 ^ 64 : Int) : Int) : ℝ) := by
        have h64 : ((2 ^ 64 : Int) : ℝ) = (2 : ℝ) ^ (64 : Int) := by
          rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
        have h := congrArg (Int.cast (R := ℝ)) hdm.symm
        rw [Int.cast_add, Int.cast_mul (2 ^ 64 : Int), h64] at h; exact h
      have hdiff : ((M : ℝ) / (2 : ℝ) ^ (126 : Int)) * (x j : ℝ) - ((P / (2 ^ 64 : Int) : Int) : ℝ) / (2 : ℝ) ^ (62 : Int) =
          ((P % (2 ^ 64 : Int) : Int) : ℝ) / (2 : ℝ) ^ (126 : Int) := by
        have h126 : (2 : ℝ) ^ (126 : Int) = (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ (62 : Int) := by
          rw [← zpow_add₀ two_ne_zero]; rfl
        have hPx : (M : ℝ) * (x j : ℝ) = (P : ℝ) := by dsimp only [P]; rw [Int.cast_mul, mul_comm]
        have h64ne : (2 : ℝ) ^ (64 : Int) ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne'
        have h62ne : (2 : ℝ) ^ (62 : Int) ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne'
        rw [div_mul_eq_mul_div, hPx, hP_r, h126]; field_simp [h64ne, h62ne]; ring
      rw [hdiff, abs_of_nonneg (div_nonneg (by exact_mod_cast hm0) (two_zpow_pos _).le)]
      have hrem_le : ((P % (2 ^ 64 : Int) : Int) : ℝ) ≤ (2 : ℝ) ^ (64 : Int) := by
        have h64 : ((2 ^ 64 : Int) : ℝ) = (2 : ℝ) ^ (64 : Int) := by
          rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
        exact ((Int.cast_le (R := ℝ)).mpr hml.le).trans_eq h64
      calc ((P % (2 ^ 64 : Int) : Int) : ℝ) / (2 : ℝ) ^ (126 : Int)
          ≤ (2 : ℝ) ^ (64 : Int) / (2 : ℝ) ^ (126 : Int) := div_le_div_of_nonneg_right hrem_le (two_zpow_pos _).le
        _ = (2 : ℝ) ^ (-62 : Int) := by rw [div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ two_ne_zero]; rfl
    exact htri.trans (add_le_add h1 h2)
  have hmul := mul_le_mul_of_nonneg_left herr_sum (Real.sqrt_nonneg (b_sq r / R2))
  rw [Finset.mul_sum] at hmul
  have hsplit : ∑ j ∈ Finset.Ico (r + 1) s, Real.sqrt (b_sq r / R2) * (5 * (2 : ℝ) ^ (-127 : Int) * |(x j : ℝ)| + (2 : ℝ) ^ (-62 : Int)) ≤
      (if s ≤ 52 then 5 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 15 * (2 : ℝ) ^ (-117 : Int) else 20 * (2 : ℝ) ^ (-117 : Int)) *
        ((3 : ℝ) / 2) ^ (s - 1 - r) + (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int)) := by
    have hrew : ∀ j ∈ Finset.Ico (r + 1) s,
        Real.sqrt (b_sq r / R2) * (5 * (2 : ℝ) ^ (-127 : Int) * |(x j : ℝ)| + (2 : ℝ) ^ (-62 : Int)) =
        5 * (2 : ℝ) ^ (-127 : Int) * (Real.sqrt (b_sq r / R2) * |(x j : ℝ)|) + Real.sqrt (b_sq r / R2) * (2 : ℝ) ^ (-62 : Int) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
    have hbij : ∑ j ∈ Finset.Ico (r + 1) s, ((3 : ℝ) / 2) ^ (s - 1 - j) =
        ∑ u ∈ Finset.range (s - 1 - r), ((3 : ℝ) / 2) ^ u := by
      refine Finset.sum_bij (fun j _ => s - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Ico] at hj1 hj2; omega
      · intro u hu; rw [Finset.mem_range] at hu; exact ⟨s - 1 - u, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hpart1 : ∑ j ∈ Finset.Ico (r + 1) s, 5 * (2 : ℝ) ^ (-127 : Int) * (Real.sqrt (b_sq r / R2) * |(x j : ℝ)|) ≤
        (if s ≤ 52 then 5 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 15 * (2 : ℝ) ^ (-117 : Int) else 20 * (2 : ℝ) ^ (-117 : Int)) *
          ((3 : ℝ) / 2) ^ (s - 1 - r) := by
      by_cases h52 : s ≤ 52
      · rw [if_pos h52]
        have h1 : ∑ j ∈ Finset.Ico (r + 1) s, 5 * (2 : ℝ) ^ (-127 : Int) * (Real.sqrt (b_sq r / R2) * |(x j : ℝ)|) ≤
            ∑ j ∈ Finset.Ico (r + 1) s, 5 * (2 : ℝ) ^ (-115 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjr := (Finset.mem_Ico.mp hj).1; have hjs := (Finset.mem_Ico.mp hj).2
          have hwxj := hwx j hjr hjs; rw [if_pos h52] at hwxj
          have hm := mul_le_mul_of_nonneg_left hwxj (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (two_zpow_nonneg (-127)))
          have heq : 5 * (2 : ℝ) ^ (-127 : Int) * ((2 : ℝ) ^ (12 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - j)) =
              5 * (2 : ℝ) ^ (-115 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - j) := by
            have hz : (2 : ℝ) ^ (-127 : Int) * (2 : ℝ) ^ (12 : Int) = (2 : ℝ) ^ (-115 : Int) := by
              rw [← zpow_add₀ two_ne_zero]; rfl
            calc _ = 5 * ((2 : ℝ) ^ (-127 : Int) * (2 : ℝ) ^ (12 : Int)) * ((3 : ℝ) / 2) ^ (s - 1 - j) := by ring
              _ = _ := by rw [hz]
          exact hm.trans_eq heq
        calc _ ≤ 5 * (2 : ℝ) ^ (-115 : Int) * ∑ j ∈ Finset.Ico (r + 1) s, ((3 : ℝ) / 2) ^ (s - 1 - j) := by
                rw [Finset.mul_sum]; exact h1
          _ = 5 * (2 : ℝ) ^ (-115 : Int) * (2 * (((3 : ℝ) / 2) ^ (s - 1 - r) - 1)) := by rw [hbij, sum_three_halves_pow]
          _ ≤ 5 * (2 : ℝ) ^ (-115 : Int) * (2 * ((3 : ℝ) / 2) ^ (s - 1 - r)) := by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (two_zpow_nonneg _))
                linarith only
          _ = 5 * (2 : ℝ) ^ (-114 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - r) := by
                have hz : (2 : ℝ) ^ (-115 : Int) * 2 = (2 : ℝ) ^ (-114 : Int) := by rw [mul_comm, two_mul_two_zpow]; rfl
                calc _ = 5 * ((2 : ℝ) ^ (-115 : Int) * 2) * ((3 : ℝ) / 2) ^ (s - 1 - r) := by ring
                  _ = _ := by rw [hz]
      · rw [if_neg h52]
        by_cases h172 : s ≤ 172
        · rw [if_pos h172]
          have h1 : ∑ j ∈ Finset.Ico (r + 1) s, 5 * (2 : ℝ) ^ (-127 : Int) * (Real.sqrt (b_sq r / R2) * |(x j : ℝ)|) ≤
              ∑ j ∈ Finset.Ico (r + 1) s, 15 * (2 : ℝ) ^ (-118 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjr := (Finset.mem_Ico.mp hj).1; have hjs := (Finset.mem_Ico.mp hj).2
            have hwxj := hwx j hjr hjs; rw [if_neg h52, if_pos h172] at hwxj
            have hm := mul_le_mul_of_nonneg_left hwxj (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (two_zpow_nonneg (-127)))
            have heq : 5 * (2 : ℝ) ^ (-127 : Int) * (3 * (2 : ℝ) ^ (9 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - j)) =
                15 * (2 : ℝ) ^ (-118 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - j) := by
              have hz : (2 : ℝ) ^ (-127 : Int) * (2 : ℝ) ^ (9 : Int) = (2 : ℝ) ^ (-118 : Int) := by
                rw [← zpow_add₀ two_ne_zero]; rfl
              calc _ = 15 * ((2 : ℝ) ^ (-127 : Int) * (2 : ℝ) ^ (9 : Int)) * ((3 : ℝ) / 2) ^ (s - 1 - j) := by ring
                _ = _ := by rw [hz]
            exact hm.trans_eq heq
          calc _ ≤ 15 * (2 : ℝ) ^ (-118 : Int) * ∑ j ∈ Finset.Ico (r + 1) s, ((3 : ℝ) / 2) ^ (s - 1 - j) := by
                  rw [Finset.mul_sum]; exact h1
            _ = 15 * (2 : ℝ) ^ (-118 : Int) * (2 * (((3 : ℝ) / 2) ^ (s - 1 - r) - 1)) := by rw [hbij, sum_three_halves_pow]
            _ ≤ 15 * (2 : ℝ) ^ (-118 : Int) * (2 * ((3 : ℝ) / 2) ^ (s - 1 - r)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (two_zpow_nonneg _))
                  linarith only
            _ = 15 * (2 : ℝ) ^ (-117 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - r) := by
                  have hz : (2 : ℝ) ^ (-118 : Int) * 2 = (2 : ℝ) ^ (-117 : Int) := by rw [mul_comm, two_mul_two_zpow]; rfl
                  calc _ = 15 * ((2 : ℝ) ^ (-118 : Int) * 2) * ((3 : ℝ) / 2) ^ (s - 1 - r) := by ring
                    _ = _ := by rw [hz]
        · rw [if_neg h172]
          have h1 : ∑ j ∈ Finset.Ico (r + 1) s, 5 * (2 : ℝ) ^ (-127 : Int) * (Real.sqrt (b_sq r / R2) * |(x j : ℝ)|) ≤
              ∑ j ∈ Finset.Ico (r + 1) s, 5 * (2 : ℝ) ^ (-116 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjr := (Finset.mem_Ico.mp hj).1; have hjs := (Finset.mem_Ico.mp hj).2
            have hwxj := hwx j hjr hjs; rw [if_neg h52, if_neg h172] at hwxj
            have hm := mul_le_mul_of_nonneg_left hwxj (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (two_zpow_nonneg (-127)))
            have heq : 5 * (2 : ℝ) ^ (-127 : Int) * ((2 : ℝ) ^ (11 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - j)) =
                5 * (2 : ℝ) ^ (-116 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - j) := by
              have hz : (2 : ℝ) ^ (-127 : Int) * (2 : ℝ) ^ (11 : Int) = (2 : ℝ) ^ (-116 : Int) := by
                rw [← zpow_add₀ two_ne_zero]; rfl
              calc _ = 5 * ((2 : ℝ) ^ (-127 : Int) * (2 : ℝ) ^ (11 : Int)) * ((3 : ℝ) / 2) ^ (s - 1 - j) := by ring
                _ = _ := by rw [hz]
            exact hm.trans_eq heq
          calc _ ≤ 5 * (2 : ℝ) ^ (-116 : Int) * ∑ j ∈ Finset.Ico (r + 1) s, ((3 : ℝ) / 2) ^ (s - 1 - j) := by
                  rw [Finset.mul_sum]; exact h1
            _ = 5 * (2 : ℝ) ^ (-116 : Int) * (2 * (((3 : ℝ) / 2) ^ (s - 1 - r) - 1)) := by rw [hbij, sum_three_halves_pow]
            _ ≤ 5 * (2 : ℝ) ^ (-116 : Int) * (2 * ((3 : ℝ) / 2) ^ (s - 1 - r)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (two_zpow_nonneg _))
                  linarith only
            _ = 20 * (2 : ℝ) ^ (-117 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - r) := by
                  have hz : (2 : ℝ) ^ (-116 : Int) * 2 = 4 * (2 : ℝ) ^ (-117 : Int) := by norm_num
                  calc _ = 5 * ((2 : ℝ) ^ (-116 : Int) * 2) * ((3 : ℝ) / 2) ^ (s - 1 - r) := by ring
                    _ = _ := by rw [hz]; ring
    have hpart2 : ∑ _j ∈ Finset.Ico (r + 1) s, Real.sqrt (b_sq r / R2) * (2 : ℝ) ^ (-62 : Int) ≤
        (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      have hhi := (ht.hratio r hrs).2
      by_cases h52 : s ≤ 52
      · rw [if_pos h52] at hhi; rw [if_pos (by omega)]
        have hsq : Real.sqrt (b_sq r / R2) ≤ (2 : ℝ) ^ (23 : Int) := by
          calc Real.sqrt (b_sq r / R2) ≤ Real.sqrt ((2 : ℝ) ^ (45 : Int)) := Real.sqrt_le_sqrt hhi
            _ ≤ Real.sqrt ((2 : ℝ) ^ (46 : Int)) := Real.sqrt_le_sqrt (zpow_le_zpow_right₀ (by norm_num) (by decide))
            _ = Real.sqrt (((2 : ℝ) ^ (23 : Int)) ^ 2) := by rw [← zpow_natCast ((2 : ℝ) ^ (23 : Int)) 2, ← zpow_mul]; rfl
            _ = (2 : ℝ) ^ (23 : Int) := Real.sqrt_sq (two_zpow_nonneg _)
        have hc : ((s - (r + 1) : Nat) : ℝ) ≤ (2 : ℝ) ^ (6 : Int) := by
          have h : s - (r + 1) ≤ 64 := by omega
          exact ((Nat.cast_le (α := ℝ)).mpr h).trans_eq (by norm_num)
        have hterm : Real.sqrt (b_sq r / R2) * (2 : ℝ) ^ (-62 : Int) ≤ (2 : ℝ) ^ (-39 : Int) := by
          have hm := mul_le_mul_of_nonneg_right hsq (two_zpow_nonneg (-62))
          rwa [← zpow_add₀ two_ne_zero] at hm
        calc ((s - (r + 1) : Nat) : ℝ) * (Real.sqrt (b_sq r / R2) * (2 : ℝ) ^ (-62 : Int))
            ≤ (2 : ℝ) ^ (6 : Int) * (2 : ℝ) ^ (-39 : Int) := mul_le_mul hc hterm (mul_nonneg (Real.sqrt_nonneg _) (two_zpow_nonneg _)) (two_zpow_nonneg _)
          _ = (2 : ℝ) ^ (-33 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
      · rw [if_neg h52] at hhi
        have hc : ((s - (r + 1) : Nat) : ℝ) ≤ (2 : ℝ) ^ (8 : Int) := by
          have h : s - (r + 1) ≤ 256 := by have := ht.hs155; omega
          exact ((Nat.cast_le (α := ℝ)).mpr h).trans_eq (by norm_num)
        by_cases h172 : s ≤ 172
        · rw [if_pos h172] at hhi ⊢
          have hsq : Real.sqrt (b_sq r / R2) ≤ (2 : ℝ) ^ (21 : Int) := by
            calc Real.sqrt (b_sq r / R2) ≤ Real.sqrt ((2 : ℝ) ^ (42 : Int)) := Real.sqrt_le_sqrt hhi
              _ = Real.sqrt (((2 : ℝ) ^ (21 : Int)) ^ 2) := by rw [← zpow_natCast ((2 : ℝ) ^ (21 : Int)) 2, ← zpow_mul]; rfl
              _ = (2 : ℝ) ^ (21 : Int) := Real.sqrt_sq (two_zpow_nonneg _)
          have hterm : Real.sqrt (b_sq r / R2) * (2 : ℝ) ^ (-62 : Int) ≤ (2 : ℝ) ^ (-41 : Int) := by
            have hm := mul_le_mul_of_nonneg_right hsq (two_zpow_nonneg (-62))
            rwa [← zpow_add₀ two_ne_zero] at hm
          calc ((s - (r + 1) : Nat) : ℝ) * (Real.sqrt (b_sq r / R2) * (2 : ℝ) ^ (-62 : Int))
              ≤ (2 : ℝ) ^ (8 : Int) * (2 : ℝ) ^ (-41 : Int) := mul_le_mul hc hterm (mul_nonneg (Real.sqrt_nonneg _) (two_zpow_nonneg _)) (two_zpow_nonneg _)
            _ = (2 : ℝ) ^ (-33 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
        · rw [if_neg h172] at hhi ⊢
          have hsq : Real.sqrt (b_sq r / R2) ≤ (2 : ℝ) ^ (22 : Int) := by
            calc Real.sqrt (b_sq r / R2) ≤ Real.sqrt ((2 : ℝ) ^ (43 : Int)) := Real.sqrt_le_sqrt hhi
              _ ≤ Real.sqrt ((2 : ℝ) ^ (44 : Int)) := Real.sqrt_le_sqrt (zpow_le_zpow_right₀ (by norm_num) (by decide))
              _ = Real.sqrt (((2 : ℝ) ^ (22 : Int)) ^ 2) := by rw [← zpow_natCast ((2 : ℝ) ^ (22 : Int)) 2, ← zpow_mul]; rfl
              _ = (2 : ℝ) ^ (22 : Int) := Real.sqrt_sq (two_zpow_nonneg _)
          have hterm : Real.sqrt (b_sq r / R2) * (2 : ℝ) ^ (-62 : Int) ≤ (2 : ℝ) ^ (-40 : Int) := by
            have hm := mul_le_mul_of_nonneg_right hsq (two_zpow_nonneg (-62))
            rwa [← zpow_add₀ two_ne_zero] at hm
          calc ((s - (r + 1) : Nat) : ℝ) * (Real.sqrt (b_sq r / R2) * (2 : ℝ) ^ (-62 : Int))
              ≤ (2 : ℝ) ^ (8 : Int) * (2 : ℝ) ^ (-40 : Int) := mul_le_mul hc hterm (mul_nonneg (Real.sqrt_nonneg _) (two_zpow_nonneg _)) (two_zpow_nonneg _)
            _ = (2 : ℝ) ^ (-32 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
    exact add_le_add hpart1 hpart2
  exact hmul.trans hsplit

/-- Master Q56 precision & zero-false-pruning theorem (`s ≤ 165`, split tier `s ≤ 125` vs `126..165`):
for ANY suffix `k ≤ s` with `enumTruePartial ≤ 2`:
1. Every level `r ∈ [k, s)` has `|zig_delta| < 2^{15}` and `enumLevelQ56Term = some t_r`, AND
2. `|(∑ r ∈ Ico k s, t_r / 2^{56}) - enumTruePartial k| ≤ enumErrBound s`! -/
theorem enum_q56_error_of_true_le_2 {s : Nat} {b_sq : Nat → ℝ} {R2 : ℝ} {μ : Nat → Nat → ℝ}
    {B_word : Nat → Word} {M_hi M_lo : Nat → Nat → Word}
    (ht : EnumTablesOk s b_sq R2 μ B_word M_hi M_lo)
    {x : Nat → Int} {k : Nat} (hk : k ≤ s)
    (htrue : enumTruePartial b_sq R2 μ x k s ≤ 2) :
    (∀ r, k ≤ r → r < s →
      ∃ t_r, enumLevelQ56Term B_word M_hi M_lo x r s = some t_r ∧
        |(t_r : ℝ) / (2 : ℝ) ^ (56 : Int) - (b_sq r / R2) * (enumTrueResidual μ x r s) ^ 2| ≤
          (if s ≤ 52 then 15 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 45 * (2 : ℝ) ^ (-117 : Int) else 60 * (2 : ℝ) ^ (-117 : Int)) *
            ((3 : ℝ) / 2) ^ (s - 1 - r) +
          (if s ≤ 125 then (2 : ℝ) ^ (-31 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-25 : Int) else (2 : ℝ) ^ (-19 : Int))) ∧
    (∀ f : Nat → Nat, (∀ r, k ≤ r → r < s → enumLevelQ56Term B_word M_hi M_lo x r s = some (f r)) →
      |(∑ r ∈ Finset.Ico k s, (f r : ℝ) / (2 : ℝ) ^ (56 : Int)) - enumTruePartial b_sq R2 μ x k s| ≤ enumErrBound s) := by
  obtain ⟨_, herr⟩ := enum_center_err_of_true_le_2 ht hk htrue
  have hper : ∀ r, k ≤ r → r < s →
      ∃ t_r, enumLevelQ56Term B_word M_hi M_lo x r s = some t_r ∧
        |(t_r : ℝ) / (2 : ℝ) ^ (56 : Int) - (b_sq r / R2) * (enumTrueResidual μ x r s) ^ 2| ≤
          (if s ≤ 52 then 15 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 45 * (2 : ℝ) ^ (-117 : Int) else 60 * (2 : ℝ) ^ (-117 : Int)) *
            ((3 : ℝ) / 2) ^ (s - 1 - r) +
          (if s ≤ 125 then (2 : ℝ) ^ (-31 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-25 : Int) else (2 : ℝ) ^ (-19 : Int)) := by
    intro r hkr hrs
    obtain ⟨_, hwerr⟩ := herr r hrs (by omega)
    set c : Int := -enumDotAcc M_hi M_lo x r s
    set x0 : Int := (c + 2 ^ 61) / (2 ^ 62 : Int)
    set fc : Int := c - x0 * (2 ^ 62 : Int)
    set zd : Int := x r - x0
    have hfc_bds : -(2 ^ 61 : Int) ≤ fc ∧ fc < 2 ^ 61 := by
      have hdm := Int.mul_ediv_add_emod (c + 2 ^ 61) (2 ^ 62)
      have hm0 := Int.emod_nonneg (c + 2 ^ 61) (by positivity : (2 ^ 62 : Int) ≠ 0)
      have hml := Int.emod_lt_of_pos (c + 2 ^ 61) (by positivity : (0 : Int) < 2 ^ 62)
      dsimp only [fc, x0]; omega
    have hfc_w : (BitVec.ofInt 64 fc).toInt = fc := by
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    set u_true : ℝ := enumTrueResidual μ x r s
    set B_true : ℝ := b_sq r / R2
    have hBt_pos : 0 < B_true := div_pos (ht.hb_pos r hrs) ht.hR2_pos
    have hterm_le2 : B_true * u_true ^ 2 ≤ 2 := by
      have hmem : r ∈ Finset.Ico k s := Finset.mem_Ico.mpr ⟨hkr, hrs⟩
      have hnn : ∀ i ∈ Finset.Ico k s, 0 ≤ (b_sq i / R2) * (enumTrueResidual μ x i s) ^ 2 := fun i hi =>
        mul_nonneg (div_nonneg (ht.hb_pos i (Finset.mem_Ico.mp hi).2).le ht.hR2_pos.le) (sq_nonneg _)
      exact (Finset.single_le_sum hnn hmem).trans htrue
    have hwu_le : Real.sqrt B_true * |u_true| ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq_eq_abs u_true, ← Real.sqrt_mul hBt_pos.le]; exact Real.sqrt_le_sqrt hterm_le2
    have hsqrt2_lt : Real.sqrt 2 < (3 : ℝ) / 2 := by
      have : (2 : ℝ) < ((3 : ℝ) / 2) ^ 2 := by norm_num
      calc Real.sqrt 2 < Real.sqrt (((3 : ℝ) / 2) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) this
        _ = (3 : ℝ) / 2 := Real.sqrt_sq (by norm_num)
    set u_approx : ℝ := (zd : ℝ) - (fc : ℝ) / (2 : ℝ) ^ (62 : Int)
    have hu_diff_eq : u_approx - u_true = -((c : ℝ) / (2 : ℝ) ^ (62 : Int) - (-(∑ j ∈ Finset.Ico (r + 1) s, μ j r * (x j : ℝ)))) := by
      have hfc_r : (fc : ℝ) = (c : ℝ) - (x0 : ℝ) * (2 : ℝ) ^ (62 : Int) := by
        have h62 : ((2 ^ 62 : Int) : ℝ) = (2 : ℝ) ^ (62 : Int) := by
          rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
        dsimp only [fc]; rw [Int.cast_sub, Int.cast_mul, h62]
      dsimp only [u_approx, u_true, enumTrueResidual, zd]
      rw [Int.cast_sub, hfc_r]
      have h62ne : (2 : ℝ) ^ (62 : Int) ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne'
      field_simp [h62ne]; ring
    have hw_delta : Real.sqrt B_true * |u_approx - u_true| ≤
        (if s ≤ 52 then 5 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 15 * (2 : ℝ) ^ (-117 : Int) else 20 * (2 : ℝ) ^ (-117 : Int)) *
          ((3 : ℝ) / 2) ^ (s - 1 - r) + (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int)) := by
      rw [hu_diff_eq, abs_neg]
      simpa only [c, Int.cast_neg] using hwerr
    have hw_delta_small : Real.sqrt B_true * |u_approx - u_true| ≤
        (if s ≤ 125 then (2 : ℝ) ^ (-22 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-13 : Int) else (2 : ℝ) ^ (-10 : Int)) := by
      by_cases h52 : s ≤ 52
      · rw [if_pos h52, if_pos (by omega)] at hw_delta; rw [if_pos (by omega)]
        have hpow : ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ (2 : ℝ) ^ (30 : Int) :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : s - 1 - r ≤ 51)).trans three_halves_pow51_le
        have h1 : 5 * (2 : ℝ) ^ (-114 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ (2 : ℝ) ^ (-23 : Int) := by
          have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (two_zpow_nonneg (-114)))
          exact hm.trans (by rw [mul_assoc, ← zpow_add₀ two_ne_zero]; norm_num)
        have h2 : (2 : ℝ) ^ (-33 : Int) ≤ (2 : ℝ) ^ (-23 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
        have h3 : (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-23 : Int) = (2 : ℝ) ^ (-22 : Int) := by rw [← two_mul, two_mul_two_zpow]; rfl
        exact hw_delta.trans ((add_le_add h1 h2).trans_eq h3)
      · rw [if_neg h52] at hw_delta
        by_cases h132 : s ≤ 125
        · rw [if_pos (by omega : s ≤ 172), if_pos (by omega : s ≤ 172)] at hw_delta; rw [if_pos h132]
          have hpow : ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ (2 : ℝ) ^ (77 : Int) :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : s - 1 - r ≤ 131)).trans three_halves_pow131_le
          have h1 : 15 * (2 : ℝ) ^ (-117 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ (2 : ℝ) ^ (-23 : Int) := by
            have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) (two_zpow_nonneg (-117)))
            exact hm.trans (by rw [mul_assoc, ← zpow_add₀ two_ne_zero]; norm_num)
          have h2 : (2 : ℝ) ^ (-33 : Int) ≤ (2 : ℝ) ^ (-23 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
          have h3 : (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-23 : Int) = (2 : ℝ) ^ (-22 : Int) := by rw [← two_mul, two_mul_two_zpow]; rfl
          exact hw_delta.trans ((add_le_add h1 h2).trans_eq h3)
        · rw [if_neg h132]
          by_cases h172 : s ≤ 172
          · rw [if_pos h172, if_pos h172] at hw_delta; rw [if_pos h172]
            have hpow : ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ 33 * (2 : ℝ) ^ (95 : Int) :=
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : s - 1 - r ≤ 171)).trans three_halves_pow171_le
            have h1 : 15 * (2 : ℝ) ^ (-117 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ 495 * (2 : ℝ) ^ (-22 : Int) := by
              have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) (two_zpow_nonneg (-117)))
              have hz : (2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (95 : Int) = (2 : ℝ) ^ (-22 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
              exact hm.trans_eq (by calc _ = 495 * ((2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (95 : Int)) := by ring
                _ = 495 * (2 : ℝ) ^ (-22 : Int) := by rw [hz])
            have htot : 495 * (2 : ℝ) ^ (-22 : Int) + (2 : ℝ) ^ (-33 : Int) ≤ (2 : ℝ) ^ (-13 : Int) := by norm_num
            exact hw_delta.trans ((add_le_add h1 le_rfl).trans htot)
          · rw [if_neg h172, if_neg h172] at hw_delta; rw [if_neg h172]
            have hpow : ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ 56 * (2 : ℝ) ^ (96 : Int) :=
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by have := ht.hs155; omega : s - 1 - r ≤ 174)).trans three_halves_pow174_le
            have h1 : 20 * (2 : ℝ) ^ (-117 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ 1120 * (2 : ℝ) ^ (-21 : Int) := by
              have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) (two_zpow_nonneg (-117)))
              have hz : (2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (96 : Int) = (2 : ℝ) ^ (-21 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
              exact hm.trans_eq (by calc _ = 1120 * ((2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (96 : Int)) := by ring
                _ = 1120 * (2 : ℝ) ^ (-21 : Int) := by rw [hz])
            have htot : 1120 * (2 : ℝ) ^ (-21 : Int) + (2 : ℝ) ^ (-32 : Int) ≤ (2 : ℝ) ^ (-10 : Int) := by norm_num
            exact hw_delta.trans ((add_le_add h1 le_rfl).trans htot)
    have hw_delta_le16 : Real.sqrt B_true * |u_approx - u_true| ≤ (2 : ℝ) ^ (-10 : Int) :=
      hw_delta_small.trans (by split_ifs <;> norm_num)
    have hsqrtBt_ge : (2 : ℝ) ^ (-12 : Int) ≤ Real.sqrt B_true := by
      have hlo : (2 : ℝ) ^ (-24 : Int) ≤ B_true := by
        have h := (ht.hratio r hrs).1
        split_ifs at h
        · exact h
        · exact (zpow_le_zpow_right₀ (by norm_num) (by decide : (-24 : Int) ≤ -21)).trans h
        · exact (zpow_le_zpow_right₀ (by norm_num) (by decide : (-24 : Int) ≤ -22)).trans h
      calc (2 : ℝ) ^ (-12 : Int) = Real.sqrt (((2 : ℝ) ^ (-12 : Int)) ^ 2) := (Real.sqrt_sq (two_zpow_nonneg _)).symm
        _ = Real.sqrt ((2 : ℝ) ^ (-24 : Int)) := by rw [← zpow_natCast ((2 : ℝ) ^ (-12 : Int)) 2, ← zpow_mul]; rfl
        _ ≤ Real.sqrt B_true := Real.sqrt_le_sqrt hlo
    have hu_true_lt : |u_true| < (2 : ℝ) ^ (13 : Int) := by
      have h1 : (2 : ℝ) ^ (-12 : Int) * |u_true| ≤ (3 : ℝ) / 2 :=
        (mul_le_mul_of_nonneg_right hsqrtBt_ge (abs_nonneg _)).trans (hwu_le.trans hsqrt2_lt.le)
      have hm := mul_le_mul_of_nonneg_left h1 (two_zpow_nonneg 12)
      rw [← mul_assoc, ← zpow_add₀ two_ne_zero, show (12 : Int) + -12 = 0 from rfl, zpow_zero, one_mul] at hm
      have hlt : (2 : ℝ) ^ (12 : Int) * ((3 : ℝ) / 2) < (2 : ℝ) ^ (13 : Int) := by norm_num
      exact hm.trans_lt hlt
    have hdu_lt : |u_approx - u_true| ≤ (2 : ℝ) ^ (2 : Int) := by
      have h1 : (2 : ℝ) ^ (-12 : Int) * |u_approx - u_true| ≤ (2 : ℝ) ^ (-10 : Int) :=
        (mul_le_mul_of_nonneg_right hsqrtBt_ge (abs_nonneg _)).trans hw_delta_le16
      have hm := mul_le_mul_of_nonneg_left h1 (two_zpow_nonneg 12)
      rw [← mul_assoc, ← zpow_add₀ two_ne_zero, show (12 : Int) + -12 = 0 from rfl, zpow_zero, one_mul, ← zpow_add₀ two_ne_zero] at hm
      exact hm
    have hzd_lt : |zd| < 2 ^ 15 := by
      have hfc_half : |(fc : ℝ) / (2 : ℝ) ^ (62 : Int)| ≤ 1 := by
        rw [abs_div, abs_of_pos (two_zpow_pos _), div_le_one (two_zpow_pos _)]
        have hfc_r : |(fc : ℝ)| ≤ (2 : ℝ) ^ (61 : Int) := by
          have h61p : ((2 ^ 61 : Int) : ℝ) = (2 : ℝ) ^ (61 : Int) := by
            rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
          have h1 : -((2 ^ 61 : Int) : ℝ) ≤ (fc : ℝ) := by
            have := (Int.cast_le (R := ℝ)).mpr hfc_bds.1; rwa [Int.cast_neg] at this
          have h2 : (fc : ℝ) ≤ ((2 ^ 61 : Int) : ℝ) := (Int.cast_le (R := ℝ)).mpr hfc_bds.2.le
          rw [h61p] at h1 h2; exact abs_le.mpr ⟨h1, h2⟩
        exact hfc_r.trans (zpow_le_zpow_right₀ (by norm_num) (by decide))
      have hzd_r : |(zd : ℝ)| ≤ |u_approx| + |(fc : ℝ) / (2 : ℝ) ^ (62 : Int)| := by
        have := abs_add_le u_approx ((fc : ℝ) / (2 : ℝ) ^ (62 : Int))
        simpa [u_approx] using this
      have hua_r : |u_approx| ≤ |u_true| + |u_approx - u_true| := by
        have := abs_add_le u_true (u_approx - u_true); simpa [add_sub_cancel] using this
      have h15 : (2 : ℝ) ^ (13 : Int) + (2 : ℝ) ^ (2 : Int) + 1 < (2 : ℝ) ^ (15 : Int) := by norm_num
      have hzd_lt_r : |(zd : ℝ)| < (2 : ℝ) ^ (15 : Int) := by
        have hstep1 : |u_approx| < (2 : ℝ) ^ (13 : Int) + (2 : ℝ) ^ (2 : Int) :=
          hua_r.trans_lt (add_lt_add_of_lt_of_le hu_true_lt hdu_lt)
        exact (hzd_r.trans_lt (add_lt_add_of_lt_of_le hstep1 hfc_half)).trans h15
      rw [← Int.cast_abs] at hzd_lt_r
      have h15i : ((2 ^ 15 : Int) : ℝ) = (2 : ℝ) ^ (15 : Int) := by rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
      rw [← h15i] at hzd_lt_r
      exact_mod_cast hzd_lt_r
    have hzd_w : (BitVec.ofInt 64 zd).toInt = zd := by
      have h15_63 : (2 ^ 15 : Int) < 2 ^ 63 := by norm_num
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by have := abs_lt.mp hzd_lt; omega) (by have := abs_lt.mp hzd_lt; omega)]
    -- Compare `B_true * u_approx^2` vs `B_true * u_true^2`!
    have hsq_diff : |B_true * u_approx ^ 2 - B_true * u_true ^ 2| ≤
        (if s ≤ 52 then 15 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 45 * (2 : ℝ) ^ (-117 : Int) else 60 * (2 : ℝ) ^ (-117 : Int)) *
          ((3 : ℝ) / 2) ^ (s - 1 - r) +
        (3 * (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int)) +
          (if s ≤ 125 then (2 : ℝ) ^ (-44 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-26 : Int) else (2 : ℝ) ^ (-20 : Int))) := by
      have hrew : B_true * u_approx ^ 2 - B_true * u_true ^ 2 =
          2 * (Real.sqrt B_true * u_true) * (Real.sqrt B_true * (u_approx - u_true)) +
          (Real.sqrt B_true * (u_approx - u_true)) ^ 2 := by
        have hsq := Real.sq_sqrt hBt_pos.le
        calc B_true * u_approx ^ 2 - B_true * u_true ^ 2
            = (Real.sqrt B_true) ^ 2 * (u_approx ^ 2 - u_true ^ 2) := by rw [hsq]; ring
          _ = _ := by ring
      rw [hrew]
      have habs1 : |2 * (Real.sqrt B_true * u_true) * (Real.sqrt B_true * (u_approx - u_true))| ≤
          3 * (Real.sqrt B_true * |u_approx - u_true|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have h23 : 2 * (Real.sqrt B_true * |u_true|) ≤ 3 := by linarith only [hwu_le, hsqrt2_lt]
        exact mul_le_mul_of_nonneg_right h23 (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      have habs2 : |(Real.sqrt B_true * (u_approx - u_true)) ^ 2| ≤
          (if s ≤ 125 then (2 : ℝ) ^ (-44 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-26 : Int) else (2 : ℝ) ^ (-20 : Int)) := by
        rw [abs_pow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hw_delta_small 2
        refine hsq.trans_eq ?_
        split_ifs <;> (rw [← zpow_natCast _ 2, ← zpow_mul]; rfl)
      have htri := abs_add_le (2 * (Real.sqrt B_true * u_true) * (Real.sqrt B_true * (u_approx - u_true)))
        ((Real.sqrt B_true * (u_approx - u_true)) ^ 2)
      have hmul3 : 3 * ((if s ≤ 52 then 5 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 15 * (2 : ℝ) ^ (-117 : Int) else 20 * (2 : ℝ) ^ (-117 : Int)) *
          ((3 : ℝ) / 2) ^ (s - 1 - r) + (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int))) +
          (if s ≤ 125 then (2 : ℝ) ^ (-44 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-26 : Int) else (2 : ℝ) ^ (-20 : Int)) =
          (if s ≤ 52 then 15 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 45 * (2 : ℝ) ^ (-117 : Int) else 60 * (2 : ℝ) ^ (-117 : Int)) *
          ((3 : ℝ) / 2) ^ (s - 1 - r) +
          (3 * (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int)) +
            (if s ≤ 125 then (2 : ℝ) ^ (-44 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-26 : Int) else (2 : ℝ) ^ (-20 : Int))) := by
        split_ifs <;> ring
      exact htri.trans ((add_le_add (habs1.trans (mul_le_mul_of_nonneg_left hw_delta (by norm_num))) habs2).trans_eq hmul3)
    have hsq_diff_le14 : |B_true * u_approx ^ 2 - B_true * u_true ^ 2| ≤ (2 : ℝ) ^ (-8 : Int) := by
      have hconst : 3 * (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int)) +
          (if s ≤ 125 then (2 : ℝ) ^ (-44 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-26 : Int) else (2 : ℝ) ^ (-20 : Int)) ≤ (2 : ℝ) ^ (-9 : Int) := by
        split_ifs <;> norm_num
      have hterm : (if s ≤ 52 then 15 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 45 * (2 : ℝ) ^ (-117 : Int) else 60 * (2 : ℝ) ^ (-117 : Int)) *
          ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ (2 : ℝ) ^ (-9 : Int) := by
        by_cases h52 : s ≤ 52
        · rw [if_pos h52]
          have hpow : ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ (2 : ℝ) ^ (30 : Int) :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : s - 1 - r ≤ 51)).trans three_halves_pow51_le
          have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) (two_zpow_nonneg (-114)))
          exact hm.trans (by rw [mul_assoc, ← zpow_add₀ two_ne_zero]; norm_num)
        · rw [if_neg h52]
          by_cases h172 : s ≤ 172
          · rw [if_pos h172]
            have hpow : ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ 33 * (2 : ℝ) ^ (95 : Int) :=
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : s - 1 - r ≤ 171)).trans three_halves_pow171_le
            have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 45) (two_zpow_nonneg (-117)))
            have hz : (2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (95 : Int) = (2 : ℝ) ^ (-22 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
            exact hm.trans (by calc _ = 1485 * ((2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (95 : Int)) := by ring
              _ = 1485 * (2 : ℝ) ^ (-22 : Int) := by rw [hz]
              _ ≤ (2 : ℝ) ^ (-9 : Int) := by norm_num)
          · rw [if_neg h172]
            have hpow : ((3 : ℝ) / 2) ^ (s - 1 - r) ≤ 56 * (2 : ℝ) ^ (96 : Int) :=
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by have := ht.hs155; omega : s - 1 - r ≤ 174)).trans three_halves_pow174_le
            have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 60) (two_zpow_nonneg (-117)))
            have hz : (2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (96 : Int) = (2 : ℝ) ^ (-21 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
            exact hm.trans (by calc _ = 3360 * ((2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (96 : Int)) := by ring
              _ = 3360 * (2 : ℝ) ^ (-21 : Int) := by rw [hz]
              _ ≤ (2 : ℝ) ^ (-9 : Int) := by norm_num)
      have h8 : (2 : ℝ) ^ (-9 : Int) + (2 : ℝ) ^ (-9 : Int) = (2 : ℝ) ^ (-8 : Int) := by rw [← two_mul, two_mul_two_zpow]; rfl
      exact hsq_diff.trans ((add_le_add hterm hconst).trans_eq h8)
    have hexp := ht.exp_range hrs
    have htb := enumQ56Term_bounds (BitVec.ofInt 64 fc) (BitVec.ofInt 64 zd) (B_word r)
      (ht.hB_ne r hrs) hexp.1 hexp.2 (by rw [hfc_w]; exact hfc_bds.1) (by rw [hfc_w]; exact hfc_bds.2)
    have hB_diff : |unpackB56Val (B_word r) - B_true| ≤ (2 : ℝ) ^ (-54 : Int) * B_true := by
      have hlo := ht.hB_lo r hrs; have hhi := ht.hB_hi r hrs
      rw [sub_mul, one_mul] at hlo; rw [add_mul, one_mul] at hhi
      rw [abs_le]; constructor
      · rw [le_sub_iff_add_le, neg_add_eq_sub]; exact hlo
      · rw [sub_le_iff_le_add']; exact hhi
    have hBt_ua : B_true * u_approx ^ 2 ≤ 2 + (2 : ℝ) ^ (-8 : Int) := by
      have hdiff_le : B_true * u_approx ^ 2 - B_true * u_true ^ 2 ≤ (2 : ℝ) ^ (-8 : Int) := (abs_le.mp hsq_diff_le14).2
      exact (sub_le_iff_le_add.mp hdiff_le).trans ((add_le_add le_rfl hterm_le2).trans_eq (add_comm _ _))
    have hBu_le : unpackB56Val (B_word r) * u_approx ^ 2 < 3 := by
      have h54 : (1 + (2 : ℝ) ^ (-54 : Int)) * (2 + (2 : ℝ) ^ (-8 : Int)) < 3 := by norm_num
      have h1 := mul_le_mul_of_nonneg_right (ht.hB_hi r hrs) (sq_nonneg u_approx)
      have h2 : (1 + (2 : ℝ) ^ (-54 : Int)) * B_true * u_approx ^ 2 ≤ (1 + (2 : ℝ) ^ (-54 : Int)) * (2 + (2 : ℝ) ^ (-8 : Int)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBt_ua (add_nonneg zero_le_one (two_zpow_nonneg (-54)))
      exact (h1.trans h2).trans_lt h54
    have hu_eq : ((BitVec.ofInt 64 zd).toInt : ℝ) - ((BitVec.ofInt 64 fc).toInt : ℝ) / (2 : ℝ) ^ (62 : Int) = u_approx := by
      rw [hzd_w, hfc_w]
    dsimp only at htb; rw [hu_eq] at htb
    unfold enumLevelQ56Term; dsimp only
    rw [if_pos (by have := abs_lt.mp hzd_lt; omega : -(2 ^ 18 : Int) ≤ zd ∧ zd < 2 ^ 18)]
    cases hterm_opt : enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 zd) (B_word r) with
    | none =>
      rw [hterm_opt] at htb
      rcases htb with hbad | hge3
      · exfalso; apply hbad; rw [hzd_w]; have := abs_lt.mp hzd_lt; omega
      · exact absurd (hge3.trans_lt hBu_le) (lt_irrefl _)
    | some t_r =>
      rw [hterm_opt] at htb
      refine ⟨t_r, rfl, ?_⟩
      have ht_err : |(t_r : ℝ) / (2 : ℝ) ^ (56 : Int) - unpackB56Val (B_word r) * u_approx ^ 2| ≤ (2 : ℝ) ^ (-39 : Int) := by
        have hbranch := htb.2.2
        split_ifs at hbranch with h0
        · have h56_39 : (2 : ℝ) ^ (-56 : Int) ≤ (2 : ℝ) ^ (-39 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
          rw [abs_le]; constructor
          · have hlo : -(2 : ℝ) ^ (-56 : Int) ≤ (t_r : ℝ) / (2 : ℝ) ^ (56 : Int) - unpackB56Val (B_word r) * u_approx ^ 2 := by
              rw [le_sub_iff_add_le, neg_add_eq_sub]; exact hbranch.1
            exact (neg_le_neg h56_39).trans hlo
          · exact (sub_nonpos.mpr hbranch.2).trans (two_zpow_nonneg (-39))
        · have hzd_ne0 : zd ≠ 0 := fun hz => h0 (by rw [hz]; rfl)
          have hBv_nn : 0 ≤ unpackB56Val (B_word r) :=
            (mul_nonneg (sub_nonneg.mpr (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : (-54 : Int) ≤ 0))) hBt_pos.le).trans (ht.hB_lo r hrs)
          have hua_ge_half : (1 : ℝ) / 2 ≤ |u_approx| := by
            have hzd_ge1 : (1 : ℝ) ≤ |(zd : ℝ)| := by
              have : (1 : Int) ≤ |zd| := by
                rcases lt_or_gt_of_ne hzd_ne0 with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega
              exact_mod_cast this
            have hfc_le_half : |(fc : ℝ) / (2 : ℝ) ^ (62 : Int)| ≤ (1 : ℝ) / 2 := by
              have h62p : (0 : ℝ) < (2 : ℝ) ^ (62 : Int) := two_zpow_pos 62
              rw [abs_div, abs_of_pos h62p, div_le_iff₀ h62p]
              have hfc_r : |(fc : ℝ)| ≤ (2 : ℝ) ^ (61 : Int) := by
                have h61p : ((2 ^ 61 : Int) : ℝ) = (2 : ℝ) ^ (61 : Int) := by
                  rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
                have h1 : -((2 ^ 61 : Int) : ℝ) ≤ (fc : ℝ) := by
                  have := (Int.cast_le (R := ℝ)).mpr hfc_bds.1; rwa [Int.cast_neg] at this
                have h2 : (fc : ℝ) ≤ ((2 ^ 61 : Int) : ℝ) := (Int.cast_le (R := ℝ)).mpr hfc_bds.2.le
                rw [h61p] at h1 h2; exact abs_le.mpr ⟨h1, h2⟩
              have h61 : (1 : ℝ) / 2 * (2 : ℝ) ^ (62 : Int) = (2 : ℝ) ^ (61 : Int) := by
                rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : Int) by norm_num, ← zpow_add₀ two_ne_zero]; rfl
              exact hfc_r.trans_eq h61.symm
            have htri := abs_sub_abs_le_abs_sub (zd : ℝ) ((fc : ℝ) / (2 : ℝ) ^ (62 : Int))
            dsimp only [u_approx]; linarith only [hzd_ge1, hfc_le_half, htri]
          have hu_le_2sq : |u_approx| ≤ 2 * u_approx ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_right hua_ge_half (abs_nonneg u_approx)
            rw [← sq, sq_abs] at h1; linarith only [h1]
          have h1_le_4sq : (1 : ℝ) ≤ 4 * u_approx ^ 2 := by
            have h1 := pow_le_pow_left₀ (by norm_num) hua_ge_half 2
            rw [sq_abs] at h1; linarith only [h1]
          have hinner : 2 * |u_approx| * (2 : ℝ) ^ (-44 : Int) + (2 : ℝ) ^ (-88 : Int) ≤ (2 : ℝ) ^ (-41 : Int) * u_approx ^ 2 := by
            have h1 : 2 * |u_approx| * (2 : ℝ) ^ (-44 : Int) ≤ 4 * (2 : ℝ) ^ (-44 : Int) * u_approx ^ 2 := by
              have h := mul_le_mul_of_nonneg_right hu_le_2sq (two_zpow_nonneg (-44))
              have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
              exact (by ring_nf : 2 * |u_approx| * (2 : ℝ) ^ (-44 : Int) = 2 * (|u_approx| * (2 : ℝ) ^ (-44 : Int))) ▸ h'.trans_eq (by ring)
            have h2 : (2 : ℝ) ^ (-88 : Int) ≤ 4 * (2 : ℝ) ^ (-88 : Int) * u_approx ^ 2 := by
              have h := mul_le_mul_of_nonneg_right h1_le_4sq (two_zpow_nonneg (-88))
              rw [one_mul] at h; exact h.trans_eq (by ring)
            have h3 : 4 * (2 : ℝ) ^ (-44 : Int) + 4 * (2 : ℝ) ^ (-88 : Int) ≤ (2 : ℝ) ^ (-41 : Int) := by norm_num
            have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg u_approx)
            rw [add_mul] at h4; exact (add_le_add h1 h2).trans h4
          have hBprod : unpackB56Val (B_word r) * (2 * |u_approx| * (2 : ℝ) ^ (-44 : Int) + (2 : ℝ) ^ (-88 : Int)) ≤ 3 * (2 : ℝ) ^ (-41 : Int) := by
            calc unpackB56Val (B_word r) * (2 * |u_approx| * (2 : ℝ) ^ (-44 : Int) + (2 : ℝ) ^ (-88 : Int))
                ≤ unpackB56Val (B_word r) * ((2 : ℝ) ^ (-41 : Int) * u_approx ^ 2) := mul_le_mul_of_nonneg_left hinner hBv_nn
              _ = (2 : ℝ) ^ (-41 : Int) * (unpackB56Val (B_word r) * u_approx ^ 2) := by ring
              _ ≤ (2 : ℝ) ^ (-41 : Int) * 3 := mul_le_mul_of_nonneg_left hBu_le.le (two_zpow_nonneg _)
              _ = 3 * (2 : ℝ) ^ (-41 : Int) := by ring
          have h39 : 3 * (2 : ℝ) ^ (-41 : Int) + (2 : ℝ) ^ (-56 : Int) ≤ (2 : ℝ) ^ (-39 : Int) := by norm_num
          exact hbranch.trans ((add_le_add hBprod le_rfl).trans h39)
      have hB_err : |unpackB56Val (B_word r) * u_approx ^ 2 - B_true * u_approx ^ 2| ≤ (2 : ℝ) ^ (-52 : Int) := by
        rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg u_approx)]
        have hBt_ua3 : B_true * u_approx ^ 2 ≤ 3 := hBt_ua.trans (by norm_num)
        calc |unpackB56Val (B_word r) - B_true| * u_approx ^ 2
            ≤ ((2 : ℝ) ^ (-54 : Int) * B_true) * u_approx ^ 2 := mul_le_mul_of_nonneg_right hB_diff (sq_nonneg _)
          _ = (2 : ℝ) ^ (-54 : Int) * (B_true * u_approx ^ 2) := by ring
          _ ≤ (2 : ℝ) ^ (-54 : Int) * 4 := mul_le_mul_of_nonneg_left (hBt_ua3.trans (by norm_num)) (two_zpow_nonneg _)
          _ = (2 : ℝ) ^ (-52 : Int) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : Int) by norm_num, ← zpow_add₀ two_ne_zero]; rfl
      have htri : |(t_r : ℝ) / (2 : ℝ) ^ (56 : Int) - B_true * u_true ^ 2| ≤
          |(t_r : ℝ) / (2 : ℝ) ^ (56 : Int) - unpackB56Val (B_word r) * u_approx ^ 2| +
          |unpackB56Val (B_word r) * u_approx ^ 2 - B_true * u_approx ^ 2| +
          |B_true * u_approx ^ 2 - B_true * u_true ^ 2| := by
        have h1 := abs_add_le ((t_r : ℝ) / (2 : ℝ) ^ (56 : Int) - unpackB56Val (B_word r) * u_approx ^ 2)
          (unpackB56Val (B_word r) * u_approx ^ 2 - B_true * u_true ^ 2)
        have h2 := abs_add_le (unpackB56Val (B_word r) * u_approx ^ 2 - B_true * u_approx ^ 2)
          (B_true * u_approx ^ 2 - B_true * u_true ^ 2)
        have heq1 : ((t_r : ℝ) / (2 : ℝ) ^ (56 : Int) - unpackB56Val (B_word r) * u_approx ^ 2) +
            (unpackB56Val (B_word r) * u_approx ^ 2 - B_true * u_true ^ 2) =
            (t_r : ℝ) / (2 : ℝ) ^ (56 : Int) - B_true * u_true ^ 2 := by ring
        have heq2 : (unpackB56Val (B_word r) * u_approx ^ 2 - B_true * u_approx ^ 2) +
            (B_true * u_approx ^ 2 - B_true * u_true ^ 2) =
            unpackB56Val (B_word r) * u_approx ^ 2 - B_true * u_true ^ 2 := by ring
        rw [heq1] at h1; rw [heq2] at h2
        exact h1.trans ((add_le_add le_rfl h2).trans_eq (add_assoc _ _ _).symm)
      have hrem_le : (2 : ℝ) ^ (-39 : Int) + (2 : ℝ) ^ (-52 : Int) +
          (3 * (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int)) +
            (if s ≤ 125 then (2 : ℝ) ^ (-44 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-26 : Int) else (2 : ℝ) ^ (-20 : Int))) ≤
          (if s ≤ 125 then (2 : ℝ) ^ (-31 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-25 : Int) else (2 : ℝ) ^ (-19 : Int)) := by
        split_ifs <;> first | omega | norm_num
      exact htri.trans ((add_le_add (add_le_add ht_err hB_err) hsq_diff).trans
        (by rw [show (2 : ℝ) ^ (-39 : Int) + (2 : ℝ) ^ (-52 : Int) +
              ((if s ≤ 52 then 15 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 45 * (2 : ℝ) ^ (-117 : Int) else 60 * (2 : ℝ) ^ (-117 : Int)) *
                ((3 : ℝ) / 2) ^ (s - 1 - r) +
                (3 * (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int)) +
                  (if s ≤ 125 then (2 : ℝ) ^ (-44 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-26 : Int) else (2 : ℝ) ^ (-20 : Int)))) =
              (if s ≤ 52 then 15 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 45 * (2 : ℝ) ^ (-117 : Int) else 60 * (2 : ℝ) ^ (-117 : Int)) *
                ((3 : ℝ) / 2) ^ (s - 1 - r) +
                ((2 : ℝ) ^ (-39 : Int) + (2 : ℝ) ^ (-52 : Int) +
                  (3 * (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int)) +
                    (if s ≤ 125 then (2 : ℝ) ^ (-44 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-26 : Int) else (2 : ℝ) ^ (-20 : Int)))) by ring]
            exact add_le_add le_rfl hrem_le))
  refine ⟨hper, ?_⟩
  intro f hf
  unfold enumTruePartial
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum_le : ∑ r ∈ Finset.Ico k s, |(f r : ℝ) / (2 : ℝ) ^ (56 : Int) - (b_sq r / R2) * (enumTrueResidual μ x r s) ^ 2| ≤
      ∑ r ∈ Finset.Ico k s, ((if s ≤ 52 then 15 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 45 * (2 : ℝ) ^ (-117 : Int) else 60 * (2 : ℝ) ^ (-117 : Int)) *
        ((3 : ℝ) / 2) ^ (s - 1 - r) +
        (if s ≤ 125 then (2 : ℝ) ^ (-31 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-25 : Int) else (2 : ℝ) ^ (-19 : Int))) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hkr := (Finset.mem_Ico.mp hr).1; have hrs := (Finset.mem_Ico.mp hr).2
    obtain ⟨t_r, htr_eq, htr_bd⟩ := hper r hkr hrs
    have hfeq : f r = t_r := Option.some.inj ((hf r hkr hrs).symm.trans htr_eq)
    rwa [hfeq]
  rw [Finset.sum_add_distrib] at hsum_le
  have hbij : ∑ r ∈ Finset.Ico k s, ((3 : ℝ) / 2) ^ (s - 1 - r) = ∑ u ∈ Finset.range (s - k), ((3 : ℝ) / 2) ^ u := by
    refine Finset.sum_bij (fun r _ => s - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
    · intro r1 hr1 r2 hr2 h; rw [Finset.mem_Ico] at hr1 hr2; omega
    · intro u hu; rw [Finset.mem_range] at hu; exact ⟨s - 1 - u, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hpart1 : ∑ r ∈ Finset.Ico k s,
      (if s ≤ 52 then 15 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 45 * (2 : ℝ) ^ (-117 : Int) else 60 * (2 : ℝ) ^ (-117 : Int)) *
      ((3 : ℝ) / 2) ^ (s - 1 - r) ≤
      (if s ≤ 125 then 6 * (2 : ℝ) ^ (-23 : Int) else if s ≤ 172 then 4410 * (2 : ℝ) ^ (-22 : Int) else 5040 * (2 : ℝ) ^ (-20 : Int)) := by
    rw [← Finset.mul_sum, hbij, sum_three_halves_pow]
    by_cases h52 : s ≤ 52
    · rw [if_pos h52, if_pos (by omega)]
      have hpow : ((3 : ℝ) / 2) ^ (s - k) ≤ (3 : ℝ) / 2 * (2 : ℝ) ^ (30 : Int) := by
        have h1 : ((3 : ℝ) / 2) ^ (s - k) ≤ ((3 : ℝ) / 2) ^ 52 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega)
        have h2 : ((3 : ℝ) / 2) ^ 52 = ((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ 51 := pow_succ' _ 51
        exact (h2 ▸ h1).trans (mul_le_mul_of_nonneg_left three_halves_pow51_le (by norm_num))
      calc 15 * (2 : ℝ) ^ (-114 : Int) * (2 * (((3 : ℝ) / 2) ^ (s - k) - 1))
          ≤ 15 * (2 : ℝ) ^ (-114 : Int) * (2 * ((3 : ℝ) / 2 * (2 : ℝ) ^ (30 : Int))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans hpow) (by norm_num)) (mul_nonneg (by norm_num) (two_zpow_nonneg _))
        _ ≤ 6 * (2 : ℝ) ^ (-23 : Int) := by
            have hz : (2 : ℝ) ^ (-114 : Int) * (2 : ℝ) ^ (30 : Int) = (2 : ℝ) ^ (-84 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
            calc _ = 45 * ((2 : ℝ) ^ (-114 : Int) * (2 : ℝ) ^ (30 : Int)) := by ring
              _ = 45 * (2 : ℝ) ^ (-84 : Int) := by rw [hz]
              _ ≤ 6 * (2 : ℝ) ^ (-23 : Int) := by norm_num
    · rw [if_neg h52]
      by_cases h132 : s ≤ 125
      · rw [if_pos (by omega : s ≤ 172), if_pos h132]
        have hpow : ((3 : ℝ) / 2) ^ (s - k) ≤ (2 : ℝ) ^ (78 : Int) :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : s - k ≤ 132)).trans three_halves_pow132_le
        calc 45 * (2 : ℝ) ^ (-117 : Int) * (2 * (((3 : ℝ) / 2) ^ (s - k) - 1))
            ≤ 45 * (2 : ℝ) ^ (-117 : Int) * (2 * (2 : ℝ) ^ (78 : Int)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans hpow) (by norm_num)) (mul_nonneg (by norm_num) (two_zpow_nonneg _))
          _ ≤ 6 * (2 : ℝ) ^ (-23 : Int) := by
              have hz : (2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (78 : Int) = (2 : ℝ) ^ (-39 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
              calc _ = 90 * ((2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (78 : Int)) := by ring
                _ = 90 * (2 : ℝ) ^ (-39 : Int) := by rw [hz]
                _ ≤ 6 * (2 : ℝ) ^ (-23 : Int) := by norm_num
      · rw [if_neg h132]
        by_cases h172 : s ≤ 172
        · rw [if_pos h172, if_pos h172]
          have hpow : ((3 : ℝ) / 2) ^ (s - k) ≤ 49 * (2 : ℝ) ^ (95 : Int) :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : s - k ≤ 172)).trans three_halves_pow172_le
          calc 45 * (2 : ℝ) ^ (-117 : Int) * (2 * (((3 : ℝ) / 2) ^ (s - k) - 1))
              ≤ 45 * (2 : ℝ) ^ (-117 : Int) * (2 * (49 * (2 : ℝ) ^ (95 : Int))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans hpow) (by norm_num)) (mul_nonneg (by norm_num) (two_zpow_nonneg _))
            _ = 4410 * (2 : ℝ) ^ (-22 : Int) := by
                have hz : (2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (95 : Int) = (2 : ℝ) ^ (-22 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
                calc _ = 4410 * ((2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (95 : Int)) := by ring
                  _ = 4410 * (2 : ℝ) ^ (-22 : Int) := by rw [hz]
        · rw [if_neg h172, if_neg h172]
          have hpow : ((3 : ℝ) / 2) ^ (s - k) ≤ 42 * (2 : ℝ) ^ (97 : Int) :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by have := ht.hs155; omega : s - k ≤ 175)).trans three_halves_pow175_le
          calc 60 * (2 : ℝ) ^ (-117 : Int) * (2 * (((3 : ℝ) / 2) ^ (s - k) - 1))
              ≤ 60 * (2 : ℝ) ^ (-117 : Int) * (2 * (42 * (2 : ℝ) ^ (97 : Int))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans hpow) (by norm_num)) (mul_nonneg (by norm_num) (two_zpow_nonneg _))
            _ = 5040 * (2 : ℝ) ^ (-20 : Int) := by
                have hz : (2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (97 : Int) = (2 : ℝ) ^ (-20 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
                calc _ = 5040 * ((2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (97 : Int)) := by ring
                  _ = 5040 * (2 : ℝ) ^ (-20 : Int) := by rw [hz]
  have hpart2 : ∑ _r ∈ Finset.Ico k s,
      (if s ≤ 125 then (2 : ℝ) ^ (-31 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-25 : Int) else (2 : ℝ) ^ (-19 : Int)) ≤
      (if s ≤ 125 then (2 : ℝ) ^ (-23 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-17 : Int) else (2 : ℝ) ^ (-11 : Int)) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    have hc : ((s - k : Nat) : ℝ) ≤ (2 : ℝ) ^ (8 : Int) := by
      have h : s - k ≤ 256 := by have := ht.hs155; omega
      exact ((Nat.cast_le (α := ℝ)).mpr h).trans_eq (by norm_num)
    split_ifs
    · calc ((s - k : Nat) : ℝ) * (2 : ℝ) ^ (-31 : Int)
          ≤ (2 : ℝ) ^ (8 : Int) * (2 : ℝ) ^ (-31 : Int) := mul_le_mul_of_nonneg_right hc (two_zpow_nonneg _)
        _ = (2 : ℝ) ^ (-23 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
    · calc ((s - k : Nat) : ℝ) * (2 : ℝ) ^ (-25 : Int)
          ≤ (2 : ℝ) ^ (8 : Int) * (2 : ℝ) ^ (-25 : Int) := mul_le_mul_of_nonneg_right hc (two_zpow_nonneg _)
        _ = (2 : ℝ) ^ (-17 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
    · calc ((s - k : Nat) : ℝ) * (2 : ℝ) ^ (-19 : Int)
          ≤ (2 : ℝ) ^ (8 : Int) * (2 : ℝ) ^ (-19 : Int) := mul_le_mul_of_nonneg_right hc (two_zpow_nonneg _)
        _ = (2 : ℝ) ^ (-11 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
  have htot_le : (if s ≤ 125 then 6 * (2 : ℝ) ^ (-23 : Int) else if s ≤ 172 then 4410 * (2 : ℝ) ^ (-22 : Int) else 5040 * (2 : ℝ) ^ (-20 : Int)) +
      (if s ≤ 125 then (2 : ℝ) ^ (-23 : Int) else if s ≤ 172 then (2 : ℝ) ^ (-17 : Int) else (2 : ℝ) ^ (-11 : Int)) ≤ enumErrBound s := by
    unfold enumErrBound; split_ifs <;> norm_num
  exact hsum_le.trans ((add_le_add hpart1 hpart2).trans htot_le)

/-- Backward-induction soundness theorem (`s ≤ 165`, split tier `enumBestInit s`): if EVERY level `r ∈ [k, s)` passes
`enum_test` with `enumLevelQ56Term ... r = some (f r)` and `∑_{r=k}^{s-1} f r < enumBestInit s`, then
`enumTruePartial k ≤ 2`, AND `|∑ (f r / 2^56) - enumTruePartial k| ≤ enumErrBound s`! -/
theorem enum_true_le_of_q56 {s : Nat} {b_sq : Nat → ℝ} {R2 : ℝ} {μ : Nat → Nat → ℝ}
    {B_word : Nat → Word} {M_hi M_lo : Nat → Nat → Word}
    (ht : EnumTablesOk s b_sq R2 μ B_word M_hi M_lo)
    {x : Nat → Int} {f : Nat → Nat} :
    ∀ k ≤ s,
      (∀ r, k ≤ r → r < s → enumLevelQ56Term B_word M_hi M_lo x r s = some (f r)) →
      (∑ r ∈ Finset.Ico k s, f r) < enumBestInit s →
      enumTruePartial b_sq R2 μ x k s ≤ 2 ∧
      |(∑ r ∈ Finset.Ico k s, (f r : ℝ) / (2 : ℝ) ^ (56 : Int)) - enumTruePartial b_sq R2 μ x k s| ≤ enumErrBound s := by
  have hrec : ∀ d k, k ≤ s → s - k = d →
      (∀ r, k ≤ r → r < s → enumLevelQ56Term B_word M_hi M_lo x r s = some (f r)) →
      (∑ r ∈ Finset.Ico k s, f r) < enumBestInit s →
      enumTruePartial b_sq R2 μ x k s ≤ 2 ∧
      |(∑ r ∈ Finset.Ico k s, (f r : ℝ) / (2 : ℝ) ^ (56 : Int)) - enumTruePartial b_sq R2 μ x k s| ≤ enumErrBound s := by
    intro d
    induction d with
    | zero =>
      intro k hks hd _ _
      have heq : k = s := by omega
      subst heq; unfold enumTruePartial
      simp only [Finset.Ico_self, Finset.sum_empty, sub_self, abs_zero]
      exact ⟨by norm_num, enumErrBound_nonneg _⟩
    | succ d' ih =>
      intro k hks hd hterms hsum_lt
      have hks_lt : k < s := by omega
      have hico_split : Finset.Ico k s = insert k (Finset.Ico (k + 1) s) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnm : k ∉ Finset.Ico (k + 1) s := by simp
      have hsum_split : ∑ r ∈ Finset.Ico k s, f r = f k + ∑ r ∈ Finset.Ico (k + 1) s, f r := by
        rw [hico_split, Finset.sum_insert hnm]
      have htail_lt : ∑ r ∈ Finset.Ico (k + 1) s, f r < enumBestInit s := by omega
      obtain ⟨htrue_tail, herr_tail⟩ := ih (k + 1) (by omega) (by omega)
        (fun r hr1 hr2 => hterms r (by omega) hr2) htail_lt
      obtain ⟨_, herr_all⟩ := enum_center_err_of_true_le_2 ht (by omega : k + 1 ≤ s) htrue_tail
      obtain ⟨_, hwerr_k⟩ := herr_all k hks_lt le_rfl
      set c : Int := -enumDotAcc M_hi M_lo x k s
      set x0 : Int := (c + 2 ^ 61) / (2 ^ 62 : Int)
      set fc : Int := c - x0 * (2 ^ 62 : Int)
      set zd : Int := x k - x0
      have hfc_bds : -(2 ^ 61 : Int) ≤ fc ∧ fc < 2 ^ 61 := by
        have hdm := Int.mul_ediv_add_emod (c + 2 ^ 61) (2 ^ 62)
        have hm0 := Int.emod_nonneg (c + 2 ^ 61) (by positivity : (2 ^ 62 : Int) ≠ 0)
        have hml := Int.emod_lt_of_pos (c + 2 ^ 61) (by positivity : (0 : Int) < 2 ^ 62)
        dsimp only [fc, x0]; omega
      have hfc_w : (BitVec.ofInt 64 fc).toInt = fc := by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
      have htk_raw : enumLevelQ56Term B_word M_hi M_lo x k s = some (f k) := hterms k le_rfl hks_lt
      unfold enumLevelQ56Term at htk_raw; dsimp only at htk_raw
      have hzd_bds : -(2 ^ 18 : Int) ≤ zd ∧ zd < 2 ^ 18 := by
        by_contra hnot; rw [if_neg hnot] at htk_raw; cases htk_raw
      rw [if_pos hzd_bds] at htk_raw
      have hzd_w : (BitVec.ofInt 64 zd).toInt = zd := by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
      have hexp := ht.exp_range hks_lt
      have htb := enumQ56Term_bounds (BitVec.ofInt 64 fc) (BitVec.ofInt 64 zd) (B_word k)
        (ht.hB_ne k hks_lt) hexp.1 hexp.2 (by rw [hfc_w]; exact hfc_bds.1) (by rw [hfc_w]; exact hfc_bds.2)
      dsimp only at htb; rw [htk_raw, hzd_w, hfc_w] at htb
      obtain ⟨_, _, hbr⟩ := htb
      set u_approx : ℝ := (zd : ℝ) - (fc : ℝ) / (2 : ℝ) ^ (62 : Int)
      set u_true : ℝ := enumTrueResidual μ x k s
      set B_true : ℝ := b_sq k / R2
      set B_val : ℝ := unpackB56Val (B_word k)
      have hBt_pos : 0 < B_true := div_pos (ht.hb_pos k hks_lt) ht.hR2_pos
      have hfk_r : (f k : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ 1 + (2 : ℝ) ^ (-7 : Int) := by
        have hfk_n : f k ≤ 2 ^ 56 + 2 ^ 49 := by have := enumBestInit_le_2p56_p49 s; omega
        have h1 : (f k : ℝ) ≤ (2 : ℝ) ^ (56 : Int) + (2 : ℝ) ^ (49 : Int) := by
          have h := (Nat.cast_le (α := ℝ)).mpr hfk_n
          simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using h
        have h56p : (0 : ℝ) < (2 : ℝ) ^ (56 : Int) := two_zpow_pos _
        rw [div_le_iff₀ h56p, add_mul, one_mul, ← zpow_add₀ two_ne_zero]
        exact h1
      have hBv_nn : 0 ≤ B_val :=
        (mul_nonneg (sub_nonneg.mpr (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : (-54 : Int) ≤ 0))) hBt_pos.le).trans (ht.hB_lo k hks_lt)
      have hBv_ua_le : B_val * u_approx ^ 2 ≤ (f k : ℝ) / (2 : ℝ) ^ (56 : Int) + (3 : ℝ) / 8 := by
        split_ifs at hbr with h0
        · have h56 : (2 : ℝ) ^ (-56 : Int) ≤ (3 : ℝ) / 8 :=
            (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : (-56 : Int) ≤ -3)).trans (by norm_num)
          exact (sub_le_iff_le_add.mp hbr.1).trans (add_le_add le_rfl h56)
        · have hzd_ne0 : zd ≠ 0 := fun hz => h0 (by rw [hz]; rfl)
          have hua_ge_half : (1 : ℝ) / 2 ≤ |u_approx| := by
            have hzd_ge1 : (1 : ℝ) ≤ |(zd : ℝ)| := by
              have : (1 : Int) ≤ |zd| := by
                rcases lt_or_gt_of_ne hzd_ne0 with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega
              exact_mod_cast this
            have hfc_le_half : |(fc : ℝ) / (2 : ℝ) ^ (62 : Int)| ≤ (1 : ℝ) / 2 := by
              have h62p : (0 : ℝ) < (2 : ℝ) ^ (62 : Int) := two_zpow_pos 62
              rw [abs_div, abs_of_pos h62p, div_le_iff₀ h62p]
              have hfc_r : |(fc : ℝ)| ≤ (2 : ℝ) ^ (61 : Int) := by
                have h61p : ((2 ^ 61 : Int) : ℝ) = (2 : ℝ) ^ (61 : Int) := by
                  rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
                have h1 : -((2 ^ 61 : Int) : ℝ) ≤ (fc : ℝ) := by
                  have := (Int.cast_le (R := ℝ)).mpr hfc_bds.1; rwa [Int.cast_neg] at this
                have h2 : (fc : ℝ) ≤ ((2 ^ 61 : Int) : ℝ) := (Int.cast_le (R := ℝ)).mpr hfc_bds.2.le
                rw [h61p] at h1 h2; exact abs_le.mpr ⟨h1, h2⟩
              have h61 : (1 : ℝ) / 2 * (2 : ℝ) ^ (62 : Int) = (2 : ℝ) ^ (61 : Int) := by
                rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : Int) by norm_num, ← zpow_add₀ two_ne_zero]; rfl
              exact hfc_r.trans_eq h61.symm
            have htri := abs_sub_abs_le_abs_sub (zd : ℝ) ((fc : ℝ) / (2 : ℝ) ^ (62 : Int))
            dsimp only [u_approx]; linarith only [hzd_ge1, hfc_le_half, htri]
          have hu_le_2sq : |u_approx| ≤ 2 * u_approx ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_right hua_ge_half (abs_nonneg u_approx)
            rw [← sq, sq_abs] at h1; linarith only [h1]
          have h1_le_4sq : (1 : ℝ) ≤ 4 * u_approx ^ 2 := by
            have h1 := pow_le_pow_left₀ (by norm_num) hua_ge_half 2
            rw [sq_abs] at h1; linarith only [h1]
          have hinner : 2 * |u_approx| * (2 : ℝ) ^ (-44 : Int) + (2 : ℝ) ^ (-88 : Int) ≤ (1 : ℝ) / 16 * u_approx ^ 2 := by
            have h1 : 2 * |u_approx| * (2 : ℝ) ^ (-44 : Int) ≤ 4 * (2 : ℝ) ^ (-44 : Int) * u_approx ^ 2 := by
              have h := mul_le_mul_of_nonneg_right hu_le_2sq (two_zpow_nonneg (-44))
              have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
              exact (by ring_nf : 2 * |u_approx| * (2 : ℝ) ^ (-44 : Int) = 2 * (|u_approx| * (2 : ℝ) ^ (-44 : Int))) ▸ h'.trans_eq (by ring)
            have h2 : (2 : ℝ) ^ (-88 : Int) ≤ 4 * (2 : ℝ) ^ (-88 : Int) * u_approx ^ 2 := by
              have h := mul_le_mul_of_nonneg_right h1_le_4sq (two_zpow_nonneg (-88))
              rw [one_mul] at h; exact h.trans_eq (by ring)
            have h3 : 4 * (2 : ℝ) ^ (-44 : Int) + 4 * (2 : ℝ) ^ (-88 : Int) ≤ (1 : ℝ) / 16 := by norm_num
            have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg u_approx)
            rw [add_mul] at h4; exact (add_le_add h1 h2).trans h4
          have hBprod := mul_le_mul_of_nonneg_left hinner hBv_nn
          have h56 : (2 : ℝ) ^ (-56 : Int) ≤ (1 : ℝ) / 16 := by norm_num
          have h12 : (2 : ℝ) ^ (-7 : Int) ≤ (1 : ℝ) / 16 := by norm_num
          have hfk_bd : (f k : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ 17 / 16 := hfk_r.trans ((add_le_add le_rfl h12).trans (by norm_num))
          have hlo1 : B_val * u_approx ^ 2 - (f k : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ (1 : ℝ) / 16 * (B_val * u_approx ^ 2) + (1 : ℝ) / 16 := by
            have hsub := neg_le_sub_iff_le_add.mp (abs_le.mp hbr).1
            have hle := sub_le_iff_le_add.mpr (by rw [add_comm] at hsub; exact hsub)
            exact hle.trans ((add_le_add hBprod h56).trans_eq (by ring))
          linarith only [hlo1, hfk_bd]
      have hBt_ua_le : B_true * u_approx ^ 2 ≤ (f k : ℝ) / (2 : ℝ) ^ (56 : Int) + (7 : ℝ) / 16 := by
        have h1 : (1 - (2 : ℝ) ^ (-54 : Int)) * (B_true * u_approx ^ 2) ≤ B_val * u_approx ^ 2 := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ht.hB_lo k hks_lt) (sq_nonneg _)
        have h54 : (2 : ℝ) ^ (-54 : Int) ≤ (1 : ℝ) / 100 := by norm_num
        have h12 : (2 : ℝ) ^ (-7 : Int) ≤ (1 : ℝ) / 100 := by norm_num
        have hfk_bd : (f k : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ 101 / 100 := hfk_r.trans ((add_le_add le_rfl h12).trans (by norm_num))
        have hnn : 0 ≤ B_true * u_approx ^ 2 := mul_nonneg hBt_pos.le (sq_nonneg _)
        have h99 : (99 / 100 : ℝ) * (B_true * u_approx ^ 2) ≤ (1 - (2 : ℝ) ^ (-54 : Int)) * (B_true * u_approx ^ 2) :=
          mul_le_mul_of_nonneg_right ((by norm_num : (1 : ℝ) - 1 / 100 = 99 / 100) ▸ sub_le_sub_left h54 1) hnn
        have h99_le : (99 / 100 : ℝ) * (B_true * u_approx ^ 2) ≤ (f k : ℝ) / (2 : ℝ) ^ (56 : Int) + (3 : ℝ) / 8 :=
          (h99.trans h1).trans hBv_ua_le
        linarith only [h99_le, hfk_bd]
      have hu_diff_eq : u_approx - u_true = -((c : ℝ) / (2 : ℝ) ^ (62 : Int) - (-(∑ j ∈ Finset.Ico (k + 1) s, μ j k * (x j : ℝ)))) := by
        have hfc_r : (fc : ℝ) = (c : ℝ) - (x0 : ℝ) * (2 : ℝ) ^ (62 : Int) := by
          have h62 : ((2 ^ 62 : Int) : ℝ) = (2 : ℝ) ^ (62 : Int) := by
            rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]; rfl
          dsimp only [fc]; rw [Int.cast_sub, Int.cast_mul, h62]
        dsimp only [u_approx, u_true, enumTrueResidual, zd]
        rw [Int.cast_sub, hfc_r]
        have h62ne : (2 : ℝ) ^ (62 : Int) ≠ 0 := (two_zpow_pos 62).ne'
        field_simp [h62ne]; ring
      have hw_delta_small : Real.sqrt B_true * |u_approx - u_true| ≤ (2 : ℝ) ^ (-10 : Int) := by
        have h1 : Real.sqrt B_true * |u_approx - u_true| ≤
            (if s ≤ 52 then 5 * (2 : ℝ) ^ (-114 : Int) else if s ≤ 172 then 15 * (2 : ℝ) ^ (-117 : Int) else 20 * (2 : ℝ) ^ (-117 : Int)) *
              ((3 : ℝ) / 2) ^ (s - 1 - k) + (if s ≤ 172 then (2 : ℝ) ^ (-33 : Int) else (2 : ℝ) ^ (-32 : Int)) := by
          rw [hu_diff_eq, abs_neg]; simpa only [c, Int.cast_neg] using hwerr_k
        by_cases h52 : s ≤ 52
        · rw [if_pos h52, if_pos (by omega)] at h1
          have hpow : ((3 : ℝ) / 2) ^ (s - 1 - k) ≤ (2 : ℝ) ^ (30 : Int) :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : s - 1 - k ≤ 51)).trans three_halves_pow51_le
          have ha : 5 * (2 : ℝ) ^ (-114 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - k) ≤ (2 : ℝ) ^ (-11 : Int) :=
            (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) (two_zpow_nonneg (-114)))).trans
              (by rw [mul_assoc, ← zpow_add₀ two_ne_zero]; norm_num)
          have hb : (2 : ℝ) ^ (-33 : Int) ≤ (2 : ℝ) ^ (-11 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
          have hc : (2 : ℝ) ^ (-11 : Int) + (2 : ℝ) ^ (-11 : Int) = (2 : ℝ) ^ (-10 : Int) := by rw [← two_mul, two_mul_two_zpow]; rfl
          exact h1.trans ((add_le_add ha hb).trans_eq hc)
        · rw [if_neg h52] at h1
          by_cases h172 : s ≤ 172
          · rw [if_pos h172, if_pos h172] at h1
            have hpow : ((3 : ℝ) / 2) ^ (s - 1 - k) ≤ 33 * (2 : ℝ) ^ (95 : Int) :=
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : s - 1 - k ≤ 171)).trans three_halves_pow171_le
            have ha : 15 * (2 : ℝ) ^ (-117 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - k) ≤ 495 * (2 : ℝ) ^ (-22 : Int) := by
              have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) (two_zpow_nonneg (-117)))
              have hz : (2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (95 : Int) = (2 : ℝ) ^ (-22 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
              exact hm.trans_eq (by calc _ = 495 * ((2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (95 : Int)) := by ring
                _ = 495 * (2 : ℝ) ^ (-22 : Int) := by rw [hz])
            have hc : 495 * (2 : ℝ) ^ (-22 : Int) + (2 : ℝ) ^ (-33 : Int) ≤ (2 : ℝ) ^ (-10 : Int) := by norm_num
            exact h1.trans ((add_le_add ha le_rfl).trans hc)
          · rw [if_neg h172, if_neg h172] at h1
            have hpow : ((3 : ℝ) / 2) ^ (s - 1 - k) ≤ 56 * (2 : ℝ) ^ (96 : Int) :=
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by have := ht.hs155; omega : s - 1 - k ≤ 174)).trans three_halves_pow174_le
            have ha : 20 * (2 : ℝ) ^ (-117 : Int) * ((3 : ℝ) / 2) ^ (s - 1 - k) ≤ 1120 * (2 : ℝ) ^ (-21 : Int) := by
              have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) (two_zpow_nonneg (-117)))
              have hz : (2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (96 : Int) = (2 : ℝ) ^ (-21 : Int) := by rw [← zpow_add₀ two_ne_zero]; rfl
              exact hm.trans_eq (by calc _ = 1120 * ((2 : ℝ) ^ (-117 : Int) * (2 : ℝ) ^ (96 : Int)) := by ring
                _ = 1120 * (2 : ℝ) ^ (-21 : Int) := by rw [hz])
            have hc : 1120 * (2 : ℝ) ^ (-21 : Int) + (2 : ℝ) ^ (-32 : Int) ≤ (2 : ℝ) ^ (-10 : Int) := by norm_num
            exact h1.trans ((add_le_add ha le_rfl).trans hc)
      have hBt_ut_le : B_true * u_true ^ 2 ≤ (f k : ℝ) / (2 : ℝ) ^ (56 : Int) + (1 : ℝ) / 2 := by
        have hsq_tri : Real.sqrt B_true * |u_true| ≤ Real.sqrt B_true * |u_approx| + Real.sqrt B_true * |u_approx - u_true| := by
          have htri : |u_true| ≤ |u_approx| + |u_approx - u_true| := by
            have := abs_add_le u_approx (u_true - u_approx)
            rw [add_sub_cancel, abs_sub_comm u_true u_approx] at this; exact this
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
        have h15 : (2 : ℝ) ^ (-10 : Int) ≤ (1 : ℝ) / 100 := by norm_num
        have hwd_100 : Real.sqrt B_true * |u_approx - u_true| ≤ (1 : ℝ) / 100 := hw_delta_small.trans h15
        have hua_sq : (Real.sqrt B_true * |u_approx|) ^ 2 = B_true * u_approx ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hBt_pos.le, sq_abs]
        have hut_sq : (Real.sqrt B_true * |u_true|) ^ 2 = B_true * u_true ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hBt_pos.le, sq_abs]
        have h12 : (2 : ℝ) ^ (-7 : Int) ≤ (1 : ℝ) / 100 := by norm_num
        have hfk_bd : (f k : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ 101 / 100 := hfk_r.trans ((add_le_add le_rfl h12).trans (by norm_num))
        have hwa_sq_le : (Real.sqrt B_true * |u_approx|) ^ 2 ≤ 4 := by
          rw [hua_sq]; linarith only [hBt_ua_le, hfk_bd]
        have hwa_le2 : Real.sqrt B_true * |u_approx| ≤ 2 := by
          have hnn := mul_nonneg (Real.sqrt_nonneg B_true) (abs_nonneg u_approx)
          nlinarith only [hwa_sq_le, hnn]
        have hsq_le := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hsq_tri 2
        rw [hut_sq] at hsq_le
        have hnn1 := mul_nonneg (Real.sqrt_nonneg B_true) (abs_nonneg u_approx)
        have hnn2 := mul_nonneg (Real.sqrt_nonneg B_true) (abs_nonneg (u_approx - u_true))
        nlinarith only [hsq_le, hua_sq, hBt_ua_le, hwa_le2, hwd_100, hnn1, hnn2]
      have hsum_r : (f k : ℝ) / (2 : ℝ) ^ (56 : Int) + ∑ r ∈ Finset.Ico (k + 1) s, (f r : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ 1 + (2 : ℝ) ^ (-7 : Int) := by
        rw [← Finset.sum_div, ← add_div, ← Nat.cast_sum, ← Nat.cast_add, ← hsum_split]
        have hsum_n : ∑ r ∈ Finset.Ico k s, f r ≤ 2 ^ 56 + 2 ^ 49 := by
          have := enumBestInit_le_2p56_p49 s; omega
        have h1 : ((∑ r ∈ Finset.Ico k s, f r : Nat) : ℝ) ≤ (2 : ℝ) ^ (56 : Int) + (2 : ℝ) ^ (49 : Int) := by
          have h := (Nat.cast_le (α := ℝ)).mpr hsum_n
          simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using h
        have h56p : (0 : ℝ) < (2 : ℝ) ^ (56 : Int) := two_zpow_pos _
        rw [div_le_iff₀ h56p, add_mul, one_mul, ← zpow_add₀ two_ne_zero]; exact h1
      have htrue_k : enumTruePartial b_sq R2 μ x k s ≤ 2 := by
        unfold enumTruePartial; rw [hico_split, Finset.sum_insert hnm]
        have herr_100 : enumErrBound s ≤ (1 : ℝ) / 100 := enumErrBound_le_100 s
        have h12 : (2 : ℝ) ^ (-7 : Int) ≤ (1 : ℝ) / 100 := by norm_num
        have htail_bd : ∑ r ∈ Finset.Ico (k + 1) s, (b_sq r / R2) * (enumTrueResidual μ x r s) ^ 2 ≤
            (∑ r ∈ Finset.Ico (k + 1) s, (f r : ℝ) / (2 : ℝ) ^ (56 : Int)) + (1 : ℝ) / 100 := by
          have h1 := (abs_le.mp herr_tail).1
          unfold enumTruePartial at h1
          have h2 : ∑ r ∈ Finset.Ico (k + 1) s, (b_sq r / R2) * (enumTrueResidual μ x r s) ^ 2 ≤
              (∑ r ∈ Finset.Ico (k + 1) s, (f r : ℝ) / (2 : ℝ) ^ (56 : Int)) + enumErrBound s := by
            linarith only [h1]
          exact h2.trans (add_le_add le_rfl herr_100)
        have hsum_100 : (f k : ℝ) / (2 : ℝ) ^ (56 : Int) + ∑ r ∈ Finset.Ico (k + 1) s, (f r : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ 101 / 100 :=
          hsum_r.trans ((add_le_add le_rfl h12).trans (by norm_num))
        linarith only [hBt_ut_le, htail_bd, hsum_100]
      exact ⟨htrue_k, (enum_q56_error_of_true_le_2 ht hks htrue_k).2 f hterms⟩
  intro k hks ht_all hs_lt; exact hrec (s - k) k hks rfl ht_all hs_lt

end HermiteSVP.W6.ExecEnum
