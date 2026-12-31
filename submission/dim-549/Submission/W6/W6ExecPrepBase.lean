import Submission.W6.W6ExecFloat
import Submission.W6.W6ExecCell
import Submission.W6.W6MathBase
import Submission.BkzMath.CohnElkiesBounds180

/-!
# Wave-6 `FP128` Enumeration Setup & Table Preparation (`W6ExecPrep`)

Certifies `fn_fp128_prep` (`blkFp128Prep`, `4018..4349`, 332 instructions):
1. `W6OnlyWrites`: O(1) transitive memory-framing engine preserving `Realizes`, `slot 0..63`,
   and all unmodified W6 scratch words across arbitrary `SD` and subroutine sequences.
2. `W6CEValid` + `cePackedTable_bounds`: `decide`-verified `2^{-52}` relative accuracy and
   monotonicity of `cePackedTable` vs `(257/256)^2 * gammaBarRatCE180 r` across `r = 1..160`.
3. `w6_fp128_prep_at`:
   - Phase 1 (`prep_r_loop`, `4043..4097`): computes tightest radius `R2 = f64Val R_man R_exp`
     across all prefixes `1 ≤ r ≤ s` to `< 2^{-47}` relative error.
   - Prefix Escape (`isTop = true`) vs Tail-Drop (`isTop = false`, `4100..4154`).
   - Phase 2 (`prep_B_loop`, `4156..4239`): proves on ANY LLL-reduced block that `b_i^{*2} / R2`
     strictly lies in `[2^{-72}, 2^{72}] ⊂ [2^{-127}, 2^{128})`, so ZERO clamp/underflow ever
     occurs and every packed 56-bit `B[i]` (`0 ≤ i < s_eff`) has `< 2^{-52}` relative error!
   - Phase 3 (`prep_Mi_loop` / `prep_Mj_loop`, `4241..4347`): stores exact signed 128-bit Q126
     `M[i][j]` (`0 ≤ i < j < s_eff`) with `|s128 / 2^{126} - μ_{pos+j,pos+i}| ≤ 2^{-124}`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecPrep

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 StraightExecution
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.AluFast HermiteSVP.W6.ExecFloat
open HermiteSVP.W6.ExecCell hiding getReg_setReg_ite
open HermiteSVP.Bkz HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.MathBase

/-! ## Fast Zero-`norm_num` Power-of-2 & Rational Inequality Helpers -/

theorem two_zpow_le_zpow {a b : Int} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num) h

theorem two_zpow_lt_zpow {a b : Int} (h : a < b) : (2 : ℝ) ^ a < (2 : ℝ) ^ b :=
  zpow_lt_zpow_right₀ (by norm_num) h

theorem two_zpow_nonneg (k : Int) : (0 : ℝ) ≤ (2 : ℝ) ^ k :=
  zpow_nonneg (by norm_num) k

private theorem two_zpow_pos (k : Int) : (0 : ℝ) < (2 : ℝ) ^ k :=
  zpow_pos (by norm_num) k

theorem two_zpow_le_half {k : Int} (hk : k ≤ -1) : (2 : ℝ) ^ k ≤ 1 / 2 := by
  calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-1 : Int) := two_zpow_le_zpow hk
    _ = 1 / 2 := by norm_num

theorem one_sub_two_zpow_ge_half {k : Int} (hk : k ≤ -1) : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ k := by
  linarith [two_zpow_le_half hk]

theorem one_sub_two_zpow_nonneg {k : Int} (hk : k ≤ -1) : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ k := by
  linarith [two_zpow_le_half hk]

private theorem one_sub_two_zpow_pos {k : Int} (hk : k ≤ -1) : (0 : ℝ) < 1 - (2 : ℝ) ^ k := by
  linarith [two_zpow_le_half hk]

theorem one_div_one_sub_two_zpow {k : Int} (hk : k ≤ -1) :
    1 / (1 - (2 : ℝ) ^ k) ≤ 1 + (2 : ℝ) ^ (k + 1) := by
  have h1 : (0 : ℝ) < 1 - (2 : ℝ) ^ k := one_sub_two_zpow_pos hk
  have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
  rw [div_le_iff₀ h1, h2]
  have hle := two_zpow_le_half hk
  have hnn := two_zpow_nonneg k
  nlinarith

theorem one_sub_mul_one_sub_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - (a + b) ≤ (1 - a) * (1 - b) := by nlinarith

private theorem fifty_div_37_pow180_le : ((50 : ℝ) / 37) ^ 180 ≤ (2 : ℝ) ^ (80 : Int) := by
  have h18 : ((50 : ℝ) / 37) ^ 18 ≤ (2 : ℝ) ^ (8 : Nat) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hnat : (50 : Nat) ^ 18 ≤ 2 ^ 8 * 37 ^ 18 := by decide
    exact_mod_cast hnat
  calc ((50 : ℝ) / 37) ^ 180 = (((50 : ℝ) / 37) ^ 18) ^ 10 := by rw [← pow_mul]
    _ ≤ ((2 : ℝ) ^ (8 : Nat)) ^ 10 := pow_le_pow_left₀ (by positivity) h18 10
    _ = (2 : ℝ) ^ (80 : Nat) := by rw [← pow_mul]
    _ = (2 : ℝ) ^ (80 : Int) := (zpow_natCast (2 : ℝ) 80).symm

private theorem mille_pow180_le : ((1001 : ℝ) / 1000) ^ 180 ≤ 3 / 2 := by
  have h1 : ((1001 : ℝ) / 1000) ^ 5 ≤ 1006 / 1000 := by norm_num
  have h2 : ((1006 : ℝ) / 1000) ^ 6 ≤ 1037 / 1000 := by norm_num
  have h3 : ((1037 : ℝ) / 1000) ^ 3 ≤ 1116 / 1000 := by norm_num
  have h4 : ((1116 : ℝ) / 1000) ^ 2 ≤ 3 / 2 := by norm_num
  calc ((1001 : ℝ) / 1000) ^ 180 = (((((1001 : ℝ) / 1000) ^ 5) ^ 6) ^ 3) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]
    _ ≤ (((1006 / 1000) ^ 6) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 6) 3) 2
    _ ≤ ((1037 / 1000) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2 3) 2
    _ ≤ (1116 / 1000) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    _ ≤ 3 / 2 := h4

/-! ## Section 0: Explicit Short ALU Slices of `blkFp128Prep` & `W6OnlyWrites` Frame Engine -/

private abbrev sp_2_8 : List Instr := [.LUI .x3 (BitVec.ofNat 20 69), .ADDI .x3 .x3 (BitVec.ofNat 12 2584), .MUL .x2 .x2 .x3, .LUI .x3 (BitVec.ofNat 20 17606), .ADDI .x3 .x3 (BitVec.ofNat 12 3328), .SLLI .x3 .x3 (BitVec.ofNat 6 12), .ADD .x10 .x29 .x3, .ADD .x10 .x10 .x2]
theorem sp_2_8_eq : (blkFp128Prep.drop 2).take 8 = sp_2_8 := rfl

private abbrev sp_11_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 1280), .ADD .x3 .x28 .x3]
theorem sp_11_2_eq : (blkFp128Prep.drop 11).take 2 = sp_11_2 := rfl

private abbrev sp_17_2 : List Instr := [.LUI .x2 (BitVec.ofNat 20 244141), .ADDI .x2 .x2 (BitVec.ofNat 12 2560)]
theorem sp_17_2_eq : (blkFp128Prep.drop 17).take 2 = sp_17_2 := rfl

private abbrev sp_29_9 : List Instr := [.ADD .x4 .x4 .x2, .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x4 .x5, .LUI .x5 (BitVec.ofNat 20 17606), .ADDI .x5 .x5 (BitVec.ofNat 12 3328), .SLLI .x5 .x5 (BitVec.ofNat 6 12), .ADD .x10 .x29 .x5, .ADD .x10 .x10 .x4]
private theorem sp_29_9_eq : (blkFp128Prep.drop 29).take 9 = sp_29_9 := rfl

private abbrev sp_39_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 1280), .ADD .x3 .x28 .x3]
private theorem sp_39_2_eq : (blkFp128Prep.drop 39).take 2 = sp_39_2 := rfl

private abbrev sp_51_2 : List Instr := [.SLLI .x10 .x10 (BitVec.ofNat 6 1), .ADDI .x11 .x11 (BitVec.ofNat 12 4095)]
private theorem sp_51_2_eq : (blkFp128Prep.drop 51).take 2 = sp_51_2 := rfl

private abbrev sp_56_5 : List Instr := [.SLLI .x2 .x2 (BitVec.ofNat 6 3), .LUI .x3 (BitVec.ofNat 20 2), .ADDI .x3 .x3 (BitVec.ofNat 12 1288), .ADD .x3 .x28 .x3, .ADD .x3 .x3 .x2]
private theorem sp_56_5_eq : (blkFp128Prep.drop 56).take 5 = sp_56_5 := rfl

private abbrev sp_62_4 : List Instr := [.SRLI .x12 .x4 (BitVec.ofNat 6 8), .SLLI .x12 .x12 (BitVec.ofNat 6 8), .ANDI .x13 .x4 (BitVec.ofNat 12 255), .ADDI .x13 .x13 (BitVec.ofNat 12 3968)]
private theorem sp_62_4_eq : (blkFp128Prep.drop 62).take 4 = sp_62_4 := rfl

private abbrev sp_88_9 : List Instr := [.ADD .x4 .x4 .x2, .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x4 .x5, .LUI .x5 (BitVec.ofNat 20 17606), .ADDI .x5 .x5 (BitVec.ofNat 12 3328), .SLLI .x5 .x5 (BitVec.ofNat 6 12), .ADD .x10 .x29 .x5, .ADD .x10 .x10 .x4]
theorem sp_88_9_eq : (blkFp128Prep.drop 88).take 9 = sp_88_9 := rfl

private abbrev sp_99_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
theorem sp_99_2_eq : (blkFp128Prep.drop 99).take 2 = sp_99_2 := rfl

private abbrev sp_106_3 : List Instr := [.LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .SUB .x10 .x10 .x5]
theorem sp_106_3_eq : (blkFp128Prep.drop 106).take 3 = sp_106_3 := rfl

private abbrev sp_110_6 : List Instr := [.ADDI .x14 .x11 (BitVec.ofNat 12 0), .ADDI .x15 .x12 (BitVec.ofNat 12 0), .ADDI .x4 .x13 (BitVec.ofNat 12 0), .ADDI .x13 .x10 (BitVec.ofNat 12 0), .ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
theorem sp_110_6_eq : (blkFp128Prep.drop 110).take 6 = sp_110_6 := rfl

private abbrev sp_126_2 : List Instr := [.SLLI .x10 .x10 (BitVec.ofNat 6 1), .ADDI .x11 .x11 (BitVec.ofNat 12 4095)]
theorem sp_126_2_eq : (blkFp128Prep.drop 126).take 2 = sp_126_2 := rfl

private abbrev sp_142_10 : List Instr := [.ADD .x4 .x4 .x2, .ADDI .x4 .x4 (BitVec.ofNat 12 1), .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x4 .x5, .LUI .x5 (BitVec.ofNat 20 17606), .ADDI .x5 .x5 (BitVec.ofNat 12 3328), .SLLI .x5 .x5 (BitVec.ofNat 6 12), .ADD .x10 .x29 .x5, .ADD .x10 .x10 .x4]
theorem sp_142_10_eq : (blkFp128Prep.drop 142).take 10 = sp_142_10 := rfl

private abbrev sp_154_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
theorem sp_154_2_eq : (blkFp128Prep.drop 154).take 2 = sp_154_2 := rfl

private abbrev sp_161_3 : List Instr := [.LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .SUB .x10 .x10 .x5]
theorem sp_161_3_eq : (blkFp128Prep.drop 161).take 3 = sp_161_3 := rfl

private abbrev sp_165_6 : List Instr := [.ADDI .x14 .x11 (BitVec.ofNat 12 0), .ADDI .x15 .x12 (BitVec.ofNat 12 0), .ADDI .x4 .x13 (BitVec.ofNat 12 0), .ADDI .x13 .x10 (BitVec.ofNat 12 0), .ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
theorem sp_165_6_eq : (blkFp128Prep.drop 165).take 6 = sp_165_6 := rfl

private abbrev sp_181_5 : List Instr := [.SLLI .x10 .x10 (BitVec.ofNat 6 1), .SRLI .x6 .x11 (BitVec.ofNat 6 63), .OR .x10 .x10 .x6, .SLLI .x11 .x11 (BitVec.ofNat 6 1), .ADDI .x5 .x5 (BitVec.ofNat 12 4095)]
theorem sp_181_5_eq : (blkFp128Prep.drop 181).take 5 = sp_181_5 := rfl

private abbrev sp_191_2 : List Instr := [.ADDI .x14 .x0 (BitVec.ofNat 12 0), .ADDI .x15 .x0 (BitVec.ofNat 12 0)]
theorem sp_191_2_eq : (blkFp128Prep.drop 191).take 2 = sp_191_2 := rfl

private abbrev sp_196_2 : List Instr := [.SLLI .x10 .x10 (BitVec.ofNat 6 1), .ADDI .x5 .x5 (BitVec.ofNat 12 4095)]
theorem sp_196_2_eq : (blkFp128Prep.drop 196).take 2 = sp_196_2 := rfl

private abbrev sp_206_5 : List Instr := [.SRLI .x10 .x10 (BitVec.ofNat 6 8), .SLLI .x10 .x10 (BitVec.ofNat 6 8), .ADDI .x5 .x5 (BitVec.ofNat 12 128), .ANDI .x5 .x5 (BitVec.ofNat 12 255), .OR .x10 .x10 .x5]
theorem sp_206_5_eq : (blkFp128Prep.drop 206).take 5 = sp_206_5 := rfl

private abbrev sp_212_5 : List Instr := [.SLLI .x2 .x2 (BitVec.ofNat 6 3), .LUI .x3 (BitVec.ofNat 20 3), .ADDI .x3 .x3 (BitVec.ofNat 12 2736), .ADD .x3 .x28 .x3, .ADD .x3 .x3 .x2]
theorem sp_212_5_eq : (blkFp128Prep.drop 212).take 5 = sp_212_5 := rfl

private abbrev sp_227_10 : List Instr := [.ADD .x4 .x4 .x2, .ADDI .x4 .x4 (BitVec.ofNat 12 1), .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x4 .x5, .LUI .x5 (BitVec.ofNat 20 17606), .ADDI .x5 .x5 (BitVec.ofNat 12 3328), .SLLI .x5 .x5 (BitVec.ofNat 6 12), .ADD .x10 .x29 .x5, .ADD .x10 .x10 .x4]
theorem sp_227_10_eq : (blkFp128Prep.drop 227).take 10 = sp_227_10 := rfl

private abbrev sp_238_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
theorem sp_238_2_eq : (blkFp128Prep.drop 238).take 2 = sp_238_2 := rfl

private abbrev sp_253_10 : List Instr := [.ADD .x6 .x4 .x6, .SLLI .x5 .x5 (BitVec.ofNat 6 10), .ADD .x5 .x5 .x6, .LUI .x6 (BitVec.ofNat 20 69), .ADDI .x6 .x6 (BitVec.ofNat 12 2584), .MUL .x5 .x5 .x6, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672), .ADD .x10 .x29 .x6, .ADD .x10 .x10 .x5]
theorem sp_253_10_eq : (blkFp128Prep.drop 253).take 10 = sp_253_10 := rfl

private abbrev sp_266_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
theorem sp_266_2_eq : (blkFp128Prep.drop 266).take 2 = sp_266_2 := rfl

private abbrev sp_278_2 : List Instr := [.SUB .x6 .x0 .x5, .ADDI .x7 .x0 (BitVec.ofNat 12 128)]
theorem sp_278_2_eq : (blkFp128Prep.drop 278).take 2 = sp_278_2 := rfl

private abbrev sp_283_3 : List Instr := [.ADDI .x6 .x6 (BitVec.ofNat 12 4032), .SRL .x11 .x10 .x6, .ADDI .x10 .x0 (BitVec.ofNat 12 0)]
theorem sp_283_3_eq : (blkFp128Prep.drop 283).take 3 = sp_283_3 := rfl

private abbrev sp_287_6 : List Instr := [.ADDI .x7 .x0 (BitVec.ofNat 12 64), .SUB .x7 .x7 .x6, .SRL .x11 .x11 .x6, .SLL .x8 .x10 .x7, .OR .x11 .x11 .x8, .SRL .x10 .x10 .x6]
theorem sp_287_6_eq : (blkFp128Prep.drop 287).take 6 = sp_287_6 := rfl

private abbrev sp_303_4 : List Instr := [.SLTU .x7 .x0 .x11, .SUB .x11 .x0 .x11, .SUB .x10 .x0 .x10, .SUB .x10 .x10 .x7]
theorem sp_303_4_eq : (blkFp128Prep.drop 303).take 4 = sp_303_4 := rfl

private abbrev sp_308_2 : List Instr := [.ADDI .x10 .x0 (BitVec.ofNat 12 0), .ADDI .x11 .x0 (BitVec.ofNat 12 0)]
theorem sp_308_2_eq : (blkFp128Prep.drop 308).take 2 = sp_308_2 := rfl

private abbrev sp_311_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 192), .MUL .x2 .x2 .x3]
theorem sp_311_2_eq : (blkFp128Prep.drop 311).take 2 = sp_311_2 := rfl

private abbrev sp_314_6 : List Instr := [.ADD .x2 .x2 .x3, .SLLI .x2 .x2 (BitVec.ofNat 6 4), .LUI .x3 (BitVec.ofNat 20 3), .ADDI .x3 .x3 (BitVec.ofNat 12 176), .ADD .x3 .x28 .x3, .ADD .x3 .x3 .x2]
theorem sp_314_6_eq : (blkFp128Prep.drop 314).take 6 = sp_314_6 := rfl

/-- Universal O(1) transitive memory-framing predicate: `t` agrees with `s` everywhere EXCEPT
possibly at aligned W6 extra scratch offsets satisfying `P`. -/
def W6OnlyWrites (heap : Nat) (s t : State) (P : Nat → Prop) : Prop :=
  ∀ a, (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 → P off → a ≠ w6Addr heap off) →
    t.getMem a = s.getMem a

namespace W6OnlyWrites

theorem refl (heap : Nat) (s : State) (P : Nat → Prop) : W6OnlyWrites heap s s P :=
  fun _ _ => rfl

theorem trans {heap : Nat} {s u t : State} {P : Nat → Prop}
    (h1 : W6OnlyWrites heap s u P) (h2 : W6OnlyWrites heap u t P) : W6OnlyWrites heap s t P :=
  fun a ha => (h2 a ha).trans (h1 a ha)

theorem mono {heap : Nat} {s t : State} {P Q : Nat → Prop}
    (hpq : ∀ off, P off → Q off) (h : W6OnlyWrites heap s t P) : W6OnlyWrites heap s t Q :=
  fun a ha => h a fun off h1 h2 hp => ha off h1 h2 (hpq off hp)

theorem of_mem_eq {heap : Nat} {s t : State} {P : Nat → Prop} (hm : t.mem = s.mem) :
    W6OnlyWrites heap s t P :=
  fun a _ => by simp [MachineState.getMem, hm]

theorem setMem_w6 {heap off : Nat} {s : State} {v : Word} {P : Nat → Prop}
    (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hal : off % 8 = 0) (hp : P off) :
    W6OnlyWrites heap s (s.setMem (w6Addr heap off) v) P :=
  fun a ha => getMem_setMem_ne s (w6Addr heap off) a v (ha off hoff hal hp)

theorem setMem_ctrl {heap idx : Nat} {s : State} {v : Word} {P : Nat → Prop}
    (hidx : idx < 64) (hp : P (idx * 8)) :
    W6OnlyWrites heap s (s.setMem (w6CtrlAddr heap idx) v) P := by
  rw [w6CtrlAddr_eq]
  exact setMem_w6 (by have := w6_extra_bytes_val; omega) (by omega) hp

theorem read_w6 {heap off : Nat} {s t : State} {P : Nat → Prop}
    (h : W6OnlyWrites heap s t P) (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hal : off % 8 = 0)
    (hnp : ¬ P off) (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
  h (w6Addr heap off) fun off' hoff' _ hp' =>
    w6Addr_ne_of_off_ne hoff hoff' (fun heq => hnp (heq ▸ hp')) hspace

theorem read_ctrl {heap idx : Nat} {s t : State} {P : Nat → Prop}
    (h : W6OnlyWrites heap s t P) (hidx : idx < 64) (hnp : ¬ P (idx * 8))
    (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    t.getMem (w6CtrlAddr heap idx) = s.getMem (w6CtrlAddr heap idx) := by
  rw [w6CtrlAddr_eq]
  exact read_w6 h (by have := w6_extra_bytes_val; omega) (by omega) hnp hspace

theorem read_slot {heap slot : Nat} {s t : State} {P : Nat → Prop}
    (h : W6OnlyWrites heap s t P) (hslot : slot < 64) (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot) :=
  h (slotAddress heap slot) fun off hoff _ _ => (w6Addr_ne_slot hoff hslot hspace).symm

theorem realizes {heap : Nat} {s t : State} {values : Heap} {P : Nat → Prop}
    (h : W6OnlyWrites heap s t P) (hreal : Realizes s heap values)
    (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    Realizes t heap values := by
  have htot : w6TotalScratchBytes = W6_BASE_OFF + W6_EXTRA_BYTES := rfl
  have hsc : heap + scratchBytes ≤ 2 ^ 64 := by unfold W6_BASE_OFF at htot; omega
  have hbase : W6_BASE_OFF = scratchBytes := rfl
  intro cell placed
  have hne : ∀ idx, idx < cell.kind.capacity + 2 →
      ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 → P off → cell.wordAddress heap idx ≠ w6Addr heap off := by
    intro idx hidx off hoff _ _ heq
    have hn := cell.word_nat heap placed hsc idx hidx
    have hb := cell.bounds placed
    have hto := congrArg BitVec.toNat heq
    rw [hn] at hto
    have haddr_ge : heap + scratchBytes ≤ (w6Addr heap off).toNat := by
      unfold w6Addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    unfold CellLayout64.Cell.finish CellLayout64.Kind.stride at hb
    omega
  have heq_w : ∀ idx, idx < cell.kind.capacity + 2 → t.getMem (cell.wordAddress heap idx) = s.getMem (cell.wordAddress heap idx) :=
    fun idx hidx => h _ (hne idx hidx)
  have hcell := hreal cell placed
  have hlen_eq : t.getMem (cell.pointer heap - 16) = s.getMem (cell.pointer heap - 16) := by
    have h0 : cell.pointer heap - 16 = cell.wordAddress heap 0 := by
      rw [← cell.word_header]; simp [Digit32MemorySplice.atOffset]
    rw [h0]; exact heq_w 0 (by omega)
  have hsgn_eq : t.getMem (cell.pointer heap - 8) = s.getMem (cell.pointer heap - 8) := by
    have ha1 : cell.pointer heap - 8 = cell.wordAddress heap 1 := by
      rw [← cell.word_header, Digit32MemorySplice.atOffset, cell.header_pointer, Cell.pointer]
      apply BitVec.eq_of_toNat_eq
      have hb := cell.bounds placed; unfold CellLayout64.Cell.finish CellLayout64.Kind.stride at hb
      have hcap : 1 ≤ cell.kind.capacity := lt_of_lt_of_le hcell.1.positive hcell.1.fits
      simp [BitVec.toNat_sub, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : heap + cell.offset + 16 < 2 ^ 64)]; omega
    rw [ha1]; exact heq_w 1 (by omega)
  have hused_eq : Digit32Cell.usedLength t (cell.pointer heap) = Digit32Cell.usedLength s (cell.pointer heap) := by
    unfold Digit32Cell.usedLength; rw [hlen_eq]
  have hsgn_b : Digit32Cell.sign t (cell.pointer heap) = Digit32Cell.sign s (cell.pointer heap) := by
    unfold Digit32Cell.sign; rw [hsgn_eq]
  have hdig_eq : ∀ i, i < cell.kind.capacity →
      t.getMem (cell.pointer heap + BitVec.ofNat 64 (8 * i)) = s.getMem (cell.pointer heap + BitVec.ofNat 64 (8 * i)) := fun i hi => by
    have hwd := cell.word_digit heap i
    have h1 : cell.pointer heap + BitVec.ofNat 64 (8 * i) = cell.wordAddress heap (i + 2) := by
      simpa only [Digit32MemorySplice.atOffset, Nat.mul_comm 8 i] using hwd
    rw [h1]; exact heq_w (i + 2) (by omega)
  have hread_eq : ∀ c baseOff, baseOff + c ≤ cell.kind.capacity →
      t.readWords (cell.pointer heap + BitVec.ofNat 64 (8 * baseOff)) c =
      s.readWords (cell.pointer heap + BitVec.ofNat 64 (8 * baseOff)) c := by
    intro c
    induction c with
    | zero => intro _ _; rfl
    | succ c ih =>
      intro baseOff hle
      unfold MachineState.readWords
      rw [hdig_eq baseOff (by omega)]
      congr 1
      have hnxt : cell.pointer heap + BitVec.ofNat 64 (8 * baseOff) + 8 =
          cell.pointer heap + BitVec.ofNat 64 (8 * (baseOff + 1)) := by
        rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
        have hmul : 8 * baseOff + 8 = 8 * (baseOff + 1) := by omega
        rw [hmul]
      rw [hnxt]; exact ih (baseOff + 1) (by omega)
  have hws_eq : Digit32Cell.words t (cell.pointer heap) = Digit32Cell.words s (cell.pointer heap) := by
    unfold Digit32Cell.words; rw [hused_eq]
    have h0 : cell.pointer heap = cell.pointer heap + BitVec.ofNat 64 (8 * 0) := by simp
    conv_lhs => rw [h0]
    conv_rhs => rw [h0]
    exact hread_eq _ 0 (by simpa using hcell.1.fits)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hused_eq]; exact hcell.1.positive
  · rw [hused_eq]; exact hcell.1.fits
  · rw [hws_eq]; exact hcell.1.digits
  · rw [hws_eq]; exact hcell.1.canonical
  · rw [hsgn_eq]; exact hcell.1.signBit
  · unfold CellHeap64.value Digit32Cell.value; rw [hsgn_b, hws_eq]; exact hcell.2

end W6OnlyWrites

/-! ## Section 1: `W6CEValid`, `cePackedTable_bounds`, `unpackB56Val`, and `f64Val_lt_iff` -/

/-- The precomputed Cohn–Elkies packed-float table at `W6_CE_OFF + r * 8` (`1 ≤ r ≤ beta`). -/
def W6CEValid (s : State) (heap beta : Nat) : Prop :=
  ∀ r, 1 ≤ r → r ≤ beta → s.getMem (w6CEAddr heap r) = BitVec.ofNat 64 (cePackedTable.getD r 0)

private def checkCeOne (r : Nat) : Bool :=
  let w := cePackedTable.getD r 0
  let man := (w >>> 8) <<< 8
  let eb := w &&& 0xff
  let g := gammaBarCENum180 r
  if decide (w < 2 ^ 64) && decide (2 ^ 63 ≤ man) && decide (man < 2 ^ 64) &&
     decide (64 ≤ eb) && decide (eb ≤ 70) then
    let sh := 128 - eb
    let lhs := 4503599627370496 * man * 100000 * 16777216
    let rhs := g * 16785409 * (1 <<< sh)
    decide (4503599627370495 * rhs ≤ lhs) && decide (lhs ≤ 4503599627370497 * rhs)
  else false

private theorem checkCeAll_true : (List.range' 1 180).all checkCeOne = true := by decide

private def checkGammaMono : Bool :=
  (List.range' 1 179).all fun r => decide (gammaBarCENum180 r ≤ gammaBarCENum180 (r + 1))

private theorem checkGammaMono_true : checkGammaMono = true := by decide

theorem prep_gammaBarRatCE180_mono {r : Nat} (hr1 : 1 ≤ r) (hr2 : r < 180) :
    ((gammaBarRatCE180 r : Rat) : ℝ) ≤ ((gammaBarRatCE180 (r + 1) : Rat) : ℝ) := by
  have hmem : r ∈ List.range' 1 179 := by rw [List.mem_range']; exact ⟨r - 1, by omega, by omega⟩
  have hle : gammaBarCENum180 r ≤ gammaBarCENum180 (r + 1) :=
    of_decide_eq_true (List.all_eq_true.mp checkGammaMono_true r hmem)
  have h1 : ((gammaBarRatCE180 r : Rat) : ℝ) = (gammaBarCENum180 r : ℝ) / 100000 := by
    unfold gammaBarRatCE180; push_cast; rfl
  have h2 : ((gammaBarRatCE180 (r + 1) : Rat) : ℝ) = (gammaBarCENum180 (r + 1) : ℝ) / 100000 := by
    unfold gammaBarRatCE180; push_cast; rfl
  rw [h1, h2]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)

theorem prep_gammaBarRatCE180_ge_one {r : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ 180) :
    (1 : ℝ) ≤ ((gammaBarRatCE180 r : Rat) : ℝ) := by
  have h1 : ((gammaBarRatCE180 1 : Rat) : ℝ) = 1 := by
    have h100 : gammaBarCENum180 1 = 100000 := by decide
    unfold gammaBarRatCE180; rw [h100]; norm_num
  have hrec : ∀ k, k ≤ 179 → ((gammaBarRatCE180 1 : Rat) : ℝ) ≤ ((gammaBarRatCE180 (1 + k) : Rat) : ℝ) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (by simpa [Nat.add_assoc] using prep_gammaBarRatCE180_mono (r := 1 + k) (by omega) (by omega))
  have := hrec (r - 1) (by omega)
  rwa [show 1 + (r - 1) = r by omega, h1] at this

/-- Exact unpacked mantissa & exponent bounds for `cePackedTable[r]` (`1 ≤ r ≤ 160`). -/
theorem cePackedTable_bounds {r : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ 180) :
    let w : Word := BitVec.ofNat 64 (cePackedTable.getD r 0)
    let m : Word := (w >>> 8) <<< 8
    let e : Word := (w &&& signExtend12 (BitVec.ofNat 12 255)) + signExtend12 (BitVec.ofNat 12 3968)
    let target : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 r : Rat) : ℝ)
    2 ^ 63 ≤ m.toNat ∧
    |e.toInt| ≤ 64 ∧
    (1 - (2 : ℝ) ^ (-52 : Int)) * target ≤ f64Val m e ∧
    f64Val m e ≤ (1 + (2 : ℝ) ^ (-52 : Int)) * target := by
  intro w m e target
  have hmem : r ∈ List.range' 1 180 := by rw [List.mem_range']; exact ⟨r - 1, by omega, by omega⟩
  have hchk := List.all_eq_true.mp checkCeAll_true r hmem
  unfold checkCeOne at hchk
  set wn := cePackedTable.getD r 0
  set man := (wn >>> 8) <<< 8
  set eb := wn &&& 0xff
  set g := gammaBarCENum180 r
  dsimp only at hchk
  split_ifs at hchk with hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond hchk
  obtain ⟨⟨⟨⟨hw_lt, hman_lo⟩, hman_hi⟩, heb_lo⟩, heb_hi⟩ := hcond
  obtain ⟨hlo_n, hhi_n⟩ := hchk
  set sh := 128 - eb
  have hm_nat : m.toNat = man := by
    dsimp only [m, w, man]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
    have h1 : (wn >>> 8) <<< 8 < 2 ^ 64 := hman_hi
    exact Nat.mod_eq_of_lt h1
  have he_int : e.toInt = -(sh : Int) := by
    dsimp only [e, w]
    have h255 : (signExtend12 (BitVec.ofNat 12 255)).toNat = 255 := by decide
    have hm128 : (signExtend12 (BitVec.ofNat 12 3968)).toInt = -128 := by decide
    have hand : (BitVec.ofNat 64 wn &&& signExtend12 (BitVec.ofNat 12 255)).toNat = eb := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt, h255]
    have hand_int : (BitVec.ofNat 64 wn &&& signExtend12 (BitVec.ofNat 12 255)).toInt = (eb : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, hand, if_pos (by omega)]
    rw [BitVec.toInt_add, hand_int, hm128, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    omega
  have hval : f64Val m e = (man : ℝ) / ((2 ^ sh : Nat) : ℝ) := by
    unfold f64Val; rw [hm_nat, he_int, zpow_neg, zpow_natCast, div_eq_mul_inv]; push_cast; rfl
  have htarget : target = ((g : ℝ) * 16785409) / (100000 * 16777216) := by
    dsimp only [target]; unfold gammaBarRatCE180; push_cast; ring
  have hsh_eq : (1 <<< sh) = 2 ^ sh := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hsh_eq] at hlo_n hhi_n
  have hlo_r : (4503599627370495 : ℝ) * ((g : ℝ) * 16785409 * ((2 ^ sh : Nat) : ℝ)) ≤
      (4503599627370496 : ℝ) * (man : ℝ) * 100000 * 16777216 := by exact_mod_cast hlo_n
  have hhi_r : (4503599627370496 : ℝ) * (man : ℝ) * 100000 * 16777216 ≤
      (4503599627370497 : ℝ) * ((g : ℝ) * 16785409 * ((2 ^ sh : Nat) : ℝ)) := by exact_mod_cast hhi_n
  have hpow_pos : (0 : ℝ) < ((2 ^ sh : Nat) : ℝ) := by positivity
  have h252 : (2 : ℝ) ^ (-52 : Int) = 1 / 4503599627370496 := by
    have hnat : ((2 : Nat) ^ 52 : ℝ) = (4503599627370496 : ℝ) := by
      exact_mod_cast (show (2 : Nat) ^ 52 = 4503599627370496 by decide)
    rw [zpow_neg, show (52 : Int) = (52 : Nat) from rfl, zpow_natCast, one_div]
    exact congrArg Inv.inv (by simpa using hnat)
  refine ⟨by rw [hm_nat]; exact hman_lo, by rw [he_int, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; omega, ?_, ?_⟩
  · rw [hval, htarget, h252, le_div_iff₀ hpow_pos]
    have hsub : (1 : ℝ) - 1 / 4503599627370496 = 4503599627370495 / 4503599627370496 := by norm_num
    rw [hsub, div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : (4503599627370495 : ℝ) * ((g : ℝ) * 16785409) * ((2 ^ sh : Nat) : ℝ) =
        (4503599627370495 : ℝ) * ((g : ℝ) * 16785409 * ((2 ^ sh : Nat) : ℝ)) := mul_assoc _ _ _
    have h2 : (man : ℝ) * (4503599627370496 * (100000 * 16777216)) =
        (4503599627370496 : ℝ) * (man : ℝ) * 100000 * 16777216 := by
      generalize (4503599627370496 : ℝ) = C; ring
    rw [h1, h2]; exact hlo_r
  · rw [hval, htarget, h252, div_le_iff₀ hpow_pos]
    have hadd : (1 : ℝ) + 1 / 4503599627370496 = 4503599627370497 / 4503599627370496 := by norm_num
    rw [hadd, div_mul_div_comm, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 : (man : ℝ) * (4503599627370496 * (100000 * 16777216)) =
        (4503599627370496 : ℝ) * (man : ℝ) * 100000 * 16777216 := by
      generalize (4503599627370496 : ℝ) = C; ring
    have h2 : (4503599627370497 : ℝ) * ((g : ℝ) * 16785409) * ((2 ^ sh : Nat) : ℝ) =
        (4503599627370497 : ℝ) * ((g : ℝ) * 16785409 * ((2 ^ sh : Nat) : ℝ)) := mul_assoc _ _ _
    rw [h1, h2]; exact hhi_r

/-- Unpacked exponent `B_e ∈ [-128, 127]` of a packed 56-bit float `B[i]`. -/
def unpackB56Exp (w : Word) : Int :=
  ((w &&& signExtend12 (BitVec.ofNat 12 255)) + signExtend12 (BitVec.ofNat 12 3968)).toInt

/-- Unpacked real value `(B_m / 2^{63}) * 2^{B_e}` of a packed 56-bit float `B[i]`. -/
noncomputable def unpackB56Val (w : Word) : ℝ :=
  if w = 0#64 then 0
  else (((w >>> 8) <<< 8).toNat : ℝ) * (2 : ℝ) ^ (unpackB56Exp w - 63)

/-- Packing a normalized `(m, e)` with `2^63 ≤ m` and `-127 ≤ e ≤ 127` recovers `e` exactly
and `m` to `< 2^{-55}` relative error! -/
theorem packB56_spec (m e : Word) (hm : 2 ^ 63 ≤ m.toNat) (he_lo : -127 ≤ e.toInt) (he_hi : e.toInt ≤ 127) :
    let w : Word := ((m >>> 8) <<< 8) ||| ((e + signExtend12 (BitVec.ofNat 12 128)) &&& signExtend12 (BitVec.ofNat 12 255))
    w ≠ 0#64 ∧
    unpackB56Exp w = e.toInt ∧
    (1 - (2 : ℝ) ^ (-55 : Int)) * ((m.toNat : ℝ) * (2 : ℝ) ^ (e.toInt - 63)) ≤ unpackB56Val w ∧
    unpackB56Val w ≤ (m.toNat : ℝ) * (2 : ℝ) ^ (e.toInt - 63) ∧
    2 ^ 63 ≤ ((w >>> 8) <<< 8).toNat := by
  intro w
  set hi := (m >>> 8) <<< 8
  set eb := (e + signExtend12 (BitVec.ofNat 12 128)) &&& signExtend12 (BitVec.ofNat 12 255)
  have h128 : (signExtend12 (BitVec.ofNat 12 128)).toInt = 128 := by decide
  have hm128 : (signExtend12 (BitVec.ofNat 12 3968)).toInt = -128 := by decide
  have h255 : (signExtend12 (BitVec.ofNat 12 255)).toNat = 255 := by decide
  have heb_nat : eb.toNat = (e.toInt + 128).toNat := by
    have hadd : (e + signExtend12 (BitVec.ofNat 12 128)).toInt = e.toInt + 128 := by
      rw [BitVec.toInt_add, h128, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    have hadd_nat : (e + signExtend12 (BitVec.ofNat 12 128)).toNat = (e.toInt + 128).toNat := by
      rw [BitVec.toInt_eq_toNat_cond] at hadd
      have hlt := (e + signExtend12 (BitVec.ofNat 12 128)).isLt
      split_ifs at hadd <;> omega
    dsimp only [eb]
    rw [BitVec.toNat_and, hadd_nat, h255]
    have hlt256 : (e.toInt + 128).toNat < 256 := by omega
    exact Nat.and_two_pow_sub_one_eq_mod _ 8 |>.trans (Nat.mod_eq_of_lt hlt256)
  have heb_lt : eb.toNat < 256 := by omega
  have hhi_nat : hi.toNat = (m.toNat / 256) * 256 := by
    dsimp only [hi]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hmlt := m.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hhi_ge : 2 ^ 63 ≤ hi.toNat := by omega
  have hdisj : hi &&& eb = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h8 : i < 8
    · dsimp only [hi]; rw [BitVec.getLsbD_shiftLeft]; simp [show ¬ 8 ≤ i by omega]
    · have : eb.getLsbD i = false := by
        change eb.toNat.testBit i = false
        have h8i : 8 ≤ i := by omega
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le heb_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h8i))
      rw [this]; simp
  have hw_nat : w.toNat = hi.toNat + eb.toNat := word_or_disjoint_toNat hdisj
  have hw_ne0 : w ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0; rw [hw_nat, BitVec.toNat_zero] at this; omega
  have hw_hi : ((w >>> 8) <<< 8) = hi := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hw_nat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hdiv : (hi.toNat + eb.toNat) / 256 = m.toNat / 256 := by omega
    rw [hdiv, hhi_nat]
    have hmlt := m.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hw_eb : (w &&& signExtend12 (BitVec.ofNat 12 255)) = eb := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hw_nat, h255, Nat.and_two_pow_sub_one_eq_mod _ 8]
    have hmod : (hi.toNat + eb.toNat) % 256 = eb.toNat := by omega
    exact hmod
  have hexp : unpackB56Exp w = e.toInt := by
    unfold unpackB56Exp; rw [hw_eb]
    have heb_int : eb.toInt = (eb.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
    rw [BitVec.toInt_add, heb_int, hm128, heb_nat, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    omega
  have hval : unpackB56Val w = (hi.toNat : ℝ) * (2 : ℝ) ^ (e.toInt - 63) := by
    unfold unpackB56Val; rw [if_neg hw_ne0, hw_hi, hexp]
  have hhi_lo_r : (1 - (2 : ℝ) ^ (-55 : Int)) * (m.toNat : ℝ) ≤ (hi.toNat : ℝ) := by
    have hdiff : m.toNat ≤ hi.toNat + 255 := by omega
    have hge_r : (2 : ℝ) ^ 63 ≤ (m.toNat : ℝ) := by exact_mod_cast hm
    have hd_r : (m.toNat : ℝ) ≤ (hi.toNat : ℝ) + 255 := by exact_mod_cast hdiff
    have h255 : (255 : ℝ) ≤ (2 : ℝ) ^ (-55 : Int) * (2 : ℝ) ^ 63 := by
      rw [← zpow_natCast (2 : ℝ) 63, ← zpow_add₀ (by norm_num)]; norm_num
    have h255m : (255 : ℝ) ≤ (2 : ℝ) ^ (-55 : Int) * (m.toNat : ℝ) :=
      h255.trans (mul_le_mul_of_nonneg_left hge_r (two_zpow_nonneg (-55)))
    linarith only [hd_r, h255m]
  have hhi_hi_r : (hi.toNat : ℝ) ≤ (m.toNat : ℝ) := by exact_mod_cast (show hi.toNat ≤ m.toNat by omega)
  have hp2 : (0 : ℝ) ≤ (2 : ℝ) ^ (e.toInt - 63) := by positivity
  refine ⟨hw_ne0, hexp, ?_, ?_, by rw [hw_hi]; exact hhi_ge⟩
  · rw [hval, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hhi_lo_r hp2
  · rw [hval]; exact mul_le_mul_of_nonneg_right hhi_hi_r hp2

/-- Exact lexicographic ordering of normalized `f64` floats (`m ∈ [2^63, 2^64)`). -/
theorem f64Val_lt_iff {m1 e1 m2 e2 : Word} (hm1 : 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ^ 63 ≤ m2.toNat) :
    f64Val m1 e1 < f64Val m2 e2 ↔ (e1.toInt < e2.toInt ∨ (e1.toInt = e2.toInt ∧ m1.toNat < m2.toNat)) := by
  unfold f64Val
  have h1lo : (2 : ℝ) ^ 63 ≤ (m1.toNat : ℝ) := by exact_mod_cast hm1
  have h1hi : (m1.toNat : ℝ) < (2 : ℝ) ^ 64 := by exact_mod_cast m1.isLt
  have h2lo : (2 : ℝ) ^ 63 ≤ (m2.toNat : ℝ) := by exact_mod_cast hm2
  have h2hi : (m2.toNat : ℝ) < (2 : ℝ) ^ 64 := by exact_mod_cast m2.isLt
  constructor
  · intro hlt
    rcases lt_trichotomy e1.toInt e2.toInt with h | h | h
    · exact Or.inl h
    · rw [h] at hlt
      have hpos : (0 : ℝ) < (2 : ℝ) ^ e2.toInt := by positivity
      have hm : (m1.toNat : ℝ) < (m2.toNat : ℝ) := lt_of_mul_lt_mul_right hlt hpos.le
      exact Or.inr ⟨h, by exact_mod_cast hm⟩
    · exfalso
      have he : e2.toInt + 1 ≤ e1.toInt := by omega
      have hp : (2 : ℝ) ^ (e2.toInt + 1) ≤ (2 : ℝ) ^ e1.toInt :=
        zpow_le_zpow_right₀ (by norm_num) he
      have h2p : (2 : ℝ) ^ (e2.toInt + 1) = 2 * (2 : ℝ) ^ e2.toInt := by
        rw [zpow_add_one₀ (by norm_num)]; ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ e2.toInt := by positivity
      have hlt2 : (m2.toNat : ℝ) * (2 : ℝ) ^ e2.toInt < (2 : ℝ) ^ 64 * (2 : ℝ) ^ e2.toInt :=
        mul_lt_mul_of_pos_right h2hi hpos
      have hpow64 : (2 : ℝ) ^ 64 * (2 : ℝ) ^ e2.toInt = (2 : ℝ) ^ 63 * (2 : ℝ) ^ (e2.toInt + 1) := by
        rw [h2p, show (2 : ℝ) ^ 64 = (2 : ℝ) ^ 63 * 2 from by rw [← pow_succ]]; ring
      have hge1 : (2 : ℝ) ^ 63 * (2 : ℝ) ^ (e2.toInt + 1) ≤ (m1.toNat : ℝ) * (2 : ℝ) ^ e1.toInt :=
        mul_le_mul h1lo hp (by positivity) (by positivity)
      linarith only [hlt, hlt2, hpow64, hge1]
  · rintro (h | ⟨he, hm⟩)
    · have hle : e1.toInt + 1 ≤ e2.toInt := by omega
      have hp : (2 : ℝ) ^ (e1.toInt + 1) ≤ (2 : ℝ) ^ e2.toInt :=
        zpow_le_zpow_right₀ (by norm_num) hle
      have h2p : (2 : ℝ) ^ (e1.toInt + 1) = 2 * (2 : ℝ) ^ e1.toInt := by
        rw [zpow_add_one₀ (by norm_num)]; ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ e1.toInt := by positivity
      have hlt1 : (m1.toNat : ℝ) * (2 : ℝ) ^ e1.toInt < (2 : ℝ) ^ 64 * (2 : ℝ) ^ e1.toInt :=
        mul_lt_mul_of_pos_right h1hi hpos
      have hpow64 : (2 : ℝ) ^ 64 * (2 : ℝ) ^ e1.toInt = (2 : ℝ) ^ 63 * (2 : ℝ) ^ (e1.toInt + 1) := by
        rw [h2p, show (2 : ℝ) ^ 64 = (2 : ℝ) ^ 63 * 2 from by rw [← pow_succ]]; ring
      have hge2 : (2 : ℝ) ^ 63 * (2 : ℝ) ^ (e1.toInt + 1) ≤ (m2.toNat : ℝ) * (2 : ℝ) ^ e2.toInt :=
        mul_le_mul h2lo hp (by positivity) (by positivity)
      linarith only [hlt1, hpow64, hge2]
    · rw [he]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) (by positivity)

/-! ## Section 2: Ratio Division, LLL Dynamic-Range Bounds, and Q126 `μ` Accuracy -/

private theorem int_bmod_small {a : Int} (h1 : -2 ^ 30 ≤ a) (h2 : a ≤ 2 ^ 30) :
    a.bmod (2 ^ 64) = a :=
  Int.bmod_eq_of_le_mul_two (by omega) (by omega)

private theorem int_bmod_neg_half {n : Nat} (hn : n < 2 ^ 63) :
    (0 - (n : Int)).bmod (2 ^ 64) = -(n : Int) := by
  rw [Int.bmod_eq_of_le_mul_two (by omega) (by omega)]; ring

private theorem int_bmod_neg_half_sub1 {n : Nat} (hn : n < 2 ^ 63) :
    (-(n : Int) - 1).bmod (2 ^ 64) = -(n : Int) - 1 :=
  Int.bmod_eq_of_le_mul_two (by omega) (by omega)

private theorem u128_cast_bounds (hi lo : Word) :
    (hi.toNat : ℝ) * (2 : ℝ) ^ 64 ≤ (u128 hi lo : ℝ) ∧
    (u128 hi lo : ℝ) ≤ ((hi.toNat : ℝ) + 1) * (2 : ℝ) ^ 64 := by
  have hlo_lt : lo.toNat < 2 ^ 64 := lo.isLt
  have h1 : hi.toNat * 2 ^ 64 ≤ u128 hi lo := by unfold u128; exact Nat.le_add_right _ _
  have h2 : u128 hi lo ≤ (hi.toNat + 1) * 2 ^ 64 := by
    unfold u128; rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left (Nat.le_of_lt hlo_lt) _
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Normalized 64-bit float accuracy after `extract_top192(N)`, `extract_top192(D)`,
`div192_to_128(N, D)`, and optional 1-bit left normalization (`e = (e_N - e_D) - 63 - shift`). -/
theorem w6_det_ratio_f64_bounds {N_val D_val : ℝ} (hN : 0 < N_val) (hD : 0 < D_val)
    {n2 n1 n0 en d2 d1 d0 ed q_hi q_lo : Word}
    (hn2 : 2 ^ 63 ≤ n2.toNat) (hd2 : 2 ^ 63 ≤ d2.toNat)
    (hen : |en.toInt| ≤ 2 ^ 25) (hed : |ed.toInt| ≤ 2 ^ 25)
    (hN_lo : (1 - (2 : ℝ) ^ (-160 : Int)) * N_val ≤ (u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt)
    (hN_hi : (u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt ≤ N_val)
    (hD_lo : (1 - (2 : ℝ) ^ (-160 : Int)) * D_val ≤ (u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt)
    (hD_hi : (u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt ≤ D_val)
    (hq_lo : 2 ^ 126 ≤ u128 q_hi q_lo)
    (hq_lb : (2 : ℝ) ^ 127 * (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ) - 2 ≤ (u128 q_hi q_lo : ℝ))
    (hq_ub : (u128 q_hi q_lo : ℝ) ≤ (2 : ℝ) ^ 127 * (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) :
    let e0 := (en - ed) + signExtend12 (BitVec.ofNat 12 4033)
    let m := if BitVec.slt q_hi 0#64 then q_hi else q_hi <<< 1
    let e := if BitVec.slt q_hi 0#64 then e0 else e0 + signExtend12 (BitVec.ofNat 12 4095)
    2 ^ 63 ≤ m.toNat ∧
    |e.toInt| ≤ 2 ^ 27 ∧
    (1 - (2 : ℝ) ^ (-61 : Int)) * (N_val / D_val) ≤ f64Val m e ∧
    f64Val m e ≤ (1 + (2 : ℝ) ^ (-159 : Int)) * (N_val / D_val) := by
  intro e0 m e
  have hqh_lo : 2 ^ 62 ≤ q_hi.toNat := by
    unfold u128 at hq_lo; have := q_lo.isLt; omega
  have hqh_lt := q_hi.isLt
  have hql_lt := q_lo.isLt
  have hm63 : (signExtend12 (BitVec.ofNat 12 4033)).toInt = -63 := by decide
  have hm1 : (signExtend12 (BitVec.ofNat 12 4095)).toInt = -1 := by decide
  have hen_b := abs_le.mp hen; have hed_b := abs_le.mp hed
  have hed_diff : (en - ed).toInt = en.toInt - ed.toInt := by
    rw [BitVec.toInt_sub, int_bmod_small (by linarith only [hen_b.1, hed_b.2]) (by linarith only [hen_b.2, hed_b.1])]
  have he0_int : e0.toInt = en.toInt - ed.toInt - 63 := by
    dsimp only [e0]
    rw [BitVec.toInt_add, hed_diff, hm63, int_bmod_small (by linarith only [hen_b.1, hed_b.2]) (by linarith only [hen_b.2, hed_b.1])]
    ring
  have hm_ge : 2 ^ 63 ≤ m.toNat := by
    dsimp only [m]
    by_cases hneg : BitVec.slt q_hi 0#64 = true
    · rw [if_pos hneg]; exact (word_slt_zero_iff q_hi).mp hneg
    · have hf : BitVec.slt q_hi 0#64 = false := Bool.eq_false_iff.mpr hneg
      have hlt63 := (word_slt_zero_false_iff q_hi).mp hf
      rw [if_neg hneg, word_shl1_toNat, Nat.mod_eq_of_lt (by omega)]; omega
  have he_bd : |e.toInt| ≤ 2 ^ 27 := by
    dsimp only [e]
    by_cases hneg : BitVec.slt q_hi 0#64 = true
    · rw [if_pos hneg, he0_int, abs_le]
      constructor <;> linarith only [hen_b.1, hen_b.2, hed_b.1, hed_b.2]
    · rw [if_neg hneg, BitVec.toInt_add, he0_int, hm1,
        int_bmod_small (by linarith only [hen_b.1, hed_b.2]) (by linarith only [hen_b.2, hed_b.1]), abs_le]
      constructor <;> linarith only [hen_b.1, hen_b.2, hed_b.1, hed_b.2]
  have hval_eq : f64Val m e = (q_hi.toNat : ℝ) * (2 : ℝ) ^ (en.toInt - ed.toInt - 63) := by
    unfold f64Val; dsimp only [m, e]
    by_cases hneg : BitVec.slt q_hi 0#64 = true
    · rw [if_pos hneg, if_pos hneg, he0_int]
    · have hf : BitVec.slt q_hi 0#64 = false := Bool.eq_false_iff.mpr hneg
      have hlt63 := (word_slt_zero_false_iff q_hi).mp hf
      rw [if_neg hneg, if_neg hneg, word_shl1_toNat, Nat.mod_eq_of_lt (by omega),
        BitVec.toInt_add, he0_int, hm1, int_bmod_small (by linarith only [hen_b.1, hed_b.2]) (by linarith only [hen_b.2, hed_b.1])]
      push_cast
      rw [show en.toInt - ed.toInt - 63 + -1 = (en.toInt - ed.toInt - 63) - 1 by ring,
        zpow_sub_one₀ (by norm_num)]
      ring
  have hU_lo : (q_hi.toNat : ℝ) * 2 ^ 64 ≤ (u128 q_hi q_lo : ℝ) := (u128_cast_bounds q_hi q_lo).1
  have hU_hi : (u128 q_hi q_lo : ℝ) ≤ ((q_hi.toNat : ℝ) + 1) * 2 ^ 64 := (u128_cast_bounds q_hi q_lo).2
  have hN192_pos : (0 : ℝ) < (u192 n2 n1 n0 : ℝ) := by
    unfold u192; exact_mod_cast (show 0 < n2.toNat * 2 ^ 128 + n1.toNat * 2 ^ 64 + n0.toNat by omega)
  have hD192_pos : (0 : ℝ) < (u192 d2 d1 d0 : ℝ) := by
    unfold u192; exact_mod_cast (show 0 < d2.toNat * 2 ^ 128 + d1.toNat * 2 ^ 64 + d0.toNat by omega)
  have hND_ratio_lo : (1 - (2 : ℝ) ^ (-160 : Int)) * (N_val / D_val) ≤
      ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt) := by
    rw [zpow_sub₀ (by norm_num)]
    have : ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * ((2 : ℝ) ^ en.toInt / (2 : ℝ) ^ ed.toInt) =
        ((u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt) / ((u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt) := by ring
    rw [this]
    have h1 : (1 - (2 : ℝ) ^ (-160 : Int)) * N_val / D_val ≤
        ((u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt) / D_val :=
      div_le_div_of_nonneg_right hN_lo hD.le
    have h2 : ((u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt) / D_val ≤
        ((u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt) / ((u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hD_hi
    rw [← mul_div_assoc]; exact h1.trans h2
  have hND_ratio_hi : ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt) ≤
      (1 + (2 : ℝ) ^ (-159 : Int)) * (N_val / D_val) := by
    rw [zpow_sub₀ (by norm_num)]
    have : ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * ((2 : ℝ) ^ en.toInt / (2 : ℝ) ^ ed.toInt) =
        ((u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt) / ((u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt) := by ring
    rw [this]
    have h1 : ((u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt) / ((u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt) ≤
        N_val / ((1 - (2 : ℝ) ^ (-160 : Int)) * D_val) :=
      div_le_div₀ hN.le hN_hi (by positivity) hD_lo
    have hinv : 1 / (1 - (2 : ℝ) ^ (-160 : Int)) ≤ 1 + (2 : ℝ) ^ (-159 : Int) :=
      one_div_one_sub_two_zpow (by decide)
    have hrew : N_val / ((1 - (2 : ℝ) ^ (-160 : Int)) * D_val) = (1 / (1 - (2 : ℝ) ^ (-160 : Int))) * (N_val / D_val) := by
      rw [one_div_mul_eq_div, div_div, mul_comm D_val]
    rw [hrew] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hinv (div_nonneg hN.le hD.le))
  have hp_sub : (2 : ℝ) ^ (en.toInt - ed.toInt - 63) = (2 : ℝ) ^ (en.toInt - ed.toInt) / (2 : ℝ) ^ 63 := by
    rw [zpow_sub₀ (by norm_num), show (63 : Int) = (63 : Nat) from rfl, zpow_natCast]
  have hval_hi : f64Val m e ≤ (1 + (2 : ℝ) ^ (-159 : Int)) * (N_val / D_val) := by
    rw [hval_eq, hp_sub]
    have h1 : (q_hi.toNat : ℝ) / (2 : ℝ) ^ 63 ≤ (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ) := by
      have hle : (q_hi.toNat : ℝ) * (2 : ℝ) ^ 64 ≤ (2 : ℝ) ^ 127 * ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) := by
        simpa [mul_div_assoc] using hU_lo.trans hq_ub
      have hpow : (2 : ℝ) ^ 127 = (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 := by rw [← pow_add]
      rw [div_le_iff₀ (by positivity)]
      rw [hpow] at hle
      have hle' : (q_hi.toNat : ℝ) * (2 : ℝ) ^ 64 ≤
          ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 := by
        have hcomm : (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 * ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) =
            ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 := by
          rw [mul_comm ((2 : ℝ) ^ 63 * (2 : ℝ) ^ 64), mul_assoc]
        rwa [← hcomm]
      exact le_of_mul_le_mul_right hle' (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)
    have h2 : (q_hi.toNat : ℝ) * ((2 : ℝ) ^ (en.toInt - ed.toInt) / (2 : ℝ) ^ 63) ≤
        ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt) := by
      have hp : (0 : ℝ) < (2 : ℝ) ^ (en.toInt - ed.toInt) := by positivity
      have := mul_le_mul_of_nonneg_right h1 hp.le
      rwa [div_mul_eq_mul_div, mul_div_assoc] at this
    exact h2.trans hND_ratio_hi
  have hval_lo : (1 - (2 : ℝ) ^ (-61 : Int)) * (N_val / D_val) ≤ f64Val m e := by
    rw [hval_eq, hp_sub]
    -- `(q_hi + 1) * 2^64 >= u128 >= 2^127 * (N192/D192) - 2`, and `N192/D192 >= 1/2`!
    have hratio_ge : (1 : ℝ) / 2 ≤ (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hD192_pos, one_mul]
      have hn : (2 : ℝ) ^ 191 ≤ (u192 n2 n1 n0 : ℝ) := by
        unfold u192; exact_mod_cast (show 2 ^ 191 ≤ n2.toNat * 2 ^ 128 + n1.toNat * 2 ^ 64 + n0.toNat by omega)
      have hd : (u192 d2 d1 d0 : ℝ) < (2 : ℝ) ^ 192 := by
        unfold u192; have := d2.isLt; have := d1.isLt; have := d0.isLt
        exact_mod_cast (show d2.toNat * 2 ^ 128 + d1.toNat * 2 ^ 64 + d0.toNat < 2 ^ 192 by omega)
      have h192 : (2 : ℝ) ^ 192 = (2 : ℝ) ^ 191 * 2 := pow_succ (2 : ℝ) 191
      exact hd.le.trans (h192 ▸ mul_le_mul_of_nonneg_right hn (by norm_num))
    have h1 : (1 - (3 : ℝ) / 4 * (2 : ℝ) ^ (-61 : Int)) * ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) ≤
        (q_hi.toNat : ℝ) / (2 : ℝ) ^ 63 := by
      set r := (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)
      have hq : (2 : ℝ) ^ 127 * r - 2 ≤ ((q_hi.toNat : ℝ) + 1) * (2 : ℝ) ^ 64 := by
        simpa [r, mul_div_assoc] using hq_lb.trans hU_hi
      have hpow1 : (2 : ℝ) ^ 127 = (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 := by rw [← pow_add]
      have hpow2 : (3 : ℝ) / 4 * (2 : ℝ) ^ (-61 : Int) * (2 : ℝ) ^ 127 = 3 * (2 : ℝ) ^ 64 := by
        have h66 : (2 : ℝ) ^ (-61 : Int) * (2 : ℝ) ^ 127 = (2 : ℝ) ^ 66 := by
          rw [← zpow_natCast (2 : ℝ) 127, ← zpow_natCast (2 : ℝ) 66, ← zpow_add₀ (by norm_num)]; congr 1
        have h66_eq : (2 : ℝ) ^ 66 = 4 * (2 : ℝ) ^ 64 := by
          rw [show (66 : Nat) = 64 + 2 from rfl, pow_add, mul_comm, show (2 : ℝ) ^ 2 = 4 by norm_num]
        rw [mul_assoc, h66, h66_eq, ← mul_assoc, show (3 : ℝ) / 4 * 4 = 3 by norm_num]
      have h2_le : (2 : ℝ) ^ 64 + 2 ≤ 3 * (2 : ℝ) ^ 64 * r := by
        have h64 : (4 : ℝ) ≤ (2 : ℝ) ^ 64 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hr : 3 * (2 : ℝ) ^ 64 * (1 / 2) ≤ 3 * (2 : ℝ) ^ 64 * r :=
          mul_le_mul_of_nonneg_left hratio_ge (by positivity)
        generalize (2 : ℝ) ^ 64 = p64 at h64 hr ⊢
        linarith only [h64, hr]
      have hmul64 : (1 - (3 : ℝ) / 4 * (2 : ℝ) ^ (-61 : Int)) * r * (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 ≤
          (q_hi.toNat : ℝ) * (2 : ℝ) ^ 64 := by
        generalize (2 : ℝ) ^ (-61 : Int) = e61 at hpow2 ⊢
        generalize (2 : ℝ) ^ 127 = p127 at hpow1 hpow2 hq
        generalize (2 : ℝ) ^ 63 = p63 at hpow1 ⊢
        generalize (2 : ℝ) ^ 64 = p64 at hpow1 hpow2 hq h2_le ⊢
        have hlhs : (1 - (3 : ℝ) / 4 * e61) * r * p63 * p64 = p127 * r - 3 * p64 * r := by
          calc (1 - (3 : ℝ) / 4 * e61) * r * p63 * p64
              = (1 - (3 : ℝ) / 4 * e61) * (p63 * p64) * r := by ring
            _ = (1 - (3 : ℝ) / 4 * e61) * p127 * r := by rw [← hpow1]
            _ = p127 * r - ((3 : ℝ) / 4 * e61 * p127) * r := by ring
            _ = p127 * r - 3 * p64 * r := by rw [hpow2]
        linarith only [hlhs, hq, h2_le]
      rw [le_div_iff₀ (by positivity)]
      exact le_of_mul_le_mul_right hmul64 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)
    have hp : (0 : ℝ) < (2 : ℝ) ^ (en.toInt - ed.toInt) := by positivity
    have h2 : (1 - (3 : ℝ) / 4 * (2 : ℝ) ^ (-61 : Int)) * (((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt)) ≤
        (q_hi.toNat : ℝ) * ((2 : ℝ) ^ (en.toInt - ed.toInt) / (2 : ℝ) ^ 63) := by
      have := mul_le_mul_of_nonneg_right h1 hp.le
      rw [mul_assoc (1 - (3 : ℝ) / 4 * (2 : ℝ) ^ (-61 : Int)), div_mul_eq_mul_div (q_hi.toNat : ℝ), mul_div_assoc (q_hi.toNat : ℝ)] at this
      exact this
    have hcomb : (1 - (2 : ℝ) ^ (-61 : Int)) ≤ (1 - (3 : ℝ) / 4 * (2 : ℝ) ^ (-61 : Int)) * (1 - (2 : ℝ) ^ (-160 : Int)) := by
      have h1 := one_sub_mul_one_sub_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (two_zpow_nonneg (-61))) (two_zpow_nonneg (-160))
      have h2 : (2 : ℝ) ^ (-160 : Int) ≤ (2 : ℝ) ^ (-63 : Int) := two_zpow_le_zpow (by decide)
      have h3 : (2 : ℝ) ^ (-61 : Int) = 4 * (2 : ℝ) ^ (-63 : Int) := by
        rw [show (-61 : Int) = (2 : Int) + -63 from rfl, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (2 : Int) = 4 by norm_num]
      generalize (2 : ℝ) ^ (-61 : Int) = e61 at h1 h3 ⊢
      generalize (2 : ℝ) ^ (-63 : Int) = e63 at h2 h3
      generalize (2 : ℝ) ^ (-160 : Int) = e160 at h1 h2 ⊢
      linarith only [h1, h2, h3]
    have hnd_nn : 0 ≤ N_val / D_val := div_nonneg hN.le hD.le
    have hfac_nn : (0 : ℝ) ≤ 1 - (3 : ℝ) / 4 * (2 : ℝ) ^ (-61 : Int) := by
      have hh := two_zpow_le_half (k := -61) (by decide)
      generalize (2 : ℝ) ^ (-61 : Int) = e61 at hh ⊢
      linarith only [hh]
    calc (1 - (2 : ℝ) ^ (-61 : Int)) * (N_val / D_val)
        ≤ ((1 - (3 : ℝ) / 4 * (2 : ℝ) ^ (-61 : Int)) * (1 - (2 : ℝ) ^ (-160 : Int))) * (N_val / D_val) :=
          mul_le_mul_of_nonneg_right hcomb hnd_nn
      _ = (1 - (3 : ℝ) / 4 * (2 : ℝ) ^ (-61 : Int)) * ((1 - (2 : ℝ) ^ (-160 : Int)) * (N_val / D_val)) := by rw [mul_assoc]
      _ ≤ (1 - (3 : ℝ) / 4 * (2 : ℝ) ^ (-61 : Int)) * (((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt)) :=
          mul_le_mul_of_nonneg_left hND_ratio_lo hfac_nn
      _ ≤ (q_hi.toNat : ℝ) * ((2 : ℝ) ^ (en.toInt - ed.toInt) / (2 : ℝ) ^ 63) := h2
  exact ⟨hm_ge, he_bd, hval_lo, hval_hi⟩

/-- Double-division ratio accuracy (`(D_{i+1}/D_i) / R2`) inside `prep_B_loop`:
produces normalized `(B_m, B_e)` with `2^63 ≤ B_m` and `< 2^{-53}` relative error! -/
theorem w6_prep_B_ratio_bounds {b_sq R2 : ℝ} (hb_pos : 0 < b_sq) (hR_pos : 0 < R2)
    {n2 n1 n0 en d2 d1 d0 ed q_hi q_lo R_man R_exp q2_hi q2_lo : Word}
    (hn2 : 2 ^ 63 ≤ n2.toNat) (hd2 : 2 ^ 63 ≤ d2.toNat) (hRm : 2 ^ 63 ≤ R_man.toNat)
    (hen : |en.toInt| ≤ 2 ^ 25) (hed : |ed.toInt| ≤ 2 ^ 25) (hRe : |R_exp.toInt| ≤ 2 ^ 29)
    (hR_eq : R2 = f64Val R_man R_exp)
    (hbr_lo : (1 - (2 : ℝ) ^ (-160 : Int)) * b_sq ≤
        ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt))
    (hbr_hi : ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt) ≤
        (1 + (2 : ℝ) ^ (-159 : Int)) * b_sq)
    (hq_lo : 2 ^ 126 ≤ u128 q_hi q_lo)
    (hq_lb : (2 : ℝ) ^ 127 * (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ) - 2 ≤ (u128 q_hi q_lo : ℝ))
    (hq_ub : (u128 q_hi q_lo : ℝ) ≤ (2 : ℝ) ^ 127 * (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) :
    let e_b0 := (en - ed) + signExtend12 (BitVec.ofNat 12 4033)
    let b_hi := if BitVec.slt q_hi 0#64 then q_hi else (q_hi <<< 1) ||| (q_lo >>> 63)
    let b_lo := if BitVec.slt q_hi 0#64 then q_lo else q_lo <<< 1
    let b_e  := if BitVec.slt q_hi 0#64 then e_b0 else e_b0 + signExtend12 (BitVec.ofNat 12 4095)
    2 ^ 63 ≤ b_hi.toNat ∧
    (u128 q2_hi q2_lo ≥ 2 ^ 126 →
     (2 : ℝ) ^ 127 * (u192 b_hi b_lo 0#64 : ℝ) / (u192 R_man 0#64 0#64 : ℝ) - 2 ≤ (u128 q2_hi q2_lo : ℝ) →
     (u128 q2_hi q2_lo : ℝ) ≤ (2 : ℝ) ^ 127 * (u192 b_hi b_lo 0#64 : ℝ) / (u192 R_man 0#64 0#64 : ℝ) →
     let e_r0 := b_e - R_exp
     let Bm := if BitVec.slt q2_hi 0#64 then q2_hi else q2_hi <<< 1
     let Be := if BitVec.slt q2_hi 0#64 then e_r0 else e_r0 + signExtend12 (BitVec.ofNat 12 4095)
     2 ^ 63 ≤ Bm.toNat ∧
     |Be.toInt| ≤ 2 ^ 30 ∧
     (1 - (2 : ℝ) ^ (-58 : Int)) * (b_sq / R2) ≤ (Bm.toNat : ℝ) * (2 : ℝ) ^ (Be.toInt - 63) ∧
     (Bm.toNat : ℝ) * (2 : ℝ) ^ (Be.toInt - 63) ≤ (1 + (2 : ℝ) ^ (-158 : Int)) * (b_sq / R2)) := by
  intro e_b0 b_hi b_lo b_e
  have hqh_lo : 2 ^ 62 ≤ q_hi.toNat := by unfold u128 at hq_lo; have := q_lo.isLt; omega
  have hm63 : (signExtend12 (BitVec.ofNat 12 4033)).toInt = -63 := by decide
  have hm1 : (signExtend12 (BitVec.ofNat 12 4095)).toInt = -1 := by decide
  have hen_b := abs_le.mp hen; have hed_b := abs_le.mp hed; have hRe_b := abs_le.mp hRe
  have hed_diff : (en - ed).toInt = en.toInt - ed.toInt := by
    rw [BitVec.toInt_sub, int_bmod_small (by linarith only [hen_b.1, hed_b.2]) (by linarith only [hen_b.2, hed_b.1])]
  have heb0_int : e_b0.toInt = en.toInt - ed.toInt - 63 := by
    dsimp only [e_b0]
    rw [BitVec.toInt_add, hed_diff, hm63, int_bmod_small (by linarith only [hen_b.1, hed_b.2]) (by linarith only [hen_b.2, hed_b.1])]
    ring
  have hbhi_ge : 2 ^ 63 ≤ b_hi.toNat := by
    dsimp only [b_hi]
    by_cases hneg : BitVec.slt q_hi 0#64 = true
    · rw [if_pos hneg]; exact (word_slt_zero_iff q_hi).mp hneg
    · have hf : BitVec.slt q_hi 0#64 = false := Bool.eq_false_iff.mpr hneg
      have hlt63 := (word_slt_zero_false_iff q_hi).mp hf
      rw [if_neg hneg, word_shl1_or_bit_toNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hbhi_ge, fun hq2_lo hq2_lb hq2_ub => ?_⟩
  intro e_r0 Bm Be
  have hbe_bd : |b_e.toInt| ≤ 2 ^ 27 := by
    dsimp only [b_e]
    by_cases hneg : BitVec.slt q_hi 0#64 = true
    · rw [if_pos hneg, heb0_int, abs_le]; constructor <;> linarith only [hen_b.1, hen_b.2, hed_b.1, hed_b.2]
    · rw [if_neg hneg, BitVec.toInt_add, heb0_int, hm1,
        int_bmod_small (by linarith only [hen_b.1, hed_b.2]) (by linarith only [hen_b.2, hed_b.1]), abs_le]
      constructor <;> linarith only [hen_b.1, hen_b.2, hed_b.1, hed_b.2]
  have hbe_b := abs_le.mp hbe_bd
  have her0_int : e_r0.toInt = b_e.toInt - R_exp.toInt := by
    dsimp only [e_r0]; rw [BitVec.toInt_sub, int_bmod_small (by linarith only [hbe_b.1, hRe_b.2]) (by linarith only [hbe_b.2, hRe_b.1])]
  have hq2h_lo : 2 ^ 62 ≤ q2_hi.toNat := by unfold u128 at hq2_lo; have := q2_lo.isLt; omega
  have hBm_ge : 2 ^ 63 ≤ Bm.toNat := by
    dsimp only [Bm]
    by_cases hneg : BitVec.slt q2_hi 0#64 = true
    · rw [if_pos hneg]; exact (word_slt_zero_iff q2_hi).mp hneg
    · have hf : BitVec.slt q2_hi 0#64 = false := Bool.eq_false_iff.mpr hneg
      have hlt63 := (word_slt_zero_false_iff q2_hi).mp hf
      rw [if_neg hneg, word_shl1_toNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hBe_bd : |Be.toInt| ≤ 2 ^ 30 := by
    dsimp only [Be]
    by_cases hneg : BitVec.slt q2_hi 0#64 = true
    · rw [if_pos hneg, her0_int, abs_le]; constructor <;> linarith only [hbe_b.1, hbe_b.2, hRe_b.1, hRe_b.2]
    · rw [if_neg hneg, BitVec.toInt_add, her0_int, hm1,
        int_bmod_small (by linarith only [hbe_b.1, hRe_b.2]) (by linarith only [hbe_b.2, hRe_b.1]), abs_le]
      constructor <;> linarith only [hbe_b.1, hbe_b.2, hRe_b.1, hRe_b.2]
  -- Exact value of `(u128 b_hi b_lo) * 2^(b_e - 64)` = `(u128 q_hi q_lo) * 2^(en - ed - 127)`!
  have hb128_eq : (u128 b_hi b_lo : ℝ) * (2 : ℝ) ^ (b_e.toInt - 64) =
      (u128 q_hi q_lo : ℝ) * (2 : ℝ) ^ (en.toInt - ed.toInt - 127) := by
    dsimp only [b_hi, b_lo, b_e]
    by_cases hneg : BitVec.slt q_hi 0#64 = true
    · rw [if_pos hneg, if_pos hneg, if_pos hneg, heb0_int]
      rw [show en.toInt - ed.toInt - 63 - 64 = en.toInt - ed.toInt - 127 by ring]
    · have hf : BitVec.slt q_hi 0#64 = false := Bool.eq_false_iff.mpr hneg
      have hlt63 := (word_slt_zero_false_iff q_hi).mp hf
      rw [if_neg hneg, if_neg hneg, if_neg hneg, u128_shl1_of_lt q_hi q_lo hlt63,
        BitVec.toInt_add, heb0_int, hm1, int_bmod_small (by linarith only [hen_b.1, hed_b.2]) (by linarith only [hen_b.2, hed_b.1])]
      push_cast
      rw [show en.toInt - ed.toInt - 63 + -1 - 64 = (en.toInt - ed.toInt - 127) - 1 by ring,
        zpow_sub_one₀ (by norm_num)]
      ring
  have hBval_eq : (Bm.toNat : ℝ) * (2 : ℝ) ^ (Be.toInt - 63) =
      (q2_hi.toNat : ℝ) * (2 : ℝ) ^ (b_e.toInt - R_exp.toInt - 63) := by
    dsimp only [Bm, Be]
    by_cases hneg : BitVec.slt q2_hi 0#64 = true
    · rw [if_pos hneg, if_pos hneg, her0_int]
    · have hf : BitVec.slt q2_hi 0#64 = false := Bool.eq_false_iff.mpr hneg
      have hlt63 := (word_slt_zero_false_iff q2_hi).mp hf
      rw [if_neg hneg, if_neg hneg, word_shl1_toNat, Nat.mod_eq_of_lt (by omega),
        BitVec.toInt_add, her0_int, hm1, int_bmod_small (by linarith only [hbe_b.1, hRe_b.2]) (by linarith only [hbe_b.2, hRe_b.1])]
      push_cast
      rw [show b_e.toInt - R_exp.toInt + -1 - 63 = (b_e.toInt - R_exp.toInt - 63) - 1 by ring,
        zpow_sub_one₀ (by norm_num)]
      ring
  -- Connect `u192 b_hi b_lo 0 / u192 R_man 0 0 = (u128 b_hi b_lo) / (R_man * 2^64)`!
  have h192_num : (u192 b_hi b_lo 0#64 : ℝ) = (u128 b_hi b_lo : ℝ) * (2 : ℝ) ^ 64 := by
    unfold u192 u128; simp; ring
  have h192_den : (u192 R_man 0#64 0#64 : ℝ) = (R_man.toNat : ℝ) * (2 : ℝ) ^ 128 := by
    unfold u192; simp only [BitVec.toNat_zero, zero_mul, add_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hRm_pos : (0 : ℝ) < (R_man.toNat : ℝ) := Nat.cast_pos.mpr (by omega)
  have h192_ratio : (u192 b_hi b_lo 0#64 : ℝ) / (u192 R_man 0#64 0#64 : ℝ) =
      (u128 b_hi b_lo : ℝ) / ((R_man.toNat : ℝ) * (2 : ℝ) ^ 64) := by
    rw [h192_num, h192_den]; field_simp
  -- Step A: `u128 q_hi q_lo * 2^(en - ed - 127)` vs `b_sq`!
  have hD192_pos : (0 : ℝ) < (u192 d2 d1 d0 : ℝ) := by
    unfold u192; exact_mod_cast (show 0 < d2.toNat * 2 ^ 128 + d1.toNat * 2 ^ 64 + d0.toNat by omega)
  have hrat_ge : (1 : ℝ) / 2 ≤ (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hD192_pos, one_mul]
    have hn : (2 : ℝ) ^ 191 ≤ (u192 n2 n1 n0 : ℝ) := by
      unfold u192; exact_mod_cast (show 2 ^ 191 ≤ n2.toNat * 2 ^ 128 + n1.toNat * 2 ^ 64 + n0.toNat by omega)
    have hd : (u192 d2 d1 d0 : ℝ) < (2 : ℝ) ^ 192 := by
      unfold u192; have := d2.isLt; have := d1.isLt; have := d0.isLt
      exact_mod_cast (show d2.toNat * 2 ^ 128 + d1.toNat * 2 ^ 64 + d0.toNat < 2 ^ 192 by omega)
    have h192 : (2 : ℝ) ^ 192 = (2 : ℝ) ^ 191 * 2 := pow_succ (2 : ℝ) 191
    exact hd.le.trans (h192 ▸ mul_le_mul_of_nonneg_right hn (by norm_num))
  have hb128_hi : (u128 b_hi b_lo : ℝ) * (2 : ℝ) ^ (b_e.toInt - 64) ≤ (1 + (2 : ℝ) ^ (-159 : Int)) * b_sq := by
    rw [hb128_eq]
    have hp : (2 : ℝ) ^ (en.toInt - ed.toInt - 127) = (2 : ℝ) ^ (en.toInt - ed.toInt) / (2 : ℝ) ^ 127 := by
      rw [zpow_sub₀ (by norm_num), show (127 : Int) = (127 : Nat) from rfl, zpow_natCast]
    rw [hp]
    have h1 : (u128 q_hi q_lo : ℝ) / (2 : ℝ) ^ 127 ≤ (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : (u128 q_hi q_lo : ℝ) ≤ (2 : ℝ) ^ 127 * ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) := by
        simpa [mul_div_assoc] using hq_ub
      rwa [mul_comm ((2 : ℝ) ^ 127)] at this
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (en.toInt - ed.toInt))
    rw [div_mul_eq_mul_div, mul_div_assoc] at h2
    exact h2.trans hbr_hi
  have hb128_lo : (1 - (2 : ℝ) ^ (-124 : Int)) * b_sq ≤ (u128 b_hi b_lo : ℝ) * (2 : ℝ) ^ (b_e.toInt - 64) := by
    rw [hb128_eq]
    have hp : (2 : ℝ) ^ (en.toInt - ed.toInt - 127) = (2 : ℝ) ^ (en.toInt - ed.toInt) / (2 : ℝ) ^ 127 := by
      rw [zpow_sub₀ (by norm_num), show (127 : Int) = (127 : Nat) from rfl, zpow_natCast]
    rw [hp]
    have h1 : (1 - (2 : ℝ) ^ (-125 : Int)) * ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) ≤
        (u128 q_hi q_lo : ℝ) / (2 : ℝ) ^ 127 := by
      set r := (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)
      have hq : (2 : ℝ) ^ 127 * r - 2 ≤ (u128 q_hi q_lo : ℝ) := by
        simpa [r, mul_div_assoc] using hq_lb
      have hpow : (2 : ℝ) ^ (-125 : Int) * (2 : ℝ) ^ 127 = 4 := by
        rw [← zpow_natCast (2 : ℝ) 127, ← zpow_add₀ (by norm_num), show (-125 : Int) + ((127 : Nat) : Int) = 2 from rfl]; norm_num
      have h2_le : (2 : ℝ) ≤ 4 * r := by linarith only [hrat_ge]
      rw [le_div_iff₀ (by positivity)]
      generalize (2 : ℝ) ^ (-125 : Int) = e125 at hpow ⊢
      generalize (2 : ℝ) ^ 127 = p127 at hpow hq ⊢
      have hlhs : (1 - e125) * r * p127 = p127 * r - 4 * r := by
        calc (1 - e125) * r * p127
            = p127 * r - (e125 * p127) * r := by ring
          _ = p127 * r - 4 * r := by rw [hpow]
      linarith only [hlhs, hq, h2_le]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (en.toInt - ed.toInt))
    rw [div_mul_eq_mul_div, mul_div_assoc] at h2
    have hcomb : (1 - (2 : ℝ) ^ (-124 : Int)) ≤ (1 - (2 : ℝ) ^ (-125 : Int)) * (1 - (2 : ℝ) ^ (-160 : Int)) := by
      have h1 := one_sub_mul_one_sub_ge (two_zpow_nonneg (-125)) (two_zpow_nonneg (-160))
      have h2 : (2 : ℝ) ^ (-160 : Int) ≤ (2 : ℝ) ^ (-125 : Int) := two_zpow_le_zpow (by decide)
      have h3 : (2 : ℝ) ^ (-124 : Int) = 2 * (2 : ℝ) ^ (-125 : Int) := by
        rw [show (-124 : Int) = -125 + 1 from rfl, zpow_add₀ (by norm_num), zpow_one, mul_comm]
      generalize (2 : ℝ) ^ (-124 : Int) = e124 at h3 ⊢
      generalize (2 : ℝ) ^ (-125 : Int) = e125 at h1 h2 h3 ⊢
      generalize (2 : ℝ) ^ (-160 : Int) = e160 at h1 h2 ⊢
      linarith only [h1, h2, h3]
    calc (1 - (2 : ℝ) ^ (-124 : Int)) * b_sq
        ≤ ((1 - (2 : ℝ) ^ (-125 : Int)) * (1 - (2 : ℝ) ^ (-160 : Int))) * b_sq :=
          mul_le_mul_of_nonneg_right hcomb hb_pos.le
      _ = (1 - (2 : ℝ) ^ (-125 : Int)) * ((1 - (2 : ℝ) ^ (-160 : Int)) * b_sq) := by rw [mul_assoc]
      _ ≤ (1 - (2 : ℝ) ^ (-125 : Int)) * (((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt)) :=
          mul_le_mul_of_nonneg_left hbr_lo (one_sub_two_zpow_nonneg (k := -125) (by decide))
      _ = (1 - (2 : ℝ) ^ (-125 : Int)) * ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt) := by rw [mul_assoc]
      _ ≤ (u128 q_hi q_lo : ℝ) * ((2 : ℝ) ^ (en.toInt - ed.toInt) / (2 : ℝ) ^ 127) := h2
  -- Step B: `q2_hi * 2^(b_e - R_exp - 63)` vs `(u128 b_hi b_lo * 2^(b_e - 64)) / R2`!
  have hU2_lo : (q2_hi.toNat : ℝ) * (2 : ℝ) ^ 64 ≤ (u128 q2_hi q2_lo : ℝ) := (u128_cast_bounds q2_hi q2_lo).1
  have hU2_hi : (u128 q2_hi q2_lo : ℝ) ≤ ((q2_hi.toNat : ℝ) + 1) * (2 : ℝ) ^ 64 := (u128_cast_bounds q2_hi q2_lo).2
  have hratio_exact : ((u128 b_hi b_lo : ℝ) / ((R_man.toNat : ℝ) * (2 : ℝ) ^ 64)) * (2 : ℝ) ^ (b_e.toInt - R_exp.toInt) =
      ((u128 b_hi b_lo : ℝ) * (2 : ℝ) ^ (b_e.toInt - 64)) / R2 := by
    rw [hR_eq]; unfold f64Val
    rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), show (64 : Int) = (64 : Nat) from rfl, zpow_natCast]
    field_simp
  have hp_b : (2 : ℝ) ^ (b_e.toInt - R_exp.toInt - 63) = (2 : ℝ) ^ (b_e.toInt - R_exp.toInt) / (2 : ℝ) ^ 63 := by
    rw [zpow_sub₀ (by norm_num), show (63 : Int) = (63 : Nat) from rfl, zpow_natCast]
  have hhi_fin : (Bm.toNat : ℝ) * (2 : ℝ) ^ (Be.toInt - 63) ≤ (1 + (2 : ℝ) ^ (-158 : Int)) * (b_sq / R2) := by
    rw [hBval_eq, hp_b]
    rw [mul_div_assoc, h192_ratio] at hq2_ub
    have h1 : (q2_hi.toNat : ℝ) / (2 : ℝ) ^ 63 ≤ (u128 b_hi b_lo : ℝ) / ((R_man.toNat : ℝ) * (2 : ℝ) ^ 64) := by
      have hle : (q2_hi.toNat : ℝ) * (2 : ℝ) ^ 64 ≤ (2 : ℝ) ^ 127 * ((u128 b_hi b_lo : ℝ) / ((R_man.toNat : ℝ) * (2 : ℝ) ^ 64)) := by
        simpa [mul_div_assoc] using hU2_lo.trans hq2_ub
      have hpow : (2 : ℝ) ^ 127 = (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 := by rw [← pow_add]
      rw [div_le_iff₀ (by positivity)]
      rw [hpow] at hle
      have hle' : (q2_hi.toNat : ℝ) * (2 : ℝ) ^ 64 ≤
          ((u128 b_hi b_lo : ℝ) / ((R_man.toNat : ℝ) * (2 : ℝ) ^ 64)) * (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 := by
        have hcomm : (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 * ((u128 b_hi b_lo : ℝ) / ((R_man.toNat : ℝ) * (2 : ℝ) ^ 64)) =
            ((u128 b_hi b_lo : ℝ) / ((R_man.toNat : ℝ) * (2 : ℝ) ^ 64)) * (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 := by
          rw [mul_comm ((2 : ℝ) ^ 63 * (2 : ℝ) ^ 64), mul_assoc]
        rwa [← hcomm]
      exact le_of_mul_le_mul_right hle' (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (b_e.toInt - R_exp.toInt))
    conv at h2 => lhs; rw [div_mul_eq_mul_div, mul_div_assoc]
    rw [hratio_exact] at h2
    have h3 : ((u128 b_hi b_lo : ℝ) * (2 : ℝ) ^ (b_e.toInt - 64)) / R2 ≤ ((1 + (2 : ℝ) ^ (-159 : Int)) * b_sq) / R2 :=
      div_le_div_of_nonneg_right hb128_hi hR_pos.le
    conv_rhs at h3 => rw [mul_div_assoc]
    have h4 : (1 + (2 : ℝ) ^ (-159 : Int)) ≤ (1 + (2 : ℝ) ^ (-158 : Int)) :=
      add_le_add (le_refl 1) (two_zpow_le_zpow (a := -159) (b := -158) (by decide))
    have hbR_nn : 0 ≤ b_sq / R2 := div_nonneg hb_pos.le hR_pos.le
    have h5 := mul_le_mul_of_nonneg_right h4 hbR_nn
    exact (h2.trans h3).trans h5
  have hlo_fin : (1 - (2 : ℝ) ^ (-58 : Int)) * (b_sq / R2) ≤ (Bm.toNat : ℝ) * (2 : ℝ) ^ (Be.toInt - 63) := by
    rw [hBval_eq, hp_b]
    rw [mul_div_assoc, h192_ratio] at hq2_lb
    have hrat2_ge : (1 : ℝ) / 2 ≤ (u128 b_hi b_lo : ℝ) / ((R_man.toNat : ℝ) * (2 : ℝ) ^ 64) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
      have hbl : (2 : ℝ) ^ 127 ≤ (u128 b_hi b_lo : ℝ) := by
        unfold u128; exact_mod_cast (show 2 ^ 127 ≤ b_hi.toNat * 2 ^ 64 + b_lo.toNat by omega)
      have hrh : (R_man.toNat : ℝ) < (2 : ℝ) ^ 64 := by exact_mod_cast R_man.isLt
      have hmul : (R_man.toNat : ℝ) * (2 : ℝ) ^ 64 < (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 :=
        mul_lt_mul_of_pos_right hrh (by positivity)
      have h128 : (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 = (2 : ℝ) ^ 127 * 2 := by
        rw [← pow_add, show (64 + 64 : Nat) = 127 + 1 from rfl, pow_succ]
      exact hmul.le.trans (h128 ▸ mul_le_mul_of_nonneg_right hbl (by norm_num))
    have h1 : (1 - (2 : ℝ) ^ (-60 : Int)) * ((u128 b_hi b_lo : ℝ) / ((R_man.toNat : ℝ) * (2 : ℝ) ^ 64)) ≤
        (q2_hi.toNat : ℝ) / (2 : ℝ) ^ 63 := by
      set r := (u128 b_hi b_lo : ℝ) / ((R_man.toNat : ℝ) * (2 : ℝ) ^ 64)
      have hq : (2 : ℝ) ^ 127 * r - 2 ≤ ((q2_hi.toNat : ℝ) + 1) * (2 : ℝ) ^ 64 := by
        simpa [r, mul_div_assoc] using hq2_lb.trans hU2_hi
      have hpow1 : (2 : ℝ) ^ 127 = (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 := by rw [← pow_add]
      have hpow2 : (2 : ℝ) ^ (-60 : Int) * (2 : ℝ) ^ 127 = 8 * (2 : ℝ) ^ 64 := by
        have h67 : (2 : ℝ) ^ (-60 : Int) * (2 : ℝ) ^ 127 = (2 : ℝ) ^ 67 := by
          rw [← zpow_natCast (2 : ℝ) 127, ← zpow_natCast (2 : ℝ) 67, ← zpow_add₀ (by norm_num)]; congr 1
        have h67_eq : (2 : ℝ) ^ 67 = 8 * (2 : ℝ) ^ 64 := by
          rw [show (67 : Nat) = 64 + 3 from rfl, pow_add, mul_comm, show (2 : ℝ) ^ 3 = 8 by norm_num]
        rw [h67, h67_eq]
      have h2_le : (2 : ℝ) ^ 64 + 2 ≤ 8 * (2 : ℝ) ^ 64 * r := by
        have h64 : (2 : ℝ) ≤ (2 : ℝ) ^ 64 := by
          have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 1 ≤ 64)
          rwa [pow_one] at h
        have hr := mul_le_mul_of_nonneg_left hrat2_ge (by positivity : (0 : ℝ) ≤ 8 * (2 : ℝ) ^ 64)
        generalize (2 : ℝ) ^ 64 = p64 at h64 hr ⊢
        linarith only [h64, hr]
      have hmul64 : (1 - (2 : ℝ) ^ (-60 : Int)) * r * (2 : ℝ) ^ 63 * (2 : ℝ) ^ 64 ≤
          (q2_hi.toNat : ℝ) * (2 : ℝ) ^ 64 := by
        generalize (2 : ℝ) ^ (-60 : Int) = e60 at hpow2 ⊢
        generalize (2 : ℝ) ^ 127 = p127 at hpow1 hpow2 hq
        generalize (2 : ℝ) ^ 63 = p63 at hpow1 ⊢
        generalize (2 : ℝ) ^ 64 = p64 at hpow1 hpow2 hq h2_le ⊢
        have hlhs : (1 - e60) * r * p63 * p64 = p127 * r - 8 * p64 * r := by
          calc (1 - e60) * r * p63 * p64
              = (1 - e60) * (p63 * p64) * r := by ring
            _ = (1 - e60) * p127 * r := by rw [← hpow1]
            _ = p127 * r - (e60 * p127) * r := by ring
            _ = p127 * r - 8 * p64 * r := by rw [hpow2]
        linarith only [hlhs, hq, h2_le]
      rw [le_div_iff₀ (by positivity)]
      exact le_of_mul_le_mul_right hmul64 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (b_e.toInt - R_exp.toInt))
    conv at h2 => rhs; rw [div_mul_eq_mul_div, mul_div_assoc]
    rw [mul_assoc, hratio_exact] at h2
    have h3 : ((1 - (2 : ℝ) ^ (-124 : Int)) * b_sq) / R2 ≤ ((u128 b_hi b_lo : ℝ) * (2 : ℝ) ^ (b_e.toInt - 64)) / R2 :=
      div_le_div_of_nonneg_right hb128_lo hR_pos.le
    have hcomb : (1 - (2 : ℝ) ^ (-58 : Int)) ≤ (1 - (2 : ℝ) ^ (-60 : Int)) * (1 - (2 : ℝ) ^ (-124 : Int)) := by
      have h1 := one_sub_mul_one_sub_ge (two_zpow_nonneg (-60)) (two_zpow_nonneg (-124))
      have h2 : (2 : ℝ) ^ (-124 : Int) ≤ (2 : ℝ) ^ (-60 : Int) := two_zpow_le_zpow (by decide)
      have h3 : (2 : ℝ) ^ (-60 : Int) + (2 : ℝ) ^ (-60 : Int) ≤ (2 : ℝ) ^ (-58 : Int) := by
        rw [← two_mul, show (2 : ℝ) * (2 : ℝ) ^ (-60 : Int) = (2 : ℝ) ^ (1 : Int) * (2 : ℝ) ^ (-60 : Int) by simp,
          ← zpow_add₀ (by norm_num)]
        exact two_zpow_le_zpow (by decide)
      generalize (2 : ℝ) ^ (-58 : Int) = e58 at h3 ⊢
      generalize (2 : ℝ) ^ (-60 : Int) = e60 at h1 h2 h3 ⊢
      generalize (2 : ℝ) ^ (-124 : Int) = e124 at h1 h2 ⊢
      linarith only [h1, h2, h3]
    have hbR_nn : 0 ≤ b_sq / R2 := div_nonneg hb_pos.le hR_pos.le
    have h4 := mul_le_mul_of_nonneg_left h3 (one_sub_two_zpow_nonneg (k := -60) (by decide))
    calc (1 - (2 : ℝ) ^ (-58 : Int)) * (b_sq / R2)
        ≤ ((1 - (2 : ℝ) ^ (-60 : Int)) * (1 - (2 : ℝ) ^ (-124 : Int))) * (b_sq / R2) :=
          mul_le_mul_of_nonneg_right hcomb hbR_nn
      _ = (1 - (2 : ℝ) ^ (-60 : Int)) * (((1 - (2 : ℝ) ^ (-124 : Int)) * b_sq) / R2) := by rw [mul_assoc, mul_div_assoc]
      _ ≤ (1 - (2 : ℝ) ^ (-60 : Int)) * (((u128 b_hi b_lo : ℝ) * (2 : ℝ) ^ (b_e.toInt - 64)) / R2) := h4
      _ ≤ (q2_hi.toNat : ℝ) * ((2 : ℝ) ^ (b_e.toInt - R_exp.toInt) / (2 : ℝ) ^ 63) := h2
  exact ⟨hBm_ge, hBe_bd, hlo_fin, hhi_fin⟩

/-- On an LLL-reduced block (`b_i ≤ (50/37) b_{i+1}`) with `s ≤ 160` and `1 ≤ s_eff ≤ s`:
if `R2 ≤ 2 * b_0` AND `b_{s_eff - 1} ≤ 2 * R2`, then EVERY `b_i / R2` (`i < s_eff`) lies strictly
inside `[2^{-72}, 2^{72}]` — hence `B_e ∈ [-75, 75] ⊂ [-127, 127]` (ZERO clamping or underflow!). -/
theorem w6_b_ratio_range_of_lll {s s_eff : Nat} (hs : s ≤ 180) (hse1 : 1 ≤ s_eff) (hse2 : s_eff ≤ s)
    {b_sq : Nat → ℝ} {R2 : ℝ} (hR : 0 < R2)
    (hb_pos : ∀ i < s, 0 < b_sq i)
    (hdrop : ∀ a' b', a' ≤ b' → b' < s → b_sq a' ≤ (2 : ℝ) ^ (80 : Int) * b_sq b')
    (hR_le_b0 : R2 ≤ 2 * b_sq 0)
    (hlast_le_R : (s_eff = 1 ∧ b_sq 0 ≤ (2 : ℝ) ^ (82 : Int) * R2) ∨ b_sq (s_eff - 1) ≤ 2 * R2) :
    ∀ i < s_eff, (2 : ℝ) ^ (-82 : Int) ≤ b_sq i / R2 ∧ b_sq i / R2 ≤ (2 : ℝ) ^ (82 : Int) := by
  intro i hi
  constructor
  · have h1 : b_sq 0 ≤ (2 : ℝ) ^ (80 : Int) * b_sq i := hdrop 0 i (Nat.zero_le i) (by omega)
    have h3 : R2 ≤ 2 * ((2 : ℝ) ^ (80 : Int) * b_sq i) :=
      hR_le_b0.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
    rw [le_div_iff₀ hR]
    have h272 : (2 : ℝ) ^ (-82 : Int) * (2 * (2 : ℝ) ^ (80 : Int)) = 1 / 2 := by
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-82 : Int)) 2, mul_assoc, ← zpow_add₀ (by norm_num),
        show (-82 : Int) + 80 = -2 from rfl]; norm_num
    have h4 := mul_le_mul_of_nonneg_left h3 (two_zpow_nonneg (-82))
    have hrew : (2 : ℝ) ^ (-82 : Int) * (2 * ((2 : ℝ) ^ (80 : Int) * b_sq i)) = (1 / 2) * b_sq i := by
      rw [← mul_assoc, ← mul_assoc, mul_assoc ((2 : ℝ) ^ (-82 : Int)) 2 ((2 : ℝ) ^ (80 : Int)), h272]
    rw [hrew] at h4
    have hbi := hb_pos i (by omega)
    exact h4.trans (by linarith only [hbi])
  · rcases hlast_le_R with ⟨h1, hb0⟩ | hlast
    · have hi0 : i = 0 := by omega
      subst hi0; rwa [div_le_iff₀ hR]
    · have h1 : b_sq i ≤ (2 : ℝ) ^ (80 : Int) * b_sq (s_eff - 1) := hdrop i (s_eff - 1) (by omega) (by omega)
      have h3 : b_sq i ≤ (2 : ℝ) ^ (80 : Int) * (2 * R2) :=
        h1.trans (mul_le_mul_of_nonneg_left hlast (two_zpow_nonneg 80))
      rw [div_le_iff₀ hR]
      have h72 : (2 : ℝ) ^ (80 : Int) * 2 ≤ (2 : ℝ) ^ (82 : Int) := by
        rw [show (2 : ℝ) ^ (80 : Int) * 2 = (2 : ℝ) ^ (80 : Int) * (2 : ℝ) ^ (1 : Int) by simp, ← zpow_add₀ (by norm_num)]
        exact two_zpow_le_zpow (by decide)
      exact h3.trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h72 hR.le)

/-- On ANY drop-bounded block (`b_i ≤ 2^{70} b_j`, `s ≤ 160`), `b_0 ≤ 2^{72} * R2` unconditionally! -/
theorem w6_lll_b0_le_2p72_R2 {s bestR : Nat} (hs : s ≤ 180) (hr1 : 1 ≤ bestR) (hr2 : bestR ≤ s)
    {D : Nat → ℝ} {R2 : ℝ} (hD_pos : ∀ k ≤ s, 0 < D k)
    (hdrop : ∀ a' b', a' ≤ b' → b' < s → D (a' + 1) / D a' ≤ (2 : ℝ) ^ (80 : Int) * (D (b' + 1) / D b'))
    (hlo : (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 bestR : Rat) : ℝ) *
        (D bestR / D 0) ^ ((1 : ℝ) / (bestR : ℝ))) ≤ R2) :
    D 1 / D 0 ≤ (2 : ℝ) ^ (82 : Int) * R2 := by
  have hprod : ∀ m ≤ s, (D 1 / D 0) ^ m ≤ ((2 : ℝ) ^ (80 : Int)) ^ m * (D m / D 0) := by
    intro m
    induction m with
    | zero => intro _; simp [div_self (hD_pos 0 (by omega)).ne']
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 : D 1 / D 0 ≤ (2 : ℝ) ^ (80 : Int) * (D (m + 1) / D m) := hdrop 0 m (Nat.zero_le m) (by omega)
      have htel : (D m / D 0) * (D (m + 1) / D m) = D (m + 1) / D 0 := by
        have hDm := (hD_pos m (by omega)).ne'
        field_simp
      rw [pow_succ, pow_succ]
      have hDm_pos : 0 < D m := hD_pos m (by omega)
      have hD0_pos' : 0 < D 0 := hD_pos 0 (by omega)
      have hmul := mul_le_mul h1 h2 (div_nonneg (hD_pos 1 (by omega)).le hD0_pos'.le)
        (mul_nonneg (pow_nonneg (two_zpow_nonneg 80) m) (div_nonneg hDm_pos.le hD0_pos'.le))
      have hrew : ((2 : ℝ) ^ (80 : Int)) ^ m * (D m / D 0) * ((2 : ℝ) ^ (80 : Int) * (D (m + 1) / D m)) =
          ((2 : ℝ) ^ (80 : Int)) ^ m * (2 : ℝ) ^ (80 : Int) * (D (m + 1) / D 0) := by
        rw [← htel]; generalize ((2 : ℝ) ^ (80 : Int)) = p70; ring
      rwa [hrew] at hmul
  have hD0_pos : 0 < D 0 := hD_pos 0 (by omega)
  have hD1_pos : 0 < D 1 := hD_pos 1 (by omega)
  have hDb_pos : 0 < D bestR := hD_pos bestR hr2
  have hp := hprod bestR hr2
  have hdiv_pow : ((D 1 / D 0) / (2 : ℝ) ^ (80 : Int)) ^ bestR ≤ D bestR / D 0 := by
    rw [div_pow, div_le_iff₀ (by positivity), mul_comm]; exact hp
  have hr_pos : (0 : ℝ) < (bestR : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt := Real.rpow_le_rpow (by positivity) hdiv_pow (div_nonneg zero_le_one hr_pos.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (D 1 / D 0) / (2 : ℝ) ^ (80 : Int)),
    mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hrt
  have hg := prep_gammaBarRatCE180_ge_one hr1 (by omega)
  have hfac : (1 : ℝ) / 2 ≤ (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 bestR : Rat) : ℝ)) := by
    have hc : (1 : ℝ) ≤ ((4097 : ℝ) / 4096) ^ 2 := by norm_num
    have h1 : (1 : ℝ) ≤ ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 bestR : Rat) : ℝ) := by
      have := mul_le_mul hc hg zero_le_one (by norm_num); linarith only [this]
    have h2 := mul_le_mul (one_sub_two_zpow_ge_half (k := -47) (by decide)) h1 zero_le_one (one_sub_two_zpow_nonneg (by decide))
    linarith only [h2]
  have hrt_nn : 0 ≤ (D bestR / D 0) ^ ((1 : ℝ) / (bestR : ℝ)) := by positivity
  have hR_ge : (1 / 2) * ((D 1 / D 0) / (2 : ℝ) ^ (80 : Int)) ≤ R2 := by
    have h1 : (1 / 2) * (D bestR / D 0) ^ ((1 : ℝ) / (bestR : ℝ)) ≤ R2 := by
      have := mul_le_mul_of_nonneg_right hfac hrt_nn; linarith only [this, hlo]
    exact (mul_le_mul_of_nonneg_left hrt (by norm_num)).trans h1
  have h72 : (2 : ℝ) * (2 : ℝ) ^ (80 : Int) ≤ (2 : ℝ) ^ (82 : Int) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (80 : Int) = (2 : ℝ) ^ (1 : Int) * (2 : ℝ) ^ (80 : Int) by simp, ← zpow_add₀ (by norm_num)]
    exact two_zpow_le_zpow (by decide)
  have hR_nn : 0 ≤ R2 := (mul_nonneg (by norm_num) (by positivity)).trans hR_ge
  have hdiv_le : D 1 / D 0 ≤ 2 * (2 : ℝ) ^ (80 : Int) * R2 := by
    have hp70 : (0 : ℝ) < (2 : ℝ) ^ (80 : Int) := by positivity
    have h1 : (D 1 / D 0) / (2 : ℝ) ^ (80 : Int) ≤ 2 * R2 := by linarith only [hR_ge]
    rwa [div_le_iff₀ hp70, show 2 * R2 * (2 : ℝ) ^ (80 : Int) = 2 * (2 : ℝ) ^ (80 : Int) * R2 by ring] at h1
  exact hdiv_le.trans (mul_le_mul_of_nonneg_right h72 hR_nn)

/-- On `TOP` (`isTop = true`) at the argmin `r_best ≥ 2`:
`R(r_best) ≤ R(r_best - 1)` + monotonicity of `γ_ce` AUTOMATICALLY implies `b_{r_best - 1} ≤ 2 * R2`! -/
theorem w6_top_last_le_2R {r_best : Nat} (hr2 : 2 ≤ r_best) (hr160 : r_best ≤ 180)
    {D : Nat → ℝ} (hD0 : 0 < D 0) (hDm : 0 < D (r_best - 1)) (hDr : 0 < D r_best)
    {R2 : ℝ} (hR : 0 < R2)
    (hlo_r : (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 r_best : Rat) : ℝ) *
        (D r_best / D 0) ^ ((1 : ℝ) / (r_best : ℝ))) ≤ R2)
    (hhi_m : R2 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 (r_best - 1) : Rat) : ℝ) *
        (D (r_best - 1) / D 0) ^ ((1 : ℝ) / ((r_best - 1 : Nat) : ℝ)))) :
    D r_best / D (r_best - 1) ≤ 2 * R2 := by
  set c : ℝ := ((4097 : ℝ) / 4096) ^ 2
  set g_r : ℝ := ((gammaBarRatCE180 r_best : Rat) : ℝ)
  set g_m : ℝ := ((gammaBarRatCE180 (r_best - 1) : Rat) : ℝ)
  have hc_ge : 1 ≤ c := by dsimp only [c]; norm_num
  have hgm_ge : 1 ≤ g_m := prep_gammaBarRatCE180_ge_one (by omega) (by omega)
  have hgr_ge : 1 ≤ g_r := prep_gammaBarRatCE180_ge_one (by omega) (by omega)
  have hmono : g_m ≤ g_r := by
    have := prep_gammaBarRatCE180_mono (r := r_best - 1) (by omega) (by omega)
    rwa [show r_best - 1 + 1 = r_best by omega] at this
  have h1 : (D r_best / D 0) ^ ((1 : ℝ) / (r_best : ℝ)) ≤ R2 / ((1 - (2 : ℝ) ^ (-47 : Int)) * c * g_r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : R2 / ((1 + (2 : ℝ) ^ (-47 : Int)) * c * g_m) ≤ (D (r_best - 1) / D 0) ^ ((1 : ℝ) / ((r_best - 1 : Nat) : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  -- Raise `h1` to `r_best` and `h2` to `r_best - 1`!
  have hr_pos : (0 : ℝ) < (r_best : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((r_best - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDr_le : D r_best / D 0 ≤ (R2 / ((1 - (2 : ℝ) ^ (-47 : Int)) * c * g_r)) ^ r_best := by
    have hp := pow_le_pow_left₀ (by positivity) h1 r_best
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', Real.rpow_one] at hp
  have hDm_ge : (R2 / ((1 + (2 : ℝ) ^ (-47 : Int)) * c * g_m)) ^ (r_best - 1) ≤ D (r_best - 1) / D 0 := by
    have hp := pow_le_pow_left₀ (by positivity) h2 (r_best - 1)
    conv_rhs at hp => rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    exact hp
  -- Divide `D r_best / D 0` by `D (r_best - 1) / D 0`!
  have hdiv : D r_best / D (r_best - 1) ≤
      (R2 / ((1 - (2 : ℝ) ^ (-47 : Int)) * c * g_r)) ^ r_best /
      (R2 / ((1 + (2 : ℝ) ^ (-47 : Int)) * c * g_m)) ^ (r_best - 1) := by
    have hrew : D r_best / D (r_best - 1) = (D r_best / D 0) / (D (r_best - 1) / D 0) := by field_simp
    rw [hrew]
    exact div_le_div₀ (by positivity) hDr_le (by positivity) hDm_ge
  -- Simplify RHS: `= R2 * ((1+2^-47)/(1-2^-47))^(r_best-1) / (1-2^-47) * (1/c) * (g_m/g_r)^(r_best-1) / g_r ≤ 2 * R2`!
  have hr_split : r_best = (r_best - 1) + 1 := by omega
  have hrhs_simp : (R2 / ((1 - (2 : ℝ) ^ (-47 : Int)) * c * g_r)) ^ r_best /
      (R2 / ((1 + (2 : ℝ) ^ (-47 : Int)) * c * g_m)) ^ (r_best - 1) =
      (R2 / ((1 - (2 : ℝ) ^ (-47 : Int)) * c * g_r)) *
      (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * (g_m / g_r)) ^ (r_best - 1) := by
    conv_lhs => arg 1; rw [hr_split, pow_succ]
    rw [mul_div_right_comm, ← div_pow, mul_comm]
    congr 1; congr 1
    field_simp
  rw [hrhs_simp] at hdiv
  have hgm_gr : g_m / g_r ≤ 1 := (div_le_one (by linarith)).mpr hmono
  have hrat_nn : (0 : ℝ) ≤ (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) :=
    div_nonneg (by linarith only [two_zpow_nonneg (-47)]) (one_sub_two_zpow_nonneg (by decide))
  have hrat_ge1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := by
    rw [le_div_iff₀ (one_sub_two_zpow_pos (by decide))]; linarith only [two_zpow_nonneg (-47)]
  have hfac_le : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * (g_m / g_r) ≤
      (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) :=
    mul_le_of_le_one_right hrat_nn hgm_gr
  have hpow_le : (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * (g_m / g_r)) ^ (r_best - 1) ≤
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ 180 :=
    (pow_le_pow_left₀ (mul_nonneg hrat_nn (div_nonneg (by linarith) (by linarith))) hfac_le (r_best - 1)).trans
      (pow_le_pow_right₀ hrat_ge1 (by omega))
  have hpow180_bd : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ 180 ≤ 3 / 2 := by
    have hbase : (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) ≤ 1 + (2 : ℝ) ^ (-45 : Int) := by
      have hp := one_sub_two_zpow_pos (k := -47) (by decide)
      rw [div_le_iff₀ hp]
      have h45 : (2 : ℝ) ^ (-45 : Int) = 4 * (2 : ℝ) ^ (-47 : Int) := by
        rw [show (-45 : Int) = (2 : Int) + -47 from rfl, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (2 : Int) = 4 by norm_num]
      have hle := two_zpow_le_half (k := -47) (by decide)
      have hnn := two_zpow_nonneg (-47)
      have hsq : (2 : ℝ) ^ (-47 : Int) * (2 : ℝ) ^ (-47 : Int) ≤ (1 / 2) * (2 : ℝ) ^ (-47 : Int) :=
        mul_le_mul_of_nonneg_right hle hnn
      rw [h45]
      generalize (2 : ℝ) ^ (-47 : Int) = e at hle hnn hsq ⊢
      have hexp : (1 + 4 * e) * (1 - e) = 1 + 3 * e - 4 * (e * e) := by ring
      linarith only [hexp, hsq, hnn]
    have h1 := pow_le_pow_left₀ hrat_nn hbase 180
    have h2 : (1 + (2 : ℝ) ^ (-45 : Int)) ≤ 1001 / 1000 := by
      have hle : (2 : ℝ) ^ (-45 : Int) ≤ (2 : ℝ) ^ (-10 : Int) := two_zpow_le_zpow (by decide)
      have h10 : (2 : ℝ) ^ (-10 : Int) ≤ 1 / 1000 := by norm_num
      have h1 := hle.trans h10
      generalize (2 : ℝ) ^ (-45 : Int) = e45 at h1 ⊢
      linarith only [h1]
    exact h1.trans ((pow_le_pow_left₀ (by linarith only [two_zpow_nonneg (-45)]) h2 180).trans mille_pow180_le)
  have hfirst_le : R2 / ((1 - (2 : ℝ) ^ (-47 : Int)) * c * g_r) ≤ (4 / 3) * R2 := by
    rw [div_le_iff₀ (mul_pos (mul_pos (one_sub_two_zpow_pos (by decide)) (by linarith)) (by linarith))]
    have hprod : 3 / 4 ≤ (1 - (2 : ℝ) ^ (-47 : Int)) * c * g_r := by
      have h1 : (3 : ℝ) / 4 ≤ 1 - (2 : ℝ) ^ (-47 : Int) := by
        have hle : (2 : ℝ) ^ (-47 : Int) ≤ (2 : ℝ) ^ (-2 : Int) := two_zpow_le_zpow (by decide)
        have h2 : (2 : ℝ) ^ (-2 : Int) = 1 / 4 := by norm_num
        have h1' := hle.trans_eq h2
        generalize (2 : ℝ) ^ (-47 : Int) = e47 at h1' ⊢; linarith only [h1']
      have h2 : (1 - (2 : ℝ) ^ (-47 : Int)) * 1 ≤ (1 - (2 : ℝ) ^ (-47 : Int)) * c :=
        mul_le_mul_of_nonneg_left hc_ge (one_sub_two_zpow_nonneg (k := -47) (by decide))
      have h3 : ((1 - (2 : ℝ) ^ (-47 : Int)) * c) * 1 ≤ ((1 - (2 : ℝ) ^ (-47 : Int)) * c) * g_r :=
        mul_le_mul_of_nonneg_left hgr_ge (mul_nonneg (one_sub_two_zpow_nonneg (k := -47) (by decide)) (by linarith))
      rw [mul_one] at h2 h3
      exact (h1.trans h2).trans h3
    have hmul := mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) hR.le)
    linarith only [hmul]
  have hfin : (R2 / ((1 - (2 : ℝ) ^ (-47 : Int)) * c * g_r)) *
      (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * (g_m / g_r)) ^ (r_best - 1) ≤ 2 * R2 := by
    have := mul_le_mul hfirst_le (hpow_le.trans hpow180_bd) (by positivity) (by positivity)
    linarith
  exact hdiv.trans hfin

private theorem u192_ge_pow191_real {a b c : Word} (ha : 2 ^ 63 ≤ a.toNat) :
    (2 : ℝ) ^ 191 ≤ (u192 a b c : ℝ) := by
  unfold u192; exact_mod_cast (show 2 ^ 191 ≤ a.toNat * 2 ^ 128 + b.toNat * 2 ^ 64 + c.toNat by omega)

private theorem u192_lt_pow192_real (a b c : Word) :
    (u192 a b c : ℝ) < (2 : ℝ) ^ 192 := by
  unfold u192; have := a.isLt; have := b.isLt; have := c.isLt
  exact_mod_cast (show a.toNat * 2 ^ 128 + b.toNat * 2 ^ 64 + c.toNat < 2 ^ 192 by omega)

private theorem u192_pos_real {a b c : Word} (ha : 2 ^ 63 ≤ a.toNat) :
    (0 : ℝ) < (u192 a b c : ℝ) := by
  unfold u192; exact_mod_cast (show 0 < a.toNat * 2 ^ 128 + b.toNat * 2 ^ 64 + c.toNat by omega)

private theorem u128_lt_pow128 (a b : Word) : u128 a b < 2 ^ 128 := by
  unfold u128; have := a.isLt; have := b.isLt; omega

private theorem word_toNat_eq_of_toInt_eq_nat {w : Word} {k : Nat} (hk : k < 2 ^ 63) (h : w.toInt = (k : Int)) :
    w.toNat = k := by
  rw [BitVec.toInt_eq_toNat_cond] at h
  have hlt := w.isLt
  split_ifs at h <;> omega

private theorem word_add_m64_toNat {w : Word} {k : Nat} (hk64 : 64 ≤ k) (hk128 : k < 128) (hw : w.toInt = (k : Int)) :
    (w + signExtend12 (BitVec.ofNat 12 4032)).toNat = k - 64 := by
  have hm64 : (signExtend12 (BitVec.ofNat 12 4032)).toInt = -64 := by decide
  have hs_int : (w + signExtend12 (BitVec.ofNat 12 4032)).toInt = ((k - 64 : Nat) : Int) := by
    rw [BitVec.toInt_add, hw, hm64, int_bmod_small (by omega) (by omega)]; omega
  exact word_toNat_eq_of_toInt_eq_nat (by omega) hs_int

private theorem word_sub_64_toNat {w : Word} {k : Nat} (hk1 : 1 ≤ k) (hk64 : k < 64) (hw : w.toNat = k) :
    (64#64 - w).toNat = 64 - k := by
  rw [BitVec.toNat_sub, hw]; have : (64#64 : Word).toNat = 64 := rfl; rw [this]
  have hrew : 2 ^ 64 - k + 64 = (64 - k) + 2 ^ 64 := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem u128_div_pow_ge64 (q_hi q_lo : Word) {k : Nat} (hk64 : 64 ≤ k) (hk128 : k < 128) :
    u128 0#64 (q_hi >>> (k - 64)) = u128 q_hi q_lo / 2 ^ k := by
  unfold u128; simp only [BitVec.toNat_zero, zero_mul, zero_add]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ k = 2 ^ 64 * 2 ^ (k - 64) := by rw [← pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul]
  congr 1
  have hql := q_lo.isLt
  rw [Nat.mul_comm q_hi.toNat (2 ^ 64), Nat.mul_add_div (by positivity : 0 < 2 ^ 64), Nat.div_eq_of_lt hql, Nat.add_zero]

private theorem u128_div_pow_lt64 (q_hi q_lo : Word) {k : Nat} (hk1 : 1 ≤ k) (hk64 : k < 64) :
    u128 (q_hi >>> k) ((q_lo >>> k) ||| (q_hi <<< (64 - k))) = u128 q_hi q_lo / 2 ^ k := by
  have hdisj : (q_lo >>> k) &&& (q_hi <<< (64 - k)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hlt : i < 64 - k
    · rw [BitVec.getLsbD_shiftLeft]; simp [show ¬ 64 - k ≤ i by omega]
    · rw [BitVec.getLsbD_ushiftRight]
      have : q_lo.getLsbD (k + i) = false := by
        rw [BitVec.getLsbD_eq_getElem?_getD]; simp [show 64 ≤ k + i by omega]
      rw [this]; simp
  unfold u128
  rw [word_or_disjoint_toNat hdisj, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hdm_hi := Nat.div_add_mod q_hi.toNat (2 ^ k)
  have hm_hi := Nat.mod_lt q_hi.toNat (by positivity : 0 < 2 ^ k)
  have hdm_lo := Nat.div_add_mod q_lo.toNat (2 ^ k)
  have hm_lo := Nat.mod_lt q_lo.toNat (by positivity : 0 < 2 ^ k)
  have hpow_split : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← pow_add]; congr 1; omega
  have hshl_eq : (q_hi.toNat * 2 ^ (64 - k)) % 2 ^ 64 = (q_hi.toNat % 2 ^ k) * 2 ^ (64 - k) := by
    have h1 : q_hi.toNat * 2 ^ (64 - k) = (q_hi.toNat / 2 ^ k) * 2 ^ 64 + (q_hi.toNat % 2 ^ k) * 2 ^ (64 - k) := by
      calc q_hi.toNat * 2 ^ (64 - k) = (2 ^ k * (q_hi.toNat / 2 ^ k) + q_hi.toNat % 2 ^ k) * 2 ^ (64 - k) := by rw [hdm_hi]
        _ = (q_hi.toNat / 2 ^ k) * (2 ^ k * 2 ^ (64 - k)) + (q_hi.toNat % 2 ^ k) * 2 ^ (64 - k) := by ring
        _ = _ := by rw [← hpow_split]
    rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt]
    calc (q_hi.toNat % 2 ^ k) * 2 ^ (64 - k) < 2 ^ k * 2 ^ (64 - k) := Nat.mul_lt_mul_of_pos_right hm_hi (by positivity)
      _ = 2 ^ 64 := hpow_split.symm
  rw [hshl_eq]
  have htot_eq : q_hi.toNat * 2 ^ 64 + q_lo.toNat =
      2 ^ k * ((q_hi.toNat / 2 ^ k) * 2 ^ 64 + (q_lo.toNat / 2 ^ k + (q_hi.toNat % 2 ^ k) * 2 ^ (64 - k))) +
      q_lo.toNat % 2 ^ k := by
    calc q_hi.toNat * 2 ^ 64 + q_lo.toNat
        = (2 ^ k * (q_hi.toNat / 2 ^ k) + q_hi.toNat % 2 ^ k) * 2 ^ 64 + (2 ^ k * (q_lo.toNat / 2 ^ k) + q_lo.toNat % 2 ^ k) := by rw [hdm_hi, hdm_lo]
      _ = 2 ^ k * ((q_hi.toNat / 2 ^ k) * 2 ^ 64 + q_lo.toNat / 2 ^ k) + (q_hi.toNat % 2 ^ k) * (2 ^ k * 2 ^ (64 - k)) + q_lo.toNat % 2 ^ k := by rw [hpow_split]; ring
      _ = _ := by ring
  rw [htot_eq, Nat.mul_add_div (by positivity : 0 < 2 ^ k), Nat.div_eq_of_lt hm_lo, Nat.add_zero]

private theorem word_hi_lt_of_u128_le {a b : Word} (h : u128 a b ≤ 2 ^ 125 + 1) : a.toNat < 2 ^ 63 := by
  unfold u128 at h; omega

private theorem s128_neg_of_hi_lt {mh ml : Word} (hhi : mh.toNat < 2 ^ 63) :
    s128 ((0#64 - mh) - (if BitVec.ult 0#64 ml then 1#64 else 0#64)) (0#64 - ml) = -((u128 mh ml : Nat) : Int) := by
  unfold s128 u128
  have hml := ml.isLt
  have hmh_i : mh.toInt = (mh.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
  have h0m : (0#64 - mh).toInt = -(mh.toNat : Int) := by
    rw [BitVec.toInt_sub, BitVec.toInt_zero, hmh_i]; exact int_bmod_neg_half hhi
  by_cases hlo0 : ml = 0#64
  · subst hlo0
    have hb0 : BitVec.ult 0#64 0#64 = false := by decide
    rw [if_neg (by rw [hb0]; decide), BitVec.sub_zero, h0m]; simp
  · have hlo_pos : 0 < ml.toNat := by
      by_contra h0; apply hlo0; apply BitVec.eq_of_toNat_eq; simp; omega
    have hb1 : BitVec.ult 0#64 ml = true := by rw [BitVec.ult_iff_toNat_lt]; simp; omega
    rw [if_pos hb1]
    have hlo_neg : (0#64 - ml).toNat = 2 ^ 64 - ml.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_zero, Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
    have h1i : (1#64 : Word).toInt = 1 := by decide
    have hhi_neg : ((0#64 - mh) - 1#64).toInt = -(mh.toNat : Int) - 1 := by
      rw [BitVec.toInt_sub, h0m, h1i]; exact int_bmod_neg_half_sub1 hhi
    rw [hhi_neg, hlo_neg]; omega

private theorem s128_pos_of_hi_lt {mh ml : Word} (hhi : mh.toNat < 2 ^ 63) :
    s128 mh ml = ((u128 mh ml : Nat) : Int) := by
  unfold s128 u128
  have hmh_i : mh.toInt = (mh.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
  rw [hmh_i]; push_cast; ring

/-- Exact signed 128-bit Q126 accuracy for `M[i][j]` when `0 < |ν| ≤ D / 2`!
Proves `e_nu ≤ e_D`, so `shift = e_nu - e_D - 1 ≤ -1` (`rsh = -shift ≥ 1`), ZERO overflow,
and `|s128(hi, lo) / 2^{126} - ν / D| ≤ 2^{-124}`! -/
theorem w6_mu_q126_bounds {nu_val D_val : Int} (hD : 0 < D_val) (hnu0 : nu_val ≠ 0)
    (hsr : 2 * |nu_val| ≤ D_val)
    {n2 n1 n0 en d2 d1 d0 ed q_hi q_lo : Word}
    (hn2 : 2 ^ 63 ≤ n2.toNat) (hd2 : 2 ^ 63 ≤ d2.toNat)
    (hen : |en.toInt| ≤ 2 ^ 25) (hed : |ed.toInt| ≤ 2 ^ 25)
    (hN_lo : (1 - (2 : ℝ) ^ (-160 : Int)) * ((nu_val.natAbs : Nat) : ℝ) ≤ (u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt)
    (hN_hi : (u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt ≤ ((nu_val.natAbs : Nat) : ℝ))
    (hD_lo : (1 - (2 : ℝ) ^ (-160 : Int)) * (D_val : ℝ) ≤ (u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt)
    (hD_hi : (u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt ≤ (D_val : ℝ))
    (hq_lo : 2 ^ 126 ≤ u128 q_hi q_lo)
    (hq_lb : (2 : ℝ) ^ 127 * (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ) - 2 ≤ (u128 q_hi q_lo : ℝ))
    (hq_ub : (u128 q_hi q_lo : ℝ) ≤ (2 : ℝ) ^ 127 * (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) :
    let e_diff := en - ed
    let shift := e_diff + signExtend12 (BitVec.ofNat 12 4095)
    let rsh := 0#64 - shift
    shift.toInt ≤ -1 ∧
    1 ≤ rsh.toInt ∧
    rsh.toInt = ed.toInt - en.toInt + 1 ∧
    (let mag_hi : Word :=
        if 128 ≤ rsh.toInt then 0#64
        else if 64 ≤ rsh.toInt then 0#64
        else q_hi >>> (rsh.toNat % 64)
     let mag_lo : Word :=
        if 128 ≤ rsh.toInt then 0#64
        else if 64 ≤ rsh.toInt then q_hi >>> ((rsh + signExtend12 (BitVec.ofNat 12 4032)).toNat % 64)
        else (q_lo >>> (rsh.toNat % 64)) ||| (q_hi <<< ((64#64 - rsh).toNat % 64))
     let res_lo : Word := if nu_val < 0 then 0#64 - mag_lo else mag_lo
     let res_hi : Word := if nu_val < 0 then (0#64 - mag_hi) - (if BitVec.ult 0#64 mag_lo then 1#64 else 0#64) else mag_hi
     |s128 res_hi res_lo| ≤ 2 ^ 125 + 4 ∧
     |((s128 res_hi res_lo : ℝ) / (2 : ℝ) ^ 126) - (nu_val : ℝ) / (D_val : ℝ)| ≤ 5 * (2 : ℝ) ^ (-127 : Int)) := by
  intro e_diff shift rsh
  have hen_b := abs_le.mp hen; have hed_b := abs_le.mp hed
  have hm1 : (signExtend12 (BitVec.ofNat 12 4095)).toInt = -1 := by decide
  have hed_int : e_diff.toInt = en.toInt - ed.toInt := by
    dsimp only [e_diff]; rw [BitVec.toInt_sub, int_bmod_small (by linarith only [hen_b.1, hed_b.2]) (by linarith only [hen_b.2, hed_b.1])]
  have hsh_int : shift.toInt = en.toInt - ed.toInt - 1 := by
    dsimp only [shift]; rw [BitVec.toInt_add, hed_int, hm1, int_bmod_small (by linarith only [hen_b.1, hed_b.2]) (by linarith only [hen_b.2, hed_b.1])]; ring
  -- Prove `en.toInt ≤ ed.toInt` from `2 * |nu_val| ≤ D_val`!
  have he_le : en.toInt ≤ ed.toInt := by
    by_contra hgt
    have hge1 : ed.toInt + 1 ≤ en.toInt := Int.add_one_le_iff.mpr (Int.not_le.mp hgt)
    have hN192_ge : (2 : ℝ) ^ 191 ≤ (u192 n2 n1 n0 : ℝ) := u192_ge_pow191_real hn2
    have hD192_lt : (u192 d2 d1 d0 : ℝ) < (2 : ℝ) ^ 192 := u192_lt_pow192_real d2 d1 d0
    have hpow : (2 : ℝ) ^ (ed.toInt + 1) ≤ (2 : ℝ) ^ en.toInt := zpow_le_zpow_right₀ (by norm_num) hge1
    have hpow2 : (2 : ℝ) ^ (ed.toInt + 1) = 2 * (2 : ℝ) ^ ed.toInt := by rw [zpow_add_one₀ (by norm_num)]; ring
    have hnu_r : ((nu_val.natAbs : Nat) : ℝ) = |(nu_val : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hsr_r : 2 * ((nu_val.natAbs : Nat) : ℝ) ≤ (D_val : ℝ) := by
      rw [hnu_r]; exact_mod_cast hsr
    have hp_pos : (0 : ℝ) < (2 : ℝ) ^ ed.toInt := by positivity
    have h1 : (2 : ℝ) ^ 192 * (2 : ℝ) ^ ed.toInt ≤ ((nu_val.natAbs : Nat) : ℝ) := by
      have hmul := mul_le_mul hN192_ge hpow (by positivity) (by positivity)
      have h192 : (2 : ℝ) ^ 192 = (2 : ℝ) ^ 191 * 2 := pow_succ (2 : ℝ) 191
      rw [hpow2, ← mul_assoc, ← h192] at hmul
      exact hmul.trans hN_hi
    have h2 : (D_val : ℝ) * (1 - (2 : ℝ) ^ (-160 : Int)) < (2 : ℝ) ^ 192 * (2 : ℝ) ^ ed.toInt := by
      have hlt := mul_lt_mul_of_pos_right hD192_lt hp_pos
      rw [mul_comm (D_val : ℝ)]
      exact hD_lo.trans_lt hlt
    have hhalf : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ (-160 : Int) := one_sub_two_zpow_ge_half (by decide)
    have hD_nn : (0 : ℝ) ≤ (D_val : ℝ) := by exact_mod_cast hD.le
    have h3 : (D_val : ℝ) * (1 / 2) ≤ (D_val : ℝ) * (1 - (2 : ℝ) ^ (-160 : Int)) :=
      mul_le_mul_of_nonneg_left hhalf hD_nn
    have h4 : (D_val : ℝ) * (1 / 2) < ((nu_val.natAbs : Nat) : ℝ) := (h3.trans_lt h2).trans_le h1
    linarith only [h4, hsr_r]
  have hrsh_int : rsh.toInt = ed.toInt - en.toInt + 1 := by
    dsimp only [rsh]
    rw [BitVec.toInt_sub, BitVec.toInt_zero, hsh_int,
      int_bmod_small (by linarith only [hen_b.1, hen_b.2, hed_b.1, hed_b.2]) (by linarith only [hen_b.1, hen_b.2, hed_b.1, hed_b.2])]
    ring
  refine ⟨by linarith only [hsh_int, he_le], by linarith only [hrsh_int, he_le], hrsh_int, ?_⟩
  intro mag_hi mag_lo res_lo res_hi
  set k : Nat := (ed.toInt - en.toInt + 1).toNat
  have hk_eq : (k : Int) = ed.toInt - en.toInt + 1 := Int.toNat_of_nonneg (by linarith only [he_le])
  have hk_ge1 : 1 ≤ k := by
    have : (1 : Int) ≤ (k : Int) := by linarith only [hk_eq, he_le]
    exact_mod_cast this
  have hk_lt63 : k < 2 ^ 63 := by
    have : (k : Int) < (2 ^ 63 : Int) := by linarith only [hk_eq, hen_b.1, hed_b.2]
    exact_mod_cast this
  have hrsh_nat : rsh.toNat = k := word_toNat_eq_of_toInt_eq_nat hk_lt63 (hrsh_int.trans hk_eq.symm)
  -- Exact unsigned 128-bit value of `(mag_hi, mag_lo)` = `u128 q_hi q_lo / 2^k` (or `0` when `k ≥ 128`)!
  have hmag_val : u128 mag_hi mag_lo = u128 q_hi q_lo / 2 ^ k := by
    dsimp only [mag_hi, mag_lo]
    by_cases h128 : 128 ≤ rsh.toInt
    · rw [if_pos h128, if_pos h128]
      unfold u128; simp only [BitVec.toNat_zero, zero_mul, add_zero]
      have hk128 : 128 ≤ k := by
        have : (128 : Int) ≤ (k : Int) := by linarith only [h128, hrsh_int, hk_eq]
        exact_mod_cast this
      have hlt : q_hi.toNat * 2 ^ 64 + q_lo.toNat < 2 ^ k :=
        lt_of_lt_of_le (u128_lt_pow128 q_hi q_lo) (Nat.pow_le_pow_right (by decide) hk128)
      exact (Nat.div_eq_of_lt hlt).symm
    · rw [if_neg h128, if_neg h128]
      have hk_lt128 : k < 128 := by
        have hlt_i : rsh.toInt < 128 := Int.not_le.mp h128
        have : (k : Int) < 128 := by linarith only [hlt_i, hrsh_int, hk_eq]
        exact_mod_cast this
      by_cases h64 : 64 ≤ rsh.toInt
      · rw [if_pos h64, if_pos h64]
        have hk64 : 64 ≤ k := by
          have : (64 : Int) ≤ (k : Int) := by linarith only [h64, hrsh_int, hk_eq]
          exact_mod_cast this
        have hs_nat : (rsh + signExtend12 (BitVec.ofNat 12 4032)).toNat = k - 64 :=
          word_add_m64_toNat hk64 hk_lt128 (hrsh_int.trans hk_eq.symm)
        rw [hs_nat, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hk64 hk_lt128)]
        exact u128_div_pow_ge64 q_hi q_lo hk64 hk_lt128
      · rw [if_neg h64, if_neg h64]
        have hk_lt64 : k < 64 := by
          have hlt_i : rsh.toInt < 64 := Int.not_le.mp h64
          have : (k : Int) < 64 := by linarith only [hlt_i, hrsh_int, hk_eq]
          exact_mod_cast this
        have h64mk_nat : (64#64 - rsh).toNat = 64 - k := word_sub_64_toNat hk_ge1 hk_lt64 hrsh_nat
        have h64mk_lt : 64 - k < 64 := Nat.sub_lt (by decide) hk_ge1
        rw [hrsh_nat, h64mk_nat, Nat.mod_eq_of_lt hk_lt64, Nat.mod_eq_of_lt h64mk_lt]
        exact u128_div_pow_lt64 q_hi q_lo hk_ge1 hk_lt64
  -- Bound `u128 mag_hi mag_lo` vs `2^126 * |nu_val| / D_val`!
  have hD_pos_r : (0 : ℝ) < (D_val : ℝ) := Int.cast_pos.mpr hD
  have hnu_abs_r : ((nu_val.natAbs : Nat) : ℝ) = |(nu_val : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hsr_r : |(nu_val : ℝ)| / (D_val : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hD_pos_r]
    have h2 : (2 : ℝ) * |(nu_val : ℝ)| ≤ (D_val : ℝ) := by exact_mod_cast hsr
    linarith only [h2]
  have hD192_pos : (0 : ℝ) < (u192 d2 d1 d0 : ℝ) := u192_pos_real hd2
  have hmag_approx :
      (2 : ℝ) ^ 126 * (|(nu_val : ℝ)| / (D_val : ℝ)) - 5 / 2 ≤ (u128 mag_hi mag_lo : ℝ) ∧
      (u128 mag_hi mag_lo : ℝ) ≤ (2 : ℝ) ^ 126 * (|(nu_val : ℝ)| / (D_val : ℝ)) + 1 := by
    have hq_div_lo : (u128 q_hi q_lo : ℝ) / ((2 ^ k : Nat) : ℝ) - 1 ≤ (u128 mag_hi mag_lo : ℝ) := by
      rw [hmag_val]
      have hdm := Nat.div_add_mod (u128 q_hi q_lo) (2 ^ k)
      have hml := Nat.mod_lt (u128 q_hi q_lo) (by positivity : 0 < 2 ^ k)
      have h1 : (u128 q_hi q_lo : ℝ) ≤ ((u128 q_hi q_lo / 2 ^ k : Nat) : ℝ) * ((2 ^ k : Nat) : ℝ) + ((2 ^ k : Nat) : ℝ) := by
        have hnat : u128 q_hi q_lo ≤ (u128 q_hi q_lo / 2 ^ k) * 2 ^ k + 2 ^ k := by
          calc u128 q_hi q_lo = 2 ^ k * (u128 q_hi q_lo / 2 ^ k) + u128 q_hi q_lo % 2 ^ k := hdm.symm
            _ ≤ 2 ^ k * (u128 q_hi q_lo / 2 ^ k) + 2 ^ k := Nat.add_le_add_left (Nat.le_of_lt hml) _
            _ = (u128 q_hi q_lo / 2 ^ k) * 2 ^ k + 2 ^ k := by rw [Nat.mul_comm]
        exact_mod_cast hnat
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), add_mul, one_mul]
      exact h1
    have hq_div_hi : (u128 mag_hi mag_lo : ℝ) ≤ (u128 q_hi q_lo : ℝ) / ((2 ^ k : Nat) : ℝ) := by
      rw [hmag_val, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (u128 q_hi q_lo) (2 ^ k)
    have hpow_k : ((2 ^ k : Nat) : ℝ) = (2 : ℝ) ^ (ed.toInt - en.toInt + 1) := by
      rw [← hk_eq]; push_cast; rw [zpow_natCast]
    have hscale : (2 : ℝ) ^ 127 / ((2 ^ k : Nat) : ℝ) = (2 : ℝ) ^ 126 * (2 : ℝ) ^ (en.toInt - ed.toInt) := by
      rw [hpow_k, zpow_add_one₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num),
        show (2 : ℝ) ^ 127 = (2 : ℝ) ^ 126 * 2 from pow_succ (2 : ℝ) 126]
      generalize (2 : ℝ) ^ 126 = p126
      have he1 : (2 : ℝ) ^ en.toInt ≠ 0 := (by positivity : (0 : ℝ) < (2 : ℝ) ^ en.toInt).ne'
      have he2 : (2 : ℝ) ^ ed.toInt ≠ 0 := (by positivity : (0 : ℝ) < (2 : ℝ) ^ ed.toInt).ne'
      field_simp
    have hratio_lo : (1 - (2 : ℝ) ^ (-160 : Int)) * (|(nu_val : ℝ)| / (D_val : ℝ)) ≤
        ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt) := by
      rw [zpow_sub₀ (by norm_num)]
      have : ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * ((2 : ℝ) ^ en.toInt / (2 : ℝ) ^ ed.toInt) =
          ((u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt) / ((u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt) := by ring
      rw [this, ← hnu_abs_r]
      have h1 := div_le_div_of_nonneg_right hN_lo hD_pos_r.le
      have h2 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt)
        (by positivity : (0 : ℝ) < (u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt) hD_hi
      rw [← mul_div_assoc]; exact h1.trans h2
    have hratio_hi : ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt) ≤
        (1 + (2 : ℝ) ^ (-159 : Int)) * (|(nu_val : ℝ)| / (D_val : ℝ)) := by
      rw [zpow_sub₀ (by norm_num)]
      have : ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * ((2 : ℝ) ^ en.toInt / (2 : ℝ) ^ ed.toInt) =
          ((u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt) / ((u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt) := by ring
      rw [this, ← hnu_abs_r]
      have h1 := div_le_div₀ (Nat.cast_nonneg _) hN_hi (by positivity) hD_lo
      have hinv : 1 / (1 - (2 : ℝ) ^ (-160 : Int)) ≤ 1 + (2 : ℝ) ^ (-159 : Int) :=
        one_div_one_sub_two_zpow (by decide)
      have hrew : ((nu_val.natAbs : Nat) : ℝ) / ((1 - (2 : ℝ) ^ (-160 : Int)) * (D_val : ℝ)) =
          (1 / (1 - (2 : ℝ) ^ (-160 : Int))) * (((nu_val.natAbs : Nat) : ℝ) / (D_val : ℝ)) := by
        rw [one_div_mul_eq_div, div_div, mul_comm (D_val : ℝ)]
      rw [hrew] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hinv (div_nonneg (Nat.cast_nonneg _) hD_pos_r.le))
    have h2k_ge : (2 : ℝ) ≤ ((2 ^ k : Nat) : ℝ) := by
      have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk_ge1
      exact_mod_cast this
    constructor
    · have h1 : ((2 : ℝ) ^ 127 * (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ) - 2) / ((2 ^ k : Nat) : ℝ) ≤
          (u128 q_hi q_lo : ℝ) / ((2 ^ k : Nat) : ℝ) := div_le_div_of_nonneg_right hq_lb (by positivity)
      have h2 : ((2 : ℝ) ^ 127 * (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) / ((2 ^ k : Nat) : ℝ) =
          (2 : ℝ) ^ 126 * (((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt)) := by
        rw [mul_left_comm ((2 : ℝ) ^ 126), ← hscale]; generalize (2 : ℝ) ^ 127 = p127; ring
      have h3 : (2 : ℝ) / ((2 ^ k : Nat) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr h2k_ge
      have h4 : (2 : ℝ) ^ 126 * ((2 : ℝ) ^ (-160 : Int) * (|(nu_val : ℝ)| / (D_val : ℝ))) ≤ 1 / 2 := by
        have hle1 : (2 : ℝ) ^ 126 * (2 : ℝ) ^ (-160 : Int) * (1 / 2) ≤ 1 / 2 := by
          rw [← zpow_natCast (2 : ℝ) 126, ← zpow_add₀ (by norm_num)]
          have hle := two_zpow_le_half (k := ((126 : Nat) : Int) + -160) (by decide)
          generalize (2 : ℝ) ^ (((126 : Nat) : Int) + -160) = e34 at hle ⊢
          linarith only [hle]
        have hmul := mul_le_mul_of_nonneg_left hsr_r (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 126) (two_zpow_nonneg (-160)))
        rw [← mul_assoc]
        exact hmul.trans hle1
      rw [sub_div, h2] at h1
      have hmul := mul_le_mul_of_nonneg_left hratio_lo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 126)
      have hsub_eq : (2 : ℝ) ^ 126 * ((1 - (2 : ℝ) ^ (-160 : Int)) * (|(nu_val : ℝ)| / (D_val : ℝ))) =
          (2 : ℝ) ^ 126 * (|(nu_val : ℝ)| / (D_val : ℝ)) - (2 : ℝ) ^ 126 * ((2 : ℝ) ^ (-160 : Int) * (|(nu_val : ℝ)| / (D_val : ℝ))) := by
        generalize (2 : ℝ) ^ 126 = p126; generalize (2 : ℝ) ^ (-160 : Int) = e160; ring
      rw [hsub_eq] at hmul
      generalize (2 : ℝ) ^ 126 = p126 at h1 h4 hmul ⊢
      generalize (2 : ℝ) ^ (-160 : Int) = e160 at h4 hmul
      linarith only [hq_div_lo, h1, h3, h4, hmul]
    · have h1 : (u128 q_hi q_lo : ℝ) / ((2 ^ k : Nat) : ℝ) ≤
          ((2 : ℝ) ^ 127 * (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) / ((2 ^ k : Nat) : ℝ) :=
        div_le_div_of_nonneg_right hq_ub (by positivity)
      have h2 : ((2 : ℝ) ^ 127 * (u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) / ((2 ^ k : Nat) : ℝ) =
          (2 : ℝ) ^ 126 * (((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt)) := by
        rw [mul_left_comm ((2 : ℝ) ^ 126), ← hscale]; generalize (2 : ℝ) ^ 127 = p127; ring
      have h3 : (2 : ℝ) ^ 126 * ((2 : ℝ) ^ (-159 : Int) * (|(nu_val : ℝ)| / (D_val : ℝ))) ≤ 1 := by
        have hle1 : (2 : ℝ) ^ 126 * (2 : ℝ) ^ (-159 : Int) * (1 / 2) ≤ 1 := by
          rw [← zpow_natCast (2 : ℝ) 126, ← zpow_add₀ (by norm_num)]
          have hle := two_zpow_le_half (k := ((126 : Nat) : Int) + -159) (by decide)
          generalize (2 : ℝ) ^ (((126 : Nat) : Int) + -159) = e33 at hle ⊢
          linarith only [hle]
        have hmul := mul_le_mul_of_nonneg_left hsr_r (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 126) (two_zpow_nonneg (-159)))
        rw [← mul_assoc]
        exact hmul.trans hle1
      rw [h2] at h1
      have hmul := mul_le_mul_of_nonneg_left hratio_hi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 126)
      have hadd_eq : (2 : ℝ) ^ 126 * ((1 + (2 : ℝ) ^ (-159 : Int)) * (|(nu_val : ℝ)| / (D_val : ℝ))) =
          (2 : ℝ) ^ 126 * (|(nu_val : ℝ)| / (D_val : ℝ)) + (2 : ℝ) ^ 126 * ((2 : ℝ) ^ (-159 : Int) * (|(nu_val : ℝ)| / (D_val : ℝ))) := by
        generalize (2 : ℝ) ^ 126 = p126; generalize (2 : ℝ) ^ (-159 : Int) = e159; ring
      rw [hadd_eq] at hmul
      generalize (2 : ℝ) ^ 126 = p126 at h1 h3 hmul ⊢
      generalize (2 : ℝ) ^ (-159 : Int) = e159 at h3 hmul
      linarith only [hq_div_hi, h1, h3, hmul]
  have hmag_le : u128 mag_hi mag_lo ≤ 2 ^ 125 + 1 := by
    have hmul : (2 : ℝ) ^ 126 * (|(nu_val : ℝ)| / (D_val : ℝ)) ≤ (2 : ℝ) ^ 126 * (1 / 2) :=
      mul_le_mul_of_nonneg_left hsr_r (by positivity)
    have h125 : (2 : ℝ) ^ 126 * (1 / 2) = (2 : ℝ) ^ 125 := by
      rw [show (126 : Nat) = 125 + 1 from rfl, pow_succ, mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, mul_one]
    have hr : (u128 mag_hi mag_lo : ℝ) ≤ (2 : ℝ) ^ 125 + 1 :=
      hmag_approx.2.trans (add_le_add (hmul.trans_eq h125) (le_refl 1))
    exact_mod_cast hr
  have hmag_hi_lt : mag_hi.toNat < 2 ^ 63 := word_hi_lt_of_u128_le hmag_le
  -- Exact signed value of `(res_hi, res_lo)`!
  have hs128_eq : s128 res_hi res_lo = if nu_val < 0 then -((u128 mag_hi mag_lo : Nat) : Int) else (u128 mag_hi mag_lo : Nat) := by
    dsimp only [res_hi, res_lo]
    by_cases hneg : nu_val < 0
    · rw [if_pos hneg, if_pos hneg, if_pos hneg]
      exact s128_neg_of_hi_lt hmag_hi_lt
    · rw [if_neg hneg, if_neg hneg, if_neg hneg]
      exact s128_pos_of_hi_lt hmag_hi_lt
  constructor
  · rw [hs128_eq]
    have hle4 : u128 mag_hi mag_lo ≤ 2 ^ 125 + 4 :=
      hmag_le.trans (Nat.add_le_add_left (by decide : 1 ≤ 4) (2 ^ 125))
    by_cases hneg : nu_val < 0
    · rw [if_pos hneg, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hle4
    · rw [if_neg hneg, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hle4
  · rw [hs128_eq]
    by_cases hneg : nu_val < 0
    · rw [if_pos hneg]
      have habs : |(nu_val : ℝ)| = -(nu_val : ℝ) := abs_of_neg (Int.cast_lt_zero.mpr hneg)
      rw [habs] at hmag_approx
      rw [abs_le]; push_cast
      have h1 : (5 / 2 : ℝ) / (2 : ℝ) ^ 126 ≤ 5 * (2 : ℝ) ^ (-127 : Int) := by
        rw [div_le_iff₀ (by positivity), mul_assoc, ← zpow_natCast (2 : ℝ) 126, ← zpow_add₀ (by norm_num),
          show (-127 : Int) + ((126 : Nat) : Int) = -1 from rfl]; norm_num
      have hp126 : (0 : ℝ) < (2 : ℝ) ^ 126 := by positivity
      have hd1 := div_le_div_of_nonneg_right hmag_approx.1 hp126.le
      have hd2 := div_le_div_of_nonneg_right hmag_approx.2 hp126.le
      rw [sub_div, mul_div_cancel_left₀ _ hp126.ne'] at hd1
      rw [add_div, mul_div_cancel_left₀ _ hp126.ne'] at hd2
      rw [neg_div] at hd1 hd2 ⊢
      have h13 : (1 : ℝ) / (2 : ℝ) ^ 126 ≤ (5 / 2 : ℝ) / (2 : ℝ) ^ 126 := div_le_div_of_nonneg_right (by norm_num) hp126.le
      generalize 5 * (2 : ℝ) ^ (-127 : Int) = e124 at h1 ⊢
      generalize (2 : ℝ) ^ 126 = p126 at h1 h13 hd1 hd2 ⊢
      constructor <;> linarith only [hd1, hd2, h1, h13]
    · rw [if_neg hneg]
      have habs : |(nu_val : ℝ)| = (nu_val : ℝ) := abs_of_nonneg (by exact_mod_cast (Int.not_lt.mp hneg))
      rw [habs] at hmag_approx
      rw [abs_le]; push_cast
      have h1 : (5 / 2 : ℝ) / (2 : ℝ) ^ 126 ≤ 5 * (2 : ℝ) ^ (-127 : Int) := by
        rw [div_le_iff₀ (by positivity), mul_assoc, ← zpow_natCast (2 : ℝ) 126, ← zpow_add₀ (by norm_num),
          show (-127 : Int) + ((126 : Nat) : Int) = -1 from rfl]; norm_num
      have hp126 : (0 : ℝ) < (2 : ℝ) ^ 126 := by positivity
      have hd1 := div_le_div_of_nonneg_right hmag_approx.1 hp126.le
      have hd2 := div_le_div_of_nonneg_right hmag_approx.2 hp126.le
      rw [sub_div, mul_div_cancel_left₀ _ hp126.ne'] at hd1
      rw [add_div, mul_div_cancel_left₀ _ hp126.ne'] at hd2
      have h13 : (1 : ℝ) / (2 : ℝ) ^ 126 ≤ (5 / 2 : ℝ) / (2 : ℝ) ^ 126 := div_le_div_of_nonneg_right (by norm_num) hp126.le
      generalize 5 * (2 : ℝ) ^ (-127 : Int) = e124 at h1 ⊢
      generalize (2 : ℝ) ^ 126 = p126 at h1 h13 hd1 hd2 ⊢
      constructor <;> linarith only [hd1, hd2, h1, h13]

/-! ## Section 3: Exact Cell Pointer & `extract_top192` Wrappers for `determinant` and `nu` -/

theorem w6_det_ptr_eq (heap idx : Nat) (hidx : idx ≤ 1024) :
    let stride : Word := ((BitVec.ofNat 20 69).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2584)
    let base : Word := (((BitVec.ofNat 20 17606).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 3328)) <<< 12
    (BitVec.ofNat 64 heap + base) + BitVec.ofNat 64 idx * stride =
      (CellLayout64.Cell.mk .determinant idx).pointer heap := by
  intro stride base
  have hs : stride = BitVec.ofNat 64 281112 := by decide
  have hb : base = BitVec.ofNat 64 295376519168 := by decide
  rw [hs, hb]
  unfold CellLayout64.Cell.pointer CellLayout64.Cell.offset
  have hdb : CellLayout64.Kind.determinant.base = 295376519152 := by decide
  have hds : CellLayout64.Kind.determinant.stride = 281112 := by decide
  rw [hdb, hds, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1; dsimp only; omega

theorem w6_nu_ptr_eq (heap row col : Nat) (hrow : row < 1024) (hcol : col < 1024) :
    let stride : Word := ((BitVec.ofNat 20 69).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2584)
    let base : Word := ((BitVec.ofNat 20 148608).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 672)
    (BitVec.ofNat 64 heap + base) + ((BitVec.ofNat 64 row <<< 10) + BitVec.ofNat 64 col) * stride =
      (CellLayout64.Cell.mk .nu (1024 * row + col)).pointer heap := by
  intro stride base
  have hs : stride = BitVec.ofNat 64 281112 := by decide
  have hb : base = BitVec.ofNat 64 608699040 := by decide
  have hsh : (BitVec.ofNat 64 row <<< 10) + BitVec.ofNat 64 col = BitVec.ofNat 64 (1024 * row + col) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : row < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : col < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : row * 2 ^ 10 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : row * 2 ^ 10 + col < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 1024 * row + col < 2 ^ 64)]
    omega
  rw [hs, hb, hsh]
  unfold CellLayout64.Cell.pointer CellLayout64.Cell.offset
  have hnb : CellLayout64.Kind.nu.base = 608699024 := by decide
  have hns : CellLayout64.Kind.nu.stride = 281112 := by decide
  rw [hnb, hns, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1; dsimp only; omega

private theorem digit32_value_lt_pow_real (ws : List Word) (hlim : ∀ w ∈ ws, w.toNat < 2 ^ 32) :
    (Digit32.value ws : ℝ) < (2 : ℝ) ^ (32 * ws.length) := by
  induction ws with
  | nil => simp [Digit32.value]
  | cons w rest ih =>
    have hw : (w.toNat : ℝ) < (2 : ℝ) ^ 32 := by exact_mod_cast hlim w List.mem_cons_self
    have hr : (Digit32.value rest : ℝ) < (2 : ℝ) ^ (32 * rest.length) :=
      ih (fun x hx => hlim x (List.mem_cons_of_mem _ hx))
    have hr_le : (Digit32.value rest : ℝ) + 1 ≤ (2 : ℝ) ^ (32 * rest.length) := by
      have h1 : Digit32.value rest + 1 ≤ 2 ^ (32 * rest.length) := by
        have hlt : Digit32.value rest < 2 ^ (32 * rest.length) := by exact_mod_cast hr
        omega
      exact_mod_cast h1
    simp only [Digit32.value, List.length_cons, Nat.cast_add, Nat.cast_mul]
    rw [show 32 * (rest.length + 1) = 32 + 32 * rest.length by omega, pow_add]
    have hbase : (Digit32.base : ℝ) = (2 : ℝ) ^ 32 := by unfold Digit32.base; norm_num
    rw [hbase]
    have hstep : (w.toNat : ℝ) + (2 : ℝ) ^ 32 * (Digit32.value rest : ℝ) <
        (2 : ℝ) ^ 32 * ((Digit32.value rest : ℝ) + 1) := by linarith only [hw]
    exact hstep.trans_le (mul_le_mul_of_nonneg_left hr_le (by positivity))

private theorem w6_exp_ub_of_bounds {e : Int} {u m : ℝ} {K : Nat}
    (hK : K ≤ 33554432) (hu : (2 : ℝ) ^ 191 ≤ u) (hhi : u * (2 : ℝ) ^ e ≤ m) (hm : m < (2 : ℝ) ^ K) :
    e ≤ 2 ^ 25 := by
  by_contra hgt; push_neg at hgt
  have h1 : (2 : ℝ) ^ ((191 : Int) + e) < (2 : ℝ) ^ (K : Int) := by
    rw [zpow_add₀ (by norm_num), show (191 : Int) = (191 : Nat) from rfl, zpow_natCast, zpow_natCast]
    exact ((mul_le_mul_of_nonneg_right hu (by positivity)).trans hhi).trans_lt hm
  have h2 : (2 : ℝ) ^ (K : Int) ≤ (2 : ℝ) ^ ((191 : Int) + e) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact not_le_of_gt h1 h2

/-- Helper: execute `JAL x1, fn_extract_top192` at `callerIdx` for ANY placed `CellLayout64.Cell`! -/
theorem w6_jal_extract_cell_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {callerIdx : Nat} (hcb : callerIdx < 2 ^ 40) (off21 : BitVec 21)
    (hcode : ((w6Image cfg).code[callerIdx]?).bind decodeInstruction = some (.base (.JAL .x1 off21)))
    (hlands : pcAt callerIdx + signExtend21 off21 = pcAt LBL_fn_extract_top192)
    (cell : CellLayout64.Cell) (hplaced : cell.placed) (hcap_le : cell.kind.capacity ≤ 2 ^ 20)
    (values : Heap) (s : State) (hpc : s.pc = pcAt callerIdx)
    (hx10 : s.getReg .x10 = cell.pointer (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) values) :
    ∃ t steps cycles,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = pcAt (callerIdx + 1) ∧
      t.mem = s.mem ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (if values cell = 0 then
        t.getReg .x10 = 0#64 ∧ t.getReg .x11 = 0#64 ∧ t.getReg .x12 = 0#64 ∧
        t.getReg .x13 = 0#64 ∧ t.getReg .x14 = 0#64
      else
        2 ^ 63 ≤ (t.getReg .x10).toNat ∧
        |(t.getReg .x13).toInt| ≤ 2 ^ 25 ∧
        t.getReg .x14 = (if values cell < 0 then 1#64 else 0#64) ∧
        (1 - (2 : ℝ) ^ (-160 : Int)) * (((values cell).natAbs : Nat) : ℝ) ≤
          (u192 (t.getReg .x10) (t.getReg .x11) (t.getReg .x12) : ℝ) * (2 : ℝ) ^ (t.getReg .x13).toInt ∧
        (u192 (t.getReg .x10) (t.getReg .x11) (t.getReg .x12) : ℝ) * (2 : ℝ) ^ (t.getReg .x13).toInt ≤
          (((values cell).natAbs : Nat) : ℝ)) ∧
      steps ≤ 451 ∧ cycles ≤ 451 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hports := hs.ext_ports hkp hp
  have hcell := hreal cell hplaced
  have hval_eq : Digit32Cell.value s (cell.pointer heap) = values cell := hcell.2
  have hjal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_extract_top192) hcb off21 hcode s hpc hlands
  let s1 := (s.setReg .x1 (pcAt (callerIdx + 1))).setPC (pcAt LBL_fn_extract_top192)
  have hs1_mem : s1.mem = s.mem := by simp [s1, mem_setPC, mem_setReg]
  have hs1_real : Realizes s1 heap values := realizes_of_memory hreal hs1_mem
  have hs1_valid : Digit32Cell.Valid s1 (cell.pointer heap) cell.kind.capacity := (hs1_real cell hplaced).1
  have hret_even : pcAt (callerIdx + 1) &&& ~~~1#64 = pcAt (callerIdx + 1) := pcAt_even (callerIdx + 1)
  obtain ⟨t, st, cy, cExt, ht_pc, ht_mem, ht_reg, ht_val, hst, hcy⟩ :=
    w6_extract_top192_at (cfg := cfg) (regs := regs) s1 (cell.pointer heap) (pcAt (callerIdx + 1))
      cell.kind.capacity rfl (by simp [s1, getReg_setPC, getReg_setReg_self]) hret_even
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx10)
      hs1_valid (hs1_valid.fits.trans hcap_le)
      (hports.length cell hplaced) (hports.sign cell hplaced)
      (fun i hi => hports.digit cell hplaced i (lt_of_lt_of_le hi hs1_valid.fits))
  have hval_s1 : Digit32Cell.value s1 (cell.pointer heap) = values cell := (hs1_real cell hplaced).2
  have hmag_eq : Digit32.value (Digit32Cell.words s1 (cell.pointer heap)) = (values cell).natAbs := by
    have hv := hval_s1
    unfold Digit32Cell.value Digit32Cell.signedValue at hv
    cases hsg : Digit32Cell.sign s1 (cell.pointer heap) <;> simp [hsg] at hv <;> omega
  rw [hval_s1, hmag_eq] at ht_val
  have ht_val25 :
      if values cell = 0 then
        t.getReg .x10 = 0#64 ∧ t.getReg .x11 = 0#64 ∧ t.getReg .x12 = 0#64 ∧
        t.getReg .x13 = 0#64 ∧ t.getReg .x14 = 0#64
      else
        2 ^ 63 ≤ (t.getReg .x10).toNat ∧
        |(t.getReg .x13).toInt| ≤ 2 ^ 25 ∧
        t.getReg .x14 = (if values cell < 0 then 1#64 else 0#64) ∧
        (1 - (2 : ℝ) ^ (-160 : Int)) * (((values cell).natAbs : Nat) : ℝ) ≤
          (u192 (t.getReg .x10) (t.getReg .x11) (t.getReg .x12) : ℝ) * (2 : ℝ) ^ (t.getReg .x13).toInt ∧
        (u192 (t.getReg .x10) (t.getReg .x11) (t.getReg .x12) : ℝ) * (2 : ℝ) ^ (t.getReg .x13).toInt ≤
          (((values cell).natAbs : Nat) : ℝ) := by
    by_cases hv0 : values cell = 0
    · rw [if_pos hv0] at ht_val ⊢; exact ht_val
    · rw [if_neg hv0] at ht_val ⊢
      obtain ⟨hm0, _, hsgn, hlo, hhi⟩ := ht_val
      refine ⟨hm0, ?_, hsgn, hlo, hhi⟩
      have hmag_pos : (1 : ℝ) ≤ ((values cell).natAbs : ℝ) := by
        exact_mod_cast (show 1 ≤ (values cell).natAbs by omega)
      have hlen : (Digit32Cell.words s1 (cell.pointer heap)).length ≤ 2 ^ 20 := by
        unfold Digit32Cell.words; rw [LimbMemory.readWords_length]; exact hs1_valid.fits.trans hcap_le
      have hws_lt : ((values cell).natAbs : ℝ) < (2 : ℝ) ^ (32 * (Digit32Cell.words s1 (cell.pointer heap)).length) := by
        rw [← hmag_eq]
        exact digit32_value_lt_pow_real (Digit32Cell.words s1 (cell.pointer heap)) hs1_valid.digits
      have hu_lo : (2 : ℝ) ^ 191 ≤ (u192 (t.getReg .x10) (t.getReg .x11) (t.getReg .x12) : ℝ) := u192_ge_pow191_real hm0
      have hu_hi : (u192 (t.getReg .x10) (t.getReg .x11) (t.getReg .x12) : ℝ) < (2 : ℝ) ^ 192 := u192_lt_pow192_real _ _ _
      have he_ub : (t.getReg .x13).toInt ≤ 2 ^ 25 :=
        w6_exp_ub_of_bounds (by clear hws_lt hlo hhi hreal hs1_real hports hcell hval_eq hval_s1 hmag_eq; omega) hu_lo hhi hws_lt
      have he_lb : -(2 ^ 25 : Int) ≤ (t.getReg .x13).toInt := by
        by_contra hlt; push_neg at hlt
        have h1 : (2 : ℝ) ^ (-1 : Int) < (2 : ℝ) ^ ((192 : Int) + (t.getReg .x13).toInt) := by
          rw [zpow_add₀ (by norm_num), show (192 : Int) = (192 : Nat) from rfl, zpow_natCast]
          have hh : (2 : ℝ) ^ (-1 : Int) ≤ (1 - (2 : ℝ) ^ (-160 : Int)) * ((values cell).natAbs : ℝ) := by
            have hhalf : (2 : ℝ) ^ (-1 : Int) ≤ 1 - (2 : ℝ) ^ (-160 : Int) := by
              rw [show (2 : ℝ) ^ (-1 : Int) = 1 / 2 by norm_num]; exact one_sub_two_zpow_ge_half (by decide)
            have := mul_le_mul hhalf hmag_pos zero_le_one (one_sub_two_zpow_nonneg (by decide))
            rwa [mul_one] at this
          exact (hh.trans hlo).trans_lt (mul_lt_mul_of_pos_right hu_hi (by positivity))
        have h2 : (2 : ℝ) ^ ((192 : Int) + (t.getReg .x13).toInt) ≤ (2 : ℝ) ^ (-1 : Int) :=
          zpow_le_zpow_right₀ (by norm_num) (by clear h1 hlo hhi hws_lt hreal hs1_real hports hcell; omega)
        exact not_le_of_gt h1 h2
      exact abs_le.mpr ⟨he_lb, he_ub⟩
  refine ⟨t, 1 + st, 1 + cy, hjal.trans cExt, ht_pc, ht_mem.trans hs1_mem, ?_, ht_val25, by omega, by omega⟩
  intro r hr
  rw [ht_reg r (by rcases hr with rfl | rfl | rfl <;> tauto)]
  simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  rcases hr with rfl | rfl | rfl <;> simp


/-! ## Section 4: `PrepWrites`, Address & `JAL` Helpers, and `w6_prep_r_loop_at` (`4043 → 4098`) -/

def PrepRLoopWrites (off : Nat) : Prop :=
  off ∈ ([120, 128, 152, 160, 184] : List Nat)

instance (off : Nat) : Decidable (PrepRLoopWrites off) :=
  inferInstanceAs (Decidable (off ∈ ([120, 128, 152, 160, 184] : List Nat)))

def PrepTDWrites (off : Nat) : Prop :=
  off ∈ ([128, 136, 184, 1312, 1320, 1328, 1336] : List Nat)

instance (off : Nat) : Decidable (PrepTDWrites off) :=
  inferInstanceAs (Decidable (off ∈ ([128, 136, 184, 1312, 1320, 1328, 1336] : List Nat)))

private theorem w6_ce_off_val : W6_CE_OFF = 9480 := rfl
theorem w6_b_off_val : W6_B_OFF = 10928 := rfl
theorem w6_mu_off_val : W6_MU_OFF = 12464 := rfl
private theorem w6_x_off_val : W6_X_OFF = 602288 := rfl

def PrepBLoopFrom (i0 : Nat) (off : Nat) : Prop :=
  off ∈ ([120, 128, 136, 1312, 1320, 1328, 1336] : List Nat) ∨
  (∃ idx, i0 ≤ idx ∧ idx < 192 ∧ off = W6_B_OFF + idx * 8)

theorem not_prepBLoopFrom_of_lt {i0 off : Nat}
    (h1 : off ∉ ([120, 128, 136, 1312, 1320, 1328, 1336] : List Nat))
    (h2 : off < W6_B_OFF) : ¬ PrepBLoopFrom i0 off := by
  rintro (h | ⟨_, _, _, h⟩)
  · exact h1 h
  · omega

theorem not_prepBLoopFrom_self (i : Nat) : ¬ PrepBLoopFrom (i + 1) (W6_B_OFF + i * 8) := by
  rintro (h | ⟨idx, h1, _, h3⟩)
  · have := w6_b_off_val; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · omega

def PrepMjLoopFrom (i0 j0 : Nat) (off : Nat) : Prop :=
  off ∈ ([128, 136, 144] : List Nat) ∨
  (∃ j w, j0 ≤ j ∧ j < 192 ∧ w < 2 ∧ off = W6_MU_OFF + ((i0 * 192 + j) * 2 + w) * 8)

def PrepMiLoopFrom (i0 : Nat) (off : Nat) : Prop :=
  off ∈ ([120, 128, 136, 144, 1312, 1320, 1328, 1336] : List Nat) ∨
  (∃ i j w, i0 ≤ i ∧ i < 192 ∧ j < 192 ∧ w < 2 ∧ off = W6_MU_OFF + ((i * 192 + j) * 2 + w) * 8)

def PrepWrites (off : Nat) : Prop :=
  off ∈ ([120, 128, 136, 144, 152, 160, 176, 184,
          1280, 1288, 1296, 1304, 1312, 1320, 1328, 1336] : List Nat) ∨
  (W6_B_OFF ≤ off ∧ off < W6_X_OFF)

theorem w6_t192_addr_eq (heap baseOff k : Nat) (hbase : baseOff < 2048) (hk : k < 4) :
    (BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 baseOff)) +
      signExtend12 (BitVec.ofNat 12 (8 * k)) = w6Addr heap (baseOff + 8 * k) := by
  rw [signExtend12_ofNat_small hbase, signExtend12_ofNat_small (by omega),
    ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold w6Addr; congr 1; omega

private theorem w6_ce_addr_eq (heap r : Nat) (hr : r ≤ 180) :
    let x3 : Word := ((BitVec.ofNat 20 2).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 1288)
    (BitVec.ofNat 64 (heap + W6_BASE_OFF) + x3) + (BitVec.ofNat 64 r <<< 3) = w6CEAddr heap r := by
  intro x3
  have hx3 : x3 = BitVec.ofNat 64 W6_CE_OFF := by decide
  have hsh : BitVec.ofNat 64 r <<< 3 = BitVec.ofNat 64 (r * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), Nat.mod_eq_of_lt (by omega : r * 8 < 2 ^ 64)]
  rw [hx3, hsh, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold w6CEAddr w6Addr; congr 1; omega

theorem w6_b_addr_eq (heap i : Nat) (hi : i < 192) :
    let x3 : Word := ((BitVec.ofNat 20 3).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2736)
    (BitVec.ofNat 64 (heap + W6_BASE_OFF) + x3) + (BitVec.ofNat 64 i <<< 3) = w6BAddr heap i := by
  intro x3
  have hx3 : x3 = BitVec.ofNat 64 W6_B_OFF := by decide
  have hsh : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (i * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i * 8 < 2 ^ 64)]
  rw [hx3, hsh, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold w6BAddr w6Addr; congr 1; omega

theorem w6_mu_addr_eq (heap i j : Nat) (hi : i < 192) (hj : j < 192) :
    let x3 : Word := ((BitVec.ofNat 20 3).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 176)
    let idx : Word := (BitVec.ofNat 64 i * (0#64 + signExtend12 (BitVec.ofNat 12 192)) + BitVec.ofNat 64 j) <<< 4
    (BitVec.ofNat 64 (heap + W6_BASE_OFF) + x3) + idx = w6MuAddr heap i j 0 ∧
    ((BitVec.ofNat 64 (heap + W6_BASE_OFF) + x3) + idx) + signExtend12 (BitVec.ofNat 12 8) = w6MuAddr heap i j 1 := by
  intro x3 idx
  have hx3 : x3 = BitVec.ofNat 64 W6_MU_OFF := by decide
  have h192 : (0#64 + signExtend12 (BitVec.ofNat 12 192)) = BitVec.ofNat 64 192 := by decide
  have hidx : idx = BitVec.ofNat 64 ((i * 192 + j) * 2 * 8) := by
    dsimp only [idx]; rw [h192, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : i * 192 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (i * 192 + j) * 2 ^ 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (i * 192 + j) * 2 * 8 < 2 ^ 64)]; omega
  have h0 : (BitVec.ofNat 64 (heap + W6_BASE_OFF) + x3) + idx = w6MuAddr heap i j 0 := by
    rw [hx3, hidx, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    unfold w6MuAddr w6Addr; congr 1; omega
  refine ⟨h0, ?_⟩
  rw [h0, signExtend12_ofNat_small (by decide)]
  unfold w6MuAddr w6Addr; rw [← BitVec.ofNat_add]; congr 1; omega

theorem w6_jal_div192_at {cfg : W6Config} {regs : Option MemoryRegions}
    {callerIdx : Nat} (hcb : callerIdx < 2 ^ 40) (off21 : BitVec 21)
    (hcode : ((w6Image cfg).code[callerIdx]?).bind decodeInstruction = some (.base (.JAL .x1 off21)))
    (hlands : pcAt callerIdx + signExtend21 off21 = pcAt LBL_fn_div192_to_128)
    (s : State) (n2 n1 n0 d2 d1 d0 : Word)
    (hpc : s.pc = pcAt callerIdx)
    (hn2 : s.getReg .x10 = n2) (hn1 : s.getReg .x11 = n1) (hn0 : s.getReg .x12 = n0)
    (hd2 : s.getReg .x13 = d2) (hd1 : s.getReg .x14 = d1) (hd0 : s.getReg .x15 = d0)
    (hnorm_n : 2 ^ 63 ≤ n2.toNat) (hnorm_d : 2 ^ 63 ≤ d2.toNat) :
    let N := u192 n2 n1 n0
    let D := u192 d2 d1 d0
    ∃ t steps cycles,
      Cps (w6Image cfg) regs s t steps cycles ∧
      t.pc = pcAt (callerIdx + 1) ∧
      t.mem = s.mem ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      2 ^ 126 ≤ u128 (t.getReg .x10) (t.getReg .x11) ∧
      ((2 : ℝ) ^ 127 * (N : ℝ)) / (D : ℝ) - 2 ≤ (u128 (t.getReg .x10) (t.getReg .x11) : ℝ) ∧
      (u128 (t.getReg .x10) (t.getReg .x11) : ℝ) ≤ ((2 : ℝ) ^ 127 * (N : ℝ)) / (D : ℝ) ∧
      steps ≤ 4201 ∧ cycles ≤ 4201 := by
  have hjal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_div192_to_128) hcb off21 hcode s hpc hlands
  let s1 := (s.setReg .x1 (pcAt (callerIdx + 1))).setPC (pcAt LBL_fn_div192_to_128)
  obtain ⟨t, st, cy, cDiv, ht_pc, ht_mem, ht_reg, _, hq_ge, hq_lb, hq_ub, hst, hcy⟩ :=
    w6_div192_to_128_at (cfg := cfg) (regs := regs) s1 n2 n1 n0 d2 d1 d0 (pcAt (callerIdx + 1)) rfl
      (by simp [s1, getReg_setPC, getReg_setReg_self]) (pcAt_even (callerIdx + 1))
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hn2)
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hn1)
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hn0)
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hd2)
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hd1)
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hd0)
      hnorm_n hnorm_d
  refine ⟨t, 1 + st, 1 + cy, hjal.trans cDiv, ht_pc, ht_mem.trans (by simp [s1, mem_setPC, mem_setReg]),
    fun r hr => ?_, hq_ge, hq_lb, hq_ub, by omega, by omega⟩
  rw [ht_reg r (by rcases hr with rfl | rfl | rfl <;> tauto)]
  simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  rcases hr with rfl | rfl | rfl <;> simp

private theorem w6_jal_rth_root_at {cfg : W6Config} {regs : Option MemoryRegions}
    {callerIdx : Nat} (hcb : callerIdx < 2 ^ 40) (off21 : BitVec 21)
    (hcode : ((w6Image cfg).code[callerIdx]?).bind decodeInstruction = some (.base (.JAL .x1 off21)))
    (hlands : pcAt callerIdx + signExtend21 off21 = pcAt LBL_fn_f64_rth_root)
    (s : State) (tm te : Word) (r : Nat)
    (hpc : s.pc = pcAt callerIdx)
    (htm_r : s.getReg .x10 = tm) (hte_r : s.getReg .x11 = te) (hr_r : s.getReg .x12 = BitVec.ofNat 64 r)
    (htm : 2 ^ 63 ≤ tm.toNat) (hte : |te.toInt| ≤ 2 ^ 27) (hr1 : 1 ≤ r) (hr2 : r ≤ 180) :
    ∃ t steps cycles,
      Cps (w6Image cfg) regs s t steps cycles ∧
      t.pc = pcAt (callerIdx + 1) ∧
      t.mem = s.mem ∧
      (∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → t.getReg reg = s.getReg reg) ∧
      2 ^ 63 ≤ (t.getReg .x10).toNat ∧
      |(t.getReg .x11).toInt| ≤ 2 ^ 28 ∧
      (1 - (2 : ℝ) ^ (-49 : Int)) * (f64Val tm te) ^ ((1 : ℝ) / (r : ℝ)) ≤ f64Val (t.getReg .x10) (t.getReg .x11) ∧
      f64Val (t.getReg .x10) (t.getReg .x11) ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * (f64Val tm te) ^ ((1 : ℝ) / (r : ℝ)) ∧
      steps ≤ 14001 ∧ cycles ≤ 18001 := by
  have hjal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_f64_rth_root) hcb off21 hcode s hpc hlands
  let s1 := (s.setReg .x1 (pcAt (callerIdx + 1))).setPC (pcAt LBL_fn_f64_rth_root)
  obtain ⟨t, st, cy, cRt, ht_pc, ht_mem, ht_reg, hm_lo, he_bd, hlo, hhi, hst, hcy⟩ :=
    w6_f64_rth_root_at (cfg := cfg) (regs := regs) s1 tm te (pcAt (callerIdx + 1)) r rfl
      (by simp [s1, getReg_setPC, getReg_setReg_self]) (pcAt_even (callerIdx + 1))
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact htm_r)
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hte_r)
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hr_r)
      htm hte hr1 hr2
  refine ⟨t, 1 + st, 1 + cy, hjal.trans cRt, ht_pc, ht_mem.trans (by simp [s1, mem_setPC, mem_setReg]),
    fun reg hreg => ?_, hm_lo, he_bd, hlo, hhi, by omega, by omega⟩
  rw [ht_reg reg hreg]
  simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  rcases hreg with rfl | rfl | rfl <;> simp

private theorem w6_jal_f64_mul_at {cfg : W6Config} {regs : Option MemoryRegions}
    {callerIdx : Nat} (hcb : callerIdx < 2 ^ 40) (off21 : BitVec 21)
    (hcode : ((w6Image cfg).code[callerIdx]?).bind decodeInstruction = some (.base (.JAL .x1 off21)))
    (hlands : pcAt callerIdx + signExtend21 off21 = pcAt LBL_fn_f64_mul)
    (s : State) (m1 e1 m2 e2 : Word)
    (hpc : s.pc = pcAt callerIdx)
    (hm1_r : s.getReg .x10 = m1) (he1_r : s.getReg .x11 = e1)
    (hm2_r : s.getReg .x12 = m2) (he2_r : s.getReg .x13 = e2)
    (hm1 : 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ^ 63 ≤ m2.toNat)
    (he1 : |e1.toInt| ≤ 2 ^ 50) (he2 : |e2.toInt| ≤ 2 ^ 50) :
    ∃ t steps cycles,
      Cps (w6Image cfg) regs s t steps cycles ∧
      t.pc = pcAt (callerIdx + 1) ∧
      t.mem = s.mem ∧
      (∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → t.getReg reg = s.getReg reg) ∧
      2 ^ 63 ≤ (t.getReg .x10).toNat ∧
      (t.getReg .x11).toInt ∈ Set.Icc (e1.toInt + e2.toInt + 63) (e1.toInt + e2.toInt + 64) ∧
      (1 - (2 : ℝ) ^ (-62 : Int)) * (f64Val m1 e1 * f64Val m2 e2) ≤ f64Val (t.getReg .x10) (t.getReg .x11) ∧
      f64Val (t.getReg .x10) (t.getReg .x11) ≤ f64Val m1 e1 * f64Val m2 e2 ∧
      steps ≤ 9 ∧ cycles ≤ 10 := by
  have hjal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_f64_mul) hcb off21 hcode s hpc hlands
  let s1 := (s.setReg .x1 (pcAt (callerIdx + 1))).setPC (pcAt LBL_fn_f64_mul)
  obtain ⟨t, st, cy, cMul, ht_pc, ht_mem, ht_reg, hm_lo, he_bd, hlo, hhi, hst, hcy⟩ :=
    w6_f64_mul_at (cfg := cfg) (regs := regs) s1 m1 e1 m2 e2 (pcAt (callerIdx + 1)) rfl
      (by simp [s1, getReg_setPC, getReg_setReg_self]) (pcAt_even (callerIdx + 1))
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hm1_r)
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact he1_r)
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hm2_r)
      (by simp [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact he2_r)
      hm1 hm2 he1 he2
  refine ⟨t, 1 + st, 1 + cy, hjal.trans cMul, ht_pc, ht_mem.trans (by simp [s1, mem_setPC, mem_setReg]),
    fun reg hreg => ?_, hm_lo, he_bd, hlo, hhi, by omega, by omega⟩
  rw [ht_reg reg (by rcases hreg with rfl | rfl | rfl <;> decide) (by rcases hreg with rfl | rfl | rfl <;> decide)
    (by rcases hreg with rfl | rfl | rfl <;> decide)]
  simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  rcases hreg with rfl | rfl | rfl <;> simp

private theorem getMem_of_mem_eq {s1 s2 : State} (h : s1.mem = s2.mem) (a : Word) :
    s1.getMem a = s2.getMem a := by
  simp only [MachineState.getMem, h]

theorem w6_ofNat_add1 {a : Nat} (ha : a + 1 < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 1) = BitVec.ofNat 64 (a + 1) := by
  rw [signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add]

theorem w6_ofNat_sub1 {a : Nat} (ha1 : 1 ≤ a) (ha2 : a < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (a - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (signExtend12 (BitVec.ofNat 12 4095)).toNat = 2 ^ 64 - 1 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, Nat.mod_eq_of_lt ha2,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a - 1 < 2 ^ 64)]
  have : a + (2 ^ 64 - 1) = (a - 1) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Exact execution of `prep_r_loop` (`4043 → 4098`): computes the minimum radius
`R2 = f64Val R_man R_exp` over `r = 1..s` and records argmin `bestR ∈ [1, s]` in `CTRL_S_EFF`! -/
theorem w6_prep_r_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (pos s_len : Nat) (hs1 : 1 ≤ s_len) (hs160 : s_len ≤ 180) (hpos_s : pos + s_len ≤ 1024)
    (values : Heap) (hD_pos : ∀ r ≤ s_len, 0 < values (CellLayout64.Cell.mk .determinant (pos + r)))
    (d0_2 d0_1 d0_0 d0_e : Word)
    (hd0_2 : 2 ^ 63 ≤ d0_2.toNat) (hd0_e : |d0_e.toInt| ≤ 2 ^ 25)
    (hd0_lo : (1 - (2 : ℝ) ^ (-160 : Int)) * (values (CellLayout64.Cell.mk .determinant pos) : ℝ) ≤
      (u192 d0_2 d0_1 d0_0 : ℝ) * (2 : ℝ) ^ d0_e.toInt)
    (hd0_hi : (u192 d0_2 d0_1 d0_0 : ℝ) * (2 : ℝ) ^ d0_e.toInt ≤
      (values (CellLayout64.Cell.mk .determinant pos) : ℝ))
    (rem r : Nat) (hrem : r + rem = s_len + 1) (hr1 : 1 ≤ r)
    (s : State) (hpc : s.pc = pcAt 4043)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hce : W6CEValid s (w6Heap cfg p k a b) s_len)
    (hpos_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hs_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_S) = BitVec.ofNat 64 s_len)
    (hr_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_TMP0) = BitVec.ofNat 64 r)
    (ht0 : s.getMem (w6Addr (w6Heap cfg p k a b) 1280) = d0_2)
    (ht1 : s.getMem (w6Addr (w6Heap cfg p k a b) 1288) = d0_1)
    (ht2 : s.getMem (w6Addr (w6Heap cfg p k a b) 1296) = d0_0)
    (ht3 : s.getMem (w6Addr (w6Heap cfg p k a b) 1304) = d0_e)
    (bestM bestE : Word) (bestR : Nat)
    (hbm_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_MAN) = bestM)
    (hbe_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_EXP) = bestE)
    (hbr_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 bestR)
    (hinv : if r = 1 then bestE = BitVec.ofNat 64 1000000000 ∧ bestM = 0#64 ∧ bestR = 1
            else 1 ≤ bestR ∧ bestR < r ∧ 2 ^ 63 ≤ bestM.toNat ∧ |bestE.toInt| ≤ 2 ^ 29 ∧
              (let C (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
                ((values (CellLayout64.Cell.mk .determinant (pos + q)) : ℝ) /
                 (values (CellLayout64.Cell.mk .determinant pos) : ℝ)) ^ ((1 : ℝ) / (q : ℝ))
               (1 - (2 : ℝ) ^ (-47 : Int)) * C bestR ≤ f64Val bestM bestE ∧
               f64Val bestM bestE ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C bestR ∧
               ∀ q, 1 ≤ q → q < r → f64Val bestM bestE ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C q)) :
    ∃ t steps cycles bestM' bestE' bestR',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = pcAt 4098 ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites (w6Heap cfg p k a b) s t PrepRLoopWrites ∧
      t.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_MAN) = bestM' ∧
      t.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_EXP) = bestE' ∧
      t.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 bestR' ∧
      1 ≤ bestR' ∧ bestR' ≤ s_len ∧ 2 ^ 63 ≤ bestM'.toNat ∧ |bestE'.toInt| ≤ 2 ^ 29 ∧
      (let C (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
        ((values (CellLayout64.Cell.mk .determinant (pos + q)) : ℝ) /
         (values (CellLayout64.Cell.mk .determinant pos) : ℝ)) ^ ((1 : ℝ) / (q : ℝ))
       (1 - (2 : ℝ) ^ (-47 : Int)) * C bestR' ≤ f64Val bestM' bestE' ∧
       f64Val bestM' bestE' ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C bestR' ∧
       ∀ q, 1 ≤ q → q ≤ s_len → f64Val bestM' bestE' ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C q) ∧
      steps ≤ 19000 * rem + 4 ∧ cycles ≤ 24000 * rem + 4 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  let C (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
    ((values (CellLayout64.Cell.mk .determinant (pos + q)) : ℝ) /
     (values (CellLayout64.Cell.mk .determinant pos) : ℝ)) ^ ((1 : ℝ) / (q : ℝ))
  induction rem generalizing r s bestM bestE bestR with
  | zero =>
    have hr_gt : s_len < r := by omega
    have hr_ne1 : r ≠ 1 := by omega
    rw [if_neg hr_ne1] at hinv
    obtain ⟨hbr1, hbr_lt, hbm_lo, hbe_bd, hc_lo, hc_hi, hc_all⟩ := hinv
    have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4043 25 rfl (by decide) _ rfl) s hpc
      (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hr_m
    let s01 := (s.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 4044)
    have c1 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_fp128Prep_at cfg 4044 26 rfl (by decide) _ rfl) s01 rfl
      (by simp only [s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_CUR_S (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_S * 8) (by decide) (by decide))
      (by simp only [s01, getMem_setPC, getMem_setReg]; exact hs_m)
    let s02 := (s01.setReg .x3 (BitVec.ofNat 64 s_len)).setPC (pcAt 4045)
    have hlt : BitVec.slt (BitVec.ofNat 64 s_len) (BitVec.ofNat 64 r) = true := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s_len < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), if_pos (by omega), if_pos (by omega)]
      omega
    have c2 := w6_step_blt_lt (regions := regs) (target := 4098) (by decide) .x3 .x2 _
      (w6_code_fp128Prep_at cfg 4045 27 rfl (by decide) _ rfl) s02 rfl
      (by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hlt) (by decide)
    refine ⟨_, 3, 3, bestM, bestE, bestR, (c0.trans c1).trans c2, rfl,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx28,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx29,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      W6OnlyWrites.of_mem_eq (by simp only [s02, s01, mem_setPC, mem_setReg_eq]),
      by simpa only [s02, s01, getMem_setPC, getMem_setReg] using hbm_m,
      by simpa only [s02, s01, getMem_setPC, getMem_setReg] using hbe_m,
      by simpa only [s02, s01, getMem_setPC, getMem_setReg] using hbr_m,
      hbr1, by omega, hbm_lo, hbe_bd, ⟨hc_lo, hc_hi, fun q hq1 hq2 => hc_all q hq1 (by omega)⟩,
      by omega, by omega⟩
  | succ rem' ih =>
    have hr_le : r ≤ s_len := by omega
    -- 1. Loop check (`4043..4045` not taken) + load `pos` (`4046`) + compute `D_{pos+r}` ptr (`4047..4055`)
    have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4043 25 rfl (by decide) _ rfl) s hpc
      (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hr_m
    let s01 := (s.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 4044)
    have c1 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_fp128Prep_at cfg 4044 26 rfl (by decide) _ rfl) s01 rfl
      (by simp only [s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_CUR_S (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_S * 8) (by decide) (by decide))
      (by simp only [s01, getMem_setPC, getMem_setReg]; exact hs_m)
    let s02 := (s01.setReg .x3 (BitVec.ofNat 64 s_len)).setPC (pcAt 4045)
    have hge : BitVec.slt (BitVec.ofNat 64 s_len) (BitVec.ofNat 64 r) = false := by
      rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s_len < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), if_pos (by omega), if_pos (by omega)]
      omega
    have c2 := w6_step_blt_ge (regions := regs) (by decide) .x3 .x2 _
      (w6_code_fp128Prep_at cfg 4045 27 rfl (by decide) _ rfl) s02 rfl
      (by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hge)
    let s03 := s02.setPC (pcAt 4046)
    have c3 := w6_step_ld (regions := regs) (by decide) .x4 .x28 _
      (w6_code_fp128Prep_at cfg 4046 28 rfl (by decide) _ rfl) s03 rfl
      (by simp only [s03, s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide))
      (by simp only [s03, s02, s01, getMem_setPC, getMem_setReg]; exact hpos_m)
    let s04 := (s03.setReg .x4 (BitVec.ofNat 64 pos)).setPC (pcAt 4047)
    have c4 := w6_cps_alu_slice (regions := regs) sp_29_9 (by decide)
      (w6_code_slice_fp128Prep cfg 29 9 (by decide) sp_29_9 sp_29_9_eq) (by decide) s04 rfl
    let u0 := (execAluList (((s.setReg .x2 (BitVec.ofNat 64 r)).setReg .x3 (BitVec.ofNat 64 s_len)).setReg .x4 (BitVec.ofNat 64 pos)) sp_29_9).setPC (pcAt 4056)
    have c_u0 : Cps (w6Image cfg) regs s u0 13 14 := by
      have p := (((c0.trans c1).trans c2).trans c3).trans c4
      refine cps_finish p ?_ rfl rfl
      simp only [u0, s04, s03, s02, s01, setPC_setReg_comm, setPC_overwrite, execAluList_setPC_comm]; rfl
    have hu0_mem : u0.mem = s.mem := by simp only [u0, mem_setPC, mem_execAluList, mem_setReg]
    have hu0_28 : u0.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx28
    have hu0_29 : u0.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx29
    have hu0_30 : u0.getReg .x30 = s.getReg .x30 := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    have hu0_10 : u0.getReg .x10 = (CellLayout64.Cell.mk .determinant (pos + r)).pointer heap := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hx29, ← BitVec.ofNat_add]
      exact w6_det_ptr_eq heap (pos + r) (by omega)
    -- 2. Call `fn_extract_top192(D_{pos+r})` (`4056`)
    obtain ⟨u1, st1, cy1, cExt, hu1_pc, hu1_mem, hu1_keep, hu1_val, hst1, hcy1⟩ :=
      w6_jal_extract_cell_at hs hkp hp (callerIdx := 4056) (by decide) (BitVec.ofNat 21 2096364)
        (w6_code_fp128Prep_at cfg 4056 38 rfl (by decide) _ rfl) (by decide)
        (CellLayout64.Cell.mk .determinant (pos + r)) (by change pos + r < 1025; omega)
        (by show CellLayout64.Kind.determinant.capacity ≤ 2 ^ 20; decide) values u0 rfl hu0_10 (realizes_of_memory hreal hu0_mem)
    have hDr_pos : 0 < values (CellLayout64.Cell.mk .determinant (pos + r)) := hD_pos r hr_le
    have hDr_ne0 : values (CellLayout64.Cell.mk .determinant (pos + r)) ≠ 0 := by omega
    rw [if_neg hDr_ne0] at hu1_val
    obtain ⟨hn2, hen, _, hNr_lo, hNr_hi⟩ := hu1_val
    have hDr_nat : (((values (CellLayout64.Cell.mk .determinant (pos + r))).natAbs : Nat) : ℝ) =
        (values (CellLayout64.Cell.mk .determinant (pos + r)) : ℝ) := by
      have hna : ((values (CellLayout64.Cell.mk .determinant (pos + r))).natAbs : Int) =
          values (CellLayout64.Cell.mk .determinant (pos + r)) := Int.natAbs_of_nonneg (by omega)
      rw [← Int.cast_natCast, hna]
    rw [hDr_nat] at hNr_lo hNr_hi
    have hu1_mem' : u1.mem = s.mem := hu1_mem.trans hu0_mem
    have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (hu1_keep .x28 (Or.inl rfl)).trans hu0_28
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 heap := (hu1_keep .x29 (Or.inr (Or.inl rfl))).trans hu0_29
    have hu1_30 : u1.getReg .x30 = s.getReg .x30 := (hu1_keep .x30 (Or.inr (Or.inr rfl))).trans hu0_30
    -- 3. `4057..4064`: store `e_r - e_D0` in `CTRL_TMP1` (`128`), load `D_pos` into `x13..x15`
    let nr2 := u1.getReg .x10; let nr1 := u1.getReg .x11; let nr0 := u1.getReg .x12; let ner := u1.getReg .x13
    have c5 := w6_cps_alu_slice (regions := regs) sp_39_2 (by decide)
      (w6_code_slice_fp128Prep cfg 39 2 (by decide) sp_39_2 sp_39_2_eq) (by decide) u1 hu1_pc
    let u2 := (execAluList u1 sp_39_2).setPC (pcAt 4059)
    have hu2_x3 : u2.getReg .x3 = BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 1280) := by
      simp only [u2, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu1_28]
      simp
    have hu2_mem : u2.mem = s.mem := by simp only [u2, mem_setPC, mem_execAluList, hu1_mem']
    have hu2_r : ∀ reg, reg ≠ .x3 → u2.getReg reg = u1.getReg reg := fun reg hne => by
      simp only [u2, getReg_setPC]
      exact getReg_execAluList_not_mem u1 sp_39_2 reg (by simp [aluDestReg, hne])
    have c6 := w6_step_ld (regions := regs) (by decide) .x4 .x3 _
      (w6_code_fp128Prep_at cfg 4059 41 rfl (by decide) _ rfl) u2 rfl
      (by rw [hu2_x3]; exact w6_t192_addr_eq heap 1280 3 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1304) (by decide) (by decide)) (by simp [MachineState.getMem, hu2_mem]; exact ht3)
    let u21 := (u2.setReg .x4 d0_e).setPC (pcAt 4060)
    have c7 := w6_step_sub (regions := regs) (by decide) .x4 .x13 .x4
      (w6_code_fp128Prep_at cfg 4060 42 rfl (by decide) _ rfl) u21 rfl
      (val := ner - d0_e) (by simp only [u21, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x13 (by decide)]; rfl)
    let u22 := (u21.setReg .x4 (ner - d0_e)).setPC (pcAt 4061)
    have c8 := w6_step_sd (regions := regs) (by decide) .x28 .x4 _
      (w6_code_fp128Prep_at cfg 4061 43 rfl (by decide) _ rfl) u22 rfl
      (addr := w6CtrlAddr heap CTRL_TMP1) (val := ner - d0_e)
      (by simp only [u22, u21, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x28 (by decide), hu1_28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide))
      (by simp only [u22, u21, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u3 := ((u2.setReg .x4 (ner - d0_e)).setMem (w6CtrlAddr heap CTRL_TMP1) (ner - d0_e)).setPC (pcAt 4062)
    have c_u3 : Cps (w6Image cfg) regs u1 u3 5 5 := by
      refine cps_finish (((c5.trans c6).trans c7).trans c8) ?_ rfl rfl
      simp only [u3, u22, u21, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, setReg_overwrite]
    have hu3_fw : W6OnlyWrites heap s u3 PrepRLoopWrites := by
      have h1 : W6OnlyWrites heap s (u2.setReg .x4 (ner - d0_e)) PrepRLoopWrites :=
        W6OnlyWrites.of_mem_eq (by simp [mem_setReg, hu2_mem])
      have h2 : W6OnlyWrites heap (u2.setReg .x4 (ner - d0_e)) u3 PrepRLoopWrites :=
        (W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP1) (s := u2.setReg .x4 (ner - d0_e))
          (v := ner - d0_e) (P := PrepRLoopWrites) (by decide) (by decide)).trans
          (W6OnlyWrites.of_mem_eq (mem_setPC _ _))
      exact h1.trans h2
    have c9 := w6_step_ld (regions := regs) (by decide) .x13 .x3 _
      (w6_code_fp128Prep_at cfg 4062 44 rfl (by decide) _ rfl) u3 rfl (val := d0_2)
      (by simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_x3]; exact w6_t192_addr_eq heap 1280 0 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1280) (by decide) (by decide))
      (by rw [hu3_fw.read_w6 (by decide) (by decide) (by decide) hsp]; exact ht0)
    let u31 := (u3.setReg .x13 d0_2).setPC (pcAt 4063)
    have c10 := w6_step_ld (regions := regs) (by decide) .x14 .x3 _
      (w6_code_fp128Prep_at cfg 4063 45 rfl (by decide) _ rfl) u31 rfl (val := d0_1)
      (by simp only [u31, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_x3]; exact w6_t192_addr_eq heap 1280 1 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1288) (by decide) (by decide))
      (by simp only [u31, getMem_setPC, getMem_setReg]; rw [hu3_fw.read_w6 (by decide) (by decide) (by decide) hsp]; exact ht1)
    let u32 := (u31.setReg .x14 d0_1).setPC (pcAt 4064)
    have c11 := w6_step_ld (regions := regs) (by decide) .x15 .x3 _
      (w6_code_fp128Prep_at cfg 4064 46 rfl (by decide) _ rfl) u32 rfl (val := d0_0)
      (by simp only [u32, u31, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_x3]; exact w6_t192_addr_eq heap 1280 2 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1296) (by decide) (by decide))
      (by simp only [u32, u31, getMem_setPC, getMem_setReg]; rw [hu3_fw.read_w6 (by decide) (by decide) (by decide) hsp]; exact ht2)
    let u33 := (u32.setReg .x15 d0_0).setPC (pcAt 4065)
    -- 4. Call `fn_div192_to_128` (`4065`) + normalize `(m1, e1)` (`4066..4071`)
    obtain ⟨u4, st4, cy4, cDiv, hu4_pc, hu4_mem, hu4_keep, hq_ge, hq_lb, hq_ub, hst4, hcy4⟩ :=
      w6_jal_div192_at (cfg := cfg) (regs := regs) (callerIdx := 4065) (by decide) (BitVec.ofNat 21 2096536)
        (w6_code_fp128Prep_at cfg 4065 47 rfl (by decide) _ rfl) (by decide)
        u33 nr2 nr1 nr0 d0_2 d0_1 d0_0 rfl
        (by simp only [u33, u32, u31, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x10 (by decide)]; rfl)
        (by simp only [u33, u32, u31, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x11 (by decide)]; rfl)
        (by simp only [u33, u32, u31, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x12 (by decide)]; rfl)
        (by simp only [u33, u32, u31, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        (by simp only [u33, u32, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        (by simp only [u33, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        hn2 hd0_2
    have hu4_fw : W6OnlyWrites heap s u4 PrepRLoopWrites :=
      hu3_fw.trans (W6OnlyWrites.of_mem_eq (by rw [hu4_mem]; simp [u33, u32, u31, mem_setPC, mem_setReg]))
    have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [hu4_keep .x28 (Or.inl rfl)]; simp only [u33, u32, u31, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x28 (by decide), hu1_28]
    have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu4_keep .x29 (Or.inr (Or.inl rfl))]; simp only [u33, u32, u31, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x29 (by decide), hu1_29]
    have hu4_30 : u4.getReg .x30 = s.getReg .x30 := by
      rw [hu4_keep .x30 (Or.inr (Or.inr rfl))]; simp only [u33, u32, u31, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x30 (by decide), hu1_30]
    have hu4_tmp1 : u4.getMem (w6CtrlAddr heap CTRL_TMP1) = ner - d0_e := by
      rw [getMem_of_mem_eq hu4_mem _]
      simp only [u33, u32, u31, u3, getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq
    have c12 := w6_step_ld (regions := regs) (by decide) .x11 .x28 _
      (w6_code_fp128Prep_at cfg 4066 48 rfl (by decide) _ rfl) u4 hu4_pc
      (by rw [hu4_28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide)) hu4_tmp1
    let e0_r := (ner - d0_e) + signExtend12 (BitVec.ofNat 12 4033)
    let u41 := (u4.setReg .x11 (ner - d0_e)).setPC (pcAt 4067)
    have c13 := w6_step_addi (regions := regs) (by decide) .x11 .x11 _
      (w6_code_fp128Prep_at cfg 4067 49 rfl (by decide) _ rfl) u41 rfl (val := e0_r)
      (by dsimp only [u41]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
    let u42 := (u41.setReg .x11 e0_r).setPC (pcAt 4068)
    let qhi := u4.getReg .x10
    let m1 : Word := if BitVec.slt qhi 0#64 then qhi else qhi <<< 1
    let e1 : Word := if BitVec.slt qhi 0#64 then e0_r else e0_r + signExtend12 (BitVec.ofNat 12 4095)
    have hrat := w6_det_ratio_f64_bounds (Int.cast_pos.mpr hDr_pos) (Int.cast_pos.mpr (hD_pos 0 (by omega)))
      hn2 hd0_2 hen hd0_e hNr_lo hNr_hi hd0_lo hd0_hi hq_ge hq_lb hq_ub
    obtain ⟨hm1_ge, he1_bd, hm1_lo, hm1_hi⟩ := hrat
    have hnorm1 : ∃ u5 s5 c5,
        Cps (w6Image cfg) regs u42 u5 s5 c5 ∧
        u5.pc = pcAt 4071 ∧ u5.mem = u4.mem ∧
        u5.getReg .x10 = m1 ∧ u5.getReg .x11 = e1 ∧
        u5.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        u5.getReg .x29 = BitVec.ofNat 64 heap ∧ u5.getReg .x30 = s.getReg .x30 ∧
        s5 ≤ 3 ∧ c5 ≤ 3 := by
      by_cases hneg : BitVec.slt qhi 0#64 = true
      · have cb := w6_step_blt_lt (regions := regs) (target := 4071) (by decide) .x10 .x0 _
          (w6_code_fp128Prep_at cfg 4068 50 rfl (by decide) _ rfl) u42 rfl
          (by simp only [u42, u41, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hneg) (by decide)
        refine ⟨_, 1, 1, cb, rfl, by simp [u42, u41, mem_setPC, mem_setReg],
          by dsimp only [m1, u42, u41]; rw [if_pos hneg, getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ (by decide)],
          by dsimp only [e1, u42, u41]; rw [if_pos hneg, getReg_setPC, getReg_setPC, getReg_setReg_self _ _ (by decide)],
          by simp only [u42, u41, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_28,
          by simp only [u42, u41, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_29,
          by simp only [u42, u41, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_30,
          by omega, by omega⟩
      · have hfal : BitVec.slt qhi 0#64 = false := Bool.eq_false_iff.mpr hneg
        have cb := w6_step_blt_ge (regions := regs) (by decide) .x10 .x0 _
          (w6_code_fp128Prep_at cfg 4068 50 rfl (by decide) _ rfl) u42 rfl
          (by simp only [u42, u41, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hfal)
        have cs := w6_cps_alu_slice (regions := regs) sp_51_2 (by decide)
          (w6_code_slice_fp128Prep cfg 51 2 (by decide) sp_51_2 sp_51_2_eq) (by decide) (u42.setPC (pcAt 4069)) rfl
        refine ⟨_, 3, 3, cb.trans cs, rfl, by simp [u42, u41, mem_setPC, mem_execAluList, mem_setReg],
          by simp only [m1, hneg, ↓reduceIte, u42, u41, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl,
          by simp only [e1, hneg, ↓reduceIte, u42, u41, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte],
          by simp only [u42, u41, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu4_28,
          by simp only [u42, u41, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu4_29,
          by simp only [u42, u41, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu4_30,
          by omega, by omega⟩
    obtain ⟨u5, s5, c5, cN1, hu5_pc, hu5_mem, hu5_10, hu5_11, hu5_28, hu5_29, hu5_30, hs5, hc5⟩ := hnorm1
    -- 5. Load `r` (`4071`) + call `fn_f64_rth_root` (`4072`)
    have hu5_r : u5.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 r := by
      rw [getMem_of_mem_eq hu5_mem _, getMem_of_mem_eq hu4_mem _]
      simp only [u33, u32, u31, u3, getMem_setPC, getMem_setReg]
      rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (heap := heap) (i := CTRL_TMP0) (j := CTRL_TMP1) (by decide) (by decide) (by decide) hsp),
        getMem_setReg, getMem_of_mem_eq hu2_mem _]
      exact hr_m
    have c14 := w6_step_ld (regions := regs) (by decide) .x12 .x28 _
      (w6_code_fp128Prep_at cfg 4071 53 rfl (by decide) _ rfl) u5 hu5_pc
      (by rw [hu5_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hu5_r
    let u51 := (u5.setReg .x12 (BitVec.ofNat 64 r)).setPC (pcAt 4072)
    obtain ⟨u6, st6, cy6, cRt, hu6_pc, hu6_mem, hu6_keep, hm2_ge, he2_bd, hrt_lo, hrt_hi, hst6, hcy6⟩ :=
      w6_jal_rth_root_at (cfg := cfg) (regs := regs) (callerIdx := 4072) (by decide) (BitVec.ofNat 21 2096820)
        (w6_code_fp128Prep_at cfg 4072 54 rfl (by decide) _ rfl) (by decide) u51 m1 e1 r rfl
        (by simp only [u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_10)
        (by simp only [u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_11)
        (by simp only [u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        hm1_ge he1_bd hr1 (by omega)
    have hu6_fw : W6OnlyWrites heap s u6 PrepRLoopWrites :=
      hu4_fw.trans (W6OnlyWrites.of_mem_eq (by rw [hu6_mem]; simp [u51, mem_setPC, mem_setReg, hu5_mem]))
    have hu6_28 : u6.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [hu6_keep .x28 (Or.inl rfl)]; simp only [u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_28
    have hu6_29 : u6.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu6_keep .x29 (Or.inr (Or.inl rfl))]; simp only [u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_29
    have hu6_30 : u6.getReg .x30 = s.getReg .x30 := by
      rw [hu6_keep .x30 (Or.inr (Or.inr rfl))]; simp only [u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_30
    -- 6. Load `cePackedTable[r]` (`4073..4083`) + call `fn_f64_mul` (`4084`)
    have hu6_r : u6.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 r := by
      rw [getMem_of_mem_eq hu6_mem _]; simp only [u51, getMem_setPC, getMem_setReg]; exact hu5_r
    have c15 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4073 55 rfl (by decide) _ rfl) u6 hu6_pc
      (by rw [hu6_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hu6_r
    let u61 := (u6.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 4074)
    have c16 := w6_cps_alu_slice (regions := regs) sp_56_5 (by decide)
      (w6_code_slice_fp128Prep cfg 56 5 (by decide) sp_56_5 sp_56_5_eq) (by decide) u61 rfl
    let u62 := (execAluList u61 sp_56_5).setPC (pcAt 4079)
    let ceW : Word := BitVec.ofNat 64 (cePackedTable.getD r 0)
    have hce_off_ok : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_CE_OFF + r * 8) % 8 = 0 ∧ ¬ PrepRLoopWrites (W6_CE_OFF + r * 8) := by
      have h1 := w6_ce_off_val; have h2 := w6_extra_bytes_val
      refine ⟨by omega, by omega, ?_⟩
      unfold PrepRLoopWrites; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hce_u6 : u6.getMem (w6CEAddr heap r) = ceW := by
      unfold w6CEAddr
      rw [hu6_fw.read_w6 hce_off_ok.1 hce_off_ok.2.1 hce_off_ok.2.2 hsp]
      exact hce r hr1 hr_le
    have hu62_x3 : u62.getReg .x3 = w6CEAddr heap r := by
      have h28 : u61.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
        dsimp only [u61]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hu6_28
      have h2 : u61.getReg .x2 = BitVec.ofNat 64 r := by
        dsimp only [u61]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]
      simp only [u62, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, h28, h2]
      exact w6_ce_addr_eq heap r (by omega)
    have c17 := w6_step_ld (regions := regs) (by decide) .x4 .x3 _
      (w6_code_fp128Prep_at cfg 4079 61 rfl (by decide) _ rfl) u62 rfl
      (addr := w6CEAddr heap r) (val := ceW)
      (by rw [hu62_x3, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero])
      (hs.w6_rw hkp hp (off := W6_CE_OFF + r * 8) hce_off_ok.1 hce_off_ok.2.1)
      (by simp only [u62, u61, getMem_setPC, getMem_execAluList, getMem_setReg]; exact hce_u6)
    let u63 := (u62.setReg .x4 ceW).setPC (pcAt 4080)
    have c18 := w6_cps_alu_slice (regions := regs) sp_62_4 (by decide)
      (w6_code_slice_fp128Prep cfg 62 4 (by decide) sp_62_4 sp_62_4_eq) (by decide) u63 rfl
    let u64 := (execAluList u63 sp_62_4).setPC (pcAt 4084)
    have hu62_keep : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → u62.getReg reg = u6.getReg reg := fun reg h2 h3 => by
      dsimp only [u62]; rw [getReg_setPC, getReg_execAluList_not_mem u61 sp_56_5 reg (by simp [aluDestReg, h2, h3])]
      dsimp only [u61]; rw [getReg_setPC, getReg_setReg_ne _ _ _ h2.symm]
    have hu64_keep : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x12 → reg ≠ .x13 → u64.getReg reg = u6.getReg reg :=
      fun reg h2 h3 h4 h12 h13 => by
        dsimp only [u64]; rw [getReg_setPC, getReg_execAluList_not_mem u63 sp_62_4 reg (by simp [aluDestReg, h12, h13])]
        dsimp only [u63]; rw [getReg_setPC, getReg_setReg_ne _ _ _ h4.symm]
        exact hu62_keep reg h2 h3
    let ceM : Word := (ceW >>> 8) <<< 8
    let ceE : Word := (ceW &&& signExtend12 (BitVec.ofNat 12 255)) + signExtend12 (BitVec.ofNat 12 3968)
    have hce_bd := cePackedTable_bounds hr1 (by omega)
    obtain ⟨hceM_lo, hceE_bd, hce_lo, hce_hi⟩ := hce_bd
    obtain ⟨u7, st7, cy7, cMul, hu7_pc, hu7_mem, hu7_keep, hcm_lo, hce_rng, hmul_lo, hmul_hi, hst7, hcy7⟩ :=
      w6_jal_f64_mul_at (cfg := cfg) (regs := regs) (callerIdx := 4084) (by decide) (BitVec.ofNat 21 2096624)
        (w6_code_fp128Prep_at cfg 4084 66 rfl (by decide) _ rfl) (by decide)
        u64 (u6.getReg .x10) (u6.getReg .x11) ceM ceE rfl
        (hu64_keep .x10 (by decide) (by decide) (by decide) (by decide) (by decide))
        (hu64_keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          have h4 : u63.getReg .x4 = ceW := by dsimp only [u63]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]
          simp only [u64, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, h4]; rfl)
        (by
          have h4 : u63.getReg .x4 = ceW := by dsimp only [u63]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]
          simp only [u64, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, h4]; rfl)
        hm2_ge hceM_lo (he2_bd.trans (by norm_num)) (hceE_bd.trans (by norm_num))
    let candM := u7.getReg .x10
    let candE := u7.getReg .x11
    have hcandE_bd : |candE.toInt| ≤ 2 ^ 29 := by
      dsimp only [candE]
      have h1 := abs_le.mp he2_bd; have h2 := abs_le.mp hceE_bd
      have hrng := Set.mem_Icc.mp hce_rng
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hrng.1, hrng.2]
    -- Prove `(1 - 2^-47) * C r ≤ f64Val candM candE ≤ (1 + 2^-47) * C r`!
    have hcand_bounds : (1 - (2 : ℝ) ^ (-47 : Int)) * C r ≤ f64Val candM candE ∧
        f64Val candM candE ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C r := by
      have hDr_pos_r : (0 : ℝ) < (values (CellLayout64.Cell.mk .determinant (pos + r)) : ℝ) := Int.cast_pos.mpr hDr_pos
      have hD0_pos_r : (0 : ℝ) < (values (CellLayout64.Cell.mk .determinant pos) : ℝ) := Int.cast_pos.mpr (hD_pos 0 (by omega))
      set ratio : ℝ := (values (CellLayout64.Cell.mk .determinant (pos + r)) : ℝ) / (values (CellLayout64.Cell.mk .determinant pos) : ℝ)
      have hrat_pos : 0 < ratio := div_pos hDr_pos_r hD0_pos_r
      have hinvr_pos : 0 < (1 : ℝ) / (r : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
      have hinvr_le1 : (1 : ℝ) / (r : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hr1
      have hrt1_lo : (1 - (2 : ℝ) ^ (-61 : Int)) * ratio ^ ((1 : ℝ) / (r : ℝ)) ≤ (f64Val m1 e1) ^ ((1 : ℝ) / (r : ℝ)) := by
        have h1 := Real.rpow_le_rpow (mul_nonneg (one_sub_two_zpow_nonneg (k := -61) (by decide)) hrat_pos.le) hm1_lo hinvr_pos.le
        rw [Real.mul_rpow (one_sub_two_zpow_nonneg (k := -61) (by decide)) hrat_pos.le] at h1
        have hle1 : 1 - (2 : ℝ) ^ (-61 : Int) ≤ 1 := sub_le_self 1 (two_zpow_nonneg (-61))
        have h2 : (1 - (2 : ℝ) ^ (-61 : Int)) ≤ (1 - (2 : ℝ) ^ (-61 : Int)) ^ ((1 : ℝ) / (r : ℝ)) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge (one_sub_two_zpow_pos (k := -61) (by decide)) hle1 hinvr_le1
        exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h1
      have hrt1_hi : (f64Val m1 e1) ^ ((1 : ℝ) / (r : ℝ)) ≤ (1 + (2 : ℝ) ^ (-159 : Int)) * ratio ^ ((1 : ℝ) / (r : ℝ)) := by
        have hm1_hi' : f64Val m1 e1 ≤ (1 + (2 : ℝ) ^ (-159 : Int)) * ratio := hm1_hi
        have h1 := Real.rpow_le_rpow (by unfold f64Val; positivity) hm1_hi' hinvr_pos.le
        have hge1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-159 : Int) := le_add_of_nonneg_right (two_zpow_nonneg (-159))
        rw [Real.mul_rpow (zero_le_one.trans hge1) hrat_pos.le] at h1
        have h2 : (1 + (2 : ℝ) ^ (-159 : Int)) ^ ((1 : ℝ) / (r : ℝ)) ≤ 1 + (2 : ℝ) ^ (-159 : Int) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hge1 hinvr_le1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      set gR : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 r : Rat) : ℝ)
      have hgR_pos : 0 < gR := mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (prep_gammaBarRatCE180_ge_one hr1 (by omega)))
      have hCr_eq : C r = gR * ratio ^ ((1 : ℝ) / (r : ℝ)) := rfl
      constructor
      · have hprod_lo : (1 - (2 : ℝ) ^ (-49 : Int)) * (1 - (2 : ℝ) ^ (-61 : Int)) * ratio ^ ((1 : ℝ) / (r : ℝ)) ≤
            f64Val (u6.getReg .x10) (u6.getReg .x11) := by
          have := mul_le_mul_of_nonneg_left hrt1_lo (one_sub_two_zpow_nonneg (k := -49) (by decide))
          rw [← mul_assoc] at this; exact this.trans hrt_lo
        have hmul2 := mul_le_mul hprod_lo hce_lo (by positivity) (by unfold f64Val; positivity)
        have hmul3 := (mul_le_mul_of_nonneg_left hmul2 (one_sub_two_zpow_nonneg (k := -62) (by decide))).trans hmul_lo
        have hnum : (1 - (2 : ℝ) ^ (-47 : Int)) ≤ (1 - (2 : ℝ) ^ (-62 : Int)) * ((1 - (2 : ℝ) ^ (-49 : Int)) * (1 - (2 : ℝ) ^ (-61 : Int))) * (1 - (2 : ℝ) ^ (-52 : Int)) := by
          have h1 := one_sub_mul_one_sub_ge (two_zpow_nonneg (-49)) (two_zpow_nonneg (-61))
          have h2 := one_sub_mul_one_sub_ge (two_zpow_nonneg (-62)) (add_nonneg (two_zpow_nonneg (-49)) (two_zpow_nonneg (-61)))
          have h3 := one_sub_mul_one_sub_ge (add_nonneg (two_zpow_nonneg (-62)) (add_nonneg (two_zpow_nonneg (-49)) (two_zpow_nonneg (-61)))) (two_zpow_nonneg (-52))
          have ha : (2 : ℝ) ^ (-62 : Int) ≤ (2 : ℝ) ^ (-49 : Int) := two_zpow_le_zpow (by decide)
          have hb : (2 : ℝ) ^ (-61 : Int) ≤ (2 : ℝ) ^ (-49 : Int) := two_zpow_le_zpow (by decide)
          have hc : (2 : ℝ) ^ (-52 : Int) ≤ (2 : ℝ) ^ (-49 : Int) := two_zpow_le_zpow (by decide)
          have hd : 4 * (2 : ℝ) ^ (-49 : Int) = (2 : ℝ) ^ (-47 : Int) := by
            rw [show (-47 : Int) = (2 : Int) + -49 from rfl, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (2 : Int) = 4 by norm_num]
          have hnn1 : 0 ≤ 1 - (2 : ℝ) ^ (-62 : Int) := one_sub_two_zpow_nonneg (by decide)
          have hnn2 : 0 ≤ 1 - (2 : ℝ) ^ (-52 : Int) := one_sub_two_zpow_nonneg (by decide)
          have hs1 := mul_le_mul_of_nonneg_left h1 hnn1
          have hs2 := mul_le_mul_of_nonneg_right (h2.trans hs1) hnn2
          have hs3 := h3.trans hs2
          generalize (2 : ℝ) ^ (-62 : Int) = e62 at ha hs3 ⊢
          generalize (2 : ℝ) ^ (-61 : Int) = e61 at hb hs3 ⊢
          generalize (2 : ℝ) ^ (-52 : Int) = e52 at hc hs3 ⊢
          generalize (2 : ℝ) ^ (-49 : Int) = e49 at ha hb hc hd hs3 ⊢
          generalize (2 : ℝ) ^ (-47 : Int) = e47 at hd ⊢
          linarith only [hs3, ha, hb, hc, hd]
        have hCr_nn : 0 ≤ C r := by rw [hCr_eq]; positivity
        have hrew : (1 - (2 : ℝ) ^ (-62 : Int)) * ((1 - (2 : ℝ) ^ (-49 : Int)) * (1 - (2 : ℝ) ^ (-61 : Int)) * ratio ^ ((1 : ℝ) / (r : ℝ)) * ((1 - (2 : ℝ) ^ (-52 : Int)) * gR)) =
            ((1 - (2 : ℝ) ^ (-62 : Int)) * ((1 - (2 : ℝ) ^ (-49 : Int)) * (1 - (2 : ℝ) ^ (-61 : Int))) * (1 - (2 : ℝ) ^ (-52 : Int))) * C r := by
          rw [hCr_eq]
          generalize (2 : ℝ) ^ (-62 : Int) = e62; generalize (2 : ℝ) ^ (-49 : Int) = e49
          generalize (2 : ℝ) ^ (-61 : Int) = e61; generalize (2 : ℝ) ^ (-52 : Int) = e52; ring
        rw [hrew] at hmul3
        exact (mul_le_mul_of_nonneg_right hnum hCr_nn).trans hmul3
      · have hprod_hi : f64Val (u6.getReg .x10) (u6.getReg .x11) ≤
            (1 + (2 : ℝ) ^ (-53 : Int)) * (1 + (2 : ℝ) ^ (-159 : Int)) * ratio ^ ((1 : ℝ) / (r : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hrt1_hi (add_nonneg zero_le_one (two_zpow_nonneg (-53)))
          rw [← mul_assoc] at this; exact hrt_hi.trans this
        have hmul2 := hmul_hi.trans (mul_le_mul hprod_hi hce_hi (by unfold f64Val; positivity) (by positivity))
        have hnum : (1 + (2 : ℝ) ^ (-53 : Int)) * (1 + (2 : ℝ) ^ (-159 : Int)) * (1 + (2 : ℝ) ^ (-52 : Int)) ≤ 1 + (2 : ℝ) ^ (-47 : Int) := by
          have ha : (2 : ℝ) ^ (-53 : Int) ≤ (2 : ℝ) ^ (-52 : Int) := two_zpow_le_zpow (by decide)
          have hb : (2 : ℝ) ^ (-159 : Int) ≤ (2 : ℝ) ^ (-52 : Int) := two_zpow_le_zpow (by decide)
          have hle1 : (2 : ℝ) ^ (-52 : Int) ≤ 1 := (two_zpow_le_half (k := -52) (by decide)).trans (by norm_num)
          have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-52 : Int) := two_zpow_nonneg (-52)
          have hnn159 : (0 : ℝ) ≤ (2 : ℝ) ^ (-159 : Int) := two_zpow_nonneg (-159)
          have h8 : 8 * (2 : ℝ) ^ (-52 : Int) ≤ (2 : ℝ) ^ (-47 : Int) := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : Int) by norm_num, ← zpow_add₀ (by norm_num)]; exact two_zpow_le_zpow (by decide)
          generalize (2 : ℝ) ^ (-52 : Int) = e52 at ha hb hle1 hnn h8 ⊢
          generalize (2 : ℝ) ^ (-53 : Int) = e53 at ha ⊢
          generalize (2 : ℝ) ^ (-159 : Int) = e159 at hb hnn159 ⊢
          generalize (2 : ℝ) ^ (-47 : Int) = e47 at h8 ⊢
          have hsq : e52 * e52 ≤ e52 := by simpa using mul_le_mul_of_nonneg_right hle1 hnn
          have hcb : e52 * e52 * e52 ≤ e52 := (mul_le_mul_of_nonneg_right hsq hnn).trans hsq
          have hcub : (1 + e52) ^ 3 ≤ 1 + 7 * e52 := by
            have hexp : (1 + e52) ^ 3 = 1 + 3 * e52 + 3 * (e52 * e52) + e52 * e52 * e52 := by ring
            linarith only [hexp, hsq, hcb]
          have hmul1 : (1 + e53) * (1 + e159) ≤ (1 + e52) * (1 + e52) :=
            mul_le_mul (by linarith only [ha]) (by linarith only [hb]) (by linarith only [hnn159]) (by linarith only [hnn])
          have hmul2' : (1 + e53) * (1 + e159) * (1 + e52) ≤ (1 + e52) ^ 3 := by
            have hpow3 : (1 + e52) * (1 + e52) * (1 + e52) = (1 + e52) ^ 3 := by ring
            rw [← hpow3]; exact mul_le_mul_of_nonneg_right hmul1 (by linarith only [hnn])
          linarith only [hmul2', hcub, h8, hnn]
        have hCr_nn : 0 ≤ C r := by rw [hCr_eq]; positivity
        have hrew : (1 + (2 : ℝ) ^ (-53 : Int)) * (1 + (2 : ℝ) ^ (-159 : Int)) * ratio ^ ((1 : ℝ) / (r : ℝ)) * ((1 + (2 : ℝ) ^ (-52 : Int)) * gR) =
            ((1 + (2 : ℝ) ^ (-53 : Int)) * (1 + (2 : ℝ) ^ (-159 : Int)) * (1 + (2 : ℝ) ^ (-52 : Int))) * C r := by
          rw [hCr_eq]
          generalize (2 : ℝ) ^ (-53 : Int) = e53; generalize (2 : ℝ) ^ (-159 : Int) = e159
          generalize (2 : ℝ) ^ (-52 : Int) = e52; ring
        rw [hrew] at hmul2
        exact hmul2.trans (mul_le_mul_of_nonneg_right hnum hCr_nn)
    -- 7. Compare `(candM, candE)` against `(bestM, bestE)` (`4085..4093`) and update!
    have hu7_mem_u6 : u7.mem = u6.mem := by rw [hu7_mem]; simp [u64, u63, u62, u61, mem_setPC, mem_execAluList, mem_setReg]
    have hu7_fw : W6OnlyWrites heap s u7 PrepRLoopWrites := hu6_fw.trans (W6OnlyWrites.of_mem_eq hu7_mem_u6)
    have hu7_28 : u7.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (hu7_keep .x28 (Or.inl rfl)).trans ((hu64_keep .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu6_28)
    have hu7_29 : u7.getReg .x29 = BitVec.ofNat 64 heap :=
      (hu7_keep .x29 (Or.inr (Or.inl rfl))).trans ((hu64_keep .x29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu6_29)
    have hu7_30 : u7.getReg .x30 = s.getReg .x30 :=
      (hu7_keep .x30 (Or.inr (Or.inr rfl))).trans ((hu64_keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu6_30)
    -- Helper: `u7` preserves `CTRL_R_EXP`, `CTRL_R_MAN`, `CTRL_S_EFF`, `CTRL_TMP0` from `s` (since only `CTRL_TMP1` was written so far!)
    have hu7_eq_s : ∀ idx, idx < 64 → idx ≠ CTRL_TMP1 → u7.getMem (w6CtrlAddr heap idx) = s.getMem (w6CtrlAddr heap idx) := by
      intro idx hidx hne
      have h1 : u7.getMem (w6CtrlAddr heap idx) = u4.getMem (w6CtrlAddr heap idx) := by
        rw [getMem_of_mem_eq hu7_mem_u6 _, getMem_of_mem_eq hu6_mem _]
        simp only [u51, getMem_setPC, getMem_setReg]; exact getMem_of_mem_eq hu5_mem _
      rw [h1, getMem_of_mem_eq hu4_mem _]
      simp only [u33, u32, u31, u3, getMem_setPC, getMem_setReg]
      rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne hidx (by decide) hne hsp), getMem_setReg, getMem_of_mem_eq hu2_mem _]
    have c19 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4085 67 rfl (by decide) _ rfl) u7 hu7_pc (val := bestE)
      (by rw [hu7_28]; exact w6_ctrl_addr_eq heap CTRL_R_EXP (by decide))
      (hs.w6_rw hkp hp (off := CTRL_R_EXP * 8) (by decide) (by decide))
      (by rw [← w6CtrlAddr_eq, hu7_eq_s CTRL_R_EXP (by decide) (by decide)]; exact hbe_m)
    let u71 := (u7.setReg .x2 bestE).setPC (pcAt 4086)
    have c20 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_fp128Prep_at cfg 4086 68 rfl (by decide) _ rfl) u71 rfl (val := bestM)
      (by simp only [u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28]; exact w6_ctrl_addr_eq heap CTRL_R_MAN (by decide))
      (hs.w6_rw hkp hp (off := CTRL_R_MAN * 8) (by decide) (by decide))
      (by simp only [u71, getMem_setPC, getMem_setReg]; rw [← w6CtrlAddr_eq, hu7_eq_s CTRL_R_MAN (by decide) (by decide)]; exact hbm_m)
    let u8 := ((u7.setReg .x2 bestE).setReg .x3 bestM).setPC (pcAt 4087)
    have c_u8 : Cps (w6Image cfg) regs u7 u8 2 2 :=
      cps_finish (c19.trans c20) (by simp only [u8, u71, setPC_setReg_comm, setPC_overwrite]) rfl rfl
    have hu8_mem : u8.mem = u7.mem := by simp only [u8, mem_setPC, mem_setReg_eq]
    -- Helper: perform the update block `4090..4093` → `4094`
    have hupd_blk : ∀ (uS : State), uS.pc = pcAt 4090 → uS.regs = u8.regs → uS.mem = u7.mem →
        ∃ u9, Cps (w6Image cfg) regs uS u9 4 4 ∧ u9.pc = pcAt 4094 ∧
          u9.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
          u9.getReg .x29 = BitVec.ofNat 64 heap ∧ u9.getReg .x30 = s.getReg .x30 ∧
          W6OnlyWrites heap s u9 PrepRLoopWrites ∧
          u9.getMem (w6CtrlAddr heap CTRL_R_MAN) = candM ∧
          u9.getMem (w6CtrlAddr heap CTRL_R_EXP) = candE ∧
          u9.getMem (w6CtrlAddr heap CTRL_S_EFF) = BitVec.ofNat 64 r ∧
          u9.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 r := by
      intro uS hSpc hSreg hSmem
      have hSr : ∀ reg, uS.getReg reg = u8.getReg reg := fun reg => by simp only [MachineState.getReg, hSreg]
      have hS28 : uS.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
        rw [hSr]; simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_28
      have hS10 : uS.getReg .x10 = candM := by
        rw [hSr]; simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl
      have hS11 : uS.getReg .x11 = candE := by
        rw [hSr]; simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl
      have cu0 := w6_step_sd (regions := regs) (by decide) .x28 .x10 _
        (w6_code_fp128Prep_at cfg 4090 72 rfl (by decide) _ rfl) uS hSpc
        (addr := w6CtrlAddr heap CTRL_R_MAN) (val := candM)
        (by rw [hS28]; exact w6_ctrl_addr_eq heap CTRL_R_MAN (by decide))
        (hs.w6_rw hkp hp (off := CTRL_R_MAN * 8) (by decide) (by decide)) hS10
      let uS1 := (uS.setMem (w6CtrlAddr heap CTRL_R_MAN) candM).setPC (pcAt 4091)
      have cu1 := w6_step_sd (regions := regs) (by decide) .x28 .x11 _
        (w6_code_fp128Prep_at cfg 4091 73 rfl (by decide) _ rfl) uS1 rfl
        (addr := w6CtrlAddr heap CTRL_R_EXP) (val := candE)
        (by simp only [uS1, getReg_setPC, getReg_setMem, hS28]; exact w6_ctrl_addr_eq heap CTRL_R_EXP (by decide))
        (hs.w6_rw hkp hp (off := CTRL_R_EXP * 8) (by decide) (by decide))
        (by simp only [uS1, getReg_setPC, getReg_setMem, hS11])
      let uS2 := (uS1.setMem (w6CtrlAddr heap CTRL_R_EXP) candE).setPC (pcAt 4092)
      have cu2 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
        (w6_code_fp128Prep_at cfg 4092 74 rfl (by decide) _ rfl) uS2 rfl (val := BitVec.ofNat 64 r)
        (by simp only [uS2, uS1, getReg_setPC, getReg_setMem, hS28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
        (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide))
        (by
          simp only [uS2, uS1, getMem_setPC, ← w6CtrlAddr_eq]
          rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setPC,
            getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp)]
          simp only [MachineState.getMem, hSmem]; rw [show u7.mem (w6CtrlAddr heap CTRL_TMP0) = u7.getMem _ from rfl,
            hu7_eq_s CTRL_TMP0 (by decide) (by decide)]; exact hr_m)
      let uS3 := (uS2.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 4093)
      have cu3 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
        (w6_code_fp128Prep_at cfg 4093 75 rfl (by decide) _ rfl) uS3 rfl
        (addr := w6CtrlAddr heap CTRL_S_EFF) (val := BitVec.ofNat 64 r)
        (by simp only [uS3, uS2, uS1, getReg_setPC, getReg_setReg_ite, getReg_setMem, reduceCtorEq, ↓reduceIte, hS28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
        (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide))
        (by simp only [uS3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      refine ⟨_, ((cu0.trans cu1).trans cu2).trans cu3, rfl,
        by simp only [uS3, uS2, uS1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hS28],
        by simp only [uS3, uS2, uS1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hSr, u8]; exact hu7_29,
        by simp only [uS3, uS2, uS1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hSr, u8]; exact hu7_30,
        ?_, ?_, ?_, ?_, ?_⟩
      · have hA : W6OnlyWrites heap s uS PrepRLoopWrites := hu7_fw.trans (W6OnlyWrites.of_mem_eq hSmem)
        have hB := W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_R_MAN) (s := uS) (v := candM) (P := PrepRLoopWrites) (by decide) (by decide)
        have hC := W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_R_EXP) (s := uS1) (v := candE) (P := PrepRLoopWrites) (by decide) (by decide)
        have hD := W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_S_EFF) (s := uS3) (v := BitVec.ofNat 64 r) (P := PrepRLoopWrites) (by decide) (by decide)
        exact (((hA.trans hB).trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _))).trans hC).trans ((W6OnlyWrites.of_mem_eq (by simp [uS3, uS2, mem_setPC, mem_setReg])).trans hD |>.trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _)))
      · simp only [uS3, uS2, uS1, getMem_setPC]
        rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setPC, getMem_setReg,
          getMem_setPC, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setPC]
        exact MachineState.getMem_setMem_eq
      · simp only [uS3, uS2, uS1, getMem_setPC]
        rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setPC, getMem_setReg, getMem_setPC]
        exact MachineState.getMem_setMem_eq
      · simp only [uS3, getMem_setPC]; exact MachineState.getMem_setMem_eq
      · simp only [uS3, uS2, uS1, getMem_setPC]
        rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setPC, getMem_setReg,
          getMem_setPC, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setPC,
          getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp)]
        simp only [MachineState.getMem, hSmem]; rw [show u7.mem (w6CtrlAddr heap CTRL_TMP0) = u7.getMem _ from rfl,
          hu7_eq_s CTRL_TMP0 (by decide) (by decide)]; exact hr_m
    -- Dispatch `4087..4089` to produce `u9` at `pcAt 4094` with next `(bestM1, bestE1, bestR1)`!
    have hstep_min : ∃ u9 s9 c9 bestM1 bestE1 bestR1,
        Cps (w6Image cfg) regs u8 u9 s9 c9 ∧ u9.pc = pcAt 4094 ∧
        u9.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        u9.getReg .x29 = BitVec.ofNat 64 heap ∧ u9.getReg .x30 = s.getReg .x30 ∧
        W6OnlyWrites heap s u9 PrepRLoopWrites ∧
        u9.getMem (w6CtrlAddr heap CTRL_R_MAN) = bestM1 ∧
        u9.getMem (w6CtrlAddr heap CTRL_R_EXP) = bestE1 ∧
        u9.getMem (w6CtrlAddr heap CTRL_S_EFF) = BitVec.ofNat 64 bestR1 ∧
        u9.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 r ∧
        1 ≤ bestR1 ∧ bestR1 < r + 1 ∧ 2 ^ 63 ≤ bestM1.toNat ∧ |bestE1.toInt| ≤ 2 ^ 29 ∧
        (1 - (2 : ℝ) ^ (-47 : Int)) * C bestR1 ≤ f64Val bestM1 bestE1 ∧
        f64Val bestM1 bestE1 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C bestR1 ∧
        (∀ q, 1 ≤ q → q < r + 1 → f64Val bestM1 bestE1 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C q) ∧
        s9 ≤ 8 ∧ c9 ≤ 8 := by
      have hu8_x2 : u8.getReg .x2 = bestE := by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      have hu8_x3 : u8.getReg .x3 = bestM := by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      have hu8_x10 : u8.getReg .x10 = candM := by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl
      have hu8_x11 : u8.getReg .x11 = candE := by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl
      by_cases hr_is1 : r = 1
      · -- First iteration (`r = 1`): `bestE = 10^9 > candE`, so `BLT bestE candE` is false and `BLT candE bestE` is true!
        rw [if_pos hr_is1] at hinv
        obtain ⟨hbe1e9, _, _⟩ := hinv
        have h1e9_int : (BitVec.ofNat 64 1000000000).toInt = 1000000000 := by decide
        have hlt_ce : candE.toInt < bestE.toInt := by rw [hbe1e9, h1e9_int]; have := abs_le.mp hcandE_bd; omega
        have cb1 := w6_step_blt_ge (regions := regs) (by decide) .x2 .x11 _
          (w6_code_fp128Prep_at cfg 4087 69 rfl (by decide) _ rfl) u8 rfl
          (by rw [hu8_x2, hu8_x11, Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact not_lt.mpr (le_of_lt hlt_ce))
        have cb2 := w6_step_blt_lt (regions := regs) (target := 4090) (by decide) .x11 .x2 _
          (w6_code_fp128Prep_at cfg 4088 70 rfl (by decide) _ rfl) (u8.setPC (pcAt 4088)) rfl
          (by simp only [getReg_setPC, hu8_x2, hu8_x11, BitVec.slt_iff_toInt_lt]; exact hlt_ce) (by decide)
        obtain ⟨u9, cU, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hupd_blk ((u8.setPC (pcAt 4088)).setPC (pcAt 4090)) rfl rfl hu8_mem
        refine ⟨u9, 6, 6, candM, candE, r, (cb1.trans cb2).trans cU, a1, a2, a3, a4, a5, a6, a7, a8, a9,
          by omega, by omega, hcm_lo, hcandE_bd, hcand_bounds.1, hcand_bounds.2, ?_, by omega, by omega⟩
        intro q hq1 hq2; have hqr : q = r := by omega
        subst hqr; exact hcand_bounds.2
      · -- `r ≥ 2`: exact 3-branch compare via `f64Val_lt_iff`!
        rw [if_neg hr_is1] at hinv
        obtain ⟨hbr1, hbr_lt, hbm_lo, hbe_bd, hbc_lo, hbc_hi, hbc_all⟩ := hinv
        have hiff := f64Val_lt_iff hcm_lo hbm_lo (e1 := candE) (e2 := bestE)
        by_cases he1 : bestE.toInt < candE.toInt
        · have cb1 := w6_step_blt_lt (regions := regs) (target := 4094) (by decide) .x2 .x11 _
            (w6_code_fp128Prep_at cfg 4087 69 rfl (by decide) _ rfl) u8 rfl
            (by rw [hu8_x2, hu8_x11, BitVec.slt_iff_toInt_lt]; exact he1) (by decide)
          have hle_val : f64Val bestM bestE ≤ f64Val candM candE := by
            by_contra hlt; push_neg at hlt
            rcases hiff.mp hlt with h | ⟨h, _⟩
            · exact not_lt.mpr (le_of_lt he1) h
            · exact ne_of_gt he1 h
          refine ⟨_, 1, 1, bestM, bestE, bestR, cb1, rfl,
            by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_28,
            by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_29,
            by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_30,
            hu7_fw.trans (W6OnlyWrites.of_mem_eq (by simp only [mem_setPC, hu8_mem])),
            by simp only [getMem_setPC]; rw [getMem_of_mem_eq hu8_mem _]; exact (hu7_eq_s CTRL_R_MAN (by decide) (by decide)).trans hbm_m,
            by simp only [getMem_setPC]; rw [getMem_of_mem_eq hu8_mem _]; exact (hu7_eq_s CTRL_R_EXP (by decide) (by decide)).trans hbe_m,
            by simp only [getMem_setPC]; rw [getMem_of_mem_eq hu8_mem _]; exact (hu7_eq_s CTRL_S_EFF (by decide) (by decide)).trans hbr_m,
            by simp only [getMem_setPC]; rw [getMem_of_mem_eq hu8_mem _]; exact (hu7_eq_s CTRL_TMP0 (by decide) (by decide)).trans hr_m,
            hbr1, by omega, hbm_lo, hbe_bd, hbc_lo, hbc_hi, ?_, by omega, by omega⟩
          intro q hq1 hq2
          by_cases hqr : q = r
          · subst hqr; exact hle_val.trans hcand_bounds.2
          · exact hbc_all q hq1 (by omega)
        · have cb1 := w6_step_blt_ge (regions := regs) (by decide) .x2 .x11 _
            (w6_code_fp128Prep_at cfg 4087 69 rfl (by decide) _ rfl) u8 rfl
            (by rw [hu8_x2, hu8_x11, Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact he1)
          by_cases he2 : candE.toInt < bestE.toInt
          · have cb2 := w6_step_blt_lt (regions := regs) (target := 4090) (by decide) .x11 .x2 _
              (w6_code_fp128Prep_at cfg 4088 70 rfl (by decide) _ rfl) (u8.setPC (pcAt 4088)) rfl
              (by simp only [getReg_setPC, hu8_x2, hu8_x11, BitVec.slt_iff_toInt_lt]; exact he2) (by decide)
            have hlt_val : f64Val candM candE < f64Val bestM bestE := hiff.mpr (Or.inl he2)
            obtain ⟨u9, cU, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hupd_blk ((u8.setPC (pcAt 4088)).setPC (pcAt 4090)) rfl rfl hu8_mem
            refine ⟨u9, 6, 6, candM, candE, r, (cb1.trans cb2).trans cU, a1, a2, a3, a4, a5, a6, a7, a8, a9,
              hr1, by omega, hcm_lo, hcandE_bd, hcand_bounds.1, hcand_bounds.2, ?_, by omega, by omega⟩
            intro q hq1 hq2
            by_cases hqr : q = r
            · subst hqr; exact hcand_bounds.2
            · exact hlt_val.le.trans (hbc_all q hq1 (by omega))
          · have he_eq : candE.toInt = bestE.toInt := le_antisymm (not_lt.mp he1) (not_lt.mp he2)
            have cb2 := w6_step_blt_ge (regions := regs) (by decide) .x11 .x2 _
              (w6_code_fp128Prep_at cfg 4088 70 rfl (by decide) _ rfl) (u8.setPC (pcAt 4088)) rfl
              (by simp only [getReg_setPC, hu8_x2, hu8_x11, Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact he2)
            by_cases hm_lt : candM.toNat < bestM.toNat
            · have cb3 := w6_step_bgeu_lt (regions := regs) (by decide) .x10 .x3 _
                (w6_code_fp128Prep_at cfg 4089 71 rfl (by decide) _ rfl) ((u8.setPC (pcAt 4088)).setPC (pcAt 4089)) rfl
                (by simp only [getReg_setPC, hu8_x10, hu8_x3, BitVec.ult_iff_toNat_lt]; exact hm_lt)
              have hlt_val : f64Val candM candE < f64Val bestM bestE := hiff.mpr (Or.inr ⟨he_eq, hm_lt⟩)
              obtain ⟨u9, cU, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hupd_blk (((u8.setPC (pcAt 4088)).setPC (pcAt 4089)).setPC (pcAt 4090)) rfl rfl hu8_mem
              refine ⟨u9, 7, 7, candM, candE, r, ((cb1.trans cb2).trans cb3).trans cU, a1, a2, a3, a4, a5, a6, a7, a8, a9,
                hr1, by omega, hcm_lo, hcandE_bd, hcand_bounds.1, hcand_bounds.2, ?_, by omega, by omega⟩
              intro q hq1 hq2
              by_cases hqr : q = r
              · subst hqr; exact hcand_bounds.2
              · exact hlt_val.le.trans (hbc_all q hq1 (by omega))
            · have cb3 := w6_step_bgeu_ge (regions := regs) (target := 4094) (by decide) .x10 .x3 _
                (w6_code_fp128Prep_at cfg 4089 71 rfl (by decide) _ rfl) ((u8.setPC (pcAt 4088)).setPC (pcAt 4089)) rfl
                (by simp only [getReg_setPC, hu8_x10, hu8_x3, Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt]; exact hm_lt) (by decide)
              have hle_val : f64Val bestM bestE ≤ f64Val candM candE := by
                by_contra hlt; push_neg at hlt
                rcases hiff.mp hlt with h | ⟨_, h⟩
                · exact he2 h
                · exact hm_lt h
              refine ⟨_, 3, 3, bestM, bestE, bestR, (cb1.trans cb2).trans cb3, rfl,
                by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_28,
                by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_29,
                by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_30,
                hu7_fw.trans (W6OnlyWrites.of_mem_eq (by simp only [mem_setPC, hu8_mem])),
                by simp only [getMem_setPC]; rw [getMem_of_mem_eq hu8_mem _]; exact (hu7_eq_s CTRL_R_MAN (by decide) (by decide)).trans hbm_m,
                by simp only [getMem_setPC]; rw [getMem_of_mem_eq hu8_mem _]; exact (hu7_eq_s CTRL_R_EXP (by decide) (by decide)).trans hbe_m,
                by simp only [getMem_setPC]; rw [getMem_of_mem_eq hu8_mem _]; exact (hu7_eq_s CTRL_S_EFF (by decide) (by decide)).trans hbr_m,
                by simp only [getMem_setPC]; rw [getMem_of_mem_eq hu8_mem _]; exact (hu7_eq_s CTRL_TMP0 (by decide) (by decide)).trans hr_m,
                hbr1, by omega, hbm_lo, hbe_bd, hbc_lo, hbc_hi, ?_, by omega, by omega⟩
              intro q hq1 hq2
              by_cases hqr : q = r
              · subst hqr; exact hle_val.trans hcand_bounds.2
              · exact hbc_all q hq1 (by omega)
    obtain ⟨u9, s9, cy9, bestM1, bestE1, bestR1, cMin, hu9_pc, hu9_28, hu9_29, hu9_30, hu9_fw,
      hu9_bm, hu9_be, hu9_br, hu9_r, hbr1_1, hbr1_lt, hbm1_lo, hbe1_bd, hc1_lo, hc1_hi, hc1_all, hs9, hc9⟩ := hstep_min
    -- 8. Increment `r := r + 1` (`4094..4096`) and jump back to `4043` (`4097`)!
    have c21 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4094 76 rfl (by decide) _ rfl) u9 hu9_pc
      (by rw [hu9_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hu9_r
    let u91 := (u9.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 4095)
    have c22 := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (w6_code_fp128Prep_at cfg 4095 77 rfl (by decide) _ rfl) u91 rfl
      (val := BitVec.ofNat 64 (r + 1)) (by simp only [u91, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact w6_ofNat_add1 (by omega))
    let u92 := (u91.setReg .x2 (BitVec.ofNat 64 (r + 1))).setPC (pcAt 4096)
    have c23 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
      (w6_code_fp128Prep_at cfg 4096 78 rfl (by decide) _ rfl) u92 rfl
      (addr := w6CtrlAddr heap CTRL_TMP0) (val := BitVec.ofNat 64 (r + 1))
      (by simp only [u92, u91, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu9_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide))
      (by simp only [u92, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u93 := (u92.setMem (w6CtrlAddr heap CTRL_TMP0) (BitVec.ofNat 64 (r + 1))).setPC (pcAt 4097)
    have c24 := w6_step_jal_x0 (regions := regs) (target := 4043) (by decide) (BitVec.ofNat 21 2096936)
      (w6_code_fp128Prep_at cfg 4097 79 rfl (by decide) _ rfl) u93 rfl (by decide)
    let uNext := (((u9.setReg .x2 (BitVec.ofNat 64 (r + 1))).setMem (w6CtrlAddr heap CTRL_TMP0) (BitVec.ofNat 64 (r + 1)))).setPC (pcAt 4043)
    have c_inc : Cps (w6Image cfg) regs u9 uNext 4 4 :=
      cps_finish (((c21.trans c22).trans c23).trans c24)
        (by simp only [uNext, u93, u92, u91, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, setReg_overwrite]) rfl rfl
    have huN_fw : W6OnlyWrites heap s uNext PrepRLoopWrites :=
      hu9_fw.trans ((W6OnlyWrites.of_mem_eq (by simp only [mem_setReg_eq])).trans
        ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP0) (by decide) (by decide)).trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _))))
    have hbody := (((((((c_u0.trans cExt).trans c_u3).trans ((c9.trans c10).trans c11)).trans cDiv).trans
      ((c12.trans c13).trans cN1)).trans ((c14.trans cRt).trans (((c15.trans c16).trans c17).trans (c18.trans cMul)))).trans
      ((c_u8.trans cMin).trans c_inc))
    obtain ⟨t, stR, cyR, bestM', bestE', bestR', cRest, ht_pc, ht28, ht29, ht30, ht_fw, ht_bm, ht_be, ht_br,
      hbR1, hbR2, hbm_f, hbe_f, hcf, hstR, hcyR⟩ :=
      ih (r + 1) (by omega) (by omega) uNext rfl
        (by simp only [uNext, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu9_28)
        (by simp only [uNext, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu9_29)
        (huN_fw.realizes hreal hsp)
        (fun q hq1 hq2 => by
          unfold w6CEAddr
          have hq_ok : W6_CE_OFF + q * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_CE_OFF + q * 8) % 8 = 0 ∧ ¬ PrepRLoopWrites (W6_CE_OFF + q * 8) := by
            have h1 := w6_ce_off_val; have h2 := w6_extra_bytes_val
            refine ⟨by omega, by omega, ?_⟩
            unfold PrepRLoopWrites; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          rw [huN_fw.read_w6 hq_ok.1 hq_ok.2.1 hq_ok.2.2 hsp]
          exact hce q hq1 hq2)
        (by rw [huN_fw.read_ctrl (by decide) (by decide) hsp]; exact hpos_m)
        (by rw [huN_fw.read_ctrl (by decide) (by decide) hsp]; exact hs_m)
        (by simp only [uNext, getMem_setPC]; exact MachineState.getMem_setMem_eq)
        (by rw [huN_fw.read_w6 (by decide) (by decide) (by decide) hsp]; exact ht0)
        (by rw [huN_fw.read_w6 (by decide) (by decide) (by decide) hsp]; exact ht1)
        (by rw [huN_fw.read_w6 (by decide) (by decide) (by decide) hsp]; exact ht2)
        (by rw [huN_fw.read_w6 (by decide) (by decide) (by decide) hsp]; exact ht3)
        bestM1 bestE1 bestR1
        (by simp only [uNext, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setReg]; exact hu9_bm)
        (by simp only [uNext, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setReg]; exact hu9_be)
        (by simp only [uNext, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setReg]; exact hu9_br)
        (by rw [if_neg (by omega)]; exact ⟨hbr1_1, hbr1_lt, hbm1_lo, hbe1_bd, hc1_lo, hc1_hi, hc1_all⟩)
    have hst16 : sp_56_5.length = 5 := rfl
    have hcy16 : aluCycles sp_56_5 = 5 := rfl
    have hst18 : sp_62_4.length = 4 := rfl
    have hcy18 : aluCycles sp_62_4 = 4 := rfl
    refine ⟨t, _, _, bestM', bestE', bestR', hbody.trans cRest, ht_pc, ht28, ht29, ?_, huN_fw.trans ht_fw, ht_bm, ht_be, ht_br,
      hbR1, hbR2, hbm_f, hbe_f, hcf, by rw [hst16, hst18]; omega, by rw [hcy16, hcy18]; omega⟩
    rw [ht30]; simp only [uNext, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu9_30



end HermiteSVP.W6.ExecPrep
