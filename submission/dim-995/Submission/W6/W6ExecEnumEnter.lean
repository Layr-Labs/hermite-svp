import Submission.W6.W6ExecEnumMath

/-!
# Wave-6 `FP128` Enumerator Entry Lemmas (`W6ExecEnumEnter`)

Certifies the inner execution loops and helper routines of `fn_fp128_enum`:
`w6_enum_zero_loop_at`, `w6_enum_dot_iter_at`, `w6_enum_dot_loop_at`,
`w6_enum_enter_at`, `w6_enum_test_term_at`, `w6_enum_copy_best_at`,
and `w6_enum_advance_at`.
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
open HermiteSVP.W6.MathElem HermiteSVP.W6.MathBase

/-! ## Section 3: Pointer Arithmetic, `enum_zero_loop`, `enum_dot_loop`, and `enum_enter` -/

theorem w6Heap_total_lt_2p63 {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) :
    w6Heap p k a b + w6TotalScratchBytes < 2 ^ 63 := by
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hin_le : inputLimbs p ≤ 5 := (CellAbi64.widths p hp1024).2.1
  have hout_le : outputLimbs p a b ≤ 9 := by
    have h1 : outputLimbs p a b ≤ outputLimbs maxDim a b := by
      unfold outputLimbs
      apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mpr
      have hbits : riscvDimensionEntryBits p ≤ riscvDimensionEntryBits maxDim := by
        unfold riscvDimensionEntryBits
        have hq : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ maxDim ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
          (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr
            (hp.trans ((gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l maxDim))
        omega
      exact (by omega : riscvDimensionEntryBits p + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT ≤
        riscvDimensionEntryBits maxDim + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT).trans
        ((gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _)
    exact h1.trans hs.outLimbs_le
  have hkk : k * k * inputLimbs p ≤ 1024 * 1024 * 5 :=
    Nat.mul_le_mul (Nat.mul_le_mul hk1024 hk1024) hin_le
  have hko : k * outputLimbs p a b ≤ 1024 * 9 := Nat.mul_le_mul hk1024 hout_le
  have htot : w6TotalScratchBytes = 297132359760 + 621240 := by
    unfold w6TotalScratchBytes scratchBytes; rw [w6_extra_bytes_val]
  unfold w6Heap riscvDimensionOutputBase inputBytes outputBytes DIMENSION_INPUT_BASE
  rw [Nat.mul_assoc 8 k (outputLimbs p a b), htot]; omega

theorem w6Addr_add_const (heap off1 off2 : Nat) :
    w6Addr heap off1 + BitVec.ofNat 64 off2 = w6Addr heap (off1 + off2) := by
  unfold w6Addr; rw [← BitVec.ofNat_add]; congr 1; omega

theorem w6Base_add_const (heap off : Nat) :
    BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 off = w6Addr heap off := by
  unfold w6Addr; rw [← BitVec.ofNat_add]

theorem w6Addr_ne_of_off_ne {heap o1 o2 : Nat} (h1 : o1 + 8 ≤ W6_EXTRA_BYTES)
    (h2 : o2 + 8 ≤ W6_EXTRA_BYTES) (hne : o1 ≠ o2) (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    w6Addr heap o1 ≠ w6Addr heap o2 :=
  ExecCell.w6Addr_ne_of_off_ne h1 h2 hne hspace

theorem w6_bmod64_eq {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    x.bmod (2 ^ 64) = x :=
  Int.bmod_eq_of_le_mul_two (by omega) (by omega)

theorem word_shl44_toInt (z : Word) (hlo : -(2 ^ 18 : Int) ≤ z.toInt) (hhi : z.toInt < 2 ^ 18) :
    (z <<< 44).toInt = z.toInt * (2 ^ 44 : Int) := by
  have hz_lt := z.isLt
  have h1 : (z <<< 44).toNat = (z.toNat * 2 ^ 44) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [BitVec.toInt_eq_toNat_cond, h1]
  rw [BitVec.toInt_eq_toNat_cond] at hlo hhi ⊢
  by_cases h : 2 * z.toNat < 2 ^ 64
  · rw [if_pos h] at hlo hhi ⊢
    have hlt64 : z.toNat * 2 ^ 44 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64, if_pos (by omega)]; push_cast; ring
  · rw [if_neg h] at hlo hhi ⊢
    set d : Nat := 2 ^ 64 - z.toNat
    have hd_bds : 1 ≤ d ∧ d ≤ 2 ^ 18 := by omega
    have hsum : z.toNat * 2 ^ 44 + d * 2 ^ 44 = 2 ^ 64 * 2 ^ 44 := by
      rw [← Nat.add_mul, show z.toNat + d = 2 ^ 64 by omega]
    have hmul : (2 ^ 44 - 1) * 2 ^ 64 + 2 ^ 64 = 2 ^ 64 * 2 ^ 44 := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by decide)), Nat.mul_comm]
    have hprod : z.toNat * 2 ^ 44 = (2 ^ 64 - d * 2 ^ 44) + (2 ^ 44 - 1) * 2 ^ 64 := by
      have hd44 : d * 2 ^ 44 ≤ 2 ^ 64 := by omega
      have h1 : (2 ^ 64 - d * 2 ^ 44) + (2 ^ 44 - 1) * 2 ^ 64 + d * 2 ^ 44 = 2 ^ 64 * 2 ^ 44 := by
        rw [Nat.add_right_comm, Nat.sub_add_cancel hd44, Nat.add_comm, hmul]
      exact Nat.add_right_cancel (hsum.trans h1.symm)
    have hmod : (z.toNat * 2 ^ 44) % 2 ^ 64 = 2 ^ 64 - d * 2 ^ 44 := by
      rw [hprod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hnotlt : ¬ 2 * (2 ^ 64 - d * 2 ^ 44) < 2 ^ 64 := by omega
    rw [hmod, if_neg hnotlt]
    have hcast : ((2 ^ 64 - d * 2 ^ 44 : Nat) : Int) = (2 ^ 64 : Int) - (d : Int) * 2 ^ 44 := by omega
    have hcast2 : (z.toNat : Int) - (2 ^ 64 : Int) = -(d : Int) := by omega
    have h264 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by push_cast
    rw [h264, hcast, hcast2]; ring

theorem ediv_2p18_bds {f : Int} (h1 : -(2 ^ 61 : Int) ≤ f) (h2 : f < 2 ^ 61) :
    -(2 ^ 43 : Int) ≤ f / (2 ^ 18 : Int) ∧ f / (2 ^ 18 : Int) < 2 ^ 43 := by omega

theorem shl44_sub_bds {z q : Int} (hlo : -(2 ^ 18 : Int) ≤ z) (hhi : z < 2 ^ 18)
    (hq1 : -(2 ^ 43 : Int) ≤ q) (hq2 : q < 2 ^ 43) :
    -(2 ^ 63 : Int) < z * (2 ^ 44 : Int) - q ∧
    z * (2 ^ 44 : Int) - q < 2 ^ 63 ∧
    (z * (2 ^ 44 : Int) - q).natAbs < 2 ^ 63 ∧
    (z ≠ 0 → 2 ^ 43 ≤ (z * (2 ^ 44 : Int) - q).natAbs) := by
  have h1 : -(2 ^ 63 : Int) < z * (2 ^ 44 : Int) - q := by omega
  have h2 : z * (2 ^ 44 : Int) - q < 2 ^ 63 := by omega
  refine ⟨h1, h2, by omega, fun hne => ?_⟩
  by_cases hp : 0 < z
  · have : (2 ^ 43 : Int) ≤ z * (2 ^ 44 : Int) - q := by omega
    omega
  · have : z * (2 ^ 44 : Int) - q ≤ -(2 ^ 43 : Int) := by omega
    omega

theorem w6Addr_eq_base_add (heap off : Nat) :
    w6Addr heap off = BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 off :=
  (w6Base_add_const heap off).symm

theorem w6_total_bytes_val : w6TotalScratchBytes = 297132359760 + 621240 := by
  unfold w6TotalScratchBytes scratchBytes; rw [w6_extra_bytes_val]

theorem round_q62_split (c2 c1 c0 r2 r1 r0 : Word)
    (hbd : |s192 c2 c1 c0| < 2 ^ 188)
    (hr0 : r0 = c0 + ((1#64 : Word) <<< 61))
    (hr1 : r1 = c1 + (if BitVec.ult r0 ((1#64 : Word) <<< 61) then 1#64 else 0#64))
    (hr2 : r2 = c2 + (if BitVec.ult r1 (if BitVec.ult r0 ((1#64 : Word) <<< 61) then 1#64 else 0#64) then 1#64 else 0#64)) :
    s192 c2 c1 c0 = s128 ((r2 <<< 2) ||| (r1 >>> 62)) ((r1 <<< 2) ||| (r0 >>> 62)) * 2 ^ 62 +
      (((r0 <<< 2) >>> 2) - ((1#64 : Word) <<< 61)).toInt ∧
    -(2 ^ 61 : Int) ≤ (((r0 <<< 2) >>> 2) - ((1#64 : Word) <<< 61)).toInt ∧
    (((r0 <<< 2) >>> 2) - ((1#64 : Word) <<< 61)).toInt < 2 ^ 61 := by
  subst hr2; subst hr1; subst hr0
  exact round_q62_exact c2 c1 c0 hbd

theorem w6_x_off_const :
    ((BitVec.ofNat 20 147).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 176) =
      BitVec.ofNat 64 W6_X_OFF := by decide
theorem w6_b_off_const :
    ((BitVec.ofNat 20 3).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2736) =
      BitVec.ofNat 64 W6_B_OFF := by decide
theorem w6_partial_off_const :
    ((BitVec.ofNat 20 150).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 1712) =
      BitVec.ofNat 64 W6_PARTIAL_OFF := by decide
theorem w6_mu_off_const :
    ((BitVec.ofNat 20 3).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 176) =
      BitVec.ofNat 64 W6_MU_OFF := by decide
theorem w6_bestx_off_const :
    ((BitVec.ofNat 20 148).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 3248) =
      BitVec.ofNat 64 W6_BESTX_OFF := by decide
theorem w6_center_off_const :
    ((BitVec.ofNat 20 149).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2224) =
      BitVec.ofNat 64 W6_CENTER_OFF := by decide
theorem w6_step_off_const :
    ((BitVec.ofNat 20 149).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 1200) =
      BitVec.ofNat 64 W6_STEP_OFF := by decide
theorem w6_dir_off_const :
    ((BitVec.ofNat 20 150).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 176) =
      BitVec.ofNat 64 W6_DIR_OFF := by decide
theorem w6_best_init_lo_const :
    (((((BitVec.ofNat 20 256).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 4)) <<< 12) <<< 12) <<< 12 =
      BitVec.ofNat 64 (2 ^ 56 + 2 ^ 38) := by decide
theorem w6_best_init_hi_const :
    (((((BitVec.ofNat 20 256).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 240)) <<< 12) <<< 12) <<< 12 =
      BitVec.ofNat 64 (2 ^ 56 + 15 * 2 ^ 40) := by decide
theorem w6_2p58_const :
    (((((BitVec.ofNat 20 1024).zeroExtend 32 <<< 12).signExtend 64) <<< 12) <<< 12) <<< 12 =
      BitVec.ofNat 64 (2 ^ 58) := by decide

theorem bitvec_shl_ofNat (n k : Nat) (hk : k < 64) (hbd : n * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hn : n < 2 ^ 64 := by have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide); nlinarith
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hn]

theorem w6_enum_slt_small {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide]
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [h1, h2]; simp

theorem w6_enum_slt_addr {heap off1 off2 : Nat}
    (h1 : heap + W6_BASE_OFF + off1 < 2 ^ 63) (h2 : heap + W6_BASE_OFF + off2 < 2 ^ 63) :
    BitVec.slt (w6Addr heap off1) (w6Addr heap off2) = decide (off1 < off2) := by
  unfold w6Addr
  rw [w6_enum_slt_small h1 h2]
  simp only [Nat.add_lt_add_iff_left]

theorem w6_x_addr_lo (heap i : Nat) (hi : i < 181) :
    w6Addr heap W6_X_OFF + (BitVec.ofNat 64 i <<< 4) = w6XAddr heap i 0 := by
  rw [bitvec_shl_ofNat i 4 (by decide) (by omega), w6Addr_add_const]; unfold w6XAddr; congr 1; omega

theorem w6_x_addr_hi (heap i : Nat) (hi : i < 181) :
    w6XAddr heap i 0 + signExtend12 (BitVec.ofNat 12 8) = w6XAddr heap i 1 := by
  rw [signExtend12_ofNat_small (by decide)]; unfold w6XAddr; rw [w6Addr_add_const]; congr 1; omega

theorem w6_partial_addr_eq (heap i : Nat) (hi : i ≤ 180) :
    w6Addr heap W6_PARTIAL_OFF + (BitVec.ofNat 64 i <<< 3) = w6PartialAddr heap i := by
  rw [bitvec_shl_ofNat i 3 (by decide) (by omega), w6Addr_add_const]; unfold w6PartialAddr; congr 1

theorem w6_b_addr_eq (heap i : Nat) (hi : i < 180) :
    w6Addr heap W6_B_OFF + (BitVec.ofNat 64 i <<< 3) = w6BAddr heap i := by
  rw [bitvec_shl_ofNat i 3 (by decide) (by omega), w6Addr_add_const]; unfold w6BAddr; congr 1

theorem w6_center_addr_lo (heap i : Nat) (hi : i < 180) :
    w6Addr heap W6_CENTER_OFF + (BitVec.ofNat 64 i <<< 4) = w6CenterAddr heap i 0 := by
  rw [bitvec_shl_ofNat i 4 (by decide) (by omega), w6Addr_add_const]; unfold w6CenterAddr; congr 1; omega

theorem w6_step_addr_lo (heap i : Nat) (hi : i < 180) :
    w6Addr heap W6_STEP_OFF + (BitVec.ofNat 64 i <<< 4) = w6StepAddr heap i 0 := by
  rw [bitvec_shl_ofNat i 4 (by decide) (by omega), w6Addr_add_const]; unfold w6StepAddr; congr 1; omega

theorem w6_dir_addr_eq (heap i : Nat) (hi : i < 180) :
    w6Addr heap W6_DIR_OFF + (BitVec.ofNat 64 i <<< 3) = w6DirAddr heap i := by
  rw [bitvec_shl_ofNat i 3 (by decide) (by omega), w6Addr_add_const]; unfold w6DirAddr; congr 1

theorem w6_mu_addr_lo (heap k j : Nat) (hk : k < 180) (hj : j < 180) :
    w6Addr heap W6_MU_OFF + ((BitVec.ofNat 64 k * BitVec.ofNat 64 192 + BitVec.ofNat 64 j) <<< 4) =
      w6MuAddr heap k j 0 := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, bitvec_shl_ofNat (k * 192 + j) 4 (by decide) (by omega), w6Addr_add_const]
  unfold w6MuAddr; congr 1; omega

/-- Helper: `enum_zero_loop` (`4372 → 4382`) zeroes `partial[i..s]` and `x[i..s-1]`. -/
theorem w6_enum_zero_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s_eff : Nat) (hs1 : 1 ≤ s_eff) (hs160 : s_eff ≤ 180) :
    let heap := w6Heap p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    ∀ (rem i : Nat) (u : State),
      i ≤ s_eff →
      i + rem = s_eff + 1 →
      u.pc = pcAt 4372 →
      u.getReg .x2 = BitVec.ofNat 64 i →
      u.getReg .x20 = BitVec.ofNat 64 s_eff →
      u.getReg .x24 = w6Addr heap W6_X_OFF →
      u.getReg .x26 = w6Addr heap W6_PARTIAL_OFF →
      ∃ (t : State) (st cy : Nat),
        Cps (w6Image cfg) regs u t st cy ∧
        t.pc = pcAt 4382 ∧
        (∀ r, r = .x20 ∨ r = .x22 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = u.getReg r) ∧
        W6OnlyWrites heap u t (fun off =>
          (∃ q, i ≤ q ∧ q ≤ s_eff ∧ off = W6_PARTIAL_OFF + q * 8) ∨
          (∃ q w, i ≤ q ∧ q < s_eff ∧ w < 2 ∧ off = W6_X_OFF + (q * 2 + w) * 8)) ∧
        (∀ q, i ≤ q → q ≤ s_eff → t.getMem (w6PartialAddr heap q) = 0#64) ∧
        (∀ q, i ≤ q → q < s_eff → t.getMem (w6XAddr heap q 0) = 0#64 ∧ t.getMem (w6XAddr heap q 1) = 0#64) ∧
        st ≤ 10 * rem + 4 ∧ cy ≤ 10 * rem + 4 := by
  intro heap regs rem
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := (hs.layout_facts hkp hp).2.2.2.1
  induction rem with
  | zero => intro i _ hi hsum; omega
  | succ r ih =>
    intro i u hi hsum hupc hx2 hx20 hx24 hx26
    -- `4372..4373`: `se_22_2` (`x4 := w6PartialAddr heap i`)
    have c0 := w6_cps_alu_slice (regions := regs) se_22_2 (by decide)
      (w6_code_slice_fp128Enum cfg 22 2 (by decide) se_22_2 se_22_2_eq) (by decide) u hupc
    obtain ⟨u1, hu1_def⟩ : ∃ u1 : State, u1 = (execAluList u se_22_2).setPC (pcAt 4374) := ⟨_, rfl⟩
    change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4374)) 2 2 at c0; rw [← hu1_def] at c0
    have hu1_x4 : u1.getReg .x4 = w6PartialAddr heap i := by
      rw [hu1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hx2, hx26]
      exact w6_partial_addr_eq heap i (by omega)
    have hu1_keep : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → u1.getReg reg = u.getReg reg := fun reg h3 h4 => by
      rw [hu1_def, getReg_setPC]; exact getReg_execAluList_not_mem u se_22_2 reg (by simp [se_22_2, aluDestReg, h3, h4])
    have c1 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _
      (w6_code_fp128Enum_at cfg 4374 24 rfl (by decide) _ rfl) u1 (by rw [hu1_def, pc_setPC])
      (addr := w6PartialAddr heap i) (val := 0#64)
      (by rw [hu1_x4, signExtend12_ofNat_small (by decide), BitVec.add_zero])
      (hs.w6_rw hkp hp (off := W6_PARTIAL_OFF + i * 8) (by have := w6_extra_bytes_val; have : W6_PARTIAL_OFF = 616112 := rfl; omega) (by have : W6_PARTIAL_OFF = 616112 := rfl; omega))
      (by rw [getReg_x0])
    let u2 := (u1.setMem (w6PartialAddr heap i) 0#64).setPC (pcAt 4375)
    have hfw_u2 : W6OnlyWrites heap u u2 (fun off => off = W6_PARTIAL_OFF + i * 8) := by
      have h1 : W6OnlyWrites heap u u1 (fun off => off = W6_PARTIAL_OFF + i * 8) :=
        W6OnlyWrites.of_mem_eq (by rw [hu1_def, mem_setPC, mem_execAluList])
      have h2 : W6OnlyWrites heap u1 (u1.setMem (w6PartialAddr heap i) 0#64) (fun off => off = W6_PARTIAL_OFF + i * 8) :=
        W6OnlyWrites.setMem_w6 (s := u1) (off := W6_PARTIAL_OFF + i * 8) (v := 0#64)
          (by have := w6_extra_bytes_val; have : W6_PARTIAL_OFF = 616112 := rfl; omega)
          (by have : W6_PARTIAL_OFF = 616112 := rfl; omega) rfl
      have h3 : W6OnlyWrites heap (u1.setMem (w6PartialAddr heap i) 0#64) u2 (fun off => off = W6_PARTIAL_OFF + i * 8) :=
        W6OnlyWrites.of_mem_eq (by simp only [u2, mem_setPC])
      exact (h1.trans h2).trans h3
    by_cases hdone : s_eff ≤ i
    · have hi_eq : i = s_eff := by omega
      have cBr := w6_step_bge_ge (regions := regs) (target := 4382) (by decide) .x2 .x20 _
        (w6_code_fp128Enum_at cfg 4375 25 rfl (by decide) _ rfl) u2 rfl
        (by simp only [u2, getReg_setPC, getReg_setMem]; rw [hu1_keep .x2 (by decide) (by decide), hu1_keep .x20 (by decide) (by decide), hx2, hx20, w6_enum_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega))
        (by decide)
      refine ⟨u2.setPC (pcAt 4382), 4, 4, (c0.trans c1).trans cBr, rfl,
        fun reg hreg => by rw [getReg_setPC, getReg_setPC, getReg_setMem]; exact hu1_keep reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
        (hfw_u2.trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _))).mono (fun off h => Or.inl ⟨i, le_rfl, by omega, h⟩),
        fun q hq1 hq2 => by have hqi : q = i := (by omega); rw [hqi]; simp only [u2, getMem_setPC]; exact MachineState.getMem_setMem_eq,
        fun q hq1 hq2 => by omega, by omega, by omega⟩
    · have hilt : i < s_eff := by omega
      have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x20 _
        (w6_code_fp128Enum_at cfg 4375 25 rfl (by decide) _ rfl) u2 rfl
        (by simp only [u2, getReg_setPC, getReg_setMem]; rw [hu1_keep .x2 (by decide) (by decide), hu1_keep .x20 (by decide) (by decide), hx2, hx20, w6_enum_slt_small (by omega) (by omega)]; exact decide_eq_true hilt)
      have c3 := w6_cps_alu_slice (regions := regs) se_26_2 (by decide)
        (w6_code_slice_fp128Enum cfg 26 2 (by decide) se_26_2 se_26_2_eq) (by decide) (u2.setPC (pcAt 4376)) rfl
      obtain ⟨u3, hu3_def⟩ : ∃ u3 : State, u3 = (execAluList (u2.setPC (pcAt 4376)) se_26_2).setPC (pcAt 4378) := ⟨_, rfl⟩
      change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4378)) 2 2 at c3; rw [← hu3_def] at c3
      have hu3_x4 : u3.getReg .x4 = w6XAddr heap i 0 := by
        rw [hu3_def]; simp only [u2, getReg_setPC, getReg_setMem, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte,
          hu1_keep .x2 (by decide) (by decide), hu1_keep .x24 (by decide) (by decide), hx2, hx24]
        exact w6_x_addr_lo heap i (by omega)
      have hu3_keep : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → u3.getReg reg = u.getReg reg := fun reg h3 h4 => by
        rw [hu3_def, getReg_setPC, getReg_execAluList_not_mem _ se_26_2 reg (by simp [se_26_2, aluDestReg, h3, h4]), getReg_setPC, getReg_setPC, getReg_setMem]
        exact hu1_keep reg h3 h4
      have c4 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _
        (w6_code_fp128Enum_at cfg 4378 28 rfl (by decide) _ rfl) u3 (by rw [hu3_def, pc_setPC])
        (addr := w6XAddr heap i 0) (val := 0#64) (by rw [hu3_x4, signExtend12_ofNat_small (by decide), BitVec.add_zero])
        (hs.w6_rw hkp hp (off := W6_X_OFF + (i * 2 + 0) * 8) (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega) (by have : W6_X_OFF = 602288 := rfl; omega))
        (by rw [getReg_x0])
      let u4 := (u3.setMem (w6XAddr heap i 0) 0#64).setPC (pcAt 4379)
      have c5 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _
        (w6_code_fp128Enum_at cfg 4379 29 rfl (by decide) _ rfl) u4 rfl
        (addr := w6XAddr heap i 1) (val := 0#64) (by rw [getReg_setPC, getReg_setMem, hu3_x4]; exact w6_x_addr_hi heap i (by omega))
        (hs.w6_rw hkp hp (off := W6_X_OFF + (i * 2 + 1) * 8) (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega) (by have : W6_X_OFF = 602288 := rfl; omega))
        (by rw [getReg_x0])
      let u5 := (u4.setMem (w6XAddr heap i 1) 0#64).setPC (pcAt 4380)
      have c6 := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
        (w6_code_fp128Enum_at cfg 4380 30 rfl (by decide) _ rfl) u5 rfl (val := BitVec.ofNat 64 (i + 1))
        (by rw [getReg_setPC, getReg_setMem, getReg_setPC, getReg_setMem, hu3_keep .x2 (by decide) (by decide), hx2, signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add])
      let u6 := (u5.setReg .x2 (BitVec.ofNat 64 (i + 1))).setPC (pcAt 4381)
      have c7 := w6_step_jal_x0 (regions := regs) (target := 4372) (by decide) _
        (w6_code_fp128Enum_at cfg 4381 31 rfl (by decide) _ rfl) u6 rfl (by decide)
      let uN := u6.setPC (pcAt 4372)
      have cIter : Cps (w6Image cfg) regs u uN 10 10 := ((((((c0.trans c1).trans cBr).trans c3).trans c4).trans c5).trans c6).trans c7
      have hfw_step : W6OnlyWrites heap u uN (fun off => off = W6_PARTIAL_OFF + i * 8 ∨ off = W6_X_OFF + (i * 2 + 0) * 8 ∨ off = W6_X_OFF + (i * 2 + 1) * 8) := by
        let P := fun off => off = W6_PARTIAL_OFF + i * 8 ∨ off = W6_X_OFF + (i * 2 + 0) * 8 ∨ off = W6_X_OFF + (i * 2 + 1) * 8
        have ha : W6OnlyWrites heap u u2 P := hfw_u2.mono (fun _ h => Or.inl h)
        have hb : W6OnlyWrites heap u2 u3 P := W6OnlyWrites.of_mem_eq (by rw [hu3_def, mem_setPC, mem_execAluList, mem_setPC])
        have hc : W6OnlyWrites heap u3 u4 P :=
          (W6OnlyWrites.setMem_w6 (s := u3) (off := W6_X_OFF + (i * 2 + 0) * 8) (v := 0#64)
            (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega)
            (by have : W6_X_OFF = 602288 := rfl; omega) (Or.inr (Or.inl rfl))).trans
          (W6OnlyWrites.of_mem_eq (by simp only [u4, mem_setPC]; rfl))
        have hd : W6OnlyWrites heap u4 u5 P :=
          (W6OnlyWrites.setMem_w6 (s := u4) (off := W6_X_OFF + (i * 2 + 1) * 8) (v := 0#64)
            (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega)
            (by have : W6_X_OFF = 602288 := rfl; omega) (Or.inr (Or.inr rfl))).trans
          (W6OnlyWrites.of_mem_eq (by simp only [u5, mem_setPC]; rfl))
        have he : W6OnlyWrites heap u5 uN P := W6OnlyWrites.of_mem_eq (by simp only [uN, u6, mem_setPC, mem_setReg_eq])
        exact (((ha.trans hb).trans hc).trans hd).trans he
      have huN_keep : ∀ reg, reg = .x20 ∨ reg = .x22 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x27 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → uN.getReg reg = u.getReg reg :=
        fun reg hreg => by
          simp only [uN, u6, u5, u4, getReg_setPC, getReg_setMem]
          rw [getReg_setReg_ne _ _ _ (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
          exact hu3_keep reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      obtain ⟨t, st, cy, cRest, ht_pc, ht_keep, hfwRest, ht_p, ht_x, hst, hcy⟩ :=
        ih (i + 1) uN (by omega) (by omega) rfl (by simp only [uN, u6, getReg_setPC]; exact getReg_setReg_self _ _ (by decide) _)
          ((huN_keep .x20 (by simp)).trans hx20) ((huN_keep .x24 (by simp)).trans hx24) ((huN_keep .x26 (by simp)).trans hx26)
      have hfw_tot : W6OnlyWrites heap u t (fun off =>
          (∃ q, i ≤ q ∧ q ≤ s_eff ∧ off = W6_PARTIAL_OFF + q * 8) ∨
          (∃ q w, i ≤ q ∧ q < s_eff ∧ w < 2 ∧ off = W6_X_OFF + (q * 2 + w) * 8)) :=
        (hfw_step.mono (fun off h => by rcases h with rfl | rfl | rfl; exact Or.inl ⟨i, le_rfl, by omega, rfl⟩; exact Or.inr ⟨i, 0, le_rfl, hilt, by decide, rfl⟩; exact Or.inr ⟨i, 1, le_rfl, hilt, by decide, rfl⟩)).trans
          (hfwRest.mono (fun off h => by rcases h with ⟨q, h1, h2, h3⟩ | ⟨q, w, h1, h2, h3, h4⟩; exact Or.inl ⟨q, by omega, h2, h3⟩; exact Or.inr ⟨q, w, by omega, h2, h3, h4⟩))
      refine ⟨t, 10 + st, 10 + cy, cIter.trans cRest, ht_pc,
        fun reg hreg => (ht_keep reg hreg).trans (huN_keep reg hreg), hfw_tot, ?_, ?_, by omega, by omega⟩
      · intro q hq1 hq2
        by_cases hqi : q = i
        · rw [hqi]
          unfold w6PartialAddr
          rw [hfwRest.read_w6 (off := W6_PARTIAL_OFF + i * 8) (by have := w6_extra_bytes_val; have : W6_PARTIAL_OFF = 616112 := rfl; omega)
            (by have : W6_PARTIAL_OFF = 616112 := rfl; omega) (by
              rintro (⟨q', h1, h2, h3⟩ | ⟨q', w', h1, h2, h3, h4⟩)
              · omega
              · have : W6_PARTIAL_OFF = 616112 := rfl; have : W6_X_OFF = 602288 := rfl; omega) hsp]
          simp only [uN, u6, u5, u4, getMem_setPC, getMem_setReg]; unfold w6XAddr
          have hne_p_x1 : w6Addr heap (W6_PARTIAL_OFF + i * 8) ≠ w6Addr heap (W6_X_OFF + (i * 2 + 1) * 8) :=
            w6Addr_ne_of_off_ne (by have := w6_extra_bytes_val; have : W6_PARTIAL_OFF = 616112 := rfl; omega)
              (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega)
              (by have : W6_PARTIAL_OFF = 616112 := rfl; have : W6_X_OFF = 602288 := rfl; omega) hsp
          have hne_p_x0 : w6Addr heap (W6_PARTIAL_OFF + i * 8) ≠ w6Addr heap (W6_X_OFF + (i * 2 + 0) * 8) :=
            w6Addr_ne_of_off_ne (by have := w6_extra_bytes_val; have : W6_PARTIAL_OFF = 616112 := rfl; omega)
              (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega)
              (by have : W6_PARTIAL_OFF = 616112 := rfl; have : W6_X_OFF = 602288 := rfl; omega) hsp
          rw [getMem_setMem_ne _ _ _ _ hne_p_x1, getMem_setPC, getMem_setMem_ne _ _ _ _ hne_p_x0]
          rw [enum_getMem_of_mem_eq (show u3.mem = u2.mem from by rw [hu3_def, mem_setPC, mem_execAluList, mem_setPC])]
          simp only [u2, getMem_setPC]; exact MachineState.getMem_setMem_eq
        · exact ht_p q (by omega) hq2
      · intro q hq1 hq2
        by_cases hqi : q = i
        · rw [hqi]
          constructor
          · unfold w6XAddr
            rw [hfwRest.read_w6 (off := W6_X_OFF + (i * 2 + 0) * 8) (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega)
              (by have : W6_X_OFF = 602288 := rfl; omega) (by
                rintro (⟨q', h1, h2, h3⟩ | ⟨q', w', h1, h2, h3, h4⟩)
                · have : W6_PARTIAL_OFF = 616112 := rfl; have : W6_X_OFF = 602288 := rfl; omega
                · omega) hsp]
            simp only [uN, u6, u5, u4, getMem_setPC, getMem_setReg]; unfold w6XAddr
            have hne_x01 : w6Addr heap (W6_X_OFF + (i * 2 + 0) * 8) ≠ w6Addr heap (W6_X_OFF + (i * 2 + 1) * 8) :=
              w6Addr_ne_of_off_ne (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega)
                (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega) (by omega) hsp
            rw [getMem_setMem_ne _ _ _ _ hne_x01, getMem_setPC]
            exact MachineState.getMem_setMem_eq
          · unfold w6XAddr
            rw [hfwRest.read_w6 (off := W6_X_OFF + (i * 2 + 1) * 8) (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega)
              (by have : W6_X_OFF = 602288 := rfl; omega) (by
                rintro (⟨q', h1, h2, h3⟩ | ⟨q', w', h1, h2, h3, h4⟩)
                · have : W6_PARTIAL_OFF = 616112 := rfl; have : W6_X_OFF = 602288 := rfl; omega
                · omega) hsp]
            simp only [uN, u6, u5, getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq
        · exact ht_x q (by omega) hq2

private theorem mul7_top192_eq_ediv (x_hi x_lo m_hi m_lo : Word) :
    ((rv64_mulhu x_lo m_lo).toNat : Int) +
      s128 (rv64_mulhsu x_hi m_lo) (x_hi * m_lo) +
      s128 (rv64_mulhsu m_hi x_lo) (m_hi * x_lo) +
      s128 (rv64_mulh x_hi m_hi) (x_hi * m_hi) * 2 ^ 64 =
    (s128 x_hi x_lo * s128 m_hi m_lo) / (2 ^ 64 : Int) := by
  have ⟨h0, h1⟩ := mul7_top192_exact x_hi x_lo m_hi m_lo
  set delta : Int := ((rv64_mulhu x_lo m_lo).toNat : Int) +
      s128 (rv64_mulhsu x_hi m_lo) (x_hi * m_lo) +
      s128 (rv64_mulhsu m_hi x_lo) (m_hi * x_lo) +
      s128 (rv64_mulh x_hi m_hi) (x_hi * m_hi) * 2 ^ 64
  set P : Int := s128 x_hi x_lo * s128 m_hi m_lo
  have hdm := Int.mul_ediv_add_emod P (2 ^ 64)
  have hm0 := Int.emod_nonneg P (by decide : (2 ^ 64 : Int) ≠ 0)
  have hml := Int.emod_lt_of_pos P (by decide : (0 : Int) < 2 ^ 64)
  omega

private theorem w6_enum_dot_iter_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (kk j s_eff : Nat) (hkk : kk < s_eff) (hjs : j < s_eff) (hs160 : s_eff ≤ 180) :
    let heap := w6Heap p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    ∀ (u : State),
      u.pc = pcAt 4398 →
      u.getReg .x3 = w6XAddr heap j 0 →
      u.getReg .x4 = w6XAddr heap s_eff 0 →
      u.getReg .x5 = w6MuAddr heap kk j 0 →
      let x_lo := u.getMem (w6XAddr heap j 0)
      let x_hi := u.getMem (w6XAddr heap j 1)
      let m_lo := u.getMem (w6MuAddr heap kk j 0)
      let m_hi := u.getMem (w6MuAddr heap kk j 1)
      ∃ (v : State) (st cy : Nat),
        Cps (w6Image cfg) regs u v st cy ∧
        v.pc = (if j + 1 < s_eff then pcAt 4398 else pcAt 4441) ∧
        v.mem = u.mem ∧
        (∀ r, r = .x4 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → v.getReg r = u.getReg r) ∧
        v.getReg .x3 = w6XAddr heap (j + 1) 0 ∧
        v.getReg .x5 = w6MuAddr heap kk (j + 1) 0 ∧
        (u192 (v.getReg .x12) (v.getReg .x11) (v.getReg .x10) : Int) ≡
          (u192 (u.getReg .x12) (u.getReg .x11) (u.getReg .x10) : Int) +
            (s128 x_hi x_lo * s128 m_hi m_lo) / (2 ^ 64 : Int) [ZMOD (2 ^ 192 : Int)] ∧
        st = 43 ∧ cy ≤ 50 := by
  intro heap regs u hupc hx3 hx4 hx5 x_lo x_hi m_lo m_hi
  have hlt63 : heap + w6TotalScratchBytes < 2 ^ 63 := w6Heap_total_lt_2p63 hs hkp hp
  have hrw_x0 := hs.w6_rw hkp hp (off := W6_X_OFF + (j * 2 + 0) * 8) (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega) (by have : W6_X_OFF = 602288 := rfl; omega)
  have hrw_x1 := hs.w6_rw hkp hp (off := W6_X_OFF + (j * 2 + 1) * 8) (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega) (by have : W6_X_OFF = 602288 := rfl; omega)
  have hrw_m0 := hs.w6_rw hkp hp (off := W6_MU_OFF + ((kk * 192 + j) * 2 + 0) * 8) (by have := w6_extra_bytes_val; have : W6_MU_OFF = 12464 := rfl; omega) (by have : W6_MU_OFF = 12464 := rfl; omega)
  have hrw_m1 := hs.w6_rw hkp hp (off := W6_MU_OFF + ((kk * 192 + j) * 2 + 1) * 8) (by have := w6_extra_bytes_val; have : W6_MU_OFF = 12464 := rfl; omega) (by have : W6_MU_OFF = 12464 := rfl; omega)
  -- 4 loads (`4398..4401`)
  have cL0 := w6_step_ld (regions := regs) (by decide) .x6 .x3 _ (w6_code_fp128Enum_at cfg 4398 48 rfl (by decide) _ rfl) u hupc
    (addr := w6XAddr heap j 0) (by rw [hx3, signExtend12_ofNat_small (by decide), BitVec.add_zero]) hrw_x0 (val := x_lo) rfl
  let u1 := (u.setReg .x6 x_lo).setPC (pcAt 4399)
  have cL1 := w6_step_ld (regions := regs) (by decide) .x7 .x3 _ (w6_code_fp128Enum_at cfg 4399 49 rfl (by decide) _ rfl) u1 rfl
    (addr := w6XAddr heap j 1) (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hx3]; exact w6_x_addr_hi heap j (by omega)) hrw_x1 (val := x_hi) (by simp only [u1, getMem_setPC, getMem_setReg]; rfl)
  let u2 := (u1.setReg .x7 x_hi).setPC (pcAt 4400)
  have cL2 := w6_step_ld (regions := regs) (by decide) .x8 .x5 _ (w6_code_fp128Enum_at cfg 4400 50 rfl (by decide) _ rfl) u2 rfl
    (addr := w6MuAddr heap kk j 0) (by simp only [u2, u1, getReg_setPC]; rw [getReg_setReg_ne _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hx5, signExtend12_ofNat_small (by decide), BitVec.add_zero])
    hrw_m0 (val := m_lo) (by simp only [u2, u1, getMem_setPC, getMem_setReg]; rfl)
  let u3 := (u2.setReg .x8 m_lo).setPC (pcAt 4401)
  have cL3 := w6_step_ld (regions := regs) (by decide) .x9 .x5 _ (w6_code_fp128Enum_at cfg 4401 51 rfl (by decide) _ rfl) u3 rfl
    (addr := w6MuAddr heap kk j 1) (by
      simp only [u3, u2, u1, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hx5, signExtend12_ofNat_small (by decide)]
      unfold w6MuAddr; rw [w6Addr_add_const]; congr 1; omega)
    hrw_m1 (val := m_hi) (by simp only [u3, u2, u1, getMem_setPC, getMem_setReg]; rfl)
  obtain ⟨s0, cLoads, hs0_pc, hs0_mem, hs0_r⟩ : ∃ s0 : State, Cps (w6Image cfg) regs u s0 4 4 ∧ s0.pc = pcAt 4402 ∧ s0.mem = u.mem ∧
      (s0.getReg .x6 = x_lo ∧ s0.getReg .x7 = x_hi ∧ s0.getReg .x8 = m_lo ∧ s0.getReg .x9 = m_hi ∧
       s0.getReg .x10 = u.getReg .x10 ∧ s0.getReg .x11 = u.getReg .x11 ∧ s0.getReg .x12 = u.getReg .x12 ∧
       s0.getReg .x3 = w6XAddr heap j 0 ∧ s0.getReg .x5 = w6MuAddr heap kk j 0 ∧
       ∀ r, r = .x4 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → s0.getReg r = u.getReg r) := by
    let s0 := (u3.setReg .x9 m_hi).setPC (pcAt 4402)
    refine ⟨s0, ((cL0.trans cL1).trans cL2).trans cL3, rfl, by simp only [s0, u3, u2, u1, mem_setPC, mem_setReg_eq],
      ⟨by dsimp only [s0, u3, u2, u1]; repeat (first | rw [getReg_setPC] | rw [getReg_setReg_self _ _ (by decide)] | rw [getReg_setReg_ne _ _ _ (by decide)]),
       by dsimp only [s0, u3, u2, u1]; repeat (first | rw [getReg_setPC] | rw [getReg_setReg_self _ _ (by decide)] | rw [getReg_setReg_ne _ _ _ (by decide)]),
       by dsimp only [s0, u3, u2, u1]; repeat (first | rw [getReg_setPC] | rw [getReg_setReg_self _ _ (by decide)] | rw [getReg_setReg_ne _ _ _ (by decide)]),
       by dsimp only [s0, u3, u2, u1]; repeat (first | rw [getReg_setPC] | rw [getReg_setReg_self _ _ (by decide)] | rw [getReg_setReg_ne _ _ _ (by decide)]),
       by dsimp only [s0, u3, u2, u1]; repeat (first | rw [getReg_setPC] | rw [getReg_setReg_ne _ _ _ (by decide)]),
       by dsimp only [s0, u3, u2, u1]; repeat (first | rw [getReg_setPC] | rw [getReg_setReg_ne _ _ _ (by decide)]),
       by dsimp only [s0, u3, u2, u1]; repeat (first | rw [getReg_setPC] | rw [getReg_setReg_ne _ _ _ (by decide)]),
       by dsimp only [s0, u3, u2, u1]; repeat (first | rw [getReg_setPC] | rw [getReg_setReg_ne _ _ _ (by decide)]); exact hx3,
       by dsimp only [s0, u3, u2, u1]; repeat (first | rw [getReg_setPC] | rw [getReg_setReg_ne _ _ _ (by decide)]); exact hx5,
       fun r hr => by
         dsimp only [s0, u3, u2, u1]
         rw [getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
           getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
           getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
           getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]⟩⟩
  obtain ⟨hs0_6, hs0_7, hs0_8, hs0_9, hs0_10, hs0_11, hs0_12, hs0_3, hs0_5, hs0_keep⟩ := hs0_r
  -- 4 pure-ALU slices (`se_52_6`, `se_58_12`, `se_70_12`, `se_82_8`) with opaque intermediate states!
  have cA1 := w6_cps_alu_slice (regions := regs) se_52_6 (by decide) (w6_code_slice_fp128Enum cfg 52 6 (by decide) se_52_6 se_52_6_eq) (by decide) s0 hs0_pc
  obtain ⟨s1, hs1_def⟩ : ∃ s1 : State, s1 = (execAluList s0 se_52_6).setPC (pcAt 4408) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4408)) _ _ at cA1; rw [← hs1_def] at cA1
  have hs1_mem : s1.mem = u.mem := by rw [hs1_def, mem_setPC, mem_execAluList]; exact hs0_mem
  have hs1_keep : ∀ r, r = .x3 ∨ r = .x4 ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x8 ∨ r = .x9 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → s1.getReg r = s0.getReg r :=
    fun r hr => by rw [hs1_def, getReg_setPC]; exact getReg_execAluList_not_mem s0 se_52_6 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hs1_mod : (u192 (s1.getReg .x12) (s1.getReg .x11) (s1.getReg .x10) : Int) ≡
      (u192 (u.getReg .x12) (u.getReg .x11) (u.getReg .x10) : Int) + ((rv64_mulhu x_lo m_lo).toNat : Int) [ZMOD (2 ^ 192 : Int)] := by
    have h1 := u192_add_u64_mod (u.getReg .x12) (u.getReg .x11) (u.getReg .x10) (rv64_mulhu x_lo m_lo)
    have h10 : s1.getReg .x10 = u.getReg .x10 + rv64_mulhu x_lo m_lo := by
      rw [hs1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hs0_6, hs0_8, hs0_10]
    have h11 : s1.getReg .x11 = u.getReg .x11 + (if BitVec.ult (u.getReg .x10 + rv64_mulhu x_lo m_lo) (rv64_mulhu x_lo m_lo) then 1#64 else 0#64) := by
      rw [hs1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hs0_6, hs0_8, hs0_10, hs0_11]
    have h12 : s1.getReg .x12 = u.getReg .x12 + (if BitVec.ult (u.getReg .x11 + (if BitVec.ult (u.getReg .x10 + rv64_mulhu x_lo m_lo) (rv64_mulhu x_lo m_lo) then 1#64 else 0#64)) (if BitVec.ult (u.getReg .x10 + rv64_mulhu x_lo m_lo) (rv64_mulhu x_lo m_lo) then 1#64 else 0#64) then 1#64 else 0#64) := by
      rw [hs1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hs0_6, hs0_8, hs0_10, hs0_11, hs0_12]
    rw [h10, h11, h12]; exact h1
  have cA2 := w6_cps_alu_slice (regions := regs) se_58_12 (by decide) (w6_code_slice_fp128Enum cfg 58 12 (by decide) se_58_12 se_58_12_eq) (by decide) s1 (by rw [hs1_def, pc_setPC])
  obtain ⟨s2, hs2_def⟩ : ∃ s2 : State, s2 = (execAluList s1 se_58_12).setPC (pcAt 4420) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4420)) _ _ at cA2; rw [← hs2_def] at cA2
  have hs2_mem : s2.mem = u.mem := by rw [hs2_def, mem_setPC, mem_execAluList]; exact hs1_mem
  have hs2_keep : ∀ r, r = .x3 ∨ r = .x4 ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x8 ∨ r = .x9 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → s2.getReg r = s1.getReg r :=
    fun r hr => by rw [hs2_def, getReg_setPC]; exact getReg_execAluList_not_mem s1 se_58_12 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hs2_mod : (u192 (s2.getReg .x12) (s2.getReg .x11) (s2.getReg .x10) : Int) ≡
      (u192 (s1.getReg .x12) (s1.getReg .x11) (s1.getReg .x10) : Int) + s128 (rv64_mulhsu x_hi m_lo) (x_hi * m_lo) [ZMOD (2 ^ 192 : Int)] := by
    have h7 : s1.getReg .x7 = x_hi := (hs1_keep .x7 (by simp)).trans hs0_7
    have h8 : s1.getReg .x8 = m_lo := (hs1_keep .x8 (by simp)).trans hs0_8
    have h2 := u192_add_s128_mod (s1.getReg .x12) (s1.getReg .x11) (s1.getReg .x10) (rv64_mulhsu x_hi m_lo) (x_hi * m_lo)
    have h10 : s2.getReg .x10 = s1.getReg .x10 + x_hi * m_lo := by
      rw [hs2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, h7, h8]
    have h11 : s2.getReg .x11 = (s1.getReg .x11 + (if BitVec.ult (s1.getReg .x10 + x_hi * m_lo) (x_hi * m_lo) then 1#64 else 0#64)) + rv64_mulhsu x_hi m_lo := by
      rw [hs2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, h7, h8]
    have h12 : s2.getReg .x12 =
        ((s1.getReg .x12 + (if BitVec.ult (s1.getReg .x11 + (if BitVec.ult (s1.getReg .x10 + x_hi * m_lo) (x_hi * m_lo) then 1#64 else 0#64)) (if BitVec.ult (s1.getReg .x10 + x_hi * m_lo) (x_hi * m_lo) then 1#64 else 0#64) then 1#64 else 0#64)) +
         (if BitVec.ult ((s1.getReg .x11 + (if BitVec.ult (s1.getReg .x10 + x_hi * m_lo) (x_hi * m_lo) then 1#64 else 0#64)) + rv64_mulhsu x_hi m_lo) (rv64_mulhsu x_hi m_lo) then 1#64 else 0#64)) +
        BitVec.sshiftRight (rv64_mulhsu x_hi m_lo) 63 := by
      rw [hs2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, h7, h8]; rfl
    rw [h10, h11, h12]; exact h2
  have cA3 := w6_cps_alu_slice (regions := regs) se_70_12 (by decide) (w6_code_slice_fp128Enum cfg 70 12 (by decide) se_70_12 se_70_12_eq) (by decide) s2 (by rw [hs2_def, pc_setPC])
  obtain ⟨s3, hs3_def⟩ : ∃ s3 : State, s3 = (execAluList s2 se_70_12).setPC (pcAt 4432) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4432)) _ _ at cA3; rw [← hs3_def] at cA3
  have hs3_mem : s3.mem = u.mem := by rw [hs3_def, mem_setPC, mem_execAluList]; exact hs2_mem
  have hs3_keep : ∀ r, r = .x3 ∨ r = .x4 ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x8 ∨ r = .x9 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → s3.getReg r = s2.getReg r :=
    fun r hr => by rw [hs3_def, getReg_setPC]; exact getReg_execAluList_not_mem s2 se_70_12 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hs3_mod : (u192 (s3.getReg .x12) (s3.getReg .x11) (s3.getReg .x10) : Int) ≡
      (u192 (s2.getReg .x12) (s2.getReg .x11) (s2.getReg .x10) : Int) + s128 (rv64_mulhsu m_hi x_lo) (m_hi * x_lo) [ZMOD (2 ^ 192 : Int)] := by
    have h6 : s2.getReg .x6 = x_lo := (hs2_keep .x6 (by simp)).trans ((hs1_keep .x6 (by simp)).trans hs0_6)
    have h9 : s2.getReg .x9 = m_hi := (hs2_keep .x9 (by simp)).trans ((hs1_keep .x9 (by simp)).trans hs0_9)
    have h3 := u192_add_s128_mod (s2.getReg .x12) (s2.getReg .x11) (s2.getReg .x10) (rv64_mulhsu m_hi x_lo) (m_hi * x_lo)
    have h10 : s3.getReg .x10 = s2.getReg .x10 + m_hi * x_lo := by
      rw [hs3_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, h6, h9]
    have h11 : s3.getReg .x11 = (s2.getReg .x11 + (if BitVec.ult (s2.getReg .x10 + m_hi * x_lo) (m_hi * x_lo) then 1#64 else 0#64)) + rv64_mulhsu m_hi x_lo := by
      rw [hs3_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, h6, h9]
    have h12 : s3.getReg .x12 =
        ((s2.getReg .x12 + (if BitVec.ult (s2.getReg .x11 + (if BitVec.ult (s2.getReg .x10 + m_hi * x_lo) (m_hi * x_lo) then 1#64 else 0#64)) (if BitVec.ult (s2.getReg .x10 + m_hi * x_lo) (m_hi * x_lo) then 1#64 else 0#64) then 1#64 else 0#64)) +
         (if BitVec.ult ((s2.getReg .x11 + (if BitVec.ult (s2.getReg .x10 + m_hi * x_lo) (m_hi * x_lo) then 1#64 else 0#64)) + rv64_mulhsu m_hi x_lo) (rv64_mulhsu m_hi x_lo) then 1#64 else 0#64)) +
        BitVec.sshiftRight (rv64_mulhsu m_hi x_lo) 63 := by
      rw [hs3_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, h6, h9]; rfl
    rw [h10, h11, h12]; exact h3
  have cA4 := w6_cps_alu_slice (regions := regs) se_82_8 (by decide) (w6_code_slice_fp128Enum cfg 82 8 (by decide) se_82_8 se_82_8_eq) (by decide) s3 (by rw [hs3_def, pc_setPC])
  obtain ⟨s4, hs4_def⟩ : ∃ s4 : State, s4 = (execAluList s3 se_82_8).setPC (pcAt 4440) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4440)) _ _ at cA4; rw [← hs4_def] at cA4
  have hs4_mem : s4.mem = u.mem := by rw [hs4_def, mem_setPC, mem_execAluList]; exact hs3_mem
  have hs4_keep : ∀ r, r = .x4 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → s4.getReg r = u.getReg r :=
    fun r hr => by
      rw [hs4_def, getReg_setPC, getReg_execAluList_not_mem s3 se_82_8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
        hs3_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp),
        hs2_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp),
        hs1_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp), hs0_keep r hr]
  have hs4_x3 : s4.getReg .x3 = w6XAddr heap (j + 1) 0 := by
    have h3 : s3.getReg .x3 = w6XAddr heap j 0 := (hs3_keep .x3 (by simp)).trans ((hs2_keep .x3 (by simp)).trans ((hs1_keep .x3 (by simp)).trans hs0_3))
    rw [hs4_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, h3]; rw [signExtend12_ofNat_small (by decide)]
    unfold w6XAddr; rw [w6Addr_add_const]; congr 1; omega
  have hs4_x5 : s4.getReg .x5 = w6MuAddr heap kk (j + 1) 0 := by
    have h5 : s3.getReg .x5 = w6MuAddr heap kk j 0 := (hs3_keep .x5 (by simp)).trans ((hs2_keep .x5 (by simp)).trans ((hs1_keep .x5 (by simp)).trans hs0_5))
    rw [hs4_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, h5]; rw [signExtend12_ofNat_small (by decide)]
    unfold w6MuAddr; rw [w6Addr_add_const]; congr 1; omega
  have hs4_mod : (u192 (s4.getReg .x12) (s4.getReg .x11) (s4.getReg .x10) : Int) ≡
      (u192 (u.getReg .x12) (u.getReg .x11) (u.getReg .x10) : Int) + (s128 x_hi x_lo * s128 m_hi m_lo) / (2 ^ 64 : Int) [ZMOD (2 ^ 192 : Int)] := by
    have h7 : s3.getReg .x7 = x_hi := (hs3_keep .x7 (by simp)).trans ((hs2_keep .x7 (by simp)).trans ((hs1_keep .x7 (by simp)).trans hs0_7))
    have h9 : s3.getReg .x9 = m_hi := (hs3_keep .x9 (by simp)).trans ((hs2_keep .x9 (by simp)).trans ((hs1_keep .x9 (by simp)).trans hs0_9))
    have h4 := u192_add_s128_shl64_mod (s3.getReg .x12) (s3.getReg .x11) (s3.getReg .x10) (rv64_mulh x_hi m_hi) (x_hi * m_hi)
    have h10 : s4.getReg .x10 = s3.getReg .x10 := by
      rw [hs4_def, getReg_setPC]; exact getReg_execAluList_not_mem s3 se_82_8 .x10 (by decide)
    have h11 : s4.getReg .x11 = s3.getReg .x11 + x_hi * m_hi := by
      rw [hs4_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, h7, h9]
    have h12 : s4.getReg .x12 = (s3.getReg .x12 + (if BitVec.ult (s3.getReg .x11 + x_hi * m_hi) (x_hi * m_hi) then 1#64 else 0#64)) + rv64_mulh x_hi m_hi := by
      rw [hs4_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, h7, h9]
    have hcomb4 : (u192 (s4.getReg .x12) (s4.getReg .x11) (s4.getReg .x10) : Int) ≡
        (u192 (s3.getReg .x12) (s3.getReg .x11) (s3.getReg .x10) : Int) + s128 (rv64_mulh x_hi m_hi) (x_hi * m_hi) * 2 ^ 64 [ZMOD (2 ^ 192 : Int)] := by
      rw [h10, h11, h12]; exact h4
    have hchain := (((hcomb4.trans (Int.ModEq.add_right _ hs3_mod)).trans (Int.ModEq.add_right _ (Int.ModEq.add_right _ hs2_mod))).trans
      (Int.ModEq.add_right _ (Int.ModEq.add_right _ (Int.ModEq.add_right _ hs1_mod))))
    rw [← mul7_top192_eq_ediv x_hi x_lo m_hi m_lo]
    simpa only [add_assoc] using hchain
  -- Final branch `4440`: `BLT .x3 .x4 4398`!
  have hcyc_le : 4 + aluCycles se_52_6 + aluCycles se_58_12 + aluCycles se_70_12 + aluCycles se_82_8 + 1 ≤ 50 := by decide
  have hslt : BitVec.slt (s4.getReg .x3) (s4.getReg .x4) = decide (j + 1 < s_eff) := by
    rw [hs4_x3, hs4_keep .x4 (Or.inl rfl), hx4]
    unfold w6XAddr
    have htot : w6TotalScratchBytes = W6_BASE_OFF + W6_EXTRA_BYTES := rfl
    have hev := w6_extra_bytes_val
    have hxoff : W6_X_OFF = 602288 := rfl
    rw [w6_enum_slt_addr (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  by_cases hcont : j + 1 < s_eff
  · have cBr := w6_step_blt_lt (regions := regs) (target := 4398) (by decide) .x3 .x4 _
      (w6_code_fp128Enum_at cfg 4440 90 rfl (by decide) _ rfl) s4 (by rw [hs4_def, pc_setPC])
      (by rw [hslt]; exact decide_eq_true hcont) (by decide)
    refine ⟨s4.setPC (pcAt 4398), _, _, ((((cLoads.trans cA1).trans cA2).trans cA3).trans cA4).trans cBr,
      by rw [if_pos hcont, pc_setPC], by rw [mem_setPC]; exact hs4_mem,
      fun r hr => by rw [getReg_setPC]; exact hs4_keep r hr,
      by rw [getReg_setPC]; exact hs4_x3, by rw [getReg_setPC]; exact hs4_x5,
      by simp only [getReg_setPC]; exact hs4_mod, by decide, by omega⟩
  · have cBr := w6_step_blt_ge (regions := regs) (by decide) .x3 .x4 _
      (w6_code_fp128Enum_at cfg 4440 90 rfl (by decide) _ rfl) s4 (by rw [hs4_def, pc_setPC])
      (by rw [hslt]; exact decide_eq_false hcont)
    refine ⟨s4.setPC (pcAt 4441), _, _, ((((cLoads.trans cA1).trans cA2).trans cA3).trans cA4).trans cBr,
      by rw [if_neg hcont, pc_setPC], by rw [mem_setPC]; exact hs4_mem,
      fun r hr => by rw [getReg_setPC]; exact hs4_keep r hr,
      by rw [getReg_setPC]; exact hs4_x3, by rw [getReg_setPC]; exact hs4_x5,
      by simp only [getReg_setPC]; exact hs4_mod, by decide, by omega⟩

/-- Full `enum_dot_loop` (`4398 → 4441`, zero memory writes!) accumulating `∑_{l=j}^{s_eff-1} (x_l * M[kk][l]) / 2^64` mod `2^192`. -/
private theorem w6_enum_dot_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (kk s_eff : Nat) (hkk : kk < s_eff) (hs160 : s_eff ≤ 180)
    (x : Nat → Int) (M_hi M_lo : Nat → Nat → Word) :
    let heap := w6Heap p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    ∀ (rem j : Nat) (u : State),
      1 ≤ rem → j + rem = s_eff →
      u.pc = pcAt 4398 →
      u.getReg .x3 = w6XAddr heap j 0 →
      u.getReg .x4 = w6XAddr heap s_eff 0 →
      u.getReg .x5 = w6MuAddr heap kk j 0 →
      (∀ l, j ≤ l → l < s_eff → readX128 u heap l = x l) →
      (∀ l, j ≤ l → l < s_eff → u.getMem (w6MuAddr heap kk l 0) = M_lo kk l ∧ u.getMem (w6MuAddr heap kk l 1) = M_hi kk l) →
      ∃ (t : State) (st cy : Nat),
        Cps (w6Image cfg) regs u t st cy ∧
        t.pc = pcAt 4441 ∧
        t.mem = u.mem ∧
        (∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = u.getReg r) ∧
        (u192 (t.getReg .x12) (t.getReg .x11) (t.getReg .x10) : Int) ≡
          (u192 (u.getReg .x12) (u.getReg .x11) (u.getReg .x10) : Int) +
            ∑ l ∈ Finset.Ico j s_eff, (x l * s128 (M_hi kk l) (M_lo kk l)) / (2 ^ 64 : Int) [ZMOD (2 ^ 192 : Int)] ∧
        st ≤ 43 * rem ∧ cy ≤ 50 * rem := by
  intro heap regs rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ r ih =>
    intro j u _ hsum hupc hx3 hx4 hx5 hxv hMv
    obtain ⟨v, st1, cy1, c1, hv_pc, hv_mem, hv_keep, hv_x3, hv_x5, hv_mod, hst1, hcy1⟩ :=
      w6_enum_dot_iter_at hs hkp hp kk j s_eff hkk (by omega) hs160 u hupc hx3 hx4 hx5
    have hxj : s128 (u.getMem (w6XAddr heap j 1)) (u.getMem (w6XAddr heap j 0)) = x j := hxv j le_rfl (by omega)
    have ⟨hm0, hm1⟩ := hMv j le_rfl (by omega)
    rw [hxj, hm0, hm1] at hv_mod
    by_cases hr0 : r = 0
    · subst hr0
      have hjs : j + 1 = s_eff := by omega
      rw [if_neg (by omega)] at hv_pc
      have hico : Finset.Ico j s_eff = {j} := by ext l; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hico, Finset.sum_singleton]
      exact ⟨v, st1, cy1, c1, hv_pc, hv_mem, fun reg hreg => hv_keep reg (Or.inr hreg), hv_mod, by omega, by omega⟩
    · have hjlt : j + 1 < s_eff := by omega
      rw [if_pos hjlt] at hv_pc
      obtain ⟨t, st2, cy2, c2, ht_pc, ht_mem, ht_keep, ht_mod, hst2, hcy2⟩ :=
        ih (j + 1) v (by omega) (by omega) hv_pc hv_x3 ((hv_keep .x4 (Or.inl rfl)).trans hx4) hv_x5
          (fun l hl1 hl2 => by unfold readX128; rw [enum_getMem_of_mem_eq hv_mem, enum_getMem_of_mem_eq hv_mem]; exact hxv l (by omega) hl2)
          (fun l hl1 hl2 => by rw [enum_getMem_of_mem_eq hv_mem, enum_getMem_of_mem_eq hv_mem]; exact hMv l (by omega) hl2)
      have hico : Finset.Ico j s_eff = insert j (Finset.Ico (j + 1) s_eff) := by
        ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnm : j ∉ Finset.Ico (j + 1) s_eff := by simp
      refine ⟨t, st1 + st2, cy1 + cy2, c1.trans c2, ht_pc, ht_mem.trans hv_mem,
        fun reg hreg => (ht_keep reg hreg).trans (hv_keep reg (Or.inr hreg)), ?_, by omega, by omega⟩
      rw [hico, Finset.sum_insert hnm, ← add_assoc]
      exact ht_mod.trans (Int.ModEq.add_right _ hv_mod)

/-- Exact execution of `enum_enter` (`4384 → 4501`): computes `c = -enumDotAcc`, rounds to `(x0, frac_c)`,
stores `center[kk]`, `step[kk] = (frac_c, init_delta)`, `dir[kk]`, and `x[kk] = x0 + init_delta`! -/
theorem w6_enum_enter_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (kk last_nz s_eff : Nat) (hkk : kk < s_eff) (hlnz : last_nz ≤ s_eff) (hs160 : s_eff ≤ 180)
    (x : Nat → Int) (M_hi M_lo : Nat → Nat → Word)
    (hacc_bd : |enumDotAcc M_hi M_lo x kk s_eff| < 2 ^ 180) :
    let heap := w6Heap p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    let c : Int := -enumDotAcc M_hi M_lo x kk s_eff
    let x0 : Int := (c + 2 ^ 61) / (2 ^ 62 : Int)
    let fc : Int := c - x0 * (2 ^ 62 : Int)
    let init_delta : Int := if kk = 0 ∧ last_nz = s_eff then 1 else 0
    let init_dir : Int := if kk = 0 ∧ last_nz = s_eff then 1 else if 0 ≤ fc then 1 else -1
    ∀ (u : State),
      u.pc = pcAt 4384 →
      u.getReg .x20 = BitVec.ofNat 64 s_eff →
      u.getReg .x21 = BitVec.ofNat 64 kk →
      u.getReg .x23 = BitVec.ofNat 64 last_nz →
      u.getReg .x24 = w6Addr heap W6_X_OFF →
      u.getReg .x25 = w6Addr heap W6_B_OFF →
      u.getReg .x26 = w6Addr heap W6_PARTIAL_OFF →
      u.getReg .x27 = w6Addr heap W6_MU_OFF →
      u.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) →
      (∀ l, kk + 1 ≤ l → l < s_eff → readX128 u heap l = x l) →
      (∀ l, kk + 1 ≤ l → l < s_eff → u.getMem (w6MuAddr heap kk l 0) = M_lo kk l ∧ u.getMem (w6MuAddr heap kk l 1) = M_hi kk l) →
      ∃ (t : State) (st cy : Nat),
        Cps (w6Image cfg) regs u t st cy ∧
        t.pc = pcAt 4501 ∧
        (∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = u.getReg r) ∧
        t.getReg .x8 = BitVec.ofInt 64 fc ∧
        t.getReg .x16 = BitVec.ofInt 64 init_delta ∧
        W6OnlyWrites heap u t (fun off =>
          (∃ w < 2, off = W6_CENTER_OFF + (kk * 2 + w) * 8) ∨
          (∃ w < 2, off = W6_STEP_OFF + (kk * 2 + w) * 8) ∨
          off = W6_DIR_OFF + kk * 8 ∨
          (∃ w < 2, off = W6_X_OFF + (kk * 2 + w) * 8)) ∧
        s128 (t.getMem (w6CenterAddr heap kk 1)) (t.getMem (w6CenterAddr heap kk 0)) = x0 ∧
        t.getMem (w6StepAddr heap kk 0) = BitVec.ofInt 64 fc ∧
        t.getMem (w6StepAddr heap kk 1) = BitVec.ofInt 64 init_delta ∧
        t.getMem (w6DirAddr heap kk) = BitVec.ofInt 64 init_dir ∧
        readX128 t heap kk = x0 + init_delta ∧
        st ≤ 43 * (s_eff - (kk + 1)) + 75 ∧ cy ≤ 50 * (s_eff - (kk + 1)) + 75 := by
  intro heap regs c x0 fc init_delta init_dir u hupc hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hxv hMv
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := (hs.layout_facts hkp hp).2.2.2.1
  -- Step 1 (`4384..4441`): dot product (skip if `kk + 1 ≥ s_eff`, else `se_39_9` + `w6_enum_dot_loop_at`)!
  have hdot : ∃ (v : State) (stD cyD : Nat),
      Cps (w6Image cfg) regs u v stD cyD ∧
      v.pc = pcAt 4441 ∧
      v.mem = u.mem ∧
      (∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → v.getReg r = u.getReg r) ∧
      (u192 (v.getReg .x12) (v.getReg .x11) (v.getReg .x10) : Int) ≡ enumDotAcc M_hi M_lo x kk s_eff [ZMOD (2 ^ 192 : Int)] ∧
      stD ≤ 43 * (s_eff - (kk + 1)) + 15 ∧ cyD ≤ 50 * (s_eff - (kk + 1)) + 15 := by
    have c0 := w6_cps_alu_slice (regions := regs) se_34_4 (by decide)
      (w6_code_slice_fp128Enum cfg 34 4 (by decide) se_34_4 se_34_4_eq) (by decide) u hupc
    obtain ⟨u1, hu1_def⟩ : ∃ u1 : State, u1 = (execAluList u se_34_4).setPC (pcAt 4388) := ⟨_, rfl⟩
    change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4388)) _ _ at c0; rw [← hu1_def] at c0
    have hu1_mem : u1.mem = u.mem := by rw [hu1_def, mem_setPC, mem_execAluList]
    have hu1_keep : ∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → u1.getReg r = u.getReg r :=
      fun r hr => by rw [hu1_def, getReg_setPC]; exact getReg_execAluList_not_mem u se_34_4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    have hu1_10 : u1.getReg .x10 = 0#64 := by rw [hu1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hu1_11 : u1.getReg .x11 = 0#64 := by rw [hu1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hu1_12 : u1.getReg .x12 = 0#64 := by rw [hu1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hu1_2 : u1.getReg .x2 = BitVec.ofNat 64 (kk + 1) := by
      rw [hu1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hx21]; rw [signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add]
    by_cases hskip : s_eff ≤ kk + 1
    · have cBr := w6_step_bge_ge (regions := regs) (target := 4441) (by decide) .x2 .x20 _
        (w6_code_fp128Enum_at cfg 4388 38 rfl (by decide) _ rfl) u1 (by rw [hu1_def, pc_setPC])
        (by rw [hu1_2, hu1_keep .x20 (by simp), hx20, w6_enum_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
      have hacc0 : enumDotAcc M_hi M_lo x kk s_eff = 0 := by
        unfold enumDotAcc; rw [Finset.Ico_eq_empty_of_le hskip, Finset.sum_empty]
      refine ⟨u1.setPC (pcAt 4441), _, _, c0.trans cBr, rfl, by rw [mem_setPC]; exact hu1_mem,
        fun r hr => by rw [getReg_setPC]; exact hu1_keep r hr, ?_, by have : se_34_4.length = 4 := rfl; omega, by have : aluCycles se_34_4 = 4 := (by decide); omega⟩
      simp only [getReg_setPC, hu1_12, hu1_11, hu1_10, hacc0]; unfold u192; simp
    · have hlt : kk + 1 < s_eff := by omega
      have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x20 _
        (w6_code_fp128Enum_at cfg 4388 38 rfl (by decide) _ rfl) u1 (by rw [hu1_def, pc_setPC])
        (by rw [hu1_2, hu1_keep .x20 (by simp), hx20, w6_enum_slt_small (by omega) (by omega)]; exact decide_eq_true hlt)
      have c1 := w6_cps_alu_slice (regions := regs) se_39_9 (by decide)
        (w6_code_slice_fp128Enum cfg 39 9 (by decide) se_39_9 se_39_9_eq) (by decide) (u1.setPC (pcAt 4389)) rfl
      obtain ⟨u2, hu2_def⟩ : ∃ u2 : State, u2 = (execAluList (u1.setPC (pcAt 4389)) se_39_9).setPC (pcAt 4398) := ⟨_, rfl⟩
      change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4398)) _ _ at c1; rw [← hu2_def] at c1
      have hu2_mem : u2.mem = u.mem := by rw [hu2_def, mem_setPC, mem_execAluList, mem_setPC]; exact hu1_mem
      have hu2_keep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → u2.getReg r = u1.getReg r :=
        fun r hr => by rw [hu2_def, getReg_setPC, getReg_execAluList_not_mem _ se_39_9 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), getReg_setPC]
      have hu2_x3 : u2.getReg .x3 = w6XAddr heap (kk + 1) 0 := by
        rw [hu2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu1_2, hu1_keep .x24 (by simp), hx24]
        exact w6_x_addr_lo heap (kk + 1) (by omega)
      have hu2_x4 : u2.getReg .x4 = w6XAddr heap s_eff 0 := by
        rw [hu2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu1_keep .x20 (by simp), hu1_keep .x24 (by simp), hx20, hx24]
        exact w6_x_addr_lo heap s_eff (by omega)
      have hu2_x5 : u2.getReg .x5 = w6MuAddr heap kk (kk + 1) 0 := by
        rw [hu2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu1_2, hu1_keep .x21 (by simp), hu1_keep .x27 (by simp), hx21, hx27]
        rw [show (0#64 + signExtend12 (BitVec.ofNat 12 192)) = BitVec.ofNat 64 192 by decide]
        exact w6_mu_addr_lo heap kk (kk + 1) (by omega) (by omega)
      obtain ⟨v, stL, cyL, cL, hv_pc, hv_mem, hv_keep, hv_mod, hstL, hcyL⟩ :=
        w6_enum_dot_loop_at hs hkp hp kk s_eff hkk hs160 x M_hi M_lo (s_eff - (kk + 1)) (kk + 1) u2 (by omega) (by omega) (by rw [hu2_def, pc_setPC])
          hu2_x3 hu2_x4 hu2_x5
          (fun l hl1 hl2 => by unfold readX128; rw [enum_getMem_of_mem_eq hu2_mem, enum_getMem_of_mem_eq hu2_mem]; exact hxv l hl1 hl2)
          (fun l hl1 hl2 => by rw [enum_getMem_of_mem_eq hu2_mem, enum_getMem_of_mem_eq hu2_mem]; exact hMv l hl1 hl2)
      have hu2_acc0 : u192 (u2.getReg .x12) (u2.getReg .x11) (u2.getReg .x10) = 0 := by
        rw [hu2_keep .x12 (by simp), hu2_keep .x11 (by simp), hu2_keep .x10 (by simp), hu1_12, hu1_11, hu1_10]; unfold u192; simp
      rw [hu2_acc0, Nat.cast_zero, zero_add] at hv_mod
      have hcy_pre : aluCycles se_34_4 + 1 + aluCycles se_39_9 ≤ 15 := by decide
      have hst_pre : se_34_4.length + 1 + se_39_9.length ≤ 15 := by decide
      refine ⟨v, _, _, ((c0.trans cBr).trans c1).trans cL, hv_pc, hv_mem.trans hu2_mem,
        fun r hr => (hv_keep r hr).trans ((hu2_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).trans (hu1_keep r hr)),
        hv_mod, by omega, by omega⟩
  obtain ⟨v, stD, cyD, cDot, hv_pc, hv_mem, hv_keep, hv_mod, hstD, hcyD⟩ := hdot
  -- Step 2 (`4441..4464`): negate 192-bit (`se_91_8`), add `2^61` (`se_99_7`), split `(x0, frac_c)` (`se_106_9`)!
  have cNeg := w6_cps_alu_slice (regions := regs) se_91_8 (by decide)
    (w6_code_slice_fp128Enum cfg 91 8 (by decide) se_91_8 se_91_8_eq) (by decide) v hv_pc
  obtain ⟨v1, hv1_def⟩ : ∃ v1 : State, v1 = (execAluList v se_91_8).setPC (pcAt 4449) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4449)) _ _ at cNeg; rw [← hv1_def] at cNeg
  have hv1_c : s192 (v1.getReg .x12) (v1.getReg .x11) (v1.getReg .x10) = c := by
    have hneg := u192_neg8_mod (v.getReg .x12) (v.getReg .x11) (v.getReg .x10)
    have h10 : v1.getReg .x10 = 0#64 - v.getReg .x10 := by
      rw [hv1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    have h11 : v1.getReg .x11 = (0#64 - v.getReg .x11) - (if BitVec.ult 0#64 (v.getReg .x10) then 1#64 else 0#64) := by
      rw [hv1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    have h12 : v1.getReg .x12 = (0#64 - v.getReg .x12) - (if BitVec.ult 0#64 (v.getReg .x11 ||| (if BitVec.ult 0#64 (v.getReg .x10) then 1#64 else 0#64)) then 1#64 else 0#64) := by
      rw [hv1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    have hmod : (u192 (v1.getReg .x12) (v1.getReg .x11) (v1.getReg .x10) : Int) ≡ c [ZMOD (2 ^ 192 : Int)] := by
      rw [h10, h11, h12]; exact hneg.trans (Int.ModEq.neg hv_mod)
    have h180_191 : (2 ^ 180 : Int) < 2 ^ 191 := pow_lt_pow_right₀ (by decide) (by decide)
    have hc_bd : -(2 ^ 180 : Int) < c ∧ c < 2 ^ 180 := by have := abs_lt.mp hacc_bd; dsimp only [c]; omega
    exact s192_eq_of_modEq hmod (by omega) (by omega)
  have cRnd1 := w6_cps_alu_slice (regions := regs) se_99_7 (by decide)
    (w6_code_slice_fp128Enum cfg 99 7 (by decide) se_99_7 se_99_7_eq) (by decide) v1 (by rw [hv1_def, pc_setPC])
  obtain ⟨v2, hv2_def⟩ : ∃ v2 : State, v2 = (execAluList v1 se_99_7).setPC (pcAt 4456) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4456)) _ _ at cRnd1; rw [← hv2_def] at cRnd1
  have cRnd2 := w6_cps_alu_slice (regions := regs) se_106_9 (by decide)
    (w6_code_slice_fp128Enum cfg 106 9 (by decide) se_106_9 se_106_9_eq) (by decide) v2 (by rw [hv2_def, pc_setPC])
  obtain ⟨v3, hv3_def⟩ : ∃ v3 : State, v3 = (execAluList v2 se_106_9).setPC (pcAt 4465) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4465)) _ _ at cRnd2; rw [← hv3_def] at cRnd2
  have hv3_mem : v3.mem = u.mem := by rw [hv3_def, mem_setPC, mem_execAluList, hv2_def, mem_setPC, mem_execAluList, hv1_def, mem_setPC, mem_execAluList]; exact hv_mem
  have hv3_keep : ∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → v3.getReg r = u.getReg r :=
    fun r hr => by
      rw [hv3_def, getReg_setPC, getReg_execAluList_not_mem _ se_106_9 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
        hv2_def, getReg_setPC, getReg_execAluList_not_mem _ se_99_7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
        hv1_def, getReg_setPC, getReg_execAluList_not_mem _ se_91_8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hv_keep r hr]
  have hv3_split : s128 (v3.getReg .x7) (v3.getReg .x6) = x0 ∧ v3.getReg .x8 = BitVec.ofInt 64 fc := by
    have hc_lt190 : |s192 (v1.getReg .x12) (v1.getReg .x11) (v1.getReg .x10)| < 2 ^ 188 := by
      rw [hv1_c]; have h180 : (2 ^ 180 : Int) < 2 ^ 188 := pow_lt_pow_right₀ (by decide) (by decide)
      dsimp only [c]; rw [abs_neg]; exact hacc_bd.trans h180
    have hp61 : (0#64 + signExtend12 (BitVec.ofNat 12 1)) <<< (BitVec.ofNat 6 61).toNat = (1#64 : Word) <<< 61 := by decide
    have hv2_13 : v2.getReg .x13 = (1#64 : Word) <<< 61 := by
      rw [hv2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hp61]
    have hv2_2 : v2.getReg .x2 = v1.getReg .x10 + ((1#64 : Word) <<< 61) := by
      rw [hv2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hp61]
    have hv2_3 : v2.getReg .x3 = v1.getReg .x11 + (if BitVec.ult (v1.getReg .x10 + ((1#64 : Word) <<< 61)) ((1#64 : Word) <<< 61) then 1#64 else 0#64) := by
      rw [hv2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hp61]
    have hv2_4 : v2.getReg .x4 = v1.getReg .x12 + (if BitVec.ult (v1.getReg .x11 + (if BitVec.ult (v1.getReg .x10 + ((1#64 : Word) <<< 61)) ((1#64 : Word) <<< 61) then 1#64 else 0#64)) (if BitVec.ult (v1.getReg .x10 + ((1#64 : Word) <<< 61)) ((1#64 : Word) <<< 61) then 1#64 else 0#64) then 1#64 else 0#64) := by
      rw [hv2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hp61]
    have hv2_3' : v2.getReg .x3 = v1.getReg .x11 + (if BitVec.ult (v2.getReg .x2) ((1#64 : Word) <<< 61) then 1#64 else 0#64) := by
      rw [hv2_2]; exact hv2_3
    have hv2_4' : v2.getReg .x4 = v1.getReg .x12 + (if BitVec.ult (v2.getReg .x3) (if BitVec.ult (v2.getReg .x2) ((1#64 : Word) <<< 61) then 1#64 else 0#64) then 1#64 else 0#64) := by
      rw [hv2_3', hv2_2]; exact hv2_4
    have hrnd := round_q62_split (v1.getReg .x12) (v1.getReg .x11) (v1.getReg .x10) (v2.getReg .x4) (v2.getReg .x3) (v2.getReg .x2) hc_lt190 hv2_2 hv2_3' hv2_4'
    rw [hv1_c] at hrnd
    have hv3_6 : v3.getReg .x6 = (v2.getReg .x3 <<< 2) ||| (v2.getReg .x2 >>> 62) := by
      rw [hv3_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte]; rfl
    have hv3_7 : v3.getReg .x7 = (v2.getReg .x4 <<< 2) ||| (v2.getReg .x3 >>> 62) := by
      rw [hv3_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte]; rfl
    have hv3_8 : v3.getReg .x8 = ((v2.getReg .x2 <<< 2) >>> 2) - ((1#64 : Word) <<< 61) := by
      rw [hv3_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hv2_13]; rfl
    obtain ⟨heq_c, hfc_lo, hfc_hi⟩ := hrnd
    rw [← hv3_7, ← hv3_6, ← hv3_8] at heq_c
    rw [← hv3_8] at hfc_lo hfc_hi
    have hx0_eq : s128 (v3.getReg .x7) (v3.getReg .x6) = x0 := by
      have hdm := Int.mul_ediv_add_emod (c + 2 ^ 61) (2 ^ 62)
      have hm0 := Int.emod_nonneg (c + 2 ^ 61) (by decide : (2 ^ 62 : Int) ≠ 0)
      have hml := Int.emod_lt_of_pos (c + 2 ^ 61) (by decide : (0 : Int) < 2 ^ 62)
      dsimp only [x0]; omega
    have hfc_eq : (v3.getReg .x8).toInt = fc := by dsimp only [fc]; rw [← hx0_eq]; omega
    refine ⟨hx0_eq, ?_⟩
    apply BitVec.eq_of_toInt_eq
    rw [hfc_eq, BitVec.toInt_ofInt]; exact (w6_bmod64_eq (by omega) (by omega)).symm
  -- Step 3 (`4465..4501`): store `center[kk]`, `step[kk]`, `dir[kk]`, `x[kk]`!
  obtain ⟨x0_lo, hx0_lo⟩ : ∃ w, w = v3.getReg .x6 := ⟨_, rfl⟩
  obtain ⟨x0_hi, hx0_hi⟩ : ∃ w, w = v3.getReg .x7 := ⟨_, rfl⟩
  have hx0_s128 : s128 x0_hi x0_lo = x0 := by rw [hx0_hi, hx0_lo]; exact hv3_split.1
  have hfc_w_eq : v3.getReg .x8 = BitVec.ofInt 64 fc := hv3_split.2
  have hfc_bds : -(2 ^ 61 : Int) ≤ fc ∧ fc < 2 ^ 61 := by
    have hdm := Int.mul_ediv_add_emod (c + 2 ^ 61) (2 ^ 62)
    have hm0 := Int.emod_nonneg (c + 2 ^ 61) (by decide : (2 ^ 62 : Int) ≠ 0)
    have hml := Int.emod_lt_of_pos (c + 2 ^ 61) (by decide : (0 : Int) < 2 ^ 62)
    dsimp only [fc, x0]; omega
  have hfc_toInt : (BitVec.ofInt 64 fc).toInt = fc := by
    rw [BitVec.toInt_ofInt]; exact w6_bmod64_eq (by omega) (by omega)
  -- `4465..4471`: `se_115_5` + `SD center[kk].0, x6` + `SD center[kk].1, x7`
  have cC0 := w6_cps_alu_slice (regions := regs) se_115_5 (by decide)
    (w6_code_slice_fp128Enum cfg 115 5 (by decide) se_115_5 se_115_5_eq) (by decide) v3 (by rw [hv3_def, pc_setPC])
  obtain ⟨w0, hw0_def⟩ : ∃ w0 : State, w0 = (execAluList v3 se_115_5).setPC (pcAt 4470) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4470)) _ _ at cC0; rw [← hw0_def] at cC0
  have hw0_x9 : w0.getReg .x9 = BitVec.ofNat 64 kk <<< 4 := by
    rw [hw0_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hv3_keep .x21 (by simp), hx21]; rfl
  have hw0_x14 : w0.getReg .x14 = w6CenterAddr heap kk 0 := by
    rw [hw0_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hv3_keep .x21 (by simp), hv3_keep .x28 (by simp), hx21, hx28, w6_center_off_const, w6Base_add_const]
    exact w6_center_addr_lo heap kk (by omega)
  have hw0_keep : ∀ r, r ≠ .x9 → r ≠ .x14 → w0.getReg r = v3.getReg r := fun r h9 h14 => by
    rw [hw0_def, getReg_setPC]; exact getReg_execAluList_not_mem v3 se_115_5 r (by simp [se_115_5, aluDestReg, h9, h14])
  have cC1 := w6_step_sd (regions := regs) (by decide) .x14 .x6 _ (w6_code_fp128Enum_at cfg 4470 120 rfl (by decide) _ rfl)
    w0 (by rw [hw0_def, pc_setPC]) (addr := w6CenterAddr heap kk 0) (val := x0_lo)
    (by rw [hw0_x14, signExtend12_ofNat_small (by decide), BitVec.add_zero])
    (hs.w6_rw hkp hp (off := W6_CENTER_OFF + (kk * 2 + 0) * 8) (by have := w6_extra_bytes_val; have : W6_CENTER_OFF = 608432 := rfl; omega) (by have : W6_CENTER_OFF = 608432 := rfl; omega))
    (by rw [hw0_keep .x6 (by decide) (by decide), ← hx0_lo])
  let w1 := (w0.setMem (w6CenterAddr heap kk 0) x0_lo).setPC (pcAt 4471)
  have cC2 := w6_step_sd (regions := regs) (by decide) .x14 .x7 _ (w6_code_fp128Enum_at cfg 4471 121 rfl (by decide) _ rfl)
    w1 rfl (addr := w6CenterAddr heap kk 1) (val := x0_hi)
    (by rw [getReg_setPC, getReg_setMem, hw0_x14, signExtend12_ofNat_small (by decide)]; unfold w6CenterAddr; rw [w6Addr_add_const]; congr 1; omega)
    (hs.w6_rw hkp hp (off := W6_CENTER_OFF + (kk * 2 + 1) * 8) (by have := w6_extra_bytes_val; have : W6_CENTER_OFF = 608432 := rfl; omega) (by have : W6_CENTER_OFF = 608432 := rfl; omega))
    (by rw [getReg_setPC, getReg_setMem, hw0_keep .x7 (by decide) (by decide), ← hx0_hi])
  let w2 := (w1.setMem (w6CenterAddr heap kk 1) x0_hi).setPC (pcAt 4472)
  -- `4472..4476`: `se_122_4` + `SD step[kk].0, x8` (`frac_c`)
  have cS0 := w6_cps_alu_slice (regions := regs) se_122_4 (by decide)
    (w6_code_slice_fp128Enum cfg 122 4 (by decide) se_122_4 se_122_4_eq) (by decide) w2 rfl
  obtain ⟨w3, hw3_def⟩ : ∃ w3 : State, w3 = (execAluList w2 se_122_4).setPC (pcAt 4476) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4476)) _ _ at cS0; rw [← hw3_def] at cS0
  have hw3_x15 : w3.getReg .x15 = w6StepAddr heap kk 0 := by
    rw [hw3_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
      w2, w1, getReg_setMem, hw0_x9, hw0_keep .x28 (by decide) (by decide), hv3_keep .x28 (by simp), hx28, w6_step_off_const, w6Base_add_const]
    exact w6_step_addr_lo heap kk (by omega)
  have hw3_keep : ∀ r, r ≠ .x15 → w3.getReg r = w0.getReg r := fun r h15 => by
    rw [hw3_def, getReg_setPC, getReg_execAluList_not_mem w2 se_122_4 r (by simp [se_122_4, aluDestReg, h15])]
    simp only [w2, w1, getReg_setPC, getReg_setMem]
  have cS1 := w6_step_sd (regions := regs) (by decide) .x15 .x8 _ (w6_code_fp128Enum_at cfg 4476 126 rfl (by decide) _ rfl)
    w3 (by rw [hw3_def, pc_setPC]) (addr := w6StepAddr heap kk 0) (val := BitVec.ofInt 64 fc)
    (by rw [hw3_x15, signExtend12_ofNat_small (by decide), BitVec.add_zero])
    (hs.w6_rw hkp hp (off := W6_STEP_OFF + (kk * 2 + 0) * 8) (by have := w6_extra_bytes_val; have : W6_STEP_OFF = 611504 := rfl; omega) (by have : W6_STEP_OFF = 611504 := rfl; omega))
    (by rw [hw3_keep .x8 (by decide), hw0_keep .x8 (by decide) (by decide), hfc_w_eq])
  let w4 := (w3.setMem (w6StepAddr heap kk 0) (BitVec.ofInt 64 fc)).setPC (pcAt 4477)
  -- `4477..4485`: compute `(x16 = init_delta, x17 = init_dir)`!
  have hinit_branch : ∃ (w5 : State) (stB cyB : Nat),
      Cps (w6Image cfg) regs w4 w5 stB cyB ∧
      w5.pc = pcAt 4485 ∧ w5.mem = w4.mem ∧
      w5.getReg .x16 = BitVec.ofInt 64 init_delta ∧
      w5.getReg .x17 = BitVec.ofInt 64 init_dir ∧
      (∀ r, r ≠ .x16 → r ≠ .x17 → w5.getReg r = w4.getReg r) ∧
      stB ≤ 8 ∧ cyB ≤ 8 := by
    have cI0 := w6_cps_alu_slice (regions := regs) se_127_2 (by decide)
      (w6_code_slice_fp128Enum cfg 127 2 (by decide) se_127_2 se_127_2_eq) (by decide) w4 rfl
    obtain ⟨b0, hb0_def⟩ : ∃ b0 : State, b0 = (execAluList w4 se_127_2).setPC (pcAt 4479) := ⟨_, rfl⟩
    change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4479)) _ _ at cI0; rw [← hb0_def] at cI0
    have hb0_mem : b0.mem = w4.mem := by rw [hb0_def, mem_setPC, mem_execAluList]
    have hb0_keep : ∀ r, r ≠ .x16 → r ≠ .x17 → b0.getReg r = w4.getReg r := fun r h16 h17 => by
      rw [hb0_def, getReg_setPC]; exact getReg_execAluList_not_mem w4 se_127_2 r (by simp [se_127_2, aluDestReg, h16, h17])
    have hb0_16 : b0.getReg .x16 = 0#64 := by
      rw [hb0_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hb0_17 : b0.getReg .x17 = 1#64 := by
      rw [hb0_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hb0_8 : b0.getReg .x8 = BitVec.ofInt 64 fc := by
      rw [hb0_keep .x8 (by decide) (by decide)]; simp only [w4, getReg_setPC, getReg_setMem]; rw [hw3_keep .x8 (by decide), hw0_keep .x8 (by decide) (by decide), hfc_w_eq]
    have hdir1 : ∃ (b1 : State) (st1 cy1 : Nat), Cps (w6Image cfg) regs b0 b1 st1 cy1 ∧ b1.pc = pcAt 4481 ∧ b1.mem = w4.mem ∧
        b1.getReg .x16 = 0#64 ∧ b1.getReg .x17 = BitVec.ofInt 64 (if 0 ≤ fc then 1 else -1) ∧
        (∀ r, r ≠ .x16 → r ≠ .x17 → b1.getReg r = w4.getReg r) ∧ st1 ≤ 2 ∧ cy1 ≤ 2 := by
      by_cases hfc0 : 0 ≤ fc
      · have cBr := w6_step_bge_ge (regions := regs) (target := 4481) (by decide) .x8 .x0 _
          (w6_code_fp128Enum_at cfg 4479 129 rfl (by decide) _ rfl) b0 (by rw [hb0_def, pc_setPC])
          (by rw [hb0_8, getReg_x0, BitVec.slt_eq_decide, hfc_toInt, BitVec.toInt_zero]; exact decide_eq_false (by omega)) (by decide)
        exact ⟨b0.setPC (pcAt 4481), 1, 1, cBr, rfl, by rw [mem_setPC]; exact hb0_mem,
          by rw [getReg_setPC]; exact hb0_16, by rw [getReg_setPC, if_pos hfc0]; exact hb0_17,
          fun r h16 h17 => by rw [getReg_setPC]; exact hb0_keep r h16 h17, by omega, by omega⟩
      · have cBr := w6_step_bge_lt (regions := regs) (by decide) .x8 .x0 _
          (w6_code_fp128Enum_at cfg 4479 129 rfl (by decide) _ rfl) b0 (by rw [hb0_def, pc_setPC])
          (by rw [hb0_8, getReg_x0, BitVec.slt_eq_decide, hfc_toInt, BitVec.toInt_zero]; exact decide_eq_true (by omega))
        have cSet := w6_step_addi (regions := regs) (by decide) .x17 .x0 _
          (w6_code_fp128Enum_at cfg 4480 130 rfl (by decide) _ rfl) (b0.setPC (pcAt 4480)) rfl
          (val := BitVec.ofInt 64 (-1)) (by rw [getReg_setPC, getReg_x0]; decide)
        exact ⟨((b0.setPC (pcAt 4480)).setReg .x17 (BitVec.ofInt 64 (-1))).setPC (pcAt 4481), 2, 2, cBr.trans cSet, rfl,
          by simp only [mem_setPC, mem_setReg_eq, hb0_mem],
          by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC]; exact hb0_16,
          by rw [getReg_setPC, getReg_setReg_self _ .x17 (by decide), if_neg hfc0],
          fun r h16 h17 => by rw [getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm h17), getReg_setPC]; exact hb0_keep r h16 h17,
          by omega, by omega⟩
    obtain ⟨b1, st1, cy1, cD1, hb1_pc, hb1_mem, hb1_16, hb1_17, hb1_keep, hst1, hcy1⟩ := hdir1
    have hb1_21 : b1.getReg .x21 = BitVec.ofNat 64 kk := by
      rw [hb1_keep .x21 (by decide) (by decide)]; simp only [w4, getReg_setPC, getReg_setMem]; rw [hw3_keep .x21 (by decide), hw0_keep .x21 (by decide) (by decide), hv3_keep .x21 (by simp), hx21]
    have hb1_23 : b1.getReg .x23 = BitVec.ofNat 64 last_nz := by
      rw [hb1_keep .x23 (by decide) (by decide)]; simp only [w4, getReg_setPC, getReg_setMem]; rw [hw3_keep .x23 (by decide), hw0_keep .x23 (by decide) (by decide), hv3_keep .x23 (by simp), hx23]
    have hb1_20 : b1.getReg .x20 = BitVec.ofNat 64 s_eff := by
      rw [hb1_keep .x20 (by decide) (by decide)]; simp only [w4, getReg_setPC, getReg_setMem]; rw [hw3_keep .x20 (by decide), hw0_keep .x20 (by decide) (by decide), hv3_keep .x20 (by simp), hx20]
    by_cases hk0 : kk = 0
    · have cB1 := w6_step_bne_eq (regions := regs) (by decide) .x21 .x0 _ (w6_code_fp128Enum_at cfg 4481 131 rfl (by decide) _ rfl)
        b1 hb1_pc (by rw [hb1_21, hk0, getReg_x0])
      by_cases hls : last_nz = s_eff
      · have cB2 := w6_step_bne_eq (regions := regs) (by decide) .x23 .x20 _ (w6_code_fp128Enum_at cfg 4482 132 rfl (by decide) _ rfl)
          (b1.setPC (pcAt 4482)) rfl (by simp only [getReg_setPC, hb1_23, hb1_20, hls])
        have cS := w6_cps_alu_slice (regions := regs) se_133_2 (by decide)
          (w6_code_slice_fp128Enum cfg 133 2 (by decide) se_133_2 se_133_2_eq) (by decide) ((b1.setPC (pcAt 4482)).setPC (pcAt 4483)) rfl
        obtain ⟨b2, hb2_def⟩ : ∃ b2 : State, b2 = (execAluList ((b1.setPC (pcAt 4482)).setPC (pcAt 4483)) se_133_2).setPC (pcAt 4485) := ⟨_, rfl⟩
        change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4485)) _ _ at cS; rw [← hb2_def] at cS
        have hst127 : se_127_2.length = 2 := rfl; have hcy127 : aluCycles se_127_2 = 2 := by decide
        have hst133 : se_133_2.length = 2 := rfl; have hcy133 : aluCycles se_133_2 = 2 := by decide
        refine ⟨b2, _, _, ((cI0.trans cD1).trans (cB1.trans cB2)).trans cS, by rw [hb2_def, pc_setPC],
          by rw [hb2_def, mem_setPC, mem_execAluList, mem_setPC, mem_setPC]; exact hb1_mem,
          by dsimp only [init_delta]; rw [if_pos ⟨hk0, hls⟩, hb2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide,
          by dsimp only [init_dir]; rw [if_pos ⟨hk0, hls⟩, hb2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide,
          fun r h16 h17 => by rw [hb2_def, getReg_setPC, getReg_execAluList_not_mem _ se_133_2 r (by simp [se_133_2, aluDestReg, h16, h17]), getReg_setPC, getReg_setPC]; exact hb1_keep r h16 h17,
          by omega, by omega⟩
      · have hne : BitVec.ofNat 64 last_nz ≠ BitVec.ofNat 64 s_eff := fun h => hls (by
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : last_nz < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s_eff < 2 ^ 64)] at this; exact this)
        have cB2 := w6_step_bne_ne (regions := regs) (target := 4485) (by decide) .x23 .x20 _ (w6_code_fp128Enum_at cfg 4482 132 rfl (by decide) _ rfl)
          (b1.setPC (pcAt 4482)) rfl (by simp only [getReg_setPC, hb1_23, hb1_20]; exact hne) (by decide)
        have hst127 : se_127_2.length = 2 := rfl; have hcy127 : aluCycles se_127_2 = 2 := by decide
        refine ⟨(b1.setPC (pcAt 4482)).setPC (pcAt 4485), _, _, (cI0.trans cD1).trans (cB1.trans cB2), rfl,
          by simp only [mem_setPC, hb1_mem],
          by dsimp only [init_delta]; rw [if_neg (fun h => hls h.2)]; simp only [getReg_setPC, hb1_16]; decide,
          by dsimp only [init_dir]; rw [if_neg (fun h => hls h.2)]; simp only [getReg_setPC, hb1_17],
          fun r h16 h17 => by simp only [getReg_setPC]; exact hb1_keep r h16 h17, by omega, by omega⟩
    · have hne : BitVec.ofNat 64 kk ≠ 0#64 := fun h => hk0 (by
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : kk < 2 ^ 64)] at this; exact this)
      have cB1 := w6_step_bne_ne (regions := regs) (target := 4485) (by decide) .x21 .x0 _ (w6_code_fp128Enum_at cfg 4481 131 rfl (by decide) _ rfl)
        b1 hb1_pc (by rw [hb1_21, getReg_x0]; exact hne) (by decide)
      have hst127 : se_127_2.length = 2 := rfl; have hcy127 : aluCycles se_127_2 = 2 := by decide
      refine ⟨b1.setPC (pcAt 4485), _, _, (cI0.trans cD1).trans cB1, rfl,
        by simp only [mem_setPC, hb1_mem],
        by dsimp only [init_delta]; rw [if_neg (fun h => hk0 h.1)]; simp only [getReg_setPC, hb1_16]; decide,
        by dsimp only [init_dir]; rw [if_neg (fun h => hk0 h.1)]; simp only [getReg_setPC, hb1_17],
        fun r h16 h17 => by simp only [getReg_setPC]; exact hb1_keep r h16 h17, by omega, by omega⟩
  obtain ⟨w5, stB, cyB, cBranch, hw5_pc, hw5_mem, hw5_16, hw5_17, hw5_keep, hstB, hcyB⟩ := hinit_branch
  -- `4485..4501`: store `step[kk].1 = init_delta`, `dir[kk] = init_dir`, compute & store `x[kk] = x0 + init_delta`!
  have cSt1 := w6_step_sd (regions := regs) (by decide) .x15 .x16 _ (w6_code_fp128Enum_at cfg 4485 135 rfl (by decide) _ rfl)
    w5 hw5_pc (addr := w6StepAddr heap kk 1) (val := BitVec.ofInt 64 init_delta)
    (by rw [hw5_keep .x15 (by decide) (by decide)]; simp only [w4, getReg_setPC, getReg_setMem, hw3_x15]; rw [signExtend12_ofNat_small (by decide)]; unfold w6StepAddr; rw [w6Addr_add_const]; congr 1; omega)
    (hs.w6_rw hkp hp (off := W6_STEP_OFF + (kk * 2 + 1) * 8) (by have := w6_extra_bytes_val; have : W6_STEP_OFF = 611504 := rfl; omega) (by have : W6_STEP_OFF = 611504 := rfl; omega))
    hw5_16
  let w6 := (w5.setMem (w6StepAddr heap kk 1) (BitVec.ofInt 64 init_delta)).setPC (pcAt 4486)
  have cDir0 := w6_cps_alu_slice (regions := regs) se_136_5 (by decide)
    (w6_code_slice_fp128Enum cfg 136 5 (by decide) se_136_5 se_136_5_eq) (by decide) w6 rfl
  obtain ⟨w7, hw7_def⟩ : ∃ w7 : State, w7 = (execAluList w6 se_136_5).setPC (pcAt 4491) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4491)) _ _ at cDir0; rw [← hw7_def] at cDir0
  have hw7_x15 : w7.getReg .x15 = w6DirAddr heap kk := by
    rw [hw7_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
      w6, getReg_setMem, hw5_keep .x21 (by decide) (by decide), hw5_keep .x28 (by decide) (by decide),
      w4, hw3_keep .x21 (by decide), hw3_keep .x28 (by decide), hw0_keep .x21 (by decide) (by decide), hw0_keep .x28 (by decide) (by decide),
      hv3_keep .x21 (by simp), hv3_keep .x28 (by simp), hx21, hx28, w6_dir_off_const, w6Base_add_const]
    exact w6_dir_addr_eq heap kk (by omega)
  have hw7_keep : ∀ r, r ≠ .x14 → r ≠ .x15 → w7.getReg r = w5.getReg r := fun r h14 h15 => by
    rw [hw7_def, getReg_setPC, getReg_execAluList_not_mem w6 se_136_5 r (by simp [se_136_5, aluDestReg, h14, h15]), getReg_setPC, getReg_setMem]
  have cDir1 := w6_step_sd (regions := regs) (by decide) .x15 .x17 _ (w6_code_fp128Enum_at cfg 4491 141 rfl (by decide) _ rfl)
    w7 (by rw [hw7_def, pc_setPC]) (addr := w6DirAddr heap kk) (val := BitVec.ofInt 64 init_dir)
    (by rw [hw7_x15, signExtend12_ofNat_small (by decide), BitVec.add_zero])
    (hs.w6_rw hkp hp (off := W6_DIR_OFF + kk * 8) (by have := w6_extra_bytes_val; have : W6_DIR_OFF = 614576 := rfl; omega) (by have : W6_DIR_OFF = 614576 := rfl; omega))
    (by rw [hw7_keep .x17 (by decide) (by decide), hw5_17])
  let w8 := (w7.setMem (w6DirAddr heap kk) (BitVec.ofInt 64 init_dir)).setPC (pcAt 4492)
  have cX0 := w6_cps_alu_slice (regions := regs) se_142_7 (by decide)
    (w6_code_slice_fp128Enum cfg 142 7 (by decide) se_142_7 se_142_7_eq) (by decide) w8 rfl
  obtain ⟨w9, hw9_def⟩ : ∃ w9 : State, w9 = (execAluList w8 se_142_7).setPC (pcAt 4499) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4499)) _ _ at cX0; rw [← hw9_def] at cX0
  have hw8_6 : w8.getReg .x6 = x0_lo := by
    simp only [w8, getReg_setPC, getReg_setMem]; rw [hw7_keep .x6 (by decide) (by decide), hw5_keep .x6 (by decide) (by decide)]
    simp only [w4, getReg_setPC, getReg_setMem]; rw [hw3_keep .x6 (by decide), hw0_keep .x6 (by decide) (by decide), ← hx0_lo]
  have hw8_7 : w8.getReg .x7 = x0_hi := by
    simp only [w8, getReg_setPC, getReg_setMem]; rw [hw7_keep .x7 (by decide) (by decide), hw5_keep .x7 (by decide) (by decide)]
    simp only [w4, getReg_setPC, getReg_setMem]; rw [hw3_keep .x7 (by decide), hw0_keep .x7 (by decide) (by decide), ← hx0_hi]
  have hw8_16 : w8.getReg .x16 = BitVec.ofInt 64 init_delta := by
    simp only [w8, getReg_setPC, getReg_setMem]; rw [hw7_keep .x16 (by decide) (by decide), hw5_16]
  have hw8_24 : w8.getReg .x24 = w6Addr heap W6_X_OFF := by
    simp only [w8, getReg_setPC, getReg_setMem]; rw [hw7_keep .x24 (by decide) (by decide), hw5_keep .x24 (by decide) (by decide)]
    simp only [w4, getReg_setPC, getReg_setMem]; rw [hw3_keep .x24 (by decide), hw0_keep .x24 (by decide) (by decide), hv3_keep .x24 (by simp), hx24]
  have hw8_9 : w8.getReg .x9 = BitVec.ofNat 64 kk <<< 4 := by
    simp only [w8, getReg_setPC, getReg_setMem]; rw [hw7_keep .x9 (by decide) (by decide), hw5_keep .x9 (by decide) (by decide)]
    simp only [w4, getReg_setPC, getReg_setMem]; rw [hw3_keep .x9 (by decide), hw0_x9]
  let xk_lo := x0_lo + BitVec.ofInt 64 init_delta
  let xk_hi := (x0_hi + BitVec.sshiftRight (BitVec.ofInt 64 init_delta) 63) + (if BitVec.ult xk_lo x0_lo then 1#64 else 0#64)
  have hw9_14 : w9.getReg .x14 = xk_lo := by
    rw [hw9_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hw8_6, hw8_16, xk_lo]
  have hw9_15 : w9.getReg .x15 = xk_hi := by
    rw [hw9_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hw8_6, hw8_7, hw8_16, xk_hi, xk_lo]; rfl
  have hw9_17 : w9.getReg .x17 = w6XAddr heap kk 0 := by
    rw [hw9_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hw8_24, hw8_9]
    exact w6_x_addr_lo heap kk (by omega)
  have hw9_keep : ∀ r, r ≠ .x14 → r ≠ .x15 → r ≠ .x17 → w9.getReg r = w8.getReg r := fun r h14 h15 h17 => by
    rw [hw9_def, getReg_setPC]; exact getReg_execAluList_not_mem w8 se_142_7 r (by simp [se_142_7, aluDestReg, h14, h15, h17])
  have cX1 := w6_step_sd (regions := regs) (by decide) .x17 .x14 _ (w6_code_fp128Enum_at cfg 4499 149 rfl (by decide) _ rfl)
    w9 (by rw [hw9_def, pc_setPC]) (addr := w6XAddr heap kk 0) (val := xk_lo)
    (by rw [hw9_17, signExtend12_ofNat_small (by decide), BitVec.add_zero])
    (hs.w6_rw hkp hp (off := W6_X_OFF + (kk * 2 + 0) * 8) (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega) (by have : W6_X_OFF = 602288 := rfl; omega)) hw9_14
  let w10 := (w9.setMem (w6XAddr heap kk 0) xk_lo).setPC (pcAt 4500)
  have cX2 := w6_step_sd (regions := regs) (by decide) .x17 .x15 _ (w6_code_fp128Enum_at cfg 4500 150 rfl (by decide) _ rfl)
    w10 rfl (addr := w6XAddr heap kk 1) (val := xk_hi)
    (by rw [getReg_setPC, getReg_setMem, hw9_17]; exact w6_x_addr_hi heap kk (by omega))
    (hs.w6_rw hkp hp (off := W6_X_OFF + (kk * 2 + 1) * 8) (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega) (by have : W6_X_OFF = 602288 := rfl; omega))
    (by rw [getReg_setPC, getReg_setMem, hw9_15])
  let tFin := (w10.setMem (w6XAddr heap kk 1) xk_hi).setPC (pcAt 4501)
  -- Verify `s128 xk_hi xk_lo = x0 + init_delta` (since `|x0| < 2^119`, `|x0 + init_delta| < 2^127`!)
  have hxk_val : s128 xk_hi xk_lo = x0 + init_delta := by
    have hx0_abs : |x0| < 2 ^ 120 := by
      have hdm := Int.mul_ediv_add_emod (c + 2 ^ 61) (2 ^ 62)
      have hm0 := Int.emod_nonneg (c + 2 ^ 61) (by decide : (2 ^ 62 : Int) ≠ 0)
      have hml := Int.emod_lt_of_pos (c + 2 ^ 61) (by decide : (0 : Int) < 2 ^ 62)
      have h180 : (2 ^ 180 : Int) + 2 ^ 61 < (2 ^ 62 : Int) * (2 ^ 120 : Int) := by decide
      have hc_bd := abs_lt.mp hacc_bd
      have hc1 : -(2 ^ 180 : Int) < c ∧ c < 2 ^ 180 := by dsimp only [c]; omega
      rw [abs_lt]; constructor
      · by_contra h; push Not at h
        have hm : (2 ^ 62 : Int) * x0 ≤ (2 ^ 62 : Int) * -(2 ^ 120 : Int) :=
          Int.mul_le_mul_of_nonneg_left h (by decide)
        dsimp only [x0] at hm; omega
      · by_contra h; push Not at h
        have hm : (2 ^ 62 : Int) * (2 ^ 120 : Int) ≤ (2 ^ 62 : Int) * x0 :=
          Int.mul_le_mul_of_nonneg_left h (by decide)
        dsimp only [x0] at hm; omega
    have h120_127 : (2 ^ 120 : Int) + 2 < 2 ^ 127 := by decide
    have hid_int : (BitVec.ofInt 64 init_delta).toInt = init_delta := by
      have : 0 ≤ init_delta ∧ init_delta ≤ 1 := by dsimp only [init_delta]; split_ifs <;> omega
      rw [BitVec.toInt_ofInt]; exact w6_bmod64_eq (by omega) (by omega)
    have hid_bd : 0 ≤ init_delta ∧ init_delta ≤ 1 := by dsimp only [init_delta]; split_ifs <;> omega
    have hadd := s128_add_s64_exact x0_hi x0_lo (BitVec.ofInt 64 init_delta)
      (by rw [hx0_s128, hid_int]; have := abs_lt.mp hx0_abs; omega)
      (by rw [hx0_s128, hid_int]; have := abs_lt.mp hx0_abs; omega)
    simpa only [xk_hi, xk_lo, hx0_s128, hid_int] using hadd
  -- Assemble `W6OnlyWrites` and exact reads of `center[kk]`, `step[kk]`, `dir[kk]`, `x[kk]`!
  let EnterW (off : Nat) : Prop :=
    (∃ w < 2, off = W6_CENTER_OFF + (kk * 2 + w) * 8) ∨
    (∃ w < 2, off = W6_STEP_OFF + (kk * 2 + w) * 8) ∨
    off = W6_DIR_OFF + kk * 8 ∨
    (∃ w < 2, off = W6_X_OFF + (kk * 2 + w) * 8)
  have hfw_tot : W6OnlyWrites heap u tFin EnterW := by
    have h0 : W6OnlyWrites heap u w0 EnterW := W6OnlyWrites.of_mem_eq (by rw [hw0_def, mem_setPC, mem_execAluList]; exact hv3_mem)
    have h1 : W6OnlyWrites heap w0 w2 EnterW := by
      have ha : W6OnlyWrites heap w0 w1 EnterW :=
        (W6OnlyWrites.setMem_w6 (s := w0) (off := W6_CENTER_OFF + (kk * 2 + 0) * 8) (v := x0_lo)
          (by have := w6_extra_bytes_val; have : W6_CENTER_OFF = 608432 := rfl; omega)
          (by have : W6_CENTER_OFF = 608432 := rfl; omega) (Or.inl ⟨0, by decide, rfl⟩)).trans
        (W6OnlyWrites.of_mem_eq (by simp only [w1, mem_setPC]; rfl))
      have hb : W6OnlyWrites heap w1 w2 EnterW :=
        (W6OnlyWrites.setMem_w6 (s := w1) (off := W6_CENTER_OFF + (kk * 2 + 1) * 8) (v := x0_hi)
          (by have := w6_extra_bytes_val; have : W6_CENTER_OFF = 608432 := rfl; omega)
          (by have : W6_CENTER_OFF = 608432 := rfl; omega) (Or.inl ⟨1, by decide, rfl⟩)).trans
        (W6OnlyWrites.of_mem_eq (by simp only [w2, mem_setPC]; rfl))
      exact ha.trans hb
    have h2 : W6OnlyWrites heap w2 w5 EnterW := by
      have ha : W6OnlyWrites heap w2 w3 EnterW := W6OnlyWrites.of_mem_eq (by rw [hw3_def, mem_setPC, mem_execAluList])
      have hb : W6OnlyWrites heap w3 w4 EnterW :=
        (W6OnlyWrites.setMem_w6 (s := w3) (off := W6_STEP_OFF + (kk * 2 + 0) * 8) (v := BitVec.ofInt 64 fc)
          (by have := w6_extra_bytes_val; have : W6_STEP_OFF = 611504 := rfl; omega)
          (by have : W6_STEP_OFF = 611504 := rfl; omega) (Or.inr (Or.inl ⟨0, by decide, rfl⟩))).trans
        (W6OnlyWrites.of_mem_eq (by simp only [w4, mem_setPC]; rfl))
      have hc : W6OnlyWrites heap w4 w5 EnterW := W6OnlyWrites.of_mem_eq hw5_mem
      exact (ha.trans hb).trans hc
    have h3 : W6OnlyWrites heap w5 w8 EnterW := by
      have ha : W6OnlyWrites heap w5 w6 EnterW :=
        (W6OnlyWrites.setMem_w6 (s := w5) (off := W6_STEP_OFF + (kk * 2 + 1) * 8) (v := BitVec.ofInt 64 init_delta)
          (by have := w6_extra_bytes_val; have : W6_STEP_OFF = 611504 := rfl; omega)
          (by have : W6_STEP_OFF = 611504 := rfl; omega) (Or.inr (Or.inl ⟨1, by decide, rfl⟩))).trans
        (W6OnlyWrites.of_mem_eq (by simp only [w6, mem_setPC]; rfl))
      have hb : W6OnlyWrites heap w6 w7 EnterW := W6OnlyWrites.of_mem_eq (by rw [hw7_def, mem_setPC, mem_execAluList])
      have hc : W6OnlyWrites heap w7 w8 EnterW :=
        (W6OnlyWrites.setMem_w6 (s := w7) (off := W6_DIR_OFF + kk * 8) (v := BitVec.ofInt 64 init_dir)
          (by have := w6_extra_bytes_val; have : W6_DIR_OFF = 614576 := rfl; omega)
          (by have : W6_DIR_OFF = 614576 := rfl; omega) (Or.inr (Or.inr (Or.inl rfl)))).trans
        (W6OnlyWrites.of_mem_eq (by simp only [w8, mem_setPC]; rfl))
      exact (ha.trans hb).trans hc
    have h4 : W6OnlyWrites heap w8 tFin EnterW := by
      have ha : W6OnlyWrites heap w8 w9 EnterW := W6OnlyWrites.of_mem_eq (by rw [hw9_def, mem_setPC, mem_execAluList])
      have hb : W6OnlyWrites heap w9 w10 EnterW :=
        (W6OnlyWrites.setMem_w6 (s := w9) (off := W6_X_OFF + (kk * 2 + 0) * 8) (v := xk_lo)
          (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega)
          (by have : W6_X_OFF = 602288 := rfl; omega) (Or.inr (Or.inr (Or.inr ⟨0, by decide, rfl⟩)))).trans
        (W6OnlyWrites.of_mem_eq (by simp only [w10, mem_setPC]; rfl))
      have hc : W6OnlyWrites heap w10 tFin EnterW :=
        (W6OnlyWrites.setMem_w6 (s := w10) (off := W6_X_OFF + (kk * 2 + 1) * 8) (v := xk_hi)
          (by have := w6_extra_bytes_val; have : W6_X_OFF = 602288 := rfl; omega)
          (by have : W6_X_OFF = 602288 := rfl; omega) (Or.inr (Or.inr (Or.inr ⟨1, by decide, rfl⟩)))).trans
        (W6OnlyWrites.of_mem_eq (by simp only [tFin, mem_setPC]; rfl))
      exact (ha.trans hb).trans hc
    exact (((h0.trans h1).trans h2).trans h3).trans h4
  have hst_c : se_91_8.length + se_99_7.length + se_106_9.length + se_115_5.length + 2 + se_122_4.length + 1 + 8 + 1 + se_136_5.length + 1 + se_142_7.length + 2 ≤ 60 := by decide
  have hcy_c : aluCycles se_91_8 + aluCycles se_99_7 + aluCycles se_106_9 + aluCycles se_115_5 + 2 + aluCycles se_122_4 + 1 + 8 + 1 + aluCycles se_136_5 + 1 + aluCycles se_142_7 + 2 ≤ 60 := by decide
  have cTot := (((((((((((((cDot.trans cNeg).trans cRnd1).trans cRnd2).trans cC0).trans cC1).trans cC2).trans cS0).trans cS1).trans cBranch).trans cSt1).trans cDir0).trans cDir1).trans cX0).trans (cX1.trans cX2)
  -- Helper: memory-write disjointness between `X`, `DIR`, `STEP`, `CENTER` regions!
  have hmem_w8 : ∀ a, a ≠ w6XAddr heap kk 0 → a ≠ w6XAddr heap kk 1 → tFin.getMem a = w8.getMem a := fun a h0 h1 => by
    simp only [tFin, w10, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ h1, getMem_setPC, getMem_setMem_ne _ _ _ _ h0]
    exact enum_getMem_of_mem_eq (by rw [hw9_def, mem_setPC, mem_execAluList]) a
  have hmem_w6 : ∀ a, a ≠ w6DirAddr heap kk → w8.getMem a = w6.getMem a := fun a hd => by
    simp only [w8, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ hd]
    exact enum_getMem_of_mem_eq (by rw [hw7_def, mem_setPC, mem_execAluList]) a
  have hmem_w4 : ∀ a, a ≠ w6StepAddr heap kk 1 → w6.getMem a = w4.getMem a := fun a hs1 => by
    simp only [w6, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ hs1]
    exact enum_getMem_of_mem_eq hw5_mem a
  have hmem_w2 : ∀ a, a ≠ w6StepAddr heap kk 0 → w4.getMem a = w2.getMem a := fun a hs0 => by
    simp only [w4, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ hs0]
    exact enum_getMem_of_mem_eq (by rw [hw3_def, mem_setPC, mem_execAluList]) a
  have hhev := w6_extra_bytes_val
  have hC_off : W6_CENTER_OFF = 608432 := rfl
  have hS_off : W6_STEP_OFF = 611504 := rfl
  have hD_off : W6_DIR_OFF = 614576 := rfl
  have hX_off : W6_X_OFF = 602288 := rfl
  have hne_c_x : ∀ w1 w2, w1 < 2 → w2 < 2 → w6CenterAddr heap kk w1 ≠ w6XAddr heap kk w2 := fun w1 w2 h1 h2 =>
    w6Addr_ne_of_off_ne (o1 := W6_CENTER_OFF + (kk * 2 + w1) * 8) (o2 := W6_X_OFF + (kk * 2 + w2) * 8) (by omega) (by omega) (by omega) hsp
  have hne_c_d : ∀ w1, w1 < 2 → w6CenterAddr heap kk w1 ≠ w6DirAddr heap kk := fun w1 h1 =>
    w6Addr_ne_of_off_ne (o1 := W6_CENTER_OFF + (kk * 2 + w1) * 8) (o2 := W6_DIR_OFF + kk * 8) (by omega) (by omega) (by omega) hsp
  have hne_c_s : ∀ w1 w2, w1 < 2 → w2 < 2 → w6CenterAddr heap kk w1 ≠ w6StepAddr heap kk w2 := fun w1 w2 h1 h2 =>
    w6Addr_ne_of_off_ne (o1 := W6_CENTER_OFF + (kk * 2 + w1) * 8) (o2 := W6_STEP_OFF + (kk * 2 + w2) * 8) (by omega) (by omega) (by omega) hsp
  have hne_c01 : w6CenterAddr heap kk 0 ≠ w6CenterAddr heap kk 1 :=
    w6Addr_ne_of_off_ne (o1 := W6_CENTER_OFF + (kk * 2 + 0) * 8) (o2 := W6_CENTER_OFF + (kk * 2 + 1) * 8) (by omega) (by omega) (by omega) hsp
  have hne_s_x : ∀ w1 w2, w1 < 2 → w2 < 2 → w6StepAddr heap kk w1 ≠ w6XAddr heap kk w2 := fun w1 w2 h1 h2 =>
    w6Addr_ne_of_off_ne (o1 := W6_STEP_OFF + (kk * 2 + w1) * 8) (o2 := W6_X_OFF + (kk * 2 + w2) * 8) (by omega) (by omega) (by omega) hsp
  have hne_s_d : ∀ w1, w1 < 2 → w6StepAddr heap kk w1 ≠ w6DirAddr heap kk := fun w1 h1 =>
    w6Addr_ne_of_off_ne (o1 := W6_STEP_OFF + (kk * 2 + w1) * 8) (o2 := W6_DIR_OFF + kk * 8) (by omega) (by omega) (by omega) hsp
  have hne_s01 : w6StepAddr heap kk 0 ≠ w6StepAddr heap kk 1 :=
    w6Addr_ne_of_off_ne (o1 := W6_STEP_OFF + (kk * 2 + 0) * 8) (o2 := W6_STEP_OFF + (kk * 2 + 1) * 8) (by omega) (by omega) (by omega) hsp
  have hne_d_x : ∀ w2, w2 < 2 → w6DirAddr heap kk ≠ w6XAddr heap kk w2 := fun w2 h2 =>
    w6Addr_ne_of_off_ne (o1 := W6_DIR_OFF + kk * 8) (o2 := W6_X_OFF + (kk * 2 + w2) * 8) (by omega) (by omega) (by omega) hsp
  have hne_x01 : w6XAddr heap kk 0 ≠ w6XAddr heap kk 1 :=
    w6Addr_ne_of_off_ne (o1 := W6_X_OFF + (kk * 2 + 0) * 8) (o2 := W6_X_OFF + (kk * 2 + 1) * 8) (by omega) (by omega) (by omega) hsp
  refine ⟨tFin, _, _, cTot, rfl, ?_, ?_, ?_, hfw_tot, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · intro r hr
    simp only [tFin, w10, getReg_setPC, getReg_setMem]
    rw [hw9_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    simp only [w8, getReg_setPC, getReg_setMem]
    rw [hw7_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
      hw5_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    simp only [w4, getReg_setPC, getReg_setMem]
    rw [hw3_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
      hw0_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
      hv3_keep r hr]
  · simp only [tFin, w10, getReg_setPC, getReg_setMem]
    rw [hw9_keep .x8 (by decide) (by decide) (by decide)]; simp only [w8, getReg_setPC, getReg_setMem]
    rw [hw7_keep .x8 (by decide) (by decide), hw5_keep .x8 (by decide) (by decide)]; simp only [w4, getReg_setPC, getReg_setMem]
    rw [hw3_keep .x8 (by decide), hw0_keep .x8 (by decide) (by decide), hfc_w_eq]
  · simp only [tFin, w10, getReg_setPC, getReg_setMem]
    rw [hw9_keep .x16 (by decide) (by decide) (by decide)]; exact hw8_16
  · have hc0 : tFin.getMem (w6CenterAddr heap kk 0) = x0_lo := by
      rw [hmem_w8 _ (hne_c_x 0 0 (by decide) (by decide)) (hne_c_x 0 1 (by decide) (by decide)),
        hmem_w6 _ (hne_c_d 0 (by decide)),
        hmem_w4 _ (hne_c_s 0 1 (by decide) (by decide)),
        hmem_w2 _ (hne_c_s 0 0 (by decide) (by decide))]
      simp only [w2, w1, getMem_setPC]
      rw [getMem_setMem_ne _ _ _ _ hne_c01, getMem_setPC]
      exact MachineState.getMem_setMem_eq
    have hc1 : tFin.getMem (w6CenterAddr heap kk 1) = x0_hi := by
      rw [hmem_w8 _ (hne_c_x 1 0 (by decide) (by decide)) (hne_c_x 1 1 (by decide) (by decide)),
        hmem_w6 _ (hne_c_d 1 (by decide)),
        hmem_w4 _ (hne_c_s 1 1 (by decide) (by decide)),
        hmem_w2 _ (hne_c_s 1 0 (by decide) (by decide))]
      simp only [w2, getMem_setPC]; exact MachineState.getMem_setMem_eq
    rw [hc0, hc1]; exact hx0_s128
  · rw [hmem_w8 _ (hne_s_x 0 0 (by decide) (by decide)) (hne_s_x 0 1 (by decide) (by decide)),
      hmem_w6 _ (hne_s_d 0 (by decide)),
      hmem_w4 _ hne_s01]
    simp only [w4, getMem_setPC]; exact MachineState.getMem_setMem_eq
  · rw [hmem_w8 _ (hne_s_x 1 0 (by decide) (by decide)) (hne_s_x 1 1 (by decide) (by decide)),
      hmem_w6 _ (hne_s_d 1 (by decide))]
    simp only [w6, getMem_setPC]; exact MachineState.getMem_setMem_eq
  · rw [hmem_w8 _ (hne_d_x 0 (by decide)) (hne_d_x 1 (by decide))]
    simp only [w8, getMem_setPC]; exact MachineState.getMem_setMem_eq
  · unfold readX128
    have h0 : tFin.getMem (w6XAddr heap kk 0) = xk_lo := by
      simp only [tFin, w10, getMem_setPC]
      rw [getMem_setMem_ne _ _ _ _ hne_x01, getMem_setPC]
      exact MachineState.getMem_setMem_eq
    have h1 : tFin.getMem (w6XAddr heap kk 1) = xk_hi := by
      simp only [tFin, getMem_setPC]; exact MachineState.getMem_setMem_eq
    rw [h0, h1]; exact hxk_val

end HermiteSVP.W6.ExecEnum
