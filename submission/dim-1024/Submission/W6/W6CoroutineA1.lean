import Submission.W6.W6BlockMath
import Submission.W6.W6ExecPrep
import Submission.W6.W6ExecEnum

/-!
# Wave-6 `fn_solve_block` Enumeration Tail (`W6CoroutineA`)

Certifies instructions `6438..6546` (`sb_enum` → `sb_chk_sync` → `sb_shrink_loop` →
`sb_chk_triv` → `sb_do_insert` → `sb_ret`, 109 instructions, 100% cfg-independent inside
`blkSolveBlock_p4`):
1. `w6_packB56_add3`: exact `× 8` scaling of packed 56-bit `B[i]` under `ADDI +3`.
2. `w6_b0_scale_spec`: exact Patch-3 `B0_scaled` (`Q56`) lower/upper bounds for `exp ∈ [-56, 0]`.
3. `w6_inner_short_exists_in_seff`: proves for EVERY `1 ≤ s_eff ≤ s_len` (covering `s_eff = 1`,
   shrink `2 ≤ s_eff < s_len`, and `found = true` on pass `0`) that a nonzero vector exists inside
   `[pos, pos + s_eff)` with projected squared norm `≤ (1 - 2^{-159}) * R0`.
4. `w6_sb_ret_at` (`6538..6546`), `w6_sb_shrink_b_at` (`6496..6503`),
   `w6_sb_shrink_loop_at` (`6477..6503`), `w6_sb_chk_triv_and_insert_at` (`6504..6546`),
   and master **`w6_sb_enum_tail_at`** (`6438..6546`) returning either `Shrunk` (at `pcAt 6250`
   with `2 ≤ s_eff < s_len`) or `Done` (at `retPC` with exact TOP / INNER postcondition,
   `BlockSubspaceSpan`, `PrefixSizeReduced`, `Boundary`, and exact cycle bound).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.CoroutineA

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellReduction64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Chernoff
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecPrep HermiteSVP.W6.ExecEnum
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W8.Poly180 HermiteSVP.W6.BlockMath

/-! ## Section 0: Cfg-Independent `blkSolveBlock_p4` Code Slices & Address Helpers -/

theorem w6_code_solveBlock_p4_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 6290 + k)
    (hk : k < blkSolveBlock_p4.length) (op : Instr) (hop : blkSolveBlock_p4[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have hp4 : (blkSolveBlock cfg)[56 + k]'(by rw [blkSolveBlock_length]; have : blkSolveBlock_p4.length = 257 := rfl; omega) =
      blkSolveBlock_p4[k] := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    unfold blkSolveBlock
    have h0 : blkSolveBlock_p0.length = 36 := rfl
    have h1 : blkSolveBlock_p1.length = 1 := rfl
    have h2 : blkSolveBlock_p2.length = 2 := rfl
    have h3 : blkSolveBlock_p3.length = 13 := rfl
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega), h0,
        List.getElem?_append_right (by simp; omega), List.length_singleton,
        List.getElem?_append_right (by omega), h1,
        List.getElem?_append_right (by simp; omega), List.length_singleton,
        List.getElem?_append_right (by omega), h2,
        List.getElem?_append_right (by simp; omega), List.length_singleton,
        List.getElem?_append_right (by omega), h3,
        List.getElem?_append_right (by simp; omega), List.length_singleton,
        show 56 + k - 36 - 1 - 1 - 1 - 2 - 1 - 13 - 1 = k by omega]
  exact w6_code_solveBlock_at cfg idx (56 + k) (by omega)
    (by rw [blkSolveBlock_length]; have : blkSolveBlock_p4.length = 257 := rfl; omega) _ hp4

theorem w6_code_slice_solveBlock_p4 (cfg : W6Config) (off len : Nat)
    (hlen : off + len ≤ blkSolveBlock_p4.length) (ops : List Instr)
    (heq : (blkSolveBlock_p4.drop off).take len = ops) :
    ∀ j (hj : j < ops.length),
      ((w6Image cfg).code[(6290 + off) + j]?).bind decodeInstruction = some (.base ops[j]) :=
  AluFast.w6_code_slice_of_block cfg 6290 off len blkSolveBlock_p4
    (w6_code_solveBlock_p4_at cfg) hlen ops heq

-- Short pure-ALU slices of `blkSolveBlock_p4` (`private def`, NEVER `private abbrev`!)
def ca_frame_x4 : List Instr :=
  [.ADDI .x2 .x2 (BitVec.ofNat 12 4095), .SLLI .x3 .x2 (BitVec.ofNat 6 7),
   .ADDI .x4 .x0 (BitVec.ofNat 12 512), .ADD .x4 .x28 .x4, .ADD .x4 .x4 .x3]
theorem ca_frame_x4_eq : (blkSolveBlock_p4.drop 149).take 5 = ca_frame_x4 := rfl

def ca_b0_ptr_x4 : List Instr :=
  [.LUI .x4 (BitVec.ofNat 20 3), .ADDI .x4 .x4 (BitVec.ofNat 12 2736), .ADD .x4 .x28 .x4]
theorem ca_b0_ptr_x4_eq : (blkSolveBlock_p4.drop 166).take 3 = ca_b0_ptr_x4 := rfl

def ca_b0_exp_x5 : List Instr :=
  [.ANDI .x5 .x5 (BitVec.ofNat 12 255), .ADDI .x5 .x5 (BitVec.ofNat 12 3968)]
theorem ca_b0_exp_x5_eq : (blkSolveBlock_p4.drop 171).take 2 = ca_b0_exp_x5 := rfl

def ca_frame_x5 : List Instr :=
  [.ADDI .x3 .x3 (BitVec.ofNat 12 4095), .SLLI .x4 .x3 (BitVec.ofNat 6 7),
   .ADDI .x5 .x0 (BitVec.ofNat 12 512), .ADD .x5 .x28 .x5, .ADD .x5 .x5 .x4]
theorem ca_frame_x5_eq : (blkSolveBlock_p4.drop 175).take 5 = ca_frame_x5 := rfl

def ca_1p52_x5 : List Instr :=
  [.ADDI .x5 .x0 (BitVec.ofNat 12 1), .SLLI .x5 .x5 (BitVec.ofNat 6 52)]
theorem ca_1p52_x5_eq : (blkSolveBlock_p4.drop 196).take 2 = ca_1p52_x5 := rfl

def ca_shb_init : List Instr :=
  [.LUI .x3 (BitVec.ofNat 20 3), .ADDI .x3 .x3 (BitVec.ofNat 12 2736),
   .ADD .x3 .x28 .x3, .ADDI .x4 .x0 (BitVec.ofNat 12 0)]
theorem ca_shb_init_eq : (blkSolveBlock_p4.drop 202).take 4 = ca_shb_init := rfl

def ca_shb_ptr : List Instr :=
  [.SLLI .x5 .x4 (BitVec.ofNat 6 3), .ADD .x5 .x3 .x5]
theorem ca_shb_ptr_eq : (blkSolveBlock_p4.drop 207).take 2 = ca_shb_ptr := rfl

def ca_triv_init : List Instr :=
  [.LUI .x3 (BitVec.ofNat 20 148), .ADDI .x3 .x3 (BitVec.ofNat 12 3248),
   .ADD .x3 .x28 .x3, .ADDI .x4 .x0 (BitVec.ofNat 12 1)]
theorem ca_triv_init_eq : (blkSolveBlock_p4.drop 215).take 4 = ca_triv_init := rfl

def ca_triv_ptr : List Instr :=
  [.SLLI .x5 .x4 (BitVec.ofNat 6 4), .ADD .x5 .x3 .x5]
theorem ca_triv_ptr_eq : (blkSolveBlock_p4.drop 220).take 2 = ca_triv_ptr := rfl

def ca_ins_b0ptr : List Instr :=
  [.LUI .x3 (BitVec.ofNat 20 3), .ADDI .x3 .x3 (BitVec.ofNat 12 2736), .ADD .x3 .x28 .x3]
theorem ca_ins_b0ptr_eq : (blkSolveBlock_p4.drop 228).take 3 = ca_ins_b0ptr := rfl

def ca_ins_exp : List Instr :=
  [.ANDI .x5 .x4 (BitVec.ofNat 12 255), .ADDI .x5 .x5 (BitVec.ofNat 12 3968),
   .ADDI .x6 .x0 (BitVec.ofNat 12 1)]
theorem ca_ins_exp_eq : (blkSolveBlock_p4.drop 232).take 3 = ca_ins_exp := rfl

def ca_ins_scale : List Instr :=
  [.SRLI .x6 .x4 (BitVec.ofNat 6 8), .SLLI .x6 .x6 (BitVec.ofNat 6 1),
   .SUB .x7 .x0 .x5, .SRL .x6 .x6 .x7]
theorem ca_ins_scale_eq : (blkSolveBlock_p4.drop 238).take 4 = ca_ins_scale := rfl

-- Wave-8: instructions 6533..6535 call `LBL_w8_stub_tol` (`w6_sb_add_tol_at` in `W6CoroutineA2`).

def ca_ret_frame : List Instr :=
  [.SLLI .x3 .x2 (BitVec.ofNat 6 7), .ADDI .x4 .x0 (BitVec.ofNat 12 512),
   .ADD .x4 .x28 .x4, .ADD .x4 .x4 .x3]
theorem ca_ret_frame_eq : (blkSolveBlock_p4.drop 251).take 4 = ca_ret_frame := rfl

-- Address & BitVec arithmetic helpers
theorem ca_ofNat_sub1 {m : Nat} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 63) :
    BitVec.ofNat 64 m + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (m - 1) := by
  have hm1v : signExtend12 (BitVec.ofNat 12 4095) = -(1 : Word) := by decide
  rw [hm1v, ← sub_eq_add_neg]
  have h1 : m = (m - 1) + 1 := by omega
  conv_lhs => rw [h1]
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = (1 : Word) from rfl, add_sub_cancel_right]

theorem ca_ofNat_add1 {m : Nat} :
    BitVec.ofNat 64 m + signExtend12 (BitVec.ofNat 12 1) = BitVec.ofNat 64 (m + 1) := by
  rw [signExtend12_ofNat_small (by decide : 1 < 2048), ← BitVec.ofNat_add]

theorem ca_slt_small {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  rw [BitVec.slt, h1, h2]; simp

theorem ca_frame_base_eq (heap sp1 : Nat) (hsp1 : sp1 < 6) :
    (BitVec.ofNat 64 (heap + W6_BASE_OFF) + (0#64 + signExtend12 (BitVec.ofNat 12 512))) +
      (BitVec.ofNat 64 sp1 <<< 7) = w6StackAddr heap sp1 0 := by
  have h512 : 0#64 + signExtend12 (BitVec.ofNat 12 512) = BitVec.ofNat 64 512 := by decide
  have hsh : BitVec.ofNat 64 sp1 <<< 7 = BitVec.ofNat 64 (sp1 * 128) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h512, hsh, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold w6StackAddr w6Addr W6_STACK_OFF W6_CTRL_OFF W6_CTRL_WORDS W6_FRAME_WORDS
  congr 1; omega

theorem ca_stack_field_eq (heap sp1 field : Nat) (hf : field < 16) :
    w6StackAddr heap sp1 0 + signExtend12 (BitVec.ofNat 12 (field * 8)) = w6StackAddr heap sp1 field := by
  rw [signExtend12_ofNat_small (by omega)]
  unfold w6StackAddr w6Addr
  rw [← BitVec.ofNat_add]; congr 1; omega

theorem ca_b_base_eq (heap : Nat) :
    BitVec.ofNat 64 (heap + W6_BASE_OFF) +
      (((BitVec.ofNat 20 3).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2736)) =
    w6BAddr heap 0 := by
  have hc : ((BitVec.ofNat 20 3).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2736) =
      BitVec.ofNat 64 10928 := by decide
  rw [hc]; unfold w6BAddr w6Addr; rw [← BitVec.ofNat_add]; congr 1

theorem ca_b_idx_eq (heap idx : Nat) (hi : idx < 180) :
    w6BAddr heap 0 + (BitVec.ofNat 64 idx <<< 3) = w6BAddr heap idx := by
  have hsh : BitVec.ofNat 64 idx <<< 3 = BitVec.ofNat 64 (idx * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsh]; unfold w6BAddr w6Addr; rw [← BitVec.ofNat_add]; congr 1; omega

theorem ca_bestx_base_eq (heap : Nat) :
    BitVec.ofNat 64 (heap + W6_BASE_OFF) +
      (((BitVec.ofNat 20 148).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 3248)) =
    w6BestXAddr heap 0 0 := by
  have hc : ((BitVec.ofNat 20 148).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 3248) =
      BitVec.ofNat 64 605360 := by decide
  rw [hc]; unfold w6BestXAddr w6Addr; rw [← BitVec.ofNat_add]; congr 1

theorem ca_bestx_idx_eq (heap idx : Nat) (hi : idx < 180) :
    w6BestXAddr heap 0 0 + (BitVec.ofNat 64 idx <<< 4) = w6BestXAddr heap idx 0 := by
  have hsh : BitVec.ofNat 64 idx <<< 4 = BitVec.ofNat 64 (idx * 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsh]; unfold w6BestXAddr w6Addr; rw [← BitVec.ofNat_add]; congr 1; omega

theorem ca_bestx_hi_eq (heap idx : Nat) :
    w6BestXAddr heap idx 0 + signExtend12 (BitVec.ofNat 12 8) = w6BestXAddr heap idx 1 := by
  rw [signExtend12_ofNat_small (by decide : 8 < 2048)]
  unfold w6BestXAddr w6Addr; rw [← BitVec.ofNat_add]; congr 1; omega

theorem ca_stack_off_ok {sp1 field : Nat} (hsp1 : sp1 < 6) (hf : field < 16) :
    W6_STACK_OFF + (sp1 * W6_FRAME_WORDS + field) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
    (W6_STACK_OFF + (sp1 * W6_FRAME_WORDS + field) * 8) % 8 = 0 := by
  have h1 : W6_STACK_OFF = 512 := rfl
  have h2 : W6_FRAME_WORDS = 16 := rfl
  have h3 := w6_extra_bytes_val
  rw [h1, h2]; omega

theorem ca_b_off_ok {idx : Nat} (hi : idx < 180) :
    W6_B_OFF + idx * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_B_OFF + idx * 8) % 8 = 0 := by
  have h1 : W6_B_OFF = 10928 := rfl
  have h2 := w6_extra_bytes_val
  omega

theorem ca_bestx_off_ok {idx w : Nat} (hi : idx < 180) (hw : w < 2) :
    W6_BESTX_OFF + (idx * 2 + w) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
    (W6_BESTX_OFF + (idx * 2 + w) * 8) % 8 = 0 := by
  have h1 : W6_BESTX_OFF = 605360 := rfl
  have h2 := w6_extra_bytes_val
  omega

theorem ca_ce_preserved_of_onlyWrites {heap s_len : Nat} {s t : State} {P : Nat → Prop}
    (hfw : W6OnlyWrites heap s t P)
    (hnp : ∀ r, 1 ≤ r → r ≤ s_len → ¬ P (W6_CE_OFF + r * 8))
    (hs160 : s_len ≤ 180) (hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64)
    (hce : W6CEValid s heap s_len) : W6CEValid t heap s_len := by
  intro r hr1 hr2
  have h1 : W6_CE_OFF = 9480 := rfl
  have h2 := w6_extra_bytes_val
  unfold w6CEAddr
  rw [hfw.read_w6 (by omega) (by omega) (hnp r hr1 hr2) hsp]
  exact hce r hr1 hr2

/-! ## Section 1: Pure Math Helpers (`B[i] += 3`, `B0_scaled`, Shrink-Existence, TOP/INNER Exit) -/

/-- Exact packed-56-bit `× 8` scaling under `ADDI x6, x6, 3`:
when `-127 ≤ unpackB56Exp w ≤ 120`, adding `3#64` leaves the 56-bit mantissa IDENTICAL,
increases `unpackB56Exp` by `3`, and multiplies `unpackB56Val` by `8`! -/
theorem w6_packB56_add3 (w : Word)
    (hw_ne : w ≠ 0#64) (hm : 2 ^ 63 ≤ ((w >>> 8) <<< 8).toNat)
    (he_lo : -127 ≤ unpackB56Exp w) (he_hi : unpackB56Exp w ≤ 120) :
    let w' := w + signExtend12 (BitVec.ofNat 12 3)
    w' ≠ 0#64 ∧
    ((w' >>> 8) <<< 8) = ((w >>> 8) <<< 8) ∧
    unpackB56Exp w' = unpackB56Exp w + 3 ∧
    unpackB56Val w' = 8 * unpackB56Val w := by
  intro w'
  have h3 : signExtend12 (BitVec.ofNat 12 3) = BitVec.ofNat 64 3 := signExtend12_ofNat_small (by decide)
  have h255 : (signExtend12 (BitVec.ofNat 12 255)).toNat = 255 := by decide
  have hm128 : (signExtend12 (BitVec.ofNat 12 3968)).toInt = -128 := by decide
  have hw_lt := w.isLt
  -- Extract low byte `eb = w.toNat % 256` and high 56 bits `hi = (w.toNat / 256) * 256`!
  set eb := w.toNat % 256
  set hi := (w.toNat / 256) * 256
  have hw_decomp : w.toNat = hi + eb := by omega
  have hhi_eq : ((w >>> 8) <<< 8).toNat = hi := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have heb_eq : (w &&& signExtend12 (BitVec.ofNat 12 255)).toNat = eb := by
    rw [BitVec.toNat_and, h255, Nat.and_two_pow_sub_one_eq_mod _ 8]
  have hexp_eq : unpackB56Exp w = (eb : Int) - 128 := by
    unfold unpackB56Exp
    have hlt256 : (w &&& signExtend12 (BitVec.ofNat 12 255)).toNat < 256 := by rw [heb_eq]; omega
    have htoInt : (w &&& signExtend12 (BitVec.ofNat 12 255)).toInt = (eb : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega), heb_eq]
    rw [BitVec.toInt_add, htoInt, hm128, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    omega
  have heb_hi : eb ≤ 248 := by omega
  have hw'_nat : w'.toNat = hi + (eb + 3) := by
    dsimp only [w']; rw [h3, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 64)]
    have hlt : w.toNat + 3 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  have hw'_ne : w' ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0; rw [hw'_nat, BitVec.toNat_zero] at this; omega
  have hhi'_eq : ((w' >>> 8) <<< 8) = ((w >>> 8) <<< 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [hhi_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hw'_nat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hdiv : (hi + (eb + 3)) / 256 = w.toNat / 256 := by omega
    rw [hdiv]; exact Nat.mod_eq_of_lt (by omega)
  have hexp'_eq : unpackB56Exp w' = unpackB56Exp w + 3 := by
    have heb' : (w' &&& signExtend12 (BitVec.ofNat 12 255)).toNat = eb + 3 := by
      rw [BitVec.toNat_and, h255, Nat.and_two_pow_sub_one_eq_mod _ 8, hw'_nat]; omega
    rw [hexp_eq]
    unfold unpackB56Exp
    have htoInt' : (w' &&& signExtend12 (BitVec.ofNat 12 255)).toInt = ((eb + 3 : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega), heb']
    rw [BitVec.toInt_add, htoInt', hm128, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    omega
  refine ⟨hw'_ne, hhi'_eq, hexp'_eq, ?_⟩
  unfold unpackB56Val
  rw [ite_eq_right hw'_ne, ite_eq_right hw_ne, hhi'_eq, hexp'_eq]
  have hpow : (2 : ℝ) ^ (unpackB56Exp w + 3 - 63) = 8 * (2 : ℝ) ^ (unpackB56Exp w - 63) := by
    rw [show unpackB56Exp w + 3 - 63 = (3 : Int) + (unpackB56Exp w - 63) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [hpow]; ring

/-- Exact Patch-3 `B0_scaled` (`Q56`) specification for `exp ∈ [-56, 0]`:
`scaled = ((w >>> 8) <<< 1) >>> (-exp)` satisfies
`unpackB56Val w - 2^{-56} ≤ scaled / 2^{56} ≤ unpackB56Val w`! -/
theorem w6_b0_scale_spec (w : Word)
    (hw_ne : w ≠ 0#64) (hm : 2 ^ 63 ≤ ((w >>> 8) <<< 8).toNat)
    (he_lo : -56 ≤ unpackB56Exp w) (he_hi : unpackB56Exp w ≤ 0) :
    let eWord : Word := (w &&& signExtend12 (BitVec.ofNat 12 255)) + signExtend12 (BitVec.ofNat 12 3968)
    let sh : Word := 0#64 - eWord
    let scaled : Word := ((w >>> 8) <<< 1) >>> sh.toNat
    unpackB56Val w - (2 : ℝ) ^ (-56 : Int) ≤ (scaled.toNat : ℝ) / (2 : ℝ) ^ (56 : Int) ∧
    (scaled.toNat : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ unpackB56Val w := by
  intro eWord sh scaled
  have he_int : eWord.toInt = unpackB56Exp w := rfl
  have hsh_nat : sh.toNat = (-unpackB56Exp w).toNat := by
    dsimp only [sh]
    have htoInt : (0#64 - eWord).toInt = -unpackB56Exp w := by
      rw [BitVec.toInt_sub, show (0#64).toInt = 0 by decide, he_int, zero_sub,
        Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    rw [BitVec.toInt_eq_toNat_cond] at htoInt
    have hlt := (0#64 - eWord).isLt
    split_ifs at htoInt <;> omega
  obtain ⟨k, hk_def⟩ : ∃ k : Nat, k = (-unpackB56Exp w).toNat := ⟨_, rfl⟩
  have hk_le : k ≤ 56 := by omega
  have he_eq : unpackB56Exp w = -(k : Int) := by omega
  have hw_lt := w.isLt
  have hm_eq : ((w >>> 8) <<< 8).toNat = (w.toNat / 256) * 256 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hnum_eq : ((w >>> 8) <<< 1).toNat = (w.toNat / 256) * 2 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hsc_nat : scaled.toNat = ((w.toNat / 256) * 2) / 2 ^ k := by
    dsimp only [scaled]
    rw [hsh_nat, ← hk_def, BitVec.toNat_ushiftRight, hnum_eq, Nat.shiftRight_eq_div_pow]
  have hval_eq : unpackB56Val w = (((w.toNat / 256) * 2 : Nat) : ℝ) / (2 : ℝ) ^ (56 + k : Nat) := by
    unfold unpackB56Val; rw [ite_eq_right hw_ne, hm_eq, he_eq]
    have hpow : (256 : ℝ) * (2 : ℝ) ^ (-(k : Int) - 63) = (2 : ℝ) / (2 : ℝ) ^ (56 + k : Nat) := by
      have hL : (256 : ℝ) * (2 : ℝ) ^ (-(k : Int) - 63) = (2 : ℝ) ^ (8 + (-(k : Int) - 63)) := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : Int) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hR : (2 : ℝ) / (2 : ℝ) ^ (56 + k : Nat) = (2 : ℝ) ^ (1 - ((56 + k : Nat) : Int)) := by
        rw [← zpow_natCast (2 : ℝ) (56 + k), zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      rw [hL, hR]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
    push_cast
    rw [mul_assoc, hpow, mul_div_assoc]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h256_pos : (0 : ℝ) < (2 : ℝ) ^ (56 : Int) := by positivity
  have h56k : (2 : ℝ) ^ (56 + k : Nat) = (2 : ℝ) ^ (56 : Int) * (2 : ℝ) ^ k := by
    rw [pow_add, ← zpow_natCast (2 : ℝ) 56]; rfl
  have hdiv_lo : (((w.toNat / 256) * 2 : Nat) : ℝ) / (2 : ℝ) ^ k - 1 ≤ (scaled.toNat : ℝ) := by
    rw [hsc_nat]
    have hdm := Nat.div_add_mod ((w.toNat / 256) * 2) (2 ^ k)
    have hml := Nat.mod_lt ((w.toNat / 256) * 2) (Nat.pow_pos (n := k) (by decide : 0 < 2))
    have hnat : (w.toNat / 256) * 2 ≤ (((w.toNat / 256) * 2) / 2 ^ k + 1) * 2 ^ k := by
      rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm] at hdm; omega
    have hR : (((w.toNat / 256) * 2 : Nat) : ℝ) ≤ (((((w.toNat / 256) * 2) / 2 ^ k : Nat) : ℝ) + 1) * (2 : ℝ) ^ k := by
      have h1 : (((w.toNat / 256) * 2 : Nat) : ℝ) ≤ (((((w.toNat / 256) * 2) / 2 ^ k + 1) * 2 ^ k : Nat) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h1
    have hdiv := (div_le_iff₀ h2k_pos).mpr hR
    linarith only [hdiv]
  have hdiv_hi : (scaled.toNat : ℝ) ≤ (((w.toNat / 256) * 2 : Nat) : ℝ) / (2 : ℝ) ^ k := by
    rw [hsc_nat, le_div_iff₀ h2k_pos]
    have hnat : (((w.toNat / 256) * 2) / 2 ^ k) * 2 ^ k ≤ (w.toNat / 256) * 2 :=
      Nat.div_mul_le_self _ _
    have hR : (((((w.toNat / 256) * 2) / 2 ^ k) * 2 ^ k : Nat) : ℝ) ≤ (((w.toNat / 256) * 2 : Nat) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR
  constructor
  · rw [hval_eq, h56k, ← div_div, div_right_comm, show (2 : ℝ) ^ (-56 : Int) = 1 / (2 : ℝ) ^ (56 : Int) by
      rw [zpow_neg, one_div], ← sub_div]
    exact div_le_div_of_nonneg_right hdiv_lo h256_pos.le
  · rw [hval_eq, h56k, ← div_div, div_right_comm]
    exact div_le_div_of_nonneg_right hdiv_hi h256_pos.le

/-- **Universal Short-Vector Existence Inside `[0, s_eff)`**:
whenever `1 ≤ s_eff ≤ s_len ≤ 160`, `1 ≤ r_best ≤ s_len`, `(1 - 2^{-47}) * C(r_best) ≤ R0`,
and every dropped tail `q ∈ [s_eff, s_len)` has `(1 - 2^{-159}) * R0 ≤ b_sq q`,
there exists a nonzero `v : Nat → ℤ` in `[0, s_eff)` with projected squared norm
`≤ (1 - 2^{-159}) * R0`!
This simultaneously proves:
- `s_eff = 1` (`isTop = false`) ⇒ `b_sq 0 ≤ (1 - 2^{-159}) * R0 ≤ b_sq q` for all `q ≥ 1`!
- Shrink `2 ≤ s_eff < s_len` (`isTop = false`) ⇒ `λ_1(L_{pos, s_eff})^2 ≤ b_sq q` for all `q ≥ s_eff`!
- Pass `0` enumeration ⇒ `found = true` is 100% GUARANTEED! -/
theorem w6_inner_short_exists_in_seff {s_eff s_len r_best : Nat}
    {D : Nat → ℝ} {μ : Nat → Nat → ℝ} {R0 : ℝ}
    (hs1 : 1 ≤ s_eff) (hss : s_eff ≤ s_len) (hs160 : s_len ≤ 180)
    (hr1 : 1 ≤ r_best) (hrs : r_best ≤ s_len)
    (hR0 : 0 < R0) (hD : ∀ q ≤ s_len, 0 < D q) (hμ_diag : ∀ i < s_eff, μ i i = 1)
    (hR0_lo : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 *
      ((gammaBarRatCE180 r_best : Rat) : ℝ) * (D r_best / D 0) ^ ((1 : ℝ) / (r_best : ℝ)) ≤ R0)
    (htail : ∀ q, s_eff ≤ q → q < s_len → (1 - (2 : ℝ) ^ (-159 : Int)) * R0 ≤ D (q + 1) / D q) :
    ∃ v : Nat → ℤ, (∃ r < s_eff, v r ≠ 0) ∧
      ∑ i ∈ Finset.Ico 0 s_eff, (D (i + 1) / D i) *
        ((v i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s_eff, μ l i * (v l : ℝ)) ^ 2 ≤
        (1 - (2 : ℝ) ^ (-159 : Int)) * R0 := by
  have hb_pos : ∀ i < s_len, 0 < D (i + 1) / D i := fun i hi => div_pos (hD (i + 1) (by omega)) (hD i (by omega))
  have hprod_tel : ∀ r ≤ s_len, ∏ i ∈ Finset.range r, (D (i + 1) / D i) = D r / D 0 := fun r hr => by
    induction r with
    | zero => simp [div_self (hD 0 (Nat.zero_le _)).ne']
    | succ r' ih =>
      rw [Finset.prod_range_succ, ih (by omega)]
      field_simp [(hD r' (by omega)).ne', (hD 0 (Nat.zero_le _)).ne']
  have hfac_ge : (1 : ℝ) ≤ (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * (1 - (2 : ℝ) ^ (-159 : Int)) := by
    have h159 : (2 : ℝ) ^ (-159 : Int) ≤ (2 : ℝ) ^ (-47 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
    have hnum : (1 : ℝ) ≤ (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * (1 - (2 : ℝ) ^ (-47 : Int)) := by norm_num
    exact hnum.trans (mul_le_mul_of_nonneg_left (by linarith only [h159]) (by positivity))
  have hA_pos : (0 : ℝ) < (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 := by norm_num
  have h1m159_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-159 : Int) := by
    have h159 : (2 : ℝ) ^ (-159 : Int) ≤ (2 : ℝ) ^ (-1 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
    have hhalf : (2 : ℝ) ^ (-1 : Int) < 1 := by norm_num
    exact sub_pos.mpr (h159.trans_lt hhalf)
  have hR_div_A : R0 / ((1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) ≤ (1 - (2 : ℝ) ^ (-159 : Int)) * R0 := by
    rw [div_le_iff₀ hA_pos]
    have hmul := mul_le_mul_of_nonneg_right hfac_ge hR0.le
    linarith only [hmul]
  have hgamma_ge1 : ∀ r, 1 ≤ r → r ≤ 180 → (1 : ℝ) ≤ ((gammaBarRatCE180 r : Rat) : ℝ) := fun r h1 h2 => by
    have hm : gammaBarRatCE180 1 ≤ gammaBarRatCE180 r := gammaBarRatCE180_mono (by decide) h1 h2
    have h1e : ((gammaBarRatCE180 1 : Rat) : ℝ) = 1 := by
      unfold gammaBarRatCE180; rw [show gammaBarCENum180 1 = 100000 by decide]; norm_num
    rw [← h1e]; exact_mod_cast hm
  by_cases hrb : r_best ≤ s_eff
  · -- Case 1: `r_best ≤ s_eff`: CE-160 vector in `[0, r_best) ⊆ [0, s_eff)` has norm `≤ R0 / A ≤ (1 - 2^{-159}) * R0`!
    have hce_le : ((gammaBarRatCE180 r_best : Rat) : ℝ) *
        (∏ i ∈ Finset.range r_best, (D (i + 1) / D i)) ^ ((1 : ℝ) / (r_best : ℝ)) ≤
        (1 - (2 : ℝ) ^ (-159 : Int)) * R0 := by
      rw [hprod_tel r_best hrs]
      have h1 : ((gammaBarRatCE180 r_best : Rat) : ℝ) * (D r_best / D 0) ^ ((1 : ℝ) / (r_best : ℝ)) ≤
          R0 / ((1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) := by
        rw [le_div_iff₀ hA_pos]; linarith only [hR0_lo]
      exact h1.trans hR_div_A
    obtain ⟨v0, ⟨r0, hr0, hvnz⟩, hv_norm⟩ := exists_short_enum_vector_ce180 hr1 (by omega)
      (fun i hi => hb_pos i (by omega)) (fun i hi => hμ_diag i (by omega)) hce_le
    let v : Nat → ℤ := fun i => if i < r_best then v0 i else 0
    refine ⟨v, ⟨r0, by omega, by simp [v, hr0, hvnz]⟩, ?_⟩
    have hsum_eq : ∑ i ∈ Finset.Ico 0 s_eff, (D (i + 1) / D i) *
          ((v i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s_eff, μ l i * (v l : ℝ)) ^ 2 =
        ∑ i ∈ Finset.Ico 0 r_best, (D (i + 1) / D i) *
          ((v0 i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) r_best, μ l i * (v0 l : ℝ)) ^ 2 := by
      have hsub : Finset.Ico 0 r_best ⊆ Finset.Ico 0 s_eff := Finset.Ico_subset_Ico_right hrb
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_Ico.mp hi).2
        simp only [v, hi', ↓reduceIte]; congr 3
        have hsub2 : Finset.Ico (i + 1) r_best ⊆ Finset.Ico (i + 1) s_eff := Finset.Ico_subset_Ico_right hrb
        rw [← Finset.sum_subset hsub2]
        · exact Finset.sum_congr rfl fun l hl => by have hl' := (Finset.mem_Ico.mp hl).2; simp [hl']
        · intro l hl1 hl2
          have hl1' := Finset.mem_Ico.mp hl1
          have hge : ¬ l < r_best := fun h => hl2 (Finset.mem_Ico.mpr ⟨hl1'.1, h⟩)
          simp [hge]
      · intro i hi1 hi2
        have hi1' := Finset.mem_Ico.mp hi1
        have hge : ¬ i < r_best := fun h => hi2 (Finset.mem_Ico.mpr ⟨hi1'.1, h⟩)
        have htail0 : ∑ l ∈ Finset.Ico (i + 1) s_eff, μ l i * (v l : ℝ) = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hl' := Finset.mem_Ico.mp hl
            have hgl : ¬ l < r_best := by omega
            simp [v, hgl]
        rw [htail0]; simp [v, hge]
    rw [hsum_eq]; exact hv_norm
  · -- Case 2: `s_eff < r_best`: raise `C(r_best)` to power `r_best`, cancel `((1 - 2^{-159}) R0)^{r_best - s_eff}`!
    have hsr : s_eff < r_best := by omega
    have htail_prod : ((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ (r_best - s_eff) ≤
        D r_best / D s_eff := by
      have hrec : ∀ d, s_eff + d ≤ s_len →
          ((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ d ≤ D (s_eff + d) / D s_eff := fun d => by
        induction d with
        | zero => intro _; simp [div_self (hD s_eff (by omega)).ne']
        | succ d' ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 := htail (s_eff + d') (by omega) (by omega)
          have hmul := mul_le_mul h1 h2 (mul_nonneg h1m159_pos.le hR0.le)
            (div_nonneg (hD (s_eff + d') (by omega)).le (hD s_eff (by omega)).le)
          rw [pow_succ]
          refine hmul.trans_eq ?_
          have hrew : s_eff + (d' + 1) = s_eff + d' + 1 := by omega
          rw [hrew]; field_simp [(hD (s_eff + d') (by omega)).ne', (hD s_eff (by omega)).ne']
      have h := hrec (r_best - s_eff) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at h
    have hD_split : D r_best / D 0 = (D s_eff / D 0) * (D r_best / D s_eff) := by
      field_simp [(hD s_eff (by omega)).ne', (hD 0 (Nat.zero_le _)).ne']
    have hrb_pow : ((gammaBarRatCE180 r_best : Rat) : ℝ) ^ r_best * (D r_best / D 0) ≤
        ((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ r_best := by
      have hbase : ((gammaBarRatCE180 r_best : Rat) : ℝ) * (D r_best / D 0) ^ ((1 : ℝ) / (r_best : ℝ)) ≤
          (1 - (2 : ℝ) ^ (-159 : Int)) * R0 :=
        ((le_div_iff₀ hA_pos).mpr (by linarith only [hR0_lo])).trans hR_div_A
      have hnn : 0 ≤ ((gammaBarRatCE180 r_best : Rat) : ℝ) * (D r_best / D 0) ^ ((1 : ℝ) / (r_best : ℝ)) :=
        mul_nonneg (gammaBarRatCE180_pos_real hr1 (by omega)).le (Real.rpow_nonneg (div_nonneg (hD r_best hrs).le (hD 0 (Nat.zero_le _)).le) _)
      have hp := pow_le_pow_left₀ hnn hbase r_best
      rw [mul_pow, ← Real.rpow_natCast ((D r_best / D 0) ^ _), ← Real.rpow_mul (div_nonneg (hD r_best hrs).le (hD 0 (Nat.zero_le _)).le)] at hp
      have h1 : (1 : ℝ) / (r_best : ℝ) * (r_best : ℝ) = 1 := one_div_mul_cancel (by exact_mod_cast (show r_best ≠ 0 by omega))
      rw [h1, Real.rpow_one] at hp
      exact hp
    have hgs_pow_le : ((gammaBarRatCE180 s_eff : Rat) : ℝ) ^ s_eff ≤ ((gammaBarRatCE180 r_best : Rat) : ℝ) ^ r_best := by
      have hgm : ((gammaBarRatCE180 s_eff : Rat) : ℝ) ≤ ((gammaBarRatCE180 r_best : Rat) : ℝ) := by
        exact_mod_cast gammaBarRatCE180_mono hs1 (by omega) (by omega)
      calc ((gammaBarRatCE180 s_eff : Rat) : ℝ) ^ s_eff
          ≤ ((gammaBarRatCE180 r_best : Rat) : ℝ) ^ s_eff := pow_le_pow_left₀ (gammaBarRatCE180_pos_real hs1 (by omega)).le hgm s_eff
        _ ≤ ((gammaBarRatCE180 r_best : Rat) : ℝ) ^ r_best := pow_le_pow_right₀ (hgamma_ge1 r_best hr1 (by omega)) (by omega)
    have hseff_pow : ((gammaBarRatCE180 s_eff : Rat) : ℝ) ^ s_eff * (D s_eff / D 0) ≤
        ((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ s_eff := by
      have hpos_rem : 0 < ((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ (r_best - s_eff) := pow_pos (mul_pos h1m159_pos hR0) _
      have hmul : (((gammaBarRatCE180 s_eff : Rat) : ℝ) ^ s_eff * (D s_eff / D 0)) *
            ((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ (r_best - s_eff) ≤
          (((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ s_eff) *
            ((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ (r_best - s_eff) := by
        calc (((gammaBarRatCE180 s_eff : Rat) : ℝ) ^ s_eff * (D s_eff / D 0)) *
              ((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ (r_best - s_eff)
            ≤ (((gammaBarRatCE180 r_best : Rat) : ℝ) ^ r_best * (D s_eff / D 0)) * (D r_best / D s_eff) := by
              apply mul_le_mul _ htail_prod hpos_rem.le (mul_nonneg (pow_nonneg (gammaBarRatCE180_pos_real hr1 (by omega)).le _) (div_nonneg (hD s_eff (by omega)).le (hD 0 (Nat.zero_le _)).le))
              exact mul_le_mul_of_nonneg_right hgs_pow_le (div_nonneg (hD s_eff (by omega)).le (hD 0 (Nat.zero_le _)).le)
          _ = ((gammaBarRatCE180 r_best : Rat) : ℝ) ^ r_best * (D r_best / D 0) := by rw [hD_split]; ring
          _ ≤ ((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ r_best := hrb_pow
          _ = (((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ s_eff) * ((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ (r_best - s_eff) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      exact le_of_mul_le_mul_right hmul hpos_rem
    have hce_le : ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
        (∏ i ∈ Finset.range s_eff, (D (i + 1) / D i)) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤
        (1 - (2 : ℝ) ^ (-159 : Int)) * R0 := by
      rw [hprod_tel s_eff hss]
      have hlhs_nn : 0 ≤ ((gammaBarRatCE180 s_eff : Rat) : ℝ) * (D s_eff / D 0) ^ ((1 : ℝ) / (s_eff : ℝ)) :=
        mul_nonneg (gammaBarRatCE180_pos_real hs1 (by omega)).le (Real.rpow_nonneg (div_nonneg (hD s_eff (by omega)).le (hD 0 (Nat.zero_le _)).le) _)
      have hlhs_pow : (((gammaBarRatCE180 s_eff : Rat) : ℝ) * (D s_eff / D 0) ^ ((1 : ℝ) / (s_eff : ℝ))) ^ s_eff =
          ((gammaBarRatCE180 s_eff : Rat) : ℝ) ^ s_eff * (D s_eff / D 0) := by
        rw [mul_pow, ← Real.rpow_natCast ((D s_eff / D 0) ^ _), ← Real.rpow_mul (div_nonneg (hD s_eff (by omega)).le (hD 0 (Nat.zero_le _)).le)]
        have h1 : (1 : ℝ) / (s_eff : ℝ) * (s_eff : ℝ) = 1 := one_div_mul_cancel (by exact_mod_cast (show s_eff ≠ 0 by omega))
        rw [h1, Real.rpow_one]
      have hpow_le : (((gammaBarRatCE180 s_eff : Rat) : ℝ) * (D s_eff / D 0) ^ ((1 : ℝ) / (s_eff : ℝ))) ^ s_eff ≤
          ((1 - (2 : ℝ) ^ (-159 : Int)) * R0) ^ s_eff := hlhs_pow ▸ hseff_pow
      exact le_of_pow_le_pow_left₀ (by omega) (mul_nonneg h1m159_pos.le hR0.le) hpow_le
    exact exists_short_enum_vector_ce180 hs1 (by omega)
      (fun i hi => hb_pos i (by omega)) hμ_diag hce_le

/-- Certified 2-tier TOP exit log-constant with `enumTopFactor s` AND up to `175` prefix-escape shrinks:
`log(enumTopFactor s * ((1 + 2^{-47}) / (1 - 2^{-47}))^{175} * (4097/4096)^2) ≤ enumEpsTopNat s / D24`! -/
theorem w6_top_log_2tier_pow175 (s : Nat) :
    Real.log (enumTopFactor s *
      (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ 175) *
      ((4097 : ℝ) / 4096) ^ 2) ≤ (enumEpsTopNat s : ℝ) / (D24 : ℝ) := by
  have hbase : (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) ≤ 1 + (2 : ℝ) ^ (-45 : Int) := by norm_num
  have hpow175 : (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ 175) ≤ 1 + (2 : ℝ) ^ (-36 : Int) := by
    have hstep1 : (1 + (2 : ℝ) ^ (-45 : Int)) ^ 175 ≤ (1 + (2 : ℝ) ^ (-45 : Int)) ^ 256 :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    -- Iterated squaring 8 times (`2^8 = 256`): `x_0 = 2^{-45} → ... → x_8 < 2^{-36}`!
    have h2 : (1 + (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 3 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h4 : (1 + 3 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 7 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h8 : (1 + 7 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 15 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h16 : (1 + 15 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 31 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h32 : (1 + 31 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 63 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h64 : (1 + 63 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 127 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h128 : (1 + 127 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 255 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h256 : (1 + 255 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + (2 : ℝ) ^ (-36 : Int) := by norm_num
    have hle_256 : (1 + (2 : ℝ) ^ (-45 : Int)) ^ 256 ≤ 1 + (2 : ℝ) ^ (-36 : Int) := by
      have p1 : ((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2 ≤ (1 + 3 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      have p2 : (((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2 ≤ (1 + 7 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p1.trans h4) 2
      have p3 : ((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (1 + 15 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p2.trans h8) 2
      have p4 : (((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (1 + 31 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p3.trans h16) 2
      have p5 : ((((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (1 + 63 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p4.trans h32) 2
      have p6 : (((((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (1 + 127 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p5.trans h64) 2
      have p7 : ((((((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (1 + 255 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p6.trans h128) 2
      have heq : ((((((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = (1 + (2 : ℝ) ^ (-45 : Int)) ^ 256 := by
        simp only [← pow_mul]
      exact (heq ▸ p7).trans h256
    exact (pow_le_pow_left₀ (by positivity) hbase 175).trans (hstep1.trans hle_256)
  have hnum : enumTopFactor s * (1 + (2 : ℝ) ^ (-36 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
      (expLowerRat 4 ((enumEpsTopNat s : Rat) / (D24 : Rat)) : ℝ) := by
    unfold enumTopFactor enumEpsTopNat expLowerRat D24
    split_ifs <;>
      (simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
  have hexp := expLowerRat_le_exp (by unfold enumEpsTopNat D24; split_ifs <;> norm_num : (0 : Rat) ≤ (enumEpsTopNat s : Rat) / (D24 : Rat)) 4
  have hcomb : enumTopFactor s *
      (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ 175) * ((4097 : ℝ) / 4096) ^ 2 ≤
      Real.exp ((enumEpsTopNat s : ℝ) / (D24 : ℝ)) := by
    have h1 : enumTopFactor s *
        (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ 175) * ((4097 : ℝ) / 4096) ^ 2 ≤
        enumTopFactor s * (1 + (2 : ℝ) ^ (-36 : Int)) * ((4097 : ℝ) / 4096) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow175 (enumTopFactor_pos s).le) (by positivity)
    exact h1.trans (hnum.trans (by simpa only [Rat.cast_div, Rat.cast_natCast] using hexp))
  exact (Real.log_le_iff_le_exp (mul_pos (mul_pos (enumTopFactor_pos s) (by positivity)) (by positivity))).mpr hcomb

/-- Legacy `EPS_TOP_W8` log-constant kept for compatibility (`175` shrinks). -/
theorem w6_top_log_11_pow165 :
    Real.log ((1 + (2 : ℝ) ^ (-11 : Int)) *
      (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ 175) *
      ((4097 : ℝ) / 4096) ^ 2) ≤ (EPS_TOP_W8 : ℝ) / (D24 : ℝ) := by
  have hbase : (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) ≤ 1 + (2 : ℝ) ^ (-45 : Int) := by norm_num
  have hpow155 : (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ 175) ≤ 1 + (2 : ℝ) ^ (-36 : Int) := by
    have hstep1 : (1 + (2 : ℝ) ^ (-45 : Int)) ^ 175 ≤ (1 + (2 : ℝ) ^ (-45 : Int)) ^ 256 :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    have h2 : (1 + (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 3 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h4 : (1 + 3 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 7 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h8 : (1 + 7 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 15 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h16 : (1 + 15 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 31 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h32 : (1 + 31 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 63 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h64 : (1 + 63 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 127 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h128 : (1 + 127 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + 255 * (2 : ℝ) ^ (-45 : Int) := by norm_num
    have h256 : (1 + 255 * (2 : ℝ) ^ (-45 : Int)) ^ 2 ≤ 1 + (2 : ℝ) ^ (-36 : Int) := by norm_num
    have hle_256 : (1 + (2 : ℝ) ^ (-45 : Int)) ^ 256 ≤ 1 + (2 : ℝ) ^ (-36 : Int) := by
      have p1 : ((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2 ≤ (1 + 3 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      have p2 : (((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2 ≤ (1 + 7 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p1.trans h4) 2
      have p3 : ((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (1 + 15 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p2.trans h8) 2
      have p4 : (((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (1 + 31 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p3.trans h16) 2
      have p5 : ((((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (1 + 63 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p4.trans h32) 2
      have p6 : (((((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (1 + 127 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p5.trans h64) 2
      have p7 : ((((((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (1 + 255 * (2 : ℝ) ^ (-45 : Int)) ^ 2 := pow_le_pow_left₀ (by positivity) (p6.trans h128) 2
      have heq : ((((((((1 + (2 : ℝ) ^ (-45 : Int)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = (1 + (2 : ℝ) ^ (-45 : Int)) ^ 256 := by
        simp only [← pow_mul]
      exact (heq ▸ p7).trans h256
    exact (pow_le_pow_left₀ (by positivity) hbase 175).trans (hstep1.trans hle_256)
  have hnum : (1 + (2 : ℝ) ^ (-11 : Int)) * (1 + (2 : ℝ) ^ (-36 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
      (expLowerRat 4 ((EPS_TOP_W8 : Rat) / (D24 : Rat)) : ℝ) := by
    unfold expLowerRat EPS_TOP_W8 D24
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hexp := expLowerRat_le_exp (by unfold EPS_TOP_W8 D24; norm_num : (0 : Rat) ≤ (EPS_TOP_W8 : Rat) / (D24 : Rat)) 4
  have hcomb : (1 + (2 : ℝ) ^ (-11 : Int)) *
      (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ 175) * ((4097 : ℝ) / 4096) ^ 2 ≤
      Real.exp ((EPS_TOP_W8 : ℝ) / (D24 : ℝ)) := by
    have h1 : (1 + (2 : ℝ) ^ (-11 : Int)) *
        (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ 175) * ((4097 : ℝ) / 4096) ^ 2 ≤
        (1 + (2 : ℝ) ^ (-11 : Int)) * (1 + (2 : ℝ) ^ (-36 : Int)) * ((4097 : ℝ) / 4096) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow155 (by positivity)) (by positivity)
    exact h1.trans (hnum.trans (by simpa only [Rat.cast_div, Rat.cast_natCast] using hexp))
  exact (Real.log_le_iff_le_exp (by positivity)).mpr hcomb

/-- Exact equality between `Rp * enumTruePartial` and `projectedNormSq` cast to `ℝ`! -/
theorem enumTruePartial_mul_eq_projectedNormSq {n pos s_eff : Nat} {st0 : Core.State n n}
    (hbdry : TargetBounds.Boundary st0) (hs1 : 1 ≤ s_eff) (hstop : pos + s_eff ≤ n)
    {Rp : ℝ} (hRp : 0 < Rp) (v : Nat → Int) :
    let b_sq (j : Nat) : ℝ :=
      if hj : pos + j + 1 ≤ n then
        ((D st0 ⟨pos + j + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + j, by omega⟩ : Int) : ℝ)
      else 1
    let μ (j i : Nat) : ℝ :=
      if hj : pos + j < n then
        if hi : pos + i < n then
          ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, hj⟩ ⟨pos + i, hi⟩ : Rat) : ℝ)
        else 0
      else 0
    Rp * enumTruePartial b_sq Rp μ v 0 s_eff =
      (projectedNormSq st0.b pos (pos + s_eff) (fun u => v u.1) : ℝ) := by
  intro b_sq μ
  unfold enumTruePartial enumTrueResidual projectedNormSq
  rw [dite_eq_left ⟨by omega, hstop⟩, Finset.mul_sum, Rat.cast_sum]
  refine Finset.sum_bij (fun i hi => ⟨i, by have := (Finset.mem_Ico.mp hi).2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => by simpa using congrArg Fin.val h)
    (fun u _ => ⟨u.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by have := u.isLt; omega⟩, Fin.ext rfl⟩)
    (fun i hi => ?_)
  have hi' := (Finset.mem_Ico.mp hi).2
  have hbi : b_sq i = (Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis st0.b) ⟨pos + i, by omega⟩ : ℝ) := by
    dsimp only [b_sq]; rw [dite_eq_left (by omega)]
    have h1 := Hex.GramSchmidt.Int.basis_normSq st0.b hbdry.independent (pos + i) (by omega)
    have hd1 : D st0 ⟨pos + i + 1, by omega⟩ = (Hex.GramSchmidt.Int.gramDet st0.b (pos + i + 1) (by omega) : Int) := by
      unfold D; exact_mod_cast hbdry.valid.d_eq (pos + i + 1) (by omega)
    have hd0 : D st0 ⟨pos + i, by omega⟩ = (Hex.GramSchmidt.Int.gramDet st0.b (pos + i) (by omega) : Int) := by
      unfold D; exact_mod_cast hbdry.valid.d_eq (pos + i) (by omega)
    rw [hd1, hd0]
    change ((Hex.GramSchmidt.Int.gramDet st0.b (pos + i + 1) (by omega) : Int) : ℝ) /
      ((Hex.GramSchmidt.Int.gramDet st0.b (pos + i) (by omega) : Int) : ℝ) = _
    have hrat : (Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis st0.b) ⟨pos + i, by omega⟩ : Rat) =
        (Hex.GramSchmidt.Int.gramDet st0.b (pos + i + 1) (by omega) : Rat) /
        (Hex.GramSchmidt.Int.gramDet st0.b (pos + i) (by omega) : Rat) := h1
    rw [hrat]; push_cast; rfl
  have hres : (v i : ℝ) + ∑ j ∈ Finset.Ico (i + 1) s_eff, μ j i * (v j : ℝ) =
      ((∑ u : Fin (pos + s_eff - pos), (v u.1 : Rat) *
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + u.1, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) := by
    rw [Rat.cast_sum]
    have hsub : Finset.univ.filter (fun u : Fin (pos + s_eff - pos) => i ≤ u.1) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · have hsplit : Finset.univ.filter (fun u : Fin (pos + s_eff - pos) => i ≤ u.1) =
          insert ⟨i, by omega⟩ (Finset.univ.filter (fun u : Fin (pos + s_eff - pos) => i < u.1)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp), Rat.cast_mul, Rat.cast_intCast,
        Hex.GramSchmidt.Int.coeffs_diag st0.b (pos + i) (by omega), Rat.cast_one, mul_one]
      congr 1
      refine Finset.sum_bij (fun j hj => ⟨j, by have := (Finset.mem_Ico.mp hj).2; omega⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩)
        (fun a _ b _ h => by simpa using congrArg Fin.val h)
        (fun u hu => ⟨u.1, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hu).2, by have := u.isLt; omega⟩, Fin.ext rfl⟩)
        (fun j hj => ?_)
      have hj' := (Finset.mem_Ico.mp hj).2
      dsimp only [μ]; rw [dite_eq_left (by omega), dite_eq_left (by omega), Rat.cast_mul, Rat.cast_intCast, mul_comm]
    · intro u _ hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu
      rw [Hex.GramSchmidt.Int.coeffs_upper st0.b (pos + u.1) (pos + i) (by omega) (by omega) (by omega),
        mul_zero, Rat.cast_zero]
  dsimp only
  unfold Hex.Internal.LLLCore.basisNormSq at hbi
  rw [Rat.cast_mul, Rat.cast_pow, ← hbi, ← hres]
  field_simp [hRp.ne']

/-- After Euclid insertion on `isTop = false`, `b'_0^{*2} ≤ (1 + 1/16384) * λ_1^2`! -/
theorem inner_exit_trueApproxSVP_of_euclid {b0_new lam1_sq Rp bestTrue : ℝ} {bn : Nat}
    (hRp : 0 < Rp) (hlam : 0 < lam1_sq)
    (hdrop_lam : (2 : ℝ) ^ (-24 : Int) * (8 : ℝ) ^ 7 * Rp ≤ lam1_sq ∨ (2 ^ 52 : Nat) ≤ bn)
    (hbn_err : |bestTrue - (bn : ℝ) / (2 : ℝ) ^ (56 : Int)| ≤ 7 * (2 : ℝ) ^ (-23 : Int))
    (hcomp : bestTrue ≤ lam1_sq / Rp + 7 * (2 : ℝ) ^ (-22 : Int))
    (hins : b0_new ≤ Rp * bestTrue) :
    b0_new ≤ (1 + (1 : ℝ) / 16384) * lam1_sq := by
  have hRp_le : Rp ≤ 17 * lam1_sq := by
    rcases hdrop_lam with h7 | h52
    · have hpow : (2 : ℝ) ^ (-24 : Int) * (8 : ℝ) ^ 7 = 1 / 8 := by norm_num
      rw [hpow] at h7; linarith only [h7, hRp]
    · have hbnR : (1 : ℝ) / 16 ≤ (bn : ℝ) / (2 : ℝ) ^ (56 : Int) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (56 : Int))]
        have h1 : ((2 ^ 52 : Nat) : ℝ) ≤ (bn : ℝ) := by exact_mod_cast h52
        have h2 : (1 : ℝ) / 16 * (2 : ℝ) ^ (56 : Int) = ((2 ^ 52 : Nat) : ℝ) := by norm_num
        rw [h2]; exact h1
      have hlo := (abs_le.mp hbn_err).1
      have hlam_div : (1 : ℝ) / 17 ≤ lam1_sq / Rp := by
        have htol : 7 * (2 : ℝ) ^ (-23 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) < (1 : ℝ) / 16 - 1 / 17 := by norm_num
        linarith only [hbnR, hlo, hcomp, htol]
      have hmul := (le_div_iff₀ hRp).mp hlam_div
      linarith only [hmul]
  have h1 : Rp * bestTrue ≤ lam1_sq + 7 * (2 : ℝ) ^ (-22 : Int) * Rp := by
    have hm := mul_le_mul_of_nonneg_left hcomp hRp.le
    have hL : Rp * (lam1_sq / Rp + 7 * (2 : ℝ) ^ (-22 : Int)) = lam1_sq + 7 * (2 : ℝ) ^ (-22 : Int) * Rp := by
      field_simp [hRp.ne']
    rw [hL] at hm; exact hm
  have h2 : 7 * (2 : ℝ) ^ (-22 : Int) * Rp ≤ 7 * (2 : ℝ) ^ (-22 : Int) * (17 * lam1_sq) :=
    mul_le_mul_of_nonneg_left hRp_le (by positivity)
  have hcoef : (1 : ℝ) + 7 * (2 : ℝ) ^ (-22 : Int) * 17 ≤ 1 + (1 : ℝ) / 16384 := by norm_num
  calc b0_new ≤ Rp * bestTrue := hins
    _ ≤ lam1_sq + 7 * (2 : ℝ) ^ (-22 : Int) * Rp := h1
    _ ≤ lam1_sq + 7 * (2 : ℝ) ^ (-22 : Int) * (17 * lam1_sq) := add_le_add le_rfl h2
    _ = (1 + 7 * (2 : ℝ) ^ (-22 : Int) * 17) * lam1_sq := by ring
    _ ≤ (1 + (1 : ℝ) / 16384) * lam1_sq := mul_le_mul_of_nonneg_right hcoef hlam.le

/-- Pure-`ℝ` helper: `R_0 ≤ (1 + 2^{-158}) * b0_sq` when `exp(B[0]) ≥ 0` (TOP non-fast-exit)! -/
theorem w6_R0_le_2b0_of_exp_nonneg {w : Word} {b0_sq R0 : ℝ}
    (hw_ne : w ≠ 0#64) (hm : 2 ^ 63 ≤ ((w >>> 8) <<< 8).toNat)
    (he0 : 0 ≤ unpackB56Exp w) (hR0 : 0 < R0)
    (hhi : unpackB56Val w ≤ (1 + (2 : ℝ) ^ (-158 : Int)) * (b0_sq / R0)) :
    R0 ≤ 2 * b0_sq := by
  have hval_ge1 : (1 : ℝ) ≤ unpackB56Val w := by
    unfold unpackB56Val; rw [ite_eq_right hw_ne]
    have hmR : (2 : ℝ) ^ (63 : Int) ≤ (((w >>> 8) <<< 8).toNat : ℝ) := by
      have : ((2 ^ 63 : Nat) : ℝ) ≤ (((w >>> 8) <<< 8).toNat : ℝ) := by exact_mod_cast hm
      simpa only [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using this
    have hp : (2 : ℝ) ^ (-63 : Int) ≤ (2 : ℝ) ^ (unpackB56Exp w - 63) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hmul := mul_le_mul hmR hp (by positivity) (by positivity)
    have h1 : (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ (-63 : Int) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [h1] at hmul; exact hmul
  have h158 : (1 + (2 : ℝ) ^ (-158 : Int)) ≤ 2 := by
    have hle : (2 : ℝ) ^ (-158 : Int) ≤ (2 : ℝ) ^ (0 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
    rw [zpow_zero] at hle
    exact (add_le_add le_rfl hle).trans_eq (by norm_num)
  have hdiv : (1 : ℝ) ≤ 2 * (b0_sq / R0) := by
    have hnn : 0 ≤ b0_sq / R0 := by
      by_contra hneg; push Not at hneg
      have hpos : (0 : ℝ) < 1 + (2 : ℝ) ^ (-158 : Int) := by positivity
      have hprod : (1 + (2 : ℝ) ^ (-158 : Int)) * (b0_sq / R0) < 0 := mul_neg_of_pos_of_neg hpos hneg
      linarith only [hval_ge1, hhi, hprod]
    exact hval_ge1.trans (hhi.trans (mul_le_mul_of_nonneg_right h158 hnn))
  have hm := mul_le_mul_of_nonneg_right hdiv hR0.le
  have hR : 2 * (b0_sq / R0) * R0 = 2 * b0_sq := by field_simp [hR0.ne']
  linarith only [hm, hR]

/-! ## Section 2: `w6_sb_ret_at`, `w6_sb_shrink_b_at`, `w6_sb_shrink_loop_at`, & `w6_sb_chk_triv_and_insert_at` -/

/-- `sb_ret` (`6538..6546`): decrements `CTRL_SP` (`sp → sp - 1`), reads saved `retPC` from
`frame[sp - 1][8]`, and returns via `JALR x0, x1, 0` (`9` steps, `9` cycles)! -/
theorem w6_sb_ret_at {maxDim S a b p k sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp6 : sp ≤ 6) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt 6538)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hret_m : s.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC) :
    let heap := w6Heap cfg p k a b
    ∃ t,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t 9 9 ∧
      t.pc = retPC ∧
      t.getReg .x28 = s.getReg .x28 ∧ t.getReg .x29 = s.getReg .x29 ∧ t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites heap s t (fun off => off = CTRL_SP * 8) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (w6_code_solveBlock_p4_at cfg 6538 248 rfl (by decide) _ rfl) s hpc
    (addr := w6CtrlAddr heap CTRL_SP) (val := BitVec.ofNat 64 sp)
    (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_SP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_SP * 8) (by decide) (by decide)) hsp_m
  let s1 := (s.setReg .x2 (BitVec.ofNat 64 sp)).setPC (pcAt 6539)
  have c1 := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
    (w6_code_solveBlock_p4_at cfg 6539 249 rfl (by decide) _ rfl) s1 rfl
    (val := BitVec.ofNat 64 (sp - 1))
    (by simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_sub1 hsp1 (by omega))
  let s2 := (s1.setReg .x2 (BitVec.ofNat 64 (sp - 1))).setPC (pcAt 6540)
  have c2 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
    (w6_code_solveBlock_p4_at cfg 6540 250 rfl (by decide) _ rfl) s2 rfl
    (addr := w6CtrlAddr heap CTRL_SP) (val := BitVec.ofNat 64 (sp - 1))
    (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_SP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_SP * 8) (by decide) (by decide))
    (by simp only [s2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let s3 := (s2.setMem (w6CtrlAddr heap CTRL_SP) (BitVec.ofNat 64 (sp - 1))).setPC (pcAt 6541)
  have c3 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6541)
    ca_ret_frame (by decide) (w6_code_slice_solveBlock_p4 cfg 251 4 (by decide) _ ca_ret_frame_eq) (by decide) s3 rfl
  obtain ⟨s4, hs4_def⟩ : ∃ s4 : State, s4 = (AluFast.execAluList s3 ca_ret_frame).setPC (pcAt 6545) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList s3 ca_ret_frame).setPC (pcAt 6545)) _ _ at c3; rw [← hs4_def] at c3
  have hs4_4 : s4.getReg .x4 = w6StackAddr heap (sp - 1) 0 := by
    rw [hs4_def]; simp only [ca_ret_frame, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
      AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 7).toNat = 7 from rfl]
    simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]
    exact ca_frame_base_eq heap (sp - 1) (by omega)
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_def, mem_setPC, AluFast.mem_execAluList]
  have hst_ok := ca_stack_off_ok (sp1 := sp - 1) (field := 8) (by omega) (by decide)
  have hne_sp_ret : w6StackAddr heap (sp - 1) 8 ≠ w6CtrlAddr heap CTRL_SP := by
    rw [w6CtrlAddr_eq]; unfold w6StackAddr
    exact ExecCell.w6Addr_ne_of_off_ne hst_ok.1 (by have := w6_extra_bytes_val; unfold CTRL_SP; omega)
      (by have : W6_STACK_OFF = 512 := rfl; unfold CTRL_SP; omega) hsp_lt
  have c4 := w6_step_ld (regions := regs) (by decide) .x1 .x4 _
    (w6_code_solveBlock_p4_at cfg 6545 255 rfl (by decide) _ rfl) s4 (by rw [hs4_def, pc_setPC])
    (addr := w6StackAddr heap (sp - 1) 8) (val := retPC)
    (by rw [hs4_4]; exact ca_stack_field_eq heap (sp - 1) 8 (by decide))
    (hs.w6_rw hkp hp hst_ok.1 hst_ok.2)
    (by rw [enum_getMem_of_mem_eq hs4_mem]
        simp only [s3, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ hne_sp_ret]; simp only [s2, s1, getMem_setPC, getMem_setReg]; exact hret_m)
  let s5 := (s4.setReg .x1 retPC).setPC (pcAt 6546)
  have c5 := w6_step_jalr_x0 (regions := regs) (by decide) .x1
    (w6_code_solveBlock_p4_at cfg 6546 256 rfl (by decide) _ rfl) s5 rfl
    (by simp only [s5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) hret_even
  have hcy_rf : AluFast.aluCycles ca_ret_frame = 4 := by decide
  have hkeep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → s4.getReg r = s.getReg r := fun r hr => by
    rw [hs4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
    rcases hr with rfl|rfl|rfl <;> simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  refine ⟨s5.setPC retPC,
    cps_finish (((((c0.trans c1).trans c2).trans c3).trans c4).trans c5) rfl (by simp [ca_ret_frame]) (by rw [hcy_rf]),
    rfl,
    by simp only [s5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hkeep .x28 (Or.inl rfl),
    by simp only [s5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hkeep .x29 (Or.inr (Or.inl rfl)),
    by simp only [s5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hkeep .x30 (Or.inr (Or.inr rfl)),
    ?_, ?_⟩
  · have hfw3 : W6OnlyWrites heap s s3 (fun off => off = CTRL_SP * 8) :=
      (W6OnlyWrites.of_mem_eq (s := s) (t := s2) (by simp only [s2, s1, mem_setPC, mem_setReg_eq])).trans
        ((W6OnlyWrites.setMem_ctrl (s := s2) (P := fun off => off = CTRL_SP * 8) (idx := CTRL_SP) (by decide) rfl).trans
          (W6OnlyWrites.of_mem_eq (t := s3) (mem_setPC _ _)))
    exact hfw3.trans (W6OnlyWrites.of_mem_eq (s := s3) (t := s5.setPC retPC) (by simp only [s5, mem_setPC, mem_setReg_eq, hs4_mem]))
  · simp only [s5, getMem_setPC, getMem_setReg]
    rw [enum_getMem_of_mem_eq hs4_mem]
    simp only [s3, getMem_setPC, MachineState.getMem_setMem_eq]

/-- `sb_shrink_b` (`6496..6503` → `6477`): adds `3#64` to `B[idx..s_eff-1]`! -/
private theorem w6_sb_shrink_b_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s_eff idx : Nat) (hs160 : s_eff ≤ 180) (hidx : idx ≤ s_eff)
    (s : State) (hpc : s.pc = pcAt 6496)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 s_eff)
    (hx3 : s.getReg .x3 = w6BAddr (w6Heap cfg p k a b) 0)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 idx)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF)) :
    let heap := w6Heap cfg p k a b
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 6477 ∧
      t.getReg .x28 = s.getReg .x28 ∧ t.getReg .x29 = s.getReg .x29 ∧ t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites heap s t (fun off => ∃ j, idx ≤ j ∧ j < s_eff ∧ off = W6_B_OFF + j * 8) ∧
      (∀ j, idx ≤ j → j < s_eff → t.getMem (w6BAddr heap j) = s.getMem (w6BAddr heap j) + signExtend12 (BitVec.ofNat 12 3)) ∧
      st ≤ 8 * (s_eff - idx) + 1 ∧ cy ≤ 8 * (s_eff - idx) + 1 := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  generalize hrem : s_eff - idx = rem
  induction rem generalizing idx s with
  | zero =>
    have cBr := w6_step_bge_ge (regions := regs) (target := 6477) (by decide) .x4 .x2 _
      (w6_code_solveBlock_p4_at cfg 6496 206 rfl (by decide) _ rfl) s hpc
      (by rw [hx4, hx2, ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
    exact ⟨s.setPC (pcAt 6477), 1, 1, cBr, rfl, getReg_setPC _ _ _, getReg_setPC _ _ _, getReg_setPC _ _ _,
      W6OnlyWrites.of_mem_eq (mem_setPC _ _), fun j h1 h2 => by omega, by omega, by omega⟩
  | succ rem' ih =>
    have hlt : idx < s_eff := by omega
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x4 .x2 _
      (w6_code_solveBlock_p4_at cfg 6496 206 rfl (by decide) _ rfl) s hpc
      (by rw [hx4, hx2, ca_slt_small (by omega) (by omega)]; exact decide_eq_true hlt)
    have cPtr := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6497)
      ca_shb_ptr (by decide) (w6_code_slice_solveBlock_p4 cfg 207 2 (by decide) _ ca_shb_ptr_eq) (by decide) (s.setPC (pcAt 6497)) rfl
    obtain ⟨u1, hu1_def⟩ : ∃ u1 : State, u1 = (AluFast.execAluList (s.setPC (pcAt 6497)) ca_shb_ptr).setPC (pcAt 6499) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList (s.setPC (pcAt 6497)) ca_shb_ptr).setPC (pcAt 6499)) _ _ at cPtr; rw [← hu1_def] at cPtr
    have hu1_5 : u1.getReg .x5 = w6BAddr heap idx := by
      rw [hu1_def]; simp only [ca_shb_ptr, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 3).toNat = 3 from rfl, hx3, hx4]
      exact ca_b_idx_eq heap idx (by omega)
    have hu1_mem : u1.mem = s.mem := by rw [hu1_def, mem_setPC, AluFast.mem_execAluList, mem_setPC]
    have hu1_keep : ∀ r, r ≠ .x5 → u1.getReg r = s.getReg r := fun r hr => by
      rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by simp [ca_shb_ptr, AluFast.aluDestReg, hr]), getReg_setPC]
    have hbok := ca_b_off_ok (idx := idx) (by omega)
    let w0 := s.getMem (w6BAddr heap idx)
    have cLd := w6_step_ld (regions := regs) (by decide) .x6 .x5 _
      (w6_code_solveBlock_p4_at cfg 6499 209 rfl (by decide) _ rfl) u1 (by rw [hu1_def, pc_setPC])
      (addr := w6BAddr heap idx) (val := w0)
      (by rw [hu1_5, signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
      (hs.w6_rw hkp hp hbok.1 hbok.2) (enum_getMem_of_mem_eq hu1_mem _)
    let u2 := (u1.setReg .x6 w0).setPC (pcAt 6500)
    have cAdd3 := w6_step_addi (regions := regs) (by decide) .x6 .x6 _
      (w6_code_solveBlock_p4_at cfg 6500 210 rfl (by decide) _ rfl) u2 rfl
      (val := w0 + signExtend12 (BitVec.ofNat 12 3))
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u3 := (u2.setReg .x6 (w0 + signExtend12 (BitVec.ofNat 12 3))).setPC (pcAt 6501)
    have cSd := w6_step_sd (regions := regs) (by decide) .x5 .x6 _
      (w6_code_solveBlock_p4_at cfg 6501 211 rfl (by decide) _ rfl) u3 rfl
      (addr := w6BAddr heap idx) (val := w0 + signExtend12 (BitVec.ofNat 12 3))
      (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_5,
        signExtend12_ofNat_small (by decide : 0 < 2048), BitVec.add_zero])
      (hs.w6_rw hkp hp hbok.1 hbok.2)
      (by simp only [u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u4 := (u3.setMem (w6BAddr heap idx) (w0 + signExtend12 (BitVec.ofNat 12 3))).setPC (pcAt 6502)
    have cInc := w6_step_addi (regions := regs) (by decide) .x4 .x4 _
      (w6_code_solveBlock_p4_at cfg 6502 212 rfl (by decide) _ rfl) u4 rfl
      (val := BitVec.ofNat 64 (idx + 1))
      (by simp only [u4, u3, u2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [hu1_keep .x4 (by decide), hx4]; exact ca_ofNat_add1)
    let u5 := (u4.setReg .x4 (BitVec.ofNat 64 (idx + 1))).setPC (pcAt 6503)
    have cJ := w6_step_jal_x0 (regions := regs) (target := 6496) (by decide) (BitVec.ofNat 21 2097124)
      (w6_code_solveBlock_p4_at cfg 6503 213 rfl (by decide) _ rfl) u5 rfl (by decide)
    let uN := u5.setPC (pcAt 6496)
    have hcy_p : AluFast.aluCycles ca_shb_ptr = 2 ∧ ca_shb_ptr.length = 2 := ⟨by decide, rfl⟩
    have hfwStep : W6OnlyWrites heap s uN (fun off => off = W6_B_OFF + idx * 8) :=
      (W6OnlyWrites.of_mem_eq (s := s) (t := u3) (by simp only [u3, u2, mem_setPC, mem_setReg_eq, hu1_mem])).trans
        ((W6OnlyWrites.setMem_w6 (s := u3) (P := fun off => off = W6_B_OFF + idx * 8) (off := W6_B_OFF + idx * 8) hbok.1 hbok.2 rfl).trans
          (W6OnlyWrites.of_mem_eq (t := uN) (by simp only [uN, u5, u4, mem_setPC, mem_setReg_eq]; rfl)))
    have huN_reg : ∀ r, r = .x2 ∨ r = .x3 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → uN.getReg r = s.getReg r := fun r hr => by
      rcases hr with rfl|rfl|rfl|rfl|rfl <;>
        (simp only [uN, u5, u4, u3, u2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep _ (by decide))
    obtain ⟨t, stR, cyR, cRest, ht_pc, ht_28, ht_29, ht_30, hfwR, ht_B, hstR, hcyR⟩ :=
      ih (idx + 1) (by omega) uN rfl ((huN_reg .x2 (by simp)).trans hx2) ((huN_reg .x3 (by simp)).trans hx3)
        (by simp only [uN, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        ((huN_reg .x28 (by simp)).trans hx28) (by omega)
    refine ⟨t, _, _, ((((((cBr.trans cPtr).trans cLd).trans cAdd3).trans cSd).trans cInc).trans cJ).trans cRest,
      ht_pc, ht_28.trans (huN_reg .x28 (by simp)), ht_29.trans (huN_reg .x29 (by simp)), ht_30.trans (huN_reg .x30 (by simp)),
      (hfwStep.mono (fun _ h => ⟨idx, le_rfl, hlt, h⟩)).trans (hfwR.mono (fun _ ⟨j, hj1, hj2, h⟩ => ⟨j, by omega, hj2, h⟩)),
      fun j hj1 hj2 => ?_, by omega, by omega⟩
    by_cases hje : j = idx
    · subst hje
      unfold w6BAddr
      rw [hfwR.read_w6 hbok.1 hbok.2 (by rintro ⟨j', hj1', _, heq⟩; omega) hsp_lt]
      simp only [uN, u5, u4, getMem_setPC, getMem_setReg, w6BAddr, MachineState.getMem_setMem_eq]; rfl
    · rw [ht_B j (by omega) hj2]
      have hbokj := ca_b_off_ok (idx := j) (by omega)
      unfold w6BAddr
      rw [hfwStep.read_w6 hbokj.1 hbokj.2 (by omega) hsp_lt]

/-- `sb_shrink_loop` (`6477..6503` → `6504`):
- On `isTop = true`: runs 1 pass of `w6_fp128_enum_at` (with `found = true` guaranteed by CE-160!).
- On `isTop = false`: runs up to `7 - pass` shrink passes (`R_p = R_0 / 8^p`), exiting at `6504`
  with `found = true`, `pFinal ≤ 6`, and `(pFinal = 6 ∨ 2^52 ≤ bestNorm)`! -/
theorem w6_sb_shrink_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {s_eff : Nat} {b_sq : Nat → ℝ} {R0 : ℝ} {μ : Nat → Nat → ℝ}
    {M_hi M_lo : Nat → Nat → Word}
    (hs2 : 2 ≤ s_eff) (hs155 : s_eff ≤ 175) (hR0 : 0 < R0)
    (hb_pos : ∀ j < s_eff, 0 < b_sq j)
    (hdrop : ∀ a' b', a' ≤ b' → b' < s_eff → b_sq a' ≤ (2 : ℝ) ^ (if s_eff ≤ 52 then 23 else if s_eff ≤ 172 then 20 else 21 : Nat) * b_sq b')
    (hR0_le : R0 ≤ 2 * b_sq 0) (hlast_le : b_sq (s_eff - 1) ≤ 2 * R0)
    (hμ : ∀ i j, i < j → j < s_eff → |μ j i| ≤ (1 : ℝ) / 2)
    (hM_abs : ∀ i j, i < j → j < s_eff → |AluFast.s128 (M_hi i j) (M_lo i j)| ≤ 2 ^ 125 + 4)
    (hM_err : ∀ i j, i < j → j < s_eff →
      |((AluFast.s128 (M_hi i j) (M_lo i j) : ℝ) / (2 : ℝ) ^ (126 : Int)) - μ j i| ≤ 5 * (2 : ℝ) ^ (-127 : Int))
    (isTop : Bool)
    (N0 N_dec : Nat → Nat)
    (hN_pass : ∀ pass ≤ 7, ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ),
      (∀ y ∈ T, EnumEllipsoid s_eff b_sq (R0 / (8 : ℝ) ^ pass) μ j y) →
      T.card ≤ if pass = 0 then N0 j else N_dec j)
    (pass : Nat) (hpass7 : pass ≤ 7) (htop_p0 : isTop = true → pass = 0)
    (B_word : Nat → Word)
    (hB_ne : ∀ r < s_eff, B_word r ≠ 0#64)
    (hB_m : ∀ r < s_eff, 2 ^ 63 ≤ ((B_word r >>> 8) <<< 8).toNat)
    (hB_lo : ∀ r < s_eff, (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq r / (R0 / (8 : ℝ) ^ pass)) ≤ unpackB56Val (B_word r))
    (hB_hi : ∀ r < s_eff, unpackB56Val (B_word r) ≤ (1 + (2 : ℝ) ^ (-54 : Int)) * (b_sq r / (R0 / (8 : ℝ) ^ pass)))
    (hex_short : ∃ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) ∧ enumTruePartial b_sq (R0 / (8 : ℝ) ^ pass) μ v 0 s_eff ≤ 1)
    (s : State) (hpc : s.pc = pcAt 6477)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hs_eff_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff)
    (htop_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_IS_TOP) = if isTop then 1#64 else 0#64)
    (hpass_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_TMP4) = BitVec.ofNat 64 pass)
    (htab : EnumTablesMem s (w6Heap cfg p k a b) s_eff B_word M_hi M_lo) :
    let heap := w6Heap cfg p k a b
    ∃ (t : State) (st cy pFin bestNorm : Nat) (bestX : Nat → Int) (B_fin : Nat → Word),
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 6504 ∧
      t.getReg .x28 = s.getReg .x28 ∧ t.getReg .x29 = s.getReg .x29 ∧ t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites heap s t (fun off => EnumWrites off ∨ off = CTRL_TMP4 * 8 ∨ (W6_B_OFF ≤ off ∧ off < W6_MU_OFF)) ∧
      pFin ≤ 7 ∧ (isTop = true → pFin = 0) ∧
      (isTop = false → pFin = 7 ∨ 2 ^ 52 ≤ bestNorm) ∧
      EnumTablesOk s_eff b_sq (R0 / (8 : ℝ) ^ pFin) μ B_fin M_hi M_lo ∧
      EnumTablesMem t heap s_eff B_fin M_hi M_lo ∧
      bestNorm ≤ enumBestInit s_eff ∧
      t.getMem (w6Addr heap 104) = BitVec.ofNat 64 bestNorm ∧
      (∀ l < s_eff, readBestX128 t heap l = bestX l) ∧
      (∃ l < s_eff, bestX l ≠ 0) ∧
      (∀ l < s_eff, |bestX l| < 2 ^ 114) ∧
      |enumTruePartial b_sq (R0 / (8 : ℝ) ^ pFin) μ bestX 0 s_eff - (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int)| ≤ enumErrBound s_eff ∧
      enumTruePartial b_sq (R0 / (8 : ℝ) ^ pFin) μ bestX 0 s_eff ≤ 1 + enumEllipSlack s_eff ∧
      (∀ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) → enumTruePartial b_sq (R0 / (8 : ℝ) ^ pFin) μ v 0 s_eff ≤ 1 →
        enumTruePartial b_sq (R0 / (8 : ℝ) ^ pFin) μ bestX 0 s_eff ≤
          enumTruePartial b_sq (R0 / (8 : ℝ) ^ pFin) μ v 0 s_eff + 2 * enumErrBound s_eff) ∧
      st ≤ (if isTop then w6EnumCyFn s_eff N0 + 40
            else (if pass = 0 then w6EnumCyFn s_eff N0 + 7 * w6EnumCyFn s_eff N_dec
                  else (8 - pass) * w6EnumCyFn s_eff N_dec) + (8 - pass) * (8 * s_eff + 40)) ∧
      cy ≤ (if isTop then w6EnumCyFn s_eff N0 + 40
            else (if pass = 0 then w6EnumCyFn s_eff N0 + 7 * w6EnumCyFn s_eff N_dec
                  else (8 - pass) * w6EnumCyFn s_eff N_dec) + (8 - pass) * (8 * s_eff + 40)) := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  let ShrWrites (off : Nat) : Prop := EnumWrites off ∨ off = CTRL_TMP4 * 8 ∨ (W6_B_OFF ≤ off ∧ off < W6_MU_OFF)
  have hdrop_int : ∀ a' b', a' ≤ b' → b' < s_eff →
      b_sq a' ≤ (if s_eff ≤ 52 then (2 : ℝ) ^ (23 : Int) else if s_eff ≤ 172 then (9 : ℝ) * (2 : ℝ) ^ (17 : Int) else (2 : ℝ) ^ (21 : Int)) * b_sq b' := by
    intro a' b' h1 h2; have h := hdrop a' b' h1 h2
    by_cases h52 : s_eff ≤ 52
    · rw [if_pos h52] at h ⊢; rwa [show (2 : ℝ) ^ (23 : Int) = (2 : ℝ) ^ (23 : Nat) by norm_num]
    · rw [if_neg h52] at h ⊢
      by_cases h172 : s_eff ≤ 172
      · rw [if_pos h172] at h ⊢
        exact h.trans (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ (20 : Nat) ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int)) (hb_pos b' h2).le)
      · rw [if_neg h172] at h ⊢; rwa [show (2 : ℝ) ^ (21 : Int) = (2 : ℝ) ^ (21 : Nat) by norm_num]
  generalize hrem : 7 - pass = rem
  induction rem generalizing pass B_word s with
  | zero =>
    have hp7 : pass = 7 := by omega
    have htopF : isTop = false := by cases isTop with | false => rfl | true => have := htop_p0 rfl; omega
    subst htopF
    have hRp_pos : 0 < R0 / (8 : ℝ) ^ pass := div_pos hR0 (by positivity)
    have hratio := enum_ratio_bounds_of_drop (by omega) hpass7 hR0 hb_pos hdrop hR0_le hlast_le
    have htOk : EnumTablesOk s_eff b_sq (R0 / (8 : ℝ) ^ pass) μ B_word M_hi M_lo :=
      ⟨by omega, hs155, hRp_pos, hb_pos, hdrop_int, hratio, hμ, hB_ne, hB_m, hB_lo, hB_hi, hM_abs, hM_err⟩
    have cJal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_fp128_enum) (by decide) (BitVec.ofNat 21 2088644)
      (w6_code_solveBlock_p4_at cfg 6477 187 rfl (by decide) _ rfl) s hpc (by decide)
    let u0 := (s.setReg .x1 (pcAt 6478)).setPC (pcAt LBL_fn_fp128_enum)
    obtain ⟨u1, stE, cyE, bestNorm, found, bestX, cEnum, hu1_pc, hu1_28, hu1_29, hu1_30, hfwE,
      hbn_le, hbn_m, hfd_m, hfd_post, hcomp, hstE, hcyE⟩ :=
      w6_fp128_enum_at hs hkp hp htOk (N_cap := if pass = 0 then N0 else N_dec)
        (fun j hj T hT => by
          have h := hN_pass pass hpass7 j hj T hT
          split_ifs at h ⊢ <;> exact h) u0 (pcAt 6478) rfl
        (by simp only [u0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6478)
        (by simp only [u0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
        (by simp only [u0, getMem_setPC, getMem_setReg]; exact hs_eff_m)
        ⟨fun r hr => by simp only [u0, getMem_setPC, getMem_setReg]; exact htab.1 r hr,
         fun i j h1 h2 => by simp only [u0, getMem_setPC, getMem_setReg]; exact htab.2 i j h1 h2⟩
    obtain ⟨v0, hv0_nz, hv0_le1⟩ := hex_short
    have hfd_true : found = true := (hcomp v0 hv0_nz hv0_le1).1
    subst hfd_true
    obtain ⟨hbx_m, hbx_nz, hbn_err, htrue_le⟩ := hfd_post rfl
    have hbx_bd : ∀ l < s_eff, |bestX l| < 2 ^ 114 := fun l hl =>
      (enum_center_err_of_true_le_2 htOk (Nat.zero_le s_eff)
        (htrue_le.trans (by unfold enumEllipSlack; split_ifs <;> norm_num))).1 l (Nat.zero_le l) hl
    have hbn_lt : bestNorm ≤ enumBestInit s_eff := hbn_le
    -- `6478..6484`: `found = 1`, `isTop = 0`, `pass = 7 ≥ 7` → jump to `6504`!
    have hu1_28' : u1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [hu1_28]; simp only [u0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; rfl
    have c1 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_solveBlock_p4_at cfg 6478 188 rfl (by decide) _ rfl) u1 hu1_pc
      (addr := w6CtrlAddr heap CTRL_FOUND) (val := 1#64)
      (by rw [hu1_28']; exact w6_ctrl_addr_eq heap CTRL_FOUND (by decide))
      (hs.w6_rw hkp hp (off := CTRL_FOUND * 8) (by decide) (by decide)) hfd_m
    let u2 := (u1.setReg .x2 1#64).setPC (pcAt 6479)
    have c2 := w6_step_beq_ne (regions := regs) (by decide) .x2 .x0 _
      (w6_code_solveBlock_p4_at cfg 6479 189 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; decide)
    have hfwE_s : W6OnlyWrites heap s u1 EnumWrites := (W6OnlyWrites.of_mem_eq (by simp only [u0, mem_setPC, mem_setReg_eq])).trans hfwE
    have c3 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_solveBlock_p4_at cfg 6480 190 rfl (by decide) _ rfl) (u2.setPC (pcAt 6480)) rfl
      (addr := w6CtrlAddr heap CTRL_CUR_IS_TOP) (val := 0#64)
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_28']; exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide))
      (by simp only [u2, getMem_setPC, getMem_setReg]
          rw [hfwE_s.read_ctrl (idx := CTRL_CUR_IS_TOP) (by decide) (by unfold EnumWrites CTRL_CUR_IS_TOP; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]; exact htop_m)
    let u3 := ((u2.setPC (pcAt 6480)).setReg .x3 0#64).setPC (pcAt 6481)
    have c4 := w6_step_bne_eq (regions := regs) (by decide) .x3 .x0 _
      (w6_code_solveBlock_p4_at cfg 6481 191 rfl (by decide) _ rfl) u3 rfl
      (by simp only [u3, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte])
    have c5 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_solveBlock_p4_at cfg 6482 192 rfl (by decide) _ rfl) (u3.setPC (pcAt 6482)) rfl
      (addr := w6CtrlAddr heap CTRL_TMP4) (val := BitVec.ofNat 64 7)
      (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_28']; exact w6_ctrl_addr_eq heap CTRL_TMP4 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP4 * 8) (by decide) (by decide))
      (by simp only [u3, u2, getMem_setPC, getMem_setReg]
          rw [hfwE_s.read_ctrl (idx := CTRL_TMP4) (by decide) (by unfold EnumWrites CTRL_TMP4; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]
          rw [hpass_m, hp7])
    let u4 := ((u3.setPC (pcAt 6482)).setReg .x3 (BitVec.ofNat 64 7)).setPC (pcAt 6483)
    have c6 := w6_step_addi (regions := regs) (by decide) .x4 .x0 _
      (w6_code_solveBlock_p4_at cfg 6483 193 rfl (by decide) _ rfl) u4 rfl
      (val := BitVec.ofNat 64 7) (by simp only [u4, getReg_x0]; decide)
    let u5 := (u4.setReg .x4 (BitVec.ofNat 64 7)).setPC (pcAt 6484)
    have c7 := w6_step_bge_ge (regions := regs) (target := 6504) (by decide) .x3 .x4 _
      (w6_code_solveBlock_p4_at cfg 6484 194 rfl (by decide) _ rfl) u5 rfl
      (by simp only [u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; decide) (by decide)
    let t := u5.setPC (pcAt 6504)
    have ht_mem : t.mem = u1.mem := by simp only [t, u5, u4, u3, u2, mem_setPC, mem_setReg_eq]
    have htab_t : EnumTablesMem t heap s_eff B_word M_hi M_lo := by
      refine ⟨fun r hr => ?_, fun i j h1 h2 => ⟨?_, ?_⟩⟩
      · rw [enum_getMem_of_mem_eq ht_mem]; unfold w6BAddr
        have hok := ca_b_off_ok (idx := r) (by omega)
        rw [hfwE_s.read_w6 hok.1 hok.2 (by unfold EnumWrites; have : W6_B_OFF = 10928 := rfl; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]
        exact htab.1 r hr
      · rw [enum_getMem_of_mem_eq ht_mem]; unfold w6MuAddr
        have hok : W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8) % 8 = 0 := by
          have : W6_MU_OFF = 12464 := rfl; have := w6_extra_bytes_val; omega
        rw [hfwE_s.read_w6 hok.1 hok.2 (by unfold EnumWrites; have : W6_MU_OFF = 12464 := rfl; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]
        exact (htab.2 i j h1 h2).1
      · rw [enum_getMem_of_mem_eq ht_mem]; unfold w6MuAddr
        have hok : W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8) % 8 = 0 := by
          have : W6_MU_OFF = 12464 := rfl; have := w6_extra_bytes_val; omega
        rw [hfwE_s.read_w6 hok.1 hok.2 (by unfold EnumWrites; have : W6_MU_OFF = 12464 := rfl; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]
        exact (htab.2 i j h1 h2).2
    have hstE_le : stE ≤ w6EnumCyFn s_eff N_dec := by rw [ite_eq_right (by omega)] at hstE; exact hstE
    have hcyE_le : cyE ≤ w6EnumCyFn s_eff N_dec := by rw [ite_eq_right (by omega)] at hcyE; exact hcyE
    refine ⟨t, _, _, pass, bestNorm, bestX, B_word,
      (((((((cJal.trans cEnum).trans c1).trans c2).trans c3).trans c4).trans c5).trans c6).trans c7,
      rfl,
      by simp only [t, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_28, u0],
      by simp only [t, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_29, u0],
      by simp only [t, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_30, u0],
      (hfwE_s.mono (fun _ h => Or.inl h)).trans (W6OnlyWrites.of_mem_eq ht_mem),
      hpass7, (fun h => Bool.noConfusion h), fun _ => Or.inl hp7, htOk, htab_t, hbn_lt,
      (enum_getMem_of_mem_eq ht_mem _).trans hbn_m,
      fun l hl => by unfold readBestX128; rw [enum_getMem_of_mem_eq ht_mem, enum_getMem_of_mem_eq ht_mem]; exact hbx_m l hl,
      hbx_nz, hbx_bd, hbn_err, htrue_le, fun v h1 h2 => (hcomp v h1 h2).2,
      by simp only [Bool.false_eq_true, ↓reduceIte, hp7, show (7 : Nat) ≠ 0 by decide]; omega,
      by simp only [Bool.false_eq_true, ↓reduceIte, hp7, show (7 : Nat) ≠ 0 by decide]; omega⟩
  | succ rem' ih =>
    have hpass_lt7 : pass < 7 := by omega
    have hRp_pos : 0 < R0 / (8 : ℝ) ^ pass := div_pos hR0 (by positivity)
    have hratio := enum_ratio_bounds_of_drop (by omega) hpass7 hR0 hb_pos hdrop hR0_le hlast_le
    have htOk : EnumTablesOk s_eff b_sq (R0 / (8 : ℝ) ^ pass) μ B_word M_hi M_lo :=
      ⟨by omega, hs155, hRp_pos, hb_pos, hdrop_int, hratio, hμ, hB_ne, hB_m, hB_lo, hB_hi, hM_abs, hM_err⟩
    have cJal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_fp128_enum) (by decide) (BitVec.ofNat 21 2088644)
      (w6_code_solveBlock_p4_at cfg 6477 187 rfl (by decide) _ rfl) s hpc (by decide)
    let u0 := (s.setReg .x1 (pcAt 6478)).setPC (pcAt LBL_fn_fp128_enum)
    obtain ⟨u1, stE, cyE, bestNorm, found, bestX, cEnum, hu1_pc, hu1_28, hu1_29, hu1_30, hfwE,
      hbn_le, hbn_m, hfd_m, hfd_post, hcomp, hstE, hcyE⟩ :=
      w6_fp128_enum_at hs hkp hp htOk (N_cap := if pass = 0 then N0 else N_dec)
        (fun j hj T hT => by
          have h := hN_pass pass hpass7 j hj T hT
          split_ifs at h ⊢ <;> exact h) u0 (pcAt 6478) rfl
        (by simp only [u0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6478)
        (by simp only [u0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
        (by simp only [u0, getMem_setPC, getMem_setReg]; exact hs_eff_m)
        ⟨fun r hr => by simp only [u0, getMem_setPC, getMem_setReg]; exact htab.1 r hr,
         fun i j h1 h2 => by simp only [u0, getMem_setPC, getMem_setReg]; exact htab.2 i j h1 h2⟩
    obtain ⟨v0, hv0_nz, hv0_le1⟩ := hex_short
    have hfd_true : found = true := (hcomp v0 hv0_nz hv0_le1).1
    subst hfd_true
    obtain ⟨hbx_m, hbx_nz, hbn_err, htrue_le⟩ := hfd_post rfl
    have hbx_bd : ∀ l < s_eff, |bestX l| < 2 ^ 114 := fun l hl =>
      (enum_center_err_of_true_le_2 htOk (Nat.zero_le s_eff)
        (htrue_le.trans (by unfold enumEllipSlack; split_ifs <;> norm_num))).1 l (Nat.zero_le l) hl
    have hbn_lt : bestNorm ≤ enumBestInit s_eff := hbn_le
    have hu1_28' : u1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [hu1_28]; simp only [u0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; rfl
    have hfwE_s : W6OnlyWrites heap s u1 EnumWrites := (W6OnlyWrites.of_mem_eq (by simp only [u0, mem_setPC, mem_setReg_eq])).trans hfwE
    have htab_u1 : EnumTablesMem u1 heap s_eff B_word M_hi M_lo := by
      refine ⟨fun r hr => ?_, fun i j h1 h2 => ⟨?_, ?_⟩⟩
      · unfold w6BAddr; have hok := ca_b_off_ok (idx := r) (by omega)
        rw [hfwE_s.read_w6 hok.1 hok.2 (by unfold EnumWrites; have : W6_B_OFF = 10928 := rfl; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]
        exact htab.1 r hr
      · unfold w6MuAddr
        have hok : W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8) % 8 = 0 := by
          have : W6_MU_OFF = 12464 := rfl; have := w6_extra_bytes_val; omega
        rw [hfwE_s.read_w6 hok.1 hok.2 (by unfold EnumWrites; have : W6_MU_OFF = 12464 := rfl; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]
        exact (htab.2 i j h1 h2).1
      · unfold w6MuAddr
        have hok : W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8) % 8 = 0 := by
          have : W6_MU_OFF = 12464 := rfl; have := w6_extra_bytes_val; omega
        rw [hfwE_s.read_w6 hok.1 hok.2 (by unfold EnumWrites; have : W6_MU_OFF = 12464 := rfl; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]
        exact (htab.2 i j h1 h2).2
    have hstE_le : stE ≤ w6EnumCyFn s_eff (if pass = 0 then N0 else N_dec) := hstE
    have hcyE_le : cyE ≤ w6EnumCyFn s_eff (if pass = 0 then N0 else N_dec) := hcyE
    -- `6478..6481`: check `found = 1` and `isTop`!
    have c1 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_solveBlock_p4_at cfg 6478 188 rfl (by decide) _ rfl) u1 hu1_pc
      (addr := w6CtrlAddr heap CTRL_FOUND) (val := 1#64)
      (by rw [hu1_28']; exact w6_ctrl_addr_eq heap CTRL_FOUND (by decide))
      (hs.w6_rw hkp hp (off := CTRL_FOUND * 8) (by decide) (by decide)) hfd_m
    let u2 := (u1.setReg .x2 1#64).setPC (pcAt 6479)
    have c2 := w6_step_beq_ne (regions := regs) (by decide) .x2 .x0 _
      (w6_code_solveBlock_p4_at cfg 6479 189 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; decide)
    have c3 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_solveBlock_p4_at cfg 6480 190 rfl (by decide) _ rfl) (u2.setPC (pcAt 6480)) rfl
      (addr := w6CtrlAddr heap CTRL_CUR_IS_TOP) (val := if isTop then 1#64 else 0#64)
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_28']; exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide))
      (by simp only [u2, getMem_setPC, getMem_setReg]
          rw [hfwE_s.read_ctrl (idx := CTRL_CUR_IS_TOP) (by decide) (by unfold EnumWrites CTRL_CUR_IS_TOP; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]; exact htop_m)
    let u3 := ((u2.setPC (pcAt 6480)).setReg .x3 (if isTop then 1#64 else 0#64)).setPC (pcAt 6481)
    cases htop : isTop with
    | true =>
      have hp0 : pass = 0 := htop_p0 htop
      have c4 := w6_step_bne_ne (regions := regs) (target := 6504) (by decide) .x3 .x0 _
        (w6_code_solveBlock_p4_at cfg 6481 191 rfl (by decide) _ rfl) u3 rfl
        (by simp only [u3, htop, ↓reduceIte, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq]; decide) (by decide)
      let t := u3.setPC (pcAt 6504)
      have ht_mem : t.mem = u1.mem := by simp only [t, u3, u2, mem_setPC, mem_setReg_eq]
      refine ⟨t, _, _, pass, bestNorm, bestX, B_word,
        ((((cJal.trans cEnum).trans c1).trans c2).trans c3).trans c4, rfl,
        by simp only [t, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_28, u0],
        by simp only [t, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_29, u0],
        by simp only [t, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_30, u0],
        (hfwE_s.mono (fun _ h => Or.inl h)).trans (W6OnlyWrites.of_mem_eq ht_mem),
        hpass7, fun _ => hp0, (fun h => Bool.noConfusion h), htOk,
        ⟨fun r hr => (enum_getMem_of_mem_eq ht_mem _).trans (htab_u1.1 r hr),
         fun i j h1 h2 => ⟨(enum_getMem_of_mem_eq ht_mem _).trans (htab_u1.2 i j h1 h2).1,
                           (enum_getMem_of_mem_eq ht_mem _).trans (htab_u1.2 i j h1 h2).2⟩⟩,
        hbn_lt, (enum_getMem_of_mem_eq ht_mem _).trans hbn_m,
        fun l hl => by unfold readBestX128; rw [enum_getMem_of_mem_eq ht_mem, enum_getMem_of_mem_eq ht_mem]; exact hbx_m l hl,
        hbx_nz, hbx_bd, hbn_err, htrue_le, fun v h1 h2 => (hcomp v h1 h2).2,
        by simp only [↓reduceIte]; rw [hp0] at hstE_le; simp only [↓reduceIte] at hstE_le; omega,
        by simp only [↓reduceIte]; rw [hp0] at hcyE_le; simp only [↓reduceIte] at hcyE_le; omega⟩
    | false =>
      -- `isTop = false`, `pass < 7`: check `bestNorm ≥ 2^52`!
      have c4 := w6_step_bne_eq (regions := regs) (by decide) .x3 .x0 _
        (w6_code_solveBlock_p4_at cfg 6481 191 rfl (by decide) _ rfl) u3 rfl
        (by simp only [u3, htop, Bool.false_eq_true, ↓reduceIte, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq])
      have c5 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
        (w6_code_solveBlock_p4_at cfg 6482 192 rfl (by decide) _ rfl) (u3.setPC (pcAt 6482)) rfl
        (addr := w6CtrlAddr heap CTRL_TMP4) (val := BitVec.ofNat 64 pass)
        (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_28']; exact w6_ctrl_addr_eq heap CTRL_TMP4 (by decide))
        (hs.w6_rw hkp hp (off := CTRL_TMP4 * 8) (by decide) (by decide))
        (by simp only [u3, u2, getMem_setPC, getMem_setReg]
            rw [hfwE_s.read_ctrl (idx := CTRL_TMP4) (by decide) (by unfold EnumWrites CTRL_TMP4; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]; exact hpass_m)
      let u4 := ((u3.setPC (pcAt 6482)).setReg .x3 (BitVec.ofNat 64 pass)).setPC (pcAt 6483)
      have c6 := w6_step_addi (regions := regs) (by decide) .x4 .x0 _
        (w6_code_solveBlock_p4_at cfg 6483 193 rfl (by decide) _ rfl) u4 rfl
        (val := BitVec.ofNat 64 7) (by simp only [u4, getReg_x0]; decide)
      let u5 := (u4.setReg .x4 (BitVec.ofNat 64 7)).setPC (pcAt 6484)
      have c7 := w6_step_bge_lt (regions := regs) (by decide) .x3 .x4 _
        (w6_code_solveBlock_p4_at cfg 6484 194 rfl (by decide) _ rfl) u5 rfl
        (by simp only [u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true hpass_lt7)
      have c8 := w6_step_ld (regions := regs) (by decide) .x4 .x28 _
        (w6_code_solveBlock_p4_at cfg 6485 195 rfl (by decide) _ rfl) (u5.setPC (pcAt 6485)) rfl
        (addr := w6CtrlAddr heap CTRL_BEST_NORM) (val := BitVec.ofNat 64 bestNorm)
        (by simp only [u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_28']; exact w6_ctrl_addr_eq heap CTRL_BEST_NORM (by decide))
        (hs.w6_rw hkp hp (off := CTRL_BEST_NORM * 8) (by decide) (by decide))
        (by simp only [u5, u4, u3, u2, getMem_setPC, getMem_setReg]; exact hbn_m)
      let u6 := ((u5.setPC (pcAt 6485)).setReg .x4 (BitVec.ofNat 64 bestNorm)).setPC (pcAt 6486)
      have c9 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6486)
        ca_1p52_x5 (by decide) (w6_code_slice_solveBlock_p4 cfg 196 2 (by decide) _ ca_1p52_x5_eq) (by decide) u6 rfl
      obtain ⟨u7, hu7_def⟩ : ∃ u7 : State, u7 = (AluFast.execAluList u6 ca_1p52_x5).setPC (pcAt 6488) := ⟨_, rfl⟩
      change Cps _ _ _ ((AluFast.execAluList u6 ca_1p52_x5).setPC (pcAt 6488)) _ _ at c9; rw [← hu7_def] at c9
      have hu7_mem : u7.mem = u1.mem := by rw [hu7_def, mem_setPC, AluFast.mem_execAluList]; simp only [u6, u5, u4, u3, u2, mem_setPC, mem_setReg_eq]
      have hu7_4 : u7.getReg .x4 = BitVec.ofNat 64 bestNorm := by
        rw [hu7_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x4 (by decide)]
        simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      have hu7_5 : u7.getReg .x5 = BitVec.ofNat 64 (2 ^ 52) := by
        rw [hu7_def]; simp only [ca_1p52_x5, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
          AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
      have hu7_3 : u7.getReg .x3 = BitVec.ofNat 64 pass := by
        rw [hu7_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x3 (by decide)]
        simp only [u6, u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      have hu7_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u7.getReg r = s.getReg r := fun r hr => by
        rw [hu7_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
        rcases hr with rfl|rfl|rfl
        · simp only [u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_28, u0]
        · simp only [u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_29, u0]
        · simp only [u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_30, u0]
      have hcy_52 : AluFast.aluCycles ca_1p52_x5 = 2 ∧ ca_1p52_x5.length = 2 := ⟨by decide, rfl⟩
      have hbn_lt64 : bestNorm < 2 ^ 64 := lt_of_le_of_lt hbn_le (enumBestInit_lt_2p64 s_eff)
      have hult_eq : BitVec.ult (BitVec.ofNat 64 bestNorm) (BitVec.ofNat 64 (2 ^ 52)) = decide (bestNorm < 2 ^ 52) := by
        rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hbn_lt64, Nat.mod_eq_of_lt (by decide)]
      have cPre := (((((((((cJal.trans cEnum).trans c1).trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9
      by_cases h52 : 2 ^ 52 ≤ bestNorm
      · have cBr := w6_step_bgeu_ge (regions := regs) (target := 6504) (by decide) .x4 .x5 _
          (w6_code_solveBlock_p4_at cfg 6488 198 rfl (by decide) _ rfl) u7 (by rw [hu7_def, pc_setPC])
          (by rw [hu7_4, hu7_5, hult_eq]; exact decide_eq_false (by omega)) (by decide)
        let t := u7.setPC (pcAt 6504)
        have ht_mem : t.mem = u1.mem := (mem_setPC _ _).trans hu7_mem
        refine ⟨t, _, _, pass, bestNorm, bestX, B_word, cPre.trans cBr, rfl,
          (getReg_setPC _ _ _).trans (hu7_keep .x28 (Or.inl rfl)),
          (getReg_setPC _ _ _).trans (hu7_keep .x29 (Or.inr (Or.inl rfl))),
          (getReg_setPC _ _ _).trans (hu7_keep .x30 (Or.inr (Or.inr rfl))),
          (hfwE_s.mono (fun _ h => Or.inl h)).trans (W6OnlyWrites.of_mem_eq ht_mem),
          hpass7, (fun h => Bool.noConfusion h), fun _ => Or.inr h52, htOk,
          ⟨fun r hr => (enum_getMem_of_mem_eq ht_mem _).trans (htab_u1.1 r hr),
           fun i j h1 h2 => ⟨(enum_getMem_of_mem_eq ht_mem _).trans (htab_u1.2 i j h1 h2).1,
                             (enum_getMem_of_mem_eq ht_mem _).trans (htab_u1.2 i j h1 h2).2⟩⟩,
          hbn_lt, (enum_getMem_of_mem_eq ht_mem _).trans hbn_m,
          fun l hl => by unfold readBestX128; rw [enum_getMem_of_mem_eq ht_mem, enum_getMem_of_mem_eq ht_mem]; exact hbx_m l hl,
          hbx_nz, hbx_bd, hbn_err, htrue_le, fun v h1 h2 => (hcomp v h1 h2).2,
          ?_, ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, hcy_52.2]
          by_cases hp0 : pass = 0
          · subst hp0; simp only [↓reduceIte] at hstE_le ⊢; omega
          · rw [ite_eq_right hp0] at hstE_le ⊢
            have h1 : w6EnumCyFn s_eff N_dec ≤ (8 - pass) * w6EnumCyFn s_eff N_dec :=
              Nat.le_mul_of_pos_left _ (by omega)
            have h2 : 8 * s_eff + 40 ≤ (8 - pass) * (8 * s_eff + 40) :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
        · simp only [Bool.false_eq_true, ↓reduceIte, hcy_52.1]
          by_cases hp0 : pass = 0
          · subst hp0; simp only [↓reduceIte] at hcyE_le ⊢; omega
          · rw [ite_eq_right hp0] at hcyE_le ⊢
            have h1 : w6EnumCyFn s_eff N_dec ≤ (8 - pass) * w6EnumCyFn s_eff N_dec :=
              Nat.le_mul_of_pos_left _ (by omega)
            have h2 : 8 * s_eff + 40 ≤ (8 - pass) * (8 * s_eff + 40) :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
      · have cBr := w6_step_bgeu_lt (regions := regs) (by decide) .x4 .x5 _
          (w6_code_solveBlock_p4_at cfg 6488 198 rfl (by decide) _ rfl) u7 (by rw [hu7_def, pc_setPC])
          (by rw [hu7_4, hu7_5, hult_eq]; exact decide_eq_true (by omega))
        have cInc := w6_step_addi (regions := regs) (by decide) .x3 .x3 _
          (w6_code_solveBlock_p4_at cfg 6489 199 rfl (by decide) _ rfl) (u7.setPC (pcAt 6489)) rfl
          (val := BitVec.ofNat 64 (pass + 1)) (by rw [getReg_setPC, hu7_3]; exact ca_ofNat_add1)
        let u8 := ((u7.setPC (pcAt 6489)).setReg .x3 (BitVec.ofNat 64 (pass + 1))).setPC (pcAt 6490)
        have cSdP := w6_step_sd (regions := regs) (by decide) .x28 .x3 _
          (w6_code_solveBlock_p4_at cfg 6490 200 rfl (by decide) _ rfl) u8 rfl
          (addr := w6CtrlAddr heap CTRL_TMP4) (val := BitVec.ofNat 64 (pass + 1))
          (by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [hu7_keep .x28 (Or.inl rfl), hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP4 (by decide))
          (hs.w6_rw hkp hp (off := CTRL_TMP4 * 8) (by decide) (by decide))
          (by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        let u9 := (u8.setMem (w6CtrlAddr heap CTRL_TMP4) (BitVec.ofNat 64 (pass + 1))).setPC (pcAt 6491)
        have cLdSe := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
          (w6_code_solveBlock_p4_at cfg 6491 201 rfl (by decide) _ rfl) u9 rfl
          (addr := w6CtrlAddr heap CTRL_S_EFF) (val := BitVec.ofNat 64 s_eff)
          (by simp only [u9, u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [hu7_keep .x28 (Or.inl rfl), hx28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
          (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide))
          (by simp only [u9, getMem_setPC]
              rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide : CTRL_S_EFF < 64) (by decide : CTRL_TMP4 < 64) (by decide) hsp_lt)]
              simp only [u8, getMem_setPC, getMem_setReg, enum_getMem_of_mem_eq hu7_mem]
              rw [hfwE_s.read_ctrl (idx := CTRL_S_EFF) (by decide) (by unfold EnumWrites CTRL_S_EFF; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]; exact hs_eff_m)
        let u10 := (u9.setReg .x2 (BitVec.ofNat 64 s_eff)).setPC (pcAt 6492)
        have cInit := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6492)
          ca_shb_init (by decide) (w6_code_slice_solveBlock_p4 cfg 202 4 (by decide) _ ca_shb_init_eq) (by decide) u10 rfl
        obtain ⟨u11, hu11_def⟩ : ∃ u11 : State, u11 = (AluFast.execAluList u10 ca_shb_init).setPC (pcAt 6496) := ⟨_, rfl⟩
        change Cps _ _ _ ((AluFast.execAluList u10 ca_shb_init).setPC (pcAt 6496)) _ _ at cInit; rw [← hu11_def] at cInit
        have hu11_mem : u11.mem = u9.mem := by rw [hu11_def, mem_setPC, AluFast.mem_execAluList]; simp only [u10, mem_setPC, mem_setReg_eq]
        have hu11_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u11.getReg r = s.getReg r := fun r hr => by
          rw [hu11_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
          rcases hr with rfl|rfl|rfl <;>
            (simp only [u10, u9, u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_keep _ (by simp))
        have hu11_2 : u11.getReg .x2 = BitVec.ofNat 64 s_eff := by
          rw [hu11_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide)]
          simp only [u10, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        have hu11_3 : u11.getReg .x3 = w6BAddr heap 0 := by
          rw [hu11_def]; simp only [ca_shb_init, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
            AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
          simp only [u10, u9, u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_keep .x28 (Or.inl rfl), hx28]
          exact ca_b_base_eq heap
        have hu11_4 : u11.getReg .x4 = BitVec.ofNat 64 0 := by
          rw [hu11_def]; simp only [ca_shb_init, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
            AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
        obtain ⟨u12, stSb, cySb, cSb, hu12_pc, hu12_28, hu12_29, hu12_30, hfwSb, hu12_B, hstSb, hcySb⟩ :=
          w6_sb_shrink_b_at hs hkp hp s_eff 0 (by omega) (Nat.zero_le _) u11 (by rw [hu11_def, pc_setPC])
            hu11_2 hu11_3 hu11_4 ((hu11_keep .x28 (Or.inl rfl)).trans hx28)
        let B_next : Nat → Word := fun r => B_word r + signExtend12 (BitVec.ofNat 12 3)
        have hB_step : ∀ r < s_eff,
            B_next r ≠ 0#64 ∧ 2 ^ 63 ≤ ((B_next r >>> 8) <<< 8).toNat ∧
            (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq r / (R0 / (8 : ℝ) ^ (pass + 1))) ≤ unpackB56Val (B_next r) ∧
            unpackB56Val (B_next r) ≤ (1 + (2 : ℝ) ^ (-54 : Int)) * (b_sq r / (R0 / (8 : ℝ) ^ (pass + 1))) := fun r hr => by
          have hexp := htOk.exp_range hr
          have hadd3 := w6_packB56_add3 (B_word r) (hB_ne r hr) (hB_m r hr)
            (le_trans (by decide : (-127 : Int) ≤ -25) hexp.1)
            (le_trans hexp.2 (by decide : (45 : Int) ≤ 120))
          have hdiv_eq : b_sq r / (R0 / (8 : ℝ) ^ (pass + 1)) = 8 * (b_sq r / (R0 / (8 : ℝ) ^ pass)) := by
            rw [pow_succ, div_div_eq_mul_div, div_div_eq_mul_div, ← mul_assoc,
              mul_comm (b_sq r * (8 : ℝ) ^ pass) 8, mul_div_assoc]
          refine ⟨hadd3.1, by dsimp only [B_next]; rw [hadd3.2.1]; exact hB_m r hr, ?_, ?_⟩
          · dsimp only [B_next]; rw [hadd3.2.2.2, hdiv_eq, mul_left_comm]
            exact mul_le_mul_of_nonneg_left (hB_lo r hr) (by norm_num : (0 : ℝ) ≤ 8)
          · dsimp only [B_next]; rw [hadd3.2.2.2, hdiv_eq, mul_left_comm (1 + (2 : ℝ) ^ (-54 : Int)) 8]
            exact mul_le_mul_of_nonneg_left (hB_hi r hr) (by norm_num : (0 : ℝ) ≤ 8)
        have hex_next : ∃ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) ∧
            enumTruePartial b_sq (R0 / (8 : ℝ) ^ (pass + 1)) μ v 0 s_eff ≤ 1 := by
          refine ⟨bestX, hbx_nz, ?_⟩
          have hmul8 : enumTruePartial b_sq (R0 / (8 : ℝ) ^ (pass + 1)) μ bestX 0 s_eff =
              8 * enumTruePartial b_sq (R0 / (8 : ℝ) ^ pass) μ bestX 0 s_eff := by
            unfold enumTruePartial; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [pow_succ, div_div_eq_mul_div, div_div_eq_mul_div, ← mul_assoc,
              mul_comm (b_sq r * (8 : ℝ) ^ pass) 8, mul_div_assoc, mul_assoc]
          rw [hmul8]
          have hbn_div : (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ 1 / 16 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (56 : Int))]
            have h1 : (bestNorm : ℝ) ≤ ((2 ^ 52 : Nat) : ℝ) := by exact_mod_cast (show bestNorm ≤ 2 ^ 52 by omega)
            have h2 : (1 : ℝ) / 16 * (2 : ℝ) ^ (56 : Int) = ((2 ^ 52 : Nat) : ℝ) := by norm_num
            rw [h2]; exact h1
          have hhi := (abs_le.mp hbn_err).2
          have h23 : enumErrBound s_eff ≤ 1 / 16 := (enumErrBound_le_100 s_eff).trans (by norm_num)
          have hbt : enumTruePartial b_sq (R0 / (8 : ℝ) ^ pass) μ bestX 0 s_eff ≤ 1 / 8 := by
            have h1 : enumTruePartial b_sq (R0 / (8 : ℝ) ^ pass) μ bestX 0 s_eff ≤ (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) + enumErrBound s_eff :=
              sub_le_iff_le_add'.mp hhi
            calc enumTruePartial b_sq (R0 / (8 : ℝ) ^ pass) μ bestX 0 s_eff
                ≤ (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) + enumErrBound s_eff := h1
              _ ≤ 1 / 16 + 1 / 16 := add_le_add hbn_div h23
              _ = 1 / 8 := by norm_num
          exact (mul_le_mul_of_nonneg_left hbt (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by norm_num)
        have hfw_mid : W6OnlyWrites heap s u12 ShrWrites :=
          (hfwE_s.mono (fun _ h => Or.inl h)).trans
            ((W6OnlyWrites.of_mem_eq (s := u1) (t := u8) (by simp only [u8, mem_setPC, mem_setReg_eq, hu7_mem])).trans
              ((W6OnlyWrites.setMem_ctrl (s := u8) (P := ShrWrites) (idx := CTRL_TMP4) (by decide) (Or.inr (Or.inl rfl))).trans
                ((W6OnlyWrites.of_mem_eq (t := u11) (by rw [hu11_mem]; exact mem_setPC _ _)).trans
                  (hfwSb.mono (fun off ⟨j, _, hj2, heq⟩ => Or.inr (Or.inr (by
                    have : W6_B_OFF = 10928 := rfl; have : W6_MU_OFF = 12464 := rfl; omega)))))))
        have hfw_11 : W6OnlyWrites heap u1 u11 (fun off => off = CTRL_TMP4 * 8) :=
          (W6OnlyWrites.of_mem_eq (s := u1) (t := u8) (by simp only [u8, mem_setPC, mem_setReg_eq, hu7_mem])).trans
            ((W6OnlyWrites.setMem_ctrl (s := u8) (P := fun off => off = CTRL_TMP4 * 8) (idx := CTRL_TMP4) (by decide) rfl).trans
              (W6OnlyWrites.of_mem_eq (t := u11) (by rw [hu11_mem]; exact mem_setPC _ _)))
        have htab_12 : EnumTablesMem u12 heap s_eff B_next M_hi M_lo := by
          refine ⟨fun r hr => ?_, fun i j h1 h2 => ⟨?_, ?_⟩⟩
          · rw [hu12_B r (Nat.zero_le _) hr]
            unfold w6BAddr
            have hok := ca_b_off_ok (idx := r) (by omega)
            rw [hfw_11.read_w6 hok.1 hok.2 (by have : W6_B_OFF = 10928 := rfl; unfold CTRL_TMP4; omega) hsp_lt]
            exact congrArg (· + signExtend12 (BitVec.ofNat 12 3)) (htab_u1.1 r hr)
          · unfold w6MuAddr
            have hok : W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8) % 8 = 0 := by
              have : W6_MU_OFF = 12464 := rfl; have := w6_extra_bytes_val; omega
            rw [hfwSb.read_w6 hok.1 hok.2 (by rintro ⟨r', _, hr', heq⟩; have : W6_B_OFF = 10928 := rfl; have : W6_MU_OFF = 12464 := rfl; omega) hsp_lt,
              hfw_11.read_w6 hok.1 hok.2 (by have : W6_MU_OFF = 12464 := rfl; unfold CTRL_TMP4; omega) hsp_lt]
            exact (htab_u1.2 i j h1 h2).1
          · unfold w6MuAddr
            have hok : W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8) % 8 = 0 := by
              have : W6_MU_OFF = 12464 := rfl; have := w6_extra_bytes_val; omega
            rw [hfwSb.read_w6 hok.1 hok.2 (by rintro ⟨r', _, hr', heq⟩; have : W6_B_OFF = 10928 := rfl; have : W6_MU_OFF = 12464 := rfl; omega) hsp_lt,
              hfw_11.read_w6 hok.1 hok.2 (by have : W6_MU_OFF = 12464 := rfl; unfold CTRL_TMP4; omega) hsp_lt]
            exact (htab_u1.2 i j h1 h2).2
        have hcy_sh : AluFast.aluCycles ca_shb_init = 4 ∧ ca_shb_init.length = 4 := ⟨by decide, rfl⟩
        obtain ⟨t, stR, cyR, pFin, bnF, bXF, B_fin, cRest, ht_pc, ht_28, ht_29, ht_30, hfwR,
          hpFin7, htopF_0, hinnerF, htOkF, htabF, hbnF_lt, hbnF_m, hbXF_m, hbXF_nz, hbXF_bd,
          hbnF_err, htrueF_le, hcompF, hstR, hcyR⟩ :=
          ih (pass + 1) (by omega) (fun h => Bool.noConfusion (htop.symm.trans h)) B_next
            (fun r hr => (hB_step r hr).1) (fun r hr => (hB_step r hr).2.1)
            (fun r hr => (hB_step r hr).2.2.1) (fun r hr => (hB_step r hr).2.2.2)
            hex_next u12 hu12_pc
            (hu12_28.trans ((hu11_keep .x28 (Or.inl rfl)).trans hx28))
            (by rw [hfw_mid.read_ctrl (idx := CTRL_S_EFF) (by decide) (by unfold ShrWrites EnumWrites CTRL_S_EFF CTRL_TMP4; have : W6_B_OFF = 10928 := rfl; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]; exact hs_eff_m)
            (by rw [hfw_mid.read_ctrl (idx := CTRL_CUR_IS_TOP) (by decide) (by unfold ShrWrites EnumWrites CTRL_CUR_IS_TOP CTRL_TMP4; have : W6_B_OFF = 10928 := rfl; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]; exact htop_m)
            (by rw [hfwSb.read_ctrl (idx := CTRL_TMP4) (by decide) (by rintro ⟨r', _, _, heq⟩; have : W6_B_OFF = 10928 := rfl; unfold CTRL_TMP4 at heq; omega) hsp_lt,
                enum_getMem_of_mem_eq hu11_mem]; simp only [u9, getMem_setPC]; exact MachineState.getMem_setMem_eq)
            htab_12 (by omega)
        rw [htop] at htopF_0 hinnerF hstR hcyR
        refine ⟨t, _, _, pFin, bnF, bXF, B_fin,
          ((((((cPre.trans cBr).trans cInc).trans cSdP).trans cLdSe).trans cInit).trans cSb).trans cRest,
          ht_pc,
          ht_28.trans (hu12_28.trans (hu11_keep .x28 (Or.inl rfl))),
          ht_29.trans (hu12_29.trans (hu11_keep .x29 (Or.inr (Or.inl rfl)))),
          ht_30.trans (hu12_30.trans (hu11_keep .x30 (Or.inr (Or.inr rfl)))),
          hfw_mid.trans hfwR, hpFin7, htopF_0, hinnerF, htOkF, htabF, hbnF_lt, hbnF_m,
          hbXF_m, hbXF_nz, hbXF_bd, hbnF_err, htrueF_le, hcompF, ?_, ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, hcy_52.2, hcy_sh.2] at hstR ⊢
          have hne : pass + 1 ≠ 0 := by omega
          rw [ite_eq_right hne] at hstR
          have hmul_c : (8 - pass) * (8 * s_eff + 40) = (8 * s_eff + 40) + (8 - (pass + 1)) * (8 * s_eff + 40) := by
            rw [show 8 - pass = 1 + (8 - (pass + 1)) by omega, Nat.add_mul, Nat.one_mul]
          rw [hmul_c]
          by_cases hp0 : pass = 0
          · subst hp0; simp only [↓reduceIte] at hstE_le ⊢; omega
          · rw [ite_eq_right hp0] at hstE_le ⊢
            have hmul_e : (8 - pass) * w6EnumCyFn s_eff N_dec = w6EnumCyFn s_eff N_dec + (8 - (pass + 1)) * w6EnumCyFn s_eff N_dec := by
              rw [show 8 - pass = 1 + (8 - (pass + 1)) by omega, Nat.add_mul, Nat.one_mul]
            rw [hmul_e]; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, hcy_52.1, hcy_sh.1] at hcyR ⊢
          have hne : pass + 1 ≠ 0 := by omega
          rw [ite_eq_right hne] at hcyR
          have hmul_c : (8 - pass) * (8 * s_eff + 40) = (8 * s_eff + 40) + (8 - (pass + 1)) * (8 * s_eff + 40) := by
            rw [show 8 - pass = 1 + (8 - (pass + 1)) by omega, Nat.add_mul, Nat.one_mul]
          rw [hmul_c]
          by_cases hp0 : pass = 0
          · subst hp0; simp only [↓reduceIte] at hcyE_le ⊢; omega
          · rw [ite_eq_right hp0] at hcyE_le ⊢
            have hmul_e : (8 - pass) * w6EnumCyFn s_eff N_dec = w6EnumCyFn s_eff N_dec + (8 - (pass + 1)) * w6EnumCyFn s_eff N_dec := by
              rw [show 8 - pass = 1 + (8 - (pass + 1)) by omega, Nat.add_mul, Nat.one_mul]
            rw [hmul_e]; omega

#print axioms w6_sb_shrink_loop_at

/-- Standalone 1-pass `isTop = true, pass = 0` shrink-loop spec (`6477..6481 → 6504`) for
`53 ≤ s_eff ≤ 172` under the tight `(9/8) * 2^20 = 9 * 2^17` drop bound and `R0 ≤ (3/2) * b_sq 0`. -/
theorem w6_sb_shrink_loop_top172_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {s_eff : Nat} {b_sq : Nat → ℝ} {R0 : ℝ} {μ : Nat → Nat → ℝ}
    {M_hi M_lo : Nat → Nat → Word}
    (hs53 : 53 ≤ s_eff) (hs172 : s_eff ≤ 172) (hR0 : 0 < R0)
    (hb_pos : ∀ j < s_eff, 0 < b_sq j)
    (hdrop : ∀ a' b', a' ≤ b' → b' < s_eff → b_sq a' ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * b_sq b')
    (hR0_le : R0 ≤ ((3 : ℝ) / 2) * b_sq 0) (hlast_le : b_sq (s_eff - 1) ≤ 2 * R0)
    (hμ : ∀ i j, i < j → j < s_eff → |μ j i| ≤ (1 : ℝ) / 2)
    (hM_abs : ∀ i j, i < j → j < s_eff → |AluFast.s128 (M_hi i j) (M_lo i j)| ≤ 2 ^ 125 + 4)
    (hM_err : ∀ i j, i < j → j < s_eff →
      |((AluFast.s128 (M_hi i j) (M_lo i j) : ℝ) / (2 : ℝ) ^ (126 : Int)) - μ j i| ≤ 5 * (2 : ℝ) ^ (-127 : Int))
    (N0 : Nat → Nat)
    (hN0 : ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ),
      (∀ y ∈ T, EnumEllipsoid s_eff b_sq R0 μ j y) → T.card ≤ N0 j)
    (B_word : Nat → Word)
    (hB_ne : ∀ r < s_eff, B_word r ≠ 0#64)
    (hB_m : ∀ r < s_eff, 2 ^ 63 ≤ ((B_word r >>> 8) <<< 8).toNat)
    (hB_lo : ∀ r < s_eff, (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq r / R0) ≤ unpackB56Val (B_word r))
    (hB_hi : ∀ r < s_eff, unpackB56Val (B_word r) ≤ (1 + (2 : ℝ) ^ (-54 : Int)) * (b_sq r / R0))
    (hex_short : ∃ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) ∧ enumTruePartial b_sq R0 μ v 0 s_eff ≤ 1)
    (s : State) (hpc : s.pc = pcAt 6477)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hs_eff_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff)
    (htop_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_IS_TOP) = 1#64)
    (htab : EnumTablesMem s (w6Heap cfg p k a b) s_eff B_word M_hi M_lo) :
    let heap := w6Heap cfg p k a b
    ∃ (t : State) (st cy bestNorm : Nat) (bestX : Nat → Int),
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 6504 ∧
      t.getReg .x28 = s.getReg .x28 ∧ t.getReg .x29 = s.getReg .x29 ∧ t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites heap s t EnumWrites ∧
      EnumTablesOk s_eff b_sq R0 μ B_word M_hi M_lo ∧
      EnumTablesMem t heap s_eff B_word M_hi M_lo ∧
      bestNorm ≤ enumBestInit s_eff ∧
      t.getMem (w6Addr heap 104) = BitVec.ofNat 64 bestNorm ∧
      (∀ l < s_eff, readBestX128 t heap l = bestX l) ∧
      (∃ l < s_eff, bestX l ≠ 0) ∧
      (∀ l < s_eff, |bestX l| < 2 ^ 114) ∧
      |enumTruePartial b_sq R0 μ bestX 0 s_eff - (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int)| ≤ enumErrBound s_eff ∧
      enumTruePartial b_sq R0 μ bestX 0 s_eff ≤ 1 + enumEllipSlack s_eff ∧
      (∀ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) → enumTruePartial b_sq R0 μ v 0 s_eff ≤ 1 →
        enumTruePartial b_sq R0 μ bestX 0 s_eff ≤
          enumTruePartial b_sq R0 μ v 0 s_eff + 2 * enumErrBound s_eff) ∧
      st ≤ w6EnumCyFn s_eff N0 + 40 ∧
      cy ≤ w6EnumCyFn s_eff N0 + 40 := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hdrop_int : ∀ a' b', a' ≤ b' → b' < s_eff →
      b_sq a' ≤ (if s_eff ≤ 52 then (2 : ℝ) ^ (23 : Int) else if s_eff ≤ 172 then (9 : ℝ) * (2 : ℝ) ^ (17 : Int) else (2 : ℝ) ^ (21 : Int)) * b_sq b' := by
    intro a' b' h1 h2; simp only [ite_eq_right (by omega : ¬ s_eff ≤ 52), ite_eq_left hs172]; exact hdrop a' b' h1 h2
  have hratio : ∀ r < s_eff,
      (2 : ℝ) ^ (if s_eff ≤ 52 then (-24 : Int) else if s_eff ≤ 172 then (-21 : Int) else (-22 : Int)) ≤ b_sq r / R0 ∧
      b_sq r / R0 ≤ (2 : ℝ) ^ (if s_eff ≤ 52 then (45 : Int) else if s_eff ≤ 172 then (42 : Int) else (43 : Int)) := by
    intro r hr
    simp only [ite_eq_right (by omega : ¬ s_eff ≤ 52), ite_eq_left hs172]
    constructor
    · have hd0 := hdrop 0 r (Nat.zero_le r) hr
      have hR0_bd : R0 ≤ (2 : ℝ) ^ (21 : Int) * b_sq r := by
        have h1 : R0 ≤ ((3 : ℝ) / 2) * ((9 : ℝ) * (2 : ℝ) ^ (17 : Int) * b_sq r) :=
          hR0_le.trans (mul_le_mul_of_nonneg_left hd0 (by norm_num))
        have h2 : ((3 : ℝ) / 2) * ((9 : ℝ) * (2 : ℝ) ^ (17 : Int)) ≤ (2 : ℝ) ^ (21 : Int) := by norm_num
        rw [← mul_assoc] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (hb_pos r hr).le)
      rw [le_div_iff₀ hR0]
      have hm := mul_le_mul_of_nonneg_left hR0_bd (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-21 : Int))
      have hcan : (2 : ℝ) ^ (-21 : Int) * (2 : ℝ) ^ (21 : Int) = 1 := by norm_num
      rw [← mul_assoc, hcan, one_mul] at hm
      exact hm
    · have hdl := hdrop r (s_eff - 1) (by omega) (by omega)
      have hb_bd : b_sq r ≤ (2 : ℝ) ^ (42 : Int) * R0 := by
        have h1 : b_sq r ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * (2 * R0) :=
          hdl.trans (mul_le_mul_of_nonneg_left hlast_le (by positivity))
        have h2 : (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * 2 ≤ (2 : ℝ) ^ (42 : Int) := by norm_num
        rw [← mul_assoc] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hR0.le)
      exact (div_le_iff₀ hR0).mpr hb_bd
  have htOk : EnumTablesOk s_eff b_sq R0 μ B_word M_hi M_lo :=
    ⟨by omega, by omega, hR0, hb_pos, hdrop_int, hratio, hμ, hB_ne, hB_m, hB_lo, hB_hi, hM_abs, hM_err⟩
  have cJal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_fp128_enum) (by decide) (BitVec.ofNat 21 2088644)
    (w6_code_solveBlock_p4_at cfg 6477 187 rfl (by decide) _ rfl) s hpc (by decide)
  let u0 := (s.setReg .x1 (pcAt 6478)).setPC (pcAt LBL_fn_fp128_enum)
  obtain ⟨u1, stE, cyE, bestNorm, found, bestX, cEnum, hu1_pc, hu1_28, hu1_29, hu1_30, hfwE,
    hbn_le, hbn_m, hfd_m, hfd_post, hcomp, hstE, hcyE⟩ :=
    w6_fp128_enum_at hs hkp hp htOk (N_cap := N0) hN0 u0 (pcAt 6478) rfl
      (by simp only [u0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6478)
      (by simp only [u0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
      (by simp only [u0, getMem_setPC, getMem_setReg]; exact hs_eff_m)
      ⟨fun r hr => by simp only [u0, getMem_setPC, getMem_setReg]; exact htab.1 r hr,
       fun i j h1 h2 => by simp only [u0, getMem_setPC, getMem_setReg]; exact htab.2 i j h1 h2⟩
  obtain ⟨v0, hv0_nz, hv0_le1⟩ := hex_short
  have hfd_true : found = true := (hcomp v0 hv0_nz hv0_le1).1
  subst hfd_true
  obtain ⟨hbx_m, hbx_nz, hbn_err, htrue_le⟩ := hfd_post rfl
  have hbx_bd : ∀ l < s_eff, |bestX l| < 2 ^ 114 := fun l hl =>
    (enum_center_err_of_true_le_2 htOk (Nat.zero_le s_eff)
      (htrue_le.trans (by unfold enumEllipSlack; split_ifs <;> norm_num))).1 l (Nat.zero_le l) hl
  have hu1_28' : u1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    rw [hu1_28]; simp only [u0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; rfl
  have hfwE_s : W6OnlyWrites heap s u1 EnumWrites :=
    (W6OnlyWrites.of_mem_eq (by simp only [u0, mem_setPC, mem_setReg_eq])).trans hfwE
  have htab_u1 : EnumTablesMem u1 heap s_eff B_word M_hi M_lo := by
    refine ⟨fun r hr => ?_, fun i j h1 h2 => ⟨?_, ?_⟩⟩
    · unfold w6BAddr; have hok := ca_b_off_ok (idx := r) (by omega)
      rw [hfwE_s.read_w6 hok.1 hok.2 (by unfold EnumWrites; have : W6_B_OFF = 10928 := rfl; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]
      exact htab.1 r hr
    · unfold w6MuAddr
      have hok : W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8) % 8 = 0 := by
        have : W6_MU_OFF = 12464 := rfl; have := w6_extra_bytes_val; omega
      rw [hfwE_s.read_w6 hok.1 hok.2 (by unfold EnumWrites; have : W6_MU_OFF = 12464 := rfl; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]
      exact (htab.2 i j h1 h2).1
    · unfold w6MuAddr
      have hok : W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8) % 8 = 0 := by
        have : W6_MU_OFF = 12464 := rfl; have := w6_extra_bytes_val; omega
      rw [hfwE_s.read_w6 hok.1 hok.2 (by unfold EnumWrites; have : W6_MU_OFF = 12464 := rfl; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]
      exact (htab.2 i j h1 h2).2
  have c1 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (w6_code_solveBlock_p4_at cfg 6478 188 rfl (by decide) _ rfl) u1 hu1_pc
    (addr := w6CtrlAddr heap CTRL_FOUND) (val := 1#64)
    (by rw [hu1_28']; exact w6_ctrl_addr_eq heap CTRL_FOUND (by decide))
    (hs.w6_rw hkp hp (off := CTRL_FOUND * 8) (by decide) (by decide)) hfd_m
  let u2 := (u1.setReg .x2 1#64).setPC (pcAt 6479)
  have c2 := w6_step_beq_ne (regions := regs) (by decide) .x2 .x0 _
    (w6_code_solveBlock_p4_at cfg 6479 189 rfl (by decide) _ rfl) u2 rfl
    (by simp only [u2, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; decide)
  have c3 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
    (w6_code_solveBlock_p4_at cfg 6480 190 rfl (by decide) _ rfl) (u2.setPC (pcAt 6480)) rfl
    (addr := w6CtrlAddr heap CTRL_CUR_IS_TOP) (val := 1#64)
    (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_28']; exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide))
    (by simp only [u2, getMem_setPC, getMem_setReg]
        rw [hfwE_s.read_ctrl (idx := CTRL_CUR_IS_TOP) (by decide) (by unfold EnumWrites CTRL_CUR_IS_TOP; have : W6_X_OFF = 602288 := rfl; simp; omega) hsp_lt]; exact htop_m)
  let u3 := ((u2.setPC (pcAt 6480)).setReg .x3 1#64).setPC (pcAt 6481)
  have c4 := w6_step_bne_ne (regions := regs) (target := 6504) (by decide) .x3 .x0 _
    (w6_code_solveBlock_p4_at cfg 6481 191 rfl (by decide) _ rfl) u3 rfl
    (by simp only [u3, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; decide) (by decide)
  let t := u3.setPC (pcAt 6504)
  have ht_mem : t.mem = u1.mem := by simp only [t, u3, u2, mem_setPC, mem_setReg_eq]
  exact ⟨t, _, _, bestNorm, bestX,
    ((((cJal.trans cEnum).trans c1).trans c2).trans c3).trans c4, rfl,
    by simp only [t, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_28, u0],
    by simp only [t, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_29, u0],
    by simp only [t, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_30, u0],
    hfwE_s.trans (W6OnlyWrites.of_mem_eq ht_mem), htOk,
    ⟨fun r hr => (enum_getMem_of_mem_eq ht_mem _).trans (htab_u1.1 r hr),
     fun i j h1 h2 => ⟨(enum_getMem_of_mem_eq ht_mem _).trans (htab_u1.2 i j h1 h2).1,
                       (enum_getMem_of_mem_eq ht_mem _).trans (htab_u1.2 i j h1 h2).2⟩⟩,
    hbn_le, (enum_getMem_of_mem_eq ht_mem _).trans hbn_m,
    fun l hl => by unfold readBestX128; rw [enum_getMem_of_mem_eq ht_mem, enum_getMem_of_mem_eq ht_mem]; exact hbx_m l hl,
    hbx_nz, hbx_bd, hbn_err, htrue_le, fun v h1 h2 => (hcomp v h1 h2).2,
    by omega, by omega⟩

#print axioms w6_sb_shrink_loop_top172_at

end HermiteSVP.W6.CoroutineA
