import Submission.W6.W6ExecPrepBase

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

/-! ## Section 5: `w6_prep_taildrop_loop_at` (`4102 → 4155`) -/

private abbrev sp_2_8 : List Instr := [.LUI .x3 (BitVec.ofNat 20 69), .ADDI .x3 .x3 (BitVec.ofNat 12 2584), .MUL .x2 .x2 .x3, .LUI .x3 (BitVec.ofNat 20 17606), .ADDI .x3 .x3 (BitVec.ofNat 12 3328), .SLLI .x3 .x3 (BitVec.ofNat 6 12), .ADD .x10 .x29 .x3, .ADD .x10 .x10 .x2]
private abbrev sp_11_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 1280), .ADD .x3 .x28 .x3]
private abbrev sp_17_2 : List Instr := [.LUI .x2 (BitVec.ofNat 20 244141), .ADDI .x2 .x2 (BitVec.ofNat 12 2560)]
private abbrev sp_88_9 : List Instr := [.ADD .x4 .x4 .x2, .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x4 .x5, .LUI .x5 (BitVec.ofNat 20 17606), .ADDI .x5 .x5 (BitVec.ofNat 12 3328), .SLLI .x5 .x5 (BitVec.ofNat 6 12), .ADD .x10 .x29 .x5, .ADD .x10 .x10 .x4]
private abbrev sp_99_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
private abbrev sp_106_3 : List Instr := [.LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .SUB .x10 .x10 .x5]
private abbrev sp_110_6 : List Instr := [.ADDI .x14 .x11 (BitVec.ofNat 12 0), .ADDI .x15 .x12 (BitVec.ofNat 12 0), .ADDI .x4 .x13 (BitVec.ofNat 12 0), .ADDI .x13 .x10 (BitVec.ofNat 12 0), .ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
private abbrev sp_126_2 : List Instr := [.SLLI .x10 .x10 (BitVec.ofNat 6 1), .ADDI .x11 .x11 (BitVec.ofNat 12 4095)]
private abbrev sp_142_10 : List Instr := [.ADD .x4 .x4 .x2, .ADDI .x4 .x4 (BitVec.ofNat 12 1), .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x4 .x5, .LUI .x5 (BitVec.ofNat 20 17606), .ADDI .x5 .x5 (BitVec.ofNat 12 3328), .SLLI .x5 .x5 (BitVec.ofNat 6 12), .ADD .x10 .x29 .x5, .ADD .x10 .x10 .x4]
private abbrev sp_154_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
private abbrev sp_161_3 : List Instr := [.LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .SUB .x10 .x10 .x5]
private abbrev sp_165_6 : List Instr := [.ADDI .x14 .x11 (BitVec.ofNat 12 0), .ADDI .x15 .x12 (BitVec.ofNat 12 0), .ADDI .x4 .x13 (BitVec.ofNat 12 0), .ADDI .x13 .x10 (BitVec.ofNat 12 0), .ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
private abbrev sp_181_5 : List Instr := [.SLLI .x10 .x10 (BitVec.ofNat 6 1), .SRLI .x6 .x11 (BitVec.ofNat 6 63), .OR .x10 .x10 .x6, .SLLI .x11 .x11 (BitVec.ofNat 6 1), .ADDI .x5 .x5 (BitVec.ofNat 12 4095)]
private abbrev sp_191_2 : List Instr := [.ADDI .x14 .x0 (BitVec.ofNat 12 0), .ADDI .x15 .x0 (BitVec.ofNat 12 0)]
private abbrev sp_196_2 : List Instr := [.SLLI .x10 .x10 (BitVec.ofNat 6 1), .ADDI .x5 .x5 (BitVec.ofNat 12 4095)]
private abbrev sp_206_5 : List Instr := [.SRLI .x10 .x10 (BitVec.ofNat 6 8), .SLLI .x10 .x10 (BitVec.ofNat 6 8), .ADDI .x5 .x5 (BitVec.ofNat 12 128), .ANDI .x5 .x5 (BitVec.ofNat 12 255), .OR .x10 .x10 .x5]
private abbrev sp_212_5 : List Instr := [.SLLI .x2 .x2 (BitVec.ofNat 6 3), .LUI .x3 (BitVec.ofNat 20 3), .ADDI .x3 .x3 (BitVec.ofNat 12 2736), .ADD .x3 .x28 .x3, .ADD .x3 .x3 .x2]
private abbrev sp_227_10 : List Instr := [.ADD .x4 .x4 .x2, .ADDI .x4 .x4 (BitVec.ofNat 12 1), .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x4 .x5, .LUI .x5 (BitVec.ofNat 20 17606), .ADDI .x5 .x5 (BitVec.ofNat 12 3328), .SLLI .x5 .x5 (BitVec.ofNat 6 12), .ADD .x10 .x29 .x5, .ADD .x10 .x10 .x4]
private abbrev sp_238_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
private abbrev sp_253_10 : List Instr := [.ADD .x6 .x4 .x6, .SLLI .x5 .x5 (BitVec.ofNat 6 10), .ADD .x5 .x5 .x6, .LUI .x6 (BitVec.ofNat 20 69), .ADDI .x6 .x6 (BitVec.ofNat 12 2584), .MUL .x5 .x5 .x6, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672), .ADD .x10 .x29 .x6, .ADD .x10 .x10 .x5]
private abbrev sp_266_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 1312), .ADD .x3 .x28 .x3]
private abbrev sp_278_2 : List Instr := [.SUB .x6 .x0 .x5, .ADDI .x7 .x0 (BitVec.ofNat 12 128)]
private abbrev sp_283_3 : List Instr := [.ADDI .x6 .x6 (BitVec.ofNat 12 4032), .SRL .x11 .x10 .x6, .ADDI .x10 .x0 (BitVec.ofNat 12 0)]
private abbrev sp_287_6 : List Instr := [.ADDI .x7 .x0 (BitVec.ofNat 12 64), .SUB .x7 .x7 .x6, .SRL .x11 .x11 .x6, .SLL .x8 .x10 .x7, .OR .x11 .x11 .x8, .SRL .x10 .x10 .x6]
private abbrev sp_303_4 : List Instr := [.SLTU .x7 .x0 .x11, .SUB .x11 .x0 .x11, .SUB .x10 .x0 .x10, .SUB .x10 .x10 .x7]
private abbrev sp_308_2 : List Instr := [.ADDI .x10 .x0 (BitVec.ofNat 12 0), .ADDI .x11 .x0 (BitVec.ofNat 12 0)]
private abbrev sp_311_2 : List Instr := [.ADDI .x3 .x0 (BitVec.ofNat 12 192), .MUL .x2 .x2 .x3]
private abbrev sp_314_6 : List Instr := [.ADD .x2 .x2 .x3, .SLLI .x2 .x2 (BitVec.ofNat 6 4), .LUI .x3 (BitVec.ofNat 20 3), .ADDI .x3 .x3 (BitVec.ofNat 12 176), .ADD .x3 .x28 .x3, .ADD .x3 .x3 .x2]

private theorem getMem_of_mem_eq {s1 s2 : State} (h : s1.mem = s2.mem) (a : Word) :
    s1.getMem a = s2.getMem a := by
  simp only [MachineState.getMem, h]

private theorem setMem_setReg_comm (s : State) (a v : Word) (r : Reg) (x : Word) :
    (s.setMem a v).setReg r x = (s.setReg r x).setMem a v := by
  cases s; cases r <;> rfl

private theorem w6_det_ptr_sub_stride (heap idx : Nat) (hidx : idx + 1 ≤ 1024) :
    let stride : Word := ((BitVec.ofNat 20 69).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2584)
    (CellLayout64.Cell.mk .determinant (idx + 1)).pointer heap - stride =
      (CellLayout64.Cell.mk .determinant idx).pointer heap := by
  intro stride
  have hs : stride = BitVec.ofNat 64 281112 := by decide
  rw [hs]
  unfold CellLayout64.Cell.pointer CellLayout64.Cell.offset
  have hds : CellLayout64.Kind.determinant.stride = 281112 := by decide
  rw [hds]
  have hdiff : heap + (CellLayout64.Kind.determinant.base + 281112 * (idx + 1)) + 16 =
      (heap + (CellLayout64.Kind.determinant.base + 281112 * idx) + 16) + 281112 := by omega
  rw [hdiff, BitVec.ofNat_add, add_sub_cancel_right]

private theorem td_body_st_le {a b c d : Nat} (ha : a ≤ 451) (hb : b ≤ 451) (hc : c ≤ 4201) (hd : d ≤ 3) :
    ((((13 + 1 + a + 6) + (1 + 3 + b)) + (6 + 6 + c)) + (1 + 1 + d)) + 2 ≤ 5280 := by omega

private theorem td_body_cy_le {a b c d : Nat} (ha : a ≤ 451) (hb : b ≤ 451) (hc : c ≤ 4201) (hd : d ≤ 3) :
    ((((14 + 1 + a + 6) + (1 + 3 + b)) + (6 + 6 + c)) + (1 + 1 + d)) + 2 ≤ 5280 := by omega

/-- Straight-line iteration body of `prep_taildrop_loop` (`4102 → 4148`, `m ≥ 1`):
computes normalized `(bm, be)` for `D_{pos+m+1} / D_{pos+m}` and loads `(R_exp, R_man)`.
Extracted so `w6_prep_taildrop_loop_at`'s 4-way branch sees opaque `(u9, stP, cyP, bm, be)`. -/
private theorem w6_prep_td_body_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (pos s_len : Nat) (hs160 : s_len ≤ 180) (hpos_s : pos + s_len ≤ 1024)
    (values : Heap) (hD_pos : ∀ r ≤ s_len, 0 < values (CellLayout64.Cell.mk .determinant (pos + r)))
    (R_man R_exp : Word) (hRm : 2 ^ 63 ≤ R_man.toNat) (hRe : |R_exp.toInt| ≤ 2 ^ 29)
    (m : Nat) (hge1 : 1 ≤ m) (hse2 : m + 1 ≤ s_len)
    (s : State) (hpc : s.pc = pcAt 4102)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hpos_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hrm_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_MAN) = R_man)
    (hre_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_EXP) = R_exp)
    (hse_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 (m + 1)) :
    ∃ u9 stP cyP bm be,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s u9 stP cyP ∧
      u9.pc = pcAt 4148 ∧
      u9.getReg .x2 = R_exp ∧
      u9.getReg .x3 = R_man ∧
      u9.getReg .x10 = bm ∧
      u9.getReg .x11 = be ∧
      u9.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      u9.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      u9.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites (w6Heap cfg p k a b) s u9 PrepTDWrites ∧
      u9.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 (m + 1) ∧
      2 ^ 63 ≤ bm.toNat ∧
      (1 - (2 : ℝ) ^ (-61 : Int)) *
        ((values (CellLayout64.Cell.mk .determinant (pos + (m + 1))) : ℝ) /
         (values (CellLayout64.Cell.mk .determinant (pos + m)) : ℝ)) ≤ f64Val bm be ∧
      f64Val bm be ≤ (1 + (2 : ℝ) ^ (-159 : Int)) *
        ((values (CellLayout64.Cell.mk .determinant (pos + (m + 1))) : ℝ) /
         (values (CellLayout64.Cell.mk .determinant (pos + m)) : ℝ)) ∧
      stP ≤ 5280 ∧ cyP ≤ 5280 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (w6_code_fp128Prep_at cfg 4102 84 rfl (by decide) _ rfl) s hpc
    (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
    (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide)) hse_m
  let s01 := (s.setReg .x2 (BitVec.ofNat 64 (m + 1))).setPC (pcAt 4103)
  have c1 := w6_step_addi (regions := regs) (by decide) .x3 .x0 _
    (w6_code_fp128Prep_at cfg 4103 85 rfl (by decide) _ rfl) s01 rfl (val := 1#64)
    (by rw [getReg_setPC, getReg_x0]; decide)
  let s02 := (s01.setReg .x3 1#64).setPC (pcAt 4104)
  have hlt_1m : BitVec.slt 1#64 (BitVec.ofNat 64 (m + 1)) = true := by
    rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    have h1n : (1#64 : Word).toNat = 1 := rfl
    have hmn : (BitVec.ofNat 64 (m + 1)).toNat = m + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ 64)]
    rw [h1n, hmn, if_pos (by decide), if_pos (by omega)]; omega
  have c2 := w6_step_bge_lt (regions := regs) (by decide) .x3 .x2 _
    (w6_code_fp128Prep_at cfg 4104 86 rfl (by decide) _ rfl) s02 rfl
    (by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hlt_1m)
  let s03 := s02.setPC (pcAt 4105)
  have c3 := w6_step_ld (regions := regs) (by decide) .x4 .x28 _
    (w6_code_fp128Prep_at cfg 4105 87 rfl (by decide) _ rfl) s03 rfl
    (by simp only [s03, s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide))
    (by simp only [s03, s02, s01, getMem_setPC, getMem_setReg]; exact hpos_m)
  let s04 := (s03.setReg .x4 (BitVec.ofNat 64 pos)).setPC (pcAt 4106)
  have c4 := w6_cps_alu_slice (regions := regs) sp_88_9 (by decide)
    (w6_code_slice_fp128Prep cfg 88 9 (by decide) sp_88_9 sp_88_9_eq) (by decide) s04 rfl
  let ptrHi := (CellLayout64.Cell.mk .determinant (pos + (m + 1))).pointer heap
  let ptrLo := (CellLayout64.Cell.mk .determinant (pos + m)).pointer heap
  let u0 := (execAluList (((s.setReg .x2 (BitVec.ofNat 64 (m + 1))).setReg .x3 1#64).setReg .x4 (BitVec.ofNat 64 pos)) sp_88_9).setPC (pcAt 4115)
  have c_u0 : Cps (w6Image cfg) regs s u0 13 14 :=
    cps_finish ((((c0.trans c1).trans c2).trans c3).trans c4)
      (by simp only [u0, s04, s03, s02, s01, setPC_setReg_comm, setPC_overwrite, execAluList_setPC_comm]; try rfl) rfl rfl
  have hu0_mem : u0.mem = s.mem := by simp only [u0, mem_setPC, mem_execAluList, mem_setReg]
  have hu0_28 : u0.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx28
  have hu0_29 : u0.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx29
  have hu0_30 : u0.getReg .x30 = s.getReg .x30 := by
    simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
  have hu0_10 : u0.getReg .x10 = ptrHi := by
    simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hx29, ← BitVec.ofNat_add]
    exact w6_det_ptr_eq heap (pos + (m + 1)) (by omega)
  have c5 := w6_step_sd (regions := regs) (by decide) .x28 .x10 _
    (w6_code_fp128Prep_at cfg 4115 97 rfl (by decide) _ rfl) u0 rfl
    (addr := w6CtrlAddr heap CTRL_TMP1) (val := ptrHi)
    (by rw [hu0_28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
    (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide)) hu0_10
  let u01 := (u0.setMem (w6CtrlAddr heap CTRL_TMP1) ptrHi).setPC (pcAt 4116)
  have hfw1 : W6OnlyWrites heap s u01 PrepTDWrites :=
    (W6OnlyWrites.of_mem_eq hu0_mem).trans ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP1) (by decide) (by decide)).trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _)))
  -- Extract `D_{pos + m + 1}` (`4116`)
  obtain ⟨u1, st1, cy1, cExt1, hu1_pc, hu1_mem, hu1_keep, hu1_val, hst1, hcy1⟩ :=
    w6_jal_extract_cell_at hs hkp hp (callerIdx := 4116) (by decide) (BitVec.ofNat 21 2096124)
      (w6_code_fp128Prep_at cfg 4116 98 rfl (by decide) _ rfl) (by decide)
      (CellLayout64.Cell.mk .determinant (pos + (m + 1))) (by change pos + (m + 1) < 1025; omega)
      (by show CellLayout64.Kind.determinant.capacity ≤ 2 ^ 20; decide) values u01 rfl (by simp only [u01, getReg_setPC, getReg_setMem]; exact hu0_10)
      (hfw1.realizes hreal hsp)
  have hDhi_pos : 0 < values (CellLayout64.Cell.mk .determinant (pos + (m + 1))) := hD_pos (m + 1) hse2
  rw [if_neg (by omega)] at hu1_val
  obtain ⟨hn2, hen, _, hNhi_lo, hNhi_hi⟩ := hu1_val
  have hDhi_nat : (((values (CellLayout64.Cell.mk .determinant (pos + (m + 1)))).natAbs : Nat) : ℝ) =
      (values (CellLayout64.Cell.mk .determinant (pos + (m + 1))) : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ values (CellLayout64.Cell.mk .determinant (pos + (m + 1))))]
  rw [hDhi_nat] at hNhi_lo hNhi_hi
  let n2 := u1.getReg .x10; let n1 := u1.getReg .x11; let n0 := u1.getReg .x12; let en := u1.getReg .x13
  have hfw2 : W6OnlyWrites heap s u1 PrepTDWrites := hfw1.trans (W6OnlyWrites.of_mem_eq hu1_mem)
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (hu1_keep .x28 (Or.inl rfl)).trans (by simp only [u01, getReg_setPC, getReg_setMem]; exact hu0_28)
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 heap := (hu1_keep .x29 (Or.inr (Or.inl rfl))).trans (by simp only [u01, getReg_setPC, getReg_setMem]; exact hu0_29)
  have hu1_30 : u1.getReg .x30 = s.getReg .x30 := (hu1_keep .x30 (Or.inr (Or.inr rfl))).trans (by simp only [u01, getReg_setPC, getReg_setMem]; exact hu0_30)
  -- Save `t192_B` (`4117..4122`), load `ptrHi`, subtract stride -> `ptrLo`, extract `D_{pos + m}` (`4127`)
  have c6 := w6_cps_alu_slice (regions := regs) sp_99_2 (by decide)
    (w6_code_slice_fp128Prep cfg 99 2 (by decide) sp_99_2 sp_99_2_eq) (by decide) u1 hu1_pc
  let u2 := (execAluList u1 sp_99_2).setPC (pcAt 4119)
  have hu2_x3 : u2.getReg .x3 = BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 1312) := by
    simp only [u2, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu1_28]; simp
  have hu2_r : ∀ reg, reg ≠ .x3 → u2.getReg reg = u1.getReg reg := fun reg hne => by
    simp only [u2, getReg_setPC]; exact getReg_execAluList_not_mem u1 sp_99_2 reg (by simp [aluDestReg, hne])
  have c7 := w6_step_sd (regions := regs) (by decide) .x3 .x10 _
    (w6_code_fp128Prep_at cfg 4119 101 rfl (by decide) _ rfl) u2 rfl
    (addr := w6Addr heap 1312) (val := n2)
    (by rw [hu2_x3]; exact w6_t192_addr_eq heap 1312 0 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1312) (by decide) (by decide)) (hu2_r .x10 (by decide))
  let u21 := (u2.setMem (w6Addr heap 1312) n2).setPC (pcAt 4120)
  have c8 := w6_step_sd (regions := regs) (by decide) .x3 .x11 _
    (w6_code_fp128Prep_at cfg 4120 102 rfl (by decide) _ rfl) u21 rfl
    (addr := w6Addr heap 1320) (val := n1)
    (by simp only [u21, getReg_setPC, getReg_setMem, hu2_x3]; exact w6_t192_addr_eq heap 1312 1 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1320) (by decide) (by decide)) (by simp only [u21, getReg_setPC, getReg_setMem]; exact hu2_r .x11 (by decide))
  let u22 := (u21.setMem (w6Addr heap 1320) n1).setPC (pcAt 4121)
  have c9 := w6_step_sd (regions := regs) (by decide) .x3 .x12 _
    (w6_code_fp128Prep_at cfg 4121 103 rfl (by decide) _ rfl) u22 rfl
    (addr := w6Addr heap 1328) (val := n0)
    (by simp only [u22, u21, getReg_setPC, getReg_setMem, hu2_x3]; exact w6_t192_addr_eq heap 1312 2 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1328) (by decide) (by decide)) (by simp only [u22, u21, getReg_setPC, getReg_setMem]; exact hu2_r .x12 (by decide))
  let u23 := (u22.setMem (w6Addr heap 1328) n0).setPC (pcAt 4122)
  have c10 := w6_step_sd (regions := regs) (by decide) .x3 .x13 _
    (w6_code_fp128Prep_at cfg 4122 104 rfl (by decide) _ rfl) u23 rfl
    (addr := w6Addr heap 1336) (val := en)
    (by simp only [u23, u22, u21, getReg_setPC, getReg_setMem, hu2_x3]; exact w6_t192_addr_eq heap 1312 3 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1336) (by decide) (by decide)) (by simp only [u23, u22, u21, getReg_setPC, getReg_setMem]; exact hu2_r .x13 (by decide))
  let u3 := ((((u2.setMem (w6Addr heap 1312) n2).setMem (w6Addr heap 1320) n1).setMem (w6Addr heap 1328) n0).setMem (w6Addr heap 1336) en).setPC (pcAt 4123)
  have c_u3 : Cps (w6Image cfg) regs u1 u3 6 6 :=
    cps_finish ((((c6.trans c7).trans c8).trans c9).trans c10)
      (by simp only [u3, u23, u22, u21, setPC_setMem_comm, setPC_overwrite]; try rfl) rfl rfl
  have hfw3 : W6OnlyWrites heap s u3 PrepTDWrites := by
    have hm2 : u2.mem = u1.mem := by simp only [u2, mem_setPC, mem_execAluList]
    exact ((((hfw2.trans (W6OnlyWrites.of_mem_eq hm2)).trans
      (W6OnlyWrites.setMem_w6 (by decide) (by decide) (by decide))).trans
      (W6OnlyWrites.setMem_w6 (by decide) (by decide) (by decide))).trans
      (W6OnlyWrites.setMem_w6 (by decide) (by decide) (by decide))).trans
      ((W6OnlyWrites.setMem_w6 (by decide) (by decide) (by decide)).trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _)))
  have hu3_tmp1 : u3.getMem (w6CtrlAddr heap CTRL_TMP1) = ptrHi := by
    simp only [u3, getMem_setPC, w6CtrlAddr_eq]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
    rw [← w6CtrlAddr_eq, getMem_of_mem_eq (by simp only [u2, mem_setPC, mem_execAluList] : u2.mem = u1.mem) _,
      getMem_of_mem_eq hu1_mem _]
    simp only [u01, getMem_setPC]; exact MachineState.getMem_setMem_eq
  have c11 := w6_step_ld (regions := regs) (by decide) .x10 .x28 _
    (w6_code_fp128Prep_at cfg 4123 105 rfl (by decide) _ rfl) u3 rfl
    (by simp only [u3, getReg_setPC, getReg_setMem, hu2_r .x28 (by decide), hu1_28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
    (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide)) hu3_tmp1
  let u31 := (u3.setReg .x10 ptrHi).setPC (pcAt 4124)
  have c12 := w6_cps_alu_slice (regions := regs) sp_106_3 (by decide)
    (w6_code_slice_fp128Prep cfg 106 3 (by decide) sp_106_3 sp_106_3_eq) (by decide) u31 rfl
  let u32 := (execAluList u31 sp_106_3).setPC (pcAt 4127)
  -- Extract `D_{pos + m}` (`4127`)
  obtain ⟨u4, st4, cy4, cExt2, hu4_pc, hu4_mem, hu4_keep, hu4_val, hst4, hcy4⟩ :=
    w6_jal_extract_cell_at hs hkp hp (callerIdx := 4127) (by decide) (BitVec.ofNat 21 2096080)
      (w6_code_fp128Prep_at cfg 4127 109 rfl (by decide) _ rfl) (by decide)
      (CellLayout64.Cell.mk .determinant (pos + m)) (by change pos + m < 1025; omega)
      (by show CellLayout64.Kind.determinant.capacity ≤ 2 ^ 20; decide) values u32 rfl
      (by
        simp only [u32, u31, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
        exact w6_det_ptr_sub_stride heap (pos + m) (by omega))
      (realizes_of_memory (hfw3.realizes hreal hsp) (by simp only [u32, u31, mem_setPC, mem_execAluList, mem_setReg_eq]))
  have hDlo_pos : 0 < values (CellLayout64.Cell.mk .determinant (pos + m)) := hD_pos m (by omega)
  rw [if_neg (by omega)] at hu4_val
  obtain ⟨hd2, hed, _, hDlo_lo, hDlo_hi⟩ := hu4_val
  have hDlo_nat : (((values (CellLayout64.Cell.mk .determinant (pos + m))).natAbs : Nat) : ℝ) =
      (values (CellLayout64.Cell.mk .determinant (pos + m)) : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ values (CellLayout64.Cell.mk .determinant (pos + m)))]
  rw [hDlo_nat] at hDlo_lo hDlo_hi
  let d2 := u4.getReg .x10; let d1 := u4.getReg .x11; let d0 := u4.getReg .x12; let ed := u4.getReg .x13
  have hu4_mem_u3 : u4.mem = u3.mem := by rw [hu4_mem]; simp only [u32, u31, mem_setPC, mem_execAluList, mem_setReg_eq]
  have hfw4 : W6OnlyWrites heap s u4 PrepTDWrites := hfw3.trans (W6OnlyWrites.of_mem_eq hu4_mem_u3)
  have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    rw [hu4_keep .x28 (Or.inl rfl)]; simp only [u32, u31, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, u3, getReg_setMem, hu2_r .x28 (by decide), hu1_28]
  have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [hu4_keep .x29 (Or.inr (Or.inl rfl))]; simp only [u32, u31, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, u3, getReg_setMem, hu2_r .x29 (by decide), hu1_29]
  have hu4_30 : u4.getReg .x30 = s.getReg .x30 := by
    rw [hu4_keep .x30 (Or.inr (Or.inr rfl))]; simp only [u32, u31, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, u3, getReg_setMem, hu2_r .x30 (by decide), hu1_30]
  -- Move args + load `t192_B` + `div192_to_128` (`4128..4140`)
  have c13 := w6_cps_alu_slice (regions := regs) sp_110_6 (by decide)
    (w6_code_slice_fp128Prep cfg 110 6 (by decide) sp_110_6 sp_110_6_eq) (by decide) u4 hu4_pc
  let u5 := (execAluList u4 sp_110_6).setPC (pcAt 4134)
  have hu5_mem : u5.mem = u3.mem := by simp only [u5, mem_setPC, mem_execAluList, hu4_mem_u3]
  have hu5_x3 : u5.getReg .x3 = BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 1312) := by
    simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu4_28]; simp
  have hu5_x13 : u5.getReg .x13 = d2 := by
    simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero]; rfl
  have hu5_x14 : u5.getReg .x14 = d1 := by
    simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero]; rfl
  have hu5_x15 : u5.getReg .x15 = d0 := by
    simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero]; rfl
  have hu5_x4 : u5.getReg .x4 = ed := by
    simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero]; rfl
  have hu5_r : ∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → u5.getReg reg = u4.getReg reg := fun reg hreg => by
    simp only [u5, getReg_setPC]
    exact getReg_execAluList_not_mem u4 sp_110_6 reg (by rcases hreg with rfl | rfl | rfl <;> decide)
  have hu3_1312 : u3.getMem (w6Addr heap 1312) = n2 := by
    simp only [u3, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
    exact MachineState.getMem_setMem_eq
  have hu3_1320 : u3.getMem (w6Addr heap 1320) = n1 := by
    simp only [u3, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
    exact MachineState.getMem_setMem_eq
  have hu3_1328 : u3.getMem (w6Addr heap 1328) = n0 := by
    simp only [u3, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
    exact MachineState.getMem_setMem_eq
  have hu3_1336 : u3.getMem (w6Addr heap 1336) = en := by
    simp only [u3, getMem_setPC]; exact MachineState.getMem_setMem_eq
  have c14 := w6_step_ld (regions := regs) (by decide) .x10 .x3 _
    (w6_code_fp128Prep_at cfg 4134 116 rfl (by decide) _ rfl) u5 rfl (val := n2)
    (by rw [hu5_x3]; exact w6_t192_addr_eq heap 1312 0 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1312) (by decide) (by decide)) (by rw [getMem_of_mem_eq hu5_mem _]; exact hu3_1312)
  let u51 := (u5.setReg .x10 n2).setPC (pcAt 4135)
  have c15 := w6_step_ld (regions := regs) (by decide) .x11 .x3 _
    (w6_code_fp128Prep_at cfg 4135 117 rfl (by decide) _ rfl) u51 rfl (val := n1)
    (by simp only [u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_x3]; exact w6_t192_addr_eq heap 1312 1 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1320) (by decide) (by decide)) (by simp only [u51, getMem_setPC, getMem_setReg]; rw [getMem_of_mem_eq hu5_mem _]; exact hu3_1320)
  let u52 := (u51.setReg .x11 n1).setPC (pcAt 4136)
  have c16 := w6_step_ld (regions := regs) (by decide) .x12 .x3 _
    (w6_code_fp128Prep_at cfg 4136 118 rfl (by decide) _ rfl) u52 rfl (val := n0)
    (by simp only [u52, u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_x3]; exact w6_t192_addr_eq heap 1312 2 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1328) (by decide) (by decide)) (by simp only [u52, u51, getMem_setPC, getMem_setReg]; rw [getMem_of_mem_eq hu5_mem _]; exact hu3_1328)
  let u53 := (u52.setReg .x12 n0).setPC (pcAt 4137)
  have c17 := w6_step_ld (regions := regs) (by decide) .x5 .x3 _
    (w6_code_fp128Prep_at cfg 4137 119 rfl (by decide) _ rfl) u53 rfl (val := en)
    (by simp only [u53, u52, u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_x3]; exact w6_t192_addr_eq heap 1312 3 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1336) (by decide) (by decide)) (by simp only [u53, u52, u51, getMem_setPC, getMem_setReg]; rw [getMem_of_mem_eq hu5_mem _]; exact hu3_1336)
  let u54 := (u53.setReg .x5 en).setPC (pcAt 4138)
  have c18 := w6_step_sub (regions := regs) (by decide) .x5 .x5 .x4
    (w6_code_fp128Prep_at cfg 4138 120 rfl (by decide) _ rfl) u54 rfl (val := en - ed)
    (by simp only [u54, u53, u52, u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_x4])
  let u55 := (u54.setReg .x5 (en - ed)).setPC (pcAt 4139)
  have c19 := w6_step_sd (regions := regs) (by decide) .x28 .x5 _
    (w6_code_fp128Prep_at cfg 4139 121 rfl (by decide) _ rfl) u55 rfl
    (addr := w6CtrlAddr heap CTRL_TMP2) (val := en - ed)
    (by simp only [u55, u54, u53, u52, u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_r .x28 (Or.inl rfl), hu4_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
    (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide))
    (by simp only [u55, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let u6 := (((((u5.setReg .x10 n2).setReg .x11 n1).setReg .x12 n0).setReg .x5 (en - ed)).setMem (w6CtrlAddr heap CTRL_TMP2) (en - ed)).setPC (pcAt 4140)
  have c_u6 : Cps (w6Image cfg) regs u5 u6 6 6 :=
    cps_finish (((((c14.trans c15).trans c16).trans c17).trans c18).trans c19)
      (by simp only [u6, u55, u54, u53, u52, u51, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, setReg_overwrite]; try rfl) rfl rfl
  have hfw6 : W6OnlyWrites heap s u6 PrepTDWrites := by
    have hm5 : (((((u5.setReg .x10 n2).setReg .x11 n1).setReg .x12 n0).setReg .x5 (en - ed))).mem = u4.mem := by
      simp only [mem_setReg_eq, u5, mem_setPC, mem_execAluList]
    exact (hfw4.trans (W6OnlyWrites.of_mem_eq hm5)).trans
      ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP2) (by decide) (by decide)).trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _)))
  obtain ⟨u7, st7, cy7, cDiv, hu7_pc, hu7_mem, hu7_keep, hq_ge, hq_lb, hq_ub, hst7, hcy7⟩ :=
    w6_jal_div192_at (cfg := cfg) (regs := regs) (callerIdx := 4140) (by decide) (BitVec.ofNat 21 2096236)
      (w6_code_fp128Prep_at cfg 4140 122 rfl (by decide) _ rfl) (by decide)
      u6 n2 n1 n0 d2 d1 d0 rfl
      (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_x13)
      (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_x14)
      (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_x15)
      hn2 hd2
  have hfw7 : W6OnlyWrites heap s u7 PrepTDWrites := hfw6.trans (W6OnlyWrites.of_mem_eq hu7_mem)
  have hu7_28 : u7.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    rw [hu7_keep .x28 (Or.inl rfl)]; simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_r .x28 (Or.inl rfl), hu4_28]
  have hu7_29 : u7.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [hu7_keep .x29 (Or.inr (Or.inl rfl))]; simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_r .x29 (Or.inr (Or.inl rfl)), hu4_29]
  have hu7_30 : u7.getReg .x30 = s.getReg .x30 := by
    rw [hu7_keep .x30 (Or.inr (Or.inr rfl))]; simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_r .x30 (Or.inr (Or.inr rfl)), hu4_30]
  have hu7_tmp2 : u7.getMem (w6CtrlAddr heap CTRL_TMP2) = en - ed := by
    rw [getMem_of_mem_eq hu7_mem _]; simp only [u6, getMem_setPC]; exact MachineState.getMem_setMem_eq
  -- Normalize `(bm, be)` (`4141..4145`)
  have c20 := w6_step_ld (regions := regs) (by decide) .x11 .x28 _
    (w6_code_fp128Prep_at cfg 4141 123 rfl (by decide) _ rfl) u7 hu7_pc
    (by rw [hu7_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
    (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide)) hu7_tmp2
  let be0 := (en - ed) + signExtend12 (BitVec.ofNat 12 4033)
  let u71 := (u7.setReg .x11 (en - ed)).setPC (pcAt 4142)
  have c21 := w6_step_addi (regions := regs) (by decide) .x11 .x11 _
    (w6_code_fp128Prep_at cfg 4142 124 rfl (by decide) _ rfl) u71 rfl (val := be0)
    (by simp only [u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl)
  let u72 := (u71.setReg .x11 be0).setPC (pcAt 4143)
  let qhi := u7.getReg .x10
  let bm : Word := if BitVec.slt qhi 0#64 then qhi else qhi <<< 1
  let be : Word := if BitVec.slt qhi 0#64 then be0 else be0 + signExtend12 (BitVec.ofNat 12 4095)
  have hrat := w6_det_ratio_f64_bounds (Int.cast_pos.mpr hDhi_pos) (Int.cast_pos.mpr hDlo_pos)
    hn2 hd2 hen hed hNhi_lo hNhi_hi hDlo_lo hDlo_hi hq_ge hq_lb hq_ub
  obtain ⟨hbm_ge, _, hbm_lo, hbm_hi⟩ := hrat
  have hnorm : ∃ u8 s8 c8,
      Cps (w6Image cfg) regs u72 u8 s8 c8 ∧
      u8.pc = pcAt 4146 ∧ u8.mem = u7.mem ∧
      u8.getReg .x10 = bm ∧ u8.getReg .x11 = be ∧
      u8.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      u8.getReg .x29 = BitVec.ofNat 64 heap ∧ u8.getReg .x30 = s.getReg .x30 ∧
      s8 ≤ 3 ∧ c8 ≤ 3 := by
    by_cases hneg : BitVec.slt qhi 0#64 = true
    · have cb := w6_step_blt_lt (regions := regs) (target := 4146) (by decide) .x10 .x0 _
        (w6_code_fp128Prep_at cfg 4143 125 rfl (by decide) _ rfl) u72 rfl
        (by simp only [u72, u71, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hneg) (by decide)
      refine ⟨_, 1, 1, cb, rfl, by simp only [u72, u71, mem_setPC, mem_setReg_eq],
        by simp only [bm, hneg, ↓reduceIte, u72, u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl,
        by simp only [be, hneg, ↓reduceIte, u72, u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        by simp only [u72, u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_28,
        by simp only [u72, u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_29,
        by simp only [u72, u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_30,
        by decide, by decide⟩
    · have hfal : BitVec.slt qhi 0#64 = false := Bool.eq_false_iff.mpr hneg
      have cb := w6_step_blt_ge (regions := regs) (by decide) .x10 .x0 _
        (w6_code_fp128Prep_at cfg 4143 125 rfl (by decide) _ rfl) u72 rfl
        (by simp only [u72, u71, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hfal)
      have cs := w6_cps_alu_slice (regions := regs) sp_126_2 (by decide)
        (w6_code_slice_fp128Prep cfg 126 2 (by decide) sp_126_2 sp_126_2_eq) (by decide) (u72.setPC (pcAt 4144)) rfl
      refine ⟨_, 3, 3, cb.trans cs, rfl, by simp only [u72, u71, mem_setPC, mem_execAluList, mem_setReg_eq],
        by simp only [bm, hneg, ↓reduceIte, u72, u71, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl,
        by simp only [be, hneg, ↓reduceIte, u72, u71, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte],
        by simp only [u72, u71, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu7_28,
        by simp only [u72, u71, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu7_29,
        by simp only [u72, u71, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu7_30,
        by decide, by decide⟩
  obtain ⟨u8, s8, c8, cN, hu8_pc, hu8_mem, hu8_10, hu8_11, hu8_28, hu8_29, hu8_30, hs8, hc8⟩ := hnorm
  have hfw8 : W6OnlyWrites heap s u8 PrepTDWrites := hfw7.trans (W6OnlyWrites.of_mem_eq hu8_mem)
  -- Load `R_exp`, `R_man` (`4146..4147`)
  have c22 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (w6_code_fp128Prep_at cfg 4146 128 rfl (by decide) _ rfl) u8 hu8_pc (val := R_exp)
    (by rw [hu8_28]; exact w6_ctrl_addr_eq heap CTRL_R_EXP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_R_EXP * 8) (by decide) (by decide))
    (by rw [← w6CtrlAddr_eq, hfw8.read_ctrl (by decide) (by decide) hsp]; exact hre_m)
  let u81 := (u8.setReg .x2 R_exp).setPC (pcAt 4147)
  have c23 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
    (w6_code_fp128Prep_at cfg 4147 129 rfl (by decide) _ rfl) u81 rfl (val := R_man)
    (by simp only [u81, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu8_28]; exact w6_ctrl_addr_eq heap CTRL_R_MAN (by decide))
    (hs.w6_rw hkp hp (off := CTRL_R_MAN * 8) (by decide) (by decide))
    (by simp only [u81, getMem_setPC, getMem_setReg]; rw [← w6CtrlAddr_eq, hfw8.read_ctrl (by decide) (by decide) hsp]; exact hrm_m)
  let u9 := ((u8.setReg .x2 R_exp).setReg .x3 R_man).setPC (pcAt 4148)
  have c_u9 : Cps (w6Image cfg) regs u8 u9 2 2 :=
    cps_finish (c22.trans c23) (by simp only [u9, u81, setPC_setReg_comm, setPC_overwrite]) rfl rfl
  have hpre_all : Cps (w6Image cfg) regs s u9 _ _ :=
    (((((((c_u0.trans c5).trans cExt1).trans c_u3).trans ((c11.trans c12).trans cExt2)).trans
      ((c13.trans c_u6).trans cDiv)).trans ((c20.trans c21).trans cN)).trans c_u9)
  have hu9_mem : u9.mem = u8.mem := by simp only [u9, mem_setPC, mem_setReg_eq]
  have hfw9 : W6OnlyWrites heap s u9 PrepTDWrites := hfw8.trans (W6OnlyWrites.of_mem_eq hu9_mem)
  have hu9_se : u9.getMem (w6CtrlAddr heap CTRL_S_EFF) = BitVec.ofNat 64 (m + 1) := by
    rw [getMem_of_mem_eq hu9_mem _, getMem_of_mem_eq hu8_mem _, getMem_of_mem_eq hu7_mem _]
    simp only [u6, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setReg, getMem_setReg, getMem_setReg, getMem_setReg]
    rw [getMem_of_mem_eq hu5_mem _]
    simp only [u3, getMem_setPC, w6CtrlAddr_eq]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
    rw [← w6CtrlAddr_eq, getMem_of_mem_eq (by simp only [u2, mem_setPC, mem_execAluList] : u2.mem = u1.mem) _,
      getMem_of_mem_eq hu1_mem _]
    simp only [u01, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_of_mem_eq hu0_mem _]
    exact hse_m
  have hlen106 : sp_106_3.length = 3 := rfl
  have hcy106 : AluFast.aluCycles sp_106_3 = 3 := rfl
  have hlen110 : sp_110_6.length = 6 := rfl
  have hcy110 : AluFast.aluCycles sp_110_6 = 6 := rfl
  have hstP_le : ((((((13 + 1 + st1 + 6) + (1 + sp_106_3.length + st4)) +
      (sp_110_6.length + 6 + st7)) + (1 + 1 + s8)) + 2)) ≤ 5280 := by
    rw [hlen106, hlen110]; exact td_body_st_le hst1 hst4 hst7 hs8
  have hcyP_le : ((((((14 + 1 + cy1 + 6) + (1 + AluFast.aluCycles sp_106_3 + cy4)) +
      (AluFast.aluCycles sp_110_6 + 6 + cy7)) + (1 + 1 + c8)) + 2)) ≤ 5280 := by
    rw [hcy106, hcy110]; exact td_body_cy_le hcy1 hcy4 hcy7 hc8
  refine ⟨u9, _, _, bm, be, hpre_all, rfl,
    by simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    by simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    by simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu8_10,
    by simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu8_11,
    by simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu8_28,
    by simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu8_29,
    by simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu8_30,
    hfw9, hu9_se, hbm_ge, hbm_lo, hbm_hi, hstP_le, hcyP_le⟩

/-- Exact execution of `prep_taildrop_loop` (`4102 → 4155`, INNER blocks `isTop = false`):
shrinks `s_eff` while `b_{s_eff - 1}^{*2} > R2`, certifying BOTH:
1. Every dropped tail index `k ∈ [s_eff', s_eff)` satisfies `b_k^{*2} ≥ (1 - 2^{-159}) * R2`, AND
2. Either `s_eff' = 1` OR `b_{s_eff' - 1}^{*2} ≤ 2 * R2`! -/
private theorem w6_prep_taildrop_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (pos s_len : Nat) (hs160 : s_len ≤ 180) (hpos_s : pos + s_len ≤ 1024)
    (values : Heap) (hD_pos : ∀ r ≤ s_len, 0 < values (CellLayout64.Cell.mk .determinant (pos + r)))
    (R_man R_exp : Word) (hRm : 2 ^ 63 ≤ R_man.toNat) (hRe : |R_exp.toInt| ≤ 2 ^ 29)
    (s_eff : Nat) (hse1 : 1 ≤ s_eff) (hse2 : s_eff ≤ s_len)
    (s : State) (hpc : s.pc = pcAt 4102)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hpos_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hrm_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_MAN) = R_man)
    (hre_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_EXP) = R_exp)
    (hse_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff) :
    ∃ t steps cycles s_eff',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = pcAt 4155 ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites (w6Heap cfg p k a b) s t PrepTDWrites ∧
      t.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff' ∧
      1 ≤ s_eff' ∧ s_eff' ≤ s_eff ∧
      (∀ q, s_eff' ≤ q → q < s_eff →
        (1 - (2 : ℝ) ^ (-159 : Int)) * f64Val R_man R_exp ≤
          (values (CellLayout64.Cell.mk .determinant (pos + q + 1)) : ℝ) /
          (values (CellLayout64.Cell.mk .determinant (pos + q)) : ℝ)) ∧
      (s_eff' = 1 ∨
        (1 - (2 : ℝ) ^ (-61 : Int)) *
          ((values (CellLayout64.Cell.mk .determinant (pos + s_eff')) : ℝ) /
           (values (CellLayout64.Cell.mk .determinant (pos + s_eff' - 1)) : ℝ)) ≤ f64Val R_man R_exp) ∧
      steps ≤ 5300 * s_eff + 4 ∧ cycles ≤ 5300 * s_eff + 4 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  induction s_eff generalizing s with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · -- `s_eff = 1`: `BGE 1, 1` jumps immediately to `4155`!
      subst hm0
      have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
        (w6_code_fp128Prep_at cfg 4102 84 rfl (by decide) _ rfl) s hpc
        (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
        (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide)) hse_m
      let s01 := (s.setReg .x2 (BitVec.ofNat 64 1)).setPC (pcAt 4103)
      have c1 := w6_step_addi (regions := regs) (by decide) .x3 .x0 _
        (w6_code_fp128Prep_at cfg 4103 85 rfl (by decide) _ rfl) s01 rfl (val := 1#64)
        (by rw [getReg_setPC, getReg_x0]; decide)
      let s02 := (s01.setReg .x3 1#64).setPC (pcAt 4104)
      have c2 := w6_step_bge_ge (regions := regs) (target := 4155) (by decide) .x3 .x2 _
        (w6_code_fp128Prep_at cfg 4104 86 rfl (by decide) _ rfl) s02 rfl
        (by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; decide) (by decide)
      refine ⟨_, 3, 3, 1, (c0.trans c1).trans c2, rfl,
        by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx28,
        by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx29,
        by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        W6OnlyWrites.of_mem_eq (by simp only [s02, s01, mem_setPC, mem_setReg_eq]),
        by simpa only [s02, s01, getMem_setPC, getMem_setReg] using hse_m,
        by omega, by omega, fun q h1 h2 => by omega, Or.inl rfl, by omega, by omega⟩
    · -- `m ≥ 1` (`s_eff = m + 1 ≥ 2`): opaque body `4102 → 4148`, then 3-branch compare!
      have hge1 : 1 ≤ m := by omega
      have hDhi_pos : 0 < values (CellLayout64.Cell.mk .determinant (pos + (m + 1))) := hD_pos (m + 1) hse2
      have hDlo_pos : 0 < values (CellLayout64.Cell.mk .determinant (pos + m)) := hD_pos m (by omega)
      obtain ⟨u9, stP, cyP, bm, be, hpre_all, hu9_pc, hu9_x2, hu9_x3, hu9_x10, hu9_x11,
        hu9_28, hu9_29, hu9_30, hfw9, hu9_se, hbm_ge, hbm_lo, hbm_hi, hstP, hcyP⟩ :=
        w6_prep_td_body_at hs hkp hp pos s_len hs160 hpos_s values hD_pos R_man R_exp hRm hRe
          m hge1 hse2 s hpc hx28 hx29 hreal hpos_m hrm_m hre_m hse_m
      -- Helper for drop & recurse (`4151..4154` -> `4102`) when `f64Val R_man R_exp < f64Val bm be`!
      have hdrop_rec : ∀ (uD : State), uD.pc = pcAt 4151 → uD.regs = u9.regs → uD.mem = u9.mem →
          f64Val R_man R_exp < f64Val bm be →
          ∃ t stR cyR s_eff',
            Cps (w6Image cfg) regs uD t stR cyR ∧ t.pc = pcAt 4155 ∧
            t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
            t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s.getReg .x30 ∧
            W6OnlyWrites heap s t PrepTDWrites ∧
            t.getMem (w6CtrlAddr heap CTRL_S_EFF) = BitVec.ofNat 64 s_eff' ∧
            1 ≤ s_eff' ∧ s_eff' ≤ m + 1 ∧
            (∀ q, s_eff' ≤ q → q < m + 1 →
              (1 - (2 : ℝ) ^ (-159 : Int)) * f64Val R_man R_exp ≤
                (values (CellLayout64.Cell.mk .determinant (pos + q + 1)) : ℝ) /
                (values (CellLayout64.Cell.mk .determinant (pos + q)) : ℝ)) ∧
            (s_eff' = 1 ∨
              (1 - (2 : ℝ) ^ (-61 : Int)) *
                ((values (CellLayout64.Cell.mk .determinant (pos + s_eff')) : ℝ) /
                 (values (CellLayout64.Cell.mk .determinant (pos + s_eff' - 1)) : ℝ)) ≤ f64Val R_man R_exp) ∧
            stR ≤ 5300 * m + 8 ∧ cyR ≤ 5300 * m + 8 := by
        intro uD hDpc hDreg hDmem hR_lt_b
        have hDr : ∀ reg, uD.getReg reg = u9.getReg reg := fun reg => by simp only [MachineState.getReg, hDreg]
        have hD28 : uD.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (hDr .x28).trans hu9_28
        have cd0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
          (w6_code_fp128Prep_at cfg 4151 133 rfl (by decide) _ rfl) uD hDpc (val := BitVec.ofNat 64 (m + 1))
          (by rw [hD28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
          (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide))
          (by rw [getMem_of_mem_eq hDmem _]; exact hu9_se)
        let uD1 := (uD.setReg .x2 (BitVec.ofNat 64 (m + 1))).setPC (pcAt 4152)
        have cd1 := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
          (w6_code_fp128Prep_at cfg 4152 134 rfl (by decide) _ rfl) uD1 rfl
          (val := BitVec.ofNat 64 m) (by simp only [uD1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact w6_ofNat_sub1 (by omega) (by omega))
        let uD2 := (uD1.setReg .x2 (BitVec.ofNat 64 m)).setPC (pcAt 4153)
        have cd2 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
          (w6_code_fp128Prep_at cfg 4153 135 rfl (by decide) _ rfl) uD2 rfl
          (addr := w6CtrlAddr heap CTRL_S_EFF) (val := BitVec.ofNat 64 m)
          (by simp only [uD2, uD1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hD28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
          (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide))
          (by simp only [uD2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        let uD3 := (uD2.setMem (w6CtrlAddr heap CTRL_S_EFF) (BitVec.ofNat 64 m)).setPC (pcAt 4154)
        have cd3 := w6_step_jal_x0 (regions := regs) (target := 4102) (by decide) (BitVec.ofNat 21 2096944)
          (w6_code_fp128Prep_at cfg 4154 136 rfl (by decide) _ rfl) uD3 rfl (by decide)
        let uN := (((uD.setReg .x2 (BitVec.ofNat 64 m)).setMem (w6CtrlAddr heap CTRL_S_EFF) (BitVec.ofNat 64 m))).setPC (pcAt 4102)
        have c_dec : Cps (w6Image cfg) regs uD uN 4 4 :=
          cps_finish (((cd0.trans cd1).trans cd2).trans cd3)
            (by simp only [uN, uD3, uD2, uD1, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, setReg_overwrite]) rfl rfl
        have hfwN : W6OnlyWrites heap s uN PrepTDWrites := by
          have hmD : (uD.setReg .x2 (BitVec.ofNat 64 m)).mem = u9.mem := by simp only [mem_setReg_eq, hDmem]
          exact (hfw9.trans (W6OnlyWrites.of_mem_eq hmD)).trans
            ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_S_EFF) (by decide) (by decide)).trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _)))
        obtain ⟨t, stR, cyR, s_eff', cRest, ht_pc, ht28, ht29, ht30, hfwR, ht_se, h1, h2, hdrop, hlast, hstR, hcyR⟩ :=
          ih (by omega) (by omega) uN rfl
            (by simp only [uN, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hD28)
            (by simp only [uN, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hDr]; exact hu9_29)
            (hfwN.realizes hreal hsp)
            (by rw [hfwN.read_ctrl (by decide) (by decide) hsp]; exact hpos_m)
            (by rw [hfwN.read_ctrl (by decide) (by decide) hsp]; exact hrm_m)
            (by rw [hfwN.read_ctrl (by decide) (by decide) hsp]; exact hre_m)
            (by simp only [uN, getMem_setPC]; exact MachineState.getMem_setMem_eq)
        have hdrop_m : (1 - (2 : ℝ) ^ (-159 : Int)) * f64Val R_man R_exp ≤
            (values (CellLayout64.Cell.mk .determinant (pos + m + 1)) : ℝ) /
            (values (CellLayout64.Cell.mk .determinant (pos + m)) : ℝ) := by
          have h1 := hR_lt_b.le.trans hbm_hi
          have hinv : (1 - (2 : ℝ) ^ (-159 : Int)) * (1 + (2 : ℝ) ^ (-159 : Int)) ≤ 1 := by
            have hsq : 0 ≤ (2 : ℝ) ^ (-159 : Int) * (2 : ℝ) ^ (-159 : Int) := mul_nonneg (two_zpow_nonneg _) (two_zpow_nonneg _)
            generalize (2 : ℝ) ^ (-159 : Int) = e159 at hsq ⊢
            have heq : (1 - e159) * (1 + e159) = 1 - e159 * e159 := by ring
            linarith only [heq, hsq]
          have hpos_r : (0 : ℝ) ≤ (values (CellLayout64.Cell.mk .determinant (pos + (m + 1))) : ℝ) /
              (values (CellLayout64.Cell.mk .determinant (pos + m)) : ℝ) :=
            div_nonneg (by exact_mod_cast hDhi_pos.le) (by exact_mod_cast hDlo_pos.le)
          have hmul := mul_le_mul_of_nonneg_left h1 (one_sub_two_zpow_nonneg (k := -159) (by decide))
          have hidx : pos + m + 1 = pos + (m + 1) := (Nat.add_assoc pos m 1).symm
          rw [hidx]
          exact hmul.trans (by
            rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hinv hpos_r).trans (by rw [one_mul]))
        refine ⟨t, _, _, s_eff', c_dec.trans cRest, ht_pc, ht28, ht29, ?_, hfwN.trans hfwR, ht_se,
          h1, Nat.le_succ_of_le h2, ?_, hlast, by omega, by omega⟩
        · rw [ht30]; simp only [uN, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hDr]; exact hu9_30
        · intro q hq1 hq2
          by_cases hqm : q = m
          · subst hqm; exact hdrop_m
          · exact hdrop q hq1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq2) hqm)
      -- Break helper when `f64Val bm be ≤ f64Val R_man R_exp`
      have hbrk_le : f64Val bm be ≤ f64Val R_man R_exp →
          (1 - (2 : ℝ) ^ (-61 : Int)) *
            ((values (CellLayout64.Cell.mk .determinant (pos + (m + 1))) : ℝ) /
             (values (CellLayout64.Cell.mk .determinant (pos + (m + 1) - 1)) : ℝ)) ≤ f64Val R_man R_exp := by
        intro hle
        have hidx : pos + (m + 1) - 1 = pos + m := by omega
        rw [hidx]
        exact hbm_lo.trans hle
      -- 3-branch compare (`4148..4150`) via `f64Val_lt_iff`!
      have hiff := f64Val_lt_iff hRm hbm_ge (e1 := R_exp) (e2 := be)
      by_cases he1 : be.toInt < R_exp.toInt
      · have cb1 := w6_step_blt_lt (regions := regs) (target := 4155) (by decide) .x11 .x2 _
          (w6_code_fp128Prep_at cfg 4148 130 rfl (by decide) _ rfl) u9 hu9_pc
          (by rw [hu9_x11, hu9_x2, BitVec.slt_iff_toInt_lt]; exact he1) (by decide)
        have hle : f64Val bm be ≤ f64Val R_man R_exp := by
          by_contra hlt; push_neg at hlt
          rcases hiff.mp hlt with h | ⟨h, _⟩
          · exact not_lt.mpr (le_of_lt he1) h
          · exact ne_of_gt he1 h
        refine ⟨_, _, _, m + 1, hpre_all.trans cb1, rfl,
          by simp only [getReg_setPC]; exact hu9_28,
          by simp only [getReg_setPC]; exact hu9_29,
          by simp only [getReg_setPC]; exact hu9_30,
          hfw9.trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _)),
          by simp only [getMem_setPC]; exact hu9_se,
          Nat.succ_le_succ (Nat.zero_le m), le_rfl, fun q h1 h2 => (not_lt.mpr h1 h2).elim, Or.inr (hbrk_le hle),
          by omega, by omega⟩
      · have cb1 := w6_step_blt_ge (regions := regs) (by decide) .x11 .x2 _
          (w6_code_fp128Prep_at cfg 4148 130 rfl (by decide) _ rfl) u9 hu9_pc
          (by rw [hu9_x11, hu9_x2, Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact he1)
        by_cases he2 : R_exp.toInt < be.toInt
        · have cb2 := w6_step_blt_lt (regions := regs) (target := 4151) (by decide) .x2 .x11 _
            (w6_code_fp128Prep_at cfg 4149 131 rfl (by decide) _ rfl) (u9.setPC (pcAt 4149)) rfl
            (by simp only [getReg_setPC, hu9_x2, hu9_x11, BitVec.slt_iff_toInt_lt]; exact he2) (by decide)
          obtain ⟨t, stR, cyR, s_eff', cD, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hstR, hcyR⟩ :=
            hdrop_rec ((u9.setPC (pcAt 4149)).setPC (pcAt 4151)) rfl rfl (by simp only [mem_setPC]) (hiff.mpr (Or.inl he2))
          exact ⟨t, _, _, s_eff', ((hpre_all.trans cb1).trans cb2).trans cD, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
            by omega, by omega⟩
        · have he_eq : R_exp.toInt = be.toInt := le_antisymm (not_lt.mp he1) (not_lt.mp he2)
          have cb2 := w6_step_blt_ge (regions := regs) (by decide) .x2 .x11 _
            (w6_code_fp128Prep_at cfg 4149 131 rfl (by decide) _ rfl) (u9.setPC (pcAt 4149)) rfl
            (by simp only [getReg_setPC, hu9_x2, hu9_x11, Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact he2)
          by_cases hm_lt : R_man.toNat < bm.toNat
          · have cb3 := w6_step_bgeu_lt (regions := regs) (by decide) .x3 .x10 _
              (w6_code_fp128Prep_at cfg 4150 132 rfl (by decide) _ rfl) ((u9.setPC (pcAt 4149)).setPC (pcAt 4150)) rfl
              (by simp only [getReg_setPC, hu9_x3, hu9_x10, BitVec.ult_iff_toNat_lt]; exact hm_lt)
            obtain ⟨t, stR, cyR, s_eff', cD, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hstR, hcyR⟩ :=
              hdrop_rec (((u9.setPC (pcAt 4149)).setPC (pcAt 4150)).setPC (pcAt 4151)) rfl rfl (by simp only [mem_setPC]) (hiff.mpr (Or.inr ⟨he_eq, hm_lt⟩))
            exact ⟨t, _, _, s_eff', (((hpre_all.trans cb1).trans cb2).trans cb3).trans cD, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
              by omega, by omega⟩
          · have cb3 := w6_step_bgeu_ge (regions := regs) (target := 4155) (by decide) .x3 .x10 _
              (w6_code_fp128Prep_at cfg 4150 132 rfl (by decide) _ rfl) ((u9.setPC (pcAt 4149)).setPC (pcAt 4150)) rfl
              (by simp only [getReg_setPC, hu9_x3, hu9_x10, Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt]; exact hm_lt) (by decide)
            have hle : f64Val bm be ≤ f64Val R_man R_exp := by
              by_contra hlt; push_neg at hlt
              rcases hiff.mp hlt with h | ⟨_, h⟩
              · exact he2 h
              · exact hm_lt h
            refine ⟨_, _, _, m + 1, ((hpre_all.trans cb1).trans cb2).trans cb3, rfl,
              by simp only [getReg_setPC]; exact hu9_28,
              by simp only [getReg_setPC]; exact hu9_29,
              by simp only [getReg_setPC]; exact hu9_30,
              hfw9.trans (W6OnlyWrites.of_mem_eq (by simp only [mem_setPC])),
              by simp only [getMem_setPC]; exact hu9_se,
              Nat.succ_le_succ (Nat.zero_le m), le_rfl, fun q h1 h2 => (not_lt.mpr h1 h2).elim, Or.inr (hbrk_le hle),
              by omega, by omega⟩

/-! ## Section 6: `w6_prep_B_loop_at` (`4156 → 4240`) -/

/-- Exact execution of `prep_B_loop` (`4156 → 4240`): populates `B[i]` (`0 ≤ i < s_eff`)
with ZERO clamping/underflow and `< 2^{-54}` relative error vs `b_{pos+i}^{*2} / R2`! -/
private theorem w6_b_off_ok {i : Nat} (hi : i < 192) :
    W6_B_OFF + i * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_B_OFF + i * 8) % 8 = 0 ∧ CTRL_TMP0 * 8 ≠ W6_B_OFF + i * 8 := by
  have := w6_b_off_val; have := w6_extra_bytes_val; unfold CTRL_TMP0; omega

private theorem w6_prep_B_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (pos s_eff : Nat) (hse1 : 1 ≤ s_eff) (hse160 : s_eff ≤ 180) (hpos_se : pos + s_eff ≤ 1024)
    (values : Heap) (hD_pos : ∀ r ≤ s_eff, 0 < values (CellLayout64.Cell.mk .determinant (pos + r)))
    (R_man R_exp : Word) (hRm : 2 ^ 63 ≤ R_man.toNat) (hRe : |R_exp.toInt| ≤ 2 ^ 29)
    (hrange : ∀ idx < s_eff,
      let b_sq : ℝ := (values (CellLayout64.Cell.mk .determinant (pos + idx + 1)) : ℝ) /
                      (values (CellLayout64.Cell.mk .determinant (pos + idx)) : ℝ)
      (2 : ℝ) ^ (-82 : Int) ≤ b_sq / f64Val R_man R_exp ∧ b_sq / f64Val R_man R_exp ≤ (2 : ℝ) ^ (82 : Int))
    (rem i : Nat) (hrem : i + rem = s_eff)
    (s : State) (hpc : s.pc = pcAt 4156)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hpos_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hrm_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_MAN) = R_man)
    (hre_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_EXP) = R_exp)
    (hse_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff)
    (hi_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_TMP0) = BitVec.ofNat 64 i) :
    ∃ t steps cycles,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = pcAt 4240 ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites (w6Heap cfg p k a b) s t (PrepBLoopFrom i) ∧
      (∀ idx, i ≤ idx → idx < s_eff →
        let w := t.getMem (w6BAddr (w6Heap cfg p k a b) idx)
        let b_sq : ℝ := (values (CellLayout64.Cell.mk .determinant (pos + idx + 1)) : ℝ) /
                        (values (CellLayout64.Cell.mk .determinant (pos + idx)) : ℝ)
        w ≠ 0#64 ∧
        2 ^ 63 ≤ ((w >>> 8) <<< 8).toNat ∧
        (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq / f64Val R_man R_exp) ≤ unpackB56Val w ∧
        unpackB56Val w ≤ (1 + (2 : ℝ) ^ (-158 : Int)) * (b_sq / f64Val R_man R_exp)) ∧
      steps ≤ 9600 * rem + 4 ∧ cycles ≤ 9600 * rem + 4 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  have hR_pos : 0 < f64Val R_man R_exp := by
    unfold f64Val; exact mul_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
  induction rem generalizing i s with
  | zero =>
    have hi_eq : i = s_eff := by omega
    have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4156 138 rfl (by decide) _ rfl) s hpc
      (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hi_m
    let s01 := (s.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt 4157)
    have c1 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_fp128Prep_at cfg 4157 139 rfl (by decide) _ rfl) s01 rfl
      (by simp only [s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
      (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide)) (by simp only [s01, getMem_setPC, getMem_setReg]; exact hse_m)
    let s02 := (s01.setReg .x3 (BitVec.ofNat 64 s_eff)).setPC (pcAt 4158)
    have c2 := w6_step_bge_ge (regions := regs) (target := 4240) (by decide) .x2 .x3 _
      (w6_code_fp128Prep_at cfg 4158 140 rfl (by decide) _ rfl) s02 rfl
      (by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hi_eq]; rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact lt_irrefl _) (by decide)
    refine ⟨_, 3, 3, (c0.trans c1).trans c2, rfl,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx28,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx29,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      W6OnlyWrites.of_mem_eq (by simp only [s02, s01, mem_setPC, mem_setReg_eq]),
      fun idx h1 h2 => by omega, by omega, by omega⟩
  | succ rem' ih =>
    have hi_lt : i < s_eff := by omega
    have hlt_is : BitVec.slt (BitVec.ofNat 64 i) (BitVec.ofNat 64 s_eff) = true := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : s_eff < 2 ^ 64), if_pos (by omega), if_pos (by omega)]
      omega
    have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4156 138 rfl (by decide) _ rfl) s hpc
      (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hi_m
    let s01 := (s.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt 4157)
    have c1 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_fp128Prep_at cfg 4157 139 rfl (by decide) _ rfl) s01 rfl
      (by simp only [s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
      (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide)) (by simp only [s01, getMem_setPC, getMem_setReg]; exact hse_m)
    let s02 := (s01.setReg .x3 (BitVec.ofNat 64 s_eff)).setPC (pcAt 4158)
    have c2 := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (w6_code_fp128Prep_at cfg 4158 140 rfl (by decide) _ rfl) s02 rfl
      (by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hlt_is)
    let s03 := s02.setPC (pcAt 4159)
    have c3 := w6_step_ld (regions := regs) (by decide) .x4 .x28 _
      (w6_code_fp128Prep_at cfg 4159 141 rfl (by decide) _ rfl) s03 rfl
      (by simp only [s03, s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide)) (by simp only [s03, s02, s01, getMem_setPC, getMem_setReg]; exact hpos_m)
    let s04 := (s03.setReg .x4 (BitVec.ofNat 64 pos)).setPC (pcAt 4160)
    have c4 := w6_cps_alu_slice (regions := regs) sp_142_10 (by decide)
      (w6_code_slice_fp128Prep cfg 142 10 (by decide) sp_142_10 sp_142_10_eq) (by decide) s04 rfl
    let ptrHi := (CellLayout64.Cell.mk .determinant (pos + i + 1)).pointer heap
    let u0 := (execAluList (((s.setReg .x2 (BitVec.ofNat 64 i)).setReg .x3 (BitVec.ofNat 64 s_eff)).setReg .x4 (BitVec.ofNat 64 pos)) sp_142_10).setPC (pcAt 4170)
    have c_u0 : Cps (w6Image cfg) regs s u0 14 15 :=
      cps_finish ((((c0.trans c1).trans c2).trans c3).trans c4)
        (by simp only [u0, s04, s03, s02, s01, setPC_setReg_comm, setPC_overwrite, execAluList_setPC_comm]; try rfl) rfl rfl
    have hu0_mem : u0.mem = s.mem := by simp only [u0, mem_setPC, mem_execAluList, mem_setReg]
    have hu0_28 : u0.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx28
    have hu0_29 : u0.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx29
    have hu0_30 : u0.getReg .x30 = s.getReg .x30 := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    have hu0_10 : u0.getReg .x10 = ptrHi := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hx29,
        ← BitVec.ofNat_add, signExtend12_ofNat_small (v := 1) (by decide)]
      exact w6_det_ptr_eq heap (pos + i + 1) (by omega)
    have c5 := w6_step_sd (regions := regs) (by decide) .x28 .x10 _
      (w6_code_fp128Prep_at cfg 4170 152 rfl (by decide) _ rfl) u0 rfl
      (addr := w6CtrlAddr heap CTRL_TMP1) (val := ptrHi)
      (by rw [hu0_28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide)) hu0_10
    let u01 := (u0.setMem (w6CtrlAddr heap CTRL_TMP1) ptrHi).setPC (pcAt 4171)
    have hfw1 : W6OnlyWrites heap s u01 (PrepBLoopFrom i) :=
      (W6OnlyWrites.of_mem_eq hu0_mem).trans ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP1) (by decide) (Or.inl (by decide))).trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _)))
    -- Extract `D_{pos + i + 1}` (`4171`)
    obtain ⟨u1, st1, cy1, cExt1, hu1_pc, hu1_mem, hu1_keep, hu1_val, hst1, hcy1⟩ :=
      w6_jal_extract_cell_at hs hkp hp (callerIdx := 4171) (by decide) (BitVec.ofNat 21 2095904)
        (w6_code_fp128Prep_at cfg 4171 153 rfl (by decide) _ rfl) (by decide)
        (CellLayout64.Cell.mk .determinant (pos + i + 1)) (by change pos + i + 1 < 1025; omega)
        (by show CellLayout64.Kind.determinant.capacity ≤ 2 ^ 20; decide) values u01 rfl (by simp only [u01, getReg_setPC, getReg_setMem]; exact hu0_10)
        (hfw1.realizes hreal hsp)
    have hDhi_pos : 0 < values (CellLayout64.Cell.mk .determinant (pos + i + 1)) := by
      have := hD_pos (i + 1) (by omega); rwa [show pos + (i + 1) = pos + i + 1 by omega] at this
    rw [if_neg (by omega)] at hu1_val
    obtain ⟨hn2, hen, _, hNhi_lo, hNhi_hi⟩ := hu1_val
    have hDhi_nat : (((values (CellLayout64.Cell.mk .determinant (pos + i + 1))).natAbs : Nat) : ℝ) =
        (values (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ values (CellLayout64.Cell.mk .determinant (pos + i + 1)))]
    rw [hDhi_nat] at hNhi_lo hNhi_hi
    let n2 := u1.getReg .x10; let n1 := u1.getReg .x11; let n0 := u1.getReg .x12; let en := u1.getReg .x13
    have hfw2 : W6OnlyWrites heap s u1 (PrepBLoopFrom i) := hfw1.trans (W6OnlyWrites.of_mem_eq hu1_mem)
    have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (hu1_keep .x28 (Or.inl rfl)).trans (by simp only [u01, getReg_setPC, getReg_setMem]; exact hu0_28)
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 heap := (hu1_keep .x29 (Or.inr (Or.inl rfl))).trans (by simp only [u01, getReg_setPC, getReg_setMem]; exact hu0_29)
    have hu1_30 : u1.getReg .x30 = s.getReg .x30 := (hu1_keep .x30 (Or.inr (Or.inr rfl))).trans (by simp only [u01, getReg_setPC, getReg_setMem]; exact hu0_30)
    -- Save `t192_B` (`4172..4177`), load `ptrHi`, subtract stride, extract `D_{pos + i}` (`4182`)
    have c6 := w6_cps_alu_slice (regions := regs) sp_154_2 (by decide)
      (w6_code_slice_fp128Prep cfg 154 2 (by decide) sp_154_2 sp_154_2_eq) (by decide) u1 hu1_pc
    let u2 := (execAluList u1 sp_154_2).setPC (pcAt 4174)
    have hu2_x3 : u2.getReg .x3 = BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 1312) := by
      simp only [u2, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu1_28]; simp
    have hu2_r : ∀ reg, reg ≠ .x3 → u2.getReg reg = u1.getReg reg := fun reg hne => by
      simp only [u2, getReg_setPC]; exact getReg_execAluList_not_mem u1 sp_154_2 reg (by simp [aluDestReg, hne])
    have c7 := w6_step_sd (regions := regs) (by decide) .x3 .x10 _
      (w6_code_fp128Prep_at cfg 4174 156 rfl (by decide) _ rfl) u2 rfl
      (addr := w6Addr heap 1312) (val := n2)
      (by rw [hu2_x3]; exact w6_t192_addr_eq heap 1312 0 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1312) (by decide) (by decide)) (hu2_r .x10 (by decide))
    let u21 := (u2.setMem (w6Addr heap 1312) n2).setPC (pcAt 4175)
    have c8 := w6_step_sd (regions := regs) (by decide) .x3 .x11 _
      (w6_code_fp128Prep_at cfg 4175 157 rfl (by decide) _ rfl) u21 rfl
      (addr := w6Addr heap 1320) (val := n1)
      (by simp only [u21, getReg_setPC, getReg_setMem, hu2_x3]; exact w6_t192_addr_eq heap 1312 1 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1320) (by decide) (by decide)) (by simp only [u21, getReg_setPC, getReg_setMem]; exact hu2_r .x11 (by decide))
    let u22 := (u21.setMem (w6Addr heap 1320) n1).setPC (pcAt 4176)
    have c9 := w6_step_sd (regions := regs) (by decide) .x3 .x12 _
      (w6_code_fp128Prep_at cfg 4176 158 rfl (by decide) _ rfl) u22 rfl
      (addr := w6Addr heap 1328) (val := n0)
      (by simp only [u22, u21, getReg_setPC, getReg_setMem, hu2_x3]; exact w6_t192_addr_eq heap 1312 2 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1328) (by decide) (by decide)) (by simp only [u22, u21, getReg_setPC, getReg_setMem]; exact hu2_r .x12 (by decide))
    let u23 := (u22.setMem (w6Addr heap 1328) n0).setPC (pcAt 4177)
    have c10 := w6_step_sd (regions := regs) (by decide) .x3 .x13 _
      (w6_code_fp128Prep_at cfg 4177 159 rfl (by decide) _ rfl) u23 rfl
      (addr := w6Addr heap 1336) (val := en)
      (by simp only [u23, u22, u21, getReg_setPC, getReg_setMem, hu2_x3]; exact w6_t192_addr_eq heap 1312 3 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1336) (by decide) (by decide)) (by simp only [u23, u22, u21, getReg_setPC, getReg_setMem]; exact hu2_r .x13 (by decide))
    let u3 := ((((u2.setMem (w6Addr heap 1312) n2).setMem (w6Addr heap 1320) n1).setMem (w6Addr heap 1328) n0).setMem (w6Addr heap 1336) en).setPC (pcAt 4178)
    have c_u3 : Cps (w6Image cfg) regs u1 u3 6 6 :=
      cps_finish ((((c6.trans c7).trans c8).trans c9).trans c10)
        (by simp only [u3, u23, u22, u21, setPC_setMem_comm, setPC_overwrite]; try rfl) rfl rfl
    have hfw3 : W6OnlyWrites heap s u3 (PrepBLoopFrom i) := by
      have hm2 : u2.mem = u1.mem := by simp only [u2, mem_setPC, mem_execAluList]
      exact ((((hfw2.trans (W6OnlyWrites.of_mem_eq hm2)).trans
        (W6OnlyWrites.setMem_w6 (by decide) (by decide) (Or.inl (by decide)))).trans
        (W6OnlyWrites.setMem_w6 (by decide) (by decide) (Or.inl (by decide)))).trans
        (W6OnlyWrites.setMem_w6 (by decide) (by decide) (Or.inl (by decide)))).trans
        ((W6OnlyWrites.setMem_w6 (by decide) (by decide) (Or.inl (by decide))).trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _)))
    have hu3_tmp1 : u3.getMem (w6CtrlAddr heap CTRL_TMP1) = ptrHi := by
      simp only [u3, getMem_setPC, w6CtrlAddr_eq]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
      rw [← w6CtrlAddr_eq, getMem_of_mem_eq (by simp only [u2, mem_setPC, mem_execAluList] : u2.mem = u1.mem) _,
        getMem_of_mem_eq hu1_mem _]
      simp only [u01, getMem_setPC]; exact MachineState.getMem_setMem_eq
    have c11 := w6_step_ld (regions := regs) (by decide) .x10 .x28 _
      (w6_code_fp128Prep_at cfg 4178 160 rfl (by decide) _ rfl) u3 rfl
      (by simp only [u3, getReg_setPC, getReg_setMem, hu2_r .x28 (by decide), hu1_28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide)) hu3_tmp1
    let u31 := (u3.setReg .x10 ptrHi).setPC (pcAt 4179)
    have c12 := w6_cps_alu_slice (regions := regs) sp_161_3 (by decide)
      (w6_code_slice_fp128Prep cfg 161 3 (by decide) sp_161_3 sp_161_3_eq) (by decide) u31 rfl
    let u32 := (execAluList u31 sp_161_3).setPC (pcAt 4182)
    obtain ⟨u4, st4, cy4, cExt2, hu4_pc, hu4_mem, hu4_keep, hu4_val, hst4, hcy4⟩ :=
      w6_jal_extract_cell_at hs hkp hp (callerIdx := 4182) (by decide) (BitVec.ofNat 21 2095860)
        (w6_code_fp128Prep_at cfg 4182 164 rfl (by decide) _ rfl) (by decide)
        (CellLayout64.Cell.mk .determinant (pos + i)) (by change pos + i < 1025; omega)
        (by show CellLayout64.Kind.determinant.capacity ≤ 2 ^ 20; decide) values u32 rfl
        (by
          simp only [u32, u31, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
          exact w6_det_ptr_sub_stride heap (pos + i) (by omega))
        (realizes_of_memory (hfw3.realizes hreal hsp) (by simp only [u32, u31, mem_setPC, mem_execAluList, mem_setReg_eq]))
    have hDlo_pos : 0 < values (CellLayout64.Cell.mk .determinant (pos + i)) := hD_pos i (by omega)
    rw [if_neg (by omega)] at hu4_val
    obtain ⟨hd2, hed, _, hDlo_lo, hDlo_hi⟩ := hu4_val
    have hDlo_nat : (((values (CellLayout64.Cell.mk .determinant (pos + i))).natAbs : Nat) : ℝ) =
        (values (CellLayout64.Cell.mk .determinant (pos + i)) : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ values (CellLayout64.Cell.mk .determinant (pos + i)))]
    rw [hDlo_nat] at hDlo_lo hDlo_hi
    let d2 := u4.getReg .x10; let d1 := u4.getReg .x11; let d0 := u4.getReg .x12; let ed := u4.getReg .x13
    have hu4_mem_u3 : u4.mem = u3.mem := by rw [hu4_mem]; simp only [u32, u31, mem_setPC, mem_execAluList, mem_setReg_eq]
    have hfw4 : W6OnlyWrites heap s u4 (PrepBLoopFrom i) := hfw3.trans (W6OnlyWrites.of_mem_eq hu4_mem_u3)
    have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [hu4_keep .x28 (Or.inl rfl)]; simp only [u32, u31, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, u3, getReg_setMem, hu2_r .x28 (by decide), hu1_28]
    have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu4_keep .x29 (Or.inr (Or.inl rfl))]; simp only [u32, u31, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, u3, getReg_setMem, hu2_r .x29 (by decide), hu1_29]
    have hu4_30 : u4.getReg .x30 = s.getReg .x30 := by
      rw [hu4_keep .x30 (Or.inr (Or.inr rfl))]; simp only [u32, u31, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, u3, getReg_setMem, hu2_r .x30 (by decide), hu1_30]
    -- First division (`4183..4195`): `D_{pos+i+1} / D_{pos+i}`
    have c13 := w6_cps_alu_slice (regions := regs) sp_165_6 (by decide)
      (w6_code_slice_fp128Prep cfg 165 6 (by decide) sp_165_6 sp_165_6_eq) (by decide) u4 hu4_pc
    let u5 := (execAluList u4 sp_165_6).setPC (pcAt 4189)
    have hu5_mem : u5.mem = u3.mem := by simp only [u5, mem_setPC, mem_execAluList, hu4_mem_u3]
    have hu5_x3 : u5.getReg .x3 = BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 1312) := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu4_28]; simp
    have hu5_x13 : u5.getReg .x13 = d2 := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero]; rfl
    have hu5_x14 : u5.getReg .x14 = d1 := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero]; rfl
    have hu5_x15 : u5.getReg .x15 = d0 := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero]; rfl
    have hu5_x4 : u5.getReg .x4 = ed := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero]; rfl
    have hu5_r : ∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → u5.getReg reg = u4.getReg reg := fun reg hreg => by
      simp only [u5, getReg_setPC]
      exact getReg_execAluList_not_mem u4 sp_165_6 reg (by rcases hreg with rfl | rfl | rfl <;> decide)
    have hu3_1312 : u3.getMem (w6Addr heap 1312) = n2 := by
      simp only [u3, getMem_setPC]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
      exact MachineState.getMem_setMem_eq
    have hu3_1320 : u3.getMem (w6Addr heap 1320) = n1 := by
      simp only [u3, getMem_setPC]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
      exact MachineState.getMem_setMem_eq
    have hu3_1328 : u3.getMem (w6Addr heap 1328) = n0 := by
      simp only [u3, getMem_setPC]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
      exact MachineState.getMem_setMem_eq
    have hu3_1336 : u3.getMem (w6Addr heap 1336) = en := by
      simp only [u3, getMem_setPC]; exact MachineState.getMem_setMem_eq
    have c14 := w6_step_ld (regions := regs) (by decide) .x10 .x3 _
      (w6_code_fp128Prep_at cfg 4189 171 rfl (by decide) _ rfl) u5 rfl (val := n2)
      (by rw [hu5_x3]; exact w6_t192_addr_eq heap 1312 0 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1312) (by decide) (by decide)) (by rw [getMem_of_mem_eq hu5_mem _]; exact hu3_1312)
    let u51 := (u5.setReg .x10 n2).setPC (pcAt 4190)
    have c15 := w6_step_ld (regions := regs) (by decide) .x11 .x3 _
      (w6_code_fp128Prep_at cfg 4190 172 rfl (by decide) _ rfl) u51 rfl (val := n1)
      (by simp only [u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_x3]; exact w6_t192_addr_eq heap 1312 1 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1320) (by decide) (by decide)) (by simp only [u51, getMem_setPC, getMem_setReg]; rw [getMem_of_mem_eq hu5_mem _]; exact hu3_1320)
    let u52 := (u51.setReg .x11 n1).setPC (pcAt 4191)
    have c16 := w6_step_ld (regions := regs) (by decide) .x12 .x3 _
      (w6_code_fp128Prep_at cfg 4191 173 rfl (by decide) _ rfl) u52 rfl (val := n0)
      (by simp only [u52, u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_x3]; exact w6_t192_addr_eq heap 1312 2 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1328) (by decide) (by decide)) (by simp only [u52, u51, getMem_setPC, getMem_setReg]; rw [getMem_of_mem_eq hu5_mem _]; exact hu3_1328)
    let u53 := (u52.setReg .x12 n0).setPC (pcAt 4192)
    have c17 := w6_step_ld (regions := regs) (by decide) .x5 .x3 _
      (w6_code_fp128Prep_at cfg 4192 174 rfl (by decide) _ rfl) u53 rfl (val := en)
      (by simp only [u53, u52, u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_x3]; exact w6_t192_addr_eq heap 1312 3 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1336) (by decide) (by decide)) (by simp only [u53, u52, u51, getMem_setPC, getMem_setReg]; rw [getMem_of_mem_eq hu5_mem _]; exact hu3_1336)
    let u54 := (u53.setReg .x5 en).setPC (pcAt 4193)
    have c18 := w6_step_sub (regions := regs) (by decide) .x5 .x5 .x4
      (w6_code_fp128Prep_at cfg 4193 175 rfl (by decide) _ rfl) u54 rfl (val := en - ed)
      (by simp only [u54, u53, u52, u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_x4])
    let u55 := (u54.setReg .x5 (en - ed)).setPC (pcAt 4194)
    have c19 := w6_step_sd (regions := regs) (by decide) .x28 .x5 _
      (w6_code_fp128Prep_at cfg 4194 176 rfl (by decide) _ rfl) u55 rfl
      (addr := w6CtrlAddr heap CTRL_TMP2) (val := en - ed)
      (by simp only [u55, u54, u53, u52, u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_r .x28 (Or.inl rfl), hu4_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide))
      (by simp only [u55, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u6 := (((((u5.setReg .x10 n2).setReg .x11 n1).setReg .x12 n0).setReg .x5 (en - ed)).setMem (w6CtrlAddr heap CTRL_TMP2) (en - ed)).setPC (pcAt 4195)
    have c_u6 : Cps (w6Image cfg) regs u5 u6 6 6 :=
      cps_finish (((((c14.trans c15).trans c16).trans c17).trans c18).trans c19)
        (by simp only [u6, u55, u54, u53, u52, u51, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, setReg_overwrite]; try rfl) rfl rfl
    have hfw6 : W6OnlyWrites heap s u6 (PrepBLoopFrom i) :=
      (hfw4.trans (W6OnlyWrites.of_mem_eq (by simp only [u5, mem_setPC, mem_execAluList, mem_setReg_eq]))).trans
        ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP2) (by decide) (Or.inl (by decide))).trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _)))
    obtain ⟨u7, st7, cy7, cDiv1, hu7_pc, hu7_mem, hu7_keep, hq1_ge, hq1_lb, hq1_ub, hst7, hcy7⟩ :=
      w6_jal_div192_at (cfg := cfg) (regs := regs) (callerIdx := 4195) (by decide) (BitVec.ofNat 21 2096016)
        (w6_code_fp128Prep_at cfg 4195 177 rfl (by decide) _ rfl) (by decide)
        u6 n2 n1 n0 d2 d1 d0 rfl
        (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_x13)
        (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_x14)
        (by simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_x15)
        hn2 hd2
    have hfw7 : W6OnlyWrites heap s u7 (PrepBLoopFrom i) := hfw6.trans (W6OnlyWrites.of_mem_eq hu7_mem)
    have hu7_28 : u7.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [hu7_keep .x28 (Or.inl rfl)]; simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_r .x28 (Or.inl rfl), hu4_28]
    have hu7_29 : u7.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu7_keep .x29 (Or.inr (Or.inl rfl))]; simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_r .x29 (Or.inr (Or.inl rfl)), hu4_29]
    have hu7_30 : u7.getReg .x30 = s.getReg .x30 := by
      rw [hu7_keep .x30 (Or.inr (Or.inr rfl))]; simp only [u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_r .x30 (Or.inr (Or.inr rfl)), hu4_30]
    have hu7_tmp2 : u7.getMem (w6CtrlAddr heap CTRL_TMP2) = en - ed := by
      rw [getMem_of_mem_eq hu7_mem _]; simp only [u6, getMem_setPC]; exact MachineState.getMem_setMem_eq
    -- Normalize 128-bit `(b_hi, b_lo, b_e)` (`4196..4203`)
    have c20 := w6_step_ld (regions := regs) (by decide) .x5 .x28 _
      (w6_code_fp128Prep_at cfg 4196 178 rfl (by decide) _ rfl) u7 hu7_pc
      (by rw [hu7_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide)) hu7_tmp2
    let e_b0 := (en - ed) + signExtend12 (BitVec.ofNat 12 4033)
    let u71 := (u7.setReg .x5 (en - ed)).setPC (pcAt 4197)
    have c21 := w6_step_addi (regions := regs) (by decide) .x5 .x5 _
      (w6_code_fp128Prep_at cfg 4197 179 rfl (by decide) _ rfl) u71 rfl (val := e_b0)
      (by simp only [u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl)
    let u72 := (u71.setReg .x5 e_b0).setPC (pcAt 4198)
    let q1hi := u7.getReg .x10; let q1lo := u7.getReg .x11
    let b_hi : Word := if BitVec.slt q1hi 0#64 then q1hi else (q1hi <<< 1) ||| (q1lo >>> 63)
    let b_lo : Word := if BitVec.slt q1hi 0#64 then q1lo else q1lo <<< 1
    let b_e  : Word := if BitVec.slt q1hi 0#64 then e_b0 else e_b0 + signExtend12 (BitVec.ofNat 12 4095)
    have hnorm1 : ∃ u8 s8 c8,
        Cps (w6Image cfg) regs u72 u8 s8 c8 ∧
        u8.pc = pcAt 4204 ∧ u8.mem = u7.mem ∧
        u8.getReg .x10 = b_hi ∧ u8.getReg .x11 = b_lo ∧ u8.getReg .x5 = b_e ∧
        u8.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        u8.getReg .x29 = BitVec.ofNat 64 heap ∧ u8.getReg .x30 = s.getReg .x30 ∧
        s8 ≤ 6 ∧ c8 ≤ 6 := by
      by_cases hneg : BitVec.slt q1hi 0#64 = true
      · have cb := w6_step_blt_lt (regions := regs) (target := 4204) (by decide) .x10 .x0 _
          (w6_code_fp128Prep_at cfg 4198 180 rfl (by decide) _ rfl) u72 rfl
          (by simp only [u72, u71, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hneg) (by decide)
        refine ⟨_, 1, 1, cb, rfl, by simp only [u72, u71, mem_setPC, mem_setReg_eq],
          by simp only [b_hi, hneg, ↓reduceIte, u72, u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl,
          by simp only [b_lo, hneg, ↓reduceIte, u72, u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl,
          by simp only [b_e, hneg, ↓reduceIte, u72, u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
          by simp only [u72, u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_28,
          by simp only [u72, u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_29,
          by simp only [u72, u71, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_30,
          by decide, by decide⟩
      · have hfal : BitVec.slt q1hi 0#64 = false := Bool.eq_false_iff.mpr hneg
        have cb := w6_step_blt_ge (regions := regs) (by decide) .x10 .x0 _
          (w6_code_fp128Prep_at cfg 4198 180 rfl (by decide) _ rfl) u72 rfl
          (by simp only [u72, u71, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hfal)
        have cs := w6_cps_alu_slice (regions := regs) sp_181_5 (by decide)
          (w6_code_slice_fp128Prep cfg 181 5 (by decide) sp_181_5 sp_181_5_eq) (by decide) (u72.setPC (pcAt 4199)) rfl
        refine ⟨_, 6, 6, cb.trans cs, rfl, by simp only [u72, u71, mem_setPC, mem_execAluList, mem_setReg_eq],
          by simp only [b_hi, hneg, ↓reduceIte, u72, u71, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl,
          by simp only [b_lo, hneg, ↓reduceIte, u72, u71, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl,
          by simp only [b_e, hneg, ↓reduceIte, u72, u71, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte],
          by simp only [u72, u71, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu7_28,
          by simp only [u72, u71, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu7_29,
          by simp only [u72, u71, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu7_30,
          by decide, by decide⟩
    obtain ⟨u8, s8, c8, cN1, hu8_pc, hu8_mem, hu8_10, hu8_11, hu8_5, hu8_28, hu8_29, hu8_30, hs8, hc8⟩ := hnorm1
    have hfw8 : W6OnlyWrites heap s u8 (PrepBLoopFrom i) := hfw7.trans (W6OnlyWrites.of_mem_eq hu8_mem)
    -- Apply `w6_prep_B_ratio_bounds`!
    set b_sq : ℝ := (values (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ) /
                    (values (CellLayout64.Cell.mk .determinant (pos + i)) : ℝ)
    have hb_pos : 0 < b_sq := div_pos (Int.cast_pos.mpr hDhi_pos) (Int.cast_pos.mpr hDlo_pos)
    have hbr_lo : (1 - (2 : ℝ) ^ (-160 : Int)) * b_sq ≤
        ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt) := by
      rw [zpow_sub₀ (by norm_num)]
      have : ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * ((2 : ℝ) ^ en.toInt / (2 : ℝ) ^ ed.toInt) =
          ((u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt) / ((u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt) := by ring
      rw [this]
      have hDlo_r : (0 : ℝ) < (values (CellLayout64.Cell.mk .determinant (pos + i)) : ℝ) := Int.cast_pos.mpr hDlo_pos
      have h1 := div_le_div_of_nonneg_right hNhi_lo hDlo_r.le
      have h2 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt)
        (by unfold u192; positivity) hDlo_hi
      dsimp only [b_sq]; rw [← mul_div_assoc]; exact h1.trans h2
    have hbr_hi : ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * (2 : ℝ) ^ (en.toInt - ed.toInt) ≤
        (1 + (2 : ℝ) ^ (-159 : Int)) * b_sq := by
      rw [zpow_sub₀ (by norm_num)]
      have : ((u192 n2 n1 n0 : ℝ) / (u192 d2 d1 d0 : ℝ)) * ((2 : ℝ) ^ en.toInt / (2 : ℝ) ^ ed.toInt) =
          ((u192 n2 n1 n0 : ℝ) * (2 : ℝ) ^ en.toInt) / ((u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt) := by ring
      rw [this]
      have hDhi_r : (0 : ℝ) < (values (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ) := Int.cast_pos.mpr hDhi_pos
      have hDlo_r : (0 : ℝ) < (values (CellLayout64.Cell.mk .determinant (pos + i)) : ℝ) := Int.cast_pos.mpr hDlo_pos
      have h1 := div_le_div₀ hDhi_r.le hNhi_hi (by positivity) hDlo_lo
      have hinv : 1 / (1 - (2 : ℝ) ^ (-160 : Int)) ≤ 1 + (2 : ℝ) ^ (-159 : Int) :=
        one_div_one_sub_two_zpow (by decide)
      have hrew : (values (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ) /
          ((1 - (2 : ℝ) ^ (-160 : Int)) * (values (CellLayout64.Cell.mk .determinant (pos + i)) : ℝ)) =
          (1 / (1 - (2 : ℝ) ^ (-160 : Int))) * b_sq := by
        dsimp only [b_sq]; rw [one_div_mul_eq_div, div_div, mul_comm (values (CellLayout64.Cell.mk .determinant (pos + i)) : ℝ)]
      rw [hrew] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hinv hb_pos.le)
    have hBspec := w6_prep_B_ratio_bounds (q2_hi := 0#64) (q2_lo := 0#64) hb_pos hR_pos hn2 hd2 hRm hen hed hRe rfl
      hbr_lo hbr_hi hq1_ge hq1_lb hq1_ub
    have hbhi_ge : 2 ^ 63 ≤ b_hi.toNat := hBspec.1
    -- Second division (`4204..4211`): `(b_hi, b_lo, 0) / (R_man, 0, 0)`
    have c22 := w6_step_ld (regions := regs) (by decide) .x6 .x28 _
      (w6_code_fp128Prep_at cfg 4204 186 rfl (by decide) _ rfl) u8 hu8_pc (val := R_exp)
      (by rw [hu8_28]; exact w6_ctrl_addr_eq heap CTRL_R_EXP (by decide))
      (hs.w6_rw hkp hp (off := CTRL_R_EXP * 8) (by decide) (by decide))
      (by rw [← w6CtrlAddr_eq, hfw8.read_ctrl (by decide) (not_prepBLoopFrom_of_lt (by decide) (by decide)) hsp]; exact hre_m)
    let u81 := (u8.setReg .x6 R_exp).setPC (pcAt 4205)
    have c23 := w6_step_sub (regions := regs) (by decide) .x5 .x5 .x6
      (w6_code_fp128Prep_at cfg 4205 187 rfl (by decide) _ rfl) u81 rfl (val := b_e - R_exp)
      (by simp only [u81, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu8_5])
    let u82 := (u81.setReg .x5 (b_e - R_exp)).setPC (pcAt 4206)
    have c24 := w6_step_sd (regions := regs) (by decide) .x28 .x5 _
      (w6_code_fp128Prep_at cfg 4206 188 rfl (by decide) _ rfl) u82 rfl
      (addr := w6CtrlAddr heap CTRL_TMP2) (val := b_e - R_exp)
      (by simp only [u82, u81, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu8_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide))
      (by simp only [u82, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u83 := (u82.setMem (w6CtrlAddr heap CTRL_TMP2) (b_e - R_exp)).setPC (pcAt 4207)
    have c25 := w6_step_addi (regions := regs) (by decide) .x12 .x0 _
      (w6_code_fp128Prep_at cfg 4207 189 rfl (by decide) _ rfl) u83 rfl (val := 0#64)
      (by rw [getReg_setPC, getReg_x0]; rfl)
    let u84 := (u83.setReg .x12 0#64).setPC (pcAt 4208)
    have c26 := w6_step_ld (regions := regs) (by decide) .x13 .x28 _
      (w6_code_fp128Prep_at cfg 4208 190 rfl (by decide) _ rfl) u84 rfl (val := R_man)
      (by simp only [u84, u83, u82, u81, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu8_28]; exact w6_ctrl_addr_eq heap CTRL_R_MAN (by decide))
      (hs.w6_rw hkp hp (off := CTRL_R_MAN * 8) (by decide) (by decide))
      (by
        simp only [u84, u83, u82, u81, getMem_setPC, getMem_setReg]
        rw [← w6CtrlAddr_eq, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setPC, getMem_setReg, getMem_setPC, getMem_setReg]
        rw [hfw8.read_ctrl (by decide) (not_prepBLoopFrom_of_lt (by decide) (by decide)) hsp]; exact hrm_m)
    let u85 := (u84.setReg .x13 R_man).setPC (pcAt 4209)
    have c27 := w6_cps_alu_slice (regions := regs) sp_191_2 (by decide)
      (w6_code_slice_fp128Prep cfg 191 2 (by decide) sp_191_2 sp_191_2_eq) (by decide) u85 rfl
    let u9_base := (((((u8.setReg .x6 R_exp).setReg .x5 (b_e - R_exp)).setMem (w6CtrlAddr heap CTRL_TMP2) (b_e - R_exp)).setReg .x12 0#64).setReg .x13 R_man)
    let u9 := (execAluList u9_base sp_191_2).setPC (pcAt 4211)
    have c_u9 : Cps (w6Image cfg) regs u8 u9 7 7 :=
      cps_finish (((((c22.trans c23).trans c24).trans c25).trans c26).trans c27)
        (by simp only [u9, u9_base, u85, u84, u83, u82, u81, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, execAluList_setPC_comm]; try rfl) rfl rfl
    have hfw9 : W6OnlyWrites heap s u9 (PrepBLoopFrom i) := by
      have hm_pre : ((u8.setReg .x6 R_exp).setReg .x5 (b_e - R_exp)).mem = u8.mem := by simp only [mem_setReg_eq]
      have hm_post : u9.mem = (((u8.setReg .x6 R_exp).setReg .x5 (b_e - R_exp)).setMem (w6CtrlAddr heap CTRL_TMP2) (b_e - R_exp)).mem := by
        simp only [u9, u9_base, mem_setPC, mem_execAluList, mem_setReg_eq]
      exact (hfw8.trans (W6OnlyWrites.of_mem_eq hm_pre)).trans
        ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP2) (by decide) (Or.inl (by decide))).trans
          (W6OnlyWrites.of_mem_eq hm_post))
    obtain ⟨u10, st10, cy10, cDiv2, hu10_pc, hu10_mem, hu10_keep, hq2_ge, hq2_lb, hq2_ub, hst10, hcy10⟩ :=
      w6_jal_div192_at (cfg := cfg) (regs := regs) (callerIdx := 4211) (by decide) (BitVec.ofNat 21 2095952)
        (w6_code_fp128Prep_at cfg 4211 193 rfl (by decide) _ rfl) (by decide)
        u9 b_hi b_lo 0#64 R_man 0#64 0#64 rfl
        (by simp only [u9, u9_base, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu8_10)
        (by simp only [u9, u9_base, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu8_11)
        (by simp only [u9, u9_base, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte])
        (by simp only [u9, u9_base, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte])
        (by simp only [u9, u9_base, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl)
        (by simp only [u9, u9_base, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl)
        hbhi_ge hRm
    have hfw10 : W6OnlyWrites heap s u10 (PrepBLoopFrom i) := hfw9.trans (W6OnlyWrites.of_mem_eq hu10_mem)
    have hu10_28 : u10.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [hu10_keep .x28 (Or.inl rfl)]; simp only [u9, u9_base, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu8_28
    have hu10_29 : u10.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu10_keep .x29 (Or.inr (Or.inl rfl))]; simp only [u9, u9_base, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu8_29
    have hu10_30 : u10.getReg .x30 = s.getReg .x30 := by
      rw [hu10_keep .x30 (Or.inr (Or.inr rfl))]; simp only [u9, u9_base, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu8_30
    have hu10_tmp2 : u10.getMem (w6CtrlAddr heap CTRL_TMP2) = b_e - R_exp := by
      have hm : u10.mem = u9_base.mem := by rw [hu10_mem]; simp [u9, mem_setPC, mem_execAluList]
      rw [getMem_of_mem_eq hm _]; simp only [u9_base, getMem_setReg]; exact MachineState.getMem_setMem_eq
    -- Normalize `(Bm, Be)` (`4212..4215`)
    have c28 := w6_step_ld (regions := regs) (by decide) .x5 .x28 _
      (w6_code_fp128Prep_at cfg 4212 194 rfl (by decide) _ rfl) u10 hu10_pc
      (by rw [hu10_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide)) hu10_tmp2
    let q2hi := u10.getReg .x10; let q2lo := u10.getReg .x11
    let Bm : Word := if BitVec.slt q2hi 0#64 then q2hi else q2hi <<< 1
    let Be : Word := if BitVec.slt q2hi 0#64 then b_e - R_exp else (b_e - R_exp) + signExtend12 (BitVec.ofNat 12 4095)
    have hBspec2 := (w6_prep_B_ratio_bounds (q2_hi := q2hi) (q2_lo := q2lo) hb_pos hR_pos hn2 hd2 hRm hen hed hRe rfl
      hbr_lo hbr_hi hq1_ge hq1_lb hq1_ub).2 hq2_ge hq2_lb hq2_ub
    obtain ⟨hBm_ge, _, hBm_lo, hBm_hi⟩ := hBspec2
    -- Prove `-75 ≤ Be.toInt ≤ 75` from `hrange i hi_lt`!
    have hBe_range : -127 ≤ Be.toInt ∧ Be.toInt ≤ 127 := by
      have ⟨hr_lo, hr_hi⟩ := hrange i hi_lt
      have hBm_r_lo : (2 : ℝ) ^ 63 ≤ (Bm.toNat : ℝ) := by exact_mod_cast hBm_ge
      have hBm_r_hi : (Bm.toNat : ℝ) < (2 : ℝ) ^ 64 := by exact_mod_cast Bm.isLt
      have hpow_lo : (2 : ℝ) ^ Be.toInt ≤ (Bm.toNat : ℝ) * (2 : ℝ) ^ (Be.toInt - 63) := by
        have h1 : (2 : ℝ) ^ Be.toInt = (2 : ℝ) ^ 63 * (2 : ℝ) ^ (Be.toInt - 63) := by
          rw [← zpow_natCast (2 : ℝ) 63, ← zpow_add₀ (by norm_num)]
          exact congrArg ((2 : ℝ) ^ ·) (by ring)
        rw [h1]; exact mul_le_mul_of_nonneg_right hBm_r_lo (by positivity)
      have hpow_hi : (Bm.toNat : ℝ) * (2 : ℝ) ^ (Be.toInt - 63) < (2 : ℝ) ^ (Be.toInt + 1) := by
        have h1 : (2 : ℝ) ^ (Be.toInt + 1) = (2 : ℝ) ^ 64 * (2 : ℝ) ^ (Be.toInt - 63) := by
          rw [← zpow_natCast (2 : ℝ) 64, ← zpow_add₀ (by norm_num)]
          exact congrArg ((2 : ℝ) ^ ·) (by ring)
        rw [h1]; exact mul_lt_mul_of_pos_right hBm_r_hi (by positivity)
      have hub : (2 : ℝ) ^ Be.toInt < (2 : ℝ) ^ (84 : Int) := by
        have h1 : (1 + (2 : ℝ) ^ (-158 : Int)) * (b_sq / f64Val R_man R_exp) ≤ 2 * (2 : ℝ) ^ (82 : Int) := by
          have h1a : (1 + (2 : ℝ) ^ (-158 : Int)) ≤ 2 := by
            have hh := two_zpow_le_half (k := -158) (by decide)
            generalize (2 : ℝ) ^ (-158 : Int) = e158 at hh ⊢; linarith only [hh]
          exact mul_le_mul h1a hr_hi (div_nonneg hb_pos.le hR_pos.le) (by norm_num)
        have h2 : (2 : ℝ) * (2 : ℝ) ^ (82 : Int) < (2 : ℝ) ^ (84 : Int) := by
          rw [show (2 : ℝ) * (2 : ℝ) ^ (82 : Int) = (2 : ℝ) ^ (1 : Int) * (2 : ℝ) ^ (82 : Int) by simp,
            ← zpow_add₀ (by norm_num)]
          exact two_zpow_lt_zpow (by decide)
        exact ((hpow_lo.trans hBm_hi).trans h1).trans_lt h2
      have hlb : (2 : ℝ) ^ (-84 : Int) < (2 : ℝ) ^ (Be.toInt + 1) := by
        have h1 : (1 / 2) * (2 : ℝ) ^ (-82 : Int) ≤ (1 - (2 : ℝ) ^ (-58 : Int)) * (b_sq / f64Val R_man R_exp) := by
          have h1a : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-58 : Int) := one_sub_two_zpow_ge_half (by decide)
          exact mul_le_mul h1a hr_lo (two_zpow_nonneg (-82)) (one_sub_two_zpow_nonneg (by decide))
        have h2 : (2 : ℝ) ^ (-84 : Int) < (1 / 2) * (2 : ℝ) ^ (-82 : Int) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : Int) by norm_num, ← zpow_add₀ (by norm_num)]; exact two_zpow_lt_zpow (by decide)
        exact (h2.trans_le (h1.trans hBm_lo)).trans hpow_hi
      have hlt_up : Be.toInt < 84 := by
        by_contra hge; push_neg at hge
        exact not_le_of_gt hub (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge)
      have hlt_dn : -84 < Be.toInt + 1 := by
        by_contra hle; push_neg at hle
        exact not_le_of_gt hlb (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle)
      exact ⟨by linarith only [hlt_dn], by linarith only [hlt_up]⟩
    let u101 := (u10.setReg .x5 (b_e - R_exp)).setPC (pcAt 4213)
    have hnorm2 : ∃ u11 s11 c11,
        Cps (w6Image cfg) regs u101 u11 s11 c11 ∧
        u11.pc = pcAt 4216 ∧ u11.mem = u10.mem ∧
        u11.getReg .x10 = Bm ∧ u11.getReg .x5 = Be ∧
        u11.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        u11.getReg .x29 = BitVec.ofNat 64 heap ∧ u11.getReg .x30 = s.getReg .x30 ∧
        s11 ≤ 3 ∧ c11 ≤ 3 := by
      by_cases hneg : BitVec.slt q2hi 0#64 = true
      · have cb := w6_step_blt_lt (regions := regs) (target := 4216) (by decide) .x10 .x0 _
          (w6_code_fp128Prep_at cfg 4213 195 rfl (by decide) _ rfl) u101 rfl
          (by simp only [u101, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hneg) (by decide)
        refine ⟨_, 1, 1, cb, rfl, by simp only [u101, mem_setPC, mem_setReg_eq],
          by simp only [Bm, hneg, ↓reduceIte, u101, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl,
          by simp only [Be, hneg, ↓reduceIte, u101, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
          by simp only [u101, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu10_28,
          by simp only [u101, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu10_29,
          by simp only [u101, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu10_30,
          by decide, by decide⟩
      · have hfal : BitVec.slt q2hi 0#64 = false := Bool.eq_false_iff.mpr hneg
        have cb := w6_step_blt_ge (regions := regs) (by decide) .x10 .x0 _
          (w6_code_fp128Prep_at cfg 4213 195 rfl (by decide) _ rfl) u101 rfl
          (by simp only [u101, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hfal)
        have cs := w6_cps_alu_slice (regions := regs) sp_196_2 (by decide)
          (w6_code_slice_fp128Prep cfg 196 2 (by decide) sp_196_2 sp_196_2_eq) (by decide) (u101.setPC (pcAt 4214)) rfl
        refine ⟨_, 3, 3, cb.trans cs, rfl, by simp only [u101, mem_setPC, mem_execAluList, mem_setReg_eq],
          by simp only [Bm, hneg, ↓reduceIte, u101, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl,
          by simp only [Be, hneg, ↓reduceIte, u101, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte],
          by simp only [u101, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu10_28,
          by simp only [u101, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu10_29,
          by simp only [u101, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu10_30,
          by decide, by decide⟩
    obtain ⟨u11, st11, cy11, cN2, hu11_pc, hu11_mem, hu11_10, hu11_5, hu11_28, hu11_29, hu11_30, hs11, hc11⟩ := hnorm2
    have hfw11 : W6OnlyWrites heap s u11 (PrepBLoopFrom i) := hfw10.trans (W6OnlyWrites.of_mem_eq hu11_mem)
    -- Both clamp checks pass (`4216..4221` -> `4224`), pack `wB`, store `B[i]`, increment `i`, loop (`4224..4239`)!
    have c29 := w6_step_addi (regions := regs) (by decide) .x6 .x0 _
      (w6_code_fp128Prep_at cfg 4216 198 rfl (by decide) _ rfl) u11 hu11_pc
      (val := signExtend12 (BitVec.ofNat 12 3969)) (by rw [getReg_x0]; simp)
    have hge_m127 : BitVec.slt Be (signExtend12 (BitVec.ofNat 12 3969)) = false := by
      have hm127 : (signExtend12 (BitVec.ofNat 12 3969)).toInt = -127 := by decide
      rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, hm127]; exact not_lt.mpr hBe_range.1
    let u111 := (u11.setReg .x6 (signExtend12 (BitVec.ofNat 12 3969))).setPC (pcAt 4217)
    have c30 := w6_step_bge_ge (regions := regs) (target := 4220) (by decide) .x5 .x6 _
      (w6_code_fp128Prep_at cfg 4217 199 rfl (by decide) _ rfl) u111 rfl
      (by simp only [u111, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu11_5]; exact hge_m127) (by decide)
    let u112 := u111.setPC (pcAt 4220)
    have c31 := w6_step_addi (regions := regs) (by decide) .x6 .x0 _
      (w6_code_fp128Prep_at cfg 4220 202 rfl (by decide) _ rfl) u112 rfl
      (val := signExtend12 (BitVec.ofNat 12 128)) (by rw [getReg_setPC, getReg_x0]; simp)
    have hlt_128 : BitVec.slt Be (signExtend12 (BitVec.ofNat 12 128)) = true := by
      have h128 : (signExtend12 (BitVec.ofNat 12 128)).toInt = 128 := by decide
      rw [BitVec.slt_iff_toInt_lt, h128]; exact Int.lt_of_le_of_lt hBe_range.2 (by decide)
    let u113 := (u112.setReg .x6 (signExtend12 (BitVec.ofNat 12 128))).setPC (pcAt 4221)
    have c32 := w6_step_blt_lt (regions := regs) (target := 4224) (by decide) .x5 .x6 _
      (w6_code_fp128Prep_at cfg 4221 203 rfl (by decide) _ rfl) u113 rfl
      (by simp only [u113, u112, u111, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu11_5]; exact hlt_128) (by decide)
    let u114 := u113.setPC (pcAt 4224)
    have c33 := w6_cps_alu_slice (regions := regs) sp_206_5 (by decide)
      (w6_code_slice_fp128Prep cfg 206 5 (by decide) sp_206_5 sp_206_5_eq) (by decide) u114 rfl
    let wB : Word := ((Bm >>> 8) <<< 8) ||| ((Be + signExtend12 (BitVec.ofNat 12 128)) &&& signExtend12 (BitVec.ofNat 12 255))
    let u12 := (execAluList ((u11.setReg .x6 (signExtend12 (BitVec.ofNat 12 128)))) sp_206_5).setPC (pcAt 4229)
    have c_u12 : Cps (w6Image cfg) regs u11 u12 9 9 :=
      cps_finish ((((c29.trans c30).trans c31).trans c32).trans c33)
        (by simp only [u12, u114, u113, u112, u111, setPC_setReg_comm, setPC_overwrite, setReg_overwrite, execAluList_setPC_comm]; rfl) rfl rfl
    have hu12_x10 : u12.getReg .x10 = wB := by
      simp only [u12, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu11_10, hu11_5]; rfl
    have hu12_28 : u12.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      simp only [u12, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu11_28
    have hu12_29 : u12.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [u12, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu11_29
    have hu12_30 : u12.getReg .x30 = s.getReg .x30 := by
      simp only [u12, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu11_30
    have hu12_i : u12.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 i := by
      -- `CTRL_TMP0` has NOT been written yet in this iteration!
      have h1 : u12.mem = u9_base.mem := by simp only [u12, mem_setPC, mem_execAluList, mem_setReg_eq, hu11_mem, hu10_mem, u9]
      rw [getMem_of_mem_eq h1 _]
      simp only [u9_base, getMem_setReg]
      rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setReg, getMem_setReg]
      rw [getMem_of_mem_eq hu8_mem _, getMem_of_mem_eq hu7_mem _]
      simp only [u6, getMem_setPC]
      rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setReg, getMem_setReg, getMem_setReg, getMem_setReg]
      rw [getMem_of_mem_eq hu5_mem _]
      simp only [u3, getMem_setPC, w6CtrlAddr_eq]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
      rw [← w6CtrlAddr_eq, getMem_of_mem_eq (by simp only [u2, mem_setPC, mem_execAluList] : u2.mem = u1.mem) _,
        getMem_of_mem_eq hu1_mem _]
      simp only [u01, getMem_setPC]
      rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_of_mem_eq hu0_mem _]
      exact hi_m
    have c34 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4229 211 rfl (by decide) _ rfl) u12 rfl
      (by rw [hu12_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hu12_i
    let u121 := (u12.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt 4230)
    have c35 := w6_cps_alu_slice (regions := regs) sp_212_5 (by decide)
      (w6_code_slice_fp128Prep cfg 212 5 (by decide) sp_212_5 sp_212_5_eq) (by decide) u121 rfl
    let u122 := (execAluList u121 sp_212_5).setPC (pcAt 4235)
    have hi160 : i < 192 := by omega
    have hb_off_ok := w6_b_off_ok hi160
    have hu122_x3 : u122.getReg .x3 = w6BAddr heap i := by
      have h28 : u121.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
        dsimp only [u121]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hu12_28
      have h2 : u121.getReg .x2 = BitVec.ofNat 64 i := by
        dsimp only [u121]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]
      simp only [u122, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, h28, h2]
      exact w6_b_addr_eq heap i hi160
    have hu122_keep : ∀ reg, reg ≠ .x2 → reg ≠ .x3 → u122.getReg reg = u12.getReg reg := fun reg h2 h3 => by
      dsimp only [u122]; rw [getReg_setPC, getReg_execAluList_not_mem u121 sp_212_5 reg (by simp [aluDestReg, h2, h3])]
      dsimp only [u121]; rw [getReg_setPC, getReg_setReg_ne _ _ _ h2.symm]
    have c36 := w6_step_sd (regions := regs) (by decide) .x3 .x10 _
      (w6_code_fp128Prep_at cfg 4235 217 rfl (by decide) _ rfl) u122 rfl
      (addr := w6BAddr heap i) (val := wB)
      (by rw [hu122_x3, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero])
      (hs.w6_rw hkp hp (off := W6_B_OFF + i * 8) hb_off_ok.1 hb_off_ok.2.1)
      (by rw [hu122_keep .x10 (by decide) (by decide)]; exact hu12_x10)
    let u123 := (u122.setMem (w6BAddr heap i) wB).setPC (pcAt 4236)
    have c37 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4236 218 rfl (by decide) _ rfl) u123 rfl (val := BitVec.ofNat 64 i)
      (by dsimp only [u123]; rw [getReg_setPC, getReg_setMem, hu122_keep .x28 (by decide) (by decide), hu12_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide))
      (by
        simp only [u123, getMem_setPC, w6CtrlAddr_eq, w6BAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) hb_off_ok.1 hb_off_ok.2.2 hsp)]
        simp only [u122, u121, getMem_setPC, getMem_execAluList, getMem_setReg, ← w6CtrlAddr_eq]; exact hu12_i)
    let u124 := (u123.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt 4237)
    have c38 := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (w6_code_fp128Prep_at cfg 4237 219 rfl (by decide) _ rfl) u124 rfl
      (val := BitVec.ofNat 64 (i + 1)) (by simp only [u124, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact w6_ofNat_add1 (Nat.lt_trans (Nat.add_lt_add_right hi160 1) (by decide)))
    let u125 := (u124.setReg .x2 (BitVec.ofNat 64 (i + 1))).setPC (pcAt 4238)
    have c39 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
      (w6_code_fp128Prep_at cfg 4238 220 rfl (by decide) _ rfl) u125 rfl
      (addr := w6CtrlAddr heap CTRL_TMP0) (val := BitVec.ofNat 64 (i + 1))
      (by dsimp only [u125, u124, u123]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, getReg_setMem, hu122_keep .x28 (by decide) (by decide), hu12_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide))
      (by simp only [u125, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u126 := (u125.setMem (w6CtrlAddr heap CTRL_TMP0) (BitVec.ofNat 64 (i + 1))).setPC (pcAt 4239)
    have c40 := w6_step_jal_x0 (regions := regs) (target := 4156) (by decide) (BitVec.ofNat 21 2096820)
      (w6_code_fp128Prep_at cfg 4239 221 rfl (by decide) _ rfl) u126 rfl (by decide)
    let uNext := ((((((execAluList (u12.setReg .x2 (BitVec.ofNat 64 i)) sp_212_5).setMem (w6BAddr heap i) wB).setReg .x2 (BitVec.ofNat 64 (i + 1))).setMem (w6CtrlAddr heap CTRL_TMP0) (BitVec.ofNat 64 (i + 1))))).setPC (pcAt 4156)
    have c_end : Cps (w6Image cfg) regs u12 uNext 11 11 :=
      cps_finish ((((((c34.trans c35).trans c36).trans c37).trans c38).trans c39).trans c40)
        (by simp only [uNext, u126, u125, u124, u123, u122, u121, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, setReg_overwrite, execAluList_setPC_comm]) rfl rfl
    have hfwN : W6OnlyWrites heap s uNext (PrepBLoopFrom i) := by
      have hm12 : (execAluList (u12.setReg .x2 (BitVec.ofNat 64 i)) sp_212_5).mem = u11.mem := by
        simp only [u12, mem_setPC, mem_execAluList, mem_setReg_eq]
      exact ((hfw11.trans (W6OnlyWrites.of_mem_eq hm12)).trans
        (W6OnlyWrites.setMem_w6 (s := execAluList (u12.setReg .x2 (BitVec.ofNat 64 i)) sp_212_5) (off := W6_B_OFF + i * 8) (v := wB) hb_off_ok.1 hb_off_ok.2.1 (Or.inr ⟨i, le_rfl, hi160, rfl⟩))).trans
        ((W6OnlyWrites.of_mem_eq (mem_setReg_eq _ _ _)).trans
          ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP0) (by decide) (Or.inl (by decide))).trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _))))
    have hpack := packB56_spec Bm Be hBm_ge hBe_range.1 hBe_range.2
    have hwB_ok : wB ≠ 0#64 ∧
        2 ^ 63 ≤ ((wB >>> 8) <<< 8).toNat ∧
        (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq / f64Val R_man R_exp) ≤ unpackB56Val wB ∧
        unpackB56Val wB ≤ (1 + (2 : ℝ) ^ (-158 : Int)) * (b_sq / f64Val R_man R_exp) := by
      refine ⟨hpack.1, hpack.2.2.2.2, ?_, hpack.2.2.2.1.trans hBm_hi⟩
      have hcomb : (1 - (2 : ℝ) ^ (-54 : Int)) ≤ (1 - (2 : ℝ) ^ (-55 : Int)) * (1 - (2 : ℝ) ^ (-58 : Int)) := by
        have h1 := one_sub_mul_one_sub_ge (two_zpow_nonneg (-55)) (two_zpow_nonneg (-58))
        have h2 : (2 : ℝ) ^ (-58 : Int) ≤ (2 : ℝ) ^ (-55 : Int) := two_zpow_le_zpow (by decide)
        have h3 : (2 : ℝ) ^ (-54 : Int) = 2 * (2 : ℝ) ^ (-55 : Int) := by
          rw [show (-54 : Int) = -55 + 1 from rfl, zpow_add₀ (by norm_num), zpow_one, mul_comm]
        generalize (2 : ℝ) ^ (-54 : Int) = e54 at h3 ⊢
        generalize (2 : ℝ) ^ (-55 : Int) = e55 at h1 h2 h3 ⊢
        generalize (2 : ℝ) ^ (-58 : Int) = e58 at h1 h2 ⊢
        linarith only [h1, h2, h3]
      have hmul := mul_le_mul_of_nonneg_left hBm_lo (one_sub_two_zpow_nonneg (k := -55) (by decide))
      have hnn : 0 ≤ b_sq / f64Val R_man R_exp := div_nonneg hb_pos.le hR_pos.le
      calc (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq / f64Val R_man R_exp)
          ≤ ((1 - (2 : ℝ) ^ (-55 : Int)) * (1 - (2 : ℝ) ^ (-58 : Int))) * (b_sq / f64Val R_man R_exp) :=
            mul_le_mul_of_nonneg_right hcomb hnn
        _ = (1 - (2 : ℝ) ^ (-55 : Int)) * ((1 - (2 : ℝ) ^ (-58 : Int)) * (b_sq / f64Val R_man R_exp)) := by rw [mul_assoc]
        _ ≤ (1 - (2 : ℝ) ^ (-55 : Int)) * ((Bm.toNat : ℝ) * (2 : ℝ) ^ (Be.toInt - 63)) := hmul
        _ ≤ unpackB56Val wB := hpack.2.2.1
    have hbody := (((((((c_u0.trans c5).trans cExt1).trans c_u3).trans ((c11.trans c12).trans cExt2)).trans
      ((c13.trans c_u6).trans cDiv1)).trans (((c20.trans c21).trans cN1).trans ((c_u9.trans cDiv2).trans ((c28.trans cN2).trans (c_u12.trans c_end))))))
    obtain ⟨t, stR, cyR, cRest, ht_pc, ht28, ht29, ht30, hfwR, htB, hstR, hcyR⟩ :=
      ih (i + 1) (by linarith only [hrem]) uNext rfl
        (by simp only [uNext, getReg_setPC, getReg_setMem, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu12_28)
        (by simp only [uNext, getReg_setPC, getReg_setMem, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu12_29)
        (hfwN.realizes hreal hsp)
        (by rw [hfwN.read_ctrl (by decide) (not_prepBLoopFrom_of_lt (by decide) (by decide)) hsp]; exact hpos_m)
        (by rw [hfwN.read_ctrl (by decide) (not_prepBLoopFrom_of_lt (by decide) (by decide)) hsp]; exact hrm_m)
        (by rw [hfwN.read_ctrl (by decide) (not_prepBLoopFrom_of_lt (by decide) (by decide)) hsp]; exact hre_m)
        (by rw [hfwN.read_ctrl (by decide) (not_prepBLoopFrom_of_lt (by decide) (by decide)) hsp]; exact hse_m)
        (by simp only [uNext, getMem_setPC]; exact MachineState.getMem_setMem_eq)
    have hfwR_mono : W6OnlyWrites heap uNext t (PrepBLoopFrom i) :=
      hfwR.mono fun off hp => by rcases hp with h | ⟨idx, h1, h2, h3⟩; exact Or.inl h; exact Or.inr ⟨idx, Nat.le_of_succ_le h1, h2, h3⟩
    refine ⟨t, _, _, hbody.trans cRest, ht_pc, ht28, ht29, ?_, hfwN.trans hfwR_mono, ?_,
      by have h1 : sp_161_3.length = 3 := rfl; have h2 : sp_165_6.length = 6 := rfl; linarith only [hst1, hst4, hst7, hs8, hst10, hs11, hstR, h1, h2],
      by have h1 : aluCycles sp_161_3 = 3 := rfl; have h2 : aluCycles sp_165_6 = 6 := rfl; linarith only [hcy1, hcy4, hcy7, hc8, hcy10, hc11, hcyR, h1, h2]⟩
    · rw [ht30]; simp only [uNext, getReg_setPC, getReg_setMem, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu12_30
    · intro idx h1 h2
      by_cases heq : idx = i
      · subst idx
        have hBi : t.getMem (w6BAddr heap i) = wB := by
          unfold w6BAddr
          rw [hfwR.read_w6 hb_off_ok.1 hb_off_ok.2.1 (not_prepBLoopFrom_self i) hsp]
          simp only [uNext, getMem_setPC, w6CtrlAddr_eq]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hb_off_ok.1 (by decide) hb_off_ok.2.2.symm hsp),
            getMem_setReg]
          exact MachineState.getMem_setMem_eq
        dsimp only; rw [show w6Heap cfg p k a b = heap from rfl, hBi]; exact hwB_ok
      · exact htB idx (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 (Ne.symm heq))) h2


/-! ## Section 7: `w6_prep_Mj_loop_at`, `w6_prep_Mi_loop_at`, and Master `w6_fp128_prep_at` -/

private theorem w6_mu_off_bounds (i j w : Nat) (hi : i < 192) (hj : j < 192) (hw : w < 2) :
    W6_MU_OFF + ((i * 192 + j) * 2 + w) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
    (W6_MU_OFF + ((i * 192 + j) * 2 + w) * 8) % 8 = 0 := by
  have hex := w6_extra_bytes_val
  have hmu := w6_mu_off_val
  omega

/-- Inner body of `prep_Mj_loop` (`4282 → 4328`): converts extracted `nu[pos+j, pos+i]` and cached `D_{pos+i+1}`
into signed 128-bit Q126 `(res_hi, res_lo)` in `(x10, x11)` with error `≤ 2^{-124}`! -/
private theorem w6_prep_Mj_body_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (pos s_eff i j : Nat) (hse160 : s_eff ≤ 180) (hpos_se : pos + s_eff ≤ 1024)
    (hj_gt : i < j) (hj_lt : j < s_eff)
    (values : Heap)
    (hD_pos : 0 < values (CellLayout64.Cell.mk .determinant (pos + i + 1)))
    (hsr : ∀ j', i < j' → j' < s_eff →
      2 * |values (CellLayout64.Cell.mk .nu (1024 * (pos + j') + (pos + i)))| ≤
        values (CellLayout64.Cell.mk .determinant (pos + i + 1)))
    (d2 d1 d0 ed : Word) (hd2 : 2 ^ 63 ≤ d2.toNat) (hed : |ed.toInt| ≤ 2 ^ 25)
    (hD_lo : (1 - (2 : ℝ) ^ (-160 : Int)) * (values (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ) ≤
      (u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt)
    (hD_hi : (u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt ≤
      (values (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ))
    (s u1 : State) (hu1_pc : u1.pc = pcAt 4282) (hu1_mem_s : u1.mem = s.mem)
    (hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hu1_30 : u1.getReg .x30 = s.getReg .x30)
    (hd0_m : s.getMem (w6Addr (w6Heap cfg p k a b) 1312) = d2)
    (hd1_m : s.getMem (w6Addr (w6Heap cfg p k a b) 1320) = d1)
    (hd2_m : s.getMem (w6Addr (w6Heap cfg p k a b) 1328) = d0)
    (hd3_m : s.getMem (w6Addr (w6Heap cfg p k a b) 1336) = ed)
    (hu1_val :
      let nuCell := CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i))
      if values nuCell = 0 then
        u1.getReg .x10 = 0#64 ∧ u1.getReg .x11 = 0#64 ∧ u1.getReg .x12 = 0#64 ∧
        u1.getReg .x13 = 0#64 ∧ u1.getReg .x14 = 0#64
      else
        2 ^ 63 ≤ (u1.getReg .x10).toNat ∧
        |(u1.getReg .x13).toInt| ≤ 2 ^ 25 ∧
        u1.getReg .x14 = (if values nuCell < 0 then 1#64 else 0#64) ∧
        (1 - (2 : ℝ) ^ (-160 : Int)) * (((values nuCell).natAbs : Nat) : ℝ) ≤
          (u192 (u1.getReg .x10) (u1.getReg .x11) (u1.getReg .x12) : ℝ) * (2 : ℝ) ^ (u1.getReg .x13).toInt ∧
        (u192 (u1.getReg .x10) (u1.getReg .x11) (u1.getReg .x12) : ℝ) * (2 : ℝ) ^ (u1.getReg .x13).toInt ≤
          (((values nuCell).natAbs : Nat) : ℝ)) :
    let nuCell := CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i))
    ∃ uSt stJ cyJ res_hi res_lo,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) u1 uSt stJ cyJ ∧
      uSt.pc = pcAt 4328 ∧
      uSt.getReg .x10 = res_hi ∧ uSt.getReg .x11 = res_lo ∧
      uSt.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      uSt.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      uSt.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites (w6Heap cfg p k a b) s uSt (fun off => off = 136 ∨ off = 144) ∧
      |s128 res_hi res_lo| ≤ 2 ^ 125 + 4 ∧
      |((s128 res_hi res_lo : ℝ) / (2 : ℝ) ^ 126) - (values nuCell : ℝ) / (values (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ)| ≤ 5 * (2 : ℝ) ^ (-127 : Int) ∧
      stJ ≤ 4300 ∧ cyJ ≤ 4300 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let nuCell := CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i))
  change u1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) at hu1_28
  change u1.getReg .x29 = BitVec.ofNat 64 heap at hu1_29
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  by_cases hnu0 : values nuCell = 0
  · -- Zero branch (`4282 → 4326..4327 → 4328`)!
    rw [if_pos hnu0] at hu1_val
    have cBeq := w6_step_beq_eq (regions := regs) (target := 4326) (by decide) .x10 .x0 _
      (w6_code_fp128Prep_at cfg 4282 264 rfl (by decide) _ rfl) u1 hu1_pc (by rw [hu1_val.1, getReg_x0]) (by decide)
    let uZ0 := u1.setPC (pcAt 4326)
    have cZ := w6_cps_alu_slice (regions := regs) sp_308_2 (by decide)
      (w6_code_slice_fp128Prep cfg 308 2 (by decide) sp_308_2 sp_308_2_eq) (by decide) uZ0 rfl
    let uZ := (execAluList uZ0 sp_308_2).setPC (pcAt 4328)
    refine ⟨uZ, 3, 3, 0#64, 0#64, cBeq.trans cZ, rfl,
      by simp only [uZ, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide,
      by simp only [uZ, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide,
      by simp only [uZ, uZ0, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu1_28,
      by simp only [uZ, uZ0, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu1_29,
      by simp only [uZ, uZ0, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu1_30,
      W6OnlyWrites.of_mem_eq (by simp only [uZ, uZ0, mem_setPC, mem_execAluList, hu1_mem_s]),
      by unfold s128; simp,
      by rw [hnu0]; unfold s128; simp, by omega, by omega⟩
  · -- Nonzero branch (`4282` not taken → `4283..4292` div192 → shift → sign → `4328`)!
    rw [if_neg hnu0] at hu1_val
    obtain ⟨hn2, hen, hsgn, hN_lo, hN_hi⟩ := hu1_val
    let n2 := u1.getReg .x10; let n1 := u1.getReg .x11; let n0 := u1.getReg .x12
    let en := u1.getReg .x13; let sgnW := u1.getReg .x14
    have hn2_ne0 : n2 ≠ 0#64 := fun heq => by
      have := congrArg BitVec.toNat heq; simp only [n2, BitVec.toNat_zero] at this; omega
    have cBne := w6_step_beq_ne (regions := regs) (by decide) .x10 .x0 _
      (w6_code_fp128Prep_at cfg 4282 264 rfl (by decide) _ rfl) u1 hu1_pc (by rw [getReg_x0]; exact hn2_ne0)
    let u1a := u1.setPC (pcAt 4283)
    have cSgn := w6_step_sd (regions := regs) (by decide) .x28 .x14 _
      (w6_code_fp128Prep_at cfg 4283 265 rfl (by decide) _ rfl) u1a rfl
      (addr := w6CtrlAddr heap CTRL_TMP3) (val := sgnW)
      (by rw [getReg_setPC, hu1_28]; exact w6_ctrl_addr_eq heap CTRL_TMP3 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP3 * 8) (by decide) (by decide)) (by rw [getReg_setPC])
    let u1b := (u1a.setMem (w6CtrlAddr heap CTRL_TMP3) sgnW).setPC (pcAt 4284)
    have cPtr := w6_cps_alu_slice (regions := regs) sp_266_2 (by decide)
      (w6_code_slice_fp128Prep cfg 266 2 (by decide) sp_266_2 sp_266_2_eq) (by decide) u1b rfl
    let u2 := (execAluList u1b sp_266_2).setPC (pcAt 4286)
    have hu2_x3 : u2.getReg .x3 = BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 1312) := by
      simp only [u2, u1b, u1a, getReg_setPC, getReg_setMem, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu1_28]; simp
    have hu2_r : ∀ reg, reg ≠ .x3 → u2.getReg reg = u1.getReg reg := fun reg hne => by
      simp only [u2, getReg_setPC]; rw [getReg_execAluList_not_mem u1b sp_266_2 reg (by simp [aluDestReg, hne])]; simp only [u1b, u1a, getReg_setPC, getReg_setMem]
    have hu2_d : ∀ k < 4, u2.getMem (w6Addr heap (1312 + 8 * k)) = s.getMem (w6Addr heap (1312 + 8 * k)) := fun k hk => by
      have hm : u2.mem = (u1a.setMem (w6CtrlAddr heap CTRL_TMP3) sgnW).mem := by simp only [u2, u1b, mem_setPC, mem_execAluList]
      rw [getMem_of_mem_eq hm _, w6CtrlAddr_eq]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by have := w6_extra_bytes_val; omega) (by decide) (by unfold CTRL_TMP3; omega) hsp)]
      simp only [u1a, getMem_setPC]; exact getMem_of_mem_eq hu1_mem_s _
    have cLed := w6_step_ld (regions := regs) (by decide) .x4 .x3 _
      (w6_code_fp128Prep_at cfg 4286 268 rfl (by decide) _ rfl) u2 rfl (val := ed)
      (by rw [hu2_x3]; exact w6_t192_addr_eq heap 1312 3 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1336) (by decide) (by decide)) (by rw [hu2_d 3 (by decide)]; exact hd3_m)
    let u21 := (u2.setReg .x4 ed).setPC (pcAt 4287)
    let e_diff := en - ed
    have cSub := w6_step_sub (regions := regs) (by decide) .x4 .x13 .x4
      (w6_code_fp128Prep_at cfg 4287 269 rfl (by decide) _ rfl) u21 rfl (val := e_diff)
      (by simp only [u21, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x13 (by decide)]; rfl)
    let u22 := (u21.setReg .x4 e_diff).setPC (pcAt 4288)
    have cSed := w6_step_sd (regions := regs) (by decide) .x28 .x4 _
      (w6_code_fp128Prep_at cfg 4288 270 rfl (by decide) _ rfl) u22 rfl
      (addr := w6CtrlAddr heap CTRL_TMP2) (val := e_diff)
      (by simp only [u22, u21, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x28 (by decide), hu1_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide))
      (by simp only [u22, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u23 := (u22.setMem (w6CtrlAddr heap CTRL_TMP2) e_diff).setPC (pcAt 4289)
    have hu23_d : ∀ k < 4, u23.getMem (w6Addr heap (1312 + 8 * k)) = s.getMem (w6Addr heap (1312 + 8 * k)) := fun k hk => by
      simp only [u23, getMem_setPC, w6CtrlAddr_eq]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by have := w6_extra_bytes_val; omega) (by decide) (by unfold CTRL_TMP2; omega) hsp)]
      simp only [u22, u21, getMem_setPC, getMem_setReg]; exact hu2_d k hk
    have cLd2 := w6_step_ld (regions := regs) (by decide) .x13 .x3 _
      (w6_code_fp128Prep_at cfg 4289 271 rfl (by decide) _ rfl) u23 rfl (val := d2)
      (by simp only [u23, u22, u21, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_x3]; exact w6_t192_addr_eq heap 1312 0 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1312) (by decide) (by decide)) (by rw [hu23_d 0 (by decide)]; exact hd0_m)
    let u24 := (u23.setReg .x13 d2).setPC (pcAt 4290)
    have cLd1 := w6_step_ld (regions := regs) (by decide) .x14 .x3 _
      (w6_code_fp128Prep_at cfg 4290 272 rfl (by decide) _ rfl) u24 rfl (val := d1)
      (by simp only [u24, u23, u22, u21, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_x3]; exact w6_t192_addr_eq heap 1312 1 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1320) (by decide) (by decide)) (by simp only [u24, getMem_setPC, getMem_setReg]; rw [hu23_d 1 (by decide)]; exact hd1_m)
    let u25 := (u24.setReg .x14 d1).setPC (pcAt 4291)
    have cLd0 := w6_step_ld (regions := regs) (by decide) .x15 .x3 _
      (w6_code_fp128Prep_at cfg 4291 273 rfl (by decide) _ rfl) u25 rfl (val := d0)
      (by simp only [u25, u24, u23, u22, u21, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_x3]; exact w6_t192_addr_eq heap 1312 2 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1328) (by decide) (by decide)) (by simp only [u25, u24, getMem_setPC, getMem_setReg]; rw [hu23_d 2 (by decide)]; exact hd2_m)
    let u3 := (((((u2.setReg .x4 e_diff).setMem (w6CtrlAddr heap CTRL_TMP2) e_diff).setReg .x13 d2).setReg .x14 d1).setReg .x15 d0).setPC (pcAt 4292)
    have c_u3 : Cps (w6Image cfg) regs u1 u3 10 10 :=
      cps_finish ((((((((cBne.trans cSgn).trans cPtr).trans cLed).trans cSub).trans cSed).trans cLd2).trans cLd1).trans cLd0)
        (by simp only [u3, u25, u24, u23, u22, u21, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, setReg_overwrite]; try rfl) rfl rfl
    have hfw3 : W6OnlyWrites heap s u3 (fun off => off = 136 ∨ off = 144) := by
      have hm2 : u2.mem = (u1.setMem (w6CtrlAddr heap CTRL_TMP3) sgnW).mem := by
        simp only [u2, u1b, u1a, mem_setPC, mem_execAluList]; rfl
      have hm3 : u3.mem = (u2.setMem (w6CtrlAddr heap CTRL_TMP2) e_diff).mem := by
        simp only [u3, mem_setPC, mem_setReg_eq]; funext x; simp only [MachineState.setMem, mem_setReg_eq]
      exact ((W6OnlyWrites.of_mem_eq hu1_mem_s).trans
        ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP3) (by decide) (Or.inr (by decide))).trans
          (W6OnlyWrites.of_mem_eq hm2))).trans
        ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP2) (by decide) (Or.inl (by decide))).trans
          (W6OnlyWrites.of_mem_eq hm3))
    have hu3_tmp2 : u3.getMem (w6CtrlAddr heap CTRL_TMP2) = e_diff := by
      simp only [u3, getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq
    have hu3_tmp3 : u3.getMem (w6CtrlAddr heap CTRL_TMP3) = sgnW := by
      simp only [u3, getMem_setPC, getMem_setReg]
      rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp)]
      have hm2 : u2.mem = (u1a.setMem (w6CtrlAddr heap CTRL_TMP3) sgnW).mem := by simp only [u2, u1b, mem_setPC, mem_execAluList]
      rw [getMem_setReg, getMem_of_mem_eq hm2 _]; exact MachineState.getMem_setMem_eq
    -- Call `fn_div192_to_128` (`4292`)!
    obtain ⟨u4, st4, cy4, cDiv, hu4_pc, hu4_mem, hu4_keep, hq_ge, hq_lb, hq_ub, hst4, hcy4⟩ :=
      w6_jal_div192_at (cfg := cfg) (regs := regs) (callerIdx := 4292) (by decide) (BitVec.ofNat 21 2095628)
        (w6_code_fp128Prep_at cfg 4292 274 rfl (by decide) _ rfl) (by decide)
        u3 n2 n1 n0 d2 d1 d0 rfl
        (by simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x10 (by decide)]; rfl)
        (by simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x11 (by decide)]; rfl)
        (by simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x12 (by decide)]; rfl)
        (by simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        (by simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        (by simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        hn2 hd2
    let q_hi := u4.getReg .x10; let q_lo := u4.getReg .x11
    have hfw4 : W6OnlyWrites heap s u4 (fun off => off = 136 ∨ off = 144) := hfw3.trans (W6OnlyWrites.of_mem_eq hu4_mem)
    have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [hu4_keep .x28 (Or.inl rfl)]; simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x28 (by decide), hu1_28]
    have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu4_keep .x29 (Or.inr (Or.inl rfl))]; simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x29 (by decide), hu1_29]
    have hu4_30 : u4.getReg .x30 = s.getReg .x30 := by
      rw [hu4_keep .x30 (Or.inr (Or.inr rfl))]; simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x30 (by decide), hu1_30]
    -- Invoke `w6_mu_q126_bounds`!
    have hmuB := w6_mu_q126_bounds hD_pos hnu0 (hsr j hj_gt hj_lt) hn2 hd2 hen hed hN_lo hN_hi hD_lo hD_hi hq_ge hq_lb hq_ub
    obtain ⟨hsh_neg, hrsh_ge1, hrsh_int, hmag_res⟩ := hmuB
    let shift := e_diff + signExtend12 (BitVec.ofNat 12 4095)
    let rsh := 0#64 - shift
    -- Step `4293..4297`: load `e_diff`, `shift := e_diff - 1`, `BGE shift, 0` (NOT taken!), `rsh := -shift`, `x7 := 128`
    have cLed2 := w6_step_ld (regions := regs) (by decide) .x5 .x28 _
      (w6_code_fp128Prep_at cfg 4293 275 rfl (by decide) _ rfl) u4 hu4_pc (val := e_diff)
      (by rw [hu4_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide))
      (by rw [getMem_of_mem_eq hu4_mem _]; exact hu3_tmp2)
    let u41 := (u4.setReg .x5 e_diff).setPC (pcAt 4294)
    have cSh1 := w6_step_addi (regions := regs) (by decide) .x5 .x5 _
      (w6_code_fp128Prep_at cfg 4294 276 rfl (by decide) _ rfl) u41 rfl (val := shift)
      (by simp only [u41, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl)
    let u42 := (u41.setReg .x5 shift).setPC (pcAt 4295)
    have cBge0 := w6_step_bge_lt (regions := regs) (by decide) .x5 .x0 _
      (w6_code_fp128Prep_at cfg 4295 277 rfl (by decide) _ rfl) u42 rfl
      (by simp only [u42, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero]; exact lt_of_le_of_lt hsh_neg (by decide))
    let u43 := u42.setPC (pcAt 4296)
    have cRsh := w6_cps_alu_slice (regions := regs) sp_278_2 (by decide)
      (w6_code_slice_fp128Prep cfg 278 2 (by decide) sp_278_2 sp_278_2_eq) (by decide) u43 rfl
    let u5 := (execAluList (u4.setReg .x5 shift) sp_278_2).setPC (pcAt 4298)
    have c_u5 : Cps (w6Image cfg) regs u4 u5 5 5 :=
      cps_finish (((cLed2.trans cSh1).trans cBge0).trans cRsh)
        (by simp only [u5, u43, u42, u41, setPC_setReg_comm, setPC_overwrite, setReg_overwrite, execAluList_setPC_comm]; rfl) rfl rfl
    have hu5_mem : u5.mem = u4.mem := by simp only [u5, mem_setPC, mem_execAluList, mem_setReg_eq]
    have hu5_x6 : u5.getReg .x6 = rsh := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
    have hu5_x7 : u5.getReg .x7 = 128#64 := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hu5_x10 : u5.getReg .x10 = q_hi := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
    have hu5_x11 : u5.getReg .x11 = q_lo := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
    have hu5_28 : u5.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu4_28
    have hu5_29 : u5.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu4_29
    have hu5_30 : u5.getReg .x30 = s.getReg .x30 := by
      simp only [u5, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu4_30
    let mag_hi : Word :=
      if 128 ≤ rsh.toInt then 0#64 else if 64 ≤ rsh.toInt then 0#64 else q_hi >>> (rsh.toNat % 64)
    let mag_lo : Word :=
      if 128 ≤ rsh.toInt then 0#64
      else if 64 ≤ rsh.toInt then q_hi >>> ((rsh + signExtend12 (BitVec.ofNat 12 4032)).toNat % 64)
      else (q_lo >>> (rsh.toNat % 64)) ||| (q_hi <<< ((64#64 - rsh).toNat % 64))
    let res_lo : Word := if values nuCell < 0 then 0#64 - mag_lo else mag_lo
    let res_hi : Word := if values nuCell < 0 then (0#64 - mag_hi) - (if BitVec.ult 0#64 mag_lo then 1#64 else 0#64) else mag_hi
    have h128_i : (128#64 : Word).toInt = 128 := by decide
    have h64_i : (64#64 : Word).toInt = 64 := by decide
    by_cases h128 : 128 ≤ rsh.toInt
    · -- `rsh ≥ 128`: jumps at `4298` directly to `4326` (`prep_M_zero`), producing `(0, 0)`!
      have cB128 := w6_step_bge_ge (regions := regs) (target := 4326) (by decide) .x6 .x7 _
        (w6_code_fp128Prep_at cfg 4298 280 rfl (by decide) _ rfl) u5 rfl
        (by rw [hu5_x6, hu5_x7, Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, h128_i]; exact not_lt.mpr h128) (by decide)
      let uZ0 := u5.setPC (pcAt 4326)
      have cZ := w6_cps_alu_slice (regions := regs) sp_308_2 (by decide)
        (w6_code_slice_fp128Prep cfg 308 2 (by decide) sp_308_2 sp_308_2_eq) (by decide) uZ0 rfl
      let uZ := (execAluList uZ0 sp_308_2).setPC (pcAt 4328)
      have hmag_hi0 : mag_hi = 0#64 := if_pos h128
      have hmag_lo0 : mag_lo = 0#64 := if_pos h128
      have hrl0 : res_lo = 0#64 := by
        dsimp only [res_lo]; rw [hmag_lo0]
        by_cases h : values nuCell < 0
        · rw [if_pos h]; decide
        · rw [if_neg h]
      have hrh0 : res_hi = 0#64 := by
        have hf0 : (if BitVec.ult 0#64 0#64 then (1#64 : Word) else 0#64) = 0#64 := by decide
        have hz0 : (0#64 : Word) - 0#64 - 0#64 = 0#64 := by decide
        dsimp only [res_hi]; rw [hmag_hi0, hmag_lo0, hf0]
        by_cases h : values nuCell < 0
        · rw [if_pos h]; exact hz0
        · rw [if_neg h]
      refine ⟨uZ, _, _, res_hi, res_lo, (((c_u3.trans cDiv).trans c_u5).trans cB128).trans cZ, rfl,
        by rw [hrh0]; simp only [uZ, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide,
        by rw [hrl0]; simp only [uZ, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide,
        by simp only [uZ, uZ0, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu5_28,
        by simp only [uZ, uZ0, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu5_29,
        by simp only [uZ, uZ0, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu5_30,
        hfw4.trans (W6OnlyWrites.of_mem_eq (by simp only [uZ, uZ0, mem_setPC, mem_execAluList, hu5_mem])),
        hmag_res.1, hmag_res.2,
        by have : sp_308_2.length = 2 := rfl; omega,
        by have : aluCycles sp_308_2 = 2 := rfl; omega⟩
    · -- `rsh < 128`: compute `(mag_hi, mag_lo)` then land at `4319` (`prep_M_sign`)!
      have cB128 := w6_step_bge_lt (regions := regs) (by decide) .x6 .x7 _
        (w6_code_fp128Prep_at cfg 4298 280 rfl (by decide) _ rfl) u5 rfl
        (by rw [hu5_x6, hu5_x7, BitVec.slt_iff_toInt_lt, h128_i]; exact lt_of_not_ge h128)
      let u51 := u5.setPC (pcAt 4299)
      have c64 := w6_step_addi (regions := regs) (by decide) .x7 .x0 _
        (w6_code_fp128Prep_at cfg 4299 281 rfl (by decide) _ rfl) u51 rfl (val := 64#64) (by rw [getReg_setPC, getReg_x0]; decide)
      let u52 := (u51.setReg .x7 64#64).setPC (pcAt 4300)
      have hmag_step : ∃ uMg stM cyM,
          Cps (w6Image cfg) regs u52 uMg stM cyM ∧
          uMg.pc = pcAt 4319 ∧ uMg.mem = u4.mem ∧
          uMg.getReg .x10 = mag_hi ∧ uMg.getReg .x11 = mag_lo ∧
          uMg.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
          uMg.getReg .x29 = BitVec.ofNat 64 heap ∧
          uMg.getReg .x30 = s.getReg .x30 ∧
          stM ≤ 9 ∧ cyM ≤ 9 := by
        by_cases h64 : 64 ≤ rsh.toInt
        · have cB64 := w6_step_blt_ge (regions := regs) (by decide) .x6 .x7 _
            (w6_code_fp128Prep_at cfg 4300 282 rfl (by decide) _ rfl) u52 rfl
            (by simp only [u52, u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_x6, Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, h64_i]; exact not_lt.mpr h64)
          let u53 := u52.setPC (pcAt 4301)
          have cSh := w6_cps_alu_slice (regions := regs) sp_283_3 (by decide)
            (w6_code_slice_fp128Prep cfg 283 3 (by decide) sp_283_3 sp_283_3_eq) (by decide) u53 rfl
          let u54 := (execAluList u53 sp_283_3).setPC (pcAt 4304)
          have cJ := w6_step_jal_x0 (regions := regs) (target := 4319) (by decide) (BitVec.ofNat 21 60)
            (w6_code_fp128Prep_at cfg 4304 286 rfl (by decide) _ rfl) u54 rfl (by decide)
          refine ⟨u54.setPC (pcAt 4319), 5, 5, (cB64.trans cSh).trans cJ, rfl,
            by simp only [u54, u53, u52, u51, mem_setPC, mem_execAluList, mem_setReg_eq, hu5_mem],
            by dsimp only [mag_hi]; rw [if_neg h128, if_pos h64]; simp only [u54, u53, u52, u51, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide,
            by dsimp only [mag_lo]; rw [if_neg h128, if_pos h64]; simp only [u54, u53, u52, u51, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu5_x6, hu5_x10],
            by simp only [u54, u53, u52, u51, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu5_28,
            by simp only [u54, u53, u52, u51, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu5_29,
            by simp only [u54, u53, u52, u51, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu5_30,
            by decide, by decide⟩
        · have cB64 := w6_step_blt_lt (regions := regs) (target := 4305) (by decide) .x6 .x7 _
            (w6_code_fp128Prep_at cfg 4300 282 rfl (by decide) _ rfl) u52 rfl
            (by simp only [u52, u51, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_x6, BitVec.slt_iff_toInt_lt, h64_i]; exact lt_of_not_ge h64) (by decide)
          let u53 := u52.setPC (pcAt 4305)
          have cSh := w6_cps_alu_slice (regions := regs) sp_287_6 (by decide)
            (w6_code_slice_fp128Prep cfg 287 6 (by decide) sp_287_6 sp_287_6_eq) (by decide) u53 rfl
          let u54 := (execAluList u53 sp_287_6).setPC (pcAt 4311)
          have cJ := w6_step_jal_x0 (regions := regs) (target := 4319) (by decide) (BitVec.ofNat 21 32)
            (w6_code_fp128Prep_at cfg 4311 293 rfl (by decide) _ rfl) u54 rfl (by decide)
          have h64e : 0#64 + signExtend12 (BitVec.ofNat 12 64) = 64#64 := by decide
          refine ⟨u54.setPC (pcAt 4319), 8, 8, (cB64.trans cSh).trans cJ, rfl,
            by simp only [u54, u53, u52, u51, mem_setPC, mem_execAluList, mem_setReg_eq, hu5_mem],
            by dsimp only [mag_hi]; rw [if_neg h128, if_neg h64]; simp only [u54, u53, u52, u51, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu5_x6, hu5_x10],
            by dsimp only [mag_lo]; rw [if_neg h128, if_neg h64]; simp only [u54, u53, u52, u51, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu5_x6, hu5_x10, hu5_x11, h64e],
            by simp only [u54, u53, u52, u51, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu5_28,
            by simp only [u54, u53, u52, u51, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu5_29,
            by simp only [u54, u53, u52, u51, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hu5_30,
            by decide, by decide⟩
      obtain ⟨uMg, stM, cyM, cMg, huMg_pc, huMg_mem, huMg_10, huMg_11, huMg_28, huMg_29, huMg_30, hstM, hcyM⟩ := hmag_step
      -- Sign handling (`4319..4325` → `4328`)
      have cLsgn := w6_step_ld (regions := regs) (by decide) .x6 .x28 _
        (w6_code_fp128Prep_at cfg 4319 301 rfl (by decide) _ rfl) uMg huMg_pc (val := sgnW)
        (by rw [huMg_28]; exact w6_ctrl_addr_eq heap CTRL_TMP3 (by decide))
        (hs.w6_rw hkp hp (off := CTRL_TMP3 * 8) (by decide) (by decide))
        (by rw [getMem_of_mem_eq huMg_mem _, getMem_of_mem_eq hu4_mem _]; exact hu3_tmp3)
      let uMg1 := (uMg.setReg .x6 sgnW).setPC (pcAt 4320)
      by_cases hneg : values nuCell < 0
      · have hs1 : sgnW = 1#64 := by dsimp only [sgnW]; rw [hsgn, if_pos hneg]
        have cSnb := w6_step_beq_ne (regions := regs) (by decide) .x6 .x0 _
          (w6_code_fp128Prep_at cfg 4320 302 rfl (by decide) _ rfl) uMg1 rfl
          (by simp only [uMg1, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte, hs1]; decide)
        let uMg2 := uMg1.setPC (pcAt 4321)
        have cNeg := w6_cps_alu_slice (regions := regs) sp_303_4 (by decide)
          (w6_code_slice_fp128Prep cfg 303 4 (by decide) sp_303_4 sp_303_4_eq) (by decide) uMg2 rfl
        let uMg3 := (execAluList uMg2 sp_303_4).setPC (pcAt 4325)
        have cJ := w6_step_jal_x0 (regions := regs) (target := 4328) (by decide) (BitVec.ofNat 21 12)
          (w6_code_fp128Prep_at cfg 4325 307 rfl (by decide) _ rfl) uMg3 rfl (by decide)
        refine ⟨uMg3.setPC (pcAt 4328), _, _, res_hi, res_lo, (((((((c_u3.trans cDiv).trans c_u5).trans cB128).trans c64).trans cMg).trans cLsgn).trans cSnb).trans (cNeg.trans cJ),
          rfl,
          by dsimp only [res_hi]; rw [if_pos hneg]; simp only [uMg3, uMg2, uMg1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, huMg_10, huMg_11],
          by dsimp only [res_lo]; rw [if_pos hneg]; simp only [uMg3, uMg2, uMg1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, huMg_11],
          by simp only [uMg3, uMg2, uMg1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact huMg_28,
          by simp only [uMg3, uMg2, uMg1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact huMg_29,
          by simp only [uMg3, uMg2, uMg1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact huMg_30,
          hfw4.trans (W6OnlyWrites.of_mem_eq (by simp only [uMg3, uMg2, uMg1, mem_setPC, mem_execAluList, mem_setReg_eq, huMg_mem])),
          hmag_res.1, hmag_res.2,
          by have : sp_303_4.length = 4 := rfl; omega,
          by have : aluCycles sp_303_4 = 4 := rfl; omega⟩
      · have hs0 : sgnW = 0#64 := by dsimp only [sgnW]; rw [hsgn, if_neg hneg]
        have cSb := w6_step_beq_eq (regions := regs) (target := 4328) (by decide) .x6 .x0 _
          (w6_code_fp128Prep_at cfg 4320 302 rfl (by decide) _ rfl) uMg1 rfl
          (by simp only [uMg1, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte, hs0]) (by decide)
        refine ⟨uMg1.setPC (pcAt 4328), _, _, res_hi, res_lo, ((((((c_u3.trans cDiv).trans c_u5).trans cB128).trans c64).trans cMg).trans cLsgn).trans cSb,
          rfl,
          by dsimp only [res_hi]; rw [if_neg hneg]; simp only [uMg1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huMg_10,
          by dsimp only [res_lo]; rw [if_neg hneg]; simp only [uMg1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huMg_11,
          by simp only [uMg1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huMg_28,
          by simp only [uMg1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huMg_29,
          by simp only [uMg1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huMg_30,
          hfw4.trans (W6OnlyWrites.of_mem_eq (by simp only [uMg1, mem_setPC, mem_setReg_eq, huMg_mem])),
          hmag_res.1, hmag_res.2, by omega, by omega⟩

/-- Exact execution of `prep_Mj_loop` (`4265 → 4344`): populates `M[i][j]` (`j0 ≤ j < s_eff`)
as exact signed 128-bit Q126 words at `w6MuAddr heap i j 0/1` with error `≤ 2^{-124}`! -/
private theorem w6_prep_Mj_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (pos s_eff i : Nat) (hse160 : s_eff ≤ 180) (hpos_se : pos + s_eff ≤ 1024) (hi : i < s_eff)
    (values : Heap)
    (hD_pos : 0 < values (CellLayout64.Cell.mk .determinant (pos + i + 1)))
    (hsr : ∀ j', i < j' → j' < s_eff →
      2 * |values (CellLayout64.Cell.mk .nu (1024 * (pos + j') + (pos + i)))| ≤
        values (CellLayout64.Cell.mk .determinant (pos + i + 1)))
    (d2 d1 d0 ed : Word) (hd2 : 2 ^ 63 ≤ d2.toNat) (hed : |ed.toInt| ≤ 2 ^ 25)
    (hD_lo : (1 - (2 : ℝ) ^ (-160 : Int)) * (values (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ) ≤
      (u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt)
    (hD_hi : (u192 d2 d1 d0 : ℝ) * (2 : ℝ) ^ ed.toInt ≤
      (values (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ))
    (rem j : Nat) (hrem : j + rem = s_eff) (hj_gt : i < j)
    (s : State) (hpc : s.pc = pcAt 4265)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hpos_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hse_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff)
    (hi_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_TMP0) = BitVec.ofNat 64 i)
    (hj_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_TMP1) = BitVec.ofNat 64 j)
    (hd0_m : s.getMem (w6Addr (w6Heap cfg p k a b) 1312) = d2)
    (hd1_m : s.getMem (w6Addr (w6Heap cfg p k a b) 1320) = d1)
    (hd2_m : s.getMem (w6Addr (w6Heap cfg p k a b) 1328) = d0)
    (hd3_m : s.getMem (w6Addr (w6Heap cfg p k a b) 1336) = ed) :
    ∃ t steps cycles,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = pcAt 4344 ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites (w6Heap cfg p k a b) s t (PrepMjLoopFrom i j) ∧
      (∀ q, j ≤ q → q < s_eff →
        let lo := t.getMem (w6MuAddr (w6Heap cfg p k a b) i q 0)
        let hi := t.getMem (w6MuAddr (w6Heap cfg p k a b) i q 1)
        |s128 hi lo| ≤ 2 ^ 125 + 4 ∧
        |((s128 hi lo : ℝ) / (2 : ℝ) ^ 126) -
          (values (CellLayout64.Cell.mk .nu (1024 * (pos + q) + (pos + i))) : ℝ) /
          (values (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ)| ≤ 5 * (2 : ℝ) ^ (-127 : Int)) ∧
      steps ≤ 4800 * rem + 4 ∧ cycles ≤ 4800 * rem + 4 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  induction rem generalizing j s with
  | zero =>
    have hj_eq : j = s_eff := by omega
    have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4265 247 rfl (by decide) _ rfl) s hpc
      (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide)) hj_m
    let s01 := (s.setReg .x2 (BitVec.ofNat 64 j)).setPC (pcAt 4266)
    have c1 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_fp128Prep_at cfg 4266 248 rfl (by decide) _ rfl) s01 rfl
      (by simp only [s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
      (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide)) (by simp only [s01, getMem_setPC, getMem_setReg]; exact hse_m)
    let s02 := (s01.setReg .x3 (BitVec.ofNat 64 s_eff)).setPC (pcAt 4267)
    have c2 := w6_step_bge_ge (regions := regs) (target := 4344) (by decide) .x2 .x3 _
      (w6_code_fp128Prep_at cfg 4267 249 rfl (by decide) _ rfl) s02 rfl
      (by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hj_eq]; rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact lt_irrefl _) (by decide)
    refine ⟨_, 3, 3, (c0.trans c1).trans c2, rfl,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx28,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx29,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      W6OnlyWrites.of_mem_eq (by simp only [s02, s01, mem_setPC, mem_setReg_eq]),
      fun q h1 h2 => by omega, by omega, by omega⟩
  | succ rem' ih =>
    have hj_lt : j < s_eff := by omega
    have hlt_js : BitVec.slt (BitVec.ofNat 64 j) (BitVec.ofNat 64 s_eff) = true := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : s_eff < 2 ^ 64), if_pos (by omega), if_pos (by omega)]
      omega
    have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4265 247 rfl (by decide) _ rfl) s hpc
      (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide)) hj_m
    let s01 := (s.setReg .x2 (BitVec.ofNat 64 j)).setPC (pcAt 4266)
    have c1 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_fp128Prep_at cfg 4266 248 rfl (by decide) _ rfl) s01 rfl
      (by simp only [s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
      (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide)) (by simp only [s01, getMem_setPC, getMem_setReg]; exact hse_m)
    let s02 := (s01.setReg .x3 (BitVec.ofNat 64 s_eff)).setPC (pcAt 4267)
    have c2 := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (w6_code_fp128Prep_at cfg 4267 249 rfl (by decide) _ rfl) s02 rfl
      (by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hlt_js)
    let s03 := s02.setPC (pcAt 4268)
    have c3 := w6_step_ld (regions := regs) (by decide) .x4 .x28 _
      (w6_code_fp128Prep_at cfg 4268 250 rfl (by decide) _ rfl) s03 rfl
      (by simp only [s03, s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide)) (by simp only [s03, s02, s01, getMem_setPC, getMem_setReg]; exact hpos_m)
    let s04 := (s03.setReg .x4 (BitVec.ofNat 64 pos)).setPC (pcAt 4269)
    have c4 := w6_step_add (regions := regs) (by decide) .x5 .x4 .x2
      (w6_code_fp128Prep_at cfg 4269 251 rfl (by decide) _ rfl) s04 rfl
      (val := BitVec.ofNat 64 (pos + j))
      (by simp only [s04, s03, s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_add])
    let s05 := (s04.setReg .x5 (BitVec.ofNat 64 (pos + j))).setPC (pcAt 4270)
    have c5 := w6_step_ld (regions := regs) (by decide) .x6 .x28 _
      (w6_code_fp128Prep_at cfg 4270 252 rfl (by decide) _ rfl) s05 rfl
      (by simp only [s05, s04, s03, s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) (by simp only [s05, s04, s03, s02, s01, getMem_setPC, getMem_setReg]; exact hi_m)
    let s06 := (s05.setReg .x6 (BitVec.ofNat 64 i)).setPC (pcAt 4271)
    have c6 := w6_cps_alu_slice (regions := regs) sp_253_10 (by decide)
      (w6_code_slice_fp128Prep cfg 253 10 (by decide) sp_253_10 sp_253_10_eq) (by decide) s06 rfl
    let nuCell := CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i))
    let u0 := (execAluList (((((s.setReg .x2 (BitVec.ofNat 64 j)).setReg .x3 (BitVec.ofNat 64 s_eff)).setReg .x4 (BitVec.ofNat 64 pos)).setReg .x5 (BitVec.ofNat 64 (pos + j))).setReg .x6 (BitVec.ofNat 64 i)) sp_253_10).setPC (pcAt 4281)
    have c_u0 : Cps (w6Image cfg) regs s u0 16 17 :=
      cps_finish ((((((c0.trans c1).trans c2).trans c3).trans c4).trans c5).trans c6)
        (by simp only [u0, s06, s05, s04, s03, s02, s01, setPC_setReg_comm, setPC_overwrite, execAluList_setPC_comm]; try rfl) rfl rfl
    have hu0_mem : u0.mem = s.mem := by simp only [u0, mem_setPC, mem_execAluList, mem_setReg_eq]
    have hu0_28 : u0.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx28
    have hu0_29 : u0.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx29
    have hu0_30 : u0.getReg .x30 = s.getReg .x30 := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    have hu0_10 : u0.getReg .x10 = nuCell.pointer heap := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hx29, ← BitVec.ofNat_add]
      exact w6_nu_ptr_eq heap (pos + j) (pos + i) (by omega) (by omega)
    -- Extract `nu[pos+j, pos+i]` (`4281`)
    obtain ⟨u1, st1, cy1, cExt1, hu1_pc, hu1_mem, hu1_keep, hu1_val, hst1, hcy1⟩ :=
      w6_jal_extract_cell_at hs hkp hp (callerIdx := 4281) (by decide) (BitVec.ofNat 21 2095464)
        (w6_code_fp128Prep_at cfg 4281 263 rfl (by decide) _ rfl) (by decide)
        nuCell (by change 1024 * (pos + j) + (pos + i) < 1048576; omega) (by show CellLayout64.Kind.nu.capacity ≤ 2 ^ 20; decide)
        values u0 rfl hu0_10 (realizes_of_memory hreal hu0_mem)
    have hu1_mem_s : u1.mem = s.mem := hu1_mem.trans hu0_mem
    have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (hu1_keep .x28 (Or.inl rfl)).trans hu0_28
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 heap := (hu1_keep .x29 (Or.inr (Or.inl rfl))).trans hu0_29
    have hu1_30 : u1.getReg .x30 = s.getReg .x30 := (hu1_keep .x30 (Or.inr (Or.inr rfl))).trans hu0_30
    -- Compute `(res_hi, res_lo)` and reach join point `4328` (`prep_M_store`)!
    obtain ⟨uSt, stJ, cyJ, res_hi, res_lo, cJ, huSt_pc, huSt_10, huSt_11, huSt_28, huSt_29, huSt_30, hfwSt, hres_abs, hres_err, hstJ, hcyJ⟩ :=
      w6_prep_Mj_body_at hs hkp hp pos s_eff i j hse160 hpos_se hj_gt hj_lt values hD_pos hsr
        d2 d1 d0 ed hd2 hed hD_lo hD_hi s u1 hu1_pc hu1_mem_s hu1_28 hu1_29 hu1_30 hd0_m hd1_m hd2_m hd3_m hu1_val
    -- Store `(res_lo, res_hi)` at `w6MuAddr heap i j 0/1` and increment `j` (`4328..4343` → `4265`)!
    have huSt_i : uSt.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 i := by
      rw [hfwSt.read_ctrl (by decide) (by decide) hsp]; exact hi_m
    have huSt_j : uSt.getMem (w6CtrlAddr heap CTRL_TMP1) = BitVec.ofNat 64 j := by
      rw [hfwSt.read_ctrl (by decide) (by decide) hsp]; exact hj_m
    have cLi := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4328 310 rfl (by decide) _ rfl) uSt huSt_pc
      (by rw [huSt_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) huSt_i
    let uS1 := (uSt.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt 4329)
    have cM160 := w6_cps_alu_slice (regions := regs) sp_311_2 (by decide)
      (w6_code_slice_fp128Prep cfg 311 2 (by decide) sp_311_2 sp_311_2_eq) (by decide) uS1 rfl
    let uS2 := (execAluList uS1 sp_311_2).setPC (pcAt 4331)
    have cLj := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_fp128Prep_at cfg 4331 313 rfl (by decide) _ rfl) uS2 rfl
      (by simp only [uS2, uS1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, huSt_28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide))
      (by simp only [uS2, uS1, getMem_setPC, getMem_execAluList, getMem_setReg]; exact huSt_j)
    let uS3 := (uS2.setReg .x3 (BitVec.ofNat 64 j)).setPC (pcAt 4332)
    have cAddr := w6_cps_alu_slice (regions := regs) sp_314_6 (by decide)
      (w6_code_slice_fp128Prep cfg 314 6 (by decide) sp_314_6 sp_314_6_eq) (by decide) uS3 rfl
    let uS4 := (execAluList uS3 sp_314_6).setPC (pcAt 4338)
    have hmuEq := w6_mu_addr_eq heap i j (by omega) (by omega)
    have huS4_x3 : uS4.getReg .x3 = w6MuAddr heap i j 0 := by
      simp only [uS4, uS3, uS2, uS1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, huSt_28]
      exact hmuEq.1
    have huS4_x10 : uS4.getReg .x10 = res_hi := by
      simp only [uS4, uS3, uS2, uS1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact huSt_10
    have huS4_x11 : uS4.getReg .x11 = res_lo := by
      simp only [uS4, uS3, uS2, uS1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact huSt_11
    have huS4_28 : uS4.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      simp only [uS4, uS3, uS2, uS1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact huSt_28
    have huS4_29 : uS4.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [uS4, uS3, uS2, uS1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact huSt_29
    have huS4_30 : uS4.getReg .x30 = s.getReg .x30 := by
      simp only [uS4, uS3, uS2, uS1, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact huSt_30
    have huS4_mem : uS4.mem = uSt.mem := by
      simp only [uS4, uS3, uS2, uS1, mem_setPC, mem_execAluList, mem_setReg_eq]
    have hmu0B := w6_mu_off_bounds i j 0 (by omega) (by omega) (by decide)
    have hmu1B := w6_mu_off_bounds i j 1 (by omega) (by omega) (by decide)
    have cSd0 := w6_step_sd (regions := regs) (by decide) .x3 .x11 _
      (w6_code_fp128Prep_at cfg 4338 320 rfl (by decide) _ rfl) uS4 rfl
      (addr := w6MuAddr heap i j 0) (val := res_lo)
      (by rw [huS4_x3, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero])
      (hs.w6_rw hkp hp (off := W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8) hmu0B.1 hmu0B.2) huS4_x11
    let uS5 := (uS4.setMem (w6MuAddr heap i j 0) res_lo).setPC (pcAt 4339)
    have cSd1 := w6_step_sd (regions := regs) (by decide) .x3 .x10 _
      (w6_code_fp128Prep_at cfg 4339 321 rfl (by decide) _ rfl) uS5 rfl
      (addr := w6MuAddr heap i j 1) (val := res_hi)
      (by rw [getReg_setPC, getReg_setMem, huS4_x3, ← hmuEq.1]; exact hmuEq.2)
      (hs.w6_rw hkp hp (off := W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8) hmu1B.1 hmu1B.2)
      (by rw [getReg_setPC, getReg_setMem]; exact huS4_x10)
    let uS6 := (uS5.setMem (w6MuAddr heap i j 1) res_hi).setPC (pcAt 4340)
    have huS6_j : uS6.getMem (w6CtrlAddr heap CTRL_TMP1) = BitVec.ofNat 64 j := by
      simp only [uS6, uS5, getMem_setPC, w6CtrlAddr_eq, w6MuAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) hmu1B.1 (by unfold CTRL_TMP1; have : W6_MU_OFF = 12464 := rfl; omega) hsp),
        getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) hmu0B.1 (by unfold CTRL_TMP1; have : W6_MU_OFF = 12464 := rfl; omega) hsp)]
      rw [getMem_of_mem_eq huS4_mem _, ← w6CtrlAddr_eq]; exact huSt_j
    have cLj2 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4340 322 rfl (by decide) _ rfl) uS6 rfl
      (by simp only [uS6, uS5, getReg_setPC, getReg_setMem, huS4_28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide)) huS6_j
    let uS7 := (uS6.setReg .x2 (BitVec.ofNat 64 j)).setPC (pcAt 4341)
    have cInc := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (w6_code_fp128Prep_at cfg 4341 323 rfl (by decide) _ rfl) uS7 rfl (val := BitVec.ofNat 64 (j + 1))
      (by simp only [uS7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact w6_ofNat_add1 (by omega))
    let uS8 := (uS7.setReg .x2 (BitVec.ofNat 64 (j + 1))).setPC (pcAt 4342)
    have cSj := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
      (w6_code_fp128Prep_at cfg 4342 324 rfl (by decide) _ rfl) uS8 rfl
      (addr := w6CtrlAddr heap CTRL_TMP1) (val := BitVec.ofNat 64 (j + 1))
      (by simp only [uS8, uS7, uS6, uS5, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huS4_28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide))
      (by simp only [uS8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let uS9 := (uS8.setMem (w6CtrlAddr heap CTRL_TMP1) (BitVec.ofNat 64 (j + 1))).setPC (pcAt 4343)
    have cBack := w6_step_jal_x0 (regions := regs) (target := 4265) (by decide) (BitVec.ofNat 21 2096840)
      (w6_code_fp128Prep_at cfg 4343 325 rfl (by decide) _ rfl) uS9 rfl (by decide)
    let uNext := ((((uS4.setMem (w6MuAddr heap i j 0) res_lo).setMem (w6MuAddr heap i j 1) res_hi).setReg .x2 (BitVec.ofNat 64 (j + 1))).setMem (w6CtrlAddr heap CTRL_TMP1) (BitVec.ofNat 64 (j + 1))).setPC (pcAt 4265)
    have c_end : Cps (w6Image cfg) regs uSt uNext 16 17 :=
      cps_finish (((((((((cLi.trans cM160).trans cLj).trans cAddr).trans cSd0).trans cSd1).trans cLj2).trans cInc).trans cSj).trans cBack)
        (by simp only [uNext, uS9, uS8, uS7, uS6, uS5, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, setReg_overwrite]; try rfl) rfl rfl
    have hfwN : W6OnlyWrites heap s uNext (PrepMjLoopFrom i j) := by
      have h1 : W6OnlyWrites heap s uS4 (PrepMjLoopFrom i j) :=
        (hfwSt.mono (fun _ h => Or.inl (by rcases h with rfl | rfl <;> decide))).trans (W6OnlyWrites.of_mem_eq huS4_mem)
      have h2 := h1.trans (W6OnlyWrites.setMem_w6 (s := uS4) (off := W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8) (v := res_lo) hmu0B.1 hmu0B.2 (Or.inr ⟨j, 0, le_rfl, by omega, by decide, rfl⟩))
      have h3 := h2.trans (W6OnlyWrites.setMem_w6 (s := uS4.setMem (w6MuAddr heap i j 0) res_lo) (off := W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8) (v := res_hi) hmu1B.1 hmu1B.2 (Or.inr ⟨j, 1, le_rfl, by omega, by decide, rfl⟩))
      exact h3.trans ((W6OnlyWrites.of_mem_eq (mem_setReg_eq _ _ _)).trans
        ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP1) (by decide) (Or.inl (by decide))).trans
          (W6OnlyWrites.of_mem_eq (mem_setPC _ _))))
    have huN_not_in : ∀ off, off ∈ ([64, 120, 184, 1312, 1320, 1328, 1336] : List Nat) → ¬ PrepMjLoopFrom i j off := by
      intro off hm hp
      rcases hp with h | ⟨q, w, _, _, _, h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm h; omega
      · have hmu : W6_MU_OFF = 12464 := rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    obtain ⟨t, stR, cyR, cRest, ht_pc, ht28, ht29, ht30, hfwR, htM, hstR, hcyR⟩ :=
      ih (j + 1) (by omega) (by omega) uNext rfl
        (by simp only [uNext, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huS4_28)
        (by simp only [uNext, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huS4_29)
        (hfwN.realizes hreal hsp)
        (by rw [hfwN.read_ctrl (by decide) (huN_not_in 64 (by simp)) hsp]; exact hpos_m)
        (by rw [hfwN.read_ctrl (by decide) (huN_not_in 184 (by simp)) hsp]; exact hse_m)
        (by rw [hfwN.read_ctrl (by decide) (huN_not_in 120 (by simp)) hsp]; exact hi_m)
        (by simp only [uNext, getMem_setPC]; exact MachineState.getMem_setMem_eq)
        (by rw [hfwN.read_w6 (by decide) (by decide) (huN_not_in 1312 (by simp)) hsp]; exact hd0_m)
        (by rw [hfwN.read_w6 (by decide) (by decide) (huN_not_in 1320 (by simp)) hsp]; exact hd1_m)
        (by rw [hfwN.read_w6 (by decide) (by decide) (huN_not_in 1328 (by simp)) hsp]; exact hd2_m)
        (by rw [hfwN.read_w6 (by decide) (by decide) (huN_not_in 1336 (by simp)) hsp]; exact hd3_m)
    have hfwR_mono : W6OnlyWrites heap uNext t (PrepMjLoopFrom i j) :=
      hfwR.mono fun off hp => by rcases hp with h | ⟨q, w, h1, h2, h3, h4⟩; exact Or.inl h; exact Or.inr ⟨q, w, by omega, h2, h3, h4⟩
    refine ⟨t, _, _, (((c_u0.trans cExt1).trans cJ).trans c_end).trans cRest, ht_pc, ht28, ht29, ?_, hfwN.trans hfwR_mono, ?_, by omega, by omega⟩
    · rw [ht30]; simp only [uNext, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huS4_30
    · intro q hq1 hq2
      by_cases heq : q = j
      · subst q
        have hlo_eq : t.getMem (w6MuAddr heap i j 0) = res_lo := by
          unfold w6MuAddr
          rw [hfwR.read_w6 hmu0B.1 hmu0B.2 (by
            rintro (h | ⟨q', w', h1, h2, h3, h4⟩)
            · have : W6_MU_OFF = 12464 := rfl; simp at h; omega
            · omega) hsp]
          simp only [uNext, getMem_setPC, w6CtrlAddr_eq, w6MuAddr]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hmu0B.1 (by decide) (by unfold CTRL_TMP1; have : W6_MU_OFF = 12464 := rfl; omega) hsp),
            getMem_setReg,
            getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hmu0B.1 hmu1B.1 (by omega) hsp)]
          exact MachineState.getMem_setMem_eq
        have hhi_eq : t.getMem (w6MuAddr heap i j 1) = res_hi := by
          unfold w6MuAddr
          rw [hfwR.read_w6 hmu1B.1 hmu1B.2 (by
            rintro (h | ⟨q', w', h1, h2, h3, h4⟩)
            · have : W6_MU_OFF = 12464 := rfl; simp at h; omega
            · omega) hsp]
          simp only [uNext, getMem_setPC, w6CtrlAddr_eq, w6MuAddr]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hmu1B.1 (by decide) (by unfold CTRL_TMP1; have : W6_MU_OFF = 12464 := rfl; omega) hsp),
            getMem_setReg]
          exact MachineState.getMem_setMem_eq
        dsimp only; rw [show w6Heap cfg p k a b = heap from rfl, hlo_eq, hhi_eq]; exact ⟨hres_abs, hres_err⟩
      · exact htM q (by omega) hq2

/-- Exact execution of `prep_Mi_loop` (`4241 → 4348`): populates ALL `M[i][j]` (`i0 ≤ i < j < s_eff`)! -/
private theorem w6_prep_Mi_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (pos s_eff : Nat) (hse160 : s_eff ≤ 180) (hpos_se : pos + s_eff ≤ 1024)
    (values : Heap)
    (hD_pos : ∀ r ≤ s_eff, 0 < values (CellLayout64.Cell.mk .determinant (pos + r)))
    (hsr : ∀ i j, i < j → j < s_eff →
      2 * |values (CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i)))| ≤
        values (CellLayout64.Cell.mk .determinant (pos + i + 1)))
    (rem i : Nat) (hrem : i + rem = s_eff)
    (s : State) (hpc : s.pc = pcAt 4241)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hpos_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hse_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff)
    (hi_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_TMP0) = BitVec.ofNat 64 i) :
    ∃ t steps cycles,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = pcAt 4348 ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites (w6Heap cfg p k a b) s t (PrepMiLoopFrom i) ∧
      (∀ i' j', i ≤ i' → i' < j' → j' < s_eff →
        let lo := t.getMem (w6MuAddr (w6Heap cfg p k a b) i' j' 0)
        let hi := t.getMem (w6MuAddr (w6Heap cfg p k a b) i' j' 1)
        |s128 hi lo| ≤ 2 ^ 125 + 4 ∧
        |((s128 hi lo : ℝ) / (2 : ℝ) ^ 126) -
          (values (CellLayout64.Cell.mk .nu (1024 * (pos + j') + (pos + i'))) : ℝ) /
          (values (CellLayout64.Cell.mk .determinant (pos + i' + 1)) : ℝ)| ≤ 5 * (2 : ℝ) ^ (-127 : Int)) ∧
      steps ≤ (4800 * s_eff + 500) * rem + 4 ∧ cycles ≤ (4800 * s_eff + 500) * rem + 4 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  induction rem generalizing i s with
  | zero =>
    have hi_eq : i = s_eff := by omega
    have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4241 223 rfl (by decide) _ rfl) s hpc
      (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hi_m
    let s01 := (s.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt 4242)
    have c1 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_fp128Prep_at cfg 4242 224 rfl (by decide) _ rfl) s01 rfl
      (by simp only [s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
      (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide)) (by simp only [s01, getMem_setPC, getMem_setReg]; exact hse_m)
    let s02 := (s01.setReg .x3 (BitVec.ofNat 64 s_eff)).setPC (pcAt 4243)
    have c2 := w6_step_bge_ge (regions := regs) (target := 4348) (by decide) .x2 .x3 _
      (w6_code_fp128Prep_at cfg 4243 225 rfl (by decide) _ rfl) s02 rfl
      (by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hi_eq]; rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact lt_irrefl _) (by decide)
    refine ⟨_, 3, 3, (c0.trans c1).trans c2, rfl,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx28,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx29,
      by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      W6OnlyWrites.of_mem_eq (by simp only [s02, s01, mem_setPC, mem_setReg_eq]),
      fun _ _ h1 h2 h3 => by omega, by omega, by omega⟩
  | succ rem' ih =>
    have hi_lt : i < s_eff := by omega
    have hlt_is : BitVec.slt (BitVec.ofNat 64 i) (BitVec.ofNat 64 s_eff) = true := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : s_eff < 2 ^ 64), if_pos (by omega), if_pos (by omega)]
      omega
    have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4241 223 rfl (by decide) _ rfl) s hpc
      (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hi_m
    let s01 := (s.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt 4242)
    have c1 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_fp128Prep_at cfg 4242 224 rfl (by decide) _ rfl) s01 rfl
      (by simp only [s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
      (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide)) (by simp only [s01, getMem_setPC, getMem_setReg]; exact hse_m)
    let s02 := (s01.setReg .x3 (BitVec.ofNat 64 s_eff)).setPC (pcAt 4243)
    have c2 := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (w6_code_fp128Prep_at cfg 4243 225 rfl (by decide) _ rfl) s02 rfl
      (by simp only [s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hlt_is)
    let s03 := s02.setPC (pcAt 4244)
    have c3 := w6_step_ld (regions := regs) (by decide) .x4 .x28 _
      (w6_code_fp128Prep_at cfg 4244 226 rfl (by decide) _ rfl) s03 rfl
      (by simp only [s03, s02, s01, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide)) (by simp only [s03, s02, s01, getMem_setPC, getMem_setReg]; exact hpos_m)
    let s04 := (s03.setReg .x4 (BitVec.ofNat 64 pos)).setPC (pcAt 4245)
    have c4 := w6_cps_alu_slice (regions := regs) sp_227_10 (by decide)
      (w6_code_slice_fp128Prep cfg 227 10 (by decide) sp_227_10 sp_227_10_eq) (by decide) s04 rfl
    let u0 := (execAluList (((s.setReg .x2 (BitVec.ofNat 64 i)).setReg .x3 (BitVec.ofNat 64 s_eff)).setReg .x4 (BitVec.ofNat 64 pos)) sp_227_10).setPC (pcAt 4255)
    have c_u0 : Cps (w6Image cfg) regs s u0 14 15 :=
      cps_finish ((((c0.trans c1).trans c2).trans c3).trans c4)
        (by simp only [u0, s04, s03, s02, s01, setPC_setReg_comm, setPC_overwrite, execAluList_setPC_comm]; try rfl) rfl rfl
    have hu0_mem : u0.mem = s.mem := by simp only [u0, mem_setPC, mem_execAluList, mem_setReg_eq]
    have hu0_28 : u0.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx28
    have hu0_29 : u0.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx29
    have hu0_30 : u0.getReg .x30 = s.getReg .x30 := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    have hu0_10 : u0.getReg .x10 = (CellLayout64.Cell.mk .determinant (pos + i + 1)).pointer heap := by
      simp only [u0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hx29,
        ← BitVec.ofNat_add, signExtend12_ofNat_small (v := 1) (by decide)]
      exact w6_det_ptr_eq heap (pos + i + 1) (by omega)
    -- Extract `D_{pos+i+1}` (`4255`)
    obtain ⟨u1, st1, cy1, cExt1, hu1_pc, hu1_mem, hu1_keep, hu1_val, hst1, hcy1⟩ :=
      w6_jal_extract_cell_at hs hkp hp (callerIdx := 4255) (by decide) (BitVec.ofNat 21 2095568)
        (w6_code_fp128Prep_at cfg 4255 237 rfl (by decide) _ rfl) (by decide)
        (CellLayout64.Cell.mk .determinant (pos + i + 1)) (by change pos + i + 1 < 1025; omega) (by show CellLayout64.Kind.determinant.capacity ≤ 2 ^ 20; decide)
        values u0 rfl hu0_10 (realizes_of_memory hreal hu0_mem)
    have hD_pos_i : 0 < values (CellLayout64.Cell.mk .determinant (pos + i + 1)) := by
      have := hD_pos (i + 1) (by omega); rwa [show pos + (i + 1) = pos + i + 1 by omega] at this
    rw [if_neg (by omega)] at hu1_val
    obtain ⟨hd2, hed, _, hD_lo, hD_hi⟩ := hu1_val
    have hD_nat : (((values (CellLayout64.Cell.mk .determinant (pos + i + 1))).natAbs : Nat) : ℝ) =
        (values (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (by omega)]
    rw [hD_nat] at hD_lo hD_hi
    let d2 := u1.getReg .x10; let d1 := u1.getReg .x11; let d0 := u1.getReg .x12; let ed := u1.getReg .x13
    have hu1_mem_s : u1.mem = s.mem := hu1_mem.trans hu0_mem
    have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (hu1_keep .x28 (Or.inl rfl)).trans hu0_28
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 heap := (hu1_keep .x29 (Or.inr (Or.inl rfl))).trans hu0_29
    have hu1_30 : u1.getReg .x30 = s.getReg .x30 := (hu1_keep .x30 (Or.inr (Or.inr rfl))).trans hu0_30
    -- Save `(d2,d1,d0,ed)` at `1312..1336` and init `j := i + 1` in `CTRL_TMP1` (`4256..4264`)
    have c5 := w6_cps_alu_slice (regions := regs) sp_238_2 (by decide)
      (w6_code_slice_fp128Prep cfg 238 2 (by decide) sp_238_2 sp_238_2_eq) (by decide) u1 hu1_pc
    let u2 := (execAluList u1 sp_238_2).setPC (pcAt 4258)
    have hu2_x3 : u2.getReg .x3 = BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 1312) := by
      simp only [u2, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hu1_28]; simp
    have hu2_r : ∀ reg, reg ≠ .x3 → u2.getReg reg = u1.getReg reg := fun reg hne => by
      simp only [u2, getReg_setPC]; exact getReg_execAluList_not_mem u1 sp_238_2 reg (by simp [aluDestReg, hne])
    have hu2_mem_s : u2.mem = s.mem := by simp only [u2, mem_setPC, mem_execAluList, hu1_mem_s]
    have c6 := w6_step_sd (regions := regs) (by decide) .x3 .x10 _
      (w6_code_fp128Prep_at cfg 4258 240 rfl (by decide) _ rfl) u2 rfl
      (addr := w6Addr heap 1312) (val := d2) (by rw [hu2_x3]; exact w6_t192_addr_eq heap 1312 0 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1312) (by decide) (by decide)) (hu2_r .x10 (by decide))
    let u21 := (u2.setMem (w6Addr heap 1312) d2).setPC (pcAt 4259)
    have c7 := w6_step_sd (regions := regs) (by decide) .x3 .x11 _
      (w6_code_fp128Prep_at cfg 4259 241 rfl (by decide) _ rfl) u21 rfl
      (addr := w6Addr heap 1320) (val := d1) (by simp only [u21, getReg_setPC, getReg_setMem, hu2_x3]; exact w6_t192_addr_eq heap 1312 1 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1320) (by decide) (by decide)) (by simp only [u21, getReg_setPC, getReg_setMem]; exact hu2_r .x11 (by decide))
    let u22 := (u21.setMem (w6Addr heap 1320) d1).setPC (pcAt 4260)
    have c8 := w6_step_sd (regions := regs) (by decide) .x3 .x12 _
      (w6_code_fp128Prep_at cfg 4260 242 rfl (by decide) _ rfl) u22 rfl
      (addr := w6Addr heap 1328) (val := d0) (by simp only [u22, u21, getReg_setPC, getReg_setMem, hu2_x3]; exact w6_t192_addr_eq heap 1312 2 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1328) (by decide) (by decide)) (by simp only [u22, u21, getReg_setPC, getReg_setMem]; exact hu2_r .x12 (by decide))
    let u23 := (u22.setMem (w6Addr heap 1328) d0).setPC (pcAt 4261)
    have c9 := w6_step_sd (regions := regs) (by decide) .x3 .x13 _
      (w6_code_fp128Prep_at cfg 4261 243 rfl (by decide) _ rfl) u23 rfl
      (addr := w6Addr heap 1336) (val := ed) (by simp only [u23, u22, u21, getReg_setPC, getReg_setMem, hu2_x3]; exact w6_t192_addr_eq heap 1312 3 (by decide) (by decide))
      (hs.w6_rw hkp hp (off := 1336) (by decide) (by decide)) (by simp only [u23, u22, u21, getReg_setPC, getReg_setMem]; exact hu2_r .x13 (by decide))
    let u24 := (u23.setMem (w6Addr heap 1336) ed).setPC (pcAt 4262)
    have hu24_i : u24.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 i := by
      simp only [u24, u23, u22, u21, getMem_setPC, w6CtrlAddr_eq]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
      rw [getMem_of_mem_eq hu2_mem_s _, ← w6CtrlAddr_eq]; exact hi_m
    have c10 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4262 244 rfl (by decide) _ rfl) u24 rfl
      (by simp only [u24, u23, u22, u21, getReg_setPC, getReg_setMem, hu2_r .x28 (by decide), hu1_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hu24_i
    let u25 := (u24.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt 4263)
    have c11 := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (w6_code_fp128Prep_at cfg 4263 245 rfl (by decide) _ rfl) u25 rfl (val := BitVec.ofNat 64 (i + 1))
      (by simp only [u25, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact w6_ofNat_add1 (by omega))
    let u26 := (u25.setReg .x2 (BitVec.ofNat 64 (i + 1))).setPC (pcAt 4264)
    have c12 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
      (w6_code_fp128Prep_at cfg 4264 246 rfl (by decide) _ rfl) u26 rfl
      (addr := w6CtrlAddr heap CTRL_TMP1) (val := BitVec.ofNat 64 (i + 1))
      (by simp only [u26, u25, u24, u23, u22, u21, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x28 (by decide), hu1_28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide))
      (by simp only [u26, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u3 := ((((((u2.setMem (w6Addr heap 1312) d2).setMem (w6Addr heap 1320) d1).setMem (w6Addr heap 1328) d0).setMem (w6Addr heap 1336) ed).setReg .x2 (BitVec.ofNat 64 (i + 1))).setMem (w6CtrlAddr heap CTRL_TMP1) (BitVec.ofNat 64 (i + 1))).setPC (pcAt 4265)
    have c_u3 : Cps (w6Image cfg) regs u1 u3 9 9 :=
      cps_finish (((((((c5.trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12)
        (by simp only [u3, u26, u25, u24, u23, u22, u21, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, setReg_overwrite]; try rfl) rfl rfl
    have hfw3 : W6OnlyWrites heap s u3 (fun off => off ∈ ([128, 1312, 1320, 1328, 1336] : List Nat)) :=
      ((((((W6OnlyWrites.of_mem_eq hu2_mem_s).trans
        (W6OnlyWrites.setMem_w6 (off := 1312) (v := d2) (by decide) (by decide) (by decide))).trans
        (W6OnlyWrites.setMem_w6 (off := 1320) (v := d1) (by decide) (by decide) (by decide))).trans
        (W6OnlyWrites.setMem_w6 (off := 1328) (v := d0) (by decide) (by decide) (by decide))).trans
        (W6OnlyWrites.setMem_w6 (off := 1336) (v := ed) (by decide) (by decide) (by decide))).trans
        (W6OnlyWrites.of_mem_eq (mem_setReg_eq _ _ _))).trans
        ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP1) (v := BitVec.ofNat 64 (i + 1)) (by decide) (by decide)).trans
          (W6OnlyWrites.of_mem_eq (mem_setPC _ _)))
    -- Run inner loop `w6_prep_Mj_loop_at` (`4265 → 4344`)!
    obtain ⟨u4, st4, cy4, cMj, hu4_pc, hu4_28, hu4_29, hu4_30, hfwMj, hu4_M, hst4, hcy4⟩ :=
      w6_prep_Mj_loop_at hs hkp hp pos s_eff i hse160 hpos_se hi_lt values hD_pos_i (hsr i)
        d2 d1 d0 ed hd2 hed hD_lo hD_hi (s_eff - (i + 1)) (i + 1) (by omega) (by omega) u3 rfl
        (by simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x28 (by decide), hu1_28]; rfl)
        (by simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x29 (by decide), hu1_29]; rfl)
        (hfw3.realizes hreal hsp)
        (by rw [hfw3.read_ctrl (by decide) (by decide) hsp]; exact hpos_m)
        (by rw [hfw3.read_ctrl (by decide) (by decide) hsp]; exact hse_m)
        (by rw [hfw3.read_ctrl (by decide) (by decide) hsp]; exact hi_m)
        (by simp only [u3, getMem_setPC]; exact MachineState.getMem_setMem_eq)
        (by simp only [u3, getMem_setPC, w6CtrlAddr_eq]; rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setReg, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]; exact MachineState.getMem_setMem_eq)
        (by simp only [u3, getMem_setPC, w6CtrlAddr_eq]; rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setReg, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]; exact MachineState.getMem_setMem_eq)
        (by simp only [u3, getMem_setPC, w6CtrlAddr_eq]; rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setReg, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]; exact MachineState.getMem_setMem_eq)
        (by simp only [u3, getMem_setPC, w6CtrlAddr_eq]; rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setReg]; exact MachineState.getMem_setMem_eq)
    have hu4_30_s : u4.getReg .x30 = s.getReg .x30 := by
      rw [hu4_30]; simp only [u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_r .x30 (by decide), hu1_30]
    have hfw4 : W6OnlyWrites heap s u4 (PrepMiLoopFrom i) :=
      (hfw3.mono (fun _ h => Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))).trans
        (hfwMj.mono (fun off h => by
          rcases h with h1 | ⟨j', w', h1, h2, h3, h4⟩
          · exact Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢; omega)
          · exact Or.inr ⟨i, j', w', le_rfl, by omega, h2, h3, h4⟩))
    -- Increment `i` and jump back (`4344..4347` → `4241`)!
    have hu4_i : u4.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 i := by
      rw [hfwMj.read_ctrl (by decide) (by
            rintro (h | ⟨q, w, _, _, _, h⟩)
            · unfold CTRL_TMP0 at h; simp at h
            · have := w6_mu_off_val; unfold CTRL_TMP0 at h; omega) hsp,
        hfw3.read_ctrl (by decide) (by decide) hsp]; exact hi_m
    have cN0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (w6_code_fp128Prep_at cfg 4344 326 rfl (by decide) _ rfl) u4 hu4_pc
      (by rw [hu4_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) hu4_i
    let u41 := (u4.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt 4345)
    have cN1 := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (w6_code_fp128Prep_at cfg 4345 327 rfl (by decide) _ rfl) u41 rfl (val := BitVec.ofNat 64 (i + 1))
      (by simp only [u41, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact w6_ofNat_add1 (by omega))
    let u42 := (u41.setReg .x2 (BitVec.ofNat 64 (i + 1))).setPC (pcAt 4346)
    have cN2 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
      (w6_code_fp128Prep_at cfg 4346 328 rfl (by decide) _ rfl) u42 rfl
      (addr := w6CtrlAddr heap CTRL_TMP0) (val := BitVec.ofNat 64 (i + 1))
      (by simp only [u42, u41, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu4_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide))
      (by simp only [u42, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u43 := (u42.setMem (w6CtrlAddr heap CTRL_TMP0) (BitVec.ofNat 64 (i + 1))).setPC (pcAt 4347)
    have cN3 := w6_step_jal_x0 (regions := regs) (target := 4241) (by decide) (BitVec.ofNat 21 2096728)
      (w6_code_fp128Prep_at cfg 4347 329 rfl (by decide) _ rfl) u43 rfl (by decide)
    let uNext := ((u4.setReg .x2 (BitVec.ofNat 64 (i + 1))).setMem (w6CtrlAddr heap CTRL_TMP0) (BitVec.ofNat 64 (i + 1))).setPC (pcAt 4241)
    have c_inc : Cps (w6Image cfg) regs u4 uNext 4 4 :=
      cps_finish (((cN0.trans cN1).trans cN2).trans cN3)
        (by simp only [uNext, u43, u42, u41, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, setReg_overwrite]; try rfl) rfl rfl
    have hfwN : W6OnlyWrites heap s uNext (PrepMiLoopFrom i) :=
      hfw4.trans ((W6OnlyWrites.of_mem_eq (mem_setReg_eq _ _ _)).trans
        ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP0) (by decide) (Or.inl (by decide))).trans
          (W6OnlyWrites.of_mem_eq (mem_setPC _ _))))
    have hnot_pos_se : ∀ off, off = 64 ∨ off = 184 → ¬ PrepMiLoopFrom i off := by
      intro off hm hp
      rcases hp with h | ⟨_, _, _, _, _, _, _, h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · have : W6_MU_OFF = 12464 := rfl; omega
    obtain ⟨t, stR, cyR, cRest, ht_pc, ht28, ht29, ht30, hfwR, htM, hstR, hcyR⟩ :=
      ih (i + 1) (by omega) uNext rfl
        (by simp only [uNext, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_28)
        (by simp only [uNext, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_29)
        (hfwN.realizes hreal hsp)
        (by rw [hfwN.read_ctrl (by decide) (hnot_pos_se 64 (Or.inl rfl)) hsp]; exact hpos_m)
        (by rw [hfwN.read_ctrl (by decide) (hnot_pos_se 184 (Or.inr rfl)) hsp]; exact hse_m)
        (by simp only [uNext, getMem_setPC]; exact MachineState.getMem_setMem_eq)
    have hfwR_mono : W6OnlyWrites heap uNext t (PrepMiLoopFrom i) :=
      hfwR.mono fun off hp => by rcases hp with h | ⟨i', j', w', h1, h2, h3, h4, h5⟩; exact Or.inl h; exact Or.inr ⟨i', j', w', by omega, h2, h3, h4, h5⟩
    have hstep_b : 14 + st1 + 9 + st4 + 4 + stR ≤ (4800 * s_eff + 500) * (rem' + 1) + 4 := by
      have h1 : 4800 * (s_eff - (i + 1)) ≤ 4800 * s_eff := Nat.mul_le_mul_left 4800 (by omega)
      linarith only [hst1, hst4, hstR, h1]
    have hcyc_b : 15 + cy1 + 9 + cy4 + 4 + cyR ≤ (4800 * s_eff + 500) * (rem' + 1) + 4 := by
      have h1 : 4800 * (s_eff - (i + 1)) ≤ 4800 * s_eff := Nat.mul_le_mul_left 4800 (by omega)
      linarith only [hcy1, hcy4, hcyR, h1]
    refine ⟨t, _, _, ((((c_u0.trans cExt1).trans c_u3).trans cMj).trans c_inc).trans cRest,
      ht_pc, ht28, ht29, ?_, hfwN.trans hfwR_mono, ?_, hstep_b, hcyc_b⟩
    · rw [ht30]; simp only [uNext, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_30_s
    · intro i' j' h1 h2 h3
      by_cases heq : i' = i
      · subst i'
        have hmu0B := w6_mu_off_bounds i j' 0 (by omega) (by omega) (by decide)
        have hmu1B := w6_mu_off_bounds i j' 1 (by omega) (by omega) (by decide)
        have hlo_eq : t.getMem (w6MuAddr heap i j' 0) = u4.getMem (w6MuAddr heap i j' 0) := by
          unfold w6MuAddr
          rw [hfwR.read_w6 hmu0B.1 hmu0B.2 (by
            rintro (h | ⟨i'', j'', w'', ha, hb, hc, hd, he⟩)
            · have : W6_MU_OFF = 12464 := rfl; simp at h; omega
            · have hmul : (i * 192 + j') * 2 + 0 < (i'' * 192 + j'') * 2 + w'' := by omega
              omega) hsp]
          simp only [uNext, getMem_setPC, w6CtrlAddr_eq]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hmu0B.1 (by decide) (by unfold CTRL_TMP0; have : W6_MU_OFF = 12464 := rfl; omega) hsp),
            getMem_setReg]
        have hhi_eq : t.getMem (w6MuAddr heap i j' 1) = u4.getMem (w6MuAddr heap i j' 1) := by
          unfold w6MuAddr
          rw [hfwR.read_w6 hmu1B.1 hmu1B.2 (by
            rintro (h | ⟨i'', j'', w'', ha, hb, hc, hd, he⟩)
            · have : W6_MU_OFF = 12464 := rfl; simp at h; omega
            · have hmul : (i * 192 + j') * 2 + 1 < (i'' * 192 + j'') * 2 + w'' := by omega
              omega) hsp]
          simp only [uNext, getMem_setPC, w6CtrlAddr_eq]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hmu1B.1 (by decide) (by unfold CTRL_TMP0; have : W6_MU_OFF = 12464 := rfl; omega) hsp),
            getMem_setReg]
        dsimp only; rw [show w6Heap cfg p k a b = heap from rfl, hlo_eq, hhi_eq]; exact hu4_M j' (by omega) h3
      · exact htM i' j' (by omega) h2 h3

/-- Master execution theorem for `fn_fp128_prep` (`LBL_fn_fp128_prep = 4018`):
computes optimal radius `R2`, effective dimension `s_eff` (Prefix Escape on `TOP`, Tail-Drop on `INNER`),
accurate 56-bit `B[0..s_eff-1]` (ZERO saturation/underflow), and accurate signed 128-bit Q126
`M[i][j]` (`0 ≤ i < j < s_eff`) while framing all other memory via `PrepWrites`! -/
theorem w6_fp128_prep_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (pos s_len : Nat) (hs1 : 1 ≤ s_len) (hs160 : s_len ≤ 180) (hpos_s : pos + s_len ≤ 1024)
    (isTop : Bool)
    (values : Heap)
    (hD_pos : ∀ r ≤ s_len, 0 < values (CellLayout64.Cell.mk .determinant (pos + r)))
    (hdrop : ∀ a' b', a' ≤ b' → b' < s_len →
      (values (CellLayout64.Cell.mk .determinant (pos + a' + 1)) : ℝ) /
      (values (CellLayout64.Cell.mk .determinant (pos + a')) : ℝ) ≤
      (2 : ℝ) ^ (80 : Int) *
      ((values (CellLayout64.Cell.mk .determinant (pos + b' + 1)) : ℝ) /
       (values (CellLayout64.Cell.mk .determinant (pos + b')) : ℝ)))
    (hsr : ∀ i j, i < j → j < s_len →
      2 * |values (CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i)))| ≤
        values (CellLayout64.Cell.mk .determinant (pos + i + 1)))
    (s : State) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_fp128_prep)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hce : W6CEValid s (w6Heap cfg p k a b) s_len)
    (hpos_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hs_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_S) = BitVec.ofNat 64 s_len)
    (htop_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_IS_TOP) = if isTop then 1#64 else 0#64) :
    ∃ t steps cycles R_man R_exp s_eff,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites (w6Heap cfg p k a b) s t PrepWrites ∧
      t.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_MAN) = R_man ∧
      t.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_R_EXP) = R_exp ∧
      t.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff ∧
      1 ≤ s_eff ∧ s_eff ≤ s_len ∧ 2 ^ 63 ≤ R_man.toNat ∧ |R_exp.toInt| ≤ 2 ^ 29 ∧
      (let C (q : Nat) : ℝ := ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
        ((values (CellLayout64.Cell.mk .determinant (pos + q)) : ℝ) /
         (values (CellLayout64.Cell.mk .determinant pos) : ℝ)) ^ ((1 : ℝ) / (q : ℝ))
       (∃ r_best, 1 ≤ r_best ∧ r_best ≤ s_len ∧ (isTop = true → s_eff = r_best) ∧
         (1 - (2 : ℝ) ^ (-47 : Int)) * C r_best ≤ f64Val R_man R_exp ∧
         f64Val R_man R_exp ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C r_best) ∧
       (∀ q, 1 ≤ q → q ≤ s_len → f64Val R_man R_exp ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C q)) ∧
      (isTop = false → ∀ q, s_eff ≤ q → q < s_len →
        (1 - (2 : ℝ) ^ (-159 : Int)) * f64Val R_man R_exp ≤
          (values (CellLayout64.Cell.mk .determinant (pos + q + 1)) : ℝ) /
          (values (CellLayout64.Cell.mk .determinant (pos + q)) : ℝ)) ∧
      (isTop = false → 2 ≤ s_eff →
        (1 - (2 : ℝ) ^ (-61 : Int)) *
          ((values (CellLayout64.Cell.mk .determinant (pos + s_eff)) : ℝ) /
           (values (CellLayout64.Cell.mk .determinant (pos + s_eff - 1)) : ℝ)) ≤ f64Val R_man R_exp) ∧
      (2 ≤ s_eff →
        (values (CellLayout64.Cell.mk .determinant (pos + s_eff)) : ℝ) /
        (values (CellLayout64.Cell.mk .determinant (pos + s_eff - 1)) : ℝ) ≤ 2 * f64Val R_man R_exp) ∧
      (∀ idx < s_eff,
        let w := t.getMem (w6BAddr (w6Heap cfg p k a b) idx)
        let b_sq : ℝ := (values (CellLayout64.Cell.mk .determinant (pos + idx + 1)) : ℝ) /
                        (values (CellLayout64.Cell.mk .determinant (pos + idx)) : ℝ)
        w ≠ 0#64 ∧
        2 ^ 63 ≤ ((w >>> 8) <<< 8).toNat ∧
        (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq / f64Val R_man R_exp) ≤ unpackB56Val w ∧
        unpackB56Val w ≤ (1 + (2 : ℝ) ^ (-158 : Int)) * (b_sq / f64Val R_man R_exp)) ∧
      (∀ i' j', i' < j' → j' < s_eff →
        let lo := t.getMem (w6MuAddr (w6Heap cfg p k a b) i' j' 0)
        let hi := t.getMem (w6MuAddr (w6Heap cfg p k a b) i' j' 1)
        |s128 hi lo| ≤ 2 ^ 125 + 4 ∧
        |((s128 hi lo : ℝ) / (2 : ℝ) ^ 126) -
          (values (CellLayout64.Cell.mk .nu (1024 * (pos + j') + (pos + i'))) : ℝ) /
          (values (CellLayout64.Cell.mk .determinant (pos + i' + 1)) : ℝ)| ≤ 5 * (2 : ℝ) ^ (-127 : Int)) ∧
      steps ≤ 4800 * s_len * s_len + 40000 * s_len + 600 ∧
      cycles ≤ 4800 * s_len * s_len + 40000 * s_len + 600 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  -- 1. Prologue (`4018..4042`): save `retPC`, extract & cache `D_{pos}`, init `R_exp=1e9, R_man=0, s_eff=1, r=1`
  have c0 := w6_step_sd (regions := regs) (by decide) .x28 .x1 _
    (w6_code_fp128Prep_at cfg 4018 0 rfl (by decide) _ rfl) s hpc
    (addr := w6CtrlAddr heap CTRL_RA_SAVE) (val := retPC)
    (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_RA_SAVE (by decide))
    (hs.w6_rw hkp hp (off := CTRL_RA_SAVE * 8) (by decide) (by decide)) hx1
  let s01 := (s.setMem (w6CtrlAddr heap CTRL_RA_SAVE) retPC).setPC (pcAt 4019)
  have c1 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (w6_code_fp128Prep_at cfg 4019 1 rfl (by decide) _ rfl) s01 rfl (val := BitVec.ofNat 64 pos)
    (by rw [getReg_setPC, getReg_setMem, hx28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide))
    (by simp only [s01, getMem_setPC]; rw [show w6Addr (w6Heap cfg p k a b) (CTRL_CUR_POS * 8) = w6CtrlAddr heap CTRL_CUR_POS from rfl, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp)]; exact hpos_m)
  let s02 := (s01.setReg .x2 (BitVec.ofNat 64 pos)).setPC (pcAt 4020)
  have c2 := w6_cps_alu_slice (regions := regs) sp_2_8 (by decide)
    (w6_code_slice_fp128Prep cfg 2 8 (by decide) sp_2_8 sp_2_8_eq) (by decide) s02 rfl
  let p0 := (execAluList ((s.setMem (w6CtrlAddr heap CTRL_RA_SAVE) retPC).setReg .x2 (BitVec.ofNat 64 pos)) sp_2_8).setPC (pcAt 4028)
  have c_p0 : Cps (w6Image cfg) regs s p0 10 11 :=
    cps_finish ((c0.trans c1).trans c2)
      (by simp only [p0, s02, s01, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, execAluList_setPC_comm]; try rfl) rfl rfl
  have hfw_p0 : W6OnlyWrites heap s p0 (fun off => off = 176) :=
    (W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_RA_SAVE) (v := retPC) (by decide) (by decide)).trans
      (W6OnlyWrites.of_mem_eq (by simp only [p0, mem_setPC, mem_execAluList, mem_setReg_eq, w6CtrlAddr_eq]))
  have hp0_28 : p0.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    simp only [p0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx28
  have hp0_29 : p0.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [p0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hx29
  have hp0_30 : p0.getReg .x30 = s.getReg .x30 := by
    simp only [p0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
  have hp0_10 : p0.getReg .x10 = (CellLayout64.Cell.mk .determinant pos).pointer heap := by
    simp only [p0, getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, getReg_setMem, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hx29]
    exact w6_det_ptr_eq heap pos (by omega)
  obtain ⟨p1, stP1, cyP1, cExt0, hp1_pc, hp1_mem, hp1_keep, hp1_val, hstP1, hcyP1⟩ :=
    w6_jal_extract_cell_at hs hkp hp (callerIdx := 4028) (by decide) (BitVec.ofNat 21 2096476)
      (w6_code_fp128Prep_at cfg 4028 10 rfl (by decide) _ rfl) (by decide)
      (CellLayout64.Cell.mk .determinant pos) (by change pos < 1025; omega) (by show CellLayout64.Kind.determinant.capacity ≤ 2 ^ 20; decide)
      values p0 rfl hp0_10 (hfw_p0.realizes hreal hsp)
  have hD0_pos : 0 < values (CellLayout64.Cell.mk .determinant pos) := by simpa using hD_pos 0 (by omega)
  rw [if_neg (by omega)] at hp1_val
  obtain ⟨hd0_2, hd0_e, _, hd0_lo, hd0_hi⟩ := hp1_val
  have hD0_nat : (((values (CellLayout64.Cell.mk .determinant pos)).natAbs : Nat) : ℝ) =
      (values (CellLayout64.Cell.mk .determinant pos) : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (by omega)]
  rw [hD0_nat] at hd0_lo hd0_hi
  let d0_2 := p1.getReg .x10; let d0_1 := p1.getReg .x11; let d0_0 := p1.getReg .x12; let d0_e := p1.getReg .x13
  have hfw_p1 : W6OnlyWrites heap s p1 (fun off => off = 176) := hfw_p0.trans (W6OnlyWrites.of_mem_eq hp1_mem)
  have hp1_28 : p1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (hp1_keep .x28 (Or.inl rfl)).trans hp0_28
  have hp1_29 : p1.getReg .x29 = BitVec.ofNat 64 heap := (hp1_keep .x29 (Or.inr (Or.inl rfl))).trans hp0_29
  have hp1_30 : p1.getReg .x30 = s.getReg .x30 := (hp1_keep .x30 (Or.inr (Or.inr rfl))).trans hp0_30
  have hp1_ra : p1.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC := by
    rw [getMem_of_mem_eq hp1_mem _]
    have hp0_m : p0.mem = (s.setMem (w6CtrlAddr heap CTRL_RA_SAVE) retPC).mem := by
      simp only [p0, mem_setPC, mem_execAluList, mem_setReg_eq]
    rw [getMem_of_mem_eq hp0_m _]; exact MachineState.getMem_setMem_eq
  -- Store `d0` at `1280..1304` and init `R_exp=10^9, R_man=0, s_eff=1, TMP0=1` (`4029..4042`)
  have c3 := w6_cps_alu_slice (regions := regs) sp_11_2 (by decide)
    (w6_code_slice_fp128Prep cfg 11 2 (by decide) sp_11_2 sp_11_2_eq) (by decide) p1 hp1_pc
  let p2 := (execAluList p1 sp_11_2).setPC (pcAt 4031)
  have hp2_x3 : p2.getReg .x3 = BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 1280) := by
    simp only [p2, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, hp1_28]; simp
  have hp2_r : ∀ reg, reg ≠ .x3 → p2.getReg reg = p1.getReg reg := fun reg hne => by
    simp only [p2, getReg_setPC]; exact getReg_execAluList_not_mem p1 sp_11_2 reg (by simp [aluDestReg, hne])
  have c4 := w6_step_sd (regions := regs) (by decide) .x3 .x10 _
    (w6_code_fp128Prep_at cfg 4031 13 rfl (by decide) _ rfl) p2 rfl
    (addr := w6Addr heap 1280) (val := d0_2) (by rw [hp2_x3]; exact w6_t192_addr_eq heap 1280 0 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1280) (by decide) (by decide)) (hp2_r .x10 (by decide))
  let p21 := (p2.setMem (w6Addr heap 1280) d0_2).setPC (pcAt 4032)
  have c5 := w6_step_sd (regions := regs) (by decide) .x3 .x11 _
    (w6_code_fp128Prep_at cfg 4032 14 rfl (by decide) _ rfl) p21 rfl
    (addr := w6Addr heap 1288) (val := d0_1) (by simp only [p21, getReg_setPC, getReg_setMem, hp2_x3]; exact w6_t192_addr_eq heap 1280 1 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1288) (by decide) (by decide)) (by simp only [p21, getReg_setPC, getReg_setMem]; exact hp2_r .x11 (by decide))
  let p22 := (p21.setMem (w6Addr heap 1288) d0_1).setPC (pcAt 4033)
  have c6 := w6_step_sd (regions := regs) (by decide) .x3 .x12 _
    (w6_code_fp128Prep_at cfg 4033 15 rfl (by decide) _ rfl) p22 rfl
    (addr := w6Addr heap 1296) (val := d0_0) (by simp only [p22, p21, getReg_setPC, getReg_setMem, hp2_x3]; exact w6_t192_addr_eq heap 1280 2 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1296) (by decide) (by decide)) (by simp only [p22, p21, getReg_setPC, getReg_setMem]; exact hp2_r .x12 (by decide))
  let p23 := (p22.setMem (w6Addr heap 1296) d0_0).setPC (pcAt 4034)
  have c7 := w6_step_sd (regions := regs) (by decide) .x3 .x13 _
    (w6_code_fp128Prep_at cfg 4034 16 rfl (by decide) _ rfl) p23 rfl
    (addr := w6Addr heap 1304) (val := d0_e) (by simp only [p23, p22, p21, getReg_setPC, getReg_setMem, hp2_x3]; exact w6_t192_addr_eq heap 1280 3 (by decide) (by decide))
    (hs.w6_rw hkp hp (off := 1304) (by decide) (by decide)) (by simp only [p23, p22, p21, getReg_setPC, getReg_setMem]; exact hp2_r .x13 (by decide))
  let p24 := (p23.setMem (w6Addr heap 1304) d0_e).setPC (pcAt 4035)
  have c8 := w6_cps_alu_slice (regions := regs) sp_17_2 (by decide)
    (w6_code_slice_fp128Prep cfg 17 2 (by decide) sp_17_2 sp_17_2_eq) (by decide) p24 rfl
  let p25 := (execAluList p24 sp_17_2).setPC (pcAt 4037)
  have hp25_x2 : p25.getReg .x2 = BitVec.ofNat 64 1000000000 := by
    simp only [p25, getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte]; decide
  have hp25_28 : p25.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    simp only [p25, p24, p23, p22, p21, getReg_setPC, getReg_setMem, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hp2_r .x28 (by decide), hp1_28]
  have hp25_29 : p25.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [p25, p24, p23, p22, p21, getReg_setPC, getReg_setMem, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hp2_r .x29 (by decide), hp1_29]
  have hp25_30 : p25.getReg .x30 = s.getReg .x30 := by
    simp only [p25, p24, p23, p22, p21, getReg_setPC, getReg_setMem, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hp2_r .x30 (by decide), hp1_30]
  have c9 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
    (w6_code_fp128Prep_at cfg 4037 19 rfl (by decide) _ rfl) p25 rfl
    (addr := w6CtrlAddr heap CTRL_R_EXP) (val := BitVec.ofNat 64 1000000000)
    (by rw [hp25_28]; exact w6_ctrl_addr_eq heap CTRL_R_EXP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_R_EXP * 8) (by decide) (by decide)) hp25_x2
  let p26 := (p25.setMem (w6CtrlAddr heap CTRL_R_EXP) (BitVec.ofNat 64 1000000000)).setPC (pcAt 4038)
  have c10 := w6_step_sd (regions := regs) (by decide) .x28 .x0 _
    (w6_code_fp128Prep_at cfg 4038 20 rfl (by decide) _ rfl) p26 rfl
    (addr := w6CtrlAddr heap CTRL_R_MAN) (val := 0#64)
    (by rw [getReg_setPC, getReg_setMem, hp25_28]; exact w6_ctrl_addr_eq heap CTRL_R_MAN (by decide))
    (hs.w6_rw hkp hp (off := CTRL_R_MAN * 8) (by decide) (by decide)) (by rw [getReg_x0])
  let p27 := (p26.setMem (w6CtrlAddr heap CTRL_R_MAN) 0#64).setPC (pcAt 4039)
  have c11 := w6_step_addi (regions := regs) (by decide) .x2 .x0 _
    (w6_code_fp128Prep_at cfg 4039 21 rfl (by decide) _ rfl) p27 rfl (val := 1#64) (by rw [getReg_setPC, getReg_x0]; decide)
  let p28 := (p27.setReg .x2 1#64).setPC (pcAt 4040)
  have c12 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
    (w6_code_fp128Prep_at cfg 4040 22 rfl (by decide) _ rfl) p28 rfl
    (addr := w6CtrlAddr heap CTRL_S_EFF) (val := 1#64)
    (by simp only [p28, p27, p26, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hp25_28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
    (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide))
    (by simp only [p28, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let p29 := (p28.setMem (w6CtrlAddr heap CTRL_S_EFF) 1#64).setPC (pcAt 4041)
  have c13 := w6_step_addi (regions := regs) (by decide) .x2 .x0 _
    (w6_code_fp128Prep_at cfg 4041 23 rfl (by decide) _ rfl) p29 rfl (val := 1#64) (by rw [getReg_setPC, getReg_x0]; decide)
  let p30 := (p29.setReg .x2 1#64).setPC (pcAt 4042)
  have c14 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
    (w6_code_fp128Prep_at cfg 4042 24 rfl (by decide) _ rfl) p30 rfl
    (addr := w6CtrlAddr heap CTRL_TMP0) (val := 1#64)
    (by simp only [p30, p29, p28, p27, p26, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hp25_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
    (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide))
    (by simp only [p30, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let pInit := (((((p25.setMem (w6CtrlAddr heap CTRL_R_EXP) (BitVec.ofNat 64 1000000000)).setMem (w6CtrlAddr heap CTRL_R_MAN) 0#64).setReg .x2 1#64).setMem (w6CtrlAddr heap CTRL_S_EFF) 1#64).setMem (w6CtrlAddr heap CTRL_TMP0) 1#64).setPC (pcAt 4043)
  have c_pInit : Cps (w6Image cfg) regs p1 pInit 14 14 :=
    cps_finish (((((((((((c3.trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12).trans c13).trans c14)
      (by simp only [pInit, p30, p29, p28, p27, p26, setPC_setReg_comm, setPC_setMem_comm, setPC_overwrite, setMem_setReg_comm, setReg_overwrite]; try rfl) rfl rfl
  have hfw_p25 : W6OnlyWrites heap s p25 (fun off => off ∈ ([176, 1280, 1288, 1296, 1304] : List Nat)) := by
    have hm2 : p2.mem = p1.mem := by simp only [p2, mem_setPC, mem_execAluList]
    have hm25 : p25.mem = ((((p2.setMem (w6Addr heap 1280) d0_2).setMem (w6Addr heap 1288) d0_1).setMem (w6Addr heap 1296) d0_0).setMem (w6Addr heap 1304) d0_e).mem := by
      simp only [p25, p24, p23, p22, p21, mem_setPC, mem_execAluList, setPC_setMem_comm]
    exact ((((((hfw_p1.mono (fun _ h => by simp [h])).trans (W6OnlyWrites.of_mem_eq hm2)).trans
      (W6OnlyWrites.setMem_w6 (by decide) (by decide) (by decide))).trans
      (W6OnlyWrites.setMem_w6 (by decide) (by decide) (by decide))).trans
      (W6OnlyWrites.setMem_w6 (by decide) (by decide) (by decide))).trans
      (W6OnlyWrites.setMem_w6 (by decide) (by decide) (by decide))).trans (W6OnlyWrites.of_mem_eq hm25)
  have hfw_init : W6OnlyWrites heap s pInit (fun off => off ∈ ([120, 152, 160, 176, 184, 1280, 1288, 1296, 1304] : List Nat)) :=
    ((((((hfw_p25.mono (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega)).trans
      (W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_R_EXP) (by decide) (by decide))).trans
      (W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_R_MAN) (by decide) (by decide))).trans
      (W6OnlyWrites.of_mem_eq (mem_setReg_eq _ _ _))).trans
      (W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_S_EFF) (by decide) (by decide))).trans
      (W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP0) (by decide) (by decide))).trans
      (W6OnlyWrites.of_mem_eq (mem_setPC _ _))
  have hpInit_t : ∀ k < 4, pInit.getMem (w6Addr heap (1280 + 8 * k)) =
      ((((p2.setMem (w6Addr heap 1280) d0_2).setMem (w6Addr heap 1288) d0_1).setMem (w6Addr heap 1296) d0_0).setMem (w6Addr heap 1304) d0_e).getMem (w6Addr heap (1280 + 8 * k)) := fun k hk => by
    simp only [pInit, getMem_setPC, w6CtrlAddr_eq]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by have := w6_extra_bytes_val; omega) (by decide) (by unfold CTRL_TMP0; omega) hsp),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by have := w6_extra_bytes_val; omega) (by decide) (by unfold CTRL_S_EFF; omega) hsp),
      getMem_setReg,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by have := w6_extra_bytes_val; omega) (by decide) (by unfold CTRL_R_MAN; omega) hsp),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by have := w6_extra_bytes_val; omega) (by decide) (by unfold CTRL_R_EXP; omega) hsp)]
    have hm25 : p25.mem = ((((p2.setMem (w6Addr heap 1280) d0_2).setMem (w6Addr heap 1288) d0_1).setMem (w6Addr heap 1296) d0_0).setMem (w6Addr heap 1304) d0_e).mem := by
      simp only [p25, p24, p23, p22, p21, mem_setPC, mem_execAluList, setPC_setMem_comm]
    exact getMem_of_mem_eq hm25 _
  have hpInit_ce : W6CEValid pInit heap s_len := fun r hr1 hr2 => by
    have hce_off : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_CE_OFF + r * 8) % 8 = 0 := by
      have := w6_extra_bytes_val; have : W6_CE_OFF = 9480 := rfl; omega
    have hnot : ¬ (W6_CE_OFF + r * 8 ∈ ([120, 152, 160, 176, 184, 1280, 1288, 1296, 1304] : List Nat)) := by
      have : W6_CE_OFF = 9480 := rfl; simp; omega
    unfold w6CEAddr; rw [hfw_init.read_w6 hce_off.1 hce_off.2 hnot hsp]; exact hce r hr1 hr2
  -- 2. Phase 1: `w6_prep_r_loop_at` (`4043 → 4098`)!
  obtain ⟨uR, stR, cyR, R_man, R_exp, r_best, cRLoop, huR_pc, huR_28, huR_29, huR_30, hfwR,
      huR_rm, huR_re, huR_se, hrb1, hrb2, hRm, hRe, hC_spec, hstR, hcyR⟩ :=
    w6_prep_r_loop_at hs hkp hp pos s_len hs1 hs160 hpos_s values hD_pos
      d0_2 d0_1 d0_0 d0_e hd0_2 hd0_e hd0_lo hd0_hi s_len 1 (by omega) le_rfl pInit rfl
      (by simp only [pInit, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hp25_28)
      (by simp only [pInit, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hp25_29)
      (hfw_init.realizes hreal hsp) hpInit_ce
      (by rw [hfw_init.read_ctrl (by decide) (by decide) hsp]; exact hpos_m)
      (by rw [hfw_init.read_ctrl (by decide) (by decide) hsp]; exact hs_m)
      (by simp only [pInit, getMem_setPC]; exact MachineState.getMem_setMem_eq)
      (by rw [hpInit_t 0 (by decide)]; rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]; exact MachineState.getMem_setMem_eq)
      (by rw [hpInit_t 1 (by decide)]; rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp), getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]; exact MachineState.getMem_setMem_eq)
      (by rw [hpInit_t 2 (by decide)]; rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]; exact MachineState.getMem_setMem_eq)
      (by rw [hpInit_t 3 (by decide)]; exact MachineState.getMem_setMem_eq)
      0#64 (BitVec.ofNat 64 1000000000) 1
      (by simp only [pInit, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setReg]; exact MachineState.getMem_setMem_eq)
      (by simp only [pInit, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setReg, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp)]; exact MachineState.getMem_setMem_eq)
      (by simp only [pInit, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp)]; exact MachineState.getMem_setMem_eq)
      (by simp)
  have huR_30_s : uR.getReg .x30 = s.getReg .x30 := by
    rw [huR_30]; simp only [pInit, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hp25_30
  have hfw_uR : W6OnlyWrites heap s uR (fun off => off ∈ ([120, 128, 152, 160, 176, 184, 1280, 1288, 1296, 1304] : List Nat)) :=
    (hfw_init.mono (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega)).trans
      (hfwR.mono (fun _ h => by unfold PrepRLoopWrites at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))
  have hR_pos : 0 < f64Val R_man R_exp := by
    unfold f64Val
    have hrm_pos : (0 : ℝ) < (R_man.toNat : ℝ) := by exact_mod_cast (show 0 < R_man.toNat by omega)
    positivity
  -- Bound `R2 ≤ 2 * b_0` and `b_0 ≤ 2^{72} * R2`!
  let Dfn (q : Nat) : ℝ := (values (CellLayout64.Cell.mk .determinant (pos + q)) : ℝ)
  have hDfn_pos : ∀ q ≤ s_len, 0 < Dfn q := fun q hq => Int.cast_pos.mpr (hD_pos q hq)
  have hR_le_2b0 : f64Val R_man R_exp ≤ 2 * (Dfn 1 / Dfn 0) := by
    have h1 := hC_spec.2.2 1 le_rfl hs1
    have hg1 : ((gammaBarRatCE180 1 : Rat) : ℝ) = 1 := by
      have h100 : gammaBarCENum180 1 = 100000 := by decide
      unfold gammaBarRatCE180; rw [h100]; norm_num
    simp only [Nat.cast_one, div_one, Real.rpow_one, hg1, mul_one] at h1
    have hfac : (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤ 2 := by
      have h1 : (1 + (2 : ℝ) ^ (-47 : Int)) ≤ 3 / 2 := by
        have hh := two_zpow_le_half (k := -47) (by decide)
        generalize (2 : ℝ) ^ (-47 : Int) = e47 at hh ⊢; linarith only [hh]
      have h2 : ((4097 : ℝ) / 4096) ^ 2 ≤ 4 / 3 := by norm_num
      have h3 := mul_le_mul h1 h2 (by norm_num) (by norm_num)
      linarith only [h3]
    have hb0_nn : 0 ≤ Dfn 1 / Dfn 0 := div_nonneg (hDfn_pos 1 hs1).le (hDfn_pos 0 (by omega)).le
    have hrew : (values (CellLayout64.Cell.mk .determinant (pos + 1)) : ℝ) / (values (CellLayout64.Cell.mk .determinant pos) : ℝ) = Dfn 1 / Dfn 0 := by simp [Dfn]
    rw [hrew, ← mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hfac hb0_nn)
  have hb0_le_72R : Dfn 1 / Dfn 0 ≤ (2 : ℝ) ^ (82 : Int) * f64Val R_man R_exp :=
    w6_lll_b0_le_2p72_R2 hs160 hrb1 hrb2 hDfn_pos
      (fun a' b' h1 h2 => by
        have h := hdrop a' b' h1 h2
        simpa [Dfn, show pos + (a' + 1) = pos + a' + 1 by omega, show pos + (b' + 1) = pos + b' + 1 by omega] using h)
      (by simpa [Dfn] using hC_spec.1)
  -- 3. TOP vs INNER dispatch (`4098 → 4155`)!
  have huR_top : uR.getMem (w6CtrlAddr heap CTRL_CUR_IS_TOP) = if isTop then 1#64 else 0#64 := by
    rw [hfw_uR.read_ctrl (by decide) (by decide) hsp]; exact htop_m
  have cDisp0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (w6_code_fp128Prep_at cfg 4098 80 rfl (by decide) _ rfl) uR huR_pc
    (by rw [huR_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide)) huR_top
  let uD0 := (uR.setReg .x2 (if isTop then 1#64 else 0#64)).setPC (pcAt 4099)
  have hdisp : ∃ uB0 stD cyD s_eff,
      Cps (w6Image cfg) regs uR uB0 stD cyD ∧
      uB0.pc = pcAt 4155 ∧
      uB0.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      uB0.getReg .x29 = BitVec.ofNat 64 heap ∧
      uB0.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites heap uR uB0 PrepTDWrites ∧
      uB0.getMem (w6CtrlAddr heap CTRL_S_EFF) = BitVec.ofNat 64 s_eff ∧
      1 ≤ s_eff ∧ s_eff ≤ s_len ∧
      (isTop = true → s_eff = r_best) ∧
      (isTop = false → ∀ q, s_eff ≤ q → q < s_len →
        (1 - (2 : ℝ) ^ (-159 : Int)) * f64Val R_man R_exp ≤
          (values (CellLayout64.Cell.mk .determinant (pos + q + 1)) : ℝ) /
          (values (CellLayout64.Cell.mk .determinant (pos + q)) : ℝ)) ∧
      (isTop = false → 2 ≤ s_eff →
        (1 - (2 : ℝ) ^ (-61 : Int)) * (Dfn s_eff / Dfn (s_eff - 1)) ≤ f64Val R_man R_exp) ∧
      ((s_eff = 1 ∧ Dfn 1 / Dfn 0 ≤ (2 : ℝ) ^ (82 : Int) * f64Val R_man R_exp) ∨
        Dfn s_eff / Dfn (s_eff - 1) ≤ 2 * f64Val R_man R_exp) ∧
      stD ≤ 5300 * s_len + 10 ∧ cyD ≤ 5300 * s_len + 10 := by
    cases isTop with
    | true =>
      have cBne := w6_step_bne_ne (regions := regs) (target := 4155) (by decide) .x2 .x0 _
        (w6_code_fp128Prep_at cfg 4099 81 rfl (by decide) _ rfl) uD0 rfl
        (by simp only [uD0, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; decide) (by decide)
      refine ⟨uD0.setPC (pcAt 4155), 2, 2, r_best, cDisp0.trans cBne, rfl,
        by simp only [uD0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huR_28,
        by simp only [uD0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huR_29,
        by simp only [uD0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huR_30_s,
        W6OnlyWrites.of_mem_eq (by simp only [uD0, mem_setPC, mem_setReg_eq]),
        by simpa only [uD0, getMem_setPC, getMem_setReg] using huR_se,
        hrb1, hrb2, fun _ => rfl, (fun h => by cases h), (fun h => by cases h), ?_, by omega, by omega⟩
      by_cases hr1 : r_best = 1
      · exact Or.inl ⟨hr1, hb0_le_72R⟩
      · right
        exact w6_top_last_le_2R (by omega) (by omega) (hDfn_pos 0 (by omega)) (hDfn_pos (r_best - 1) (by omega))
          (hDfn_pos r_best hrb2) hR_pos (by simpa [Dfn] using hC_spec.1)
          (by simpa [Dfn] using hC_spec.2.2 (r_best - 1) (by omega) (by omega))
    | false =>
      have cBeq := w6_step_bne_eq (regions := regs) (by decide) .x2 .x0 _
        (w6_code_fp128Prep_at cfg 4099 81 rfl (by decide) _ rfl) uD0 rfl
        (by simp only [uD0, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte])
      let uD1 := uD0.setPC (pcAt 4100)
      have cLs := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
        (w6_code_fp128Prep_at cfg 4100 82 rfl (by decide) _ rfl) uD1 rfl (val := BitVec.ofNat 64 s_len)
        (by simp only [uD1, uD0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huR_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_S (by decide))
        (hs.w6_rw hkp hp (off := CTRL_CUR_S * 8) (by decide) (by decide))
        (by simp only [uD1, uD0, getMem_setPC, getMem_setReg]; rw [← w6CtrlAddr_eq, hfw_uR.read_ctrl (by decide) (by decide) hsp]; exact hs_m)
      let uD2 := (uD1.setReg .x2 (BitVec.ofNat 64 s_len)).setPC (pcAt 4101)
      have cSs := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
        (w6_code_fp128Prep_at cfg 4101 83 rfl (by decide) _ rfl) uD2 rfl
        (addr := w6CtrlAddr heap CTRL_S_EFF) (val := BitVec.ofNat 64 s_len)
        (by simp only [uD2, uD1, uD0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huR_28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
        (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide))
        (by simp only [uD2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      let uD3 := (uD2.setMem (w6CtrlAddr heap CTRL_S_EFF) (BitVec.ofNat 64 s_len)).setPC (pcAt 4102)
      have hfwD3 : W6OnlyWrites heap uR uD3 PrepTDWrites :=
        (W6OnlyWrites.of_mem_eq (by simp only [uD2, uD1, uD0, mem_setPC, mem_setReg_eq])).trans
          ((W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_S_EFF) (by decide) (by decide)).trans
            (W6OnlyWrites.of_mem_eq (mem_setPC _ _)))
      obtain ⟨uB0, stT, cyT, s_eff, cTD, huB_pc, huB_28, huB_29, huB_30, hfwTD, huB_se, hse1, hse2, hdrop, hlast, hstT, hcyT⟩ :=
        w6_prep_taildrop_loop_at hs hkp hp pos s_len hs160 hpos_s values hD_pos R_man R_exp hRm hRe s_len hs1 le_rfl uD3 rfl
          (by simp only [uD3, uD2, uD1, uD0, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huR_28)
          (by simp only [uD3, uD2, uD1, uD0, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huR_29)
          (hfwD3.realizes (hfw_uR.realizes hreal hsp) hsp)
          (by rw [hfwD3.read_ctrl (by decide) (by decide) hsp, hfw_uR.read_ctrl (by decide) (by decide) hsp]; exact hpos_m)
          (by rw [hfwD3.read_ctrl (by decide) (by decide) hsp]; exact huR_rm)
          (by rw [hfwD3.read_ctrl (by decide) (by decide) hsp]; exact huR_re)
          (by simp only [uD3, getMem_setPC]; exact MachineState.getMem_setMem_eq)
      refine ⟨uB0, _, _, s_eff, (((cDisp0.trans cBeq).trans cLs).trans cSs).trans cTD, huB_pc, huB_28, huB_29,
        by rw [huB_30]; simp only [uD3, uD2, uD1, uD0, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huR_30_s,
        hfwD3.trans hfwTD, huB_se, hse1, hse2, (fun h => by cases h), fun _ => hdrop, ?_, ?_, by omega, by omega⟩
      · intro _ hse2'
        rcases hlast with h1 | hle
        · omega
        · simpa [Dfn, show pos + s_eff - 1 = pos + (s_eff - 1) by omega] using hle
      · rcases hlast with h1 | hle
        · exact Or.inl ⟨h1, hb0_le_72R⟩
        · right
          have hle' : (1 - (2 : ℝ) ^ (-61 : Int)) * (Dfn s_eff / Dfn (s_eff - 1)) ≤ f64Val R_man R_exp := by
            simpa [Dfn, show pos + s_eff - 1 = pos + (s_eff - 1) by omega] using hle
          have hpos_r : (0 : ℝ) ≤ Dfn s_eff / Dfn (s_eff - 1) :=
            div_nonneg (hDfn_pos s_eff hse2).le (hDfn_pos (s_eff - 1) (by omega)).le
          have hhalf : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ (-61 : Int) := one_sub_two_zpow_ge_half (by decide)
          have h2 := (mul_le_mul_of_nonneg_right hhalf hpos_r).trans hle'
          linarith only [h2]
  obtain ⟨uB0, stD, cyD, s_eff, cDisp, huB0_pc, huB0_28, huB0_29, huB0_30, hfwD, huB0_se, hse1, hse2, htop_se, hinner_drop, hinner_last, hlast_bd, hstD, hcyD⟩ := hdisp
  have hfw_uB0 : W6OnlyWrites heap s uB0 (fun off => off ∈ ([120, 128, 136, 152, 160, 176, 184, 1280, 1288, 1296, 1304, 1312, 1320, 1328, 1336] : List Nat)) :=
    (hfw_uR.mono (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega)).trans
      (hfwD.mono (fun _ h => by unfold PrepTDWrites at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))
  -- 4. Prove `[2^{-72}, 2^{72}]` range for ALL `i < s_eff` and run `w6_prep_B_loop_at` (`4155 → 4240`)!
  have hrange : ∀ idx < s_eff,
      let b_sq : ℝ := (values (CellLayout64.Cell.mk .determinant (pos + idx + 1)) : ℝ) /
                      (values (CellLayout64.Cell.mk .determinant (pos + idx)) : ℝ)
      (2 : ℝ) ^ (-82 : Int) ≤ b_sq / f64Val R_man R_exp ∧ b_sq / f64Val R_man R_exp ≤ (2 : ℝ) ^ (82 : Int) := by
    have h := w6_b_ratio_range_of_lll hs160 hse1 hse2 (b_sq := fun idx => Dfn (idx + 1) / Dfn idx) hR_pos
      (fun idx hi => div_pos (hDfn_pos (idx + 1) (by omega)) (hDfn_pos idx (by omega)))
      (fun a' b' h1 h2 => by
        have hl := hdrop a' b' h1 h2
        simpa [Dfn, show pos + (a' + 1) = pos + a' + 1 by omega, show pos + (b' + 1) = pos + b' + 1 by omega] using hl)
      hR_le_2b0
      (by rcases hlast_bd with ⟨h1, h2⟩ | hle; exact Or.inl ⟨h1, h2⟩; exact Or.inr (by simpa [show s_eff - 1 + 1 = s_eff by omega] using hle))
    intro idx hi; simpa [Dfn, show pos + (idx + 1) = pos + idx + 1 by omega] using h idx hi
  have cBinit := w6_step_sd (regions := regs) (by decide) .x28 .x0 _
    (w6_code_fp128Prep_at cfg 4155 137 rfl (by decide) _ rfl) uB0 huB0_pc
    (addr := w6CtrlAddr heap CTRL_TMP0) (val := 0#64)
    (by rw [huB0_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
    (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) (by rw [getReg_x0])
  let uB1 := (uB0.setMem (w6CtrlAddr heap CTRL_TMP0) 0#64).setPC (pcAt 4156)
  have hfw_uB1 : W6OnlyWrites heap uB0 uB1 (fun off => off = 120) :=
    (W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP0) (by decide) (by decide)).trans
      (W6OnlyWrites.of_mem_eq (mem_setPC _ _))
  obtain ⟨uB, stB, cyB, cBLoop, huB_pc, huB_28, huB_29, huB_30, hfwB, huB_vals, hstB, hcyB⟩ :=
    w6_prep_B_loop_at hs hkp hp pos s_eff hse1 (by omega) (by omega) values (fun r hr => hD_pos r (by omega))
      R_man R_exp hRm hRe hrange s_eff 0 (by omega) uB1 rfl
      (by simp only [uB1, getReg_setPC, getReg_setMem]; exact huB0_28)
      (by simp only [uB1, getReg_setPC, getReg_setMem]; exact huB0_29)
      (hfw_uB1.realizes (hfw_uB0.realizes hreal hsp) hsp)
      (by rw [hfw_uB1.read_ctrl (by decide) (by decide) hsp, hfw_uB0.read_ctrl (by decide) (by decide) hsp]; exact hpos_m)
      (by rw [hfw_uB1.read_ctrl (by decide) (by decide) hsp, hfwD.read_ctrl (by decide) (by decide) hsp]; exact huR_rm)
      (by rw [hfw_uB1.read_ctrl (by decide) (by decide) hsp, hfwD.read_ctrl (by decide) (by decide) hsp]; exact huR_re)
      (by rw [hfw_uB1.read_ctrl (by decide) (by decide) hsp]; exact huB0_se)
      (by simp only [uB1, getMem_setPC]; exact MachineState.getMem_setMem_eq)
  have huB_30_s : uB.getReg .x30 = s.getReg .x30 := by
    rw [huB_30]; simp only [uB1, getReg_setPC, getReg_setMem]; exact huB0_30
  -- 5. Phase 3: `w6_prep_Mi_loop_at` (`4240 → 4348`)!
  have cMinit := w6_step_sd (regions := regs) (by decide) .x28 .x0 _
    (w6_code_fp128Prep_at cfg 4240 222 rfl (by decide) _ rfl) uB huB_pc
    (addr := w6CtrlAddr heap CTRL_TMP0) (val := 0#64)
    (by rw [huB_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
    (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) (by rw [getReg_x0])
  let uM1 := (uB.setMem (w6CtrlAddr heap CTRL_TMP0) 0#64).setPC (pcAt 4241)
  have hfw_uM1 : W6OnlyWrites heap uB uM1 (fun off => off = 120) :=
    (W6OnlyWrites.setMem_ctrl (heap := heap) (idx := CTRL_TMP0) (by decide) (by decide)).trans
      (W6OnlyWrites.of_mem_eq (mem_setPC _ _))
  have hfw_toM1 : W6OnlyWrites heap uB0 uM1 (PrepBLoopFrom 0) :=
    ((hfw_uB1.mono (fun _ h => Or.inl (by simp [h]))).trans hfwB).trans
      (hfw_uM1.mono (fun _ h => Or.inl (by simp [h])))
  obtain ⟨uM, stM, cyM, cMLoop, huM_pc, huM_28, huM_29, huM_30, hfwM, huM_vals, hstM, hcyM⟩ :=
    w6_prep_Mi_loop_at hs hkp hp pos s_eff (by omega) (by omega) values (fun r hr => hD_pos r (by omega))
      (fun i j hij hj => hsr i j hij (by omega)) s_eff 0 (by omega) uM1 rfl
      (by simp only [uM1, getReg_setPC, getReg_setMem]; exact huB_28)
      (by simp only [uM1, getReg_setPC, getReg_setMem]; exact huB_29)
      (hfw_toM1.realizes (hfw_uB0.realizes hreal hsp) hsp)
      (by rw [hfw_toM1.read_ctrl (by decide) (by
            rintro (h | ⟨idx, _, _, h⟩)
            · unfold CTRL_CUR_POS at h; simp at h
            · have := w6_b_off_val; unfold CTRL_CUR_POS at h; omega) hsp, hfw_uB0.read_ctrl (by decide) (by decide) hsp]; exact hpos_m)
      (by rw [hfw_toM1.read_ctrl (by decide) (by
            rintro (h | ⟨idx, _, _, h⟩)
            · unfold CTRL_S_EFF at h; simp at h
            · have := w6_b_off_val; unfold CTRL_S_EFF at h; omega) hsp]; exact huB0_se)
      (by simp only [uM1, getMem_setPC]; exact MachineState.getMem_setMem_eq)
  have huM_30_s : uM.getReg .x30 = s.getReg .x30 := by
    rw [huM_30]; simp only [uM1, getReg_setPC, getReg_setMem]; exact huB_30_s
  -- 6. Epilogue (`4348..4349`): load `retPC` from `CTRL_RA_SAVE`, return via `JALR x0, x1, 0`!
  have hnot_mi_ctrl : ∀ off, off ∈ ([152, 160, 176, 184] : List Nat) → ¬ PrepMiLoopFrom 0 off := by
    intro off hm hp; rcases hp with h | ⟨_, _, _, _, _, _, _, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm h; omega
    · have : W6_MU_OFF = 12464 := rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
  have hnot_b_ctrl : ∀ off, off ∈ ([152, 160, 176, 184] : List Nat) → ¬ PrepBLoopFrom 0 off := by
    intro off hm hp; rcases hp with h | ⟨_, _, _, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm h; omega
    · have : W6_B_OFF = 10928 := rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
  have huM_ra : uM.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC := by
    rw [hfwM.read_ctrl (by decide) (hnot_mi_ctrl 176 (by simp)) hsp,
      hfw_toM1.read_ctrl (by decide) (hnot_b_ctrl 176 (by simp)) hsp,
      hfwD.read_ctrl (by decide) (by decide) hsp,
      hfwR.read_ctrl (by decide) (by decide) hsp]
    have hpI_ra : pInit.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC := by
      simp only [pInit, getMem_setPC]
      rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp), getMem_setReg,
        getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp)]
      have hm25 : p25.mem = ((((p2.setMem (w6Addr heap 1280) d0_2).setMem (w6Addr heap 1288) d0_1).setMem (w6Addr heap 1296) d0_0).setMem (w6Addr heap 1304) d0_e).mem := by
        simp only [p25, p24, p23, p22, p21, mem_setPC, mem_execAluList, setPC_setMem_comm]
      rw [getMem_of_mem_eq hm25 _, w6CtrlAddr_eq]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp),
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (by decide) (by decide) (by decide) hsp)]
      have hm2 : p2.mem = p1.mem := by simp only [p2, mem_setPC, mem_execAluList]
      rw [getMem_of_mem_eq hm2 _, ← w6CtrlAddr_eq]; exact hp1_ra
    exact hpI_ra
  have cEpi0 := w6_step_ld (regions := regs) (by decide) .x1 .x28 _
    (w6_code_fp128Prep_at cfg 4348 330 rfl (by decide) _ rfl) uM huM_pc
    (by rw [huM_28]; exact w6_ctrl_addr_eq heap CTRL_RA_SAVE (by decide))
    (hs.w6_rw hkp hp (off := CTRL_RA_SAVE * 8) (by decide) (by decide)) huM_ra
  let uM2 := (uM.setReg .x1 retPC).setPC (pcAt 4349)
  have cEpi1 := w6_step_jalr_x0 (regions := regs) (by decide) .x1
    (w6_code_fp128Prep_at cfg 4349 331 rfl (by decide) _ rfl) uM2 rfl
    (by simp only [uM2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) hret_even
  let tFin := uM2.setPC retPC
  have hfw_tot : W6OnlyWrites heap s tFin PrepWrites :=
    (((hfw_uB0.mono (fun _ h => Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))).trans
      (hfw_toM1.mono (fun off h => by
        rcases h with h1 | ⟨idx, _, h2, h3⟩
        · exact Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢; omega)
        · exact Or.inr (by have : W6_B_OFF = 10928 := rfl; have : W6_X_OFF = 602288 := rfl; omega)))).trans
      (hfwM.mono (fun off h => by
        rcases h with h1 | ⟨i', j', w', _, h2, h3, h4, h5⟩
        · exact Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢; omega)
        · exact Or.inr (by have : W6_B_OFF = 10928 := rfl; have : W6_MU_OFF = 12464 := rfl; have : W6_X_OFF = 602288 := rfl; omega)))).trans
      (W6OnlyWrites.of_mem_eq (by simp only [tFin, uM2, mem_setPC, mem_setReg_eq]))
  have hst_tot : 10 + stP1 + 14 + stR + stD + 1 + stB + 1 + stM + 2 ≤ 4800 * s_len * s_len + 40000 * s_len + 600 := by
    have h1 : 4800 * s_eff * s_eff ≤ 4800 * s_len * s_len := by nlinarith only [hse2]
    have h2 : 500 * s_eff ≤ 500 * s_len := by omega
    have h3 : 9600 * s_eff ≤ 9600 * s_len := by omega
    have hstM' : stM ≤ 4800 * s_eff * s_eff + 500 * s_eff + 4 := by simpa [Nat.add_mul] using hstM
    linarith only [hstP1, hstR, hstD, hstB, hstM', h1, h2, h3]
  have hcy_tot : 11 + cyP1 + 14 + cyR + cyD + 1 + cyB + 1 + cyM + 2 ≤ 4800 * s_len * s_len + 40000 * s_len + 600 := by
    have h1 : 4800 * s_eff * s_eff ≤ 4800 * s_len * s_len := by nlinarith only [hse2]
    have h2 : 500 * s_eff ≤ 500 * s_len := by omega
    have h3 : 9600 * s_eff ≤ 9600 * s_len := by omega
    have hcyM' : cyM ≤ 4800 * s_eff * s_eff + 500 * s_eff + 4 := by simpa [Nat.add_mul] using hcyM
    linarith only [hcyP1, hcyR, hcyD, hcyB, hcyM', h1, h2, h3]
  refine ⟨tFin, _, _, R_man, R_exp, s_eff, (((((((c_p0.trans cExt0).trans c_pInit).trans cRLoop).trans cDisp).trans (cBinit.trans cBLoop)).trans (cMinit.trans cMLoop)).trans (cEpi0.trans cEpi1)),
    rfl,
    by simp only [tFin, uM2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huM_28,
    by simp only [tFin, uM2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huM_29,
    by simp only [tFin, uM2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huM_30_s,
    hfw_tot,
    by simp only [tFin, uM2, getMem_setPC, getMem_setReg]; rw [hfwM.read_ctrl (by decide) (hnot_mi_ctrl 160 (by simp)) hsp, hfw_toM1.read_ctrl (by decide) (hnot_b_ctrl 160 (by simp)) hsp, hfwD.read_ctrl (by decide) (by decide) hsp]; exact huR_rm,
    by simp only [tFin, uM2, getMem_setPC, getMem_setReg]; rw [hfwM.read_ctrl (by decide) (hnot_mi_ctrl 152 (by simp)) hsp, hfw_toM1.read_ctrl (by decide) (hnot_b_ctrl 152 (by simp)) hsp, hfwD.read_ctrl (by decide) (by decide) hsp]; exact huR_re,
    by simp only [tFin, uM2, getMem_setPC, getMem_setReg]; rw [hfwM.read_ctrl (by decide) (hnot_mi_ctrl 184 (by simp)) hsp, hfw_toM1.read_ctrl (by decide) (hnot_b_ctrl 184 (by simp)) hsp]; exact huB0_se,
    hse1, hse2, hRm, hRe,
    ⟨⟨r_best, hrb1, hrb2, htop_se, hC_spec.1, hC_spec.2.1⟩, hC_spec.2.2⟩,
    hinner_drop,
    fun hfl hse2' => by simpa [Dfn, show pos + s_eff - 1 = pos + (s_eff - 1) by omega] using hinner_last hfl hse2',
    fun hse2' => by
      rcases hlast_bd with ⟨h1, _⟩ | hle
      · omega
      · simpa [Dfn, show pos + s_eff - 1 = pos + (s_eff - 1) by omega] using hle,
    ?_, ?_, by have := hst_tot; omega, by have := hcy_tot; omega⟩
  · intro idx hidx
    have hBeq : tFin.getMem (w6BAddr heap idx) = uB.getMem (w6BAddr heap idx) := by
      have hb_b : W6_B_OFF + idx * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_B_OFF + idx * 8) % 8 = 0 := by
        have := w6_extra_bytes_val; have := w6_b_off_val; omega
      simp only [tFin, uM2, getMem_setPC, getMem_setReg]; unfold w6BAddr
      rw [hfwM.read_w6 hb_b.1 hb_b.2 (by
        rintro (h | ⟨_, _, _, _, _, _, _, h⟩)
        · have := w6_b_off_val; simp at h; omega
        · have := w6_b_off_val; have := w6_mu_off_val; omega) hsp,
        hfw_uM1.read_w6 hb_b.1 hb_b.2 (by have := w6_b_off_val; omega) hsp]
    dsimp only; rw [show w6Heap cfg p k a b = heap from rfl, hBeq]; exact huB_vals idx (Nat.zero_le idx) hidx
  · intro i' j' hij hj
    simpa only [tFin, uM2, getMem_setPC, getMem_setReg] using huM_vals i' j' (Nat.zero_le i') hij hj

#print axioms w6_fp128_prep_at

end HermiteSVP.W6.ExecPrep
