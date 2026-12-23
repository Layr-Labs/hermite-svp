import Submission.Code
import Submission.Math

namespace HermiteSVP.Dim4

open Riscv RiscvZkvm.Rv64
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem minor2_bound {a b c d : Int} (ha : -(131071 : Int) ≤ a ∧ a ≤ 131071)
    (hb : -(131071 : Int) ≤ b ∧ b ≤ 131071) (hc : -(131071 : Int) ≤ c ∧ c ≤ 131071)
    (hd : -(131071 : Int) ≤ d ∧ d ≤ 131071) :
    -(2 * 131071 ^ 2 : Int) ≤ a * b - c * d ∧ a * b - c * d ≤ 2 * 131071 ^ 2 := by constructor <;> nlinarith

private theorem minor3_bound {a b c q1 q2 q3 : Int}
    (ha : -(131071 : Int) ≤ a ∧ a ≤ 131071) (hb : -(131071 : Int) ≤ b ∧ b ≤ 131071) (hc : -(131071 : Int) ≤ c ∧ c ≤ 131071)
    (hq1 : -(2 * 131071 ^ 2 : Int) ≤ q1 ∧ q1 ≤ 2 * 131071 ^ 2)
    (hq2 : -(2 * 131071 ^ 2 : Int) ≤ q2 ∧ q2 ≤ 2 * 131071 ^ 2)
    (hq3 : -(2 * 131071 ^ 2 : Int) ≤ q3 ∧ q3 ≤ 2 * 131071 ^ 2) :
    (-(6 * 131071 ^ 3 : Int) ≤ a * q1 - b * q2 + c * q3 ∧ a * q1 - b * q2 + c * q3 ≤ 6 * 131071 ^ 3) ∧
    (-(6 * 131071 ^ 3 : Int) ≤ a * q1 - b * q2 - c * q3 ∧ a * q1 - b * q2 - c * q3 ≤ 6 * 131071 ^ 3) := by
  have h1 : |a * q1| ≤ 131071 * (2 * 131071 ^ 2) := by rw [abs_mul]; exact mul_le_mul (abs_le.mpr ha) (abs_le.mpr hq1) (abs_nonneg _) (by norm_num)
  have h2 : |b * q2| ≤ 131071 * (2 * 131071 ^ 2) := by rw [abs_mul]; exact mul_le_mul (abs_le.mpr hb) (abs_le.mpr hq2) (abs_nonneg _) (by norm_num)
  have h3 : |c * q3| ≤ 131071 * (2 * 131071 ^ 2) := by rw [abs_mul]; exact mul_le_mul (abs_le.mpr hc) (abs_le.mpr hq3) (abs_nonneg _) (by norm_num)
  rw [abs_le] at h1 h2 h3; constructor <;> constructor <;> linarith

theorem run_k4 {p : Nat} (hp0 : 0 < p) (hkp : 4 ≤ p) (hp4 : p ≤ 4)
    (B : Basis 4) (input : RiscvDimensionInput p B) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 4 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧ HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p 4 GAMMA_NUM GAMMA_DEN res.state) ∧ res.cycles ≤ W_CLAIM := by
  let s0 := riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN
  let reg := dimensionRegions p 4 image S_CLAIM GAMMA_NUM GAMMA_DEN
  have iw := inputLimbs_eq_one hp0 hp4; have ow := outputLimbs_eq_one hp0 hp4
  have h11_eq : s0.getReg .x11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 4 * 4)) := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p 4) = _; simp [riscvDimensionOutputBase, inputBytes, iw]
  have hb (i j : Fin 4) := entries_bound hp0 hp4 input i j
  let r10v : Word := BitVec.ofNat 64 DIMENSION_INPUT_BASE
  let r11v : Word := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 4 * 4))
  let u1 : Word := s0.getReg .x1; let u2 : Word := s0.getReg .x2; let u3 : Word := s0.getReg .x3; let u4 : Word := s0.getReg .x4
  let u5 : Word := s0.getReg .x5; let u6 : Word := s0.getReg .x6; let u7 : Word := s0.getReg .x7; let u8 : Word := s0.getReg .x8
  let u9 : Word := s0.getReg .x9; let u13 : Word := s0.getReg .x13; let u14 : Word := s0.getReg .x14; let u15 : Word := s0.getReg .x15
  let u16 : Word := s0.getReg .x16; let u17 : Word := s0.getReg .x17; let u18 : Word := s0.getReg .x18; let u19 : Word := s0.getReg .x19
  let u20 : Word := s0.getReg .x20; let u21 : Word := s0.getReg .x21; let u22 : Word := s0.getReg .x22; let u23 : Word := s0.getReg .x23
  let u24 : Word := s0.getReg .x24; let u25 : Word := s0.getReg .x25; let u26 : Word := s0.getReg .x26; let u27 : Word := s0.getReg .x27
  let u28 : Word := s0.getReg .x28; let u29 : Word := s0.getReg .x29; let u30 : Word := s0.getReg .x30; let u31 : Word := s0.getReg .x31
  let rf_0 : RF := ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h0 : Reaches reg image s0 0 0 0 rf_0 s0.getMem := by
    refine ⟨s0, GuardedRuns.zero _ _ _, ⟨rfl, fun r => ?_, fun _ => rfl⟩⟩
    cases r <;> first | exact h11_eq | rfl
  let rf_1 : RF := ⟨(0#64), u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h1 : Reaches reg image s0 1 1 1 rf_1 s0.getMem := step_ADDI (rd := .x1) (rs1 := .x12) (imm := (4092#12)) (v := (0#64)) h0 (by decide) dec_0 (by change (4#64) + signExtend12 (4092#12) = (0#64); decide)
  have h2 : Reaches reg image s0 2 2 2 rf_1 s0.getMem := step_BNE_not_taken (rs1 := .x1) (rs2 := .x0) (off := (356#13)) h1 (by decide) dec_1 rfl
  let w_2 : Word := BitVec.ofInt 64 (B 2 0)
  let rf_2 : RF := ⟨w_2, u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have p4_1 : Reaches reg image s0 3 3 3 rf_2 s0.getMem := step_LD (rd := .x1) (rs1 := .x10) (off := (72#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 72)) (v := w_2) h2 (by decide) dec_2 rfl (permits_in hp0 hp4 72 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 2 0)
  let w_3 : Word := BitVec.ofInt 64 (B 2 1)
  let rf_3 : RF := ⟨w_2, w_3, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have p4_2 : Reaches reg image s0 4 4 4 rf_3 s0.getMem := step_LD (rd := .x2) (rs1 := .x10) (off := (80#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 80)) (v := w_3) p4_1 (by decide) dec_3 rfl (permits_in hp0 hp4 80 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 2 1)
  let w_4 : Word := BitVec.ofInt 64 (B 2 2)
  let rf_4 : RF := ⟨w_2, w_3, w_4, u4, u5, u6, u7, u8, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have p4_3 : Reaches reg image s0 5 5 5 rf_4 s0.getMem := step_LD (rd := .x3) (rs1 := .x10) (off := (88#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 88)) (v := w_4) p4_2 (by decide) dec_4 rfl (permits_in hp0 hp4 88 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 2 2)
  let w_5 : Word := BitVec.ofInt 64 (B 2 3)
  let rf_5 : RF := ⟨w_2, w_3, w_4, w_5, u5, u6, u7, u8, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have p4_4 : Reaches reg image s0 6 6 6 rf_5 s0.getMem := step_LD (rd := .x4) (rs1 := .x10) (off := (96#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 96)) (v := w_5) p4_3 (by decide) dec_5 rfl (permits_in hp0 hp4 96 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 2 3)
  let w_6 : Word := BitVec.ofInt 64 (B 3 0)
  let rf_6 : RF := ⟨w_2, w_3, w_4, w_5, w_6, u6, u7, u8, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have p4_5 : Reaches reg image s0 7 7 7 rf_6 s0.getMem := step_LD (rd := .x5) (rs1 := .x10) (off := (104#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 104)) (v := w_6) p4_4 (by decide) dec_6 rfl (permits_in hp0 hp4 104 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 3 0)
  let w_7 : Word := BitVec.ofInt 64 (B 3 1)
  let rf_7 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, u7, u8, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have p4_6 : Reaches reg image s0 8 8 8 rf_7 s0.getMem := step_LD (rd := .x6) (rs1 := .x10) (off := (112#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 112)) (v := w_7) p4_5 (by decide) dec_7 rfl (permits_in hp0 hp4 112 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 3 1)
  let w_8 : Word := BitVec.ofInt 64 (B 3 2)
  let rf_8 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, u8, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have p4_7 : Reaches reg image s0 9 9 9 rf_8 s0.getMem := step_LD (rd := .x7) (rs1 := .x10) (off := (120#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 120)) (v := w_8) p4_6 (by decide) dec_8 rfl (permits_in hp0 hp4 120 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 3 2)
  let w_9 : Word := BitVec.ofInt 64 (B 3 3)
  let rf_9 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have p4_8 : Reaches reg image s0 10 10 10 rf_9 s0.getMem := step_LD (rd := .x8) (rs1 := .x10) (off := (128#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 128)) (v := w_9) p4_7 (by decide) dec_9 rfl (permits_in hp0 hp4 128 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 3 3)
  let v_10 : Int := B 2 0 * B 3 1
  let w_10 : Word := BitVec.ofInt 64 v_10
  let rf_10 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_10, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have p4_9 : Reaches reg image s0 11 11 12 rf_10 s0.getMem := step_MUL (rd := .x20) (rs1 := .x1) (rs2 := .x6) (v := w_10) p4_8 (by decide) dec_10 (ofInt_mul (B 2 0) (B 3 1))
  let v_11 : Int := B 2 1 * B 3 0
  let w_11 : Word := BitVec.ofInt 64 v_11
  let rf_11 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_10, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_11, u31⟩
  have p4_10 : Reaches reg image s0 12 12 14 rf_11 s0.getMem := step_MUL (rd := .x30) (rs1 := .x2) (rs2 := .x5) (v := w_11) p4_9 (by decide) dec_11 (ofInt_mul (B 2 1) (B 3 0))
  let v_12 : Int := v_10 - v_11
  let w_12 : Word := BitVec.ofInt 64 v_12
  let rf_12 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_11, u31⟩
  have p4_11 : Reaches reg image s0 13 13 15 rf_12 s0.getMem := step_SUB (rd := .x20) (rs1 := .x20) (rs2 := .x30) (v := w_12) p4_10 (by decide) dec_12 (ofInt_sub (v_10) (v_11))
  let v_13 : Int := B 2 0 * B 3 2
  let w_13 : Word := BitVec.ofInt 64 v_13
  let rf_13 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_13, u22, u23, u24, u25, u26, u27, u28, u29, w_11, u31⟩
  have p4_12 : Reaches reg image s0 14 14 17 rf_13 s0.getMem := step_MUL (rd := .x21) (rs1 := .x1) (rs2 := .x7) (v := w_13) p4_11 (by decide) dec_13 (ofInt_mul (B 2 0) (B 3 2))
  let v_14 : Int := B 2 2 * B 3 0
  let w_14 : Word := BitVec.ofInt 64 v_14
  let rf_14 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_13, u22, u23, u24, u25, u26, u27, u28, u29, w_14, u31⟩
  have p4_13 : Reaches reg image s0 15 15 19 rf_14 s0.getMem := step_MUL (rd := .x30) (rs1 := .x3) (rs2 := .x5) (v := w_14) p4_12 (by decide) dec_14 (ofInt_mul (B 2 2) (B 3 0))
  let v_15 : Int := v_13 - v_14
  let w_15 : Word := BitVec.ofInt 64 v_15
  let rf_15 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, u22, u23, u24, u25, u26, u27, u28, u29, w_14, u31⟩
  have p4_14 : Reaches reg image s0 16 16 20 rf_15 s0.getMem := step_SUB (rd := .x21) (rs1 := .x21) (rs2 := .x30) (v := w_15) p4_13 (by decide) dec_15 (ofInt_sub (v_13) (v_14))
  let v_16 : Int := B 2 0 * B 3 3
  let w_16 : Word := BitVec.ofInt 64 v_16
  let rf_16 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_16, u23, u24, u25, u26, u27, u28, u29, w_14, u31⟩
  have p4_15 : Reaches reg image s0 17 17 22 rf_16 s0.getMem := step_MUL (rd := .x22) (rs1 := .x1) (rs2 := .x8) (v := w_16) p4_14 (by decide) dec_16 (ofInt_mul (B 2 0) (B 3 3))
  let v_17 : Int := B 2 3 * B 3 0
  let w_17 : Word := BitVec.ofInt 64 v_17
  let rf_17 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_16, u23, u24, u25, u26, u27, u28, u29, w_17, u31⟩
  have p4_16 : Reaches reg image s0 18 18 24 rf_17 s0.getMem := step_MUL (rd := .x30) (rs1 := .x4) (rs2 := .x5) (v := w_17) p4_15 (by decide) dec_17 (ofInt_mul (B 2 3) (B 3 0))
  let v_18 : Int := v_16 - v_17
  let w_18 : Word := BitVec.ofInt 64 v_18
  let rf_18 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_18, u23, u24, u25, u26, u27, u28, u29, w_17, u31⟩
  have p4_17 : Reaches reg image s0 19 19 25 rf_18 s0.getMem := step_SUB (rd := .x22) (rs1 := .x22) (rs2 := .x30) (v := w_18) p4_16 (by decide) dec_18 (ofInt_sub (v_16) (v_17))
  let v_19 : Int := B 2 1 * B 3 2
  let w_19 : Word := BitVec.ofInt 64 v_19
  let rf_19 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_18, w_19, u24, u25, u26, u27, u28, u29, w_17, u31⟩
  have p4_18 : Reaches reg image s0 20 20 27 rf_19 s0.getMem := step_MUL (rd := .x23) (rs1 := .x2) (rs2 := .x7) (v := w_19) p4_17 (by decide) dec_19 (ofInt_mul (B 2 1) (B 3 2))
  let v_20 : Int := B 2 2 * B 3 1
  let w_20 : Word := BitVec.ofInt 64 v_20
  let rf_20 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_18, w_19, u24, u25, u26, u27, u28, u29, w_20, u31⟩
  have p4_19 : Reaches reg image s0 21 21 29 rf_20 s0.getMem := step_MUL (rd := .x30) (rs1 := .x3) (rs2 := .x6) (v := w_20) p4_18 (by decide) dec_20 (ofInt_mul (B 2 2) (B 3 1))
  let v_21 : Int := v_19 - v_20
  let w_21 : Word := BitVec.ofInt 64 v_21
  let rf_21 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_18, w_21, u24, u25, u26, u27, u28, u29, w_20, u31⟩
  have p4_20 : Reaches reg image s0 22 22 30 rf_21 s0.getMem := step_SUB (rd := .x23) (rs1 := .x23) (rs2 := .x30) (v := w_21) p4_19 (by decide) dec_21 (ofInt_sub (v_19) (v_20))
  let v_22 : Int := B 2 1 * B 3 3
  let w_22 : Word := BitVec.ofInt 64 v_22
  let rf_22 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_22, u25, u26, u27, u28, u29, w_20, u31⟩
  have p4_21 : Reaches reg image s0 23 23 32 rf_22 s0.getMem := step_MUL (rd := .x24) (rs1 := .x2) (rs2 := .x8) (v := w_22) p4_20 (by decide) dec_22 (ofInt_mul (B 2 1) (B 3 3))
  let v_23 : Int := B 2 3 * B 3 1
  let w_23 : Word := BitVec.ofInt 64 v_23
  let rf_23 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_22, u25, u26, u27, u28, u29, w_23, u31⟩
  have p4_22 : Reaches reg image s0 24 24 34 rf_23 s0.getMem := step_MUL (rd := .x30) (rs1 := .x4) (rs2 := .x6) (v := w_23) p4_21 (by decide) dec_23 (ofInt_mul (B 2 3) (B 3 1))
  let v_24 : Int := v_22 - v_23
  let w_24 : Word := BitVec.ofInt 64 v_24
  let rf_24 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, u25, u26, u27, u28, u29, w_23, u31⟩
  have p4_23 : Reaches reg image s0 25 25 35 rf_24 s0.getMem := step_SUB (rd := .x24) (rs1 := .x24) (rs2 := .x30) (v := w_24) p4_22 (by decide) dec_24 (ofInt_sub (v_22) (v_23))
  let v_25 : Int := B 2 2 * B 3 3
  let w_25 : Word := BitVec.ofInt 64 v_25
  let rf_25 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, w_25, u26, u27, u28, u29, w_23, u31⟩
  have p4_24 : Reaches reg image s0 26 26 37 rf_25 s0.getMem := step_MUL (rd := .x25) (rs1 := .x3) (rs2 := .x8) (v := w_25) p4_23 (by decide) dec_25 (ofInt_mul (B 2 2) (B 3 3))
  let v_26 : Int := B 2 3 * B 3 2
  let w_26 : Word := BitVec.ofInt 64 v_26
  let rf_26 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, w_25, u26, u27, u28, u29, w_26, u31⟩
  have p4_25 : Reaches reg image s0 27 27 39 rf_26 s0.getMem := step_MUL (rd := .x30) (rs1 := .x4) (rs2 := .x7) (v := w_26) p4_24 (by decide) dec_26 (ofInt_mul (B 2 3) (B 3 2))
  let v_27 : Int := v_25 - v_26
  let w_27 : Word := BitVec.ofInt 64 v_27
  let rf_27 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, u15, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_26, u31⟩
  have p4_26 : Reaches reg image s0 28 28 40 rf_27 s0.getMem := step_SUB (rd := .x25) (rs1 := .x25) (rs2 := .x30) (v := w_27) p4_25 (by decide) dec_27 (ofInt_sub (v_25) (v_26))
  let w_28 : Word := BitVec.ofInt 64 (B 1 0)
  let rf_28 : RF := ⟨w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_26, u31⟩
  have p4_27 : Reaches reg image s0 29 29 41 rf_28 s0.getMem := step_LD (rd := .x15) (rs1 := .x10) (off := (40#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40)) (v := w_28) p4_26 (by decide) dec_28 rfl (permits_in hp0 hp4 40 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 1 0)
  let w_29 : Word := BitVec.ofInt 64 (B 1 1)
  let rf_29 : RF := ⟨w_2, w_29, w_4, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_26, u31⟩
  have p4_28 : Reaches reg image s0 30 30 42 rf_29 s0.getMem := step_LD (rd := .x2) (rs1 := .x10) (off := (48#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48)) (v := w_29) p4_27 (by decide) dec_29 rfl (permits_in hp0 hp4 48 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 1 1)
  let w_30 : Word := BitVec.ofInt 64 (B 1 2)
  let rf_30 : RF := ⟨w_2, w_29, w_30, w_5, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_26, u31⟩
  have p4_29 : Reaches reg image s0 31 31 43 rf_30 s0.getMem := step_LD (rd := .x3) (rs1 := .x10) (off := (56#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 56)) (v := w_30) p4_28 (by decide) dec_30 rfl (permits_in hp0 hp4 56 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 1 2)
  let w_31 : Word := BitVec.ofInt 64 (B 1 3)
  let rf_31 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_7, w_8, w_9, u9, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_26, u31⟩
  have p4_30 : Reaches reg image s0 32 32 44 rf_31 s0.getMem := step_LD (rd := .x4) (rs1 := .x10) (off := (64#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 64)) (v := w_31) p4_29 (by decide) dec_31 rfl (permits_in hp0 hp4 64 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 1 3)
  let w_32 : Word := BitVec.ofInt 64 (B 0 0)
  let rf_32 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_7, w_8, w_9, w_32, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_26, u31⟩
  have p4_31 : Reaches reg image s0 33 33 45 rf_32 s0.getMem := step_LD (rd := .x9) (rs1 := .x10) (off := (8#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)) (v := w_32) p4_30 (by decide) dec_32 rfl (permits_in hp0 hp4 8 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 0 0)
  let w_33 : Word := BitVec.ofInt 64 (B 0 1)
  let rf_33 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_8, w_9, w_32, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_26, u31⟩
  have p4_32 : Reaches reg image s0 34 34 46 rf_33 s0.getMem := step_LD (rd := .x6) (rs1 := .x10) (off := (16#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16)) (v := w_33) p4_31 (by decide) dec_33 rfl (permits_in hp0 hp4 16 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 0 1)
  let w_34 : Word := BitVec.ofInt 64 (B 0 2)
  let rf_34 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_9, w_32, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_26, u31⟩
  have p4_33 : Reaches reg image s0 35 35 47 rf_34 s0.getMem := step_LD (rd := .x7) (rs1 := .x10) (off := (24#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24)) (v := w_34) p4_32 (by decide) dec_34 rfl (permits_in hp0 hp4 24 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 0 2)
  let w_35 : Word := BitVec.ofInt 64 (B 0 3)
  let rf_35 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, u19, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_26, u31⟩
  have p4_34 : Reaches reg image s0 36 36 48 rf_35 s0.getMem := step_LD (rd := .x8) (rs1 := .x10) (off := (32#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32)) (v := w_35) p4_33 (by decide) dec_35 rfl (permits_in hp0 hp4 32 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 0 3)
  have hbq_0 : -(2 * 131071 ^ 2 : Int) ≤ v_12 ∧ v_12 ≤ 2 * 131071 ^ 2 := minor2_bound (hb 2 0) (hb 3 1) (hb 2 1) (hb 3 0)
  have hbq_1 : -(2 * 131071 ^ 2 : Int) ≤ v_15 ∧ v_15 ≤ 2 * 131071 ^ 2 := minor2_bound (hb 2 0) (hb 3 2) (hb 2 2) (hb 3 0)
  have hbq_2 : -(2 * 131071 ^ 2 : Int) ≤ v_18 ∧ v_18 ≤ 2 * 131071 ^ 2 := minor2_bound (hb 2 0) (hb 3 3) (hb 2 3) (hb 3 0)
  have hbq_3 : -(2 * 131071 ^ 2 : Int) ≤ v_21 ∧ v_21 ≤ 2 * 131071 ^ 2 := minor2_bound (hb 2 1) (hb 3 2) (hb 2 2) (hb 3 1)
  have hbq_4 : -(2 * 131071 ^ 2 : Int) ≤ v_24 ∧ v_24 ≤ 2 * 131071 ^ 2 := minor2_bound (hb 2 1) (hb 3 3) (hb 2 3) (hb 3 1)
  have hbq_5 : -(2 * 131071 ^ 2 : Int) ≤ v_27 ∧ v_27 ≤ 2 * 131071 ^ 2 := minor2_bound (hb 2 2) (hb 3 3) (hb 2 3) (hb 3 2)
  let v_36 : Int := B 1 1 * v_27
  let w_36 : Word := BitVec.ofInt 64 v_36
  let rf_36 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, w_36, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_26, u31⟩
  have c4_0_1 : Reaches reg image s0 37 37 50 rf_36 s0.getMem := step_MUL (rd := .x19) (rs1 := .x2) (rs2 := .x25) (v := w_36) p4_34 (by decide) dec_36 (ofInt_mul (B 1 1) (v_27))
  let v_37 : Int := B 1 2 * v_24
  let w_37 : Word := BitVec.ofInt 64 v_37
  let rf_37 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, w_36, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_37, u31⟩
  have c4_0_2 : Reaches reg image s0 38 38 52 rf_37 s0.getMem := step_MUL (rd := .x30) (rs1 := .x3) (rs2 := .x24) (v := w_37) c4_0_1 (by decide) dec_37 (ofInt_mul (B 1 2) (v_24))
  let v_38 : Int := v_36 - v_37
  let w_38 : Word := BitVec.ofInt 64 v_38
  let rf_38 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, w_38, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_37, u31⟩
  have c4_0_3 : Reaches reg image s0 39 39 53 rf_38 s0.getMem := step_SUB (rd := .x19) (rs1 := .x19) (rs2 := .x30) (v := w_38) c4_0_2 (by decide) dec_38 (ofInt_sub (v_36) (v_37))
  let v_39 : Int := B 1 3 * v_21
  let w_39 : Word := BitVec.ofInt 64 v_39
  let rf_39 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, w_38, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_39, u31⟩
  have c4_0_4 : Reaches reg image s0 40 40 55 rf_39 s0.getMem := step_MUL (rd := .x30) (rs1 := .x4) (rs2 := .x23) (v := w_39) c4_0_3 (by decide) dec_39 (ofInt_mul (B 1 3) (v_21))
  let v_40 : Int := v_38 + v_39
  let w_40 : Word := BitVec.ofInt 64 v_40
  let rf_40 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), u13, u14, w_28, u16, u17, u18, w_40, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_39, u31⟩
  have c4_0_5 : Reaches reg image s0 41 41 56 rf_40 s0.getMem := step_ADD (rd := .x19) (rs1 := .x19) (rs2 := .x30) (v := w_40) c4_0_4 (by decide) dec_40 (ofInt_add (v_38) (v_39))
  have hbc_0 : -(6 * 131071 ^ 3 : Int) ≤ v_40 ∧ v_40 ≤ 6 * 131071 ^ 3 := (minor3_bound (hb 1 1) (hb 1 2) (hb 1 3) hbq_5 hbq_4 hbq_3).1
  have hprod_0 : -(6 * 131071 ^ 4 : Int) ≤ B 0 0 * v_40 ∧ B 0 0 * v_40 ≤ 6 * 131071 ^ 4 := by have h := mul_le_mul (abs_le.mpr (hb 0 0)) (abs_le.mpr hbc_0) (abs_nonneg _) (by norm_num); rw [← abs_mul, abs_le] at h; constructor <;> linarith
  let lo_0 : Word := w_32 * w_40
  let hi_0 : Word := rv64_mulh w_32 w_40
  let rf_41 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_0, u14, w_28, u16, u17, u18, w_40, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_39, u31⟩
  let rf_42 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_0, hi_0, w_28, u16, u17, u18, w_40, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_39, u31⟩
  have t4_0_m1 : Reaches reg image s0 42 42 58 rf_41 s0.getMem := step_MUL (rd := .x13) (rs1 := .x9) (rs2 := .x19) (v := lo_0) c4_0_5 (by decide) dec_41 rfl
  have t4_0_m2 : Reaches reg image s0 43 43 60 rf_42 s0.getMem := step_MULH (rd := .x14) (rs1 := .x9) (rs2 := .x19) (v := hi_0) t4_0_m1 (by decide) dec_42 rfl
  let acc_0 : Int := B 0 0 * v_40
  have hval_0 : val128 lo_0 hi_0 = acc_0 := by
    have h1 := val128_mul_mulh w_32 w_40; dsimp only [w_32, w_40] at h1
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by have := hb 0 0; omega) (by have := hb 0 0; omega), BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)] at h1; exact h1
  have haccb_0 : -(1 * (6 * 131071 ^ 4) : Int) ≤ acc_0 ∧ acc_0 ≤ 1 * (6 * 131071 ^ 4) := by simpa [acc_0] using hprod_0
  let v_43 : Int := B 1 2 * v_18
  let w_43 : Word := BitVec.ofInt 64 v_43
  let rf_43 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_0, hi_0, w_28, u16, u17, u18, w_43, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_39, u31⟩
  have c4_1_1 : Reaches reg image s0 44 44 62 rf_43 s0.getMem := step_MUL (rd := .x19) (rs1 := .x3) (rs2 := .x22) (v := w_43) t4_0_m2 (by decide) dec_43 (ofInt_mul (B 1 2) (v_18))
  let v_44 : Int := B 1 0 * v_27
  let w_44 : Word := BitVec.ofInt 64 v_44
  let rf_44 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_0, hi_0, w_28, u16, u17, u18, w_43, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_44, u31⟩
  have c4_1_2 : Reaches reg image s0 45 45 64 rf_44 s0.getMem := step_MUL (rd := .x30) (rs1 := .x15) (rs2 := .x25) (v := w_44) c4_1_1 (by decide) dec_44 (ofInt_mul (B 1 0) (v_27))
  let v_45 : Int := v_43 - v_44
  let w_45 : Word := BitVec.ofInt 64 v_45
  let rf_45 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_0, hi_0, w_28, u16, u17, u18, w_45, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_44, u31⟩
  have c4_1_3 : Reaches reg image s0 46 46 65 rf_45 s0.getMem := step_SUB (rd := .x19) (rs1 := .x19) (rs2 := .x30) (v := w_45) c4_1_2 (by decide) dec_45 (ofInt_sub (v_43) (v_44))
  let v_46 : Int := B 1 3 * v_15
  let w_46 : Word := BitVec.ofInt 64 v_46
  let rf_46 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_0, hi_0, w_28, u16, u17, u18, w_45, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_46, u31⟩
  have c4_1_4 : Reaches reg image s0 47 47 67 rf_46 s0.getMem := step_MUL (rd := .x30) (rs1 := .x4) (rs2 := .x21) (v := w_46) c4_1_3 (by decide) dec_46 (ofInt_mul (B 1 3) (v_15))
  let v_47 : Int := v_45 - v_46
  let w_47 : Word := BitVec.ofInt 64 v_47
  let rf_47 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_0, hi_0, w_28, u16, u17, u18, w_47, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_46, u31⟩
  have c4_1_5 : Reaches reg image s0 48 48 68 rf_47 s0.getMem := step_SUB (rd := .x19) (rs1 := .x19) (rs2 := .x30) (v := w_47) c4_1_4 (by decide) dec_47 (ofInt_sub (v_45) (v_46))
  have hbc_1 : -(6 * 131071 ^ 3 : Int) ≤ v_47 ∧ v_47 ≤ 6 * 131071 ^ 3 := (minor3_bound (hb 1 2) (hb 1 0) (hb 1 3) hbq_2 hbq_5 hbq_1).2
  have hprod_1 : -(6 * 131071 ^ 4 : Int) ≤ B 0 1 * v_47 ∧ B 0 1 * v_47 ≤ 6 * 131071 ^ 4 := by have h := mul_le_mul (abs_le.mpr (hb 0 1)) (abs_le.mpr hbc_1) (abs_nonneg _) (by norm_num); rw [← abs_mul, abs_le] at h; constructor <;> linarith
  let plo_1 : Word := w_33 * w_47
  let phi_1 : Word := rv64_mulh w_33 w_47
  let lo_1 : Word := lo_0 + plo_1
  let cy_1 : Word := if BitVec.ult lo_1 plo_1 then 1 else 0
  let him_1 : Word := hi_0 + phi_1
  let hi_1 : Word := him_1 + cy_1
  let rf_48 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_0, hi_0, w_28, u16, u17, u18, w_47, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_46, plo_1⟩
  let rf_49 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_0, hi_0, w_28, u16, u17, u18, phi_1, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_46, plo_1⟩
  let rf_50 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_1, hi_0, w_28, u16, u17, u18, phi_1, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_46, plo_1⟩
  let rf_51 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_1, hi_0, w_28, u16, u17, u18, phi_1, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_1, plo_1⟩
  let rf_52 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_1, him_1, w_28, u16, u17, u18, phi_1, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_1, plo_1⟩
  let rf_53 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_1, hi_1, w_28, u16, u17, u18, phi_1, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_1, plo_1⟩
  have t4_1_m1 : Reaches reg image s0 49 49 70 rf_48 s0.getMem := step_MUL (rd := .x31) (rs1 := .x6) (rs2 := .x19) (v := plo_1) c4_1_5 (by decide) dec_48 rfl
  have t4_1_m2 : Reaches reg image s0 50 50 72 rf_49 s0.getMem := step_MULH (rd := .x19) (rs1 := .x6) (rs2 := .x19) (v := phi_1) t4_1_m1 (by decide) dec_49 rfl
  have t4_1_a1 : Reaches reg image s0 51 51 73 rf_50 s0.getMem := step_ADD (rd := .x13) (rs1 := .x13) (rs2 := .x31) (v := lo_1) t4_1_m2 (by decide) dec_50 rfl
  have t4_1_c1 : Reaches reg image s0 52 52 74 rf_51 s0.getMem := step_SLTU (rd := .x30) (rs1 := .x13) (rs2 := .x31) (v := cy_1) t4_1_a1 (by decide) dec_51 rfl
  have t4_1_a2 : Reaches reg image s0 53 53 75 rf_52 s0.getMem := step_ADD (rd := .x14) (rs1 := .x14) (rs2 := .x19) (v := him_1) t4_1_c1 (by decide) dec_52 rfl
  have t4_1_a3 : Reaches reg image s0 54 54 76 rf_53 s0.getMem := step_ADD (rd := .x14) (rs1 := .x14) (rs2 := .x30) (v := hi_1) t4_1_a2 (by decide) dec_53 rfl
  let acc_1 : Int := acc_0 + B 0 1 * v_47
  have haccb_1 : -((2 : Int) * (6 * 131071 ^ 4)) ≤ acc_1 ∧ acc_1 ≤ (2 : Int) * (6 * 131071 ^ 4) := by dsimp only [acc_1]; constructor <;> linarith [haccb_0, hprod_1]
  have hval_1 : val128 lo_1 hi_1 = acc_1 := by
    have hp := val128_mul_mulh w_33 w_47; dsimp only [w_33, w_47] at hp
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by have := hb 0 1; omega) (by have := hb 0 1; omega), BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)] at hp
    have hadd := val128_add lo_0 hi_0 plo_1 phi_1 (by rw [hval_0, hp]; linarith [haccb_0, hprod_1]) (by rw [hval_0, hp]; linarith [haccb_0, hprod_1])
    dsimp only at hadd; rw [hval_0, hp] at hadd; exact hadd
  let v_54 : Int := B 1 0 * v_24
  let w_54 : Word := BitVec.ofInt 64 v_54
  let rf_54 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_1, hi_1, w_28, u16, u17, u18, w_54, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_1, plo_1⟩
  have c4_2_1 : Reaches reg image s0 55 55 78 rf_54 s0.getMem := step_MUL (rd := .x19) (rs1 := .x15) (rs2 := .x24) (v := w_54) t4_1_a3 (by decide) dec_54 (ofInt_mul (B 1 0) (v_24))
  let v_55 : Int := B 1 1 * v_18
  let w_55 : Word := BitVec.ofInt 64 v_55
  let rf_55 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_1, hi_1, w_28, u16, u17, u18, w_54, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_55, plo_1⟩
  have c4_2_2 : Reaches reg image s0 56 56 80 rf_55 s0.getMem := step_MUL (rd := .x30) (rs1 := .x2) (rs2 := .x22) (v := w_55) c4_2_1 (by decide) dec_55 (ofInt_mul (B 1 1) (v_18))
  let v_56 : Int := v_54 - v_55
  let w_56 : Word := BitVec.ofInt 64 v_56
  let rf_56 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_1, hi_1, w_28, u16, u17, u18, w_56, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_55, plo_1⟩
  have c4_2_3 : Reaches reg image s0 57 57 81 rf_56 s0.getMem := step_SUB (rd := .x19) (rs1 := .x19) (rs2 := .x30) (v := w_56) c4_2_2 (by decide) dec_56 (ofInt_sub (v_54) (v_55))
  let v_57 : Int := B 1 3 * v_12
  let w_57 : Word := BitVec.ofInt 64 v_57
  let rf_57 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_1, hi_1, w_28, u16, u17, u18, w_56, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_57, plo_1⟩
  have c4_2_4 : Reaches reg image s0 58 58 83 rf_57 s0.getMem := step_MUL (rd := .x30) (rs1 := .x4) (rs2 := .x20) (v := w_57) c4_2_3 (by decide) dec_57 (ofInt_mul (B 1 3) (v_12))
  let v_58 : Int := v_56 + v_57
  let w_58 : Word := BitVec.ofInt 64 v_58
  let rf_58 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_1, hi_1, w_28, u16, u17, u18, w_58, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_57, plo_1⟩
  have c4_2_5 : Reaches reg image s0 59 59 84 rf_58 s0.getMem := step_ADD (rd := .x19) (rs1 := .x19) (rs2 := .x30) (v := w_58) c4_2_4 (by decide) dec_58 (ofInt_add (v_56) (v_57))
  have hbc_2 : -(6 * 131071 ^ 3 : Int) ≤ v_58 ∧ v_58 ≤ 6 * 131071 ^ 3 := (minor3_bound (hb 1 0) (hb 1 1) (hb 1 3) hbq_4 hbq_2 hbq_0).1
  have hprod_2 : -(6 * 131071 ^ 4 : Int) ≤ B 0 2 * v_58 ∧ B 0 2 * v_58 ≤ 6 * 131071 ^ 4 := by have h := mul_le_mul (abs_le.mpr (hb 0 2)) (abs_le.mpr hbc_2) (abs_nonneg _) (by norm_num); rw [← abs_mul, abs_le] at h; constructor <;> linarith
  let plo_2 : Word := w_34 * w_58
  let phi_2 : Word := rv64_mulh w_34 w_58
  let lo_2 : Word := lo_1 + plo_2
  let cy_2 : Word := if BitVec.ult lo_2 plo_2 then 1 else 0
  let him_2 : Word := hi_1 + phi_2
  let hi_2 : Word := him_2 + cy_2
  let rf_59 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_1, hi_1, w_28, u16, u17, u18, w_58, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_57, plo_2⟩
  let rf_60 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_1, hi_1, w_28, u16, u17, u18, phi_2, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_57, plo_2⟩
  let rf_61 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_2, hi_1, w_28, u16, u17, u18, phi_2, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_57, plo_2⟩
  let rf_62 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_2, hi_1, w_28, u16, u17, u18, phi_2, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_2, plo_2⟩
  let rf_63 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_2, him_2, w_28, u16, u17, u18, phi_2, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_2, plo_2⟩
  let rf_64 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_2, hi_2, w_28, u16, u17, u18, phi_2, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_2, plo_2⟩
  have t4_2_m1 : Reaches reg image s0 60 60 86 rf_59 s0.getMem := step_MUL (rd := .x31) (rs1 := .x7) (rs2 := .x19) (v := plo_2) c4_2_5 (by decide) dec_59 rfl
  have t4_2_m2 : Reaches reg image s0 61 61 88 rf_60 s0.getMem := step_MULH (rd := .x19) (rs1 := .x7) (rs2 := .x19) (v := phi_2) t4_2_m1 (by decide) dec_60 rfl
  have t4_2_a1 : Reaches reg image s0 62 62 89 rf_61 s0.getMem := step_ADD (rd := .x13) (rs1 := .x13) (rs2 := .x31) (v := lo_2) t4_2_m2 (by decide) dec_61 rfl
  have t4_2_c1 : Reaches reg image s0 63 63 90 rf_62 s0.getMem := step_SLTU (rd := .x30) (rs1 := .x13) (rs2 := .x31) (v := cy_2) t4_2_a1 (by decide) dec_62 rfl
  have t4_2_a2 : Reaches reg image s0 64 64 91 rf_63 s0.getMem := step_ADD (rd := .x14) (rs1 := .x14) (rs2 := .x19) (v := him_2) t4_2_c1 (by decide) dec_63 rfl
  have t4_2_a3 : Reaches reg image s0 65 65 92 rf_64 s0.getMem := step_ADD (rd := .x14) (rs1 := .x14) (rs2 := .x30) (v := hi_2) t4_2_a2 (by decide) dec_64 rfl
  let acc_2 : Int := acc_1 + B 0 2 * v_58
  have haccb_2 : -((3 : Int) * (6 * 131071 ^ 4)) ≤ acc_2 ∧ acc_2 ≤ (3 : Int) * (6 * 131071 ^ 4) := by dsimp only [acc_2]; constructor <;> linarith [haccb_1, hprod_2]
  have hval_2 : val128 lo_2 hi_2 = acc_2 := by
    have hp := val128_mul_mulh w_34 w_58; dsimp only [w_34, w_58] at hp
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by have := hb 0 2; omega) (by have := hb 0 2; omega), BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)] at hp
    have hadd := val128_add lo_1 hi_1 plo_2 phi_2 (by rw [hval_1, hp]; linarith [haccb_1, hprod_2]) (by rw [hval_1, hp]; linarith [haccb_1, hprod_2])
    dsimp only at hadd; rw [hval_1, hp] at hadd; exact hadd
  let v_65 : Int := B 1 1 * v_15
  let w_65 : Word := BitVec.ofInt 64 v_65
  let rf_65 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_2, hi_2, w_28, u16, u17, u18, w_65, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_2, plo_2⟩
  have c4_3_1 : Reaches reg image s0 66 66 94 rf_65 s0.getMem := step_MUL (rd := .x19) (rs1 := .x2) (rs2 := .x21) (v := w_65) t4_2_a3 (by decide) dec_65 (ofInt_mul (B 1 1) (v_15))
  let v_66 : Int := B 1 0 * v_21
  let w_66 : Word := BitVec.ofInt 64 v_66
  let rf_66 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_2, hi_2, w_28, u16, u17, u18, w_65, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_66, plo_2⟩
  have c4_3_2 : Reaches reg image s0 67 67 96 rf_66 s0.getMem := step_MUL (rd := .x30) (rs1 := .x15) (rs2 := .x23) (v := w_66) c4_3_1 (by decide) dec_66 (ofInt_mul (B 1 0) (v_21))
  let v_67 : Int := v_65 - v_66
  let w_67 : Word := BitVec.ofInt 64 v_67
  let rf_67 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_2, hi_2, w_28, u16, u17, u18, w_67, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_66, plo_2⟩
  have c4_3_3 : Reaches reg image s0 68 68 97 rf_67 s0.getMem := step_SUB (rd := .x19) (rs1 := .x19) (rs2 := .x30) (v := w_67) c4_3_2 (by decide) dec_67 (ofInt_sub (v_65) (v_66))
  let v_68 : Int := B 1 2 * v_12
  let w_68 : Word := BitVec.ofInt 64 v_68
  let rf_68 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_2, hi_2, w_28, u16, u17, u18, w_67, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_68, plo_2⟩
  have c4_3_4 : Reaches reg image s0 69 69 99 rf_68 s0.getMem := step_MUL (rd := .x30) (rs1 := .x3) (rs2 := .x20) (v := w_68) c4_3_3 (by decide) dec_68 (ofInt_mul (B 1 2) (v_12))
  let v_69 : Int := v_67 - v_68
  let w_69 : Word := BitVec.ofInt 64 v_69
  let rf_69 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_2, hi_2, w_28, u16, u17, u18, w_69, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_68, plo_2⟩
  have c4_3_5 : Reaches reg image s0 70 70 100 rf_69 s0.getMem := step_SUB (rd := .x19) (rs1 := .x19) (rs2 := .x30) (v := w_69) c4_3_4 (by decide) dec_69 (ofInt_sub (v_67) (v_68))
  have hbc_3 : -(6 * 131071 ^ 3 : Int) ≤ v_69 ∧ v_69 ≤ 6 * 131071 ^ 3 := (minor3_bound (hb 1 1) (hb 1 0) (hb 1 2) hbq_1 hbq_3 hbq_0).2
  have hprod_3 : -(6 * 131071 ^ 4 : Int) ≤ B 0 3 * v_69 ∧ B 0 3 * v_69 ≤ 6 * 131071 ^ 4 := by have h := mul_le_mul (abs_le.mpr (hb 0 3)) (abs_le.mpr hbc_3) (abs_nonneg _) (by norm_num); rw [← abs_mul, abs_le] at h; constructor <;> linarith
  let plo_3 : Word := w_35 * w_69
  let phi_3 : Word := rv64_mulh w_35 w_69
  let lo_3 : Word := lo_2 + plo_3
  let cy_3 : Word := if BitVec.ult lo_3 plo_3 then 1 else 0
  let him_3 : Word := hi_2 + phi_3
  let hi_3 : Word := him_3 + cy_3
  let rf_70 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_2, hi_2, w_28, u16, u17, u18, w_69, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_68, plo_3⟩
  let rf_71 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_2, hi_2, w_28, u16, u17, u18, phi_3, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_68, plo_3⟩
  let rf_72 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_3, hi_2, w_28, u16, u17, u18, phi_3, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, w_68, plo_3⟩
  let rf_73 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_3, hi_2, w_28, u16, u17, u18, phi_3, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_3, plo_3⟩
  let rf_74 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_3, him_3, w_28, u16, u17, u18, phi_3, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_3, plo_3⟩
  let rf_75 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_3, hi_3, w_28, u16, u17, u18, phi_3, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_3, plo_3⟩
  have t4_3_m1 : Reaches reg image s0 71 71 102 rf_70 s0.getMem := step_MUL (rd := .x31) (rs1 := .x8) (rs2 := .x19) (v := plo_3) c4_3_5 (by decide) dec_70 rfl
  have t4_3_m2 : Reaches reg image s0 72 72 104 rf_71 s0.getMem := step_MULH (rd := .x19) (rs1 := .x8) (rs2 := .x19) (v := phi_3) t4_3_m1 (by decide) dec_71 rfl
  have t4_3_a1 : Reaches reg image s0 73 73 105 rf_72 s0.getMem := step_ADD (rd := .x13) (rs1 := .x13) (rs2 := .x31) (v := lo_3) t4_3_m2 (by decide) dec_72 rfl
  have t4_3_c1 : Reaches reg image s0 74 74 106 rf_73 s0.getMem := step_SLTU (rd := .x30) (rs1 := .x13) (rs2 := .x31) (v := cy_3) t4_3_a1 (by decide) dec_73 rfl
  have t4_3_a2 : Reaches reg image s0 75 75 107 rf_74 s0.getMem := step_ADD (rd := .x14) (rs1 := .x14) (rs2 := .x19) (v := him_3) t4_3_c1 (by decide) dec_74 rfl
  have t4_3_a3 : Reaches reg image s0 76 76 108 rf_75 s0.getMem := step_ADD (rd := .x14) (rs1 := .x14) (rs2 := .x30) (v := hi_3) t4_3_a2 (by decide) dec_75 rfl
  let acc_3 : Int := acc_2 + B 0 3 * v_69
  have haccb_3 : -((4 : Int) * (6 * 131071 ^ 4)) ≤ acc_3 ∧ acc_3 ≤ (4 : Int) * (6 * 131071 ^ 4) := by dsimp only [acc_3]; constructor <;> linarith [haccb_2, hprod_3]
  have hval_3 : val128 lo_3 hi_3 = acc_3 := by
    have hp := val128_mul_mulh w_35 w_69; dsimp only [w_35, w_69] at hp
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by have := hb 0 3; omega) (by have := hb 0 3; omega), BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)] at hp
    have hadd := val128_add lo_2 hi_2 plo_3 phi_3 (by rw [hval_2, hp]; linarith [haccb_2, hprod_3]) (by rw [hval_2, hp]; linarith [haccb_2, hprod_3])
    dsimp only at hadd; rw [hval_2, hp] at hadd; exact hadd
  let sra4 : Word := BitVec.sshiftRight lo_3 63
  let sum4 : Word := lo_3 + 262144#64
  let rf_76 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_3, hi_3, w_28, u16, u17, u18, sra4, w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_3, plo_3⟩
  let rf_77 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_3, hi_3, w_28, u16, u17, u18, (262144#64), w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, cy_3, plo_3⟩
  let rf_78 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_3, hi_3, w_28, u16, u17, u18, (262144#64), w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, sum4, plo_3⟩
  let rf_79 : RF := ⟨w_2, w_29, w_30, w_31, w_6, w_33, w_34, w_35, w_32, r10v, r11v, (4#64), lo_3, hi_3, w_28, u16, u17, u18, (524288#64), w_12, w_15, w_18, w_21, w_24, w_27, u26, u27, u28, u29, sum4, plo_3⟩
  have hacc_det : acc_3 = B.det := by dsimp only [v_10, v_11, v_12, v_13, v_14, v_15, v_16, v_17, v_18, v_19, v_20, v_21, v_22, v_23, v_24, v_25, v_26, v_27, v_36, v_37, v_38, v_39, v_40, acc_0, v_43, v_44, v_45, v_46, v_47, acc_1, v_54, v_55, v_56, v_57, v_58, acc_2, v_65, v_66, v_67, v_68, v_69, acc_3]; rw [det_eq_fin4_row0]
  have hval_det : val128 lo_3 hi_3 = B.det := hval_3.trans hacc_det
  have hsra : Reaches reg image s0 77 77 109 rf_76 s0.getMem := step_SRAI (rd := .x19) (rs1 := .x13) (shamt := 63#6) (v := sra4) t4_3_a3 (by decide) dec_76 rfl
  have finish_col4 : ∀ {st' cy'} {rf' : RF}, Reaches reg image s0 82 st' cy' rf' s0.getMem →
      rf'.r9 = BitVec.ofInt 64 (B 0 0) → rf'.r15 = BitVec.ofInt 64 (B 1 0) →
      rf'.r1 = BitVec.ofInt 64 (B 2 0) → rf'.r5 = BitVec.ofInt 64 (B 3 0) →
      rf'.r11 = r11v → st' + 8 ≤ W_CLAIM → cy' + 8 ≤ W_CLAIM → 262145 ≤ |B.det| →
      let res := execute image W_CLAIM s0 (some reg)
      res.exit = .success ∧ HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p 4 GAMMA_NUM GAMMA_DEN res.state) ∧ res.cycles ≤ W_CLAIM := by
    intro st' cy' rf' hcol hr9 hr15 hr1 hr5 hr11 hst hcy hlarge
    have hc1 := step_SD (rs1 := .x11) (rs2 := .x15) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 4 * 4) + 8)) hcol (by decide) dec_82 (by change rf'.r11 + 8#64 = _; rw [hr11]; rfl) (permits_out hp0 hp4 8 (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    have hc2 := step_SD (rs1 := .x11) (rs2 := .x1) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 4 * 4) + 16)) hc1 (by decide) dec_83 (by change rf'.r11 + 16#64 = _; rw [hr11]; rfl) (permits_out hp0 hp4 16 (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    have hc3 := step_SD (rs1 := .x11) (rs2 := .x5) (off := 24#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 4 * 4) + 24)) hc2 (by decide) dec_84 (by change rf'.r11 + 24#64 = _; rw [hr11]; rfl) (permits_out hp0 hp4 24 (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    have hc4 := step_ADDI (rd := .x13) (rs1 := .x9) (imm := 0#12) (v := rf'.r9) hc3 (by decide) dec_85 (BitVec.add_zero _)
    obtain ⟨hexit, hmem, hcyc⟩ := emit_det_halt hp0 (by omega) hkp hp4 B hc4 (by change rf'.r11 = _; rw [hr11]) (by omega)
    refine ⟨hexit, ?_, by rw [hcyc]; omega⟩
    have hout : riscvDimensionOutput p 4 GAMMA_NUM GAMMA_DEN (execute image W_CLAIM s0 (some reg)).state = (fun i => B i 0) := by
      funext i; fin_cases i
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw]; rw [hmem, if_pos rfl]; change rf'.r9.toInt = _; rw [hr9]; exact BitVec.toInt_ofInt_eq_self (by decide) (by have := hb 0 0; omega) (by have := hb 0 0; omega)
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw]; rw [hmem, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]; change rf'.r15.toInt = _; rw [hr15]; exact BitVec.toInt_ofInt_eq_self (by decide) (by have := hb 1 0; omega) (by have := hb 1 0; omega)
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw]; rw [hmem, if_neg (by decide), if_neg (by decide), if_pos rfl]; change rf'.r1.toInt = _; rw [hr1]; exact BitVec.toInt_ofInt_eq_self (by decide) (by have := hb 2 0; omega) (by have := hb 2 0; omega)
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw]; rw [hmem, if_neg (by decide), if_pos rfl]; change rf'.r5.toInt = _; rw [hr5]; exact BitVec.toInt_ofInt_eq_self (by decide) (by have := hb 3 0; omega) (by have := hb 3 0; omega)
    rw [hout]; exact largeDet_short (by omega) hkp hp4 B input hlarge
  by_cases hfit : sra4 = hi_3
  · have hnf : Reaches reg image s0 78 78 110 rf_76 s0.getMem := step_BNE_not_taken (rs1 := .x19) (rs2 := .x14) (off := (20#13)) hsra (by decide) dec_77 hfit
    have hdet_toInt : lo_3.toInt = B.det := ((val128_fits64 lo_3 hi_3).mp hfit).symm.trans hval_det
    have hl1 : Reaches reg image s0 79 79 111 rf_77 s0.getMem := step_LUI (rd := .x19) (imm := 64#20) (v := (262144#64)) hnf (by decide) dec_78 rfl
    have hl2 : Reaches reg image s0 80 80 112 rf_78 s0.getMem := step_ADD (rd := .x30) (rs1 := .x13) (rs2 := .x19) (v := sum4) hl1 (by decide) dec_79 rfl
    have hl3 : Reaches reg image s0 81 81 113 rf_79 s0.getMem := step_SLLI (rd := .x19) (rs1 := .x19) (shamt := 1#6) (v := (524288#64)) hl2 (by decide) dec_80 rfl
    by_cases hcond : ¬ BitVec.ult (524288#64) sum4
    · have hbr : Reaches reg image s0 86 82 114 rf_79 s0.getMem := step_BGEU_taken (rs1 := .x19) (rs2 := .x30) (off := (20#13)) (target := 86) hl3 (by decide) dec_81 hcond (by decide)
      obtain ⟨hexit, hmem, hcyc⟩ := emit_det_halt hp0 (by omega) hkp hp4 B hbr rfl (by decide)
      refine ⟨hexit, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
      have hsmall : |B.det| ≤ 262144 := by rw [← hdet_toInt]; exact (threshold_bgeu_iff _).mp hcond
      have hout : riscvDimensionOutput p 4 GAMMA_NUM GAMMA_DEN (execute image W_CLAIM s0 (some reg)).state = (fun i => if i.val = 0 then B.det else 0) := by
        funext i; fin_cases i
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw, Fin.val_zero, if_true]; rw [hmem, if_pos rfl]; exact hdet_toInt
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw, Fin.val_one, show (1 : Nat) ≠ 0 by decide, if_false]; rw [hmem, if_neg (by decide)]; change (s0.getMem _).toInt = 0; rw [show DIMENSION_INPUT_BASE + 8 * (1 + 4 * 4) + 8 * 1 = DIMENSION_INPUT_BASE + 8 * (1 + 4 * 4) + 8 * (1 : Fin 4).val from rfl, initial_output_zero hp0 hp4 B 1]; rfl
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw, Fin.val_two, show (2 : Nat) ≠ 0 by decide, if_false]; rw [hmem, if_neg (by decide)]; change (s0.getMem _).toInt = 0; rw [show DIMENSION_INPUT_BASE + 8 * (1 + 4 * 4) + 8 * 2 = DIMENSION_INPUT_BASE + 8 * (1 + 4 * 4) + 8 * (2 : Fin 4).val from rfl, initial_output_zero hp0 hp4 B 2]; rfl
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw, show (3 : Fin 4).val ≠ 0 by decide, if_false]; rw [hmem, if_neg (by decide)]; change (s0.getMem _).toInt = 0; rw [show DIMENSION_INPUT_BASE + 8 * (1 + 4 * 4) + 8 * 3 = DIMENSION_INPUT_BASE + 8 * (1 + 4 * 4) + 8 * (3 : Fin 4).val from rfl, initial_output_zero hp0 hp4 B 3]; rfl
      rw [hout]; exact smallDet_short (by omega) (by omega) B input.1 hsmall
    · have hlt : BitVec.ult (524288#64) sum4 := by simpa using hcond
      have hbr : Reaches reg image s0 82 82 114 rf_79 s0.getMem := step_BGEU_not_taken (rs1 := .x19) (rs2 := .x30) (off := (20#13)) hl3 (by decide) dec_81 hlt
      have hlarge : 262145 ≤ |B.det| := by have hns : ¬ |B.det| ≤ 262144 := fun hle => hcond ((threshold_bgeu_iff _).mpr (by rwa [hdet_toInt])); omega
      exact finish_col4 hbr rfl rfl rfl rfl rfl (by decide) (by decide) hlarge
  · have hbr : Reaches reg image s0 82 78 110 rf_76 s0.getMem := step_BNE_taken (rs1 := .x19) (rs2 := .x14) (off := (20#13)) (target := 82) hsra (by decide) dec_77 hfit (by decide)
    have hbig : (2 : Int) ^ 63 ≤ |B.det| := by rw [← hval_det]; exact val128_not_fits64_abs_ge lo_3 hi_3 hfit
    exact finish_col4 hbr rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)

end HermiteSVP.Dim4
