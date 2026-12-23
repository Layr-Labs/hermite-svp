import Submission.Code
import Submission.Math

namespace HermiteSVP.Dim4

open Riscv RiscvZkvm.Rv64
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem run_k1 {p : Nat} (hp0 : 0 < p) (hkp : 1 ≤ p) (hp4 : p ≤ 4)
    (B : Basis 1) (input : RiscvDimensionInput p B) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 1 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧ HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p 1 GAMMA_NUM GAMMA_DEN res.state) ∧ res.cycles ≤ W_CLAIM := by
  let s0 := riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN
  let reg := dimensionRegions p 1 image S_CLAIM GAMMA_NUM GAMMA_DEN
  have iw := inputLimbs_eq_one hp0 hp4; have ow := outputLimbs_eq_one hp0 hp4
  have h11_eq : s0.getReg .x11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 1 * 1)) := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = _; simp [riscvDimensionOutputBase, inputBytes, iw]
  let r10v : Word := BitVec.ofNat 64 DIMENSION_INPUT_BASE
  let r11v : Word := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 1 * 1))
  let u1 : Word := s0.getReg .x1; let u2 : Word := s0.getReg .x2; let u3 : Word := s0.getReg .x3; let u4 : Word := s0.getReg .x4
  let u5 : Word := s0.getReg .x5; let u6 : Word := s0.getReg .x6; let u7 : Word := s0.getReg .x7; let u8 : Word := s0.getReg .x8
  let u9 : Word := s0.getReg .x9; let u13 : Word := s0.getReg .x13; let u14 : Word := s0.getReg .x14; let u15 : Word := s0.getReg .x15
  let u16 : Word := s0.getReg .x16; let u17 : Word := s0.getReg .x17; let u18 : Word := s0.getReg .x18; let u19 : Word := s0.getReg .x19
  let u20 : Word := s0.getReg .x20; let u21 : Word := s0.getReg .x21; let u22 : Word := s0.getReg .x22; let u23 : Word := s0.getReg .x23
  let u24 : Word := s0.getReg .x24; let u25 : Word := s0.getReg .x25; let u26 : Word := s0.getReg .x26; let u27 : Word := s0.getReg .x27
  let u28 : Word := s0.getReg .x28; let u29 : Word := s0.getReg .x29; let u30 : Word := s0.getReg .x30; let u31 : Word := s0.getReg .x31
  let rf_0 : RF := ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (1#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h0 : Reaches reg image s0 0 0 0 rf_0 s0.getMem := by
    refine ⟨s0, GuardedRuns.zero _ _ _, ⟨rfl, fun r => ?_, fun _ => rfl⟩⟩
    cases r <;> first | exact h11_eq | rfl
  let rf_1 : RF := ⟨(-3#64), u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (1#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h1 : Reaches reg image s0 1 1 1 rf_1 s0.getMem := step_ADDI (rd := .x1) (rs1 := .x12) (imm := (4092#12)) (v := (-3#64)) h0 (by decide) dec_0 (by change (1#64) + signExtend12 (4092#12) = (-3#64); decide)
  have h2 : Reaches reg image s0 90 2 2 rf_1 s0.getMem := step_BNE_taken (rs1 := .x1) (rs2 := .x0) (off := (356#13)) (target := 90) h1 (by decide) dec_1 (by change (-3#64) ≠ 0#64; decide) (by decide)
  let rf_2 : RF := ⟨(-2#64), u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (1#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h3 : Reaches reg image s0 91 3 3 rf_2 s0.getMem := step_ADDI (rd := .x1) (rs1 := .x12) (imm := (4093#12)) (v := (-2#64)) h2 (by decide) dec_90 (by change (1#64) + signExtend12 (4093#12) = (-2#64); decide)
  have h4 : Reaches reg image s0 123 4 4 rf_2 s0.getMem := step_BNE_taken (rs1 := .x1) (rs2 := .x0) (off := (128#13)) (target := 123) h3 (by decide) dec_91 (by change (-2#64) ≠ 0#64; decide) (by decide)
  let rf_3 : RF := ⟨(-1#64), u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (1#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h5 : Reaches reg image s0 124 5 5 rf_3 s0.getMem := step_ADDI (rd := .x1) (rs1 := .x12) (imm := (4094#12)) (v := (-1#64)) h4 (by decide) dec_123 (by change (1#64) + signExtend12 (4094#12) = (-1#64); decide)
  have h6 : Reaches reg image s0 139 6 6 rf_3 s0.getMem := step_BNE_taken (rs1 := .x1) (rs2 := .x0) (off := (60#13)) (target := 139) h5 (by decide) dec_124 (by change (-1#64) ≠ 0#64; decide) (by decide)
  let w0 : Word := BitVec.ofInt 64 (B 0 0)
  let rf_4 : RF := ⟨(-1#64), u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (1#64), w0, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h7 : Reaches reg image s0 140 7 7 rf_4 s0.getMem := step_LD (rd := .x13) (rs1 := .x10) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)) (v := w0) h6 (by decide) dec_139 rfl (permits_in hp0 hp4 8 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 0 0)
  have h8 : Reaches reg image s0 86 8 8 rf_4 s0.getMem := step_JAL_x0 (off := (2096936#21)) (target := 86) h7 (by decide) dec_140 (by decide)
  obtain ⟨hexit, hmem, hcyc⟩ := emit_det_halt hp0 (by omega) hkp hp4 B h8 rfl (by decide)
  refine ⟨hexit, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
  have hb00 := entries_bound hp0 hp4 input 0 0
  have hout : riscvDimensionOutput p 1 GAMMA_NUM GAMMA_DEN (execute image W_CLAIM s0 (some reg)).state = (fun i => B i 0) := by
    funext i; fin_cases i; simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw]
    rw [hmem, if_pos rfl]; change (BitVec.ofInt 64 (B 0 0)).toInt = _; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hout]; exact k1_short B input.1

theorem run_k2 {p : Nat} (hp0 : 0 < p) (hkp : 2 ≤ p) (hp4 : p ≤ 4)
    (B : Basis 2) (input : RiscvDimensionInput p B) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 2 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧ HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p 2 GAMMA_NUM GAMMA_DEN res.state) ∧ res.cycles ≤ W_CLAIM := by
  let s0 := riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN
  let reg := dimensionRegions p 2 image S_CLAIM GAMMA_NUM GAMMA_DEN
  have iw := inputLimbs_eq_one hp0 hp4; have ow := outputLimbs_eq_one hp0 hp4
  have h11_eq : s0.getReg .x11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 2 * 2)) := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p 2) = _; simp [riscvDimensionOutputBase, inputBytes, iw]
  let r10v : Word := BitVec.ofNat 64 DIMENSION_INPUT_BASE
  let r11v : Word := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 2 * 2))
  let u1 : Word := s0.getReg .x1; let u2 : Word := s0.getReg .x2; let u3 : Word := s0.getReg .x3; let u4 : Word := s0.getReg .x4
  let u5 : Word := s0.getReg .x5; let u6 : Word := s0.getReg .x6; let u7 : Word := s0.getReg .x7; let u8 : Word := s0.getReg .x8
  let u9 : Word := s0.getReg .x9; let u13 : Word := s0.getReg .x13; let u14 : Word := s0.getReg .x14; let u15 : Word := s0.getReg .x15
  let u16 : Word := s0.getReg .x16; let u17 : Word := s0.getReg .x17; let u18 : Word := s0.getReg .x18; let u19 : Word := s0.getReg .x19
  let u20 : Word := s0.getReg .x20; let u21 : Word := s0.getReg .x21; let u22 : Word := s0.getReg .x22; let u23 : Word := s0.getReg .x23
  let u24 : Word := s0.getReg .x24; let u25 : Word := s0.getReg .x25; let u26 : Word := s0.getReg .x26; let u27 : Word := s0.getReg .x27
  let u28 : Word := s0.getReg .x28; let u29 : Word := s0.getReg .x29; let u30 : Word := s0.getReg .x30; let u31 : Word := s0.getReg .x31
  let rf_0 : RF := ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (2#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h0 : Reaches reg image s0 0 0 0 rf_0 s0.getMem := by
    refine ⟨s0, GuardedRuns.zero _ _ _, ⟨rfl, fun r => ?_, fun _ => rfl⟩⟩
    cases r <;> first | exact h11_eq | rfl
  let rf_1 : RF := ⟨(-2#64), u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (2#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h1 : Reaches reg image s0 1 1 1 rf_1 s0.getMem := step_ADDI (rd := .x1) (rs1 := .x12) (imm := (4092#12)) (v := (-2#64)) h0 (by decide) dec_0 (by change (2#64) + signExtend12 (4092#12) = (-2#64); decide)
  have h2 : Reaches reg image s0 90 2 2 rf_1 s0.getMem := step_BNE_taken (rs1 := .x1) (rs2 := .x0) (off := (356#13)) (target := 90) h1 (by decide) dec_1 (by change (-2#64) ≠ 0#64; decide) (by decide)
  let rf_2 : RF := ⟨(-1#64), u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (2#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h3 : Reaches reg image s0 91 3 3 rf_2 s0.getMem := step_ADDI (rd := .x1) (rs1 := .x12) (imm := (4093#12)) (v := (-1#64)) h2 (by decide) dec_90 (by change (2#64) + signExtend12 (4093#12) = (-1#64); decide)
  have h4 : Reaches reg image s0 123 4 4 rf_2 s0.getMem := step_BNE_taken (rs1 := .x1) (rs2 := .x0) (off := (128#13)) (target := 123) h3 (by decide) dec_91 (by change (-1#64) ≠ 0#64; decide) (by decide)
  let rf_3 : RF := ⟨(0#64), u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (2#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h5 : Reaches reg image s0 124 5 5 rf_3 s0.getMem := step_ADDI (rd := .x1) (rs1 := .x12) (imm := (4094#12)) (v := (0#64)) h4 (by decide) dec_123 (by change (2#64) + signExtend12 (4094#12) = (0#64); decide)
  have h6 : Reaches reg image s0 125 6 6 rf_3 s0.getMem := step_BNE_not_taken (rs1 := .x1) (rs2 := .x0) (off := (60#13)) h5 (by decide) dec_124 rfl
  let w_125 : Word := BitVec.ofInt 64 (B 0 0)
  let rf_4 : RF := ⟨(0#64), u2, u3, u4, u5, w_125, u7, u8, u9, r10v, r11v, (2#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k2_1 : Reaches reg image s0 126 7 7 rf_4 s0.getMem := step_LD (rd := .x6) (rs1 := .x10) (off := (8#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)) (v := w_125) h6 (by decide) dec_125 rfl (permits_in hp0 hp4 8 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 0 0)
  let w_126 : Word := BitVec.ofInt 64 (B 0 1)
  let rf_5 : RF := ⟨(0#64), u2, u3, u4, u5, w_125, w_126, u8, u9, r10v, r11v, (2#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k2_2 : Reaches reg image s0 127 8 8 rf_5 s0.getMem := step_LD (rd := .x7) (rs1 := .x10) (off := (16#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16)) (v := w_126) k2_1 (by decide) dec_126 rfl (permits_in hp0 hp4 16 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 0 1)
  let w_127 : Word := BitVec.ofInt 64 (B 1 0)
  let rf_6 : RF := ⟨(0#64), u2, u3, u4, u5, w_125, w_126, w_127, u9, r10v, r11v, (2#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k2_3 : Reaches reg image s0 128 9 9 rf_6 s0.getMem := step_LD (rd := .x8) (rs1 := .x10) (off := (24#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24)) (v := w_127) k2_2 (by decide) dec_127 rfl (permits_in hp0 hp4 24 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 1 0)
  let w_128 : Word := BitVec.ofInt 64 (B 1 1)
  let rf_7 : RF := ⟨(0#64), u2, u3, u4, u5, w_125, w_126, w_127, w_128, r10v, r11v, (2#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k2_4 : Reaches reg image s0 129 10 10 rf_7 s0.getMem := step_LD (rd := .x9) (rs1 := .x10) (off := (32#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32)) (v := w_128) k2_3 (by decide) dec_128 rfl (permits_in hp0 hp4 32 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 1 1)
  let v_129 : Int := B 0 0 * B 1 1
  let w_129 : Word := BitVec.ofInt 64 v_129
  let rf_8 : RF := ⟨(0#64), u2, u3, u4, u5, w_125, w_126, w_127, w_128, r10v, r11v, (2#64), w_129, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k2_5 : Reaches reg image s0 130 11 12 rf_8 s0.getMem := step_MUL (rd := .x13) (rs1 := .x6) (rs2 := .x9) (v := w_129) k2_4 (by decide) dec_129 (ofInt_mul (B 0 0) (B 1 1))
  let v_130 : Int := B 1 0 * B 0 1
  let w_130 : Word := BitVec.ofInt 64 v_130
  let rf_9 : RF := ⟨(0#64), u2, u3, u4, u5, w_125, w_126, w_127, w_128, r10v, r11v, (2#64), w_129, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_130, u31⟩
  have k2_6 : Reaches reg image s0 131 12 14 rf_9 s0.getMem := step_MUL (rd := .x30) (rs1 := .x8) (rs2 := .x7) (v := w_130) k2_5 (by decide) dec_130 (ofInt_mul (B 1 0) (B 0 1))
  let v_131 : Int := v_129 - v_130
  let w_131 : Word := BitVec.ofInt 64 v_131
  let rf_10 : RF := ⟨(0#64), u2, u3, u4, u5, w_125, w_126, w_127, w_128, r10v, r11v, (2#64), w_131, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_130, u31⟩
  have k2_7 : Reaches reg image s0 132 13 15 rf_10 s0.getMem := step_SUB (rd := .x13) (rs1 := .x13) (rs2 := .x30) (v := w_131) k2_6 (by decide) dec_131 (ofInt_sub (v_129) (v_130))
  let rf_11 : RF := ⟨(0#64), u2, u3, u4, u5, w_125, w_126, w_127, w_128, r10v, r11v, (2#64), w_131, u14, u15, u16, u17, u18, (262144#64), u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_130, u31⟩
  let sum2 : Word := w_131 + 262144#64
  let rf_12 : RF := ⟨(0#64), u2, u3, u4, u5, w_125, w_126, w_127, w_128, r10v, r11v, (2#64), w_131, u14, u15, u16, u17, u18, (262144#64), u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, sum2, u31⟩
  let rf_13 : RF := ⟨(0#64), u2, u3, u4, u5, w_125, w_126, w_127, w_128, r10v, r11v, (2#64), w_131, u14, u15, u16, u17, u18, (524288#64), u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, sum2, u31⟩
  have hdet_eq : v_131 = B.det := by dsimp only [v_129, v_130, v_131]; rw [det_eq_fin2]
  have hb00 := entries_bound hp0 hp4 input 0 0; have hb01 := entries_bound hp0 hp4 input 0 1
  have hb10 := entries_bound hp0 hp4 input 1 0; have hb11 := entries_bound hp0 hp4 input 1 1
  have hdet_b : -(2 : Int) ^ 63 ≤ B.det ∧ B.det < (2 : Int) ^ 63 := by rw [det_eq_fin2]; constructor <;> nlinarith
  have hdet_toInt : w_131.toInt = B.det := by dsimp only [w_131]; rw [hdet_eq]; exact BitVec.toInt_ofInt_eq_self (by decide) hdet_b.1 hdet_b.2
  have h7 : Reaches reg image s0 133 14 16 rf_11 s0.getMem := step_LUI (rd := .x19) (imm := 64#20) (v := (262144#64)) k2_7 (by decide) dec_132 rfl
  have h8 : Reaches reg image s0 134 15 17 rf_12 s0.getMem := step_ADD (rd := .x30) (rs1 := .x13) (rs2 := .x19) (v := sum2) h7 (by decide) dec_133 rfl
  have h9 : Reaches reg image s0 135 16 18 rf_13 s0.getMem := step_SLLI (rd := .x19) (rs1 := .x19) (shamt := 1#6) (v := (524288#64)) h8 (by decide) dec_134 rfl
  by_cases hcond : ¬ BitVec.ult (524288#64) sum2
  · have h10 : Reaches reg image s0 86 17 19 rf_13 s0.getMem := step_BGEU_taken (rs1 := .x19) (rs2 := .x30) (off := (7996#13)) (target := 86) h9 (by decide) dec_135 hcond (by decide)
    obtain ⟨hexit, hmem, hcyc⟩ := emit_det_halt hp0 (by omega) hkp hp4 B h10 rfl (by decide)
    refine ⟨hexit, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
    have hsmall : |B.det| ≤ 262144 := by rw [← hdet_toInt]; exact (threshold_bgeu_iff _).mp hcond
    have hout : riscvDimensionOutput p 2 GAMMA_NUM GAMMA_DEN (execute image W_CLAIM s0 (some reg)).state = (fun i => if i.val = 0 then B.det else 0) := by
      funext i; fin_cases i
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw, Fin.val_zero, if_true]
        rw [hmem, if_pos rfl]; exact hdet_toInt
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw, Fin.val_one, show (1 : Nat) ≠ 0 by decide, if_false]
        rw [hmem, if_neg (by decide)]; change (s0.getMem _).toInt = 0
        rw [show DIMENSION_INPUT_BASE + 8 * (1 + 2 * 2) + 8 * 1 = DIMENSION_INPUT_BASE + 8 * (1 + 2 * 2) + 8 * (1 : Fin 2).val from rfl, initial_output_zero hp0 hp4 B 1]; rfl
    rw [hout]; exact smallDet_short (by omega) (by omega) B input.1 hsmall
  · have hlt : BitVec.ult (524288#64) sum2 := by simpa using hcond
    have h10 : Reaches reg image s0 136 17 19 rf_13 s0.getMem := step_BGEU_not_taken (rs1 := .x19) (rs2 := .x30) (off := (7996#13)) h9 (by decide) dec_135 hlt
    have h11 := step_SD (rs1 := .x11) (rs2 := .x8) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 2 * 2) + 8)) h10 (by decide) dec_136 rfl (permits_out hp0 hp4 8 (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    let rf_14 : RF := ⟨(0#64), u2, u3, u4, u5, w_125, w_126, w_127, w_128, r10v, r11v, (2#64), w_125, u14, u15, u16, u17, u18, (524288#64), u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, sum2, u31⟩
    have h12 : Reaches reg image s0 138 19 21 rf_14 _ := step_ADDI (rd := .x13) (rs1 := .x6) (imm := 0#12) (v := w_125) h11 (by decide) dec_137 (BitVec.add_zero _)
    have h13 : Reaches reg image s0 86 20 22 rf_14 _ := step_JAL_x0 (off := (2096944#21)) (target := 86) h12 (by decide) dec_138 (by decide)
    obtain ⟨hexit, hmem, hcyc⟩ := emit_det_halt hp0 (by omega) hkp hp4 B h13 rfl (by decide)
    refine ⟨hexit, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
    have hlarge : 262145 ≤ |B.det| := by have hns : ¬ |B.det| ≤ 262144 := fun hle => hcond ((threshold_bgeu_iff _).mpr (by rwa [hdet_toInt])); omega
    have hout : riscvDimensionOutput p 2 GAMMA_NUM GAMMA_DEN (execute image W_CLAIM s0 (some reg)).state = (fun i => B i 0) := by
      funext i; fin_cases i
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw]; rw [hmem, if_pos rfl]; change (BitVec.ofInt 64 (B 0 0)).toInt = _; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw]; rw [hmem, if_neg (by decide), if_pos rfl]; change (BitVec.ofInt 64 (B 1 0)).toInt = _; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    rw [hout]; exact largeDet_short (by omega) hkp hp4 B input hlarge

theorem run_k3 {p : Nat} (hp0 : 0 < p) (hkp : 3 ≤ p) (hp4 : p ≤ 4)
    (B : Basis 3) (input : RiscvDimensionInput p B) :
    let res := execute image W_CLAIM (riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN)
                 (some (dimensionRegions p 3 image S_CLAIM GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧ HermiteShortVector GAMMA_NUM GAMMA_DEN B (riscvDimensionOutput p 3 GAMMA_NUM GAMMA_DEN res.state) ∧ res.cycles ≤ W_CLAIM := by
  let s0 := riscvDimensionInitial p image B S_CLAIM GAMMA_NUM GAMMA_DEN
  let reg := dimensionRegions p 3 image S_CLAIM GAMMA_NUM GAMMA_DEN
  have iw := inputLimbs_eq_one hp0 hp4; have ow := outputLimbs_eq_one hp0 hp4
  have h11_eq : s0.getReg .x11 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 3 * 3)) := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p 3) = _; simp [riscvDimensionOutputBase, inputBytes, iw]
  let r10v : Word := BitVec.ofNat 64 DIMENSION_INPUT_BASE
  let r11v : Word := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 3 * 3))
  let u1 : Word := s0.getReg .x1; let u2 : Word := s0.getReg .x2; let u3 : Word := s0.getReg .x3; let u4 : Word := s0.getReg .x4
  let u5 : Word := s0.getReg .x5; let u6 : Word := s0.getReg .x6; let u7 : Word := s0.getReg .x7; let u8 : Word := s0.getReg .x8
  let u9 : Word := s0.getReg .x9; let u13 : Word := s0.getReg .x13; let u14 : Word := s0.getReg .x14; let u15 : Word := s0.getReg .x15
  let u16 : Word := s0.getReg .x16; let u17 : Word := s0.getReg .x17; let u18 : Word := s0.getReg .x18; let u19 : Word := s0.getReg .x19
  let u20 : Word := s0.getReg .x20; let u21 : Word := s0.getReg .x21; let u22 : Word := s0.getReg .x22; let u23 : Word := s0.getReg .x23
  let u24 : Word := s0.getReg .x24; let u25 : Word := s0.getReg .x25; let u26 : Word := s0.getReg .x26; let u27 : Word := s0.getReg .x27
  let u28 : Word := s0.getReg .x28; let u29 : Word := s0.getReg .x29; let u30 : Word := s0.getReg .x30; let u31 : Word := s0.getReg .x31
  let rf_0 : RF := ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h0 : Reaches reg image s0 0 0 0 rf_0 s0.getMem := by
    refine ⟨s0, GuardedRuns.zero _ _ _, ⟨rfl, fun r => ?_, fun _ => rfl⟩⟩
    cases r <;> first | exact h11_eq | rfl
  let rf_1 : RF := ⟨(-1#64), u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h1 : Reaches reg image s0 1 1 1 rf_1 s0.getMem := step_ADDI (rd := .x1) (rs1 := .x12) (imm := (4092#12)) (v := (-1#64)) h0 (by decide) dec_0 (by change (3#64) + signExtend12 (4092#12) = (-1#64); decide)
  have h2 : Reaches reg image s0 90 2 2 rf_1 s0.getMem := step_BNE_taken (rs1 := .x1) (rs2 := .x0) (off := (356#13)) (target := 90) h1 (by decide) dec_1 (by change (-1#64) ≠ 0#64; decide) (by decide)
  let rf_2 : RF := ⟨(0#64), u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have h3 : Reaches reg image s0 91 3 3 rf_2 s0.getMem := step_ADDI (rd := .x1) (rs1 := .x12) (imm := (4093#12)) (v := (0#64)) h2 (by decide) dec_90 (by change (3#64) + signExtend12 (4093#12) = (0#64); decide)
  have h4 : Reaches reg image s0 92 4 4 rf_2 s0.getMem := step_BNE_not_taken (rs1 := .x1) (rs2 := .x0) (off := (128#13)) h3 (by decide) dec_91 rfl
  let w_92 : Word := BitVec.ofInt 64 (B 0 0)
  let rf_3 : RF := ⟨w_92, u2, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k3_1 : Reaches reg image s0 93 5 5 rf_3 s0.getMem := step_LD (rd := .x1) (rs1 := .x10) (off := (8#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)) (v := w_92) h4 (by decide) dec_92 rfl (permits_in hp0 hp4 8 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 0 0)
  let w_93 : Word := BitVec.ofInt 64 (B 0 1)
  let rf_4 : RF := ⟨w_92, w_93, u3, u4, u5, u6, u7, u8, u9, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k3_2 : Reaches reg image s0 94 6 6 rf_4 s0.getMem := step_LD (rd := .x2) (rs1 := .x10) (off := (16#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 16)) (v := w_93) k3_1 (by decide) dec_93 rfl (permits_in hp0 hp4 16 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 0 1)
  let w_94 : Word := BitVec.ofInt 64 (B 0 2)
  let rf_5 : RF := ⟨w_92, w_93, w_94, u4, u5, u6, u7, u8, u9, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k3_3 : Reaches reg image s0 95 7 7 rf_5 s0.getMem := step_LD (rd := .x3) (rs1 := .x10) (off := (24#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 24)) (v := w_94) k3_2 (by decide) dec_94 rfl (permits_in hp0 hp4 24 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 0 2)
  let w_95 : Word := BitVec.ofInt 64 (B 1 0)
  let rf_6 : RF := ⟨w_92, w_93, w_94, w_95, u5, u6, u7, u8, u9, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k3_4 : Reaches reg image s0 96 8 8 rf_6 s0.getMem := step_LD (rd := .x4) (rs1 := .x10) (off := (32#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 32)) (v := w_95) k3_3 (by decide) dec_95 rfl (permits_in hp0 hp4 32 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 1 0)
  let w_96 : Word := BitVec.ofInt 64 (B 1 1)
  let rf_7 : RF := ⟨w_92, w_93, w_94, w_95, w_96, u6, u7, u8, u9, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k3_5 : Reaches reg image s0 97 9 9 rf_7 s0.getMem := step_LD (rd := .x5) (rs1 := .x10) (off := (40#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 40)) (v := w_96) k3_4 (by decide) dec_96 rfl (permits_in hp0 hp4 40 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 1 1)
  let w_97 : Word := BitVec.ofInt 64 (B 1 2)
  let rf_8 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, u7, u8, u9, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k3_6 : Reaches reg image s0 98 10 10 rf_8 s0.getMem := step_LD (rd := .x6) (rs1 := .x10) (off := (48#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 48)) (v := w_97) k3_5 (by decide) dec_97 rfl (permits_in hp0 hp4 48 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 1 2)
  let w_98 : Word := BitVec.ofInt 64 (B 2 0)
  let rf_9 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, u8, u9, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k3_7 : Reaches reg image s0 99 11 11 rf_9 s0.getMem := step_LD (rd := .x7) (rs1 := .x10) (off := (56#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 56)) (v := w_98) k3_6 (by decide) dec_98 rfl (permits_in hp0 hp4 56 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 2 0)
  let w_99 : Word := BitVec.ofInt 64 (B 2 1)
  let rf_10 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, u9, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k3_8 : Reaches reg image s0 100 12 12 rf_10 s0.getMem := step_LD (rd := .x8) (rs1 := .x10) (off := (64#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 64)) (v := w_99) k3_7 (by decide) dec_99 rfl (permits_in hp0 hp4 64 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 2 1)
  let w_100 : Word := BitVec.ofInt 64 (B 2 2)
  let rf_11 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k3_9 : Reaches reg image s0 101 13 13 rf_11 s0.getMem := step_LD (rd := .x9) (rs1 := .x10) (off := (72#12)) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 72)) (v := w_100) k3_8 (by decide) dec_100 rfl (permits_in hp0 hp4 72 (by omega) (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)) (by simpa [DIMENSION_INPUT_BASE] using initial_entry hp0 hkp hp4 B 2 2)
  let v_101 : Int := B 1 1 * B 2 2
  let w_101 : Word := BitVec.ofInt 64 v_101
  let rf_12 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_101, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  have k3_10 : Reaches reg image s0 102 14 15 rf_12 s0.getMem := step_MUL (rd := .x13) (rs1 := .x5) (rs2 := .x9) (v := w_101) k3_9 (by decide) dec_101 (ofInt_mul (B 1 1) (B 2 2))
  let v_102 : Int := B 1 2 * B 2 1
  let w_102 : Word := BitVec.ofInt 64 v_102
  let rf_13 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_101, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_102, u31⟩
  have k3_11 : Reaches reg image s0 103 15 17 rf_13 s0.getMem := step_MUL (rd := .x30) (rs1 := .x6) (rs2 := .x8) (v := w_102) k3_10 (by decide) dec_102 (ofInt_mul (B 1 2) (B 2 1))
  let v_103 : Int := v_101 - v_102
  let w_103 : Word := BitVec.ofInt 64 v_103
  let rf_14 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_103, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_102, u31⟩
  have k3_12 : Reaches reg image s0 104 16 18 rf_14 s0.getMem := step_SUB (rd := .x13) (rs1 := .x13) (rs2 := .x30) (v := w_103) k3_11 (by decide) dec_103 (ofInt_sub (v_101) (v_102))
  let v_104 : Int := B 0 0 * v_103
  let w_104 : Word := BitVec.ofInt 64 v_104
  let rf_15 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_104, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_102, u31⟩
  have k3_13 : Reaches reg image s0 105 17 20 rf_15 s0.getMem := step_MUL (rd := .x13) (rs1 := .x1) (rs2 := .x13) (v := w_104) k3_12 (by decide) dec_104 (ofInt_mul (B 0 0) (v_103))
  let v_105 : Int := B 1 0 * B 2 2
  let w_105 : Word := BitVec.ofInt 64 v_105
  let rf_16 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_104, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_105, u31⟩
  have k3_14 : Reaches reg image s0 106 18 22 rf_16 s0.getMem := step_MUL (rd := .x30) (rs1 := .x4) (rs2 := .x9) (v := w_105) k3_13 (by decide) dec_105 (ofInt_mul (B 1 0) (B 2 2))
  let v_106 : Int := B 1 2 * B 2 0
  let w_106 : Word := BitVec.ofInt 64 v_106
  let rf_17 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_104, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_105, w_106⟩
  have k3_15 : Reaches reg image s0 107 19 24 rf_17 s0.getMem := step_MUL (rd := .x31) (rs1 := .x6) (rs2 := .x7) (v := w_106) k3_14 (by decide) dec_106 (ofInt_mul (B 1 2) (B 2 0))
  let v_107 : Int := v_105 - v_106
  let w_107 : Word := BitVec.ofInt 64 v_107
  let rf_18 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_104, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_107, w_106⟩
  have k3_16 : Reaches reg image s0 108 20 25 rf_18 s0.getMem := step_SUB (rd := .x30) (rs1 := .x30) (rs2 := .x31) (v := w_107) k3_15 (by decide) dec_107 (ofInt_sub (v_105) (v_106))
  let v_108 : Int := B 0 1 * v_107
  let w_108 : Word := BitVec.ofInt 64 v_108
  let rf_19 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_104, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_108, w_106⟩
  have k3_17 : Reaches reg image s0 109 21 27 rf_19 s0.getMem := step_MUL (rd := .x30) (rs1 := .x2) (rs2 := .x30) (v := w_108) k3_16 (by decide) dec_108 (ofInt_mul (B 0 1) (v_107))
  let v_109 : Int := v_104 - v_108
  let w_109 : Word := BitVec.ofInt 64 v_109
  let rf_20 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_109, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_108, w_106⟩
  have k3_18 : Reaches reg image s0 110 22 28 rf_20 s0.getMem := step_SUB (rd := .x13) (rs1 := .x13) (rs2 := .x30) (v := w_109) k3_17 (by decide) dec_109 (ofInt_sub (v_104) (v_108))
  let v_110 : Int := B 1 0 * B 2 1
  let w_110 : Word := BitVec.ofInt 64 v_110
  let rf_21 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_109, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_110, w_106⟩
  have k3_19 : Reaches reg image s0 111 23 30 rf_21 s0.getMem := step_MUL (rd := .x30) (rs1 := .x4) (rs2 := .x8) (v := w_110) k3_18 (by decide) dec_110 (ofInt_mul (B 1 0) (B 2 1))
  let v_111 : Int := B 1 1 * B 2 0
  let w_111 : Word := BitVec.ofInt 64 v_111
  let rf_22 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_109, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_110, w_111⟩
  have k3_20 : Reaches reg image s0 112 24 32 rf_22 s0.getMem := step_MUL (rd := .x31) (rs1 := .x5) (rs2 := .x7) (v := w_111) k3_19 (by decide) dec_111 (ofInt_mul (B 1 1) (B 2 0))
  let v_112 : Int := v_110 - v_111
  let w_112 : Word := BitVec.ofInt 64 v_112
  let rf_23 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_109, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_112, w_111⟩
  have k3_21 : Reaches reg image s0 113 25 33 rf_23 s0.getMem := step_SUB (rd := .x30) (rs1 := .x30) (rs2 := .x31) (v := w_112) k3_20 (by decide) dec_112 (ofInt_sub (v_110) (v_111))
  let v_113 : Int := B 0 2 * v_112
  let w_113 : Word := BitVec.ofInt 64 v_113
  let rf_24 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_109, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_113, w_111⟩
  have k3_22 : Reaches reg image s0 114 26 35 rf_24 s0.getMem := step_MUL (rd := .x30) (rs1 := .x3) (rs2 := .x30) (v := w_113) k3_21 (by decide) dec_113 (ofInt_mul (B 0 2) (v_112))
  let v_114 : Int := v_109 + v_113
  let w_114 : Word := BitVec.ofInt 64 v_114
  let rf_25 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_114, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_113, w_111⟩
  have k3_23 : Reaches reg image s0 115 27 36 rf_25 s0.getMem := step_ADD (rd := .x13) (rs1 := .x13) (rs2 := .x30) (v := w_114) k3_22 (by decide) dec_114 (ofInt_add (v_109) (v_113))
  let rf_26 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_114, u14, u15, u16, u17, u18, (262144#64), u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, w_113, w_111⟩
  let sum3 : Word := w_114 + 262144#64
  let rf_27 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_114, u14, u15, u16, u17, u18, (262144#64), u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, sum3, w_111⟩
  let rf_28 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_114, u14, u15, u16, u17, u18, (524288#64), u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, sum3, w_111⟩
  have hdet_eq : v_114 = B.det := by dsimp only [v_101, v_102, v_103, v_104, v_105, v_106, v_107, v_108, v_109, v_110, v_111, v_112, v_113, v_114]; rw [det_eq_fin3]
  have hdet_b : -(2 : Int) ^ 63 ≤ B.det ∧ B.det < (2 : Int) ^ 63 := by
    have hb (i j : Fin 3) := entries_bound hp0 hp4 input i j
    have h00 := hb 0 0; have h01 := hb 0 1; have h02 := hb 0 2
    have h10 := hb 1 0; have h11 := hb 1 1; have h12 := hb 1 2
    have h20 := hb 2 0; have h21 := hb 2 1; have h22 := hb 2 2
    have m0 : |B 1 1 * B 2 2 - B 1 2 * B 2 1| ≤ 2 * 131071 ^ 2 := by rw [abs_le]; constructor <;> nlinarith
    have m1 : |B 1 0 * B 2 2 - B 1 2 * B 2 0| ≤ 2 * 131071 ^ 2 := by rw [abs_le]; constructor <;> nlinarith
    have m2 : |B 1 0 * B 2 1 - B 1 1 * B 2 0| ≤ 2 * 131071 ^ 2 := by rw [abs_le]; constructor <;> nlinarith
    have t0 : |B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1)| ≤ 131071 * (2 * 131071 ^ 2) := by rw [abs_mul]; exact mul_le_mul (abs_le.mpr h00) m0 (abs_nonneg _) (by norm_num)
    have t1 : |B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0)| ≤ 131071 * (2 * 131071 ^ 2) := by rw [abs_mul]; exact mul_le_mul (abs_le.mpr h01) m1 (abs_nonneg _) (by norm_num)
    have t2 : |B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0)| ≤ 131071 * (2 * 131071 ^ 2) := by rw [abs_mul]; exact mul_le_mul (abs_le.mpr h02) m2 (abs_nonneg _) (by norm_num)
    rw [det_eq_fin3]; rw [abs_le] at t0 t1 t2; constructor <;> linarith
  have hdet_toInt : w_114.toInt = B.det := by dsimp only [w_114]; rw [hdet_eq]; exact BitVec.toInt_ofInt_eq_self (by decide) hdet_b.1 hdet_b.2
  have h5 : Reaches reg image s0 116 28 37 rf_26 s0.getMem := step_LUI (rd := .x19) (imm := 64#20) (v := (262144#64)) k3_23 (by decide) dec_115 rfl
  have h6 : Reaches reg image s0 117 29 38 rf_27 s0.getMem := step_ADD (rd := .x30) (rs1 := .x13) (rs2 := .x19) (v := sum3) h5 (by decide) dec_116 rfl
  have h7 : Reaches reg image s0 118 30 39 rf_28 s0.getMem := step_SLLI (rd := .x19) (rs1 := .x19) (shamt := 1#6) (v := (524288#64)) h6 (by decide) dec_117 rfl
  by_cases hcond : ¬ BitVec.ult (524288#64) sum3
  · have h8 : Reaches reg image s0 86 31 40 rf_28 s0.getMem := step_BGEU_taken (rs1 := .x19) (rs2 := .x30) (off := (8064#13)) (target := 86) h7 (by decide) dec_118 hcond (by decide)
    obtain ⟨hexit, hmem, hcyc⟩ := emit_det_halt hp0 (by omega) hkp hp4 B h8 rfl (by decide)
    refine ⟨hexit, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
    have hsmall : |B.det| ≤ 262144 := by rw [← hdet_toInt]; exact (threshold_bgeu_iff _).mp hcond
    have hout : riscvDimensionOutput p 3 GAMMA_NUM GAMMA_DEN (execute image W_CLAIM s0 (some reg)).state = (fun i => if i.val = 0 then B.det else 0) := by
      funext i; fin_cases i
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw, Fin.val_zero, if_true]; rw [hmem, if_pos rfl]; exact hdet_toInt
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw, Fin.val_one, show (1 : Nat) ≠ 0 by decide, if_false]; rw [hmem, if_neg (by decide)]; change (s0.getMem _).toInt = 0; rw [show DIMENSION_INPUT_BASE + 8 * (1 + 3 * 3) + 8 * 1 = DIMENSION_INPUT_BASE + 8 * (1 + 3 * 3) + 8 * (1 : Fin 3).val from rfl, initial_output_zero hp0 hp4 B 1]; rfl
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw, Fin.val_two, show (2 : Nat) ≠ 0 by decide, if_false]; rw [hmem, if_neg (by decide)]; change (s0.getMem _).toInt = 0; rw [show DIMENSION_INPUT_BASE + 8 * (1 + 3 * 3) + 8 * 2 = DIMENSION_INPUT_BASE + 8 * (1 + 3 * 3) + 8 * (2 : Fin 3).val from rfl, initial_output_zero hp0 hp4 B 2]; rfl
    rw [hout]; exact smallDet_short (by omega) (by omega) B input.1 hsmall
  · have hlt : BitVec.ult (524288#64) sum3 := by simpa using hcond
    have h8 : Reaches reg image s0 119 31 40 rf_28 s0.getMem := step_BGEU_not_taken (rs1 := .x19) (rs2 := .x30) (off := (8064#13)) h7 (by decide) dec_118 hlt
    have h9 := step_SD (rs1 := .x11) (rs2 := .x4) (off := 8#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 3 * 3) + 8)) h8 (by decide) dec_119 rfl (permits_out hp0 hp4 8 (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    have h10 := step_SD (rs1 := .x11) (rs2 := .x7) (off := 16#12) (addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 3 * 3) + 16)) h9 (by decide) dec_120 rfl (permits_out hp0 hp4 16 (by omega)) (accessValid_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega))
    let rf_29 : RF := ⟨w_92, w_93, w_94, w_95, w_96, w_97, w_98, w_99, w_100, r10v, r11v, (3#64), w_92, u14, u15, u16, u17, u18, (524288#64), u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, sum3, w_111⟩
    have h11 : Reaches reg image s0 122 34 43 rf_29 _ := step_ADDI (rd := .x13) (rs1 := .x1) (imm := 0#12) (v := w_92) h10 (by decide) dec_121 (BitVec.add_zero _)
    have h12 : Reaches reg image s0 86 35 44 rf_29 _ := step_JAL_x0 (off := (2097008#21)) (target := 86) h11 (by decide) dec_122 (by decide)
    obtain ⟨hexit, hmem, hcyc⟩ := emit_det_halt hp0 (by omega) hkp hp4 B h12 rfl (by decide)
    refine ⟨hexit, ?_, by rw [hcyc]; unfold W_CLAIM; omega⟩
    have hlarge : 262145 ≤ |B.det| := by have hns : ¬ |B.det| ≤ 262144 := fun hle => hcond ((threshold_bgeu_iff _).mpr (by rwa [hdet_toInt])); omega
    have hb0 := entries_bound hp0 hp4 input 0 0; have hb1 := entries_bound hp0 hp4 input 1 0; have hb2 := entries_bound hp0 hp4 input 2 0
    have hout : riscvDimensionOutput p 3 GAMMA_NUM GAMMA_DEN (execute image W_CLAIM s0 (some reg)).state = (fun i => B i 0) := by
      funext i; fin_cases i
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw]; rw [hmem, if_pos rfl]; change (BitVec.ofInt 64 (B 0 0)).toInt = _; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw]; rw [hmem, if_neg (by decide), if_neg (by decide), if_pos rfl]; change (BitVec.ofInt 64 (B 1 0)).toInt = _; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, riscvDimensionOutputBase, inputBytes, iw]; rw [hmem, if_neg (by decide), if_pos rfl]; change (BitVec.ofInt 64 (B 2 0)).toInt = _; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    rw [hout]; exact largeDet_short (by omega) hkp hp4 B input hlarge

end HermiteSVP.Dim4
