import Submission.Fast219StepBase

namespace HermiteSVP.Fast219

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

/-- `ge13` block (jump to `div`, jump to `ge15`, or `q = 7`), entered at `pcOf c.idxGe13` with 9 cycles spent from `g3`. -/
private theorem step_ge13 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 9 9)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxGe13)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (2 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 (3 * u.norm))
    (hx31 : s.getReg .x31 = BitVec.ofInt 64 (7 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 12 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 13 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    G3Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g13 := c.idxGe13
  have hg13 : g13 < 650 := by cases roleA <;> cases isPos <;> decide
  have hdv : c.idxDiv < 700 := by cases roleA <;> cases isPos <;> decide
  have hg15 : c.idxGe15 < 700 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 700 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_ge13 roleA isPos
  obtain ⟨s1, r1, pc1, reg1⟩ := run_bge regs (instr_of_mem hc g13 (.BGE c.doutReg .x31 (off13 g13 c.idxDiv)) (by simp [ge13Part, c, g13])) hpc (by omega) hdv
  have h63 : (20 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hslt_div : (s.getReg c.doutReg).slt (s.getReg .x31) = true ↔ d2 < 19 * u.norm := by
    rw [hdout, hx31, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r01 : GuardedRunsLE regs image s0 s1 10 10 := (rpre.thenDo r1).weaken (by omega) (by omega)
  by_cases hge19 : 19 * u.norm ≤ d2
  · have hnot : ¬ (s.getReg c.doutReg).slt (s.getReg .x31) = true := by rw [hslt_div]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc1
    exact step_div r01 pc1 (by rw [reg1]; exact ha1) (by rw [reg1]; exact hu) (by rw [reg1]; exact hv)
      (by rw [reg1]; exact hnu) (by rw [reg1]; exact hnv) (by rw [reg1]; exact hd2)
      hnu1 hnu_lt hnv_lt hge19 hd2_lt
  · have hlt19 : d2 < 19 * u.norm := by omega
    have hslt : (s.getReg c.doutReg).slt (s.getReg .x31) = true := hslt_div.mpr hlt19
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc1
    obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (instr_of_mem hc (g13 + 1) (.BGE c.doutReg .x30 (off13 (g13 + 1) c.idxGe15)) (by simp [ge13Part, c, g13])) pc1 (by omega) hg15
    have hslt_g15 : (s1.getReg c.doutReg).slt (s1.getReg .x30) = true ↔ d2 < 15 * u.norm := by
      rw [reg1, reg1, hdout, hx30, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
    have r02 : GuardedRunsLE regs image s0 s2 11 11 := (r01.thenDo r2).weaken (by omega) (by omega)
    by_cases hge15 : 15 * u.norm ≤ d2
    · have hnot : ¬ (s1.getReg c.doutReg).slt (s1.getReg .x30) = true := by rw [hslt_g15]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
      exact step_ge15 r02 pc2 (by rw [reg2, reg1]; exact ha1) (by rw [reg2, reg1]; exact hu)
        (by rw [reg2, reg1]; exact hv) (by rw [reg2, reg1]; exact hnu) (by rw [reg2, reg1]; exact hnv)
        (by rw [reg2, reg1]; exact hd2) (by rw [reg2, reg1]; exact hx28) (by rw [reg2, reg1]; exact hx29)
        (by rw [reg2, reg1]; exact hx31) (by rw [reg2, reg1]; exact hdout) hnu1 hnu_lt hnv_lt hge15 hlt19
    · have hlt15 : d2 < 15 * u.norm := by omega
      have hslt2 : (s1.getReg c.doutReg).slt (s1.getReg .x30) = true := hslt_g15.mpr hlt15
      simp only [hslt2, not_true_eq_false, ↓reduceIte] at pc2
      obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_add regs (instr_of_mem hc (g13 + 2) (.ADD .x28 c.doutReg .x28) (by simp [ge13Part, c, g13])) pc2 (by omega) (by decide)
      obtain ⟨s4, r4, pc4, hx28_4, reg4⟩ := run_add regs (instr_of_mem hc (g13 + 3) (.ADD .x28 .x28 c.nuReg) (by simp [ge13Part, c, g13])) pc3 (by omega) (by decide)
      obtain ⟨s5, r5, pc5, hdout_5, reg5⟩ := run_sub regs (instr_of_mem hc (g13 + 4) (.SUB c.doutReg .x29 c.doutReg) (by simp [ge13Part, c, g13])) pc4 (by omega) hdnz
      obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_slli regs (instr_of_mem hc (g13 + 5) (.SLLI .x29 .x28 3) (by simp [ge13Part, c, g13])) pc5 (by omega) (by decide)
      obtain ⟨s7, r7, pc7, hx29_7, reg7⟩ := run_sub regs (instr_of_mem hc (g13 + 6) (.SUB .x29 .x29 .x28) (by simp [ge13Part, c, g13])) pc6 (by omega) (by decide)
      obtain ⟨s8, r8, pc8, hnv_8, reg8⟩ := run_sub regs (instr_of_mem hc (g13 + 7) (.SUB c.nvReg c.nvReg .x29) (by simp [ge13Part, c, g13])) pc7 (by omega) hnvnz
      obtain ⟨s9, r9, pc9, reg9⟩ := run_bgeu regs (instr_of_mem hc (g13 + 8) (.BGEU c.nvReg c.nuReg (off13 (g13 + 8) c.idxExitU)) (by simp [ge13Part, c, g13])) pc8 (by omega) hexu
      have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
      have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      set v' := v.subMul (c.sgn * 7) u
      have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
      have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 14 * u.norm := by
        dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
      have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
        constructor <;> linarith
      have hnv'_eq : v'.norm = v.norm - 7 * (d2 - 7 * u.norm) := by
        dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
      have hnv'_le : v'.norm ≤ v.norm := by linarith
      have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 (d2 - 8 * u.norm) := by
        rw [hx28_3, reg2, reg1, reg2, reg1, hdout, hx28, ofInt_add]; congr 1; ring
      have hv28_4 : s4.getReg .x28 = BitVec.ofInt 64 (d2 - 7 * u.norm) := by
        rw [hx28_4, hv28_3, reg3 _ hd_nu.1, reg2, reg1, hnu, ofInt_add]; congr 1; ring
      have hvdout_5 : s5.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
        rw [hdout_5, reg4 _ (by decide), reg3 _ (by decide), reg2, reg1, hx29,
          reg4 _ hd_dout.1, reg3 _ hd_dout.1, reg2, reg1, hdout, ofInt_sub, hd2'_eq]; congr 1; ring
      have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (8 * (d2 - 7 * u.norm)) := by
        rw [hx29_6, reg5 _ hd_dout.1.symm, hv28_4, ofInt_slli]; congr 1; norm_num; ring
      have hv29_7 : s7.getReg .x29 = BitVec.ofInt 64 (7 * (d2 - 7 * u.norm)) := by
        rw [hx29_7, hv29_6, reg6 _ (by decide), reg5 _ hd_dout.1.symm, hv28_4, ofInt_sub]; congr 1; ring
      have hvnv_8 : s8.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [hnv_8, reg7 _ hd_nv.2.1, reg6 _ hd_nv.2.1, reg5 _ hd_nv.2.2, reg4 _ hd_nv.1, reg3 _ hd_nv.1,
          reg2, reg1, hnv, hv29_7, ofInt_sub, hnv'_eq]
      have hs8_nu : s8.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg8 _ hd_nu.2.2.2, reg7 _ hd_nu.2.1, reg6 _ hd_nu.2.1, reg5 _ hd_nu.2.2.1, reg4 _ hd_nu.1, reg3 _ hd_nu.1, reg2, reg1, hnu]
      have hs8_a1 : s8.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg8 _ hd_a1.2.2.2, reg7 _ hd_a1.2.1, reg6 _ hd_a1.2.1, reg5 _ hd_a1.2.2.1, reg4 _ hd_a1.1, reg3 _ hd_a1.1, reg2, reg1, ha1]
      have hs8_u : s8.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg8 _ hd_u.2.2.2, reg7 _ hd_u.2.1, reg6 _ hd_u.2.1, reg5 _ hd_u.2.2.1, reg4 _ hd_u.1, reg3 _ hd_u.1, reg2, reg1, hu]
      have hs8_v : s8.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg8 _ hd_v.2.2.2, reg7 _ hd_v.2.1, reg6 _ hd_v.2.1, reg5 _ hd_v.2.2.1, reg4 _ hd_v.1, reg3 _ hd_v.1, reg2, reg1, hv]
      have hs8_dout : s8.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
        rw [reg8 _ hd_dout.2.2, reg7 _ hd_dout.2.1, reg6 _ hd_dout.2.1, hvdout_5]
      have r09 : GuardedRunsLE regs image s0 s9 18 18 :=
        (r02.thenDo ((((((r3.thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9)).weaken (by omega) (by omega)
      have h64 : (2^35 : Int) < 2^64 := by norm_num
      have hult_iff : (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
        rw [hvnv_8, hs8_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
      by_cases hdone : u.norm ≤ v'.norm
      · left
        have hnot : ¬ (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true := by rw [hult_iff]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc9
        refine ⟨7, 18, s9, r09, ?_, hdone, hd2'_abs,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩)))))⟩
        refine ⟨?_, by rw [reg9]; exact hs8_a1, ?_⟩
        · rw [pc9]; congr 1; cases roleA <;> cases isPos <;> rfl
        · rw [reg9]; cases roleA <;> cases isPos <;> exact hs8_u
      · right
        have hlt : v'.norm < u.norm := by omega
        have hult : (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true := hult_iff.mpr hlt
        simp only [hult, not_true_eq_false, ↓reduceIte] at pc9
        obtain ⟨s10, r10, pc10, hx29_10, reg10⟩ := run_slli regs (instr_of_mem hc (g13 + 9) (.SLLI .x29 c.uReg 3) (by simp [ge13Part, c, g13])) pc9 (by omega) (by decide)
        obtain ⟨s11, r11, pc11, hx29_11, reg11⟩ := run_sub regs (instr_of_mem hc (g13 + 10) (.SUB .x29 .x29 c.uReg) (by simp [ge13Part, c, g13])) pc10 (by omega) (by decide)
        obtain ⟨s12, r12, pc12, hv_12, reg12⟩ := run_vop regs (instr_of_mem hc (g13 + 11) (c.vop c.vReg c.vReg .x29) (by simp [ge13Part, c, g13])) pc11 (by omega) hvnz
        have hs12_a1 : s12.getReg .x11 = BitVec.ofNat 64 outBase := by
          rw [reg12 _ (by cases roleA <;> cases isPos <;> decide), reg11 _ hd_a1.2.1, reg10 _ hd_a1.2.1, reg9, hs8_a1]
        have hs12_u : s12.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
          rw [reg12 _ (by cases roleA <;> cases isPos <;> decide), reg11 _ hd_u.2.1, reg10 _ hd_u.2.1, reg9, hs8_u]
        have hs12_nu : s12.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
          rw [reg12 _ (by cases roleA <;> cases isPos <;> decide), reg11 _ hd_nu.2.1, reg10 _ hd_nu.2.1, reg9, hs8_nu]
        have hs12_nv : s12.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
          rw [reg12 _ (by cases roleA <;> cases isPos <;> decide), reg11 _ hd_nv.2.1, reg10 _ hd_nv.2.1, reg9, hvnv_8]
        have hs12_dout : s12.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
          rw [reg12 _ (by cases roleA <;> cases isPos <;> decide), reg11 _ hd_dout.2.1, reg10 _ hd_dout.2.1, reg9, hs8_dout]
        have hs12_v : s12.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
          have hv11 : s11.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
            rw [reg11 _ hd_v.2.1, reg10 _ hd_v.2.1, reg9, hs8_v]
          have hx29_v : s11.getReg .x29 = BitVec.ofInt 64 (7 * pack u) := by
            rw [hx29_11, hx29_10, reg10 _ hd_u.2.1, reg9, hs8_u, ofInt_slli, ofInt_sub]; congr 1; norm_num; ring
          rw [hv_12, hv11, hx29_v]; exact vop_pack c u v 7
        have r012 : GuardedRunsLE regs image s0 s12 21 21 :=
          (((r09.thenDo r10).thenDo r11).thenDo r12).weaken (by omega) (by omega)
        have h62 : (2^35 : Int) < 2^62 := by norm_num
        obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 7) (by omega)
          (instr_of_mem hc (g13 + 12) (.BLT .x0 c.doutReg (off13 (g13 + 12) c.idxAlt)) (by simp [ge13Part, c, g13]))
          (instr_of_mem hc (g13 + 13) (.SUB c.doutReg .x0 c.doutReg) (by simp [ge13Part, c, g13]))
          (instr_of_mem hc (g13 + 14) (.JAL .x0 (off21 (g13 + 14) c.idxSame)) (by simp [ge13Part, c, g13]))
          pc12 hs12_a1 hs12_u hs12_v hs12_nu hs12_nv hs12_dout (by linarith)
        by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
        · obtain ⟨s13, r13, hinv⟩ := halt hneg
          refine ⟨7, !isPos, 22, s13, (r012.thenDo r13).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
            by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))⟩
        · obtain ⟨s13, r13, hinv⟩ := hsame hneg
          refine ⟨7, isPos, 24, s13, (r012.thenDo r13).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
            by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))⟩

/-- `ge11` block (jump to `ge13` or `q = 6`), entered at `pcOf c.idxGe11` with 6 cycles spent from `g3`. -/
private theorem step_ge11 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 6 6)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxGe11)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (2 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 (3 * u.norm))
    (hx31 : s.getReg .x31 = BitVec.ofInt 64 (7 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 4 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 11 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    G3Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g11 := c.idxGe11
  have hg11 : g11 < 650 := by cases roleA <;> cases isPos <;> decide
  have hg13 : c.idxGe13 < 700 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 700 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_ge11 roleA isPos
  obtain ⟨s1, r1, pc1, hx18_1, reg1⟩ := run_slli regs (instr_of_mem hc g11 (.SLLI .x18 .x28 1) (by simp [ge11Part, c, g11])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (instr_of_mem hc (g11 + 1) (.SUB c.doutReg c.doutReg .x18) (by simp [ge11Part, c, g11])) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, reg3⟩ := run_bge regs (instr_of_mem hc (g11 + 2) (.BGE c.doutReg c.nuReg (off13 (g11 + 2) c.idxGe13)) (by simp [ge11Part, c, g11])) pc2 (by omega) hg13
  have hd_u : c.uReg ≠ .x18 ∧ c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x18 ∧ c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x18 ∧ c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x18 ∧ c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x18 ∧ c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x29 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x18 ∧ c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x18 ∧ Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hv18_1 : s1.getReg .x18 = BitVec.ofInt 64 (8 * u.norm) := by
    rw [hx18_1, hx28, ofInt_slli]; congr 1; norm_num; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 (d2 - 12 * u.norm) := by
    rw [hdout_2, reg1 _ hd_dout.1, hdout, hv18_1, ofInt_sub]; congr 1; ring
  have hs2_nu : s2.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg2 _ hd_nu.2.2.2.1, reg1 _ hd_nu.1, hnu]
  have h63 : (20 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hslt_g13 : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true ↔ d2 < 13 * u.norm := by
    rw [hvdout_2, hs2_nu, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r03 : GuardedRunsLE regs image s0 s3 9 9 :=
    (rpre.thenDo ((r1.thenDo r2).thenDo r3)).weaken (by omega) (by omega)
  by_cases hge13 : 13 * u.norm ≤ d2
  · have hnot : ¬ (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := by rw [hslt_g13]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc3
    exact step_ge13 r03 pc3
      (by rw [reg3, reg2 _ hd_a1.2.2.2.1, reg1 _ hd_a1.1]; exact ha1)
      (by rw [reg3, reg2 _ hd_u.2.2.2.1, reg1 _ hd_u.1]; exact hu)
      (by rw [reg3, reg2 _ hd_v.2.2.2.1, reg1 _ hd_v.1]; exact hv)
      (by rw [reg3]; exact hs2_nu)
      (by rw [reg3, reg2 _ hd_nv.2.2.2, reg1 _ hd_nv.1]; exact hnv)
      (by rw [reg3, reg2 _ hd_din.2.2.2.1, reg1 _ hd_din.1]; exact hd2)
      (by rw [reg3, reg2 _ hd_dout.2.1.symm, reg1 _ (by decide)]; exact hx28)
      (by rw [reg3, reg2 _ hd_dout.2.2.1.symm, reg1 _ (by decide)]; exact hx29)
      (by rw [reg3, reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1 _ (by decide)]; exact hx30)
      (by rw [reg3, reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1 _ (by decide)]; exact hx31)
      (by rw [reg3]; exact hvdout_2) hnu1 hnu_lt hnv_lt hge13 hd2_lt
  · have hlt13 : d2 < 13 * u.norm := by omega
    have hslt : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := hslt_g13.mpr hlt13
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc3
    obtain ⟨s4, r4, pc4, hx28_4, reg4⟩ := run_add regs (instr_of_mem hc (g11 + 3) (.ADD .x28 c.dinReg c.doutReg) (by simp [ge11Part, c, g11])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_slli regs (instr_of_mem hc (g11 + 4) (.SLLI .x29 .x28 1) (by simp [ge11Part, c, g11])) pc4 (by omega) (by decide)
    obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (instr_of_mem hc (g11 + 5) (.ADD .x29 .x29 .x28) (by simp [ge11Part, c, g11])) pc5 (by omega) (by decide)
    obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (instr_of_mem hc (g11 + 6) (.SUB c.nvReg c.nvReg .x29) (by simp [ge11Part, c, g11])) pc6 (by omega) hnvnz
    obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (instr_of_mem hc (g11 + 7) (.BGEU c.nvReg c.nuReg (off13 (g11 + 7) c.idxExitU)) (by simp [ge11Part, c, g11])) pc7 (by omega) hexu
    set v' := v.subMul (c.sgn * 6) u
    have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
    have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 12 * u.norm := by
      dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
      have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
      rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
      constructor <;> linarith
    have hnv'_eq : v'.norm = v.norm - 6 * (d2 - 6 * u.norm) := by
      dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hnv'_le : v'.norm ≤ v.norm := by linarith
    have hv28_4 : s4.getReg .x28 = BitVec.ofInt 64 (2 * (d2 - 6 * u.norm)) := by
      rw [hx28_4, reg3, reg3, reg2 _ hd_din.2.2.2.1, reg1 _ hd_din.1, hd2, hvdout_2, ofInt_add]; congr 1; ring
    have hv29_5 : s5.getReg .x29 = BitVec.ofInt 64 (4 * (d2 - 6 * u.norm)) := by
      rw [hx29_5, hv28_4, ofInt_slli]; congr 1; norm_num; ring
    have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (6 * (d2 - 6 * u.norm)) := by
      rw [hx29_6, hv29_5, reg5 _ (by decide), hv28_4, ofInt_add]; congr 1; ring
    have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_7, reg6 _ hd_nv.2.2.1, reg5 _ hd_nv.2.2.1, reg4 _ hd_nv.2.1, reg3, reg2 _ hd_nv.2.2.2, reg1 _ hd_nv.1,
        hnv, hv29_6, ofInt_sub, hnv'_eq]
    have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg7 _ hd_nu.2.2.2.2, reg6 _ hd_nu.2.2.1, reg5 _ hd_nu.2.2.1, reg4 _ hd_nu.2.1, reg3, hs2_nu]
    have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg7 _ hd_a1.2.2.2.2, reg6 _ hd_a1.2.2.1, reg5 _ hd_a1.2.2.1, reg4 _ hd_a1.2.1, reg3, reg2 _ hd_a1.2.2.2.1, reg1 _ hd_a1.1, ha1]
    have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg7 _ hd_u.2.2.2.2, reg6 _ hd_u.2.2.1, reg5 _ hd_u.2.2.1, reg4 _ hd_u.2.1, reg3, reg2 _ hd_u.2.2.2.1, reg1 _ hd_u.1, hu]
    have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg7 _ hd_v.2.2.2.2, reg6 _ hd_v.2.2.1, reg5 _ hd_v.2.2.1, reg4 _ hd_v.2.1, reg3, reg2 _ hd_v.2.2.2.1, reg1 _ hd_v.1, hv]
    have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
      rw [reg7 _ hd_dout.2.2.2, reg6 _ hd_dout.2.2.1, reg5 _ hd_dout.2.2.1, reg4 _ hd_dout.2.1, reg3, hvdout_2, hd2'_eq]
    have r08 : GuardedRunsLE regs image s0 s8 14 14 :=
      (r03.thenDo ((((r4.thenDo r5).thenDo r6).thenDo r7).thenDo r8)).weaken (by omega) (by omega)
    have h64 : (2^35 : Int) < 2^64 := by norm_num
    have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_7, hs7_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · left
      have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
      refine ⟨6, 14, s8, r08, ?_, hdone, hd2'_abs,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩))))⟩
      refine ⟨?_, by rw [reg8]; exact hs7_a1, ?_⟩
      · rw [pc8]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u
    · right
      have hlt : v'.norm < u.norm := by omega
      have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hlt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
      obtain ⟨s9, r9, pc9, hx28_9, reg9⟩ := run_slli regs (instr_of_mem hc (g11 + 8) (.SLLI .x28 c.uReg 1) (by simp [ge11Part, c, g11])) pc8 (by omega) (by decide)
      obtain ⟨s10, r10, pc10, hx29_10, reg10⟩ := run_slli regs (instr_of_mem hc (g11 + 9) (.SLLI .x29 c.uReg 2) (by simp [ge11Part, c, g11])) pc9 (by omega) (by decide)
      obtain ⟨s11, r11, pc11, hx29_11, reg11⟩ := run_add regs (instr_of_mem hc (g11 + 10) (.ADD .x29 .x29 .x28) (by simp [ge11Part, c, g11])) pc10 (by omega) (by decide)
      obtain ⟨s12, r12, pc12, hv_12, reg12⟩ := run_vop regs (instr_of_mem hc (g11 + 11) (c.vop c.vReg c.vReg .x29) (by simp [ge11Part, c, g11])) pc11 (by omega) hvnz
      have hs12_a1 : s12.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg12 _ (by cases roleA <;> cases isPos <;> decide), reg11 _ hd_a1.2.2.1, reg10 _ hd_a1.2.2.1, reg9 _ hd_a1.2.1, reg8, hs7_a1]
      have hs12_u : s12.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg12 _ (by cases roleA <;> cases isPos <;> decide), reg11 _ hd_u.2.2.1, reg10 _ hd_u.2.2.1, reg9 _ hd_u.2.1, reg8, hs7_u]
      have hs12_nu : s12.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg12 _ (by cases roleA <;> cases isPos <;> decide), reg11 _ hd_nu.2.2.1, reg10 _ hd_nu.2.2.1, reg9 _ hd_nu.2.1, reg8, hs7_nu]
      have hs12_nv : s12.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [reg12 _ (by cases roleA <;> cases isPos <;> decide), reg11 _ hd_nv.2.2.1, reg10 _ hd_nv.2.2.1, reg9 _ hd_nv.2.1, reg8, hvnv_7]
      have hs12_dout : s12.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
        rw [reg12 _ (by cases roleA <;> cases isPos <;> decide), reg11 _ hd_dout.2.2.1, reg10 _ hd_dout.2.2.1, reg9 _ hd_dout.2.1, reg8, hs7_dout]
      have hs12_v : s12.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
        have hv11 : s11.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
          rw [reg11 _ hd_v.2.2.1, reg10 _ hd_v.2.2.1, reg9 _ hd_v.2.1, reg8, hs7_v]
        have hx29_v : s11.getReg .x29 = BitVec.ofInt 64 (6 * pack u) := by
          rw [hx29_11, hx29_10, reg9 _ hd_u.2.1, reg8, hs7_u, reg10 _ (by decide), hx28_9, reg8, hs7_u,
            ofInt_slli, ofInt_slli, ofInt_add]; congr 1; norm_num; ring
        rw [hv_12, hv11, hx29_v]; exact vop_pack c u v 6
      have r012 : GuardedRunsLE regs image s0 s12 18 18 :=
        ((((r08.thenDo r9).thenDo r10).thenDo r11).thenDo r12).weaken (by omega) (by omega)
      have h62 : (2^35 : Int) < 2^62 := by norm_num
      obtain ⟨hsame, halt⟩ := finish_sign_tail_same_first (roleA := roleA) (isPos := isPos) (q := 6) (by omega)
        (instr_of_mem hc (g11 + 12) (.BGE c.doutReg .x0 (off13 (g11 + 12) c.idxSame)) (by simp [ge11Part, c, g11]))
        (instr_of_mem hc (g11 + 13) (.SUB c.doutReg .x0 c.doutReg) (by simp [ge11Part, c, g11]))
        (instr_of_mem hc (g11 + 14) (.JAL .x0 (off21 (g11 + 14) c.idxAlt)) (by simp [ge11Part, c, g11]))
        pc12 hs12_a1 hs12_u hs12_v hs12_nu hs12_nv hs12_dout (by linarith)
      by_cases hnn : 0 ≤ c.sgn * (2 * u.dot v')
      · obtain ⟨s13, r13, hinv⟩ := hsame hnn
        refine ⟨6, isPos, 19, s13, (r012.thenDo r13).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
          by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))⟩
      · obtain ⟨s13, r13, hinv⟩ := halt (by dsimp only [c, v'] at hnn; omega)
        refine ⟨6, !isPos, 21, s13, (r012.thenDo r13).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
          by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))⟩

/-- `q = 5` block (`9*nu ≤ d2 < 11*nu`), entered at `pcOf c.idxQ5` with 8 cycles spent from `g3`. -/
private theorem step_q5 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 8 8)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxQ5)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (2 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 (3 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 8 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 9 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 11 * u.norm) :
    G3Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set q5 := c.idxQ5
  have hq5 : q5 < 650 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 700 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_q5 roleA isPos
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_add regs (instr_of_mem hc q5 (.ADD .x28 c.doutReg .x30) (by simp [q5Part, c, q5])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (instr_of_mem hc (q5 + 1) (.SUB c.doutReg .x29 c.doutReg) (by simp [q5Part, c, q5])) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, hx29_3, reg3⟩ := run_slli regs (instr_of_mem hc (q5 + 2) (.SLLI .x29 .x28 2) (by simp [q5Part, c, q5])) pc2 (by omega) (by decide)
  obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_add regs (instr_of_mem hc (q5 + 3) (.ADD .x29 .x29 .x28) (by simp [q5Part, c, q5])) pc3 (by omega) (by decide)
  obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (instr_of_mem hc (q5 + 4) (.SUB c.nvReg c.nvReg .x29) (by simp [q5Part, c, q5])) pc4 (by omega) hnvnz
  obtain ⟨s6, r6, pc6, reg6⟩ := run_bgeu regs (instr_of_mem hc (q5 + 5) (.BGEU c.nvReg c.nuReg (off13 (q5 + 5) c.idxExitU)) (by simp [q5Part, c, q5])) pc5 (by omega) hexu
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  set v' := v.subMul (c.sgn * 5) u
  have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
  have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 10 * u.norm := by
    dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
    have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
    rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
    constructor <;> linarith
  have hnv'_eq : v'.norm = v.norm - 5 * (d2 - 5 * u.norm) := by
    dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hnv'_le : v'.norm ≤ v.norm := by linarith
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (d2 - 5 * u.norm) := by
    rw [hx28_1, hdout, hx30, ofInt_add]; congr 1; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
    rw [hdout_2, reg1 _ (by decide), hx29, reg1 _ hd_dout.1, hdout, ofInt_sub, hd2'_eq]; congr 1; ring
  have hv29_3 : s3.getReg .x29 = BitVec.ofInt 64 (4 * (d2 - 5 * u.norm)) := by
    rw [hx29_3, reg2 _ hd_dout.1.symm, hv28_1, ofInt_slli]; congr 1; norm_num; ring
  have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (5 * (d2 - 5 * u.norm)) := by
    rw [hx29_4, hv29_3, reg3 _ (by decide), reg2 _ hd_dout.1.symm, hv28_1, ofInt_add]; congr 1; ring
  have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_5, reg4 _ hd_nv.2.1, reg3 _ hd_nv.2.1, reg2 _ hd_nv.2.2, reg1 _ hd_nv.1, hnv, hv29_4, ofInt_sub, hnv'_eq]
  have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg5 _ hd_nu.2.2.2, reg4 _ hd_nu.2.1, reg3 _ hd_nu.2.1, reg2 _ hd_nu.2.2.1, reg1 _ hd_nu.1, hnu]
  have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg5 _ hd_a1.2.2.2, reg4 _ hd_a1.2.1, reg3 _ hd_a1.2.1, reg2 _ hd_a1.2.2.1, reg1 _ hd_a1.1, ha1]
  have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg5 _ hd_u.2.2.2, reg4 _ hd_u.2.1, reg3 _ hd_u.2.1, reg2 _ hd_u.2.2.1, reg1 _ hd_u.1, hu]
  have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
    rw [reg5 _ hd_v.2.2.2, reg4 _ hd_v.2.1, reg3 _ hd_v.2.1, reg2 _ hd_v.2.2.1, reg1 _ hd_v.1, hv]
  have hs5_dout : s5.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
    rw [reg5 _ hd_dout.2.2, reg4 _ hd_dout.2.1, reg3 _ hd_dout.2.1, hvdout_2]
  have r06 : GuardedRunsLE regs image s0 s6 14 14 :=
    (rpre.thenDo (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).weaken (by omega) (by omega)
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hult_iff : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hvnv_5, hs5_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    have hnot : ¬ (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc6
    refine ⟨5, 14, s6, r06, ?_, hdone, hd2'_abs,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩)))⟩
    refine ⟨?_, by rw [reg6]; exact hs5_a1, ?_⟩
    · rw [pc6]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg6]; cases roleA <;> cases isPos <;> exact hs5_u
  · right
    have hlt : v'.norm < u.norm := by omega
    have hult : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := hult_iff.mpr hlt
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc6
    obtain ⟨s7, r7, pc7, hx29_7, reg7⟩ := run_slli regs (instr_of_mem hc (q5 + 6) (.SLLI .x29 c.uReg 2) (by simp [q5Part, c, q5])) pc6 (by omega) (by decide)
    obtain ⟨s8, r8, pc8, hx29_8, reg8⟩ := run_add regs (instr_of_mem hc (q5 + 7) (.ADD .x29 .x29 c.uReg) (by simp [q5Part, c, q5])) pc7 (by omega) (by decide)
    obtain ⟨s9, r9, pc9, hv_9, reg9⟩ := run_vop regs (instr_of_mem hc (q5 + 8) (c.vop c.vReg c.vReg .x29) (by simp [q5Part, c, q5])) pc8 (by omega) hvnz
    have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_a1.2.1, reg7 _ hd_a1.2.1, reg6, hs5_a1]
    have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_u.2.1, reg7 _ hd_u.2.1, reg6, hs5_u]
    have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nu.2.1, reg7 _ hd_nu.2.1, reg6, hs5_nu]
    have hs9_nv : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nv.2.1, reg7 _ hd_nv.2.1, reg6, hvnv_5]
    have hs9_dout : s9.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_dout.2.1, reg7 _ hd_dout.2.1, reg6, hs5_dout]
    have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
      have hv8 : s8.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg8 _ hd_v.2.1, reg7 _ hd_v.2.1, reg6, hs5_v]
      have hx29_v : s8.getReg .x29 = BitVec.ofInt 64 (5 * pack u) := by
        rw [hx29_8, hx29_7, reg7 _ hd_u.2.1, reg6, hs5_u, ofInt_slli, ofInt_add]; congr 1; norm_num; ring
      rw [hv_9, hv8, hx29_v]; exact vop_pack c u v 5
    have r09 : GuardedRunsLE regs image s0 s9 17 17 :=
      (((r06.thenDo r7).thenDo r8).thenDo r9).weaken (by omega) (by omega)
    have h62 : (2^35 : Int) < 2^62 := by norm_num
    obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 5) (by omega)
      (instr_of_mem hc (q5 + 9) (.BLT .x0 c.doutReg (off13 (q5 + 9) c.idxAlt)) (by simp [q5Part, c, q5]))
      (instr_of_mem hc (q5 + 10) (.SUB c.doutReg .x0 c.doutReg) (by simp [q5Part, c, q5]))
      (instr_of_mem hc (q5 + 11) (.JAL .x0 (off21 (q5 + 11) c.idxSame)) (by simp [q5Part, c, q5]))
      pc9 hs9_a1 hs9_u hs9_v hs9_nu hs9_nv hs9_dout (by linarith)
    by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
    · obtain ⟨s10, r10, hinv⟩ := halt hneg
      refine ⟨5, !isPos, 18, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
    · obtain ⟨s10, r10, hinv⟩ := hsame hneg
      refine ⟨5, isPos, 20, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))⟩

/-- `ge7` block (jump to `ge11`, jump to `q5`, or `q = 4`), entered at `pcOf c.idxGe7` with 4 cycles spent from `g3`. -/
private theorem step_ge7 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 4 4)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxGe7)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (2 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 (3 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 4 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 7 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    G3Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g7 := c.idxGe7
  have hg7 : g7 < 650 := by cases roleA <;> cases isPos <;> decide
  have hg11 : c.idxGe11 < 700 := by cases roleA <;> cases isPos <;> decide
  have hq5 : c.idxQ5 < 700 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 700 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_ge7 roleA isPos
  obtain ⟨s1, r1, pc1, hx31_1, reg1⟩ := run_add regs (instr_of_mem hc g7 (.ADD .x31 .x28 .x30) (by simp [ge7Part, c, g7])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (instr_of_mem hc (g7 + 1) (.BGE c.doutReg .x31 (off13 (g7 + 1) c.idxGe11)) (by simp [ge7Part, c, g7])) pc1 (by omega) hg11
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x31 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x31 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x31 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x31 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x31 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x31 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x31 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hv31_1 : s1.getReg .x31 = BitVec.ofInt 64 (7 * u.norm) := by
    rw [hx31_1, hx28, hx30, ofInt_add]; congr 1; ring
  have hs1_dout : s1.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by rw [reg1 _ hd_dout.2.1, hdout]
  have h63 : (20 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hslt_g11 : (s1.getReg c.doutReg).slt (s1.getReg .x31) = true ↔ d2 < 11 * u.norm := by
    rw [hs1_dout, hv31_1, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r02 : GuardedRunsLE regs image s0 s2 6 6 := (rpre.thenDo (r1.thenDo r2)).weaken (by omega) (by omega)
  by_cases hge11 : 11 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg c.doutReg).slt (s1.getReg .x31) = true := by rw [hslt_g11]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact step_ge11 r02 pc2 (by rw [reg2, reg1 _ hd_a1.2.1]; exact ha1)
      (by rw [reg2, reg1 _ hd_u.2.1]; exact hu) (by rw [reg2, reg1 _ hd_v.2.1]; exact hv)
      (by rw [reg2, reg1 _ hd_nu.2.1]; exact hnu) (by rw [reg2, reg1 _ hd_nv.2.1]; exact hnv)
      (by rw [reg2, reg1 _ hd_din.2.1]; exact hd2)
      (by rw [reg2, reg1 _ (by decide)]; exact hx28) (by rw [reg2, reg1 _ (by decide)]; exact hx29)
      (by rw [reg2, reg1 _ (by decide)]; exact hx30) (by rw [reg2]; exact hv31_1)
      (by rw [reg2]; exact hs1_dout) hnu1 hnu_lt hnv_lt hge11 hd2_lt
  · have hlt11 : d2 < 11 * u.norm := by omega
    have hslt : (s1.getReg c.doutReg).slt (s1.getReg .x31) = true := hslt_g11.mpr hlt11
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, hdout_3, reg3⟩ := run_sub regs (instr_of_mem hc (g7 + 2) (.SUB c.doutReg c.doutReg .x28) (by simp [ge7Part, c, g7])) pc2 (by omega) hdnz
    obtain ⟨s4, r4, pc4, reg4⟩ := run_bge regs (instr_of_mem hc (g7 + 3) (.BGE c.doutReg c.nuReg (off13 (g7 + 3) c.idxQ5)) (by simp [ge7Part, c, g7])) pc3 (by omega) hq5
    have hvdout_3 : s3.getReg c.doutReg = BitVec.ofInt 64 (d2 - 8 * u.norm) := by
      rw [hdout_3, reg2, hs1_dout, reg2, reg1 _ (by decide), hx28, ofInt_sub]; congr 1; ring
    have hs3_nu : s3.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg3 _ hd_nu.2.2.1, reg2, reg1 _ hd_nu.2.1, hnu]
    have hslt_q5 : (s3.getReg c.doutReg).slt (s3.getReg c.nuReg) = true ↔ d2 < 9 * u.norm := by
      rw [hvdout_3, hs3_nu, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
    have r04 : GuardedRunsLE regs image s0 s4 8 8 := (r02.thenDo (r3.thenDo r4)).weaken (by omega) (by omega)
    by_cases hge9 : 9 * u.norm ≤ d2
    · have hnot : ¬ (s3.getReg c.doutReg).slt (s3.getReg c.nuReg) = true := by rw [hslt_q5]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc4
      exact step_q5 r04 pc4 (by rw [reg4, reg3 _ hd_a1.2.2.1, reg2, reg1 _ hd_a1.2.1]; exact ha1)
        (by rw [reg4, reg3 _ hd_u.2.2.1, reg2, reg1 _ hd_u.2.1]; exact hu)
        (by rw [reg4, reg3 _ hd_v.2.2.1, reg2, reg1 _ hd_v.2.1]; exact hv)
        (by rw [reg4]; exact hs3_nu)
        (by rw [reg4, reg3 _ hd_nv.2.2, reg2, reg1 _ hd_nv.2.1]; exact hnv)
        (by rw [reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1 _ (by decide)]; exact hx29)
        (by rw [reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1 _ (by decide)]; exact hx30)
        (by rw [reg4]; exact hvdout_3) hnu1 hnu_lt hnv_lt hge9 hlt11
    · have hlt9 : d2 < 9 * u.norm := by omega
      have hslt2 : (s3.getReg c.doutReg).slt (s3.getReg c.nuReg) = true := hslt_q5.mpr hlt9
      simp only [hslt2, not_true_eq_false, ↓reduceIte] at pc4
      obtain ⟨s5, r5, pc5, hdout_5, reg5⟩ := run_sub regs (instr_of_mem hc (g7 + 4) (.SUB c.doutReg .x0 c.doutReg) (by simp [ge7Part, c, g7])) pc4 (by omega) hdnz
      obtain ⟨s6, r6, pc6, hx28_6, reg6⟩ := run_sub regs (instr_of_mem hc (g7 + 5) (.SUB .x28 c.dinReg c.doutReg) (by simp [ge7Part, c, g7])) pc5 (by omega) (by decide)
      obtain ⟨s7, r7, pc7, hx28_7, reg7⟩ := run_slli regs (instr_of_mem hc (g7 + 6) (.SLLI .x28 .x28 1) (by simp [ge7Part, c, g7])) pc6 (by omega) (by decide)
      obtain ⟨s8, r8, pc8, hnv_8, reg8⟩ := run_sub regs (instr_of_mem hc (g7 + 7) (.SUB c.nvReg c.nvReg .x28) (by simp [ge7Part, c, g7])) pc7 (by omega) hnvnz
      obtain ⟨s9, r9, pc9, reg9⟩ := run_bgeu regs (instr_of_mem hc (g7 + 8) (.BGEU c.nvReg c.nuReg (off13 (g7 + 8) c.idxExitU)) (by simp [ge7Part, c, g7])) pc8 (by omega) hexu
      set v' := v.subMul (c.sgn * 4) u
      have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
      have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 8 * u.norm := by
        dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
      have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
        constructor <;> linarith
      have hnv'_eq : v'.norm = v.norm - 4 * (d2 - 4 * u.norm) := by
        dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
      have hnv'_le : v'.norm ≤ v.norm := by linarith
      have hvdout_5 : s5.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
        rw [hdout_5, show s4.getReg .x0 = 0#64 from rfl, reg4, hvdout_3, ofInt_neg, hd2'_eq]
      have hv28_6 : s6.getReg .x28 = BitVec.ofInt 64 (2 * (d2 - 4 * u.norm)) := by
        rw [hx28_6, reg5 _ hd_din.2.2.1, reg4, reg3 _ hd_din.2.2.1, reg2, reg1 _ hd_din.2.1, hd2, hvdout_5, hd2'_eq, ofInt_sub]; congr 1; ring
      have hv28_7 : s7.getReg .x28 = BitVec.ofInt 64 (4 * (d2 - 4 * u.norm)) := by
        rw [hx28_7, hv28_6, ofInt_slli]; congr 1; norm_num; ring
      have hvnv_8 : s8.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [hnv_8, reg7 _ hd_nv.1, reg6 _ hd_nv.1, reg5 _ hd_nv.2.2, reg4, reg3 _ hd_nv.2.2, reg2, reg1 _ hd_nv.2.1, hnv, hv28_7, ofInt_sub, hnv'_eq]
      have hs8_nu : s8.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg8 _ hd_nu.2.2.2, reg7 _ hd_nu.1, reg6 _ hd_nu.1, reg5 _ hd_nu.2.2.1, reg4, hs3_nu]
      have hs8_a1 : s8.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg8 _ hd_a1.2.2.2, reg7 _ hd_a1.1, reg6 _ hd_a1.1, reg5 _ hd_a1.2.2.1, reg4, reg3 _ hd_a1.2.2.1, reg2, reg1 _ hd_a1.2.1, ha1]
      have hs8_u : s8.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg8 _ hd_u.2.2.2, reg7 _ hd_u.1, reg6 _ hd_u.1, reg5 _ hd_u.2.2.1, reg4, reg3 _ hd_u.2.2.1, reg2, reg1 _ hd_u.2.1, hu]
      have hs8_v : s8.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg8 _ hd_v.2.2.2, reg7 _ hd_v.1, reg6 _ hd_v.1, reg5 _ hd_v.2.2.1, reg4, reg3 _ hd_v.2.2.1, reg2, reg1 _ hd_v.2.1, hv]
      have hs8_dout : s8.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
        rw [reg8 _ hd_dout.2.2, reg7 _ hd_dout.1, reg6 _ hd_dout.1, hvdout_5]
      have r09 : GuardedRunsLE regs image s0 s9 13 13 :=
        (r04.thenDo ((((r5.thenDo r6).thenDo r7).thenDo r8).thenDo r9)).weaken (by omega) (by omega)
      have h64 : (2^35 : Int) < 2^64 := by norm_num
      have hult_iff : (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
        rw [hvnv_8, hs8_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
      by_cases hdone : u.norm ≤ v'.norm
      · left
        have hnot : ¬ (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true := by rw [hult_iff]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc9
        refine ⟨4, 13, s9, r09, ?_, hdone, hd2'_abs, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩))⟩
        refine ⟨?_, by rw [reg9]; exact hs8_a1, ?_⟩
        · rw [pc9]; congr 1; cases roleA <;> cases isPos <;> rfl
        · rw [reg9]; cases roleA <;> cases isPos <;> exact hs8_u
      · right
        have hlt : v'.norm < u.norm := by omega
        have hult : (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true := hult_iff.mpr hlt
        simp only [hult, not_true_eq_false, ↓reduceIte] at pc9
        obtain ⟨s10, r10, pc10, hx28_10, reg10⟩ := run_slli regs (instr_of_mem hc (g7 + 9) (.SLLI .x28 c.uReg 2) (by simp [ge7Part, c, g7])) pc9 (by omega) (by decide)
        obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_vop regs (instr_of_mem hc (g7 + 10) (c.vop c.vReg c.vReg .x28) (by simp [ge7Part, c, g7])) pc10 (by omega) hvnz
        have hs11_a1 : s11.getReg .x11 = BitVec.ofNat 64 outBase := by
          rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_a1.1, reg9, hs8_a1]
        have hs11_u : s11.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
          rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_u.1, reg9, hs8_u]
        have hs11_nu : s11.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
          rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nu.1, reg9, hs8_nu]
        have hs11_nv : s11.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
          rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nv.1, reg9, hvnv_8]
        have hs11_dout : s11.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
          rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_dout.1, reg9, hs8_dout]
        have hs11_v : s11.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
          rw [hv_11, reg10 _ hd_v.1, reg9, hs8_v, hx28_10, reg9, hs8_u, ofInt_slli,
            show ((2 ^ (2 : BitVec 6).toNat : Nat) : Int) = 4 by decide, mul_comm (pack u) 4]
          exact vop_pack c u v 4
        have r011 : GuardedRunsLE regs image s0 s11 15 15 :=
          ((r09.thenDo r10).thenDo r11).weaken (by omega) (by omega)
        have h62 : (2^35 : Int) < 2^62 := by norm_num
        obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 4) (by omega)
          (instr_of_mem hc (g7 + 11) (.BLT .x0 c.doutReg (off13 (g7 + 11) c.idxAlt)) (by simp [ge7Part, c, g7]))
          (instr_of_mem hc (g7 + 12) (.SUB c.doutReg .x0 c.doutReg) (by simp [ge7Part, c, g7]))
          (instr_of_mem hc (g7 + 13) (.JAL .x0 (off21 (g7 + 13) c.idxSame)) (by simp [ge7Part, c, g7]))
          pc11 hs11_a1 hs11_u hs11_v hs11_nu hs11_nv hs11_dout (by linarith)
        by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
        · obtain ⟨s12, r12, hinv⟩ := halt hneg
          refine ⟨4, !isPos, 16, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
            by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
        · obtain ⟨s12, r12, hinv⟩ := hsame hneg
          refine ⟨4, isPos, 18, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
            by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩

/-- `ge6` block (jump to `ge7` or `q = 3 same`), entered at `pcOf c.idxGe6` with 2 cycles spent from `g3`. -/
private theorem step_ge6 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 2 2)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxGe6)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (2 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 4 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 6 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    G3Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g6 := c.idxGe6
  have hg6 : g6 < 650 := by cases roleA <;> cases isPos <;> decide
  have hg7 : c.idxGe7 < 700 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 700 := by cases roleA <;> cases isPos <;> decide
  have hsame : c.idxSame < 700 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_ge6 roleA isPos
  obtain ⟨s1, r1, pc1, hx30_1, reg1⟩ := run_add regs (instr_of_mem hc g6 (.ADD .x30 .x29 c.nuReg) (by simp [ge6Part, c, g6])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (instr_of_mem hc (g6 + 1) (.BGE c.doutReg .x30 (off13 (g6 + 1) c.idxGe7)) (by simp [ge6Part, c, g6])) pc1 (by omega) hg7
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x30 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x30 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x30 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x30 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x29 ∧ c.dinReg ≠ .x30 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ .x30 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hv30_1 : s1.getReg .x30 = BitVec.ofInt 64 (3 * u.norm) := by
    rw [hx30_1, hx29, hnu, ofInt_add]; congr 1; ring
  have hs1_dout : s1.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by rw [reg1 _ hd_dout.2.2.1, hdout]
  have h63 : (20 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hslt_g7 : (s1.getReg c.doutReg).slt (s1.getReg .x30) = true ↔ d2 < 7 * u.norm := by
    rw [hs1_dout, hv30_1, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r02 : GuardedRunsLE regs image s0 s2 4 4 := (rpre.thenDo (r1.thenDo r2)).weaken (by omega) (by omega)
  by_cases hge7 : 7 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg c.doutReg).slt (s1.getReg .x30) = true := by rw [hslt_g7]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact step_ge7 r02 pc2 (by rw [reg2, reg1 _ hd_a1.2.2.1]; exact ha1)
      (by rw [reg2, reg1 _ hd_u.2.2.1]; exact hu) (by rw [reg2, reg1 _ hd_v.2.2.1]; exact hv)
      (by rw [reg2, reg1 _ hd_nu.2.2.1]; exact hnu) (by rw [reg2, reg1 _ hd_nv.2.2.1]; exact hnv)
      (by rw [reg2, reg1 _ hd_din.2.2.1]; exact hd2)
      (by rw [reg2, reg1 _ (by decide)]; exact hx28) (by rw [reg2, reg1 _ (by decide)]; exact hx29)
      (by rw [reg2]; exact hv30_1) (by rw [reg2]; exact hs1_dout) hnu1 hnu_lt hnv_lt hge7 hd2_lt
  · have hlt7 : d2 < 7 * u.norm := by omega
    have hslt : (s1.getReg c.doutReg).slt (s1.getReg .x30) = true := hslt_g7.mpr hlt7
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_add regs (instr_of_mem hc (g6 + 2) (.ADD .x28 c.doutReg c.nuReg) (by simp [ge6Part, c, g6])) pc2 (by omega) (by decide)
    obtain ⟨s4, r4, pc4, hdout_4, reg4⟩ := run_sub regs (instr_of_mem hc (g6 + 3) (.SUB c.doutReg c.doutReg .x29) (by simp [ge6Part, c, g6])) pc3 (by omega) hdnz
    obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_slli regs (instr_of_mem hc (g6 + 4) (.SLLI .x29 .x28 1) (by simp [ge6Part, c, g6])) pc4 (by omega) (by decide)
    obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (instr_of_mem hc (g6 + 5) (.ADD .x29 .x29 .x28) (by simp [ge6Part, c, g6])) pc5 (by omega) (by decide)
    obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (instr_of_mem hc (g6 + 6) (.SUB c.nvReg c.nvReg .x29) (by simp [ge6Part, c, g6])) pc6 (by omega) hnvnz
    obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (instr_of_mem hc (g6 + 7) (.BGEU c.nvReg c.nuReg (off13 (g6 + 7) c.idxExitU)) (by simp [ge6Part, c, g6])) pc7 (by omega) hexu
    set v' := v.subMul (c.sgn * 3) u
    have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
    have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 6 * u.norm := by
      dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
      have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
      rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
      constructor <;> linarith
    have hnv'_eq : v'.norm = v.norm - 3 * (d2 - 3 * u.norm) := by
      dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hnv'_le : v'.norm ≤ v.norm := by linarith
    have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 (d2 - 3 * u.norm) := by
      rw [hx28_3, reg2, hs1_dout, reg2, reg1 _ hd_nu.2.2.1, hnu, ofInt_add]; congr 1; ring
    have hvdout_4 : s4.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
      rw [hdout_4, reg3 _ hd_dout.1, reg2, hs1_dout, reg3 _ (by decide), reg2, reg1 _ (by decide), hx29, ofInt_sub, hd2'_eq]; congr 1; ring
    have hv29_5 : s5.getReg .x29 = BitVec.ofInt 64 (2 * (d2 - 3 * u.norm)) := by
      rw [hx29_5, reg4 _ hd_dout.1.symm, hv28_3, ofInt_slli]; congr 1; norm_num; ring
    have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (3 * (d2 - 3 * u.norm)) := by
      rw [hx29_6, hv29_5, reg5 _ (by decide), reg4 _ hd_dout.1.symm, hv28_3, ofInt_add]; congr 1; ring
    have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_7, reg6 _ hd_nv.2.1, reg5 _ hd_nv.2.1, reg4 _ hd_nv.2.2.2, reg3 _ hd_nv.1, reg2, reg1 _ hd_nv.2.2.1, hnv, hv29_6, ofInt_sub, hnv'_eq]
    have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg7 _ hd_nu.2.2.2.2, reg6 _ hd_nu.2.1, reg5 _ hd_nu.2.1, reg4 _ hd_nu.2.2.2.1, reg3 _ hd_nu.1, reg2, reg1 _ hd_nu.2.2.1, hnu]
    have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg7 _ hd_a1.2.2.2.2, reg6 _ hd_a1.2.1, reg5 _ hd_a1.2.1, reg4 _ hd_a1.2.2.2.1, reg3 _ hd_a1.1, reg2, reg1 _ hd_a1.2.2.1, ha1]
    have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg7 _ hd_u.2.2.2.2, reg6 _ hd_u.2.1, reg5 _ hd_u.2.1, reg4 _ hd_u.2.2.2.1, reg3 _ hd_u.1, reg2, reg1 _ hd_u.2.2.1, hu]
    have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg7 _ hd_v.2.2.2.2, reg6 _ hd_v.2.1, reg5 _ hd_v.2.1, reg4 _ hd_v.2.2.2.1, reg3 _ hd_v.1, reg2, reg1 _ hd_v.2.2.1, hv]
    have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
      rw [reg7 _ hd_dout.2.2.2, reg6 _ hd_dout.2.1, reg5 _ hd_dout.2.1, hvdout_4]
    have r08 : GuardedRunsLE regs image s0 s8 10 10 :=
      (r02.thenDo (((((r3.thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)).weaken (by omega) (by omega)
    have h64 : (2^35 : Int) < 2^64 := by norm_num
    have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_7, hs7_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · left
      have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
      refine ⟨3, 10, s8, r08, ?_, hdone, hd2'_abs, Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩)⟩
      refine ⟨?_, by rw [reg8]; exact hs7_a1, ?_⟩
      · rw [pc8]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u
    · right
      have hlt : v'.norm < u.norm := by omega
      have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hlt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
      obtain ⟨s9, r9, pc9, hx29_9, reg9⟩ := run_slli regs (instr_of_mem hc (g6 + 8) (.SLLI .x29 c.uReg 1) (by simp [ge6Part, c, g6])) pc8 (by omega) (by decide)
      obtain ⟨s10, r10, pc10, hx29_10, reg10⟩ := run_add regs (instr_of_mem hc (g6 + 9) (.ADD .x29 .x29 c.uReg) (by simp [ge6Part, c, g6])) pc9 (by omega) (by decide)
      obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_vop regs (instr_of_mem hc (g6 + 10) (c.vop c.vReg c.vReg .x29) (by simp [ge6Part, c, g6])) pc10 (by omega) hvnz
      obtain ⟨s12, r12, pc12, reg12⟩ := run_jal0 regs (instr_of_mem hc (g6 + 11) (.JAL .x0 (off21 (g6 + 11) c.idxSame)) (by simp [ge6Part, c, g6])) pc11 (by omega) hsame
      have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
      refine ⟨3, isPos, 14, s12, ((((r08.thenDo r9).thenDo r10).thenDo r11).thenDo r12).weaken (by omega) (by omega),
        ?_, hlt, hd2'_abs, by cases isPos <;> simp <;> linarith, fun _ => ⟨by linarith, hlt7⟩, fun h => by omega,
        Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pc12]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg12, reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_a1.2.1, reg9 _ hd_a1.2.1, reg8]; exact hs7_a1
      · rw [reg12]
        have hv10 : s10.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg10 _ hd_v.2.1, reg9 _ hd_v.2.1, reg8, hs7_v]
        have hx29_v : s10.getReg .x29 = BitVec.ofInt 64 (3 * pack u) := by
          rw [hx29_10, hx29_9, reg9 _ hd_u.2.1, reg8, hs7_u, ofInt_slli, ofInt_add]; congr 1; norm_num; ring
        have hv11_eq : s11.getReg c.vReg = BitVec.ofInt 64 (pack v') := by rw [hv_11, hv10, hx29_v]; exact vop_pack c u v 3
        cases roleA <;> cases isPos <;> exact hv11_eq
      · rw [reg12]; cases roleA <;> cases isPos <;> (rw [reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8]; exact hs7_u)
      · rw [reg12]; cases roleA <;> cases isPos <;> (rw [reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8]; exact hvnv_7)
      · rw [reg12]; cases roleA <;> cases isPos <;> (rw [reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8]; exact hs7_nu)
      · rw [reg12]
        have hsign_same : (stateCfg (!roleA) isPos).sgn = c.sgn := by cases roleA <;> cases isPos <;> rfl
        have hreg_eq : (stateCfg (!roleA) isPos).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
        rw [hreg_eq, hsign_same, hcomm, reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_dout.2.1, reg9 _ hd_dout.2.1, reg8, hs7_dout]

/-- `g3` entry block (`q = 3 alt` fall-through in 11 cyc OR branch to `ge6` in 2 cyc!),
shared by BOTH main loop (`+3 cyc` -> `14 cyc q=3 alt`) and `R0` (`+7 cyc` -> `18 cyc R0_q3_alt`)! -/
theorem step_g3_all {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat} {s : State}
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxG3)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 4 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 5 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    G3Result regs roleA isPos u v outBase s := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g3 := c.idxG3
  have hg3 : g3 < 650 := by cases roleA <;> cases isPos <;> decide
  have hg6 : c.idxGe6 < 700 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 700 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_g3 roleA isPos
  obtain ⟨s1, r1, pc1, hx29_1, reg1⟩ := run_slli regs (instr_of_mem hc g3 (.SLLI .x29 c.nuReg 1) (by simp [g3Part, c, g3])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (instr_of_mem hc (g3 + 1) (.BGE c.doutReg .x29 (off13 (g3 + 1) c.idxGe6)) (by simp [g3Part, c, g3])) pc1 (by omega) hg6
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x29 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hv29_1 : s1.getReg .x29 = BitVec.ofInt 64 (2 * u.norm) := by
    rw [hx29_1, hnu, ofInt_slli]; congr 1; norm_num; ring
  have hs1_dout : s1.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by rw [reg1 _ hd_dout.2.1, hdout]
  have h63 : (20 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hslt_g6 : (s1.getReg c.doutReg).slt (s1.getReg .x29) = true ↔ d2 < 6 * u.norm := by
    rw [hs1_dout, hv29_1, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r02 : GuardedRunsLE regs image s s2 2 2 := (r1.thenDo r2).weaken (by omega) (by omega)
  by_cases hge6 : 6 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg c.doutReg).slt (s1.getReg .x29) = true := by rw [hslt_g6]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact step_ge6 r02 pc2 (by rw [reg2, reg1 _ hd_a1.2.1]; exact ha1)
      (by rw [reg2, reg1 _ hd_u.2.1]; exact hu) (by rw [reg2, reg1 _ hd_v.2.1]; exact hv)
      (by rw [reg2, reg1 _ hd_nu.2.1]; exact hnu) (by rw [reg2, reg1 _ hd_nv.2.1]; exact hnv)
      (by rw [reg2, reg1 _ hd_din.2.1]; exact hd2)
      (by rw [reg2, reg1 _ (by decide)]; exact hx28) (by rw [reg2]; exact hv29_1)
      (by rw [reg2]; exact hs1_dout) hnu1 hnu_lt hnv_lt hge6 hd2_lt
  · have hlt6 : d2 < 6 * u.norm := by omega
    have hslt : (s1.getReg c.doutReg).slt (s1.getReg .x29) = true := hslt_g6.mpr hlt6
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_add regs (instr_of_mem hc (g3 + 2) (.ADD .x28 c.doutReg c.nuReg) (by simp [g3Part, c, g3])) pc2 (by omega) (by decide)
    obtain ⟨s4, r4, pc4, hdout_4, reg4⟩ := run_sub regs (instr_of_mem hc (g3 + 3) (.SUB c.doutReg .x29 c.doutReg) (by simp [g3Part, c, g3])) pc3 (by omega) hdnz
    obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_slli regs (instr_of_mem hc (g3 + 4) (.SLLI .x29 .x28 1) (by simp [g3Part, c, g3])) pc4 (by omega) (by decide)
    obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (instr_of_mem hc (g3 + 5) (.ADD .x29 .x29 .x28) (by simp [g3Part, c, g3])) pc5 (by omega) (by decide)
    obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (instr_of_mem hc (g3 + 6) (.SUB c.nvReg c.nvReg .x29) (by simp [g3Part, c, g3])) pc6 (by omega) hnvnz
    obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (instr_of_mem hc (g3 + 7) (.BGEU c.nvReg c.nuReg (off13 (g3 + 7) c.idxExitU)) (by simp [g3Part, c, g3])) pc7 (by omega) hexu
    set v' := v.subMul (c.sgn * 3) u
    have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
    have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 6 * u.norm := by
      dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
      have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
      rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
      constructor <;> linarith
    have hnv'_eq : v'.norm = v.norm - 3 * (d2 - 3 * u.norm) := by
      dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hnv'_le : v'.norm ≤ v.norm := by linarith
    have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 (d2 - 3 * u.norm) := by
      rw [hx28_3, reg2, hs1_dout, reg2, reg1 _ hd_nu.2.1, hnu, ofInt_add]; congr 1; ring
    have hvdout_4 : s4.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [hdout_4, reg3 _ (by decide), reg2, hv29_1, reg3 _ hd_dout.1, reg2, hs1_dout, ofInt_sub, hd2'_eq]; congr 1; ring
    have hv29_5 : s5.getReg .x29 = BitVec.ofInt 64 (2 * (d2 - 3 * u.norm)) := by
      rw [hx29_5, reg4 _ hd_dout.1.symm, hv28_3, ofInt_slli]; congr 1; norm_num; ring
    have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (3 * (d2 - 3 * u.norm)) := by
      rw [hx29_6, hv29_5, reg5 _ (by decide), reg4 _ hd_dout.1.symm, hv28_3, ofInt_add]; congr 1; ring
    have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_7, reg6 _ hd_nv.2.1, reg5 _ hd_nv.2.1, reg4 _ hd_nv.2.2, reg3 _ hd_nv.1, reg2, reg1 _ hd_nv.2.1, hnv, hv29_6, ofInt_sub, hnv'_eq]
    have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg7 _ hd_nu.2.2.2, reg6 _ hd_nu.2.1, reg5 _ hd_nu.2.1, reg4 _ hd_nu.2.2.1, reg3 _ hd_nu.1, reg2, reg1 _ hd_nu.2.1, hnu]
    have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg7 _ hd_a1.2.2.2, reg6 _ hd_a1.2.1, reg5 _ hd_a1.2.1, reg4 _ hd_a1.2.2.1, reg3 _ hd_a1.1, reg2, reg1 _ hd_a1.2.1, ha1]
    have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg7 _ hd_u.2.2.2, reg6 _ hd_u.2.1, reg5 _ hd_u.2.1, reg4 _ hd_u.2.2.1, reg3 _ hd_u.1, reg2, reg1 _ hd_u.2.1, hu]
    have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg7 _ hd_v.2.2.2, reg6 _ hd_v.2.1, reg5 _ hd_v.2.1, reg4 _ hd_v.2.2.1, reg3 _ hd_v.1, reg2, reg1 _ hd_v.2.1, hv]
    have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [reg7 _ hd_dout.2.2, reg6 _ hd_dout.2.1, reg5 _ hd_dout.2.1, hvdout_4]
    have r08 : GuardedRunsLE regs image s s8 8 8 :=
      (r02.thenDo (((((r3.thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)).weaken (by omega) (by omega)
    have h64 : (2^35 : Int) < 2^64 := by norm_num
    have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_7, hs7_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · left
      have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
      refine ⟨3, 8, s8, r08, ?_, hdone, hd2'_abs, Or.inl ⟨rfl, rfl, hd2_ge⟩⟩
      refine ⟨?_, by rw [reg8]; exact hs7_a1, ?_⟩
      · rw [pc8]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u
    · right
      -- ZERO-OVERHEAD FALL-THROUGH DIRECTLY INTO `idxAlt = g3 + 11`!! (11 cyc from g3 = 14 cyc total!)
      have hlt : v'.norm < u.norm := by omega
      have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hlt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
      obtain ⟨s9, r9, pc9, hx29_9, reg9⟩ := run_slli regs (instr_of_mem hc (g3 + 8) (.SLLI .x29 c.uReg 1) (by simp [g3Part, c, g3])) pc8 (by omega) (by decide)
      obtain ⟨s10, r10, pc10, hx29_10, reg10⟩ := run_add regs (instr_of_mem hc (g3 + 9) (.ADD .x29 .x29 c.uReg) (by simp [g3Part, c, g3])) pc9 (by omega) (by decide)
      obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_vop regs (instr_of_mem hc (g3 + 10) (c.vop c.vReg c.vReg .x29) (by simp [g3Part, c, g3])) pc10 (by omega) hvnz
      have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
      refine ⟨3, !isPos, 11, s11, (((r08.thenDo r9).thenDo r10).thenDo r11).weaken (by omega) (by omega),
        ?_, hlt, hd2'_abs, by cases isPos <;> simp <;> linarith, fun _ => ⟨hd2_ge, by linarith⟩, fun h => by omega,
        Or.inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pc11]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_a1.2.1, reg9 _ hd_a1.2.1, reg8]; exact hs7_a1
      · have hv10 : s10.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg10 _ hd_v.2.1, reg9 _ hd_v.2.1, reg8, hs7_v]
        have hx29_v : s10.getReg .x29 = BitVec.ofInt 64 (3 * pack u) := by
          rw [hx29_10, hx29_9, reg9 _ hd_u.2.1, reg8, hs7_u, ofInt_slli, ofInt_add]; congr 1; norm_num; ring
        have hv11_eq : s11.getReg c.vReg = BitVec.ofInt 64 (pack v') := by rw [hv_11, hv10, hx29_v]; exact vop_pack c u v 3
        cases roleA <;> cases isPos <;> exact hv11_eq
      · cases roleA <;> cases isPos <;> (rw [reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8]; exact hs7_u)
      · cases roleA <;> cases isPos <;> (rw [reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8]; exact hvnv_7)
      · cases roleA <;> cases isPos <;> (rw [reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8]; exact hs7_nu)
      · have hsign_alt : (stateCfg (!roleA) (!isPos)).sgn = -c.sgn := by cases roleA <;> cases isPos <;> decide
        have hreg_eq : (stateCfg (!roleA) (!isPos)).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
        rw [hreg_eq, hsign_alt, hcomm, reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_dout.2.1, reg9 _ hd_dout.2.1, reg8, hs7_dout]
        congr 1; ring

/-- Complete outcome of executing one main loop iteration from `LoopInv roleA isPos u v outBase s`. -/
def LoopStepResult (regs : MemoryRegions) (roleA isPos : Bool) (u v : Vec2) (outBase : Nat) (s : State) : Prop :=
  let c := stateCfg roleA isPos
  (∃ s', GuardedRunsLE regs image s s' 5 5 ∧ ExitInv roleA u outBase s' ∧
    |2 * u.dot v| ≤ 3 * u.norm)
  ∨
  (∃ (q : Int) (tc : Nat) (s' : State),
    GuardedRunsLE regs image s s' tc tc ∧ ExitInv roleA u outBase s' ∧
    u.norm ≤ (v.subMul (c.sgn * q) u).norm ∧
    |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
    ((q = 2 ∧ tc = 8  ∧ 3 * u.norm < c.sgn * (2 * u.dot v)) ∨
     (q = 3 ∧ tc = 11 ∧ 5 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 3 ∧ tc = 13 ∧ 6 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 4 ∧ tc = 16 ∧ 7 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 5 ∧ tc = 17 ∧ 9 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 6 ∧ tc = 17 ∧ 11 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 7 ∧ tc = 21 ∧ 13 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 8 ∧ tc = 21 ∧ 15 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 9 ∧ tc = 22 ∧ 17 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (10 ≤ q ∧ tc = 26 ∧ (2 * q - 1) * u.norm ≤ c.sgn * (2 * u.dot v))))
  ∨
  (∃ (s' : State),
    GuardedRunsLE regs image s s' 12 12 ∧
    ExitInv (!roleA) (v.subMul (c.sgn * 2) u) outBase s' ∧
    (v.subMul (c.sgn * 2) u).norm < u.norm ∧
    3 * u.norm < c.sgn * (2 * u.dot v) ∧
    c.sgn * (2 * u.dot (v.subMul (c.sgn * 2) u)) ≤ 0)
  ∨
  (∃ (q : Int) (nextPos : Bool) (tc : Nat) (s' : State),
    GuardedRunsLE regs image s s' tc tc ∧
    LoopInv (!roleA) nextPos (v.subMul (c.sgn * q) u) u outBase s' ∧
    (v.subMul (c.sgn * q) u).norm < u.norm ∧
    |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
    (if nextPos == isPos then 0 ≤ c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u))
     else c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u)) < 0) ∧
    (q = 2 → 1 ≤ c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u))) ∧
    (q = 2 → 4 * u.norm < c.sgn * (2 * u.dot v) ∧ c.sgn * (2 * u.dot v) < 5 * u.norm) ∧
    (q = 3 → 5 * u.norm ≤ c.sgn * (2 * u.dot v) ∧ c.sgn * (2 * u.dot v) < 7 * u.norm) ∧
    (4 ≤ q → 7 * u.norm ≤ c.sgn * (2 * u.dot v)) ∧
    ((q = 2 ∧ nextPos = isPos  ∧ tc = 11) ∨
     (q = 3 ∧ nextPos = !isPos ∧ tc = 14) ∨
     (q = 3 ∧ nextPos = isPos  ∧ tc = 17) ∨
     (q = 4 ∧ nextPos = !isPos ∧ tc = 19) ∨
     (q = 4 ∧ nextPos = isPos  ∧ tc = 21) ∨
     (q = 5 ∧ nextPos = !isPos ∧ tc = 21) ∨
     (q = 5 ∧ nextPos = isPos  ∧ tc = 23) ∨
     (q = 6 ∧ nextPos = isPos  ∧ tc = 22) ∨
     (q = 6 ∧ nextPos = !isPos ∧ tc = 24) ∨
     (q = 7 ∧ nextPos = !isPos ∧ tc = 25) ∨
     (q = 7 ∧ nextPos = isPos  ∧ tc = 27) ∨
     (q = 8 ∧ nextPos = !isPos ∧ tc = 24) ∨
     (q = 8 ∧ nextPos = isPos  ∧ tc = 26) ∨
     (q = 9 ∧ nextPos = !isPos ∧ tc = 26) ∨
     (q = 9 ∧ nextPos = isPos  ∧ tc = 28) ∨
     (10 ≤ q ∧ nextPos = !isPos ∧ tc = 31) ∨
     (10 ≤ q ∧ nextPos = isPos  ∧ tc = 33)))

/-- Execute one iteration of the 4-state binary-split SWAR Gauss loop (`Fast219`)! -/
theorem step_loop_one {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat} {s : State}
    (hinv : LoopInv roleA isPos u v outBase s)
    (hnu1 : 1 ≤ u.norm) (hlt_uv : u.norm < v.norm) (hnv_lt : v.norm < 2^35)
    (hd2_nn : 0 ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_nv : (stateCfg roleA isPos).sgn * (2 * u.dot v) ≤ v.norm) :
    LoopStepResult regs roleA isPos u v outBase s := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set m := c.idxMain
  have hm_lt : m < 650 := by cases roleA <;> cases isPos <;> decide
  have hg3_lt : c.idxG3 < 700 := by cases roleA <;> cases isPos <;> decide
  have hexu_lt : c.idxExitU < 700 := by cases roleA <;> cases isPos <;> decide
  have hexv_lt : c.idxExitV < 700 := by cases roleA <;> cases isPos <;> decide
  have hsame_lt : c.idxSame < 700 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_main roleA isPos
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_slli regs (instr_of_mem hc m (.SLLI .x28 c.nuReg 2) (by simp [mainInstrs, c, m])) hinv.pc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (instr_of_mem hc (m + 1) (.SUB c.doutReg c.dinReg .x28) (by simp [mainInstrs, c, m])) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, reg3⟩ := run_bge regs (instr_of_mem hc (m + 2) (.BGE c.doutReg c.nuReg (off13 (m + 2) c.idxG3)) (by simp [mainInstrs, c, m])) pc2 (by omega) hg3_lt
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x29 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by
    rw [hx28_1, hinv.nu, ofInt_slli]; congr 1; norm_num; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by
    rw [hdout_2, reg1 _ hd_din.1, hinv.d2, hv28_1, ofInt_sub]
  have hs2_nu : s2.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg2 _ hd_nu.2.2.1, reg1 _ hd_nu.1, hinv.nu]
  have h63 : (4 : Int) * 2^35 + 2^35 < 2^63 := by norm_num
  have hslt_g3 : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true ↔ d2 < 5 * u.norm := by
    rw [hvdout_2, hs2_nu, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r03 : GuardedRunsLE regs image s s3 3 3 := ((r1.thenDo r2).thenDo r3).weaken (by omega) (by omega)
  by_cases hge5 : 5 * u.norm ≤ d2
  · have hnot : ¬ (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := by rw [hslt_g3]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc3
    have hg3 := step_g3_all (regs := regs) (roleA := roleA) (isPos := isPos) (u := u) (v := v) (outBase := outBase)
      pc3
      (by rw [reg3, reg2 _ hd_a1.2.2.1, reg1 _ hd_a1.1]; exact hinv.a1)
      (by rw [reg3, reg2 _ hd_u.2.2.1, reg1 _ hd_u.1]; exact hinv.up)
      (by rw [reg3, reg2 _ hd_v.2.2.1, reg1 _ hd_v.1]; exact hinv.vp)
      (by rw [reg3]; exact hs2_nu)
      (by rw [reg3, reg2 _ hd_nv.2.2, reg1 _ hd_nv.1]; exact hinv.nv)
      (by rw [reg3, reg2 _ hd_din.2.2.1, reg1 _ hd_din.1]; exact hinv.d2)
      (by rw [reg3, reg2 _ hd_dout.1.symm]; exact hv28_1)
      (by rw [reg3]; exact hvdout_2)
      hnu1 (by linarith) hnv_lt hge5 (by linarith)
    rcases hg3 with ⟨q, tc, s', rg3, hex, hge, habs, hcases⟩ | ⟨q, np, tc, s', rg3, hinv', hlt', habs, hsign, hq3b, hq4b, hcases⟩
    · right; left
      refine ⟨q, 3 + tc, s', (r03.thenDo rg3).weaken (by omega) (by omega), hex, hge, habs, ?_⟩
      rcases hcases with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ |
        ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨hq10, rfl, h1⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, h1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq10, rfl, h1⟩))))))))
    · right; right; right
      have hq_ge3 : 3 ≤ q := by
        rcases hcases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
          ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
          ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq10, _, _⟩ | ⟨hq10, _, _⟩ <;> omega
      refine ⟨q, np, 3 + tc, s', (r03.thenDo rg3).weaken (by omega) (by omega), hinv', hlt', habs, hsign,
        fun h => by omega, fun h => by omega, hq3b, hq4b, ?_⟩
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨hq10, rfl, rfl⟩ | ⟨hq10, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq10, rfl, rfl⟩)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq10, rfl, rfl⟩)))))))))))))))
  · have hlt5 : d2 < 5 * u.norm := by omega
    have hslt : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := hslt_g3.mpr hlt5
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc3
    obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_add regs (instr_of_mem hc (m + 3) (.ADD .x29 c.doutReg c.nuReg) (by simp [mainInstrs, c, m])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, reg5⟩ := run_bge regs (instr_of_mem hc (m + 4) (.BGE .x0 .x29 (off13 (m + 4) c.idxExitU)) (by simp [mainInstrs, c, m])) pc4 (by omega) hexu_lt
    have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (d2 - 3 * u.norm) := by
      rw [hx29_4, reg3, reg3, hvdout_2, hs2_nu, ofInt_add]; congr 1; ring
    have hslt_ex : (s4.getReg .x0).slt (s4.getReg .x29) = true ↔ 3 * u.norm < d2 := by
      rw [show s4.getReg .x0 = BitVec.ofInt 64 0 from rfl, hv29_4,
        ofInt_slt_iff (by norm_num) (by norm_num) (by linarith) (by linarith)]; omega
    have r05 : GuardedRunsLE regs image s s5 5 5 := ((r03.thenDo r4).thenDo r5).weaken (by omega) (by omega)
    by_cases hle3 : d2 ≤ 3 * u.norm
    · left
      have hnot : ¬ (s4.getReg .x0).slt (s4.getReg .x29) = true := by rw [hslt_ex]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc5
      have habs_le3 : |2 * u.dot v| ≤ 3 * u.norm := by
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        rw [show |2 * u.dot v| = |d2| by dsimp only [d2]; rw [abs_mul c.sgn, h1, one_mul], abs_of_nonneg hd2_nn]
        exact hle3
      refine ⟨s5, r05, ?_, habs_le3⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [pc5]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg5, reg4 _ hd_a1.2.1, reg3, reg2 _ hd_a1.2.2.1, reg1 _ hd_a1.1]; exact hinv.a1
      · cases roleA <;> cases isPos <;>
          (rw [reg5, reg4 _ (by decide), reg3, reg2 _ (by decide), reg1 _ (by decide)]; exact hinv.up)
    · have hgt3 : 3 * u.norm < d2 := by omega
      have hslt3 : (s4.getReg .x0).slt (s4.getReg .x29) = true := hslt_ex.mpr hgt3
      simp only [hslt3, not_true_eq_false, ↓reduceIte] at pc5
      obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (instr_of_mem hc (m + 5) (.ADD .x29 c.dinReg c.doutReg) (by simp [mainInstrs, c, m])) pc5 (by omega) (by decide)
      obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (instr_of_mem hc (m + 6) (.SUB c.nvReg c.nvReg .x29) (by simp [mainInstrs, c, m])) pc6 (by omega) hnvnz
      obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (instr_of_mem hc (m + 7) (.BGEU c.nvReg c.nuReg (off13 (m + 7) c.idxExitU)) (by simp [mainInstrs, c, m])) pc7 (by omega) hexu_lt
      set v' := v.subMul (c.sgn * 2) u
      have hsq : c.sgn ^ 2 = 1 := by cases roleA <;> cases isPos <;> decide
      have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 4 * u.norm := by dsimp only [v', d2]; rw [d2_subMul]; nlinarith
      have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
        constructor <;> linarith
      have hnv'_eq : v'.norm = v.norm - 2 * (d2 - 2 * u.norm) := by dsimp only [v', d2]; rw [Vec2.norm_subMul]; nlinarith
      have hnv'_le : v'.norm ≤ v.norm := by linarith
      have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (2 * (d2 - 2 * u.norm)) := by
        rw [hx29_6, reg5, reg5, reg4 _ hd_din.2.1, reg3, reg2 _ hd_din.2.2.1, reg1 _ hd_din.1,
          hinv.d2, reg4 _ hd_dout.2.1, reg3, hvdout_2, ofInt_add]; congr 1; ring
      have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [hnv_7, reg6 _ hd_nv.2.1, reg5, reg4 _ hd_nv.2.1, reg3, reg2 _ hd_nv.2.2, reg1 _ hd_nv.1,
          hinv.nv, hv29_6, ofInt_sub, hnv'_eq]
      have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg7 _ hd_nu.2.2.2, reg6 _ hd_nu.2.1, reg5, reg4 _ hd_nu.2.1, reg3, hs2_nu]
      have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg7 _ hd_a1.2.2.2, reg6 _ hd_a1.2.1, reg5, reg4 _ hd_a1.2.1, reg3, reg2 _ hd_a1.2.2.1, reg1 _ hd_a1.1, hinv.a1]
      have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg7 _ hd_u.2.2.2, reg6 _ hd_u.2.1, reg5, reg4 _ hd_u.2.1, reg3, reg2 _ hd_u.2.2.1, reg1 _ hd_u.1, hinv.up]
      have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg7 _ hd_v.2.2.2, reg6 _ hd_v.2.1, reg5, reg4 _ hd_v.2.1, reg3, reg2 _ hd_v.2.2.1, reg1 _ hd_v.1, hinv.vp]
      have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
        rw [reg7 _ hd_dout.2.2, reg6 _ hd_dout.2.1, reg5, reg4 _ hd_dout.2.1, reg3, hvdout_2, hd2'_eq]
      have r08 : GuardedRunsLE regs image s s8 8 8 := (((r05.thenDo r6).thenDo r7).thenDo r8).weaken (by omega) (by omega)
      have h64 : (2^35 : Int) < 2^64 := by norm_num
      have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
        rw [hvnv_7, hs7_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
      by_cases hdone : u.norm ≤ v'.norm
      · right; left
        have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
        refine ⟨2, 8, s8, r08, ?_, hdone, hd2'_abs, Or.inl ⟨rfl, rfl, hgt3⟩⟩
        refine ⟨?_, by rw [reg8]; exact hs7_a1, ?_⟩
        · rw [pc8]; congr 1; cases roleA <;> cases isPos <;> rfl
        · rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u
      · have hlt : v'.norm < u.norm := by omega
        have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hlt
        simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
        obtain ⟨s9, r9, pc9, hx29_9, reg9⟩ := run_slli regs (instr_of_mem hc (m + 8) (.SLLI .x29 c.uReg 1) (by simp [mainInstrs, c, m])) pc8 (by omega) (by decide)
        obtain ⟨s10, r10, pc10, hv_10, reg10⟩ := run_vop regs (instr_of_mem hc (m + 9) (c.vop c.vReg c.vReg .x29) (by simp [mainInstrs, c, m])) pc9 (by omega) hvnz
        obtain ⟨s11, r11, pc11, reg11⟩ := run_blt regs (instr_of_mem hc (m + 10) (.BLT .x0 c.doutReg (off13 (m + 10) c.idxSame)) (by simp [mainInstrs, c, m])) pc10 (by omega) hsame_lt
        have hs10_a1 : s10.getReg .x11 = BitVec.ofNat 64 outBase := by
          rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_a1.2.1, reg8, hs7_a1]
        have hs10_u : s10.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
          rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_u.2.1, reg8, hs7_u]
        have hs10_nu : s10.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
          rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_nu.2.1, reg8, hs7_nu]
        have hs10_nv : s10.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
          rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_nv.2.1, reg8, hvnv_7]
        have hs10_dout : s10.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
          rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_dout.2.1, reg8, hs7_dout]
        have hs10_v : s10.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
          rw [hv_10, reg9 _ hd_v.2.1, reg8, hs7_v, hx29_9, reg8, hs7_u, ofInt_slli,
            show ((2 ^ (1 : BitVec 6).toNat : Nat) : Int) = 2 by decide, mul_comm (pack u) 2]
          exact vop_pack c u v 2
        have r011 : GuardedRunsLE regs image s s11 11 11 :=
          (((r08.thenDo r9).thenDo r10).thenDo r11).weaken (by omega) (by omega)
        have hslt_q2 : (s10.getReg .x0).slt (s10.getReg c.doutReg) = true ↔ 0 < c.sgn * (2 * u.dot v') := by
          rw [show s10.getReg .x0 = BitVec.ofInt 64 0 from rfl, hs10_dout]
          have hlo : -(2^63 : Int) ≤ c.sgn * (2 * u.dot v') := by linarith [(abs_le.mp hd2'_abs).1, (abs_le.mp hd2'_abs).2, hd2'_eq]
          have hhi : c.sgn * (2 * u.dot v') < 2^63 := by linarith [(abs_le.mp hd2'_abs).1, (abs_le.mp hd2'_abs).2, hd2'_eq]
          exact ofInt_slt_iff (by norm_num) (by norm_num) hlo hhi
        have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
        by_cases hpos : 0 < c.sgn * (2 * u.dot v')
        · right; right; right
          have hbr : (s10.getReg .x0).slt (s10.getReg c.doutReg) = true := hslt_q2.mpr hpos
          simp only [hbr, ↓reduceIte] at pc11
          refine ⟨2, isPos, 11, s11, r011, ?_, hlt, hd2'_abs, by cases isPos <;> simp <;> linarith,
            fun _ => by dsimp only [c, v'] at hpos; omega, fun _ => ⟨by linarith, hlt5⟩, fun h => by omega, fun h => by omega, Or.inl ⟨rfl, rfl, rfl⟩⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [pc11]; congr 1; cases roleA <;> cases isPos <;> rfl
          · rw [reg11]; exact hs10_a1
          · rw [reg11]; cases roleA <;> cases isPos <;> exact hs10_v
          · rw [reg11]; cases roleA <;> cases isPos <;> exact hs10_u
          · rw [reg11]; cases roleA <;> cases isPos <;> exact hs10_nv
          · rw [reg11]; cases roleA <;> cases isPos <;> exact hs10_nu
          · rw [reg11]
            have hsign_same : (stateCfg (!roleA) isPos).sgn = c.sgn := by cases roleA <;> cases isPos <;> rfl
            have hreg_eq : (stateCfg (!roleA) isPos).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
            rw [hreg_eq, hsign_same, hcomm, hs10_dout]
        · right; right; left
          have hbr : ¬ (s10.getReg .x0).slt (s10.getReg c.doutReg) = true := by rw [hslt_q2]; exact hpos
          simp only [hbr, ↓reduceIte] at pc11
          obtain ⟨s12, r12, pc12, reg12⟩ := run_jal0 regs (instr_of_mem hc (m + 11) (.JAL .x0 (off21 (m + 11) c.idxExitV)) (by simp [mainInstrs, c, m])) pc11 (by omega) hexv_lt
          refine ⟨s12, (r011.thenDo r12).weaken (by omega) (by omega), ?_, hlt, hgt3, by dsimp only [c, v'] at hpos; omega⟩
          refine ⟨?_, by rw [reg12, reg11]; exact hs10_a1, ?_⟩
          · rw [pc12]; congr 1; cases roleA <;> cases isPos <;> rfl
          · rw [reg12, reg11]; cases roleA <;> cases isPos <;> exact hs10_v

end HermiteSVP.Fast219
