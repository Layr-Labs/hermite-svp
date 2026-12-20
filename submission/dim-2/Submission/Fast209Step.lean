import Submission.Fast209StepCold

namespace HermiteSVP.Fast209

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

/-- `q = 5` block (`9*nu ≤ d2 < 11*nu`), entered at `pcOf c.idxQ5` with 5 cycles spent from `ge6`. -/
private theorem step_q5 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 5 5)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxQ5)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 5 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 6 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 9 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 11 * u.norm) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxQ5
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_q5 roleA isPos
  obtain ⟨s1, r1, pc1, hx31_1, reg1⟩ := run_slli regs (instr_of_mem hc g (.SLLI .x31 .x29 2) (by simp [q5Part, c, g])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hx31_2, reg2⟩ := run_add regs (instr_of_mem hc (g + 1) (.ADD .x31 .x31 .x29) (by simp [q5Part, c, g])) pc1 (by omega) (by decide)
  obtain ⟨s3, r3, pc3, hnv_3, reg3⟩ := run_sub regs (instr_of_mem hc (g + 2) (.SUB c.nvReg c.nvReg .x31) (by simp [q5Part, c, g])) pc2 (by omega) hnvnz
  obtain ⟨s4, r4, pc4, reg4⟩ := run_bgeu regs (instr_of_mem hc (g + 3) (.BGEU c.nvReg c.nuReg (off13 (g + 3) c.idxExitU)) (by simp [q5Part, c, g])) pc3 (by omega) hexu
  have hd_u : c.uReg ≠ .x31 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x31 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x31 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x31 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x31 ∧ c.doutReg ≠ c.nvReg ∧ c.doutReg ≠ c.vReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x31 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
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
  have hv31_1 : s1.getReg .x31 = BitVec.ofInt 64 (4 * (d2 - 5 * u.norm)) := by
    rw [hx31_1, hx29, ofInt_slli]; congr 1; norm_num; ring
  have hv31_2 : s2.getReg .x31 = BitVec.ofInt 64 (5 * (d2 - 5 * u.norm)) := by
    rw [hx31_2, hv31_1, reg1 _ (by decide), hx29, ofInt_add]; congr 1; ring
  have hvnv_3 : s3.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_3, reg2 _ hd_nv.1, reg1 _ hd_nv.1, hnv, hv31_2, ofInt_sub, hnv'_eq]
  have hs3_nu : s3.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg3 _ hd_nu.2.2, reg2 _ hd_nu.1, reg1 _ hd_nu.1, hnu]
  have hs3_a1 : s3.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg3 _ hd_a1.2.2, reg2 _ hd_a1.1, reg1 _ hd_a1.1, ha1]
  have hs3_u : s3.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg3 _ hd_u.2.2, reg2 _ hd_u.1, reg1 _ hd_u.1, hu]
  have hs3_v : s3.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
    rw [reg3 _ hd_v.2.2, reg2 _ hd_v.1, reg1 _ hd_v.1, hv]
  have r04 : GuardedRunsLE regs image s0 s4 9 9 :=
    (rpre.thenDo (((r1.thenDo r2).thenDo r3).thenDo r4)).weaken (by omega) (by omega)
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hult_iff : (s3.getReg c.nvReg).ult (s3.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hvnv_3, hs3_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    have hnot : ¬ (s3.getReg c.nvReg).ult (s3.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc4
    refine ⟨5, 9, s4, r04, ?_, hdone, hd2'_abs,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩))⟩
    refine ⟨?_, by rw [reg4]; exact hs3_a1, ?_⟩
    · rw [pc4]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg4]; cases roleA <;> cases isPos <;> exact hs3_u
  · right
    have hlt : v'.norm < u.norm := by omega
    have hult : (s3.getReg c.nvReg).ult (s3.getReg c.nuReg) = true := hult_iff.mpr hlt
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc4
    obtain ⟨s5, r5, pc5, hdout_5, reg5⟩ := run_sub regs (instr_of_mem hc (g + 4) (.SUB c.doutReg .x28 .x30) (by simp [q5Part, c, g])) pc4 (by omega) hdnz
    obtain ⟨s6, r6, pc6, hx31_6, reg6⟩ := run_slli regs (instr_of_mem hc (g + 5) (.SLLI .x31 c.uReg 2) (by simp [q5Part, c, g])) pc5 (by omega) (by decide)
    obtain ⟨s7, r7, pc7, hx31_7, reg7⟩ := run_add regs (instr_of_mem hc (g + 6) (.ADD .x31 .x31 c.uReg) (by simp [q5Part, c, g])) pc6 (by omega) (by decide)
    obtain ⟨s8, r8, pc8, hv_8, reg8⟩ := run_vop regs (instr_of_mem hc (g + 7) (c.vop c.vReg c.vReg .x31) (by simp [q5Part, c, g])) pc7 (by omega) hvnz
    have hvdout_5 : s5.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [hdout_5, reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2 _ (by decide), reg1 _ (by decide), hx28,
        reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2 _ (by decide), reg1 _ (by decide), hx30, ofInt_sub, hd2'_eq]
      congr 1; ring
    have hs8_a1 : s8.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_a1.1, reg6 _ hd_a1.1, reg5 _ hd_a1.2.1, reg4, hs3_a1]
    have hs8_u : s8.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_u.1, reg6 _ hd_u.1, reg5 _ hd_u.2.1, reg4, hs3_u]
    have hs8_nu : s8.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_nu.1, reg6 _ hd_nu.1, reg5 _ hd_nu.2.1, reg4, hs3_nu]
    have hs8_nv : s8.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_nv.1, reg6 _ hd_nv.1, reg5 _ hd_nv.2, reg4, hvnv_3]
    have hs8_dout : s8.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [reg8 _ hd_dout.2.2, reg7 _ hd_dout.1, reg6 _ hd_dout.1, hvdout_5]
    have hs8_v : s8.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
      have hv7 : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg7 _ hd_v.1, reg6 _ hd_v.1, reg5 _ hd_v.2.1, reg4, hs3_v]
      have hx31' : s7.getReg .x31 = BitVec.ofInt 64 (5 * pack u) := by
        rw [hx31_7, hx31_6, reg6 _ hd_u.1, reg5 _ hd_u.2.1, reg4, hs3_u, ofInt_slli, ofInt_add]; congr 1; norm_num; ring
      rw [hv_8, hv7, hx31']; exact vop_pack c u v 5
    have r08 : GuardedRunsLE regs image s0 s8 13 13 :=
      ((((r04.thenDo r5).thenDo r6).thenDo r7).thenDo r8).weaken (by omega) (by omega)
    have h62 : (2^35 : Int) < 2^62 := by norm_num
    obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 5) (by omega)
      (instr_of_mem hc (g + 8) (.BLT .x0 c.doutReg (off13 (g + 8) c.idxAlt)) (by simp [q5Part, c, g]))
      (instr_of_mem hc (g + 9) (.SUB c.doutReg .x0 c.doutReg) (by simp [q5Part, c, g]))
      (instr_of_mem hc (g + 10) (.JAL .x0 (off21 (g + 10) c.idxSame)) (by simp [q5Part, c, g]))
      pc8 hs8_a1 hs8_u hs8_v hs8_nu hs8_nv hs8_dout (by linarith)
    by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
    · obtain ⟨s9, r9, hinv⟩ := halt hneg
      refine ⟨5, !isPos, 14, s9, (r08.thenDo r9).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
    · obtain ⟨s9, r9, hinv⟩ := hsame hneg
      refine ⟨5, isPos, 16, s9, (r08.thenDo r9).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩

/-- `ge7` block (`7*nu ≤ d2`: dispatch `ge11`, `q5`, or execute `q = 4`), entered at `pcOf c.idxGe7` with 2 cycles spent from `ge6`. -/
private theorem step_ge7 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 2 2)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxGe7)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 5 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 6 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 4 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 7 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxGe7
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hg11 : c.idxGe11 < 950 := by cases roleA <;> cases isPos <;> decide
  have hq5 : c.idxQ5 < 950 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_ge7 roleA isPos
  obtain ⟨s1, r1, pc1, hx31_1, reg1⟩ := run_add regs (instr_of_mem hc g (.ADD .x31 .x28 c.nuReg) (by simp [ge7Part, c, g])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (instr_of_mem hc (g + 1) (.BGE .x30 .x31 (off13 (g + 1) c.idxGe11)) (by simp [ge7Part, c, g])) pc1 (by omega) hg11
  have hv31_1 : s1.getReg .x31 = BitVec.ofInt 64 (5 * u.norm) := by
    rw [hx31_1, hx28, hnu, ofInt_add]; congr 1; ring
  have hs1_x30 : s1.getReg .x30 = BitVec.ofInt 64 (d2 - 6 * u.norm) := by rw [reg1 _ (by decide), hx30]
  have h63 : (30 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hslt_11 : (s1.getReg .x30).slt (s1.getReg .x31) = true ↔ d2 < 11 * u.norm := by
    rw [hs1_x30, hv31_1, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r02 : GuardedRunsLE regs image s0 s2 4 4 := ((rpre.thenDo r1).thenDo r2).weaken (by omega) (by omega)
  by_cases hge11 : 11 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg .x30).slt (s1.getReg .x31) = true := by rw [hslt_11]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact step_ge11 r02 pc2
      (by rw [reg2, reg1 _ (by decide)]; exact ha1)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hu)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hv)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hnu)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hnv)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hd2)
      (by rw [reg2, reg1 _ (by decide)]; exact hx28)
      (by rw [reg2]; exact hs1_x30)
      (by rw [reg2]; exact hv31_1)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hdout)
      hnu1 hnu_lt hnv_lt hge11 hd2_lt
  · have hlt11 : d2 < 11 * u.norm := by omega
    have hslt1 : (s1.getReg .x30).slt (s1.getReg .x31) = true := hslt_11.mpr hlt11
    simp only [hslt1, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, reg3⟩ := run_bge regs (instr_of_mem hc (g + 2) (.BGE .x29 .x28 (off13 (g + 2) c.idxQ5)) (by simp [ge7Part, c, g])) pc2 (by omega) hq5
    have hs2_x29 : s2.getReg .x29 = BitVec.ofInt 64 (d2 - 5 * u.norm) := by rw [reg2, reg1 _ (by decide), hx29]
    have hs2_x28 : s2.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by rw [reg2, reg1 _ (by decide), hx28]
    have hslt_9 : (s2.getReg .x29).slt (s2.getReg .x28) = true ↔ d2 < 9 * u.norm := by
      rw [hs2_x29, hs2_x28, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
    have r03 : GuardedRunsLE regs image s0 s3 5 5 := (r02.thenDo r3).weaken (by omega) (by omega)
    by_cases hge9 : 9 * u.norm ≤ d2
    · have hnot : ¬ (s2.getReg .x29).slt (s2.getReg .x28) = true := by rw [hslt_9]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc3
      exact step_q5 r03 pc3
        (by rw [reg3, reg2, reg1 _ (by decide)]; exact ha1)
        (by rw [reg3, reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hu)
        (by rw [reg3, reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hv)
        (by rw [reg3, reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hnu)
        (by rw [reg3, reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hnv)
        (by rw [reg3]; exact hs2_x28) (by rw [reg3]; exact hs2_x29)
        (by rw [reg3, reg2]; exact hs1_x30) hnu1 hnu_lt hnv_lt hge9 hlt11
    · have hlt9 : d2 < 9 * u.norm := by omega
      have hslt2 : (s2.getReg .x29).slt (s2.getReg .x28) = true := hslt_9.mpr hlt9
      simp only [hslt2, not_true_eq_false, ↓reduceIte] at pc3
      obtain ⟨s4, r4, pc4, hx31_4, reg4⟩ := run_slli regs (instr_of_mem hc (g + 3) (.SLLI .x31 c.doutReg 2) (by simp [ge7Part, c, g])) pc3 (by omega) (by decide)
      obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (instr_of_mem hc (g + 4) (.SUB c.nvReg c.nvReg .x31) (by simp [ge7Part, c, g])) pc4 (by omega) hnvnz
      obtain ⟨s6, r6, pc6, reg6⟩ := run_bgeu regs (instr_of_mem hc (g + 5) (.BGEU c.nvReg c.nuReg (off13 (g + 5) c.idxExitU)) (by simp [ge7Part, c, g])) pc5 (by omega) hexu
      have hd_u : c.uReg ≠ .x30 ∧ c.uReg ≠ .x31 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_v : c.vReg ≠ .x30 ∧ c.vReg ≠ .x31 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_nu : c.nuReg ≠ .x30 ∧ c.nuReg ≠ .x31 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_nv : c.nvReg ≠ .x30 ∧ c.nvReg ≠ .x31 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
      have hd_dout : c.doutReg ≠ .x30 ∧ c.doutReg ≠ .x31 ∧ c.doutReg ≠ c.nvReg ∧ c.doutReg ≠ c.vReg := by cases roleA <;> cases isPos <;> decide
      have hd_a1 : Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ Reg.x31 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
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
      have hv31_4 : s4.getReg .x31 = BitVec.ofInt 64 (4 * (d2 - 4 * u.norm)) := by
        rw [hx31_4, reg3, reg2, reg1 _ hd_dout.2.1, hdout, ofInt_slli]; congr 1; norm_num; ring
      have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [hnv_5, reg4 _ hd_nv.2.1, reg3, reg2, reg1 _ hd_nv.2.1, hnv, hv31_4, ofInt_sub, hnv'_eq]
      have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg5 _ hd_nu.2.2.2, reg4 _ hd_nu.2.1, reg3, reg2, reg1 _ hd_nu.2.1, hnu]
      have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg5 _ hd_a1.2.2.2, reg4 _ hd_a1.2.1, reg3, reg2, reg1 _ hd_a1.2.1, ha1]
      have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg5 _ hd_u.2.2.2, reg4 _ hd_u.2.1, reg3, reg2, reg1 _ hd_u.2.1, hu]
      have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg5 _ hd_v.2.2.2, reg4 _ hd_v.2.1, reg3, reg2, reg1 _ hd_v.2.1, hv]
      have r06 : GuardedRunsLE regs image s0 s6 8 8 :=
        (r03.thenDo ((r4.thenDo r5).thenDo r6)).weaken (by omega) (by omega)
      have h64 : (2^35 : Int) < 2^64 := by norm_num
      have hult_iff : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
        rw [hvnv_5, hs5_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
      by_cases hdone : u.norm ≤ v'.norm
      · left
        have hnot : ¬ (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := by rw [hult_iff]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc6
        refine ⟨4, 8, s6, r06, ?_, hdone, hd2'_abs, Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩)⟩
        refine ⟨?_, by rw [reg6]; exact hs5_a1, ?_⟩
        · rw [pc6]; congr 1; cases roleA <;> cases isPos <;> rfl
        · rw [reg6]; cases roleA <;> cases isPos <;> exact hs5_u
      · right
        have hlt : v'.norm < u.norm := by omega
        have hult : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := hult_iff.mpr hlt
        simp only [hult, not_true_eq_false, ↓reduceIte] at pc6
        obtain ⟨s7, r7, pc7, hdout_7, reg7⟩ := run_sub regs (instr_of_mem hc (g + 6) (.SUB c.doutReg .x28 c.doutReg) (by simp [ge7Part, c, g])) pc6 (by omega) hdnz
        obtain ⟨s8, r8, pc8, hx30_8, reg8⟩ := run_slli regs (instr_of_mem hc (g + 7) (.SLLI .x30 c.uReg 2) (by simp [ge7Part, c, g])) pc7 (by omega) (by decide)
        obtain ⟨s9, r9, pc9, hv_9, reg9⟩ := run_vop regs (instr_of_mem hc (g + 8) (c.vop c.vReg c.vReg .x30) (by simp [ge7Part, c, g])) pc8 (by omega) hvnz
        have hvdout_7 : s7.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
          rw [hdout_7, reg6, reg5 _ (by cases roleA <;> cases isPos <;> decide), reg4 _ (by decide), reg3, hs2_x28,
            reg6, reg5 _ hd_dout.2.2.1, reg4 _ hd_dout.2.1, reg3, reg2, reg1 _ hd_dout.2.1, hdout, ofInt_sub, hd2'_eq]
          congr 1; ring
        have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by
          rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_a1.1, reg7 _ hd_a1.2.2.1, reg6, hs5_a1]
        have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
          rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_u.1, reg7 _ hd_u.2.2.1, reg6, hs5_u]
        have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
          rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nu.1, reg7 _ hd_nu.2.2.1, reg6, hs5_nu]
        have hs9_nv : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
          rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nv.1, reg7 _ hd_nv.2.2, reg6, hvnv_5]
        have hs9_dout : s9.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
          rw [reg9 _ hd_dout.2.2.2, reg8 _ hd_dout.1, hvdout_7]
        have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
          have hv8 : s8.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
            rw [reg8 _ hd_v.1, reg7 _ hd_v.2.2.1, reg6, hs5_v]
          have hx30' : s8.getReg .x30 = BitVec.ofInt 64 (4 * pack u) := by
            rw [hx30_8, reg7 _ hd_u.2.2.1, reg6, hs5_u, ofInt_slli]; congr 1; norm_num; ring
          rw [hv_9, hv8, hx30']; exact vop_pack c u v 4
        have r09 : GuardedRunsLE regs image s0 s9 11 11 :=
          (((r06.thenDo r7).thenDo r8).thenDo r9).weaken (by omega) (by omega)
        have h62 : (2^35 : Int) < 2^62 := by norm_num
        obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 4) (by omega)
          (instr_of_mem hc (g + 9) (.BLT .x0 c.doutReg (off13 (g + 9) c.idxAlt)) (by simp [ge7Part, c, g]))
          (instr_of_mem hc (g + 10) (.SUB c.doutReg .x0 c.doutReg) (by simp [ge7Part, c, g]))
          (instr_of_mem hc (g + 11) (.JAL .x0 (off21 (g + 11) c.idxSame)) (by simp [ge7Part, c, g]))
          pc9 hs9_a1 hs9_u hs9_v hs9_nu hs9_nv hs9_dout (by linarith)
        by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
        · obtain ⟨s10, r10, hinv⟩ := halt hneg
          refine ⟨4, !isPos, 12, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
            by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
            Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        · obtain ⟨s10, r10, hinv⟩ := hsame hneg
          refine ⟨4, isPos, 14, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
            by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩

/-- `ge6` entry (`6*nu ≤ d2`: dispatch `ge7` or execute `q = 3 same` via speculative `BLTU`), shared by main loop (+5 cyc) and `R0` (+9 cyc)! -/
theorem step_ge6 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s : State}
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxGe6)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 5 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 4 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 6 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    Ge6Result regs roleA isPos u v outBase s := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxGe6
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hg7 : c.idxGe7 < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_ge6 roleA isPos
  obtain ⟨s1, r1, pc1, hx30_1, reg1⟩ := run_sub regs (instr_of_mem hc g (.SUB .x30 .x29 c.nuReg) (by simp [ge6Part, c, g])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (instr_of_mem hc (g + 1) (.BGE .x30 c.nuReg (off13 (g + 1) c.idxGe7)) (by simp [ge6Part, c, g])) pc1 (by omega) hg7
  have hv30_1 : s1.getReg .x30 = BitVec.ofInt 64 (d2 - 6 * u.norm) := by
    rw [hx30_1, hx29, hnu, ofInt_sub]; congr 1; ring
  have hs1_nu : s1.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg1 _ (by cases roleA <;> cases isPos <;> decide), hnu]
  have h63 : (30 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hslt_7 : (s1.getReg .x30).slt (s1.getReg c.nuReg) = true ↔ d2 < 7 * u.norm := by
    rw [hv30_1, hs1_nu, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r02 : GuardedRunsLE regs image s s2 2 2 := (r1.thenDo r2).weaken (by omega) (by omega)
  by_cases hge7 : 7 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg .x30).slt (s1.getReg c.nuReg) = true := by rw [hslt_7]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact step_ge7 r02 pc2
      (by rw [reg2, reg1 _ (by decide)]; exact ha1)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hu)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hv)
      (by rw [reg2]; exact hs1_nu)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hnv)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hd2)
      (by rw [reg2, reg1 _ (by decide)]; exact hx28)
      (by rw [reg2, reg1 _ (by decide)]; exact hx29)
      (by rw [reg2]; exact hv30_1)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hdout)
      hnu1 hnu_lt hnv_lt hge7 hd2_lt
  · have hlt7 : d2 < 7 * u.norm := by omega
    have hslt : (s1.getReg .x30).slt (s1.getReg c.nuReg) = true := hslt_7.mpr hlt7
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_add regs (instr_of_mem hc (g + 2) (.ADD .x28 c.doutReg .x29) (by simp [ge6Part, c, g])) pc2 (by omega) (by decide)
    obtain ⟨s4, r4, pc4, hx28_4, reg4⟩ := run_add regs (instr_of_mem hc (g + 3) (.ADD .x28 .x28 c.dinReg) (by simp [ge6Part, c, g])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (instr_of_mem hc (g + 4) (.SUB c.nvReg c.nvReg .x28) (by simp [ge6Part, c, g])) pc4 (by omega) hnvnz
    obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_slli regs (instr_of_mem hc (g + 5) (.SLLI .x29 c.uReg 1) (by simp [ge6Part, c, g])) pc5 (by omega) (by decide)
    obtain ⟨s7, r7, pc7, hx29_7, reg7⟩ := run_add regs (instr_of_mem hc (g + 6) (.ADD .x29 .x29 c.uReg) (by simp [ge6Part, c, g])) pc6 (by omega) (by decide)
    obtain ⟨s8, r8, pc8, hv_8, reg8⟩ := run_vop regs (instr_of_mem hc (g + 7) (c.vop c.vReg c.vReg .x29) (by simp [ge6Part, c, g])) pc7 (by omega) hvnz
    obtain ⟨s9, r9, pc9, hdout_9, reg9⟩ := run_addi regs (instr_of_mem hc (g + 8) (.ADDI c.doutReg .x30 0#12) (by simp [ge6Part, c, g])) pc8 (by omega) hdnz
    have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x30 ∧ c.uReg ≠ c.nvReg ∧ c.uReg ≠ c.vReg ∧ c.uReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
    have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x30 ∧ c.vReg ≠ c.nvReg ∧ c.vReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
    have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x30 ∧ c.nuReg ≠ c.nvReg ∧ c.nuReg ≠ c.vReg ∧ c.nuReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
    have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x30 ∧ c.nvReg ≠ c.vReg ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
    have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ c.nvReg ∧ Reg.x11 ≠ c.vReg ∧ Reg.x11 ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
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
    have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 (2 * d2 - 9 * u.norm) := by
      rw [hx28_3, reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide), hdout, reg2, reg1 _ (by decide), hx29, ofInt_add]; congr 1; ring
    have hv28_4 : s4.getReg .x28 = BitVec.ofInt 64 (3 * (d2 - 3 * u.norm)) := by
      rw [hx28_4, hv28_3, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide), hd2, ofInt_add]; congr 1; ring
    have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_5, reg4 _ hd_nv.1, reg3 _ hd_nv.1, reg2, reg1 _ hd_nv.2.2.1, hnv, hv28_4, ofInt_sub, hnv'_eq]
    have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg5 _ hd_u.2.2.2.1, reg4 _ hd_u.1, reg3 _ hd_u.1, reg2, reg1 _ hd_u.2.2.1, hu]
    have hv_8' : s8.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
      have hv7 : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg7 _ hd_v.2.1, reg6 _ hd_v.2.1, reg5 _ hd_v.2.2.2.1, reg4 _ hd_v.1, reg3 _ hd_v.1, reg2, reg1 _ hd_v.2.2.1, hv]
      have hx29' : s7.getReg .x29 = BitVec.ofInt 64 (3 * pack u) := by
        rw [hx29_7, hx29_6, reg6 _ hd_u.2.1, hs5_u, ofInt_slli, ofInt_add]; congr 1; norm_num; ring
      rw [hv_8, hv7, hx29']; exact vop_pack c u v 3
    have hvdout_9 : s9.getReg c.doutReg = BitVec.ofInt 64 ((stateCfg (!roleA) isPos).sgn * (2 * u.dot v')) := by
      have hsign_same : (stateCfg (!roleA) isPos).sgn = c.sgn := by cases roleA <;> cases isPos <;> rfl
      have hse0 : signExtend12 0#12 = 0#64 := by decide
      rw [hdout_9, hse0, BitVec.add_zero, reg8 _ hd_v.2.2.1.symm, reg7 _ (by decide), reg6 _ (by decide),
        reg5 _ hd_nv.2.2.1.symm, reg4 _ (by decide), reg3 _ (by decide), reg2, hv30_1, hsign_same, hd2'_eq]
    have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg9 _ hd_a1.2.2.2.2.2, reg8 _ hd_a1.2.2.2.2.1, reg7 _ hd_a1.2.1, reg6 _ hd_a1.2.1, reg5 _ hd_a1.2.2.2.1, reg4 _ hd_a1.1, reg3 _ hd_a1.1, reg2, reg1 _ hd_a1.2.2.1, ha1]
    have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg9 _ hd_u.2.2.2.2.2, reg8 _ hd_u.2.2.2.2.1, reg7 _ hd_u.2.1, reg6 _ hd_u.2.1, hs5_u]
    have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v') := by rw [reg9 _ hd_v.2.2.2.2, hv_8']
    have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg9 _ hd_nu.2.2.2.2.2, reg8 _ hd_nu.2.2.2.2.1, reg7 _ hd_nu.2.1, reg6 _ hd_nu.2.1, reg5 _ hd_nu.2.2.2.1, reg4 _ hd_nu.1, reg3 _ hd_nu.1, reg2, hs1_nu]
    have hs9_nv : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [reg9 _ hd_nv.2.2.2.2, reg8 _ hd_nv.2.2.2.1, reg7 _ hd_nv.2.1, reg6 _ hd_nv.2.1, hvnv_5]
    have r09 : GuardedRunsLE regs image s s9 9 9 :=
      (r02.thenDo ((((((r3.thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9)).weaken (by omega) (by omega)
    have hbeq : (isPos == isPos) = true := by cases isPos <;> decide
    obtain ⟨hcont, hexit⟩ := finish_spec_bltu (roleA := roleA) (isPos := isPos) (nextPos := isPos) (q := 3) (idx := g + 9) (by omega)
      (by simp only [hbeq, ↓reduceIte]; exact instr_of_mem hc (g + 9) (.BLTU c.nvReg c.nuReg (off13 (g + 9) c.idxSame)) (by simp [ge6Part, c, g]))
      (instr_of_mem hc (g + 10) (.JAL .x0 (off21 (g + 10) c.idxExitU)) (by simp [ge6Part, c, g]))
      pc9 hs9_a1 hs9_u hs9_v hs9_nu hs9_nv hvdout_9 hnu_lt (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · left
      obtain ⟨s10, r10, hex⟩ := hexit hdone
      refine ⟨3, 11, s10, (r09.thenDo r10).weaken (by omega) (by omega), hex, hdone, hd2'_abs,
        Or.inl ⟨rfl, rfl, hd2_ge⟩⟩
    · right
      have hlt : v'.norm < u.norm := by omega
      obtain ⟨s10, r10, hinv⟩ := hcont hlt
      refine ⟨3, isPos, 10, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun _ => ⟨hd2_ge, hlt7⟩, fun h => by omega,
        Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- `q = 3 alt` entry (`5*nu ≤ d2 < 6*nu`, speculative `BLTU`), shared by BOTH main loop (+5 cyc -> 13/14) and `R0` (+8 cyc -> 16/17)! -/
theorem step_q3a {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s : State}
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxQ3a)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 5 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 4 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 5 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 6 * u.norm) :
    let c := stateCfg roleA isPos
    let v' := v.subMul (c.sgn * 3) u
    (∃ s', GuardedRunsLE regs image s s' 9 9 ∧ ExitInv roleA u outBase s' ∧
      u.norm ≤ v'.norm ∧ |2 * u.dot v'| ≤ u.norm ∧ 2 ≤ u.norm) ∨
    (∃ s', GuardedRunsLE regs image s s' 8 8 ∧ LoopInv (!roleA) (!isPos) v' u outBase s' ∧
      v'.norm < u.norm ∧ |2 * u.dot v'| ≤ u.norm ∧ c.sgn * (2 * u.dot v') < 0) := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set m := c.idxMain
  have hm : m < 920 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_hot roleA isPos
  have hpc' : s.pc = pcOf (m + 12) := hpc
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_add regs (instr_of_mem hc (m + 12) (.ADD .x28 c.doutReg .x29) (by simp [hotPart, c, m])) hpc' (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (instr_of_mem hc (m + 13) (.SUB c.doutReg c.nuReg .x29) (by simp [hotPart, c, m])) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_add regs (instr_of_mem hc (m + 14) (.ADD .x28 .x28 c.dinReg) (by simp [hotPart, c, m])) pc2 (by omega) (by decide)
  obtain ⟨s4, r4, pc4, hnv_4, reg4⟩ := run_sub regs (instr_of_mem hc (m + 15) (.SUB c.nvReg c.nvReg .x28) (by simp [hotPart, c, m])) pc3 (by omega) hnvnz
  obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_slli regs (instr_of_mem hc (m + 16) (.SLLI .x29 c.uReg 1) (by simp [hotPart, c, m])) pc4 (by omega) (by decide)
  obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (instr_of_mem hc (m + 17) (.ADD .x29 .x29 c.uReg) (by simp [hotPart, c, m])) pc5 (by omega) (by decide)
  obtain ⟨s7, r7, pc7, hv_7, reg7⟩ := run_vop regs (instr_of_mem hc (m + 18) (c.vop c.vReg c.vReg .x29) (by simp [hotPart, c, m])) pc6 (by omega) hvnz
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.nvReg ∧ c.uReg ≠ c.vReg ∧ c.uReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.nvReg ∧ c.vReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.nvReg ∧ c.nuReg ≠ c.vReg ∧ c.nuReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.vReg ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg ∧ c.doutReg ≠ c.vReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.nvReg ∧ Reg.x11 ≠ c.vReg ∧ Reg.x11 ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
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
  have hnu2 : 2 ≤ u.norm := by
    have hev : 2 ∣ d2 := ⟨c.sgn * u.dot v, by dsimp only [d2]; ring⟩
    obtain ⟨k, hk⟩ := hev; omega
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (2 * d2 - 9 * u.norm) := by
    rw [hx28_1, hdout, hx29, ofInt_add]; congr 1; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 ((stateCfg (!roleA) (!isPos)).sgn * (2 * u.dot v')) := by
    have hsign_alt : (stateCfg (!roleA) (!isPos)).sgn = -c.sgn := by cases roleA <;> cases isPos <;> decide
    rw [hdout_2, reg1 _ hd_nu.1, hnu, reg1 _ (by decide), hx29, ofInt_sub, hsign_alt]
    congr 1; linarith [hd2'_eq]
  have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 (3 * (d2 - 3 * u.norm)) := by
    rw [hx28_3, reg2 _ hd_dout.1.symm, hv28_1, reg2 _ (by cases roleA <;> cases isPos <;> decide),
      reg1 _ (by cases roleA <;> cases isPos <;> decide), hd2, ofInt_add]; congr 1; ring
  have hvnv_4 : s4.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_4, reg3 _ hd_nv.1, reg2 _ hd_nv.2.2.2, reg1 _ hd_nv.1, hnv, hv28_3, ofInt_sub, hnv'_eq]
  have hs4_u : s4.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg4 _ hd_u.2.2.1, reg3 _ hd_u.1, reg2 _ hd_u.2.2.2.2, reg1 _ hd_u.1, hu]
  have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
    have hv6 : s6.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg6 _ hd_v.2.1, reg5 _ hd_v.2.1, reg4 _ hd_v.2.2.1, reg3 _ hd_v.1, reg2 _ hd_v.2.2.2, reg1 _ hd_v.1, hv]
    have hx29' : s6.getReg .x29 = BitVec.ofInt 64 (3 * pack u) := by
      rw [hx29_6, hx29_5, reg5 _ hd_u.2.1, hs4_u, ofInt_slli, ofInt_add]; congr 1; norm_num; ring
    rw [hv_7, hv6, hx29']; exact vop_pack c u v 3
  have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg7 _ hd_a1.2.2.2.1, reg6 _ hd_a1.2.1, reg5 _ hd_a1.2.1, reg4 _ hd_a1.2.2.1, reg3 _ hd_a1.1, reg2 _ hd_a1.2.2.2.2, reg1 _ hd_a1.1, ha1]
  have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg7 _ hd_u.2.2.2.1, reg6 _ hd_u.2.1, reg5 _ hd_u.2.1, hs4_u]
  have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg7 _ hd_nu.2.2.2.1, reg6 _ hd_nu.2.1, reg5 _ hd_nu.2.1, reg4 _ hd_nu.2.2.1, reg3 _ hd_nu.1, reg2 _ hd_nu.2.2.2.2, reg1 _ hd_nu.1, hnu]
  have hs7_nv : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [reg7 _ hd_nv.2.2.1, reg6 _ hd_nv.2.1, reg5 _ hd_nv.2.1, hvnv_4]
  have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 ((stateCfg (!roleA) (!isPos)).sgn * (2 * u.dot v')) := by
    rw [reg7 _ hd_dout.2.2.2, reg6 _ hd_dout.2.1, reg5 _ hd_dout.2.1, reg4 _ hd_dout.2.2.1, reg3 _ hd_dout.1, hvdout_2]
  have r07 : GuardedRunsLE regs image s s7 7 7 :=
    ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).weaken (by omega) (by omega)
  have hbeq : ((!isPos) == isPos) = false := by cases isPos <;> decide
  obtain ⟨hcont, hexit⟩ := finish_spec_bltu (roleA := roleA) (isPos := isPos) (nextPos := !isPos) (q := 3) (idx := m + 19) (by omega)
    (by simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact instr_of_mem hc (m + 19) (.BLTU c.nvReg c.nuReg (off13 (m + 19) c.idxAlt)) (by simp [hotPart, c, m]))
    (instr_of_mem hc (m + 20) (.JAL .x0 (off21 (m + 20) c.idxExitU)) (by simp [hotPart, c, m]))
    pc7 hs7_a1 hs7_u hs7_v hs7_nu hs7_nv hs7_dout hnu_lt (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    obtain ⟨s8, r8, hex⟩ := hexit hdone
    exact ⟨s8, (r07.thenDo r8).weaken (by omega) (by omega), hex, hdone, hd2'_abs, hnu2⟩
  · right
    have hlt : v'.norm < u.norm := by omega
    obtain ⟨s8, r8, hinv⟩ := hcont hlt
    exact ⟨s8, (r07.thenDo r8).weaken (by omega) (by omega), hinv, hlt, hd2'_abs, by linarith⟩

/-- One complete main-loop iteration from `LoopInv roleA isPos u v outBase s`. -/
theorem step_main {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s : State}
    (hinv : LoopInv roleA isPos u v outBase s)
    (hnu1 : 1 ≤ u.norm) (huv : u.norm < v.norm) (hnv_lt : v.norm < 2^35)
    (hdet : u.det v ≠ 0)
    (hd2_nn : 0 ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_nv : |2 * u.dot v| ≤ v.norm) :
    let c := stateCfg roleA isPos
    -- (1) Early exit at exitU (`q = 2`, 6 cyc)
    (∃ s', GuardedRunsLE regs image s s' 6 6 ∧ ExitInv roleA u outBase s' ∧
      (∃ v', u.det v' = u.det v ∧ u.norm ≤ v'.norm ∧ |2 * u.dot v'| ≤ u.norm) ∧
      |2 * u.dot v| < 5 * u.norm) ∨
    -- (2) Sign-exit at exitV (`q = 2`, 10 cyc)
    (∃ s', GuardedRunsLE regs image s s' 10 10 ∧ ExitInv (!roleA) (v.subMul (c.sgn * 2) u) outBase s' ∧
      (v.subMul (c.sgn * 2) u).norm < u.norm ∧
      |2 * u.dot (v.subMul (c.sgn * 2) u)| ≤ (v.subMul (c.sgn * 2) u).norm ∧
      2 ≤ u.norm ∧ 3 * u.norm < |2 * u.dot v|) ∨
    -- (3) Terminal exit at exitU (`q ≥ 3`)
    (∃ q tc s', GuardedRunsLE regs image s s' tc tc ∧ ExitInv roleA u outBase s' ∧
      u.norm ≤ (v.subMul (c.sgn * q) u).norm ∧ |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
      LoopBudget tc u v) ∨
    -- (4) Nonterminal transition to next state
    (∃ (q : Int) (nextPos : Bool) (tc : Nat) (s' : State),
      GuardedRunsLE regs image s s' tc tc ∧
      LoopInv (!roleA) nextPos (v.subMul (c.sgn * q) u) u outBase s' ∧
      (v.subMul (c.sgn * q) u).norm < u.norm ∧
      |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
      (if nextPos == isPos then 0 ≤ c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u))
       else c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u)) < 0) ∧
      (q = 2 → 1 ≤ |2 * u.dot (v.subMul (c.sgn * q) u)|) ∧
      MainCond q (if nextPos == isPos then 1 else -1) tc ∧
      (q = 2 → |2 * u.dot v| < 5 * u.norm) ∧
      (q = 3 → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧
      (4 ≤ q → 7 * u.norm ≤ |2 * u.dot v|)) := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set m := c.idxMain
  have hm : m < 920 := by cases roleA <;> cases isPos <;> decide
  have hg5 : c.idxGe5 < 950 := by cases roleA <;> cases isPos <;> decide
  have hg6 : c.idxGe6 < 950 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hexv : c.idxExitV < 950 := by cases roleA <;> cases isPos <;> decide
  have hsame : c.idxSame < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
  have habs_d2 : |2 * u.dot v| = d2 := by
    have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
    rw [show |2 * u.dot v| = |c.sgn * (2 * u.dot v)| by rw [abs_mul c.sgn, h1, one_mul]]
    exact abs_of_nonneg hd2_nn
  have hd2_lt : d2 < 2^36 := by linarith
  have h63 : (30 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hc := check_hot roleA isPos
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_slli regs (instr_of_mem hc m (.SLLI .x28 c.nuReg 2) (by simp [hotPart, c, m])) hinv.pc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (instr_of_mem hc (m + 1) (.SUB c.doutReg c.dinReg .x28) (by simp [hotPart, c, m])) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, reg3⟩ := run_bge regs (instr_of_mem hc (m + 2) (.BGE c.doutReg c.nuReg (off13 (m + 2) c.idxGe5)) (by simp [hotPart, c, m])) pc2 (by omega) hg5
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg ∧ c.doutReg ≠ c.vReg ∧ c.doutReg ≠ c.nuReg ∧ c.doutReg ≠ c.uReg ∧ c.doutReg ≠ c.dinReg ∧ c.doutReg ≠ .x11 := by cases roleA <;> cases isPos <;> decide
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by
    rw [hx28_1, hinv.nu, ofInt_slli]; congr 1; norm_num; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by
    rw [hdout_2, reg1 _ (by cases roleA <;> cases isPos <;> decide), hinv.d2, hv28_1, ofInt_sub]
  have hs2_nu : s2.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg2 _ hd_dout.2.2.2.2.1.symm, reg1 _ (by cases roleA <;> cases isPos <;> decide), hinv.nu]
  have hslt_5 : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true ↔ d2 < 5 * u.norm := by
    rw [hvdout_2, hs2_nu, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r03 : GuardedRunsLE regs image s s3 3 3 := ((r1.thenDo r2).thenDo r3).weaken (by omega) (by omega)
  by_cases hge5 : 5 * u.norm ≤ d2
  · have hnot : ¬ (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := by rw [hslt_5]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc3
    have hge5_eq : c.idxGe5 = m + 10 := rfl
    rw [hge5_eq] at pc3
    obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_sub regs (instr_of_mem hc (m + 10) (.SUB .x29 c.doutReg c.nuReg) (by simp [hotPart, c, m])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, reg5⟩ := run_bge regs (instr_of_mem hc (m + 11) (.BGE .x29 c.nuReg (off13 (m + 11) c.idxGe6)) (by simp [hotPart, c, m])) pc4 (by omega) hg6
    have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (d2 - 5 * u.norm) := by
      rw [hx29_4, reg3, hvdout_2, reg3, hs2_nu, ofInt_sub]; congr 1; ring
    have hs4_nu : s4.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg4 _ (by cases roleA <;> cases isPos <;> decide), reg3, hs2_nu]
    have hslt_6 : (s4.getReg .x29).slt (s4.getReg c.nuReg) = true ↔ d2 < 6 * u.norm := by
      rw [hv29_4, hs4_nu, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
    have r05 : GuardedRunsLE regs image s s5 5 5 := ((r03.thenDo r4).thenDo r5).weaken (by omega) (by omega)
    have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg5, reg4 _ (by decide), reg3, reg2 _ hd_dout.2.2.2.2.2.2.2.symm, reg1 _ (by decide), hinv.a1]
    have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg5, reg4 _ (by cases roleA <;> cases isPos <;> decide), reg3, reg2 _ hd_dout.2.2.2.2.2.1.symm, reg1 _ (by cases roleA <;> cases isPos <;> decide), hinv.up]
    have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg5, reg4 _ (by cases roleA <;> cases isPos <;> decide), reg3, reg2 _ hd_dout.2.2.2.1.symm, reg1 _ (by cases roleA <;> cases isPos <;> decide), hinv.vp]
    have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg5, hs4_nu]
    have hs5_nv : s5.getReg c.nvReg = BitVec.ofInt 64 v.norm := by
      rw [reg5, reg4 _ (by cases roleA <;> cases isPos <;> decide), reg3, reg2 _ hd_dout.2.2.1.symm, reg1 _ (by cases roleA <;> cases isPos <;> decide), hinv.nv]
    have hs5_d2 : s5.getReg c.dinReg = BitVec.ofInt 64 d2 := by
      rw [reg5, reg4 _ (by cases roleA <;> cases isPos <;> decide), reg3, reg2 _ hd_dout.2.2.2.2.2.2.1.symm, reg1 _ (by cases roleA <;> cases isPos <;> decide), hinv.d2]
    have hs5_x28 : s5.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by
      rw [reg5, reg4 _ (by decide), reg3, reg2 _ hd_dout.1.symm, hv28_1]
    have hs5_x29 : s5.getReg .x29 = BitVec.ofInt 64 (d2 - 5 * u.norm) := by rw [reg5, hv29_4]
    have hs5_dout : s5.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by
      rw [reg5, reg4 _ hd_dout.2.1, reg3, hvdout_2]
    by_cases hge6 : 6 * u.norm ≤ d2
    · have hnot6 : ¬ (s4.getReg .x29).slt (s4.getReg c.nuReg) = true := by rw [hslt_6]; omega
      simp only [hnot6, not_false_eq_true, ↓reduceIte] at pc5
      have hres := step_ge6 (regs := regs) pc5 hs5_a1 hs5_u hs5_v hs5_nu hs5_nv hs5_d2 hs5_x28 hs5_x29 hs5_dout
        hnu1 (by omega) hnv_lt hge6 hd2_lt
      rcases hres with ⟨q, tc, s', r', hex, hdone, habs', hcase⟩ | ⟨q, np, tc, s', r', hinv', hlt', habs', hsign, hq3, hq4, hcase⟩
      · right; right; left
        refine ⟨q, 5 + tc, s', (r05.thenDo r').weaken (by omega) (by omega), hex, hdone, habs', ?_⟩
        have hnv_sub : (v.subMul (c.sgn * q) u).norm = v.norm - q * (|2 * u.dot v| - q * u.norm) := by
          rw [habs_d2]; dsimp only [d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
        rw [hnv_sub] at hdone
        rcases hcase with ⟨rfl, rfl, h6⟩ | ⟨rfl, rfl, h7⟩ | ⟨rfl, rfl, h9⟩ | ⟨rfl, rfl, h11⟩ |
          ⟨rfl, rfl, h13⟩ | ⟨rfl, rfl, h15⟩ | ⟨rfl, rfl, h17⟩ | ⟨rfl, rfl, h19⟩ |
          ⟨rfl, rfl, h21⟩ | ⟨rfl, rfl, h23⟩ | ⟨rfl, rfl, h25⟩ | ⟨rfl, rfl, h27⟩ | ⟨hq14, rfl, h28⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h6, hdone⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h7, hdone⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h9, hdone⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h11, hdone⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h13, hdone⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h15, hdone⟩))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h17, hdone⟩)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h19, hdone⟩))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h21, hdone⟩)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h23, hdone⟩))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h25, hdone⟩)))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h27, hdone⟩))))))))))))))
        · have h197 : 197 * u.norm ≤ v.norm := by
            have hrem : |d2 - 2 * q * u.norm| ≤ u.norm := by
              have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
              have hd2'_e : c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u)) = d2 - 2 * q * u.norm := by
                dsimp only [d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
              rw [show |2 * u.dot (v.subMul (c.sgn * q) u)| = |c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u))| by rw [abs_mul c.sgn, h1, one_mul], hd2'_e] at habs'
              exact habs'
            have h28d : 28 * u.norm ≤ d2 := h28
            have hq_lb : (2 * q - 1) * u.norm ≤ d2 := by linarith only [(abs_le.mp hrem).1]
            have hge196 : 196 * u.norm ≤ q * (d2 - q * u.norm) := by
              by_cases hq15 : 15 ≤ q
              · have hstep1 : (q - 1) * u.norm ≤ d2 - q * u.norm := by linarith only [hq_lb]
                have hstep2 : 14 * u.norm ≤ d2 - q * u.norm := by nlinarith only [hstep1, hq15, hnu1]
                nlinarith only [hstep2, hq15, hnu1]
              · have hq14e : q = 14 := by omega
                subst hq14e; linarith only [h28d]
            rw [habs_d2] at hdone
            linarith only [hge196, hdone]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h197⟩)))))))))))))))
      · right; right; right
        refine ⟨q, np, 5 + tc, s', (r05.thenDo r').weaken (by omega) (by omega), hinv', hlt', habs', hsign,
          fun h => by rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
            ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
            ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
            ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq15, _, _⟩ | ⟨hq15, _, _⟩ <;> omega,
          ?_, fun h => by rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
            ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
            ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
            ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq15, _, _⟩ | ⟨hq15, _, _⟩ <;> omega,
          fun h => by obtain ⟨a, b⟩ := hq3 h; rw [habs_d2]; exact ⟨by linarith only [a, hnu1], b⟩,
          fun h => by rw [habs_d2]; exact hq4 h⟩
        rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq15, rfl, rfl⟩ | ⟨hq15, rfl, rfl⟩
        all_goals (unfold MainCond; first | (cases isPos <;> simp <;> try omega) | (cases np <;> simp <;> try omega))
    · have hlt6 : d2 < 6 * u.norm := by omega
      have hslt6 : (s4.getReg .x29).slt (s4.getReg c.nuReg) = true := hslt_6.mpr hlt6
      simp only [hslt6, not_true_eq_false, ↓reduceIte] at pc5
      have hq3a_pc : s5.pc = pcOf c.idxQ3a := pc5
      have hres := step_q3a (regs := regs) hq3a_pc hs5_a1 hs5_u hs5_v hs5_nu hs5_nv hs5_d2 hs5_x29 hs5_dout
        hnu1 (by omega) hnv_lt hge5 hlt6
      rcases hres with ⟨s', r', hex, hdone, habs', hnu2⟩ | ⟨s', r', hinv', hlt', habs', hneg⟩
      · right; right; left
        have hnv_sub : (v.subMul (c.sgn * 3) u).norm = v.norm - 3 * (|2 * u.dot v| - 3 * u.norm) := by
          rw [habs_d2]; dsimp only [d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
        rw [hnv_sub] at hdone
        exact ⟨3, 14, s', (r05.thenDo r').weaken (by omega) (by omega), hex, by rw [hnv_sub]; exact hdone, habs',
          Or.inr (Or.inr (Or.inl ⟨rfl, hnu2, by omega, hdone⟩))⟩
      · right; right; right
        refine ⟨3, !isPos, 13, s', (r05.thenDo r').weaken (by omega) (by omega), hinv', hlt', habs',
          by cases isPos <;> simp <;> linarith, fun h => by omega, ?_, fun h => by omega,
          fun _ => ⟨by omega, by omega⟩, fun h => by omega⟩
        unfold MainCond; cases isPos <;> simp
  · -- q = 2 (d2 < 5*nu): 6 cyc exitU, 9 cyc continue nsame, 10 cyc exitV!
    have hlt5 : d2 < 5 * u.norm := by omega
    have hslt : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := hslt_5.mpr hlt5
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc3
    obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_add regs (instr_of_mem hc (m + 3) (.ADD .x29 c.dinReg c.doutReg) (by simp [hotPart, c, m])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (instr_of_mem hc (m + 4) (.SUB c.nvReg c.nvReg .x29) (by simp [hotPart, c, m])) pc4 (by omega) hnvnz
    obtain ⟨s6, r6, pc6, reg6⟩ := run_bgeu regs (instr_of_mem hc (m + 5) (.BGEU c.nvReg c.nuReg (off13 (m + 5) c.idxExitU)) (by simp [hotPart, c, m])) pc5 (by omega) hexu
    have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
    have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
    have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
    have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 := by cases roleA <;> cases isPos <;> decide
    have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
    set v' := v.subMul (c.sgn * 2) u
    have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 4 * u.norm := by
      dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hnv'_eq : v'.norm = v.norm - 2 * (d2 - 2 * u.norm) := by
      dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (2 * (d2 - 2 * u.norm)) := by
      rw [hx29_4, reg3, reg2 _ hd_dout.2.2.2.2.2.2.1.symm, reg1 _ (by cases roleA <;> cases isPos <;> decide), hinv.d2, reg3, hvdout_2, ofInt_add]; congr 1; ring
    have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_5, reg4 _ hd_nv.2, reg3, reg2 _ hd_dout.2.2.1.symm, reg1 _ hd_nv.1, hinv.nv, hv29_4, ofInt_sub, hnv'_eq]
    have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg5 _ hd_nu.2.2, reg4 _ hd_nu.2.1, reg3, hs2_nu]
    have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg5 _ hd_a1.2.2, reg4 _ hd_a1.2.1, reg3, reg2 _ hd_dout.2.2.2.2.2.2.2.symm, reg1 _ hd_a1.1, hinv.a1]
    have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg5 _ hd_u.2.2, reg4 _ hd_u.2.1, reg3, reg2 _ hd_dout.2.2.2.2.2.1.symm, reg1 _ hd_u.1, hinv.up]
    have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg5 _ hd_v.2.2, reg4 _ hd_v.2.1, reg3, reg2 _ hd_dout.2.2.2.1.symm, reg1 _ hd_v.1, hinv.vp]
    have hs5_dout : s5.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
      rw [reg5 _ hd_dout.2.2.1, reg4 _ hd_dout.2.1, reg3, hvdout_2, hd2'_eq]
    have r06 : GuardedRunsLE regs image s s6 6 6 :=
      (r03.thenDo ((r4.thenDo r5).thenDo r6)).weaken (by omega) (by omega)
    have hnv'_hi : v'.norm < 2^38 := by
      rw [hnv'_eq]
      have : 2 * (d2 - 2 * u.norm) ≥ -4 * u.norm := by linarith
      linarith [show (5 : Int) * 2^35 < 2^38 by norm_num]
    have h64 : (2^38 : Int) < 2^64 := by norm_num
    have hult_iff : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_5, hs5_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · left
      have hnot : ¬ (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc6
      refine ⟨s6, r06, ⟨?_, by rw [reg6]; exact hs5_a1, ?_⟩,
        q2_exitU_reduced u v c.sgn hs hnu1 huv hd2_nv hd2_nn hlt5 hdone, by omega⟩
      · rw [pc6]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg6]; cases roleA <;> cases isPos <;> exact hs5_u
    · have hlt : v'.norm < u.norm := by omega
      have hd2_gt3 : 3 * u.norm < d2 := by linarith
      have hult : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := hult_iff.mpr hlt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc6
      obtain ⟨s7, r7, pc7, hx29_7, reg7⟩ := run_slli regs (instr_of_mem hc (m + 6) (.SLLI .x29 c.uReg 1) (by simp [hotPart, c, m])) pc6 (by omega) (by decide)
      obtain ⟨s8, r8, pc8, hv_8, reg8⟩ := run_vop regs (instr_of_mem hc (m + 7) (c.vop c.vReg c.vReg .x29) (by simp [hotPart, c, m])) pc7 (by omega) hvnz
      obtain ⟨s9, r9, pc9, reg9⟩ := run_blt regs (instr_of_mem hc (m + 8) (.BLT .x0 c.doutReg (off13 (m + 8) c.idxSame)) (by simp [hotPart, c, m])) pc8 (by omega) hsame
      have hs8_a1 : s8.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_a1.2.1, reg6, hs5_a1]
      have hs8_u : s8.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_u.2.1, reg6, hs5_u]
      have hs8_nu : s8.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_nu.2.1, reg6, hs5_nu]
      have hs8_nv : s8.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_nv.2, reg6, hvnv_5]
      have hs8_dout : s8.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
        rw [reg8 _ hd_dout.2.2.2.1, reg7 _ hd_dout.2.1, reg6, hs5_dout]
      have hs8_v : s8.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
        have hv7 : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg7 _ hd_v.2.1, reg6, hs5_v]
        have hx29' : s7.getReg .x29 = BitVec.ofInt 64 (2 * pack u) := by
          rw [hx29_7, reg6, hs5_u, ofInt_slli]; congr 1; norm_num; ring
        rw [hv_8, hv7, hx29']; exact vop_pack c u v 2
      have r09 : GuardedRunsLE regs image s s9 9 9 :=
        (((r06.thenDo r7).thenDo r8).thenDo r9).weaken (by omega) (by omega)
      have hslt_0 : (s8.getReg .x0).slt (s8.getReg c.doutReg) = true ↔ 0 < c.sgn * (2 * u.dot v') := by
        rw [show s8.getReg .x0 = BitVec.ofInt 64 0 from rfl, hs8_dout]
        exact ofInt_slt_iff (by norm_num) (by norm_num) (by linarith) (by linarith)
      by_cases hpos : 0 < c.sgn * (2 * u.dot v')
      · right; right; right
        have hbr : (s8.getReg .x0).slt (s8.getReg c.doutReg) = true := hslt_0.mpr hpos
        simp only [hbr, ↓reduceIte] at pc9
        have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
          have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
          rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
          constructor <;> linarith
        have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
        have hinv' : LoopInv (!roleA) isPos v' u outBase s9 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [pc9]; congr 1; cases roleA <;> cases isPos <;> rfl
          · rw [reg9]; exact hs8_a1
          · rw [reg9]; cases roleA <;> cases isPos <;> exact hs8_v
          · rw [reg9]; cases roleA <;> cases isPos <;> exact hs8_u
          · rw [reg9]; cases roleA <;> cases isPos <;> exact hs8_nv
          · rw [reg9]; cases roleA <;> cases isPos <;> exact hs8_nu
          · rw [reg9]
            have hsign_same : (stateCfg (!roleA) isPos).sgn = c.sgn := by cases roleA <;> cases isPos <;> rfl
            have hreg_eq : (stateCfg (!roleA) isPos).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
            rw [hreg_eq, hsign_same, hcomm, hs8_dout]
        refine ⟨2, isPos, 9, s9, r09, hinv', hlt, hd2'_abs, by cases isPos <;> simp <;> linarith,
          fun _ => by
            have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
            rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul]]
            rw [abs_of_pos hpos]; omega,
          by unfold MainCond; cases isPos <;> simp, fun _ => by omega, fun h => by omega, fun h => by omega⟩
      · right; left
        have hle0 : c.sgn * (2 * u.dot v') ≤ 0 := by omega
        have hbr : ¬ (s8.getReg .x0).slt (s8.getReg c.doutReg) = true := by rw [hslt_0]; exact hpos
        simp only [hbr, ↓reduceIte] at pc9
        have pc9' : s9.pc = pcOf (m + 9) := by simpa [Nat.add_assoc] using pc9
        obtain ⟨s10, r10, pc10, reg10⟩ := run_jal0 regs (instr_of_mem hc (m + 9) (.JAL .x0 (off21 (m + 9) c.idxExitV)) (by simp [hotPart, c, m])) pc9' (by omega) hexv
        have hnu2 : 2 ≤ u.norm := by
          by_contra hlt2
          have hu1 : u.norm = 1 := by omega
          have hev : 2 ∣ d2 := ⟨c.sgn * u.dot v, by dsimp only [d2]; ring⟩
          obtain ⟨k, hk⟩ := hev
          have hd2_4 : d2 = 4 := by omega
          have hnv_le4 : v.norm ≤ 4 := by omega
          have hcs : d2 ^ 2 ≤ 4 * u.norm * v.norm := by
            have h1 : (2 * u.dot v) ^ 2 ≤ 4 * u.norm * v.norm := by
              unfold Vec2.dot Vec2.norm; nlinarith [sq_nonneg (u.x * v.y - u.y * v.x)]
            have h2 : d2 ^ 2 = (2 * u.dot v) ^ 2 := by dsimp only [d2]; rcases hs with h | h <;> rw [h] <;> ring
            linarith
          have hnv4 : v.norm = 4 := by nlinarith
          have hdet0 : 4 * (u.det v) ^ 2 = 4 * u.norm * v.norm - (2 * u.dot v) ^ 2 := by
            unfold Vec2.det Vec2.norm Vec2.dot; ring
          have hd2sq : (2 * u.dot v) ^ 2 = d2 ^ 2 := by dsimp only [d2]; rcases hs with h | h <;> rw [h] <;> ring
          have hdet_zero : (u.det v) ^ 2 = 0 := by
            have h4 : 4 * (u.det v) ^ 2 = 0 := by rw [hdet0, hu1, hnv4, hd2sq, hd2_4]; norm_num
            omega
          exact hdet (sq_eq_zero_iff.mp hdet_zero)
        refine ⟨s10, (r09.thenDo r10).weaken (by omega) (by omega), ⟨?_, ?_, ?_⟩, hlt,
          q2_sign_exit u v c.sgn hs hd2_nv hd2_gt3 hle0, hnu2, by omega⟩
        · rw [pc10]; congr 1; cases roleA <;> cases isPos <;> rfl
        · rw [reg10, reg9]; exact hs8_a1
        · rw [reg10, reg9]; cases roleA <;> cases isPos <;> exact hs8_v

end HermiteSVP.Fast209
