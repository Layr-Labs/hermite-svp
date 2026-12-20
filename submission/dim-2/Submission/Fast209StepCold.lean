import Submission.Fast209StepBase

namespace HermiteSVP.Fast209

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

/-- `div` block (`d2 ≥ 28*nu`, covering `q = 14 same` and all `q ≥ 15`), entered at `pcOf c.idxDiv` with 11 cycles spent from `ge6`. -/
theorem step_div {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 11 11)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxDiv)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 28 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxDiv
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_div roleA isPos
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_add regs (instr_of_mem hc g (.ADD .x28 c.dinReg c.nuReg) (by simp [divPart, c, g])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hx28_2, reg2⟩ := run_srli regs (instr_of_mem hc (g + 1) (.SRLI .x28 .x28 1) (by simp [divPart, c, g])) pc1 (by omega) (by decide)
  obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_divu regs (instr_of_mem hc (g + 2) (.DIVU .x28 .x28 c.nuReg) (by simp [divPart, c, g])) pc2 (by omega) (by decide)
  obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_mul regs (instr_of_mem hc (g + 3) (.MUL .x29 .x28 c.nuReg) (by simp [divPart, c, g])) pc3 (by omega) (by decide)
  obtain ⟨s5, r5, pc5, hx31_5, reg5⟩ := run_sub regs (instr_of_mem hc (g + 4) (.SUB .x31 c.dinReg .x29) (by simp [divPart, c, g])) pc4 (by omega) (by decide)
  obtain ⟨s6, r6, pc6, hx30_6, reg6⟩ := run_mul regs (instr_of_mem hc (g + 5) (.MUL .x30 .x28 .x31) (by simp [divPart, c, g])) pc5 (by omega) (by decide)
  obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (instr_of_mem hc (g + 6) (.SUB c.nvReg c.nvReg .x30) (by simp [divPart, c, g])) pc6 (by omega) hnvnz
  obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (instr_of_mem hc (g + 7) (.BGEU c.nvReg c.nuReg (off13 (g + 7) c.idxExitU)) (by simp [divPart, c, g])) pc7 (by omega) hexu
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x30 ∧ c.uReg ≠ .x31 ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x30 ∧ c.vReg ≠ .x31 ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x30 ∧ c.nuReg ≠ .x31 ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x30 ∧ c.nvReg ≠ .x31 := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x29 ∧ c.dinReg ≠ .x30 ∧ c.dinReg ≠ .x31 ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ Reg.x31 ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  set q := roundPos d2 u.norm
  set v' := v.subMul (c.sgn * q) u
  have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
  have heven : 2 ∣ d2 := ⟨c.sgn * u.dot v, by dsimp only [d2]; ring⟩
  have hq14 : 14 ≤ q := roundPos_ge (by linarith) heven (by omega)
  have hqcase := roundPos_div14_case hd2_ge heven (by omega)
  have hrem_abs : |d2 - 2 * q * u.norm| ≤ u.norm := roundPos_rem_bound (by linarith) heven (by omega)
  have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 2 * q * u.norm := by
    dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
    have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
    rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq]
    exact hrem_abs
  have hnv'_eq : v'.norm = v.norm - q * (d2 - q * u.norm) := by
    dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hnv'_le : v'.norm ≤ v.norm := by
    have h1 : 0 ≤ d2 - q * u.norm := by linarith [(abs_le.mp hrem_abs).1]
    have : 0 ≤ q * (d2 - q * u.norm) := mul_nonneg (by omega) h1
    linarith
  have h64 : (2^36 : Int) + 2^35 < 2^64 := by norm_num
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (d2 + u.norm) := by rw [hx28_1, hd2, hnu, ofInt_add]
  have hv28_2 : s2.getReg .x28 = BitVec.ofInt 64 ((d2 + u.norm) / 2) := by
    rw [hx28_2, hv28_1]; exact ofInt_srli1 (by linarith) (by linarith)
  have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 q := by
    rw [hx28_3, hv28_2, reg2 _ hd_nu.1, reg1 _ hd_nu.1, hnu]
    exact ofInt_divu (by omega) (by omega) hnu1 (by linarith)
  have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (q * u.norm) := by
    rw [hx29_4, hv28_3, reg3 _ hd_nu.1, reg2 _ hd_nu.1, reg1 _ hd_nu.1, hnu, ofInt_mul]
  have hv31_5 : s5.getReg .x31 = BitVec.ofInt 64 (d2 - q * u.norm) := by
    rw [hx31_5, reg4 _ hd_din.2.1, reg3 _ hd_din.1, reg2 _ hd_din.1, reg1 _ hd_din.1, hd2, hv29_4, ofInt_sub]
  have hv30_6 : s6.getReg .x30 = BitVec.ofInt 64 (q * (d2 - q * u.norm)) := by
    rw [hx30_6, reg5 _ (by decide), reg4 _ (by decide), hv28_3, hv31_5, ofInt_mul]
  have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_7, reg6 _ hd_nv.2.2.1, reg5 _ hd_nv.2.2.2, reg4 _ hd_nv.2.1, reg3 _ hd_nv.1,
      reg2 _ hd_nv.1, reg1 _ hd_nv.1, hnv, hv30_6, ofInt_sub, hnv'_eq]
  have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg7 _ hd_nu.2.2.2.2, reg6 _ hd_nu.2.2.1, reg5 _ hd_nu.2.2.2.1, reg4 _ hd_nu.2.1,
      reg3 _ hd_nu.1, reg2 _ hd_nu.1, reg1 _ hd_nu.1, hnu]
  have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg7 _ hd_a1.2.2.2.2, reg6 _ hd_a1.2.2.1, reg5 _ hd_a1.2.2.2.1, reg4 _ hd_a1.2.1,
      reg3 _ hd_a1.1, reg2 _ hd_a1.1, reg1 _ hd_a1.1, ha1]
  have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg7 _ hd_u.2.2.2.2, reg6 _ hd_u.2.2.1, reg5 _ hd_u.2.2.2.1, reg4 _ hd_u.2.1,
      reg3 _ hd_u.1, reg2 _ hd_u.1, reg1 _ hd_u.1, hu]
  have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
    rw [reg7 _ hd_v.2.2.2.2, reg6 _ hd_v.2.2.1, reg5 _ hd_v.2.2.2.1, reg4 _ hd_v.2.1,
      reg3 _ hd_v.1, reg2 _ hd_v.1, reg1 _ hd_v.1, hv]
  have r08 : GuardedRunsLE regs image s0 s8 24 24 :=
    (rpre.thenDo (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)).weaken
      (by omega) (by omega)
  have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hvnv_7, hs7_nu]
    exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
    refine ⟨q, 24, s8, r08, ?_, hdone, hd2'_abs,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq14, rfl, hd2_ge⟩)))))))))))⟩
    refine ⟨?_, by rw [reg8]; exact hs7_a1, ?_⟩
    · rw [pc8]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u
  · right
    have hlt : v'.norm < u.norm := by omega
    have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hlt
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
    obtain ⟨s9, r9, pc9, hx30_9, reg9⟩ := run_mul regs (instr_of_mem hc (g + 8) (.MUL .x30 .x28 c.uReg) (by simp [divPart, c, g])) pc8 (by omega) (by decide)
    obtain ⟨s10, r10, pc10, hv_10, reg10⟩ := run_vop regs (instr_of_mem hc (g + 9) (c.vop c.vReg c.vReg .x30) (by simp [divPart, c, g])) pc9 (by omega) hvnz
    have hs10_a1 : s10.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_a1.2.2.1, reg8, hs7_a1]
    have hs10_u : s10.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_u.2.2.1, reg8, hs7_u]
    have hs10_nu : s10.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_nu.2.2.1, reg8, hs7_nu]
    have hs10_nv : s10.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_nv.2.2.1, reg8, hvnv_7]
    have hs10_v : s10.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
      have hv9 : s9.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg9 _ hd_v.2.2.1, reg8, hs7_v]
      have hx30 : s9.getReg .x30 = BitVec.ofInt 64 (q * pack u) := by
        rw [hx30_9, reg8, reg7 _ hd_nv.1.symm, reg6 _ (by decide), reg5 _ (by decide), reg4 _ (by decide),
          hv28_3, reg8, hs7_u, ofInt_mul]
      rw [hv_10, hv9, hx30]; exact vop_pack c u v q
    have hs10_x31 : s10.getReg .x31 = BitVec.ofInt 64 (d2 - q * u.norm) := by
      rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ (by decide), reg8, reg7 _ hd_nv.2.2.2.symm, reg6 _ (by decide), hv31_5]
    have hs10_x29 : s10.getReg .x29 = BitVec.ofInt 64 (q * u.norm) := by
      rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ (by decide), reg8, reg7 _ hd_nv.2.1.symm, reg6 _ (by decide), reg5 _ (by decide), hv29_4]
    have r010 : GuardedRunsLE regs image s0 s10 27 27 :=
      ((r08.thenDo r9).thenDo r10).weaken (by omega) (by omega)
    have h63 : (2^36 : Int) + 2^35 < 2^63 := by norm_num
    have hqnu_b : 0 ≤ q * u.norm ∧ q * u.norm < 2^36 := by
      have h1 := abs_le.mp hrem_abs; constructor <;> nlinarith
    have hd1_b : 0 ≤ d2 - q * u.norm ∧ d2 - q * u.norm < 2^36 := by
      have h1 := abs_le.mp hrem_abs; constructor <;> nlinarith
    have hdivs : c.idxDivs = (g + 10) + 3 := by cases roleA <;> cases isPos <;> rfl
    obtain ⟨hsame, halt⟩ := finish_branch_before_sub (roleA := roleA) (isPos := isPos) (q := q) (idx := g + 10) (by omega)
      (by rw [← hdivs]; exact instr_of_mem hc (g + 10) (.BGE .x31 .x29 (off13 (g + 10) c.idxDivs)) (by simp [divPart, c, g]))
      (instr_of_mem hc (g + 11) (.SUB c.doutReg .x29 .x31) (by simp [divPart, c, g]))
      (instr_of_mem hc (g + 12) (.JAL .x0 (off21 (g + 12) c.idxAlt)) (by simp [divPart, c, g]))
      (instr_of_mem hc (g + 13) (.SUB c.doutReg .x31 .x29) (by simp [divPart, c, g]))
      (instr_of_mem hc (g + 14) (.JAL .x0 (off21 (g + 14) c.idxSame)) (by simp [divPart, c, g]))
      pc10 hs10_a1 hs10_u hs10_v hs10_nu hs10_nv hs10_x31 hs10_x29
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by rw [hd2'_eq]; ring)
    by_cases hnn : 0 ≤ c.sgn * (2 * u.dot v')
    · obtain ⟨s11, r11, hinv⟩ := hsame hnn
      refine ⟨q, isPos, 30, s11, (r010.thenDo r11).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith, ?_⟩
      rcases hqcase with ⟨hqe, _⟩ | hq15
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hqe, rfl, rfl⟩))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq15, rfl, rfl⟩)))))))))))))))))))))))
    · have hlt0 : c.sgn * (2 * u.dot v') < 0 := by omega
      have hq15 : 15 ≤ q := by
        rcases hqcase with ⟨hqe, hge0⟩ | h15
        · exfalso; rw [hd2'_eq] at hlt0; dsimp only [q] at hlt0; rw [hqe] at hlt0; omega
        · exact h15
      obtain ⟨s11, r11, hinv⟩ := halt hlt0
      refine ⟨q, !isPos, 30, s11, (r010.thenDo r11).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq15, rfl, rfl⟩)))))))))))))))))))))))⟩

/-- `q = 14 alt` block (`27*nu ≤ d2 < 28*nu`), entered at `pcOf c.idxQ14a` with 15 cycles spent from `ge6`. -/
theorem step_q14a {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 15 15)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxQ14a)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 (8 * u.norm))
    (hx19 : s.getReg .x19 = BitVec.ofInt 64 (2 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 6 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 25 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 27 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 28 * u.norm) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxQ14a
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_q14a roleA isPos
  obtain ⟨s1, r1, pc1, hx29_1, reg1⟩ := run_sub regs (instr_of_mem hc g (.SUB .x29 .x30 .x18) (by simp [q14aPart, c, g])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hx28_2, reg2⟩ := run_addi regs (instr_of_mem hc (g + 1) (.ADDI .x28 .x0 14#12) (by simp [q14aPart, c, g])) pc1 (by omega) (by decide)
  obtain ⟨s3, r3, pc3, hx30_3, reg3⟩ := run_mul regs (instr_of_mem hc (g + 2) (.MUL .x30 .x29 .x28) (by simp [q14aPart, c, g])) pc2 (by omega) (by decide)
  obtain ⟨s4, r4, pc4, hnv_4, reg4⟩ := run_sub regs (instr_of_mem hc (g + 3) (.SUB c.nvReg c.nvReg .x30) (by simp [q14aPart, c, g])) pc3 (by omega) hnvnz
  obtain ⟨s5, r5, pc5, hx30_5, reg5⟩ := run_mul regs (instr_of_mem hc (g + 4) (.MUL .x30 c.uReg .x28) (by simp [q14aPart, c, g])) pc4 (by omega) (by decide)
  obtain ⟨s6, r6, pc6, hv_6, reg6⟩ := run_vop regs (instr_of_mem hc (g + 5) (c.vop c.vReg c.vReg .x30) (by simp [q14aPart, c, g])) pc5 (by omega) hvnz
  obtain ⟨s7, r7, pc7, hx28_7, reg7⟩ := run_add regs (instr_of_mem hc (g + 6) (.ADD .x28 .x19 c.nuReg) (by simp [q14aPart, c, g])) pc6 (by omega) (by decide)
  obtain ⟨s8, r8, pc8, hdout_8, reg8⟩ := run_sub regs (instr_of_mem hc (g + 7) (.SUB c.doutReg .x28 c.doutReg) (by simp [q14aPart, c, g])) pc7 (by omega) hdnz
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x30 ∧ c.uReg ≠ c.nvReg ∧ c.uReg ≠ c.vReg ∧ c.uReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x30 ∧ c.vReg ≠ c.nvReg ∧ c.vReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x30 ∧ c.nuReg ≠ c.nvReg ∧ c.nuReg ≠ c.vReg ∧ c.nuReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x30 ∧ c.nvReg ≠ c.vReg ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ .x30 ∧ c.doutReg ≠ c.nvReg ∧ c.doutReg ≠ c.vReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ c.nvReg ∧ Reg.x11 ≠ c.vReg ∧ Reg.x11 ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  set v' := v.subMul (c.sgn * 14) u
  have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
  have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 28 * u.norm := by
    dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
    have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
    rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
    constructor <;> linarith
  have hnv'_eq : v'.norm = v.norm - 14 * (d2 - 14 * u.norm) := by
    dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hnv'_le : v'.norm ≤ v.norm := by linarith
  have hv29_1 : s1.getReg .x29 = BitVec.ofInt 64 (d2 - 14 * u.norm) := by
    rw [hx29_1, hx30, hx18, ofInt_sub]; congr 1; ring
  have hv28_2 : s2.getReg .x28 = BitVec.ofInt 64 14 := by
    rw [hx28_2, show s1.getReg .x0 = 0#64 from rfl]; decide
  have hv30_3 : s3.getReg .x30 = BitVec.ofInt 64 (14 * (d2 - 14 * u.norm)) := by
    rw [hx30_3, reg2 _ (by decide), hv29_1, hv28_2, ofInt_mul]; congr 1; ring
  have hvnv_4 : s4.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_4, reg3 _ hd_nv.2.2.1, reg2 _ hd_nv.1, reg1 _ hd_nv.2.1, hnv, hv30_3, ofInt_sub, hnv'_eq]
  have hv30_5 : s5.getReg .x30 = BitVec.ofInt 64 (14 * pack u) := by
    rw [hx30_5, reg4 _ hd_u.2.2.2.1, reg3 _ hd_u.2.2.1, reg2 _ hd_u.1, reg1 _ hd_u.2.1, hu,
      reg4 _ hd_nv.1.symm, reg3 _ (by decide), hv28_2, ofInt_mul]; congr 1; ring
  have hv_6' : s6.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
    rw [hv_6, reg5 _ hd_v.2.2.1, reg4 _ hd_v.2.2.2.1, reg3 _ hd_v.2.2.1, reg2 _ hd_v.1, reg1 _ hd_v.2.1, hv, hv30_5]
    exact vop_pack c u v 14
  have hv28_7 : s7.getReg .x28 = BitVec.ofInt 64 (3 * u.norm) := by
    rw [hx28_7, reg6 _ (by cases roleA <;> cases isPos <;> decide), reg5 _ (by decide),
      reg4 _ (by cases roleA <;> cases isPos <;> decide), reg3 _ (by decide), reg2 _ (by decide), reg1 _ (by decide), hx19,
      reg6 _ hd_nu.2.2.2.2.1, reg5 _ hd_nu.2.2.1, reg4 _ hd_nu.2.2.2.1, reg3 _ hd_nu.2.2.1, reg2 _ hd_nu.1, reg1 _ hd_nu.2.1, hnu, ofInt_add]
    congr 1; ring
  have hvdout_8 : s8.getReg c.doutReg = BitVec.ofInt 64 ((stateCfg (!roleA) (!isPos)).sgn * (2 * u.dot v')) := by
    have hsign_alt : (stateCfg (!roleA) (!isPos)).sgn = -c.sgn := by cases roleA <;> cases isPos <;> decide
    rw [hdout_8, hv28_7, reg7 _ hd_dout.1, reg6 _ hd_dout.2.2.2.2, reg5 _ hd_dout.2.2.1, reg4 _ hd_dout.2.2.2.1,
      reg3 _ hd_dout.2.2.1, reg2 _ hd_dout.1, reg1 _ hd_dout.2.1, hdout, ofInt_sub, hsign_alt]
    congr 1; linarith [hd2'_eq]
  have hs8_a1 : s8.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg8 _ hd_a1.2.2.2.2.2, reg7 _ hd_a1.1, reg6 _ hd_a1.2.2.2.2.1, reg5 _ hd_a1.2.2.1, reg4 _ hd_a1.2.2.2.1, reg3 _ hd_a1.2.2.1, reg2 _ hd_a1.1, reg1 _ hd_a1.2.1, ha1]
  have hs8_u : s8.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg8 _ hd_u.2.2.2.2.2, reg7 _ hd_u.1, reg6 _ hd_u.2.2.2.2.1, reg5 _ hd_u.2.2.1, reg4 _ hd_u.2.2.2.1, reg3 _ hd_u.2.2.1, reg2 _ hd_u.1, reg1 _ hd_u.2.1, hu]
  have hs8_v : s8.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
    rw [reg8 _ hd_v.2.2.2.2, reg7 _ hd_v.1, hv_6']
  have hs8_nu : s8.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg8 _ hd_nu.2.2.2.2.2, reg7 _ hd_nu.1, reg6 _ hd_nu.2.2.2.2.1, reg5 _ hd_nu.2.2.1, reg4 _ hd_nu.2.2.2.1, reg3 _ hd_nu.2.2.1, reg2 _ hd_nu.1, reg1 _ hd_nu.2.1, hnu]
  have hs8_nv : s8.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [reg8 _ hd_nv.2.2.2.2, reg7 _ hd_nv.1, reg6 _ hd_nv.2.2.2.1, reg5 _ hd_nv.2.2.1, hvnv_4]
  have r08 : GuardedRunsLE regs image s0 s8 25 25 :=
    (rpre.thenDo (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)).weaken (by omega) (by omega)
  have hbeq : ((!isPos) == isPos) = false := by cases isPos <;> decide
  obtain ⟨hcont, hexit⟩ := finish_spec_bltu (roleA := roleA) (isPos := isPos) (nextPos := !isPos) (q := 14) (idx := g + 8) (by omega)
    (by simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact instr_of_mem hc (g + 8) (.BLTU c.nvReg c.nuReg (off13 (g + 8) c.idxAlt)) (by simp [q14aPart, c, g]))
    (instr_of_mem hc (g + 9) (.JAL .x0 (off21 (g + 9) c.idxExitU)) (by simp [q14aPart, c, g]))
    pc8 hs8_a1 hs8_u hs8_v hs8_nu hs8_nv hvdout_8 hnu_lt (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    obtain ⟨s9, r9, hex⟩ := hexit hdone
    refine ⟨14, 27, s9, (r08.thenDo r9).weaken (by omega) (by omega), hex, hdone, hd2'_abs,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩)))))))))))⟩
  · right
    have hlt : v'.norm < u.norm := by omega
    obtain ⟨s9, r9, hinv⟩ := hcont hlt
    refine ⟨14, !isPos, 26, s9, (r08.thenDo r9).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
      by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))))))))))⟩

/-- `q13/14a` block (`25*nu ≤ d2 < 28*nu`), entered at `pcOf c.idxQ1314` with 12 cycles spent from `ge6`. -/
theorem step_q1314 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 12 12)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxQ1314)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 (8 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 6 * u.norm))
    (hx31 : s.getReg .x31 = BitVec.ofInt 64 (5 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 20 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 25 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 28 * u.norm) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxQ1314
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hq14 : c.idxQ14a < 950 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_q1314 roleA isPos
  obtain ⟨s1, r1, pc1, hdout_1, reg1⟩ := run_sub regs (instr_of_mem hc g (.SUB c.doutReg c.doutReg .x31) (by simp [q1314Part, c, g])) hpc (by omega) hdnz
  obtain ⟨s2, r2, pc2, hx19_2, reg2⟩ := run_slli regs (instr_of_mem hc (g + 1) (.SLLI .x19 c.nuReg 1) (by simp [q1314Part, c, g])) pc1 (by omega) (by decide)
  obtain ⟨s3, r3, pc3, reg3⟩ := run_bge regs (instr_of_mem hc (g + 2) (.BGE c.doutReg .x19 (off13 (g + 2) c.idxQ14a)) (by simp [q1314Part, c, g])) pc2 (by omega) hq14
  have hd_dout : c.doutReg ≠ .x18 ∧ c.doutReg ≠ .x19 ∧ c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ .x30 ∧ c.doutReg ≠ c.nvReg ∧ c.doutReg ≠ c.vReg ∧ c.doutReg ≠ c.nuReg ∧ c.doutReg ≠ c.uReg ∧ c.doutReg ≠ .x11 := by cases roleA <;> cases isPos <;> decide
  have hv_dout1 : s1.getReg c.doutReg = BitVec.ofInt 64 (d2 - 25 * u.norm) := by
    rw [hdout_1, hdout, hx31, ofInt_sub]; congr 1; ring
  have hv_x19_2 : s2.getReg .x19 = BitVec.ofInt 64 (2 * u.norm) := by
    rw [hx19_2, reg1 _ hd_dout.2.2.2.2.2.2.2.1.symm, hnu, ofInt_slli]; congr 1; norm_num; ring
  have hs2_dout : s2.getReg c.doutReg = BitVec.ofInt 64 (d2 - 25 * u.norm) := by
    rw [reg2 _ hd_dout.2.1, hv_dout1]
  have h63 : (30 : Int) * 2^35 < 2^63 := by norm_num
  have hslt_14 : (s2.getReg c.doutReg).slt (s2.getReg .x19) = true ↔ d2 < 27 * u.norm := by
    rw [hs2_dout, hv_x19_2, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r03 : GuardedRunsLE regs image s0 s3 15 15 :=
    (rpre.thenDo ((r1.thenDo r2).thenDo r3)).weaken (by omega) (by omega)
  by_cases hge27 : 27 * u.norm ≤ d2
  · have hnot : ¬ (s2.getReg c.doutReg).slt (s2.getReg .x19) = true := by rw [hslt_14]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc3
    exact step_q14a r03 pc3
      (by rw [reg3, reg2 _ (by decide), reg1 _ hd_dout.2.2.2.2.2.2.2.2.2.symm]; exact ha1)
      (by rw [reg3, reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1 _ hd_dout.2.2.2.2.2.2.2.2.1.symm]; exact hu)
      (by rw [reg3, reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1 _ hd_dout.2.2.2.2.2.2.1.symm]; exact hv)
      (by rw [reg3, reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1 _ hd_dout.2.2.2.2.2.2.2.1.symm]; exact hnu)
      (by rw [reg3, reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1 _ hd_dout.2.2.2.2.2.1.symm]; exact hnv)
      (by rw [reg3, reg2 _ (by decide), reg1 _ hd_dout.1.symm]; exact hx18)
      (by rw [reg3]; exact hv_x19_2)
      (by rw [reg3, reg2 _ (by decide), reg1 _ hd_dout.2.2.2.2.1.symm]; exact hx30)
      (by rw [reg3]; exact hs2_dout)
      hnu1 hnu_lt hnv_lt hge27 hd2_lt
  · have hlt27 : d2 < 27 * u.norm := by omega
    have hslt : (s2.getReg c.doutReg).slt (s2.getReg .x19) = true := hslt_14.mpr hlt27
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc3
    obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_sub regs (instr_of_mem hc (g + 3) (.SUB .x29 .x30 .x18) (by simp [q1314Part, c, g])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_add regs (instr_of_mem hc (g + 4) (.ADD .x29 .x29 c.nuReg) (by simp [q1314Part, c, g])) pc4 (by omega) (by decide)
    obtain ⟨s6, r6, pc6, hx28_6, reg6⟩ := run_addi regs (instr_of_mem hc (g + 5) (.ADDI .x28 .x0 13#12) (by simp [q1314Part, c, g])) pc5 (by omega) (by decide)
    obtain ⟨s7, r7, pc7, hx30_7, reg7⟩ := run_mul regs (instr_of_mem hc (g + 6) (.MUL .x30 .x29 .x28) (by simp [q1314Part, c, g])) pc6 (by omega) (by decide)
    obtain ⟨s8, r8, pc8, hnv_8, reg8⟩ := run_sub regs (instr_of_mem hc (g + 7) (.SUB c.nvReg c.nvReg .x30) (by simp [q1314Part, c, g])) pc7 (by omega) hnvnz
    obtain ⟨s9, r9, pc9, reg9⟩ := run_bgeu regs (instr_of_mem hc (g + 8) (.BGEU c.nvReg c.nuReg (off13 (g + 8) c.idxExitU)) (by simp [q1314Part, c, g])) pc8 (by omega) hexu
    have hd_u : c.uReg ≠ .x19 ∧ c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x30 ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
    have hd_v : c.vReg ≠ .x19 ∧ c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x30 ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
    have hd_nu : c.nuReg ≠ .x19 ∧ c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x30 ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
    have hd_nv : c.nvReg ≠ .x19 ∧ c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x30 := by cases roleA <;> cases isPos <;> decide
    have hd_a1 : Reg.x11 ≠ Reg.x19 ∧ Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
    set v' := v.subMul (c.sgn * 13) u
    have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
    have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 26 * u.norm := by
      dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
      have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
      rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
      constructor <;> linarith
    have hnv'_eq : v'.norm = v.norm - 13 * (d2 - 13 * u.norm) := by
      dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hnv'_le : v'.norm ≤ v.norm := by linarith
    have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (d2 - 14 * u.norm) := by
      rw [hx29_4, reg3, reg2 _ (by decide), reg1 _ hd_dout.2.2.2.2.1.symm, hx30,
        reg3, reg2 _ (by decide), reg1 _ hd_dout.1.symm, hx18, ofInt_sub]; congr 1; ring
    have hv29_5 : s5.getReg .x29 = BitVec.ofInt 64 (d2 - 13 * u.norm) := by
      rw [hx29_5, hv29_4, reg4 _ hd_nu.2.2.1, reg3, reg2 _ hd_nu.1, reg1 _ hd_dout.2.2.2.2.2.2.2.1.symm, hnu, ofInt_add]; congr 1; ring
    have hv28_6 : s6.getReg .x28 = BitVec.ofInt 64 13 := by rw [hx28_6, show s5.getReg .x0 = 0#64 from rfl]; decide
    have hv30_7 : s7.getReg .x30 = BitVec.ofInt 64 (13 * (d2 - 13 * u.norm)) := by
      rw [hx30_7, reg6 _ (by decide), hv29_5, hv28_6, ofInt_mul]; congr 1; ring
    have hvnv_8 : s8.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_8, reg7 _ hd_nv.2.2.2, reg6 _ hd_nv.2.1, reg5 _ hd_nv.2.2.1, reg4 _ hd_nv.2.2.1, reg3, reg2 _ hd_nv.1,
        reg1 _ hd_dout.2.2.2.2.2.1.symm, hnv, hv30_7, ofInt_sub, hnv'_eq]
    have hs8_nu : s8.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg8 _ hd_nu.2.2.2.2, reg7 _ hd_nu.2.2.2.1, reg6 _ hd_nu.2.1, reg5 _ hd_nu.2.2.1, reg4 _ hd_nu.2.2.1, reg3, reg2 _ hd_nu.1, reg1 _ hd_dout.2.2.2.2.2.2.2.1.symm, hnu]
    have hs8_a1 : s8.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg8 _ hd_a1.2.2.2.2, reg7 _ hd_a1.2.2.2.1, reg6 _ hd_a1.2.1, reg5 _ hd_a1.2.2.1, reg4 _ hd_a1.2.2.1, reg3, reg2 _ hd_a1.1, reg1 _ hd_dout.2.2.2.2.2.2.2.2.2.symm, ha1]
    have hs8_u : s8.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg8 _ hd_u.2.2.2.2, reg7 _ hd_u.2.2.2.1, reg6 _ hd_u.2.1, reg5 _ hd_u.2.2.1, reg4 _ hd_u.2.2.1, reg3, reg2 _ hd_u.1, reg1 _ hd_dout.2.2.2.2.2.2.2.2.1.symm, hu]
    have hs8_v : s8.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg8 _ hd_v.2.2.2.2, reg7 _ hd_v.2.2.2.1, reg6 _ hd_v.2.1, reg5 _ hd_v.2.2.1, reg4 _ hd_v.2.2.1, reg3, reg2 _ hd_v.1, reg1 _ hd_dout.2.2.2.2.2.2.1.symm, hv]
    have hs8_dout : s8.getReg c.doutReg = BitVec.ofInt 64 (d2 - 25 * u.norm) := by
      rw [reg8 _ hd_dout.2.2.2.2.2.1, reg7 _ hd_dout.2.2.2.2.1, reg6 _ hd_dout.2.2.1, reg5 _ hd_dout.2.2.2.1, reg4 _ hd_dout.2.2.2.1, reg3, hs2_dout]
    have r09 : GuardedRunsLE regs image s0 s9 22 22 :=
      (r03.thenDo (((((r4.thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9)).weaken (by omega) (by omega)
    have h64 : (2^35 : Int) < 2^64 := by norm_num
    have hult_iff : (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_8, hs8_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · left
      have hnot : ¬ (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc9
      refine ⟨13, 22, s9, r09, ?_, hdone, hd2'_abs,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩))))))))))⟩
      refine ⟨?_, by rw [reg9]; exact hs8_a1, ?_⟩
      · rw [pc9]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg9]; cases roleA <;> cases isPos <;> exact hs8_u
    · right
      have hlt : v'.norm < u.norm := by omega
      have hult : (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true := hult_iff.mpr hlt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc9
      obtain ⟨s10, r10, pc10, hx30_10, reg10⟩ := run_mul regs (instr_of_mem hc (g + 9) (.MUL .x30 c.uReg .x28) (by simp [q1314Part, c, g])) pc9 (by omega) (by decide)
      obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_vop regs (instr_of_mem hc (g + 10) (c.vop c.vReg c.vReg .x30) (by simp [q1314Part, c, g])) pc10 (by omega) hvnz
      have hs11_a1 : s11.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_a1.2.2.2.1, reg9, hs8_a1]
      have hs11_u : s11.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_u.2.2.2.1, reg9, hs8_u]
      have hs11_nu : s11.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nu.2.2.2.1, reg9, hs8_nu]
      have hs11_nv : s11.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nv.2.2.2, reg9, hvnv_8]
      have hs11_dout : s11.getReg c.doutReg = BitVec.ofInt 64 (d2 - 25 * u.norm) := by
        rw [reg11 _ hd_dout.2.2.2.2.2.2.1, reg10 _ hd_dout.2.2.2.2.1, reg9, hs8_dout]
      have hs11_v : s11.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
        have hv10 : s10.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
          rw [reg10 _ hd_v.2.2.2.1, reg9, hs8_v]
        have hx30 : s10.getReg .x30 = BitVec.ofInt 64 (13 * pack u) := by
          rw [hx30_10, reg9, hs8_u, reg9, reg8 _ hd_nv.2.1.symm, reg7 _ (by decide), hv28_6, ofInt_mul]; congr 1; ring
        rw [hv_11, hv10, hx30]; exact vop_pack c u v 13
      have r011 : GuardedRunsLE regs image s0 s11 25 25 :=
        ((r09.thenDo r10).thenDo r11).weaken (by omega) (by omega)
      have hq13s : c.idxQ13s = (g + 11) + 3 := by cases roleA <;> cases isPos <;> rfl
      obtain ⟨hsame, halt⟩ := finish_branch_before_sub (roleA := roleA) (isPos := isPos) (q := 13) (idx := g + 11) (by omega)
        (by rw [← hq13s]; exact instr_of_mem hc (g + 11) (.BGE c.doutReg c.nuReg (off13 (g + 11) c.idxQ13s)) (by simp [q1314Part, c, g]))
        (instr_of_mem hc (g + 12) (.SUB c.doutReg c.nuReg c.doutReg) (by simp [q1314Part, c, g]))
        (instr_of_mem hc (g + 13) (.JAL .x0 (off21 (g + 13) c.idxAlt)) (by simp [q1314Part, c, g]))
        (instr_of_mem hc (g + 14) (.SUB c.doutReg c.doutReg c.nuReg) (by simp [q1314Part, c, g]))
        (instr_of_mem hc (g + 15) (.JAL .x0 (off21 (g + 15) c.idxSame)) (by simp [q1314Part, c, g]))
        pc11 hs11_a1 hs11_u hs11_v hs11_nu hs11_nv hs11_dout hs11_nu
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by rw [hd2'_eq]; ring)
      by_cases hnn : 0 ≤ c.sgn * (2 * u.dot v')
      · obtain ⟨s12, r12, hinv⟩ := hsame hnn
        refine ⟨13, isPos, 28, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
          by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))))))))))⟩
      · obtain ⟨s12, r12, hinv⟩ := halt (lt_of_not_ge hnn)
        refine ⟨13, !isPos, 28, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
          by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))))))))⟩

/-- `q = 12` block (`23*nu ≤ d2 < 25*nu`), entered at `pcOf c.idxQ12` with 14 cycles spent from `ge6`. -/
theorem step_q12 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 14 14)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxQ12)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 20 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 23 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 25 * u.norm) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxQ12
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_q12 roleA isPos
  obtain ⟨s1, r1, pc1, hdout_1, reg1⟩ := run_sub regs (instr_of_mem hc g (.SUB c.doutReg .x28 c.doutReg) (by simp [q12Part, c, g])) hpc (by omega) hdnz
  obtain ⟨s2, r2, pc2, hx29_2, reg2⟩ := run_sub regs (instr_of_mem hc (g + 1) (.SUB .x29 c.dinReg c.doutReg) (by simp [q12Part, c, g])) pc1 (by omega) (by decide)
  obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_addi regs (instr_of_mem hc (g + 2) (.ADDI .x28 .x0 6#12) (by simp [q12Part, c, g])) pc2 (by omega) (by decide)
  obtain ⟨s4, r4, pc4, hx30_4, reg4⟩ := run_mul regs (instr_of_mem hc (g + 3) (.MUL .x30 .x29 .x28) (by simp [q12Part, c, g])) pc3 (by omega) (by decide)
  obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (instr_of_mem hc (g + 4) (.SUB c.nvReg c.nvReg .x30) (by simp [q12Part, c, g])) pc4 (by omega) hnvnz
  obtain ⟨s6, r6, pc6, reg6⟩ := run_bgeu regs (instr_of_mem hc (g + 5) (.BGEU c.nvReg c.nuReg (off13 (g + 5) c.idxExitU)) (by simp [q12Part, c, g])) pc5 (by omega) hexu
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x30 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x30 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x30 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x30 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ .x30 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  set v' := v.subMul (c.sgn * 12) u
  have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
  have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 24 * u.norm := by
    dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
    have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
    rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
    constructor <;> linarith
  have hnv'_eq : v'.norm = v.norm - 12 * (d2 - 12 * u.norm) := by
    dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hnv'_le : v'.norm ≤ v.norm := by linarith
  have hvdout_1 : s1.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
    rw [hdout_1, hx28, hdout, ofInt_sub, hd2'_eq]; congr 1; ring
  have hv29_2 : s2.getReg .x29 = BitVec.ofInt 64 (2 * (d2 - 12 * u.norm)) := by
    rw [hx29_2, reg1 _ hd_din, hd2, hvdout_1, ofInt_sub, hd2'_eq]; congr 1; ring
  have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 6 := by rw [hx28_3, show s2.getReg .x0 = 0#64 from rfl]; decide
  have hv30_4 : s4.getReg .x30 = BitVec.ofInt 64 (12 * (d2 - 12 * u.norm)) := by
    rw [hx30_4, reg3 _ (by decide), hv29_2, hv28_3, ofInt_mul]; congr 1; ring
  have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_5, reg4 _ hd_nv.2.2.1, reg3 _ hd_nv.1, reg2 _ hd_nv.2.1, reg1 _ hd_nv.2.2.2, hnv, hv30_4, ofInt_sub, hnv'_eq]
  have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg5 _ hd_nu.2.2.2.2, reg4 _ hd_nu.2.2.1, reg3 _ hd_nu.1, reg2 _ hd_nu.2.1, reg1 _ hd_nu.2.2.2.1, hnu]
  have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg5 _ hd_a1.2.2.2.2, reg4 _ hd_a1.2.2.1, reg3 _ hd_a1.1, reg2 _ hd_a1.2.1, reg1 _ hd_a1.2.2.2.1, ha1]
  have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg5 _ hd_u.2.2.2.2, reg4 _ hd_u.2.2.1, reg3 _ hd_u.1, reg2 _ hd_u.2.1, reg1 _ hd_u.2.2.2.1, hu]
  have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
    rw [reg5 _ hd_v.2.2.2.2, reg4 _ hd_v.2.2.1, reg3 _ hd_v.1, reg2 _ hd_v.2.1, reg1 _ hd_v.2.2.2.1, hv]
  have hs5_dout : s5.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
    rw [reg5 _ hd_dout.2.2.2, reg4 _ hd_dout.2.2.1, reg3 _ hd_dout.1, reg2 _ hd_dout.2.1, hvdout_1]
  have r06 : GuardedRunsLE regs image s0 s6 21 21 :=
    (rpre.thenDo (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).weaken (by omega) (by omega)
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hult_iff : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hvnv_5, hs5_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    have hnot : ¬ (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc6
    refine ⟨12, 21, s6, r06, ?_, hdone, hd2'_abs,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩)))))))))⟩
    refine ⟨?_, by rw [reg6]; exact hs5_a1, ?_⟩
    · rw [pc6]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg6]; cases roleA <;> cases isPos <;> exact hs5_u
  · right
    have hlt : v'.norm < u.norm := by omega
    have hult : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := hult_iff.mpr hlt
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc6
    obtain ⟨s7, r7, pc7, hx29_7, reg7⟩ := run_slli regs (instr_of_mem hc (g + 6) (.SLLI .x29 c.uReg 1) (by simp [q12Part, c, g])) pc6 (by omega) (by decide)
    obtain ⟨s8, r8, pc8, hx30_8, reg8⟩ := run_mul regs (instr_of_mem hc (g + 7) (.MUL .x30 .x29 .x28) (by simp [q12Part, c, g])) pc7 (by omega) (by decide)
    obtain ⟨s9, r9, pc9, hv_9, reg9⟩ := run_vop regs (instr_of_mem hc (g + 8) (c.vop c.vReg c.vReg .x30) (by simp [q12Part, c, g])) pc8 (by omega) hvnz
    have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_a1.2.2.1, reg7 _ hd_a1.2.1, reg6, hs5_a1]
    have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_u.2.2.1, reg7 _ hd_u.2.1, reg6, hs5_u]
    have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nu.2.2.1, reg7 _ hd_nu.2.1, reg6, hs5_nu]
    have hs9_nv : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nv.2.2.1, reg7 _ hd_nv.2.1, reg6, hvnv_5]
    have hs9_dout : s9.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_dout.2.2.1, reg7 _ hd_dout.2.1, reg6, hs5_dout]
    have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
      have hv8 : s8.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg8 _ hd_v.2.2.1, reg7 _ hd_v.2.1, reg6, hs5_v]
      have hx30 : s8.getReg .x30 = BitVec.ofInt 64 (12 * pack u) := by
        rw [hx30_8, hx29_7, reg6, hs5_u, ofInt_slli, reg7 _ (by decide), reg6, reg5 _ hd_nv.1.symm, reg4 _ (by decide), hv28_3, ofInt_mul]
        congr 1; norm_num; ring
      rw [hv_9, hv8, hx30]; exact vop_pack c u v 12
    have r09 : GuardedRunsLE regs image s0 s9 25 25 :=
      (((r06.thenDo r7).thenDo r8).thenDo r9).weaken (by omega) (by omega)
    have h62 : (2^35 : Int) < 2^62 := by norm_num
    obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 12) (by omega)
      (instr_of_mem hc (g + 9) (.BLT .x0 c.doutReg (off13 (g + 9) c.idxAlt)) (by simp [q12Part, c, g]))
      (instr_of_mem hc (g + 10) (.SUB c.doutReg .x0 c.doutReg) (by simp [q12Part, c, g]))
      (instr_of_mem hc (g + 11) (.JAL .x0 (off21 (g + 11) c.idxSame)) (by simp [q12Part, c, g]))
      pc9 hs9_a1 hs9_u hs9_v hs9_nu hs9_nv hs9_dout (by linarith)
    by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
    · obtain ⟨s10, r10, hinv⟩ := halt hneg
      refine ⟨12, !isPos, 26, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))))))⟩
    · obtain ⟨s10, r10, hinv⟩ := hsame hneg
      refine ⟨12, isPos, 28, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))))))))⟩

/-- `ge21` block (`21*nu ≤ d2`: dispatch `div`, `q13/14a`, `q12`, or execute `q = 11`), entered at `pcOf c.idxGe21` with 10 cycles spent from `ge6`. -/
theorem step_ge21 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 10 10)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxGe21)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 (8 * u.norm))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 6 * u.norm))
    (hx31 : s.getReg .x31 = BitVec.ofInt 64 (5 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 20 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 21 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxGe21
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hdv : c.idxDiv < 950 := by cases roleA <;> cases isPos <;> decide
  have hq1314 : c.idxQ1314 < 950 := by cases roleA <;> cases isPos <;> decide
  have hq12 : c.idxQ12 < 950 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_ge21 roleA isPos
  obtain ⟨s1, r1, pc1, reg1⟩ := run_bge regs (instr_of_mem hc g (.BGE c.doutReg .x18 (off13 g c.idxDiv)) (by simp [ge21Part, c, g])) hpc (by omega) hdv
  have h63 : (30 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hslt_div : (s.getReg c.doutReg).slt (s.getReg .x18) = true ↔ d2 < 28 * u.norm := by
    rw [hdout, hx18, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r01 : GuardedRunsLE regs image s0 s1 11 11 := (rpre.thenDo r1).weaken (by omega) (by omega)
  by_cases hge28 : 28 * u.norm ≤ d2
  · have hnot : ¬ (s.getReg c.doutReg).slt (s.getReg .x18) = true := by rw [hslt_div]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc1
    exact step_div r01 pc1 (by rw [reg1]; exact ha1) (by rw [reg1]; exact hu) (by rw [reg1]; exact hv)
      (by rw [reg1]; exact hnu) (by rw [reg1]; exact hnv) (by rw [reg1]; exact hd2) hnu1 hnu_lt hnv_lt hge28 hd2_lt
  · have hlt28 : d2 < 28 * u.norm := by omega
    have hslt1 : (s.getReg c.doutReg).slt (s.getReg .x18) = true := hslt_div.mpr hlt28
    simp only [hslt1, not_true_eq_false, ↓reduceIte] at pc1
    obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (instr_of_mem hc (g + 1) (.BGE c.doutReg .x31 (off13 (g + 1) c.idxQ1314)) (by simp [ge21Part, c, g])) pc1 (by omega) hq1314
    have hslt_25 : (s1.getReg c.doutReg).slt (s1.getReg .x31) = true ↔ d2 < 25 * u.norm := by
      rw [reg1, reg1, hdout, hx31, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
    have r02 : GuardedRunsLE regs image s0 s2 12 12 := (r01.thenDo r2).weaken (by omega) (by omega)
    by_cases hge25 : 25 * u.norm ≤ d2
    · have hnot : ¬ (s1.getReg c.doutReg).slt (s1.getReg .x31) = true := by rw [hslt_25]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
      exact step_q1314 r02 pc2 (by rw [reg2, reg1]; exact ha1) (by rw [reg2, reg1]; exact hu) (by rw [reg2, reg1]; exact hv)
        (by rw [reg2, reg1]; exact hnu) (by rw [reg2, reg1]; exact hnv) (by rw [reg2, reg1]; exact hx18)
        (by rw [reg2, reg1]; exact hx30) (by rw [reg2, reg1]; exact hx31) (by rw [reg2, reg1]; exact hdout)
        hnu1 hnu_lt hnv_lt hge25 hlt28
    · have hlt25 : d2 < 25 * u.norm := by omega
      have hslt2 : (s1.getReg c.doutReg).slt (s1.getReg .x31) = true := hslt_25.mpr hlt25
      simp only [hslt2, not_true_eq_false, ↓reduceIte] at pc2
      obtain ⟨s3, r3, pc3, hx19_3, reg3⟩ := run_sub regs (instr_of_mem hc (g + 2) (.SUB .x19 .x28 c.nuReg) (by simp [ge21Part, c, g])) pc2 (by omega) (by decide)
      obtain ⟨s4, r4, pc4, reg4⟩ := run_bge regs (instr_of_mem hc (g + 3) (.BGE c.doutReg .x19 (off13 (g + 3) c.idxQ12)) (by simp [ge21Part, c, g])) pc3 (by omega) hq12
      have hv19_3 : s3.getReg .x19 = BitVec.ofInt 64 (3 * u.norm) := by
        rw [hx19_3, reg2, reg1, hx28, reg2, reg1, hnu, ofInt_sub]; congr 1; ring
      have hs3_dout : s3.getReg c.doutReg = BitVec.ofInt 64 (d2 - 20 * u.norm) := by
        rw [reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1, hdout]
      have hslt_23 : (s3.getReg c.doutReg).slt (s3.getReg .x19) = true ↔ d2 < 23 * u.norm := by
        rw [hs3_dout, hv19_3, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
      have r04 : GuardedRunsLE regs image s0 s4 14 14 := ((r02.thenDo r3).thenDo r4).weaken (by omega) (by omega)
      by_cases hge23 : 23 * u.norm ≤ d2
      · have hnot : ¬ (s3.getReg c.doutReg).slt (s3.getReg .x19) = true := by rw [hslt_23]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc4
        exact step_q12 r04 pc4
          (by rw [reg4, reg3 _ (by decide), reg2, reg1]; exact ha1)
          (by rw [reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1]; exact hu)
          (by rw [reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1]; exact hv)
          (by rw [reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1]; exact hnu)
          (by rw [reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1]; exact hnv)
          (by rw [reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1]; exact hd2)
          (by rw [reg4, reg3 _ (by decide), reg2, reg1]; exact hx28)
          (by rw [reg4]; exact hs3_dout) hnu1 hnu_lt hnv_lt hge23 hlt25
      · have hlt23 : d2 < 23 * u.norm := by omega
        have hslt3 : (s3.getReg c.doutReg).slt (s3.getReg .x19) = true := hslt_23.mpr hlt23
        simp only [hslt3, not_true_eq_false, ↓reduceIte] at pc4
        obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_sub regs (instr_of_mem hc (g + 4) (.SUB .x29 .x30 .x31) (by simp [ge21Part, c, g])) pc4 (by omega) (by decide)
        obtain ⟨s6, r6, pc6, hx28_6, reg6⟩ := run_addi regs (instr_of_mem hc (g + 5) (.ADDI .x28 .x0 11#12) (by simp [ge21Part, c, g])) pc5 (by omega) (by decide)
        obtain ⟨s7, r7, pc7, hx30_7, reg7⟩ := run_mul regs (instr_of_mem hc (g + 6) (.MUL .x30 .x29 .x28) (by simp [ge21Part, c, g])) pc6 (by omega) (by decide)
        obtain ⟨s8, r8, pc8, hnv_8, reg8⟩ := run_sub regs (instr_of_mem hc (g + 7) (.SUB c.nvReg c.nvReg .x30) (by simp [ge21Part, c, g])) pc7 (by omega) hnvnz
        obtain ⟨s9, r9, pc9, reg9⟩ := run_bgeu regs (instr_of_mem hc (g + 8) (.BGEU c.nvReg c.nuReg (off13 (g + 8) c.idxExitU)) (by simp [ge21Part, c, g])) pc8 (by omega) hexu
        have hd_u : c.uReg ≠ .x19 ∧ c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x30 ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
        have hd_v : c.vReg ≠ .x19 ∧ c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x30 ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
        have hd_nu : c.nuReg ≠ .x19 ∧ c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x30 ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
        have hd_nv : c.nvReg ≠ .x19 ∧ c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x30 := by cases roleA <;> cases isPos <;> decide
        have hd_dout : c.doutReg ≠ .x19 ∧ c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ .x30 ∧ c.doutReg ≠ c.nvReg ∧ c.doutReg ≠ c.vReg := by cases roleA <;> cases isPos <;> decide
        have hd_a1 : Reg.x11 ≠ Reg.x19 ∧ Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
        set v' := v.subMul (c.sgn * 11) u
        have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
        have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 22 * u.norm := by
          dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
        have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
          have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
          rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
          constructor <;> linarith
        have hnv'_eq : v'.norm = v.norm - 11 * (d2 - 11 * u.norm) := by
          dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
        have hnv'_le : v'.norm ≤ v.norm := by linarith
        have hv29_5 : s5.getReg .x29 = BitVec.ofInt 64 (d2 - 11 * u.norm) := by
          rw [hx29_5, reg4, reg3 _ (by decide), reg2, reg1, hx30, reg4, reg3 _ (by decide), reg2, reg1, hx31, ofInt_sub]; congr 1; ring
        have hv28_6 : s6.getReg .x28 = BitVec.ofInt 64 11 := by rw [hx28_6, show s5.getReg .x0 = 0#64 from rfl]; decide
        have hv30_7 : s7.getReg .x30 = BitVec.ofInt 64 (11 * (d2 - 11 * u.norm)) := by
          rw [hx30_7, reg6 _ (by decide), hv29_5, hv28_6, ofInt_mul]; congr 1; ring
        have hvnv_8 : s8.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
          rw [hnv_8, reg7 _ hd_nv.2.2.2, reg6 _ hd_nv.2.1, reg5 _ hd_nv.2.2.1, reg4, reg3 _ hd_nv.1, reg2, reg1, hnv, hv30_7, ofInt_sub, hnv'_eq]
        have hs8_nu : s8.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
          rw [reg8 _ hd_nu.2.2.2.2, reg7 _ hd_nu.2.2.2.1, reg6 _ hd_nu.2.1, reg5 _ hd_nu.2.2.1, reg4, reg3 _ hd_nu.1, reg2, reg1, hnu]
        have hs8_a1 : s8.getReg .x11 = BitVec.ofNat 64 outBase := by
          rw [reg8 _ hd_a1.2.2.2.2, reg7 _ hd_a1.2.2.2.1, reg6 _ hd_a1.2.1, reg5 _ hd_a1.2.2.1, reg4, reg3 _ hd_a1.1, reg2, reg1, ha1]
        have hs8_u : s8.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
          rw [reg8 _ hd_u.2.2.2.2, reg7 _ hd_u.2.2.2.1, reg6 _ hd_u.2.1, reg5 _ hd_u.2.2.1, reg4, reg3 _ hd_u.1, reg2, reg1, hu]
        have hs8_v : s8.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
          rw [reg8 _ hd_v.2.2.2.2, reg7 _ hd_v.2.2.2.1, reg6 _ hd_v.2.1, reg5 _ hd_v.2.2.1, reg4, reg3 _ hd_v.1, reg2, reg1, hv]
        have hs8_dout : s8.getReg c.doutReg = BitVec.ofInt 64 (d2 - 20 * u.norm) := by
          rw [reg8 _ hd_dout.2.2.2.2.1, reg7 _ hd_dout.2.2.2.1, reg6 _ hd_dout.2.1, reg5 _ hd_dout.2.2.1, reg4, hs3_dout]
        have r09 : GuardedRunsLE regs image s0 s9 20 20 :=
          (r04.thenDo ((((r5.thenDo r6).thenDo r7).thenDo r8).thenDo r9)).weaken (by omega) (by omega)
        have h64 : (2^35 : Int) < 2^64 := by norm_num
        have hult_iff : (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
          rw [hvnv_8, hs8_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
        by_cases hdone : u.norm ≤ v'.norm
        · left
          have hnot : ¬ (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true := by rw [hult_iff]; omega
          simp only [hnot, not_false_eq_true, ↓reduceIte] at pc9
          refine ⟨11, 20, s9, r09, ?_, hdone, hd2'_abs,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩))))))))⟩
          refine ⟨?_, by rw [reg9]; exact hs8_a1, ?_⟩
          · rw [pc9]; congr 1; cases roleA <;> cases isPos <;> rfl
          · rw [reg9]; cases roleA <;> cases isPos <;> exact hs8_u
        · right
          have hlt : v'.norm < u.norm := by omega
          have hult : (s8.getReg c.nvReg).ult (s8.getReg c.nuReg) = true := hult_iff.mpr hlt
          simp only [hult, not_true_eq_false, ↓reduceIte] at pc9
          obtain ⟨s10, r10, pc10, hx30_10, reg10⟩ := run_mul regs (instr_of_mem hc (g + 9) (.MUL .x30 c.uReg .x28) (by simp [ge21Part, c, g])) pc9 (by omega) (by decide)
          obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_vop regs (instr_of_mem hc (g + 10) (c.vop c.vReg c.vReg .x30) (by simp [ge21Part, c, g])) pc10 (by omega) hvnz
          obtain ⟨s12, r12, pc12, hx28_12, reg12⟩ := run_slli regs (instr_of_mem hc (g + 11) (.SLLI .x28 c.nuReg 1) (by simp [ge21Part, c, g])) pc11 (by omega) (by decide)
          have hs12_a1 : s12.getReg .x11 = BitVec.ofNat 64 outBase := by
            rw [reg12 _ hd_a1.2.1, reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_a1.2.2.2.1, reg9, hs8_a1]
          have hs12_u : s12.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
            rw [reg12 _ hd_u.2.1, reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_u.2.2.2.1, reg9, hs8_u]
          have hs12_nu : s12.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
            rw [reg12 _ hd_nu.2.1, reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nu.2.2.2.1, reg9, hs8_nu]
          have hs12_nv : s12.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
            rw [reg12 _ hd_nv.2.1, reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nv.2.2.2, reg9, hvnv_8]
          have hs12_dout : s12.getReg c.doutReg = BitVec.ofInt 64 (d2 - 20 * u.norm) := by
            rw [reg12 _ hd_dout.2.1, reg11 _ hd_dout.2.2.2.2.2, reg10 _ hd_dout.2.2.2.1, reg9, hs8_dout]
          have hs12_x28 : s12.getReg .x28 = BitVec.ofInt 64 (2 * u.norm) := by
            rw [hx28_12, reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nu.2.2.2.1, reg9, hs8_nu, ofInt_slli]; congr 1; norm_num; ring
          have hs12_v : s12.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
            have hv10 : s10.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
              rw [reg10 _ hd_v.2.2.2.1, reg9, hs8_v]
            have hx30 : s10.getReg .x30 = BitVec.ofInt 64 (11 * pack u) := by
              rw [hx30_10, reg9, hs8_u, reg9, reg8 _ hd_nv.2.1.symm, reg7 _ (by decide), hv28_6, ofInt_mul]; congr 1; ring
            rw [reg12 _ hd_v.2.1, hv_11, hv10, hx30]; exact vop_pack c u v 11
          have r012 : GuardedRunsLE regs image s0 s12 24 24 :=
            (((r09.thenDo r10).thenDo r11).thenDo r12).weaken (by omega) (by omega)
          have hq11s : c.idxQ11s = (g + 12) + 3 := by cases roleA <;> cases isPos <;> rfl
          obtain ⟨hsame, halt⟩ := finish_branch_before_sub (roleA := roleA) (isPos := isPos) (q := 11) (idx := g + 12) (by omega)
            (by rw [← hq11s]; exact instr_of_mem hc (g + 12) (.BGE c.doutReg .x28 (off13 (g + 12) c.idxQ11s)) (by simp [ge21Part, c, g]))
            (instr_of_mem hc (g + 13) (.SUB c.doutReg .x28 c.doutReg) (by simp [ge21Part, c, g]))
            (instr_of_mem hc (g + 14) (.JAL .x0 (off21 (g + 14) c.idxAlt)) (by simp [ge21Part, c, g]))
            (instr_of_mem hc (g + 15) (.SUB c.doutReg c.doutReg .x28) (by simp [ge21Part, c, g]))
            (instr_of_mem hc (g + 16) (.JAL .x0 (off21 (g + 16) c.idxSame)) (by simp [ge21Part, c, g]))
            pc12 hs12_a1 hs12_u hs12_v hs12_nu hs12_nv hs12_dout hs12_x28
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by rw [hd2'_eq]; ring)
          by_cases hnn : 0 ≤ c.sgn * (2 * u.dot v')
          · obtain ⟨s13, r13, hinv⟩ := hsame hnn
            refine ⟨11, isPos, 27, s13, (r012.thenDo r13).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
              by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))))))⟩
          · obtain ⟨s13, r13, hinv⟩ := halt (lt_of_not_ge hnn)
            refine ⟨11, !isPos, 27, s13, (r012.thenDo r13).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
              by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))))⟩

/-- `q = 10` block (`19*nu ≤ d2 < 21*nu`), entered at `pcOf c.idxQ10` with 12 cycles spent from `ge6`. -/
theorem step_q10 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 12 12)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxQ10)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 6 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 20 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 19 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 21 * u.norm) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxQ10
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_q10 roleA isPos
  obtain ⟨s1, r1, pc1, hx29_1, reg1⟩ := run_sub regs (instr_of_mem hc g (.SUB .x29 .x30 .x28) (by simp [q10Part, c, g])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hx28_2, reg2⟩ := run_addi regs (instr_of_mem hc (g + 1) (.ADDI .x28 .x0 10#12) (by simp [q10Part, c, g])) pc1 (by omega) (by decide)
  obtain ⟨s3, r3, pc3, hx30_3, reg3⟩ := run_mul regs (instr_of_mem hc (g + 2) (.MUL .x30 .x29 .x28) (by simp [q10Part, c, g])) pc2 (by omega) (by decide)
  obtain ⟨s4, r4, pc4, hnv_4, reg4⟩ := run_sub regs (instr_of_mem hc (g + 3) (.SUB c.nvReg c.nvReg .x30) (by simp [q10Part, c, g])) pc3 (by omega) hnvnz
  obtain ⟨s5, r5, pc5, reg5⟩ := run_bgeu regs (instr_of_mem hc (g + 4) (.BGEU c.nvReg c.nuReg (off13 (g + 4) c.idxExitU)) (by simp [q10Part, c, g])) pc4 (by omega) hexu
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x30 ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x30 ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x30 ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x30 := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ .x30 ∧ c.doutReg ≠ c.nvReg ∧ c.doutReg ≠ c.vReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  set v' := v.subMul (c.sgn * 10) u
  have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
  have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 20 * u.norm := by
    dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
    have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
    rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
    constructor <;> linarith
  have hnv'_eq : v'.norm = v.norm - 10 * (d2 - 10 * u.norm) := by
    dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hnv'_le : v'.norm ≤ v.norm := by linarith
  have hv29_1 : s1.getReg .x29 = BitVec.ofInt 64 (d2 - 10 * u.norm) := by
    rw [hx29_1, hx30, hx28, ofInt_sub]; congr 1; ring
  have hv28_2 : s2.getReg .x28 = BitVec.ofInt 64 10 := by rw [hx28_2, show s1.getReg .x0 = 0#64 from rfl]; decide
  have hv30_3 : s3.getReg .x30 = BitVec.ofInt 64 (10 * (d2 - 10 * u.norm)) := by
    rw [hx30_3, reg2 _ (by decide), hv29_1, hv28_2, ofInt_mul]; congr 1; ring
  have hvnv_4 : s4.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_4, reg3 _ hd_nv.2.2, reg2 _ hd_nv.1, reg1 _ hd_nv.2.1, hnv, hv30_3, ofInt_sub, hnv'_eq]
  have hs4_nu : s4.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg4 _ hd_nu.2.2.2, reg3 _ hd_nu.2.2.1, reg2 _ hd_nu.1, reg1 _ hd_nu.2.1, hnu]
  have hs4_a1 : s4.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg4 _ hd_a1.2.2.2, reg3 _ hd_a1.2.2.1, reg2 _ hd_a1.1, reg1 _ hd_a1.2.1, ha1]
  have hs4_u : s4.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg4 _ hd_u.2.2.2, reg3 _ hd_u.2.2.1, reg2 _ hd_u.1, reg1 _ hd_u.2.1, hu]
  have hs4_v : s4.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
    rw [reg4 _ hd_v.2.2.2, reg3 _ hd_v.2.2.1, reg2 _ hd_v.1, reg1 _ hd_v.2.1, hv]
  have hs4_dout : s4.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
    rw [reg4 _ hd_dout.2.2.2.1, reg3 _ hd_dout.2.2.1, reg2 _ hd_dout.1, reg1 _ hd_dout.2.1, hdout, hd2'_eq]
  have r05 : GuardedRunsLE regs image s0 s5 18 18 :=
    (rpre.thenDo ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).weaken (by omega) (by omega)
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hult_iff : (s4.getReg c.nvReg).ult (s4.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hvnv_4, hs4_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    have hnot : ¬ (s4.getReg c.nvReg).ult (s4.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc5
    refine ⟨10, 18, s5, r05, ?_, hdone, hd2'_abs,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩)))))))⟩
    refine ⟨?_, by rw [reg5]; exact hs4_a1, ?_⟩
    · rw [pc5]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg5]; cases roleA <;> cases isPos <;> exact hs4_u
  · right
    have hlt : v'.norm < u.norm := by omega
    have hult : (s4.getReg c.nvReg).ult (s4.getReg c.nuReg) = true := hult_iff.mpr hlt
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc5
    obtain ⟨s6, r6, pc6, hx30_6, reg6⟩ := run_mul regs (instr_of_mem hc (g + 5) (.MUL .x30 c.uReg .x28) (by simp [q10Part, c, g])) pc5 (by omega) (by decide)
    obtain ⟨s7, r7, pc7, hv_7, reg7⟩ := run_vop regs (instr_of_mem hc (g + 6) (c.vop c.vReg c.vReg .x30) (by simp [q10Part, c, g])) pc6 (by omega) hvnz
    have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6 _ hd_a1.2.2.1, reg5, hs4_a1]
    have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6 _ hd_u.2.2.1, reg5, hs4_u]
    have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6 _ hd_nu.2.2.1, reg5, hs4_nu]
    have hs7_nv : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6 _ hd_nv.2.2, reg5, hvnv_4]
    have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
      rw [reg7 _ hd_dout.2.2.2.2, reg6 _ hd_dout.2.2.1, reg5, hs4_dout]
    have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
      have hv6 : s6.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg6 _ hd_v.2.2.1, reg5, hs4_v]
      have hx30 : s6.getReg .x30 = BitVec.ofInt 64 (10 * pack u) := by
        rw [hx30_6, reg5, hs4_u, reg5, reg4 _ hd_nv.1.symm, reg3 _ (by decide), hv28_2, ofInt_mul]; congr 1; ring
      rw [hv_7, hv6, hx30]; exact vop_pack c u v 10
    have r07 : GuardedRunsLE regs image s0 s7 21 21 :=
      ((r05.thenDo r6).thenDo r7).weaken (by omega) (by omega)
    have h62 : (2^35 : Int) < 2^62 := by norm_num
    obtain ⟨hsame, halt⟩ := finish_sign_tail_same_first (roleA := roleA) (isPos := isPos) (q := 10) (by omega)
      (instr_of_mem hc (g + 7) (.BGE c.doutReg .x0 (off13 (g + 7) c.idxSame)) (by simp [q10Part, c, g]))
      (instr_of_mem hc (g + 8) (.SUB c.doutReg .x0 c.doutReg) (by simp [q10Part, c, g]))
      (instr_of_mem hc (g + 9) (.JAL .x0 (off21 (g + 9) c.idxAlt)) (by simp [q10Part, c, g]))
      pc7 hs7_a1 hs7_u hs7_v hs7_nu hs7_nv hs7_dout (by linarith)
    by_cases hnn : 0 ≤ c.sgn * (2 * u.dot v')
    · obtain ⟨s8, r8, hinv⟩ := hsame hnn
      refine ⟨10, isPos, 22, s8, (r07.thenDo r8).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))⟩
    · obtain ⟨s8, r8, hinv⟩ := halt (lt_of_not_ge hnn)
      refine ⟨10, !isPos, 24, s8, (r07.thenDo r8).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))))⟩

/-- `ge17` block (`17*nu ≤ d2`: dispatch `ge21`, `q10`, or execute `q = 9`), entered at `pcOf c.idxGe17` with 8 cycles spent from `ge6`. -/
theorem step_ge17 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 8 8)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxGe17)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 (8 * u.norm))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 6 * u.norm))
    (hx31 : s.getReg .x31 = BitVec.ofInt 64 (5 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 12 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 17 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxGe17
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hg21 : c.idxGe21 < 950 := by cases roleA <;> cases isPos <;> decide
  have hq10 : c.idxQ10 < 950 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_ge17 roleA isPos
  obtain ⟨s1, r1, pc1, hdout_1, reg1⟩ := run_sub regs (instr_of_mem hc g (.SUB c.doutReg c.doutReg .x18) (by simp [ge17Part, c, g])) hpc (by omega) hdnz
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (instr_of_mem hc (g + 1) (.BGE c.doutReg c.nuReg (off13 (g + 1) c.idxGe21)) (by simp [ge17Part, c, g])) pc1 (by omega) hg21
  have hd_dout : c.doutReg ≠ .x18 ∧ c.doutReg ≠ .x19 ∧ c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ .x30 ∧ c.doutReg ≠ .x31 ∧ c.doutReg ≠ c.nvReg ∧ c.doutReg ≠ c.vReg ∧ c.doutReg ≠ c.nuReg ∧ c.doutReg ≠ c.uReg ∧ c.doutReg ≠ c.dinReg ∧ c.doutReg ≠ .x11 := by cases roleA <;> cases isPos <;> decide
  have hvdout_1 : s1.getReg c.doutReg = BitVec.ofInt 64 (d2 - 20 * u.norm) := by
    rw [hdout_1, hdout, hx18, ofInt_sub]; congr 1; ring
  have hs1_nu : s1.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg1 _ hd_dout.2.2.2.2.2.2.2.2.1.symm, hnu]
  have h63 : (30 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hslt_21 : (s1.getReg c.doutReg).slt (s1.getReg c.nuReg) = true ↔ d2 < 21 * u.norm := by
    rw [hvdout_1, hs1_nu, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r02 : GuardedRunsLE regs image s0 s2 10 10 := ((rpre.thenDo r1).thenDo r2).weaken (by omega) (by omega)
  by_cases hge21 : 21 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg c.doutReg).slt (s1.getReg c.nuReg) = true := by rw [hslt_21]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact step_ge21 r02 pc2
      (by rw [reg2, reg1 _ hd_dout.2.2.2.2.2.2.2.2.2.2.2.symm]; exact ha1)
      (by rw [reg2, reg1 _ hd_dout.2.2.2.2.2.2.2.2.2.1.symm]; exact hu)
      (by rw [reg2, reg1 _ hd_dout.2.2.2.2.2.2.2.1.symm]; exact hv)
      (by rw [reg2]; exact hs1_nu)
      (by rw [reg2, reg1 _ hd_dout.2.2.2.2.2.2.1.symm]; exact hnv)
      (by rw [reg2, reg1 _ hd_dout.2.2.2.2.2.2.2.2.2.2.1.symm]; exact hd2)
      (by rw [reg2, reg1 _ hd_dout.1.symm]; exact hx18)
      (by rw [reg2, reg1 _ hd_dout.2.2.1.symm]; exact hx28)
      (by rw [reg2, reg1 _ hd_dout.2.2.2.2.1.symm]; exact hx30)
      (by rw [reg2, reg1 _ hd_dout.2.2.2.2.2.1.symm]; exact hx31)
      (by rw [reg2]; exact hvdout_1) hnu1 hnu_lt hnv_lt hge21 hd2_lt
  · have hlt21 : d2 < 21 * u.norm := by omega
    have hslt1 : (s1.getReg c.doutReg).slt (s1.getReg c.nuReg) = true := hslt_21.mpr hlt21
    simp only [hslt1, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, hx19_3, reg3⟩ := run_add regs (instr_of_mem hc (g + 2) (.ADD .x19 c.doutReg c.nuReg) (by simp [ge17Part, c, g])) pc2 (by omega) (by decide)
    obtain ⟨s4, r4, pc4, reg4⟩ := run_bge regs (instr_of_mem hc (g + 3) (.BGE .x19 .x0 (off13 (g + 3) c.idxQ10)) (by simp [ge17Part, c, g])) pc3 (by omega) hq10
    have hv19_3 : s3.getReg .x19 = BitVec.ofInt 64 (d2 - 19 * u.norm) := by
      rw [hx19_3, reg2, hvdout_1, reg2, hs1_nu, ofInt_add]; congr 1; ring
    have hslt_19 : (s3.getReg .x19).slt (s3.getReg .x0) = true ↔ d2 < 19 * u.norm := by
      rw [hv19_3, show s3.getReg .x0 = BitVec.ofInt 64 0 from rfl, ofInt_slt_iff (by linarith) (by linarith) (by norm_num) (by norm_num)]; omega
    have r04 : GuardedRunsLE regs image s0 s4 12 12 := ((r02.thenDo r3).thenDo r4).weaken (by omega) (by omega)
    by_cases hge19 : 19 * u.norm ≤ d2
    · have hnot : ¬ (s3.getReg .x19).slt (s3.getReg .x0) = true := by rw [hslt_19]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc4
      exact step_q10 r04 pc4
        (by rw [reg4, reg3 _ (by decide), reg2, reg1 _ hd_dout.2.2.2.2.2.2.2.2.2.2.2.symm]; exact ha1)
        (by rw [reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1 _ hd_dout.2.2.2.2.2.2.2.2.2.1.symm]; exact hu)
        (by rw [reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1 _ hd_dout.2.2.2.2.2.2.2.1.symm]; exact hv)
        (by rw [reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2]; exact hs1_nu)
        (by rw [reg4, reg3 _ (by cases roleA <;> cases isPos <;> decide), reg2, reg1 _ hd_dout.2.2.2.2.2.2.1.symm]; exact hnv)
        (by rw [reg4, reg3 _ (by decide), reg2, reg1 _ hd_dout.2.2.1.symm]; exact hx28)
        (by rw [reg4, reg3 _ (by decide), reg2, reg1 _ hd_dout.2.2.2.2.1.symm]; exact hx30)
        (by rw [reg4, reg3 _ hd_dout.2.1, reg2]; exact hvdout_1) hnu1 hnu_lt hnv_lt hge19 hlt21
    · have hlt19 : d2 < 19 * u.norm := by omega
      have hslt2 : (s3.getReg .x19).slt (s3.getReg .x0) = true := hslt_19.mpr hlt19
      simp only [hslt2, not_true_eq_false, ↓reduceIte] at pc4
      obtain ⟨s5, r5, pc5, hx30_5, reg5⟩ := run_sub regs (instr_of_mem hc (g + 4) (.SUB .x30 .x30 .x28) (by simp [ge17Part, c, g])) pc4 (by omega) (by decide)
      obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (instr_of_mem hc (g + 5) (.ADD .x29 .x30 c.nuReg) (by simp [ge17Part, c, g])) pc5 (by omega) (by decide)
      obtain ⟨s7, r7, pc7, hx28_7, reg7⟩ := run_slli regs (instr_of_mem hc (g + 6) (.SLLI .x28 .x29 3) (by simp [ge17Part, c, g])) pc6 (by omega) (by decide)
      obtain ⟨s8, r8, pc8, hx28_8, reg8⟩ := run_add regs (instr_of_mem hc (g + 7) (.ADD .x28 .x28 .x29) (by simp [ge17Part, c, g])) pc7 (by omega) (by decide)
      obtain ⟨s9, r9, pc9, hnv_9, reg9⟩ := run_sub regs (instr_of_mem hc (g + 8) (.SUB c.nvReg c.nvReg .x28) (by simp [ge17Part, c, g])) pc8 (by omega) hnvnz
      obtain ⟨s10, r10, pc10, reg10⟩ := run_bgeu regs (instr_of_mem hc (g + 9) (.BGEU c.nvReg c.nuReg (off13 (g + 9) c.idxExitU)) (by simp [ge17Part, c, g])) pc9 (by omega) hexu
      have hd_u : c.uReg ≠ .x19 ∧ c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x30 ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_v : c.vReg ≠ .x19 ∧ c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x30 ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_nu : c.nuReg ≠ .x19 ∧ c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x30 ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_nv : c.nvReg ≠ .x19 ∧ c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x30 := by cases roleA <;> cases isPos <;> decide
      have hd_a1 : Reg.x11 ≠ Reg.x19 ∧ Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      set v' := v.subMul (c.sgn * 9) u
      have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
      have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 18 * u.norm := by
        dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
      have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
        constructor <;> linarith
      have hnv'_eq : v'.norm = v.norm - 9 * (d2 - 9 * u.norm) := by
        dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
      have hnv'_le : v'.norm ≤ v.norm := by linarith
      have hv30_5 : s5.getReg .x30 = BitVec.ofInt 64 (d2 - 10 * u.norm) := by
        rw [hx30_5, reg4, reg3 _ (by decide), reg2, reg1 _ hd_dout.2.2.2.2.1.symm, hx30,
          reg4, reg3 _ (by decide), reg2, reg1 _ hd_dout.2.2.1.symm, hx28, ofInt_sub]; congr 1; ring
      have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (d2 - 9 * u.norm) := by
        rw [hx29_6, hv30_5, reg5 _ hd_nu.2.2.2.1, reg4, reg3 _ hd_nu.1, reg2, hs1_nu, ofInt_add]; congr 1; ring
      have hv28_7 : s7.getReg .x28 = BitVec.ofInt 64 (8 * (d2 - 9 * u.norm)) := by
        rw [hx28_7, hv29_6, ofInt_slli]; congr 1; norm_num; ring
      have hv28_8 : s8.getReg .x28 = BitVec.ofInt 64 (9 * (d2 - 9 * u.norm)) := by
        rw [hx28_8, hv28_7, reg7 _ (by decide), hv29_6, ofInt_add]; congr 1; ring
      have hvnv_9 : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [hnv_9, reg8 _ hd_nv.2.1, reg7 _ hd_nv.2.1, reg6 _ hd_nv.2.2.1, reg5 _ hd_nv.2.2.2, reg4, reg3 _ hd_nv.1, reg2,
          reg1 _ hd_dout.2.2.2.2.2.2.1.symm, hnv, hv28_8, ofInt_sub, hnv'_eq]
      have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg9 _ hd_nu.2.2.2.2, reg8 _ hd_nu.2.1, reg7 _ hd_nu.2.1, reg6 _ hd_nu.2.2.1, reg5 _ hd_nu.2.2.2.1, reg4, reg3 _ hd_nu.1, reg2, hs1_nu]
      have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg9 _ hd_a1.2.2.2.2, reg8 _ hd_a1.2.1, reg7 _ hd_a1.2.1, reg6 _ hd_a1.2.2.1, reg5 _ hd_a1.2.2.2.1, reg4, reg3 _ hd_a1.1, reg2, reg1 _ hd_dout.2.2.2.2.2.2.2.2.2.2.2.symm, ha1]
      have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg9 _ hd_u.2.2.2.2, reg8 _ hd_u.2.1, reg7 _ hd_u.2.1, reg6 _ hd_u.2.2.1, reg5 _ hd_u.2.2.2.1, reg4, reg3 _ hd_u.1, reg2, reg1 _ hd_dout.2.2.2.2.2.2.2.2.2.1.symm, hu]
      have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg9 _ hd_v.2.2.2.2, reg8 _ hd_v.2.1, reg7 _ hd_v.2.1, reg6 _ hd_v.2.2.1, reg5 _ hd_v.2.2.2.1, reg4, reg3 _ hd_v.1, reg2, reg1 _ hd_dout.2.2.2.2.2.2.2.1.symm, hv]
      have r010 : GuardedRunsLE regs image s0 s10 18 18 :=
        (r04.thenDo (((((r5.thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10)).weaken (by omega) (by omega)
      have h64 : (2^35 : Int) < 2^64 := by norm_num
      have hult_iff : (s9.getReg c.nvReg).ult (s9.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
        rw [hvnv_9, hs9_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
      by_cases hdone : u.norm ≤ v'.norm
      · left
        have hnot : ¬ (s9.getReg c.nvReg).ult (s9.getReg c.nuReg) = true := by rw [hult_iff]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc10
        refine ⟨9, 18, s10, r010, ?_, hdone, hd2'_abs,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩))))))⟩
        refine ⟨?_, by rw [reg10]; exact hs9_a1, ?_⟩
        · rw [pc10]; congr 1; cases roleA <;> cases isPos <;> rfl
        · rw [reg10]; cases roleA <;> cases isPos <;> exact hs9_u
      · right
        have hlt : v'.norm < u.norm := by omega
        have hult : (s9.getReg c.nvReg).ult (s9.getReg c.nuReg) = true := hult_iff.mpr hlt
        simp only [hult, not_true_eq_false, ↓reduceIte] at pc10
        obtain ⟨s11, r11, pc11, hx28_11, reg11⟩ := run_slli regs (instr_of_mem hc (g + 10) (.SLLI .x28 c.uReg 3) (by simp [ge17Part, c, g])) pc10 (by omega) (by decide)
        obtain ⟨s12, r12, pc12, hx28_12, reg12⟩ := run_add regs (instr_of_mem hc (g + 11) (.ADD .x28 .x28 c.uReg) (by simp [ge17Part, c, g])) pc11 (by omega) (by decide)
        obtain ⟨s13, r13, pc13, hv_13, reg13⟩ := run_vop regs (instr_of_mem hc (g + 12) (c.vop c.vReg c.vReg .x28) (by simp [ge17Part, c, g])) pc12 (by omega) hvnz
        have hs13_a1 : s13.getReg .x11 = BitVec.ofNat 64 outBase := by
          rw [reg13 _ (by cases roleA <;> cases isPos <;> decide), reg12 _ hd_a1.2.1, reg11 _ hd_a1.2.1, reg10, hs9_a1]
        have hs13_u : s13.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
          rw [reg13 _ (by cases roleA <;> cases isPos <;> decide), reg12 _ hd_u.2.1, reg11 _ hd_u.2.1, reg10, hs9_u]
        have hs13_nu : s13.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
          rw [reg13 _ (by cases roleA <;> cases isPos <;> decide), reg12 _ hd_nu.2.1, reg11 _ hd_nu.2.1, reg10, hs9_nu]
        have hs13_nv : s13.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
          rw [reg13 _ (by cases roleA <;> cases isPos <;> decide), reg12 _ hd_nv.2.1, reg11 _ hd_nv.2.1, reg10, hvnv_9]
        have hs13_v : s13.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
          have hv12 : s12.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
            rw [reg12 _ hd_v.2.1, reg11 _ hd_v.2.1, reg10, hs9_v]
          have hx28' : s12.getReg .x28 = BitVec.ofInt 64 (9 * pack u) := by
            rw [hx28_12, hx28_11, reg11 _ hd_u.2.1, reg10, hs9_u, ofInt_slli, ofInt_add]; congr 1; norm_num; ring
          rw [hv_13, hv12, hx28']; exact vop_pack c u v 9
        have hs13_x30 : s13.getReg .x30 = BitVec.ofInt 64 (d2 - 10 * u.norm) := by
          rw [reg13 _ (by cases roleA <;> cases isPos <;> decide), reg12 _ (by decide), reg11 _ (by decide), reg10,
            reg9 _ hd_nv.2.2.2.symm, reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hv30_5]
        have hs13_x18 : s13.getReg .x18 = BitVec.ofInt 64 (8 * u.norm) := by
          rw [reg13 _ (by cases roleA <;> cases isPos <;> decide), reg12 _ (by decide), reg11 _ (by decide), reg10,
            reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide),
            reg5 _ (by decide), reg4, reg3 _ (by decide), reg2, reg1 _ hd_dout.1.symm, hx18]
        have r013 : GuardedRunsLE regs image s0 s13 21 21 :=
          (((r010.thenDo r11).thenDo r12).thenDo r13).weaken (by omega) (by omega)
        have hq9s : c.idxQ9s = (g + 13) + 3 := by cases roleA <;> cases isPos <;> rfl
        obtain ⟨hsame, halt⟩ := finish_branch_before_sub (roleA := roleA) (isPos := isPos) (q := 9) (idx := g + 13) (by omega)
          (by rw [← hq9s]; exact instr_of_mem hc (g + 13) (.BGE .x30 .x18 (off13 (g + 13) c.idxQ9s)) (by simp [ge17Part, c, g]))
          (instr_of_mem hc (g + 14) (.SUB c.doutReg .x18 .x30) (by simp [ge17Part, c, g]))
          (instr_of_mem hc (g + 15) (.JAL .x0 (off21 (g + 15) c.idxAlt)) (by simp [ge17Part, c, g]))
          (instr_of_mem hc (g + 16) (.SUB c.doutReg .x30 .x18) (by simp [ge17Part, c, g]))
          (instr_of_mem hc (g + 17) (.JAL .x0 (off21 (g + 17) c.idxSame)) (by simp [ge17Part, c, g]))
          pc13 hs13_a1 hs13_u hs13_v hs13_nu hs13_nv hs13_x30 hs13_x18
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by rw [hd2'_eq]; ring)
        by_cases hnn : 0 ≤ c.sgn * (2 * u.dot v')
        · obtain ⟨s14, r14, hinv⟩ := hsame hnn
          refine ⟨9, isPos, 24, s14, (r013.thenDo r14).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
            by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))⟩
        · obtain ⟨s14, r14, hinv⟩ := halt (lt_of_not_ge hnn)
          refine ⟨9, !isPos, 24, s14, (r013.thenDo r14).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
            by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))⟩

/-- `q = 8` block (`15*nu ≤ d2 < 17*nu`), entered at `pcOf c.idxQ8` with 10 cycles spent from `ge6`. -/
theorem step_q8 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 10 10)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxQ8)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 12 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 15 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 17 * u.norm) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxQ8
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_q8 roleA isPos
  obtain ⟨s1, r1, pc1, hdout_1, reg1⟩ := run_sub regs (instr_of_mem hc g (.SUB c.doutReg .x28 c.doutReg) (by simp [q8Part, c, g])) hpc (by omega) hdnz
  obtain ⟨s2, r2, pc2, hx28_2, reg2⟩ := run_sub regs (instr_of_mem hc (g + 1) (.SUB .x28 c.dinReg c.doutReg) (by simp [q8Part, c, g])) pc1 (by omega) (by decide)
  obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_slli regs (instr_of_mem hc (g + 2) (.SLLI .x28 .x28 2) (by simp [q8Part, c, g])) pc2 (by omega) (by decide)
  obtain ⟨s4, r4, pc4, hnv_4, reg4⟩ := run_sub regs (instr_of_mem hc (g + 3) (.SUB c.nvReg c.nvReg .x28) (by simp [q8Part, c, g])) pc3 (by omega) hnvnz
  obtain ⟨s5, r5, pc5, reg5⟩ := run_bgeu regs (instr_of_mem hc (g + 4) (.BGEU c.nvReg c.nuReg (off13 (g + 4) c.idxExitU)) (by simp [q8Part, c, g])) pc4 (by omega) hexu
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  set v' := v.subMul (c.sgn * 8) u
  have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
  have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 16 * u.norm := by
    dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
    have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
    rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
    constructor <;> linarith
  have hnv'_eq : v'.norm = v.norm - 8 * (d2 - 8 * u.norm) := by
    dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hnv'_le : v'.norm ≤ v.norm := by linarith
  have hvdout_1 : s1.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
    rw [hdout_1, hx28, hdout, ofInt_sub, hd2'_eq]; congr 1; ring
  have hv28_2 : s2.getReg .x28 = BitVec.ofInt 64 (2 * (d2 - 8 * u.norm)) := by
    rw [hx28_2, reg1 _ hd_din, hd2, hvdout_1, ofInt_sub, hd2'_eq]; congr 1; ring
  have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 (8 * (d2 - 8 * u.norm)) := by
    rw [hx28_3, hv28_2, ofInt_slli]; congr 1; norm_num; ring
  have hvnv_4 : s4.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_4, reg3 _ hd_nv.1, reg2 _ hd_nv.1, reg1 _ hd_nv.2, hnv, hv28_3, ofInt_sub, hnv'_eq]
  have hs4_nu : s4.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg4 _ hd_nu.2.2, reg3 _ hd_nu.1, reg2 _ hd_nu.1, reg1 _ hd_nu.2.1, hnu]
  have hs4_a1 : s4.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg4 _ hd_a1.2.2, reg3 _ hd_a1.1, reg2 _ hd_a1.1, reg1 _ hd_a1.2.1, ha1]
  have hs4_u : s4.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg4 _ hd_u.2.2, reg3 _ hd_u.1, reg2 _ hd_u.1, reg1 _ hd_u.2.1, hu]
  have hs4_v : s4.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
    rw [reg4 _ hd_v.2.2, reg3 _ hd_v.1, reg2 _ hd_v.1, reg1 _ hd_v.2.1, hv]
  have hs4_dout : s4.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
    rw [reg4 _ hd_dout.2, reg3 _ hd_dout.1, reg2 _ hd_dout.1, hvdout_1]
  have r05 : GuardedRunsLE regs image s0 s5 15 15 :=
    (rpre.thenDo ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).weaken (by omega) (by omega)
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hult_iff : (s4.getReg c.nvReg).ult (s4.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hvnv_4, hs4_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    have hnot : ¬ (s4.getReg c.nvReg).ult (s4.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc5
    refine ⟨8, 15, s5, r05, ?_, hdone, hd2'_abs,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩)))))⟩
    refine ⟨?_, by rw [reg5]; exact hs4_a1, ?_⟩
    · rw [pc5]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg5]; cases roleA <;> cases isPos <;> exact hs4_u
  · right
    have hlt : v'.norm < u.norm := by omega
    have hult : (s4.getReg c.nvReg).ult (s4.getReg c.nuReg) = true := hult_iff.mpr hlt
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc5
    obtain ⟨s6, r6, pc6, hx28_6, reg6⟩ := run_slli regs (instr_of_mem hc (g + 5) (.SLLI .x28 c.uReg 3) (by simp [q8Part, c, g])) pc5 (by omega) (by decide)
    obtain ⟨s7, r7, pc7, hv_7, reg7⟩ := run_vop regs (instr_of_mem hc (g + 6) (c.vop c.vReg c.vReg .x28) (by simp [q8Part, c, g])) pc6 (by omega) hvnz
    have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6 _ hd_a1.1, reg5, hs4_a1]
    have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6 _ hd_u.1, reg5, hs4_u]
    have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6 _ hd_nu.1, reg5, hs4_nu]
    have hs7_nv : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6 _ hd_nv.1, reg5, hvnv_4]
    have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6 _ hd_dout.1, reg5, hs4_dout]
    have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
      have hv6 : s6.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg6 _ hd_v.1, reg5, hs4_v]
      have hx28' : s6.getReg .x28 = BitVec.ofInt 64 (8 * pack u) := by
        rw [hx28_6, reg5, hs4_u, ofInt_slli]; congr 1; norm_num; ring
      rw [hv_7, hv6, hx28']; exact vop_pack c u v 8
    have r07 : GuardedRunsLE regs image s0 s7 17 17 :=
      ((r05.thenDo r6).thenDo r7).weaken (by omega) (by omega)
    have h62 : (2^35 : Int) < 2^62 := by norm_num
    obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 8) (by omega)
      (instr_of_mem hc (g + 7) (.BLT .x0 c.doutReg (off13 (g + 7) c.idxAlt)) (by simp [q8Part, c, g]))
      (instr_of_mem hc (g + 8) (.SUB c.doutReg .x0 c.doutReg) (by simp [q8Part, c, g]))
      (instr_of_mem hc (g + 9) (.JAL .x0 (off21 (g + 9) c.idxSame)) (by simp [q8Part, c, g]))
      pc7 hs7_a1 hs7_u hs7_v hs7_nu hs7_nv hs7_dout (by linarith)
    by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
    · obtain ⟨s8, r8, hinv⟩ := halt hneg
      refine ⟨8, !isPos, 18, s8, (r07.thenDo r8).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))⟩
    · obtain ⟨s8, r8, hinv⟩ := hsame hneg
      refine ⟨8, isPos, 20, s8, (r07.thenDo r8).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))⟩

/-- `ge13` block (`13*nu ≤ d2`: dispatch `ge17`, `q8`, or execute `q = 7`), entered at `pcOf c.idxGe13` with 7 cycles spent from `ge6`. -/
theorem step_ge13 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 7 7)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxGe13)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 (8 * u.norm))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 6 * u.norm))
    (hx31 : s.getReg .x31 = BitVec.ofInt 64 (5 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 12 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 13 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxGe13
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hg17 : c.idxGe17 < 950 := by cases roleA <;> cases isPos <;> decide
  have hq8 : c.idxQ8 < 950 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_ge13 roleA isPos
  obtain ⟨s1, r1, pc1, reg1⟩ := run_bge regs (instr_of_mem hc g (.BGE c.doutReg .x31 (off13 g c.idxGe17)) (by simp [ge13Part, c, g])) hpc (by omega) hg17
  have h63 : (30 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hslt_17 : (s.getReg c.doutReg).slt (s.getReg .x31) = true ↔ d2 < 17 * u.norm := by
    rw [hdout, hx31, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r01 : GuardedRunsLE regs image s0 s1 8 8 := (rpre.thenDo r1).weaken (by omega) (by omega)
  by_cases hge17 : 17 * u.norm ≤ d2
  · have hnot : ¬ (s.getReg c.doutReg).slt (s.getReg .x31) = true := by rw [hslt_17]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc1
    exact step_ge17 r01 pc1 (by rw [reg1]; exact ha1) (by rw [reg1]; exact hu) (by rw [reg1]; exact hv)
      (by rw [reg1]; exact hnu) (by rw [reg1]; exact hnv) (by rw [reg1]; exact hd2)
      (by rw [reg1]; exact hx18) (by rw [reg1]; exact hx28) (by rw [reg1]; exact hx30)
      (by rw [reg1]; exact hx31) (by rw [reg1]; exact hdout) hnu1 hnu_lt hnv_lt hge17 hd2_lt
  · have hlt17 : d2 < 17 * u.norm := by omega
    have hslt1 : (s.getReg c.doutReg).slt (s.getReg .x31) = true := hslt_17.mpr hlt17
    simp only [hslt1, not_true_eq_false, ↓reduceIte] at pc1
    obtain ⟨s2, r2, pc2, hx19_2, reg2⟩ := run_sub regs (instr_of_mem hc (g + 1) (.SUB .x19 .x28 c.nuReg) (by simp [ge13Part, c, g])) pc1 (by omega) (by decide)
    obtain ⟨s3, r3, pc3, reg3⟩ := run_bge regs (instr_of_mem hc (g + 2) (.BGE c.doutReg .x19 (off13 (g + 2) c.idxQ8)) (by simp [ge13Part, c, g])) pc2 (by omega) hq8
    have hv19_2 : s2.getReg .x19 = BitVec.ofInt 64 (3 * u.norm) := by
      rw [hx19_2, reg1, hx28, reg1, hnu, ofInt_sub]; congr 1; ring
    have hs2_dout : s2.getReg c.doutReg = BitVec.ofInt 64 (d2 - 12 * u.norm) := by
      rw [reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1, hdout]
    have hslt_15 : (s2.getReg c.doutReg).slt (s2.getReg .x19) = true ↔ d2 < 15 * u.norm := by
      rw [hs2_dout, hv19_2, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
    have r03 : GuardedRunsLE regs image s0 s3 10 10 := ((r01.thenDo r2).thenDo r3).weaken (by omega) (by omega)
    by_cases hge15 : 15 * u.norm ≤ d2
    · have hnot : ¬ (s2.getReg c.doutReg).slt (s2.getReg .x19) = true := by rw [hslt_15]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc3
      exact step_q8 r03 pc3
        (by rw [reg3, reg2 _ (by decide), reg1]; exact ha1)
        (by rw [reg3, reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1]; exact hu)
        (by rw [reg3, reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1]; exact hv)
        (by rw [reg3, reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1]; exact hnu)
        (by rw [reg3, reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1]; exact hnv)
        (by rw [reg3, reg2 _ (by cases roleA <;> cases isPos <;> decide), reg1]; exact hd2)
        (by rw [reg3, reg2 _ (by decide), reg1]; exact hx28)
        (by rw [reg3]; exact hs2_dout) hnu1 hnu_lt hnv_lt hge15 hlt17
    · have hlt15 : d2 < 15 * u.norm := by omega
      have hslt2 : (s2.getReg c.doutReg).slt (s2.getReg .x19) = true := hslt_15.mpr hlt15
      simp only [hslt2, not_true_eq_false, ↓reduceIte] at pc3
      obtain ⟨s4, r4, pc4, hx28_4, reg4⟩ := run_sub regs (instr_of_mem hc (g + 3) (.SUB .x28 .x30 c.nuReg) (by simp [ge13Part, c, g])) pc3 (by omega) (by decide)
      obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_slli regs (instr_of_mem hc (g + 4) (.SLLI .x29 .x28 3) (by simp [ge13Part, c, g])) pc4 (by omega) (by decide)
      obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_sub regs (instr_of_mem hc (g + 5) (.SUB .x29 .x29 .x28) (by simp [ge13Part, c, g])) pc5 (by omega) (by decide)
      obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (instr_of_mem hc (g + 6) (.SUB c.nvReg c.nvReg .x29) (by simp [ge13Part, c, g])) pc6 (by omega) hnvnz
      obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (instr_of_mem hc (g + 7) (.BGEU c.nvReg c.nuReg (off13 (g + 7) c.idxExitU)) (by simp [ge13Part, c, g])) pc7 (by omega) hexu
      have hd_u : c.uReg ≠ .x19 ∧ c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_v : c.vReg ≠ .x19 ∧ c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_nu : c.nuReg ≠ .x19 ∧ c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
      have hd_nv : c.nvReg ≠ .x19 ∧ c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 := by cases roleA <;> cases isPos <;> decide
      have hd_a1 : Reg.x11 ≠ Reg.x19 ∧ Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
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
      have hv28_4 : s4.getReg .x28 = BitVec.ofInt 64 (d2 - 7 * u.norm) := by
        rw [hx28_4, reg3, reg2 _ (by decide), reg1, hx30, reg3, reg2 _ hd_nu.1, reg1, hnu, ofInt_sub]; congr 1; ring
      have hv29_5 : s5.getReg .x29 = BitVec.ofInt 64 (8 * (d2 - 7 * u.norm)) := by
        rw [hx29_5, hv28_4, ofInt_slli]; congr 1; norm_num; ring
      have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (7 * (d2 - 7 * u.norm)) := by
        rw [hx29_6, hv29_5, reg5 _ (by decide), hv28_4, ofInt_sub]; congr 1; ring
      have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [hnv_7, reg6 _ hd_nv.2.2, reg5 _ hd_nv.2.2, reg4 _ hd_nv.2.1, reg3, reg2 _ hd_nv.1, reg1, hnv, hv29_6, ofInt_sub, hnv'_eq]
      have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg7 _ hd_nu.2.2.2, reg6 _ hd_nu.2.2.1, reg5 _ hd_nu.2.2.1, reg4 _ hd_nu.2.1, reg3, reg2 _ hd_nu.1, reg1, hnu]
      have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg7 _ hd_a1.2.2.2, reg6 _ hd_a1.2.2.1, reg5 _ hd_a1.2.2.1, reg4 _ hd_a1.2.1, reg3, reg2 _ hd_a1.1, reg1, ha1]
      have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg7 _ hd_u.2.2.2, reg6 _ hd_u.2.2.1, reg5 _ hd_u.2.2.1, reg4 _ hd_u.2.1, reg3, reg2 _ hd_u.1, reg1, hu]
      have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg7 _ hd_v.2.2.2, reg6 _ hd_v.2.2.1, reg5 _ hd_v.2.2.1, reg4 _ hd_v.2.1, reg3, reg2 _ hd_v.1, reg1, hv]
      have r08 : GuardedRunsLE regs image s0 s8 15 15 :=
        (r03.thenDo ((((r4.thenDo r5).thenDo r6).thenDo r7).thenDo r8)).weaken (by omega) (by omega)
      have h64 : (2^35 : Int) < 2^64 := by norm_num
      have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
        rw [hvnv_7, hs7_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
      by_cases hdone : u.norm ≤ v'.norm
      · left
        have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
        refine ⟨7, 15, s8, r08, ?_, hdone, hd2'_abs,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩))))⟩
        refine ⟨?_, by rw [reg8]; exact hs7_a1, ?_⟩
        · rw [pc8]; congr 1; cases roleA <;> cases isPos <;> rfl
        · rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u
      · right
        have hlt : v'.norm < u.norm := by omega
        have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hlt
        simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
        obtain ⟨s9, r9, pc9, hx29_9, reg9⟩ := run_slli regs (instr_of_mem hc (g + 8) (.SLLI .x29 c.uReg 3) (by simp [ge13Part, c, g])) pc8 (by omega) (by decide)
        obtain ⟨s10, r10, pc10, hx29_10, reg10⟩ := run_sub regs (instr_of_mem hc (g + 9) (.SUB .x29 .x29 c.uReg) (by simp [ge13Part, c, g])) pc9 (by omega) (by decide)
        obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_vop regs (instr_of_mem hc (g + 10) (c.vop c.vReg c.vReg .x29) (by simp [ge13Part, c, g])) pc10 (by omega) hvnz
        have hs11_a1 : s11.getReg .x11 = BitVec.ofNat 64 outBase := by
          rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_a1.2.2.1, reg9 _ hd_a1.2.2.1, reg8, hs7_a1]
        have hs11_u : s11.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
          rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_u.2.2.1, reg9 _ hd_u.2.2.1, reg8, hs7_u]
        have hs11_nu : s11.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
          rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nu.2.2.1, reg9 _ hd_nu.2.2.1, reg8, hs7_nu]
        have hs11_nv : s11.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
          rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nv.2.2, reg9 _ hd_nv.2.2, reg8, hvnv_7]
        have hs11_v : s11.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
          have hv10 : s10.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
            rw [reg10 _ hd_v.2.2.1, reg9 _ hd_v.2.2.1, reg8, hs7_v]
          have hx29' : s10.getReg .x29 = BitVec.ofInt 64 (7 * pack u) := by
            rw [hx29_10, hx29_9, reg9 _ hd_u.2.2.1, reg8, hs7_u, ofInt_slli, ofInt_sub]; congr 1; norm_num; ring
          rw [hv_11, hv10, hx29']; exact vop_pack c u v 7
        have hs11_x30 : s11.getReg .x30 = BitVec.ofInt 64 (d2 - 6 * u.norm) := by
          rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ (by decide), reg9 _ (by decide), reg8,
            reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6 _ (by decide), reg5 _ (by decide),
            reg4 _ (by decide), reg3, reg2 _ (by decide), reg1, hx30]
        have hs11_x18 : s11.getReg .x18 = BitVec.ofInt 64 (8 * u.norm) := by
          rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ (by decide), reg9 _ (by decide), reg8,
            reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6 _ (by decide), reg5 _ (by decide),
            reg4 _ (by decide), reg3, reg2 _ (by decide), reg1, hx18]
        have r011 : GuardedRunsLE regs image s0 s11 18 18 :=
          (((r08.thenDo r9).thenDo r10).thenDo r11).weaken (by omega) (by omega)
        have hq7s : c.idxQ7s = (g + 11) + 3 := by cases roleA <;> cases isPos <;> rfl
        obtain ⟨hsame, halt⟩ := finish_branch_before_sub (roleA := roleA) (isPos := isPos) (q := 7) (idx := g + 11) (by omega)
          (by rw [← hq7s]; exact instr_of_mem hc (g + 11) (.BGE .x30 .x18 (off13 (g + 11) c.idxQ7s)) (by simp [ge13Part, c, g]))
          (instr_of_mem hc (g + 12) (.SUB c.doutReg .x18 .x30) (by simp [ge13Part, c, g]))
          (instr_of_mem hc (g + 13) (.JAL .x0 (off21 (g + 13) c.idxAlt)) (by simp [ge13Part, c, g]))
          (instr_of_mem hc (g + 14) (.SUB c.doutReg .x30 .x18) (by simp [ge13Part, c, g]))
          (instr_of_mem hc (g + 15) (.JAL .x0 (off21 (g + 15) c.idxSame)) (by simp [ge13Part, c, g]))
          pc11 hs11_a1 hs11_u hs11_v hs11_nu hs11_nv hs11_x30 hs11_x18
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by rw [hd2'_eq]; ring)
        by_cases hnn : 0 ≤ c.sgn * (2 * u.dot v')
        · obtain ⟨s12, r12, hinv⟩ := hsame hnn
          refine ⟨7, isPos, 21, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
            by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))⟩
        · obtain ⟨s12, r12, hinv⟩ := halt (lt_of_not_ge hnn)
          refine ⟨7, !isPos, 21, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
            by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))⟩

/-- `ge11` block (`11*nu ≤ d2`: dispatch `ge13` or execute `q = 6`), entered at `pcOf c.idxGe11` with 4 cycles spent from `ge6`. -/
theorem step_ge11 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 4 4)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxGe11)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 6 * u.norm))
    (hx31 : s.getReg .x31 = BitVec.ofInt 64 (5 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 4 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 11 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    Ge6Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g := c.idxGe11
  have hg : g < 920 := by cases roleA <;> cases isPos <;> decide
  have hg13 : c.idxGe13 < 950 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_ge11 roleA isPos
  obtain ⟨s1, r1, pc1, hx18_1, reg1⟩ := run_slli regs (instr_of_mem hc g (.SLLI .x18 .x28 1) (by simp [ge11Part, c, g])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (instr_of_mem hc (g + 1) (.SUB c.doutReg c.doutReg .x18) (by simp [ge11Part, c, g])) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, reg3⟩ := run_bge regs (instr_of_mem hc (g + 2) (.BGE c.doutReg c.nuReg (off13 (g + 2) c.idxGe13)) (by simp [ge11Part, c, g])) pc2 (by omega) hg13
  have hd_dout : c.doutReg ≠ .x18 ∧ c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ .x30 ∧ c.doutReg ≠ .x31 ∧ c.doutReg ≠ c.nvReg ∧ c.doutReg ≠ c.vReg ∧ c.doutReg ≠ c.nuReg ∧ c.doutReg ≠ c.uReg ∧ c.doutReg ≠ c.dinReg ∧ c.doutReg ≠ .x11 := by cases roleA <;> cases isPos <;> decide
  have hv18_1 : s1.getReg .x18 = BitVec.ofInt 64 (8 * u.norm) := by
    rw [hx18_1, hx28, ofInt_slli]; congr 1; norm_num; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 (d2 - 12 * u.norm) := by
    rw [hdout_2, reg1 _ hd_dout.1, hdout, hv18_1, ofInt_sub]; congr 1; ring
  have hs2_nu : s2.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg2 _ hd_dout.2.2.2.2.2.2.2.1.symm, reg1 _ (by cases roleA <;> cases isPos <;> decide), hnu]
  have h63 : (30 : Int) * 2^35 + 2^36 < 2^63 := by norm_num
  have hslt_13 : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true ↔ d2 < 13 * u.norm := by
    rw [hvdout_2, hs2_nu, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r03 : GuardedRunsLE regs image s0 s3 7 7 := (rpre.thenDo ((r1.thenDo r2).thenDo r3)).weaken (by omega) (by omega)
  by_cases hge13 : 13 * u.norm ≤ d2
  · have hnot : ¬ (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := by rw [hslt_13]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc3
    exact step_ge13 r03 pc3
      (by rw [reg3, reg2 _ hd_dout.2.2.2.2.2.2.2.2.2.2.symm, reg1 _ (by decide)]; exact ha1)
      (by rw [reg3, reg2 _ hd_dout.2.2.2.2.2.2.2.2.1.symm, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hu)
      (by rw [reg3, reg2 _ hd_dout.2.2.2.2.2.2.1.symm, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hv)
      (by rw [reg3]; exact hs2_nu)
      (by rw [reg3, reg2 _ hd_dout.2.2.2.2.2.1.symm, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hnv)
      (by rw [reg3, reg2 _ hd_dout.2.2.2.2.2.2.2.2.2.1.symm, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hd2)
      (by rw [reg3, reg2 _ hd_dout.1.symm]; exact hv18_1)
      (by rw [reg3, reg2 _ hd_dout.2.1.symm, reg1 _ (by decide)]; exact hx28)
      (by rw [reg3, reg2 _ hd_dout.2.2.2.1.symm, reg1 _ (by decide)]; exact hx30)
      (by rw [reg3, reg2 _ hd_dout.2.2.2.2.1.symm, reg1 _ (by decide)]; exact hx31)
      (by rw [reg3]; exact hvdout_2) hnu1 hnu_lt hnv_lt hge13 hd2_lt
  · have hlt13 : d2 < 13 * u.norm := by omega
    have hslt : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := hslt_13.mpr hlt13
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc3
    obtain ⟨s4, r4, pc4, hx31_4, reg4⟩ := run_addi regs (instr_of_mem hc (g + 3) (.ADDI .x31 .x0 6#12) (by simp [ge11Part, c, g])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_mul regs (instr_of_mem hc (g + 4) (.MUL .x29 .x30 .x31) (by simp [ge11Part, c, g])) pc4 (by omega) (by decide)
    obtain ⟨s6, r6, pc6, hnv_6, reg6⟩ := run_sub regs (instr_of_mem hc (g + 5) (.SUB c.nvReg c.nvReg .x29) (by simp [ge11Part, c, g])) pc5 (by omega) hnvnz
    obtain ⟨s7, r7, pc7, reg7⟩ := run_bgeu regs (instr_of_mem hc (g + 6) (.BGEU c.nvReg c.nuReg (off13 (g + 6) c.idxExitU)) (by simp [ge11Part, c, g])) pc6 (by omega) hexu
    have hd_u : c.uReg ≠ .x18 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x31 ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
    have hd_v : c.vReg ≠ .x18 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x31 ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
    have hd_nu : c.nuReg ≠ .x18 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x31 ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
    have hd_nv : c.nvReg ≠ .x18 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x31 := by cases roleA <;> cases isPos <;> decide
    have hd_a1 : Reg.x11 ≠ Reg.x18 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x31 ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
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
    have hv31_4 : s4.getReg .x31 = BitVec.ofInt 64 6 := by rw [hx31_4, show s3.getReg .x0 = 0#64 from rfl]; decide
    have hv29_5 : s5.getReg .x29 = BitVec.ofInt 64 (6 * (d2 - 6 * u.norm)) := by
      rw [hx29_5, reg4 _ (by decide), reg3, reg2 _ hd_dout.2.2.2.1.symm, reg1 _ (by decide), hx30, hv31_4, ofInt_mul]; congr 1; ring
    have hvnv_6 : s6.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_6, reg5 _ hd_nv.2.1, reg4 _ hd_nv.2.2, reg3, reg2 _ hd_dout.2.2.2.2.2.1.symm, reg1 _ hd_nv.1, hnv, hv29_5, ofInt_sub, hnv'_eq]
    have hs6_nu : s6.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg6 _ hd_nu.2.2.2, reg5 _ hd_nu.2.1, reg4 _ hd_nu.2.2.1, reg3, hs2_nu]
    have hs6_a1 : s6.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg6 _ hd_a1.2.2.2, reg5 _ hd_a1.2.1, reg4 _ hd_a1.2.2.1, reg3, reg2 _ hd_dout.2.2.2.2.2.2.2.2.2.2.symm, reg1 _ hd_a1.1, ha1]
    have hs6_u : s6.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg6 _ hd_u.2.2.2, reg5 _ hd_u.2.1, reg4 _ hd_u.2.2.1, reg3, reg2 _ hd_dout.2.2.2.2.2.2.2.2.1.symm, reg1 _ hd_u.1, hu]
    have hs6_v : s6.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg6 _ hd_v.2.2.2, reg5 _ hd_v.2.1, reg4 _ hd_v.2.2.1, reg3, reg2 _ hd_dout.2.2.2.2.2.2.1.symm, reg1 _ hd_v.1, hv]
    have hs6_dout : s6.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
      rw [reg6 _ hd_dout.2.2.2.2.2.1, reg5 _ hd_dout.2.2.1, reg4 _ hd_dout.2.2.2.2.1, reg3, hvdout_2, hd2'_eq]
    have r07 : GuardedRunsLE regs image s0 s7 12 12 :=
      (r03.thenDo (((r4.thenDo r5).thenDo r6).thenDo r7)).weaken (by omega) (by omega)
    have h64 : (2^35 : Int) < 2^64 := by norm_num
    have hult_iff : (s6.getReg c.nvReg).ult (s6.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_6, hs6_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · left
      have hnot : ¬ (s6.getReg c.nvReg).ult (s6.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc7
      refine ⟨6, 12, s7, r07, ?_, hdone, hd2'_abs,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩)))⟩
      refine ⟨?_, by rw [reg7]; exact hs6_a1, ?_⟩
      · rw [pc7]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg7]; cases roleA <;> cases isPos <;> exact hs6_u
    · right
      have hlt : v'.norm < u.norm := by omega
      have hult : (s6.getReg c.nvReg).ult (s6.getReg c.nuReg) = true := hult_iff.mpr hlt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc7
      obtain ⟨s8, r8, pc8, hx29_8, reg8⟩ := run_mul regs (instr_of_mem hc (g + 7) (.MUL .x29 c.uReg .x31) (by simp [ge11Part, c, g])) pc7 (by omega) (by decide)
      obtain ⟨s9, r9, pc9, hv_9, reg9⟩ := run_vop regs (instr_of_mem hc (g + 8) (c.vop c.vReg c.vReg .x29) (by simp [ge11Part, c, g])) pc8 (by omega) hvnz
      have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_a1.2.1, reg7, hs6_a1]
      have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_u.2.1, reg7, hs6_u]
      have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nu.2.1, reg7, hs6_nu]
      have hs9_nv : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nv.2.1, reg7, hvnv_6]
      have hs9_dout : s9.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
        rw [reg9 _ hd_dout.2.2.2.2.2.2.1, reg8 _ hd_dout.2.2.1, reg7, hs6_dout]
      have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
        have hv8 : s8.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg8 _ hd_v.2.1, reg7, hs6_v]
        have hx29' : s8.getReg .x29 = BitVec.ofInt 64 (6 * pack u) := by
          rw [hx29_8, reg7, hs6_u, reg7, reg6 _ hd_nv.2.2.symm, reg5 _ (by decide), hv31_4, ofInt_mul]; congr 1; ring
        rw [hv_9, hv8, hx29']; exact vop_pack c u v 6
      have r09 : GuardedRunsLE regs image s0 s9 15 15 :=
        ((r07.thenDo r8).thenDo r9).weaken (by omega) (by omega)
      have h62 : (2^35 : Int) < 2^62 := by norm_num
      obtain ⟨hsame, halt⟩ := finish_sign_tail_same_first (roleA := roleA) (isPos := isPos) (q := 6) (by omega)
        (instr_of_mem hc (g + 9) (.BGE c.doutReg .x0 (off13 (g + 9) c.idxSame)) (by simp [ge11Part, c, g]))
        (instr_of_mem hc (g + 10) (.SUB c.doutReg .x0 c.doutReg) (by simp [ge11Part, c, g]))
        (instr_of_mem hc (g + 11) (.JAL .x0 (off21 (g + 11) c.idxAlt)) (by simp [ge11Part, c, g]))
        pc9 hs9_a1 hs9_u hs9_v hs9_nu hs9_nv hs9_dout (by linarith)
      by_cases hnn : 0 ≤ c.sgn * (2 * u.dot v')
      · obtain ⟨s10, r10, hinv⟩ := hsame hnn
        refine ⟨6, isPos, 16, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
          by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))⟩
      · obtain ⟨s10, r10, hinv⟩ := halt (lt_of_not_ge hnn)
        refine ⟨6, !isPos, 18, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
          by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))⟩

end HermiteSVP.Fast209
