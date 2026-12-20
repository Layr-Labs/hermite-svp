import Submission.Mid2SStepBase

namespace HermiteSVP.Mid2S

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

/-- Result starting at `pcOf c.idxGe6` (or `pcOf c.idxQ3a`), recording cycles `csub` from that entry point
    so BOTH `step_main` (+5 cyc) and `step_R0` (+8 / +9 cyc) share the exact same proofs! -/
inductive SubStepResult (regs : MemoryRegions) (roleA : Bool) (u v : Vec2) (outBase : Nat) (s : State) : Prop where
  | exitU (csub : Nat) (s' : State)
      (hrun : GuardedRunsLE regs image s s' csub csub)
      (hex : ExitInv roleA u outBase s')
      (hred : ∃ v', u.det v' = u.det v ∧ u.norm ≤ v'.norm ∧ |2 * u.dot v'| ≤ u.norm)
      (hbud : LoopBudget (5 + csub) u v)
      (hcsub_le : csub ≤ 17)
  | cont (q ssame : Int) (csub : Nat) (vnext : Vec2) (s' : State)
      (hrun : GuardedRunsLE regs image s s' csub csub)
      (hinv : LoopInv (!roleA) vnext u outBase s')
      (hvnext : (ssame = 1 ∧ vnext = v.subMul q u) ∨ (ssame = -1 ∧ vnext = vecNeg (v.subMul q u)))
      (hv'_lt : (v.subMul q u).norm < u.norm)
      (hd2'_le : |2 * u.dot (v.subMul q u)| ≤ u.norm)
      (hd2'_nn : 0 ≤ 2 * vnext.dot u)
      (hd2'_sign : 2 * u.dot (v.subMul q u) = ssame * |2 * u.dot (v.subMul q u)|)
      (hq3 : 3 ≤ q)
      (hq3a_iff : (q = 3 ∧ ssame = -1) ↔ 2 * u.dot v < 6 * u.norm)
      (hbucket : (q = 3 → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧
                 (4 ≤ q → 7 * u.norm ≤ |2 * u.dot v|))
      (hcond : MainCond q ssame (5 + csub))

private lemma hot_mem (roleA : Bool) (idx : Nat) (ins : Instr)
    (hm : (idx, ins) ∈ hotPart (stateCfg roleA)) : instrMatches idx ins = true :=
  instr_of_mem (check_hot roleA) idx ins hm
private lemma ge6_mem (roleA : Bool) (idx : Nat) (ins : Instr)
    (hm : (idx, ins) ∈ ge6Part (stateCfg roleA)) : instrMatches idx ins = true :=
  instr_of_mem (check_ge6 roleA) idx ins hm
private lemma ge7_mem (roleA : Bool) (idx : Nat) (ins : Instr)
    (hm : (idx, ins) ∈ ge7Part (stateCfg roleA)) : instrMatches idx ins = true :=
  instr_of_mem (check_ge7 roleA) idx ins hm
private lemma ge9_mem (roleA : Bool) (idx : Nat) (ins : Instr)
    (hm : (idx, ins) ∈ ge9Part (stateCfg roleA)) : instrMatches idx ins = true :=
  instr_of_mem (check_ge9 roleA) idx ins hm
private lemma q6a_mem (roleA : Bool) (idx : Nat) (ins : Instr)
    (hm : (idx, ins) ∈ q6aPart (stateCfg roleA)) : instrMatches idx ins = true :=
  instr_of_mem (check_q6a roleA) idx ins hm
private lemma div_mem (roleA : Bool) (idx : Nat) (ins : Instr)
    (hm : (idx, ins) ∈ divPart (stateCfg roleA)) : instrMatches idx ins = true :=
  instr_of_mem (check_div roleA) idx ins hm

/-- Execute `div` (`d2 ≥ 12*nu`) from `s_ge6` given a 4-cycle prefix `r_pre` reaching `c.idxDiv`! -/
theorem run_div (regs : MemoryRegions) {roleA : Bool} {u v : Vec2} {outBase : Nat} {s0 s : State}
    (r_pre : GuardedRunsLE regs image s0 s 4 4)
    (hpc : s.pc = pcOf (stateCfg roleA).idxDiv)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA).nvReg = BitVec.ofInt 64 v.norm)
    (hdin : s.getReg (stateCfg roleA).dinReg = BitVec.ofInt 64 (2 * u.dot v))
    (hnu1 : 1 ≤ u.norm) (hle : u.norm ≤ v.norm) (hnv_lt : v.norm < 2^35)
    (hge12 : 12 * u.norm ≤ 2 * u.dot v) :
    SubStepResult regs roleA u v outBase s0 := by
  set c := stateCfg roleA
  set m := c.idxMain
  set d2 := 2 * u.dot v
  have hm_lt : m < 200 := by cases roleA <;> decide
  have hexu_lt : c.idxExitU < 300 := by cases roleA <;> decide
  have hnxt_lt : c.idxNext < 300 := by cases roleA <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> decide
  have hd2_le2nv : d2 ≤ 2 * v.norm := by
    have hcs := vec_cauchy_schwarz u v
    have hsq : d2^2 ≤ (2 * v.norm)^2 := by dsimp only [d2]; nlinarith
    nlinarith
  have hd2_pos : 0 ≤ d2 := by omega
  have heven : 2 ∣ d2 := ⟨u.dot v, rfl⟩
  set q := roundPos d2 u.norm
  have hq_case : (q = 6 ∧ 0 ≤ d2 - 2 * 6 * u.norm) ∨ 7 ≤ q := roundPos_div6_case hge12 heven (by omega)
  have hq_ge6 : 6 ≤ q := by rcases hq_case with ⟨h, _⟩ | h <;> omega
  have hrem : |d2 - 2 * q * u.norm| ≤ u.norm := roundPos_rem_bound hd2_pos heven (by omega)
  have hq_le : q ≤ d2 := by
    have : 2 * q * u.norm ≤ d2 + u.norm := by rw [abs_le] at hrem; linarith
    nlinarith
  have hqnu_lt : q * u.norm < 2^36 := by
    have : 2 * q * u.norm ≤ d2 + u.norm := by rw [abs_le] at hrem; linarith
    linarith
  have hd1_nn : 0 ≤ d2 - q * u.norm := by
    have hdiv := Int.mul_ediv_add_emod ((d2 + u.norm) / 2) u.norm
    have hmod : 0 ≤ ((d2 + u.norm) / 2) % u.norm := Int.emod_nonneg _ (by omega)
    have hqdef : u.norm * q ≤ (d2 + u.norm) / 2 := by dsimp only [q, roundPos]; linarith
    have hhalf : 2 * ((d2 + u.norm) / 2) ≤ d2 + u.norm := by omega
    nlinarith
  have h64 : (2^36 : Int) < 2^64 := by norm_num
  have h63 : (2^36 : Int) < 2^63 := by norm_num
  have hpc0 : s.pc = pcOf (m + 70) := by rw [hpc]; cases roleA <;> rfl
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_add regs (div_mem roleA (m + 70) (.ADD .x28 c.dinReg c.nuReg) (by simp [divPart, m, c])) hpc0 (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hx28_2, reg2⟩ := run_srli regs (div_mem roleA (m + 71) (.SRLI .x28 .x28 1) (by simp [divPart, m, c])) pc1 (by omega) (by decide)
  obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_divu regs (div_mem roleA (m + 72) (.DIVU .x28 .x28 c.nuReg) (by simp [divPart, m, c])) pc2 (by omega) (by decide)
  obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_mul regs (div_mem roleA (m + 73) (.MUL .x29 .x28 c.nuReg) (by simp [divPart, m, c])) pc3 (by omega) (by decide)
  obtain ⟨s5, r5, pc5, hx31_5, reg5⟩ := run_sub regs (div_mem roleA (m + 74) (.SUB .x31 c.dinReg .x29) (by simp [divPart, m, c])) pc4 (by omega) (by decide)
  obtain ⟨s6, r6, pc6, hx30_6, reg6⟩ := run_mul regs (div_mem roleA (m + 75) (.MUL .x30 .x28 .x31) (by simp [divPart, m, c])) pc5 (by omega) (by decide)
  obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (div_mem roleA (m + 76) (.SUB c.nvReg c.nvReg .x30) (by simp [divPart, m, c])) pc6 (by omega) hnvnz
  obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (div_mem roleA (m + 77) (.BGEU c.nvReg c.nuReg (off13 (m + 77) c.idxExitU)) (by simp [divPart, m, c])) pc7 (by omega) hexu_lt
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (d2 + u.norm) := by rw [hx28_1, hdin, hnu, ofInt_add]
  have hv28_2 : s2.getReg .x28 = BitVec.ofInt 64 ((d2 + u.norm) / 2) := by
    rw [hx28_2, hv28_1, show (1 : BitVec 6).toNat = 1 by decide, ofInt_srli1 (by omega) (by omega)]
  have hs2_nu : s2.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hnu]
  have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 q := by
    rw [hx28_3, hv28_2, hs2_nu, ofInt_divu (by omega) (by omega) hnu1 (by omega)]; rfl
  have hs3_nu : s3.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg3 _ (by cases roleA <;> decide), hs2_nu]
  have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (q * u.norm) := by rw [hx29_4, hv28_3, hs3_nu, ofInt_mul]
  have hs4_din : s4.getReg c.dinReg = BitVec.ofInt 64 d2 := by
    rw [reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hdin]
  have hv31_5 : s5.getReg .x31 = BitVec.ofInt 64 (d2 - q * u.norm) := by rw [hx31_5, hs4_din, hv29_4, ofInt_sub]
  have hv28_5 : s5.getReg .x28 = BitVec.ofInt 64 q := by rw [reg5 _ (by decide), reg4 _ (by decide), hv28_3]
  have hv30_6 : s6.getReg .x30 = BitVec.ofInt 64 (q * (d2 - q * u.norm)) := by rw [hx30_6, hv28_5, hv31_5, ofInt_mul]
  set v' := v.subMul q u
  have hnv'_eq : v'.norm = v.norm - q * (d2 - q * u.norm) := by dsimp only [v', d2]; exact Vec2.norm_subMul u v q
  have hs6_nv : s6.getReg c.nvReg = BitVec.ofInt 64 v.norm := by
    rw [reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide),
        reg3 _ (by cases roleA <;> decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hnv]
  have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by rw [hnv_7, hs6_nv, hv30_6, ofInt_sub, hnv'_eq]
  have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), hs3_nu]
  have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by decide), reg5 _ (by decide), reg4 _ (by decide),
        reg3 _ (by decide), reg2 _ (by decide), reg1 _ (by decide), ha1]
  have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide),
        reg3 _ (by cases roleA <;> decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hu]
  have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
    rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide),
        reg3 _ (by cases roleA <;> decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hv]
  have r_to8 : GuardedRunsLE regs image s0 s8 17 17 :=
    ((((((((r_pre.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).weaken (by omega) (by omega)
  have hnv'_hi : v'.norm < 2^64 := by
    have : 0 ≤ q * (d2 - q * u.norm) := mul_nonneg (by omega) hd1_nn
    omega
  have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hvnv_7, hs7_nu]; exact ofInt_ult_iff v'.norm_nonneg hnv'_hi (by omega) (by omega)
  have hd2'_eq : 2 * u.dot v' = d2 - 2 * q * u.norm := by dsimp only [v', d2]; exact d2_subMul u v q
  have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by rw [hd2'_eq]; exact hrem
  by_cases hdone : u.norm ≤ v'.norm
  · have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
    have h37 : 37 * u.norm ≤ v.norm := by
      rcases hq_case with ⟨hq6, h12⟩ | hq7
      · have hnv6 : v'.norm = v.norm - 6 * (d2 - 6 * u.norm) := by rw [hnv'_eq, hq6]
        nlinarith only [hdone, hnv6, hge12]
      · have hd2_lo : (2 * q - 1) * u.norm ≤ d2 := by rw [abs_le] at hrem; linarith
        have h6 : 6 * u.norm ≤ d2 - q * u.norm := by nlinarith only [hq7, hd2_lo, hnu1]
        nlinarith only [hdone, hnv'_eq, hq7, h6, hnu1]
    exact SubStepResult.exitU 17 s8 r_to8
      ⟨by rw [pc8]; cases roleA <;> rfl, by rw [reg8]; exact hs7_a1, by rw [reg8]; cases roleA <;> exact hs7_u⟩
      ⟨v', Vec2.det_subMul u v q, hdone, hd2'_abs⟩
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h37⟩)))))))) (by omega)
  · have hv'_lt : v'.norm < u.norm := by omega
    have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
    obtain ⟨s9, r9, pc9, hx30_9, reg9⟩ := run_mul regs (div_mem roleA (m + 78) (.MUL .x30 .x28 c.uReg) (by simp [divPart, m, c])) pc8 (by omega) (by decide)
    obtain ⟨s10, r10, pc10, reg10⟩ := run_bge regs (div_mem roleA (m + 79) (.BGE .x31 .x29 (off13 (m + 79) c.idxDivs)) (by simp [divPart, m, c])) pc9 (by omega) (by cases roleA <;> decide)
    have hv28_8 : s8.getReg .x28 = BitVec.ofInt 64 q := by
      rw [reg8, reg7 _ (by cases roleA <;> decide), reg6 _ (by decide), hv28_5]
    have hv30_9 : s9.getReg .x30 = BitVec.ofInt 64 (q * pack u) := by
      rw [hx30_9, hv28_8, reg8, hs7_u, ofInt_mul]
    have hv31_9 : s9.getReg .x31 = BitVec.ofInt 64 (d2 - q * u.norm) := by
      rw [reg9 _ (by decide), reg8, reg7 _ (by cases roleA <;> decide), reg6 _ (by decide), hv31_5]
    have hv29_9 : s9.getReg .x29 = BitVec.ofInt 64 (q * u.norm) := by
      rw [reg9 _ (by decide), reg8, reg7 _ (by cases roleA <;> decide), reg6 _ (by decide), reg5 _ (by decide), hv29_4]
    have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg9 _ (by decide), reg8, hs7_a1]
    have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg9 _ (by cases roleA <;> decide), reg8, hs7_u]
    have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg9 _ (by cases roleA <;> decide), reg8, hs7_v]
    have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg9 _ (by cases roleA <;> decide), reg8, hs7_nu]
    have hs9_nv : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by rw [reg9 _ (by cases roleA <;> decide), reg8, hvnv_7]
    have r_to10 : GuardedRunsLE regs image s0 s10 20 20 := ((r_to8.thenDo r9).thenDo r10).weaken (by omega) (by omega)
    have hslt_iff : (s9.getReg .x31).slt (s9.getReg .x29) = true ↔ d2 < 2 * q * u.norm := by
      have hqnu_nn : 0 ≤ q * u.norm := mul_nonneg (by omega) (by omega)
      rw [hv31_9, hv29_9, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]
      constructor <;> intro h <;> linarith
    have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
    have hbucket : (q = 3 → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧ (4 ≤ q → 7 * u.norm ≤ |2 * u.dot v|) := by
      refine ⟨by omega, fun _ => by rw [abs_of_nonneg hd2_pos]; dsimp only [d2] at hge12; omega⟩
    by_cases hsame : 2 * q * u.norm ≤ d2
    · have hnot : ¬ (s9.getReg .x31).slt (s9.getReg .x29) = true := by rw [hslt_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc10
      have pc10' : s10.pc = pcOf (m + 83) := by rw [pc10]; cases roleA <;> rfl
      obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_sub regs (div_mem roleA (m + 83) (.SUB c.vReg c.vReg .x30) (by simp [divPart, m, c])) pc10' (by omega) hvnz
      obtain ⟨s12, r12, pc12, hdout_12, reg12⟩ := run_sub regs (div_mem roleA (m + 84) (.SUB c.doutReg .x31 .x29) (by simp [divPart, m, c])) pc11 (by omega) hdnz
      obtain ⟨s13, r13, pc13, reg13⟩ := run_jal0 regs (div_mem roleA (m + 85) (.JAL .x0 (off21 (m + 85) c.idxNext)) (by simp [divPart, m, c])) pc12 (by omega) hnxt_lt
      have r_to13 : GuardedRunsLE regs image s0 s13 23 23 := (((r_to10.thenDo r11).thenDo r12).thenDo r13).weaken (by omega) (by omega)
      have hinv : LoopInv (!roleA) v' u outBase s13 := by
        refine ⟨by rw [pc13]; cases roleA <;> rfl,
          by rw [reg13, reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10, hs9_a1],
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [reg13, reg12 _ (by cases roleA <;> decide), show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl,
            hv_11, reg10, reg10, hs9_v, hv30_9]; exact pack_subMul u v q
        · rw [reg13, reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10,
            show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl, hs9_u]
        · rw [reg13, reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10,
            show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl, hs9_nv]
        · rw [reg13, reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10,
            show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl, hs9_nu]
        · rw [reg13, show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl,
            hdout_12, reg11 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10, reg10,
            hv31_9, hv29_9, ofInt_sub, hcomm, hd2'_eq]; congr 1; ring
      have hsign : 2 * u.dot v' = 1 * |2 * u.dot v'| := by rw [one_mul, abs_of_nonneg (by omega)]
      have hmc : MainCond q 1 (5 + 23) := by
        rcases hq_case with ⟨hq6, _⟩ | hq7
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq6, rfl, rfl⟩))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq7, rfl, rfl⟩)))))))))
      exact SubStepResult.cont q 1 23 v' s13 r_to13 hinv (Or.inl ⟨rfl, rfl⟩) hv'_lt hd2'_abs (by rw [hcomm]; omega) hsign (by omega) ⟨by omega, by omega⟩ hbucket hmc
    · have halt : d2 < 2 * q * u.norm := by omega
      have hbr : (s9.getReg .x31).slt (s9.getReg .x29) = true := hslt_iff.mpr halt
      simp only [hbr, not_true_eq_false, ↓reduceIte] at pc10
      obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_sub regs (div_mem roleA (m + 80) (.SUB c.vReg .x30 c.vReg) (by simp [divPart, m, c])) pc10 (by omega) hvnz
      obtain ⟨s12, r12, pc12, hdout_12, reg12⟩ := run_sub regs (div_mem roleA (m + 81) (.SUB c.doutReg .x29 .x31) (by simp [divPart, m, c])) pc11 (by omega) hdnz
      obtain ⟨s13, r13, pc13, reg13⟩ := run_jal0 regs (div_mem roleA (m + 82) (.JAL .x0 (off21 (m + 82) c.idxNext)) (by simp [divPart, m, c])) pc12 (by omega) hnxt_lt
      have r_to13 : GuardedRunsLE regs image s0 s13 23 23 := (((r_to10.thenDo r11).thenDo r12).thenDo r13).weaken (by omega) (by omega)
      have hq7 : 7 ≤ q := by rcases hq_case with ⟨hq6, h12⟩ | h7 <;> nlinarith
      have hinv : LoopInv (!roleA) (vecNeg v') u outBase s13 := by
        refine ⟨by rw [pc13]; cases roleA <;> rfl,
          by rw [reg13, reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10, hs9_a1],
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [reg13, reg12 _ (by cases roleA <;> decide), show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl,
            hv_11, reg10, reg10, hv30_9, hs9_v]; exact pack_subMul_neg u v q
        · rw [reg13, reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10,
            show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl, hs9_u]
        · rw [reg13, reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10,
            show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl, hs9_nv, vecNeg_norm]
        · rw [reg13, reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10,
            show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl, hs9_nu]
        · rw [reg13, show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl,
            hdout_12, reg11 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10, reg10,
            hv29_9, hv31_9, ofInt_sub, vecNeg_dot_left, hcomm, show 2 * -(u.dot v') = -(2 * u.dot v') by ring, hd2'_eq]; congr 1; ring
      have hsign : 2 * u.dot v' = (-1) * |2 * u.dot v'| := by rw [abs_of_neg (by omega)]; ring
      have hnn : 0 ≤ 2 * (vecNeg v').dot u := by rw [vecNeg_dot_left, hcomm]; omega
      have hmc : MainCond q (-1) (5 + 23) :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq7, rfl, rfl⟩)))))))))
      exact SubStepResult.cont q (-1) 23 (vecNeg v') s13 r_to13 hinv (Or.inr ⟨rfl, rfl⟩) hv'_lt hd2'_abs hnn hsign (by omega) ⟨by omega, by omega⟩ hbucket hmc

/-- Execute `q6a` (`11*nu ≤ d2 < 12*nu`) given a 7-cycle prefix `r_pre` reaching `c.idxQ6a`. -/
theorem run_q6a (regs : MemoryRegions) {roleA : Bool} {u v : Vec2} {outBase : Nat} {s0 s : State}
    (r_pre : GuardedRunsLE regs image s0 s 7 7)
    (hpc : s.pc = pcOf (stateCfg roleA).idxQ6a)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA).nvReg = BitVec.ofInt 64 v.norm)
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 (2 * u.dot v - 6 * u.norm))
    (hx31 : s.getReg .x31 = BitVec.ofInt 64 (2 * u.dot v - 10 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hle : u.norm ≤ v.norm) (hnv_lt : v.norm < 2^35)
    (hge11 : 11 * u.norm ≤ 2 * u.dot v) (hlt12 : 2 * u.dot v < 12 * u.norm) :
    SubStepResult regs roleA u v outBase s0 := by
  set c := stateCfg roleA
  set m := c.idxMain
  set d2 := 2 * u.dot v
  have hm_lt : m < 200 := by cases roleA <;> decide
  have hexu_lt : c.idxExitU < 300 := by cases roleA <;> decide
  have hnxt_lt : c.idxNext < 300 := by cases roleA <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> decide
  have hpc0 : s.pc = pcOf (m + 61) := by rw [hpc]; cases roleA <;> rfl
  obtain ⟨s1, r1, pc1, hx29_1, reg1⟩ := run_addi regs (q6a_mem roleA (m + 61) (.ADDI .x29 .x0 6#12) (by simp [q6aPart, m, c])) hpc0 (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hx28_2, reg2⟩ := run_mul regs (q6a_mem roleA (m + 62) (.MUL .x28 .x30 .x29) (by simp [q6aPart, m, c])) pc1 (by omega) (by decide)
  obtain ⟨s3, r3, pc3, hnv_3, reg3⟩ := run_sub regs (q6a_mem roleA (m + 63) (.SUB c.nvReg c.nvReg .x28) (by simp [q6aPart, m, c])) pc2 (by omega) hnvnz
  obtain ⟨s4, r4, pc4, reg4⟩ := run_bgeu regs (q6a_mem roleA (m + 64) (.BGEU c.nvReg c.nuReg (off13 (m + 64) c.idxExitU)) (by simp [q6aPart, m, c])) pc3 (by omega) hexu_lt
  have hv29_1 : s1.getReg .x29 = BitVec.ofInt 64 6 := by
    rw [hx29_1, show s.getReg .x0 = 0#64 from rfl]; decide
  have hv28_2 : s2.getReg .x28 = BitVec.ofInt 64 (6 * (d2 - 6 * u.norm)) := by
    rw [hx28_2, reg1 _ (by decide), hx30, hv29_1, ofInt_mul]; congr 1; ring
  set v' := v.subMul 6 u
  have hnv'_eq : v'.norm = v.norm - 6 * (d2 - 6 * u.norm) := by dsimp only [v', d2]; exact Vec2.norm_subMul u v 6
  have hvnv_3 : s3.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hnv, hv28_2, ofInt_sub, hnv'_eq]
  have hs3_nu : s3.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg3 _ (by cases roleA <;> decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hnu]
  have hs3_a1 : s3.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg3 _ (by cases roleA <;> decide), reg2 _ (by decide), reg1 _ (by decide), ha1]
  have hs3_u : s3.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg3 _ (by cases roleA <;> decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hu]
  have hs3_v : s3.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
    rw [reg3 _ (by cases roleA <;> decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hv]
  have r_to4 : GuardedRunsLE regs image s0 s4 12 12 := ((((r_pre.thenDo r1).thenDo r2).thenDo r3).thenDo r4).weaken (by omega) (by omega)
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hnv'_hi : v'.norm < 2^64 := by omega
  have hult_iff : (s3.getReg c.nvReg).ult (s3.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hvnv_3, hs3_nu]; exact ofInt_ult_iff v'.norm_nonneg hnv'_hi (by omega) (by omega)
  have hd2'_eq : 2 * u.dot v' = d2 - 12 * u.norm := by dsimp only [v', d2]; rw [d2_subMul]; ring
  have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by rw [hd2'_eq, abs_le]; constructor <;> omega
  by_cases hdone : u.norm ≤ v'.norm
  · have hnot : ¬ (s3.getReg c.nvReg).ult (s3.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc4
    have habs_d2 : |2 * u.dot v| = d2 := abs_of_nonneg (by omega)
    exact SubStepResult.exitU 12 s4 r_to4
      ⟨by rw [pc4]; cases roleA <;> rfl, by rw [reg4]; exact hs3_a1, by rw [reg4]; cases roleA <;> exact hs3_u⟩
      ⟨v', Vec2.det_subMul u v 6, hdone, hd2'_abs⟩
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; omega, by rw [habs_d2]; omega⟩))))))) (by omega)
  · have hv'_lt : v'.norm < u.norm := by omega
    have hult : (s3.getReg c.nvReg).ult (s3.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc4
    obtain ⟨s5, r5, pc5, hx28_5, reg5⟩ := run_mul regs (q6a_mem roleA (m + 65) (.MUL .x28 c.uReg .x29) (by simp [q6aPart, m, c])) pc4 (by omega) (by decide)
    obtain ⟨s6, r6, pc6, hv_6, reg6⟩ := run_sub regs (q6a_mem roleA (m + 66) (.SUB c.vReg .x28 c.vReg) (by simp [q6aPart, m, c])) pc5 (by omega) hvnz
    obtain ⟨s7, r7, pc7, hx29_7, reg7⟩ := run_slli regs (q6a_mem roleA (m + 67) (.SLLI .x29 c.nuReg 1) (by simp [q6aPart, m, c])) pc6 (by omega) (by decide)
    obtain ⟨s8, r8, pc8, hdout_8, reg8⟩ := run_sub regs (q6a_mem roleA (m + 68) (.SUB c.doutReg .x29 .x31) (by simp [q6aPart, m, c])) pc7 (by omega) hdnz
    obtain ⟨s9, r9, pc9, reg9⟩ := run_jal0 regs (q6a_mem roleA (m + 69) (.JAL .x0 (off21 (m + 69) c.idxNext)) (by simp [q6aPart, m, c])) pc8 (by omega) hnxt_lt
    have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 6 := by
      rw [reg4, reg3 _ (by cases roleA <;> decide), reg2 _ (by decide), hv29_1]
    have hv28_5 : s5.getReg .x28 = BitVec.ofInt 64 (6 * pack u) := by
      rw [hx28_5, reg4, hs3_u, hv29_4, ofInt_mul]; congr 1; ring
    have hv29_7 : s7.getReg .x29 = BitVec.ofInt 64 (2 * u.norm) := by
      rw [hx29_7, reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide), reg4, hs3_nu, ofInt_slli]; congr 1; norm_num; ring
    have hv31_7 : s7.getReg .x31 = BitVec.ofInt 64 (d2 - 10 * u.norm) := by
      rw [reg7 _ (by decide), reg6 _ (by cases roleA <;> decide), reg5 _ (by decide), reg4,
          reg3 _ (by cases roleA <;> decide), reg2 _ (by decide), reg1 _ (by decide), hx31]
    have r_to9 : GuardedRunsLE regs image s0 s9 18 18 :=
      (((((r_to4.thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).weaken (by omega) (by omega)
    have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
    have hinv : LoopInv (!roleA) (vecNeg v') u outBase s9 := by
      refine ⟨by rw [pc9]; cases roleA <;> rfl,
        by rw [reg9, reg8 _ (by cases roleA <;> decide), reg7 _ (by decide), reg6 _ (by cases roleA <;> decide), reg5 _ (by decide), reg4, hs3_a1],
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg9, reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide),
          show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl,
          hv_6, hv28_5, reg5 _ (by cases roleA <;> decide), reg4, hs3_v]; exact pack_subMul_neg u v 6
      · rw [reg9, reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide),
          reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide), reg4,
          show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl, hs3_u]
      · rw [reg9, reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide),
          reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide), reg4,
          show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl, hvnv_3, vecNeg_norm]
      · rw [reg9, reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide),
          reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide), reg4,
          show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl, hs3_nu]
      · rw [reg9, show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl,
          hdout_8, hv29_7, hv31_7, ofInt_sub, vecNeg_dot_left, hcomm, show 2 * -(u.dot v') = -(2 * u.dot v') by ring, hd2'_eq]; congr 1; ring
    have hsign : 2 * u.dot v' = (-1) * |2 * u.dot v'| := by rw [abs_of_neg (by omega)]; ring
    have hnn : 0 ≤ 2 * (vecNeg v').dot u := by rw [vecNeg_dot_left, hcomm]; omega
    exact SubStepResult.cont 6 (-1) 18 (vecNeg v') s9 r_to9 hinv (Or.inr ⟨rfl, rfl⟩) hv'_lt hd2'_abs hnn hsign (by omega) ⟨by omega, by omega⟩
      ⟨by omega, fun _ => by rw [abs_of_nonneg (by omega)]; dsimp only [d2] at hge11; omega⟩
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))

/-- Execute `ge9` (`9*nu ≤ d2 < 12*nu`) given a 5-cycle prefix `r_pre` reaching `c.idxGe9`. -/
theorem run_ge9 (regs : MemoryRegions) {roleA : Bool} {u v : Vec2} {outBase : Nat} {s0 s : State}
    (r_pre : GuardedRunsLE regs image s0 s 5 5)
    (hpc : s.pc = pcOf (stateCfg roleA).idxGe9)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA).nvReg = BitVec.ofInt 64 v.norm)
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (2 * u.dot v - 5 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 (2 * u.dot v - 6 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hle : u.norm ≤ v.norm) (hnv_lt : v.norm < 2^35)
    (hge9 : 9 * u.norm ≤ 2 * u.dot v) (hlt12 : 2 * u.dot v < 12 * u.norm) :
    SubStepResult regs roleA u v outBase s0 := by
  set c := stateCfg roleA
  set m := c.idxMain
  set d2 := 2 * u.dot v
  have hm_lt : m < 200 := by cases roleA <;> decide
  have hexu_lt : c.idxExitU < 300 := by cases roleA <;> decide
  have hnxt_lt : c.idxNext < 300 := by cases roleA <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> decide
  have h63 : (12 : Int) * 2^35 < 2^63 := by norm_num
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hpc0 : s.pc = pcOf (m + 46) := by rw [hpc]; cases roleA <;> rfl
  obtain ⟨s1, r1, pc1, hx31_1, reg1⟩ := run_sub regs (ge9_mem roleA (m + 46) (.SUB .x31 .x30 .x28) (by simp [ge9Part, m, c])) hpc0 (by omega) (by decide)
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (ge9_mem roleA (m + 47) (.BGE .x31 c.nuReg (off13 (m + 47) c.idxQ6a)) (by simp [ge9Part, m, c])) pc1 (by omega) (by cases roleA <;> decide)
  have hv31_1 : s1.getReg .x31 = BitVec.ofInt 64 (d2 - 10 * u.norm) := by
    rw [hx31_1, hx30, hx28, ofInt_sub]; congr 1; ring
  have hs1_nu : s1.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg1 _ (by cases roleA <;> decide), hnu]
  have r_to2 : GuardedRunsLE regs image s0 s2 7 7 := ((r_pre.thenDo r1).thenDo r2).weaken (by omega) (by omega)
  have hslt_11 : (s1.getReg .x31).slt (s1.getReg c.nuReg) = true ↔ d2 < 11 * u.norm := by
    rw [hv31_1, hs1_nu, ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)]; omega
  by_cases hge11 : 11 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg .x31).slt (s1.getReg c.nuReg) = true := by rw [hslt_11]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact run_q6a regs r_to2 pc2
      (by rw [reg2, reg1 _ (by decide), ha1])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hu])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hv])
      (by rw [reg2, hs1_nu])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hnv])
      (by rw [reg2, reg1 _ (by decide), hx30])
      (by rw [reg2, hv31_1])
      hnu1 hle hnv_lt hge11 hlt12
  · have hlt11 : d2 < 11 * u.norm := by omega
    have hbr : (s1.getReg .x31).slt (s1.getReg c.nuReg) = true := hslt_11.mpr hlt11
    simp only [hbr, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, hx30_3, reg3⟩ := run_slli regs (ge9_mem roleA (m + 48) (.SLLI .x30 .x29 2) (by simp [ge9Part, m, c])) pc2 (by omega) (by decide)
    obtain ⟨s4, r4, pc4, hx30_4, reg4⟩ := run_add regs (ge9_mem roleA (m + 49) (.ADD .x30 .x30 .x29) (by simp [ge9Part, m, c])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (ge9_mem roleA (m + 50) (.SUB c.nvReg c.nvReg .x30) (by simp [ge9Part, m, c])) pc4 (by omega) hnvnz
    obtain ⟨s6, r6, pc6, reg6⟩ := run_bgeu regs (ge9_mem roleA (m + 51) (.BGEU c.nvReg c.nuReg (off13 (m + 51) c.idxExitU)) (by simp [ge9Part, m, c])) pc5 (by omega) hexu_lt
    have hv29_2 : s2.getReg .x29 = BitVec.ofInt 64 (d2 - 5 * u.norm) := by rw [reg2, reg1 _ (by decide), hx29]
    have hv30_3 : s3.getReg .x30 = BitVec.ofInt 64 (4 * (d2 - 5 * u.norm)) := by
      rw [hx30_3, hv29_2, ofInt_slli]; congr 1; norm_num; ring
    have hv30_4 : s4.getReg .x30 = BitVec.ofInt 64 (5 * (d2 - 5 * u.norm)) := by
      rw [hx30_4, hv30_3, reg3 _ (by decide), hv29_2, ofInt_add]; congr 1; ring
    set v' := v.subMul 5 u
    have hnv'_eq : v'.norm = v.norm - 5 * (d2 - 5 * u.norm) := by dsimp only [v', d2]; exact Vec2.norm_subMul u v 5
    have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_5, reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), reg2, reg1 _ (by cases roleA <;> decide), hnv, hv30_4, ofInt_sub, hnv'_eq]
    have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), reg2, hs1_nu]
    have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by decide), reg3 _ (by decide), reg2, reg1 _ (by decide), ha1]
    have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), reg2, reg1 _ (by cases roleA <;> decide), hu]
    have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), reg2, reg1 _ (by cases roleA <;> decide), hv]
    have r_to6 : GuardedRunsLE regs image s0 s6 11 11 := ((((r_to2.thenDo r3).thenDo r4).thenDo r5).thenDo r6).weaken (by omega) (by omega)
    have hnv'_hi : v'.norm < 2^64 := by omega
    have hult_iff : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_5, hs5_nu]; exact ofInt_ult_iff v'.norm_nonneg hnv'_hi (by omega) (by omega)
    have hd2'_eq : 2 * u.dot v' = d2 - 10 * u.norm := by dsimp only [v', d2]; rw [d2_subMul]; ring
    have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by rw [hd2'_eq, abs_le]; constructor <;> omega
    by_cases hdone : u.norm ≤ v'.norm
    · have hnot : ¬ (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc6
      have habs_d2 : |2 * u.dot v| = d2 := abs_of_nonneg (by omega)
      exact SubStepResult.exitU 11 s6 r_to6
        ⟨by rw [pc6]; cases roleA <;> rfl, by rw [reg6]; exact hs5_a1, by rw [reg6]; cases roleA <;> exact hs5_u⟩
        ⟨v', Vec2.det_subMul u v 5, hdone, hd2'_abs⟩
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; omega, by rw [habs_d2]; omega⟩)))))) (by omega)
    · have hv'_lt : v'.norm < u.norm := by omega
      have hult : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc6
      obtain ⟨s7, r7, pc7, hx30_7, reg7⟩ := run_slli regs (ge9_mem roleA (m + 52) (.SLLI .x30 c.uReg 2) (by simp [ge9Part, m, c])) pc6 (by omega) (by decide)
      obtain ⟨s8, r8, pc8, hx30_8, reg8⟩ := run_add regs (ge9_mem roleA (m + 53) (.ADD .x30 .x30 c.uReg) (by simp [ge9Part, m, c])) pc7 (by omega) (by decide)
      obtain ⟨s9, r9, pc9, reg9⟩ := run_bge regs (ge9_mem roleA (m + 54) (.BGE .x31 .x0 (off13 (m + 54) c.idxQ5s)) (by simp [ge9Part, m, c])) pc8 (by omega) (by cases roleA <;> decide)
      have hv30_7 : s7.getReg .x30 = BitVec.ofInt 64 (4 * pack u) := by
        rw [hx30_7, reg6, hs5_u, ofInt_slli]; congr 1; norm_num; ring
      have hv30_8 : s8.getReg .x30 = BitVec.ofInt 64 (5 * pack u) := by
        rw [hx30_8, hv30_7, reg7 _ (by cases roleA <;> decide), reg6, hs5_u, ofInt_add]; congr 1; ring
      have hv31_8 : s8.getReg .x31 = BitVec.ofInt 64 (d2 - 10 * u.norm) := by
        rw [reg8 _ (by decide), reg7 _ (by decide), reg6, reg5 _ (by cases roleA <;> decide), reg4 _ (by decide), reg3 _ (by decide), reg2, hv31_1]
      have hs8_a1 : s8.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg8 _ (by decide), reg7 _ (by decide), reg6, hs5_a1]
      have hs8_u : s8.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide), reg6, hs5_u]
      have hs8_v : s8.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide), reg6, hs5_v]
      have hs8_nu : s8.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide), reg6, hs5_nu]
      have hs8_nv : s8.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by rw [reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide), reg6, hvnv_5]
      have r_to9 : GuardedRunsLE regs image s0 s9 14 14 := (((r_to6.thenDo r7).thenDo r8).thenDo r9).weaken (by omega) (by omega)
      have hslt_0 : (s8.getReg .x31).slt (s8.getReg .x0) = true ↔ d2 < 10 * u.norm := by
        rw [hv31_8, show s8.getReg .x0 = BitVec.ofInt 64 0 from rfl, ofInt_slt_iff (by omega) (by omega) (by norm_num) (by norm_num)]; omega
      have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
      have hbucket : (5 = (3 : Int) → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧ (4 ≤ (5 : Int) → 7 * u.norm ≤ |2 * u.dot v|) :=
        ⟨by omega, fun _ => by rw [abs_of_nonneg (by omega)]; dsimp only [d2] at hge9; omega⟩
      by_cases hsame : 10 * u.norm ≤ d2
      · have hnot : ¬ (s8.getReg .x31).slt (s8.getReg .x0) = true := by rw [hslt_0]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc9
        have pc9' : s9.pc = pcOf (m + 58) := by rw [pc9]; cases roleA <;> rfl
        obtain ⟨s10, r10, pc10, hdout_10, reg10⟩ := run_addi regs (ge9_mem roleA (m + 58) (.ADDI c.doutReg .x31 0#12) (by simp [ge9Part, m, c])) pc9' (by omega) hdnz
        obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_sub regs (ge9_mem roleA (m + 59) (.SUB c.vReg c.vReg .x30) (by simp [ge9Part, m, c])) pc10 (by omega) hvnz
        obtain ⟨s12, r12, pc12, reg12⟩ := run_jal0 regs (ge9_mem roleA (m + 60) (.JAL .x0 (off21 (m + 60) c.idxNext)) (by simp [ge9Part, m, c])) pc11 (by omega) hnxt_lt
        have r_to12 : GuardedRunsLE regs image s0 s12 17 17 := (((r_to9.thenDo r10).thenDo r11).thenDo r12).weaken (by omega) (by omega)
        have hinv : LoopInv (!roleA) v' u outBase s12 := by
          refine ⟨by rw [pc12]; cases roleA <;> rfl,
            by rw [reg12, reg11 _ (by cases roleA <;> decide), reg10 _ (by cases roleA <;> decide), reg9, hs8_a1],
            ?_, ?_, ?_, ?_, ?_⟩
          · rw [reg12, show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl,
              hv_11, reg10 _ (by cases roleA <;> decide), reg10 _ (by cases roleA <;> decide), reg9, reg9, hs8_v, hv30_8]; exact pack_subMul u v 5
          · rw [reg12, reg11 _ (by cases roleA <;> decide), reg10 _ (by cases roleA <;> decide), reg9,
              show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl, hs8_u]
          · rw [reg12, reg11 _ (by cases roleA <;> decide), reg10 _ (by cases roleA <;> decide), reg9,
              show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl, hs8_nv]
          · rw [reg12, reg11 _ (by cases roleA <;> decide), reg10 _ (by cases roleA <;> decide), reg9,
              show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl, hs8_nu]
          · rw [reg12, reg11 _ (by cases roleA <;> decide), show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl,
              hdout_10, reg9, hv31_8, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero, hcomm, hd2'_eq]
        exact SubStepResult.cont 5 1 17 v' s12 r_to12 hinv (Or.inl ⟨rfl, rfl⟩) hv'_lt hd2'_abs (by rw [hcomm]; omega)
          (by rw [one_mul, abs_of_nonneg (by dsimp only [v'] at hd2'_eq; omega)]) (by omega) ⟨by omega, by omega⟩ hbucket
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))
      · have halt : d2 < 10 * u.norm := by omega
        have hbr : (s8.getReg .x31).slt (s8.getReg .x0) = true := hslt_0.mpr halt
        simp only [hbr, not_true_eq_false, ↓reduceIte] at pc9
        obtain ⟨s10, r10, pc10, hdout_10, reg10⟩ := run_sub regs (ge9_mem roleA (m + 55) (.SUB c.doutReg .x0 .x31) (by simp [ge9Part, m, c])) pc9 (by omega) hdnz
        obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_sub regs (ge9_mem roleA (m + 56) (.SUB c.vReg .x30 c.vReg) (by simp [ge9Part, m, c])) pc10 (by omega) hvnz
        obtain ⟨s12, r12, pc12, reg12⟩ := run_jal0 regs (ge9_mem roleA (m + 57) (.JAL .x0 (off21 (m + 57) c.idxNext)) (by simp [ge9Part, m, c])) pc11 (by omega) hnxt_lt
        have r_to12 : GuardedRunsLE regs image s0 s12 17 17 := (((r_to9.thenDo r10).thenDo r11).thenDo r12).weaken (by omega) (by omega)
        have hinv : LoopInv (!roleA) (vecNeg v') u outBase s12 := by
          refine ⟨by rw [pc12]; cases roleA <;> rfl,
            by rw [reg12, reg11 _ (by cases roleA <;> decide), reg10 _ (by cases roleA <;> decide), reg9, hs8_a1],
            ?_, ?_, ?_, ?_, ?_⟩
          · rw [reg12, show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl,
              hv_11, reg10 _ (by cases roleA <;> decide), reg10 _ (by cases roleA <;> decide), reg9, reg9, hv30_8, hs8_v]; exact pack_subMul_neg u v 5
          · rw [reg12, reg11 _ (by cases roleA <;> decide), reg10 _ (by cases roleA <;> decide), reg9,
              show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl, hs8_u]
          · rw [reg12, reg11 _ (by cases roleA <;> decide), reg10 _ (by cases roleA <;> decide), reg9,
              show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl, hs8_nv, vecNeg_norm]
          · rw [reg12, reg11 _ (by cases roleA <;> decide), reg10 _ (by cases roleA <;> decide), reg9,
              show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl, hs8_nu]
          · rw [reg12, reg11 _ (by cases roleA <;> decide), show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl,
              hdout_10, show s9.getReg .x0 = 0#64 from rfl, reg9, hv31_8, ofInt_neg, vecNeg_dot_left, hcomm, show 2 * -(u.dot v') = -(2 * u.dot v') by ring, hd2'_eq]
        have hnn : 0 ≤ 2 * (vecNeg v').dot u := by rw [vecNeg_dot_left, hcomm]; omega
        exact SubStepResult.cont 5 (-1) 17 (vecNeg v') s12 r_to12 hinv (Or.inr ⟨rfl, rfl⟩) hv'_lt hd2'_abs hnn
          (by rw [abs_of_neg (by dsimp only [v'] at hd2'_eq; omega)]; ring) (by omega) ⟨by omega, by omega⟩ hbucket
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))

/-- Execute `ge7` (`7*nu ≤ d2`) given a 2-cycle prefix `r_pre` reaching `c.idxGe7`. -/
theorem run_ge7 (regs : MemoryRegions) {roleA : Bool} {u v : Vec2} {outBase : Nat} {s0 s : State}
    (r_pre : GuardedRunsLE regs image s0 s 2 2)
    (hpc : s.pc = pcOf (stateCfg roleA).idxGe7)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA).nvReg = BitVec.ofInt 64 v.norm)
    (hdin : s.getReg (stateCfg roleA).dinReg = BitVec.ofInt 64 (2 * u.dot v))
    (hdout : s.getReg (stateCfg roleA).doutReg = BitVec.ofInt 64 (2 * u.dot v - 4 * u.norm))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (2 * u.dot v - 5 * u.norm))
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 (2 * u.dot v - 6 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hle : u.norm ≤ v.norm) (hnv_lt : v.norm < 2^35)
    (hge7 : 7 * u.norm ≤ 2 * u.dot v) :
    SubStepResult regs roleA u v outBase s0 := by
  set c := stateCfg roleA
  set m := c.idxMain
  set d2 := 2 * u.dot v
  have hm_lt : m < 200 := by cases roleA <;> decide
  have hexu_lt : c.idxExitU < 300 := by cases roleA <;> decide
  have hnxt_lt : c.idxNext < 300 := by cases roleA <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> decide
  have hd2_le2nv : d2 ≤ 2 * v.norm := by
    have hcs := vec_cauchy_schwarz u v
    have hsq : d2^2 ≤ (2 * v.norm)^2 := by dsimp only [d2]; nlinarith
    nlinarith
  have h63 : (12 : Int) * 2^35 < 2^63 := by norm_num
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hpc0 : s.pc = pcOf (m + 32) := by rw [hpc]; cases roleA <;> rfl
  obtain ⟨s1, r1, pc1, hx31_1, reg1⟩ := run_slli regs (ge7_mem roleA (m + 32) (.SLLI .x31 .x28 1) (by simp [ge7Part, m, c])) hpc0 (by omega) (by decide)
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (ge7_mem roleA (m + 33) (.BGE c.doutReg .x31 (off13 (m + 33) c.idxDiv)) (by simp [ge7Part, m, c])) pc1 (by omega) (by cases roleA <;> decide)
  have hv31_1 : s1.getReg .x31 = BitVec.ofInt 64 (8 * u.norm) := by
    rw [hx31_1, hx28, ofInt_slli]; congr 1; norm_num; ring
  have hs1_dout : s1.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by rw [reg1 _ (by cases roleA <;> decide), hdout]
  have r_to2 : GuardedRunsLE regs image s0 s2 4 4 := ((r_pre.thenDo r1).thenDo r2).weaken (by omega) (by omega)
  have hslt_12 : (s1.getReg c.doutReg).slt (s1.getReg .x31) = true ↔ d2 < 12 * u.norm := by
    rw [hs1_dout, hv31_1, ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)]; omega
  by_cases hge12 : 12 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg c.doutReg).slt (s1.getReg .x31) = true := by rw [hslt_12]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact run_div regs r_to2 pc2
      (by rw [reg2, reg1 _ (by decide), ha1])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hu])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hv])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hnu])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hnv])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hdin])
      hnu1 hle hnv_lt hge12
  · have hlt12 : d2 < 12 * u.norm := by omega
    have hbr : (s1.getReg c.doutReg).slt (s1.getReg .x31) = true := hslt_12.mpr hlt12
    simp only [hbr, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, reg3⟩ := run_bge regs (ge7_mem roleA (m + 34) (.BGE .x29 .x28 (off13 (m + 34) c.idxGe9)) (by simp [ge7Part, m, c])) pc2 (by omega) (by cases roleA <;> decide)
    have hv29_2 : s2.getReg .x29 = BitVec.ofInt 64 (d2 - 5 * u.norm) := by rw [reg2, reg1 _ (by decide), hx29]
    have hv28_2 : s2.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by rw [reg2, reg1 _ (by decide), hx28]
    have r_to3 : GuardedRunsLE regs image s0 s3 5 5 := (r_to2.thenDo r3).weaken (by omega) (by omega)
    have hslt_9 : (s2.getReg .x29).slt (s2.getReg .x28) = true ↔ d2 < 9 * u.norm := by
      rw [hv29_2, hv28_2, ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    by_cases hge9 : 9 * u.norm ≤ d2
    · have hnot : ¬ (s2.getReg .x29).slt (s2.getReg .x28) = true := by rw [hslt_9]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc3
      exact run_ge9 regs r_to3 pc3
        (by rw [reg3, reg2, reg1 _ (by decide), ha1])
        (by rw [reg3, reg2, reg1 _ (by cases roleA <;> decide), hu])
        (by rw [reg3, reg2, reg1 _ (by cases roleA <;> decide), hv])
        (by rw [reg3, reg2, reg1 _ (by cases roleA <;> decide), hnu])
        (by rw [reg3, reg2, reg1 _ (by cases roleA <;> decide), hnv])
        (by rw [reg3, hv28_2])
        (by rw [reg3, hv29_2])
        (by rw [reg3, reg2, reg1 _ (by decide), hx30])
        hnu1 hle hnv_lt hge9 hlt12
    · have hlt9 : d2 < 9 * u.norm := by omega
      have hbr2 : (s2.getReg .x29).slt (s2.getReg .x28) = true := hslt_9.mpr hlt9
      simp only [hbr2, not_true_eq_false, ↓reduceIte] at pc3
      obtain ⟨s4, r4, pc4, hx31_4, reg4⟩ := run_slli regs (ge7_mem roleA (m + 35) (.SLLI .x31 c.doutReg 2) (by simp [ge7Part, m, c])) pc3 (by omega) (by decide)
      obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (ge7_mem roleA (m + 36) (.SUB c.nvReg c.nvReg .x31) (by simp [ge7Part, m, c])) pc4 (by omega) hnvnz
      obtain ⟨s6, r6, pc6, reg6⟩ := run_bgeu regs (ge7_mem roleA (m + 37) (.BGEU c.nvReg c.nuReg (off13 (m + 37) c.idxExitU)) (by simp [ge7Part, m, c])) pc5 (by omega) hexu_lt
      have hs3_dout : s3.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by rw [reg3, reg2, hs1_dout]
      have hv31_4 : s4.getReg .x31 = BitVec.ofInt 64 (4 * (d2 - 4 * u.norm)) := by
        rw [hx31_4, hs3_dout, ofInt_slli]; congr 1; norm_num; ring
      set v' := v.subMul 4 u
      have hnv'_eq : v'.norm = v.norm - 4 * (d2 - 4 * u.norm) := by dsimp only [v', d2]; exact Vec2.norm_subMul u v 4
      have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [hnv_5, reg4 _ (by cases roleA <;> decide), reg3, reg2, reg1 _ (by cases roleA <;> decide), hnv, hv31_4, ofInt_sub, hnv'_eq]
      have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3, reg2, reg1 _ (by cases roleA <;> decide), hnu]
      have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by decide), reg3, reg2, reg1 _ (by decide), ha1]
      have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3, reg2, reg1 _ (by cases roleA <;> decide), hu]
      have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3, reg2, reg1 _ (by cases roleA <;> decide), hv]
      have r_to6 : GuardedRunsLE regs image s0 s6 8 8 := (((r_to3.thenDo r4).thenDo r5).thenDo r6).weaken (by omega) (by omega)
      have hnv'_hi : v'.norm < 2^64 := by omega
      have hult_iff : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
        rw [hvnv_5, hs5_nu]; exact ofInt_ult_iff v'.norm_nonneg hnv'_hi (by omega) (by omega)
      have hd2'_eq : 2 * u.dot v' = d2 - 8 * u.norm := by dsimp only [v', d2]; rw [d2_subMul]; ring
      have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by rw [hd2'_eq, abs_le]; constructor <;> omega
      by_cases hdone : u.norm ≤ v'.norm
      · have hnot : ¬ (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := by rw [hult_iff]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc6
        have habs_d2 : |2 * u.dot v| = d2 := abs_of_nonneg (by omega)
        exact SubStepResult.exitU 8 s6 r_to6
          ⟨by rw [pc6]; cases roleA <;> rfl, by rw [reg6]; exact hs5_a1, by rw [reg6]; cases roleA <;> exact hs5_u⟩
          ⟨v', Vec2.det_subMul u v 4, hdone, hd2'_abs⟩
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; omega, by rw [habs_d2]; omega⟩))))) (by omega)
      · have hv'_lt : v'.norm < u.norm := by omega
        have hult : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
        simp only [hult, not_true_eq_false, ↓reduceIte] at pc6
        obtain ⟨s7, r7, pc7, hx30_7, reg7⟩ := run_slli regs (ge7_mem roleA (m + 38) (.SLLI .x30 c.uReg 2) (by simp [ge7Part, m, c])) pc6 (by omega) (by decide)
        obtain ⟨s8, r8, pc8, reg8⟩ := run_bge regs (ge7_mem roleA (m + 39) (.BGE c.doutReg .x28 (off13 (m + 39) c.idxQ4s)) (by simp [ge7Part, m, c])) pc7 (by omega) (by cases roleA <;> decide)
        have hv30_7 : s7.getReg .x30 = BitVec.ofInt 64 (4 * pack u) := by
          rw [hx30_7, reg6, hs5_u, ofInt_slli]; congr 1; norm_num; ring
        have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by
          rw [reg7 _ (by cases roleA <;> decide), reg6, reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), hs3_dout]
        have hs7_x28 : s7.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by
          rw [reg7 _ (by decide), reg6, reg5 _ (by cases roleA <;> decide), reg4 _ (by decide), reg3, hv28_2]
        have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg7 _ (by decide), reg6, hs5_a1]
        have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg7 _ (by cases roleA <;> decide), reg6, hs5_u]
        have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg7 _ (by cases roleA <;> decide), reg6, hs5_v]
        have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg7 _ (by cases roleA <;> decide), reg6, hs5_nu]
        have hs7_nv : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by rw [reg7 _ (by cases roleA <;> decide), reg6, hvnv_5]
        have r_to8 : GuardedRunsLE regs image s0 s8 10 10 := ((r_to6.thenDo r7).thenDo r8).weaken (by omega) (by omega)
        have hslt_8 : (s7.getReg c.doutReg).slt (s7.getReg .x28) = true ↔ d2 < 8 * u.norm := by
          rw [hs7_dout, hs7_x28, ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)]; omega
        have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
        have hbucket : (4 = (3 : Int) → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧ (4 ≤ (4 : Int) → 7 * u.norm ≤ |2 * u.dot v|) :=
          ⟨by omega, fun _ => by rw [abs_of_nonneg (by omega)]; dsimp only [d2] at hge7; omega⟩
        by_cases hsame : 8 * u.norm ≤ d2
        · have hnot : ¬ (s7.getReg c.doutReg).slt (s7.getReg .x28) = true := by rw [hslt_8]; omega
          simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
          have pc8' : s8.pc = pcOf (m + 43) := by rw [pc8]; cases roleA <;> rfl
          obtain ⟨s9, r9, pc9, hdout_9, reg9⟩ := run_sub regs (ge7_mem roleA (m + 43) (.SUB c.doutReg c.doutReg .x28) (by simp [ge7Part, m, c])) pc8' (by omega) hdnz
          obtain ⟨s10, r10, pc10, hv_10, reg10⟩ := run_sub regs (ge7_mem roleA (m + 44) (.SUB c.vReg c.vReg .x30) (by simp [ge7Part, m, c])) pc9 (by omega) hvnz
          obtain ⟨s11, r11, pc11, reg11⟩ := run_jal0 regs (ge7_mem roleA (m + 45) (.JAL .x0 (off21 (m + 45) c.idxNext)) (by simp [ge7Part, m, c])) pc10 (by omega) hnxt_lt
          have r_to11 : GuardedRunsLE regs image s0 s11 13 13 := (((r_to8.thenDo r9).thenDo r10).thenDo r11).weaken (by omega) (by omega)
          have hinv : LoopInv (!roleA) v' u outBase s11 := by
            refine ⟨by rw [pc11]; cases roleA <;> rfl,
              by rw [reg11, reg10 _ (by cases roleA <;> decide), reg9 _ (by cases roleA <;> decide), reg8, hs7_a1],
              ?_, ?_, ?_, ?_, ?_⟩
            · rw [reg11, show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl,
                hv_10, reg9 _ (by cases roleA <;> decide), reg9 _ (by cases roleA <;> decide), reg8, reg8, hs7_v, hv30_7]; exact pack_subMul u v 4
            · rw [reg11, reg10 _ (by cases roleA <;> decide), reg9 _ (by cases roleA <;> decide), reg8,
                show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl, hs7_u]
            · rw [reg11, reg10 _ (by cases roleA <;> decide), reg9 _ (by cases roleA <;> decide), reg8,
                show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl, hs7_nv]
            · rw [reg11, reg10 _ (by cases roleA <;> decide), reg9 _ (by cases roleA <;> decide), reg8,
                show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl, hs7_nu]
            · rw [reg11, reg10 _ (by cases roleA <;> decide), show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl,
                hdout_9, reg8, reg8, hs7_dout, hs7_x28, ofInt_sub, hcomm, hd2'_eq]; congr 1; ring
          exact SubStepResult.cont 4 1 13 v' s11 r_to11 hinv (Or.inl ⟨rfl, rfl⟩) hv'_lt hd2'_abs (by rw [hcomm]; omega)
            (by rw [one_mul, abs_of_nonneg (by dsimp only [v'] at hd2'_eq; omega)]) (by omega) ⟨by omega, by omega⟩ hbucket
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
        · have halt : d2 < 8 * u.norm := by omega
          have hbr3 : (s7.getReg c.doutReg).slt (s7.getReg .x28) = true := hslt_8.mpr halt
          simp only [hbr3, not_true_eq_false, ↓reduceIte] at pc8
          obtain ⟨s9, r9, pc9, hdout_9, reg9⟩ := run_sub regs (ge7_mem roleA (m + 40) (.SUB c.doutReg .x28 c.doutReg) (by simp [ge7Part, m, c])) pc8 (by omega) hdnz
          obtain ⟨s10, r10, pc10, hv_10, reg10⟩ := run_sub regs (ge7_mem roleA (m + 41) (.SUB c.vReg .x30 c.vReg) (by simp [ge7Part, m, c])) pc9 (by omega) hvnz
          obtain ⟨s11, r11, pc11, reg11⟩ := run_jal0 regs (ge7_mem roleA (m + 42) (.JAL .x0 (off21 (m + 42) c.idxNext)) (by simp [ge7Part, m, c])) pc10 (by omega) hnxt_lt
          have r_to11 : GuardedRunsLE regs image s0 s11 13 13 := (((r_to8.thenDo r9).thenDo r10).thenDo r11).weaken (by omega) (by omega)
          have hinv : LoopInv (!roleA) (vecNeg v') u outBase s11 := by
            refine ⟨by rw [pc11]; cases roleA <;> rfl,
              by rw [reg11, reg10 _ (by cases roleA <;> decide), reg9 _ (by cases roleA <;> decide), reg8, hs7_a1],
              ?_, ?_, ?_, ?_, ?_⟩
            · rw [reg11, show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl,
                hv_10, reg9 _ (by cases roleA <;> decide), reg9 _ (by cases roleA <;> decide), reg8, reg8, hv30_7, hs7_v]; exact pack_subMul_neg u v 4
            · rw [reg11, reg10 _ (by cases roleA <;> decide), reg9 _ (by cases roleA <;> decide), reg8,
                show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl, hs7_u]
            · rw [reg11, reg10 _ (by cases roleA <;> decide), reg9 _ (by cases roleA <;> decide), reg8,
                show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl, hs7_nv, vecNeg_norm]
            · rw [reg11, reg10 _ (by cases roleA <;> decide), reg9 _ (by cases roleA <;> decide), reg8,
                show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl, hs7_nu]
            · rw [reg11, reg10 _ (by cases roleA <;> decide), show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl,
                hdout_9, reg8, reg8, hs7_x28, hs7_dout, ofInt_sub, vecNeg_dot_left, hcomm, show 2 * -(u.dot v') = -(2 * u.dot v') by ring, hd2'_eq]; congr 1; ring
          have hnn : 0 ≤ 2 * (vecNeg v').dot u := by rw [vecNeg_dot_left, hcomm]; omega
          exact SubStepResult.cont 4 (-1) 13 (vecNeg v') s11 r_to11 hinv (Or.inr ⟨rfl, rfl⟩) hv'_lt hd2'_abs hnn
            (by rw [abs_of_neg (by dsimp only [v'] at hd2'_eq; omega)]; ring) (by omega) ⟨by omega, by omega⟩ hbucket
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))

/-- Execute `ge6` (`6*nu ≤ d2`) starting directly at `pcOf c.idxGe6`. Shared by `step_main` (+5) and `step_R0` (+9)! -/
theorem step_ge6 (regs : MemoryRegions) {roleA : Bool} {u v : Vec2} {outBase : Nat} {s : State}
    (hpc : s.pc = pcOf (stateCfg roleA).idxGe6)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA).nvReg = BitVec.ofInt 64 v.norm)
    (hdin : s.getReg (stateCfg roleA).dinReg = BitVec.ofInt 64 (2 * u.dot v))
    (hdout : s.getReg (stateCfg roleA).doutReg = BitVec.ofInt 64 (2 * u.dot v - 4 * u.norm))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (2 * u.dot v - 5 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hle : u.norm ≤ v.norm) (hnv_lt : v.norm < 2^35)
    (hge6 : 6 * u.norm ≤ 2 * u.dot v) :
    SubStepResult regs roleA u v outBase s := by
  set c := stateCfg roleA
  set m := c.idxMain
  set d2 := 2 * u.dot v
  have hm_lt : m < 200 := by cases roleA <;> decide
  have hexu_lt : c.idxExitU < 300 := by cases roleA <;> decide
  have hnxt_lt : c.idxNext < 300 := by cases roleA <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> decide
  have hd2_le2nv : d2 ≤ 2 * v.norm := by
    have hcs := vec_cauchy_schwarz u v
    have hsq : d2^2 ≤ (2 * v.norm)^2 := by dsimp only [d2]; nlinarith
    nlinarith
  have h63 : (12 : Int) * 2^35 < 2^63 := by norm_num
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hpc0 : s.pc = pcOf (m + 21) := by rw [hpc]; cases roleA <;> rfl
  obtain ⟨s1, r1, pc1, hx30_1, reg1⟩ := run_sub regs (ge6_mem roleA (m + 21) (.SUB .x30 .x29 c.nuReg) (by simp [ge6Part, m, c])) hpc0 (by omega) (by decide)
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (ge6_mem roleA (m + 22) (.BGE .x30 c.nuReg (off13 (m + 22) c.idxGe7)) (by simp [ge6Part, m, c])) pc1 (by omega) (by cases roleA <;> decide)
  have hv30_1 : s1.getReg .x30 = BitVec.ofInt 64 (d2 - 6 * u.norm) := by
    rw [hx30_1, hx29, hnu, ofInt_sub]; congr 1; ring
  have hs1_nu : s1.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg1 _ (by cases roleA <;> decide), hnu]
  have r02 : GuardedRunsLE regs image s s2 2 2 := (r1.thenDo r2).weaken (by omega) (by omega)
  have hslt_7 : (s1.getReg .x30).slt (s1.getReg c.nuReg) = true ↔ d2 < 7 * u.norm := by
    rw [hv30_1, hs1_nu, ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)]; omega
  by_cases hge7 : 7 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg .x30).slt (s1.getReg c.nuReg) = true := by rw [hslt_7]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact run_ge7 regs r02 pc2
      (by rw [reg2, reg1 _ (by decide), ha1])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hu])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hv])
      (by rw [reg2, hs1_nu])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hnv])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hdin])
      (by rw [reg2, reg1 _ (by cases roleA <;> decide), hdout])
      (by rw [reg2, reg1 _ (by decide), hx28])
      (by rw [reg2, reg1 _ (by decide), hx29])
      (by rw [reg2, hv30_1])
      hnu1 hle hnv_lt hge7
  · have hlt7 : d2 < 7 * u.norm := by omega
    have hbr : (s1.getReg .x30).slt (s1.getReg c.nuReg) = true := hslt_7.mpr hlt7
    simp only [hbr, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_add regs (ge6_mem roleA (m + 23) (.ADD .x28 c.doutReg .x29) (by simp [ge6Part, m, c])) pc2 (by omega) (by decide)
    obtain ⟨s4, r4, pc4, hx28_4, reg4⟩ := run_add regs (ge6_mem roleA (m + 24) (.ADD .x28 .x28 c.dinReg) (by simp [ge6Part, m, c])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (ge6_mem roleA (m + 25) (.SUB c.nvReg c.nvReg .x28) (by simp [ge6Part, m, c])) pc4 (by omega) hnvnz
    obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_slli regs (ge6_mem roleA (m + 26) (.SLLI .x29 c.uReg 1) (by simp [ge6Part, m, c])) pc5 (by omega) (by decide)
    obtain ⟨s7, r7, pc7, hx29_7, reg7⟩ := run_add regs (ge6_mem roleA (m + 27) (.ADD .x29 .x29 c.uReg) (by simp [ge6Part, m, c])) pc6 (by omega) (by decide)
    obtain ⟨s8, r8, pc8, hv_8, reg8⟩ := run_sub regs (ge6_mem roleA (m + 28) (.SUB c.vReg c.vReg .x29) (by simp [ge6Part, m, c])) pc7 (by omega) hvnz
    obtain ⟨s9, r9, pc9, hdout_9, reg9⟩ := run_addi regs (ge6_mem roleA (m + 29) (.ADDI c.doutReg .x30 0#12) (by simp [ge6Part, m, c])) pc8 (by omega) hdnz
    obtain ⟨s10, r10, pc10, reg10⟩ := run_bltu regs (ge6_mem roleA (m + 30) (.BLTU c.nvReg c.nuReg (off13 (m + 30) c.idxNext)) (by simp [ge6Part, m, c])) pc9 (by omega) hnxt_lt
    have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 (2 * d2 - 9 * u.norm) := by
      rw [hx28_3, reg2, reg1 _ (by cases roleA <;> decide), hdout, reg2, reg1 _ (by decide), hx29, ofInt_add]; congr 1; ring
    have hv28_4 : s4.getReg .x28 = BitVec.ofInt 64 (3 * (d2 - 3 * u.norm)) := by
      rw [hx28_4, hv28_3, reg3 _ (by cases roleA <;> decide), reg2, reg1 _ (by cases roleA <;> decide), hdin, ofInt_add]; congr 1; ring
    set v' := v.subMul 3 u
    have hnv'_eq : v'.norm = v.norm - 3 * (d2 - 3 * u.norm) := by dsimp only [v', d2]; exact Vec2.norm_subMul u v 3
    have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_5, reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), reg2, reg1 _ (by cases roleA <;> decide), hnv, hv28_4, ofInt_sub, hnv'_eq]
    have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), reg2, reg1 _ (by cases roleA <;> decide), hu]
    have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (2 * pack u) := by
      rw [hx29_6, hs5_u, ofInt_slli]; congr 1; norm_num; ring
    have hv29_7 : s7.getReg .x29 = BitVec.ofInt 64 (3 * pack u) := by
      rw [hx29_7, hv29_6, reg6 _ (by cases roleA <;> decide), hs5_u, ofInt_add]; congr 1; ring
    have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide),
          reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), reg2, reg1 _ (by cases roleA <;> decide), hv]
    have hvv_8 : s8.getReg c.vReg = BitVec.ofInt 64 (pack v') := by rw [hv_8, hs7_v, hv29_7]; exact pack_subMul u v 3
    have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg9 _ (by cases roleA <;> decide), reg8 _ (by cases roleA <;> decide), reg7 _ (by decide), reg6 _ (by decide),
          reg5 _ (by cases roleA <;> decide), reg4 _ (by decide), reg3 _ (by decide), reg2, reg1 _ (by decide), ha1]
    have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg9 _ (by cases roleA <;> decide), reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), hs5_u]
    have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v') := by rw [reg9 _ (by cases roleA <;> decide), hvv_8]
    have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg9 _ (by cases roleA <;> decide), reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide),
          reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), reg2, hs1_nu]
    have hs9_nv : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [reg9 _ (by cases roleA <;> decide), reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), hvnv_5]
    have hd2'_eq : 2 * u.dot v' = d2 - 6 * u.norm := by dsimp only [v', d2]; rw [d2_subMul]; ring
    have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
    have hs9_dout : s9.getReg c.doutReg = BitVec.ofInt 64 (2 * v'.dot u) := by
      rw [hdout_9, reg8 _ (by cases roleA <;> decide), reg7 _ (by decide), reg6 _ (by decide),
          reg5 _ (by cases roleA <;> decide), reg4 _ (by decide), reg3 _ (by decide), reg2, hv30_1,
          show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero, hcomm, hd2'_eq]
    have r_to10 : GuardedRunsLE regs image s s10 10 10 :=
      ((((((((r02.thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).weaken (by omega) (by omega)
    have hnv'_hi : v'.norm < 2^64 := by omega
    have hult_iff : (s9.getReg c.nvReg).ult (s9.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hs9_nv, hs9_nu]; exact ofInt_ult_iff v'.norm_nonneg hnv'_hi (by omega) (by omega)
    have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by rw [hd2'_eq, abs_le]; constructor <;> omega
    by_cases hv'_lt : v'.norm < u.norm
    · have hbr2 : (s9.getReg c.nvReg).ult (s9.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
      simp only [hbr2, ↓reduceIte] at pc10
      have hinv : LoopInv (!roleA) v' u outBase s10 := by
        refine ⟨by rw [pc10]; cases roleA <;> rfl, by rw [reg10]; exact hs9_a1, ?_, ?_, ?_, ?_, ?_⟩
        · rw [reg10, show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl]; exact hs9_v
        · rw [reg10, show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl]; exact hs9_u
        · rw [reg10, show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl]; exact hs9_nv
        · rw [reg10, show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl]; exact hs9_nu
        · rw [reg10, show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl]; exact hs9_dout
      exact SubStepResult.cont 3 1 10 v' s10 r_to10 hinv (Or.inl ⟨rfl, rfl⟩) hv'_lt hd2'_abs (by rw [hcomm]; omega)
        (by rw [one_mul, abs_of_nonneg (by dsimp only [v'] at hd2'_eq; omega)]) (by omega) ⟨by omega, by omega⟩
        ⟨fun _ => by rw [abs_of_nonneg (by omega)]; dsimp only [d2] at hge6 hlt7; omega, by omega⟩
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · have hdone : u.norm ≤ v'.norm := by omega
      have hnot : ¬ (s9.getReg c.nvReg).ult (s9.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, ↓reduceIte] at pc10
      obtain ⟨s11, r11, pc11, reg11⟩ := run_jal0 regs (ge6_mem roleA (m + 31) (.JAL .x0 (off21 (m + 31) c.idxExitU)) (by simp [ge6Part, m, c])) pc10 (by omega) hexu_lt
      have r_to11 : GuardedRunsLE regs image s s11 11 11 := (r_to10.thenDo r11).weaken (by omega) (by omega)
      have habs_d2 : |2 * u.dot v| = d2 := abs_of_nonneg (by omega)
      exact SubStepResult.exitU 11 s11 r_to11
        ⟨by rw [pc11]; cases roleA <;> rfl, by rw [reg11, reg10]; exact hs9_a1, by rw [reg11, reg10]; cases roleA <;> exact hs9_u⟩
        ⟨v', Vec2.det_subMul u v 3, hdone, hd2'_abs⟩
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; omega, by rw [habs_d2]; omega⟩)))) (by omega)

/-- Execute `q3a` (`5*nu ≤ d2 < 6*nu`) starting directly at `pcOf c.idxQ3a`. Shared by `step_main` (+5) and `step_R0` (+8)! -/
theorem step_q3a (regs : MemoryRegions) {roleA : Bool} {u v : Vec2} {outBase : Nat} {s : State}
    (hpc : s.pc = pcOf (stateCfg roleA).idxQ3a)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA).nvReg = BitVec.ofInt 64 v.norm)
    (hdin : s.getReg (stateCfg roleA).dinReg = BitVec.ofInt 64 (2 * u.dot v))
    (hdout : s.getReg (stateCfg roleA).doutReg = BitVec.ofInt 64 (2 * u.dot v - 4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (2 * u.dot v - 5 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hle : u.norm ≤ v.norm) (hnv_lt : v.norm < 2^35)
    (hge5 : 5 * u.norm ≤ 2 * u.dot v) (hlt6 : 2 * u.dot v < 6 * u.norm) :
    SubStepResult regs roleA u v outBase s := by
  set c := stateCfg roleA
  set m := c.idxMain
  set d2 := 2 * u.dot v
  have hm_lt : m < 200 := by cases roleA <;> decide
  have hexu_lt : c.idxExitU < 300 := by cases roleA <;> decide
  have hnxt_lt : c.idxNext < 300 := by cases roleA <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> decide
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hpc0 : s.pc = pcOf (m + 12) := by rw [hpc]; cases roleA <;> rfl
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_add regs (hot_mem roleA (m + 12) (.ADD .x28 c.doutReg .x29) (by simp [hotPart, m, c])) hpc0 (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (hot_mem roleA (m + 13) (.SUB c.doutReg c.nuReg .x29) (by simp [hotPart, m, c])) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_add regs (hot_mem roleA (m + 14) (.ADD .x28 .x28 c.dinReg) (by simp [hotPart, m, c])) pc2 (by omega) (by decide)
  obtain ⟨s4, r4, pc4, hnv_4, reg4⟩ := run_sub regs (hot_mem roleA (m + 15) (.SUB c.nvReg c.nvReg .x28) (by simp [hotPart, m, c])) pc3 (by omega) hnvnz
  obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_slli regs (hot_mem roleA (m + 16) (.SLLI .x29 c.uReg 1) (by simp [hotPart, m, c])) pc4 (by omega) (by decide)
  obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (hot_mem roleA (m + 17) (.ADD .x29 .x29 c.uReg) (by simp [hotPart, m, c])) pc5 (by omega) (by decide)
  obtain ⟨s7, r7, pc7, hv_7, reg7⟩ := run_sub regs (hot_mem roleA (m + 18) (.SUB c.vReg .x29 c.vReg) (by simp [hotPart, m, c])) pc6 (by omega) hvnz
  obtain ⟨s8, r8, pc8, reg8⟩ := run_bltu regs (hot_mem roleA (m + 19) (.BLTU c.nvReg c.nuReg (off13 (m + 19) c.idxNext)) (by simp [hotPart, m, c])) pc7 (by omega) hnxt_lt
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (2 * d2 - 9 * u.norm) := by
    rw [hx28_1, hdout, hx29, ofInt_add]; congr 1; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 (6 * u.norm - d2) := by
    rw [hdout_2, reg1 _ (by cases roleA <;> decide), hnu, reg1 _ (by decide), hx29, ofInt_sub]; congr 1; ring
  have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 (3 * (d2 - 3 * u.norm)) := by
    rw [hx28_3, reg2 _ (by cases roleA <;> decide), hv28_1, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hdin, ofInt_add]; congr 1; ring
  set v' := v.subMul 3 u
  have hnv'_eq : v'.norm = v.norm - 3 * (d2 - 3 * u.norm) := by dsimp only [v', d2]; exact Vec2.norm_subMul u v 3
  have hvnv_4 : s4.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_4, reg3 _ (by cases roleA <;> decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hnv, hv28_3, ofInt_sub, hnv'_eq]
  have hs4_u : s4.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hu]
  have hv29_5 : s5.getReg .x29 = BitVec.ofInt 64 (2 * pack u) := by
    rw [hx29_5, hs4_u, ofInt_slli]; congr 1; norm_num; ring
  have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (3 * pack u) := by
    rw [hx29_6, hv29_5, reg5 _ (by cases roleA <;> decide), hs4_u, ofInt_add]; congr 1; ring
  have hs6_v : s6.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
    rw [reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide),
        reg3 _ (by cases roleA <;> decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hv]
  have hvv_7 : s7.getReg c.vReg = BitVec.ofInt 64 (pack (vecNeg v')) := by
    rw [hv_7, hv29_6, hs6_v]; exact pack_subMul_neg u v 3
  have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by decide), reg5 _ (by decide), reg4 _ (by cases roleA <;> decide),
        reg3 _ (by decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by decide), ha1]
  have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide), hs4_u]
  have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide),
        reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hnu]
  have hs7_nv : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide), hvnv_4]
  have hd2'_eq : 2 * u.dot v' = d2 - 6 * u.norm := by dsimp only [v', d2]; rw [d2_subMul]; ring
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (2 * (vecNeg v').dot u) := by
    rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5 _ (by cases roleA <;> decide),
        reg4 _ (by cases roleA <;> decide), reg3 _ (by cases roleA <;> decide), hvdout_2, vecNeg_dot_left, hcomm,
        show 2 * -(u.dot v') = -(2 * u.dot v') by ring, hd2'_eq]; congr 1; ring
  have r_to8 : GuardedRunsLE regs image s s8 8 8 :=
    (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).weaken (by omega) (by omega)
  have hnv'_hi : v'.norm < 2^64 := by omega
  have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hs7_nv, hs7_nu]; exact ofInt_ult_iff v'.norm_nonneg hnv'_hi (by omega) (by omega)
  have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by rw [hd2'_eq, abs_le]; constructor <;> omega
  by_cases hv'_lt : v'.norm < u.norm
  · have hbr : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
    simp only [hbr, ↓reduceIte] at pc8
    have hinv : LoopInv (!roleA) (vecNeg v') u outBase s8 := by
      refine ⟨by rw [pc8]; cases roleA <;> rfl, by rw [reg8]; exact hs7_a1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg8, show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl]; exact hvv_7
      · rw [reg8, show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl]; exact hs7_u
      · rw [reg8, show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl, vecNeg_norm]; exact hs7_nv
      · rw [reg8, show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl]; exact hs7_nu
      · rw [reg8, show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl]; exact hs7_dout
    have hnn : 0 ≤ 2 * (vecNeg v').dot u := by rw [vecNeg_dot_left, hcomm]; omega
    exact SubStepResult.cont 3 (-1) 8 (vecNeg v') s8 r_to8 hinv (Or.inr ⟨rfl, rfl⟩) hv'_lt hd2'_abs hnn
      (by rw [abs_of_neg (by dsimp only [v'] at hd2'_eq; omega)]; ring) (by omega) ⟨fun _ => hlt6, fun _ => ⟨rfl, rfl⟩⟩
      ⟨fun _ => by rw [abs_of_nonneg (by omega)]; dsimp only [d2] at hge5 hlt6; omega, by omega⟩
      (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · have hdone : u.norm ≤ v'.norm := by omega
    have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, ↓reduceIte] at pc8
    obtain ⟨s9, r9, pc9, reg9⟩ := run_jal0 regs (hot_mem roleA (m + 20) (.JAL .x0 (off21 (m + 20) c.idxExitU)) (by simp [hotPart, m, c])) pc8 (by omega) hexu_lt
    have r_to9 : GuardedRunsLE regs image s s9 9 9 := (r_to8.thenDo r9).weaken (by omega) (by omega)
    have hnu2 : 2 ≤ u.norm := by
      by_contra h1
      have hu1 : u.norm = 1 := by omega
      have : 2 ∣ d2 := ⟨u.dot v, rfl⟩
      omega
    have habs_d2 : |2 * u.dot v| = d2 := abs_of_nonneg (by omega)
    exact SubStepResult.exitU 9 s9 r_to9
      ⟨by rw [pc9]; cases roleA <;> rfl, by rw [reg9, reg8]; exact hs7_a1, by rw [reg9, reg8]; cases roleA <;> exact hs7_u⟩
      ⟨v', Vec2.det_subMul u v 3, hdone, hd2'_abs⟩
      (Or.inr (Or.inr (Or.inl ⟨rfl, hnu2, by rw [habs_d2]; omega, by rw [habs_d2]; omega⟩))) (by omega)

/-- Execute one complete main-loop step starting at `LoopInv roleA u v outBase s`. -/
theorem step_main (regs : MemoryRegions) {roleA : Bool} {u v : Vec2} {outBase : Nat} {s : State}
    (hinv : LoopInv roleA u v outBase s)
    (hdet_nz : u.det v ≠ 0)
    (hnu1 : 1 ≤ u.norm) (hlt : u.norm < v.norm) (hnv_lt : v.norm < 2^35)
    (hd2_nn : 0 ≤ 2 * u.dot v) (hd2_nv : |2 * u.dot v| ≤ v.norm) :
    StepResult regs roleA u v outBase s := by
  set c := stateCfg roleA
  set m := c.idxMain
  set d2 := 2 * u.dot v
  have hm_lt : m < 200 := by cases roleA <;> decide
  have hexu_lt : c.idxExitU < 300 := by cases roleA <;> decide
  have hexv_lt : c.idxExitV < 300 := by cases roleA <;> decide
  have hnxt_lt : c.idxNext < 300 := by cases roleA <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> decide
  have hd2_le_nv : d2 ≤ v.norm := by rw [abs_of_nonneg hd2_nn] at hd2_nv; exact hd2_nv
  have h63 : (12 : Int) * 2^35 < 2^63 := by norm_num
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_slli regs (hot_mem roleA (m + 0) (.SLLI .x28 c.nuReg 2) (by simp [hotPart, m, c])) hinv.pc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (hot_mem roleA (m + 1) (.SUB c.doutReg c.dinReg .x28) (by simp [hotPart, m, c])) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, reg3⟩ := run_bge regs (hot_mem roleA (m + 2) (.BGE c.doutReg c.nuReg (off13 (m + 2) c.idxGe5)) (by simp [hotPart, m, c])) pc2 (by omega) (by cases roleA <;> decide)
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by
    rw [hx28_1, hinv.nu, ofInt_slli]; congr 1; norm_num; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by
    rw [hdout_2, reg1 _ (by cases roleA <;> decide), hinv.d2, hv28_1, ofInt_sub]
  have hs2_nu : s2.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hinv.nu]
  have r03 : GuardedRunsLE regs image s s3 3 3 := ((r1.thenDo r2).thenDo r3).weaken (by omega) (by omega)
  have hslt_5 : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true ↔ d2 < 5 * u.norm := by
    rw [hvdout_2, hs2_nu, ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)]; omega
  by_cases hge5 : 5 * u.norm ≤ d2
  · have hnot : ¬ (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := by rw [hslt_5]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc3
    have pc3' : s3.pc = pcOf (m + 10) := by rw [pc3]; cases roleA <;> rfl
    obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_sub regs (hot_mem roleA (m + 10) (.SUB .x29 c.doutReg c.nuReg) (by simp [hotPart, m, c])) pc3' (by omega) (by decide)
    obtain ⟨s5, r5, pc5, reg5⟩ := run_bge regs (hot_mem roleA (m + 11) (.BGE .x29 c.nuReg (off13 (m + 11) c.idxGe6)) (by simp [hotPart, m, c])) pc4 (by omega) (by cases roleA <;> decide)
    have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (d2 - 5 * u.norm) := by
      rw [hx29_4, reg3, hvdout_2, reg3, hs2_nu, ofInt_sub]; congr 1; ring
    have hs4_nu : s4.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg4 _ (by cases roleA <;> decide), reg3, hs2_nu]
    have r05 : GuardedRunsLE regs image s s5 5 5 := ((r03.thenDo r4).thenDo r5).weaken (by omega) (by omega)
    have hslt_6 : (s4.getReg .x29).slt (s4.getReg c.nuReg) = true ↔ d2 < 6 * u.norm := by
      rw [hv29_4, hs4_nu, ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg5, reg4 _ (by decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by decide), hinv.a1]
    have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg5, reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hinv.up]
    have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg5, reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hinv.vp]
    have hs5_nv : s5.getReg c.nvReg = BitVec.ofInt 64 v.norm := by
      rw [reg5, reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hinv.nv]
    have hs5_din : s5.getReg c.dinReg = BitVec.ofInt 64 d2 := by
      rw [reg5, reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hinv.d2]
    have hs5_dout : s5.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by
      rw [reg5, reg4 _ (by cases roleA <;> decide), reg3, hvdout_2]
    have hs5_x28 : s5.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by
      rw [reg5, reg4 _ (by decide), reg3, reg2 _ (by cases roleA <;> decide), hv28_1]
    have lift_sub (res : SubStepResult regs roleA u v outBase s5) : StepResult regs roleA u v outBase s := by
      cases res with
      | exitU csub s' hrun hex hred hbud _ =>
        exact StepResult.exitU (5 + csub) s' (r05.thenDo hrun) hex hred hbud
      | cont q ssame csub vnext s' hrun hinv' hvnext hv'_lt hd2'_le hd2'_nn hd2'_sign hq3 _ hbk hmc =>
        exact StepResult.cont q ssame (5 + csub) vnext s' (r05.thenDo hrun) hinv' hvnext hv'_lt hd2'_le hd2'_nn hd2'_sign
          (by omega) ⟨by omega, hbk.1, hbk.2⟩ hmc
    by_cases hge6 : 6 * u.norm ≤ d2
    · have hnot2 : ¬ (s4.getReg .x29).slt (s4.getReg c.nuReg) = true := by rw [hslt_6]; omega
      simp only [hnot2, not_false_eq_true, ↓reduceIte] at pc5
      exact lift_sub (step_ge6 regs pc5 hs5_a1 hs5_u hs5_v (by rw [reg5, hs4_nu]) hs5_nv hs5_din hs5_dout hs5_x28 (by rw [reg5, hv29_4]) hnu1 (le_of_lt hlt) hnv_lt hge6)
    · have hlt6 : d2 < 6 * u.norm := by omega
      have hbr2 : (s4.getReg .x29).slt (s4.getReg c.nuReg) = true := hslt_6.mpr hlt6
      simp only [hbr2, not_true_eq_false, ↓reduceIte] at pc5
      have pc5' : s5.pc = pcOf c.idxQ3a := by rw [pc5]; cases roleA <;> rfl
      exact lift_sub (step_q3a regs pc5' hs5_a1 hs5_u hs5_v (by rw [reg5, hs4_nu]) hs5_nv hs5_din hs5_dout (by rw [reg5, hv29_4]) hnu1 (le_of_lt hlt) hnv_lt hge5 hlt6)
  · -- q = 2 FIRST (m + 3 .. m + 9): 9 cyc same, 6 cyc exitU, 10 cyc exitV
    have hlt5 : d2 < 5 * u.norm := by omega
    have hbr : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := hslt_5.mpr hlt5
    simp only [hbr, not_true_eq_false, ↓reduceIte] at pc3
    obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_add regs (hot_mem roleA (m + 3) (.ADD .x29 c.dinReg c.doutReg) (by simp [hotPart, m, c])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (hot_mem roleA (m + 4) (.SUB c.nvReg c.nvReg .x29) (by simp [hotPart, m, c])) pc4 (by omega) hnvnz
    obtain ⟨s6, r6, pc6, reg6⟩ := run_bgeu regs (hot_mem roleA (m + 5) (.BGEU c.nvReg c.nuReg (off13 (m + 5) c.idxExitU)) (by simp [hotPart, m, c])) pc5 (by omega) hexu_lt
    have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (2 * (d2 - 2 * u.norm)) := by
      rw [hx29_4, reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hinv.d2, reg3, hvdout_2, ofInt_add]; congr 1; ring
    set v' := v.subMul 2 u
    have hnv'_eq : v'.norm = v.norm - 2 * (d2 - 2 * u.norm) := by dsimp only [v', d2]; exact Vec2.norm_subMul u v 2
    have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_5, reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hinv.nv, hv29_4, ofInt_sub, hnv'_eq]
    have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3, hs2_nu]
    have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by decide), hinv.a1]
    have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hinv.up]
    have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hinv.vp]
    have hs5_dout : s5.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by
      rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3, hvdout_2]
    have r06 : GuardedRunsLE regs image s s6 6 6 := (((r03.thenDo r4).thenDo r5).thenDo r6).weaken (by omega) (by omega)
    have hnv'_hi : v'.norm < 2^64 := by
      have : v'.norm ≤ v.norm + 4 * u.norm := by omega
      omega
    have hult_iff : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_5, hs5_nu]; exact ofInt_ult_iff v'.norm_nonneg hnv'_hi (by omega) (by omega)
    by_cases hdone : u.norm ≤ v'.norm
    · have hnot : ¬ (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc6
      exact StepResult.exitU 6 s6 r06
        ⟨by rw [pc6]; cases roleA <;> rfl, by rw [reg6]; exact hs5_a1, by rw [reg6]; cases roleA <;> exact hs5_u⟩
        (q2_exitU_reduced u v hnu1 hlt hd2_nv hd2_nn hlt5 hdone)
        (Or.inl ⟨rfl, by rw [abs_of_nonneg hd2_nn]; exact hlt5⟩)
    · have hv'_lt : v'.norm < u.norm := by omega
      have hult : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc6
      obtain ⟨s7, r7, pc7, hx29_7, reg7⟩ := run_slli regs (hot_mem roleA (m + 6) (.SLLI .x29 c.uReg 1) (by simp [hotPart, m, c])) pc6 (by omega) (by decide)
      obtain ⟨s8, r8, pc8, hv_8, reg8⟩ := run_sub regs (hot_mem roleA (m + 7) (.SUB c.vReg c.vReg .x29) (by simp [hotPart, m, c])) pc7 (by omega) hvnz
      obtain ⟨s9, r9, pc9, reg9⟩ := run_blt regs (hot_mem roleA (m + 8) (.BLT .x0 c.doutReg (off13 (m + 8) c.idxNext)) (by simp [hotPart, m, c])) pc8 (by omega) hnxt_lt
      have hv29_7 : s7.getReg .x29 = BitVec.ofInt 64 (2 * pack u) := by
        rw [hx29_7, reg6, hs5_u, ofInt_slli]; congr 1; norm_num; ring
      have hvv_8 : s8.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
        rw [hv_8, reg7 _ (by cases roleA <;> decide), reg6, hs5_v, hv29_7]; exact pack_subMul u v 2
      have hs8_a1 : s8.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg8 _ (by cases roleA <;> decide), reg7 _ (by decide), reg6, hs5_a1]
      have hs8_u : s8.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide), reg6, hs5_u]
      have hs8_nu : s8.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide), reg6, hs5_nu]
      have hs8_nv : s8.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by rw [reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide), reg6, hvnv_5]
      have hd2'_eq : 2 * u.dot v' = d2 - 4 * u.norm := by dsimp only [v', d2]; rw [d2_subMul]; ring
      have hs8_dout : s8.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v') := by
        rw [reg8 _ (by cases roleA <;> decide), reg7 _ (by cases roleA <;> decide), reg6, hs5_dout, hd2'_eq]
      have r09 : GuardedRunsLE regs image s s9 9 9 := (((r06.thenDo r7).thenDo r8).thenDo r9).weaken (by omega) (by omega)
      have hslt_0 : (s8.getReg .x0).slt (s8.getReg c.doutReg) = true ↔ 0 < 2 * u.dot v' := by
        rw [show s8.getReg .x0 = BitVec.ofInt 64 0 from rfl, hs8_dout, ofInt_slt_iff (by norm_num) (by norm_num) (by omega) (by omega)]
      have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
      by_cases hpos : 0 < 2 * u.dot v'
      · have hbr2 : (s8.getReg .x0).slt (s8.getReg c.doutReg) = true := hslt_0.mpr hpos
        simp only [hbr2, ↓reduceIte] at pc9
        have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by rw [abs_of_pos hpos]; omega
        have hinv' : LoopInv (!roleA) v' u outBase s9 := by
          refine ⟨by rw [pc9]; cases roleA <;> rfl, by rw [reg9]; exact hs8_a1, ?_, ?_, ?_, ?_, ?_⟩
          · rw [reg9, show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl]; exact hvv_8
          · rw [reg9, show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl]; exact hs8_u
          · rw [reg9, show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl]; exact hs8_nv
          · rw [reg9, show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl]; exact hs8_nu
          · rw [reg9, show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl, hcomm]; exact hs8_dout
        exact StepResult.cont 2 1 9 v' s9 r09 hinv' (Or.inl ⟨rfl, rfl⟩) hv'_lt hd2'_abs (by rw [hcomm]; omega)
          (by rw [one_mul, abs_of_pos hpos]) (fun _ => by rw [abs_of_pos hpos]; omega)
          ⟨fun _ => by rw [abs_of_nonneg hd2_nn]; exact hlt5, by omega, by omega⟩
          (Or.inl ⟨rfl, rfl, rfl⟩)
      · have hle0 : 2 * u.dot v' ≤ 0 := by omega
        have hnot2 : ¬ (s8.getReg .x0).slt (s8.getReg c.doutReg) = true := by rw [hslt_0]; omega
        simp only [hnot2, ↓reduceIte] at pc9
        obtain ⟨s10, r10, pc10, reg10⟩ := run_jal0 regs (hot_mem roleA (m + 9) (.JAL .x0 (off21 (m + 9) c.idxExitV)) (by simp [hotPart, m, c])) pc9 (by omega) hexv_lt
        have r010 : GuardedRunsLE regs image s s10 10 10 := (r09.thenDo r10).weaken (by omega) (by omega)
        have hv'_pos : 1 ≤ v'.norm := by
          have hdv' : u.det v' ≠ 0 := by rw [Vec2.det_subMul]; exact hdet_nz
          unfold Vec2.norm
          by_contra hlt0
          have hx : v'.x = 0 := by nlinarith [sq_nonneg v'.x, sq_nonneg v'.y]
          have hy : v'.y = 0 := by nlinarith [sq_nonneg v'.x, sq_nonneg v'.y]
          apply hdv'; unfold Vec2.det; rw [hx, hy]; ring
        obtain ⟨h3, hnu2, hred_v'⟩ := q2_sign_exit u v hnu1 hlt hd2_nv hd2_nn hv'_pos hv'_lt hle0
        exact StepResult.exitV 10 v' s10 r010
          ⟨by rw [pc10]; cases roleA <;> rfl, by rw [reg10, reg9]; exact hs8_a1, by rw [reg10, reg9]; cases roleA <;> exact hvv_8⟩
          rfl hv'_lt (by rw [hcomm]; exact hred_v')
          (Or.inr (Or.inl ⟨rfl, hnu2, by rw [abs_of_nonneg hd2_nn]; exact h3⟩))

end HermiteSVP.Mid2S
