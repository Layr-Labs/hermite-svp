import Submission.GenFPEnumSteps

/-!
# Verified `en_fresh` Blocks (`run_en_fresh_sj` 1425..1514 & `run_en_fresh_iv` 1515..1646)

100% parameter-invariant across all Layer 2 tracks (`dim-32..dim-1024`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- =====================================================================
-- 1. `en_sj_lp` (1436..1514) & `run_en_fresh_sj` (1425..1514)
-- =====================================================================

private theorem run_en_sj_accum_neg {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat}
    {xt mu acc : Int} {s31 : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 59)
    (hxt_lo : -(2 ^ 62 : Int) ≤ xt) (hneg : xt < 0)
    (hprod_t : |xt| * |mu| < 2 ^ (64 * FP_L_W - 1))
    (hacc_t1 : |acc + xt * mu| < 2 ^ (64 * FP_L_W - 1))
    (hpc31 : s31.pc = BitVec.ofNat 64 (4096 + 4 * 1468))
    (hregs31 : FPRegs elay.toFPLayout s31)
    (hptrs31 : EnumPtrs elay a b s31)
    (hcur31 : rdW s31 (elay.eb + 24) = BitVec.ofNat 64 r)
    (hx30_31v : s31.getReg .x30 = BitVec.ofInt 64 xt)
    (htse_31 : getS s31 (elay.slot 14) FP_L_W = mu)
    (hsj_31 : getS s31 (elay.sjAddr r) FP_L_W = acc) :
    ∃ s48 : State, GuardedRunsLe regions s31 s48
        (45 + (4 + 15 * FP_L_W) + (4 + 15 * FP_L_W)) (45 + (4 + 15 * FP_L_W) + (4 + 15 * FP_L_W)) ∧
      s48.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_sj_next) ∧
      FPRegs elay.toFPLayout s48 ∧
      MemExcept s31 s48 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) ∧
      getS s48 (elay.sjAddr r) FP_L_W = acc + xt * mu := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by
    simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hdisj_tse_sj : elay.slot 14 + 8 * FP_L_W ≤ elay.sjAddr r := by
    simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
      EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase,
      FPLayout.slot] at hge_eb ⊢; omega
  obtain ⟨s32, r32, hpc32, hm32, hr32⟩ := step_br_ex (regions := regions) (s := s31)
    (idx := 1468) (target := lbl_en_sj_neg) (by omega) hpc31 dec_1468
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx30_31v, getReg_x0, bv64_ofInt_slt_zero_iff (by omega) (by omega),
          decide_eq_true hneg]; simp only [ite_true, hpc31]
        exact congrArg s31.setPC (pc_branch_fwd (idx := 1468) (off := 88) (target := 1490) (by decide) (by omega)))
  obtain ⟨s33, r33, hpc33, hm33, hx12_33, hr33⟩ := step_alu_ex (regions := regions) (s := s32)
    (idx := 1490) (rd := .x12) (val := BitVec.ofNat 64 (-xt).toNat) (by omega) hpc32 dec_1490
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, (hr32 .x30).trans hx30_31v, bv64_neg_ofInt (by omega) hneg]) (by decide)
  obtain ⟨s34, r34, hpc34, hm34, hx10_34, hr34⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1491) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc33 ((hr33 .x18 (by decide)).trans ((hr32 .x18).trans hregs31.hx18))
    ((hr33 .x22 (by decide)).trans ((hr32 .x22).trans hregs31.hx22)) dec_1491 dec_1492 dec_1493
  obtain ⟨s35, r35, hpc35, hm35, hx11_35, hr35⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1494) (slot := 14)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc34 ((hr34 .x18 (by decide)).trans ((hr33 .x18 (by decide)).trans ((hr32 .x18).trans hregs31.hx18)))
    ((hr34 .x22 (by decide)).trans ((hr33 .x22 (by decide)).trans ((hr32 .x22).trans hregs31.hx22))) dec_1494 dec_1495 dec_1496
  obtain ⟨s36, r36, hpc36, hm36, hx13_36, hr36⟩ := step_addi_nat_ex (idx := 1497) (rd := .x13) (off := 0)
    (by omega) hpc35 dec_1497
    ((hr35 .x9 (by decide)).trans ((hr34 .x9 (by decide)).trans ((hr33 .x9 (by decide)).trans ((hr32 .x9).trans hregs31.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s37, r37, hpc37, hm37, hx1_37, hr37⟩ := step_jal_ex (regions := regions) (s := s36)
    (idx := 1498) (target := lbl_bi_mul_small) (by omega) hpc36 dec_1498
    (pc_jal_bwd (off := 2094188) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hm37_31 : s37.mem = s31.mem := hm37.trans (hm36.trans (hm35.trans (hm34.trans (hm33.trans hm32))))
  obtain ⟨s38, r38, hpc38, hreg38, hmem38, hmul38⟩ := run_bi_mul_small htse_ok htse_ok.toRead (Or.inl rfl)
    (by omega) (by omega) hpc37 hx1_37
    ((hr37 .x10 (by decide)).trans ((hr36 .x10 (by decide)).trans ((hr35 .x10 (by decide)).trans hx10_34)))
    ((hr37 .x11 (by decide)).trans ((hr36 .x11 (by decide)).trans hx11_35))
    ((hr37 .x12 (by decide)).trans ((hr36 .x12 (by decide)).trans ((hr35 .x12 (by decide)).trans ((hr34 .x12 (by decide)).trans hx12_33))))
    (by rw [(hr37 .x13 (by decide)).trans hx13_36, Nat.add_zero])
  have hm_nat : (BitVec.ofNat 64 (-xt).toNat).toNat = (-xt).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmul_abs : |mu * ((-xt).toNat : Int)| < 2 ^ (64 * FP_L_W - 1) := by
    rw [abs_mul, show ((-xt).toNat : Int) = -xt by omega, abs_of_pos (by omega : 0 < -xt),
        show -xt = |xt| by rw [abs_of_neg hneg], mul_comm]
    exact hprod_t
  have htse_38 : getS s38 (elay.slot 14) FP_L_W = -(xt * mu) := by
    have h1 := getS_mul_small_eq hLW_pos hmul38
      (by rw [getS_of_mem_eq hm37_31, htse_31, hm_nat]; exact (abs_lt.mp hmul_abs).1.le)
      (by rw [getS_of_mem_eq hm37_31, htse_31, hm_nat]; exact (abs_lt.mp hmul_abs).2)
    rw [h1, getS_of_mem_eq hm37_31, htse_31, hm_nat, show ((-xt).toNat : Int) = -xt by omega]; ring
  have hmem38_31 : MemExcept s31 s38 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq hm37_31 _).trans ((MemExcept.of_memOnlyIn_range hmem38).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩)))
  have hregs38 : FPRegs elay.toFPLayout s38 :=
    FPRegs.of_leaf hreg38 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr37 reg hne.2.2.2.2).trans ((hr36 reg hne.2.2.2.1).trans ((hr35 reg hne.2.1).trans
        ((hr34 reg hne.1).trans ((hr33 reg hne.2.2.1).trans (hr32 reg)))))) hregs31)
  have hptrs38 : EnumPtrs elay a b s38 :=
    enumPtrs_of_levelMod (r := r) (by omega) hptrs31 (hmem38_31.mono fun _ h => Or.inl h)
  obtain ⟨s39, r39, hpc39, hm39, hx5_39, hr39⟩ := step_ld_ex (regions := regions) (s := s38)
    (idx := 1499) (addr := elay.sb + 240) (by omega) hpc38 dec_1499
    (by rw [hregs38.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_39v : s39.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_39.trans hptrs38.heb
  obtain ⟨s40, r40, hpc40, hm40, hx6_40, hr40⟩ := step_ld_ex (regions := regions) (s := s39)
    (idx := 1500) (addr := elay.eb + 24) (by omega) hpc39 dec_1500
    (by rw [hx5_39v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  have hcur_38 : rdW s38 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem38_31 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur31]
  obtain ⟨s41, r41, hpc41, hm41, hx7_41, hr41⟩ := step_mul_nat_ex (idx := 1501) (rd := .x7)
    (by omega) hpc40 dec_1501 (by rw [hx6_40, rdW_of_mem_eq hm39, hcur_38])
    ((hr40 .x18 (by decide)).trans ((hr39 .x18 (by decide)).trans hregs38.hx18)) (by decide)
  obtain ⟨s42, r42, hpc42, hm42, hx10_42, hr42⟩ := step_ld_ex (regions := regions) (s := s41)
    (idx := 1502) (addr := elay.eb + 120) (by omega) hpc41 dec_1502
    (by rw [(hr41 .x5 (by decide)).trans ((hr40 .x5 (by decide)).trans hx5_39v),
            show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s43, r43, hpc43, hm43, hx10_43, hr43⟩ := step_add_nat_ex (idx := 1503) (rd := .x10)
    (by omega) hpc42 dec_1503 (by rw [hx10_42, rdW_of_mem_eq (hm41.trans (hm40.trans hm39)), hptrs38.hpsj])
    ((hr42 .x7 (by decide)).trans hx7_41) (by decide)
  obtain ⟨s44, r44, hpc44, hm44, hx11_44, hr44⟩ := step_addi_nat_ex (idx := 1504) (rd := .x11) (off := 0)
    (by omega) hpc43 dec_1504 hx10_43 (by decide) (by decide) (by decide)
  have hregs44 : FPRegs elay.toFPLayout s44 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr44 reg hne.2.2.2.2).trans ((hr43 reg hne.2.2.2.1).trans ((hr42 reg hne.2.2.2.1).trans
        ((hr41 reg hne.2.2.1).trans ((hr40 reg hne.2.1).trans (hr39 reg hne.1)))))) hregs38
  obtain ⟨s45, r45, hpc45, hm45, hx12_45, hr45⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1505) (slot := 14)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc44 hregs44.hx18 hregs44.hx22 dec_1505 dec_1506 dec_1507
  obtain ⟨s46, r46, hpc46, hm46, hx13_46, hr46⟩ := step_addi_nat_ex (idx := 1508) (rd := .x13) (off := 0)
    (by omega) hpc45 dec_1508 ((hr45 .x9 (by decide)).trans hregs44.hx9) (by decide) (by decide) (by decide)
  obtain ⟨s47, r47, hpc47, hm47, hx1_47, hr47⟩ := step_jal_ex (regions := regions) (s := s46)
    (idx := 1509) (target := lbl_bi_sub) (by omega) hpc46 dec_1509
    (pc_jal_bwd (off := 2091720) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hm47_38 : s47.mem = s38.mem :=
    hm47.trans (hm46.trans (hm45.trans (hm44.trans (hm43.trans (hm42.trans (hm41.trans (hm40.trans hm39)))))))
  obtain ⟨s48, r48, hpc48, hreg48, hmem48, hsub48⟩ := run_bi_sub hsj_ok hsj_ok.toRead htse_ok.toRead
    (Or.inl rfl) (Or.inr (Or.inr hdisj_tse_sj)) (by omega) (by omega) hpc47 hx1_47
    ((hr47 .x10 (by decide)).trans ((hr46 .x10 (by decide)).trans ((hr45 .x10 (by decide)).trans ((hr44 .x10 (by decide)).trans hx10_43))))
    (by rw [(hr47 .x11 (by decide)).trans ((hr46 .x11 (by decide)).trans ((hr45 .x11 (by decide)).trans hx11_44)), Nat.add_zero]; rfl)
    ((hr47 .x12 (by decide)).trans ((hr46 .x12 (by decide)).trans hx12_45))
    (by rw [(hr47 .x13 (by decide)).trans hx13_46, Nat.add_zero])
  have hsj_38 : getS s38 (elay.sjAddr r) FP_L_W = acc := by
    rw [hmem38_31.getS_eq hsj_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase,
        FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega), hsj_31]
  have hsj_48 : getS s48 (elay.sjAddr r) FP_L_W = acc + xt * mu := by
    have hdiff_eq : getS s47 (elay.sjAddr r) FP_L_W - getS s47 (elay.slot 14) FP_L_W = acc + xt * mu := by
      rw [getS_of_mem_eq hm47_38, hsj_38, getS_of_mem_eq hm47_38, htse_38]; ring
    have h1 := getS_sub_of_mod hLW_pos hsub48
      (by rw [hdiff_eq]; exact (abs_lt.mp hacc_t1).1.le) (by rw [hdiff_eq]; exact (abs_lt.mp hacc_t1).2)
    rw [h1, hdiff_eq]
  have hregs48 : FPRegs elay.toFPLayout s48 :=
    FPRegs.of_leaf hreg48 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr47 reg hne.2.2).trans ((hr46 reg hne.2.1).trans (hr45 reg hne.1))) hregs44)
  have hmem48_ex : MemExcept s31 s48 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
    (hmem38_31.mono fun _ h => Or.inl h).trans
      ((MemExcept.of_mem_eq hm47_38 _).trans ((MemExcept.of_memOnlyIn_range hmem48).mono fun _ h => Or.inr h))
  have hrun_neg1 := (((((GuardedRunsLe.of_exact r32).thenDo (GuardedRunsLe.of_exact r33)).thenDo r34).thenDo r35).thenDo (GuardedRunsLe.of_exact r36)).thenDo ((GuardedRunsLe.of_exact r37).thenDo r38)
  have hrun_neg2 := (((((((((GuardedRunsLe.of_exact r39).thenDo (GuardedRunsLe.of_exact r40)).thenDo (GuardedRunsLe.of_exact r41)).thenDo
    (GuardedRunsLe.of_exact r42)).thenDo (GuardedRunsLe.of_exact r43)).thenDo (GuardedRunsLe.of_exact r44)).thenDo
    r45).thenDo (GuardedRunsLe.of_exact r46)).thenDo (GuardedRunsLe.of_exact r47)).thenDo r48
  exact ⟨s48, (hrun_neg1.thenDo hrun_neg2).mono (by omega) (by simp only [instructionCycles]; omega),
    hpc48, hregs48, hmem48_ex, hsj_48⟩

private theorem run_en_sj_accum_pos {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat}
    {xt mu acc : Int} {s31 : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 59)
    (hpos : 0 < xt) (hxt_hi : xt < 2 ^ 62)
    (hprod_t : |xt| * |mu| < 2 ^ (64 * FP_L_W - 1))
    (hacc_t1 : |acc + xt * mu| < 2 ^ (64 * FP_L_W - 1))
    (hpc31 : s31.pc = BitVec.ofNat 64 (4096 + 4 * 1468))
    (hregs31 : FPRegs elay.toFPLayout s31)
    (hptrs31 : EnumPtrs elay a b s31)
    (hcur31 : rdW s31 (elay.eb + 24) = BitVec.ofNat 64 r)
    (hx30_31v : s31.getReg .x30 = BitVec.ofInt 64 xt)
    (htse_31 : getS s31 (elay.slot 14) FP_L_W = mu)
    (hsj_31 : getS s31 (elay.sjAddr r) FP_L_W = acc) :
    ∃ s49 : State, GuardedRunsLe regions s31 s49
        (45 + (4 + 15 * FP_L_W) + (4 + 15 * FP_L_W)) (45 + (4 + 15 * FP_L_W) + (4 + 15 * FP_L_W)) ∧
      s49.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_sj_next) ∧
      FPRegs elay.toFPLayout s49 ∧
      MemExcept s31 s49 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) ∧
      getS s49 (elay.sjAddr r) FP_L_W = acc + xt * mu := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by
    simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hdisj_tse_sj : elay.slot 14 + 8 * FP_L_W ≤ elay.sjAddr r := by
    simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
      EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase,
      FPLayout.slot] at hge_eb ⊢; omega
  have hnot_neg : ¬ xt < 0 := by omega
  obtain ⟨s32, r32, hpc32, hm32, hr32⟩ := step_br_ex (regions := regions) (s := s31)
    (idx := 1468) (target := 1469) (by omega) hpc31 dec_1468
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx30_31v, getReg_x0, bv64_ofInt_slt_zero_iff (by omega) (by omega),
          decide_eq_false hnot_neg]; simp only [Bool.false_eq_true, ite_false, hpc31]
        exact congrArg s31.setPC (pc_add4 1468))
  obtain ⟨s33, r33, hpc33, hm33, hx10_33, hr33⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1469) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc32 ((hr32 .x18).trans hregs31.hx18) ((hr32 .x22).trans hregs31.hx22) dec_1469 dec_1470 dec_1471
  obtain ⟨s34, r34, hpc34, hm34, hx11_34, hr34⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1472) (slot := 14)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc33 ((hr33 .x18 (by decide)).trans ((hr32 .x18).trans hregs31.hx18))
    ((hr33 .x22 (by decide)).trans ((hr32 .x22).trans hregs31.hx22)) dec_1472 dec_1473 dec_1474
  obtain ⟨s35, r35, hpc35, hm35, hx12_35, hr35⟩ := step_alu_ex (regions := regions) (s := s34)
    (idx := 1475) (rd := .x12) (val := BitVec.ofNat 64 xt.toNat) (by omega) hpc34 dec_1475
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr34 .x30 (by decide)).trans ((hr33 .x30 (by decide)).trans ((hr32 .x30).trans hx30_31v)),
            sext12_zero, BitVec.add_zero, bv64_ofInt_eq_ofNat (by omega) (by omega)]) (by decide)
  obtain ⟨s36, r36, hpc36, hm36, hx13_36, hr36⟩ := step_addi_nat_ex (idx := 1476) (rd := .x13) (off := 0)
    (by omega) hpc35 dec_1476
    ((hr35 .x9 (by decide)).trans ((hr34 .x9 (by decide)).trans ((hr33 .x9 (by decide)).trans ((hr32 .x9).trans hregs31.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s37, r37, hpc37, hm37, hx1_37, hr37⟩ := step_jal_ex (regions := regions) (s := s36)
    (idx := 1477) (target := lbl_bi_mul_small) (by omega) hpc36 dec_1477
    (pc_jal_bwd (off := 2094272) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hm37_31 : s37.mem = s31.mem := hm37.trans (hm36.trans (hm35.trans (hm34.trans (hm33.trans hm32))))
  obtain ⟨s38, r38, hpc38, hreg38, hmem38, hmul38⟩ := run_bi_mul_small htse_ok htse_ok.toRead (Or.inl rfl)
    (by omega) (by omega) hpc37 hx1_37
    ((hr37 .x10 (by decide)).trans ((hr36 .x10 (by decide)).trans ((hr35 .x10 (by decide)).trans ((hr34 .x10 (by decide)).trans hx10_33))))
    ((hr37 .x11 (by decide)).trans ((hr36 .x11 (by decide)).trans ((hr35 .x11 (by decide)).trans hx11_34)))
    ((hr37 .x12 (by decide)).trans ((hr36 .x12 (by decide)).trans hx12_35))
    (by rw [(hr37 .x13 (by decide)).trans hx13_36, Nat.add_zero])
  have hm_nat : (BitVec.ofNat 64 xt.toNat).toNat = xt.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmul_abs : |mu * (xt.toNat : Int)| < 2 ^ (64 * FP_L_W - 1) := by
    rw [abs_mul, show (xt.toNat : Int) = xt by omega, abs_of_pos hpos,
        show xt = |xt| by rw [abs_of_pos hpos], mul_comm]
    exact hprod_t
  have htse_38 : getS s38 (elay.slot 14) FP_L_W = xt * mu := by
    have h1 := getS_mul_small_eq hLW_pos hmul38
      (by rw [getS_of_mem_eq hm37_31, htse_31, hm_nat]; exact (abs_lt.mp hmul_abs).1.le)
      (by rw [getS_of_mem_eq hm37_31, htse_31, hm_nat]; exact (abs_lt.mp hmul_abs).2)
    rw [h1, getS_of_mem_eq hm37_31, htse_31, hm_nat, show (xt.toNat : Int) = xt by omega]; ring
  have hmem38_31 : MemExcept s31 s38 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq hm37_31 _).trans ((MemExcept.of_memOnlyIn_range hmem38).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩)))
  have hregs38 : FPRegs elay.toFPLayout s38 :=
    FPRegs.of_leaf hreg38 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr37 reg hne.2.2.2.2).trans ((hr36 reg hne.2.2.2.1).trans ((hr35 reg hne.2.2.1).trans
        ((hr34 reg hne.2.1).trans ((hr33 reg hne.1).trans (hr32 reg)))))) hregs31)
  have hptrs38 : EnumPtrs elay a b s38 :=
    enumPtrs_of_levelMod (r := r) (by omega) hptrs31 (hmem38_31.mono fun _ h => Or.inl h)
  obtain ⟨s39, r39, hpc39, hm39, hx5_39, hr39⟩ := step_ld_ex (regions := regions) (s := s38)
    (idx := 1478) (addr := elay.sb + 240) (by omega) hpc38 dec_1478
    (by rw [hregs38.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_39v : s39.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_39.trans hptrs38.heb
  obtain ⟨s40, r40, hpc40, hm40, hx6_40, hr40⟩ := step_ld_ex (regions := regions) (s := s39)
    (idx := 1479) (addr := elay.eb + 24) (by omega) hpc39 dec_1479
    (by rw [hx5_39v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  have hcur_38 : rdW s38 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem38_31 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur31]
  obtain ⟨s41, r41, hpc41, hm41, hx7_41, hr41⟩ := step_mul_nat_ex (idx := 1480) (rd := .x7)
    (by omega) hpc40 dec_1480 (by rw [hx6_40, rdW_of_mem_eq hm39, hcur_38])
    ((hr40 .x18 (by decide)).trans ((hr39 .x18 (by decide)).trans hregs38.hx18)) (by decide)
  obtain ⟨s42, r42, hpc42, hm42, hx10_42, hr42⟩ := step_ld_ex (regions := regions) (s := s41)
    (idx := 1481) (addr := elay.eb + 120) (by omega) hpc41 dec_1481
    (by rw [(hr41 .x5 (by decide)).trans ((hr40 .x5 (by decide)).trans hx5_39v),
            show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s43, r43, hpc43, hm43, hx10_43, hr43⟩ := step_add_nat_ex (idx := 1482) (rd := .x10)
    (by omega) hpc42 dec_1482 (by rw [hx10_42, rdW_of_mem_eq (hm41.trans (hm40.trans hm39)), hptrs38.hpsj])
    ((hr42 .x7 (by decide)).trans hx7_41) (by decide)
  obtain ⟨s44, r44, hpc44, hm44, hx11_44, hr44⟩ := step_addi_nat_ex (idx := 1483) (rd := .x11) (off := 0)
    (by omega) hpc43 dec_1483 hx10_43 (by decide) (by decide) (by decide)
  have hregs44 : FPRegs elay.toFPLayout s44 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr44 reg hne.2.2.2.2).trans ((hr43 reg hne.2.2.2.1).trans ((hr42 reg hne.2.2.2.1).trans
        ((hr41 reg hne.2.2.1).trans ((hr40 reg hne.2.1).trans (hr39 reg hne.1)))))) hregs38
  obtain ⟨s45, r45, hpc45, hm45, hx12_45, hr45⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1484) (slot := 14)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc44 hregs44.hx18 hregs44.hx22 dec_1484 dec_1485 dec_1486
  obtain ⟨s46, r46, hpc46, hm46, hx13_46, hr46⟩ := step_addi_nat_ex (idx := 1487) (rd := .x13) (off := 0)
    (by omega) hpc45 dec_1487 ((hr45 .x9 (by decide)).trans hregs44.hx9) (by decide) (by decide) (by decide)
  obtain ⟨s47, r47, hpc47, hm47, hx1_47, hr47⟩ := step_jal_ex (regions := regions) (s := s46)
    (idx := 1488) (target := lbl_bi_add) (by omega) hpc46 dec_1488
    (pc_jal_bwd (off := 2091732) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hm47_38 : s47.mem = s38.mem :=
    hm47.trans (hm46.trans (hm45.trans (hm44.trans (hm43.trans (hm42.trans (hm41.trans (hm40.trans hm39)))))))
  obtain ⟨s48, r48, hpc48, hreg48, hmem48, hadd48⟩ := run_bi_add hsj_ok hsj_ok.toRead htse_ok.toRead
    (Or.inl rfl) (Or.inr (Or.inr hdisj_tse_sj)) (by omega) (by omega) hpc47 hx1_47
    ((hr47 .x10 (by decide)).trans ((hr46 .x10 (by decide)).trans ((hr45 .x10 (by decide)).trans ((hr44 .x10 (by decide)).trans hx10_43))))
    (by rw [(hr47 .x11 (by decide)).trans ((hr46 .x11 (by decide)).trans ((hr45 .x11 (by decide)).trans hx11_44)), Nat.add_zero]; rfl)
    ((hr47 .x12 (by decide)).trans ((hr46 .x12 (by decide)).trans hx12_45))
    (by rw [(hr47 .x13 (by decide)).trans hx13_46, Nat.add_zero])
  obtain ⟨s49, r49, hpc49, hm49, hr49⟩ := step_j_ex (regions := regions) (s := s48)
    (idx := 1489) (target := lbl_en_sj_next) (by omega) hpc48 dec_1489
    (pc_jal_fwd (idx := 1489) (off := 84) (target := 1510) (by decide) (by omega))
  have hsj_38 : getS s38 (elay.sjAddr r) FP_L_W = acc := by
    rw [hmem38_31.getS_eq hsj_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase,
        FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega), hsj_31]
  have hsj_49 : getS s49 (elay.sjAddr r) FP_L_W = acc + xt * mu := by
    have hadd_eq : getS s47 (elay.sjAddr r) FP_L_W + getS s47 (elay.slot 14) FP_L_W = acc + xt * mu := by
      rw [getS_of_mem_eq hm47_38, hsj_38, getS_of_mem_eq hm47_38, htse_38]
    have h1 := getS_add_of_bi_add hLW_pos hadd48
      (by rw [hadd_eq]; exact (abs_lt.mp hacc_t1).1.le) (by rw [hadd_eq]; exact (abs_lt.mp hacc_t1).2)
    rw [getS_of_mem_eq hm49, h1, hadd_eq]
  have hregs49 : FPRegs elay.toFPLayout s49 :=
    FPRegs.of_sregs (fun reg _ => hr49 reg)
      (FPRegs.of_leaf hreg48 (FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr47 reg hne.2.2).trans ((hr46 reg hne.2.1).trans (hr45 reg hne.1))) hregs44))
  have hmem49_ex : MemExcept s31 s49 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
    (hmem38_31.mono fun _ h => Or.inl h).trans
      ((MemExcept.of_mem_eq hm47_38 _).trans (((MemExcept.of_memOnlyIn_range hmem48).mono fun _ h => Or.inr h).trans
        (MemExcept.of_mem_eq hm49 _)))
  have hrun_pos1 := (((((GuardedRunsLe.of_exact r32).thenDo r33).thenDo r34).thenDo (GuardedRunsLe.of_exact r35)).thenDo (GuardedRunsLe.of_exact r36)).thenDo ((GuardedRunsLe.of_exact r37).thenDo r38)
  have hrun_pos2 := ((((((((((GuardedRunsLe.of_exact r39).thenDo (GuardedRunsLe.of_exact r40)).thenDo (GuardedRunsLe.of_exact r41)).thenDo
    (GuardedRunsLe.of_exact r42)).thenDo (GuardedRunsLe.of_exact r43)).thenDo (GuardedRunsLe.of_exact r44)).thenDo
    r45).thenDo (GuardedRunsLe.of_exact r46)).thenDo (GuardedRunsLe.of_exact r47)).thenDo r48).thenDo (GuardedRunsLe.of_exact r49)
  exact ⟨s49, (hrun_pos1.thenDo hrun_pos2).mono (by omega) (by simp only [instructionCycles]; omega),
    hpc49, hregs49, hmem49_ex, hsj_49⟩

private theorem run_en_sj_load_mu {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r t : Nat}
    {xt mu : Int} {s8 : State}
    (hrq : r < b - a) (hrt : r + 1 ≤ t) (ht_lt : t < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hLMU_pos : 0 < FP_L_MU) (hLMU_le_W : FP_L_MU ≤ FP_L_W) (hLW_lt : FP_L_W < 2 ^ 59)
    (hxt_lo : -(2 ^ 62 : Int) ≤ xt) (hxt_hi : xt < 2 ^ 62) (hxt0 : xt ≠ 0)
    (hpc8 : s8.pc = BitVec.ofNat 64 (4096 + 4 * 1444))
    (hregs8 : FPRegs elay.toFPLayout s8)
    (hptrs8 : EnumPtrs elay a b s8)
    (hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 elay.eb)
    (hx6_8 : s8.getReg .x6 = BitVec.ofNat 64 t)
    (hx30_8v : s8.getReg .x30 = BitVec.ofInt 64 xt)
    (hcur : rdW s8 (elay.eb + 24) = BitVec.ofNat 64 r)
    (ht_mem : rdW s8 (elay.eb + 32) = BitVec.ofNat 64 t)
    (hxt_mem : rdW s8 (elay.xAddr t) = BitVec.ofInt 64 xt)
    (hmu_mem : getS s8 (elay.muAddr (a + t) (a + r)) FP_L_MU = mu) :
    ∃ s31 : State, GuardedRunsLe regions s8 s31 (55 + (7 + 9 * FP_L_W)) (55 + (7 + 9 * FP_L_W)) ∧
      s31.pc = BitVec.ofNat 64 (4096 + 4 * 1468) ∧
      FPRegs elay.toFPLayout s31 ∧
      MemExcept s8 s31 (EnumScratchMod elay) ∧
      s31.getReg .x30 = BitVec.ofInt 64 xt ∧
      getS s31 (elay.slot 14) FP_L_W = mu := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he32r := elay.ehdr_ok.toRead.word (show 4 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by
    simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hxt_ok := elay.xArr_ok.toRead.word (show t < FP_MAX_Q by omega)
  have hmu_ok := elay.muAddr_ok (a := a + t) (b := a + r) (by omega) (by omega)
  have hLW_pos : 0 < FP_L_W := by omega
  have hbeq_f : (BitVec.ofInt 64 xt == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro heq
    have hti := congrArg BitVec.toInt heq
    rw [bv64_toInt_ofInt (by omega) (by omega), show (0#64).toInt = 0 by decide] at hti
    exact hxt0 hti
  obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8)
    (idx := 1444) (target := 1445) (by omega) hpc8 dec_1444
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx30_8v, getReg_x0, hbeq_f]; simp only [Bool.false_eq_true, ite_false, hpc8]
        exact congrArg s8.setPC (pc_add4 1444))
  obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
    (idx := 1445) (addr := elay.eb + 8) (by omega) hpc9 dec_1445
    (by rw [(hr9 .x5).trans hx5_8, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
    (idx := 1446) (addr := elay.eb + 24) (by omega) hpc10 dec_1446
    (by rw [(hr10 .x5 (by decide)).trans ((hr9 .x5).trans hx5_8), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  have hm11_8 : s11.mem = s8.mem := hm11.trans (hm10.trans hm9)
  obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_add_nat_ex (idx := 1447) (rd := .x29)
    (by omega) hpc11 dec_1447
    ((hr11 .x7 (by decide)).trans (by rw [hx7_10, rdW_of_mem_eq hm9, hptrs8.ha]))
    ((hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans ((hr9 .x6).trans hx6_8))) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_add_nat_ex (idx := 1448) (rd := .x28)
    (by omega) hpc12 dec_1448
    ((hr12 .x7 (by decide)).trans ((hr11 .x7 (by decide)).trans (by rw [hx7_10, rdW_of_mem_eq hm9, hptrs8.ha])))
    ((hr12 .x28 (by decide)).trans (by rw [hx28_11, rdW_of_mem_eq (hm10.trans hm9), hcur])) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx31_14, hr14⟩ := step_addi_neg1_ex (idx := 1449) (rd := .x31)
    (by omega) hpc13 dec_1449 ((hr13 .x29 (by decide)).trans hx29_12) (by omega)
    (by have := elay.hkN; have hN : FP_N < 2 ^ 20 := (by decide); omega) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx31_15, hr15⟩ := step_mul_nat_ex (idx := 1450) (rd := .x31)
    (by omega) hpc14 dec_1450 ((hr14 .x29 (by decide)).trans ((hr13 .x29 (by decide)).trans hx29_12)) hx31_14 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx31_16, hr16⟩ := step_srli1_nat_ex (idx := 1451) (rd := .x31)
    (by omega) hpc15 dec_1451 hx31_15 (by
      have h1 : (a + t) * (a + t - 1) ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
      have hk_lt : k ≤ FP_N := elay.hkN
      have hN_lt : FP_N < 2 ^ 20 := by decide
      nlinarith) (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx31_17, hr17⟩ := step_add_nat_ex (idx := 1452) (rd := .x31)
    (by omega) hpc16 dec_1452 hx31_16
    ((hr16 .x28 (by decide)).trans ((hr15 .x28 (by decide)).trans ((hr14 .x28 (by decide)).trans hx28_13))) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx11_18, hr18⟩ := step_li_nat_ex (idx := 1453) (rd := .x11) (rd_nat := 8 * FP_L_MU)
    (by omega) hpc17 dec_1453 (by decide) (by decide) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx31_19, hr19⟩ := step_mul_nat_ex (idx := 1454) (rd := .x31)
    (by omega) hpc18 dec_1454 ((hr18 .x31 (by decide)).trans hx31_17) hx11_18 (by decide)
  have hregs_19 : FPRegs elay.toFPLayout s19 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x11 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x31 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr19 reg hne.2.2.2.2).trans ((hr18 reg hne.2.1).trans ((hr17 reg hne.2.2.2.2).trans
        ((hr16 reg hne.2.2.2.2).trans ((hr15 reg hne.2.2.2.2).trans ((hr14 reg hne.2.2.2.2).trans
          ((hr13 reg hne.2.2.1).trans ((hr12 reg hne.2.2.2.1).trans ((hr11 reg hne.2.2.1).trans
            ((hr10 reg hne.1).trans (hr9 reg))))))))))) hregs8
  obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_add_nat_ex (idx := 1455) (rd := .x11)
    (by omega) hpc19 dec_1455 hregs_19.hx26 hx31_19 (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx10_21, hr21⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1456) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc20 ((hr20 .x18 (by decide)).trans hregs_19.hx18) ((hr20 .x22 (by decide)).trans hregs_19.hx22) dec_1456 dec_1457 dec_1458
  obtain ⟨s22, r22, hpc22, hm22, hx12_22, hr22⟩ := step_li_nat_ex (idx := 1459) (rd := .x12) (rd_nat := FP_L_MU)
    (by omega) hpc21 dec_1459 (by decide) (by decide) (by decide)
  obtain ⟨s23, r23, hpc23, hm23, hx13_23, hr23⟩ := step_addi_nat_ex (idx := 1460) (rd := .x13) (off := 0)
    (by omega) hpc22 dec_1460 ((hr22 .x9 (by decide)).trans ((hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans hregs_19.hx9)))
    (by decide) (by decide) (by decide)
  obtain ⟨s24, r24, hpc24, hm24, hx1_24, hr24⟩ := step_jal_ex (regions := regions) (s := s23)
    (idx := 1461) (target := lbl_bi_sext) (by omega) hpc23 dec_1461
    (pc_jal_bwd (off := 2094400) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext])) (by decide)
  have hm24_8 : s24.mem = s8.mem :=
    hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans
      (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_8))))))))))))
  have hdisj_se_mu : elay.slot 14 + 8 * FP_L_W ≤ elay.muAddr (a + t) (a + r) ∨
      elay.muAddr (a + t) (a + r) + 8 * FP_L_MU ≤ elay.slot 14 := Or.inl (by
    simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega)
  obtain ⟨s25, r25, hpc25, hreg25, hmem25, hsext25⟩ := run_bi_sext htse_ok hmu_ok.toRead (Or.inr hdisj_se_mu)
    hLMU_pos hLW_pos (by omega) (by omega) (by omega) hpc24 hx1_24
    ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans hx10_21)))
    ((hr24 .x11 (by decide)).trans ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans hx11_20))))
    ((hr24 .x12 (by decide)).trans ((hr23 .x12 (by decide)).trans hx12_22))
    (by rw [(hr24 .x13 (by decide)).trans hx13_23, Nat.add_zero])
  rw [Nat.max_eq_right hLMU_le_W] at r25
  have htse_25 : getS s25 (elay.slot 14) FP_L_W = mu := by
    rw [hsext25.2.1 hLMU_le_W, getS_of_mem_eq hm24_8, hmu_mem]
  have hmem25_ex : MemExcept s8 s25 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq hm24_8 _).trans ((MemExcept.of_memOnlyIn_range hmem25).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩)))
  have hregs25 : FPRegs elay.toFPLayout s25 :=
    FPRegs.of_leaf hreg25 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr24 reg hne.2.2.2.2).trans ((hr23 reg hne.2.2.2.1).trans ((hr22 reg hne.2.2.1).trans
        ((hr21 reg hne.1).trans (hr20 reg hne.2.1))))) hregs_19)
  have hptrs25 : EnumPtrs elay a b s25 :=
    enumPtrs_of_levelMod (r := r) (by omega) hptrs8 (hmem25_ex.mono fun _ h => Or.inl h)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have ht_25 : rdW s25 (elay.eb + 32) = BitVec.ofNat 64 t := by
    rw [hmem25_ex (elay.eb + 32) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), ht_mem]
  have hxt_25 : rdW s25 (elay.xAddr t) = BitVec.ofInt 64 xt := by
    rw [hmem25_ex (elay.xAddr t) (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega), hxt_mem]
  obtain ⟨s26, r26, hpc26, hm26, hx5_26, hr26⟩ := step_ld_ex (regions := regions) (s := s25)
    (idx := 1462) (addr := elay.sb + 240) (by omega) hpc25 dec_1462
    (by rw [hregs25.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_26v : s26.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_26.trans hptrs25.heb
  obtain ⟨s27, r27, hpc27, hm27, hx6_27, hr27⟩ := step_ld_ex (regions := regions) (s := s26)
    (idx := 1463) (addr := elay.eb + 32) (by omega) hpc26 dec_1463
    (by rw [hx5_26v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    he32r.1 he32r.2.1 he32r.2.2 (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx28_28, hr28⟩ := step_ld_ex (regions := regions) (s := s27)
    (idx := 1464) (addr := elay.eb + 64) (by omega) hpc27 dec_1464
    (by rw [(hr27 .x5 (by decide)).trans hx5_26v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s29, r29, hpc29, hm29, hx29_29, hr29⟩ := step_slli3_nat_ex (idx := 1465) (rd := .x29)
    (by omega) hpc28 dec_1465 ((hr28 .x6 (by decide)).trans (by rw [hx6_27, rdW_of_mem_eq hm26, ht_25]))
    (by have hQ : FP_MAX_Q < 2 ^ 61 := (by decide); omega) (by decide)
  obtain ⟨s30, r30, hpc30, hm30, hx28_30, hr30⟩ := step_add_nat_ex (idx := 1466) (rd := .x28)
    (by omega) hpc29 dec_1466 ((hr29 .x28 (by decide)).trans (by rw [hx28_28, rdW_of_mem_eq (hm27.trans hm26), hptrs25.hpx])) hx29_29 (by decide)
  obtain ⟨s31, r31, hpc31, hm31, hx30_31, hr31⟩ := step_ld_ex (regions := regions) (s := s30)
    (idx := 1467) (addr := elay.xAddr t) (by omega) hpc30 dec_1467
    (by rw [hx28_30, sext12_zero, BitVec.add_zero]; rfl)
    hxt_ok.1 hxt_ok.2.1 hxt_ok.2.2 (by decide)
  have hm31_25 : s31.mem = s25.mem := hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans hm26))))
  have hregs31 : FPRegs elay.toFPLayout s31 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr31 reg hne.2.2.2.2).trans ((hr30 reg hne.2.2.1).trans ((hr29 reg hne.2.2.2.1).trans
        ((hr28 reg hne.2.2.1).trans ((hr27 reg hne.2.1).trans (hr26 reg hne.1)))))) hregs25
  have hrun_to31a := (((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
    (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
    (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)
  have hrun_to31b := ((((((((GuardedRunsLe.of_exact r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
    (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
    (GuardedRunsLe.of_exact r24)).thenDo r25
  have hrun_to31c := (((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
    (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)
  exact ⟨s31, ((hrun_to31a.thenDo hrun_to31b).thenDo hrun_to31c).mono (by omega) (by omega),
    hpc31, hregs31, hmem25_ex.trans (MemExcept.of_mem_eq hm31_25 _),
    by rw [hx30_31, rdW_of_mem_eq (hm30.trans (hm29.trans (hm28.trans (hm27.trans hm26)))), hxt_25],
    by rw [getS_of_mem_eq hm31_25, htse_25]⟩

private theorem run_en_sj_lp {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat}
    (MU : Nat → Nat → Int) (x : Nat → Int)
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hLMU_pos : 0 < FP_L_MU) (hLMU_le_W : FP_L_MU ≤ FP_L_W) (hLW_lt : FP_L_W < 2 ^ 59)
    (hx_bnd : ∀ t, r < t → t < b - a → -(2 ^ 62 : Int) ≤ x t ∧ x t < 2 ^ 62)
    (hprod_bnd : ∀ t, r < t → t < b - a →
      |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1))
    (hacc_bnd : ∀ m, r + 1 ≤ m → m ≤ b - a →
      |∑ s ∈ Finset.Ico (r + 1) m, x s * MU (a + s) (a + r)| < 2 ^ (64 * FP_L_W - 1)) :
    ∀ (rem t : Nat) (s : State),
      r + 1 ≤ t → t + rem = b - a →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_sj_lp) →
      FPRegs elay.toFPLayout s →
      EnumPtrs elay a b s →
      rdW s (elay.eb + 24) = BitVec.ofNat 64 r →
      rdW s (elay.eb + 32) = BitVec.ofNat 64 t →
      (∀ u, r < u → u < b - a → rdW s (elay.xAddr u) = BitVec.ofInt 64 (x u)) →
      (∀ u, r < u → u < b - a → getS s (elay.muAddr (a + u) (a + r)) FP_L_MU = MU (a + u) (a + r)) →
      getS s (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * cyEnSjStep + 4) (rem * cyEnSjStep + 4) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_sj_done) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s sf (fun addr =>
          EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
          InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) ∧
        getS sf (elay.sjAddr r) FP_L_W = fpSj MU a r (b - a) x := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he32r := elay.ehdr_ok.toRead.word (show 4 < 16 by decide)
  have he32w := elay.ehdr_ok.word (show 4 < 16 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by
    simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hLW_pos : 0 < FP_L_W := by omega
  have hdisj_tse_sj : elay.slot 14 + 8 * FP_L_W ≤ elay.sjAddr r := by
    have h1 : elay.slot 14 + 8 * FP_L_W ≤ elay.eb := by
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
      EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega
  intro rem
  induction rem with
  | zero =>
    intro t s hrt hsum hpc hregs hptrs hcur ht_mem _ _ hacc
    have ht_eq : t = b - a := by omega
    subst ht_eq
    -- 1436..1439: BGE taken -> 1515 (en_sj_done)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1436) (addr := elay.sb + 240) (by omega) hpc dec_1436
      (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1437) (addr := elay.eb + 32) (by omega) hpc1 dec_1437
      (by rw [hx5_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      he32r.1 he32r.2.1 he32r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1438) (addr := elay.eb + 48) (by omega) hpc2 dec_1438
      (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      he48.1 he48.2.1 he48.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 1439) (target := lbl_en_sj_done) (by omega) hpc3 dec_1439
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          have hx7v : s3.getReg .x7 = BitVec.ofNat 64 (b - a) := by
            rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hq]
          rw [(hr3 .x6 (by decide)).trans (by rw [hx6_2, rdW_of_mem_eq hm1, ht_mem]),
              hx7v, bv64_bge_true_of_ge le_rfl (by omega), hpc3]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg s3.setPC (pc_branch_fwd (idx := 1439) (off := 304) (target := 1515) (by decide) (by omega)))
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs elay.toFPLayout s4 :=
      FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr4 reg).trans ((hr3 reg hne.2.2).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
    refine ⟨s4, ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono
      (by omega) (by omega), hpc4, hregs4, MemExcept.of_mem_eq hm4_s _,
      by rw [getS_of_mem_eq hm4_s, hacc]; rfl⟩
  | succ rem ih =>
    intro t s hrt hsum hpc hregs hptrs hcur ht_mem hx_mem hmu_mem hacc
    have ht_lt : t < b - a := by omega
    have hxt_ok := elay.xArr_ok.toRead.word (show t < FP_MAX_Q by omega)
    have hmu_ok := elay.muAddr_ok (a := a + t) (b := a + r) (by omega) (by omega)
    -- 1436..1443: load eb, t, q, BGE not taken, load x_t
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1436) (addr := elay.sb + 240) (by omega) hpc dec_1436
      (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1437) (addr := elay.eb + 32) (by omega) hpc1 dec_1437
      (by rw [hx5_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      he32r.1 he32r.2.1 he32r.2.2 (by decide)
    have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 t := by rw [hx6_2, rdW_of_mem_eq hm1, ht_mem]
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1438) (addr := elay.eb + 48) (by omega) hpc2 dec_1438
      (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      he48.1 he48.2.1 he48.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 1439) (target := 1440) (by omega) hpc3 dec_1439
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          have hx7v : s3.getReg .x7 = BitVec.ofNat 64 (b - a) := by
            rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hq]
          rw [(hr3 .x6 (by decide)).trans hx6_2v, hx7v,
              bv64_bge_false_of_lt ht_lt (by omega), hpc3, pc_add4]; rfl)
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v))
    have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 t := (hr4 .x6).trans ((hr3 .x6 (by decide)).trans hx6_2v)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 1440) (addr := elay.eb + 64) (by omega) hpc4 dec_1440
      (by rw [hx5_4, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      he64.1 he64.2.1 he64.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_slli3_nat_ex (idx := 1441) (rd := .x29)
      (by omega) hpc5 dec_1441 ((hr5 .x6 (by decide)).trans hx6_4) (by omega) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_add_nat_ex (idx := 1442) (rd := .x28)
      (by omega) hpc6 dec_1442 ((hr6 .x28 (by decide)).trans (by rw [hx28_5, rdW_of_mem_eq hm4_s, hptrs.hpx])) hx29_6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7)
      (idx := 1443) (addr := elay.xAddr t) (by omega) hpc7 dec_1443
      (by rw [hx28_7, sext12_zero, BitVec.add_zero]; rfl)
      hxt_ok.1 hxt_ok.2.1 hxt_ok.2.2 (by decide)
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4_s)))
    have hx30_8v : s8.getReg .x30 = BitVec.ofInt 64 (x t) := by
      rw [hx30_8, rdW_of_mem_eq (hm7.trans (hm6.trans (hm5.trans hm4_s))), hx_mem t (by omega) ht_lt]
    have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans hx5_4)))
    have hx6_8 : s8.getReg .x6 = BitVec.ofNat 64 t :=
      (hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans hx6_4)))
    have hregs8 : FPRegs elay.toFPLayout s8 :=
      FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr8 reg hne.2.2.2.2.2).trans ((hr7 reg hne.2.2.2.1).trans ((hr6 reg hne.2.2.2.2.1).trans
          ((hr5 reg hne.2.2.2.1).trans ((hr4 reg).trans ((hr3 reg hne.2.2.1).trans
            ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))))))) hregs
    have hrun_to8 := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    have hxt_b := hx_bnd t (by omega) ht_lt
    -- Execute 1444..1509 to reach en_sj_next (1510) with updated sjArr[r]
    have hbody : ∃ sn : State, GuardedRunsLe regions s8 sn (cyEnSjStep - 13) (cyEnSjStep - 13) ∧
        sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_sj_next) ∧
        FPRegs elay.toFPLayout sn ∧
        MemExcept s sn (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) ∧
        getS sn (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r) := by
      have hsum_step : ∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r) =
          (∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)) + x t * MU (a + t) (a + r) := by
        rw [Finset.sum_Ico_succ_top hrt]
      by_cases hxt0 : x t = 0
      · -- BEQ taken -> 1510 (en_sj_next)
        obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8)
          (idx := 1444) (target := lbl_en_sj_next) (by omega) hpc8 dec_1444
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx30_8v, hxt0, getReg_x0, show BitVec.ofInt 64 0 = 0#64 by decide]; simp only [beq_self_eq_true, ite_true, hpc8]
              exact congrArg s8.setPC (pc_branch_fwd (idx := 1444) (off := 264) (target := 1510) (by decide) (by omega)))
        refine ⟨s9, (GuardedRunsLe.of_exact r9).mono (by unfold cyEnSjStep; omega) (by unfold cyEnSjStep; omega),
          hpc9, FPRegs.of_sregs (fun reg _ => hr9 reg) hregs8, MemExcept.of_mem_eq (hm9.trans hm8_s) _, ?_⟩
        rw [getS_of_mem_eq (hm9.trans hm8_s), hacc, hsum_step, hxt0, zero_mul, add_zero]
      · -- BEQ not taken -> run_en_sj_load_mu (1444..1467) then accum_neg/accum_pos (1468..1509)
        have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
          simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
            FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
        obtain ⟨s31, hrun_to31, hpc31, hregs31, hmem31_8, hx30_31v, htse_31⟩ :=
          run_en_sj_load_mu elay hrq hrt ht_lt hab hq_le hLMU_pos hLMU_le_W hLW_lt hxt_b.1 hxt_b.2 hxt0
            hpc8 hregs8 (enumPtrs_of_levelMod (r := r) (by omega) hptrs (MemExcept.of_mem_eq hm8_s _))
            hx5_8 hx6_8 hx30_8v (by rw [rdW_of_mem_eq hm8_s, hcur]) (by rw [rdW_of_mem_eq hm8_s, ht_mem])
            (by rw [rdW_of_mem_eq hm8_s, hx_mem t (by omega) ht_lt]) (by rw [getS_of_mem_eq hm8_s, hmu_mem t (by omega) ht_lt])
        have hmem31_s : MemExcept s s31 (EnumScratchMod elay) := (MemExcept.of_mem_eq hm8_s _).trans hmem31_8
        have hptrs31 : EnumPtrs elay a b s31 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem31_s.mono fun _ h => Or.inl h)
        have hcur31 : rdW s31 (elay.eb + 24) = BitVec.ofNat 64 r := by
          rw [hmem31_s (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
            unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
        have hsj_31 : getS s31 (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r) := by
          rw [hmem31_s.getS_eq hsj_ok.lt_pow64 (fun w hw h => by
            unfold EnumScratchMod InRange at h
            simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
              EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase,
              FPLayout.tb, FPLayout.slot] at h hge_eb
            rcases h with h|h|h|h <;> omega), hacc]
        have hmem31_ex : MemExcept s s31 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
          hmem31_s.mono fun _ h => Or.inl h
        have hprod_t := hprod_bnd t (by omega) ht_lt
        have hacc_t1 := hacc_bnd (t + 1) (by omega) (by omega)
        by_cases hneg : x t < 0
        · obtain ⟨sn, rn, hpcn, hregsn, hmemn, hsjn⟩ := run_en_sj_accum_neg elay hrq hq_le hLW_pos hLW_lt
            hxt_b.1 hneg hprod_t (by rw [← hsum_step]; exact hacc_t1) hpc31 hregs31 hptrs31 hcur31 hx30_31v htse_31 hsj_31
          exact ⟨sn, (hrun_to31.thenDo rn).mono (by unfold cyEnSjStep; omega) (by unfold cyEnSjStep; omega),
            hpcn, hregsn, hmem31_ex.trans hmemn, by rw [hsum_step]; exact hsjn⟩
        · obtain ⟨sn, rn, hpcn, hregsn, hmemn, hsjn⟩ := run_en_sj_accum_pos elay hrq hq_le hLW_pos hLW_lt
            (by omega) hxt_b.2 hprod_t (by rw [← hsum_step]; exact hacc_t1) hpc31 hregs31 hptrs31 hcur31 hx30_31v htse_31 hsj_31
          exact ⟨sn, (hrun_to31.thenDo rn).mono (by unfold cyEnSjStep; omega) (by unfold cyEnSjStep; omega),
            hpcn, hregsn, hmem31_ex.trans hmemn, by rw [hsum_step]; exact hsjn⟩
    obtain ⟨sn, rn, hpcn, hregsn, hmemn, hsjn⟩ := hbody
    -- 1510..1514: cur_t += 1; j en_sj_lp -> apply ih!
    have hptrs_n : EnumPtrs elay a b sn :=
      enumPtrs_of_levelMod (r := r) (by omega) hptrs
        (hmemn.mono fun addr h => by
          rcases h with h|h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega,
               by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega⟩))))))))))
    have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    have ht_n : rdW sn (elay.eb + 32) = BitVec.ofNat 64 t := by
      rw [hmemn (elay.eb + 32) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
        rcases h with h|h
        · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
        · unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr,
            EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
            EnumLayout.bestXBase, EnumLayout.xBase] at h; omega), ht_mem]
    obtain ⟨sn1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := sn)
      (idx := 1510) (addr := elay.sb + 240) (by omega) hpcn dec_1510
      (by rw [hregsn.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_n1v : sn1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_n1.trans hptrs_n.heb
    obtain ⟨sn2, rn2, hpcn2, hmn2, hx6_n2, hrn2⟩ := step_ld_ex (regions := regions) (s := sn1)
      (idx := 1511) (addr := elay.eb + 32) (by omega) hpcn1 dec_1511
      (by rw [hx5_n1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      he32r.1 he32r.2.1 he32r.2.2 (by decide)
    obtain ⟨sn3, rn3, hpcn3, hmn3, hx6_n3, hrn3⟩ := step_addi_nat_ex (idx := 1512) (rd := .x6) (off := 1)
      (by omega) hpcn2 dec_1512 (by rw [hx6_n2, rdW_of_mem_eq hmn1, ht_n]) (by decide) (by decide) (by decide)
    obtain ⟨sn4, rn4, hpcn4, hwrn4, hfrn4, hrn4⟩ := step_sd_ex (regions := regions) (s := sn3)
      (idx := 1513) (addr := elay.eb + 32) (by omega) hpcn3 dec_1513
      (by rw [(hrn3 .x5 (by decide)).trans ((hrn2 .x5 (by decide)).trans hx5_n1v),
              show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      he32w.1 he32w.2.1 he32w.2.2
    obtain ⟨sn5, rn5, hpcn5, hmn5, hrn5⟩ := step_j_ex (regions := regions) (s := sn4)
      (idx := 1514) (target := lbl_en_sj_lp) (by omega) hpcn4 dec_1514
      (pc_jal_bwd (off := 2096840) (by decide) (by decide) (by omega) (by simp [lbl_en_sj_lp]))
    have hmem_n5 : MemExcept s sn5 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
        InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
      (hmemn.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr h)).trans
        (fun addr ha hnot => by
          rw [rdW_of_mem_eq hmn5, hfrn4 addr ha (by omega), rdW_of_mem_eq (hmn3.trans (hmn2.trans hmn1))])
    have hregs_n5 : FPRegs elay.toFPLayout sn5 :=
      FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x6 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrn5 reg).trans ((hrn4 reg).trans ((hrn3 reg hne.2).trans ((hrn2 reg hne.2).trans (hrn1 reg hne.1))))) hregsn
    have hptrs_n5 : EnumPtrs elay a b sn5 :=
      enumPtrs_of_levelMod (r := r) (by omega) hptrs
        (hmem_n5.mono fun addr h => by
          rcases h with h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega,
               by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega⟩))))))))))
    have hcur_n5 : rdW sn5 (elay.eb + 24) = BitVec.ofNat 64 r := by
      rw [hmem_n5 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
        rcases h with h|h|h
        · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
        · omega
        · unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr,
            EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
            EnumLayout.bestXBase, EnumLayout.xBase] at h; omega), hcur]
    have hx_n5 : ∀ u, r < u → u < b - a → rdW sn5 (elay.xAddr u) = BitVec.ofInt 64 (x u) := fun u hu1 hu2 => by
      rw [hmem_n5 (elay.xAddr u) (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
        rcases h with h|h|h
        · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
          rcases h with h|h|h|h <;> omega
        · simp only [EnumLayout.xAddr, EnumLayout.xBase] at h; omega
        · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr,
            EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
            EnumLayout.bestXBase] at h; omega), hx_mem u hu1 hu2]
    have hmu_n5 : ∀ u, r < u → u < b - a → getS sn5 (elay.muAddr (a + u) (a + r)) FP_L_MU = MU (a + u) (a + r) := fun u hu1 hu2 => by
      have hok := elay.muAddr_ok (a := a + u) (b := a + r) (by omega) (by omega)
      rw [hmem_n5.getS_eq hok.lt_pow64 (fun w hw h => by
        have hlt_eb : elay.muAddr (a + u) (a + r) + 8 * w < elay.eb := by
          have hm_lt := elay.muTriIdx_lt (a := a + u) (b := a + r) (by omega) (by omega)
          have h1 : elay.muTriIdx (a + u) (a + r) * FP_L_MU + w < (k * (k - 1) / 2) * FP_L_MU := by
            have := Nat.mul_le_mul_right FP_L_MU hm_lt; rw [Nat.succ_mul] at this; omega
          have h2 : elay.muTriIdx (a + u) (a + r) * (8 * FP_L_MU) + 8 * w < (k * (k - 1) / 2) * (8 * FP_L_MU) := by
            have := Nat.mul_le_mul_left 8 h1; linarith
          simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; linarith
        rcases h with h|h|h
        · unfold EnumScratchMod InRange at h
          have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
            simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
              FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
          simp only [FPLayout.muAddr, FPLayout.tb, FPLayout.slot] at h hge_mu
          rcases h with h|h|h|h <;> omega
        · omega
        · unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr,
            EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
            EnumLayout.bestXBase, EnumLayout.xBase] at h; omega), hmu_mem u hu1 hu2]
    have hsj_n5 : getS sn5 (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r) := by
      rw [getS_of_mem_eq hmn5,
          (show getS sn4 (elay.sjAddr r) FP_L_W = getS sn3 (elay.sjAddr r) FP_L_W from
            getS_congr fun w hw => hfrn4 _ (by have := hsj_ok.lt_pow64; omega) (by
              simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
                EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)),
          getS_of_mem_eq (hmn3.trans (hmn2.trans hmn1)), hsjn]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hsjf⟩ := ih (t + 1) sn5 (by omega) (by omega) hpcn5
      hregs_n5 hptrs_n5 hcur_n5 (by rw [rdW_of_mem_eq hmn5, hwrn4, hx6_n3]) hx_n5 hmu_n5 hsj_n5
    have hrun_tail := ((((GuardedRunsLe.of_exact rn1).thenDo (GuardedRunsLe.of_exact rn2)).thenDo (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact rn4)).thenDo (GuardedRunsLe.of_exact rn5)
    have hcy13 : 13 ≤ cyEnSjStep := by unfold cyEnSjStep; omega
    exact ⟨sf, (((hrun_to8.thenDo rn).thenDo hrun_tail).thenDo rf).mono
      (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega),
      hpcf, hregsf, hmem_n5.trans hmemf, hsjf⟩

/-- First half of `en_fresh` (`1425..1514` → `en_sj_done` 1515): zeroes `sjArr[r]` and computes `fpSj MU a r q x`. -/
theorem run_en_fresh_sj {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat}
    (MU : Nat → Nat → Int) (x : Nat → Int) {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hLMU_pos : 0 < FP_L_MU) (hLMU_le_W : FP_L_MU ≤ FP_L_W) (hLW_lt : FP_L_W < 2 ^ 59)
    (hx_bnd : ∀ t, r < t → t < b - a → -(2 ^ 62 : Int) ≤ x t ∧ x t < 2 ^ 62)
    (hprod_bnd : ∀ t, r < t → t < b - a → |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1))
    (hacc_bnd : ∀ m, r + 1 ≤ m → m ≤ b - a →
      |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hx_mem : ∀ u, r < u → u < b - a → rdW s (elay.xAddr u) = BitVec.ofInt 64 (x u))
    (hmu_mem : ∀ u, r < u → u < b - a → getS s (elay.muAddr (a + u) (a + r)) FP_L_MU = MU (a + u) (a + r)) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEnFreshSj (b - a)) (cyEnFreshSj (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_sj_done) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr =>
        EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
        InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) ∧
      getS sf (elay.sjAddr r) FP_L_W = fpSj MU a r (b - a) x := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he32w := elay.ehdr_ok.word (show 4 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  -- 1425..1431: bi_zero(sjArr[r], L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1425) (addr := elay.sb + 240) (by omega) hpc dec_1425
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1426) (addr := elay.eb + 24) (by omega) hpc1 dec_1426
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_mul_nat_ex (idx := 1427) (rd := .x7)
    (by omega) hpc2 dec_1427 (by rw [hx6_2, rdW_of_mem_eq hm1, hcur])
    ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
    (idx := 1428) (addr := elay.eb + 120) (by omega) hpc3 dec_1428
    (by rw [(hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v),
            show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_add_nat_ex (idx := 1429) (rd := .x10)
    (by omega) hpc4 dec_1429 (by rw [hx10_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpsj])
    ((hr4 .x7 (by decide)).trans hx7_3) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_addi_nat_ex (idx := 1430) (rd := .x11) (off := 0)
    (by omega) hpc5 dec_1430
    ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans
      ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hregs.hx9))))) (by decide) (by decide) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (s := s6)
    (idx := 1431) (target := lbl_bi_zero) (by omega) hpc6 dec_1431
    (pc_jal_bwd (off := 2091792) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  obtain ⟨s8, r8, hpc8, hreg8, hmem8, hz8⟩ := run_bi_zero hsj_ok (by omega) (by omega) hpc7 hx1_7
    ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5))
    (by rw [(hr7 .x11 (by decide)).trans hx11_6, Nat.add_zero])
  have hregs8 : FPRegs elay.toFPLayout s8 :=
    FPRegs.of_leaf hreg8 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 reg hne.2.2.2.2.2).trans ((hr6 reg hne.2.2.2.2.1).trans ((hr5 reg hne.2.2.2.1).trans
        ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.2.1).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1))))))) hregs)
  have hmem8_ex : MemExcept s s8 (fun addr => InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm7_s _).trans (MemExcept.of_memOnlyIn_range hmem8)
  have hptrs8 : EnumPtrs elay a b s8 :=
    enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem8_ex.mono fun _ h =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega,
         by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega⟩))))))))))
  -- 1432..1435: cur_t := r + 1
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 1432) (addr := elay.sb + 240) (by omega) hpc8 dec_1432
    (by rw [hregs8.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_9v : s9.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_9.trans hptrs8.heb
  have hcur8 : rdW s8 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem8_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr,
        EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
        EnumLayout.bestXBase, EnumLayout.xBase] at h; omega), hcur]
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
    (idx := 1433) (addr := elay.eb + 24) (by omega) hpc9 dec_1433
    (by rw [hx5_9v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_addi_nat_ex (idx := 1434) (rd := .x6) (off := 1)
    (by omega) hpc10 dec_1434 (by rw [hx6_10, rdW_of_mem_eq hm9, hcur8]) (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (s := s11)
    (idx := 1435) (addr := elay.eb + 32) (by omega) hpc11 dec_1435
    (by rw [(hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans hx5_9v),
            show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    he32w.1 he32w.2.1 he32w.2.2
  have hmem12_ex : MemExcept s s12 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
      InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
    (hmem8_ex.mono fun _ h => Or.inr (Or.inr h)).trans fun addr ha hnot => by
      rw [hfr12 addr ha (by omega), rdW_of_mem_eq (hm11.trans (hm10.trans hm9))]
  have hregs12 : FPRegs elay.toFPLayout s12 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr12 reg).trans ((hr11 reg hne.2).trans ((hr10 reg hne.2).trans (hr9 reg hne.1)))) hregs8
  have hptrs12 : EnumPtrs elay a b s12 :=
    enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem12_ex.mono fun addr h => by
      rcases h with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega,
           by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega⟩))))))))))
  have hsj12 : getS s12 (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) (r + 1), x u * MU (a + u) (a + r) := by
    simp only [Finset.Ico_self, Finset.sum_empty]
    have hU0 : getU s12 (elay.sjAddr r) FP_L_W = 0 := by
      have heq : getU s12 (elay.sjAddr r) FP_L_W = getU s8 (elay.sjAddr r) FP_L_W :=
        getU_eq_of_rdW_eq fun w hw => by
          rw [hfr12 _ (by have := hsj_ok.lt_pow64; omega) (by
            simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
              EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega),
            rdW_of_mem_eq (hm11.trans (hm10.trans hm9))]
      rw [heq, hz8]
    unfold getS; rw [hU0]; simp
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hsjf⟩ :=
    run_en_sj_lp elay MU x hrq hab hq_le hmax_lt hLMU_pos hLMU_le_W hLW_lt hx_bnd hprod_bnd hacc_bnd
      (b - a - (r + 1)) (r + 1) s12 le_rfl (by omega) hpc12 hregs12 hptrs12
      (by rw [hfr12 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (by omega),
              rdW_of_mem_eq (hm11.trans (hm10.trans hm9)), hcur8])
      (hwr12.trans hx6_11)
      (fun u hu1 hu2 => by
        rw [hmem12_ex (elay.xAddr u) (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
          have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
            simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
              FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
          rcases h with h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
            rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.xAddr, EnumLayout.xBase] at h; omega
          · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr,
              EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
              EnumLayout.bestXBase] at h; omega), hx_mem u hu1 hu2])
      (fun u hu1 hu2 => by
        have hok := elay.muAddr_ok (a := a + u) (b := a + r) (by omega) (by omega)
        rw [hmem12_ex.getS_eq hok.lt_pow64 (fun w hw h => by
          have hlt_eb : elay.muAddr (a + u) (a + r) + 8 * w < elay.eb := by
            have hm_lt := elay.muTriIdx_lt (a := a + u) (b := a + r) (by omega) (by omega)
            have h1 : elay.muTriIdx (a + u) (a + r) * FP_L_MU + w < (k * (k - 1) / 2) * FP_L_MU := by
              have := Nat.mul_le_mul_right FP_L_MU hm_lt; rw [Nat.succ_mul] at this; omega
            have h2 : elay.muTriIdx (a + u) (a + r) * (8 * FP_L_MU) + 8 * w < (k * (k - 1) / 2) * (8 * FP_L_MU) := by
              have := Nat.mul_le_mul_left 8 h1; linarith
            simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; linarith
          rcases h with h|h|h
          · unfold EnumScratchMod InRange at h
            have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
              simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
                FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
            simp only [FPLayout.muAddr, FPLayout.tb, FPLayout.slot] at h hge_mu
            rcases h with h|h|h|h <;> omega
          · omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr,
              EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
              EnumLayout.bestXBase, EnumLayout.xBase] at h; omega), hmu_mem u hu1 hu2])
      hsj12
  have hrun_pre := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo
    ((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12))
  have hle_mul : (b - a - (r + 1)) * cyEnSjStep ≤ (b - a) * cyEnSjStep :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨sf, (hrun_pre.thenDo rf).mono (by unfold cyEnFreshSj; omega) (by unfold cyEnFreshSj; omega),
    hpcf, hregsf, hmem12_ex.trans hmemf, hsjf⟩

end HermiteSVP.Gen
