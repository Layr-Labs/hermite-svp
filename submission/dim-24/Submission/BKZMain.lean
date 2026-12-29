import Submission.BKZMiddle
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0
theorem run_bkz_svp_main {regions : MemoryRegions} {k inL outL : Nat}
    (L : BKZLayout regions k inL outL)
    (B0 : Fin k → Fin k → Int) {s0 : State} 
    (hk_q : k ≤ FP_MAX_Q)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams32.M_sq_0)
    (hphi0 : 2 ≤ k → (fpParams32.d_swap_num : Int) ^ bkMaxSwaps k * lllPhi (gramMat B0) < (fpParams32.d_swap_den : Int) ^ bkMaxSwaps k)
    (hout_k1 : k = 1 → -(2 ^ (64 * outL - 1) : Int) ≤ B0 ⟨0, by have := L.initial.hk1; omega⟩ ⟨0, by have := L.initial.hk1; omega⟩ ∧
      B0 ⟨0, by have := L.initial.hk1; omega⟩ ⟨0, by have := L.initial.hk1; omega⟩ < 2 ^ (64 * outL - 1))
    (hphi_gs : 2 ≤ k → ∀ B : Fin k → Fin k → Int, (Matrix.of B).det ≠ 0 →
      (∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0) →
      (fpParams32.d_swap_num:Int)^bkMaxSwaps k*lllPhi (gramMat B)<(fpParams32.d_swap_den:Int)^bkMaxSwaps k)
    (hrec_fit : ∀ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (bestX : Nat → Int),
      2 ≤ k → SameRowLat Bf B0 → FPCholeskyInv Bf MUf Df k FP_P fpParams32.alpha →
      (∀ r (hr : r < k), gsSqQ Bf r hr ≤ fpParams32.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ Bf r hr ≤ fpParams32.S1 ^ 2) →
      (∃ t < k, bestX t ≠ 0) →
      (∀ y : Nat → Int, (∃ t < k, y t ≠ 0) → fpRho FP_P MUf Df 0 k bestX ≤ fpRho FP_P MUf Df 0 k y) →
      (∀ t < k, -(2 ^ 62 : Int) ≤ bestX t ∧ bestX t < 2 ^ 62) ∧
      (∀ c (hc : c < k), ∀ t (ht : t < k), |bestX t * Bf ⟨t, ht⟩ ⟨c, hc⟩| < 2 ^ (64 * FP_L_W - 1)) ∧
      (∀ c (hc : c < k), ∀ m ≤ k, |∑ u ∈ Finset.range m, if hu : u < k then bestX u * Bf ⟨u, hu⟩ ⟨c, hc⟩ else 0| < 2 ^ (64 * FP_L_W - 1)) ∧
      (∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ (∑ u : Fin k, bestX u.val * Bf u c) ∧
        (∑ u : Fin k, bestX u.val * Bf u c) < 2 ^ (64 * outL - 1)))
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 L.initial.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 L.initial.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 L.initial.sb)
    (hx2 : s0.getReg .x2 = 0#64)
    (hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (L.initial.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int) (bestX : Nat → Int),
      GuardedRunsLe regions s0 sf (cyBKZSVP k inL outL)
        (cyBKZSVP k inL outL) ∧
      fetch image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧
      sf.getReg .x10 = 0#64 ∧
      SameRowLat Bf B0 ∧
      (∃ t < k, bestX t ≠ 0) ∧
      (k = 1 → bestX 0 = 1) ∧
      (2 ≤ k → ∃ (MUf : Nat → Nat → Int) (Df : Nat → Int),
        FPCholeskyInv Bf MUf Df k FP_P fpParams32.alpha ∧
        (∀ r (hr : r < k), gsSqQ Bf r hr ≤ fpParams32.M_sq_0) ∧
        (∀ y : Nat → Int, (∃ t < k, y t ≠ 0) → fpRho FP_P MUf Df 0 k bestX ≤ fpRho FP_P MUf Df 0 k y)) ∧
      (∀ c (hc : c < k), getS sf (L.initial.outBase + 8 * (c * outL)) outL = ∑ u : Fin k, bestX u.val * Bf u ⟨c, hc⟩) := by
  let elay := L.initial
  let p := fpParams32
  have hsb_lt := elay.sb_lt_pow64
  have hk1 := elay.hk1
  have hhdr := elay.hdr_ok
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs104r := hhdr.toRead.word (show 13 < 32 by decide)
  have hs120r := hhdr.toRead.word (show 15 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := elay.hkN; have := p.hN_lt; omega
  have hLB_lt60 : FP_L_B < 2 ^ 60 := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega
  have houtL_lt60 : outL < 2 ^ 60 := by have := elay.houtL_lt; omega
  have hslot20_ok : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
  -- 1. Prologue
  obtain ⟨u0, ru0, hpcu0, hregs_u0, hmem_u0, h64_u0, h96_u0, h104_u0, h112_u0, h120_u0, htone_u0⟩ :=
    sv_prologue elay.toFPLayout p hpc hx10 hx11 hx12 hx13 hx14 hx15 hx2
  -- 2. Input transpose
  obtain ⟨u1, ru1, hpcu1, hregs_u1, hmem_u1, hB0_u1⟩ := sv_in_i_loop elay.toFPLayout p B0 k 0 u0 (by omega)
    hpcu0 hregs_u0 h64_u0 h96_u0 h112_u0
    (fun r u hr hu => by
      have hlt_sb : elay.inBase + 8 + 8 * ((k * u + r) * inL) + 8 * inL ≤ elay.sb := by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2; have := elay.hin_sb; omega
      have hok_ru := elay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) (by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2; exact h2)
      rw [hmem_u0.getS_eq hok_ru.lt_pow64 (fun w hw h => by
        rcases h with h|h|h|h|h|h
        · omega
        · omega
        · omega
        · omega
        · omega
        · unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; omega)]
      exact hin_mem r u hr hu)
    (fun r c hr hc => by omega)
  have h104_u1 : rdW u1 (elay.sb + 104) = BitVec.ofNat 64 outL := by
    rw [hmem_u1 _ (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega), h104_u0]
  have h120_u1 : rdW u1 (elay.sb + 120) = BitVec.ofNat 64 elay.outBase := by
    rw [hmem_u1 _ (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega), h120_u0]
  have htone_u1 : getS u1 (elay.slot 20) FP_L_W = 1 := by
    rw [hmem_u1.getS_eq hslot20_ok.lt_pow64 (fun w hw h => by
      rcases h with h|h|h
      · simp only [FPLayout.slot, FPLayout.tb] at h; omega
      · simp only [FPLayout.slot, FPLayout.tb] at h; omega
      · unfold InRange at h; simp only [FPLayout.slot, FPLayout.bBase] at h; omega), htone_u0]
  -- 3. 1882..1883: ADDI x5 x0 1; BGE x5 x8 360 (1973 = lbl_sv_out_k1)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_li_nat_ex (regions := regions) (idx := 1882) (rd := .x5) (rd_nat := 1)
    (by omega) hpcu1 dec_1882 (by decide) (by decide) (by decide)
  have hx8_u2 : u2.getReg .x8 = BitVec.ofNat 64 k := (hru2 .x8 (by decide)).trans hregs_u1.hx8
  have hregs_u2 : FPRegs elay.toFPLayout u2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hru2 r hne5) hregs_u1
  -- Merge k = 1 and k ≥ 2 into vH at lbl_sv_halt (1978)
  have hto_halt : ∃ (vH : State) (Bf : Fin k → Fin k → Int) (bestX : Nat → Int),
      GuardedRunsLe regions u2 vH
        (cyBKZMiddle k + 2 +
          (k * cyRecC k outL + 2) + (20 + (7 + 9 * max FP_L_B outL)))
        (cyBKZMiddle k + 2 +
          (k * cyRecC k outL + 2) + (20 + (7 + 9 * max FP_L_B outL))) ∧
      vH.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_halt) ∧
      SameRowLat Bf B0 ∧
      (∃ t < k, bestX t ≠ 0) ∧
      (k = 1 → bestX 0 = 1) ∧
      (2 ≤ k → ∃ (MUf : Nat → Nat → Int) (Df : Nat → Int),
        FPCholeskyInv Bf MUf Df k FP_P fpParams32.alpha ∧
        (∀ r (hr : r < k), gsSqQ Bf r hr ≤ fpParams32.M_sq_0) ∧
        (∀ y : Nat → Int, (∃ t < k, y t ≠ 0) → fpRho FP_P MUf Df 0 k bestX ≤ fpRho FP_P MUf Df 0 k y)) ∧
      (∀ c (hc : c < k), getS vH (elay.outBase + 8 * (c * outL)) outL = ∑ u : Fin k, bestX u.val * Bf u ⟨c, hc⟩) := by
    by_cases hk2 : 2 ≤ k
    · -- k ≥ 2: 1883 BGE not taken -> 1884 JAL fplll_run -> 1885..1887 JAL fp_enum_block -> 1888 SD -> sv_rec_c
      obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 1883) (target := 1884) (by omega) hpcu2 dec_1883
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_u2, hx8_u2, bv64_bge_false_of_lt (i := 1) (L := k) (by omega) hk_lt63, hpcu2, pc_add4]; rfl)
      have hm31 := hmu3.trans hmu2
      have reg3 := FPRegs.of_sregs (fun r _ => hru3 r) hregs_u2
      obtain ⟨v5,Bf,MUf,Df,bestX,rv5,hpcv5,data5,hlatf,hptrs_v5,hbx_v5,hnz_bx,hmin_bx⟩ :=
        run_bkz_middle L hk2 hdet0 hrows0 (hphi0 hk2) (hphi_gs hk2) hpcu3 reg3
          (by rw [getS_of_mem_eq hm31]; exact htone_u1)
          (fun r c hr hc => by rw [getS_of_mem_eq hm31]; exact hB0_u1 r c hr hc)
          (by rw [rdW_of_mem_eq hm31]; exact h104_u1) (by rw [rdW_of_mem_eq hm31]; exact h120_u1)
      obtain ⟨v6,rv6,hpcv6,hwr_v6,hfr_v6,hrv6⟩ := step_sd_ex (regions:=regions) (s:=v5)
        (idx:=1888) (addr:=L.elay.sb+64) (by decide) hpcv5 dec_1888
        (by rw [data5.regs.hx21]; exact bv64_add_sext12_nat (by decide)) hs64w.1 hs64w.2.1 hs64w.2.2
      have hrec_b := hrec_fit Bf MUf Df bestX hk2 hlatf data5.chol data5.gs data5.rows hnz_bx hmin_bx
      have hge_eb : L.elay.slot 20+8*FP_L_W≤L.elay.eb := by
        simp only [EnumLayout.eb,FPLayout.sbEnd,FPLayout.muBase,FPLayout.muRowBase,FPLayout.rBase,
          FPLayout.dBase,FPLayout.btmpBase,FPLayout.bBase,FPLayout.slot]; omega
      obtain ⟨vH,rvH,hpcH,_,houtH⟩ := sv_rec_c_loop L.elay p Bf bestX hk_q hrec_b.1 hrec_b.2.1 hrec_b.2.2.1 hrec_b.2.2.2
        k 0 v6 (by omega) hpcv6 (FPRegs.of_sregs (fun r _ => hrv6 r) data5.regs)
        (by rw [hwr_v6,getReg_x0])
        (by rw [hfr_v6 _ (by have := L.elay.sb_lt_pow64; omega) (by omega),data5.outL_mem])
        (by rw [hfr_v6 _ (by have := L.elay.sb_lt_pow64; omega) (by omega),data5.outBase_mem])
        (by rw [hfr_v6 _ (by have := L.elay.sb_lt_pow64; omega) (by omega),hptrs_v5.heb])
        (by rw [hfr_v6 _ (by have := L.elay.ehdr_ok.lt_pow64; omega) (by simp only [FPLayout.slot,FPLayout.tb] at hge_eb; omega),hptrs_v5.hpbx])
        (fun u hu => by rw [hfr_v6 _ (by have := L.elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega)
          (by simp only [EnumLayout.bestXAddr,EnumLayout.bestXBase,EnumLayout.xBase,FPLayout.slot,FPLayout.tb] at hge_eb ⊢; omega),hbx_v5 u hu])
        (fun u j hu hj => by rw [getS_congr (s:=v5) (s':=v6) (fun w hw =>
          hfr_v6 _ (by have := (L.elay.bAddr_ok hu hj).lt_pow64; omega) (by simp only [FPLayout.bAddr,FPLayout.bBase,FPLayout.tb]; omega)),data5.bmem u j hu hj])
        (fun t ht => by omega)
      have hr := (((GuardedRunsLe.of_exact ru3).thenDo rv5).thenDo (GuardedRunsLe.of_exact rv6)).thenDo rvH
      exact ⟨vH,Bf,bestX,hr.mono (by omega) (by omega),hpcH,hlatf,hnz_bx,fun _ => by omega,
        fun _ => ⟨MUf,Df,data5.chol,data5.gs,hmin_bx⟩,houtH⟩
    · -- k = 1: 1883 BGE taken -> 1973..1977 sv_out_k1 -> 1978 lbl_sv_halt
      have hk_eq1 : k = 1 := by omega
      obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 1883) (target := 1973) (by omega) hpcu2 dec_1883
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]
            rw [hx5_u2, hx8_u2, bv64_bge_true_of_ge (i := 1) (L := k) (by omega) (by omega), hpcu2]
            simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
            exact congrArg u2.setPC (pc_branch_fwd (idx := 1883) (off := 360) (target := 1973) (by decide) (by omega)))
      have hregs_u3 : FPRegs elay.toFPLayout u3 := FPRegs.of_sregs (fun r _ => hru3 r) hregs_u2
      have hmu3_u1 : u3.mem = u1.mem := hmu3.trans hmu2
      -- 1973..1977: bi_sext(outBase, bBase, FP_L_B, outL) -> 1978
      obtain ⟨w1, rw1, hpcw1, hmw1, hx10_w1, hrw1⟩ := step_ld_ex (regions := regions) (s := u3)
        (idx := 1973) (addr := elay.sb + 120) (by omega) hpcu3 dec_1973
        (by rw [hregs_u3.hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
        hs120r.1 hs120r.2.1 hs120r.2.2 (by decide)
      have hx10_w1' : w1.getReg .x10 = BitVec.ofNat 64 elay.outBase :=
        hx10_w1.trans (by rw [rdW_of_mem_eq hmu3_u1, h120_u1])
      obtain ⟨w2, rw2, hpcw2, hmw2, hx11_w2, hrw2⟩ := step_addi_nat_ex (regions := regions) (idx := 1974) (rd := .x11) (off := 0)
        (by omega) hpcw1 dec_1974 ((hrw1 .x19 (by decide)).trans hregs_u3.hx19) (by decide) (by decide) (by decide)
      obtain ⟨w3, rw3, hpcw3, hmw3, hx12_w3, hrw3⟩ := step_li_nat_ex (regions := regions) (idx := 1975) (rd := .x12) (rd_nat := FP_L_B)
        (by omega) hpcw2 dec_1975 (by decide) (by decide) (by decide)
      obtain ⟨w4, rw4, hpcw4, hmw4, hx13_w4, hrw4⟩ := step_ld_ex (regions := regions) (s := w3)
        (idx := 1976) (addr := elay.sb + 104) (by omega) hpcw3 dec_1976
        (by rw [(hrw3 .x21 (by decide)).trans ((hrw2 .x21 (by decide)).trans ((hrw1 .x21 (by decide)).trans hregs_u3.hx21)),
                show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
        hs104r.1 hs104r.2.1 hs104r.2.2 (by decide)
      have hx13_w4' : w4.getReg .x13 = BitVec.ofNat 64 outL :=
        hx13_w4.trans (by rw [rdW_of_mem_eq (hmw3.trans (hmw2.trans (hmw1.trans hmu3_u1))), h104_u1])
      obtain ⟨w5, rw5, hpcw5, hmw5, hx1_w5, hrw5⟩ := step_jal_ex (regions := regions) (s := w4)
        (idx := 1977) (target := lbl_bi_sext) (by omega) hpcw4 dec_1977
        (pc_jal_bwd (off := 2092336) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext])) (by decide)
      have hmw5_u1 : w5.mem = u1.mem := hmw5.trans (hmw4.trans (hmw3.trans (hmw2.trans (hmw1.trans hmu3_u1))))
      have hout0_ok : BufOk regions elay.outBase outL true := by
        simpa using elay.hout_ok.sub (off := 0) (n := outL) (by rw [hk_eq1, one_mul]; omega)
      have hb00_ok := (elay.bAddr_ok (r := 0) (c := 0) (by omega) (by omega)).toRead
      have hout_lt_b : elay.outBase + 8 * outL ≤ elay.bAddr 0 0 := by
        have h1 : outL ≤ k * outL := by rw [hk_eq1, one_mul]
        have := elay.hout_sb; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega
      obtain ⟨vH, rvH, hpcH, _, _, _, hsext_le, hsext_lt⟩ := run_bi_sext (regions := regions) (s := w5)
        (dst := elay.outBase) (src := elay.bAddr 0 0) (Ls := FP_L_B) (Ld := outL) (ret := 1978)
        hout0_ok hb00_ok (Or.inr (Or.inl hout_lt_b)) p.hLB_pos elay.houtL1 hLB_lt60 houtL_lt60 (by omega) hpcw5 hx1_w5
        ((hrw5 .x10 (by decide)).trans ((hrw4 .x10 (by decide)).trans ((hrw3 .x10 (by decide)).trans ((hrw2 .x10 (by decide)).trans hx10_w1'))))
        (((hrw5 .x11 (by decide)).trans ((hrw4 .x11 (by decide)).trans ((hrw3 .x11 (by decide)).trans hx11_w2))).trans (by simp [FPLayout.bAddr]))
        ((hrw5 .x12 (by decide)).trans ((hrw4 .x12 (by decide)).trans hx12_w3))
        ((hrw5 .x13 (by decide)).trans hx13_w4')
      have hout_val : getS vH elay.outBase outL = B0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
        have hsrc : getS w5 (elay.bAddr 0 0) FP_L_B = B0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
          rw [getS_of_mem_eq hmw5_u1]; exact hB0_u1 0 0 (by omega) (by omega)
        by_cases hle : FP_L_B ≤ outL
        · rw [hsext_le hle, hsrc]
        · rw [hsext_lt (by omega) (by rw [hsrc]; exact (hout_k1 hk_eq1).1) (by rw [hsrc]; exact (hout_k1 hk_eq1).2), hsrc]
      have hrun_k1 := ((((((GuardedRunsLe.of_exact ru3).thenDo (GuardedRunsLe.of_exact rw1)).thenDo (GuardedRunsLe.of_exact rw2)).thenDo
        (GuardedRunsLe.of_exact rw3)).thenDo (GuardedRunsLe.of_exact rw4)).thenDo (GuardedRunsLe.of_exact rw5)).thenDo rvH
      refine ⟨vH, B0, fun t => if t = 0 then 1 else 0,
        hrun_k1.mono (by omega) (by omega), hpcH, sameRowLat_refl B0, ⟨0, by omega, by simp⟩, fun _ => rfl,
        fun h => by omega, fun c hc => ?_⟩
      have hc0 : c = 0 := by omega
      subst hc0
      have hsum1 : (∑ u : Fin k, (if u.val = 0 then (1 : Int) else 0) * B0 u ⟨0, hc⟩) = B0 ⟨0, hc⟩ ⟨0, hc⟩ := by
        rw [Finset.sum_eq_single ⟨0, hc⟩]
        · simp
        · intro b _ hb; have hne : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [zero_mul, mul_zero, add_zero, hsum1]; exact hout_val
  -- 4. 1978..1980: sv_halt -> x5 := 1; x10 := 0; ECALL
  obtain ⟨vH, Bf, bestX, rH, hpcH, hlatf, hnzf, hk1_bx, hminf, houtH⟩ := hto_halt
  obtain ⟨z1, rz1, hpcz1, hmz1, hx5_z1, hrz1⟩ := step_li_nat_ex (regions := regions) (idx := 1978) (rd := .x5) (rd_nat := 1)
    (by omega) hpcH dec_1978 (by decide) (by decide) (by decide)
  obtain ⟨sf, rz2, hpcsf, hmsf, hx10_sf, hrz2⟩ := step_li_nat_ex (regions := regions) (idx := 1979) (rd := .x10) (rd_nat := 0)
    (by omega) hpcz1 dec_1979 (by decide) (by decide) (by decide)
  have hfetch : fetch image sf = some (.base .ECALL) :=
    fetch_of_code image sf 1980 (.base .ECALL) (by omega) hpcsf dec_1980
  have hr_all := (((ru0.thenDo ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo rH).thenDo
    ((GuardedRunsLe.of_exact rz1).thenDo (GuardedRunsLe.of_exact rz2))
  exact ⟨sf, Bf, bestX, hr_all.mono (by unfold cyBKZSVP cyBKZMiddle at *; omega) (by unfold cyBKZSVP cyBKZMiddle at *; omega),
    hfetch, (hrz2 .x5 (by decide)).trans hx5_z1, hx10_sf, hlatf, hnzf, hk1_bx, hminf,
    fun c hc => by rw [getS_of_mem_eq (hmsf.trans hmz1)]; exact houtH c hc⟩

#print axioms run_bkz_svp_main
end HermiteSVP.Gen
