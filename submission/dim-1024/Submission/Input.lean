import Submission.GenFPLLLSteps

section Submission_GenFPEnumInit

/-!
# Verified `fp_enum_block` Initialization (`1321..1424` → `en_fresh` 1425)

100% parameter-invariant across all Layer 2 tracks (`dim-32..dim-1024`):
1. `run_en_init_hdr` (`1321..1356`): computes `eb = sbEnd`, writes `sb + 240 = eb`,
   saves `ra`, `a`, `b`, `q`, `0`, all 8 enum array pointers, `bestX[0] := 1`, `x29 := 1`.
2. `run_en_init_bx` (`1357..1365`): zeroes `bestX[1..q-1]`.
3. `run_en_init_rem0a` (`1366..1392`): `T_Q = floor(1001 * D[a] / 1000)`.
4. `run_en_init_rem0b` (`1393..1424`): `rem0 = bestRem = rem[q] = fpRem0 (D a)`,
   `cur_r = q - 1`, `nz[q - 1] = 0`, falls into `en_fresh (1425)`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def cyEnInit (q : Nat) : Nat :=
  220 + 12 * q + (7 + 9 * (2 * FP_L_W)) + (4 + 15 * (2 * FP_L_W)) +
  (5 + 6 * FP_L_W) + (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)) +
  (4 + 15 * FP_L_W) + 2 * (4 + 9 * FP_L_W)

private theorem getU_of_mem_eq_init {s s' : State} (h : s'.mem = s.mem) (ptr L : Nat) :
    getU s' ptr L = getU s ptr L :=
  getU_eq_of_rdW_eq fun t _ => rdW_of_mem_eq h (ptr + 8 * t)

private theorem getU_trunc_eq_init {s : State} {ptr L M : Nat}
    (hML : M ≤ L) (hnn : 0 ≤ getS s ptr L) (hlt : getS s ptr L < 2 ^ (64 * M)) :
    getU s ptr M = (getS s ptr L).toNat := by
  have hU_eq : (getU s ptr L : Int) = getS s ptr L := by
    unfold getS at hnn ⊢; dsimp only at hnn ⊢
    split_ifs at hnn ⊢ with h
    · rfl
    · have := getU_lt s ptr L; omega
  have hU_lt : getU s ptr L < 2 ^ (64 * M) := by
    have h1 : (getU s ptr L : Int) < (2 ^ (64 * M) : Nat) := by simpa [hU_eq] using hlt
    exact Int.ofNat_lt.mp h1
  have hsp := getU_split s ptr M (L - M)
  rw [Nat.add_sub_of_le hML] at hsp
  have hhi0 : getU s (ptr + 8 * M) (L - M) = 0 := by
    by_contra hne
    have hge : 1 ≤ getU s (ptr + 8 * M) (L - M) := Nat.pos_of_ne_zero hne
    have : 2 ^ (64 * M) ≤ 2 ^ (64 * M) * getU s (ptr + 8 * M) (L - M) :=
      Nat.le_mul_of_pos_right _ hge
    omega
  rw [hhi0, mul_zero, add_zero] at hsp
  omega

private theorem getS_ediv_of_fdiv_init {a b q : Int} (hb : 0 < b)
    (h1 : b * q ≤ a) (h2 : a < b * (q + 1)) : q = a / b := by
  have hm := Int.mul_ediv_add_emod a b
  have hnn := Int.emod_nonneg a hb.ne'
  have hlt := Int.emod_lt_of_pos a hb
  nlinarith

private theorem cdivMod_to_enumScratch_init {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (hLW : 0 < FP_L_W) {a : Nat}
    (h : CdivMod (elay.slot 4) FP_L_W elay.sb elay.tb a) : EnumScratchMod elay a := by
  unfold CdivMod SdivHdr InRange at h
  unfold EnumScratchMod InRange
  simp only [FPLayout.slot, FPLayout.tb] at h ⊢
  rcases h with h|h|(h|h|h)|h|h|h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- Part 1a (`1321..1338`): computes `eb`, saves `sb+240=eb`, `eb+0=ra`, `a`, `b`, `q`, `0`, `xBase`, `bestXBase`. -/
private theorem run_en_init_hdr1 {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b ret : Nat} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k) (_hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b) :
    ∃ sf : State, GuardedRunsLe regions s sf 22 22 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1339) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb (elay.eb + 80)) ∧
      sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
      sf.getReg .x7 = BitVec.ofNat 64 elay.bestXBase ∧
      sf.getReg .x28 = BitVec.ofNat 64 (8 * FP_MAX_Q) ∧
      rdW sf (elay.sb + 240) = BitVec.ofNat 64 elay.eb ∧
      rdW sf (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (elay.eb + 8) = BitVec.ofNat 64 a ∧
      rdW sf (elay.eb + 16) = BitVec.ofNat 64 b ∧
      rdW sf (elay.eb + 48) = BitVec.ofNat 64 (b - a) ∧
      rdW sf (elay.eb + 64) = BitVec.ofNat 64 elay.xBase ∧
      rdW sf (elay.eb + 72) = BitVec.ofNat 64 elay.bestXBase := by
  have hk_lt : k ≤ FP_N := elay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hs240 := elay.hdr_ok.word (show 30 < 32 by decide)
  have he0 := elay.ehdr_ok.word (show 0 < 16 by decide)
  have he1 := elay.ehdr_ok.word (show 1 < 16 by decide)
  have he2 := elay.ehdr_ok.word (show 2 < 16 by decide)
  have he5 := elay.ehdr_ok.word (show 5 < 16 by decide)
  have he6 := elay.ehdr_ok.word (show 6 < 16 by decide)
  have he8 := elay.ehdr_ok.word (show 8 < 16 by decide)
  have he9 := elay.ehdr_ok.word (show 9 < 16 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_addi_neg1_ex (regions := regions) (idx := 1321) (rd := .x5)
    (by omega) hpc dec_1321 hregs.hx8 (by omega) (by omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_mul_nat_ex (regions := regions) (idx := 1322) (rd := .x5)
    (by omega) hpc1 dec_1322 ((hr1 .x8 (by decide)).trans hregs.hx8) hx5_1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_srli1_nat_ex (regions := regions) (idx := 1323) (rd := .x5)
    (by omega) hpc2 dec_1323 hx5_2 (by
      have h1 : k * (k - 1) ≤ FP_N * FP_N := Nat.mul_le_mul hk_lt (by omega)
      have h2 : FP_N * FP_N < 2 ^ 64 := by decide
      omega) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_li_nat_ex (regions := regions) (idx := 1324) (rd := .x6) (rd_nat := 8 * FP_L_MU)
    (by omega) hpc3 dec_1324 (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_mul_nat_ex (regions := regions) (idx := 1325) (rd := .x5)
    (by omega) hpc4 dec_1325 ((hr4 .x5 (by decide)).trans hx5_3) hx6_4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_add_nat_ex (regions := regions) (idx := 1326) (rd := .x5)
    (by omega) hpc5 dec_1326
    ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
      ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26)))))
    hx5_5 (by decide)
  have hx5_6v : s6.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_6
  have hregs6 : FPRegs elay.toFPLayout s6 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg hne.1).trans ((hr5 reg hne.1).trans ((hr4 reg hne.2).trans
        ((hr3 reg hne.1).trans ((hr2 reg hne.1).trans (hr1 reg hne.1)))))) hregs
  have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  -- 1327..1333: store eb, ra, a, b, q, 0
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
    (idx := 1327) (addr := elay.sb + 240) (by omega) hpc6 dec_1327
    (by rw [hregs6.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7)
    (idx := 1328) (addr := elay.eb + 0) (by omega) hpc7 dec_1328
    (by rw [(hr7 .x5).trans hx5_6v, sext12_zero, BitVec.add_zero]; rfl) he0.1 he0.2.1 he0.2.2
  obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8)
    (idx := 1329) (addr := elay.eb + 8) (by omega) hpc8 dec_1329
    (by rw [(hr8 .x5).trans ((hr7 .x5).trans hx5_6v), show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    he1.1 he1.2.1 he1.2.2
  obtain ⟨s10, r10, hpc10, hwr10, hfr10, hr10⟩ := step_sd_ex (regions := regions) (s := s9)
    (idx := 1330) (addr := elay.eb + 16) (by omega) hpc9 dec_1330
    (by rw [(hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans hx5_6v)), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    he2.1 he2.2.1 he2.2.2
  have hx10_10 : s10.getReg .x10 = BitVec.ofNat 64 a :=
    (hr10 .x10).trans ((hr9 .x10).trans ((hr8 .x10).trans ((hr7 .x10).trans ((hr6 .x10 (by decide)).trans
      ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
        ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))))))))
  have hx11_10 : s10.getReg .x11 = BitVec.ofNat 64 b :=
    (hr10 .x11).trans ((hr9 .x11).trans ((hr8 .x11).trans ((hr7 .x11).trans ((hr6 .x11 (by decide)).trans
      ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans
        ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)))))))))
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10)
    (idx := 1331) (rd := .x6) (val := BitVec.ofNat 64 (b - a)) (by omega) hpc10 dec_1331
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx11_10, hx10_10]
        refine congrArg (fun v => (s10.setReg .x6 v).setPC (s10.pc + 4)) ?_
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show b - a < 2 ^ 64 by omega)]
        rw [show 2 ^ 64 - a + b = (b - a) + 2 ^ 64 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show b - a < 2 ^ 64 by omega)]) (by decide)
  have hx5_11 : s11.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr11 .x5 (by decide)).trans ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans hx5_6v))))
  obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (s := s11)
    (idx := 1332) (addr := elay.eb + 48) (by omega) hpc11 dec_1332
    (by rw [hx5_11, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    he6.1 he6.2.1 he6.2.2
  obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
    (idx := 1333) (addr := elay.eb + 40) (by omega) hpc12 dec_1333
    (by rw [(hr12 .x5).trans hx5_11, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
    he5.1 he5.2.1 he5.2.2
  have hx5_13 : s13.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr13 .x5).trans ((hr12 .x5).trans hx5_11)
  have hregs13 : FPRegs elay.toFPLayout s13 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne6 : reg ≠ .x6 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 reg).trans ((hr12 reg).trans ((hr11 reg hne6).trans ((hr10 reg).trans ((hr9 reg).trans ((hr8 reg).trans (hr7 reg))))))) hregs6
  -- 1334..1352: compute & store 8 array pointers
  obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_addi_nat_ex (idx := 1334) (rd := .x7) (off := 128)
    (by omega) hpc13 dec_1334 hx5_13 (by decide) (by decide) (by decide)
  obtain ⟨s15, r15, hpc15, hwr15, hfr15, hr15⟩ := step_sd_ex (regions := regions) (s := s14)
    (idx := 1335) (addr := elay.eb + 64) (by omega) hpc14 dec_1335
    (by rw [(hr14 .x5 (by decide)).trans hx5_13, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he8.1 he8.2.1 he8.2.2
  obtain ⟨s16, r16, hpc16, hm16, hx28_16, hr16⟩ := step_li_nat_ex (idx := 1336) (rd := .x28) (rd_nat := 8 * FP_MAX_Q)
    (by omega) hpc15 dec_1336 (by decide) (by decide) (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx7_17, hr17⟩ := step_add_nat_ex (idx := 1337) (rd := .x7)
    (by omega) hpc16 dec_1337 ((hr16 .x7 (by decide)).trans ((hr15 .x7).trans hx7_14)) hx28_16 (by decide)
  obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (regions := regions) (s := s17)
    (idx := 1338) (addr := elay.eb + 72) (by omega) hpc17 dec_1338
    (by rw [(hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans ((hr15 .x5).trans ((hr14 .x5 (by decide)).trans hx5_13))),
            show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    he9.1 he9.2.1 he9.2.2
  have hx5_18 : s18.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr18 .x5).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans ((hr15 .x5).trans ((hr14 .x5 (by decide)).trans hx5_13))))
  have hx28_18 : s18.getReg .x28 = BitVec.ofNat 64 (8 * FP_MAX_Q) :=
    (hr18 .x28).trans ((hr17 .x28 (by decide)).trans hx28_16)
  have hregs18 : FPRegs elay.toFPLayout s18 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x28 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr18 reg).trans ((hr17 reg hne.1).trans ((hr16 reg hne.2).trans ((hr15 reg).trans (hr14 reg hne.1))))) hregs13
  have hge_eb : elay.sb + 240 < elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  have hmem18 : MemExcept s s18 (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb (elay.eb + 80)) := by
    intro addr ha hnot
    have hnot_eb : ¬(elay.eb ≤ addr ∧ addr < elay.eb + 80) := fun h => hnot (Or.inr h)
    have hne_s : addr ≠ elay.sb + 240 := fun h => hnot (Or.inl h)
    have hne_off : ∀ off : Nat, off < 80 → addr ≠ elay.eb + off := fun off hoff heq => hnot_eb ⟨by omega, by omega⟩
    rw [hfr18 addr ha (hne_off 72 (by decide)), rdW_of_mem_eq (hm17.trans hm16),
        hfr15 addr ha (hne_off 64 (by decide)), rdW_of_mem_eq hm14,
        hfr13 addr ha (hne_off 40 (by decide)), hfr12 addr ha (hne_off 48 (by decide)), rdW_of_mem_eq hm11,
        hfr10 addr ha (hne_off 16 (by decide)), hfr9 addr ha (hne_off 8 (by decide)),
        hfr8 addr ha (hne_off 0 (by decide)), hfr7 addr ha hne_s, rdW_of_mem_eq hm6_s]
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hlt_s := elay.hdr_ok.lt_pow64
  have hr_a := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
  have hr_b := ((((((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
    (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)
  have hr_c := ((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
    (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)
  refine ⟨s18, ((hr_a.thenDo hr_b).thenDo hr_c).mono (by decide) (by simp only [instructionCycles]; decide),
    hpc18, hregs18, hmem18, hx5_18, (hr18 .x7).trans hx7_17, hx28_18, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hfr15 _ (by omega) (by omega), rdW_of_mem_eq hm14,
        hfr13 _ (by omega) (by omega), hfr12 _ (by omega) (by omega), rdW_of_mem_eq hm11,
        hfr10 _ (by omega) (by omega), hfr9 _ (by omega) (by omega), hfr8 _ (by omega) (by omega), hwr7, hx5_6v]
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hfr15 _ (by omega) (by omega), rdW_of_mem_eq hm14,
        hfr13 _ (by omega) (by omega), hfr12 _ (by omega) (by omega), rdW_of_mem_eq hm11,
        hfr10 _ (by omega) (by omega), hfr9 _ (by omega) (by omega), hwr8,
        (hr7 .x1).trans ((hr6 .x1 (by decide)).trans ((hr5 .x1 (by decide)).trans ((hr4 .x1 (by decide)).trans
          ((hr3 .x1 (by decide)).trans ((hr2 .x1 (by decide)).trans ((hr1 .x1 (by decide)).trans hra))))))]
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hfr15 _ (by omega) (by omega), rdW_of_mem_eq hm14,
        hfr13 _ (by omega) (by omega), hfr12 _ (by omega) (by omega), rdW_of_mem_eq hm11, hfr10 _ (by omega) (by omega), hwr9,
        (hr8 .x10).trans ((hr7 .x10).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans
          ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))))))]
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hfr15 _ (by omega) (by omega), rdW_of_mem_eq hm14,
        hfr13 _ (by omega) (by omega), hfr12 _ (by omega) (by omega), rdW_of_mem_eq hm11, hwr10,
        (hr9 .x11).trans ((hr8 .x11).trans ((hr7 .x11).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans
          ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))))))))]
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hfr15 _ (by omega) (by omega), rdW_of_mem_eq hm14,
        hfr13 _ (by omega) (by omega), hwr12, hx6_11]
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hwr15, hx7_14]
    exact congrArg (BitVec.ofNat 64) rfl
  · rw [hwr18, hx7_17]
    exact congrArg (BitVec.ofNat 64) rfl

/-- Part 1 (`1321..1356`): sets up `eb`, `EnumPtrs`, `eb+0 = ra`, `bestX[0] = 1`, `x29 = 1`. -/
private theorem run_en_init_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b ret : Nat} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b) :
    ∃ sf : State, GuardedRunsLe regions s sf 45 45 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_init_bx) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb elay.enumEnd) ∧
      EnumPtrs elay a b sf ∧
      rdW sf (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (elay.bestXAddr 0) = BitVec.ofInt 64 1 ∧
      sf.getReg .x29 = BitVec.ofNat 64 1 := by
  have he9r := elay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  have he10 := elay.ehdr_ok.word (show 10 < 16 by decide)
  have he11 := elay.ehdr_ok.word (show 11 < 16 by decide)
  have he12 := elay.ehdr_ok.word (show 12 < 16 by decide)
  have he13 := elay.ehdr_ok.word (show 13 < 16 by decide)
  have he14 := elay.ehdr_ok.word (show 14 < 16 by decide)
  have he15 := elay.ehdr_ok.word (show 15 < 16 by decide)
  have hbx0 := elay.bestXArr_ok.word (show 0 < FP_MAX_Q by decide)
  obtain ⟨s18, r_p1, hpc18, hregs18, hmem18, hx5_18, hx7_18, hx28_18,
    heb_18, hra_18, ha_18, hb_18, hq_18, hpx_18, hpbx_18⟩ :=
    run_en_init_hdr1 elay hq_pos hab hret hpc hregs hra hx10 hx11
  obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_add_nat_ex (idx := 1339) (rd := .x7)
    (by omega) hpc18 dec_1339 hx7_18 hx28_18 (by decide)
  obtain ⟨s20, r20, hpc20, hwr20, hfr20, hr20⟩ := step_sd_ex (regions := regions) (s := s19)
    (idx := 1340) (addr := elay.eb + 80) (by omega) hpc19 dec_1340
    (by rw [(hr19 .x5 (by decide)).trans hx5_18, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    he10.1 he10.2.1 he10.2.2
  obtain ⟨s21, r21, hpc21, hm21, hx7_21, hr21⟩ := step_add_nat_ex (idx := 1341) (rd := .x7)
    (by omega) hpc20 dec_1341 ((hr20 .x7).trans hx7_19) ((hr20 .x28).trans ((hr19 .x28 (by decide)).trans hx28_18)) (by decide)
  obtain ⟨s22, r22, hpc22, hwr22, hfr22, hr22⟩ := step_sd_ex (regions := regions) (s := s21)
    (idx := 1342) (addr := elay.eb + 88) (by omega) hpc21 dec_1342
    (by rw [(hr21 .x5 (by decide)).trans ((hr20 .x5).trans ((hr19 .x5 (by decide)).trans hx5_18)),
            show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    he11.1 he11.2.1 he11.2.2
  obtain ⟨s23, r23, hpc23, hm23, hx7_23, hr23⟩ := step_add_nat_ex (idx := 1343) (rd := .x7)
    (by omega) hpc22 dec_1343 ((hr22 .x7).trans hx7_21)
    ((hr22 .x28).trans ((hr21 .x28 (by decide)).trans ((hr20 .x28).trans ((hr19 .x28 (by decide)).trans hx28_18)))) (by decide)
  obtain ⟨s24, r24, hpc24, hwr24, hfr24, hr24⟩ := step_sd_ex (regions := regions) (s := s23)
    (idx := 1344) (addr := elay.eb + 96) (by omega) hpc23 dec_1344
    (by rw [(hr23 .x5 (by decide)).trans ((hr22 .x5).trans ((hr21 .x5 (by decide)).trans ((hr20 .x5).trans ((hr19 .x5 (by decide)).trans hx5_18)))),
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he12.1 he12.2.1 he12.2.2
  have hx5_24 : s24.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr24 .x5).trans ((hr23 .x5 (by decide)).trans ((hr22 .x5).trans ((hr21 .x5 (by decide)).trans ((hr20 .x5).trans ((hr19 .x5 (by decide)).trans hx5_18)))))
  have hregs24 : FPRegs elay.toFPLayout s24 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr24 reg).trans ((hr23 reg hne).trans ((hr22 reg).trans ((hr21 reg hne).trans ((hr20 reg).trans (hr19 reg hne)))))) hregs18
  obtain ⟨s25, r25, hpc25, hm25, hx29_25, hr25⟩ := step_li_nat_ex (idx := 1345) (rd := .x29) (rd_nat := FP_MAX_Q + 1)
    (by omega) hpc24 dec_1345 (by decide) (by decide) (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx29_26, hr26⟩ := step_mul_nat_ex (idx := 1346) (rd := .x29)
    (by omega) hpc25 dec_1346 hx29_25 ((hr25 .x18 (by decide)).trans hregs24.hx18) (by decide)
  obtain ⟨s27, r27, hpc27, hm27, hx7_27, hr27⟩ := step_add_nat_ex (idx := 1347) (rd := .x7)
    (by omega) hpc26 dec_1347 ((hr26 .x7 (by decide)).trans ((hr25 .x7 (by decide)).trans ((hr24 .x7).trans hx7_23))) hx29_26 (by decide)
  obtain ⟨s28, r28, hpc28, hwr28, hfr28, hr28⟩ := step_sd_ex (regions := regions) (s := s27)
    (idx := 1348) (addr := elay.eb + 104) (by omega) hpc27 dec_1348
    (by rw [(hr27 .x5 (by decide)).trans ((hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24)),
            show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    he13.1 he13.2.1 he13.2.2
  have hx18_28 : s28.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hr28 .x18).trans ((hr27 .x18 (by decide)).trans ((hr26 .x18 (by decide)).trans ((hr25 .x18 (by decide)).trans hregs24.hx18)))
  obtain ⟨s29, r29, hpc29, hm29, hx7_29, hr29⟩ := step_add_nat_ex (idx := 1349) (rd := .x7)
    (by omega) hpc28 dec_1349 ((hr28 .x7).trans hx7_27) hx18_28 (by decide)
  obtain ⟨s30, r30, hpc30, hwr30, hfr30, hr30⟩ := step_sd_ex (regions := regions) (s := s29)
    (idx := 1350) (addr := elay.eb + 112) (by omega) hpc29 dec_1350
    (by rw [(hr29 .x5 (by decide)).trans ((hr28 .x5).trans ((hr27 .x5 (by decide)).trans ((hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24)))),
            show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    he14.1 he14.2.1 he14.2.2
  obtain ⟨s31, r31, hpc31, hm31, hx7_31, hr31⟩ := step_add_nat_ex (idx := 1351) (rd := .x7)
    (by omega) hpc30 dec_1351 ((hr30 .x7).trans hx7_29) ((hr30 .x18).trans ((hr29 .x18 (by decide)).trans hx18_28)) (by decide)
  obtain ⟨s32, r32, hpc32, hwr32, hfr32, hr32⟩ := step_sd_ex (regions := regions) (s := s31)
    (idx := 1352) (addr := elay.eb + 120) (by omega) hpc31 dec_1352
    (by rw [(hr31 .x5 (by decide)).trans ((hr30 .x5).trans ((hr29 .x5 (by decide)).trans ((hr28 .x5).trans
            ((hr27 .x5 (by decide)).trans ((hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24)))))),
            show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he15.1 he15.2.1 he15.2.2
  -- 1353..1356: LD x7, 72(eb); bestX[0] := 1; x29 := 1
  obtain ⟨s33, r33, hpc33, hm33, hx7_33, hr33⟩ := step_ld_ex (regions := regions) (s := s32)
    (idx := 1353) (addr := elay.eb + 72) (by omega) hpc32 dec_1353
    (by rw [(hr32 .x5).trans ((hr31 .x5 (by decide)).trans ((hr30 .x5).trans ((hr29 .x5 (by decide)).trans ((hr28 .x5).trans
            ((hr27 .x5 (by decide)).trans ((hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24))))))),
            show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    he9r.1 he9r.2.1 he9r.2.2 (by decide)
  obtain ⟨s34, r34, hpc34, hm34, hx28_34, hr34⟩ := step_li_nat_ex (idx := 1354) (rd := .x28) (rd_nat := 1)
    (by omega) hpc33 dec_1354 (by decide) (by decide) (by decide)
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hbx0_addr : s34.getReg .x7 = BitVec.ofNat 64 elay.bestXBase := by
    rw [(hr34 .x7 (by decide)).trans hx7_33,
        hfr32 _ (by omega) (by omega), rdW_of_mem_eq hm31, hfr30 _ (by omega) (by omega), rdW_of_mem_eq hm29,
        hfr28 _ (by omega) (by omega), rdW_of_mem_eq (hm27.trans (hm26.trans hm25)),
        hfr24 _ (by omega) (by omega), rdW_of_mem_eq hm23, hfr22 _ (by omega) (by omega), rdW_of_mem_eq hm21,
        hfr20 _ (by omega) (by omega), rdW_of_mem_eq hm19, hpbx_18]
  obtain ⟨s35, r35, hpc35, hwr35, hfr35, hr35⟩ := step_sd_ex (regions := regions) (s := s34)
    (idx := 1355) (addr := elay.bestXAddr 0) (by omega) hpc34 dec_1355
    (by rw [hbx0_addr, sext12_zero, BitVec.add_zero]; rfl) hbx0.1 hbx0.2.1 hbx0.2.2
  obtain ⟨s36, r36, hpc36, hm36, hx29_36, hr36⟩ := step_li_nat_ex (idx := 1356) (rd := .x29) (rd_nat := 1)
    (by omega) hpc35 dec_1356 (by decide) (by decide) (by decide)
  have hregs36 : FPRegs elay.toFPLayout s36 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr36 reg hne.2.2).trans ((hr35 reg).trans ((hr34 reg hne.2.1).trans ((hr33 reg hne.1).trans
        ((hr32 reg).trans ((hr31 reg hne.1).trans ((hr30 reg).trans ((hr29 reg hne.1).trans ((hr28 reg).trans
          ((hr27 reg hne.1).trans ((hr26 reg hne.2.2).trans (hr25 reg hne.2.2)))))))))))) hregs24
  have hQ_pos : 0 < FP_MAX_Q := by decide
  have hW_pos : 0 < FP_L_W := by decide
  have hbx_in : elay.eb + 128 ≤ elay.bestXAddr 0 ∧ elay.bestXAddr 0 < elay.enumEnd := by
    simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, EnumLayout.enumEnd,
      EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase]; omega
  have hmem36_18 : MemExcept s18 s36 (fun addr => InRange addr (elay.eb + 80) elay.enumEnd) := by
    intro addr ha hnot
    have hnot_hi : ¬(elay.eb + 80 ≤ addr ∧ addr < elay.enumEnd) := hnot
    have hne_off : ∀ off : Nat, 80 ≤ off → off < 128 → addr ≠ elay.eb + off := fun off h1 h2 heq =>
      hnot_hi ⟨by omega, by simp only [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr,
        EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
        EnumLayout.bestXBase, EnumLayout.xBase]; omega⟩
    rw [rdW_of_mem_eq hm36, hfr35 addr ha (by intro heq; exact hnot_hi ⟨by omega, by omega⟩),
        rdW_of_mem_eq (hm34.trans hm33), hfr32 addr ha (hne_off 120 (by decide) (by decide)), rdW_of_mem_eq hm31,
        hfr30 addr ha (hne_off 112 (by decide) (by decide)), rdW_of_mem_eq hm29,
        hfr28 addr ha (hne_off 104 (by decide) (by decide)), rdW_of_mem_eq (hm27.trans (hm26.trans hm25)),
        hfr24 addr ha (hne_off 96 (by decide) (by decide)), rdW_of_mem_eq hm23,
        hfr22 addr ha (hne_off 88 (by decide) (by decide)), rdW_of_mem_eq hm21,
        hfr20 addr ha (hne_off 80 (by decide) (by decide)), rdW_of_mem_eq hm19]
  have hmem36 : MemExcept s s36 (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb elay.enumEnd) :=
    (hmem18.mono fun addr h => by
      rcases h with h | h
      · exact Or.inl h
      · unfold InRange at h ⊢; exact Or.inr ⟨h.1, by simp only [EnumLayout.enumEnd, EnumLayout.sjBase,
          EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase,
          EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega⟩).trans
      (hmem36_18.mono fun addr h => Or.inr ⟨by unfold InRange at h; omega, h.2⟩)
  have hlt_s := elay.hdr_ok.lt_pow64
  have hge_eb : elay.sb + 240 < elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  have hlt_off : ∀ off : Nat, off < 128 → elay.eb + off < 2 ^ 64 := fun off hoff => by omega
  have hne_off : ∀ a b : Nat, a ≠ b → elay.eb + a ≠ elay.eb + b := fun _ _ h heq => h (Nat.add_left_cancel heq)
  have hfr_up : ∀ off : Nat, off < 128 → rdW s36 (elay.eb + off) = rdW s32 (elay.eb + off) := fun off hoff => by
    rw [rdW_of_mem_eq hm36, hfr35 _ (hlt_off off hoff) (by omega), rdW_of_mem_eq (hm34.trans hm33)]
  have hptrs36 : EnumPtrs elay a b s36 := {
    heb := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans heb_18
    ha := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans ha_18
    hb := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans hb_18
    hq := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans hq_18
    hpx := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans hpx_18
    hpbx := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans hpbx_18
    hphi := by
      rw [hfr_up 80 (by decide),
          hfr32 _ (hlt_off 80 (by decide)) (hne_off 80 120 (by decide)), rdW_of_mem_eq hm31,
          hfr30 _ (hlt_off 80 (by decide)) (hne_off 80 112 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_off 80 (by decide)) (hne_off 80 104 (by decide)), rdW_of_mem_eq (hm27.trans (hm26.trans hm25)),
          hfr24 _ (hlt_off 80 (by decide)) (hne_off 80 96 (by decide)), rdW_of_mem_eq hm23,
          hfr22 _ (hlt_off 80 (by decide)) (hne_off 80 88 (by decide)), rdW_of_mem_eq hm21,
          hwr20, hx7_19]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.hiBase])
    hpnz := by
      rw [hfr_up 88 (by decide),
          hfr32 _ (hlt_off 88 (by decide)) (hne_off 88 120 (by decide)), rdW_of_mem_eq hm31,
          hfr30 _ (hlt_off 88 (by decide)) (hne_off 88 112 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_off 88 (by decide)) (hne_off 88 104 (by decide)), rdW_of_mem_eq (hm27.trans (hm26.trans hm25)),
          hfr24 _ (hlt_off 88 (by decide)) (hne_off 88 96 (by decide)), rdW_of_mem_eq hm23,
          hwr22, hx7_21]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.nzBase, EnumLayout.hiBase])
    hprem := by
      rw [hfr_up 96 (by decide),
          hfr32 _ (hlt_off 96 (by decide)) (hne_off 96 120 (by decide)), rdW_of_mem_eq hm31,
          hfr30 _ (hlt_off 96 (by decide)) (hne_off 96 112 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_off 96 (by decide)) (hne_off 96 104 (by decide)), rdW_of_mem_eq (hm27.trans (hm26.trans hm25)),
          hwr24, hx7_23]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase])
    hpbr := by
      rw [hfr_up 104 (by decide),
          hfr32 _ (hlt_off 104 (by decide)) (hne_off 104 120 (by decide)), rdW_of_mem_eq hm31,
          hfr30 _ (hlt_off 104 (by decide)) (hne_off 104 112 (by decide)), rdW_of_mem_eq hm29,
          hwr28, hx7_27]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase])
    hpr0 := by
      rw [hfr_up 112 (by decide),
          hfr32 _ (hlt_off 112 (by decide)) (hne_off 112 120 (by decide)), rdW_of_mem_eq hm31,
          hwr30, hx7_29]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase])
    hpsj := by
      rw [hfr_up 120 (by decide), hwr32, hx7_31]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase])
  }
  have hra36 : rdW s36 (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans hra_18
  have hbx0_36 : rdW s36 (elay.bestXAddr 0) = BitVec.ofInt 64 1 := by
    rw [rdW_of_mem_eq hm36, hwr35, hx28_34]; decide
  have hr_c2 := (((((GuardedRunsLe.of_exact r19).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo
    (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)
  have hr_d := (((((((((((GuardedRunsLe.of_exact r25).thenDo (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo
    (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo
    (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)).thenDo
    (GuardedRunsLe.of_exact r34)).thenDo ((GuardedRunsLe.of_exact r35).thenDo (GuardedRunsLe.of_exact r36)))
  exact ⟨s36, ((r_p1.thenDo hr_c2).thenDo hr_d).mono (by decide) (by decide),
    hpc36, hregs36, hmem36, hptrs36, hra36, hbx0_36, hx29_36⟩

/-- Part 2 (`1357..1365`): zeroes `bestX[i..q-1]`. -/
private theorem run_en_init_bx {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat}
    (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60) :
    ∀ (cnt i : Nat) (s : State),
      i + cnt = b - a →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_init_bx) →
      FPRegs elay.toFPLayout s →
      EnumPtrs elay a b s →
      s.getReg .x29 = BitVec.ofNat 64 i →
      ∃ sf : State, GuardedRunsLe regions s sf (3 + 9 * cnt) (3 + 9 * cnt) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_init_rem0) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s sf (fun addr => InRange addr (elay.bestXAddr i) (elay.bestXAddr (b - a))) ∧
        (∀ t, i ≤ t → t < b - a → rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 0) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he72 := elay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  intro cnt
  induction cnt with
  | zero =>
    intro i s hsum hpc hregs hptrs hx29
    have hi : i = b - a := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1357) (addr := elay.sb + 240) (by omega) hpc dec_1357
      (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240.1 hs240.2.1 hs240.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1358) (addr := elay.eb + 48) (by omega) hpc1 dec_1358
      (by rw [hx5_1, hptrs.heb, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      he48.1 he48.2.1 he48.2.2 (by decide)
    have hbge := bv64_bge_true_of_ge (i := i) (L := b - a) (by omega) (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1359) (target := lbl_en_init_rem0) (by omega) hpc2 dec_1359
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [(hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29),
              hx6_2, rdW_of_mem_eq hm1, hptrs.hq, hbge]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc2]
          exact congrArg s2.setPC (pc_branch_fwd (idx := 1359) (off := 28) (target := 1366) (by decide) (by omega)))
    exact ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono
      (by omega) (by omega), hpc3,
      FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x6 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr3 reg).trans ((hr2 reg hne.2).trans (hr1 reg hne.1))) hregs,
      MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _, fun _ h1 h2 => by omega⟩
  | succ m ih =>
    intro i s hsum hpc hregs hptrs hx29
    have hi_lt : i < b - a := by omega
    have hbxi := elay.bestXArr_ok.word (show i < FP_MAX_Q by omega)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1357) (addr := elay.sb + 240) (by omega) hpc dec_1357
      (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1358) (addr := elay.eb + 48) (by omega) hpc1 dec_1358
      (by rw [hx5_1v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      he48.1 he48.2.1 he48.2.2 (by decide)
    have hlt := bv64_bge_false_of_lt (i := i) (L := b - a) hi_lt (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1359) (target := 1360) (by omega) hpc2 dec_1359
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [(hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29),
              hx6_2, rdW_of_mem_eq hm1, hptrs.hq, hlt]
          simp only [not_true_eq_false, ite_false, hpc2]
          exact congrArg s2.setPC (pc_add4 1359))
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 1360) (addr := elay.eb + 72) (by omega) hpc3 dec_1360
      (by rw [(hr3 .x5).trans ((hr2 .x5 (by decide)).trans hx5_1v), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      he72.1 he72.2.1 he72.2.2 (by decide)
    have hx29_4 : s4.getReg .x29 = BitVec.ofNat 64 i :=
      (hr4 .x29 (by decide)).trans ((hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29)))
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_slli3_nat_ex (idx := 1361) (rd := .x28)
      (by omega) hpc4 dec_1361 hx29_4 (by omega) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_add_nat_ex (idx := 1362) (rd := .x7)
      (by omega) hpc5 dec_1362 ((hr5 .x7 (by decide)).trans (by rw [hx7_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpbx])) hx28_5 (by decide)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
      (idx := 1363) (addr := elay.bestXAddr i) (by omega) hpc6 dec_1363
      (by rw [hx7_6, sext12_zero, BitVec.add_zero]; rfl) hbxi.1 hbxi.2.1 hbxi.2.2
    obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_addi_nat_ex (idx := 1364) (rd := .x29) (off := 1)
      (by omega) hpc7 dec_1364
      ((hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans hx29_4)))
      (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8)
      (idx := 1365) (target := lbl_en_init_bx) (by omega) hpc8 dec_1365
      (pc_jal_bwd (off := 2097120) (by decide) (by decide) (by omega) (by simp [lbl_en_init_bx]))
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hmem9_s : MemExcept s s9 (fun addr => addr = elay.bestXAddr i) := fun addr ha hne => by
      rw [rdW_of_mem_eq (hm9.trans hm8), hfr7 addr ha hne, rdW_of_mem_eq hm6_s]
    have hregs9 : FPRegs elay.toFPLayout s9 :=
      FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr9 reg).trans ((hr8 reg hne.2.2.2.2).trans ((hr7 reg).trans ((hr6 reg hne.2.2.1).trans
          ((hr5 reg hne.2.2.2.1).trans ((hr4 reg hne.2.2.1).trans ((hr3 reg).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1))))))))) hregs
    have hptrs9 : EnumPtrs elay a b s9 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs
      (hmem9_s.mono fun addr h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [EnumLayout.bestXAddr] at h; omega, by simp [EnumLayout.bestXAddr] at h; omega⟩))))))
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hbxf⟩ := ih (i + 1) s9 (by omega) hpc9 hregs9 hptrs9 ((hr9 .x29).trans hx29_8)
    have hr_step := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo ((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9))
    refine ⟨sf, (hr_step.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
      (hmem9_s.mono fun addr h => by subst h; unfold InRange; simp only [EnumLayout.bestXAddr]; omega).trans
        (hmemf.mono fun addr h => by unfold InRange at h ⊢; simp only [EnumLayout.bestXAddr] at h ⊢; omega),
      fun t ht1 ht2 => ?_⟩
    by_cases hti : t = i
    · subst hti
      rw [hmemf _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega)
            (by unfold InRange; simp only [EnumLayout.bestXAddr]; omega),
          rdW_of_mem_eq (hm9.trans hm8), hwr7, getReg_x0]; decide
    · exact hbxf t (by omega) ht2

/-- Part 3a (`1366..1392`): computes `T_Q (2*L_W) = (1001 * D[a]) / 1000`. -/
private theorem run_en_init_rem0a {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat} {Da : Int} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k)
    (hLW4 : 4 ≤ FP_L_W) (hLW_lt : FP_L_W < 2 ^ 49)
    (hDa_pos : 0 < Da) (hDa_mul : 1001 * Da < 2 ^ (64 * (2 * FP_L_W) - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_init_rem0))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hDa_mem : getS s (elay.dAddr a) FP_L_W = Da) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (55 + (7 + 9 * (2 * FP_L_W)) + (4 + 15 * (2 * FP_L_W)) + (5 + 6 * FP_L_W) +
          (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)))
        (55 + (7 + 9 * (2 * FP_L_W)) + (4 + 15 * (2 * FP_L_W)) + (5 + 6 * FP_L_W) +
          (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W))) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1393) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumScratchMod elay) ∧
      getS sf (elay.slot 4) (2 * FP_L_W) = (1001 * Da) / 1000 := by
  have hLW_pos : 0 < FP_L_W := by omega
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have hta_ok := elay.slot_ok (idx := 0) (w := 2) (by decide)
  have htq_ok := elay.slot_ok (idx := 4) (w := 2) (by decide)
  have htr_ok : BufOk regions (elay.tb + 6 * (8 * FP_L_W)) (FP_L_W + 1) true :=
    (elay.slot_ok (idx := 6) (w := 3) (by decide)).sub (off := 0) (n := FP_L_W + 1) (by omega)
  have htsc_ok : BufOk regions (elay.tb + 11 * (8 * FP_L_W)) (2 * FP_L_W) true :=
    elay.slot_ok (idx := 11) (w := 2) (by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by
    simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hd_ok := elay.dAddr_ok (j := a) (by omega)
  have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dAddr a := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  -- 1366..1373: bi_sext(T_A, D[a], L_W, 2*L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1366) (addr := elay.sb + 240) (by omega) hpc dec_1366
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1367) (addr := elay.eb + 8) (by omega) hpc1 dec_1367
    (by rw [hx5_1, hptrs.heb, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_mul_nat_ex (idx := 1368) (rd := .x6)
    (by omega) hpc2 dec_1368 (by rw [hx6_2, rdW_of_mem_eq hm1, hptrs.ha])
    ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_add_nat_ex (idx := 1369) (rd := .x11)
    (by omega) hpc3 dec_1369
    ((hr3 .x23 (by decide)).trans ((hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans hregs.hx23)))
    hx6_3 (by decide)
  have hregs4 : FPRegs elay.toFPLayout s4 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x11 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg hne.2.2).trans ((hr3 reg hne.2.1).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_addi_nat_ex (idx := 1370) (rd := .x10) (off := 0)
    (by omega) hpc4 dec_1370 hregs4.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_addi_nat_ex (idx := 1371) (rd := .x12) (off := 0)
    (by omega) hpc5 dec_1371 ((hr5 .x9 (by decide)).trans hregs4.hx9) (by decide) (by decide) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx13_7, hr7⟩ := step_slli1_nat_ex (idx := 1372) (rd := .x13)
    (by omega) hpc6 dec_1372 ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans hregs4.hx9)) (by omega) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7)
    (idx := 1373) (target := lbl_bi_sext) (by omega) hpc7 dec_1373
    (pc_jal_bwd (off := 2094752) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext])) (by decide)
  have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  obtain ⟨s9, r9, hpc9, hreg9, hmem9, hsext9⟩ := run_bi_sext hta_ok hd_ok.toRead
    (Or.inr (Or.inl (by simp only [FPLayout.slot] at hge_d ⊢; omega)))
    hLW_pos (by omega) (by omega) (by omega) (by omega) hpc8 hx1_8
    (by rw [(hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5)), Nat.add_zero]; rfl)
    ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hx11_4))))
    (by rw [(hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans hx12_6), Nat.add_zero])
    ((hr8 .x13 (by decide)).trans hx13_7)
  have hta_9 : getS s9 (elay.slot 0) (2 * FP_L_W) = Da := by
    rw [hsext9.2.1 (by omega), getS_of_mem_eq hm8_s, hDa_mem]
  have hregs9 : FPRegs elay.toFPLayout s9 :=
    FPRegs.of_leaf hreg9 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 reg hne.2.2.2).trans ((hr7 reg hne.2.2.1).trans ((hr6 reg hne.2.1).trans (hr5 reg hne.1)))) hregs4)
  have hmem9_ex : MemExcept s s9 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq hm8_s _).trans ((MemExcept.of_memOnlyIn_range hmem9).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩)))
  -- 1374..1378: bi_mul_small(T_A, T_A, 1001, 2*L_W)
  obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_addi_nat_ex (idx := 1374) (rd := .x10) (off := 0)
    (by omega) hpc9 dec_1374 hregs9.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_addi_nat_ex (idx := 1375) (rd := .x11) (off := 0)
    (by omega) hpc10 dec_1375 ((hr10 .x22 (by decide)).trans hregs9.hx22) (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_li_nat_ex (idx := 1376) (rd := .x12) (rd_nat := 1001)
    (by omega) hpc11 dec_1376 (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_slli1_nat_ex (idx := 1377) (rd := .x13)
    (by omega) hpc12 dec_1377
    ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans hregs9.hx9))) (by omega) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
    (idx := 1378) (target := lbl_bi_mul_small) (by omega) hpc13 dec_1378
    (pc_jal_bwd (off := 2094668) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hm14_9 : s14.mem = s9.mem := hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10)))
  obtain ⟨s15, r15, hpc15, hreg15, hmem15, hmul15⟩ := run_bi_mul_small hta_ok hta_ok.toRead (Or.inl rfl)
    (by omega) (by omega) hpc14 hx1_14
    (by rw [(hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans hx10_10))), Nat.add_zero]; rfl)
    (by rw [(hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11)), Nat.add_zero]; rfl)
    ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))
    ((hr14 .x13 (by decide)).trans hx13_13)
  have hta_15 : getS s15 (elay.slot 0) (2 * FP_L_W) = 1001 * Da := by
    have h1001 : (BitVec.ofNat 64 1001).toNat = 1001 := by decide
    have h1 := getS_mul_small_eq (by omega) hmul15
      (by rw [getS_of_mem_eq hm14_9, hta_9, h1001]
          have hpow : (0 : Int) < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := by positivity
          have hprod : (0 : Int) < Da * (1001 : Nat) := by positivity
          linarith)
      (by rw [getS_of_mem_eq hm14_9, hta_9, h1001]
          have hcomm : Da * ((1001 : Nat) : Int) = 1001 * Da := by push_cast; ring
          linarith)
    rw [h1, getS_of_mem_eq hm14_9, hta_9, h1001]; ring
  have hregs15 : FPRegs elay.toFPLayout s15 :=
    FPRegs.of_leaf hreg15 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr14 reg hne.2.2.2.2).trans ((hr13 reg hne.2.2.2.1).trans ((hr12 reg hne.2.2.1).trans
        ((hr11 reg hne.2.1).trans (hr10 reg hne.1))))) hregs9)
  have hmem15_ex : MemExcept s s15 (EnumScratchMod elay) :=
    hmem9_ex.trans ((MemExcept.of_mem_eq hm14_9 _).trans ((MemExcept.of_memOnlyIn_range hmem15).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  -- 1379..1384: bi_set_i64(T_SE, 1000, L_W)
  obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1379) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc15 hregs15.hx18 hregs15.hx22 dec_1379 dec_1380 dec_1381
  obtain ⟨s17, r17, hpc17, hm17, hx11_17, hr17⟩ := step_li_nat_ex (idx := 1382) (rd := .x11) (rd_nat := 1000)
    (by omega) hpc16 dec_1382 (by decide) (by decide) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_addi_nat_ex (idx := 1383) (rd := .x12) (off := 0)
    (by omega) hpc17 dec_1383 ((hr17 .x9 (by decide)).trans ((hr16 .x9 (by decide)).trans hregs15.hx9)) (by decide) (by decide) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (regions := regions) (s := s18)
    (idx := 1384) (target := lbl_bi_set_i64) (by omega) hpc18 dec_1384
    (pc_jal_bwd (off := 2092052) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64])) (by decide)
  have hm19_15 : s19.mem = s15.mem := hm19.trans (hm18.trans (hm17.trans hm16))
  obtain ⟨s20, r20, hpc20, hreg20, hmem20, hset20⟩ := run_bi_set_i64 htse_ok hLW_pos (by omega) (by omega)
    hpc19 hx1_19
    ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans hx10_16)))
    ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans hx11_17))
    (by rw [(hr19 .x12 (by decide)).trans hx12_18, Nat.add_zero])
  have htse_20 : getS s20 (elay.slot 14) FP_L_W = 1000 := by
    rw [hset20]; decide
  have hta_20 : getS s20 (elay.slot 0) (2 * FP_L_W) = 1001 * Da := by
    rw [hmem20.getS_eq hta_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot]; omega)), getS_of_mem_eq hm19_15, hta_15]
  have hregs20 : FPRegs elay.toFPLayout s20 :=
    FPRegs.of_leaf hreg20 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr19 reg hne.2.2.2).trans ((hr18 reg hne.2.2.1).trans ((hr17 reg hne.2.1).trans (hr16 reg hne.1)))) hregs15)
  have hmem20_ex : MemExcept s s20 (EnumScratchMod elay) :=
    hmem15_ex.trans ((MemExcept.of_mem_eq hm19_15 _).trans ((MemExcept.of_memOnlyIn_range hmem20).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  -- 1385..1392: bi_fdiv_pos(T_Q, T_A, T_SE)
  obtain ⟨s21, r21, hpc21, hm21, hx10_21, hr21⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1385) (slot := 4)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc20 hregs20.hx18 hregs20.hx22 dec_1385 dec_1386 dec_1387
  obtain ⟨s22, r22, hpc22, hm22, hx11_22, hr22⟩ := step_addi_nat_ex (idx := 1388) (rd := .x11) (off := 0)
    (by omega) hpc21 dec_1388 ((hr21 .x22 (by decide)).trans hregs20.hx22) (by decide) (by decide) (by decide)
  obtain ⟨s23, r23, hpc23, hm23, hx12_23, hr23⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1389) (slot := 14)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc22 ((hr22 .x18 (by decide)).trans ((hr21 .x18 (by decide)).trans hregs20.hx18))
    ((hr22 .x22 (by decide)).trans ((hr21 .x22 (by decide)).trans hregs20.hx22)) dec_1389 dec_1390 dec_1391
  obtain ⟨s24, r24, hpc24, hm24, hx1_24, hr24⟩ := step_jal_ex (regions := regions) (s := s23)
    (idx := 1392) (target := lbl_bi_fdiv_pos) (by omega) hpc23 dec_1392
    (pc_jal_bwd (off := 2093628) (by decide) (by decide) (by omega) (by simp [lbl_bi_fdiv_pos])) (by decide)
  have hm24_20 : s24.mem = s20.mem := hm24.trans (hm23.trans (hm22.trans hm21))
  have hregs24 : FPRegs elay.toFPLayout s24 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr24 reg hne.2.2.2).trans ((hr23 reg hne.2.2.1).trans ((hr22 reg hne.2.1).trans (hr21 reg hne.1)))) hregs20
  obtain ⟨s25, r25, hpc25, hreg25, hmem25, hfdiv_le, hfdiv_lt⟩ := run_bi_fdiv_pos
    htq_ok hta_ok.toRead htse_ok.toRead htr_ok htsc_ok elay.hdr_ok hLW_pos hLW_lt (by omega)
    (Or.inl (by simp only [FPLayout.slot]; omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inr (by omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.tb]; omega))
    (by rw [getS_of_mem_eq hm24_20, htse_20]; norm_num)
    (by rw [getS_of_mem_eq hm24_20, hta_20]
        have h1 : (1 : Int) < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := one_lt_pow₀ (by norm_num) (by omega)
        linarith)
    hpc24 hx1_24
    ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans hx10_21)))
    (by rw [(hr24 .x11 (by decide)).trans ((hr23 .x11 (by decide)).trans hx11_22), Nat.add_zero]; rfl)
    ((hr24 .x12 (by decide)).trans hx12_23)
    hregs24.hx9 hregs24.hx18 hregs24.hx21 hregs24.hx22
  have htq_25 : getS s25 (elay.slot 4) (2 * FP_L_W) = (1001 * Da) / 1000 := by
    rw [getS_of_mem_eq hm24_20 (elay.slot 14) FP_L_W, getS_of_mem_eq hm24_20 (elay.slot 0) (2 * FP_L_W),
        htse_20, hta_20] at hfdiv_le hfdiv_lt
    exact getS_ediv_of_fdiv_init (by norm_num) hfdiv_le hfdiv_lt
  have hrun_1 := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo r9
  have hrun_2 := (((((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
    (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo r15
  have hrun_3 := ((((r16.thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo r20).thenDo
    ((((r21.thenDo (GuardedRunsLe.of_exact r22)).thenDo r23).thenDo (GuardedRunsLe.of_exact r24)).thenDo r25)
  have hmax : max FP_L_W (2 * FP_L_W) = 2 * FP_L_W := Nat.max_eq_right (by omega)
  exact ⟨s25, ((hrun_1.thenDo hrun_2).thenDo hrun_3).mono
    (by rw [hmax]; clear hDa_mul; omega) (by rw [hmax]; clear hDa_mul; omega),
    hpc25, FPRegs.of_calleeSaved hreg25 hregs24,
    hmem20_ex.trans ((MemExcept.of_mem_eq hm24_20 _).trans (hmem25.mono fun _ h => cdivMod_to_enumScratch_init elay hLW_pos h)),
    htq_25⟩

/-- Part 3b (`1393..1424`): computes `rem0`, `bestRem`, `remArr[q]`, `cur_r = q - 1`, `nzArr[q - 1] = 0`. -/
private theorem run_en_init_rem0b {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat} {Da : Int} {s : State}
    (hq_pos : 0 < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hLW4 : 4 ≤ FP_L_W) (hLW_lt : FP_L_W < 2 ^ 49)
    (hDa_pos : 0 < Da) (hrem0_lt : fpRem0 Da < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1393))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (htq : getS s (elay.slot 4) (2 * FP_L_W) = (1001 * Da) / 1000) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (55 + (4 + 15 * FP_L_W) + 2 * (4 + 9 * FP_L_W))
        (55 + (4 + 15 * FP_L_W) + 2 * (4 + 9 * FP_L_W)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr =>
        addr = elay.eb + 24 ∨ addr = elay.nzAddr (b - a - 1) ∨
        InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
        InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
        InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_L_W)) ∧
      getS sf elay.rem0Addr FP_L_W = fpRem0 Da ∧
      getS sf elay.bestRemAddr FP_L_W = fpRem0 Da ∧
      getS sf (elay.remAddr (b - a)) FP_L_W = fpRem0 Da ∧
      rdW sf (elay.eb + 24) = BitVec.ofNat 64 (b - a - 1) ∧
      rdW sf (elay.nzAddr (b - a - 1)) = BitVec.ofNat 64 0 := by
  have hLW_pos : 0 < FP_L_W := by omega
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.word (show 3 < 16 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he88 := elay.ehdr_ok.toRead.word (show 11 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have he104 := elay.ehdr_ok.toRead.word (show 13 < 16 by decide)
  have he112 := elay.ehdr_ok.toRead.word (show 14 < 16 by decide)
  have htq1_ok : BufOk regions (elay.slot 4) FP_L_W false := ((elay.slot_ok (idx := 4) (w := 2) (by decide)).sub (off := 0) (n := FP_L_W) (by omega)).toRead
  have htone_ok : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
  have hremq_ok := elay.remAddr_ok (r := b - a) (by omega)
  have hnz_w := elay.nzArr_ok.word (show b - a - 1 < FP_MAX_Q by omega)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  -- 1393..1402: bi_add(rem0Addr, T_Q, T_ONE, L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx10_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1393) (addr := elay.sb + 240) (by omega) hpc dec_1393
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1394) (addr := elay.eb + 112) (by omega) hpc1 dec_1394
    (by rw [hx10_1, hptrs.heb, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    he112.1 he112.2.1 he112.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1395) (slot := 4)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc2 ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18))
    ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hregs.hx22)) dec_1395 dec_1396 dec_1397
  obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1398) (slot := 20)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc3 ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)))
    ((hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hregs.hx22))) dec_1398 dec_1399 dec_1400
  obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_addi_nat_ex (idx := 1401) (rd := .x13) (off := 0)
    (by omega) hpc4 dec_1401
    ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hregs.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (s := s5)
    (idx := 1402) (target := lbl_bi_add) (by omega) hpc5 dec_1402
    (pc_jal_bwd (off := 2092076) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  obtain ⟨s7, r7, hpc7, hreg7, hmem7, hadd7⟩ := run_bi_add elay.rem0_ok htq1_ok htone_ok.toRead
    (Or.inr (Or.inr (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
    (Or.inr (Or.inr (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at hge_eb ⊢; omega)))
    (by omega) (by omega) hpc6 hx1_6
    ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
      (by rw [hx10_2, rdW_of_mem_eq hm1, hptrs.hpr0])))))
    ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans hx11_3)))
    ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_4))
    (by rw [(hr6 .x13 (by decide)).trans hx13_5, Nat.add_zero])
  have hrem0_7 : getS s7 elay.rem0Addr FP_L_W = fpRem0 Da := by
    have hq_nn : 0 ≤ (1001 * Da) / 1000 := Int.ediv_nonneg (by linarith) (by norm_num)
    have hpow_lt : (2 : Int) ^ (64 * FP_L_W - 1) < (2 : Int) ^ (64 * FP_L_W) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hq_u : getU s6 (elay.slot 4) FP_L_W = ((1001 * Da) / 1000).toNat := by
      have h1 := getU_trunc_eq_init (s := s6) (ptr := elay.slot 4) (L := 2 * FP_L_W) (M := FP_L_W)
        (by omega) (by rw [getS_of_mem_eq hm6_s, htq]; exact hq_nn)
        (by rw [getS_of_mem_eq hm6_s, htq]; unfold fpRem0 at hrem0_lt; linarith)
      rw [h1, getS_of_mem_eq hm6_s, htq]
    have h1_u : getU s6 (elay.slot 20) FP_L_W = 1 := by
      have h1 := getU_trunc_eq_init (s := s6) (ptr := elay.slot 20) (L := FP_L_W) (M := FP_L_W)
        le_rfl (by rw [getS_of_mem_eq hm6_s, htone]; omega)
        (by rw [getS_of_mem_eq hm6_s, htone]; exact one_lt_pow₀ (by norm_num) (by omega))
      rw [h1, getS_of_mem_eq hm6_s, htone]; rfl
    have hrem0_nn : 0 ≤ fpRem0 Da := by unfold fpRem0; linarith
    have hrem0_nat_lt : (fpRem0 Da).toNat < 2 ^ (64 * FP_L_W - 1) := by
      have h1 : ((fpRem0 Da).toNat : Int) < ((2 ^ (64 * FP_L_W - 1) : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hrem0_nn, Nat.cast_pow, Nat.cast_ofNat]; exact hrem0_lt
      exact Int.ofNat_lt.mp h1
    have hrem0_nat_lt2 : (fpRem0 Da).toNat < 2 ^ (64 * FP_L_W) :=
      lt_trans hrem0_nat_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hsum_eq : ((1001 * Da) / 1000).toNat + 1 = (fpRem0 Da).toNat := by
      unfold fpRem0; omega
    have hU7 : getU s7 elay.rem0Addr FP_L_W = (fpRem0 Da).toNat := by
      rw [hadd7, hq_u, h1_u, hsum_eq, Nat.mod_eq_of_lt hrem0_nat_lt2]
    unfold getS; dsimp only; rw [hU7]; simp only [hrem0_nat_lt, ite_true]
    exact Int.toNat_of_nonneg hrem0_nn
  have hregs7 : FPRegs elay.toFPLayout s7 :=
    FPRegs.of_leaf hreg7 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg hne.2.2.2.2).trans ((hr5 reg hne.2.2.2.1).trans ((hr4 reg hne.2.2.1).trans
        ((hr3 reg hne.2.1).trans ((hr2 reg hne.1).trans (hr1 reg hne.1)))))) hregs)
  have hmem7_ex : MemExcept s s7 (fun addr => InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm6_s _).trans (MemExcept.of_memOnlyIn_range hmem7)
  have hptrs7 : EnumPtrs elay a b s7 := {
    heb := hmem7 _ (by have := elay.hdr_ok.lt_pow64; omega) (Or.inl (by
      simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase,
        EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot, FPLayout.tb] at hge_eb ⊢; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.heb])
    ha := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.ha])
    hb := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hb])
    hq := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hq])
    hpx := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpx])
    hpbx := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpbx])
    hphi := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hphi])
    hpnz := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpnz])
    hprem := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hprem])
    hpbr := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpbr])
    hpr0 := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpr0])
    hpsj := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpsj])
  }
  -- 1403..1408: bi_copy(bestRemAddr, rem0Addr, L_W)
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7)
    (idx := 1403) (addr := elay.sb + 240) (by omega) hpc7 dec_1403
    (by rw [hregs7.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 1404) (addr := elay.eb + 104) (by omega) hpc8 dec_1404
    (by rw [hx10_8, hptrs7.heb, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    he104.1 he104.2.1 he104.2.2 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
    (idx := 1405) (addr := elay.sb + 240) (by omega) hpc9 dec_1405
    (by rw [(hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans hregs7.hx21),
            show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
    (idx := 1406) (addr := elay.eb + 112) (by omega) hpc10 dec_1406
    (by rw [hx11_10, rdW_of_mem_eq (hm9.trans hm8), hptrs7.heb, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    he112.1 he112.2.1 he112.2.2 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_addi_nat_ex (idx := 1407) (rd := .x12) (off := 0)
    (by omega) hpc11 dec_1407
    ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (s := s12)
    (idx := 1408) (target := lbl_bi_copy) (by omega) hpc12 dec_1408
    (pc_jal_bwd (off := 2091916) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm13_7 : s13.mem = s7.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8))))
  obtain ⟨s14, r14, hpc14, hreg14, hmem14, hcp14⟩ := run_bi_copy elay.bestRem_ok elay.rem0_ok.toRead
    (Or.inr (Or.inl (by simp only [EnumLayout.rem0Addr]; omega))) (by omega) (by omega) hpc13 hx1_13
    ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans
      (by rw [hx10_9, rdW_of_mem_eq hm8, hptrs7.hpbr])))))
    ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans (by rw [hx11_11, rdW_of_mem_eq (hm10.trans (hm9.trans hm8)), hptrs7.hpr0])))
    (by rw [(hr13 .x12 (by decide)).trans hx12_12, Nat.add_zero])
  have hbr_14 : getS s14 elay.bestRemAddr FP_L_W = fpRem0 Da := by
    rw [hcp14.2, getS_of_mem_eq hm13_7, hrem0_7]
  have hrem0_14 : getS s14 elay.rem0Addr FP_L_W = fpRem0 Da := by
    rw [hmem14.getS_eq elay.rem0_ok.lt_pow64 (Or.inr (by simp only [EnumLayout.rem0Addr]; omega)), getS_of_mem_eq hm13_7, hrem0_7]
  have hregs14 : FPRegs elay.toFPLayout s14 :=
    FPRegs.of_leaf hreg14 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 reg hne.2.2.2).trans ((hr12 reg hne.2.2.1).trans ((hr11 reg hne.2.1).trans
        ((hr10 reg hne.2.1).trans ((hr9 reg hne.1).trans (hr8 reg hne.1)))))) hregs7)
  have hptrs14 : EnumPtrs elay a b s14 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs7
    ((MemExcept.of_mem_eq hm13_7 _).trans ((MemExcept.of_memOnlyIn_range hmem14).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))))))
  -- 1409..1416: bi_copy(remAddr q, rem0Addr, L_W)
  obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_ld_ex (regions := regions) (s := s14)
    (idx := 1409) (addr := elay.sb + 240) (by omega) hpc14 dec_1409
    (by rw [hregs14.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_15v : s15.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_15.trans hptrs14.heb
  obtain ⟨s16, r16, hpc16, hm16, hx6_16, hr16⟩ := step_ld_ex (regions := regions) (s := s15)
    (idx := 1410) (addr := elay.eb + 48) (by omega) hpc15 dec_1410
    (by rw [hx5_15v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    he48.1 he48.2.1 he48.2.2 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx6_17, hr17⟩ := step_mul_nat_ex (idx := 1411) (rd := .x6)
    (by omega) hpc16 dec_1411 (by rw [hx6_16, rdW_of_mem_eq hm15, hptrs14.hq])
    ((hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans hregs14.hx18)) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_ld_ex (regions := regions) (s := s17)
    (idx := 1412) (addr := elay.eb + 96) (by omega) hpc17 dec_1412
    (by rw [(hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans hx5_15v),
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he96.1 he96.2.1 he96.2.2 (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_add_nat_ex (idx := 1413) (rd := .x10)
    (by omega) hpc18 dec_1413 (by rw [hx10_18, rdW_of_mem_eq (hm17.trans (hm16.trans hm15)), hptrs14.hprem])
    ((hr18 .x6 (by decide)).trans hx6_17) (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_ld_ex (regions := regions) (s := s19)
    (idx := 1414) (addr := elay.eb + 112) (by omega) hpc19 dec_1414
    (by rw [(hr19 .x5 (by decide)).trans ((hr18 .x5 (by decide)).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans hx5_15v))),
            show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    he112.1 he112.2.1 he112.2.2 (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_addi_nat_ex (idx := 1415) (rd := .x12) (off := 0)
    (by omega) hpc20 dec_1415
    ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans
      ((hr17 .x9 (by decide)).trans ((hr16 .x9 (by decide)).trans ((hr15 .x9 (by decide)).trans hregs14.hx9))))))
    (by decide) (by decide) (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx1_22, hr22⟩ := step_jal_ex (regions := regions) (s := s21)
    (idx := 1416) (target := lbl_bi_copy) (by omega) hpc21 dec_1416
    (pc_jal_bwd (off := 2091884) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm22_14 : s22.mem = s14.mem := hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15))))))
  have hremq_le_br : elay.remAddr (b - a) + 8 * FP_L_W ≤ elay.bestRemAddr := by
    simp only [EnumLayout.remAddr, EnumLayout.bestRemAddr]
    have h1 : (b - a) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨s23, r23, hpc23, hreg23, hmem23, hcp23⟩ := run_bi_copy hremq_ok elay.rem0_ok.toRead
    (Or.inr (Or.inl (by simp only [EnumLayout.rem0Addr]; omega))) (by omega) (by omega) hpc22 hx1_22
    ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19)))
    ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans (by rw [hx11_20, rdW_of_mem_eq (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15)))), hptrs14.hpr0])))
    (by rw [(hr22 .x12 (by decide)).trans hx12_21, Nat.add_zero])
  have hremq_23 : getS s23 (elay.remAddr (b - a)) FP_L_W = fpRem0 Da := by
    rw [hcp23.2, getS_of_mem_eq hm22_14, hrem0_14]
  have hbr_23 : getS s23 elay.bestRemAddr FP_L_W = fpRem0 Da := by
    rw [hmem23.getS_eq elay.bestRem_ok.lt_pow64 (Or.inr hremq_le_br), getS_of_mem_eq hm22_14, hbr_14]
  have hrem0_23 : getS s23 elay.rem0Addr FP_L_W = fpRem0 Da := by
    rw [hmem23.getS_eq elay.rem0_ok.lt_pow64 (Or.inr (by simp only [EnumLayout.rem0Addr]; omega)), getS_of_mem_eq hm22_14, hrem0_14]
  have hregs23 : FPRegs elay.toFPLayout s23 :=
    FPRegs.of_leaf hreg23 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr22 reg hne.2.2.2.2.2).trans ((hr21 reg hne.2.2.2.2.1).trans ((hr20 reg hne.2.2.2.1).trans
        ((hr19 reg hne.2.2.1).trans ((hr18 reg hne.2.2.1).trans ((hr17 reg hne.2.1).trans ((hr16 reg hne.2.1).trans (hr15 reg hne.1)))))))) hregs14)
  have hptrs23 : EnumPtrs elay a b s23 := {
    heb := hmem23 _ (by have := elay.hdr_ok.lt_pow64; omega) (Or.inl (by
      simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
        EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot, FPLayout.tb] at hge_eb ⊢; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.heb])
    ha := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.ha])
    hb := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hb])
    hq := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hq])
    hpx := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpx])
    hpbx := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpbx])
    hphi := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hphi])
    hpnz := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpnz])
    hprem := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hprem])
    hpbr := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpbr])
    hpr0 := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpr0])
    hpsj := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpsj])
  }
  -- 1417..1424: cur_r := q - 1; nzArr[q - 1] := 0
  obtain ⟨s24, r24, hpc24, hm24, hx5_24, hr24⟩ := step_ld_ex (regions := regions) (s := s23)
    (idx := 1417) (addr := elay.sb + 240) (by omega) hpc23 dec_1417
    (by rw [hregs23.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_24v : s24.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_24.trans hptrs23.heb
  obtain ⟨s25, r25, hpc25, hm25, hx6_25, hr25⟩ := step_ld_ex (regions := regions) (s := s24)
    (idx := 1418) (addr := elay.eb + 48) (by omega) hpc24 dec_1418
    (by rw [hx5_24v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    he48.1 he48.2.1 he48.2.2 (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx6_26, hr26⟩ := step_addi_neg1_ex (idx := 1419) (rd := .x6)
    (by omega) hpc25 dec_1419 (by rw [hx6_25, rdW_of_mem_eq hm24, hptrs23.hq]) hq_pos (by omega) (by decide)
  obtain ⟨s27, r27, hpc27, hwr27, hfr27, hr27⟩ := step_sd_ex (regions := regions) (s := s26)
    (idx := 1420) (addr := elay.eb + 24) (by omega) hpc26 dec_1420
    (by rw [(hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24v),
            show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2
  obtain ⟨s28, r28, hpc28, hm28, hx7_28, hr28⟩ := step_ld_ex (regions := regions) (s := s27)
    (idx := 1421) (addr := elay.eb + 88) (by omega) hpc27 dec_1421
    (by rw [(hr27 .x5).trans ((hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24v)),
            show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    he88.1 he88.2.1 he88.2.2 (by decide)
  obtain ⟨s29, r29, hpc29, hm29, hx28_29, hr29⟩ := step_slli3_nat_ex (idx := 1422) (rd := .x28)
    (by omega) hpc28 dec_1422 ((hr28 .x6 (by decide)).trans ((hr27 .x6).trans hx6_26)) (by omega) (by decide)
  have hpnz27 : rdW s27 (elay.eb + 88) = BitVec.ofNat 64 elay.nzBase := by
    rw [hfr27 _ (by have := elay.ehdr_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq (hm26.trans (hm25.trans hm24)), hptrs23.hpnz]
  obtain ⟨s30, r30, hpc30, hm30, hx7_30, hr30⟩ := step_add_nat_ex (idx := 1423) (rd := .x7)
    (by omega) hpc29 dec_1423 ((hr29 .x7 (by decide)).trans (by rw [hx7_28, hpnz27])) hx28_29 (by decide)
  obtain ⟨s31, r31, hpc31, hwr31, hfr31, hr31⟩ := step_sd_ex (regions := regions) (s := s30)
    (idx := 1424) (addr := elay.nzAddr (b - a - 1)) (by omega) hpc30 dec_1424
    (by rw [hx7_30, sext12_zero, BitVec.add_zero]; rfl) hnz_w.1 hnz_w.2.1 hnz_w.2.2
  have hm30_27 : s30.mem = s27.mem := hm30.trans (hm29.trans hm28)
  have hm26_23 : s26.mem = s23.mem := hm26.trans (hm25.trans hm24)
  have hmem31_23 : MemExcept s23 s31 (fun addr => addr = elay.eb + 24 ∨ addr = elay.nzAddr (b - a - 1)) := fun addr ha hnot => by
    rw [hfr31 addr ha (fun heq => hnot (Or.inr heq)), rdW_of_mem_eq hm30_27,
        hfr27 addr ha (fun heq => hnot (Or.inl heq)), rdW_of_mem_eq hm26_23]
  have hmem31_s : MemExcept s s31 (fun addr =>
      addr = elay.eb + 24 ∨ addr = elay.nzAddr (b - a - 1) ∨
      InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
      InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
      InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_L_W)) :=
    (((hmem7_ex.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h)))).trans
      ((MemExcept.of_mem_eq hm13_7 _).trans ((MemExcept.of_memOnlyIn_range hmem14).mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))))).trans
      ((MemExcept.of_mem_eq hm22_14 _).trans ((MemExcept.of_memOnlyIn_range hmem23).mono fun _ h => Or.inr (Or.inr (Or.inl h))))).trans
      (hmem31_23.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  have hregs31 : FPRegs elay.toFPLayout s31 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr31 reg).trans ((hr30 reg hne.2.2.1).trans ((hr29 reg hne.2.2.2).trans ((hr28 reg hne.2.2.1).trans
        ((hr27 reg).trans ((hr26 reg hne.2.1).trans ((hr25 reg hne.2.1).trans (hr24 reg hne.1)))))))) hregs23
  have hrun_1 := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo r4).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7
  have hrun_2 := ((((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
    (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14
  have hrun_3 := ((((((((GuardedRunsLe.of_exact r15).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
    (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
    (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo r23
  have hrun_4 := (((((((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo
    (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo
    (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨s31, (((hrun_1.thenDo hrun_2).thenDo hrun_3).thenDo hrun_4).mono (by clear hrem0_lt; omega) (by clear hrem0_lt; omega),
    hpc31, hregs31, hmem31_s, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getS_congr (s := s23) (s' := s31) (fun w hw => by
      rw [hfr31 _ (by have := elay.rem0_ok.lt_pow64; omega) (by simp only [EnumLayout.nzAddr]; omega),
          rdW_of_mem_eq hm30_27, hfr27 _ (by have := elay.rem0_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq hm26_23]), hrem0_23]
  · rw [getS_congr (s := s23) (s' := s31) (fun w hw => by
      rw [hfr31 _ (by have := elay.bestRem_ok.lt_pow64; omega) (by simp only [EnumLayout.nzAddr]; omega),
          rdW_of_mem_eq hm30_27, hfr27 _ (by have := elay.bestRem_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq hm26_23]), hbr_23]
  · rw [getS_congr (s := s23) (s' := s31) (fun w hw => by
      rw [hfr31 _ (by have := hremq_ok.lt_pow64; omega) (by simp only [EnumLayout.nzAddr, EnumLayout.remAddr]; omega),
          rdW_of_mem_eq hm30_27, hfr27 _ (by have := hremq_ok.lt_pow64; omega) (by simp only [EnumLayout.remAddr]; omega), rdW_of_mem_eq hm26_23]), hremq_23]
  · rw [hfr31 _ (by have := elay.ehdr_ok.lt_pow64; omega) (by simp only [EnumLayout.nzAddr]; omega),
        rdW_of_mem_eq hm30_27, hwr27, hx6_26]
  · rw [hwr31, getReg_x0]

/-- Complete `fp_enum_block` initialization (`1321..1424` → `en_fresh` 1425). -/
theorem run_en_init {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b ret : Nat} {Da : Int} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hLW4 : 4 ≤ FP_L_W) (hLW_lt : FP_L_W < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hDa_pos : 0 < Da) (hDa_mul : 1001 * Da < 2 ^ (64 * (2 * FP_L_W) - 1))
    (hrem0_lt : fpRem0 Da < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hDa_mem : getS s (elay.dAddr a) FP_L_W = Da) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEnInit (b - a)) (cyEnInit (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumAllMod elay) ∧
      EnumPtrs elay a b sf ∧
      rdW sf (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      getS sf elay.rem0Addr FP_L_W = fpRem0 Da ∧
      getS sf elay.bestRemAddr FP_L_W = fpRem0 Da ∧
      getS sf (elay.remAddr (b - a)) FP_L_W = fpRem0 Da ∧
      rdW sf (elay.eb + 24) = BitVec.ofNat 64 (b - a - 1) ∧
      rdW sf (elay.nzAddr (b - a - 1)) = BitVec.ofNat 64 0 ∧
      (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (if t = 0 then 1 else 0)) := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hptrs1, hra1, hbx0_1, hx29_1⟩ :=
    run_en_init_hdr elay hq_pos hab hret hpc hregs hra hx10 hx11
  obtain ⟨s2, r2, hpc2, hregs2, hmem2, hbx_2⟩ :=
    run_en_init_bx elay hq_le hmax_lt (b - a - 1) 1 s1 (by omega) hpc1 hregs1 hptrs1 hx29_1
  have hmem2_in : MemExcept s1 s2 (fun addr => InRange addr elay.eb elay.enumEnd) :=
    hmem2.mono fun addr ha => by
      unfold InRange at ha ⊢
      simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, EnumLayout.enumEnd,
        EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
        EnumLayout.nzBase, EnumLayout.hiBase] at ha ⊢; omega
  have hptrs2 : EnumPtrs elay a b s2 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs1
    (hmem2.mono fun addr ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      unfold InRange at ha ⊢; simp only [EnumLayout.bestXAddr] at ha; omega)))))))
  have hmem12 : MemExcept s s2 (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb elay.enumEnd) :=
    hmem1.trans (hmem2_in.mono fun _ h => Or.inr h)
  have hDa_2 : getS s2 (elay.dAddr a) FP_L_W = Da := by
    have hd_ok := elay.dAddr_ok (j := a) (by omega)
    have hlt_eb : elay.dAddr a + 8 * FP_L_W ≤ elay.eb := by
      have h1 : a * (8 * FP_L_W) + 8 * FP_L_W ≤ k * (8 * FP_L_W) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dAddr]; omega
    have hgt_sb : elay.sb + 240 < elay.dAddr a := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb]; omega
    rw [hmem12.getS_eq hd_ok.lt_pow64 (fun w hw h => by
      rcases h with h|h
      · omega
      · unfold InRange at h; omega), hDa_mem]
  obtain ⟨s3, r3, hpc3, hregs3, hmem3, htq3⟩ := run_en_init_rem0a elay hq_pos hab hLW4 hLW_lt
    hDa_pos hDa_mul hpc2 hregs2 hptrs2 hDa_2
  have hptrs3 : EnumPtrs elay a b s3 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs2 (hmem3.mono fun _ h => Or.inl h)
  have htone_3 : getS s3 (elay.slot 20) FP_L_W = 1 := by
    have htone_ok : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
    rw [hmem3.getS_eq htone_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega),
        hmem12.getS_eq htone_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · unfold InRange at h; omega), htone]
  obtain ⟨s4, r4, hpc4, hregs4, hmem4, hrem0_4, hbr_4, hremq_4, hcur_4, hnz_4⟩ :=
    run_en_init_rem0b elay hq_pos hq_le hmax_lt hLW4 hLW_lt hDa_pos hrem0_lt hpc3 hregs3 hptrs3 htone_3 htq3
  have hmem4_in : MemExcept s3 s4 (fun addr => InRange addr elay.eb elay.enumEnd) :=
    hmem4.mono fun addr h => by
      unfold InRange
      simp only [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]
      rcases h with h|h|h|h|h
      · omega
      · simp only [EnumLayout.nzAddr, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega
      · unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h
        have h1 : (b - a) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      · unfold InRange at h; simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega
      · unfold InRange at h; simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega
  have hmem_all : MemExcept s s4 (EnumAllMod elay) :=
    ((hmem12.mono fun _ h => Or.inr h).trans (hmem3.mono fun _ h => Or.inl h)).trans
      (hmem4_in.mono fun _ h => Or.inr (Or.inr h))
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpres4_hdr : ∀ off, off < 128 → off ≠ 24 → rdW s4 (elay.eb + off) = rdW s3 (elay.eb + off) := fun off hoff hne24 =>
    hmem4 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h|h|h|h|h
      · omega
      · simp only [EnumLayout.nzAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega
      · unfold InRange at h; omega
      · unfold InRange at h; omega)
  have hptrs4 : EnumPtrs elay a b s4 := {
    heb := (hmem4 _ (by have := elay.hdr_ok.lt_pow64; omega) (fun h => by
      have hge_s : elay.sb + 240 < elay.eb := by
        simp only [FPLayout.slot, FPLayout.tb] at hge_eb; omega
      rcases h with h|h|h|h|h
      · omega
      · simp only [EnumLayout.nzAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega
      · unfold InRange at h; omega
      · unfold InRange at h; omega)).trans hptrs3.heb
    ha := (hpres4_hdr 8 (by decide) (by decide)).trans hptrs3.ha
    hb := (hpres4_hdr 16 (by decide) (by decide)).trans hptrs3.hb
    hq := (hpres4_hdr 48 (by decide) (by decide)).trans hptrs3.hq
    hpx := (hpres4_hdr 64 (by decide) (by decide)).trans hptrs3.hpx
    hpbx := (hpres4_hdr 72 (by decide) (by decide)).trans hptrs3.hpbx
    hphi := (hpres4_hdr 80 (by decide) (by decide)).trans hptrs3.hphi
    hpnz := (hpres4_hdr 88 (by decide) (by decide)).trans hptrs3.hpnz
    hprem := (hpres4_hdr 96 (by decide) (by decide)).trans hptrs3.hprem
    hpbr := (hpres4_hdr 104 (by decide) (by decide)).trans hptrs3.hpbr
    hpr0 := (hpres4_hdr 112 (by decide) (by decide)).trans hptrs3.hpr0
    hpsj := (hpres4_hdr 120 (by decide) (by decide)).trans hptrs3.hpsj
  }
  have hra4 : rdW s4 (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hpres4_hdr 0 (by decide) (by decide),
        hmem3 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
          unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h hge_eb; rcases h with h|h|h|h <;> omega),
        hmem2 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
          unfold InRange at h; simp only [EnumLayout.bestXAddr] at h; omega), hra1]
  have hbx4 : ∀ t < b - a, rdW s4 (elay.bestXAddr t) = BitVec.ofInt 64 (if t = 0 then 1 else 0) := fun t ht => by
    rw [hmem4 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          rcases h with h|h|h|h|h
          · simp only [EnumLayout.bestXAddr] at h; omega
          · simp only [EnumLayout.bestXAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr] at h; omega),
        hmem3 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.slot, FPLayout.tb] at h hge_eb
          rcases h with h|h|h|h <;> omega)]
    by_cases ht0 : t = 0
    · subst ht0
      rw [hmem2 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
            unfold InRange at h; simp only [EnumLayout.bestXAddr] at h; omega), hbx0_1]; rfl
    · simp only [ht0, ite_false]; exact hbx_2 t (by omega) ht
  exact ⟨s4, (((r1.thenDo r2).thenDo r3).thenDo r4).mono
    (by unfold cyEnInit; clear hDa_mul hrem0_lt; omega) (by unfold cyEnInit; clear hDa_mul hrem0_lt; omega),
    hpc4, hregs4, hmem_all, hptrs4, hra4, hrem0_4, hbr_4, hremq_4, hcur_4, hnz_4, hbx4⟩

end HermiteSVP.Gen
end Submission_GenFPEnumInit

section Submission_GenFPEnumSteps

/-!
# Verified Step Blocks for Fixed-Point `<< 128` Fincke-Pohst (`GenFPEnumSteps`)

100% parameter-invariant PC indices (`1425..1646`, `1773..1821`) across all Layer 2 tracks:
1. `run_en_up` (`1812..1821`): backtrack `r + 1 < q → en_next`, or `r + 1 = q → ret`.
2. `run_en_next` (`1803..1811`): `xArr[r] += 1; j en_try`.
3. `run_en_leaf` (`1773..1802`): skip zero vector, else update `bestRem`/`bestX` if `rho < bestRem`.
4. `run_en_fresh_sj` (`1425..1514`): zero `sjArr[r]` and accumulate `fpSj MU a r q x`.
5. `run_en_fresh_iv` (`1515..1646`): compute `q128`, `rad64 = bi_isqrt(L=2)+1`, `hiArr[r] = fpHi`, `xArr[r] = fpLo`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- =====================================================================
-- 0. Cycle Constants (Parameter-Invariant Formulas)
-- =====================================================================

def cyEnUp : Nat := 10
def cyEnNext : Nat := 10
def cyEnLeaf (q : Nat) : Nat :=
  80 + (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + (4 + 9 * FP_L_W) + (4 + 9 * q)

def cyEnSjStep : Nat :=
  120 + (7 + 9 * FP_L_W) + (4 + 15 * FP_L_W) + (4 + 15 * FP_L_W)

def cyEnFreshSj (q : Nat) : Nat :=
  35 + (4 + 6 * FP_L_W) + q * cyEnSjStep

def cyEnFreshIv : Nat :=
  280 + (4 + 6 * 2) + (7 + 9 * (2 * FP_L_W - 2)) +
  (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)) +
  (4 + 15 * 4) +
  (15 + 6 * 2 + 64 * 2 * (100 + 66 * 2 + 2 * (13 + 21 * 2))) +
  (4 + 15 * 2) + (4 + 9 * 2) + (4 + 9 * 3) + (4 + 11 * 3) +
  (4 + 15 * 3) + 2 * (4 + 15 * 3)

def cyEnFresh (q : Nat) : Nat := cyEnFreshSj q + cyEnFreshIv

-- Helper: signed int64 BitVec to Int arithmetic
theorem bv64_ofInt_add_one {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x + 1 < 2 ^ 63) :
    BitVec.ofInt 64 x + BitVec.signExtend 64 (1 : BitVec 12) = BitVec.ofInt 64 (x + 1) := by
  apply BitVec.eq_of_toInt_eq
  rw [show BitVec.signExtend 64 (1 : BitVec 12) = BitVec.ofInt 64 1 by decide]
  rw [BitVec.toInt_add, bv64_toInt_ofInt hlo (by omega),
      bv64_toInt_ofInt (by decide) (by decide), bv64_toInt_ofInt (by omega) hhi]
  have h1 : (BitVec.ofInt 64 (x + 1)).toInt = x + 1 := bv64_toInt_ofInt (by omega) hhi
  rw [BitVec.toInt_ofInt] at h1
  exact h1

theorem bv64_neg_ofInt {x : Int} (hlo : -(2 ^ 63 : Int) < x) (hhi : x < 0) :
    (0#64 - BitVec.ofInt 64 x) = BitVec.ofNat 64 (-x).toNat := by
  apply BitVec.eq_of_toNat_eq
  have hlt64 : (-x).toNat < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hx_nat : (BitVec.ofInt 64 x).toNat = (2 ^ 64 - (-x).toNat) := by
    have hti : (BitVec.ofInt 64 x).toInt = x := bv64_toInt_ofInt (by omega) (by omega)
    have hlt := (BitVec.ofInt 64 x).isLt
    rw [BitVec.toInt_eq_toNat_cond] at hti
    split_ifs at hti <;> omega
  rw [hx_nat]
  have hpos : 0 < (-x).toNat := by omega
  rw [show 2 ^ 64 - (2 ^ 64 - (-x).toNat) + 0 = (-x).toNat by omega, Nat.mod_eq_of_lt hlt64]

theorem bv64_ofInt_eq_ofNat {x : Int} (hlo : 0 ≤ x) (hhi : x < 2 ^ 63) :
    BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toInt_eq
  rw [bv64_toInt_ofInt (by omega) hhi, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  rw [if_pos (by omega)]; omega

theorem bv64_ofInt_slt_zero_iff {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).slt 0#64 = decide (x < 0) := by
  rw [BitVec.slt_eq_decide, bv64_toInt_ofInt hlo hhi, show (0#64).toInt = 0 by decide]

theorem bv64_ofInt_slt_iff {x y : Int}
    (hx1 : -(2 ^ 63 : Int) ≤ x) (hx2 : x < 2 ^ 63)
    (hy1 : -(2 ^ 63 : Int) ≤ y) (hy2 : y < 2 ^ 63) :
    (BitVec.ofInt 64 x).slt (BitVec.ofInt 64 y) = decide (x < y) := by
  rw [BitVec.slt_eq_decide, bv64_toInt_ofInt hx1 hx2, bv64_toInt_ofInt hy1 hy2]

-- =====================================================================
-- 1. run_en_up (1812..1821)
-- =====================================================================

/-- Backtrack `en_up` (`1812..1821`): if `r + 1 < q`, sets `cur_r := r + 1` and jumps to `en_next`;
if `r + 1 = q`, loads `ra_enum` from `eb + 0` and returns to `ret`! -/
theorem run_en_up {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r ret : Nat} {s : State}
    (hq_lt : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hr : r < b - a) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_up))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hra_mem : rdW s (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret)) :
    ∃ sf : State, GuardedRunsLe regions s sf cyEnUp cyEnUp ∧
      FPRegs elay.toFPLayout sf ∧
      (r + 1 < b - a →
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
        MemOnlyIn s sf (elay.eb + 24) (elay.eb + 32) ∧
        rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
      (r + 1 = b - a →
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        sf.mem = s.mem) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he0 := elay.ehdr_ok.toRead.word (show 0 < 16 by decide)
  have he24r := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he24w := elay.ehdr_ok.word (show 3 < 16 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  -- 1812: LD x5, 240(x21)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1812) (addr := elay.sb + 240) (by omega) hpc dec_1812
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  -- 1813: LD x6, 24(x5)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1813) (addr := elay.eb + 24) (by omega) hpc1 dec_1813
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24r.1 he24r.2.1 he24r.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_2, rdW_of_mem_eq hm1, hcur]
  -- 1814: LD x7, 48(x5)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 1814) (addr := elay.eb + 48) (by omega) hpc2 dec_1814
    (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    he48.1 he48.2.1 he48.2.2 (by decide)
  have hx7_3v : s3.getReg .x7 = BitVec.ofNat 64 (b - a) := by
    rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hq]
  -- 1815: ADDI x6, x6, 1
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_addi_nat_ex (idx := 1815) (rd := .x6) (off := 1)
    (by omega) hpc3 dec_1815 ((hr3 .x6 (by decide)).trans hx6_2v) (by decide) (by decide) (by decide)
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hregs4 : FPRegs elay.toFPLayout s4 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg hne.2.1).trans ((hr3 reg hne.2.2).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
  have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v))
  have hx7_4 : s4.getReg .x7 = BitVec.ofNat 64 (b - a) := (hr4 .x7 (by decide)).trans hx7_3v
  have hr_pre := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)
  by_cases hlt : r + 1 < b - a
  · -- Branch not taken: 1816 -> 1817 -> 1818 (en_next)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4)
      (idx := 1816) (target := 1817) (by omega) hpc4 dec_1816
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_4, hx7_4, bv64_bge_false_of_lt hlt (by omega), hpc4, pc_add4]; rfl)
    obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5)
      (idx := 1817) (addr := elay.eb + 24) (by omega) hpc5 dec_1817
      (by rw [(hr5 .x5).trans hx5_4, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      he24w.1 he24w.2.1 he24w.2.2
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_j_ex (regions := regions) (s := s6)
      (idx := 1818) (target := lbl_en_next) (by omega) hpc6 dec_1818
      (pc_jal_bwd (off := 2097092) (by decide) (by decide) (by omega) (by simp [lbl_en_next]))
    have hregs7 : FPRegs elay.toFPLayout s7 :=
      FPRegs.of_sregs (fun reg _ => (hr7 reg).trans ((hr6 reg).trans (hr5 reg))) hregs4
    have hmem7 : MemOnlyIn s s7 (elay.eb + 24) (elay.eb + 32) := fun addr ha hnr => by
      rw [rdW_of_mem_eq hm7, hfr6 addr ha (by omega), rdW_of_mem_eq (hm5.trans hm4_s)]
    refine ⟨s7, (hr_pre.thenDo (((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7))).mono
      (by unfold cyEnUp; omega) (by unfold cyEnUp; omega),
      hregs7,
      fun _ => ⟨hpc7, hmem7, by rw [rdW_of_mem_eq hm7, hwr6, hr5 .x6, hx6_4]⟩,
      fun heq => by omega⟩
  · -- Branch taken: 1816 -> 1819 -> 1820 -> 1821 (ret)
    have heq : r + 1 = b - a := by omega
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4)
      (idx := 1816) (target := 1819) (by omega) hpc4 dec_1816
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_4, hx7_4, bv64_bge_true_of_ge (by omega) (by omega), hpc4]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg s4.setPC (pc_branch_fwd (idx := 1816) (off := 12) (target := 1819) (by decide) (by omega)))
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
      (idx := 1819) (addr := elay.sb + 240) (by omega) hpc5 dec_1819
      (by rw [(hr5 .x21).trans hregs4.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_6v : s6.getReg .x5 = BitVec.ofNat 64 elay.eb := by
      rw [hx5_6, rdW_of_mem_eq (hm5.trans hm4_s), hptrs.heb]
    obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
      (idx := 1820) (addr := elay.eb + 0) (by omega) hpc6 dec_1820
      (by rw [hx5_6v, sext12_zero, BitVec.add_zero, Nat.add_zero])
      he0.1 he0.2.1 he0.2.2 (by decide)
    have hx1_7v : s7.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := by
      rw [hx1_7, rdW_of_mem_eq (hm6.trans (hm5.trans hm4_s)), hra_mem]
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_ret_ex (regions := regions) (s := s7)
      (idx := 1821) (target := ret) (by omega) hpc7 dec_1821 hx1_7v hret
    have hregs8 : FPRegs elay.toFPLayout s8 :=
      FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x1 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr8 reg).trans ((hr7 reg hne.2).trans ((hr6 reg hne.1).trans (hr5 reg)))) hregs4
    refine ⟨s8, (hr_pre.thenDo ((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8))).mono
      (by unfold cyEnUp; omega) (by unfold cyEnUp; omega),
      hregs8, fun h => by omega,
      fun _ => ⟨hpc8, hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4_s)))⟩⟩

-- =====================================================================
-- 2. run_en_next (1803..1811)
-- =====================================================================

/-- Increment `xArr[r]` by `1` and jump to `en_try` (`1647`). -/
theorem run_en_next {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr : Int} {s : State}
    (hr : r < FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr + 1 < 2 ^ 63)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : rdW s (elay.xAddr r) = BitVec.ofInt 64 xr) :
    ∃ sf : State, GuardedRunsLe regions s sf cyEnNext cyEnNext ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) ∧
      FPRegs elay.toFPLayout sf ∧
      MemOnlyIn s sf (elay.xAddr r) (elay.xAddr r + 8) ∧
      rdW sf (elay.xAddr r) = BitVec.ofInt 64 (xr + 1) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have hxr_r := elay.xArr_ok.toRead.word hr
  have hxr_w := elay.xArr_ok.word hr
  -- 1803..1807: load eb, r, ptr_X, compute xAddr r
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1803) (addr := elay.sb + 240) (by omega) hpc dec_1803
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1804) (addr := elay.eb + 24) (by omega) hpc1 dec_1804
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_2, rdW_of_mem_eq hm1, hcur]
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 1805) (addr := elay.eb + 64) (by omega) hpc2 dec_1805
    (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  have hx7_3v : s3.getReg .x7 = BitVec.ofNat 64 elay.xBase := by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hpx]
  obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_slli3_nat_ex (idx := 1806) (rd := .x29)
    (by omega) hpc3 dec_1806 ((hr3 .x6 (by decide)).trans hx6_2v) (by omega) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (idx := 1807) (rd := .x7)
    (by omega) hpc4 dec_1807 ((hr4 .x7 (by decide)).trans hx7_3v) hx29_4 (by decide)
  -- 1808..1810: LD x28, 0(x7); ADDI x28, x28, 1; SD x7, x28, 0
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
    (idx := 1808) (addr := elay.xAddr r) (by omega) hpc5 dec_1808
    (by rw [hx7_5, sext12_zero, BitVec.add_zero]; rfl)
    hxr_r.1 hxr_r.2.1 hxr_r.2.2 (by decide)
  have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hx28_6v : s6.getReg .x28 = BitVec.ofInt 64 xr := by rw [hx28_6, rdW_of_mem_eq hm5_s, hxr_mem]
  obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6)
    (idx := 1809) (rd := .x28) (val := BitVec.ofInt 64 (xr + 1)) (by omega) hpc6 dec_1809
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr, signExtend12]; rw [hx28_6v, bv64_ofInt_add_one hxr_lo hxr_hi]) (by decide)
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7)
    (idx := 1810) (addr := elay.xAddr r) (by omega) hpc7 dec_1810
    (by rw [(hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5), sext12_zero, BitVec.add_zero]; rfl)
    hxr_w.1 hxr_w.2.1 hxr_w.2.2
  obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8)
    (idx := 1811) (target := lbl_en_try) (by omega) hpc8 dec_1811
    (pc_jal_bwd (off := 2096496) (by decide) (by decide) (by omega) (by simp [lbl_en_try]))
  have hregs9 : FPRegs elay.toFPLayout s9 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 reg).trans ((hr8 reg).trans ((hr7 reg hne.2.2.2.1).trans ((hr6 reg hne.2.2.2.1).trans
        ((hr5 reg hne.2.2.1).trans ((hr4 reg hne.2.2.2.2).trans ((hr3 reg hne.2.2.1).trans
          ((hr2 reg hne.2.1).trans (hr1 reg hne.1))))))))) hregs
  have hmem9 : MemOnlyIn s s9 (elay.xAddr r) (elay.xAddr r + 8) := fun addr ha hnr => by
    rw [rdW_of_mem_eq hm9, hfr8 addr ha (by omega), rdW_of_mem_eq (hm7.trans (hm6.trans hm5_s))]
  have hrun := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
  exact ⟨s9, hrun.mono (by unfold cyEnNext; omega) (by unfold cyEnNext; simp only [instructionCycles]; omega),
    hpc9, hregs9, hmem9, by rw [rdW_of_mem_eq hm9, hwr8, hx28_7]⟩

-- =====================================================================
-- 3. run_en_leaf (1773..1802)
-- =====================================================================

/-- Leaf check `en_leaf` (`1773..1802` → `en_next` 1803):
if `nz = false`, preserves `bestRem`/`bestX`;
if `nz = true`, compares `rho = rem0 - rem_0` against `bestRem` and updates `bestRem`/`bestX`/`best_valid` iff `rho < bestRem`. -/
theorem run_en_leaf {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat} {nz : Bool}
    {rem0 rem_0 bestRem : Int} {x : Nat → Int} {s : State}
    (hq_pos : 0 < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 59)
    (hrem0_nn : 0 ≤ rem0) (hrem0_lt : rem0 < 2 ^ (64 * FP_L_W - 1))
    (hrem_pos : 0 < rem_0) (hrem_le : rem_0 ≤ rem0)
    (hbr_nn : 0 ≤ bestRem) (hbr_le : bestRem ≤ rem0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_leaf))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 elay.eb)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (if nz then 1 else 0))
    (hrem0_mem : getS s elay.rem0Addr FP_L_W = rem0)
    (hrem_mem : getS s (elay.remAddr 0) FP_L_W = rem_0)
    (hbr_mem : getS s elay.bestRemAddr FP_L_W = bestRem)
    (hx_mem : ∀ t < b - a, rdW s (elay.xAddr t) = BitVec.ofInt 64 (x t)) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEnLeaf (b - a)) (cyEnLeaf (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr =>
        EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
        InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
        InRange addr elay.bestXBase (elay.bestXBase + 8 * FP_MAX_Q)) ∧
      (if nz ∧ rem0 - rem_0 < bestRem then
        getS sf elay.bestRemAddr FP_L_W = rem0 - rem_0 ∧
        (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (x t))
      else
        getS sf elay.bestRemAddr FP_L_W = bestRem ∧
        (∀ t < b - a, rdW sf (elay.bestXAddr t) = rdW s (elay.bestXAddr t))) := by
  have he112 := elay.ehdr_ok.toRead.word (show 14 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have he72 := elay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he40w := elay.ehdr_ok.word (show 5 < 16 by decide)
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by
    simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hbr_ok := elay.bestRem_ok
  have hr0_ok := elay.rem0_ok
  have hrem0_ok := elay.remAddr_ok (r := 0) (Nat.zero_le _)
  have hsb_lt := elay.sb_lt_pow64
  have hlt_all := elay.enumEnd_lt_pow64
  have hdisj_tse_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  by_cases hnz : nz = false
  · -- Zero vector: 1773 BEQ taken -> 1803 (en_next)
    subst hnz
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 1773) (target := lbl_en_next) (by omega) hpc dec_1773
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, getReg_x0]; simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, hpc]
          exact congrArg s.setPC (pc_branch_fwd (idx := 1773) (off := 120) (target := 1803) (by decide) (by omega)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by unfold cyEnLeaf; omega) (by unfold cyEnLeaf; omega),
      hpc1, FPRegs.of_sregs (fun reg _ => hr1 reg) hregs, MemExcept.of_mem_eq hm1 _, ?_⟩
    simp only [Bool.false_eq_true, false_and, ite_false]
    exact ⟨by rw [getS_of_mem_eq hm1, hbr_mem], fun t _ => rdW_of_mem_eq hm1 _⟩
  · -- Nonzero vector: nz = true
    have hnz_t : nz = true := by cases nz <;> simp_all
    subst hnz_t
    -- 1773: BEQ not taken -> 1774
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 1773) (target := 1774) (by omega) hpc dec_1773
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, getReg_x0]; simp only [ite_true]
          have hne : (BitVec.ofNat 64 1 == 0#64) = false := by decide
          rw [hne]; simp only [Bool.false_eq_true, ite_false, hpc]; exact congrArg s.setPC (pc_add4 1773))
    -- 1774..1776: taddr(x10, 14)
    obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1774) (slot := 14)
      (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hpc1 ((hr1 .x18).trans hregs.hx18) ((hr1 .x22).trans hregs.hx22) dec_1774 dec_1775 dec_1776
    -- 1777..1779: LD x11, 112(x5); LD x12, 96(x5); MV x13, x9
    obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1777) (addr := elay.eb + 112) (by omega) hpc2 dec_1777
      (by rw [(hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5), show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
      he112.1 he112.2.1 he112.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 1778) (addr := elay.eb + 96) (by omega) hpc3 dec_1778
      (by rw [(hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)),
              show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      he96.1 he96.2.1 he96.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_addi_nat_ex (idx := 1779) (rd := .x13) (off := 0)
      (by omega) hpc4 dec_1779
      ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9).trans hregs.hx9))))
      (by decide) (by decide) (by decide)
    -- 1780: JAL bi_sub -> T_SE = rem0 - remArr[0]
    obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (s := s5)
      (idx := 1780) (target := lbl_bi_sub) (by omega) hpc5 dec_1780
      (pc_jal_bwd (off := 2090636) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hx10_6 : s6.getReg .x10 = BitVec.ofNat 64 (elay.slot 14) :=
      (hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2)))
    have hx11_6 : s6.getReg .x11 = BitVec.ofNat 64 elay.rem0Addr := by
      rw [(hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans hx11_3)),
          rdW_of_mem_eq (hm2.trans hm1), hptrs.hpr0]
    have hx12_6 : s6.getReg .x12 = BitVec.ofNat 64 (elay.remAddr 0) := by
      rw [(hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_4),
          rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hprem]
      simp [EnumLayout.remAddr]
    have hx13_6 : s6.getReg .x13 = BitVec.ofNat 64 FP_L_W := by
      rw [(hr6 .x13 (by decide)).trans hx13_5, Nat.add_zero]
    have hdisj_sub1 : elay.slot 14 + 8 * FP_L_W ≤ elay.rem0Addr ∨ elay.rem0Addr + 8 * FP_L_W ≤ elay.slot 14 := Or.inl (by
      simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase,
        EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hdisj_tse_eb ⊢; omega)
    have hdisj_sub2 : elay.slot 14 + 8 * FP_L_W ≤ elay.remAddr 0 ∨ elay.remAddr 0 + 8 * FP_L_W ≤ elay.slot 14 := Or.inl (by
      simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
        EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hdisj_tse_eb ⊢; omega)
    obtain ⟨s7, r7, hpc7, hreg7, hmem7, hsub7⟩ := run_bi_sub htse_ok hr0_ok.toRead hrem0_ok.toRead
      (Or.inr hdisj_sub1) (Or.inr hdisj_sub2) (by omega) (by omega) hpc6 hx1_6 hx10_6 hx11_6 hx12_6 hx13_6
    have htse_val : getS s7 (elay.slot 14) FP_L_W = rem0 - rem_0 := by
      have h1 := getS_sub_of_mod hLW_pos hsub7
        (by rw [getS_of_mem_eq hm6_s, hrem0_mem, getS_of_mem_eq hm6_s, hrem_mem]; omega)
        (by rw [getS_of_mem_eq hm6_s, hrem0_mem, getS_of_mem_eq hm6_s, hrem_mem]; omega)
      rw [h1, getS_of_mem_eq hm6_s, hrem0_mem, getS_of_mem_eq hm6_s, hrem_mem]
    have hmem7_ex : MemExcept s s7 (EnumScratchMod elay) :=
      (MemExcept.of_mem_eq hm6_s _).trans ((MemExcept.of_memOnlyIn_range hmem7).mono fun addr ha =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega,
          by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩)))
    have hregs7 : FPRegs elay.toFPLayout s7 :=
      FPRegs.of_leaf hreg7 (FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr6 reg hne.2.2.2.2).trans ((hr5 reg hne.2.2.2.1).trans ((hr4 reg hne.2.2.1).trans
          ((hr3 reg hne.2.1).trans ((hr2 reg hne.1).trans (hr1 reg)))))) hregs)
    have hptrs7 : EnumPtrs elay a b s7 :=
      enumPtrs_of_levelMod (r := 0) (by omega) hptrs (hmem7_ex.mono fun _ h => Or.inl h)
    -- 1781..1787: bi_cmp_s(T_SE, bestRem, L_W)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1781) (slot := 14)
      (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hpc7 hregs7.hx18 hregs7.hx22 dec_1781 dec_1782 dec_1783
    obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_eb_ptr_ex (elay := elay) (idx := 1784) (ptr_slot := 104)
      (val := elay.bestRemAddr) (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) rfl
      hpc8 ((hr8 .x21 (by decide)).trans hregs7.hx21) (by rw [rdW_of_mem_eq hm8, hptrs7.heb])
      (by rw [rdW_of_mem_eq hm8, hptrs7.hpbr]) dec_1784 dec_1785
    obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_addi_nat_ex (idx := 1786) (rd := .x12) (off := 0)
      (by omega) hpc9 dec_1786 ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9))
      (by decide) (by decide) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (s := s10)
      (idx := 1787) (target := lbl_bi_cmp_s) (by omega) hpc10 dec_1787
      (pc_jal_bwd (off := 2090728) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
    have hm11_7 : s11.mem = s7.mem := hm11.trans (hm10.trans (hm9.trans hm8))
    obtain ⟨s12, r12, hpc12, hm12, hreg12, hcmp12⟩ := run_bi_cmp_s htse_ok.toRead hbr_ok.toRead
      hLW_pos (by omega) (by omega) hpc11 hx1_11
      ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
      ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans hx11_9))
      (by rw [(hr11 .x12 (by decide)).trans hx12_10, Nat.add_zero])
    have hm12_7 : s12.mem = s7.mem := hm12.trans hm11_7
    have hregs12 : FPRegs elay.toFPLayout s12 :=
      FPRegs.of_sregs (fun reg hreg => by
        have hleaf : IsNotLeafTemp reg ∧ reg ≠ .x10 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by decide⟩
        have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hreg12 reg hleaf.1 hleaf.2).trans ((hr11 reg hne.2.2.2).trans ((hr10 reg hne.2.2.1).trans
          ((hr9 reg hne.2.1).trans (hr8 reg hne.1))))) hregs7
    have hbr_7 : getS s7 elay.bestRemAddr FP_L_W = bestRem := by
      rw [hmem7_ex.getS_eq hbr_ok.lt_pow64 (fun w hw h => by
        unfold EnumScratchMod InRange at h
        simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
          EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hdisj_tse_eb
        rcases h with h|h|h|h <;> omega), hbr_mem]
    have hcmp_val : s12.getReg .x10 = (if rem0 - rem_0 < bestRem then BitVec.ofInt 64 (-1)
        else if bestRem < rem0 - rem_0 then 1#64 else 0#64) := by
      rw [hcmp12, getS_of_mem_eq hm11_7, htse_val, getS_of_mem_eq hm11_7, hbr_7]
    have hr_to12 := ((((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo
      ((((r8.thenDo r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo r12))
    by_cases hlt : rem0 - rem_0 < bestRem
    · -- Strictly better! 1788 BGE not taken -> 1789..1802
      have hx10_m1 : s12.getReg .x10 = BitVec.ofInt 64 (-1) := by rw [hcmp_val, if_pos hlt]
      obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_br_ex (regions := regions) (s := s12)
        (idx := 1788) (target := 1789) (by omega) hpc12 dec_1788
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx10_m1, getReg_x0]
            have hslt : (BitVec.ofInt 64 (-1)).slt 0#64 = true := by decide
            rw [hslt]; simp only [not_true_eq_false, ite_false, hpc12]; exact congrArg s12.setPC (pc_add4 1788))
      -- 1789..1795: bi_copy(bestRem, T_SE, L_W)
      obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_eb_ptr_ex (elay := elay) (idx := 1789) (ptr_slot := 104)
        (val := elay.bestRemAddr) (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) rfl
        hpc13 ((hr13 .x21).trans hregs12.hx21)
        (by rw [rdW_of_mem_eq (hm13.trans hm12_7), hptrs7.heb])
        (by rw [rdW_of_mem_eq (hm13.trans hm12_7), hptrs7.hpbr]) dec_1789 dec_1790
      obtain ⟨s15, r15, hpc15, hm15, hx11_15, hr15⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1791) (slot := 14)
        (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
        hpc14 ((hr14 .x18 (by decide)).trans ((hr13 .x18).trans hregs12.hx18))
        ((hr14 .x22 (by decide)).trans ((hr13 .x22).trans hregs12.hx22)) dec_1791 dec_1792 dec_1793
      obtain ⟨s16, r16, hpc16, hm16, hx12_16, hr16⟩ := step_addi_nat_ex (idx := 1794) (rd := .x12) (off := 0)
        (by omega) hpc15 dec_1794
        ((hr15 .x9 (by decide)).trans ((hr14 .x9 (by decide)).trans ((hr13 .x9).trans hregs12.hx9)))
        (by decide) (by decide) (by decide)
      obtain ⟨s17, r17, hpc17, hm17, hx1_17, hr17⟩ := step_jal_ex (regions := regions) (s := s16)
        (idx := 1795) (target := lbl_bi_copy) (by omega) hpc16 dec_1795
        (pc_jal_bwd (off := 2090368) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
      have hm17_7 : s17.mem = s7.mem := hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans hm12_7))))
      have hdisj_br_tse : elay.bestRemAddr + 8 * FP_L_W ≤ elay.slot 14 ∨ elay.slot 14 + 8 * FP_L_W ≤ elay.bestRemAddr := Or.inr (by
        simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
          EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hdisj_tse_eb ⊢; omega)
      obtain ⟨s18, r18, hpc18, hreg18, hmem18, hcp18⟩ := run_bi_copy hbr_ok htse_ok.toRead (Or.inr hdisj_br_tse)
        (by omega) (by omega) hpc17 hx1_17
        ((hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans hx10_14)))
        ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans hx11_15))
        (by rw [(hr17 .x12 (by decide)).trans hx12_16, Nat.add_zero])
      have hregs18 : FPRegs elay.toFPLayout s18 :=
        FPRegs.of_leaf hreg18 (FPRegs.of_sregs (fun reg hreg => by
          have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr17 reg hne.2.2.2).trans ((hr16 reg hne.2.2.1).trans ((hr15 reg hne.2.1).trans
            ((hr14 reg hne.1).trans (hr13 reg))))) hregs12)
      have hbr_18 : getS s18 elay.bestRemAddr FP_L_W = rem0 - rem_0 := by
        rw [hcp18.2, getS_of_mem_eq hm17_7, htse_val]
      -- 1796..1802: best_valid := 1, bi_copy(bestX, xArr, q)
      have hmem18_7 : MemExcept s7 s18 (fun addr => InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W)) :=
        (MemExcept.of_mem_eq hm17_7 _).trans (MemExcept.of_memOnlyIn_range hmem18)
      have hptrs18 : EnumPtrs elay a b s18 :=
        enumPtrs_of_levelMod (r := 0) (by omega) hptrs7
          (hmem18_7.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
      obtain ⟨s19, r19, hpc19, hm19, hx5_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
        (idx := 1796) (addr := elay.sb + 240) (by omega) hpc18 dec_1796
        (by rw [hregs18.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
        hs240.1 hs240.2.1 hs240.2.2 (by decide)
      have hx5_19v : s19.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_19.trans hptrs18.heb
      obtain ⟨s20, r20, hpc20, hm20, hx6_20, hr20⟩ := step_li_nat_ex (idx := 1797) (rd := .x6) (rd_nat := 1)
        (by omega) hpc19 dec_1797 (by decide) (by decide) (by decide)
      obtain ⟨s21, r21, hpc21, hwr21, hfr21, hr21⟩ := step_sd_ex (regions := regions) (s := s20)
        (idx := 1798) (addr := elay.eb + 40) (by omega) hpc20 dec_1798
        (by rw [(hr20 .x5 (by decide)).trans hx5_19v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
        he40w.1 he40w.2.1 he40w.2.2
      have hx5_21 : s21.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr21 .x5).trans ((hr20 .x5 (by decide)).trans hx5_19v)
      obtain ⟨s22, r22, hpc22, hm22, hx10_22, hr22⟩ := step_ld_ex (regions := regions) (s := s21)
        (idx := 1799) (addr := elay.eb + 72) (by omega) hpc21 dec_1799
        (by rw [hx5_21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
        he72.1 he72.2.1 he72.2.2 (by decide)
      obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_ld_ex (regions := regions) (s := s22)
        (idx := 1800) (addr := elay.eb + 64) (by omega) hpc22 dec_1800
        (by rw [(hr22 .x5 (by decide)).trans hx5_21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        he64.1 he64.2.1 he64.2.2 (by decide)
      obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_ld_ex (regions := regions) (s := s23)
        (idx := 1801) (addr := elay.eb + 48) (by omega) hpc23 dec_1801
        (by rw [(hr23 .x5 (by decide)).trans ((hr22 .x5 (by decide)).trans hx5_21), show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
        he48.1 he48.2.1 he48.2.2 (by decide)
      obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_jal_ex (regions := regions) (s := s24)
        (idx := 1802) (target := lbl_bi_copy) (by omega) hpc24 dec_1802
        (pc_jal_bwd (off := 2090340) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
      have hmem25_18 : MemExcept s18 s25 (fun addr => addr = elay.eb + 40) := fun addr ha hnr => by
        rw [rdW_of_mem_eq (hm25.trans (hm24.trans (hm23.trans hm22))), hfr21 addr ha hnr,
            rdW_of_mem_eq (hm20.trans hm19)]
      have hbx_q : BufOk regions elay.bestXBase (b - a) true := elay.bestXArr_ok.sub (off := 0) (n := b - a) (by omega)
      have hx_q : BufOk regions elay.xBase (b - a) false := (elay.xArr_ok.sub (off := 0) (n := b - a) (by omega)).toRead
      have hdisj_bx_x : elay.bestXBase + 8 * (b - a) ≤ elay.xBase ∨ elay.xBase + 8 * (b - a) ≤ elay.bestXBase :=
        Or.inr (by simp only [EnumLayout.bestXBase]; omega)
      obtain ⟨s26, r26, hpc26, hreg26, hmem26, hcp26⟩ := run_bi_copy hbx_q hx_q (Or.inr hdisj_bx_x)
        (by omega) (by omega) hpc25 hx1_25
        (by rw [(hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans hx10_22)),
                hfr21 (elay.eb + 72) (by have := elay.ehdr_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq (hm20.trans hm19), hptrs18.hpbx])
        (by rw [(hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans hx11_23), rdW_of_mem_eq hm22,
                hfr21 (elay.eb + 64) (by have := elay.ehdr_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq (hm20.trans hm19), hptrs18.hpx])
        (by rw [(hr25 .x12 (by decide)).trans hx12_24, rdW_of_mem_eq (hm23.trans hm22),
                hfr21 (elay.eb + 48) (by have := elay.ehdr_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq (hm20.trans hm19), hptrs18.hq])
      have hregs26 : FPRegs elay.toFPLayout s26 :=
        FPRegs.of_leaf hreg26 (FPRegs.of_sregs (fun reg hreg => by
          have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr25 reg hne.2.2.2.2.2).trans ((hr24 reg hne.2.2.2.2.1).trans ((hr23 reg hne.2.2.2.1).trans
            ((hr22 reg hne.2.2.1).trans ((hr21 reg).trans ((hr20 reg hne.2.1).trans (hr19 reg hne.1))))))) hregs18)
      have hmem_all : MemExcept s s26 (fun addr =>
          EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
          InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
          InRange addr elay.bestXBase (elay.bestXBase + 8 * FP_MAX_Q)) :=
        ((hmem7_ex.mono fun _ h => Or.inl h).trans (hmem18_7.mono fun _ h => Or.inr (Or.inr (Or.inl h)))).trans
          ((hmem25_18.mono fun _ h => Or.inr (Or.inl h)).trans
            ((MemExcept.of_memOnlyIn_range hmem26).mono fun addr ha => Or.inr (Or.inr (Or.inr ⟨ha.1, by unfold InRange at ha; omega⟩))))
      have hbr_26 : getS s26 elay.bestRemAddr FP_L_W = rem0 - rem_0 := by
        rw [(MemExcept.of_memOnlyIn_range hmem26).getS_eq hbr_ok.lt_pow64 (fun w hw h => by
              unfold InRange at h
              simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
                EnumLayout.bestXBase] at h; omega),
            hmem25_18.getS_eq hbr_ok.lt_pow64 (fun w hw h => by
              simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
                EnumLayout.bestXBase, EnumLayout.xBase] at h; omega),
            hbr_18]
      have hbx_26 : ∀ t < b - a, rdW s26 (elay.bestXAddr t) = BitVec.ofInt 64 (x t) := fun t ht => by
        rw [show elay.bestXAddr t = elay.bestXBase + 8 * t from rfl, rdW_eq_of_getU_eq hcp26.1 t ht]
        have hx_25 : rdW s25 (elay.xBase + 8 * t) = rdW s (elay.xBase + 8 * t) := by
          rw [hmem25_18 (elay.xBase + 8 * t) (by have := elay.xArr_ok.lt_pow64; omega) (by simp only [EnumLayout.xBase]; omega),
              hmem18_7 (elay.xBase + 8 * t) (by have := elay.xArr_ok.lt_pow64; omega) (fun h => by
                unfold InRange at h
                simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
                  EnumLayout.bestXBase] at h; omega),
              hmem7_ex (elay.xBase + 8 * t) (by have := elay.xArr_ok.lt_pow64; omega) (fun h => by
                unfold EnumScratchMod InRange at h
                simp only [EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hdisj_tse_eb
                rcases h with h|h|h|h <;> omega)]
        rw [hx_25]; exact hx_mem t ht
      have hrun_tail1 := (((((GuardedRunsLe.of_exact r13).thenDo r14).thenDo r15).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo r18
      have hrun_tail2 := (((((((GuardedRunsLe.of_exact r19).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo
        (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).thenDo
        (GuardedRunsLe.of_exact r25)).thenDo r26
      refine ⟨s26, ((hr_to12.thenDo hrun_tail1).thenDo hrun_tail2).mono (by unfold cyEnLeaf; omega) (by unfold cyEnLeaf; omega),
        hpc26, hregs26, hmem_all, ?_⟩
      simp only [true_and, hlt, ite_true]
      exact ⟨hbr_26, hbx_26⟩
    · -- Not strictly better: 1788 BGE taken -> 1803 (en_next)
      have hslt_f : (s12.getReg .x10).slt 0#64 = false := by
        rw [hcmp_val, if_neg hlt]
        split_ifs <;> decide
      obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_br_ex (regions := regions) (s := s12)
        (idx := 1788) (target := lbl_en_next) (by omega) hpc12 dec_1788
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_f]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc12]
            exact congrArg s12.setPC (pc_branch_fwd (idx := 1788) (off := 60) (target := 1803) (by decide) (by omega)))
      have hmem13 : MemExcept s s13 (EnumScratchMod elay) := hmem7_ex.trans (MemExcept.of_mem_eq (hm13.trans hm12_7) _)
      refine ⟨s13, (hr_to12.thenDo (GuardedRunsLe.of_exact r13)).mono (by unfold cyEnLeaf; omega) (by unfold cyEnLeaf; omega),
        hpc13, FPRegs.of_sregs (fun reg _ => hr13 reg) hregs12, hmem13.mono fun _ h => Or.inl h, ?_⟩
      simp only [true_and, hlt, ite_false]
      refine ⟨by rw [getS_of_mem_eq (hm13.trans hm12_7), hbr_7], fun t ht => ?_⟩
      exact hmem13 (elay.bestXAddr t) (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
        unfold EnumScratchMod InRange at h
        simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hdisj_tse_eb
        rcases h with h|h|h|h <;> omega)

end HermiteSVP.Gen
end Submission_GenFPEnumSteps
