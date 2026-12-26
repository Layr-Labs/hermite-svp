import Submission.LLLMathGen

section Submission_GenFPEnumTry

/-!
# Verified `en_try` Step (`run_en_try_exit` 1647..1656 & `run_en_try_body` 1647..1772)

100% parameter-invariant across all Layer 2 tracks (`dim-32..dim-1024`).
Computes `u = sj + x_r * 2^P`, `u2 = (u * u) / 2^P`, `term = (u2 * D[a + r]) / 2^P`,
`remArr[r] = remArr[r + 1] - term`, and dispatches cleanly to:
- `en_up (1812)` when `hi < x_r`,
- `en_next (1803)` when `remArr[r] ≤ 0`,
- `en_leaf (1773)` when `remArr[r] ≥ 1 ∧ r = 0`,
- `en_fresh (1425)` when `remArr[r] ≥ 1 ∧ r > 0`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def cyEnTryFail : Nat :=
  200 + (4 + 9 * FP_L_W) + (5 + 6 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS)) +
  2 * ((120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) + (4 + 9 * FP_L_W)) +
  (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)

def cyEnTryPass : Nat := cyEnTryFail + 40

private theorem mulsMod_to_enumScratch {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a : Nat}
    (h : InRange a (elay.slot 16) (elay.slot 16 + 16 * FP_L_W) ∨ MulsHdr elay.sb a ∨
         InRange a (elay.tb + 9 * (8 * FP_L_W)) (elay.tb + 11 * (8 * FP_L_W))) :
    EnumScratchMod elay a := by
  unfold EnumScratchMod
  unfold MulsHdr at h
  unfold InRange at h ⊢
  simp only [FPLayout.slot, FPLayout.tb] at h ⊢
  rcases h with h|(h|h|h|h)|h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- `en_try` exit (`1647..1656`): when `hi < xr`, jumps to `en_up (1812)` in `10` cycles with `sf.mem = s.mem`. -/
theorem run_en_try_exit {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr hi : Int} {s : State}
    (hr : r < FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < 2 ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < 2 ^ 63)
    (hgt : hi < xr)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : rdW s (elay.xAddr r) = BitVec.ofInt 64 xr)
    (hhi_mem : rdW s (elay.hiAddr r) = BitVec.ofInt 64 hi) :
    ∃ sf : State, GuardedRunsLe regions s sf 10 10 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_up) ∧
      FPRegs elay.toFPLayout sf ∧
      sf.mem = s.mem := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he80 := elay.ehdr_ok.toRead.word (show 10 < 16 by decide)
  have hxr_ok := elay.xArr_ok.toRead.word hr
  have hhi_ok := elay.hiArr_ok.toRead.word hr
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1647) (addr := elay.sb + 240) (by omega) hpc dec_1647
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1648) (addr := elay.eb + 24) (by omega) hpc1 dec_1648
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_slli3_nat_ex (idx := 1649) (rd := .x29)
    (by omega) hpc2 dec_1649 (by rw [hx6_2, rdW_of_mem_eq hm1, hcur]) (by omega) (by decide)
  have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
    (idx := 1650) (addr := elay.eb + 64) (by omega) hpc3 dec_1650
    (by rw [hx5_3, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (idx := 1651) (rd := .x7)
    (by omega) hpc4 dec_1651 (by rw [hx7_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpx])
    ((hr4 .x29 (by decide)).trans hx29_3) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
    (idx := 1652) (addr := elay.xAddr r) (by omega) hpc5 dec_1652
    (by rw [hx7_5, sext12_zero, BitVec.add_zero]; rfl) hxr_ok.1 hxr_ok.2.1 hxr_ok.2.2 (by decide)
  have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3))
  obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
    (idx := 1653) (addr := elay.eb + 80) (by omega) hpc6 dec_1653
    (by rw [hx5_6, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    he80.1 he80.2.1 he80.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_add_nat_ex (idx := 1654) (rd := .x30)
    (by omega) hpc7 dec_1654 (by rw [hx30_7, rdW_of_mem_eq (hm6.trans hm5_s), hptrs.hphi])
    ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans hx29_3)))) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 1655) (addr := elay.hiAddr r) (by omega) hpc8 dec_1655
    (by rw [hx30_8, sext12_zero, BitVec.add_zero]; rfl) hhi_ok.1 hhi_ok.2.1 hhi_ok.2.2 (by decide)
  have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s)))
  obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_br_ex (regions := regions) (s := s9)
    (idx := 1656) (target := lbl_en_up) (by omega) hpc9 dec_1656
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]
        rw [hx30_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans hm5_s))), hhi_mem,
            (hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans (by rw [hx28_6, rdW_of_mem_eq hm5_s, hxr_mem]))),
            bv64_ofInt_slt_iff hhi_lo hhi_hi hxr_lo hxr_hi, decide_eq_true hgt]; simp only [ite_true, hpc9]
        exact congrArg s9.setPC (pc_branch_fwd (idx := 1656) (off := 624) (target := 1812) (by decide) (by omega)))
  have hregs10 : FPRegs elay.toFPLayout s10 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 reg).trans ((hr9 reg hne.2.2.2.2.2).trans ((hr8 reg hne.2.2.2.2.2).trans ((hr7 reg hne.2.2.2.2.2).trans
        ((hr6 reg hne.2.2.2.1).trans ((hr5 reg hne.2.2.1).trans ((hr4 reg hne.2.2.1).trans ((hr3 reg hne.2.2.2.2.1).trans
          ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))))))))) hregs
  have hrun := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
  exact ⟨s10, hrun.mono le_rfl le_rfl, hpc10, hregs10, hm10.trans hm9_s⟩

/-- Opaque shorthands so `omega` never unfolds `(2 : Int) ^ FP_P` (`2^256`) in local hypotheses. -/
private def fpU (sj xr : Int) : Int := sj + xr * (2 : Int) ^ FP_P
private def fpU2 (sj xr : Int) : Int := (fpU sj xr * fpU sj xr) / (2 : Int) ^ FP_P

/-- Opaque bundle for `2 ^ (64 * FP_L_W - 1)` bounds so `omega` never scans giant powers of 2. -/
structure TryArithBounds (sj xr D_r rem : Int) : Prop where
  hu_bnd : |sj + xr * (2 : Int) ^ FP_P| < 2 ^ (64 * FP_L_W - 1)
  hu2_bnd : ((sj + xr * (2 : Int) ^ FP_P) * (sj + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P < 2 ^ (64 * FP_L_W - 1)
  hterm_bnd : fpTerm FP_P D_r sj xr < 2 ^ (64 * FP_L_W - 1)
  hrem_lo : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ rem - fpTerm FP_P D_r sj xr
  hrem_hi : rem - fpTerm FP_P D_r sj xr < 2 ^ (64 * FP_L_W - 1)

/-- Part 1a of `en_try` body (`1647..1686`): when `xr ≤ hi`, computes `T_SE = sj + xr * 2^P`. -/
private theorem run_en_try_u {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat}
    {xr hi sj D_r rem : Int} {s : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hPW_pos : 0 < FP_P_WORDS) (hPW_lt : FP_P_WORDS < FP_L_W) (hP_eq : FP_P = 64 * FP_P_WORDS)
    (hLW_lt : FP_L_W < 2 ^ 59)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < 2 ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < 2 ^ 63)
    (hle : xr ≤ hi)
    (hbnd : TryArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : rdW s (elay.xAddr r) = BitVec.ofInt 64 xr)
    (hhi_mem : rdW s (elay.hiAddr r) = BitVec.ofInt 64 hi)
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (75 + (4 + 9 * FP_L_W) + (5 + 6 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS)))
        (75 + (4 + 9 * FP_L_W) + (5 + 6 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS))) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1687) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumScratchMod elay) ∧
      getS sf (elay.slot 14) FP_L_W = fpU sj xr := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he80 := elay.ehdr_ok.toRead.word (show 10 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have hxr_ok := elay.xArr_ok.toRead.word (show r < FP_MAX_Q by omega)
  have hhi_ok := elay.hiArr_ok.toRead.word (show r < FP_MAX_Q by omega)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by
    simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have htsf_ok : BufOk regions (elay.slot 15) FP_L_W true := by
    simpa using elay.slot_ok (idx := 15) (w := 1) (by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hLW_pos : 0 < FP_L_W := by omega
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  -- 1647..1656: BLT not taken (xr <= hi)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1647) (addr := elay.sb + 240) (by omega) hpc dec_1647
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1648) (addr := elay.eb + 24) (by omega) hpc1 dec_1648
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_2, rdW_of_mem_eq hm1, hcur]
  obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_slli3_nat_ex (idx := 1649) (rd := .x29)
    (by omega) hpc2 dec_1649 hx6_2v (by omega) (by decide)
  have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v)
  have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 r := (hr3 .x6 (by decide)).trans hx6_2v
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
    (idx := 1650) (addr := elay.eb + 64) (by omega) hpc3 dec_1650
    (by rw [hx5_3, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (idx := 1651) (rd := .x7)
    (by omega) hpc4 dec_1651 (by rw [hx7_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpx])
    ((hr4 .x29 (by decide)).trans hx29_3) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
    (idx := 1652) (addr := elay.xAddr r) (by omega) hpc5 dec_1652
    (by rw [hx7_5, sext12_zero, BitVec.add_zero]; rfl) hxr_ok.1 hxr_ok.2.1 hxr_ok.2.2 (by decide)
  have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3))
  obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
    (idx := 1653) (addr := elay.eb + 80) (by omega) hpc6 dec_1653
    (by rw [hx5_6, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    he80.1 he80.2.1 he80.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_add_nat_ex (idx := 1654) (rd := .x30)
    (by omega) hpc7 dec_1654 (by rw [hx30_7, rdW_of_mem_eq (hm6.trans hm5_s), hptrs.hphi])
    ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans hx29_3)))) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 1655) (addr := elay.hiAddr r) (by omega) hpc8 dec_1655
    (by rw [hx30_8, sext12_zero, BitVec.add_zero]; rfl) hhi_ok.1 hhi_ok.2.1 hhi_ok.2.2 (by decide)
  have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s)))
  obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_br_ex (regions := regions) (s := s9)
    (idx := 1656) (target := 1657) (by omega) hpc9 dec_1656
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]
        rw [hx30_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans hm5_s))), hhi_mem,
            (hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans (by rw [hx28_6, rdW_of_mem_eq hm5_s, hxr_mem]))),
            bv64_ofInt_slt_iff hhi_lo hhi_hi hxr_lo hxr_hi, decide_eq_false (by omega)]
        simp only [Bool.false_eq_true, ite_false, hpc9]; exact congrArg s9.setPC (pc_add4 1656))
  have hm10_s : s10.mem = s.mem := hm10.trans hm9_s
  have hregs10 : FPRegs elay.toFPLayout s10 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 reg).trans ((hr9 reg hne.2.2.2.2.2).trans ((hr8 reg hne.2.2.2.2.2).trans ((hr7 reg hne.2.2.2.2.2).trans
        ((hr6 reg hne.2.2.2.1).trans ((hr5 reg hne.2.2.1).trans ((hr4 reg hne.2.2.1).trans ((hr3 reg hne.2.2.2.2.1).trans
          ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))))))))) hregs
  have hx5_10 : s10.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr10 .x5).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans hx5_6)))
  have hx6_10 : s10.getReg .x6 = BitVec.ofNat 64 r :=
    (hr10 .x6).trans ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans
      ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3))))))
  -- 1657..1664: bi_copy(T_SE, sjArr[r], L_W)
  obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ := step_mul_nat_ex (idx := 1657) (rd := .x7)
    (by omega) hpc10 dec_1657 hx6_10 hregs10.hx18 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_ld_ex (regions := regions) (s := s11)
    (idx := 1658) (addr := elay.eb + 120) (by omega) hpc11 dec_1658
    (by rw [(hr11 .x5 (by decide)).trans hx5_10, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx11_13, hr13⟩ := step_add_nat_ex (idx := 1659) (rd := .x11)
    (by omega) hpc12 dec_1659 (by rw [hx11_12, rdW_of_mem_eq (hm11.trans hm10_s), hptrs.hpsj])
    ((hr12 .x7 (by decide)).trans hx7_11) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1660) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc13 ((hr13 .x18 (by decide)).trans ((hr12 .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans hregs10.hx18)))
    ((hr13 .x22 (by decide)).trans ((hr12 .x22 (by decide)).trans ((hr11 .x22 (by decide)).trans hregs10.hx22))) dec_1660 dec_1661 dec_1662
  obtain ⟨s15, r15, hpc15, hm15, hx12_15, hr15⟩ := step_addi_nat_ex (idx := 1663) (rd := .x12) (off := 0)
    (by omega) hpc14 dec_1663 ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans hregs10.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (s := s15)
    (idx := 1664) (target := lbl_bi_copy) (by omega) hpc15 dec_1664
    (pc_jal_bwd (off := 2090892) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm16_s : s16.mem = s.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10_s)))))
  obtain ⟨s17, r17, hpc17, hreg17, hmem17, hcp17⟩ := run_bi_copy htse_ok hsj_ok.toRead
    (Or.inr (Or.inl (by
      simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase,
        FPLayout.slot] at hge_eb ⊢; omega)))
    (by omega) (by omega) hpc16 hx1_16
    ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans hx10_14))
    ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans hx11_13)))
    (by rw [(hr16 .x12 (by decide)).trans hx12_15, Nat.add_zero])
  have htse_17 : getS s17 (elay.slot 14) FP_L_W = sj := by
    rw [hcp17.2, getS_of_mem_eq hm16_s, hsj_mem]
  have hmem17_ex : MemExcept s s17 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq hm16_s _).trans ((MemExcept.of_memOnlyIn_range hmem17).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩)))
  have hregs17 : FPRegs elay.toFPLayout s17 :=
    FPRegs.of_leaf hreg17 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr16 reg hne.2.2.2.2).trans ((hr15 reg hne.2.2.2.1).trans ((hr14 reg hne.2.1).trans
        ((hr13 reg hne.2.2.1).trans ((hr12 reg hne.2.2.1).trans (hr11 reg hne.1)))))) hregs10)
  have hptrs17 : EnumPtrs elay a b s17 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem17_ex.mono fun _ h => Or.inl h)
  -- 1665..1675: bi_set_i64(T_SF, xArr[r], L_W - P_words)
  have hcur17 : rdW s17 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem17_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hxr17 : rdW s17 (elay.xAddr r) = BitVec.ofInt 64 xr := by
    rw [hmem17_ex (elay.xAddr r) (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega), hxr_mem]
  obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_ld_ex (regions := regions) (s := s17)
    (idx := 1665) (addr := elay.sb + 240) (by omega) hpc17 dec_1665
    (by rw [hregs17.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_18v : s18.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_18.trans hptrs17.heb
  obtain ⟨s19, r19, hpc19, hm19, hx6_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
    (idx := 1666) (addr := elay.eb + 24) (by omega) hpc18 dec_1666
    (by rw [hx5_18v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx29_20, hr20⟩ := step_slli3_nat_ex (idx := 1667) (rd := .x29)
    (by omega) hpc19 dec_1667 (by rw [hx6_19, rdW_of_mem_eq hm18, hcur17]) (by omega) (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx7_21, hr21⟩ := step_ld_ex (regions := regions) (s := s20)
    (idx := 1668) (addr := elay.eb + 64) (by omega) hpc20 dec_1668
    (by rw [(hr20 .x5 (by decide)).trans ((hr19 .x5 (by decide)).trans hx5_18v),
            show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx7_22, hr22⟩ := step_add_nat_ex (idx := 1669) (rd := .x7)
    (by omega) hpc21 dec_1669 (by rw [hx7_21, rdW_of_mem_eq (hm20.trans (hm19.trans hm18)), hptrs17.hpx])
    ((hr21 .x29 (by decide)).trans hx29_20) (by decide)
  obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_ld_ex (regions := regions) (s := s22)
    (idx := 1670) (addr := elay.xAddr r) (by omega) hpc22 dec_1670
    (by rw [hx7_22, sext12_zero, BitVec.add_zero]; rfl) hxr_ok.1 hxr_ok.2.1 hxr_ok.2.2 (by decide)
  have hm23_17 : s23.mem = s17.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18))))
  have hregs23 : FPRegs elay.toFPLayout s23 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x11 ∧ reg ≠ .x29 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr23 reg hne.2.2.2.1).trans ((hr22 reg hne.2.2.1).trans ((hr21 reg hne.2.2.1).trans
        ((hr20 reg hne.2.2.2.2).trans ((hr19 reg hne.2.1).trans (hr18 reg hne.1)))))) hregs17
  obtain ⟨s24, r24, hpc24, hm24, hx10_24, hr24⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1671) (slot := 15)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc23 hregs23.hx18 hregs23.hx22 dec_1671 dec_1672 dec_1673
  obtain ⟨s25, r25, hpc25, hm25, hx12_25, hr25⟩ := step_li_nat_ex (idx := 1674) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
    (by omega) hpc24 dec_1674 (by decide) (by decide) (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx1_26, hr26⟩ := step_jal_ex (regions := regions) (s := s25)
    (idx := 1675) (target := lbl_bi_set_i64) (by omega) hpc25 dec_1675
    (pc_jal_bwd (off := 2090888) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64])) (by decide)
  have hm26_17 : s26.mem = s17.mem := hm26.trans (hm25.trans (hm24.trans hm23_17))
  have htsf_hi_ok : BufOk regions (elay.slot 15) (FP_L_W - FP_P_WORDS) true :=
    htsf_ok.sub (off := 0) (n := FP_L_W - FP_P_WORDS) (by omega)
  obtain ⟨s27, r27, hpc27, hreg27, hmem27, hset27⟩ := run_bi_set_i64 htsf_hi_ok (by omega) (by omega) (by omega) hpc26 hx1_26
    ((hr26 .x10 (by decide)).trans ((hr25 .x10 (by decide)).trans hx10_24))
    ((hr26 .x11 (by decide)).trans ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans (by rw [hx11_23, rdW_of_mem_eq (hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18)))), hxr17]))))
    ((hr26 .x12 (by decide)).trans hx12_25)
  have htsf_27 : getS s27 (elay.slot 15) (FP_L_W - FP_P_WORDS) = xr := by
    rw [hset27, bv64_toInt_ofInt hxr_lo hxr_hi]
  have hregs27 : FPRegs elay.toFPLayout s27 :=
    FPRegs.of_leaf hreg27 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr26 reg hne.2.2).trans ((hr25 reg hne.2.1).trans (hr24 reg hne.1))) hregs23)
  -- 1676..1686: bi_add(T_SE + 8*P_words, T_SE + 8*P_words, T_SF, L_W - P_words) -> T_SE = u
  obtain ⟨s28, r28, hpc28, hm28, hx10_28, hr28⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1676) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc27 hregs27.hx18 hregs27.hx22 dec_1676 dec_1677 dec_1678
  obtain ⟨s29, r29, hpc29, hm29, hx7_29, hr29⟩ := step_li_nat_ex (idx := 1679) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpc28 dec_1679 (by decide) (by decide) (by decide)
  obtain ⟨s30, r30, hpc30, hm30, hx10_30, hr30⟩ := step_add_nat_ex (idx := 1680) (rd := .x10)
    (by omega) hpc29 dec_1680 ((hr29 .x10 (by decide)).trans hx10_28) hx7_29 (by decide)
  obtain ⟨s31, r31, hpc31, hm31, hx11_31, hr31⟩ := step_addi_nat_ex (idx := 1681) (rd := .x11) (off := 0)
    (by omega) hpc30 dec_1681 hx10_30 (by decide) (by decide) (by decide)
  have hregs31 : FPRegs elay.toFPLayout s31 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr31 reg hne.2.2).trans ((hr30 reg hne.2.1).trans ((hr29 reg hne.1).trans (hr28 reg hne.2.1)))) hregs27
  obtain ⟨s32, r32, hpc32, hm32, hx12_32, hr32⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1682) (slot := 15)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc31 hregs31.hx18 hregs31.hx22 dec_1682 dec_1683 dec_1684
  obtain ⟨s33, r33, hpc33, hm33, hx13_33, hr33⟩ := step_li_nat_ex (idx := 1685) (rd := .x13) (rd_nat := FP_L_W - FP_P_WORDS)
    (by omega) hpc32 dec_1685 (by decide) (by decide) (by decide)
  obtain ⟨s34, r34, hpc34, hm34, hx1_34, hr34⟩ := step_jal_ex (regions := regions) (s := s33)
    (idx := 1686) (target := lbl_bi_add) (by omega) hpc33 dec_1686
    (pc_jal_bwd (off := 2090940) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hm34_27 : s34.mem = s27.mem := hm34.trans (hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans hm28)))))
  have htse_hi_ok : BufOk regions (elay.slot 14 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
    htse_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by omega)
  obtain ⟨s35, r35, hpc35, hreg35, hmem35, hadd35⟩ := run_bi_add htse_hi_ok htse_hi_ok.toRead htsf_hi_ok.toRead
    (Or.inl rfl) (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by omega) (by omega) hpc34 hx1_34
    ((hr34 .x10 (by decide)).trans ((hr33 .x10 (by decide)).trans ((hr32 .x10 (by decide)).trans ((hr31 .x10 (by decide)).trans hx10_30))))
    (by rw [(hr34 .x11 (by decide)).trans ((hr33 .x11 (by decide)).trans ((hr32 .x11 (by decide)).trans hx11_31)), Nat.add_zero])
    ((hr34 .x12 (by decide)).trans ((hr33 .x12 (by decide)).trans hx12_32))
    ((hr34 .x13 (by decide)).trans hx13_33)
  have htse_34 : getS s34 (elay.slot 14) FP_L_W = sj := by
    rw [getS_of_mem_eq hm34_27, hmem27.getS_eq htse_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot]; omega)),
        getS_of_mem_eq hm26_17, htse_17]
  have htse_35 : getS s35 (elay.slot 14) FP_L_W = fpU sj xr := by
    have h1 := getS_add_high_limbs (s := s34) (s' := s35) (ptr := elay.slot 14) (pb := elay.slot 15)
      (P_words := FP_P_WORDS) (L := FP_L_W) hPW_lt
      (fun j hj => hmem35 _ (by have := htse_ok.lt_pow64; omega) (Or.inl (by omega)))
      hadd35
      (by rw [htse_34, getS_of_mem_eq hm34_27, htsf_27, ← hP_eq]; exact (abs_lt.mp hbnd.hu_bnd).1.le)
      (by rw [htse_34, getS_of_mem_eq hm34_27, htsf_27, ← hP_eq]; exact (abs_lt.mp hbnd.hu_bnd).2)
    rw [h1, htse_34, getS_of_mem_eq hm34_27, htsf_27, ← hP_eq]; rfl
  have hregs35 : FPRegs elay.toFPLayout s35 :=
    FPRegs.of_leaf hreg35 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr34 reg hne.2.2).trans ((hr33 reg hne.2.1).trans (hr32 reg hne.1))) hregs31)
  have hmem35_ex : MemExcept s s35 (EnumScratchMod elay) :=
    (hmem17_ex.trans ((MemExcept.of_mem_eq hm26_17 _).trans ((MemExcept.of_memOnlyIn_range hmem27).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))).trans
      ((MemExcept.of_mem_eq hm34_27 _).trans ((MemExcept.of_memOnlyIn_range hmem35).mono fun addr ha =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  have hrun_1 := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
  have hrun_2 := ((((((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
    r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo r17
  have hrun_3 := (((((((((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
    (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
    r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo r27
  have hrun_4 := (((((((r28.thenDo (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
    r32).thenDo (GuardedRunsLe.of_exact r33)).thenDo (GuardedRunsLe.of_exact r34)).thenDo r35)
  exact ⟨s35, (((hrun_1.thenDo hrun_2).thenDo hrun_3).thenDo hrun_4).mono
    (by omega) (by omega),
    hpc35, hregs35, hmem35_ex, htse_35⟩

/-- Part 1 of `en_try` body (`1647..1742`): when `xr ≤ hi`, computes `remArr[r] = rem - fpTerm P D_r sj xr`! -/
private theorem run_en_try_rem {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat}
    {xr hi sj rem D_r : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hPW_pos : 0 < FP_P_WORDS) (hPW_lt : FP_P_WORDS < FP_L_W) (hP_eq : FP_P = 64 * FP_P_WORDS)
    (hLW_lt : FP_L_W < 2 ^ 59)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < 2 ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < 2 ^ 63)
    (hle : xr ≤ hi) (hDr_pos : 0 < D_r)
    (hbnd : TryArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : rdW s (elay.xAddr r) = BitVec.ofInt 64 xr)
    (hhi_mem : rdW s (elay.hiAddr r) = BitVec.ofInt 64 hi)
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hDr_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEnTryFail - (14 + 10 * FP_L_W) - 15) (cyEnTryFail - (14 + 10 * FP_L_W) - 15) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1743) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
      getS sf (elay.remAddr r) FP_L_W = rem - fpTerm FP_P D_r sj xr := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by
    simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have htg_ok := elay.slot_ok (idx := 16) (w := 2) (by decide)
  have hsa_ok : BufOk regions (elay.slot 9) FP_L_W true := by
    simpa using elay.slot_ok (idx := 9) (w := 1) (by decide)
  have hsb_ok : BufOk regions (elay.slot 10) FP_L_W true := by
    simpa using elay.slot_ok (idx := 10) (w := 1) (by decide)
  have hremr_ok := elay.remAddr_ok (r := r) (by omega)
  have hremr1_ok := elay.remAddr_ok (r := r + 1) (by omega)
  have hd_ok := elay.dAddr_ok (j := a + r) (by omega)
  have hLW_pos : 0 < FP_L_W := by omega
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s35, hrun_u, hpc35, hregs35, hmem35_ex, htse_35⟩ := run_en_try_u elay hrq hq_le hmax_lt
    hPW_pos hPW_lt hP_eq hLW_lt hxr_lo hxr_hi hhi_lo hhi_hi hle hbnd hpc hregs hptrs hcur hxr_mem hhi_mem hsj_mem
  -- 1687..1707: bi_mul_s(T_G, T_SE, T_SE, L_W); bi_copy(T_SE, T_G + 8*P_words, L_W) -> T_SE = u2
  obtain ⟨s36, r36, hpc36, hm36, hx10_36, hr36⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1687) (slot := 16)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc35 hregs35.hx18 hregs35.hx22 dec_1687 dec_1688 dec_1689
  obtain ⟨s37, r37, hpc37, hm37, hx11_37, hr37⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1690) (slot := 14)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc36 ((hr36 .x18 (by decide)).trans hregs35.hx18) ((hr36 .x22 (by decide)).trans hregs35.hx22) dec_1690 dec_1691 dec_1692
  obtain ⟨s38, r38, hpc38, hm38, hx12_38, hr38⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1693) (slot := 14)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc37 ((hr37 .x18 (by decide)).trans ((hr36 .x18 (by decide)).trans hregs35.hx18))
    ((hr37 .x22 (by decide)).trans ((hr36 .x22 (by decide)).trans hregs35.hx22)) dec_1693 dec_1694 dec_1695
  obtain ⟨s39, r39, hpc39, hm39, hx13_39, hr39⟩ := step_addi_nat_ex (idx := 1696) (rd := .x13) (off := 0)
    (by omega) hpc38 dec_1696
    ((hr38 .x9 (by decide)).trans ((hr37 .x9 (by decide)).trans ((hr36 .x9 (by decide)).trans hregs35.hx9)))
    (by decide) (by decide) (by decide)
  obtain ⟨s40, r40, hpc40, hm40, hx1_40, hr40⟩ := step_jal_ex (regions := regions) (s := s39)
    (idx := 1697) (target := lbl_bi_mul_s) (by omega) hpc39 dec_1697
    (pc_jal_bwd (off := 2091440) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hm40_35 : s40.mem = s35.mem := hm40.trans (hm39.trans (hm38.trans (hm37.trans hm36)))
  have hregs40 : FPRegs elay.toFPLayout s40 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr40 reg hne.2.2.2.2).trans ((hr39 reg hne.2.2.2.1).trans ((hr38 reg hne.2.2.1).trans
        ((hr37 reg hne.2.1).trans (hr36 reg hne.1))))) hregs35
  obtain ⟨s41, r41, hpc41, hreg41, hmem41, hmul41⟩ := run_bi_mul_s htg_ok htse_ok.toRead htse_ok.toRead
    hsa_ok hsb_ok elay.hdr_ok hLW_pos hLW_lt (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega)) (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega)) (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    hpc40 hx1_40
    ((hr40 .x10 (by decide)).trans ((hr39 .x10 (by decide)).trans ((hr38 .x10 (by decide)).trans ((hr37 .x10 (by decide)).trans hx10_36))))
    ((hr40 .x11 (by decide)).trans ((hr39 .x11 (by decide)).trans ((hr38 .x11 (by decide)).trans hx11_37)))
    ((hr40 .x12 (by decide)).trans ((hr39 .x12 (by decide)).trans hx12_38))
    (by rw [(hr40 .x13 (by decide)).trans hx13_39, Nat.add_zero])
    hregs40.hx18 hregs40.hx21 hregs40.hx22
  have hregs41 : FPRegs elay.toFPLayout s41 := FPRegs.of_calleeSaved hreg41 hregs40
  have htg_41 : getS s41 (elay.slot 16) (2 * FP_L_W) = fpU sj xr * fpU sj xr := by
    rw [hmul41, getS_of_mem_eq hm40_35, htse_35]
  -- 1698..1707: bi_copy(T_SE, T_G + 8*P_words, L_W)
  obtain ⟨s42, r42, hpc42, hm42, hx10_42, hr42⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1698) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc41 hregs41.hx18 hregs41.hx22 dec_1698 dec_1699 dec_1700
  obtain ⟨s43, r43, hpc43, hm43, hx11_43, hr43⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1701) (slot := 16)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc42 ((hr42 .x18 (by decide)).trans hregs41.hx18) ((hr42 .x22 (by decide)).trans hregs41.hx22) dec_1701 dec_1702 dec_1703
  obtain ⟨s44, r44, hpc44, hm44, hx7_44, hr44⟩ := step_li_nat_ex (idx := 1704) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpc43 dec_1704 (by decide) (by decide) (by decide)
  obtain ⟨s45, r45, hpc45, hm45, hx11_45, hr45⟩ := step_add_nat_ex (idx := 1705) (rd := .x11)
    (by omega) hpc44 dec_1705 ((hr44 .x11 (by decide)).trans hx11_43) hx7_44 (by decide)
  obtain ⟨s46, r46, hpc46, hm46, hx12_46, hr46⟩ := step_addi_nat_ex (idx := 1706) (rd := .x12) (off := 0)
    (by omega) hpc45 dec_1706
    ((hr45 .x9 (by decide)).trans ((hr44 .x9 (by decide)).trans ((hr43 .x9 (by decide)).trans ((hr42 .x9 (by decide)).trans hregs41.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s47, r47, hpc47, hm47, hx1_47, hr47⟩ := step_jal_ex (regions := regions) (s := s46)
    (idx := 1707) (target := lbl_bi_copy) (by omega) hpc46 dec_1707
    (pc_jal_bwd (off := 2090720) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm47_41 : s47.mem = s41.mem := hm47.trans (hm46.trans (hm45.trans (hm44.trans (hm43.trans hm42))))
  have htg_sh_ok : BufOk regions (elay.slot 16 + 8 * FP_P_WORDS) FP_L_W false :=
    (htg_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by omega)).toRead
  obtain ⟨s48, r48, hpc48, hreg48, hmem48, hcp48⟩ := run_bi_copy htse_ok htg_sh_ok
    (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by omega) (by omega) hpc47 hx1_47
    ((hr47 .x10 (by decide)).trans ((hr46 .x10 (by decide)).trans ((hr45 .x10 (by decide)).trans ((hr44 .x10 (by decide)).trans ((hr43 .x10 (by decide)).trans hx10_42)))))
    ((hr47 .x11 (by decide)).trans ((hr46 .x11 (by decide)).trans hx11_45))
    (by rw [(hr47 .x12 (by decide)).trans hx12_46, Nat.add_zero])
  have htse_48 : getS s48 (elay.slot 14) FP_L_W = fpU2 sj xr := by
    have hu2_nn : 0 ≤ fpU2 sj xr :=
      Int.ediv_nonneg (mul_self_nonneg _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _)
    have h1 := getS_slice_ediv (s := s47) (s' := s48) (dst := elay.slot 14) (src := elay.slot 16)
      (shift := FP_P_WORDS) (L := 2 * FP_L_W) (Ld := FP_L_W) hLW_pos (by omega) (rdW_eq_of_getU_eq hcp48.1)
      (by rw [getS_of_mem_eq hm47_41, htg_41, ← hP_eq]
          exact le_trans (neg_nonpos.mpr (pow_nonneg (by decide : (0 : Int) ≤ 2) _)) hu2_nn)
      (by rw [getS_of_mem_eq hm47_41, htg_41, ← hP_eq]; exact hbnd.hu2_bnd)
    rw [h1, getS_of_mem_eq hm47_41, htg_41, ← hP_eq]; rfl
  have hregs48 : FPRegs elay.toFPLayout s48 :=
    FPRegs.of_leaf hreg48 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr47 reg hne.2.2.2.2).trans ((hr46 reg hne.2.2.2.1).trans ((hr45 reg hne.2.2.1).trans
        ((hr44 reg hne.1).trans ((hr43 reg hne.2.2.1).trans (hr42 reg hne.2.1)))))) hregs41)
  have hmem48_ex : MemExcept s s48 (EnumScratchMod elay) :=
    (hmem35_ex.trans ((MemExcept.of_mem_eq hm40_35 _).trans (hmem41.mono fun _ h => mulsMod_to_enumScratch elay h))).trans
      ((MemExcept.of_mem_eq hm47_41 _).trans ((MemExcept.of_memOnlyIn_range hmem48).mono fun addr ha =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  have hptrs48 : EnumPtrs elay a b s48 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem48_ex.mono fun _ h => Or.inl h)
  have hcur48 : rdW s48 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem48_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hDr_48 : getS s48 (elay.dAddr (a + r)) FP_L_W = D_r := by
    rw [hmem48_ex.getS_eq hd_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h
      have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dBase := by
        simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      simp only [FPLayout.dAddr, FPLayout.tb, FPLayout.slot] at h hge_d; rcases h with h|h|h|h <;> omega), hDr_mem]
  -- 1708..1731: bi_mul_s(T_G, T_SE, D[a + r], L_W); bi_copy(T_SE, T_G + 8*P_words, L_W) -> T_SE = fpTerm
  obtain ⟨s49, r49, hpc49, hm49, hx5_49, hr49⟩ := step_ld_ex (regions := regions) (s := s48)
    (idx := 1708) (addr := elay.sb + 240) (by omega) hpc48 dec_1708
    (by rw [hregs48.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_49v : s49.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_49.trans hptrs48.heb
  obtain ⟨s50, r50, hpc50, hm50, hx6_50, hr50⟩ := step_ld_ex (regions := regions) (s := s49)
    (idx := 1709) (addr := elay.eb + 8) (by omega) hpc49 dec_1709
    (by rw [hx5_49v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s51, r51, hpc51, hm51, hx7_51, hr51⟩ := step_ld_ex (regions := regions) (s := s50)
    (idx := 1710) (addr := elay.eb + 24) (by omega) hpc50 dec_1710
    (by rw [(hr50 .x5 (by decide)).trans hx5_49v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s52, r52, hpc52, hm52, hx6_52, hr52⟩ := step_add_nat_ex (idx := 1711) (rd := .x6)
    (by omega) hpc51 dec_1711
    ((hr51 .x6 (by decide)).trans (by rw [hx6_50, rdW_of_mem_eq hm49, hptrs48.ha]))
    (by rw [hx7_51, rdW_of_mem_eq (hm50.trans hm49), hcur48]) (by decide)
  obtain ⟨s53, r53, hpc53, hm53, hx6_53, hr53⟩ := step_mul_nat_ex (idx := 1712) (rd := .x6)
    (by omega) hpc52 dec_1712 hx6_52
    ((hr52 .x18 (by decide)).trans ((hr51 .x18 (by decide)).trans ((hr50 .x18 (by decide)).trans ((hr49 .x18 (by decide)).trans hregs48.hx18)))) (by decide)
  have hregs53 : FPRegs elay.toFPLayout s53 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr53 reg hne.2.1).trans ((hr52 reg hne.2.1).trans ((hr51 reg hne.2.2).trans
        ((hr50 reg hne.2.1).trans (hr49 reg hne.1))))) hregs48
  obtain ⟨s54, r54, hpc54, hm54, hx12_54, hr54⟩ := step_add_nat_ex (idx := 1713) (rd := .x12)
    (by omega) hpc53 dec_1713 hregs53.hx23 hx6_53 (by decide)
  obtain ⟨s55, r55, hpc55, hm55, hx10_55, hr55⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1714) (slot := 16)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc54 ((hr54 .x18 (by decide)).trans hregs53.hx18) ((hr54 .x22 (by decide)).trans hregs53.hx22) dec_1714 dec_1715 dec_1716
  obtain ⟨s56, r56, hpc56, hm56, hx11_56, hr56⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1717) (slot := 14)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc55 ((hr55 .x18 (by decide)).trans ((hr54 .x18 (by decide)).trans hregs53.hx18))
    ((hr55 .x22 (by decide)).trans ((hr54 .x22 (by decide)).trans hregs53.hx22)) dec_1717 dec_1718 dec_1719
  obtain ⟨s57, r57, hpc57, hm57, hx13_57, hr57⟩ := step_addi_nat_ex (idx := 1720) (rd := .x13) (off := 0)
    (by omega) hpc56 dec_1720
    ((hr56 .x9 (by decide)).trans ((hr55 .x9 (by decide)).trans ((hr54 .x9 (by decide)).trans hregs53.hx9)))
    (by decide) (by decide) (by decide)
  obtain ⟨s58, r58, hpc58, hm58, hx1_58, hr58⟩ := step_jal_ex (regions := regions) (s := s57)
    (idx := 1721) (target := lbl_bi_mul_s) (by omega) hpc57 dec_1721
    (pc_jal_bwd (off := 2091344) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hm58_48 : s58.mem = s48.mem :=
    hm58.trans (hm57.trans (hm56.trans (hm55.trans (hm54.trans (hm53.trans (hm52.trans (hm51.trans (hm50.trans hm49))))))))
  have hregs58 : FPRegs elay.toFPLayout s58 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr58 reg hne.2.2.2.2).trans ((hr57 reg hne.2.2.2.1).trans ((hr56 reg hne.2.1).trans
        ((hr55 reg hne.1).trans (hr54 reg hne.2.2.1))))) hregs53
  have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dAddr (a + r) := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s59, r59, hpc59, hreg59, hmem59, hmul59⟩ := run_bi_mul_s htg_ok htse_ok.toRead hd_ok.toRead
    hsa_ok hsb_ok elay.hdr_ok hLW_pos hLW_lt (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega)) (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot] at hge_d ⊢; omega)) (Or.inl (by simp only [FPLayout.slot] at hge_d ⊢; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb] at hge_d ⊢; omega))
    hpc58 hx1_58
    ((hr58 .x10 (by decide)).trans ((hr57 .x10 (by decide)).trans ((hr56 .x10 (by decide)).trans hx10_55)))
    ((hr58 .x11 (by decide)).trans ((hr57 .x11 (by decide)).trans hx11_56))
    ((hr58 .x12 (by decide)).trans ((hr57 .x12 (by decide)).trans ((hr56 .x12 (by decide)).trans ((hr55 .x12 (by decide)).trans hx12_54))))
    (by rw [(hr58 .x13 (by decide)).trans hx13_57, Nat.add_zero])
    hregs58.hx18 hregs58.hx21 hregs58.hx22
  have hregs59 : FPRegs elay.toFPLayout s59 := FPRegs.of_calleeSaved hreg59 hregs58
  have htg_59 : getS s59 (elay.slot 16) (2 * FP_L_W) = fpU2 sj xr * D_r := by
    rw [hmul59, getS_of_mem_eq hm58_48 (elay.slot 14) FP_L_W, getS_of_mem_eq hm58_48 (elay.dAddr (a + r)) FP_L_W, htse_48, hDr_48]
  -- 1722..1731: bi_copy(T_SE, T_G + 8*P_words, L_W) -> T_SE = fpTerm
  obtain ⟨s60, r60, hpc60, hm60, hx10_60, hr60⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1722) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc59 hregs59.hx18 hregs59.hx22 dec_1722 dec_1723 dec_1724
  obtain ⟨s61, r61, hpc61, hm61, hx11_61, hr61⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1725) (slot := 16)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc60 ((hr60 .x18 (by decide)).trans hregs59.hx18) ((hr60 .x22 (by decide)).trans hregs59.hx22) dec_1725 dec_1726 dec_1727
  obtain ⟨s62, r62, hpc62, hm62, hx7_62, hr62⟩ := step_li_nat_ex (idx := 1728) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpc61 dec_1728 (by decide) (by decide) (by decide)
  obtain ⟨s63, r63, hpc63, hm63, hx11_63, hr63⟩ := step_add_nat_ex (idx := 1729) (rd := .x11)
    (by omega) hpc62 dec_1729 ((hr62 .x11 (by decide)).trans hx11_61) hx7_62 (by decide)
  obtain ⟨s64, r64, hpc64, hm64, hx12_64, hr64⟩ := step_addi_nat_ex (idx := 1730) (rd := .x12) (off := 0)
    (by omega) hpc63 dec_1730
    ((hr63 .x9 (by decide)).trans ((hr62 .x9 (by decide)).trans ((hr61 .x9 (by decide)).trans ((hr60 .x9 (by decide)).trans hregs59.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s65, r65, hpc65, hm65, hx1_65, hr65⟩ := step_jal_ex (regions := regions) (s := s64)
    (idx := 1731) (target := lbl_bi_copy) (by omega) hpc64 dec_1731
    (pc_jal_bwd (off := 2090624) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm65_59 : s65.mem = s59.mem := hm65.trans (hm64.trans (hm63.trans (hm62.trans (hm61.trans hm60))))
  obtain ⟨s66, r66, hpc66, hreg66, hmem66, hcp66⟩ := run_bi_copy htse_ok htg_sh_ok
    (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by omega) (by omega) hpc65 hx1_65
    ((hr65 .x10 (by decide)).trans ((hr64 .x10 (by decide)).trans ((hr63 .x10 (by decide)).trans ((hr62 .x10 (by decide)).trans ((hr61 .x10 (by decide)).trans hx10_60)))))
    ((hr65 .x11 (by decide)).trans ((hr64 .x11 (by decide)).trans hx11_63))
    (by rw [(hr65 .x12 (by decide)).trans hx12_64, Nat.add_zero])
  have htse_66 : getS s66 (elay.slot 14) FP_L_W = fpTerm FP_P D_r sj xr := by
    have hnn : 0 ≤ fpTerm FP_P D_r sj xr := fpTerm_nonneg hDr_pos
    have h1 := getS_slice_ediv (s := s65) (s' := s66) (dst := elay.slot 14) (src := elay.slot 16)
      (shift := FP_P_WORDS) (L := 2 * FP_L_W) (Ld := FP_L_W) hLW_pos (by omega) (rdW_eq_of_getU_eq hcp66.1)
      (by rw [getS_of_mem_eq hm65_59, htg_59, ← hP_eq]; change -(2 ^ (64 * FP_L_W - 1) : Int) ≤ fpTerm FP_P D_r sj xr
          exact le_trans (neg_nonpos.mpr (pow_nonneg (by decide : (0 : Int) ≤ 2) _)) hnn)
      (by rw [getS_of_mem_eq hm65_59, htg_59, ← hP_eq]; exact hbnd.hterm_bnd)
    rw [h1, getS_of_mem_eq hm65_59, htg_59, ← hP_eq]; rfl
  have hregs66 : FPRegs elay.toFPLayout s66 :=
    FPRegs.of_leaf hreg66 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr65 reg hne.2.2.2.2).trans ((hr64 reg hne.2.2.2.1).trans ((hr63 reg hne.2.2.1).trans
        ((hr62 reg hne.1).trans ((hr61 reg hne.2.2.1).trans (hr60 reg hne.2.1)))))) hregs59)
  have hmem66_ex : MemExcept s s66 (EnumScratchMod elay) :=
    (hmem48_ex.trans ((MemExcept.of_mem_eq hm58_48 _).trans (hmem59.mono fun _ h => mulsMod_to_enumScratch elay h))).trans
      ((MemExcept.of_mem_eq hm65_59 _).trans ((MemExcept.of_memOnlyIn_range hmem66).mono fun addr ha =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  have hptrs66 : EnumPtrs elay a b s66 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem66_ex.mono fun _ h => Or.inl h)
  have hcur66 : rdW s66 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem66_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hrem_66 : getS s66 (elay.remAddr (r + 1)) FP_L_W = rem := by
    rw [hmem66_ex.getS_eq hremr1_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
        EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega), hrem_mem]
  -- 1732..1742: bi_sub(remArr[r], remArr[r + 1], T_SE, L_W)
  obtain ⟨s67, r67, hpc67, hm67, hx5_67, hr67⟩ := step_ld_ex (regions := regions) (s := s66)
    (idx := 1732) (addr := elay.sb + 240) (by omega) hpc66 dec_1732
    (by rw [hregs66.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_67v : s67.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_67.trans hptrs66.heb
  obtain ⟨s68, r68, hpc68, hm68, hx6_68, hr68⟩ := step_ld_ex (regions := regions) (s := s67)
    (idx := 1733) (addr := elay.eb + 24) (by omega) hpc67 dec_1733
    (by rw [hx5_67v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s69, r69, hpc69, hm69, hx7_69, hr69⟩ := step_mul_nat_ex (idx := 1734) (rd := .x7)
    (by omega) hpc68 dec_1734 (by rw [hx6_68, rdW_of_mem_eq hm67, hcur66])
    ((hr68 .x18 (by decide)).trans ((hr67 .x18 (by decide)).trans hregs66.hx18)) (by decide)
  obtain ⟨s70, r70, hpc70, hm70, hx10_70, hr70⟩ := step_ld_ex (regions := regions) (s := s69)
    (idx := 1735) (addr := elay.eb + 96) (by omega) hpc69 dec_1735
    (by rw [(hr69 .x5 (by decide)).trans ((hr68 .x5 (by decide)).trans hx5_67v),
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he96.1 he96.2.1 he96.2.2 (by decide)
  obtain ⟨s71, r71, hpc71, hm71, hx10_71, hr71⟩ := step_add_nat_ex (idx := 1736) (rd := .x10)
    (by omega) hpc70 dec_1736 (by rw [hx10_70, rdW_of_mem_eq (hm69.trans (hm68.trans hm67)), hptrs66.hprem])
    ((hr70 .x7 (by decide)).trans hx7_69) (by decide)
  obtain ⟨s72, r72, hpc72, hm72, hx11_72, hr72⟩ := step_add_nat_ex (idx := 1737) (rd := .x11)
    (by omega) hpc71 dec_1737 hx10_71
    ((hr71 .x18 (by decide)).trans ((hr70 .x18 (by decide)).trans ((hr69 .x18 (by decide)).trans ((hr68 .x18 (by decide)).trans ((hr67 .x18 (by decide)).trans hregs66.hx18))))) (by decide)
  have hregs72 : FPRegs elay.toFPLayout s72 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr72 reg hne.2.2.2.2).trans ((hr71 reg hne.2.2.2.1).trans ((hr70 reg hne.2.2.2.1).trans
        ((hr69 reg hne.2.2.1).trans ((hr68 reg hne.2.1).trans (hr67 reg hne.1)))))) hregs66
  obtain ⟨s73, r73, hpc73, hm73, hx12_73, hr73⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1738) (slot := 14)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc72 hregs72.hx18 hregs72.hx22 dec_1738 dec_1739 dec_1740
  obtain ⟨s74, r74, hpc74, hm74, hx13_74, hr74⟩ := step_addi_nat_ex (idx := 1741) (rd := .x13) (off := 0)
    (by omega) hpc73 dec_1741 ((hr73 .x9 (by decide)).trans hregs72.hx9) (by decide) (by decide) (by decide)
  obtain ⟨s75, r75, hpc75, hm75, hx1_75, hr75⟩ := step_jal_ex (regions := regions) (s := s74)
    (idx := 1742) (target := lbl_bi_sub) (by omega) hpc74 dec_1742
    (pc_jal_bwd (off := 2090788) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hm75_66 : s75.mem = s66.mem :=
    hm75.trans (hm74.trans (hm73.trans (hm72.trans (hm71.trans (hm70.trans (hm69.trans (hm68.trans hm67)))))))
  have hremr1_eq : elay.remAddr r + 8 * FP_L_W = elay.remAddr (r + 1) := by
    simp only [EnumLayout.remAddr]; rw [Nat.add_mul, Nat.one_mul]; ring
  obtain ⟨s76, r76, hpc76, hreg76, hmem76, hsub76⟩ := run_bi_sub hremr_ok hremr1_ok.toRead htse_ok.toRead
    (Or.inr (Or.inl (by rw [hremr1_eq])))
    (Or.inr (Or.inr (by
      simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
        EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
    (by omega) (by omega) hpc75 hx1_75
    ((hr75 .x10 (by decide)).trans ((hr74 .x10 (by decide)).trans ((hr73 .x10 (by decide)).trans ((hr72 .x10 (by decide)).trans hx10_71))))
    (by rw [(hr75 .x11 (by decide)).trans ((hr74 .x11 (by decide)).trans ((hr73 .x11 (by decide)).trans hx11_72)), ← hremr1_eq]; rfl)
    ((hr75 .x12 (by decide)).trans ((hr74 .x12 (by decide)).trans hx12_73))
    (by rw [(hr75 .x13 (by decide)).trans hx13_74, Nat.add_zero])
  have hremr_val : getS s76 (elay.remAddr r) FP_L_W = rem - fpTerm FP_P D_r sj xr := by
    have h1 := getS_sub_of_mod hLW_pos hsub76
      (by rw [getS_of_mem_eq hm75_66 (elay.remAddr (r + 1)) FP_L_W, getS_of_mem_eq hm75_66 (elay.slot 14) FP_L_W, hrem_66, htse_66]; exact hbnd.hrem_lo)
      (by rw [getS_of_mem_eq hm75_66 (elay.remAddr (r + 1)) FP_L_W, getS_of_mem_eq hm75_66 (elay.slot 14) FP_L_W, hrem_66, htse_66]; exact hbnd.hrem_hi)
    rw [h1, getS_of_mem_eq hm75_66 (elay.remAddr (r + 1)) FP_L_W, getS_of_mem_eq hm75_66 (elay.slot 14) FP_L_W, hrem_66, htse_66]
  have hregs76 : FPRegs elay.toFPLayout s76 :=
    FPRegs.of_leaf hreg76 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr75 reg hne.2.2).trans ((hr74 reg hne.2.1).trans (hr73 reg hne.1))) hregs72)
  have hmem76_ex : MemExcept s s76 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) :=
    (hmem66_ex.mono fun _ h => Or.inl h).trans ((MemExcept.of_mem_eq hm75_66 _).trans ((MemExcept.of_memOnlyIn_range hmem76).mono fun _ h => Or.inr h))
  have hrun_5 := (((((r36.thenDo r37).thenDo r38).thenDo (GuardedRunsLe.of_exact r39)).thenDo (GuardedRunsLe.of_exact r40)).thenDo r41).thenDo
    ((((((r42.thenDo r43).thenDo (GuardedRunsLe.of_exact r44)).thenDo (GuardedRunsLe.of_exact r45)).thenDo (GuardedRunsLe.of_exact r46)).thenDo (GuardedRunsLe.of_exact r47)).thenDo r48)
  have hrun_6 := (((((((((GuardedRunsLe.of_exact r49).thenDo (GuardedRunsLe.of_exact r50)).thenDo (GuardedRunsLe.of_exact r51)).thenDo
    (GuardedRunsLe.of_exact r52)).thenDo (GuardedRunsLe.of_exact r53)).thenDo (GuardedRunsLe.of_exact r54)).thenDo
    r55).thenDo r56).thenDo ((GuardedRunsLe.of_exact r57).thenDo ((GuardedRunsLe.of_exact r58).thenDo r59))).thenDo
    ((((((r60.thenDo r61).thenDo (GuardedRunsLe.of_exact r62)).thenDo (GuardedRunsLe.of_exact r63)).thenDo (GuardedRunsLe.of_exact r64)).thenDo (GuardedRunsLe.of_exact r65)).thenDo r66)
  have hrun_7 := (((((((((GuardedRunsLe.of_exact r67).thenDo (GuardedRunsLe.of_exact r68)).thenDo (GuardedRunsLe.of_exact r69)).thenDo
    (GuardedRunsLe.of_exact r70)).thenDo (GuardedRunsLe.of_exact r71)).thenDo (GuardedRunsLe.of_exact r72)).thenDo
    r73).thenDo (GuardedRunsLe.of_exact r74)).thenDo (GuardedRunsLe.of_exact r75)).thenDo r76
  exact ⟨s76, (((hrun_u.thenDo hrun_5).thenDo hrun_6).thenDo hrun_7).mono
    (by unfold cyEnTryFail; omega) (by unfold cyEnTryFail; omega),
    hpc76, hregs76, hmem76_ex, hremr_val⟩

/-- Part 3 (`1743..1772`): compares `remArr[r] = rem'` against `T_ONE = 1` and dispatches
with `rem'` completely atomic (never exposing `fpTerm` / `2 ^ 512` to `omega`). -/
private theorem run_en_try_dispatch {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {nz : Bool}
    {xr rem' : Int} {s1 : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 59)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < 2 ^ 63)
    (hpc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1743))
    (hregs1 : FPRegs elay.toFPLayout s1)
    (hptrs1 : EnumPtrs elay a b s1)
    (hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone1 : getS s1 (elay.slot 20) FP_L_W = 1)
    (hxr1 : rdW s1 (elay.xAddr r) = BitVec.ofInt 64 xr)
    (hnz1 : rdW s1 (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0))
    (hrem1 : getS s1 (elay.remAddr r) FP_L_W = rem') :
    let nz' : Bool := nz || decide (xr ≠ 0)
    ∃ sf : State,
      FPRegs elay.toFPLayout sf ∧
      getS sf (elay.remAddr r) FP_L_W = rem' ∧
      (rem' < 1 →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 15) (14 + 10 * FP_L_W + 15) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
        sf.mem = s1.mem) ∧
      (1 ≤ rem' ∧ r = 0 →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 55) (14 + 10 * FP_L_W + 55) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_leaf) ∧
        sf.mem = s1.mem ∧
        sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
        sf.getReg .x28 = BitVec.ofNat 64 (if nz' then 1 else 0)) ∧
      (1 ≤ rem' ∧ 0 < r →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 55) (14 + 10 * FP_L_W + 55) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) ∧
        MemExcept s1 sf (fun addr => addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1)) ∧
        rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r - 1) ∧
        rdW sf (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0)) := by
  intro nz'
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24r := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he24w := elay.ehdr_ok.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he88 := elay.ehdr_ok.toRead.word (show 11 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have hxr_ok := elay.xArr_ok.toRead.word (show r < FP_MAX_Q by omega)
  have hnzr_ok := elay.nzArr_ok.toRead.word (show r < FP_MAX_Q by omega)
  have hremr_ok := elay.remAddr_ok (r := r) (by omega)
  have htone_ok : BufOk regions (elay.slot 20) FP_L_W true := by
    simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
  -- 1743..1752: bi_cmp_s(remArr[r], T_ONE, L_W)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1743) (addr := elay.sb + 240) (by omega) hpc1 dec_1743
    (by rw [hregs1.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_2v : s2.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_2.trans hptrs1.heb
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 1744) (addr := elay.eb + 24) (by omega) hpc2 dec_1744
    (by rw [hx5_2v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24r.1 he24r.2.1 he24r.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (regions := regions) (idx := 1745) (rd := .x7)
    (by omega) hpc3 dec_1745 (by rw [hx6_3, rdW_of_mem_eq hm2, hcur1])
    ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hregs1.hx18)) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 1746) (addr := elay.eb + 96) (by omega) hpc4 dec_1746
    (by rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_2v),
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he96.1 he96.2.1 he96.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (regions := regions) (idx := 1747) (rd := .x10)
    (by omega) hpc5 dec_1747 (by rw [hx10_5, rdW_of_mem_eq (hm4.trans (hm3.trans hm2)), hptrs1.hprem])
    ((hr5 .x7 (by decide)).trans hx7_4) (by decide)
  have hregs6 : FPRegs elay.toFPLayout s6 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg hne.2.2.2).trans ((hr5 reg hne.2.2.2).trans ((hr4 reg hne.2.2.1).trans
        ((hr3 reg hne.2.1).trans (hr2 reg hne.1))))) hregs1
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1748) (slot := 20)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc6 hregs6.hx18 hregs6.hx22 dec_1748 dec_1749 dec_1750
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_addi_nat_ex (regions := regions) (idx := 1751) (rd := .x12) (off := 0)
    (by omega) hpc7 dec_1751 ((hr7 .x9 (by decide)).trans hregs6.hx9) (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (regions := regions) (s := s8)
    (idx := 1752) (target := lbl_bi_cmp_s) (by omega) hpc8 dec_1752
    (pc_jal_bwd (off := 2090868) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hm9_1 : s9.mem = s1.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))))
  obtain ⟨s10, r10, hpc10, hm10, hreg10, hcmp10⟩ := run_bi_cmp_s hremr_ok.toRead htone_ok.toRead
    hLW_pos (by omega) (by omega) hpc9 hx1_9
    ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6)))
    ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7))
    (by rw [(hr9 .x12 (by decide)).trans hx12_8, Nat.add_zero])
  have hm10_1 : s10.mem = s1.mem := hm10.trans hm9_1
  have hregs10 : FPRegs elay.toFPLayout s10 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hleaf : IsNotLeafTemp reg ∧ reg ≠ .x10 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by decide⟩
      have hne : reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hreg10 reg hleaf.1 hleaf.2).trans ((hr9 reg hne.2.2).trans ((hr8 reg hne.2.1).trans (hr7 reg hne.1)))) hregs6
  have hcmp_v : s10.getReg .x10 = (if rem' < 1 then BitVec.ofInt 64 (-1) else if 1 < rem' then 1#64 else 0#64) := by
    rw [hcmp10, getS_of_mem_eq hm9_1 (elay.remAddr r) FP_L_W, getS_of_mem_eq hm9_1 (elay.slot 20) FP_L_W, hrem1, htone1]
  have hrun_to10 : GuardedRunsLe regions s1 s10 (14 + 10 * FP_L_W + 14) (14 + 10 * FP_L_W + 14) :=
    ((((((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      ((GuardedRunsLe.of_exact r9).thenDo r10)).mono (by omega) (by omega)
  by_cases hlt1 : rem' < 1
  · -- Prune! 1753 BLT taken -> en_next (1803)
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_br_ex (regions := regions) (s := s10)
      (idx := 1753) (target := lbl_en_next) (by omega) hpc10 dec_1753
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hcmp_v]; simp only [hlt1, ite_true, getReg_x0]
          have : (BitVec.ofInt 64 (-1)).slt 0#64 = true := by decide
          rw [this]; simp only [ite_true, hpc10]
          exact congrArg s10.setPC (pc_branch_fwd (idx := 1753) (off := 200) (target := 1803) (by decide) (by omega)))
    refine ⟨s11, FPRegs.of_sregs (fun reg _ => hr11 reg) hregs10,
      by rw [getS_of_mem_eq (hm11.trans hm10_1), hrem1],
      fun _ => ⟨(hrun_to10.thenDo (GuardedRunsLe.of_exact r11)).mono (by omega) (by omega),
                hpc11, hm11.trans hm10_1⟩,
      fun h => (not_le_of_gt hlt1 h.1).elim, fun h => (not_le_of_gt hlt1 h.1).elim⟩
  · -- Survives (`1 ≤ rem'`): 1753 BLT not taken -> 1754..1765 compute nz'
    have hslt_f : (s10.getReg .x10).slt 0#64 = false := by
      rw [hcmp_v]; simp only [hlt1, ite_false]; split_ifs <;> decide
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_br_ex (regions := regions) (s := s10)
      (idx := 1753) (target := 1754) (by omega) hpc10 dec_1753
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_f]; simp only [Bool.false_eq_true, ite_false, hpc10]
          exact congrArg s10.setPC (pc_add4 1753))
    have hm11_1 : s11.mem = s1.mem := hm11.trans hm10_1
    -- 1754..1764: load eb, r, x_r, sltu, nzArr[r], or
    obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_ld_ex (regions := regions) (s := s11)
      (idx := 1754) (addr := elay.sb + 240) (by omega) hpc11 dec_1754
      (by rw [(hr11 .x21).trans hregs10.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_12v : s12.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_12, rdW_of_mem_eq hm11_1, hptrs1.heb]
    obtain ⟨s13, r13, hpc13, hm13, hx6_13, hr13⟩ := step_ld_ex (regions := regions) (s := s12)
      (idx := 1755) (addr := elay.eb + 24) (by omega) hpc12 dec_1755
      (by rw [hx5_12v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      he24r.1 he24r.2.1 he24r.2.2 (by decide)
    have hx6_13v : s13.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_13, rdW_of_mem_eq (hm12.trans hm11_1), hcur1]
    obtain ⟨s14, r14, hpc14, hm14, hx29_14, hr14⟩ := step_slli3_nat_ex (regions := regions) (idx := 1756) (rd := .x29)
      (by omega) hpc13 dec_1756 hx6_13v (by omega) (by decide)
    have hx5_14 : s14.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans hx5_12v)
    obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_ld_ex (regions := regions) (s := s14)
      (idx := 1757) (addr := elay.eb + 64) (by omega) hpc14 dec_1757
      (by rw [hx5_14, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      he64.1 he64.2.1 he64.2.2 (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 1758) (rd := .x7)
      (by omega) hpc15 dec_1758 (by rw [hx7_15, rdW_of_mem_eq (hm14.trans (hm13.trans (hm12.trans hm11_1))), hptrs1.hpx])
      ((hr15 .x29 (by decide)).trans hx29_14) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := step_ld_ex (regions := regions) (s := s16)
      (idx := 1759) (addr := elay.xAddr r) (by omega) hpc16 dec_1759
      (by rw [hx7_16, sext12_zero, BitVec.add_zero]; rfl) hxr_ok.1 hxr_ok.2.1 hxr_ok.2.2 (by decide)
    have hm17_1 : s17.mem = s1.mem := hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_1)))))
    have hx28_17v : s17.getReg .x28 = BitVec.ofInt 64 xr := by
      rw [hx28_17, rdW_of_mem_eq (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_1))))), hxr1]
    obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_alu_ex (regions := regions) (s := s17)
      (idx := 1760) (rd := .x28) (val := BitVec.ofNat 64 (if xr ≠ 0 then 1 else 0)) (by omega) hpc17 dec_1760
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, hx28_17v]
          refine congrArg (fun v => (s17.setReg .x28 v).setPC (s17.pc + 4)) ?_
          by_cases hxz : xr = 0
          · subst hxz; simp only [ne_eq, not_true_eq_false, ite_false]
            show (if (0#64 : BitVec 64).ult (BitVec.ofInt 64 0) then 1#64 else 0#64) = 0#64; decide
          · have hne0 : (BitVec.ofInt 64 xr).toNat ≠ 0 := by
              intro h0
              have hti : (BitVec.ofInt 64 xr).toInt = 0 := by rw [BitVec.toInt_eq_toNat_cond, h0]; decide
              rw [bv64_toInt_ofInt hxr_lo hxr_hi] at hti; exact hxz hti
            have hult : (0#64 : BitVec 64).ult (BitVec.ofInt 64 xr) = true := by
              rw [BitVec.ult_eq_decide]; simp; omega
            simp only [hult, ite_true, ne_eq, hxz, not_false_eq_true]; rfl) (by decide)
    have hx5_18 : s18.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr18 .x5 (by decide)).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans ((hr15 .x5 (by decide)).trans hx5_14)))
    obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
      (idx := 1761) (addr := elay.eb + 88) (by omega) hpc18 dec_1761
      (by rw [hx5_18, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      he88.1 he88.2.1 he88.2.2 (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx7_20, hr20⟩ := step_add_nat_ex (regions := regions) (idx := 1762) (rd := .x7)
      (by omega) hpc19 dec_1762 (by rw [hx7_19, rdW_of_mem_eq (hm18.trans hm17_1), hptrs1.hpnz])
      ((hr19 .x29 (by decide)).trans ((hr18 .x29 (by decide)).trans ((hr17 .x29 (by decide)).trans
        ((hr16 .x29 (by decide)).trans ((hr15 .x29 (by decide)).trans hx29_14))))) (by decide)
    obtain ⟨s21, r21, hpc21, hm21, hx30_21, hr21⟩ := step_ld_ex (regions := regions) (s := s20)
      (idx := 1763) (addr := elay.nzAddr r) (by omega) hpc20 dec_1763
      (by rw [hx7_20, sext12_zero, BitVec.add_zero]; rfl) hnzr_ok.1 hnzr_ok.2.1 hnzr_ok.2.2 (by decide)
    have hm21_1 : s21.mem = s1.mem := hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17_1)))
    obtain ⟨s22, r22, hpc22, hm22, hx28_22, hr22⟩ := step_alu_ex (regions := regions) (s := s21)
      (idx := 1764) (rd := .x28) (val := BitVec.ofNat 64 (if nz' then 1 else 0)) (by omega) hpc21 dec_1764
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr21 .x28 (by decide)).trans ((hr20 .x28 (by decide)).trans ((hr19 .x28 (by decide)).trans hx28_18)),
              hx30_21, rdW_of_mem_eq (hm20.trans (hm19.trans (hm18.trans hm17_1))), hnz1]
          refine congrArg (fun v => (s21.setReg .x28 v).setPC (s21.pc + 4)) ?_
          dsimp only [nz']; cases nz <;> by_cases hxz : xr = 0 <;> simp only [hxz, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false, Bool.false_or, Bool.or_true, Bool.or_false, ite_true, ite_false] <;> decide) (by decide)
    have hm22_1 : s22.mem = s1.mem := hm22.trans hm21_1
    have hx5_22 : s22.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr22 .x5 (by decide)).trans ((hr21 .x5 (by decide)).trans ((hr20 .x5 (by decide)).trans ((hr19 .x5 (by decide)).trans hx5_18)))
    have hx6_22 : s22.getReg .x6 = BitVec.ofNat 64 r :=
      (hr22 .x6 (by decide)).trans ((hr21 .x6 (by decide)).trans ((hr20 .x6 (by decide)).trans ((hr19 .x6 (by decide)).trans
        ((hr18 .x6 (by decide)).trans ((hr17 .x6 (by decide)).trans ((hr16 .x6 (by decide)).trans ((hr15 .x6 (by decide)).trans
          ((hr14 .x6 (by decide)).trans hx6_13v))))))))
    have hregs22 : FPRegs elay.toFPLayout s22 :=
      FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr22 reg hne.2.2.2.1).trans ((hr21 reg hne.2.2.2.2.2).trans ((hr20 reg hne.2.2.1).trans
          ((hr19 reg hne.2.2.1).trans ((hr18 reg hne.2.2.2.1).trans ((hr17 reg hne.2.2.2.1).trans
            ((hr16 reg hne.2.2.1).trans ((hr15 reg hne.2.2.1).trans ((hr14 reg hne.2.2.2.2.1).trans
              ((hr13 reg hne.2.1).trans ((hr12 reg hne.1).trans (hr11 reg)))))))))))) hregs10
    have hrun_11_22 : GuardedRunsLe regions s10 s22 14 14 :=
      (((((((((((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
        (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo ((GuardedRunsLe.of_exact r21).thenDo (GuardedRunsLe.of_exact r22))).mono
        (by decide) (by simp only [instructionCycles]; decide)
    have hrun_to22 : GuardedRunsLe regions s1 s22 (14 + 10 * FP_L_W + 28) (14 + 10 * FP_L_W + 28) :=
      (hrun_to10.thenDo hrun_11_22).mono (by omega) (by omega)
    by_cases hr0 : r = 0
    · -- Leaf! 1765 BEQ taken -> en_leaf (1773)
      obtain ⟨s23, r23, hpc23, hm23, hr23⟩ := step_br_ex (regions := regions) (s := s22)
        (idx := 1765) (target := lbl_en_leaf) (by omega) hpc22 dec_1765
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx6_22, hr0, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpc22]
            exact congrArg s22.setPC (pc_branch_fwd (idx := 1765) (off := 32) (target := 1773) (by decide) (by omega)))
      refine ⟨s23, FPRegs.of_sregs (fun reg _ => hr23 reg) hregs22,
        by rw [getS_of_mem_eq (hm23.trans hm22_1), hrem1],
        fun h => (hlt1 h).elim,
        fun _ => ⟨(hrun_to22.thenDo (GuardedRunsLe.of_exact r23)).mono (by omega) (by omega),
                  hpc23, hm23.trans hm22_1, (hr23 .x5).trans hx5_22, (hr23 .x28).trans hx28_22⟩,
        fun h => (Nat.lt_irrefl 0 (hr0 ▸ h.2)).elim⟩
    · -- Descend (`0 < r`): 1765 BEQ not taken -> 1766..1772
      have hbeq_f : (BitVec.ofNat 64 r == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this; exact hr0 this
      obtain ⟨s23, r23, hpc23, hm23, hr23⟩ := step_br_ex (regions := regions) (s := s22)
        (idx := 1765) (target := 1766) (by omega) hpc22 dec_1765
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx6_22, getReg_x0, hbeq_f]; simp only [Bool.false_eq_true, ite_false, hpc22]
            exact congrArg s22.setPC (pc_add4 1765))
      obtain ⟨s24, r24, hpc24, hm24, hx6_24, hr24⟩ := step_addi_neg1_ex (regions := regions) (idx := 1766) (rd := .x6)
        (by omega) hpc23 dec_1766 ((hr23 .x6).trans hx6_22) (by omega) (by omega) (by decide)
      obtain ⟨s25, r25, hpc25, hwr25, hfr25, hr25⟩ := step_sd_ex (regions := regions) (s := s24)
        (idx := 1767) (addr := elay.eb + 24) (by omega) hpc24 dec_1767
        (by rw [(hr24 .x5 (by decide)).trans ((hr23 .x5).trans hx5_22), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
        he24w.1 he24w.2.1 he24w.2.2
      have hx5_25 : s25.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr25 .x5).trans ((hr24 .x5 (by decide)).trans ((hr23 .x5).trans hx5_22))
      obtain ⟨s26, r26, hpc26, hm26, hx7_26, hr26⟩ := step_ld_ex (regions := regions) (s := s25)
        (idx := 1768) (addr := elay.eb + 88) (by omega) hpc25 dec_1768
        (by rw [hx5_25, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
        he88.1 he88.2.1 he88.2.2 (by decide)
      obtain ⟨s27, r27, hpc27, hm27, hx29_27, hr27⟩ := step_slli3_nat_ex (regions := regions) (idx := 1769) (rd := .x29)
        (by omega) hpc26 dec_1769 ((hr26 .x6 (by decide)).trans ((hr25 .x6).trans hx6_24)) (by omega) (by decide)
      obtain ⟨s28, r28, hpc28, hm28, hx7_28, hr28⟩ := step_add_nat_ex (regions := regions) (idx := 1770) (rd := .x7)
        (by omega) hpc27 dec_1770
        ((hr27 .x7 (by decide)).trans (by
          rw [hx7_26, hfr25 (elay.eb + 88) (by have := elay.ehdr_ok.lt_pow64; omega) (by omega),
              rdW_of_mem_eq (hm24.trans (hm23.trans hm22_1)), hptrs1.hpnz]))
        hx29_27 (by decide)
      have hnz_rm1_w := elay.nzArr_ok.word (show r - 1 < FP_MAX_Q by omega)
      obtain ⟨s29, r29, hpc29, hwr29, hfr29, hr29⟩ := step_sd_ex (regions := regions) (s := s28)
        (idx := 1771) (addr := elay.nzAddr (r - 1)) (by omega) hpc28 dec_1771
        (by rw [hx7_28, sext12_zero, BitVec.add_zero]; rfl) hnz_rm1_w.1 hnz_rm1_w.2.1 hnz_rm1_w.2.2
      obtain ⟨s30, r30, hpc30, hm30, hr30⟩ := step_j_ex (regions := regions) (s := s29)
        (idx := 1772) (target := lbl_en_fresh) (by omega) hpc29 dec_1772
        (pc_jal_bwd (off := 2095764) (by decide) (by decide) (by omega) (by simp [lbl_en_fresh]))
      have hregs30 : FPRegs elay.toFPLayout s30 :=
        FPRegs.of_sregs (fun reg hreg => by
          have hne : reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x29 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr30 reg).trans ((hr29 reg).trans ((hr28 reg hne.2.1).trans ((hr27 reg hne.2.2).trans
            ((hr26 reg hne.2.1).trans ((hr25 reg).trans ((hr24 reg hne.1).trans (hr23 reg)))))))) hregs22
      have hmem30_1 : MemExcept s1 s30 (fun addr => addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1)) := fun addr ha hnot => by
        rw [rdW_of_mem_eq hm30, hfr29 addr ha (fun heq => hnot (Or.inr heq)),
            rdW_of_mem_eq (hm28.trans (hm27.trans hm26)),
            hfr25 addr ha (fun heq => hnot (Or.inl heq)),
            rdW_of_mem_eq (hm24.trans (hm23.trans hm22_1))]
      have hrem_30 : getS s30 (elay.remAddr r) FP_L_W = rem' := by
        rw [hmem30_1.getS_eq hremr_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h
          · simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega
          · simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzAddr] at h; omega), hrem1]
      have hcur_30 : rdW s30 (elay.eb + 24) = BitVec.ofNat 64 (r - 1) := by
        rw [rdW_of_mem_eq hm30,
            hfr29 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (by
              simp only [EnumLayout.nzAddr, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega),
            rdW_of_mem_eq (hm28.trans (hm27.trans hm26)), hwr25, hx6_24]
      have hnz_30 : rdW s30 (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0) := by
        rw [rdW_of_mem_eq hm30, hwr29,
            (hr28 .x28 (by decide)).trans ((hr27 .x28 (by decide)).trans ((hr26 .x28 (by decide)).trans
              ((hr25 .x28).trans ((hr24 .x28 (by decide)).trans ((hr23 .x28).trans hx28_22)))))]
      have hrun_desc : GuardedRunsLe regions s22 s30 10 10 :=
        ((((((((GuardedRunsLe.of_exact r23).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo
          (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
          (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).mono (by decide) (by decide)
      exact ⟨s30, hregs30, hrem_30, fun h => (hlt1 h).elim, fun h => (hr0 h.2).elim,
        fun _ => ⟨(hrun_to22.thenDo hrun_desc).mono (by omega) (by omega),
                  hpc30, hmem30_1, hcur_30, hnz_30⟩⟩

/-- Full `en_try` body (`1647..1772`): computes `rem' = rem - fpTerm` and dispatches:
- if `rem' ≤ 0`: lands at `en_next (1803)` in `≤ cyEnTryFail` cycles!
- if `rem' ≥ 1 ∧ r = 0`: lands at `en_leaf (1773)` with `x5 = eb`, `x28 = nz'`, in `≤ cyEnTryPass` cycles!
- if `rem' ≥ 1 ∧ r > 0`: sets `cur_r := r - 1`, `nzArr[r - 1] := nz'`, lands at `en_fresh (1425)` in `≤ cyEnTryPass` cycles! -/
theorem run_en_try_body {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {nz : Bool}
    {xr hi sj rem D_r : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hPW_pos : 0 < FP_P_WORDS) (hPW_lt : FP_P_WORDS < FP_L_W) (hP_eq : FP_P = 64 * FP_P_WORDS)
    (hLW_lt : FP_L_W < 2 ^ 59)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < 2 ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < 2 ^ 63)
    (hle : xr ≤ hi) (hDr_pos : 0 < D_r)
    (hbnd : TryArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hxr_mem : rdW s (elay.xAddr r) = BitVec.ofInt 64 xr)
    (hhi_mem : rdW s (elay.hiAddr r) = BitVec.ofInt 64 hi)
    (hnz_mem : rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0))
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hDr_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r) :
    let rem' := rem - fpTerm FP_P D_r sj xr
    let nz' : Bool := nz || decide (xr ≠ 0)
    ∃ sf : State,
      FPRegs elay.toFPLayout sf ∧
      getS sf (elay.remAddr r) FP_L_W = rem' ∧
      (rem' < 1 →
        GuardedRunsLe regions s sf cyEnTryFail cyEnTryFail ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W))) ∧
      (1 ≤ rem' ∧ r = 0 →
        GuardedRunsLe regions s sf cyEnTryPass cyEnTryPass ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_leaf) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
        sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
        sf.getReg .x28 = BitVec.ofNat 64 (if nz' then 1 else 0)) ∧
      (1 ≤ rem' ∧ 0 < r →
        GuardedRunsLe regions s sf cyEnTryPass cyEnTryPass ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1) ∨
          InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
        rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r - 1) ∧
        rdW sf (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0)) := by
  intro rem' nz'
  have hLW_pos : 0 < FP_L_W := by omega
  have htone_ok : BufOk regions (elay.slot 20) FP_L_W true := by
    simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hrem1⟩ := run_en_try_rem elay hrq hab hq_le hmax_lt hPW_pos hPW_lt hP_eq hLW_lt
    hxr_lo hxr_hi hhi_lo hhi_hi hle hDr_pos hbnd hpc hregs hptrs hcur hxr_mem hhi_mem hsj_mem hrem_mem hDr_mem
  have hptrs1 : EnumPtrs elay a b s1 := enumPtrs_of_levelMod (r := r) (by omega) hptrs
    (hmem1.mono fun addr h => by
      rcases h with h|h; exact Or.inl h
      unfold InRange at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp only [EnumLayout.remAddr] at h; omega, by simp only [EnumLayout.remAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega⟩)))))))))
  have hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem1 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h|h
      · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega), hcur]
  have htone1 : getS s1 (elay.slot 20) FP_L_W = 1 := by
    rw [hmem1.getS_eq htone_ok.lt_pow64 (fun w hw h => by
      rcases h with h|h
      · unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at h hge_eb; omega), htone]
  have hxr1 : rdW s1 (elay.xAddr r) = BitVec.ofInt 64 xr := by
    rw [hmem1 (elay.xAddr r) (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
      rcases h with h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase] at h; omega), hxr_mem]
  have hnz1 : rdW s1 (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0) := by
    rw [hmem1 (elay.nzAddr r) (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
      rcases h with h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.nzAddr, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.nzAddr, EnumLayout.remAddr, EnumLayout.remBase] at h; omega), hnz_mem]
  have hsub_ge : 14 + 10 * FP_L_W + 15 ≤ cyEnTryFail := by unfold cyEnTryFail; omega
  have hcy_f : cyEnTryFail - (14 + 10 * FP_L_W + 15) + (14 + 10 * FP_L_W + 15) ≤ cyEnTryFail :=
    (Nat.sub_add_cancel hsub_ge).le
  have hcy_p : cyEnTryFail - (14 + 10 * FP_L_W + 15) + (14 + 10 * FP_L_W + 55) ≤ cyEnTryPass := by
    unfold cyEnTryPass; omega
  obtain ⟨sf, hregsf, hremf, hf_br, hl_br, hd_br⟩ := run_en_try_dispatch elay hrq hq_le hmax_lt hLW_pos hLW_lt
    hxr_lo hxr_hi hpc1 hregs1 hptrs1 hcur1 htone1 hxr1 hnz1 hrem1
  refine ⟨sf, hregsf, hremf, ?_, ?_, ?_⟩
  · intro hlt
    obtain ⟨r2, hpcf, hmf⟩ := hf_br hlt
    exact ⟨(r1.thenDo r2).mono hcy_f hcy_f, hpcf, hmem1.trans (MemExcept.of_mem_eq hmf _)⟩
  · intro hge
    obtain ⟨r2, hpcf, hmf, hx5f, hx28f⟩ := hl_br hge
    exact ⟨(r1.thenDo r2).mono hcy_p hcy_p, hpcf, hmem1.trans (MemExcept.of_mem_eq hmf _), hx5f, hx28f⟩
  · intro hge
    obtain ⟨r2, hpcf, hmf, hcurf, hnzf⟩ := hd_br hge
    exact ⟨(r1.thenDo r2).mono hcy_p hcy_p, hpcf,
      (hmem1.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h))).trans
        (hmf.mono fun _ h => by rcases h with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))),
      hcurf, hnzf⟩

end HermiteSVP.Gen
end Submission_GenFPEnumTry

section Submission_GenFPEnumHelpers

/-!
# Verified DFS Helper Steps for Fixed-Point `<< 128` Fincke-Pohst (`GenFPEnumHelpers`)

100% parameter-invariant across all Layer 2 tracks (`dim-32..dim-1024`):
- `FPEnumArithOk`, `BestInv`, `EnumStatic`, `EnumDfsMod`
- `run_en_fresh_pair` (`1425..1646`): `en_fresh` -> `en_try` at any level `r`
- `run_en_try_finish` (`1647..1821`): `hi < cur` exit + `en_up` at any level `r`
- `run_en_leaf_iter` / `run_en_leaf_loop`: level-0 enumeration loop
- `run_en_int_iter` / `run_en_int_loop`: level-(j+1) enumeration loop given child oracle
-/

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private structure RemDef (v expr : Int) : Prop where
  eq : v = expr

def cyEnTryLeaf (q : Nat) : Nat := cyEnTryPass + cyEnLeaf q + cyEnNext
def cyEnTryInt : Nat := cyEnTryPass + cyEnNext
def cyEnTryFailCost : Nat := cyEnTryFail + cyEnNext
def cyEnTailUp : Nat := 10 + cyEnUp

noncomputable def fpDfsBound (aBound : Nat → Nat) (q r : Nat) (u : ℝ) : Nat :=
  Nat.floor (fpEllipPoly aBound (cyEnFresh q) (cyEnTryLeaf q) cyEnTryInt cyEnTryFailCost cyEnTailUp r u)

/-- Static arithmetic & ellipsoid-radius bounds certifying zero overflow inside `fp_enum_block`. -/
structure FPEnumArithOk (MU : Nat → Nat → Int) (D : Nat → Int) (a b : Nat) (aBound : Nat → Nat) : Prop where
  hq_pos : 0 < b - a
  hq_le : b - a ≤ FP_MAX_Q
  hmax_lt : FP_MAX_Q < 2 ^ 60
  hPW_pos : 0 < FP_P_WORDS
  hPW_gap : FP_P_WORDS + 2 ≤ FP_L_W
  hP_eq : FP_P = 64 * FP_P_WORDS
  hLMU_pos : 0 < FP_L_MU
  hLMU_le_W : FP_L_MU ≤ FP_L_W
  hLW4 : 4 ≤ FP_L_W
  hLW_lt : FP_L_W < 2 ^ 49
  hD_pos : ∀ r < b - a, 0 < D (a + r)
  hDa_mul1001_lt : 1001 * D a < 2 ^ (64 * (2 * FP_L_W) - 1)
  hrem0_lt : fpRem0 (D a) < 2 ^ (64 * FP_L_W - 1)
  hrem0_sh128_lt : fpRem0 (D a) * (2 : Int) ^ 128 < 2 ^ (64 * (2 * FP_L_W) - 1)
  hRtop_pos : 0 < fpRTop FP_P D a (b - a)
  haBound_ok : ∀ r < b - a,
    Real.sqrt (fpRTop FP_P D a (b - a) / (D (a + r) : ℝ)) ≤ (aBound r : ℝ) / 1000
  hq128_lt : ∀ r < b - a, ∀ rem : Int, 0 < rem → rem ≤ fpRem0 (D a) →
    (fpQ128 rem (D (a + r)) : Nat) < 2 ^ 256 ∧ fpRad64 rem (D (a + r)) < 2 ^ 125
  htail_ok : ∀ r < b - a, ∀ x : Nat → Int, ∀ rem : Int,
    0 < rem → rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x →
    (∀ t, r < t → t < b - a → -(2 ^ 62 : Int) ≤ x t ∧ x t < 2 ^ 62) ∧
    (∀ t, r < t → t < b - a → |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ m, r + 1 ≤ m → m ≤ b - a →
      |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    |fpSj64 FP_P (fpSj MU a r (b - a) x)| < 2 ^ 125 ∧
    (-(2 ^ 62 : Int) ≤ fpLo FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) ∧
      fpHi FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) + 1 < 2 ^ 62) ∧
    (∀ xr : Int, fpLo FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) ≤ xr →
      xr ≤ fpHi FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) →
      TryArithBounds (fpSj MU a r (b - a) x) xr (D (a + r)) rem)

/-- Compact exactness invariant for the current incumbent `(bestRem, bestX)`. -/
def BestInv (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat)
    (bestRem : Int) (bestX : Nat → Int) : Prop :=
  0 ≤ bestRem ∧ bestRem ≤ fpRem0 (D a) ∧
  (bestRem < fpRem0 (D a) →
    (∃ t < q, bestX t ≠ 0) ∧ fpRho FP_P MU D a q bestX = bestRem)

/-- Read-only state preserved by every DFS level `r`. -/
structure EnumStatic {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    (a b ret : Nat) (s : State) : Prop where
  hptrs : EnumPtrs elay a b s
  hra : rdW s (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret)
  htone : getS s (elay.slot 20) FP_L_W = 1
  hrem0 : getS s elay.rem0Addr FP_L_W = fpRem0 (D a)
  hD : ∀ j < b - a, getS s (elay.dAddr (a + j)) FP_L_W = D (a + j)
  hMU : ∀ i j, i < b - a → j < i → getS s (elay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)

/-- Tier 2b: DFS level frame including `[eb+24, eb+32)` written by `run_en_up`. -/
def EnumDfsMod {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (r : Nat) (a : Nat) : Prop :=
  EnumLevelMod elay r a ∨ InRange a (elay.eb + 24) (elay.eb + 32)

theorem enumDfsMod_mono {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r1 r2 a : Nat} (hle : r1 ≤ r2)
    (h : EnumDfsMod elay r1 a) : EnumDfsMod elay r2 a := by
  rcases h with h | h
  · exact Or.inl (by
      unfold EnumLevelMod InRange at h ⊢
      rcases h with h|h|h|h|h|h|h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))))
      · have := Nat.mul_le_mul_right (8 * FP_L_W) (show r1 + 1 ≤ r2 + 1 by omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      · have := Nat.mul_le_mul_right (8 * FP_L_W) (show r1 + 1 ≤ r2 + 1 by omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩))))))))))
  · exact Or.inr h

theorem enumDfsMod_to_all {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r a : Nat} (hr : r < FP_MAX_Q)
    (h : EnumDfsMod elay r a) : EnumAllMod elay a := by
  rcases h with h | h
  · exact enumLevelMod_to_all elay hr h
  · unfold InRange at h
    unfold EnumAllMod InRange
    exact Or.inr (Or.inr ⟨by omega, by
      simp only [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega⟩)

theorem enumPtrs_of_dfsMod {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {a b r : Nat} {s s' : State}
    (hr : r < FP_MAX_Q) (hp : EnumPtrs elay a b s) (hmem : MemExcept s s' (EnumDfsMod elay r)) :
    EnumPtrs elay a b s' := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * (r + 1) ≤ elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * (r + 1) ≤ elay.nzBase ∧
      elay.nzBase + 8 * r ≤ elay.remBase ∧
      elay.remBase + (r + 1) * (8 * FP_L_W) ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := by
    refine ⟨rfl, by simp [EnumLayout.bestXBase]; omega, rfl,
      by simp [EnumLayout.nzBase]; omega, by simp [EnumLayout.remBase]; omega,
      by simp only [EnumLayout.bestRemAddr]
         have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega); omega,
      rfl, rfl⟩
  have hdisj_hdr : ∀ off, off < 128 → ¬(24 ≤ off ∧ off < 48) → ¬EnumDfsMod elay r (elay.eb + off) := fun off hoff hne h => by
    rcases h with h | h
    · unfold EnumLevelMod EnumScratchMod InRange at h
      simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
    · unfold InRange at h; omega
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hlt_s := elay.hdr_ok.lt_pow64
  exact {
    heb := (hmem (elay.sb + 240) (by omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [FPLayout.tb, FPLayout.slot] at hge_eb; omega)).trans hp.heb
    ha := (hmem _ (by omega) (hdisj_hdr 8 (by decide) (by decide))).trans hp.ha
    hb := (hmem _ (by omega) (hdisj_hdr 16 (by decide) (by decide))).trans hp.hb
    hq := (hmem _ (by omega) (hdisj_hdr 48 (by decide) (by decide))).trans hp.hq
    hpx := (hmem _ (by omega) (hdisj_hdr 64 (by decide) (by decide))).trans hp.hpx
    hpbx := (hmem _ (by omega) (hdisj_hdr 72 (by decide) (by decide))).trans hp.hpbx
    hphi := (hmem _ (by omega) (hdisj_hdr 80 (by decide) (by decide))).trans hp.hphi
    hpnz := (hmem _ (by omega) (hdisj_hdr 88 (by decide) (by decide))).trans hp.hpnz
    hprem := (hmem _ (by omega) (hdisj_hdr 96 (by decide) (by decide))).trans hp.hprem
    hpbr := (hmem _ (by omega) (hdisj_hdr 104 (by decide) (by decide))).trans hp.hpbr
    hpr0 := (hmem _ (by omega) (hdisj_hdr 112 (by decide) (by decide))).trans hp.hpr0
    hpsj := (hmem _ (by omega) (hdisj_hdr 120 (by decide) (by decide))).trans hp.hpsj
  }

theorem enumStatic_of_dfsMod {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {s s' : State}
    (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hr : r < FP_MAX_Q)
    (hst : EnumStatic elay MU D a b ret s)
    (hmem : MemExcept s s' (EnumDfsMod elay r)) :
    EnumStatic elay MU D a b ret s' := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * (r + 1) ≤ elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * (r + 1) ≤ elay.nzBase ∧
      elay.nzBase + 8 * r ≤ elay.remBase ∧
      elay.remBase + (r + 1) * (8 * FP_L_W) ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := by
    refine ⟨rfl, by simp [EnumLayout.bestXBase]; omega, rfl,
      by simp [EnumLayout.nzBase]; omega, by simp [EnumLayout.remBase]; omega,
      by simp only [EnumLayout.bestRemAddr]
         have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega); omega,
      rfl, rfl⟩
  refine {
    hptrs := enumPtrs_of_dfsMod hr hst.hptrs hmem
    hra := (hmem (elay.eb + 0) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; omega)).trans hst.hra
    htone := by
      have hok : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
      rw [hmem.getS_eq hok.lt_pow64 (fun w hw h => by
        rcases h with h | h
        · unfold EnumLevelMod EnumScratchMod InRange at h
          simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
          rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
        · unfold InRange at h; omega), hst.htone]
    hrem0 := by
      rw [hmem.getS_eq elay.rem0_ok.lt_pow64 (fun w hw h => by
        rcases h with h | h
        · unfold EnumLevelMod EnumScratchMod InRange at h
          simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
          rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
        · unfold InRange at h; omega), hst.hrem0]
    hD := fun j hj => by
      have hok := elay.dAddr_ok (j := a + j) (by omega)
      have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dBase := by
        simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : elay.dAddr (a + j) + 8 * FP_L_W ≤ elay.eb := by
        have h1 : (a + j) * (8 * FP_L_W) + 8 * FP_L_W ≤ k * (8 * FP_L_W) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
          FPLayout.dAddr]; omega
      rw [hmem.getS_eq hok.lt_pow64 (fun w hw h => by
        rcases h with h | h
        · unfold EnumLevelMod EnumScratchMod InRange at h
          simp only [FPLayout.dAddr, FPLayout.tb, FPLayout.slot] at h hge_d hlt_eb
          rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
        · unfold InRange at h; omega), hst.hD j hj]
    hMU := fun i j hi hij => by
      have hok := elay.muAddr_ok (a := a + i) (b := a + j) (by omega) (by omega)
      have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
        simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
          FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : ∀ w < FP_L_MU, elay.muAddr (a + i) (a + j) + 8 * w < elay.eb := fun w hw => by
        have hm_lt := elay.muTriIdx_lt (a := a + i) (b := a + j) (by omega) (by omega)
        have h1 : elay.muTriIdx (a + i) (a + j) * FP_L_MU + w < (k * (k - 1) / 2) * FP_L_MU := by
          have := Nat.mul_le_mul_right FP_L_MU hm_lt; rw [Nat.succ_mul] at this; omega
        have h2 : elay.muTriIdx (a + i) (a + j) * (8 * FP_L_MU) + 8 * w < (k * (k - 1) / 2) * (8 * FP_L_MU) := by
          have := Nat.mul_le_mul_left 8 h1; linarith
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; linarith
      rw [hmem.getS_eq hok.lt_pow64 (fun w hw h => by
        have hlt := hlt_eb w hw
        rcases h with h | h
        · unfold EnumLevelMod EnumScratchMod InRange at h
          simp only [FPLayout.muAddr, FPLayout.tb, FPLayout.slot] at h hge_mu hlt
          rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
        · unfold InRange at h; simp only [FPLayout.muAddr] at h hlt; omega), hst.hMU i j hi hij]
  }

theorem dfsMod_preserves_parent {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {r : Nat} {s s' : State}
    (hr_pos : 0 < r) (hr : r < FP_MAX_Q)
    (hmem : MemExcept s s' (EnumDfsMod elay (r - 1))) :
    (∀ u, r ≤ u → u < FP_MAX_Q → rdW s' (elay.xAddr u) = rdW s (elay.xAddr u)) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → rdW s' (elay.hiAddr u) = rdW s (elay.hiAddr u)) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → rdW s' (elay.nzAddr u) = rdW s (elay.nzAddr u)) ∧
    (∀ u, r ≤ u → u ≤ FP_MAX_Q → getS s' (elay.remAddr u) FP_L_W = getS s (elay.remAddr u) FP_L_W) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → getS s' (elay.sjAddr u) FP_L_W = getS s (elay.sjAddr u) FP_L_W) := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hr1 : r - 1 + 1 = r := by omega
  have hmul_le : ∀ {u1 u2 : Nat}, u1 ≤ u2 → u1 * (8 * FP_L_W) ≤ u2 * (8 * FP_L_W) :=
    fun h => Nat.mul_le_mul_right _ h
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun u hu1 hu2 => hmem _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := hmul_le (show r - 1 + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega),
    fun u hu1 hu2 => hmem _ (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := hmul_le (show r - 1 + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.hiAddr] at h; omega),
    fun u hu1 hu2 => hmem _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := hmul_le (show r - 1 + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.nzAddr] at h; omega),
    fun u hu1 hu2 => hmem.getS_eq (elay.remAddr_ok hu2).lt_pow64 (fun w hw h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have h1 := hmul_le (show r - 1 + 1 ≤ u by omega)
        have h2 : u * (8 * FP_L_W) + 8 * w < (FP_MAX_Q + 1) * (8 * FP_L_W) := by
          have := hmul_le hu2
          have h3 : (FP_MAX_Q + 1) * (8 * FP_L_W) = FP_MAX_Q * (8 * FP_L_W) + 8 * FP_L_W := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega),
    fun u hu1 hu2 => hmem.getS_eq (elay.sjAddr_ok hu2).lt_pow64 (fun w hw h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have h1 := hmul_le (show r - 1 + 1 ≤ u by omega)
        have h2 := hmul_le (show r - 1 + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega)⟩

theorem fpSj_congr_tail {MU : Nat → Nat → Int} {a r q : Nat} {x y : Nat → Int}
    (h : ∀ u, r < u → u < q → x u = y u) :
    fpSj MU a r q x = fpSj MU a r q y := by
  unfold fpSj
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_Ico] at hu; rw [h u (by omega) hu.2]

theorem fpTailRho_succ {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a r q : Nat}
    {x : Nat → Int} (hr : r < q) :
    fpTailRho P MU D a r q x =
      fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) + fpTailRho P MU D a (r + 1) q x := by
  unfold fpTailRho; rw [Finset.sum_eq_sum_Ico_succ_bot hr]

theorem fpTailRho_congr {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a s q : Nat}
    {x y : Nat → Int} (h : ∀ u, s ≤ u → u < q → x u = y u) :
    fpTailRho P MU D a s q x = fpTailRho P MU D a s q y := by
  unfold fpTailRho
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_Ico] at hu
  rw [h u hu.1 hu.2, fpSj_congr_tail fun t ht1 ht2 => h t (by omega) ht2]

theorem fpTailRho_le_fpRho {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a s q : Nat}
    {x : Nat → Int} (hD : ∀ j < q, 0 < D (a + j)) :
    fpTailRho P MU D a s q x ≤ fpRho P MU D a q x := by
  unfold fpRho fpTailRho
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_Ico.mpr ⟨Nat.zero_le j, (Finset.mem_Ico.mp hj).2⟩)
    (fun j hj _ => fpTerm_nonneg (hD j (Finset.mem_Ico.mp hj).2))

/-- Combined `en_fresh` (`1425..1646` -> `en_try`) for any level `r < b - a`. -/
theorem run_en_fresh_pair {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {aBound : Nat → Nat} {x_suf bestX0 : Nat → Int} {rem bestRem0 : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (harith : FPEnumArithOk MU D a b aBound)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x_suf)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh))
    (hregs : FPRegs elay.toFPLayout s)
    (hst : EnumStatic elay MU D a b ret s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hnz : rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hx_mem : ∀ u, r < u → u < b - a → rdW s (elay.xAddr u) = BitVec.ofInt 64 (x_suf u))
    (hbr_mem : getS s elay.bestRemAddr FP_L_W = bestRem0)
    (hbx_mem : ∀ t < b - a, rdW s (elay.bestXAddr t) = BitVec.ofInt 64 (bestX0 t)) :
    let sj := fpSj MU a r (b - a) x_suf
    ∃ s2 : State, GuardedRunsLe regions s s2 (cyEnFresh (b - a)) (cyEnFresh (b - a)) ∧
      s2.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) ∧
      FPRegs elay.toFPLayout s2 ∧
      MemExcept s s2 (EnumDfsMod elay r) ∧
      EnumStatic elay MU D a b ret s2 ∧
      rdW s2 (elay.eb + 24) = BitVec.ofNat 64 r ∧
      rdW s2 (elay.xAddr r) = BitVec.ofInt 64 (fpLo FP_P (D (a + r)) rem sj) ∧
      rdW s2 (elay.hiAddr r) = BitVec.ofInt 64 (fpHi FP_P (D (a + r)) rem sj) ∧
      rdW s2 (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS s2 (elay.sjAddr r) FP_L_W = sj ∧
      getS s2 (elay.remAddr (r + 1)) FP_L_W = rem ∧
      (∀ u, r < u → u < b - a → rdW s2 (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) ∧
      getS s2 elay.bestRemAddr FP_L_W = bestRem0 ∧
      (∀ t < b - a, rdW s2 (elay.bestXAddr t) = BitVec.ofInt 64 (bestX0 t)) := by
  intro sj
  have hq_le := harith.hq_le
  have hmax_lt := harith.hmax_lt
  have hDr_pos := harith.hD_pos r hrq
  have hrem_le_rem0 : rem ≤ fpRem0 (D a) := by
    have := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := r + 1) (q := b - a)
      (fun j _ hj => harith.hD_pos j hj) x_suf
    linarith
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hsj1⟩ := run_en_fresh_sj elay MU x_suf hrq hab hq_le hmax_lt
    harith.hLMU_pos harith.hLMU_le_W (by have := harith.hLW_lt; omega)
    (harith.htail_ok r hrq x_suf rem hrem_pos hrem_eq).1
    (harith.htail_ok r hrq x_suf rem hrem_pos hrem_eq).2.1
    (harith.htail_ok r hrq x_suf rem hrem_pos hrem_eq).2.2.1
    hpc hregs hst.hptrs hcur hx_mem (fun u hu1 hu2 => hst.hMU u r hu2 hu1)
  have hmem1_dfs : MemExcept s s1 (EnumDfsMod elay r) := hmem1.mono fun addr h => Or.inl (by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        unfold InRange at h ⊢; simp only [EnumLayout.sjAddr] at h
        rw [Nat.add_mul, Nat.one_mul]; omega)))))))))))
  have hst1 := enumStatic_of_dfsMod hab hq_le (by omega) hst hmem1_dfs
  have hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem1 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h|h|h
      · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · omega
      · unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega), hcur]
  have hrem_1 : getS s1 (elay.remAddr (r + 1)) FP_L_W = rem := by
    rw [hmem1.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      rcases h with h|h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · simp only [EnumLayout.remAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.sjAddr] at h
        have h1 : (r + 1) * (8 * FP_L_W) + 8 * w < (FP_MAX_Q + 1) * (8 * FP_L_W) := by
          have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q by omega)
          have h2 : (FP_MAX_Q + 1) * (8 * FP_L_W) = FP_MAX_Q * (8 * FP_L_W) + 8 * FP_L_W := by rw [Nat.add_mul, Nat.one_mul]
          omega
        omega), hrem_mem]
  obtain ⟨s2, r2, hpc2, hregs2, hmem2, hhi2, hlo2⟩ := run_en_fresh_iv elay hrq hab hq_le hmax_lt
    harith.hPW_pos harith.hPW_gap harith.hP_eq harith.hLW4 harith.hLW_lt hrem_pos
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrem_le_rem0 (pow_nonneg (by decide : (0 : Int) ≤ 2) 128)) harith.hrem0_sh128_lt) hDr_pos
    (harith.hq128_lt r hrq rem hrem_pos hrem_le_rem0).1
    (harith.hq128_lt r hrq rem hrem_pos hrem_le_rem0).2
    (harith.htail_ok r hrq x_suf rem hrem_pos hrem_eq).2.2.2.1
    hpc1 hregs1 hst1.hptrs hcur1 hst1.htone hrem_1 (hst1.hD r hrq) hsj1
  have hmem2_dfs : MemExcept s1 s2 (EnumDfsMod elay r) := hmem2.mono fun addr h => Or.inl (by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [EnumLayout.hiAddr] at h; omega, by simp [EnumLayout.hiAddr] at h; omega⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [EnumLayout.xAddr] at h; omega, by simp [EnumLayout.xAddr] at h; omega⟩)))))
  have hmem2_s : MemExcept s s2 (EnumDfsMod elay r) := hmem1_dfs.trans hmem2_dfs
  have hst2 := enumStatic_of_dfsMod hab hq_le (by omega) hst1 hmem2_dfs
  refine ⟨s2, r1.thenDo r2, hpc2, hregs2, hmem2_s, hst2, ?_, hlo2, hhi2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem2 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h|h|h
      · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · simp only [EnumLayout.hiAddr] at h; omega
      · simp only [EnumLayout.xAddr] at h; omega), hcur1]
  · rw [hmem2_s _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h; simp only [EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.nzAddr] at h; omega), hnz]
  · rw [hmem2.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      rcases h with h|h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · simp only [EnumLayout.sjAddr, EnumLayout.hiAddr] at h; omega
      · simp only [EnumLayout.sjAddr, EnumLayout.xAddr] at h; omega), hsj1]
  · rw [hmem2.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      rcases h with h|h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · simp only [EnumLayout.remAddr, EnumLayout.hiAddr] at h; omega
      · simp only [EnumLayout.remAddr, EnumLayout.xAddr] at h; omega), hrem_1]
  · intro u hu1 hu2
    rw [hmem2_s _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega), hx_mem u hu1 hu2]
  · rw [hmem2.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.hiAddr] at h; omega
          · simp only [EnumLayout.xAddr] at h; omega),
        hmem1.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega), hbr_mem]
  · intro t ht
    rw [hmem2 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          rcases h with h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.bestXAddr, EnumLayout.hiAddr] at h; omega
          · simp only [EnumLayout.bestXAddr, EnumLayout.xAddr] at h; omega),
        hmem1 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          rcases h with h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.bestXAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.sjAddr] at h; omega), hbx_mem t ht]

/-- Loop exit at any level `r < b - a`: when `hi < cur`, runs `en_try_exit` + `en_up` in `cyEnTailUp` cycles. -/
theorem run_en_try_finish {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {cur hi bRem : Int} {bX : Nat → Int} {sc : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hcur_lo : -(2 ^ 63 : Int) ≤ cur) (hcur_hi : cur < 2 ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < 2 ^ 63) (hgt : hi < cur)
    (hpc : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs : FPRegs elay.toFPLayout sc)
    (hst : EnumStatic elay MU D a b ret sc)
    (hcur_mem : rdW sc (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : rdW sc (elay.xAddr r) = BitVec.ofInt 64 cur)
    (hhi_mem : rdW sc (elay.hiAddr r) = BitVec.ofInt 64 hi)
    (hbr_mem : getS sc elay.bestRemAddr FP_L_W = bRem)
    (hbx_mem : ∀ t < b - a, rdW sc (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) :
    ∃ su : State, GuardedRunsLe regions sc su cyEnTailUp cyEnTailUp ∧
      FPRegs elay.toFPLayout su ∧
      MemExcept sc su (EnumDfsMod elay r) ∧
      (r + 1 < b - a → su.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧ rdW su (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
      (r + 1 = b - a → su.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
      getS su elay.bestRemAddr FP_L_W = bRem ∧
      (∀ t < b - a, rdW su (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) := by
  obtain ⟨se, re, hpce, hregse, hme⟩ := run_en_try_exit elay (by omega) hmax_lt
    hcur_lo hcur_hi hhi_lo hhi_hi hgt hpc hregs hst.hptrs hcur_mem hxr_mem hhi_mem
  obtain ⟨su, ru, hregsu, hu_lt, hu_eq⟩ := run_en_up elay hq_le hmax_lt hrq hret hpce hregse
    (enumPtrs_of_dfsMod (r := r) (by omega) hst.hptrs (MemExcept.of_mem_eq hme _))
    (by rw [rdW_of_mem_eq hme, hcur_mem]) (by rw [rdW_of_mem_eq hme, hst.hra])
  have hmem_u : MemExcept sc su (EnumDfsMod elay r) := by
    by_cases h1 : r + 1 < b - a
    · exact (MemExcept.of_mem_eq hme _).trans ((MemExcept.of_memOnlyIn_range (hu_lt h1).2.1).mono fun _ ha => Or.inr ha)
    · exact MemExcept.of_mem_eq ((hu_eq (by omega)).2.trans hme) _
  refine ⟨su, (re.thenDo ru).mono (by unfold cyEnTailUp; omega) (by unfold cyEnTailUp; omega),
    hregsu, hmem_u, fun h1 => ⟨(hu_lt h1).1, (hu_lt h1).2.2⟩, fun h1 => (hu_eq h1).1, ?_, ?_⟩
  · by_cases h1 : r + 1 < b - a
    · rw [(MemExcept.of_memOnlyIn_range (hu_lt h1).2.1).getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
        unfold InRange at h; simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase,
          EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega), getS_of_mem_eq hme, hbr_mem]
    · rw [getS_of_mem_eq ((hu_eq (by omega)).2.trans hme), hbr_mem]
  · intro t ht
    by_cases h1 : r + 1 < b - a
    · rw [(hu_lt h1).2.1 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega)
        (Or.inr (by simp [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase]; omega)),
        rdW_of_mem_eq hme, hbx_mem t ht]
    · rw [rdW_of_mem_eq ((hu_eq (by omega)).2.trans hme), hbx_mem t ht]

private theorem int62_to_63 {lo cur hi : Int}
    (hlo : -(2 ^ 62 : Int) ≤ lo) (hhi : hi + 1 < 2 ^ 62)
    (h1 : lo ≤ cur) (h2 : cur ≤ hi + 1) :
    (-(2 ^ 63 : Int) ≤ cur ∧ cur < 2 ^ 63) ∧ (-(2 ^ 63 : Int) ≤ hi ∧ hi < 2 ^ 63) := by
  omega

private theorem int62_cur_hi {lo cur hi : Int}
    (hlo : -(2 ^ 62 : Int) ≤ lo) (hhi : hi + 1 < 2 ^ 62)
    (h1 : lo ≤ cur) (h2 : cur ≤ hi) :
    (-(2 ^ 63 : Int) ≤ cur ∧ cur < 2 ^ 63) ∧ (-(2 ^ 63 : Int) ≤ hi ∧ hi < 2 ^ 63) := by
  omega

private theorem toNat_zero_gt {cur hi : Int} (h1 : cur ≤ hi + 1) (h2 : (hi + 1 - cur).toNat = 0) :
    hi < cur := by
  omega

private theorem toNat_succ_step {cur hi : Int} {m : Nat}
    (h1 : cur ≤ hi + 1) (h2 : (hi + 1 - cur).toNat = m + 1) :
    cur ≤ hi ∧ cur + 1 ≤ hi + 1 ∧ (hi + 1 - (cur + 1)).toNat = m := by
  omega

private theorem cyEnTryFail_le_pass_leaf (q : Nat) :
    cyEnTryFail ≤ cyEnTryPass + cyEnLeaf q := by
  unfold cyEnTryPass; omega

private theorem cyEnTryPass_leaf_next (q : Nat) :
    cyEnTryPass + cyEnLeaf q + cyEnNext ≤ cyEnTryLeaf q := by
  unfold cyEnTryLeaf; exact le_rfl

/-- Single iteration of level-0 loop (`en_try` -> fail/leaf -> `en_next` -> `en_try`). -/
theorem run_en_leaf_iter {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b ret : Nat} {aBound : Nat → Nat} {x_suf bX : Nat → Int} {rem cur hi bRem : Int} {sc : State}
    (hrq : 0 < b - a) (hab : b ≤ k) (harith : FPEnumArithOk MU D a b aBound)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a 1 (b - a) x_suf)
    (hcur_lo : fpLo FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf) ≤ cur)
    (hcur_le : cur ≤ hi) (hhi_eq : hi = fpHi FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf))
    (hbInv : BestInv MU D a (b - a) bRem bX)
    (hpc_c : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs_c : FPRegs elay.toFPLayout sc)
    (hst_c : EnumStatic elay MU D a b ret sc)
    (hcur_c : rdW sc (elay.eb + 24) = BitVec.ofNat 64 0)
    (hx0_c : rdW sc (elay.xAddr 0) = BitVec.ofInt 64 cur)
    (hhi_c : rdW sc (elay.hiAddr 0) = BitVec.ofInt 64 hi)
    (hnz_c : rdW sc (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hsj_c : getS sc (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf)
    (hrem_c : getS sc (elay.remAddr 1) FP_L_W = rem)
    (hxu_c : ∀ u, 0 < u → u < b - a → rdW sc (elay.xAddr u) = BitVec.ofInt 64 (x_suf u))
    (hbr_c : getS sc elay.bestRemAddr FP_L_W = bRem)
    (hbx_c : ∀ t < b - a, rdW sc (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) :
    ∃ (sn' : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn' (cyEnTryLeaf (b - a)) (cyEnTryLeaf (b - a)) ∧
      sn'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) ∧
      FPRegs elay.toFPLayout sn' ∧
      MemExcept sc sn' (EnumDfsMod elay 0) ∧
      EnumStatic elay MU D a b ret sn' ∧
      rdW sn' (elay.eb + 24) = BitVec.ofNat 64 0 ∧
      rdW sn' (elay.xAddr 0) = BitVec.ofInt 64 (cur + 1) ∧
      rdW sn' (elay.hiAddr 0) = BitVec.ofInt 64 hi ∧
      rdW sn' (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn' (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf ∧
      getS sn' (elay.remAddr 1) FP_L_W = rem ∧
      (∀ u, 0 < u → u < b - a → rdW sn' (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) ∧
      getS sn' elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, rdW sn' (elay.bestXAddr t) = BitVec.ofInt 64 (bX1 t)) ∧
      BestInv MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → y 0 = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  classical
  have hq_le := harith.hq_le
  have hmax_lt := harith.hmax_lt
  have hLW_pos : 0 < FP_L_W := by have := harith.hLW4; omega
  have hDr_pos := harith.hD_pos 0 hrq
  have hrem0_pos : 0 < fpRem0 (D a) := lt_trans hDr_pos (fpRem0_gt hDr_pos)
  set sj := fpSj MU a 0 (b - a) x_suf
  have hlo_bnd : -(2 ^ 62 : Int) ≤ fpLo FP_P (D (a + 0)) rem sj :=
    (harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.1
  have hhi_bnd : hi + 1 < 2 ^ 62 := by
    rw [hhi_eq]; exact (harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.2
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hbnd_cur : TryArithBounds sj cur (D (a + 0)) rem :=
    (harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.2 cur hcur_lo (by rw [← hhi_eq]; exact hcur_le)
  have h63 := int62_cur_hi hlo_bnd hhi_bnd hcur_lo hcur_le
  set nz0 : Bool := decide (∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0)
  have hnz_c' : rdW sc (elay.nzAddr 0) = BitVec.ofNat 64 (if nz0 then 1 else 0) := by
    simpa only [nz0, decide_eq_true_eq] using hnz_c
  obtain ⟨st, hregst, hremt, hfail, hleaf_br, _⟩ := run_en_try_body elay (nz := nz0) hrq hab hq_le hmax_lt
    harith.hPW_pos (Nat.lt_of_lt_of_le (by omega : FP_P_WORDS < FP_P_WORDS + 2) harith.hPW_gap)
    harith.hP_eq (lt_trans harith.hLW_lt (by decide))
    h63.1.1 h63.1.2 h63.2.1 h63.2.2 hcur_le hDr_pos hbnd_cur
    hpc_c hregs_c hst_c.hptrs hcur_c hst_c.htone hx0_c hhi_c hnz_c' hsj_c hrem_c (hst_c.hD 0 hrq)
  obtain ⟨rem', hrem'_w⟩ : ∃ v : Int, RemDef v (rem - fpTerm FP_P (D (a + 0)) sj cur) := ⟨_, ⟨rfl⟩⟩
  rw [← hrem'_w.eq] at hremt hfail hleaf_br
  set nz' : Bool := nz0 || decide (cur ≠ 0)
  set x_cur : Nat → Int := fun t => if t = 0 then cur else x_suf t
  have hto_next : ∃ (sn : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn (cyEnTryPass + cyEnLeaf (b - a)) (cyEnTryPass + cyEnLeaf (b - a)) ∧
      sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
      FPRegs elay.toFPLayout sn ∧
      MemExcept sc sn (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
        InRange addr (elay.remAddr 0) (elay.remAddr 0 + 8 * FP_L_W) ∨
        InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
        InRange addr elay.bestXBase (elay.bestXBase + 8 * FP_MAX_Q)) ∧
      getS sn elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, rdW sn (elay.bestXAddr t) = BitVec.ofInt 64 (bX1 t)) ∧
      BestInv MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → y 0 = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
    by_cases hrem_lt1 : rem' < 1
    · obtain ⟨rf, hpcf, hmemf⟩ := hfail hrem_lt1
      refine ⟨st, bRem, bX, rf.mono (cyEnTryFail_le_pass_leaf (b - a)) (cyEnTryFail_le_pass_leaf (b - a)),
        hpcf, hregst,
        hmemf.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)),
        ?_, ?_, hbInv, le_rfl, ?_⟩
      · rw [hmemf.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by omega); omega), hbr_c]
      · intro t ht
        rw [hmemf _ (by clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1; have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.remAddr] at h; omega), hbx_c t ht]
      · intro y hy_u hy0 _ hy_tree
        have hrho_y : fpRho FP_P MU D a (b - a) y = fpTerm FP_P (D (a + 0)) sj cur + fpTailRho FP_P MU D a 1 (b - a) x_suf := by
          unfold fpRho; rw [fpTailRho_succ hrq, hy0, fpSj_congr_tail (fun u hu1 hu2 => hy_u u hu1 hu2),
            fpTailRho_congr (fun u hu1 hu2 => hy_u u (Nat.lt_of_lt_of_le Nat.zero_lt_one hu1) hu2)]
        linarith [hrem'_w.eq]
    · have hrem_ge1 : 1 ≤ rem' := not_lt.mp hrem_lt1
      obtain ⟨rp, hpcp, hmemp, hx5p, hx28p⟩ := hleaf_br ⟨hrem_ge1, rfl⟩
      have hmemp_dfs : MemExcept sc st (EnumDfsMod elay 0) := hmemp.mono fun addr h => Or.inl (by
        rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (by unfold InRange at h ⊢; simp only [EnumLayout.remAddr, zero_mul, add_zero] at h ⊢; exact h))))))))))
      have hst_t := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemp_dfs
      have hbr_t : getS st elay.bestRemAddr FP_L_W = bRem := by
        rw [hmemp.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1 hrem_ge1
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by omega); omega), hbr_c]
      have hx_t : ∀ t < b - a, rdW st (elay.xAddr t) = BitVec.ofInt 64 (x_cur t) := fun t ht => by
        rw [hmemp _ (by clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1 hrem_ge1; have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
          clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1 hrem_ge1
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega)]
        by_cases ht0 : t = 0
        · subst ht0; simp [x_cur, hx0_c]
        · simp [x_cur, ht0, hxu_c t (Nat.pos_of_ne_zero ht0) ht]
      have hrem'_le : rem' ≤ fpRem0 (D a) := by
        have h1 := fpTerm_nonneg (P := FP_P) (sj := sj) (xr := cur) hDr_pos
        have h2 := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := 1) (q := b - a)
          (fun j _ hj => harith.hD_pos j hj) x_suf
        linarith [hrem'_w.eq]
      obtain ⟨sl, rl, hpcl, hregsl, hmeml, hleaf_res⟩ := run_en_leaf elay hrq hq_le hmax_lt hLW_pos
        (lt_trans harith.hLW_lt (by decide)) hrem0_pos.le harith.hrem0_lt (lt_of_lt_of_le zero_lt_one hrem_ge1) hrem'_le
        hbInv.1 hbInv.2.1 hpcp hregst hst_t.hptrs hx5p hx28p hst_t.hrem0 hremt hbr_t hx_t
      have hrho_cur : fpRho FP_P MU D a (b - a) x_cur = fpRem0 (D a) - rem' := by
        unfold fpRho; rw [fpTailRho_succ hrq]
        have h0 : x_cur 0 = cur := by simp [x_cur]
        have hsj_eq : fpSj MU a 0 (b - a) x_cur = sj := fpSj_congr_tail fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt hu1]
        have htail_eq : fpTailRho FP_P MU D a 1 (b - a) x_cur = fpTailRho FP_P MU D a 1 (b - a) x_suf :=
          fpTailRho_congr fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hu1)]
        rw [h0, hsj_eq, htail_eq]; linarith [hrem'_w.eq]
      have hmem_cl : MemExcept sc sl (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
          InRange addr (elay.remAddr 0) (elay.remAddr 0 + 8 * FP_L_W) ∨
          InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
          InRange addr elay.bestXBase (elay.bestXBase + 8 * FP_MAX_Q)) :=
        (hmemp.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))).trans
          (hmeml.mono fun _ h => by
            rcases h with h|h|h|h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      by_cases hupd : (nz' = true) ∧ fpRem0 (D a) - rem' < bRem
      · simp only [hupd, and_self, ite_true] at hleaf_res
        have hnz_cur : ∃ t < b - a, x_cur t ≠ 0 := by
          rcases Bool.or_eq_true_iff.mp hupd.1 with h1 | h2
          · rw [decide_eq_true_eq] at h1; obtain ⟨t, ht1, ht2, ht3⟩ := h1
            exact ⟨t, ht2, by simp [x_cur, Nat.ne_of_gt ht1, ht3]⟩
          · rw [decide_eq_true_eq] at h2; exact ⟨0, hrq, by simp [x_cur, h2]⟩
        refine ⟨sl, fpRem0 (D a) - rem', x_cur, rp.thenDo rl, hpcl, hregsl, hmem_cl,
          hleaf_res.1, hleaf_res.2,
          ⟨Int.sub_nonneg.mpr hrem'_le, Int.sub_le_self _ (le_trans zero_le_one hrem_ge1), fun _ => ⟨hnz_cur, hrho_cur⟩⟩,
          le_of_lt hupd.2, ?_⟩
        intro y hy_u hy0 _ _
        have hrho_eq : fpRho FP_P MU D a (b - a) y = fpRho FP_P MU D a (b - a) x_cur :=
          fpTailRho_congr fun u _ hu2 => by
            by_cases hu0 : u = 0
            · subst hu0; simp [x_cur, hy0]
            · simp [x_cur, hu0, hy_u u (Nat.pos_of_ne_zero hu0) hu2]
        rw [hrho_eq, hrho_cur]
      · simp only [hupd, ite_false] at hleaf_res
        have hbx_sl : ∀ t < b - a, rdW sl (elay.bestXAddr t) = BitVec.ofInt 64 (bX t) := fun t ht => by
          rw [hleaf_res.2 t ht, hmemp _ (by clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1 hrem_ge1 hrem'_le hrho_cur hupd; have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
            clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1 hrem_ge1 hrem'_le hrho_cur hupd
            rcases h with h|h
            · unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
            · unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.remAddr] at h; omega), hbx_c t ht]
        refine ⟨sl, bRem, bX, rp.thenDo rl, hpcl, hregsl, hmem_cl, hleaf_res.1, hbx_sl, hbInv, le_rfl, ?_⟩
        intro y hy_u hy0 hy_nz _
        have hnz'_t : nz' = true := by
          obtain ⟨t, ht1, ht2⟩ := hy_nz
          by_cases ht0 : t = 0
          · subst ht0; simp only [nz', Bool.or_eq_true, decide_eq_true_eq]; right; exact hy0 ▸ ht2
          · simp only [nz', nz0, Bool.or_eq_true, decide_eq_true_eq]; left
            exact ⟨t, Nat.pos_of_ne_zero ht0, ht1, by rw [← hy_u t (Nat.pos_of_ne_zero ht0) ht1]; exact ht2⟩
        have hrho_eq : fpRho FP_P MU D a (b - a) y = fpRem0 (D a) - rem' := by
          have h1 : fpRho FP_P MU D a (b - a) y = fpRho FP_P MU D a (b - a) x_cur :=
            fpTailRho_congr fun u _ hu2 => by
              by_cases hu0 : u = 0
              · subst hu0; simp [x_cur, hy0]
              · simp [x_cur, hu0, hy_u u (Nat.pos_of_ne_zero hu0) hu2]
          rw [h1, hrho_cur]
        rw [hrho_eq]; by_contra hlt; push Not at hlt; exact hupd ⟨hnz'_t, hlt⟩
  obtain ⟨sn, bRem1, bX1, rn, hpcn, hregsn, hmemn, hbrn, hbxn, hbInv1, hble1, hmin1⟩ := hto_next
  have hmemn_dfs : MemExcept sc sn (EnumDfsMod elay 0) := hmemn.mono fun addr h => Or.inl (by
    rcases h with h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by unfold InRange at h ⊢; simp only [EnumLayout.remAddr, zero_mul, add_zero] at h ⊢; exact h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hst_n := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemn_dfs
  have hcur_n : rdW sn (elay.eb + 24) = BitVec.ofNat 64 0 := by
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h|h|h|h|h
      · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · omega
      · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega
      · unfold InRange at h; omega
      · unfold InRange at h; omega), hcur_c]
  have hx0_n : rdW sn (elay.xAddr 0) = BitVec.ofInt 64 cur := by
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
      rcases h with h|h|h|h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · simp only [EnumLayout.xAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega), hx0_c]
  have h63_next := int62_to_63 hlo_bnd hhi_bnd hcur_lo (Int.le_add_one hcur_le)
  have h63_c1 := int62_to_63 hlo_bnd hhi_bnd (Int.le_add_one hcur_lo) (Int.add_le_add_right hcur_le 1)
  obtain ⟨sn', rn', hpcn', hregsn', hmemn', hx0_n'⟩ := run_en_next elay (Nat.lt_of_lt_of_le hrq hq_le) hmax_lt
    h63_next.1.1 h63_c1.1.2 hpcn hregsn hst_n.hptrs hcur_n hx0_n
  have hmem_n'_dfs : MemExcept sn sn' (EnumDfsMod elay 0) :=
    (MemExcept.of_memOnlyIn_range hmemn').mono fun addr ha =>
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at ha ⊢; simp only [EnumLayout.xAddr] at ha; omega))))))
  have hst_n' := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_n hmem_n'_dfs
  refine ⟨sn', bRem1, bX1, (rn.thenDo rn').mono (cyEnTryPass_leaf_next (b - a)) (cyEnTryPass_leaf_next (b - a)),
    hpcn', hregsn', hmemn_dfs.trans hmem_n'_dfs, hst_n', ?_, hx0_n', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv1, hble1, hmin1⟩
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp [EnumLayout.xAddr]; omega)), hcur_n]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (Or.inr (by simp [EnumLayout.hiAddr, EnumLayout.xAddr]; omega)),
        hmemn _ (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (fun h => by
          rcases h with h|h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.hiAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.hiAddr, EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.hiAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.hiAddr] at h; omega), hhi_c]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (Or.inr (by simp [EnumLayout.nzAddr, EnumLayout.xAddr]; omega)),
        hmemn _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
          rcases h with h|h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.nzAddr, EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.nzAddr] at h; omega), hnz_c]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.sjAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.remAddr] at h
            have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by omega); omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega), hsj_c]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have : 1 * (8 * FP_L_W) + 8 * w < (FP_MAX_Q + 1) * (8 * FP_L_W) := by
              have := Nat.mul_le_mul_right (8 * FP_L_W) (show 1 ≤ FP_MAX_Q by omega)
              have h2 : (FP_MAX_Q + 1) * (8 * FP_L_W) = FP_MAX_Q * (8 * FP_L_W) + 8 * FP_L_W := by rw [Nat.add_mul, Nat.one_mul]
              omega
            omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega), hrem_c]
  · intro u hu1 hu2
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (Or.inr (by simp [EnumLayout.xAddr]; omega)),
        hmemn _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
          rcases h with h|h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.xAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega), hxu_c u hu1 hu2]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
      unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega), hbrn]
  · intro t ht
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (Or.inr (by simp [EnumLayout.bestXAddr, EnumLayout.xAddr]; omega)), hbxn t ht]

/-- Full level-0 inner loop over `cur ∈ [lo, hi + 1]`. -/
theorem run_en_leaf_loop {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b ret : Nat} {aBound : Nat → Nat} {x_suf : Nat → Int} {rem hi : Int}
    (hrq : 0 < b - a) (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnumArithOk MU D a b aBound)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a 1 (b - a) x_suf)
    (hhi_eq : hi = fpHi FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf)) :
    ∀ (cnt : Nat) (cur : Int) (sc : State) (bRem : Int) (bX : Nat → Int),
      fpLo FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf) ≤ cur → cur ≤ hi + 1 → (hi + 1 - cur).toNat = cnt →
      BestInv MU D a (b - a) bRem bX →
      sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) →
      FPRegs elay.toFPLayout sc →
      EnumStatic elay MU D a b ret sc →
      rdW sc (elay.eb + 24) = BitVec.ofNat 64 0 →
      rdW sc (elay.xAddr 0) = BitVec.ofInt 64 cur →
      rdW sc (elay.hiAddr 0) = BitVec.ofInt 64 hi →
      rdW sc (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
      getS sc (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf →
      getS sc (elay.remAddr 1) FP_L_W = rem →
      (∀ u, 0 < u → u < b - a → rdW sc (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) →
      getS sc elay.bestRemAddr FP_L_W = bRem →
      (∀ t < b - a, rdW sc (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) →
      ∃ (sf : State) (bRem' : Int) (bX' : Nat → Int),
        GuardedRunsLe regions sc sf (cnt * cyEnTryLeaf (b - a) + cyEnTailUp) (cnt * cyEnTryLeaf (b - a) + cyEnTailUp) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept sc sf (EnumDfsMod elay 0) ∧
        (1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 1) ∧
        (1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bRem' ∧
        (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bX' t)) ∧
        BestInv MU D a (b - a) bRem' bX' ∧
        bRem' ≤ bRem ∧
        (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → cur ≤ y 0 → y 0 ≤ hi →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bRem' ≤ fpRho FP_P MU D a (b - a) y) := by
  have hlo_bnd := (harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.1
  have hhi_bnd : hi + 1 < 2 ^ 62 := by rw [hhi_eq]; exact (harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.2
  intro cnt
  induction cnt with
  | zero =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem _ _ _ _ hbr_c hbx_c
    have hgt := toNat_zero_gt hhi_c hcnt
    have h63 := int62_to_63 hlo_bnd hhi_bnd hlo_c hhi_c
    obtain ⟨su, ru, hregsu, hmemu, hlt_u, heq_u, hbru, hbxu⟩ := run_en_try_finish elay hrq harith.hq_le harith.hmax_lt hret
      h63.1.1 h63.1.2 h63.2.1 h63.2.2 hgt hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hbr_c hbx_c
    exact ⟨su, bRem, bX, ru.mono (by simp) (by simp), hregsu, hmemu, hlt_u, heq_u, hbru, hbxu,
      hbInv, le_rfl, fun _ _ h1 h2 _ _ => (not_lt_of_ge (le_trans h1 h2) hgt).elim⟩
  | succ m ih =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    have hstep := toNat_succ_step hhi_c hcnt
    obtain ⟨sn', bRem1, bX1, r_it, hpcn', hregsn', hmemn', hstn', hcur_n', hx0_n', hhi_n', hnz_n', hsj_n', hrem_n', hxu_n', hbr_n', hbx_n', hbInv1, hble1, hmin1⟩ :=
      run_en_leaf_iter elay hrq hab harith hrem_pos hrem_eq hlo_c hstep.1 hhi_eq hbInv
        hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    obtain ⟨sf, bRem2, bX2, rf, hregsf, hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2, hmin2⟩ :=
      ih (cur + 1) sn' bRem1 bX1 (Int.le_add_one hlo_c) hstep.2.1 hstep.2.2 hbInv1 hpcn' hregsn' hstn' hcur_n' hx0_n' hhi_n' hnz_n' hsj_n' hrem_n' hxu_n' hbr_n' hbx_n'
    have hcy_eq : cyEnTryLeaf (b - a) + (m * cyEnTryLeaf (b - a) + cyEnTailUp) = (m + 1) * cyEnTryLeaf (b - a) + cyEnTailUp := by
      rw [Nat.succ_mul]; ring
    refine ⟨sf, bRem2, bX2, (r_it.thenDo rf).mono (le_of_eq hcy_eq) (le_of_eq hcy_eq),
      hregsf, hmemn'.trans hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2.trans hble1, ?_⟩
    intro y hy_u hc1 hc2 hy_nz hy_tree
    by_cases hy0 : y 0 = cur
    · exact hble2.trans (hmin1 y hy_u hy0 hy_nz hy_tree)
    · exact hmin2 y hy_u (Int.add_one_le_iff.mpr (lt_of_le_of_ne hc1 (Ne.symm hy0))) hc2 hy_nz hy_tree

/-- Per-candidate cycle cost at internal level `j + 1`. -/
noncomputable def intIterCost (D : Nat → Int) (a q j : Nat) (aBound : Nat → Nat)
    (sj rem t : Int) : Nat :=
  let rem' := rem - fpTerm FP_P (D (a + (j + 1))) sj t
  cyEnTryFailCost + if 1 ≤ rem' then
    cyEnTryInt + fpDfsBound aBound q j (fpPadRem FP_P D a (j + 1) rem' / fpRTop FP_P D a q)
  else 0

/-- Single iteration of internal level `j + 1` given child DFS oracle at level `j`. -/
theorem run_en_int_iter {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b j ret : Nat} {aBound : Nat → Nat} {x_suf bX : Nat → Int} {rem cur hi bRem : Int} {sc : State}
    (hrq : j + 1 < b - a) (hab : b ≤ k) (harith : FPEnumArithOk MU D a b aBound)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 2) (b - a) x_suf)
    (hcur_lo : fpLo FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf) ≤ cur)
    (hcur_le : cur ≤ hi) (hhi_eq : hi = fpHi FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf))
    (hbInv : BestInv MU D a (b - a) bRem bX)
    (hchild : ∀ (x_c bestXc : Nat → Int) (remc bestRemc : Int) (s_c : State),
      0 < remc → remc = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_c →
      BestInv MU D a (b - a) bestRemc bestXc →
      s_c.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) →
      FPRegs elay.toFPLayout s_c →
      EnumStatic elay MU D a b ret s_c →
      rdW s_c (elay.eb + 24) = BitVec.ofNat 64 j →
      rdW s_c (elay.nzAddr j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < b - a ∧ x_c t ≠ 0 then 1 else 0) →
      getS s_c (elay.remAddr (j + 1)) FP_L_W = remc →
      (∀ u, j < u → u < b - a → rdW s_c (elay.xAddr u) = BitVec.ofInt 64 (x_c u)) →
      getS s_c elay.bestRemAddr FP_L_W = bestRemc →
      (∀ t < b - a, rdW s_c (elay.bestXAddr t) = BitVec.ofInt 64 (bestXc t)) →
      ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
        GuardedRunsLe regions s_c sf
          (fpDfsBound aBound (b - a) j (fpPadRem FP_P D a (j + 1) remc / fpRTop FP_P D a (b - a)))
          (fpDfsBound aBound (b - a) j (fpPadRem FP_P D a (j + 1) remc / fpRTop FP_P D a (b - a))) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s_c sf (EnumDfsMod elay j) ∧
        (j + 1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 1)) ∧
        (j + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
        (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bestX1 t)) ∧
        BestInv MU D a (b - a) bestRem1 bestX1 ∧
        bestRem1 ≤ bestRemc ∧
        (∀ y : Nat → Int, (∀ u, j < u → u < b - a → y u = x_c u) →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bestRem1 ≤ fpRho FP_P MU D a (b - a) y))
    (hpc_c : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs_c : FPRegs elay.toFPLayout sc)
    (hst_c : EnumStatic elay MU D a b ret sc)
    (hcur_c : rdW sc (elay.eb + 24) = BitVec.ofNat 64 (j + 1))
    (hxr_c : rdW sc (elay.xAddr (j + 1)) = BitVec.ofInt 64 cur)
    (hhi_c : rdW sc (elay.hiAddr (j + 1)) = BitVec.ofInt 64 hi)
    (hnz_c : rdW sc (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hsj_c : getS sc (elay.sjAddr (j + 1)) FP_L_W = fpSj MU a (j + 1) (b - a) x_suf)
    (hrem_c : getS sc (elay.remAddr (j + 2)) FP_L_W = rem)
    (hxu_c : ∀ u, j + 1 < u → u < b - a → rdW sc (elay.xAddr u) = BitVec.ofInt 64 (x_suf u))
    (hbr_c : getS sc elay.bestRemAddr FP_L_W = bRem)
    (hbx_c : ∀ t < b - a, rdW sc (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) :
    let sj := fpSj MU a (j + 1) (b - a) x_suf
    ∃ (sn' : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn' (intIterCost D a (b - a) j aBound sj rem cur)
        (intIterCost D a (b - a) j aBound sj rem cur) ∧
      sn'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) ∧
      FPRegs elay.toFPLayout sn' ∧
      MemExcept sc sn' (EnumDfsMod elay (j + 1)) ∧
      EnumStatic elay MU D a b ret sn' ∧
      rdW sn' (elay.eb + 24) = BitVec.ofNat 64 (j + 1) ∧
      rdW sn' (elay.xAddr (j + 1)) = BitVec.ofInt 64 (cur + 1) ∧
      rdW sn' (elay.hiAddr (j + 1)) = BitVec.ofInt 64 hi ∧
      rdW sn' (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn' (elay.sjAddr (j + 1)) FP_L_W = sj ∧
      getS sn' (elay.remAddr (j + 2)) FP_L_W = rem ∧
      (∀ u, j + 1 < u → u < b - a → rdW sn' (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) ∧
      getS sn' elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, rdW sn' (elay.bestXAddr t) = BitVec.ofInt 64 (bX1 t)) ∧
      BestInv MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → y (j + 1) = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  classical
  intro sj
  have hq_le := harith.hq_le
  have hmax_lt := harith.hmax_lt
  have hDr_pos := harith.hD_pos (j + 1) hrq
  have hlo_bnd := (harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.1
  have hhi_bnd : hi + 1 < 2 ^ 62 := by
    rw [hhi_eq]; exact (harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.2
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hbnd_cur : TryArithBounds sj cur (D (a + (j + 1))) rem :=
    (harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.2 cur hcur_lo (by rw [← hhi_eq]; exact hcur_le)
  have h63 := int62_cur_hi hlo_bnd hhi_bnd hcur_lo hcur_le
  set nz0 : Bool := decide (∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0)
  have hnz_c' : rdW sc (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if nz0 then 1 else 0) := by
    simpa only [nz0, decide_eq_true_eq] using hnz_c
  obtain ⟨st, hregst, hremt, hfail, _, hdesc⟩ := run_en_try_body elay (nz := nz0) hrq hab hq_le hmax_lt
    harith.hPW_pos (Nat.lt_of_lt_of_le (by omega : FP_P_WORDS < FP_P_WORDS + 2) harith.hPW_gap)
    harith.hP_eq (lt_trans harith.hLW_lt (by decide))
    h63.1.1 h63.1.2 h63.2.1 h63.2.2 hcur_le hDr_pos hbnd_cur
    hpc_c hregs_c hst_c.hptrs hcur_c hst_c.htone hxr_c hhi_c hnz_c' hsj_c hrem_c (hst_c.hD (j + 1) hrq)
  obtain ⟨rem', hrem'_w⟩ : ∃ v : Int, RemDef v (rem - fpTerm FP_P (D (a + (j + 1))) sj cur) := ⟨_, ⟨rfl⟩⟩
  rw [← hrem'_w.eq] at hremt hfail hdesc
  set x_cur : Nat → Int := fun u => if u = j + 1 then cur else x_suf u
  -- Merge fail and descend+child into state sn at lbl_en_next
  have hto_next : ∃ (sn : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn (intIterCost D a (b - a) j aBound sj rem cur - cyEnNext)
        (intIterCost D a (b - a) j aBound sj rem cur - cyEnNext) ∧
      sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
      FPRegs elay.toFPLayout sn ∧
      MemExcept sc sn (EnumDfsMod elay (j + 1)) ∧
      EnumStatic elay MU D a b ret sn ∧
      rdW sn (elay.eb + 24) = BitVec.ofNat 64 (j + 1) ∧
      rdW sn (elay.xAddr (j + 1)) = BitVec.ofInt 64 cur ∧
      rdW sn (elay.hiAddr (j + 1)) = BitVec.ofInt 64 hi ∧
      rdW sn (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn (elay.sjAddr (j + 1)) FP_L_W = sj ∧
      getS sn (elay.remAddr (j + 2)) FP_L_W = rem ∧
      (∀ u, j + 1 < u → u < b - a → rdW sn (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) ∧
      getS sn elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, rdW sn (elay.bestXAddr t) = BitVec.ofInt 64 (bX1 t)) ∧
      BestInv MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → y (j + 1) = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
    by_cases hlt1 : rem' < 1
    · obtain ⟨rf, hpcf, hmemf⟩ := hfail hlt1
      have hmemf_dfs : MemExcept sc st (EnumDfsMod elay (j + 1)) := hmemf.mono fun addr h => Or.inl (by
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
            unfold InRange at h ⊢; simp only [EnumLayout.remAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega))))))))))
      have hst_t := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemf_dfs
      have hdisj_f : ∀ addr, ¬EnumScratchMod elay addr → ¬InRange addr (elay.remAddr (j + 1)) (elay.remAddr (j + 1) + 8 * FP_L_W) →
          addr < 2 ^ 64 → rdW st addr = rdW sc addr := fun addr h1 h2 ha => hmemf addr ha (fun h => by rcases h with h|h; exact h1 h; exact h2 h)
      have hcost_f : cyEnTryFail ≤ intIterCost D a (b - a) j aBound sj rem cur - cyEnNext := by
        unfold intIterCost cyEnTryFailCost; dsimp only; rw [← hrem'_w.eq]; simp only [not_le.mpr hlt1, ↓reduceIte]
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1; omega
      refine ⟨st, bRem, bX, rf.mono hcost_f hcost_f, hpcf, hregst, hmemf_dfs, hst_t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv, le_rfl, ?_⟩
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega) (by have := elay.ehdr_ok.lt_pow64; omega), hcur_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega) (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega), hxr_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.hiAddr, EnumLayout.remAddr] at h; omega) (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega), hhi_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.nzAddr, EnumLayout.remAddr] at h; omega) (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega), hnz_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hmemf.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.remAddr] at h
            have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            omega), hsj_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hmemf.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have h1 := Nat.add_mul j 1 (8 * FP_L_W); have h2 := Nat.add_mul j 2 (8 * FP_L_W); omega), hrem_c]
      · intro u hu1 hu2
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega) (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega), hxu_c u hu1 hu2]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hmemf.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            omega), hbr_c]
      · intro t ht
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.remAddr] at h; omega) (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega), hbx_c t ht]
      · intro y hy_u hyj _ hy_tree
        have htail_le := fpTailRho_le_fpRho (P := FP_P) (MU := MU) (D := D) (a := a) (s := j + 1) (q := b - a) (x := y) harith.hD_pos
        have htail_y : fpTailRho FP_P MU D a (j + 1) (b - a) y = fpTerm FP_P (D (a + (j + 1))) sj cur + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
          rw [fpTailRho_succ hrq, hyj, fpSj_congr_tail (fun u hu1 hu2 => hy_u u hu1 hu2),
              fpTailRho_congr (fun u hu1 hu2 => hy_u u (Nat.lt_of_succ_le hu1) hu2)]
        linarith [hrem'_w.eq]
    · have hge1 : 1 ≤ rem' := not_lt.mp hlt1
      obtain ⟨rp, hpcp, hmemp, hcurp, hnzp⟩ := hdesc ⟨hge1, Nat.succ_pos j⟩
      have hmemp_dfs : MemExcept sc st (EnumDfsMod elay (j + 1)) := hmemp.mono fun addr h => Or.inl (by
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1
        rcases h with h|h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
            simp only [EnumLayout.nzAddr, Nat.add_sub_cancel] at h; unfold InRange; omega))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
            unfold InRange at h ⊢; simp only [EnumLayout.remAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega))))))))))
      have hst_t := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemp_dfs
      have hrem'_eq : rem' = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_cur := by
        have h1 : fpTailRho FP_P MU D a (j + 1) (b - a) x_cur =
            fpTerm FP_P (D (a + (j + 1))) sj cur + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
          rw [fpTailRho_succ hrq]
          have h0 : x_cur (j + 1) = cur := by simp [x_cur]
          have hsj_eq : fpSj MU a (j + 1) (b - a) x_cur = sj := fpSj_congr_tail fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt hu1]
          have ht_eq : fpTailRho FP_P MU D a (j + 2) (b - a) x_cur = fpTailRho FP_P MU D a (j + 2) (b - a) x_suf :=
            fpTailRho_congr fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt (Nat.lt_of_succ_le hu1)]
          rw [h0, hsj_eq, ht_eq]
        linarith [hrem'_w.eq]
      have hnz_eq : (nz0 || decide (cur ≠ 0)) =
          decide (∃ t, j < t ∧ t < b - a ∧ x_cur t ≠ 0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [nz0, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨t, ht1, ht2, ht3⟩ | hcur0)
          · exact ⟨t, Nat.lt_of_succ_lt ht1, ht2, by simp [x_cur, Nat.ne_of_gt ht1, ht3]⟩
          · exact ⟨j + 1, Nat.lt_succ_self j, hrq, by simp [x_cur, hcur0]⟩
        · rintro ⟨t, ht1, ht2, ht3⟩
          by_cases htj : t = j + 1
          · subst htj; right; simp [x_cur] at ht3; exact ht3
          · left; exact ⟨t, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt ht1) (Ne.symm htj), ht2, by simp [x_cur, htj] at ht3; exact ht3⟩
      have hnzp' : rdW st (elay.nzAddr j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < b - a ∧ x_cur t ≠ 0 then 1 else 0) := by
        simpa only [Nat.add_sub_cancel, hnz_eq, decide_eq_true_eq] using hnzp
      have hx_t : ∀ u, j < u → u < b - a → rdW st (elay.xAddr u) = BitVec.ofInt 64 (x_cur u) := fun u hu1 hu2 => by
        rw [hmemp _ (by clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq; have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
          clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.xAddr] at h; omega
          · simp only [EnumLayout.xAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega)]
        by_cases huj : u = j + 1
        · subst huj; simp [x_cur, hxr_c]
        · simp [x_cur, huj, hxu_c u (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hu1) (Ne.symm huj)) hu2]
      have hbr_t : getS st elay.bestRemAddr FP_L_W = bRem := by
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq
        rw [hmemp.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · omega
          · simp only [EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            omega), hbr_c]
      have hbx_t : ∀ t < b - a, rdW st (elay.bestXAddr t) = BitVec.ofInt 64 (bX t) := fun t ht => by
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq
        rw [hmemp _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.bestXAddr] at h; omega
          · simp only [EnumLayout.bestXAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.remAddr] at h; omega), hbx_c t ht]
      obtain ⟨sd, bRem1, bX1, rd, hregsd, hmemd, hlt_d, _, hbrd, hbxd, hbInv1, hble1, hmind⟩ :=
        hchild x_cur bX rem' bRem st (lt_of_lt_of_le zero_lt_one hge1) hrem'_eq hbInv hpcp hregst hst_t
          (by simpa [Nat.add_sub_cancel] using hcurp) hnzp' hremt hx_t hbr_t hbx_t
      have hmemd_up : MemExcept st sd (EnumDfsMod elay (j + 1)) := hmemd.mono fun _ h => enumDfsMod_mono elay (Nat.le_succ j) h
      have hst_d := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_t hmemd_up
      have hpar := dfsMod_preserves_parent (r := j + 1) (Nat.succ_pos j) (Nat.lt_of_lt_of_le hrq hq_le) (by simpa [Nat.add_sub_cancel] using hmemd)
      have hcost_d : cyEnTryPass + fpDfsBound aBound (b - a) j (fpPadRem FP_P D a (j + 1) rem' / fpRTop FP_P D a (b - a)) ≤
          intIterCost D a (b - a) j aBound sj rem cur - cyEnNext := by
        unfold intIterCost cyEnTryInt cyEnTryFailCost; dsimp only; rw [← hrem'_w.eq]; simp only [hge1, ↓reduceIte]
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq hbInv1 hble1 hmind; omega
      refine ⟨sd, bRem1, bX1, (rp.thenDo rd).mono hcost_d hcost_d, (hlt_d hrq).1, hregsd,
        hmemp_dfs.trans hmemd_up, hst_d, (hlt_d hrq).2, ?_, ?_, ?_, ?_, ?_, ?_, hbrd, hbxd, hbInv1, hble1, ?_⟩
      · rw [hpar.1 (j + 1) le_rfl (Nat.lt_of_lt_of_le hrq hq_le), hx_t (j + 1) (Nat.lt_succ_self j) hrq]; simp [x_cur]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq hbInv1 hble1 hmind
        rw [hpar.2.1 (j + 1) le_rfl (by omega), hmemp _ (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (fun h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.hiAddr] at h; omega
          · simp only [EnumLayout.hiAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.hiAddr, EnumLayout.remAddr] at h; omega), hhi_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq hbInv1 hble1 hmind
        rw [hpar.2.2.1 (j + 1) le_rfl (by omega), hmemp _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.nzAddr] at h; omega
          · simp only [EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.nzAddr, EnumLayout.remAddr] at h; omega), hnz_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq hbInv1 hble1 hmind
        rw [hpar.2.2.2.2 (j + 1) le_rfl (by omega), hmemp.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.sjAddr] at h; omega
          · simp only [EnumLayout.sjAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.remAddr] at h
            have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            omega), hsj_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq hbInv1 hble1 hmind
        rw [hpar.2.2.2.1 (j + 2) (by omega) (by omega), hmemp.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.remAddr] at h; omega
          · simp only [EnumLayout.remAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have h1 := Nat.add_mul j 1 (8 * FP_L_W); have h2 := Nat.add_mul j 2 (8 * FP_L_W); omega), hrem_c]
      · intro u hu1 hu2
        rw [hpar.1 u (Nat.le_of_lt hu1) (Nat.lt_of_lt_of_le hu2 hq_le), hx_t u (Nat.lt_of_succ_lt hu1) hu2]; simp [x_cur, Nat.ne_of_gt hu1]
      · intro y hy_u hyj hy_nz hy_tree
        refine hmind y (fun u hu1 hu2 => ?_) hy_nz hy_tree
        by_cases huj : u = j + 1
        · subst huj; simp [x_cur, hyj]
        · simp [x_cur, huj, hy_u u (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hu1) (Ne.symm huj)) hu2]
  obtain ⟨sn, bRem1, bX1, rn, hpcn, hregsn, hmemn, hst_n, hcur_n, hxr_n, hhi_n, hnz_n, hsj_n, hrem_n, hxu_n, hbrn, hbxn, hbInv1, hble1, hmin1⟩ := hto_next
  have h63_next := int62_to_63 hlo_bnd hhi_bnd hcur_lo (Int.le_add_one hcur_le)
  have h63_c1 := int62_to_63 hlo_bnd hhi_bnd (Int.le_add_one hcur_lo) (Int.add_le_add_right hcur_le 1)
  obtain ⟨sn', rn', hpcn', hregsn', hmemn', hxr_n'⟩ := run_en_next elay (Nat.lt_of_lt_of_le hrq hq_le) hmax_lt
    h63_next.1.1 h63_c1.1.2 hpcn hregsn hst_n.hptrs hcur_n hxr_n
  have hmem_n'_dfs : MemExcept sn sn' (EnumDfsMod elay (j + 1)) :=
    (MemExcept.of_memOnlyIn_range hmemn').mono fun addr ha =>
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
        unfold InRange at ha ⊢; simp only [EnumLayout.xAddr] at ha; omega))))))
  have hst_n' := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_n hmem_n'_dfs
  have hcy_ge : cyEnNext ≤ intIterCost D a (b - a) j aBound sj rem cur := by
    unfold intIterCost cyEnTryFailCost; dsimp only; rw [← hrem'_w.eq]
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1; omega
  refine ⟨sn', bRem1, bX1, (rn.thenDo rn').mono (Nat.sub_add_cancel hcy_ge |>.le) (Nat.sub_add_cancel hcy_ge |>.le),
    hpcn', hregsn', hmemn.trans hmem_n'_dfs, hst_n', ?_, hxr_n', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv1, hble1, hmin1⟩
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp [EnumLayout.xAddr]; omega)), hcur_n]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (Or.inr (by simp [EnumLayout.hiAddr, EnumLayout.xAddr]; omega)), hhi_n]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (Or.inr (by simp [EnumLayout.nzAddr, EnumLayout.xAddr]; omega)), hnz_n]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.xAddr] at h; omega), hsj_n]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.xAddr] at h; omega), hrem_n]
  · intro u hu1 hu2
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (Or.inr (by simp [EnumLayout.xAddr]; omega)), hxu_n u hu1 hu2]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
      unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega), hbrn]
  · intro t ht
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (Or.inr (by simp [EnumLayout.bestXAddr, EnumLayout.xAddr]; omega)), hbxn t ht]

/-- Full internal level `j + 1` loop over `cur ∈ [lo, hi + 1]`. -/
theorem run_en_int_loop {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b j ret : Nat} {aBound : Nat → Nat} {x_suf : Nat → Int} {rem hi : Int}
    (hrq : j + 1 < b - a) (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnumArithOk MU D a b aBound)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 2) (b - a) x_suf)
    (hhi_eq : hi = fpHi FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf))
    (hchild : ∀ (x_c bestXc : Nat → Int) (remc bestRemc : Int) (s_c : State),
      0 < remc → remc = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_c →
      BestInv MU D a (b - a) bestRemc bestXc →
      s_c.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) →
      FPRegs elay.toFPLayout s_c →
      EnumStatic elay MU D a b ret s_c →
      rdW s_c (elay.eb + 24) = BitVec.ofNat 64 j →
      rdW s_c (elay.nzAddr j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < b - a ∧ x_c t ≠ 0 then 1 else 0) →
      getS s_c (elay.remAddr (j + 1)) FP_L_W = remc →
      (∀ u, j < u → u < b - a → rdW s_c (elay.xAddr u) = BitVec.ofInt 64 (x_c u)) →
      getS s_c elay.bestRemAddr FP_L_W = bestRemc →
      (∀ t < b - a, rdW s_c (elay.bestXAddr t) = BitVec.ofInt 64 (bestXc t)) →
      ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
        GuardedRunsLe regions s_c sf
          (fpDfsBound aBound (b - a) j (fpPadRem FP_P D a (j + 1) remc / fpRTop FP_P D a (b - a)))
          (fpDfsBound aBound (b - a) j (fpPadRem FP_P D a (j + 1) remc / fpRTop FP_P D a (b - a))) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s_c sf (EnumDfsMod elay j) ∧
        (j + 1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 1)) ∧
        (j + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
        (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bestX1 t)) ∧
        BestInv MU D a (b - a) bestRem1 bestX1 ∧
        bestRem1 ≤ bestRemc ∧
        (∀ y : Nat → Int, (∀ u, j < u → u < b - a → y u = x_c u) →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bestRem1 ≤ fpRho FP_P MU D a (b - a) y)) :
    ∀ (cnt : Nat) (cur : Int) (sc : State) (bRem : Int) (bX : Nat → Int),
      fpLo FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf) ≤ cur → cur ≤ hi + 1 → (hi + 1 - cur).toNat = cnt →
      BestInv MU D a (b - a) bRem bX →
      sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) →
      FPRegs elay.toFPLayout sc →
      EnumStatic elay MU D a b ret sc →
      rdW sc (elay.eb + 24) = BitVec.ofNat 64 (j + 1) →
      rdW sc (elay.xAddr (j + 1)) = BitVec.ofInt 64 cur →
      rdW sc (elay.hiAddr (j + 1)) = BitVec.ofInt 64 hi →
      rdW sc (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
      getS sc (elay.sjAddr (j + 1)) FP_L_W = fpSj MU a (j + 1) (b - a) x_suf →
      getS sc (elay.remAddr (j + 2)) FP_L_W = rem →
      (∀ u, j + 1 < u → u < b - a → rdW sc (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) →
      getS sc elay.bestRemAddr FP_L_W = bRem →
      (∀ t < b - a, rdW sc (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) →
      ∃ (sf : State) (bRem' : Int) (bX' : Nat → Int),
        GuardedRunsLe regions sc sf
          ((∑ t ∈ Finset.Icc cur hi, intIterCost D a (b - a) j aBound (fpSj MU a (j + 1) (b - a) x_suf) rem t) + cyEnTailUp)
          ((∑ t ∈ Finset.Icc cur hi, intIterCost D a (b - a) j aBound (fpSj MU a (j + 1) (b - a) x_suf) rem t) + cyEnTailUp) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept sc sf (EnumDfsMod elay (j + 1)) ∧
        (j + 2 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 2)) ∧
        (j + 2 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bRem' ∧
        (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bX' t)) ∧
        BestInv MU D a (b - a) bRem' bX' ∧
        bRem' ≤ bRem ∧
        (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → cur ≤ y (j + 1) → y (j + 1) ≤ hi →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bRem' ≤ fpRho FP_P MU D a (b - a) y) := by
  have hlo_bnd := (harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.1
  have hhi_bnd : hi + 1 < 2 ^ 62 := by rw [hhi_eq]; exact (harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.2
  intro cnt
  induction cnt with
  | zero =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem _ _ _ _ hbr_c hbx_c
    have hgt := toNat_zero_gt hhi_c hcnt
    have h63 := int62_to_63 hlo_bnd hhi_bnd hlo_c hhi_c
    obtain ⟨su, ru, hregsu, hmemu, hlt_u, heq_u, hbru, hbxu⟩ := run_en_try_finish elay hrq harith.hq_le harith.hmax_lt hret
      h63.1.1 h63.1.2 h63.2.1 h63.2.2 hgt hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hbr_c hbx_c
    have hemp : Finset.Icc cur hi = ∅ := Finset.Icc_eq_empty (not_le_of_gt hgt)
    exact ⟨su, bRem, bX, ru.mono (by rw [hemp, Finset.sum_empty, Nat.zero_add]) (by rw [hemp, Finset.sum_empty, Nat.zero_add]),
      hregsu, hmemu, hlt_u, heq_u, hbru, hbxu, hbInv, le_rfl, fun _ _ h1 h2 _ _ => (not_lt_of_ge (le_trans h1 h2) hgt).elim⟩
  | succ m ih =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    have hstep := toNat_succ_step hhi_c hcnt
    obtain ⟨sn', bRem1, bX1, r_it, hpcn', hregsn', hmemn', hstn', hcur_n', hxr_n', hhi_n', hnz_n', hsj_n', hrem_n', hxu_n', hbr_n', hbx_n', hbInv1, hble1, hmin1⟩ :=
      run_en_int_iter elay hrq hab harith hrem_pos hrem_eq hlo_c hstep.1 hhi_eq hbInv hchild
        hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    obtain ⟨sf, bRem2, bX2, rf, hregsf, hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2, hmin2⟩ :=
      ih (cur + 1) sn' bRem1 bX1 (Int.le_add_one hlo_c) hstep.2.1 hstep.2.2 hbInv1 hpcn' hregsn' hstn' hcur_n' hxr_n' hhi_n' hnz_n' hsj_n' hrem_n' hxu_n' hbr_n' hbx_n'
    have hins : Finset.Icc cur hi = insert cur (Finset.Icc (cur + 1) hi) := by
      clear hrem_eq hhi_eq hlo_bnd hhi_bnd hlo_c hhi_c hcnt
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : cur ∉ Finset.Icc (cur + 1) hi := by simp
    have hsum_eq : ∑ t ∈ Finset.Icc cur hi, intIterCost D a (b - a) j aBound (fpSj MU a (j + 1) (b - a) x_suf) rem t =
        intIterCost D a (b - a) j aBound (fpSj MU a (j + 1) (b - a) x_suf) rem cur +
          ∑ t ∈ Finset.Icc (cur + 1) hi, intIterCost D a (b - a) j aBound (fpSj MU a (j + 1) (b - a) x_suf) rem t := by
      rw [hins, Finset.sum_insert hnotmem]
    refine ⟨sf, bRem2, bX2, (r_it.thenDo rf).mono (le_of_eq (by rw [hsum_eq, Nat.add_assoc])) (le_of_eq (by rw [hsum_eq, Nat.add_assoc])),
      hregsf, hmemn'.trans hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2.trans hble1, ?_⟩
    intro y hy_u hc1 hc2 hy_nz hy_tree
    by_cases hyj : y (j + 1) = cur
    · exact hble2.trans (hmin1 y hy_u hyj hy_nz hy_tree)
    · exact hmin2 y hy_u (Int.add_one_le_iff.mpr (lt_of_le_of_ne hc1 (Ne.symm hyj))) hc2 hy_nz hy_tree

end HermiteSVP.Gen
end Submission_GenFPEnumHelpers
