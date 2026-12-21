import Submission.GenFPEnumBlock

/-!
# Verified End-to-End RV64IM Fixed-Point Exact SVP Driver (`GenFPSVPMain`)

Certifies `0 -> fpsvp_main (1822..1980 -> ECALL)`:
1. `sv_prologue` (`0, 1822..1851`): saves ABI header (`inBase`, `outBase`, `inL`, `outL`),
   initializes all 12 `FPRegs`, sets `T_ONE := 1`, initializes `sb + 64 := 0`.
2. `sv_in_c_loop` / `sv_in_i_loop` (`1852..1881`): transposes `inBase` (`inL` limbs) into `B` (`FP_L_B` limbs).
3. `k = 1`: `sv_out_k1` (`1973..1977`) writes `B[0][0]` to `outBase[0]`.
4. `k ≥ 2`: calls `run_fplll_run`, then `run_fp_enum_block 0 k`, then `sv_rec_c_loop` / `sv_rec_t_loop`
   (`1889..1972`) reconstructing `v[c] = ∑_{t < k} bestX[t] * Bf[t][c]` into `outBase[c]`.
5. `sv_halt` (`1978..1980`): `x5 := 1`, `x10 := 0`, `ECALL`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def cyRecStep : Nat := 90 + 45 * FP_L_W

def cyRecC (k outL : Nat) : Nat :=
  50 + 6 * FP_L_W + (7 + 9 * max FP_L_W outL) + k * cyRecStep

def cyFPSVPMain (aBound : Nat → Nat) (k inL outL iters : Nat) : Nat :=
  66 + 6 * FP_L_W +
  (k * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2) +
  (3 + cyFPLLL k iters) + (3 + cyEnBlock aBound k) + 1 +
  (k * cyRecC k outL + 2) + (20 + (7 + 9 * max FP_L_B outL)) + 2

/-- Header/temp helper: `slot 0` and `slot 14` disjointness & bounds. -/
private theorem slot0_lt_slot14 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) :
    lay.slot 0 + 8 * FP_L_W ≤ lay.slot 14 := by
  simp only [FPLayout.slot]; omega

private theorem slot14_lt_bBase {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) :
    lay.slot 14 + 8 * FP_L_W ≤ lay.bBase := by
  simp only [FPLayout.slot, FPLayout.bBase]; omega

-- =====================================================================
-- 1. Input transpose loops `sv_in_c` (`1855..1877`) & `sv_in_i` (`1852..1881`)
-- =====================================================================

private theorem sv_in_c_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {i : Nat} (hi : i < k) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_in_c) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 96) = BitVec.ofNat 64 inL →
      rdW s (lay.sb + 112) = BitVec.ofNat 64 lay.inBase →
      rdW s (lay.sb + 72) = BitVec.ofNat 64 c →
      (∀ r u (hr : r < k) (hu : u < k),
        getS s (lay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ t (ht : t < c), getS s (lay.bAddr i t) FP_L_B = B0 ⟨i, hi⟩ ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (30 + (7 + 9 * max inL FP_L_B)) + 2) (rem * (30 + (7 + 9 * max inL FP_L_B)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_in_inext) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 72 ∨
          InRange a (lay.bAddr i 0) (lay.bBase + (i + 1) * lay.bStride)) ∧
        (∀ t (ht : t < k), getS sf (lay.bAddr i t) FP_L_B = B0 ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hs96r := hhdr.toRead.word (show 12 < 32 by decide)
  have hs112r := hhdr.toRead.word (show 14 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hLB_lt60 : FP_L_B < 2 ^ 60 := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega
  have hinL_lt60 : inL < 2 ^ 60 := by have := lay.hinLB; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hcr hpc hregs _ _ _ h72 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1855) (addr := lay.sb + 72) (by omega) hpc dec_1855
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1856) (target := 1878) (by omega) hpc1 dec_1856
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx6_1, h72, (hr1 .x8 (by decide)).trans hregs.hx8,
          bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg s1.setPC (pc_branch_fwd (idx := 1856) (off := 88) (target := 1878) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne6)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      fun t ht => by rw [getS_of_mem_eq (hm2.trans hm1) _ _]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hcr hpc hregs h64 h96 h112 h72 hin_mem hdone
    have hck : c < k := by omega
    have hidx_lt : c * k + i + 1 ≤ k * k := by
      have h1 : c * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hck
      omega
    have hsrc_off : (c * k + i) * inL + inL ≤ k * k * inL := by
      have := Nat.mul_le_mul_right inL hidx_lt; rw [Nat.add_mul, one_mul] at this; exact this
    have hsrc_ok : BufOk regions (lay.inBase + 8 + 8 * ((c * k + i) * inL)) inL false :=
      lay.hin_ok.sub (off := (c * k + i) * inL) (n := inL) hsrc_off
    have hdst_ok := lay.bAddr_ok hi hck
    have hsrc_lt_dst : lay.inBase + 8 + 8 * ((c * k + i) * inL) + 8 * inL ≤ lay.bAddr i c := by
      have := lay.hin_sb; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1855) (addr := lay.sb + 72) (by omega) hpc dec_1855
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have hx6_1' : s1.getReg .x6 = BitVec.ofNat 64 c := hx6_1.trans h72
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1856) (target := 1857) (by omega) hpc1 dec_1856
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_1', (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1857) (addr := lay.sb + 64) (by omega) hpc2 dec_1857
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_3' : s3.getReg .x5 = BitVec.ofNat 64 i := hx5_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1)]; exact h64)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (regions := regions) (idx := 1858) (rd := .x7)
      (by omega) hpc3 dec_1858 hx5_3'
      ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_li_nat_ex (regions := regions) (idx := 1859) (rd := .x28) (rd_nat := 8 * FP_L_B)
      (by omega) hpc4 dec_1859 (by decide) (by decide) (by decide)
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 c :=
      (hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6).trans hx6_1')))
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_mul_nat_ex (regions := regions) (idx := 1860) (rd := .x28)
      (by omega) hpc5 dec_1860 hx6_5 hx28_5 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 1861) (rd := .x10)
      (by omega) hpc6 dec_1861
      ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19))))))
      ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans hx7_4)) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_add_nat_ex (regions := regions) (idx := 1862) (rd := .x10)
      (by omega) hpc7 dec_1862 hx10_7 ((hr7 .x28 (by decide)).trans hx28_6) (by decide)
    have hregs8 : FPRegs lay s8 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x28 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.2.1).trans ((hr6 r hne.2.2.2.2).trans
          ((hr5 r hne.2.2.2.2).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.1).trans ((hr2 r).trans (hr1 r hne.2.1)))))))) hregs
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_mul_nat_ex (regions := regions) (idx := 1863) (rd := .x29)
      (by omega) hpc8 dec_1863
      ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_5))) hregs8.hx8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_add_nat_ex (regions := regions) (idx := 1864) (rd := .x29)
      (by omega) hpc9 dec_1864 hx29_9
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3')))))) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx30_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
      (idx := 1865) (addr := lay.sb + 96) (by omega) hpc10 dec_1865
      (by rw [(hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans hregs8.hx21),
              show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      hs96r.1 hs96r.2.1 hs96r.2.2 (by decide)
    have hx30_11' : s11.getReg .x30 = BitVec.ofNat 64 inL :=
      hx30_11.trans (by rw [rdW_of_mem_eq (hm10.trans (hm9.trans hm8_s))]; exact h96)
    obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_mul_nat_ex (regions := regions) (idx := 1866) (rd := .x29)
      (by omega) hpc11 dec_1866 ((hr11 .x29 (by decide)).trans hx29_10) hx30_11' (by decide)
    have hprod_lt61 : (c * k + i) * inL < 2 ^ 61 := by
      have hk32 : k * k < 2 ^ 40 := by
        have h1 := Nat.mul_le_mul (show k < 2 ^ 20 by have := lay.hkN; have := p.hN_lt; omega).le
          (show k < 2 ^ 20 by have := lay.hkN; have := p.hN_lt; omega).le
        have h2 : 2 ^ 20 * 2 ^ 20 = 2 ^ 40 := by decide
        have := lay.hkN; have := p.hN_lt
        have h3 : k * k ≤ FP_N * FP_N := Nat.mul_le_mul lay.hkN lay.hkN
        have h4 : FP_N * FP_N < 2 ^ 40 := by decide
        omega
      have h1 : (c * k + i) * inL ≤ k * k * inL := Nat.mul_le_mul_right inL (by omega)
      have hin1 : inL ≤ FP_L_B := lay.hinLB
      have h2 : FP_L_B < 2 ^ 10 := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega
      have h3 : k * k * inL < 2 ^ 40 * 2 ^ 10 := Nat.mul_lt_mul_of_lt_of_le hk32 (by omega) (by omega)
      have h4 : 2 ^ 40 * 2 ^ 10 < 2 ^ 61 := by decide
      omega
    obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_slli3_nat_ex (regions := regions) (idx := 1867) (rd := .x29)
      (by omega) hpc12 dec_1867 hx29_12 hprod_lt61 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx31_14, hr14⟩ := step_ld_ex (regions := regions) (s := s13)
      (idx := 1868) (addr := lay.sb + 112) (by omega) hpc13 dec_1868
      (by rw [(hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans
                ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans hregs8.hx21)))),
              show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
      hs112r.1 hs112r.2.1 hs112r.2.2 (by decide)
    have hm14_s : s14.mem = s.mem := hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8_s)))))
    have hx31_14' : s14.getReg .x31 = BitVec.ofNat 64 lay.inBase :=
      hx31_14.trans (by rw [rdW_of_mem_eq (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8_s)))))]; exact h112)
    obtain ⟨s15, r15, hpc15, hm15, hx31_15, hr15⟩ := step_addi_nat_ex (regions := regions) (idx := 1869) (rd := .x31) (off := 8)
      (by omega) hpc14 dec_1869 hx31_14' (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 1870) (rd := .x11)
      (by omega) hpc15 dec_1870 hx31_15 ((hr15 .x29 (by decide)).trans ((hr14 .x29 (by decide)).trans hx29_13)) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := step_addi_nat_ex (regions := regions) (idx := 1871) (rd := .x12) (off := 0)
      (by omega) hpc16 dec_1871
      ((hr16 .x30 (by decide)).trans ((hr15 .x30 (by decide)).trans ((hr14 .x30 (by decide)).trans ((hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans hx30_11')))))
      (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx13_18, hr18⟩ := step_li_nat_ex (regions := regions) (idx := 1872) (rd := .x13) (rd_nat := FP_L_B)
      (by omega) hpc17 dec_1872 (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (regions := regions) (s := s18)
      (idx := 1873) (target := lbl_bi_sext) (by omega) hpc18 dec_1873
      (pc_jal_bwd (off := 2092752) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext])) (by decide)
    have hm19_s : s19.mem = s.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14_s))))
    have hregs19 : FPRegs lay s19 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r hne.2.2.2.2.2.2).trans ((hr18 r hne.2.2.1).trans ((hr17 r hne.2.1).trans ((hr16 r hne.1).trans
          ((hr15 r hne.2.2.2.2.2.1).trans ((hr14 r hne.2.2.2.2.2.1).trans ((hr13 r hne.2.2.2.1).trans ((hr12 r hne.2.2.2.1).trans
            ((hr11 r hne.2.2.2.2.1).trans ((hr10 r hne.2.2.2.1).trans (hr9 r hne.2.2.2.1))))))))))) hregs8
    obtain ⟨s20, r20, hpc20, hreg20, hmem20, _, hsext20, _⟩ := run_bi_sext (regions := regions) (s := s19)
      (dst := lay.bAddr i c) (src := lay.inBase + 8 + 8 * ((c * k + i) * inL)) (Ls := inL) (Ld := FP_L_B) (ret := 1874)
      hdst_ok hsrc_ok (Or.inr (Or.inr hsrc_lt_dst)) lay.hinL1 p.hLB_pos hinL_lt60 hLB_lt60 (by omega) hpc19 hx1_19
      (((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans
        ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans
          ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))))))))) ).trans (by congr 1))
      (((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans hx11_16))).trans (by congr 1))
      ((hr19 .x12 (by decide)).trans ((hr18 .x12 (by decide)).trans (by simpa using hx12_17)))
      ((hr19 .x13 (by decide)).trans hx13_18)
    have hregs20 : FPRegs lay s20 := FPRegs.of_leaf hreg20 hregs19
    have hval20 : getS s20 (lay.bAddr i c) FP_L_B = B0 ⟨i, hi⟩ ⟨c, hck⟩ := by
      rw [hsext20 lay.hinLB, getS_of_mem_eq hm19_s, show c * k = k * c by ring]
      exact hin_mem i c hi hck
    -- 1874..1877: c := c + 1; J sv_in_c (1855)
    obtain ⟨s21, r21, hpc21, hm21, hx6_21, hr21⟩ := step_ld_ex (regions := regions) (s := s20)
      (idx := 1874) (addr := lay.sb + 72) (by omega) hpc20 dec_1874
      (by rw [hregs20.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_20 : rdW s20 (lay.sb + 72) = BitVec.ofNat 64 c := by
      rw [hmem20 _ (by omega) (Or.inl (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)),
          rdW_of_mem_eq hm19_s, h72]
    obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_addi_nat_ex (regions := regions) (idx := 1875) (rd := .x6) (off := 1)
      (by omega) hpc21 dec_1875 (hx6_21.trans h72_20) (by decide) (by decide) (by decide)
    obtain ⟨s23, r23, hpc23, hwr23, hfr23, hr23⟩ := step_sd_ex (regions := regions) (s := s22)
      (idx := 1876) (addr := lay.sb + 72) (by omega) hpc22 dec_1876
      (by rw [(hr22 .x21 (by decide)).trans ((hr21 .x21 (by decide)).trans hregs20.hx21),
              show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    obtain ⟨s24, r24, hpc24, hm24, hr24⟩ := step_j_ex (regions := regions) (s := s23)
      (idx := 1877) (target := 1855) (by omega) hpc23 dec_1877
      (pc_jal_bwd (idx := 1877) (off := 2097064) (target := 1855) (by decide) (by decide) (by omega) (by omega))
    have hregs24 : FPRegs lay s24 :=
      FPRegs.of_sregs (fun r hr => by
        have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr24 r).trans ((hr23 r).trans ((hr22 r hne6).trans (hr21 r hne6)))) hregs20
    have hmem_step : MemExcept s s24 (fun a => a = lay.sb + 72 ∨
        InRange a (lay.bAddr i c) (lay.bAddr i c + 8 * FP_L_B)) :=
      ((MemExcept.of_mem_eq hm19_s _).trans ((MemExcept.of_memOnlyIn_range hmem20).mono fun _ h => Or.inr h)).trans
        (((MemExcept.of_mem_eq (hm22.trans hm21) _).trans
          (fun a ha hnot => hfr23 a ha (fun heq => hnot (Or.inl heq)))).trans (MemExcept.of_mem_eq hm24 _))
    have hmem_step_row : MemExcept s s24 (fun a => a = lay.sb + 72 ∨
        InRange a (lay.bAddr i 0) (lay.bBase + (i + 1) * lay.bStride)) :=
      hmem_step.mono fun a ha => by
        rcases ha with h|h
        · exact Or.inl h
        · right; unfold InRange at h ⊢
          have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hck
          have h2 : lay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
          rw [Nat.add_mul, one_mul] at h1
          simp only [FPLayout.bAddr, zero_mul, add_zero] at h ⊢
          rw [Nat.add_mul, one_mul]; omega
    have hval24 : getS s24 (lay.bAddr i c) FP_L_B = B0 ⟨i, hi⟩ ⟨c, hck⟩ := by
      rw [getS_congr (s := s20) (s' := s24) (fun w hw => by
        rw [rdW_of_mem_eq hm24, hfr23 _ (by have := hdst_ok.lt_pow64; omega)
          (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), rdW_of_mem_eq (hm22.trans hm21)]), hval20]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) s24 (by omega) hpc24 hregs24
      (by rw [hmem_step (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), h64])
      (by rw [hmem_step (lay.sb + 96) (by omega) (by simp only [InRange, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), h96])
      (by rw [hmem_step (lay.sb + 112) (by omega) (by simp only [InRange, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), h112])
      (by rw [rdW_of_mem_eq hm24, hwr23, hx6_22])
      (fun r u hr hu => by
        have hlt_sb : lay.inBase + 8 + 8 * ((k * u + r) * inL) + 8 * inL ≤ lay.sb := by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2; have := lay.hin_sb; omega
        have hok_ru := lay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2; exact h2)
        rw [hmem_step.getS_eq hok_ru.lt_pow64 (fun w hw h => by
          rcases h with h|h
          · omega
          · unfold InRange at h; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega)]
        exact hin_mem r u hr hu)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hval24
        · rw [hmem_step.getS_eq (lay.bAddr_ok hi (by omega)).lt_pow64 (fun w hw h => by
            rcases h with h|h
            · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
            · unfold InRange at h; simp only [FPLayout.bAddr] at h
              have h1 : (t + 1) * (8 * FP_L_B) ≤ c * (8 * FP_L_B) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hr1_8 : GuardedRunsLe regions s s8 12 12 :=
      (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        ((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8))).mono (by decide) (by decide)
    have hr9_19 : GuardedRunsLe regions s8 s19 14 14 :=
      ((((((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
        (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
        ((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19))).mono (by decide) (by decide)
    have hr21_24 : GuardedRunsLe regions s20 s24 4 4 :=
      (((GuardedRunsLe.of_exact r21).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
        (GuardedRunsLe.of_exact r24) |>.mono (by decide) (by decide)
    refine ⟨sf, (((hr1_8.thenDo hr9_19).thenDo (r20.thenDo hr21_24)).thenDo rf).mono
      (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega),
      hpcf, hregsf, hmem_step_row.trans hmemf, hdonef⟩

private theorem sv_in_i_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int) :
    ∀ (rem i : Nat) (s : State),
      (hir : i + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_in_i) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 96) = BitVec.ofNat 64 inL →
      rdW s (lay.sb + 112) = BitVec.ofNat 64 lay.inBase →
      (∀ r u (hr : r < k) (hu : u < k),
        getS s (lay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ r c (hr : r < i) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B0 ⟨r, by omega⟩ ⟨c, hc⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2)
          (rem * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_in_done) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 64 ∨ a = lay.sb + 72 ∨
          InRange a (lay.bBase + i * lay.bStride) lay.btmpBase) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro i s hir hpc hregs h64 _ _ _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1852) (addr := lay.sb + 64) (by omega) hpc dec_1852
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1853) (target := 1882) (by omega) hpc1 dec_1853
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8,
          bv64_bge_true_of_ge (i := i) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg s1.setPC (pc_branch_fwd (idx := 1853) (off := 116) (target := 1882) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      fun r c hr hc => by rw [getS_of_mem_eq (hm2.trans hm1) _ _]; exact hdone r c (by omega) hc⟩
  | succ rem ih =>
    intro i s hir hpc hregs h64 h96 h112 hin_mem hdone
    have hi : i < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1852) (addr := lay.sb + 64) (by omega) hpc dec_1852
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1853) (target := 1854) (by omega) hpc1 dec_1853
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hi hk_lt63, hpc1, pc_add4]; rfl)
    obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2)
      (idx := 1854) (addr := lay.sb + 72) (by omega) hpc2 dec_1854
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21),
              show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    have hregs3 : FPRegs lay s3 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr3 r).trans ((hr2 r).trans (hr1 r hne5))) hregs
    have hmem3_s : MemExcept s s3 (fun a => a = lay.sb + 72) :=
      (MemExcept.of_mem_eq (hm2.trans hm1) _).trans (fun a ha hnot => hfr3 a ha hnot)
    obtain ⟨s4, r4, hpc4, hregs4, hmem4, hrow_i⟩ := sv_in_c_loop lay p B0 hi k 0 s3 (by omega) hpc3 hregs3
      (by rw [hmem3_s (lay.sb + 64) (by omega) (by omega), h64])
      (by rw [hmem3_s (lay.sb + 96) (by omega) (by omega), h96])
      (by rw [hmem3_s (lay.sb + 112) (by omega) (by omega), h112])
      (by rw [hwr3, getReg_x0])
      (fun r u hr hu => by
        have hlt_sb : lay.inBase + 8 + 8 * ((k * u + r) * inL) + 8 * inL ≤ lay.sb := by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2; have := lay.hin_sb; omega
        have hok_ru := lay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2; exact h2)
        rw [hmem3_s.getS_eq hok_ru.lt_pow64 (fun w hw => by omega)]
        exact hin_mem r u hr hu)
      (fun t ht => by omega)
    -- 1878..1881: i := i + 1; J sv_in_i (1852)
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 1878) (addr := lay.sb + 64) (by omega) hpc4 dec_1878
      (by rw [hregs4.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_4 : rdW s4 (lay.sb + 64) = BitVec.ofNat 64 i := by
      rw [hmem4 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
          hmem3_s (lay.sb + 64) (by omega) (by omega), h64]
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_addi_nat_ex (regions := regions) (idx := 1879) (rd := .x5) (off := 1)
      (by omega) hpc5 dec_1879 (hx5_5.trans h64_4) (by decide) (by decide) (by decide)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
      (idx := 1880) (addr := lay.sb + 64) (by omega) hpc6 dec_1880
      (by rw [(hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans hregs4.hx21),
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_j_ex (regions := regions) (s := s7)
      (idx := 1881) (target := 1852) (by omega) hpc7 dec_1881
      (pc_jal_bwd (idx := 1881) (off := 2097036) (target := 1852) (by decide) (by decide) (by omega) (by omega))
    have hregs8 : FPRegs lay s8 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr8 r).trans ((hr7 r).trans ((hr6 r hne5).trans (hr5 r hne5)))) hregs4
    have hmem_step : MemExcept s s8 (fun a => a = lay.sb + 64 ∨ a = lay.sb + 72 ∨
        InRange a (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) :=
      ((hmem3_s.mono fun _ h => Or.inr (Or.inl h)).trans (hmem4.mono fun a h => by
        rcases h with h|h; exact Or.inr (Or.inl h); right; right; simpa only [FPLayout.bAddr, zero_mul, add_zero] using h)).trans
      (((MemExcept.of_mem_eq (hm6.trans hm5) _).trans
        (fun a ha hnot => hfr7 a ha (fun heq => hnot (Or.inl heq)))).trans (MemExcept.of_mem_eq hm8 _))
    have hmem_step_wide : MemExcept s s8 (fun a => a = lay.sb + 64 ∨ a = lay.sb + 72 ∨
        InRange a (lay.bBase + i * lay.bStride) lay.btmpBase) :=
      hmem_step.mono fun a ha => by
        rcases ha with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · right; right; simp only [InRange, FPLayout.btmpBase] at h ⊢
          have : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi
          omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (i + 1) s8 (by omega) hpc8 hregs8
      (by rw [rdW_of_mem_eq hm8, hwr7, hx5_6])
      (by rw [hmem_step (lay.sb + 96) (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega), h96])
      (by rw [hmem_step (lay.sb + 112) (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega), h112])
      (fun r u hr hu => by
        have hlt_sb : lay.inBase + 8 + 8 * ((k * u + r) * inL) + 8 * inL ≤ lay.sb := by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2; have := lay.hin_sb; omega
        have hok_ru := lay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2; exact h2)
        rw [hmem_step.getS_eq hok_ru.lt_pow64 (fun w hw h => by
          rcases h with h|h|h
          · omega
          · omega
          · unfold InRange at h; simp only [FPLayout.bBase, FPLayout.tb] at h; omega)]
        exact hin_mem r u hr hu)
      (fun r c hr hc => by
        by_cases hri : r = i
        · subst hri
          rw [getS_congr (s := s4) (s' := s8) (fun w hw => by
            rw [rdW_of_mem_eq hm8, hfr7 _ (by have := (lay.bAddr_ok hi hc).lt_pow64; omega)
              (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), rdW_of_mem_eq (hm6.trans hm5)])]
          exact hrow_i c hc
        · rw [hmem_step.getS_eq (lay.bAddr_ok (by omega) hc).lt_pow64 (fun w hw h => by
            rcases h with h|h|h
            · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
            · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
            · unfold InRange at h; simp only [FPLayout.bAddr] at h
              have h1 : (r + 1) * lay.bStride ≤ i * lay.bStride := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : c * (8 * FP_L_B) + 8 * w < lay.bStride := by
                have h3 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
                have h4 : lay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
                rw [Nat.add_mul, one_mul] at h3; omega
              omega)]
          exact hdone r c (by omega) hc)
    have hr1_3 : GuardedRunsLe regions s s3 3 3 :=
      (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by decide) (by decide)
    have hr5_8 : GuardedRunsLe regions s4 s8 4 4 :=
      ((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).mono (by decide) (by decide)
    refine ⟨sf, (((hr1_3.thenDo r4).thenDo hr5_8).thenDo rf).mono
      (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · right; right; unfold InRange at h ⊢
          have : i * lay.bStride ≤ (i + 1) * lay.bStride := Nat.mul_le_mul_right _ (by omega)
          omega),
      hdonef⟩

-- =====================================================================
-- 2. Vector reconstruction loops `sv_rec_t` (`1895..1958`) & `sv_rec_c` (`1889..1972`)
-- =====================================================================

private theorem sv_rec_t_pos {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (p : FPParams)
    {bx bval acc : Int} {s : State}
    (hbx_pos : 0 < bx) (hbx_hi : bx < 2 ^ 62)
    (hprod : |bx * bval| < 2 ^ (64 * FP_L_W - 1))
    (hacc1 : |acc + bx * bval| < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1921))
    (hregs : FPRegs elay.toFPLayout s)
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 bx)
    (htse : getS s (elay.slot 14) FP_L_W = bval)
    (hta : getS s (elay.slot 0) FP_L_W = acc) :
    ∃ sf : State, GuardedRunsLe regions s sf (35 + 30 * FP_L_W) (35 + 30 * FP_L_W) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_rec_tnext) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun a => InRange a (elay.slot 0) (elay.slot 0 + 8 * FP_L_W) ∨
        InRange a (elay.slot 14) (elay.slot 14 + 8 * FP_L_W)) ∧
      getS sf (elay.slot 0) FP_L_W = acc + bx * bval := by
  have hLW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hLW_lt : FP_L_W < 2 ^ 60 := by have := p.hW_lt; omega
  have ht0_ok : BufOk regions (elay.slot 0) FP_L_W true := by simpa using elay.slot_ok (idx := 0) (w := 1) (by decide)
  have ht14_ok : BufOk regions (elay.slot 14) FP_L_W true := by simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hdisj := slot0_lt_slot14 elay.toFPLayout
  have hnot_neg : ¬ bx < 0 := by omega
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
    (idx := 1921) (target := 1922) (by omega) hpc dec_1921
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx30, getReg_x0, bv64_ofInt_slt_zero_iff (by omega) (by omega),
          decide_eq_false hnot_neg]; simp only [Bool.false_eq_true, ite_false, hpc]
        exact congrArg s.setPC (pc_add4 1921))
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1922) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc1 ((hr1 .x18).trans hregs.hx18) ((hr1 .x22).trans hregs.hx22) dec_1922 dec_1923 dec_1924
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1925) (slot := 14)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc2 ((hr2 .x18 (by decide)).trans ((hr1 .x18).trans hregs.hx18))
    ((hr2 .x22 (by decide)).trans ((hr1 .x22).trans hregs.hx22)) dec_1925 dec_1926 dec_1927
  obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3)
    (idx := 1928) (rd := .x12) (val := BitVec.ofNat 64 bx.toNat) (by omega) hpc3 dec_1928
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30).trans hx30)),
            sext12_zero, BitVec.add_zero, bv64_ofInt_eq_ofNat (by omega) (by omega)]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_addi_nat_ex (regions := regions) (idx := 1929) (rd := .x13) (off := 0)
    (by omega) hpc4 dec_1929
    ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9).trans hregs.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (s := s5)
    (idx := 1930) (target := lbl_bi_mul_small) (by omega) hpc5 dec_1930
    (pc_jal_bwd (off := 2092460) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  obtain ⟨s7, r7, hpc7, hreg7, hmem7, hmul7⟩ := run_bi_mul_small ht14_ok ht14_ok.toRead (Or.inl rfl)
    hLW_lt (by omega) hpc6 hx1_6
    ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2))))
    ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans hx11_3)))
    ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_4))
    (by rw [(hr6 .x13 (by decide)).trans hx13_5, Nat.add_zero])
  have hm_nat : (BitVec.ofNat 64 bx.toNat).toNat = bx.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmul_abs : |bval * (bx.toNat : Int)| < 2 ^ (64 * FP_L_W - 1) := by
    rw [show (bx.toNat : Int) = bx by omega, mul_comm]; exact hprod
  have htse7 : getS s7 (elay.slot 14) FP_L_W = bx * bval := by
    have h1 := getS_mul_small_eq hLW_pos hmul7
      (by rw [getS_of_mem_eq hm6_s, htse, hm_nat]; exact (abs_lt.mp hmul_abs).1.le)
      (by rw [getS_of_mem_eq hm6_s, htse, hm_nat]; exact (abs_lt.mp hmul_abs).2)
    rw [h1, getS_of_mem_eq hm6_s, htse, hm_nat, show (bx.toNat : Int) = bx by omega]; ring
  have hta7 : getS s7 (elay.slot 0) FP_L_W = acc := by
    rw [hmem7.getS_eq ht0_ok.lt_pow64 (Or.inl hdisj), getS_of_mem_eq hm6_s, hta]
  have hregs7 : FPRegs elay.toFPLayout s7 :=
    FPRegs.of_leaf hreg7 (FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 r hne.2.2.2.2).trans ((hr5 r hne.2.2.2.1).trans ((hr4 r hne.2.2.1).trans
        ((hr3 r hne.2.1).trans ((hr2 r hne.1).trans (hr1 r)))))) hregs)
  -- 1931..1938: bi_add(slot 0, slot 0, slot 14, FP_L_W); J sv_rec_tnext (1955)
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_addi_nat_ex (regions := regions) (idx := 1931) (rd := .x10) (off := 0)
    (by omega) hpc7 dec_1931 hregs7.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_addi_nat_ex (regions := regions) (idx := 1932) (rd := .x11) (off := 0)
    (by omega) hpc8 dec_1932 ((hr8 .x22 (by decide)).trans hregs7.hx22) (by decide) (by decide) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1933) (slot := 14)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc9 ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans hregs7.hx18))
    ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans hregs7.hx22)) dec_1933 dec_1934 dec_1935
  obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_addi_nat_ex (regions := regions) (idx := 1936) (rd := .x13) (off := 0)
    (by omega) hpc10 dec_1936
    ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9)))
    (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (s := s11)
    (idx := 1937) (target := lbl_bi_add) (by omega) hpc11 dec_1937
    (pc_jal_bwd (off := 2089936) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hm12_7 : s12.mem = s7.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8)))
  obtain ⟨s13, r13, hpc13, hreg13, hmem13, hadd13⟩ := run_bi_add ht0_ok ht0_ok.toRead ht14_ok.toRead
    (Or.inl rfl) (Or.inr (Or.inl hdisj)) hLW_lt (by omega) hpc12 hx1_12
    (((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))).trans (by simp [FPLayout.slot]))
    (((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans hx11_9))).trans (by simp [FPLayout.slot]))
    ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans hx12_10))
    (by rw [(hr12 .x13 (by decide)).trans hx13_11, Nat.add_zero])
  have hta13 : getS s13 (elay.slot 0) FP_L_W = acc + bx * bval := by
    have hsum_eq : getS s12 (elay.slot 0) FP_L_W + getS s12 (elay.slot 14) FP_L_W = acc + bx * bval := by
      rw [getS_of_mem_eq hm12_7 (elay.slot 0) FP_L_W, getS_of_mem_eq hm12_7 (elay.slot 14) FP_L_W, hta7, htse7]
    have h1 := getS_add_of_bi_add hLW_pos hadd13
      (by rw [hsum_eq]; exact (abs_lt.mp hacc1).1.le) (by rw [hsum_eq]; exact (abs_lt.mp hacc1).2)
    rw [h1, hsum_eq]
  obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_j_ex (regions := regions) (s := s13)
    (idx := 1938) (target := 1955) (by omega) hpc13 dec_1938
    (pc_jal_fwd (idx := 1938) (off := 68) (target := 1955) (by decide) (by decide))
  have hregs14 : FPRegs elay.toFPLayout s14 :=
    FPRegs.of_sregs (fun r _ => hr14 r) (FPRegs.of_leaf hreg13 (FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr12 r hne.2.2.2.2).trans ((hr11 r hne.2.2.2.1).trans ((hr10 r hne.2.2.1).trans
        ((hr9 r hne.2.1).trans (hr8 r hne.1))))) hregs7))
  have hr_a : GuardedRunsLe regions s s6 16 16 :=
    ((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).mono (by decide) (by simp only [instructionCycles]; decide)
  have hr_b : GuardedRunsLe regions s7 s12 10 10 :=
    (((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10).thenDo
      (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).mono (by decide) (by decide)
  refine ⟨s14, (((hr_a.thenDo r7).thenDo hr_b).thenDo (r13.thenDo (GuardedRunsLe.of_exact r14))).mono (by omega) (by omega),
    hpc14, hregs14,
    ((MemExcept.of_mem_eq hm6_s _).trans ((MemExcept.of_memOnlyIn_range hmem7).mono fun _ h => Or.inr h)).trans
      (((MemExcept.of_mem_eq hm12_7 _).trans ((MemExcept.of_memOnlyIn_range hmem13).mono fun _ h => Or.inl h)).trans
        (MemExcept.of_mem_eq hm14 _)),
    by rw [getS_of_mem_eq hm14, hta13]⟩

private theorem sv_rec_t_neg {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (p : FPParams)
    {bx bval acc : Int} {s : State}
    (hbx_lo : -(2 ^ 62 : Int) ≤ bx) (hbx_neg : bx < 0)
    (hprod : |bx * bval| < 2 ^ (64 * FP_L_W - 1))
    (hacc1 : |acc + bx * bval| < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1921))
    (hregs : FPRegs elay.toFPLayout s)
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 bx)
    (htse : getS s (elay.slot 14) FP_L_W = bval)
    (hta : getS s (elay.slot 0) FP_L_W = acc) :
    ∃ sf : State, GuardedRunsLe regions s sf (35 + 30 * FP_L_W) (35 + 30 * FP_L_W) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_rec_tnext) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun a => InRange a (elay.slot 0) (elay.slot 0 + 8 * FP_L_W) ∨
        InRange a (elay.slot 14) (elay.slot 14 + 8 * FP_L_W)) ∧
      getS sf (elay.slot 0) FP_L_W = acc + bx * bval := by
  have hLW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hLW_lt : FP_L_W < 2 ^ 60 := by have := p.hW_lt; omega
  have ht0_ok : BufOk regions (elay.slot 0) FP_L_W true := by simpa using elay.slot_ok (idx := 0) (w := 1) (by decide)
  have ht14_ok : BufOk regions (elay.slot 14) FP_L_W true := by simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hdisj := slot0_lt_slot14 elay.toFPLayout
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
    (idx := 1921) (target := lbl_sv_rec_neg) (by omega) hpc dec_1921
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx30, getReg_x0, bv64_ofInt_slt_zero_iff (by omega) (by omega),
          decide_eq_true hbx_neg]; simp only [ite_true, hpc]
        exact congrArg s.setPC (pc_branch_fwd (idx := 1921) (off := 72) (target := 1939) (by decide) (by omega)))
  obtain ⟨s2, r2, hpc2, hm2, hx12_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1)
    (idx := 1939) (rd := .x12) (val := BitVec.ofNat 64 (-bx).toNat) (by omega) hpc1 dec_1939
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, (hr1 .x30).trans hx30, bv64_neg_ofInt (by omega) hbx_neg]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1940) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc2 ((hr2 .x18 (by decide)).trans ((hr1 .x18).trans hregs.hx18))
    ((hr2 .x22 (by decide)).trans ((hr1 .x22).trans hregs.hx22)) dec_1940 dec_1941 dec_1942
  obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1943) (slot := 14)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc3 ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18).trans hregs.hx18)))
    ((hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22).trans hregs.hx22))) dec_1943 dec_1944 dec_1945
  obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_addi_nat_ex (regions := regions) (idx := 1946) (rd := .x13) (off := 0)
    (by omega) hpc4 dec_1946
    ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9).trans hregs.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (s := s5)
    (idx := 1947) (target := lbl_bi_mul_small) (by omega) hpc5 dec_1947
    (pc_jal_bwd (off := 2092392) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  obtain ⟨s7, r7, hpc7, hreg7, hmem7, hmul7⟩ := run_bi_mul_small ht14_ok ht14_ok.toRead (Or.inl rfl)
    hLW_lt (by omega) hpc6 hx1_6
    ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans hx10_3)))
    ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hx11_4))
    ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans hx12_2))))
    (by rw [(hr6 .x13 (by decide)).trans hx13_5, Nat.add_zero])
  have hm_nat : (BitVec.ofNat 64 (-bx).toNat).toNat = (-bx).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmul_abs : |bval * ((-bx).toNat : Int)| < 2 ^ (64 * FP_L_W - 1) := by
    rw [show ((-bx).toNat : Int) = -bx by omega, show bval * (-bx) = -(bx * bval) by ring, abs_neg]; exact hprod
  have htse7 : getS s7 (elay.slot 14) FP_L_W = -(bx * bval) := by
    have h1 := getS_mul_small_eq hLW_pos hmul7
      (by rw [getS_of_mem_eq hm6_s, htse, hm_nat]; exact (abs_lt.mp hmul_abs).1.le)
      (by rw [getS_of_mem_eq hm6_s, htse, hm_nat]; exact (abs_lt.mp hmul_abs).2)
    rw [h1, getS_of_mem_eq hm6_s, htse, hm_nat, show ((-bx).toNat : Int) = -bx by omega]; ring
  have hta7 : getS s7 (elay.slot 0) FP_L_W = acc := by
    rw [hmem7.getS_eq ht0_ok.lt_pow64 (Or.inl hdisj), getS_of_mem_eq hm6_s, hta]
  have hregs7 : FPRegs elay.toFPLayout s7 :=
    FPRegs.of_leaf hreg7 (FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 r hne.2.2.2.2).trans ((hr5 r hne.2.2.2.1).trans ((hr4 r hne.2.1).trans
        ((hr3 r hne.1).trans ((hr2 r hne.2.2.1).trans (hr1 r)))))) hregs)
  -- 1948..1954: bi_sub(slot 0, slot 0, slot 14, FP_L_W) -> 1955 (lbl_sv_rec_tnext)
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_addi_nat_ex (regions := regions) (idx := 1948) (rd := .x10) (off := 0)
    (by omega) hpc7 dec_1948 hregs7.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_addi_nat_ex (regions := regions) (idx := 1949) (rd := .x11) (off := 0)
    (by omega) hpc8 dec_1949 ((hr8 .x22 (by decide)).trans hregs7.hx22) (by decide) (by decide) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1950) (slot := 14)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc9 ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans hregs7.hx18))
    ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans hregs7.hx22)) dec_1950 dec_1951 dec_1952
  obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_addi_nat_ex (regions := regions) (idx := 1953) (rd := .x13) (off := 0)
    (by omega) hpc10 dec_1953
    ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9)))
    (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (s := s11)
    (idx := 1954) (target := lbl_bi_sub) (by omega) hpc11 dec_1954
    (pc_jal_bwd (off := 2089940) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hm12_7 : s12.mem = s7.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8)))
  obtain ⟨s13, r13, hpc13, hreg13, hmem13, hsub13⟩ := run_bi_sub ht0_ok ht0_ok.toRead ht14_ok.toRead
    (Or.inl rfl) (Or.inr (Or.inl hdisj)) hLW_lt (by omega) hpc12 hx1_12
    (((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))).trans (by simp [FPLayout.slot]))
    (((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans hx11_9))).trans (by simp [FPLayout.slot]))
    ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans hx12_10))
    (by rw [(hr12 .x13 (by decide)).trans hx13_11, Nat.add_zero])
  have hta13 : getS s13 (elay.slot 0) FP_L_W = acc + bx * bval := by
    have hdiff_eq : getS s12 (elay.slot 0) FP_L_W - getS s12 (elay.slot 14) FP_L_W = acc + bx * bval := by
      rw [getS_of_mem_eq hm12_7 (elay.slot 0) FP_L_W, getS_of_mem_eq hm12_7 (elay.slot 14) FP_L_W, hta7, htse7]; ring
    have h1 := getS_sub_of_mod hLW_pos hsub13
      (by rw [hdiff_eq]; exact (abs_lt.mp hacc1).1.le) (by rw [hdiff_eq]; exact (abs_lt.mp hacc1).2)
    rw [h1, hdiff_eq]
  have hregs13 : FPRegs elay.toFPLayout s13 :=
    FPRegs.of_leaf hreg13 (FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr12 r hne.2.2.2.2).trans ((hr11 r hne.2.2.2.1).trans ((hr10 r hne.2.2.1).trans
        ((hr9 r hne.2.1).trans (hr8 r hne.1))))) hregs7)
  have hr_a : GuardedRunsLe regions s s6 16 16 :=
    ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo r4).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).mono (by decide) (by simp only [instructionCycles]; decide)
  have hr_b : GuardedRunsLe regions s7 s12 10 10 :=
    (((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10).thenDo
      (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).mono (by decide) (by decide)
  refine ⟨s13, (((hr_a.thenDo r7).thenDo hr_b).thenDo r13).mono (by omega) (by omega),
    hpc13, hregs13,
    ((MemExcept.of_mem_eq hm6_s _).trans ((MemExcept.of_memOnlyIn_range hmem7).mono fun _ h => Or.inr h)).trans
      ((MemExcept.of_mem_eq hm12_7 _).trans ((MemExcept.of_memOnlyIn_range hmem13).mono fun _ h => Or.inl h)),
    hta13⟩

private theorem sv_rec_t_loop {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (p : FPParams) (Bf : Fin k → Fin k → Int) (bestX : Nat → Int)
    {c : Nat} (hc : c < k) (hk_q : k ≤ FP_MAX_Q)
    (hbx_bnd : ∀ t < k, -(2 ^ 62 : Int) ≤ bestX t ∧ bestX t < 2 ^ 62)
    (hprod_bnd : ∀ t (ht : t < k), |bestX t * Bf ⟨t, ht⟩ ⟨c, hc⟩| < 2 ^ (64 * FP_L_W - 1))
    (hacc_bnd : ∀ m ≤ k, |∑ u ∈ Finset.range m, if hu : u < k then bestX u * Bf ⟨u, hu⟩ ⟨c, hc⟩ else 0| < 2 ^ (64 * FP_L_W - 1)) :
    ∀ (rem t : Nat) (s : State),
      (htr : t + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_rec_t) →
      FPRegs elay.toFPLayout s →
      rdW s (elay.sb + 64) = BitVec.ofNat 64 c →
      rdW s (elay.sb + 72) = BitVec.ofNat 64 t →
      rdW s (elay.sb + 240) = BitVec.ofNat 64 elay.eb →
      rdW s (elay.eb + 72) = BitVec.ofNat 64 elay.bestXBase →
      (∀ u < k, rdW s (elay.bestXAddr u) = BitVec.ofInt 64 (bestX u)) →
      (∀ u (hu : u < k), getS s (elay.bAddr u c) FP_L_B = Bf ⟨u, hu⟩ ⟨c, hc⟩) →
      getS s (elay.slot 0) FP_L_W = ∑ u ∈ Finset.range t, (if hu : u < k then bestX u * Bf ⟨u, hu⟩ ⟨c, hc⟩ else (0 : Int)) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * cyRecStep + 2) (rem * cyRecStep + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_rec_store) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s sf (fun a => a = elay.sb + 72 ∨
          InRange a (elay.slot 0) (elay.slot 0 + 8 * FP_L_W) ∨
          InRange a (elay.slot 14) (elay.slot 14 + 8 * FP_L_W)) ∧
        getS sf (elay.slot 0) FP_L_W = ∑ u : Fin k, bestX u.val * Bf u ⟨c, hc⟩ := by
  have hsb_lt := elay.sb_lt_pow64
  have hhdr := elay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hs240r := hhdr.toRead.word (show 30 < 32 by decide)
  have he72r := elay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  have ht0_ok : BufOk regions (elay.slot 0) FP_L_W true := by simpa using elay.slot_ok (idx := 0) (w := 1) (by decide)
  have ht14_ok : BufOk regions (elay.slot 14) FP_L_W true := by simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hdisj014 := slot0_lt_slot14 elay.toFPLayout
  have h14_b := slot14_lt_bBase elay.toFPLayout
  have hge_eb : elay.slot 14 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase] at *; omega
  have hk_lt63 : k < 2 ^ 63 := by have := elay.hkN; have := p.hN_lt; omega
  have hLW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hLB_le_W : FP_L_B ≤ FP_L_W := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; omega
  have hLB_lt60 : FP_L_B < 2 ^ 60 := by have := p.hW_lt; omega
  have hLW_lt60 : FP_L_W < 2 ^ 60 := by have := p.hW_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro t s htr hpc hregs _ h72 _ _ _ _ hacc
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1895) (addr := elay.sb + 72) (by omega) hpc dec_1895
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1896) (target := 1959) (by omega) hpc1 dec_1896
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hx6_1, h72, (hr1 .x8 (by decide)).trans hregs.hx8,
            bv64_bge_true_of_ge (i := t) (L := k) (by omega) (by omega), hpc1]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 1896) (off := 252) (target := 1959) (by decide) (by omega)))
    have hsum_fin : (∑ u ∈ Finset.range t, (if hu : u < k then bestX u * Bf ⟨u, hu⟩ ⟨c, hc⟩ else (0 : Int))) =
        ∑ u : Fin k, bestX u.val * Bf u ⟨c, hc⟩ := by
      have htk : t = k := by omega
      subst t
      rw [← Fin.sum_univ_eq_sum_range (fun u => if hu : u < k then bestX u * Bf ⟨u, hu⟩ ⟨c, hc⟩ else (0 : Int))]
      refine Finset.sum_congr rfl fun u _ => by simp [u.isLt]
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne6)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      by rw [getS_of_mem_eq (hm2.trans hm1), hacc, hsum_fin]⟩
  | succ rem ih =>
    intro t s htr hpc hregs h64 h72 heb hpbx hbx_mem hB_mem hacc
    have htk : t < k := by omega
    have hbx_ok := elay.bestXArr_ok.toRead.word (show t < FP_MAX_Q by omega)
    have hbtc_ok := (elay.bAddr_ok htk hc).toRead
    set acc : Int := ∑ u ∈ Finset.range t, (if hu : u < k then bestX u * Bf ⟨u, hu⟩ ⟨c, hc⟩ else (0 : Int))
    have hacc_next : (∑ u ∈ Finset.range (t + 1), (if hu : u < k then bestX u * Bf ⟨u, hu⟩ ⟨c, hc⟩ else (0 : Int))) =
        acc + bestX t * Bf ⟨t, htk⟩ ⟨c, hc⟩ := by
      simp only [Finset.sum_range_succ, htk, dite_true, acc]
    -- 1895..1901: check t < k and load x30 = bestX[t]
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1895) (addr := elay.sb + 72) (by omega) hpc dec_1895
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have hx6_1' : s1.getReg .x6 = BitVec.ofNat 64 t := hx6_1.trans h72
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1896) (target := 1897) (by omega) hpc1 dec_1896
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_1', (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt htk hk_lt63, hpc1, pc_add4]; rfl)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1897) (addr := elay.sb + 240) (by omega) hpc2 dec_1897
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21),
              show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240r.1 hs240r.2.1 hs240r.2.2 (by decide)
    have hx7_3' : s3.getReg .x7 = BitVec.ofNat 64 elay.eb := hx7_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1)]; exact heb)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 1898) (addr := elay.eb + 72) (by omega) hpc3 dec_1898
      (by rw [hx7_3', show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      he72r.1 he72r.2.1 he72r.2.2 (by decide)
    have hx7_4' : s4.getReg .x7 = BitVec.ofNat 64 elay.bestXBase :=
      hx7_4.trans (by rw [rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]; exact hpbx)
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_slli3_nat_ex (regions := regions) (idx := 1899) (rd := .x28)
      (by omega) hpc4 dec_1899
      ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6).trans hx6_1')))
      (by have := elay.hkN; have := p.hN_lt; omega) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_add_nat_ex (regions := regions) (idx := 1900) (rd := .x7)
      (by omega) hpc5 dec_1900 ((hr5 .x7 (by decide)).trans hx7_4') hx28_5 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
      (idx := 1901) (addr := elay.bestXAddr t) (by omega) hpc6 dec_1901
      (by rw [hx7_6, sext12_zero, BitVec.add_zero]; rfl) hbx_ok.1 hbx_ok.2.1 hbx_ok.2.2 (by decide)
    have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
    have hx30_7' : s7.getReg .x30 = BitVec.ofInt 64 (bestX t) := hx30_7.trans (by rw [rdW_of_mem_eq (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))]; exact hbx_mem t htk)
    have hregs7 : FPRegs elay.toFPLayout s7 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x30 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr7 r hne.2.2.2).trans ((hr6 r hne.2.1).trans ((hr5 r hne.2.2.1).trans
          ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r).trans (hr1 r hne.1))))))) hregs
    have hr1_7 : GuardedRunsLe regions s s7 7 7 :=
      (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).mono (by decide) (by decide)
    -- Merge bx = 0 and bx ≠ 0 into sn at lbl_sv_rec_tnext (1955)
    have hto_next : ∃ sn : State, GuardedRunsLe regions s7 sn (cyRecStep - 12) (cyRecStep - 12) ∧
        sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_rec_tnext) ∧
        FPRegs elay.toFPLayout sn ∧
        MemExcept s7 sn (fun a => InRange a (elay.slot 0) (elay.slot 0 + 8 * FP_L_W) ∨
          InRange a (elay.slot 14) (elay.slot 14 + 8 * FP_L_W)) ∧
        getS sn (elay.slot 0) FP_L_W = acc + bestX t * Bf ⟨t, htk⟩ ⟨c, hc⟩ := by
      by_cases hbz : bestX t = 0
      · obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_br_ex (regions := regions) (s := s7)
          (idx := 1902) (target := 1955) (by omega) hpc7 dec_1902
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx30_7', hbz, getReg_x0]; simp only [show BitVec.ofInt 64 0 = 0#64 by decide, beq_self_eq_true, ite_true, hpc7]
              exact congrArg s7.setPC (pc_branch_fwd (idx := 1902) (off := 212) (target := 1955) (by decide) (by omega)))
        refine ⟨s8, (GuardedRunsLe.of_exact r8).mono (by unfold cyRecStep; omega) (by unfold cyRecStep; omega),
          hpc8, FPRegs.of_sregs (fun r _ => hr8 r) hregs7, MemExcept.of_mem_eq hm8 _,
          by rw [getS_of_mem_eq (hm8.trans hm7_s), hacc, hbz, zero_mul, add_zero]⟩
      · have hne0 : (BitVec.ofInt 64 (bestX t) == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have hti : (BitVec.ofInt 64 (bestX t)).toInt = 0 := by rw [heq]; decide
          have hb := hbx_bnd t htk
          rw [bv64_toInt_ofInt (by omega) (by omega)] at hti; exact hbz hti
        obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_br_ex (regions := regions) (s := s7)
          (idx := 1902) (target := 1903) (by omega) hpc7 dec_1902
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx30_7', getReg_x0, hne0]; simp only [Bool.false_eq_true, ite_false, hpc7]
              exact congrArg s7.setPC (pc_add4 1902))
        -- 1903..1914: bi_sext(slot 14, bAddr t c, FP_L_B, FP_L_W)
        obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
          (idx := 1903) (addr := elay.sb + 64) (by omega) hpc8 dec_1903
          (by rw [(hr8 .x21).trans hregs7.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
          hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
        have hx5_9' : s9.getReg .x5 = BitVec.ofNat 64 c := hx5_9.trans (by rw [rdW_of_mem_eq (hm8.trans hm7_s)]; exact h64)
        have hx6_9 : s9.getReg .x6 = BitVec.ofNat 64 t :=
          (hr9 .x6 (by decide)).trans ((hr8 .x6).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans
            ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6).trans hx6_1')))))))
        obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_mul_nat_ex (regions := regions) (idx := 1904) (rd := .x7)
          (by omega) hpc9 dec_1904 hx6_9 ((hr9 .x27 (by decide)).trans ((hr8 .x27).trans hregs7.hx27)) (by decide)
        obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := step_li_nat_ex (regions := regions) (idx := 1905) (rd := .x28) (rd_nat := 8 * FP_L_B)
          (by omega) hpc10 dec_1905 (by decide) (by decide) (by decide)
        obtain ⟨s12, r12, hpc12, hm12, hx28_12, hr12⟩ := step_mul_nat_ex (regions := regions) (idx := 1906) (rd := .x28)
          (by omega) hpc11 dec_1906 ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans hx5_9')) hx28_11 (by decide)
        obtain ⟨s13, r13, hpc13, hm13, hx11_13, hr13⟩ := step_add_nat_ex (regions := regions) (idx := 1907) (rd := .x11)
          (by omega) hpc12 dec_1907
          ((hr12 .x19 (by decide)).trans ((hr11 .x19 (by decide)).trans ((hr10 .x19 (by decide)).trans ((hr9 .x19 (by decide)).trans ((hr8 .x19).trans hregs7.hx19)))))
          ((hr12 .x7 (by decide)).trans ((hr11 .x7 (by decide)).trans hx7_10)) (by decide)
        obtain ⟨s14, r14, hpc14, hm14, hx11_14, hr14⟩ := step_add_nat_ex (regions := regions) (idx := 1908) (rd := .x11)
          (by omega) hpc13 dec_1908 hx11_13 ((hr13 .x28 (by decide)).trans hx28_12) (by decide)
        have hregs14 : FPRegs elay.toFPLayout s14 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x7 ∧ r ≠ .x11 ∧ r ≠ .x28 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr14 r hne.2.2.1).trans ((hr13 r hne.2.2.1).trans ((hr12 r hne.2.2.2).trans
              ((hr11 r hne.2.2.2).trans ((hr10 r hne.2.1).trans ((hr9 r hne.1).trans (hr8 r))))))) hregs7
        obtain ⟨s15, r15, hpc15, hm15, hx10_15, hr15⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1909) (slot := 14)
          (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
          hpc14 hregs14.hx18 hregs14.hx22 dec_1909 dec_1910 dec_1911
        obtain ⟨s16, r16, hpc16, hm16, hx12_16, hr16⟩ := step_li_nat_ex (regions := regions) (idx := 1912) (rd := .x12) (rd_nat := FP_L_B)
          (by omega) hpc15 dec_1912 (by decide) (by decide) (by decide)
        obtain ⟨s17, r17, hpc17, hm17, hx13_17, hr17⟩ := step_addi_nat_ex (regions := regions) (idx := 1913) (rd := .x13) (off := 0)
          (by omega) hpc16 dec_1913 ((hr16 .x9 (by decide)).trans ((hr15 .x9 (by decide)).trans hregs14.hx9)) (by decide) (by decide) (by decide)
        obtain ⟨s18, r18, hpc18, hm18, hx1_18, hr18⟩ := step_jal_ex (regions := regions) (s := s17)
          (idx := 1914) (target := lbl_bi_sext) (by omega) hpc17 dec_1914
          (pc_jal_bwd (off := 2092588) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext])) (by decide)
        have hm18_7 : s18.mem = s7.mem :=
          hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8)))))))))
        have hregs18 : FPRegs elay.toFPLayout s18 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr18 r hne.2.2.2).trans ((hr17 r hne.2.2.1).trans ((hr16 r hne.2.1).trans (hr15 r hne.1)))) hregs14
        obtain ⟨s19, r19, hpc19, hreg19, hmem19, _, hsext19, _⟩ := run_bi_sext (regions := regions) (s := s18)
          (dst := elay.slot 14) (src := elay.bAddr t c) (Ls := FP_L_B) (Ld := FP_L_W) (ret := 1915)
          ht14_ok hbtc_ok (Or.inr (Or.inl (by simp only [FPLayout.bAddr]; omega))) p.hLB_pos hLW_pos hLB_lt60 hLW_lt60 (by omega) hpc18 hx1_18
          ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans hx10_15)))
          (((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans hx11_14)))).trans (by simp [FPLayout.bAddr]))
          ((hr18 .x12 (by decide)).trans ((hr17 .x12 (by decide)).trans hx12_16))
          (by rw [(hr18 .x13 (by decide)).trans hx13_17, Nat.add_zero])
        have hregs19 : FPRegs elay.toFPLayout s19 := FPRegs.of_leaf hreg19 hregs18
        have htse19 : getS s19 (elay.slot 14) FP_L_W = Bf ⟨t, htk⟩ ⟨c, hc⟩ := by
          rw [hsext19 hLB_le_W, getS_of_mem_eq (hm18_7.trans hm7_s)]; exact hB_mem t htk
        have hta19 : getS s19 (elay.slot 0) FP_L_W = acc := by
          rw [hmem19.getS_eq ht0_ok.lt_pow64 (Or.inl hdisj014), getS_of_mem_eq (hm18_7.trans hm7_s), hacc]
        -- 1915..1920: reload x30 = bestX[t]
        obtain ⟨s20, r20, hpc20, hm20, hx6_20, hr20⟩ := step_ld_ex (regions := regions) (s := s19)
          (idx := 1915) (addr := elay.sb + 72) (by omega) hpc19 dec_1915
          (by rw [hregs19.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
          hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
        have hx6_20' : s20.getReg .x6 = BitVec.ofNat 64 t := hx6_20.trans (by
          rw [hmem19 _ (by omega) (Or.inl (by simp only [FPLayout.slot, FPLayout.tb]; omega)), rdW_of_mem_eq (hm18_7.trans hm7_s), h72])
        obtain ⟨s21, r21, hpc21, hm21, hx7_21, hr21⟩ := step_ld_ex (regions := regions) (s := s20)
          (idx := 1916) (addr := elay.sb + 240) (by omega) hpc20 dec_1916
          (by rw [(hr20 .x21 (by decide)).trans hregs19.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
          hs240r.1 hs240r.2.1 hs240r.2.2 (by decide)
        have hx7_21' : s21.getReg .x7 = BitVec.ofNat 64 elay.eb := hx7_21.trans (by
          rw [rdW_of_mem_eq hm20, hmem19 _ (by omega) (Or.inl (by simp only [FPLayout.slot, FPLayout.tb]; omega)), rdW_of_mem_eq (hm18_7.trans hm7_s), heb])
        obtain ⟨s22, r22, hpc22, hm22, hx7_22, hr22⟩ := step_ld_ex (regions := regions) (s := s21)
          (idx := 1917) (addr := elay.eb + 72) (by omega) hpc21 dec_1917
          (by rw [hx7_21', show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
          he72r.1 he72r.2.1 he72r.2.2 (by decide)
        have hx7_22' : s22.getReg .x7 = BitVec.ofNat 64 elay.bestXBase := hx7_22.trans (by
          rw [rdW_of_mem_eq (hm21.trans hm20), hmem19 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inr (by omega)), rdW_of_mem_eq (hm18_7.trans hm7_s), hpbx])
        obtain ⟨s23, r23, hpc23, hm23, hx28_23, hr23⟩ := step_slli3_nat_ex (regions := regions) (idx := 1918) (rd := .x28)
          (by omega) hpc22 dec_1918 ((hr22 .x6 (by decide)).trans ((hr21 .x6 (by decide)).trans hx6_20'))
          (by have := elay.hkN; have := p.hN_lt; omega) (by decide)
        obtain ⟨s24, r24, hpc24, hm24, hx7_24, hr24⟩ := step_add_nat_ex (regions := regions) (idx := 1919) (rd := .x7)
          (by omega) hpc23 dec_1919 ((hr23 .x7 (by decide)).trans hx7_22') hx28_23 (by decide)
        obtain ⟨s25, r25, hpc25, hm25, hx30_25, hr25⟩ := step_ld_ex (regions := regions) (s := s24)
          (idx := 1920) (addr := elay.bestXAddr t) (by omega) hpc24 dec_1920
          (by rw [hx7_24, sext12_zero, BitVec.add_zero]; rfl) hbx_ok.1 hbx_ok.2.1 hbx_ok.2.2 (by decide)
        have hm25_19 : s25.mem = s19.mem := hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans hm20))))
        have hx30_25' : s25.getReg .x30 = BitVec.ofInt 64 (bestX t) := hx30_25.trans (by
          rw [rdW_of_mem_eq (hm24.trans (hm23.trans (hm22.trans (hm21.trans hm20)))),
              hmem19 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega)
                (Or.inr (by simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase]; omega)),
              rdW_of_mem_eq (hm18_7.trans hm7_s), hbx_mem t htk])
        have hregs25 : FPRegs elay.toFPLayout s25 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x30 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr25 r hne.2.2.2).trans ((hr24 r hne.2.1).trans ((hr23 r hne.2.2.1).trans
              ((hr22 r hne.2.1).trans ((hr21 r hne.2.1).trans (hr20 r hne.1)))))) hregs19
        have hr8_18 : GuardedRunsLe regions s7 s18 18 18 :=
          ((((((((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
            (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
            (GuardedRunsLe.of_exact r14)).thenDo r15).thenDo (GuardedRunsLe.of_exact r16)).thenDo
            ((GuardedRunsLe.of_exact r17).thenDo (GuardedRunsLe.of_exact r18))).mono (by decide) (by decide)
        have hr20_25 : GuardedRunsLe regions s19 s25 6 6 :=
          ((((((GuardedRunsLe.of_exact r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo
            (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).mono (by decide) (by decide)
        have hmem25_7 : MemExcept s7 s25 (fun a => InRange a (elay.slot 0) (elay.slot 0 + 8 * FP_L_W) ∨
            InRange a (elay.slot 14) (elay.slot 14 + 8 * FP_L_W)) :=
          ((MemExcept.of_mem_eq hm18_7 _).trans ((MemExcept.of_memOnlyIn_range hmem19).mono fun _ h => Or.inr h)).trans
            (MemExcept.of_mem_eq hm25_19 _)
        have hacc1_bnd : |acc + bestX t * Bf ⟨t, htk⟩ ⟨c, hc⟩| < 2 ^ (64 * FP_L_W - 1) := by
          rw [← hacc_next]; exact hacc_bnd (t + 1) (by omega)
        have hmax_bw : max FP_L_B FP_L_W = FP_L_W := max_eq_right hLB_le_W
        by_cases hneg : bestX t < 0
        · obtain ⟨sn, rn, hpcn, hregsn, hmemn, htan⟩ := sv_rec_t_neg elay p (hbx_bnd t htk).1 hneg
            (hprod_bnd t htk) hacc1_bnd hpc25 hregs25 hx30_25'
            (by rw [getS_of_mem_eq hm25_19, htse19]) (by rw [getS_of_mem_eq hm25_19, hta19])
          exact ⟨sn, (((hr8_18.thenDo r19).thenDo hr20_25).thenDo rn).mono
            (by unfold cyRecStep; rw [hmax_bw]; omega) (by unfold cyRecStep; rw [hmax_bw]; omega),
            hpcn, hregsn, hmem25_7.trans hmemn, htan⟩
        · obtain ⟨sn, rn, hpcn, hregsn, hmemn, htan⟩ := sv_rec_t_pos elay p (by omega) (hbx_bnd t htk).2
            (hprod_bnd t htk) hacc1_bnd hpc25 hregs25 hx30_25'
            (by rw [getS_of_mem_eq hm25_19, htse19]) (by rw [getS_of_mem_eq hm25_19, hta19])
          exact ⟨sn, (((hr8_18.thenDo r19).thenDo hr20_25).thenDo rn).mono
            (by unfold cyRecStep; rw [hmax_bw]; omega) (by unfold cyRecStep; rw [hmax_bw]; omega),
            hpcn, hregsn, hmem25_7.trans hmemn, htan⟩
    obtain ⟨sn, rn, hpcn, hregsn, hmemn, htan⟩ := hto_next
    -- 1955..1958: t := t + 1; J sv_rec_t (1895)
    obtain ⟨s26, r26, hpc26, hm26, hx6_26, hr26⟩ := step_ld_ex (regions := regions) (s := sn)
      (idx := 1955) (addr := elay.sb + 72) (by omega) hpcn dec_1955
      (by rw [hregsn.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_n : rdW sn (elay.sb + 72) = BitVec.ofNat 64 t := by
      rw [hmemn _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), rdW_of_mem_eq hm7_s, h72]
    obtain ⟨s27, r27, hpc27, hm27, hx6_27, hr27⟩ := step_addi_nat_ex (regions := regions) (idx := 1956) (rd := .x6) (off := 1)
      (by omega) hpc26 dec_1956 (hx6_26.trans h72_n) (by decide) (by decide) (by decide)
    obtain ⟨s28, r28, hpc28, hwr28, hfr28, hr28⟩ := step_sd_ex (regions := regions) (s := s27)
      (idx := 1957) (addr := elay.sb + 72) (by omega) hpc27 dec_1957
      (by rw [(hr27 .x21 (by decide)).trans ((hr26 .x21 (by decide)).trans hregsn.hx21),
              show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    obtain ⟨s29, r29, hpc29, hm29, hr29⟩ := step_j_ex (regions := regions) (s := s28)
      (idx := 1958) (target := 1895) (by omega) hpc28 dec_1958
      (pc_jal_bwd (idx := 1958) (off := 2096900) (target := 1895) (by decide) (by decide) (by omega) (by omega))
    have hregs29 : FPRegs elay.toFPLayout s29 :=
      FPRegs.of_sregs (fun r hr => by
        have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr29 r).trans ((hr28 r).trans ((hr27 r hne6).trans (hr26 r hne6)))) hregsn
    have hmem29_s : MemExcept s s29 (fun a => a = elay.sb + 72 ∨
        InRange a (elay.slot 0) (elay.slot 0 + 8 * FP_L_W) ∨
        InRange a (elay.slot 14) (elay.slot 14 + 8 * FP_L_W)) :=
      ((MemExcept.of_mem_eq hm7_s _).trans (hmemn.mono fun _ h => Or.inr h)).trans
        (((MemExcept.of_mem_eq (hm27.trans hm26) _).trans
          (fun a ha hnot => hfr28 a ha (fun heq => hnot (Or.inl heq)))).trans (MemExcept.of_mem_eq hm29 _))
    have hta29 : getS s29 (elay.slot 0) FP_L_W = ∑ u ∈ Finset.range (t + 1), if hu : u < k then bestX u * Bf ⟨u, hu⟩ ⟨c, hc⟩ else 0 := by
      rw [hacc_next, getS_congr (s := sn) (s' := s29) (fun w hw => by
        rw [rdW_of_mem_eq hm29, hfr28 _ (by have := ht0_ok.lt_pow64; omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
            rdW_of_mem_eq (hm27.trans hm26)]), htan]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, htaf⟩ := ih (t + 1) s29 (by omega) hpc29 hregs29
      (by rw [hmem29_s _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h64])
      (by rw [rdW_of_mem_eq hm29, hwr28, hx6_27])
      (by rw [hmem29_s _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), heb])
      (by rw [hmem29_s _ (by have := elay.ehdr_ok.lt_pow64; omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb] at hge_eb hdisj014 ⊢; omega), hpbx])
      (fun u hu => by rw [hmem29_s _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega)
        (by simp only [InRange, EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot, FPLayout.tb] at hge_eb hdisj014 ⊢; omega), hbx_mem u hu])
      (fun u hu => by rw [hmem29_s.getS_eq (elay.bAddr_ok hu hc).lt_pow64 (fun w hw h => by
        rcases h with h|h|h
        · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
        · unfold InRange at h; simp only [FPLayout.bAddr] at h; omega
        · unfold InRange at h; simp only [FPLayout.bAddr] at h; omega), hB_mem u hu])
      hta29
    have hr26_29 : GuardedRunsLe regions sn s29 4 4 :=
      ((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
        (GuardedRunsLe.of_exact r29)).mono (by decide) (by decide)
    refine ⟨sf, (((hr1_7.thenDo rn).thenDo hr26_29).thenDo rf).mono
      (by unfold cyRecStep at *; rw [Nat.add_mul, Nat.one_mul]; omega)
      (by unfold cyRecStep at *; rw [Nat.add_mul, Nat.one_mul]; omega),
      hpcf, hregsf, hmem29_s.trans hmemf, htaf⟩

private theorem sv_rec_c_loop {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (p : FPParams) (Bf : Fin k → Fin k → Int) (bestX : Nat → Int)
    (hk_q : k ≤ FP_MAX_Q)
    (hbx_bnd : ∀ t < k, -(2 ^ 62 : Int) ≤ bestX t ∧ bestX t < 2 ^ 62)
    (hprod_bnd : ∀ c (hc : c < k), ∀ t (ht : t < k), |bestX t * Bf ⟨t, ht⟩ ⟨c, hc⟩| < 2 ^ (64 * FP_L_W - 1))
    (hacc_bnd : ∀ c (hc : c < k), ∀ m ≤ k, |∑ u ∈ Finset.range m, if hu : u < k then bestX u * Bf ⟨u, hu⟩ ⟨c, hc⟩ else 0| < 2 ^ (64 * FP_L_W - 1))
    (hout_fit : ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ (∑ u : Fin k, bestX u.val * Bf u c) ∧
      (∑ u : Fin k, bestX u.val * Bf u c) < 2 ^ (64 * outL - 1)) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_rec_c) →
      FPRegs elay.toFPLayout s →
      rdW s (elay.sb + 64) = BitVec.ofNat 64 c →
      rdW s (elay.sb + 104) = BitVec.ofNat 64 outL →
      rdW s (elay.sb + 120) = BitVec.ofNat 64 elay.outBase →
      rdW s (elay.sb + 240) = BitVec.ofNat 64 elay.eb →
      rdW s (elay.eb + 72) = BitVec.ofNat 64 elay.bestXBase →
      (∀ u < k, rdW s (elay.bestXAddr u) = BitVec.ofInt 64 (bestX u)) →
      (∀ u j (hu : u < k) (hj : j < k), getS s (elay.bAddr u j) FP_L_B = Bf ⟨u, hu⟩ ⟨j, hj⟩) →
      (∀ t (ht : t < c), getS s (elay.outBase + 8 * (t * outL)) outL = ∑ u : Fin k, bestX u.val * Bf u ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * cyRecC k outL + 2) (rem * cyRecC k outL + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_halt) ∧
        FPRegs elay.toFPLayout sf ∧
        (∀ t (ht : t < k), getS sf (elay.outBase + 8 * (t * outL)) outL = ∑ u : Fin k, bestX u.val * Bf u ⟨t, ht⟩) := by
  have hsb_lt := elay.sb_lt_pow64
  have hhdr := elay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hs104r := hhdr.toRead.word (show 13 < 32 by decide)
  have hs120r := hhdr.toRead.word (show 15 < 32 by decide)
  have ht0_ok : BufOk regions (elay.slot 0) FP_L_W true := by simpa using elay.slot_ok (idx := 0) (w := 1) (by decide)
  have hdisj014 := slot0_lt_slot14 elay.toFPLayout
  have h14_b := slot14_lt_bBase elay.toFPLayout
  have hge_eb : elay.slot 14 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase] at *; omega
  have hk_lt63 : k < 2 ^ 63 := by have := elay.hkN; have := p.hN_lt; omega
  have hLW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hLW_lt60 : FP_L_W < 2 ^ 60 := by have := p.hW_lt; omega
  have houtL_lt60 : outL < 2 ^ 60 := by have := elay.houtL_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hcr hpc hregs h64 _ _ _ _ _ _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1889) (addr := elay.sb + 64) (by omega) hpc dec_1889
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1890) (target := 1978) (by omega) hpc1 dec_1890
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8,
            bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 1890) (off := 352) (target := 1978) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      fun t ht => by rw [getS_of_mem_eq (hm2.trans hm1)]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hcr hpc hregs h64 h104 h120 heb hpbx hbx_mem hB_mem hdone
    have hck : c < k := by omega
    have hout_c_ok : BufOk regions (elay.outBase + 8 * (c * outL)) outL true :=
      elay.hout_ok.sub (off := c * outL) (n := outL) (by
        have h1 := Nat.mul_le_mul_right outL hck; rw [Nat.succ_mul] at h1; exact h1)
    have hout_le_sb : elay.outBase + 8 * (c * outL) + 8 * outL ≤ elay.sb := by
      have h1 := Nat.mul_le_mul_right outL hck; rw [Nat.succ_mul] at h1
      have := elay.hout_sb; omega
    -- 1889..1894: check c < k; bi_zero(slot 0, FP_L_W); sb + 72 := 0
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1889) (addr := elay.sb + 64) (by omega) hpc dec_1889
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1890) (target := 1891) (by omega) hpc1 dec_1890
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_addi_nat_ex (regions := regions) (idx := 1891) (rd := .x10) (off := 0)
      (by omega) hpc2 dec_1891 ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22)) (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_addi_nat_ex (regions := regions) (idx := 1892) (rd := .x11) (off := 0)
      (by omega) hpc3 dec_1892 ((hr3 .x9 (by decide)).trans ((hr2 .x9).trans ((hr1 .x9 (by decide)).trans hregs.hx9))) (by decide) (by decide) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regions) (s := s4)
      (idx := 1893) (target := lbl_bi_zero) (by omega) hpc4 dec_1893
      (pc_jal_bwd (off := 2089944) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    obtain ⟨s6, r6, hpc6, hreg6, hmem6, hzero6⟩ := run_bi_zero ht0_ok hLW_lt60 (by omega) hpc5 hx1_5
      (((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans hx10_3)).trans (by simp [FPLayout.slot]))
      (by rw [(hr5 .x11 (by decide)).trans hx11_4, Nat.add_zero])
    have hregs6 : FPRegs elay.toFPLayout s6 :=
      FPRegs.of_leaf hreg6 (FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr5 r hne.2.2.2).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r).trans (hr1 r hne.1))))) hregs)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
      (idx := 1894) (addr := elay.sb + 72) (by omega) hpc6 dec_1894
      (by rw [hregs6.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    have hregs7 : FPRegs elay.toFPLayout s7 := FPRegs.of_sregs (fun r _ => hr7 r) hregs6
    have hmem7_s : MemExcept s s7 (fun a => a = elay.sb + 72 ∨ InRange a (elay.slot 0) (elay.slot 0 + 8 * FP_L_W)) :=
      ((MemExcept.of_mem_eq hm5_s _).trans ((MemExcept.of_memOnlyIn_range hmem6).mono fun _ h => Or.inr h)).trans
        (fun a ha hnot => hfr7 a ha (fun heq => hnot (Or.inl heq)))
    have hta7 : getS s7 (elay.slot 0) FP_L_W = 0 := by
      have hz7 : getU s7 (elay.slot 0) FP_L_W = 0 := by
        rw [getU_congr (fun w hw => hfr7 _ (by have := ht0_ok.lt_pow64; omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega)), hzero6]
      unfold getS; rw [hz7]; simp [Nat.pos_of_ne_zero (show 2 ^ (64 * FP_L_W - 1) ≠ 0 by positivity)]
    -- Run sv_rec_t_loop (1895..1958 -> 1959)
    obtain ⟨s8, r8, hpc8, hregs8, hmem8, hta8⟩ := sv_rec_t_loop elay p Bf bestX hck hk_q hbx_bnd
      (hprod_bnd c hck) (hacc_bnd c hck) k 0 s7 (by omega) hpc7 hregs7
      (by rw [hmem7_s _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h64])
      (by rw [hwr7, getReg_x0])
      (by rw [hmem7_s _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), heb])
      (by rw [hmem7_s _ (by have := elay.ehdr_ok.lt_pow64; omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb] at hge_eb hdisj014 ⊢; omega), hpbx])
      (fun u hu => by rw [hmem7_s _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega)
        (by simp only [InRange, EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot, FPLayout.tb] at hge_eb hdisj014 ⊢; omega), hbx_mem u hu])
      (fun u hu => by rw [hmem7_s.getS_eq (elay.bAddr_ok hu hck).lt_pow64 (fun w hw h => by
        rcases h with h|h
        · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
        · unfold InRange at h; simp only [FPLayout.bAddr] at h; omega), hB_mem u c hu hck])
      (by simpa using hta7)
    have hmem8_s : MemExcept s s8 (fun a => a = elay.sb + 72 ∨
        InRange a (elay.slot 0) (elay.slot 0 + 8 * FP_L_W) ∨
        InRange a (elay.slot 14) (elay.slot 14 + 8 * FP_L_W)) :=
      (hmem7_s.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h)).trans hmem8
    -- 1959..1972: sv_rec_store -> bi_sext(out[c], slot 0, FP_L_W, outL); c := c + 1; J sv_rec_c (1889)
    obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
      (idx := 1959) (addr := elay.sb + 64) (by omega) hpc8 dec_1959
      (by rw [hregs8.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_8 : rdW s8 (elay.sb + 64) = BitVec.ofNat 64 c := by
      rw [hmem8_s _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h64]
    have hx5_9' : s9.getReg .x5 = BitVec.ofNat 64 c := hx5_9.trans h64_8
    obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
      (idx := 1960) (addr := elay.sb + 104) (by omega) hpc9 dec_1960
      (by rw [(hr9 .x21 (by decide)).trans hregs8.hx21, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
      hs104r.1 hs104r.2.1 hs104r.2.2 (by decide)
    have h104_8 : rdW s8 (elay.sb + 104) = BitVec.ofNat 64 outL := by
      rw [hmem8_s _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h104]
    have hx6_10' : s10.getReg .x6 = BitVec.ofNat 64 outL := hx6_10.trans (by rw [rdW_of_mem_eq hm9]; exact h104_8)
    obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ := step_mul_nat_ex (regions := regions) (idx := 1961) (rd := .x7)
      (by omega) hpc10 dec_1961 ((hr10 .x5 (by decide)).trans hx5_9') hx6_10' (by decide)
    have hco_lt61 : c * outL < 2 ^ 61 := by
      have h1 := Nat.mul_le_mul_right outL hck.le
      have h2 := elay.hout_ok.lt_pow64; omega
    obtain ⟨s12, r12, hpc12, hm12, hx7_12, hr12⟩ := step_slli3_nat_ex (regions := regions) (idx := 1962) (rd := .x7)
      (by omega) hpc11 dec_1962 hx7_11 hco_lt61 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_ld_ex (regions := regions) (s := s12)
      (idx := 1963) (addr := elay.sb + 120) (by omega) hpc12 dec_1963
      (by rw [(hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans hregs8.hx21))),
              show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
      hs120r.1 hs120r.2.1 hs120r.2.2 (by decide)
    have h120_8 : rdW s8 (elay.sb + 120) = BitVec.ofNat 64 elay.outBase := by
      rw [hmem8_s _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h120]
    have hx28_13' : s13.getReg .x28 = BitVec.ofNat 64 elay.outBase :=
      hx28_13.trans (by rw [rdW_of_mem_eq (hm12.trans (hm11.trans (hm10.trans hm9)))]; exact h120_8)
    obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_add_nat_ex (regions := regions) (idx := 1964) (rd := .x10)
      (by omega) hpc13 dec_1964 hx28_13' ((hr13 .x7 (by decide)).trans hx7_12) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx11_15, hr15⟩ := step_addi_nat_ex (regions := regions) (idx := 1965) (rd := .x11) (off := 0)
      (by omega) hpc14 dec_1965
      ((hr14 .x22 (by decide)).trans ((hr13 .x22 (by decide)).trans ((hr12 .x22 (by decide)).trans ((hr11 .x22 (by decide)).trans
        ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans hregs8.hx22)))))) (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx12_16, hr16⟩ := step_addi_nat_ex (regions := regions) (idx := 1966) (rd := .x12) (off := 0)
      (by omega) hpc15 dec_1966
      ((hr15 .x9 (by decide)).trans ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans
        ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans hregs8.hx9))))))) (by decide) (by decide) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx13_17, hr17⟩ := step_addi_nat_ex (regions := regions) (idx := 1967) (rd := .x13) (off := 0)
      (by omega) hpc16 dec_1967
      ((hr16 .x6 (by decide)).trans ((hr15 .x6 (by decide)).trans ((hr14 .x6 (by decide)).trans ((hr13 .x6 (by decide)).trans
        ((hr12 .x6 (by decide)).trans ((hr11 .x6 (by decide)).trans hx6_10')))))) (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx1_18, hr18⟩ := step_jal_ex (regions := regions) (s := s17)
      (idx := 1968) (target := lbl_bi_sext) (by omega) hpc17 dec_1968
      (pc_jal_bwd (off := 2092372) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext])) (by decide)
    have hm18_8 : s18.mem = s8.mem :=
      hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9))))))))
    have hregs18 : FPRegs elay.toFPLayout s18 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr18 r hne.2.2.2.2.2.2.2.2).trans ((hr17 r hne.2.2.2.2.2.2.1).trans ((hr16 r hne.2.2.2.2.2.1).trans
          ((hr15 r hne.2.2.2.2.1).trans ((hr14 r hne.2.2.2.1).trans ((hr13 r hne.2.2.2.2.2.2.2.1).trans
            ((hr12 r hne.2.2.1).trans ((hr11 r hne.2.2.1).trans ((hr10 r hne.2.1).trans (hr9 r hne.1)))))))))) hregs8
    obtain ⟨s19, r19, hpc19, hreg19, hmem19, _, hsext19_le, hsext19_lt⟩ := run_bi_sext (regions := regions) (s := s18)
      (dst := elay.outBase + 8 * (c * outL)) (src := elay.slot 0) (Ls := FP_L_W) (Ld := outL) (ret := 1969)
      hout_c_ok ht0_ok.toRead (Or.inr (Or.inl (by simp only [FPLayout.slot, FPLayout.tb]; omega)))
      hLW_pos elay.houtL1 hLW_lt60 houtL_lt60 (by omega) hpc18 hx1_18
      ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans hx10_14))))
      (((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans hx11_15))).trans (by simp [FPLayout.slot]))
      (by rw [(hr18 .x12 (by decide)).trans ((hr17 .x12 (by decide)).trans hx12_16), Nat.add_zero])
      (by rw [(hr18 .x13 (by decide)).trans hx13_17, Nat.add_zero])
    have hregs19 : FPRegs elay.toFPLayout s19 := FPRegs.of_leaf hreg19 hregs18
    have hout19 : getS s19 (elay.outBase + 8 * (c * outL)) outL = ∑ u : Fin k, bestX u.val * Bf u ⟨c, hck⟩ := by
      have hsrc : getS s18 (elay.slot 0) FP_L_W = ∑ u : Fin k, bestX u.val * Bf u ⟨c, hck⟩ := by
        rw [getS_of_mem_eq hm18_8, hta8]
      by_cases hle : FP_L_W ≤ outL
      · rw [hsext19_le hle, hsrc]
      · rw [hsext19_lt (by omega) (by rw [hsrc]; exact (hout_fit ⟨c, hck⟩).1) (by rw [hsrc]; exact (hout_fit ⟨c, hck⟩).2), hsrc]
    -- 1969..1972: c := c + 1; J sv_rec_c (1889)
    obtain ⟨s20, r20, hpc20, hm20, hx5_20, hr20⟩ := step_ld_ex (regions := regions) (s := s19)
      (idx := 1969) (addr := elay.sb + 64) (by omega) hpc19 dec_1969
      (by rw [hregs19.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_19 : rdW s19 (elay.sb + 64) = BitVec.ofNat 64 c := by
      rw [hmem19 _ (by omega) (Or.inr (by omega)), rdW_of_mem_eq hm18_8, h64_8]
    obtain ⟨s21, r21, hpc21, hm21, hx5_21, hr21⟩ := step_addi_nat_ex (regions := regions) (idx := 1970) (rd := .x5) (off := 1)
      (by omega) hpc20 dec_1970 (hx5_20.trans h64_19) (by decide) (by decide) (by decide)
    obtain ⟨s22, r22, hpc22, hwr22, hfr22, hr22⟩ := step_sd_ex (regions := regions) (s := s21)
      (idx := 1971) (addr := elay.sb + 64) (by omega) hpc21 dec_1971
      (by rw [(hr21 .x21 (by decide)).trans ((hr20 .x21 (by decide)).trans hregs19.hx21),
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨s23, r23, hpc23, hm23, hr23⟩ := step_j_ex (regions := regions) (s := s22)
      (idx := 1972) (target := 1889) (by omega) hpc22 dec_1972
      (pc_jal_bwd (idx := 1972) (off := 2096820) (target := 1889) (by decide) (by decide) (by omega) (by omega))
    have hregs23 : FPRegs elay.toFPLayout s23 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr23 r).trans ((hr22 r).trans ((hr21 r hne5).trans (hr20 r hne5)))) hregs19
    have hmem23_s : MemExcept s s23 (fun a => a = elay.sb + 64 ∨ a = elay.sb + 72 ∨
        InRange a (elay.slot 0) (elay.slot 0 + 8 * FP_L_W) ∨
        InRange a (elay.slot 14) (elay.slot 14 + 8 * FP_L_W) ∨
        InRange a (elay.outBase + 8 * (c * outL)) (elay.outBase + 8 * (c * outL) + 8 * outL)) :=
      (hmem8_s.mono fun _ h => by
        rcases h with h|h|h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))).trans
      (((MemExcept.of_mem_eq hm18_8 _).trans ((MemExcept.of_memOnlyIn_range hmem19).mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))).trans
        (((MemExcept.of_mem_eq (hm21.trans hm20) _).trans
          (fun a ha hnot => hfr22 a ha (fun heq => hnot (Or.inl heq)))).trans (MemExcept.of_mem_eq hm23 _)))
    have hout23 : getS s23 (elay.outBase + 8 * (c * outL)) outL = ∑ u : Fin k, bestX u.val * Bf u ⟨c, hck⟩ := by
      rw [getS_congr (s := s19) (s' := s23) (fun w hw => by
        rw [rdW_of_mem_eq hm23, hfr22 _ (by have := hout_c_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq (hm21.trans hm20)]), hout19]
    obtain ⟨sf, rf, hpcf, hregsf, hdonef⟩ := ih (c + 1) s23 (by omega) hpc23 hregs23
      (by rw [rdW_of_mem_eq hm23, hwr22, hx5_21])
      (by rw [hmem23_s _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h104])
      (by rw [hmem23_s _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h120])
      (by rw [hmem23_s _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), heb])
      (by rw [hmem23_s _ (by have := elay.ehdr_ok.lt_pow64; omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb] at hge_eb hdisj014 ⊢; omega), hpbx])
      (fun u hu => by rw [hmem23_s _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega)
        (by simp only [InRange, EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot, FPLayout.tb] at hge_eb hdisj014 ⊢; omega), hbx_mem u hu])
      (fun u j hu hj => by rw [hmem23_s.getS_eq (elay.bAddr_ok hu hj).lt_pow64 (fun w hw h => by
        rcases h with h|h|h|h|h
        · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
        · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
        · unfold InRange at h; simp only [FPLayout.bAddr] at h; omega
        · unfold InRange at h; simp only [FPLayout.bAddr] at h; omega
        · unfold InRange at h; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega), hB_mem u j hu hj])
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hout23
        · have hok_t := elay.hout_ok.sub (off := t * outL) (n := outL) (by
            have h1 := Nat.mul_le_mul_right outL (by omega : t < k); rw [Nat.succ_mul] at h1; exact h1)
          have ht_le_sb : elay.outBase + 8 * (t * outL) + 8 * outL ≤ elay.sb := by
            have h1 := Nat.mul_le_mul_right outL (by omega : t < k); rw [Nat.succ_mul] at h1
            have := elay.hout_sb; omega
          rw [hmem23_s.getS_eq hok_t.lt_pow64 (fun w hw h => by
            rcases h with h|h|h|h|h
            · omega
            · omega
            · unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; omega
            · unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; omega
            · unfold InRange at h
              have h1 : (t + 1) * outL ≤ c * outL := Nat.mul_le_mul_right outL (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hr1_5 : GuardedRunsLe regions s s5 5 5 :=
      (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by decide) (by decide)
    have hr9_18 : GuardedRunsLe regions s8 s18 12 12 :=
      ((((((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
        (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
        (GuardedRunsLe.of_exact r18)).mono (by decide) (by decide)
    have hr20_23 : GuardedRunsLe regions s19 s23 4 4 :=
      ((((GuardedRunsLe.of_exact r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo
        (GuardedRunsLe.of_exact r23)).mono (by decide) (by decide)
    refine ⟨sf, (((((hr1_5.thenDo r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo (hr9_18.thenDo (r19.thenDo hr20_23))).thenDo rf).mono
      (by unfold cyRecC; rw [Nat.add_mul, Nat.one_mul]; omega)
      (by unfold cyRecC; rw [Nat.add_mul, Nat.one_mul]; omega),
      hpcf, hregsf, hdonef⟩

-- =====================================================================
-- 3. Prologue (`0, 1822..1851`) & Complete Verified `run_fpsvp_main`
-- =====================================================================

private theorem sv_prologue {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) {s0 : State}
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 lay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 lay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 lay.sb) :
    ∃ sf : State, GuardedRunsLe regions s0 sf (65 + 6 * FP_L_W) (65 + 6 * FP_L_W) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_in_i) ∧
      FPRegs lay sf ∧
      MemExcept s0 sf (fun a => a = lay.sb + 64 ∨ a = lay.sb + 96 ∨ a = lay.sb + 104 ∨
        a = lay.sb + 112 ∨ a = lay.sb + 120 ∨ InRange a (lay.slot 20) (lay.slot 20 + 8 * FP_L_W)) ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 0 ∧
      rdW sf (lay.sb + 96) = BitVec.ofNat 64 inL ∧
      rdW sf (lay.sb + 104) = BitVec.ofNat 64 outL ∧
      rdW sf (lay.sb + 112) = BitVec.ofNat 64 lay.inBase ∧
      rdW sf (lay.sb + 120) = BitVec.ofNat 64 lay.outBase ∧
      getS sf (lay.slot 20) FP_L_W = 1 := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs96w := hhdr.word (show 12 < 32 by decide)
  have hs104w := hhdr.word (show 13 < 32 by decide)
  have hs112w := hhdr.word (show 14 < 32 by decide)
  have hs120w := hhdr.word (show 15 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hW_lt : FP_L_W < 2 ^ 10 := p.hW_lt
  have hslot20_ok : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
  -- 0: J 1822
  obtain ⟨m0, rm0, hpcm0, hmm0, hrm0⟩ := step_j_ex (regions := regions) (s := s0)
    (idx := 0) (target := 1822) (by omega) hpc dec_0
    (pc_jal_fwd (idx := 0) (off := 7288) (target := 1822) (by decide) (by decide))
  -- 1822..1827: x21 := sb; save inBase, outBase, inL, outL; x8 := k
  obtain ⟨m1, rm1, hpcm1, hmm1, hx21_m1, hrm1⟩ := step_addi_nat_ex (regions := regions) (idx := 1822) (rd := .x21) (off := 0)
    (by omega) hpcm0 dec_1822 ((hrm0 .x15).trans hx15) (by decide) (by decide) (by decide)
  have hx21_m1' : m1.getReg .x21 = BitVec.ofNat 64 lay.sb := by simpa using hx21_m1
  obtain ⟨m2, rm2, hpcm2, hwr_m2, hfr_m2, hrm2⟩ := step_sd_ex (regions := regions) (s := m1)
    (idx := 1823) (addr := lay.sb + 112) (by omega) hpcm1 dec_1823
    (by rw [hx21_m1', show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    hs112w.1 hs112w.2.1 hs112w.2.2
  obtain ⟨m3, rm3, hpcm3, hwr_m3, hfr_m3, hrm3⟩ := step_sd_ex (regions := regions) (s := m2)
    (idx := 1824) (addr := lay.sb + 120) (by omega) hpcm2 dec_1824
    (by rw [(hrm2 .x21).trans hx21_m1', show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    hs120w.1 hs120w.2.1 hs120w.2.2
  obtain ⟨m4, rm4, hpcm4, hmm4, hx8_m4, hrm4⟩ := step_addi_nat_ex (regions := regions) (idx := 1825) (rd := .x8) (off := 0)
    (by omega) hpcm3 dec_1825
    ((hrm3 .x12).trans ((hrm2 .x12).trans ((hrm1 .x12 (by decide)).trans ((hrm0 .x12).trans hx12)))) (by decide) (by decide) (by decide)
  have hx8_m4' : m4.getReg .x8 = BitVec.ofNat 64 k := by simpa using hx8_m4
  have hx21_m4 : m4.getReg .x21 = BitVec.ofNat 64 lay.sb := (hrm4 .x21 (by decide)).trans ((hrm3 .x21).trans ((hrm2 .x21).trans hx21_m1'))
  obtain ⟨m5, rm5, hpcm5, hwr_m5, hfr_m5, hrm5⟩ := step_sd_ex (regions := regions) (s := m4)
    (idx := 1826) (addr := lay.sb + 96) (by omega) hpcm4 dec_1826
    (by rw [hx21_m4, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hs96w.1 hs96w.2.1 hs96w.2.2
  obtain ⟨m6, rm6, hpcm6, hwr_m6, hfr_m6, hrm6⟩ := step_sd_ex (regions := regions) (s := m5)
    (idx := 1827) (addr := lay.sb + 104) (by omega) hpcm5 dec_1827
    (by rw [(hrm5 .x21).trans hx21_m4, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    hs104w.1 hs104w.2.1 hs104w.2.2
  have hx8_m6 : m6.getReg .x8 = BitVec.ofNat 64 k := (hrm6 .x8).trans ((hrm5 .x8).trans hx8_m4')
  have hx21_m6 : m6.getReg .x21 = BitVec.ofNat 64 lay.sb := (hrm6 .x21).trans ((hrm5 .x21).trans hx21_m4)
  have hmem_m6_s0 : MemExcept s0 m6 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) := by
    have hm2_ex : MemExcept m1 m2 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hnot => hfr_m2 a ha (fun heq => hnot (Or.inr (Or.inr (Or.inl heq))))
    have hm3_ex : MemExcept m2 m3 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hnot => hfr_m3 a ha (fun heq => hnot (Or.inr (Or.inr (Or.inr heq))))
    have hm5_ex : MemExcept m4 m5 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hnot => hfr_m5 a ha (fun heq => hnot (Or.inl heq))
    have hm6_ex : MemExcept m5 m6 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hnot => hfr_m6 a ha (fun heq => hnot (Or.inr (Or.inl heq)))
    exact ((((MemExcept.of_mem_eq (hmm1.trans hmm0) _).trans hm2_ex).trans hm3_ex).trans (MemExcept.of_mem_eq hmm4 _)).trans (hm5_ex.trans hm6_ex)
  have h96_m6 : rdW m6 (lay.sb + 96) = BitVec.ofNat 64 inL := by
    rw [hfr_m6 _ (by omega) (by omega), hwr_m5, (hrm4 .x13 (by decide)).trans ((hrm3 .x13).trans ((hrm2 .x13).trans ((hrm1 .x13 (by decide)).trans ((hrm0 .x13).trans hx13))))]
  have h104_m6 : rdW m6 (lay.sb + 104) = BitVec.ofNat 64 outL := by
    rw [hwr_m6, (hrm5 .x14).trans ((hrm4 .x14 (by decide)).trans ((hrm3 .x14).trans ((hrm2 .x14).trans ((hrm1 .x14 (by decide)).trans ((hrm0 .x14).trans hx14)))))]
  have h112_m6 : rdW m6 (lay.sb + 112) = BitVec.ofNat 64 lay.inBase := by
    rw [hfr_m6 _ (by omega) (by omega), hfr_m5 _ (by omega) (by omega), rdW_of_mem_eq hmm4,
        hfr_m3 _ (by omega) (by omega), hwr_m2, (hrm1 .x10 (by decide)).trans ((hrm0 .x10).trans hx10)]
  have h120_m6 : rdW m6 (lay.sb + 120) = BitVec.ofNat 64 lay.outBase := by
    rw [hfr_m6 _ (by omega) (by omega), hfr_m5 _ (by omega) (by omega), rdW_of_mem_eq hmm4,
        hwr_m3, (hrm2 .x11).trans ((hrm1 .x11 (by decide)).trans ((hrm0 .x11).trans hx11))]
  -- 1828..1844: initialize all 12 FPRegs
  obtain ⟨r1, rr1, hpcr1, hmr1, hx9_r1, hrr1⟩ := step_li_nat_ex (regions := regions) (idx := 1828) (rd := .x9) (rd_nat := FP_L_W)
    (by omega) hpcm6 dec_1828 (by decide) (by decide) (by decide)
  obtain ⟨r2, rr2, hpcr2, hmr2, hx18_r2, hrr2⟩ := step_li_nat_ex (regions := regions) (idx := 1829) (rd := .x18) (rd_nat := 8 * FP_L_W)
    (by omega) hpcr1 dec_1829 (by decide) (by decide) (by decide)
  obtain ⟨r3, rr3, hpcr3, hmr3, hx22_r3, hrr3⟩ := step_addi_nat_ex (regions := regions) (idx := 1830) (rd := .x22) (off := 256)
    (by omega) hpcr2 dec_1830 ((hrr2 .x21 (by decide)).trans ((hrr1 .x21 (by decide)).trans hx21_m6)) (by decide) (by decide) (by decide)
  obtain ⟨r4, rr4, hpcr4, hmr4, hx5_r4, hrr4⟩ := step_li_nat_ex (regions := regions) (idx := 1831) (rd := .x5) (rd_nat := 21)
    (by omega) hpcr3 dec_1831 (by decide) (by decide) (by decide)
  have hx18_r4 : r4.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) := (hrr4 .x18 (by decide)).trans ((hrr3 .x18 (by decide)).trans hx18_r2)
  obtain ⟨r5, rr5, hpcr5, hmr5, hx5_r5, hrr5⟩ := step_mul_nat_ex (regions := regions) (idx := 1832) (rd := .x5)
    (by omega) hpcr4 dec_1832 hx5_r4 hx18_r4 (by decide)
  obtain ⟨r6, rr6, hpcr6, hmr6, hx19_r6, hrr6⟩ := step_add_nat_ex (regions := regions) (idx := 1833) (rd := .x19)
    (by omega) hpcr5 dec_1833 ((hrr5 .x22 (by decide)).trans ((hrr4 .x22 (by decide)).trans hx22_r3)) hx5_r5 (by decide)
  obtain ⟨r7, rr7, hpcr7, hmr7, hx6_r7, hrr7⟩ := step_li_nat_ex (regions := regions) (idx := 1834) (rd := .x6) (rd_nat := 8 * FP_L_B)
    (by omega) hpcr6 dec_1834 (by decide) (by decide) (by decide)
  have hx8_r7 : r7.getReg .x8 = BitVec.ofNat 64 k :=
    (hrr7 .x8 (by decide)).trans ((hrr6 .x8 (by decide)).trans ((hrr5 .x8 (by decide)).trans ((hrr4 .x8 (by decide)).trans
      ((hrr3 .x8 (by decide)).trans ((hrr2 .x8 (by decide)).trans ((hrr1 .x8 (by decide)).trans hx8_m6))))))
  obtain ⟨r8, rr8, hpcr8, hmr8, hx27_r8, hrr8⟩ := step_mul_nat_ex (regions := regions) (idx := 1835) (rd := .x27)
    (by omega) hpcr7 dec_1835 hx8_r7 hx6_r7 (by decide)
  obtain ⟨r9, rr9, hpcr9, hmr9, hx7_r9, hrr9⟩ := step_mul_nat_ex (regions := regions) (idx := 1836) (rd := .x7)
    (by omega) hpcr8 dec_1836 ((hrr8 .x8 (by decide)).trans hx8_r7) hx27_r8 (by decide)
  obtain ⟨r10, rr10, hpcr10, hmr10, hx20_r10, hrr10⟩ := step_add_nat_ex (regions := regions) (idx := 1837) (rd := .x20)
    (by omega) hpcr9 dec_1837 ((hrr9 .x19 (by decide)).trans ((hrr8 .x19 (by decide)).trans ((hrr7 .x19 (by decide)).trans hx19_r6))) hx7_r9 (by decide)
  obtain ⟨r11, rr11, hpcr11, hmr11, hx28_r11, hrr11⟩ := step_li_nat_ex (regions := regions) (idx := 1838) (rd := .x28) (rd_nat := 8 * FP_L_BTMP)
    (by omega) hpcr10 dec_1838 (by decide) (by decide) (by decide)
  have hx8_r11 : r11.getReg .x8 = BitVec.ofNat 64 k :=
    (hrr11 .x8 (by decide)).trans ((hrr10 .x8 (by decide)).trans ((hrr9 .x8 (by decide)).trans ((hrr8 .x8 (by decide)).trans hx8_r7)))
  obtain ⟨r12, rr12, hpcr12, hmr12, hx28_r12, hrr12⟩ := step_mul_nat_ex (regions := regions) (idx := 1839) (rd := .x28)
    (by omega) hpcr11 dec_1839 hx8_r11 hx28_r11 (by decide)
  obtain ⟨r13, rr13, hpcr13, hmr13, hx23_r13, hrr13⟩ := step_add_nat_ex (regions := regions) (idx := 1840) (rd := .x23)
    (by omega) hpcr12 dec_1840 ((hrr12 .x20 (by decide)).trans ((hrr11 .x20 (by decide)).trans hx20_r10)) hx28_r12 (by decide)
  have hx18_r13 : r13.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrr13 .x18 (by decide)).trans ((hrr12 .x18 (by decide)).trans ((hrr11 .x18 (by decide)).trans ((hrr10 .x18 (by decide)).trans
      ((hrr9 .x18 (by decide)).trans ((hrr8 .x18 (by decide)).trans ((hrr7 .x18 (by decide)).trans ((hrr6 .x18 (by decide)).trans ((hrr5 .x18 (by decide)).trans hx18_r4))))))))
  obtain ⟨r14, rr14, hpcr14, hmr14, hx29_r14, hrr14⟩ := step_mul_nat_ex (regions := regions) (idx := 1841) (rd := .x29)
    (by omega) hpcr13 dec_1841 ((hrr13 .x8 (by decide)).trans ((hrr12 .x8 (by decide)).trans hx8_r11)) hx18_r13 (by decide)
  obtain ⟨r15, rr15, hpcr15, hmr15, hx24_r15, hrr15⟩ := step_add_nat_ex (regions := regions) (idx := 1842) (rd := .x24)
    (by omega) hpcr14 dec_1842 ((hrr14 .x23 (by decide)).trans hx23_r13) hx29_r14 (by decide)
  obtain ⟨r16, rr16, hpcr16, hmr16, hx25_r16, hrr16⟩ := step_add_nat_ex (regions := regions) (idx := 1843) (rd := .x25)
    (by omega) hpcr15 dec_1843 hx24_r15 ((hrr15 .x29 (by decide)).trans hx29_r14) (by decide)
  obtain ⟨r17, rr17, hpcr17, hmr17, hx26_r17, hrr17⟩ := step_add_nat_ex (regions := regions) (idx := 1844) (rd := .x26)
    (by omega) hpcr16 dec_1844 hx25_r16 ((hrr16 .x29 (by decide)).trans ((hrr15 .x29 (by decide)).trans hx29_r14)) (by decide)
  have hmr17_m6 : r17.mem = m6.mem :=
    hmr17.trans (hmr16.trans (hmr15.trans (hmr14.trans (hmr13.trans (hmr12.trans (hmr11.trans (hmr10.trans
      (hmr9.trans (hmr8.trans (hmr7.trans (hmr6.trans (hmr5.trans (hmr4.trans (hmr3.trans (hmr2.trans hmr1)))))))))))))))
  have hregs_r17 : FPRegs lay r17 := {
    hx8 := (hrr17 .x8 (by decide)).trans ((hrr16 .x8 (by decide)).trans ((hrr15 .x8 (by decide)).trans ((hrr14 .x8 (by decide)).trans ((hrr13 .x8 (by decide)).trans ((hrr12 .x8 (by decide)).trans hx8_r11)))))
    hx9 := (hrr17 .x9 (by decide)).trans ((hrr16 .x9 (by decide)).trans ((hrr15 .x9 (by decide)).trans ((hrr14 .x9 (by decide)).trans ((hrr13 .x9 (by decide)).trans ((hrr12 .x9 (by decide)).trans ((hrr11 .x9 (by decide)).trans ((hrr10 .x9 (by decide)).trans ((hrr9 .x9 (by decide)).trans ((hrr8 .x9 (by decide)).trans ((hrr7 .x9 (by decide)).trans ((hrr6 .x9 (by decide)).trans ((hrr5 .x9 (by decide)).trans ((hrr4 .x9 (by decide)).trans ((hrr3 .x9 (by decide)).trans ((hrr2 .x9 (by decide)).trans hx9_r1)))))))))))))))
    hx18 := (hrr17 .x18 (by decide)).trans ((hrr16 .x18 (by decide)).trans ((hrr15 .x18 (by decide)).trans ((hrr14 .x18 (by decide)).trans hx18_r13)))
    hx19 := ((hrr17 .x19 (by decide)).trans ((hrr16 .x19 (by decide)).trans ((hrr15 .x19 (by decide)).trans ((hrr14 .x19 (by decide)).trans ((hrr13 .x19 (by decide)).trans ((hrr12 .x19 (by decide)).trans ((hrr11 .x19 (by decide)).trans ((hrr10 .x19 (by decide)).trans ((hrr9 .x19 (by decide)).trans ((hrr8 .x19 (by decide)).trans ((hrr7 .x19 (by decide)).trans hx19_r6))))))))))).trans (by congr 1)
    hx20 := ((hrr17 .x20 (by decide)).trans ((hrr16 .x20 (by decide)).trans ((hrr15 .x20 (by decide)).trans ((hrr14 .x20 (by decide)).trans ((hrr13 .x20 (by decide)).trans ((hrr12 .x20 (by decide)).trans ((hrr11 .x20 (by decide)).trans hx20_r10))))))).trans (by congr 1; simp only [FPLayout.btmpBase, FPLayout.bBase, FPLayout.bStride, FPLayout.tb]; ring)
    hx21 := (hrr17 .x21 (by decide)).trans ((hrr16 .x21 (by decide)).trans ((hrr15 .x21 (by decide)).trans ((hrr14 .x21 (by decide)).trans ((hrr13 .x21 (by decide)).trans ((hrr12 .x21 (by decide)).trans ((hrr11 .x21 (by decide)).trans ((hrr10 .x21 (by decide)).trans ((hrr9 .x21 (by decide)).trans ((hrr8 .x21 (by decide)).trans ((hrr7 .x21 (by decide)).trans ((hrr6 .x21 (by decide)).trans ((hrr5 .x21 (by decide)).trans ((hrr4 .x21 (by decide)).trans ((hrr3 .x21 (by decide)).trans ((hrr2 .x21 (by decide)).trans ((hrr1 .x21 (by decide)).trans hx21_m6))))))))))))))))
    hx22 := ((hrr17 .x22 (by decide)).trans ((hrr16 .x22 (by decide)).trans ((hrr15 .x22 (by decide)).trans ((hrr14 .x22 (by decide)).trans ((hrr13 .x22 (by decide)).trans ((hrr12 .x22 (by decide)).trans ((hrr11 .x22 (by decide)).trans ((hrr10 .x22 (by decide)).trans ((hrr9 .x22 (by decide)).trans ((hrr8 .x22 (by decide)).trans ((hrr7 .x22 (by decide)).trans ((hrr6 .x22 (by decide)).trans ((hrr5 .x22 (by decide)).trans ((hrr4 .x22 (by decide)).trans hx22_r3)))))))))))))).trans (by congr 1)
    hx23 := ((hrr17 .x23 (by decide)).trans ((hrr16 .x23 (by decide)).trans ((hrr15 .x23 (by decide)).trans ((hrr14 .x23 (by decide)).trans hx23_r13)))).trans (by congr 1; simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.bStride, FPLayout.tb]; ring)
    hx24 := ((hrr17 .x24 (by decide)).trans ((hrr16 .x24 (by decide)).trans hx24_r15)).trans (by congr 1; simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.bStride, FPLayout.tb]; ring)
    hx25 := ((hrr17 .x25 (by decide)).trans hx25_r16).trans (by congr 1; simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.bStride, FPLayout.tb]; ring)
    hx26 := hx26_r17.trans (by congr 1; simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.bStride, FPLayout.tb]; ring)
    hx27 := ((hrr17 .x27 (by decide)).trans ((hrr16 .x27 (by decide)).trans ((hrr15 .x27 (by decide)).trans ((hrr14 .x27 (by decide)).trans ((hrr13 .x27 (by decide)).trans ((hrr12 .x27 (by decide)).trans ((hrr11 .x27 (by decide)).trans ((hrr10 .x27 (by decide)).trans ((hrr9 .x27 (by decide)).trans hx27_r8))))))))).trans (by congr 1; simp only [FPLayout.bStride]; ring) }
  -- 1845..1851: bi_set_i64(slot 20, 1, FP_L_W); sb + 64 := 0
  obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ := step_taddr_ex (lay := lay) (idx := 1845) (slot := 20)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpcr17 hregs_r17.hx18 hregs_r17.hx22 dec_1845 dec_1846 dec_1847
  obtain ⟨t2, rt2, hpct2, hmt2, hx11_t2, hrt2⟩ := step_li_nat_ex (regions := regions) (idx := 1848) (rd := .x11) (rd_nat := 1)
    (by omega) hpct1 dec_1848 (by decide) (by decide) (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx12_t3, hrt3⟩ := step_addi_nat_ex (regions := regions) (idx := 1849) (rd := .x12) (off := 0)
    (by omega) hpct2 dec_1849 ((hrt2 .x9 (by decide)).trans ((hrt1 .x9 (by decide)).trans hregs_r17.hx9)) (by decide) (by decide) (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx1_t4, hrt4⟩ := step_jal_ex (regions := regions) (s := t3)
    (idx := 1850) (target := lbl_bi_set_i64) (by omega) hpct3 dec_1850
    (pc_jal_bwd (off := 2090188) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64])) (by decide)
  have hmt4_m6 : t4.mem = m6.mem := (hmt4.trans (hmt3.trans (hmt2.trans hmt1))).trans hmr17_m6
  have hregs_t4 : FPRegs lay t4 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrt4 r hne.2.2.2).trans ((hrt3 r hne.2.2.1).trans ((hrt2 r hne.2.1).trans (hrt1 r hne.1)))) hregs_r17
  obtain ⟨t5, rt5, hpct5, hreg_t5, hmem_t5, hset_t5⟩ := run_bi_set_i64 (regions := regions) (s := t4)
    (dst := lay.slot 20) (L := FP_L_W) (ret := 1851) (val := BitVec.ofNat 64 1)
    hslot20_ok hW_pos (by omega) (by omega) hpct4 hx1_t4
    ((hrt4 .x10 (by decide)).trans ((hrt3 .x10 (by decide)).trans ((hrt2 .x10 (by decide)).trans hx10_t1)))
    ((hrt4 .x11 (by decide)).trans ((hrt3 .x11 (by decide)).trans hx11_t2))
    (by rw [(hrt4 .x12 (by decide)).trans hx12_t3, Nat.add_zero])
  have hregs_t5 : FPRegs lay t5 := FPRegs.of_leaf hreg_t5 hregs_t4
  have htone_t5 : getS t5 (lay.slot 20) FP_L_W = 1 := by rw [hset_t5]; decide
  obtain ⟨t6, rt6, hpct6, hwr_t6, hfr_t6, hrt6⟩ := step_sd_ex (regions := regions) (s := t5)
    (idx := 1851) (addr := lay.sb + 64) (by omega) hpct5 dec_1851
    (by rw [hregs_t5.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  have hmem_t6_m6 : MemExcept m6 t6 (fun a => a = lay.sb + 64 ∨ InRange a (lay.slot 20) (lay.slot 20 + 8 * FP_L_W)) :=
    ((MemExcept.of_mem_eq hmt4_m6 _).trans ((MemExcept.of_memOnlyIn_range hmem_t5).mono fun _ h => Or.inr h)).trans
      (fun a ha hnot => hfr_t6 a ha (fun heq => hnot (Or.inl heq)))
  have hmem_t6_s0 : MemExcept s0 t6 (fun a => a = lay.sb + 64 ∨ a = lay.sb + 96 ∨ a = lay.sb + 104 ∨
      a = lay.sb + 112 ∨ a = lay.sb + 120 ∨ InRange a (lay.slot 20) (lay.slot 20 + 8 * FP_L_W)) :=
    (hmem_m6_s0.mono fun _ h => by rcases h with h|h|h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))).trans
      (hmem_t6_m6.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hr_m : GuardedRunsLe regions s0 m6 7 7 :=
    (((((((GuardedRunsLe.of_exact rm0).thenDo (GuardedRunsLe.of_exact rm1)).thenDo (GuardedRunsLe.of_exact rm2)).thenDo
      (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo
      (GuardedRunsLe.of_exact rm6)).mono (by decide) (by decide)
  have hr_reg1 : GuardedRunsLe regions m6 r9 14 14 :=
    (((((((((GuardedRunsLe.of_exact rr1).thenDo (GuardedRunsLe.of_exact rr2)).thenDo (GuardedRunsLe.of_exact rr3)).thenDo
      (GuardedRunsLe.of_exact rr4)).thenDo (GuardedRunsLe.of_exact rr5)).thenDo (GuardedRunsLe.of_exact rr6)).thenDo
      (GuardedRunsLe.of_exact rr7)).thenDo (GuardedRunsLe.of_exact rr8)).thenDo (GuardedRunsLe.of_exact rr9)).mono (by decide) (by decide)
  have hr_reg2 : GuardedRunsLe regions r9 r17 12 12 :=
    ((((((((GuardedRunsLe.of_exact rr10).thenDo (GuardedRunsLe.of_exact rr11)).thenDo (GuardedRunsLe.of_exact rr12)).thenDo
      (GuardedRunsLe.of_exact rr13)).thenDo (GuardedRunsLe.of_exact rr14)).thenDo (GuardedRunsLe.of_exact rr15)).thenDo
      (GuardedRunsLe.of_exact rr16)).thenDo (GuardedRunsLe.of_exact rr17)).mono (by decide) (by decide)
  have hr_t : GuardedRunsLe regions r17 t4 9 9 :=
    (((rt1.thenDo (GuardedRunsLe.of_exact rt2)).thenDo (GuardedRunsLe.of_exact rt3)).thenDo (GuardedRunsLe.of_exact rt4)).mono (by decide) (by decide)
  refine ⟨t6, ((((hr_m.thenDo hr_reg1).thenDo hr_reg2).thenDo hr_t).thenDo (rt5.thenDo (GuardedRunsLe.of_exact rt6))).mono (by omega) (by omega),
    hpct6, FPRegs.of_sregs (fun r _ => hrt6 r) hregs_t5, hmem_t6_s0,
    by rw [hwr_t6, getReg_x0],
    by rw [hmem_t6_m6 _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h96_m6],
    by rw [hmem_t6_m6 _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h104_m6],
    by rw [hmem_t6_m6 _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h112_m6],
    by rw [hmem_t6_m6 _ (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h120_m6],
    by rw [getS_congr (s := t5) (s' := t6) (fun w hw => hfr_t6 _ (by have := hslot20_ok.lt_pow64; omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega)), htone_t5]⟩

/-- **Complete End-to-End Verified Fixed-Point Exact SVP Execution (`0, 1822..1980 -> ECALL`):**
Handles BOTH `k = 1` (outputs `B0[0][0]`) and `2 ≤ k ≤ FP_N` (runs `fplll_run`, then `fp_enum_block 0 k`,
then reconstructs the exact fixed-point SVP vector `v = ∑ bestX[t] * Bf[t]` into `outBase`). -/
theorem run_fpsvp_main {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (p : FPParams) (aBound : Nat → Nat)
    (B0 : Fin k → Fin k → Int) {s0 : State} {maxSwaps : Nat}
    (hk_q : k ≤ FP_MAX_Q)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p.M_sq_0)
    (hphi0 : 2 ≤ k → (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat B0) < (p.d_swap_den : Int) ^ maxSwaps)
    (hout_k1 : k = 1 → -(2 ^ (64 * outL - 1) : Int) ≤ B0 ⟨0, by have := elay.hk1; omega⟩ ⟨0, by have := elay.hk1; omega⟩ ∧
      B0 ⟨0, by have := elay.hk1; omega⟩ ⟨0, by have := elay.hk1; omega⟩ < 2 ^ (64 * outL - 1))
    (harith_of : ∀ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      2 ≤ k → SameRowLat Bf B0 → FPCholeskyInv Bf MUf Df k FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ Bf r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ Bf r hr ≤ p.S1 ^ 2) →
      FPEnumArithOk MUf Df 0 k aBound)
    (hrec_fit : ∀ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (bestX : Nat → Int),
      2 ≤ k → SameRowLat Bf B0 → FPCholeskyInv Bf MUf Df k FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ Bf r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ Bf r hr ≤ p.S1 ^ 2) →
      (∃ t < k, bestX t ≠ 0) →
      (∀ y : Nat → Int, (∃ t < k, y t ≠ 0) → fpRho FP_P MUf Df 0 k bestX ≤ fpRho FP_P MUf Df 0 k y) →
      (∀ t < k, -(2 ^ 62 : Int) ≤ bestX t ∧ bestX t < 2 ^ 62) ∧
      (∀ c (hc : c < k), ∀ t (ht : t < k), |bestX t * Bf ⟨t, ht⟩ ⟨c, hc⟩| < 2 ^ (64 * FP_L_W - 1)) ∧
      (∀ c (hc : c < k), ∀ m ≤ k, |∑ u ∈ Finset.range m, if hu : u < k then bestX u * Bf ⟨u, hu⟩ ⟨c, hc⟩ else 0| < 2 ^ (64 * FP_L_W - 1)) ∧
      (∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ (∑ u : Fin k, bestX u.val * Bf u c) ∧
        (∑ u : Fin k, bestX u.val * Bf u c) < 2 ^ (64 * outL - 1)))
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 elay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 elay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 elay.sb)
    (hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (elay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int) (bestX : Nat → Int),
      GuardedRunsLe regions s0 sf (cyFPSVPMain aBound k inL outL (2 * maxSwaps + k))
        (cyFPSVPMain aBound k inL outL (2 * maxSwaps + k)) ∧
      fetch image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧
      sf.getReg .x10 = 0#64 ∧
      SameRowLat Bf B0 ∧
      (∃ t < k, bestX t ≠ 0) ∧
      (k = 1 → bestX 0 = 1) ∧
      (2 ≤ k → ∃ (MUf : Nat → Nat → Int) (Df : Nat → Int),
        FPCholeskyInv Bf MUf Df k FP_P p.alpha ∧
        (∀ r (hr : r < k), gsSqQ Bf r hr ≤ p.M_sq_0) ∧
        (∀ y : Nat → Int, (∃ t < k, y t ≠ 0) → fpRho FP_P MUf Df 0 k bestX ≤ fpRho FP_P MUf Df 0 k y)) ∧
      (∀ c (hc : c < k), getS sf (elay.outBase + 8 * (c * outL)) outL = ∑ u : Fin k, bestX u.val * Bf u ⟨c, hc⟩) := by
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
    sv_prologue elay.toFPLayout p hpc hx10 hx11 hx12 hx13 hx14 hx15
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
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hru2 r hne5) hregs_u1
  -- Merge k = 1 and k ≥ 2 into vH at lbl_sv_halt (1978)
  have hto_halt : ∃ (vH : State) (Bf : Fin k → Fin k → Int) (bestX : Nat → Int),
      GuardedRunsLe regions u2 vH
        ((3 + cyFPLLL k (2 * maxSwaps + k)) + (3 + cyEnBlock aBound k) + 1 +
          (k * cyRecC k outL + 2) + (20 + (7 + 9 * max FP_L_B outL)))
        ((3 + cyFPLLL k (2 * maxSwaps + k)) + (3 + cyEnBlock aBound k) + 1 +
          (k * cyRecC k outL + 2) + (20 + (7 + 9 * max FP_L_B outL))) ∧
      vH.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sv_halt) ∧
      SameRowLat Bf B0 ∧
      (∃ t < k, bestX t ≠ 0) ∧
      (k = 1 → bestX 0 = 1) ∧
      (2 ≤ k → ∃ (MUf : Nat → Nat → Int) (Df : Nat → Int),
        FPCholeskyInv Bf MUf Df k FP_P p.alpha ∧
        (∀ r (hr : r < k), gsSqQ Bf r hr ≤ p.M_sq_0) ∧
        (∀ y : Nat → Int, (∃ t < k, y t ≠ 0) → fpRho FP_P MUf Df 0 k bestX ≤ fpRho FP_P MUf Df 0 k y)) ∧
      (∀ c (hc : c < k), getS vH (elay.outBase + 8 * (c * outL)) outL = ∑ u : Fin k, bestX u.val * Bf u ⟨c, hc⟩) := by
    by_cases hk2 : 2 ≤ k
    · -- k ≥ 2: 1883 BGE not taken -> 1884 JAL fplll_run -> 1885..1887 JAL fp_enum_block -> 1888 SD -> sv_rec_c
      obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 1883) (target := 1884) (by omega) hpcu2 dec_1883
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_u2, hx8_u2, bv64_bge_false_of_lt (i := 1) (L := k) (by omega) hk_lt63, hpcu2, pc_add4]; rfl)
      obtain ⟨u4, ru4, hpcu4, hmu4, hx1_u4, hru4⟩ := step_jal_ex (regions := regions) (s := u3)
        (idx := 1884) (target := lbl_fplll_run) (by omega) hpcu3 dec_1884
        (pc_jal_bwd (off := 2093484) (by decide) (by decide) (by omega) (by simp [lbl_fplll_run])) (by decide)
      have hmu4_u1 : u4.mem = u1.mem := hmu4.trans (hmu3.trans hmu2)
      have hregs_u4 : FPRegs elay.toFPLayout u4 :=
        FPRegs.of_sregs (fun r hr => by
          have hne1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hru4 r hne1).trans (hru3 r)) hregs_u2
      obtain ⟨v1, Bf, MUf, Df, rv1, hpcv1, hregs_v1, hmem_v1, hlatf, hinvf, hgsf, hrowsf, htonef, hBf, hDf, hMUf⟩ :=
        run_fplll_run elay.toFPLayout p B0 (maxSwaps := maxSwaps) (ret := 1885) hk2 (by omega) hdet0 hrows0 (hphi0 hk2)
          hpcu4 hx1_u4 hregs_u4
          (by rw [getS_of_mem_eq hmu4_u1]; exact htone_u1)
          (fun r c hr hc => by rw [getS_of_mem_eq hmu4_u1]; exact hB0_u1 r c hr hc)
      -- 1885..1887: x10 := 0; x11 := k; JAL fp_enum_block (ret := 1888)
      obtain ⟨v2, rv2, hpcv2, hmv2, hx10_v2, hrv2⟩ := step_li_nat_ex (regions := regions) (idx := 1885) (rd := .x10) (rd_nat := 0)
        (by omega) hpcv1 dec_1885 (by decide) (by decide) (by decide)
      obtain ⟨v3, rv3, hpcv3, hmv3, hx11_v3, hrv3⟩ := step_addi_nat_ex (regions := regions) (idx := 1886) (rd := .x11) (off := 0)
        (by omega) hpcv2 dec_1886 ((hrv2 .x8 (by decide)).trans hregs_v1.hx8) (by decide) (by decide) (by decide)
      obtain ⟨v4, rv4, hpcv4, hmv4, hx1_v4, hrv4⟩ := step_jal_ex (regions := regions) (s := v3)
        (idx := 1887) (target := lbl_fp_enum_block) (by omega) hpcv3 dec_1887
        (pc_jal_bwd (off := 2094888) (by decide) (by decide) (by omega) (by simp [lbl_fp_enum_block])) (by decide)
      have hmv4_v1 : v4.mem = v1.mem := hmv4.trans (hmv3.trans hmv2)
      have hregs_v4 : FPRegs elay.toFPLayout v4 :=
        FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrv4 r hne.2.2).trans ((hrv3 r hne.2.1).trans (hrv2 r hne.1))) hregs_v1
      have harith := harith_of Bf MUf Df hk2 hlatf hinvf hgsf hrowsf
      obtain ⟨v5, bestX, rv5, hpcv5, hregs_v5, hmem_v5, hptrs_v5, hbx_v5, hnz_bx, hmin_bx⟩ :=
        run_fp_enum_block elay MUf Df (a := 0) (b := k) (ret := 1888) (aBound := aBound) le_rfl (by omega) harith
          hpcv4 hregs_v4 hx1_v4
          ((hrv4 .x10 (by decide)).trans ((hrv3 .x10 (by decide)).trans hx10_v2))
          (by rw [(hrv4 .x11 (by decide)).trans hx11_v3, Nat.add_zero])
          (by rw [getS_of_mem_eq hmv4_v1]; exact htonef)
          (fun j hj => by rw [getS_of_mem_eq hmv4_v1]; simpa using hDf j (by omega))
          (fun i j hi hij => by rw [getS_of_mem_eq hmv4_v1]; simpa using hMUf i j (by omega) hij)
      -- 1888: SD x0 64(x21)
      obtain ⟨v6, rv6, hpcv6, hwr_v6, hfr_v6, hrv6⟩ := step_sd_ex (regions := regions) (s := v5)
        (idx := 1888) (addr := elay.sb + 64) (by omega) hpcv5 dec_1888
        (by rw [hregs_v5.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        hs64w.1 hs64w.2.1 hs64w.2.2
      have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
          FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hnot_lll_hdr : ∀ off, (off = 104 ∨ off = 120) → ¬FPLLLMod elay.toFPLayout (elay.sb + off) := fun off hoff h => by
        unfold FPLLLMod FPCholMod FPCholLoopMod FPGramMod FPGramLoopMod MulsHdr SdivHdr InRange at h
        simp only [FPLayout.bBase, FPLayout.tb, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h
        rcases hoff with rfl | rfl <;> (
          rcases h with h|h|h|h|h
          · omega
          · omega
          · omega
          · rcases h with h|h
            · omega
            · rcases h with h|h|h|h|h|h|h|h
              · rcases h with h|h
                · omega
                · rcases h with h|h|h|h|h|h
                  · omega
                  · omega
                  · omega
                  · rcases h with h|h|h|h <;> omega
                  · omega
                  · omega
              · omega
              · omega
              · omega
              · omega
              · rcases h with h|h|h <;> omega
              · omega
              · omega
          · omega)
      have h104_v1 : rdW v1 (elay.sb + 104) = BitVec.ofNat 64 outL := by
        rw [hmem_v1 _ (by omega) (hnot_lll_hdr 104 (Or.inl rfl)), rdW_of_mem_eq hmu4_u1, h104_u1]
      have h120_v1 : rdW v1 (elay.sb + 120) = BitVec.ofNat 64 elay.outBase := by
        rw [hmem_v1 _ (by omega) (hnot_lll_hdr 120 (Or.inr rfl)), rdW_of_mem_eq hmu4_u1, h120_u1]
      have hnot_en_hdr : ∀ off, (off = 104 ∨ off = 120) → ¬EnumAllMod elay (elay.sb + off) := fun off hoff h => by
        unfold EnumAllMod EnumScratchMod InRange at h
        simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
        rcases hoff with rfl | rfl <;> (rcases h with (h|h|h|h)|h|h <;> omega)
      have hrec_b := hrec_fit Bf MUf Df bestX hk2 hlatf hinvf hgsf hrowsf (by simpa using hnz_bx) (by simpa using hmin_bx)
      have hB_v5 : ∀ u j (hu : u < k) (hj : j < k), getS v5 (elay.bAddr u j) FP_L_B = Bf ⟨u, hu⟩ ⟨j, hj⟩ := fun u j hu hj => by
        have hlt_eb : elay.bAddr u j + 8 * FP_L_B ≤ elay.eb := by
          have h1 : (u + 1) * elay.bStride ≤ k * elay.bStride := Nat.mul_le_mul_right _ hu
          have h2 : (j + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hj
          have h3 : elay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
          rw [Nat.add_mul, one_mul] at h1 h2
          simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
            FPLayout.dBase, FPLayout.btmpBase, FPLayout.bAddr]; omega
        rw [hmem_v5.getS_eq (elay.bAddr_ok hu hj).lt_pow64 (fun w hw h => by
          unfold EnumAllMod EnumScratchMod InRange at h
          simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.slot, FPLayout.tb] at h hlt_eb ⊢
          rcases h with (h|h|h|h)|h|h <;> omega), getS_of_mem_eq hmv4_v1, hBf u j hu hj]
      obtain ⟨vH, rvH, hpcH, _, houtH⟩ := sv_rec_c_loop elay p Bf bestX hk_q hrec_b.1 hrec_b.2.1 hrec_b.2.2.1 hrec_b.2.2.2
        k 0 v6 (by omega) hpcv6 (FPRegs.of_sregs (fun r _ => hrv6 r) hregs_v5)
        (by rw [hwr_v6, getReg_x0])
        (by rw [hfr_v6 _ (by omega) (by omega), hmem_v5 _ (by omega) (hnot_en_hdr 104 (Or.inl rfl)), rdW_of_mem_eq hmv4_v1, h104_v1])
        (by rw [hfr_v6 _ (by omega) (by omega), hmem_v5 _ (by omega) (hnot_en_hdr 120 (Or.inr rfl)), rdW_of_mem_eq hmv4_v1, h120_v1])
        (by rw [hfr_v6 _ (by omega) (by omega), hptrs_v5.heb])
        (by rw [hfr_v6 _ (by have := elay.ehdr_ok.lt_pow64; omega) (by simp only [FPLayout.slot, FPLayout.tb] at hge_eb; omega), hptrs_v5.hpbx])
        (fun u hu => by rw [hfr_v6 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega)
          (by simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot, FPLayout.tb] at hge_eb ⊢; omega), hbx_v5 u (by omega)])
        (fun u j hu hj => by rw [getS_congr (s := v5) (s' := v6) (fun w hw =>
          hfr_v6 _ (by have := (elay.bAddr_ok hu hj).lt_pow64; omega) (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)), hB_v5 u j hu hj])
        (fun t ht => by omega)
      have hrun_k2 := ((((GuardedRunsLe.of_exact ru3).thenDo (GuardedRunsLe.of_exact ru4)).thenDo rv1).thenDo
        ((((GuardedRunsLe.of_exact rv2).thenDo (GuardedRunsLe.of_exact rv3)).thenDo (GuardedRunsLe.of_exact rv4)).thenDo rv5)).thenDo
        ((GuardedRunsLe.of_exact rv6).thenDo rvH)
      exact ⟨vH, Bf, bestX, hrun_k2.mono (by simp only [Nat.sub_zero]; omega) (by simp only [Nat.sub_zero]; omega),
        hpcH, hlatf, by simpa using hnz_bx, fun hk1' => by omega, fun _ => ⟨MUf, Df, hinvf, hgsf, by simpa using hmin_bx⟩, houtH⟩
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
  exact ⟨sf, Bf, bestX, hr_all.mono (by unfold cyFPSVPMain; omega) (by unfold cyFPSVPMain; omega),
    hfetch, (hrz2 .x5 (by decide)).trans hx5_z1, hx10_sf, hlatf, hnzf, hk1_bx, hminf,
    fun c hc => by rw [getS_of_mem_eq (hmsf.trans hmz1)]; exact houtH c hc⟩

end HermiteSVP.Gen
