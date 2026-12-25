import Submission.GenFPLLLSteps

section _mod_Submission_GenFPEnumSteps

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

end _mod_Submission_GenFPEnumSteps

section _mod_Submission_GenFPEnumFresh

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
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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

end _mod_Submission_GenFPEnumFresh
