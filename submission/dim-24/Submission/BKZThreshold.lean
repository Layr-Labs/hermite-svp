import Submission.BKZFetch
import Submission.BigIntLeaf2
import Submission.FPHelpers

/-! Exact trace of the BKZ acceptance test, instructions 2401--2419.
Only the two seven-word temporary buffers are modified. -/
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem bkz_unsigned_as_signed {s : State} {p v : Nat}
    (hv : getU s p 7 = v) (hf : v < 2 ^ 447) :
    getS s p 7 = (v : Int) := by
  unfold getS
  rw [hv, if_pos (by simpa using hf)]

theorem run_bkz_threshold {regions : MemoryRegions} {s : State}
    {tb sb ctrl eb db a R D : Nat}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2401))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 ctrl)
    (h9 : s.getReg .x9 = 7#64)
    (h18 : s.getReg .x18 = 56#64)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 db)
    (hp1 : BufOk regions (tb+784) 7 true)
    (hp2 : BufOk regions (tb+840) 7 true)
    (hrp : BufOk regions (eb+3000) 7 false)
    (hdp : BufOk regions (db+a*56) 7 false)
    (hheader : BufOk regions (sb+240) 1 false)
    (hctrl : BufOk regions (ctrl+24) 1 false)
    (heb : rdW s (sb+240) = BitVec.ofNat 64 eb)
    (ha : rdW s (ctrl+24) = BitVec.ofNat 64 a)
    (hrem : getU s (eb+3000) 7 = R)
    (hdiag : getU s (db+a*56) 7 = D)
    (hfitR : 1000*R < 2^447) (hfitD : 999*D < 2^447)
    (hdisjR : tb+896 ≤ eb+3000)
    (hdisjD : tb+896 ≤ db+a*56)
    (hdisjCtrl : tb+896 ≤ ctrl+24) :
    ∃ sf : State, GuardedRunsLe regions s sf 322 322 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (if 1000*R < 999*D then 2420 else 2511)) ∧
      MemOnlyIn s sf (tb+784) (tb+896) ∧
      (∀ r, IsSReg r ∨ r = .x2 → sf.getReg r = s.getReg r) := by
  have hwhead := hheader.word (i := 0) (by decide)
  have hwctrl := hctrl.word (i := 0) (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at hwhead hwctrl
  have hltC := hctrl.lt_pow64
  have hltD := hdp.lt_pow64
  have hltR := hrp.lt_pow64
  have hltP1 := hp1.lt_pow64
  have hltP2 := hp2.lt_pow64
  obtain ⟨s2401, r2401, hp2401, hm2401, hx2401, hr2401⟩ := step_alu_ex (regions := regions) (s := s) (idx := 2401) (rd := .x10) (val := BitVec.ofNat 64 (tb+784)) (by decide) hpc dec_2401 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [h22]; exact congrArg (fun v => (s.setReg .x10 v).setPC (s.pc+4)) (bv64_add_sext12_nat (a := tb) (off := 784) (by decide))) (by decide)
  obtain ⟨s2402, r2402, hp2402, hm2402, hld2402, hr2402⟩ := step_ld_ex (regions := regions) (s := s2401) (idx := 2402) (addr := sb+240) (by decide) hp2401 dec_2402 (by rw [((hr2401 .x21 (by decide)).trans h21)]; exact bv64_add_sext12_nat (a := sb) (off := 240) (by decide)) hwhead.1 hwhead.2.1 hwhead.2.2 (by decide)
  have hx2402 : s2402.getReg .x11 = BitVec.ofNat 64 eb := by rw [hld2402, rdW_of_mem_eq hm2401, heb]
  obtain ⟨s2403, r2403, hp2403, hm2403, hx2403, hr2403⟩ := step_alu_ex (regions := regions) (s := s2402) (idx := 2403) (rd := .x11) (val := BitVec.ofNat 64 (eb+1500)) (by decide) hp2402 dec_2403 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx2402]; exact congrArg (fun v => (s2402.setReg .x11 v).setPC (s2402.pc+4)) (bv64_add_sext12_nat (a := eb) (off := 1500) (by decide))) (by decide)
  obtain ⟨s2404, r2404, hp2404, hm2404, hx2404, hr2404⟩ := step_alu_ex (regions := regions) (s := s2403) (idx := 2404) (rd := .x11) (val := BitVec.ofNat 64 (eb+3000)) (by decide) hp2403 dec_2404 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx2403]; exact congrArg (fun v => (s2403.setReg .x11 v).setPC (s2403.pc+4)) (bv64_add_sext12_nat (a := eb+1500) (off := 1500) (by decide))) (by decide)
  obtain ⟨s2405, r2405, hp2405, hm2405, hx2405, hr2405⟩ := step_alu_ex (regions := regions) (s := s2404) (idx := 2405) (rd := .x12) (val := BitVec.ofNat 64 (1000)) (by decide) hp2404 dec_2405 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨s2406, r2406, hp2406, hm2406, hx2406, hr2406⟩ := step_alu_ex (regions := regions) (s := s2405) (idx := 2406) (rd := .x13) (val := BitVec.ofNat 64 (7)) (by decide) hp2405 dec_2406 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [((hr2405 .x9 (by decide)).trans ((hr2404 .x9 (by decide)).trans ((hr2403 .x9 (by decide)).trans ((hr2402 .x9 (by decide)).trans ((hr2401 .x9 (by decide)).trans h9)))))]; rw [sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s2407, r2407, hp2407, hm2407, hx2407, hr2407⟩ := step_jal_ex (regions := regions) (s := s2406) (idx := 2407) (target := 757) (rd := .x1) (by decide) hp2406 dec_2407 (pc_jal_bwd (idx := 2407) (target := 757) (off := 2090552) (by decide) (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨s2408m, r2408m, hp2408m, hr2408m, m1, hu2408m⟩ := run_bi_mul_small (regions := regions) (s := s2407) (dst := tb+784) (pa := eb+3000) (L2 := 7) (ret := 2408) (m := 1000#64) hp1 hrp (Or.inr (Or.inl (by omega))) (by decide) (by decide) hp2407 hx2407 ((hr2407 .x10 (by decide)).trans ((hr2406 .x10 (by decide)).trans ((hr2405 .x10 (by decide)).trans ((hr2404 .x10 (by decide)).trans ((hr2403 .x10 (by decide)).trans ((hr2402 .x10 (by decide)).trans hx2401)))))) ((hr2407 .x11 (by decide)).trans ((hr2406 .x11 (by decide)).trans ((hr2405 .x11 (by decide)).trans hx2404))) ((hr2407 .x12 (by decide)).trans ((hr2406 .x12 (by decide)).trans hx2405)) ((hr2407 .x13 (by decide)).trans hx2406)
  have hv2408 : getU s2408m (tb+784) 7 = 1000*R := by
    rw [hu2408m, getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2407 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2406 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2405 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2404 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2403 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2402 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2401 _), hrem]
    change (R * 1000) % 2^448 = 1000*R
    rw [Nat.mul_comm R, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s2408, r2408, hp2408, hm2408, hx2408, hr2408⟩ := step_alu_ex (regions := regions) (s := s2408m) (idx := 2408) (rd := .x10) (val := BitVec.ofNat 64 (tb+840)) (by decide) hp2408m dec_2408 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [((hr2408m .x22 (by decide)).trans ((hr2407 .x22 (by decide)).trans ((hr2406 .x22 (by decide)).trans ((hr2405 .x22 (by decide)).trans ((hr2404 .x22 (by decide)).trans ((hr2403 .x22 (by decide)).trans ((hr2402 .x22 (by decide)).trans ((hr2401 .x22 (by decide)).trans h22))))))))]; exact congrArg (fun v => (s2408m.setReg .x10 v).setPC (s2408m.pc+4)) (bv64_add_sext12_nat (a := tb) (off := 840) (by decide))) (by decide)
  obtain ⟨s2409, r2409, hp2409, hm2409, hld2409, hr2409⟩ := step_ld_ex (regions := regions) (s := s2408) (idx := 2409) (addr := ctrl+24) (by decide) hp2408 dec_2409 (by rw [((hr2408 .x2 (by decide)).trans ((hr2408m .x2 (by decide)).trans ((hr2407 .x2 (by decide)).trans ((hr2406 .x2 (by decide)).trans ((hr2405 .x2 (by decide)).trans ((hr2404 .x2 (by decide)).trans ((hr2403 .x2 (by decide)).trans ((hr2402 .x2 (by decide)).trans ((hr2401 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) hwctrl.1 hwctrl.2.1 hwctrl.2.2 (by decide)
  have hx2409 : s2409.getReg .x5 = BitVec.ofNat 64 a := by rw [hld2409, rdW_of_mem_eq hm2408, m1.rdW_eq (by omega) (by omega), rdW_of_mem_eq hm2407, rdW_of_mem_eq hm2406, rdW_of_mem_eq hm2405, rdW_of_mem_eq hm2404, rdW_of_mem_eq hm2403, rdW_of_mem_eq hm2402, rdW_of_mem_eq hm2401, ha]
  obtain ⟨s2410, r2410, hp2410, hm2410, hx2410, hr2410⟩ := step_alu_ex (regions := regions) (s := s2409) (idx := 2410) (rd := .x5) (val := BitVec.ofNat 64 (a*56)) (by decide) hp2409 dec_2410 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx2409, ((hr2409 .x18 (by decide)).trans ((hr2408 .x18 (by decide)).trans ((hr2408m .x18 (by decide)).trans ((hr2407 .x18 (by decide)).trans ((hr2406 .x18 (by decide)).trans ((hr2405 .x18 (by decide)).trans ((hr2404 .x18 (by decide)).trans ((hr2403 .x18 (by decide)).trans ((hr2402 .x18 (by decide)).trans ((hr2401 .x18 (by decide)).trans h18)))))))))), ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s2411, r2411, hp2411, hm2411, hx2411, hr2411⟩ := step_alu_ex (regions := regions) (s := s2410) (idx := 2411) (rd := .x11) (val := BitVec.ofNat 64 (db+a*56)) (by decide) hp2410 dec_2411 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [((hr2410 .x23 (by decide)).trans ((hr2409 .x23 (by decide)).trans ((hr2408 .x23 (by decide)).trans ((hr2408m .x23 (by decide)).trans ((hr2407 .x23 (by decide)).trans ((hr2406 .x23 (by decide)).trans ((hr2405 .x23 (by decide)).trans ((hr2404 .x23 (by decide)).trans ((hr2403 .x23 (by decide)).trans ((hr2402 .x23 (by decide)).trans ((hr2401 .x23 (by decide)).trans h23))))))))))), hx2410, bv64_add]) (by decide)
  obtain ⟨s2412, r2412, hp2412, hm2412, hx2412, hr2412⟩ := step_alu_ex (regions := regions) (s := s2411) (idx := 2412) (rd := .x12) (val := BitVec.ofNat 64 (999)) (by decide) hp2411 dec_2412 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨s2413, r2413, hp2413, hm2413, hx2413, hr2413⟩ := step_alu_ex (regions := regions) (s := s2412) (idx := 2413) (rd := .x13) (val := BitVec.ofNat 64 (7)) (by decide) hp2412 dec_2413 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [((hr2412 .x9 (by decide)).trans ((hr2411 .x9 (by decide)).trans ((hr2410 .x9 (by decide)).trans ((hr2409 .x9 (by decide)).trans ((hr2408 .x9 (by decide)).trans ((hr2408m .x9 (by decide)).trans ((hr2407 .x9 (by decide)).trans ((hr2406 .x9 (by decide)).trans ((hr2405 .x9 (by decide)).trans ((hr2404 .x9 (by decide)).trans ((hr2403 .x9 (by decide)).trans ((hr2402 .x9 (by decide)).trans ((hr2401 .x9 (by decide)).trans h9)))))))))))))]; rw [sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s2414, r2414, hp2414, hm2414, hx2414, hr2414⟩ := step_jal_ex (regions := regions) (s := s2413) (idx := 2414) (target := 757) (rd := .x1) (by decide) hp2413 dec_2414 (pc_jal_bwd (idx := 2414) (target := 757) (off := 2090524) (by decide) (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨s2415m, r2415m, hp2415m, hr2415m, m2, hu2415m⟩ := run_bi_mul_small (regions := regions) (s := s2414) (dst := tb+840) (pa := db+a*56) (L2 := 7) (ret := 2415) (m := 999#64) hp2 hdp (Or.inr (Or.inl (by omega))) (by decide) (by decide) hp2414 hx2414 ((hr2414 .x10 (by decide)).trans ((hr2413 .x10 (by decide)).trans ((hr2412 .x10 (by decide)).trans ((hr2411 .x10 (by decide)).trans ((hr2410 .x10 (by decide)).trans ((hr2409 .x10 (by decide)).trans hx2408)))))) ((hr2414 .x11 (by decide)).trans ((hr2413 .x11 (by decide)).trans ((hr2412 .x11 (by decide)).trans hx2411))) ((hr2414 .x12 (by decide)).trans ((hr2413 .x12 (by decide)).trans hx2412)) ((hr2414 .x13 (by decide)).trans hx2413)
  have hv2415 : getU s2415m (tb+840) 7 = 999*D := by
    rw [hu2415m, getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2414 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2413 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2412 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2411 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2410 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2409 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2408 _), m1.getU_eq hltD (Or.inr (by omega)), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2407 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2406 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2405 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2404 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2403 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2402 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2401 _), hdiag]
    change (D * 999) % 2^448 = 999*D
    rw [Nat.mul_comm D, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s2415, r2415, hp2415, hm2415, hx2415, hr2415⟩ := step_alu_ex (regions := regions) (s := s2415m) (idx := 2415) (rd := .x10) (val := BitVec.ofNat 64 (tb+784)) (by decide) hp2415m dec_2415 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [((hr2415m .x22 (by decide)).trans ((hr2414 .x22 (by decide)).trans ((hr2413 .x22 (by decide)).trans ((hr2412 .x22 (by decide)).trans ((hr2411 .x22 (by decide)).trans ((hr2410 .x22 (by decide)).trans ((hr2409 .x22 (by decide)).trans ((hr2408 .x22 (by decide)).trans ((hr2408m .x22 (by decide)).trans ((hr2407 .x22 (by decide)).trans ((hr2406 .x22 (by decide)).trans ((hr2405 .x22 (by decide)).trans ((hr2404 .x22 (by decide)).trans ((hr2403 .x22 (by decide)).trans ((hr2402 .x22 (by decide)).trans ((hr2401 .x22 (by decide)).trans h22))))))))))))))))]; exact congrArg (fun v => (s2415m.setReg .x10 v).setPC (s2415m.pc+4)) (bv64_add_sext12_nat (a := tb) (off := 784) (by decide))) (by decide)
  obtain ⟨s2416, r2416, hp2416, hm2416, hx2416, hr2416⟩ := step_alu_ex (regions := regions) (s := s2415) (idx := 2416) (rd := .x11) (val := BitVec.ofNat 64 (tb+840)) (by decide) hp2415 dec_2416 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [((hr2415 .x22 (by decide)).trans ((hr2415m .x22 (by decide)).trans ((hr2414 .x22 (by decide)).trans ((hr2413 .x22 (by decide)).trans ((hr2412 .x22 (by decide)).trans ((hr2411 .x22 (by decide)).trans ((hr2410 .x22 (by decide)).trans ((hr2409 .x22 (by decide)).trans ((hr2408 .x22 (by decide)).trans ((hr2408m .x22 (by decide)).trans ((hr2407 .x22 (by decide)).trans ((hr2406 .x22 (by decide)).trans ((hr2405 .x22 (by decide)).trans ((hr2404 .x22 (by decide)).trans ((hr2403 .x22 (by decide)).trans ((hr2402 .x22 (by decide)).trans ((hr2401 .x22 (by decide)).trans h22)))))))))))))))))]; exact congrArg (fun v => (s2415.setReg .x11 v).setPC (s2415.pc+4)) (bv64_add_sext12_nat (a := tb) (off := 840) (by decide))) (by decide)
  obtain ⟨s2417, r2417, hp2417, hm2417, hx2417, hr2417⟩ := step_alu_ex (regions := regions) (s := s2416) (idx := 2417) (rd := .x12) (val := BitVec.ofNat 64 (7)) (by decide) hp2416 dec_2417 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [((hr2416 .x9 (by decide)).trans ((hr2415 .x9 (by decide)).trans ((hr2415m .x9 (by decide)).trans ((hr2414 .x9 (by decide)).trans ((hr2413 .x9 (by decide)).trans ((hr2412 .x9 (by decide)).trans ((hr2411 .x9 (by decide)).trans ((hr2410 .x9 (by decide)).trans ((hr2409 .x9 (by decide)).trans ((hr2408 .x9 (by decide)).trans ((hr2408m .x9 (by decide)).trans ((hr2407 .x9 (by decide)).trans ((hr2406 .x9 (by decide)).trans ((hr2405 .x9 (by decide)).trans ((hr2404 .x9 (by decide)).trans ((hr2403 .x9 (by decide)).trans ((hr2402 .x9 (by decide)).trans ((hr2401 .x9 (by decide)).trans h9))))))))))))))))))]; rw [sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s2418, r2418, hp2418, hm2418, hx2418, hr2418⟩ := step_jal_ex (regions := regions) (s := s2417) (idx := 2418) (target := 181) (rd := .x1) (by decide) hp2417 dec_2418 (pc_jal_bwd (idx := 2418) (target := 181) (off := 2088204) (by decide) (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨sc, rc, hpcC, hmC, hrC, hxC⟩ := run_bi_cmp_s (regions := regions) (s := s2418) (pa := tb+784) (pb := tb+840) (L := 7) (ret := 2419) hp1.toRead hp2.toRead (by decide) (by decide) (by decide) hp2418 hx2418 ((hr2418 .x10 (by decide)).trans ((hr2417 .x10 (by decide)).trans ((hr2416 .x10 (by decide)).trans hx2415))) ((hr2418 .x11 (by decide)).trans ((hr2417 .x11 (by decide)).trans hx2416)) ((hr2418 .x12 (by decide)).trans hx2417)
  have hv1 : getU s2418 (tb+784) 7 = 1000*R := by
    rw [getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2418 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2417 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2416 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2415 _), m2.getU_eq hltP1 (Or.inl (by omega)), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2414 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2413 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2412 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2411 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2410 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2409 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2408 _), hv2408]
  have hv2 : getU s2418 (tb+840) 7 = 999*D := by
    rw [getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2418 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2417 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2416 _), getU_of_rdW_eq (fun _ _ => rdW_of_mem_eq hm2415 _), hv2415]
  rw [bkz_unsigned_as_signed hv1 hfitR, bkz_unsigned_as_signed hv2 hfitD] at hxC
  have hpre := (((((((((((((((((((((GuardedRunsLe.of_exact r2401).thenDo (GuardedRunsLe.of_exact r2402)).thenDo (GuardedRunsLe.of_exact r2403)).thenDo (GuardedRunsLe.of_exact r2404)).thenDo (GuardedRunsLe.of_exact r2405)).thenDo (GuardedRunsLe.of_exact r2406)).thenDo (GuardedRunsLe.of_exact r2407)).thenDo r2408m).thenDo (GuardedRunsLe.of_exact r2408)).thenDo (GuardedRunsLe.of_exact r2409)).thenDo (GuardedRunsLe.of_exact r2410)).thenDo (GuardedRunsLe.of_exact r2411)).thenDo (GuardedRunsLe.of_exact r2412)).thenDo (GuardedRunsLe.of_exact r2413)).thenDo (GuardedRunsLe.of_exact r2414)).thenDo r2415m).thenDo (GuardedRunsLe.of_exact r2415)).thenDo (GuardedRunsLe.of_exact r2416)).thenDo (GuardedRunsLe.of_exact r2417)).thenDo (GuardedRunsLe.of_exact r2418)).thenDo rc)
  have hpc_branch : execInstrBr sc (.BGE .x10 .x0 (368 : BitVec 13)) = sc.setPC (BitVec.ofNat 64 (4096 + 4 * (if 1000*R < 999*D then 2420 else 2511))) := by
    by_cases h : 1000*R < 999*D
    · have hI : (1000*R : Nat) < (999*D : Nat) := h
      have hi : ((1000*R : Nat) : Int) < ((999*D : Nat) : Int) := by exact_mod_cast hI
      rw [if_pos h]
      dsimp only [execInstrBr]
      rw [hxC, if_pos hi, getReg_x0, hpcC]
      rfl
    · have hi : ¬((1000*R : Nat) : Int) < ((999*D : Nat) : Int) := by exact_mod_cast h
      rw [if_neg h]
      by_cases hj : ((999*D : Nat) : Int) < ((1000*R : Nat) : Int)
      · dsimp only [execInstrBr]; rw [hxC, if_neg hi, if_pos hj, getReg_x0, hpcC]; rfl
      · dsimp only [execInstrBr]; rw [hxC, if_neg hi, if_neg hj, getReg_x0, hpcC]; rfl
  obtain ⟨sf, rf, hpf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := sc) (idx := 2419) (by decide) hpcC dec_2419 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl hpc_branch
  refine ⟨sf, (hpre.thenDo (GuardedRunsLe.of_exact rf)).mono (by decide) (by decide), hpf, ?_, ?_⟩
  · intro addr haddr hdisj
    rw [rdW_of_mem_eq hmf, rdW_of_mem_eq hmC, rdW_of_mem_eq hm2418, rdW_of_mem_eq hm2417, rdW_of_mem_eq hm2416, rdW_of_mem_eq hm2415, m2 addr haddr (by omega), rdW_of_mem_eq hm2414, rdW_of_mem_eq hm2413, rdW_of_mem_eq hm2412, rdW_of_mem_eq hm2411, rdW_of_mem_eq hm2410, rdW_of_mem_eq hm2409, rdW_of_mem_eq hm2408, m1 addr haddr (by omega), rdW_of_mem_eq hm2407, rdW_of_mem_eq hm2406, rdW_of_mem_eq hm2405, rdW_of_mem_eq hm2404, rdW_of_mem_eq hm2403, rdW_of_mem_eq hm2402, rdW_of_mem_eq hm2401]
  · intro r hr
    have hk : ∀ t, t = .x1 ∨ t = .x5 ∨ t = .x10 ∨ t = .x11 ∨ t = .x12 ∨ t = .x13 → r ≠ t := by
      rcases hr with hr|rfl
      · intro t ht; rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> (rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      · intro t ht; rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hleaf : IsNotLeafTemp r := by
      rcases hr with hr|rfl
      · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      · decide
    rw [hrf r, hrC r hleaf (hk .x10 (by simp)), hr2418 r (hk .x1 (by simp)), hr2417 r (hk .x12 (by simp)), hr2416 r (hk .x11 (by simp)), hr2415 r (hk .x10 (by simp)), hr2415m r hleaf, hr2414 r (hk .x1 (by simp)), hr2413 r (hk .x13 (by simp)), hr2412 r (hk .x12 (by simp)), hr2411 r (hk .x11 (by simp)), hr2410 r (hk .x5 (by simp)), hr2409 r (hk .x5 (by simp)), hr2408 r (hk .x10 (by simp)), hr2408m r hleaf, hr2407 r (hk .x1 (by simp)), hr2406 r (hk .x13 (by simp)), hr2405 r (hk .x12 (by simp)), hr2404 r (hk .x11 (by simp)), hr2403 r (hk .x11 (by simp)), hr2402 r (hk .x11 (by simp)), hr2401 r (hk .x10 (by simp))]

#print axioms run_bkz_threshold
end HermiteSVP.Gen
