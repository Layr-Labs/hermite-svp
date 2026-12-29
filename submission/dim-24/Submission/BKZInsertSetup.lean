import Submission.BKZInsertReconstruct
import Submission.BKZInsertShift
import Submission.BKZInsertCopy

namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Load the block coordinates and the enumerator's best-vector pointer,
and compute the basis source address. This is the actual driver path. -/
theorem run_bkz_reconstruct_setup {regions : MemoryRegions} {s : State}
    {ctrl sb eb cp a b bb stride : Nat}
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2429))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 ctrl)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 bb)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 stride)
    (hca : BufOk regions (ctrl+24) 1 false)
    (hcb : BufOk regions (ctrl+32) 1 false)
    (hhe : BufOk regions (sb+240) 1 false)
    (hep : BufOk regions (eb+72) 1 false)
    (hma : rdW s (ctrl+24) = BitVec.ofNat 64 a)
    (hmb : rdW s (ctrl+32) = BitVec.ofNat 64 b)
    (hme : rdW s (sb+240) = BitVec.ofNat 64 eb)
    (hmp : rdW s (eb+72) = BitVec.ofNat 64 cp) :
    ∃ sf : State, GuardedRunsLe regions s sf 7 8 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2436) ∧ sf.mem = s.mem ∧
      sf.getReg .x5 = BitVec.ofNat 64 a ∧
      sf.getReg .x6 = BitVec.ofNat 64 b ∧
      sf.getReg .x7 = BitVec.ofNat 64 cp ∧
      sf.getReg .x28 = BitVec.ofNat 64 (bb+a*stride) ∧
      sf.getReg .x29 = 0#64 ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → sf.getReg r = s.getReg r) := by
  have ha := hca.word (i := 0) (by decide)
  have hb := hcb.word (i := 0) (by decide)
  have he := hhe.word (i := 0) (by decide)
  have hp := hep.word (i := 0) (by decide)
  simp only [Nat.mul_zero,Nat.add_zero] at ha hb he hp
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 2429) (addr := ctrl+24)
    (by decide) hpc dec_2429 (by rw [h2]; exact bv64_add_sext12_nat (by decide)) ha.1 ha.2.1 ha.2.2 (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 2430) (addr := ctrl+32)
    (by decide) p1 dec_2430 (by rw [g1 .x2 (by decide),h2]; exact bv64_add_sext12_nat (by decide)) hb.1 hb.2.1 hb.2.2 (by decide)
  obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_ld_ex (regions := regions) (s := s2) (idx := 2431) (addr := sb+240)
    (by decide) p2 dec_2431 (by rw [g2 .x21 (by decide),g1 .x21 (by decide),h21]; exact bv64_add_sext12_nat (by decide)) he.1 he.2.1 he.2.2 (by decide)
  have h3e : s3.getReg .x7 = BitVec.ofNat 64 eb := by rw [l3,rdW_of_mem_eq m2,rdW_of_mem_eq m1,hme]
  obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 2432) (addr := eb+72)
    (by decide) p3 dec_2432 (by rw [h3e]; exact bv64_add_sext12_nat (by decide)) hp.1 hp.2.1 hp.2.2 (by decide)
  obtain ⟨s5,r5,p5,m5,l5,g5⟩ := step_mul_nat_ex (idx := 2433) (rd := .x28)
    (by decide) p4 dec_2433 (by rw [g4 .x5 (by decide),g3 .x5 (by decide),g2 .x5 (by decide),l1,hma])
    (by rw [g4 .x27 (by decide),g3 .x27 (by decide),g2 .x27 (by decide),g1 .x27 (by decide),h27]) (by decide)
  obtain ⟨s6,r6,p6,m6,l6,g6⟩ := step_add_nat_ex (idx := 2434) (rd := .x28)
    (by decide) p5 dec_2434 l5
    (by rw [g5 .x19 (by decide),g4 .x19 (by decide),g3 .x19 (by decide),g2 .x19 (by decide),g1 .x19 (by decide),h19]) (by decide)
  obtain ⟨s7,r7,p7,m7,l7,g7⟩ := step_li_nat_ex (idx := 2435) (rd := .x29) (rd_nat := 0)
    (by decide) p6 dec_2435 (by decide) (by decide) (by decide)
  have hr := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7))
  refine ⟨s7,hr,p7,m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))),?_,?_,?_,?_,l7,?_⟩
  · rw [g7 .x5 (by decide),g6 .x5 (by decide),g5 .x5 (by decide),g4 .x5 (by decide),g3 .x5 (by decide),g2 .x5 (by decide),l1,hma]
  · rw [g7 .x6 (by decide),g6 .x6 (by decide),g5 .x6 (by decide),g4 .x6 (by decide),g3 .x6 (by decide),l2,rdW_of_mem_eq m1,hmb]
  · rw [g7 .x7 (by decide),g6 .x7 (by decide),g5 .x7 (by decide),l4,rdW_of_mem_eq m3,rdW_of_mem_eq m2,rdW_of_mem_eq m1,hmp]
  · rw [g7 .x28 (by decide),l6,Nat.add_comm]
  · intro r h5 h6 h7 h28 h29
    rw [g7 r h29,g6 r h28,g5 r h28,g4 r h7,g3 r h7,g2 r h6,g1 r h5]

theorem run_bkz_shift_setup {regions : MemoryRegions} {s : State}
    {k bb stride : Nat} (hlo : 8 ≤ bb+k*stride) (hhi : bb+k*stride < 2^64)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2454))
    (h8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 bb)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 stride) :
    ∃ sf : State, GuardedRunsLe regions s sf 3 4 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2457) ∧ sf.mem = s.mem ∧
      sf.getReg .x5 = BitVec.ofNat 64 (bb+k*stride-8) ∧
      (∀ r, r ≠ .x5 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_mul_nat_ex (idx := 2454) (rd := .x5)
    (by decide) hpc dec_2454 h8 h27 (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_add_nat_ex (idx := 2455) (rd := .x5)
    (by decide) p1 dec_2455 (by rw [g1 .x19 (by decide),h19]) l1 (by decide)
  obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 2456)
    (rd := .x5) (val := BitVec.ofNat 64 (bb+k*stride-8))
    (by decide) p2 dec_2456 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩
    (by dsimp only [execInstrBr]; rw [l2,bv64_sub8 _ hlo hhi]) (by decide)
  exact ⟨s3,((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3),
    p3,m3.trans (m2.trans m1),l3,fun r h => (g3 r h).trans ((g2 r h).trans (g1 r h))⟩

theorem run_bkz_copy_setup {regions : MemoryRegions} {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2463)) :
    ∃ sf : State, GuardedRunsLe regions s sf 1 1 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2464) ∧ sf.mem = s.mem ∧
      sf.getReg .x29 = 0#64 ∧ (∀ r, r ≠ .x29 → sf.getReg r = s.getReg r) := by
  obtain ⟨sf,rf,pf,mf,lf,gf⟩ := step_li_nat_ex (regions := regions) (s := s) (idx := 2463) (rd := .x29) (rd_nat := 0)
    (by decide) hpc dec_2463 (by decide) (by decide) (by decide)
  exact ⟨sf,GuardedRunsLe.of_exact rf,pf,mf,lf,gf⟩

/-- The enlarged basis is ready; load the rank and row count and call
the dependent-LLL implementation. -/
theorem run_bkz_lll_setup {regions : MemoryRegions} {s : State}
    {ctrl l k : Nat}
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2471))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 ctrl)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hc : BufOk regions ctrl 1 false)
    (hm : rdW s ctrl = BitVec.ofNat 64 l) :
    ∃ sf : State, GuardedRunsLe regions s sf 4 4 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*1981) ∧ sf.mem = s.mem ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096+4*2475) ∧
      sf.getReg .x3 = BitVec.ofNat 64 (l+1) ∧
      sf.getReg .x4 = BitVec.ofNat 64 (k+1) ∧
      (∀ r, r ≠ .x1 → r ≠ .x3 → r ≠ .x4 → sf.getReg r = s.getReg r) := by
  have hw := hc.word (i := 0) (by decide)
  simp only [Nat.mul_zero,Nat.add_zero] at hw
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 2471) (addr := ctrl)
    (by decide) hpc dec_2471 (by rw [h2,sext12_zero,BitVec.add_zero]) hw.1 hw.2.1 hw.2.2 (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_addi_nat_ex (idx := 2472) (rd := .x3) (off := 1)
    (by decide) p1 dec_2472 (by rw [l1,hm]) (by decide) (by decide) (by decide)
  obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_addi_nat_ex (idx := 2473) (rd := .x4) (off := 1)
    (by decide) p2 dec_2473 (by rw [g2 .x8 (by decide),g1 .x8 (by decide),h8]) (by decide) (by decide) (by decide)
  obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_jal_ex (regions := regions) (s := s3) (idx := 2474) (target := 1981) (rd := .x1)
    (by decide) p3 dec_2474 (pc_jal_bwd (idx := 2474) (target := 1981) (off := 2095180) (by decide) (by decide) (by decide) (by decide)) (by decide)
  refine ⟨s4,((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)),p4,
    m4.trans (m3.trans (m2.trans m1)),l4,?_,?_,?_⟩
  · rw [g4 .x3 (by decide),g3 .x3 (by decide),l2]
  · rw [g4 .x4 (by decide),l3]
  · intro r h1 h3 h4; rw [g4 r h1,g3 r h4,g2 r h3,g1 r h3]

/-- A successful restoration must have exactly the original ambient
row count. The internal bad branch is unreachable on this path. -/
theorem run_bkz_lll_return_check {regions : MemoryRegions} {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2475))
    (hcount : s.getReg .x4 = s.getReg .x8) :
    ∃ sf : State, GuardedRunsLe regions s sf 1 1 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2476) ∧ sf.mem = s.mem ∧
      (∀ r, sf.getReg r = s.getReg r) := by
  obtain ⟨sf,rf,pf,mf,gf⟩ := step_br_ex (regions := regions) (s := s) (idx := 2475) (target := 2476)
    (by decide) hpc dec_2475 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hcount]; simp [hpc,pc_add4])
  exact ⟨sf,GuardedRunsLe.of_exact rf,pf,mf,gf⟩

/-- A negative addi with a small immediate, proved at the actual word size. -/
theorem step_subi_nat_ex {regions : MemoryRegions} {s : State} {idx a n : Nat}
    {rd rs : Reg} {imm : BitVec 12}
    (hi : idx < 2^40) (hpc : s.pc = BitVec.ofNat 64 (4096+4*idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs imm)))
    (hr : s.getReg rs = BitVec.ofNat 64 a)
    (himm : signExtend12 imm = -(BitVec.ofNat 64 n)) (hn : n ≤ a) (hnz : rd ≠ .x0) :
    ∃ sf : State, GuardedRuns regions image s sf 1 1 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*(idx+1)) ∧ sf.mem = s.mem ∧
      sf.getReg rd = BitVec.ofNat 64 (a-n) ∧ (∀ r, r ≠ rd → sf.getReg r = s.getReg r) := by
  apply step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (a-n))
    hi hpc hdec rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ _ hnz
  dsimp only [execInstrBr]
  have he : BitVec.ofNat 64 a = BitVec.ofNat 64 (a-n) + BitVec.ofNat 64 n := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [hr,himm,he]; simp [BitVec.add_assoc]

/-- The diagonal compression-loop header is initialized from the
expanded layout and active rank. -/
theorem run_bkz_compress_d_setup {regions : MemoryRegions} {s : State}
    {d stride l : Nat} (hd : d+stride+16 < 2^64)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2476))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (d+stride+16))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 stride)
    (h3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 56) :
    ∃ sf : State, GuardedRunsLe regions s sf 5 6 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2481) ∧ sf.mem = s.mem ∧
      sf.getReg .x5 = BitVec.ofNat 64 d ∧
      sf.getReg .x6 = BitVec.ofNat 64 (d+stride+16) ∧
      sf.getReg .x7 = BitVec.ofNat 64 (d+stride+16+56*l) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_sub_nat_ex (idx := 2476) (rd := .x5)
    (by decide) hpc dec_2476 h23 h27 (by omega) hd (by decide)
  have hl1 : s1.getReg .x5 = BitVec.ofNat 64 (d+16) := by rw [l1]; congr 1; omega
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_subi_nat_ex (idx := 2477) (rd := .x5) (n := 16)
    (by decide) p1 dec_2477 hl1 (by decide) (by omega) (by decide)
  obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_addi_nat_ex (idx := 2478) (rd := .x6) (off := 0)
    (by decide) p2 dec_2478 (by rw [g2 .x23 (by decide),g1 .x23 (by decide),h23]) (by decide) (by decide) (by decide)
  obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_mul_nat_ex (idx := 2479) (rd := .x7)
    (by decide) p3 dec_2479 (by rw [g3 .x3 (by decide),g2 .x3 (by decide),g1 .x3 (by decide),h3])
    (by rw [g3 .x18 (by decide),g2 .x18 (by decide),g1 .x18 (by decide),h18]) (by decide)
  obtain ⟨s5,r5,p5,m5,l5,g5⟩ := step_add_nat_ex (idx := 2480) (rd := .x7)
    (by decide) p4 dec_2480 l4
    (by rw [g4 .x23 (by decide),g3 .x23 (by decide),g2 .x23 (by decide),g1 .x23 (by decide),h23]) (by decide)
  refine ⟨s5,(((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)),
    p5,m5.trans (m4.trans (m3.trans (m2.trans m1))),?_,?_,?_,?_⟩
  · rw [g5 .x5 (by decide),g4 .x5 (by decide),g3 .x5 (by decide),l2,Nat.add_sub_cancel]
  · rw [g5 .x6 (by decide),g4 .x6 (by decide),l3]
  · rw [l5]; congr 1; omega
  · intro r h5 h6 h7; rw [g5 r h7,g4 r h7,g3 r h6,g2 r h5,g1 r h5]

/-- The packed lower-triangular MU array has l*(l-1)/2 entries of
40 bytes each. The actual driver computes that exact end pointer. -/
theorem run_bkz_compress_mu_setup {regions : MemoryRegions} {s : State}
    {mu stride l : Nat} (hd : mu+stride+184 < 2^64) (hl : 1 ≤ l) (hl24 : l ≤ 24)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2487))
    (h26 : s.getReg .x26 = BitVec.ofNat 64 (mu+stride+184))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 stride)
    (h3 : s.getReg .x3 = BitVec.ofNat 64 l) :
    ∃ sf : State, GuardedRunsLe regions s sf 9 11 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2496) ∧ sf.mem = s.mem ∧
      sf.getReg .x5 = BitVec.ofNat 64 mu ∧
      sf.getReg .x6 = BitVec.ofNat 64 (mu+stride+184) ∧
      sf.getReg .x7 = BitVec.ofNat 64 (mu+stride+184+40*((l-1)*l/2)) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_sub_nat_ex (idx := 2487) (rd := .x5)
    (by decide) hpc dec_2487 h26 h27 (by omega) hd (by decide)
  have hl1 : s1.getReg .x5 = BitVec.ofNat 64 (mu+184) := by rw [l1]; congr 1; omega
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_subi_nat_ex (idx := 2488) (rd := .x5) (n := 184)
    (by decide) p1 dec_2488 hl1 (by decide) (by omega) (by decide)
  obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_addi_nat_ex (idx := 2489) (rd := .x6) (off := 0)
    (by decide) p2 dec_2489 (by rw [g2 .x26 (by decide),g1 .x26 (by decide),h26]) (by decide) (by decide) (by decide)
  obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_subi_nat_ex (idx := 2490) (rd := .x7) (n := 1)
    (by decide) p3 dec_2490 (by rw [g3 .x3 (by decide),g2 .x3 (by decide),g1 .x3 (by decide),h3]) (by decide) hl (by decide)
  obtain ⟨s5,r5,p5,m5,l5,g5⟩ := step_mul_nat_ex (idx := 2491) (rd := .x7)
    (by decide) p4 dec_2491 l4
    (by rw [g4 .x3 (by decide),g3 .x3 (by decide),g2 .x3 (by decide),g1 .x3 (by decide),h3]) (by decide)
  have hsmall : (l-1)*l < 2^64 := by
    have hh := Nat.mul_le_mul (show l-1 ≤ 23 by omega) hl24
    omega
  obtain ⟨s6,r6,p6,m6,l6,g6⟩ := step_srli1_nat_ex (idx := 2492) (rd := .x7)
    (by decide) p5 dec_2492 l5 hsmall (by decide)
  obtain ⟨s7,r7,p7,m7,l7,g7⟩ := step_li_nat_ex (idx := 2493) (rd := .x28) (rd_nat := 40)
    (by decide) p6 dec_2493 (by decide) (by decide) (by decide)
  obtain ⟨s8,r8,p8,m8,l8,g8⟩ := step_mul_nat_ex (idx := 2494) (rd := .x7)
    (by decide) p7 dec_2494 (by rw [g7 .x7 (by decide),l6]) l7 (by decide)
  obtain ⟨s9,r9,p9,m9,l9,g9⟩ := step_add_nat_ex (idx := 2495) (rd := .x7)
    (by decide) p8 dec_2495 l8
    (by rw [g8 .x26 (by decide),g7 .x26 (by decide),g6 .x26 (by decide),g5 .x26 (by decide),g4 .x26 (by decide),g3 .x26 (by decide),g2 .x26 (by decide),g1 .x26 (by decide),h26]) (by decide)
  refine ⟨s9,(((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)),
    p9,m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))))),?_,?_,?_,?_⟩
  · rw [g9 .x5 (by decide),g8 .x5 (by decide),g7 .x5 (by decide),g6 .x5 (by decide),g5 .x5 (by decide),g4 .x5 (by decide),g3 .x5 (by decide),l2,Nat.add_sub_cancel]
  · rw [g9 .x6 (by decide),g8 .x6 (by decide),g7 .x6 (by decide),g6 .x6 (by decide),g5 .x6 (by decide),g4 .x6 (by decide),l3]
  · rw [l9]; congr 1; ring
  · intro r h5 h6 h7 h28
    rw [g9 r h7,g8 r h7,g7 r h28,g6 r h7,g5 r h7,g4 r h7,g3 r h6,g2 r h5,g1 r h5]

#print axioms run_bkz_compress_d_setup
#print axioms run_bkz_compress_mu_setup
#print axioms run_bkz_lll_setup
#print axioms run_bkz_lll_return_check
#print axioms run_bkz_reconstruct_setup
#print axioms run_bkz_shift_setup
#print axioms run_bkz_copy_setup
end HermiteSVP.Gen
