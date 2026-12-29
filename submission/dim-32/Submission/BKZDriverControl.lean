import Mathlib.Data.BitVec
import Submission.FPHelpers
import Submission.BKZFetch
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option autoImplicit false
set_option maxHeartbeats 0

theorem step_ctrl_subi {regions : MemoryRegions} {s : State} {idx a n : Nat}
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

/-- Controller's actual block-index increment and backwards jump. -/
theorem run_bkz_block_next {regions : MemoryRegions} {s : State} {ctrl a : Nat}
    (ha : a < 32) (hbuf : BufOk regions (ctrl+24) 1 true)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2511))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 ctrl)
    (hm : rdW s (ctrl+24) = BitVec.ofNat 64 a) :
    ∃ sf : State, GuardedRunsLe regions s sf 4 4 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2391) ∧
      rdW sf (ctrl+24) = BitVec.ofNat 64 (a+1) ∧
      MemOnlyIn s sf (ctrl+24) (ctrl+32) ∧
      (∀ r, r ≠ .x5 → sf.getReg r = s.getReg r) := by
  have hw := hbuf.word (i := 0) (by decide)
  have hwr := hbuf.toRead.word (i := 0) (by decide)
  simp only [Nat.mul_zero,add_zero] at hwr
  simp only [Nat.mul_zero,add_zero] at hw
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_ld_ex (idx := 2511) (addr := ctrl+24)
    (by decide) hpc dec_2511 (by rw [h2]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide))
    hw.1 hw.2.1 hwr.2.2 (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_addi_nat_ex (idx := 2512) (rd := .x5) (off := 1)
    (by decide) p1 dec_2512 (by rw [l1,hm]) (by decide) (by decide) (by decide)
  obtain ⟨s3,r3,p3,w3,f3,g3⟩ := step_sd_ex (idx := 2513) (addr := ctrl+24)
    (by decide) p2 dec_2513 (by rw [g2 .x2 (by decide),g1 .x2 (by decide),h2]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide))
    hw.1 hw.2.1 hw.2.2
  obtain ⟨sf,rf,pf,mf,gf⟩ := step_j_ex (idx := 2514) (target := 2391)
    (by decide) p3 dec_2514 (pc_jal_bwd (idx := 2514) (target := 2391) (off := 2096660) (by decide) (by decide) (by decide) (by decide))
  exact ⟨sf,(((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact rf),
    pf,by rw [rdW_of_mem_eq mf,w3,l2],by
      intro u hu hsep
      rw [rdW_of_mem_eq mf,f3 u hu (by omega),rdW_of_mem_eq m2,rdW_of_mem_eq m1],
    fun r hr => (gf r).trans ((g3 r).trans ((g2 r hr).trans (g1 r hr)))⟩

/-- Block-loop guard and selection of the block's right endpoint. -/
theorem run_bkz_block_guard {regions : MemoryRegions} {s : State} {ctrl a l beta : Nat}
    (hl : 1 ≤ l) (hl24 : l ≤ 32) (ha : a ≤ l-1) (hb : 2 ≤ beta) (hb19 : beta ≤ 19)
    (h0 : BufOk regions ctrl 1 false) (h8 : BufOk regions (ctrl+8) 1 false)
    (h24 : BufOk regions (ctrl+24) 1 false) (h32 : BufOk regions (ctrl+32) 1 true)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2391)) (h2 : s.getReg .x2 = BitVec.ofNat 64 ctrl)
    (hml : rdW s ctrl = BitVec.ofNat 64 l) (hma : rdW s (ctrl+24) = BitVec.ofNat 64 a)
    (hmb : rdW s (ctrl+8) = BitVec.ofNat 64 beta) :
    ∃ sf : State, GuardedRunsLe regions s sf 9 9 ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf (ctrl+32) (ctrl+40) ∧
      (if a=l-1 then sf.pc = BitVec.ofNat 64 (4096+4*2515)
        else sf.pc = BitVec.ofNat 64 (4096+4*2400) ∧
          sf.getReg .x10 = BitVec.ofNat 64 a ∧
          sf.getReg .x11 = BitVec.ofNat 64 (min l (a+beta)) ∧
          rdW sf (ctrl+32) = BitVec.ofNat 64 (min l (a+beta))) := by
  have w0 := h0.word (i := 0) (by decide)
  have w8 := h8.word (i := 0) (by decide)
  have w24 := h24.word (i := 0) (by decide)
  have w32 := h32.word (i := 0) (by decide)
  simp only [Nat.mul_zero,add_zero] at w0 w8 w24 w32
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_ld_ex (idx := 2391) (addr := ctrl+24)
    (by decide) hpc dec_2391 (by rw [h2]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2 (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_ld_ex (idx := 2392) (addr := ctrl)
    (by decide) p1 dec_2392 (by rw [g1 .x2 (by decide),h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
  have h5 : s2.getReg .x5 = BitVec.ofNat 64 l := by rw [l2,rdW_of_mem_eq m1,hml]
  obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_ctrl_subi (idx := 2393) (rd := .x6) (n := 1)
    (by decide) p2 dec_2393 h5 (by decide) hl (by decide)
  have h10 : s3.getReg .x10 = BitVec.ofNat 64 a := by rw [g3 .x10 (by decide),g2 .x10 (by decide),l1,hma]
  have h2' : s3.getReg .x2 = BitVec.ofNat 64 ctrl := by rw [g3 .x2 (by decide),g2 .x2 (by decide),g1 .x2 (by decide),h2]
  have hmem3 := m3.trans (m2.trans m1)
  have rpre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)
  by_cases he : a = l-1
  · obtain ⟨sf,rf,pf,mf,gf⟩ := step_br_ex (idx := 2394) (target := 2515) (by decide) p3 dec_2394
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h10,l3,bv64_bge_true_of_ge (by omega : l-1≤a) (by omega),p3]
          simp only [Bool.false_eq_true,not_false_eq_true,ite_true]
          exact congrArg s3.setPC (pc_branch_fwd (idx := 2394) (target := 2515) (off := 484) (by decide) (by decide)))
    exact ⟨sf,(rpre.thenDo (GuardedRunsLe.of_exact rf)).mono (by decide) (by decide),
      fun r h5 h6 h10 _ => (gf r).trans ((g3 r h6).trans ((g2 r h5).trans (g1 r h10))),
      fun u _ _ => rdW_of_mem_eq (mf.trans hmem3) u,by simpa [he] using pf⟩
  · obtain ⟨s4,r4,p4,m4,g4⟩ := step_br_ex (idx := 2394) (target := 2395) (by decide) p3 dec_2394
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h10,l3,bv64_bge_false_of_lt (by omega : a<l-1) (by omega),p3,pc_add4]; rfl)
    obtain ⟨s5,r5,p5,m5,l5,g5⟩ := step_ld_ex (idx := 2395) (addr := ctrl+8)
      (by decide) p4 dec_2395 (by rw [g4 .x2,h2']; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2 (by decide)
    have hbeta : s5.getReg .x6 = BitVec.ofNat 64 beta := by rw [l5,rdW_of_mem_eq (m4.trans hmem3),hmb]
    obtain ⟨s6,r6,p6,m6,l6,g6⟩ := step_add_nat_ex (idx := 2396) (rd := .x11)
      (by decide) p5 dec_2396 (by rw [g5 .x10 (by decide),g4 .x10,h10]) hbeta (by decide)
    have hrank : s6.getReg .x5 = BitVec.ofNat 64 l := by rw [g6 .x5 (by decide),g5 .x5 (by decide),g4 .x5,g3 .x5 (by decide),h5]
    have hmem6 := m6.trans (m5.trans (m4.trans hmem3))
    have rpre6 := ((rpre.thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
    have hreg6 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → s6.getReg r = s.getReg r :=
      fun r h5 h6 h10 h11 => (g6 r h11).trans ((g5 r h6).trans ((g4 r).trans ((g3 r h6).trans ((g2 r h5).trans (g1 r h10)))))
    have hx10 : s6.getReg .x10 = BitVec.ofNat 64 a := by rw [g6 .x10 (by decide),g5 .x10 (by decide),g4 .x10,h10]
    have hbranch : ∃ t : State, GuardedRunsLe regions s6 t 2 2 ∧
        t.pc = BitVec.ofNat 64 (4096+4*2399) ∧ t.mem = s6.mem ∧
        t.getReg .x11 = BitVec.ofNat 64 (min l (a+beta)) ∧ (∀ r, r ≠ .x11 → t.getReg r = s6.getReg r) := by
      by_cases h : a+beta ≤ l
      · obtain ⟨t,rt,pt,mt,gt⟩ := step_br_ex (idx := 2397) (target := 2399) (by decide) p6 dec_2397
          rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hrank,l6,bv64_bge_true_of_ge h (by omega),p6]
              simp only [Bool.false_eq_true,not_false_eq_true,ite_true]
              exact congrArg s6.setPC (pc_branch_fwd (idx := 2397) (target := 2399) (off := 8) (by decide) (by decide)))
        exact ⟨t,(GuardedRunsLe.of_exact rt).mono (by decide) (by decide),pt,mt,by rw [gt .x11,l6,min_eq_right h],fun r _ => gt r⟩
      · obtain ⟨t,rt,pt,mt,gt⟩ := step_br_ex (idx := 2397) (target := 2398) (by decide) p6 dec_2397
          rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hrank,l6,bv64_bge_false_of_lt (by omega : l<a+beta) (by omega),p6,pc_add4]; rfl)
        obtain ⟨t1,rt1,pt1,mt1,lt1,gt1⟩ := step_addi_nat_ex (idx := 2398) (rd := .x11) (off := 0)
          (by decide) pt dec_2398 (by rw [gt .x5,hrank]) (by decide) (by decide) (by decide)
        exact ⟨t1,(GuardedRunsLe.of_exact rt).thenDo (GuardedRunsLe.of_exact rt1),pt1,mt1.trans mt,by simpa [min_eq_left (show l≤a+beta by omega)] using lt1,fun r h => (gt1 r h).trans (gt r)⟩
    obtain ⟨t,rt,pt,mt,lt,gt⟩ := hbranch
    obtain ⟨sf,rf,pf,wf,ff,gf⟩ := step_sd_ex (idx := 2399) (addr := ctrl+32)
      (by decide) pt dec_2399 (by
        rw [gt .x2 (by decide),hreg6 .x2 (by decide) (by decide) (by decide) (by decide),h2]
        exact bv64_add_sext12_nat (a := ctrl) (off := 32) (by decide)) w32.1 w32.2.1 w32.2.2
    exact ⟨sf,(rpre6.thenDo rt).thenDo (GuardedRunsLe.of_exact rf),fun r h5 h6 h10 h11 => (gf r).trans ((gt r h11).trans (hreg6 r h5 h6 h10 h11)),
      fun u hu hsep => by rw [ff u hu (by omega),rdW_of_mem_eq (mt.trans hmem6)],by
        simp only [he,if_false]
        exact ⟨pf,by rw [gf .x10,gt .x10 (by decide),hx10],by rw [gf .x11,lt],by rw [wf,lt]⟩⟩

/-- Actual tour completion: increment tour count; either restart a tour
or decrement the active rank and return to the rank-loop header. -/
theorem run_bkz_tour_next {regions : MemoryRegions} {s : State} {ctrl l t T : Nat}
    (hl : 5 ≤ l) (hl24 : l ≤ 32) (ht : t < T) (hT : T ≤ 3)
    (h0 : BufOk regions ctrl 1 true) (h16 : BufOk regions (ctrl+16) 1 false)
    (h40 : BufOk regions (ctrl+40) 1 true)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2515)) (h2 : s.getReg .x2 = BitVec.ofNat 64 ctrl)
    (hml : rdW s ctrl = BitVec.ofNat 64 l) (hmt : rdW s (ctrl+40) = BitVec.ofNat 64 t)
    (hmT : rdW s (ctrl+16) = BitVec.ofNat 64 T) :
    ∃ sf : State, GuardedRunsLe regions s sf 9 9 ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun u => u=ctrl+40 ∨ u=ctrl) ∧
      rdW sf (ctrl+40) = BitVec.ofNat 64 (t+1) ∧
      (if t+1<T then sf.pc = BitVec.ofNat 64 (4096+4*2390) ∧ rdW sf ctrl = BitVec.ofNat 64 l
       else sf.pc = BitVec.ofNat 64 (4096+4*2370) ∧ rdW sf ctrl = BitVec.ofNat 64 (l-1)) := by
  have w0 := h0.word (i := 0) (by decide)
  have w0r := h0.toRead.word (i := 0) (by decide)
  have w16 := h16.word (i := 0) (by decide)
  have w40 := h40.word (i := 0) (by decide)
  have w40r := h40.toRead.word (i := 0) (by decide)
  simp only [Nat.mul_zero,add_zero] at w0 w0r w16 w40 w40r
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_ld_ex (idx := 2515) (addr := ctrl+40)
    (by decide) hpc dec_2515 (by rw [h2]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40r.1 w40r.2.1 w40r.2.2 (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_addi_nat_ex (idx := 2516) (rd := .x5) (off := 1)
    (by decide) p1 dec_2516 (by rw [l1,hmt]) (by decide) (by decide) (by decide)
  obtain ⟨s3,r3,p3,w3,f3,g3⟩ := step_sd_ex (idx := 2517) (addr := ctrl+40)
    (by decide) p2 dec_2517 (by rw [g2 .x2 (by decide),g1 .x2 (by decide),h2]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
  obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_ld_ex (idx := 2518) (addr := ctrl+16)
    (by decide) p3 dec_2518 (by rw [g3 .x2,g2 .x2 (by decide),g1 .x2 (by decide),h2]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2 (by decide)
  have h5 : s4.getReg .x5 = BitVec.ofNat 64 (t+1) := by rw [g4 .x5 (by decide),g3 .x5,l2]
  have h6 : s4.getReg .x6 = BitVec.ofNat 64 T := by rw [l4,f3 _ (by have := h16.lt_pow64; omega) (by omega),rdW_of_mem_eq m2,rdW_of_mem_eq m1,hmT]
  have hlt : ctrl+40 < 2^64 := by have := h40.lt_pow64; omega
  have hctrl : ctrl < 2^64 := by omega
  have hkeep : ∀ r, r ≠ .x5 → r ≠ .x6 → s4.getReg r = s.getReg r := fun r h5 h6 => (g4 r h6).trans ((g3 r).trans ((g2 r h5).trans (g1 r h5)))
  have ht4 : rdW s4 (ctrl+40) = BitVec.ofNat 64 (t+1) := by rw [rdW_of_mem_eq m4,w3,l2]
  have hl4 : rdW s4 ctrl = BitVec.ofNat 64 l := by rw [rdW_of_mem_eq m4,f3 _ hctrl (by omega),rdW_of_mem_eq m2,rdW_of_mem_eq m1,hml]
  have hmem4 : MemExcept s s4 (fun u => u=ctrl+40 ∨ u=ctrl) := by
    intro u hu hne
    rw [rdW_of_mem_eq m4,f3 u hu (fun h => hne (Or.inl h)),rdW_of_mem_eq m2,rdW_of_mem_eq m1]
  have rpre := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)
  by_cases he : t+1<T
  · obtain ⟨sf,rf,pf,mf,gf⟩ := step_br_ex (idx := 2519) (target := 2390) (by decide) p4 dec_2519
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h5,h6,bv64_bge_false_of_lt he (by omega),p4]
          simp only [Bool.false_eq_true,not_false_eq_true,ite_true]
          rfl)
    exact ⟨sf,(rpre.thenDo (GuardedRunsLe.of_exact rf)).mono (by decide) (by decide),
      fun r h5 h6 => (gf r).trans (hkeep r h5 h6),hmem4.trans (MemExcept.of_mem_eq mf _),
      by rw [rdW_of_mem_eq mf,ht4],by simp [he,pf,rdW_of_mem_eq mf,hl4]⟩
  · obtain ⟨s5,r5,p5,m5,g5⟩ := step_br_ex (idx := 2519) (target := 2520) (by decide) p4 dec_2519
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h5,h6,bv64_bge_true_of_ge (by omega : T≤t+1) (by omega),p4,pc_add4]; rfl)
    obtain ⟨s6,r6,p6,m6,l6,g6⟩ := step_ld_ex (idx := 2520) (addr := ctrl)
      (by decide) p5 dec_2520 (by rw [g5 .x2,hkeep .x2 (by decide) (by decide),sext12_zero,BitVec.add_zero,h2]) w0r.1 w0r.2.1 w0r.2.2 (by decide)
    obtain ⟨s7,r7,p7,m7,l7,g7⟩ := step_ctrl_subi (idx := 2521) (rd := .x5) (n := 1)
      (by decide) p6 dec_2521 (by rw [l6,rdW_of_mem_eq m5,hl4]) (by decide) (by omega) (by decide)
    obtain ⟨s8,r8,p8,w8,f8,g8⟩ := step_sd_ex (idx := 2522) (addr := ctrl)
      (by decide) p7 dec_2522 (by rw [g7 .x2 (by decide),g6 .x2 (by decide),g5 .x2,hkeep .x2 (by decide) (by decide),h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2
    obtain ⟨sf,rf,pf,mf,gf⟩ := step_j_ex (idx := 2523) (target := 2370) (by decide) p8 dec_2523
      (pc_jal_bwd (idx := 2523) (target := 2370) (off := 2096540) (by decide) (by decide) (by decide) (by decide))
    have hm7 : s7.mem = s4.mem := m7.trans (m6.trans m5)
    refine ⟨sf,((((rpre.thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact rf),?_,?_,?_,?_⟩
    · intro r h5 h6
      exact (gf r).trans ((g8 r).trans ((g7 r h5).trans ((g6 r h5).trans ((g5 r).trans (hkeep r h5 h6)))))
    · intro u hu hne
      rw [rdW_of_mem_eq mf,f8 u hu (fun h => hne (Or.inr h)),rdW_of_mem_eq hm7,hmem4 u hu hne]
    · rw [rdW_of_mem_eq mf,f8 _ hlt (by omega),rdW_of_mem_eq hm7,ht4]
    · simp only [he,if_false]
      exact ⟨pf,by rw [rdW_of_mem_eq mf,w8,l7]⟩

theorem run_bkz_tour_start {regions : MemoryRegions} {s : State} {ctrl : Nat}
    (h24 : BufOk regions (ctrl+24) 1 true)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2390)) (h2 : s.getReg .x2 = BitVec.ofNat 64 ctrl) :
    ∃ sf : State, GuardedRunsLe regions s sf 1 1 ∧ sf.pc = BitVec.ofNat 64 (4096+4*2391) ∧
      rdW sf (ctrl+24) = 0#64 ∧ MemExcept s sf (fun u => u=ctrl+24) ∧
      (∀ r, sf.getReg r = s.getReg r) := by
  have w24 := h24.word (i := 0) (by decide)
  simp only [Nat.mul_zero,add_zero] at w24
  obtain ⟨sf,rf,pf,wf,ff,gf⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24)
    (by decide) hpc dec_2390 (by rw [h2]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide))
    w24.1 w24.2.1 w24.2.2
  exact ⟨sf,GuardedRunsLe.of_exact rf,pf,by rw [wf,getReg_x0],ff,gf⟩

#print axioms run_bkz_tour_start
#print axioms run_bkz_tour_next
#print axioms run_bkz_block_next
#print axioms run_bkz_block_guard
end HermiteSVP.Gen
