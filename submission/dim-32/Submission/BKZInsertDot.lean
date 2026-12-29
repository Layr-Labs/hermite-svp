import Mathlib.Data.BitVec
import Submission.BKZFetch
import Submission.BigIntLeaf
import Submission.FPHelpers
import Submission.BKZInsertMath

/-! Exact multiply-add loop in the physical reconstruction of the projected
block minimizer. Arithmetic is proved first as a modular 64-bit identity;
insertion_sum_fits supplies the signed interpretation when needed. -/
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

theorem run_bkz_insert_dot (n : Nat) {regions : MemoryRegions} {s : State}
    {j cp bp stride : Nat} {acc : BitVec 64}
    (hj : j+n < 2^63) (hc : BufOk regions cp n false)
    (hb : ∀ t < n, BufOk regions (bp+stride*t) 1 false)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2441))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 j)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (j+n))
    (h10 : s.getReg .x10 = BitVec.ofNat 64 cp)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 bp)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 stride)
    (h30 : s.getReg .x30 = acc) :
    ∃ sf : State, GuardedRunsLe regions s sf (10*n+1) (10*n+1) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2450) ∧ sf.mem = s.mem ∧
      sf.getReg .x30 = acc + ∑ t ∈ Finset.range n, rdW s (cp+8*t) * rdW s (bp+stride*t) ∧
      (∀ r, r ≠ .x31 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x30 →
        sf.getReg r = s.getReg r) := by
  induction n generalizing s j cp bp acc with
  | zero =>
    have h6' : s.getReg .x6 = BitVec.ofNat 64 j := by simpa using h6
    obtain ⟨sf,rf,pf,mf,gf⟩ := step_br_ex (regions := regions) (s := s) (idx := 2441) (target := 2450)
      (by decide) hpc dec_2441 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h31,h6',bv64_bge_true_of_ge le_rfl (by omega),hpc]; rfl)
    exact ⟨sf,GuardedRunsLe.of_exact rf,pf,mf,by simpa using (gf .x30).trans h30,fun r _ _ _ _ _ _ => gf r⟩
  | succ n ih =>
    have hwc := hc.word (i := 0) (by omega)
    have hwb := (hb 0 (by omega)).word (i := 0) (by decide)
    simp only [Nat.mul_zero,Nat.add_zero] at hwc hwb
    obtain ⟨s1,r1,p1,m1,g1⟩ := step_br_ex (regions := regions) (s := s) (idx := 2441) (target := 2442)
      (by decide) hpc dec_2441 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h31,h6,bv64_bge_false_of_lt (by omega : j < j+(n+1)) hj,hpc,pc_add4]; rfl)
    obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 2442) (addr := cp)
      (by decide) p1 dec_2442 (by rw [(g1 .x10).trans h10,sext12_zero,BitVec.add_zero])
      hwc.1 hwc.2.1 hwc.2.2 (by decide)
    obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_ld_ex (regions := regions) (s := s2) (idx := 2443) (addr := bp)
      (by decide) p2 dec_2443 (by rw [(g2 .x11 (by decide)).trans ((g1 .x11).trans h11),sext12_zero,BitVec.add_zero])
      hwb.1 hwb.2.1 hwb.2.2 (by decide)
    have h3x12 : s3.getReg .x12 = rdW s cp := by rw [g3 .x12 (by decide),l2,rdW_of_mem_eq m1]
    have h3x13 : s3.getReg .x13 = rdW s bp := by rw [l3,rdW_of_mem_eq m2,rdW_of_mem_eq m1]
    obtain ⟨s4,r4,p4,m4,h4,g4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 2444)
      (rd := .x12) (val := rdW s cp * rdW s bp) (by decide) p3 dec_2444 rfl (by simp) (by simp)
      ⟨by simp,by simp,by simp⟩ (by dsimp only [execInstrBr]; rw [h3x12,h3x13]) (by decide)
    have h4acc : s4.getReg .x30 = acc := by rw [g4 .x30 (by decide),g3 .x30 (by decide),g2 .x30 (by decide),g1 .x30,h30]
    obtain ⟨s5,r5,p5,m5,h5,g5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 2445)
      (rd := .x30) (val := acc+rdW s cp * rdW s bp) (by decide) p4 dec_2445 rfl (by simp) (by simp)
      ⟨by simp,by simp,by simp⟩ (by dsimp only [execInstrBr]; rw [h4acc,h4]) (by decide)
    have h5j : s5.getReg .x31 = BitVec.ofNat 64 j := by rw [g5 .x31 (by decide),g4 .x31 (by decide),g3 .x31 (by decide),g2 .x31 (by decide),g1 .x31,h31]
    obtain ⟨s6,r6,p6,m6,h6j,g6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 2446)
      (rd := .x31) (val := BitVec.ofNat 64 (j+1)) (by decide) p5 dec_2446 rfl (by simp) (by simp)
      ⟨by simp,by simp,by simp⟩ (by
        dsimp only [execInstrBr]; rw [h5j]
        exact congrArg (fun v => (s5.setReg .x31 v).setPC (s5.pc+4)) (bv64_add_sext12_nat (a := j) (off := 1) (by decide))) (by decide)
    have h6c : s6.getReg .x10 = BitVec.ofNat 64 cp := by rw [g6 .x10 (by decide),g5 .x10 (by decide),g4 .x10 (by decide),g3 .x10 (by decide),g2 .x10 (by decide),g1 .x10,h10]
    obtain ⟨s7,r7,p7,m7,h7c,g7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 2447)
      (rd := .x10) (val := BitVec.ofNat 64 (cp+8)) (by decide) p6 dec_2447 rfl (by simp) (by simp)
      ⟨by simp,by simp,by simp⟩ (by
        dsimp only [execInstrBr]; rw [h6c]
        exact congrArg (fun v => (s6.setReg .x10 v).setPC (s6.pc+4)) (bv64_add_sext12_nat (a := cp) (off := 8) (by decide))) (by decide)
    have h7b : s7.getReg .x11 = BitVec.ofNat 64 bp := by rw [g7 .x11 (by decide),g6 .x11 (by decide),g5 .x11 (by decide),g4 .x11 (by decide),g3 .x11 (by decide),g2 .x11 (by decide),g1 .x11,h11]
    have h7st : s7.getReg .x27 = BitVec.ofNat 64 stride := by rw [g7 .x27 (by decide),g6 .x27 (by decide),g5 .x27 (by decide),g4 .x27 (by decide),g3 .x27 (by decide),g2 .x27 (by decide),g1 .x27,h27]
    obtain ⟨s8,r8,p8,m8,h8b,g8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 2448)
      (rd := .x11) (val := BitVec.ofNat 64 (bp+stride)) (by decide) p7 dec_2448 rfl (by simp) (by simp)
      ⟨by simp,by simp,by simp⟩ (by dsimp only [execInstrBr]; rw [h7b,h7st,bv64_add]) (by decide)
    obtain ⟨s9,r9,p9,m9,g9⟩ := step_j_ex (regions := regions) (s := s8) (idx := 2449) (target := 2441)
      (by decide) p8 dec_2449 (pc_jal_bwd (idx := 2449) (target := 2441) (off := 2097120) (by decide) (by decide) (by decide) (by decide))
    have h9j := (g9 .x31).trans ((g8 .x31 (by decide)).trans ((g7 .x31 (by decide)).trans h6j))
    have h9c := (g9 .x10).trans ((g8 .x10 (by decide)).trans h7c)
    have h9b := (g9 .x11).trans h8b
    have h9st := (g9 .x27).trans ((g8 .x27 (by decide)).trans h7st)
    have h9a : s9.getReg .x30 = acc+rdW s cp*rdW s bp := by rw [g9 .x30,g8 .x30 (by decide),g7 .x30 (by decide),g6 .x30 (by decide),h5]
    have h9end : s9.getReg .x6 = BitVec.ofNat 64 (j+1+n) := by
      rw [g9 .x6,g8 .x6 (by decide),g7 .x6 (by decide),g6 .x6 (by decide),g5 .x6 (by decide),g4 .x6 (by decide),g3 .x6 (by decide),g2 .x6 (by decide),g1 .x6,h6]
      congr 1; omega
    have hcsub : BufOk regions (cp+8) n false := by simpa using hc.sub (off := 1) (n := n) (by omega)
    have hbsub : ∀ t < n, BufOk regions (bp+stride+stride*t) 1 false := by
      intro t ht; have h := hb (t+1) (by omega)
      rwa [Nat.mul_add,Nat.mul_one,show bp+(stride*t+stride) = bp+stride+stride*t by omega] at h
    obtain ⟨sf,rf,pf,mf,af,gf⟩ := ih (by omega) hcsub hbsub p9 h9j h9end h9c h9b h9st h9a
    have hm : s9.mem = s.mem := m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))))
    have hr := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
    refine ⟨sf,(hr.thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),pf,mf.trans hm,?_,?_⟩
    · rw [af,Finset.sum_range_succ']
      simp only [Nat.mul_zero,Nat.add_zero,rdW_of_mem_eq hm]
      rw [show (∑ t ∈ Finset.range n, rdW s (cp+8+8*t)*rdW s (bp+stride+stride*t)) =
          ∑ t ∈ Finset.range n, rdW s (cp+8*(t+1))*rdW s (bp+stride*(t+1)) from by
          apply Finset.sum_congr rfl
          intro t ht
          simp only [Nat.mul_add,Nat.mul_one]
          rw [show cp+8+8*t = cp+(8*t+8) by omega,show bp+stride+stride*t = bp+(stride*t+stride) by omega]]
      ac_rfl
    · intro r hr31 hr10 hr11 hr12 hr13 hr30
      rw [gf r hr31 hr10 hr11 hr12 hr13 hr30,g9 r,g8 r hr11,g7 r hr10,g6 r hr31,g5 r hr30,g4 r hr12,g3 r hr13,g2 r hr12,g1 r]

#print axioms run_bkz_insert_dot
end HermiteSVP.Gen
