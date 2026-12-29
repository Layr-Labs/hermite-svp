import Submission.BKZRemoveLoop
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option autoImplicit false
set_option maxHeartbeats 0
theorem run_bkz_compress_d {regions : MemoryRegions} (n : Nat)
    {s : State} {dst src : Nat}
    (hsep : dst+8 ≤ src) (hlim : src+8*n < 2^63)
    (hdst : BufOk regions dst n true) (hsrc : BufOk regions src n false)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2481))
    (h6 : s.getReg .x5 = BitVec.ofNat 64 dst)
    (h7 : s.getReg .x6 = BitVec.ofNat 64 src)
    (h28 : s.getReg .x7 = BitVec.ofNat 64 (src+8*n)) :
    ∃ sf : State, GuardedRunsLe regions s sf (6*n+1) (6*n+1) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2487) ∧
      sf.getReg .x5 = BitVec.ofNat 64 (dst+8*n) ∧
      sf.getReg .x6 = BitVec.ofNat 64 (src+8*n) ∧
      MemOnlyIn s sf dst (dst+8*n) ∧
      (∀ j < n, rdW sf (dst+8*j) = rdW s (src+8*j)) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x28 → sf.getReg r = s.getReg r) := by
  induction n generalizing s dst src with
  | zero =>
    have h28' : s.getReg .x7 = BitVec.ofNat 64 src := by simpa using h28
    obtain ⟨sf, rf, hpf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := s) (idx := 2481) (target := 2487)
      (by decide) hpc dec_2481 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h7,h28',bv64_bge_true_of_ge le_rfl (by omega),hpc]; rfl)
    exact ⟨sf, GuardedRunsLe.of_exact rf, hpf, by simpa using (hrf .x5).trans h6,
      by simpa using (hrf .x6).trans h7, MemOnlyIn.of_mem_eq hmf _ _, by omega, fun r _ _ _ => hrf r⟩
  | succ n ih =>
    have hsrcword := hsrc.word (i := 0) (by omega)
    have hdstword := hdst.word (i := 0) (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at hsrcword hdstword
    obtain ⟨s1,r1,p1,m1,g1⟩ := step_br_ex (regions := regions) (s := s) (idx := 2481) (target := 2482)
      (by decide) hpc dec_2481 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h7,h28,bv64_bge_false_of_lt (by omega : src < src+8*(n+1)) hlim,hpc,pc_add4]; rfl)
    obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 2482) (addr := src)
      (by decide) p1 dec_2482 (by rw [(g1 .x6).trans h7,sext12_zero,BitVec.add_zero])
      hsrcword.1 hsrcword.2.1 hsrcword.2.2 (by decide)
    obtain ⟨s3,r3,p3,w3,m3,g3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 2483) (addr := dst)
      (by decide) p2 dec_2483 (by rw [(g2 .x5 (by decide)).trans ((g1 .x5).trans h6),sext12_zero,BitVec.add_zero])
      hdstword.1 hdstword.2.1 hdstword.2.2
    have h3dst : s3.getReg .x5 = BitVec.ofNat 64 dst := (g3 .x5).trans ((g2 .x5 (by decide)).trans ((g1 .x5).trans h6))
    have h3src : s3.getReg .x6 = BitVec.ofNat 64 src := (g3 .x6).trans ((g2 .x6 (by decide)).trans ((g1 .x6).trans h7))
    obtain ⟨s4,r4,p4,m4,h4src,g4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 2484)
      (rd := .x6) (val := BitVec.ofNat 64 (src+8)) (by decide) p3 dec_2484 rfl (by simp) (by simp)
      ⟨by simp,by simp,by simp⟩ (by
        dsimp only [execInstrBr]; rw [h3src]
        exact congrArg (fun v => (s3.setReg .x6 v).setPC (s3.pc+4)) (bv64_add_sext12_nat (a := src) (off := 8) (by decide))) (by decide)
    obtain ⟨s5,r5,p5,m5,h5dst,g5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 2485)
      (rd := .x5) (val := BitVec.ofNat 64 (dst+8)) (by decide) p4 dec_2485 rfl (by simp) (by simp)
      ⟨by simp,by simp,by simp⟩ (by
        dsimp only [execInstrBr]; rw [(g4 .x5 (by decide)).trans h3dst]
        exact congrArg (fun v => (s4.setReg .x5 v).setPC (s4.pc+4)) (bv64_add_sext12_nat (a := dst) (off := 8) (by decide))) (by decide)
    obtain ⟨s6,r6,p6,m6,g6⟩ := step_j_ex (regions := regions) (s := s5) (idx := 2486) (target := 2481)
      (by decide) p5 dec_2486 (pc_jal_bwd (idx := 2486) (target := 2481) (off := 2097132) (by decide) (by decide) (by decide) (by decide))
    have h6dst := (g6 .x5).trans h5dst
    have h6src := (g6 .x6).trans ((g5 .x6 (by decide)).trans h4src)
    have h6end : s6.getReg .x7 = BitVec.ofNat 64 (src+8+8*n) := by
      rw [g6 .x7,g5 .x7 (by decide),g4 .x7 (by decide),g3 .x7,g2 .x7 (by decide),g1 .x7,h28]
      congr 1; omega
    have h6write : rdW s6 dst = rdW s src := by
      rw [rdW_of_mem_eq m6,rdW_of_mem_eq m5,rdW_of_mem_eq m4,w3,l2,rdW_of_mem_eq m1]
    have h6rest : ∀ a < 2^64, a ≠ dst → rdW s6 a = rdW s a := by
      intro a ha hne
      rw [rdW_of_mem_eq m6,rdW_of_mem_eq m5,rdW_of_mem_eq m4,m3 a ha hne,rdW_of_mem_eq m2,rdW_of_mem_eq m1]
    have hdsub : BufOk regions (dst+8) n true := by simpa using hdst.sub (off := 1) (n := n) (by omega)
    have hssub : BufOk regions (src+8) n false := by simpa using hsrc.sub (off := 1) (n := n) (by omega)
    obtain ⟨sf,rf,pf,hfd,hfs,mf,wf,gf⟩ := ih (by omega) (by omega) hdsub hssub p6 h6dst h6src h6end
    have hr := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo rf
    refine ⟨sf,hr.mono (by omega) (by simp only [instructionCycles]; omega),pf,?_,?_,?_,?_,?_⟩
    · rw [← show dst+8+8*n = dst+8*(n+1) by omega]; exact hfd
    · rw [← show src+8+8*n = src+8*(n+1) by omega]; exact hfs
    · intro a ha hdisj
      rw [mf a ha (by omega),h6rest a ha (by omega)]
    · intro j hj
      cases j with
      | zero => simpa using (mf dst (by omega) (by omega)).trans h6write
      | succ j =>
        rw [show dst+8*(j+1) = dst+8+8*j by omega,wf j (by omega),h6rest _ (by omega) (by omega)]
        congr 1; omega
    · intro r hr6 hr7 hr29
      rw [gf r hr6 hr7 hr29, g6 r,g5 r hr6,g4 r hr7,g3 r,g2 r hr29,g1 r]

theorem run_bkz_compress_mu {regions : MemoryRegions} (n : Nat)
    {s : State} {dst src : Nat}
    (hsep : dst+8 ≤ src) (hlim : src+8*n < 2^63)
    (hdst : BufOk regions dst n true) (hsrc : BufOk regions src n false)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2496))
    (h6 : s.getReg .x5 = BitVec.ofNat 64 dst)
    (h7 : s.getReg .x6 = BitVec.ofNat 64 src)
    (h28 : s.getReg .x7 = BitVec.ofNat 64 (src+8*n)) :
    ∃ sf : State, GuardedRunsLe regions s sf (6*n+1) (6*n+1) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2502) ∧
      sf.getReg .x5 = BitVec.ofNat 64 (dst+8*n) ∧
      sf.getReg .x6 = BitVec.ofNat 64 (src+8*n) ∧
      MemOnlyIn s sf dst (dst+8*n) ∧
      (∀ j < n, rdW sf (dst+8*j) = rdW s (src+8*j)) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x28 → sf.getReg r = s.getReg r) := by
  induction n generalizing s dst src with
  | zero =>
    have h28' : s.getReg .x7 = BitVec.ofNat 64 src := by simpa using h28
    obtain ⟨sf, rf, hpf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := s) (idx := 2496) (target := 2502)
      (by decide) hpc dec_2496 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h7,h28',bv64_bge_true_of_ge le_rfl (by omega),hpc]; rfl)
    exact ⟨sf, GuardedRunsLe.of_exact rf, hpf, by simpa using (hrf .x5).trans h6,
      by simpa using (hrf .x6).trans h7, MemOnlyIn.of_mem_eq hmf _ _, by omega, fun r _ _ _ => hrf r⟩
  | succ n ih =>
    have hsrcword := hsrc.word (i := 0) (by omega)
    have hdstword := hdst.word (i := 0) (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at hsrcword hdstword
    obtain ⟨s1,r1,p1,m1,g1⟩ := step_br_ex (regions := regions) (s := s) (idx := 2496) (target := 2497)
      (by decide) hpc dec_2496 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h7,h28,bv64_bge_false_of_lt (by omega : src < src+8*(n+1)) hlim,hpc,pc_add4]; rfl)
    obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 2497) (addr := src)
      (by decide) p1 dec_2497 (by rw [(g1 .x6).trans h7,sext12_zero,BitVec.add_zero])
      hsrcword.1 hsrcword.2.1 hsrcword.2.2 (by decide)
    obtain ⟨s3,r3,p3,w3,m3,g3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 2498) (addr := dst)
      (by decide) p2 dec_2498 (by rw [(g2 .x5 (by decide)).trans ((g1 .x5).trans h6),sext12_zero,BitVec.add_zero])
      hdstword.1 hdstword.2.1 hdstword.2.2
    have h3dst : s3.getReg .x5 = BitVec.ofNat 64 dst := (g3 .x5).trans ((g2 .x5 (by decide)).trans ((g1 .x5).trans h6))
    have h3src : s3.getReg .x6 = BitVec.ofNat 64 src := (g3 .x6).trans ((g2 .x6 (by decide)).trans ((g1 .x6).trans h7))
    obtain ⟨s4,r4,p4,m4,h4src,g4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 2499)
      (rd := .x6) (val := BitVec.ofNat 64 (src+8)) (by decide) p3 dec_2499 rfl (by simp) (by simp)
      ⟨by simp,by simp,by simp⟩ (by
        dsimp only [execInstrBr]; rw [h3src]
        exact congrArg (fun v => (s3.setReg .x6 v).setPC (s3.pc+4)) (bv64_add_sext12_nat (a := src) (off := 8) (by decide))) (by decide)
    obtain ⟨s5,r5,p5,m5,h5dst,g5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 2500)
      (rd := .x5) (val := BitVec.ofNat 64 (dst+8)) (by decide) p4 dec_2500 rfl (by simp) (by simp)
      ⟨by simp,by simp,by simp⟩ (by
        dsimp only [execInstrBr]; rw [(g4 .x5 (by decide)).trans h3dst]
        exact congrArg (fun v => (s4.setReg .x5 v).setPC (s4.pc+4)) (bv64_add_sext12_nat (a := dst) (off := 8) (by decide))) (by decide)
    obtain ⟨s6,r6,p6,m6,g6⟩ := step_j_ex (regions := regions) (s := s5) (idx := 2501) (target := 2496)
      (by decide) p5 dec_2501 (pc_jal_bwd (idx := 2501) (target := 2496) (off := 2097132) (by decide) (by decide) (by decide) (by decide))
    have h6dst := (g6 .x5).trans h5dst
    have h6src := (g6 .x6).trans ((g5 .x6 (by decide)).trans h4src)
    have h6end : s6.getReg .x7 = BitVec.ofNat 64 (src+8+8*n) := by
      rw [g6 .x7,g5 .x7 (by decide),g4 .x7 (by decide),g3 .x7,g2 .x7 (by decide),g1 .x7,h28]
      congr 1; omega
    have h6write : rdW s6 dst = rdW s src := by
      rw [rdW_of_mem_eq m6,rdW_of_mem_eq m5,rdW_of_mem_eq m4,w3,l2,rdW_of_mem_eq m1]
    have h6rest : ∀ a < 2^64, a ≠ dst → rdW s6 a = rdW s a := by
      intro a ha hne
      rw [rdW_of_mem_eq m6,rdW_of_mem_eq m5,rdW_of_mem_eq m4,m3 a ha hne,rdW_of_mem_eq m2,rdW_of_mem_eq m1]
    have hdsub : BufOk regions (dst+8) n true := by simpa using hdst.sub (off := 1) (n := n) (by omega)
    have hssub : BufOk regions (src+8) n false := by simpa using hsrc.sub (off := 1) (n := n) (by omega)
    obtain ⟨sf,rf,pf,hfd,hfs,mf,wf,gf⟩ := ih (by omega) (by omega) hdsub hssub p6 h6dst h6src h6end
    have hr := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo rf
    refine ⟨sf,hr.mono (by omega) (by simp only [instructionCycles]; omega),pf,?_,?_,?_,?_,?_⟩
    · rw [← show dst+8+8*n = dst+8*(n+1) by omega]; exact hfd
    · rw [← show src+8+8*n = src+8*(n+1) by omega]; exact hfs
    · intro a ha hdisj
      rw [mf a ha (by omega),h6rest a ha (by omega)]
    · intro j hj
      cases j with
      | zero => simpa using (mf dst (by omega) (by omega)).trans h6write
      | succ j =>
        rw [show dst+8*(j+1) = dst+8+8*j by omega,wf j (by omega),h6rest _ (by omega) (by omega)]
        congr 1; omega
    · intro r hr6 hr7 hr29
      rw [gf r hr6 hr7 hr29, g6 r,g5 r hr6,g4 r hr7,g3 r,g2 r hr29,g1 r]

#print axioms run_bkz_compress_d
#print axioms run_bkz_compress_mu
end HermiteSVP.Gen
