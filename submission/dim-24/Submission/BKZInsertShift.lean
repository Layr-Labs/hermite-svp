import Submission.BKZInsertDot
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option autoImplicit false
set_option maxHeartbeats 0

theorem bv64_sub8 (a : Nat) (ha : 8 ≤ a) (hlt : a < 2^64) :
    BitVec.ofNat 64 a + signExtend12 (4088 : BitVec 12) = BitVec.ofNat 64 (a-8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      show (signExtend12 (4088 : BitVec 12)).toNat = 2^64-8 by decide]
  omega

/-- Shift the old basis suffix upward, in reverse order. The exact
overlapping copy reads every source word before it can be overwritten. -/
theorem run_bkz_insert_shift {regions : MemoryRegions} (n : Nat)
    {s : State} {src stride : Nat} (hsrc8 : 8 ≤ src) (hstride : 8 ≤ stride)
    (hlim : src+stride+8*n < 2^64)
    (hsrc : BufOk regions src n false) (hdst : BufOk regions (src+stride) n true)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2457))
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (src+8*n-8))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 src)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 stride) :
    ∃ sf : State, GuardedRunsLe regions s sf (6*n+1) (6*n+1) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2463) ∧
      MemOnlyIn s sf (src+stride) (src+stride+8*n) ∧
      (∀ j < n, rdW sf (src+stride+8*j) = rdW s (src+8*j)) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → sf.getReg r = s.getReg r) := by
  induction n generalizing s with
  | zero =>
    have h5' : s.getReg .x5 = BitVec.ofNat 64 (src-8) := by simpa using h5
    obtain ⟨sf,rf,pf,mf,gf⟩ := step_br_ex (regions := regions) (s := s) (idx := 2457) (target := 2463)
      (by decide) hpc dec_2457 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h5',h28]; have h : (BitVec.ofNat 64 (src-8)).ult (BitVec.ofNat 64 src) = true :=
            (bv64_ult_iff _ _).mpr (by rw [bv64_toNat_eq (by omega),bv64_toNat_eq (by omega)]; omega)
          rw [h,hpc]; rfl)
    exact ⟨sf,GuardedRunsLe.of_exact rf,pf,MemOnlyIn.of_mem_eq mf _ _,by omega,fun r _ _ _ => gf r⟩
  | succ n ih =>
    let p := src+8*n
    have h5p : s.getReg .x5 = BitVec.ofNat 64 p := by rw [h5]; congr 1
    have hs := hsrc.word (i := n) (by omega)
    have hd := hdst.word (i := n) (by omega)
    have hpd : src+stride+8*n = p+stride := by dsimp [p]; omega
    rw [hpd] at hd
    obtain ⟨s1,r1,p1,m1,g1⟩ := step_br_ex (regions := regions) (s := s) (idx := 2457) (target := 2458)
      (by decide) hpc dec_2457 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h5p,h28]; have h : (BitVec.ofNat 64 p).ult (BitVec.ofNat 64 src) = false := by
            rw [BitVec.ult,bv64_toNat_eq (by dsimp [p]; omega),bv64_toNat_eq (by omega)]; try simp [p]
          rw [h,hpc,pc_add4]; rfl)
    obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 2458) (addr := p)
      (by decide) p1 dec_2458 (by rw [(g1 .x5).trans h5p,sext12_zero,BitVec.add_zero])
      hs.1 hs.2.1 hs.2.2 (by decide)
    obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_add_nat_ex (idx := 2459) (rd := .x7)
      (by decide) p2 dec_2459 ((g2 .x5 (by decide)).trans ((g1 .x5).trans h5p))
      ((g2 .x27 (by decide)).trans ((g1 .x27).trans h27)) (by decide)
    obtain ⟨s4,r4,p4,w4,m4,g4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 2460) (addr := p+stride)
      (by decide) p3 dec_2460 (by rw [l3,sext12_zero,BitVec.add_zero]) hd.1 hd.2.1 hd.2.2
    have h4p : s4.getReg .x5 = BitVec.ofNat 64 p := by rw [g4 .x5,g3 .x5 (by decide),g2 .x5 (by decide),g1 .x5,h5p]
    obtain ⟨s5,r5,p5,m5,l5,g5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 2461)
      (rd := .x5) (val := BitVec.ofNat 64 (p-8)) (by decide) p4 dec_2461 rfl (by simp) (by simp)
      ⟨by simp,by simp,by simp⟩
      (by dsimp only [execInstrBr]; rw [h4p,bv64_sub8 p (by dsimp [p]; omega) (by dsimp [p]; omega)]) (by decide)
    obtain ⟨s6,r6,p6,m6,g6⟩ := step_j_ex (regions := regions) (s := s5) (idx := 2462) (target := 2457)
      (by decide) p5 dec_2462 (pc_jal_bwd (idx := 2462) (target := 2457) (off := 2097132) (by decide) (by decide) (by decide) (by decide))
    have h6p : s6.getReg .x5 = BitVec.ofNat 64 (src+8*n-8) := (g6 .x5).trans l5
    have h6write : rdW s6 (p+stride) = rdW s p := by
      rw [rdW_of_mem_eq m6,rdW_of_mem_eq m5,w4,g3 .x6 (by decide),l2,rdW_of_mem_eq m1]
    have h6rest : ∀ a < 2^64, a ≠ p+stride → rdW s6 a = rdW s a := by
      intro a ha hne
      rw [rdW_of_mem_eq m6,rdW_of_mem_eq m5,m4 a ha hne,rdW_of_mem_eq m3,rdW_of_mem_eq m2,rdW_of_mem_eq m1]
    obtain ⟨sf,rf,pf,mf,wf,gf⟩ := ih (by omega)
      (by simpa using hsrc.sub (off := 0) (n := n) (by omega))
      (by simpa using hdst.sub (off := 0) (n := n) (by omega)) p6 h6p
      (by rw [g6 .x28,g5 .x28 (by decide),g4 .x28,g3 .x28 (by decide),g2 .x28 (by decide),g1 .x28,h28])
      (by rw [g6 .x27,g5 .x27 (by decide),g4 .x27,g3 .x27 (by decide),g2 .x27 (by decide),g1 .x27,h27])
    have hr := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo rf
    refine ⟨sf,hr.mono (by omega) (by simp only [instructionCycles]; omega),pf,?_,?_,?_⟩
    · intro a ha hdisj
      rw [mf a ha (by omega),h6rest a ha (by dsimp [p]; omega)]
    · intro j hj
      by_cases hjn : j=n
      · subst j
        rw [hpd,mf _ (by dsimp [p]; omega) (by dsimp [p]; omega),h6write]
      · rw [wf j (by omega),h6rest _ (by omega) (by dsimp [p]; omega)]
    · intro r hr5 hr6 hr7
      rw [gf r hr5 hr6 hr7,g6 r,g5 r hr5,g4 r,g3 r hr7,g2 r hr6,g1 r]

#print axioms run_bkz_insert_shift
end HermiteSVP.Gen
