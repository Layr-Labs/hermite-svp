import Submission.BKZInsertReconstruct
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Copy the reconstructed vector, stored in Btmp, into the free row. -/
theorem run_bkz_insert_copy {regions : MemoryRegions} (n : Nat)
    {s : State} {src dst c stride : Nat} (hstr : stride = 8*(c+n)) (hlim : stride < 2^63)
    (hsep : dst+stride ≤ src)
    (hs : BufOk regions (src+8*c) n false) (hd : BufOk regions (dst+8*c) n true)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2464))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (8*c))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 stride)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 src)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 dst) :
    ∃ sf : State, GuardedRunsLe regions s sf (7*n+1) (7*n+1) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2471) ∧
      MemOnlyIn s sf (dst+8*c) (dst+stride) ∧
      (∀ j < n, rdW sf (dst+8*(c+j)) = rdW s (src+8*(c+j))) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x29 → sf.getReg r = s.getReg r) := by
  induction n generalizing s c with
  | zero =>
    have hh : stride = 8*c := by simpa using hstr
    obtain ⟨sf,rf,pf,mf,gf⟩ := step_br_ex (regions := regions) (s := s) (idx := 2464) (target := 2471)
      (by decide) hpc dec_2464 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h29,h27,hh,bv64_bge_true_of_ge le_rfl (by omega),hpc]; rfl)
    exact ⟨sf,GuardedRunsLe.of_exact rf,pf,MemOnlyIn.of_mem_eq mf _ _,by omega,fun r _ _ _ _ => gf r⟩
  | succ n ih =>
    have hs0 := hs.word (i := 0) (by omega)
    have hd0 := hd.word (i := 0) (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at hs0 hd0
    obtain ⟨s1,r1,p1,m1,g1⟩ := step_br_ex (regions := regions) (s := s) (idx := 2464) (target := 2465)
      (by decide) hpc dec_2464 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h29,h27,bv64_bge_false_of_lt (by omega : 8*c < stride) hlim,hpc,pc_add4]; rfl)
    obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_add_nat_ex (idx := 2465) (rd := .x5)
      (by decide) p1 dec_2465 ((g1 .x20).trans h20) ((g1 .x29).trans h29) (by decide)
    obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_ld_ex (regions := regions) (s := s2) (idx := 2466) (addr := src+8*c)
      (by decide) p2 dec_2466 (by rw [l2,sext12_zero,BitVec.add_zero]) hs0.1 hs0.2.1 hs0.2.2 (by decide)
    obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_add_nat_ex (idx := 2467) (rd := .x7)
      (by decide) p3 dec_2467 (by rw [g3 .x28 (by decide),g2 .x28 (by decide),g1 .x28,h28])
      (by rw [g3 .x29 (by decide),g2 .x29 (by decide),g1 .x29,h29]) (by decide)
    obtain ⟨s5,r5,p5,w5,m5,g5⟩ := step_sd_ex (regions := regions) (s := s4) (idx := 2468) (addr := dst+8*c)
      (by decide) p4 dec_2468 (by rw [l4,sext12_zero,BitVec.add_zero]) hd0.1 hd0.2.1 hd0.2.2
    have h5c : s5.getReg .x29 = BitVec.ofNat 64 (8*c) := by rw [g5 .x29,g4 .x29 (by decide),g3 .x29 (by decide),g2 .x29 (by decide),g1 .x29,h29]
    obtain ⟨s6,r6,p6,m6,l6,g6⟩ := step_addi_nat_ex (idx := 2469) (rd := .x29) (off := 8)
      (by decide) p5 dec_2469 h5c (by decide) (by decide) (by decide)
    obtain ⟨s7,r7,p7,m7,g7⟩ := step_j_ex (regions := regions) (s := s6) (idx := 2470) (target := 2464)
      (by decide) p6 dec_2470 (pc_jal_bwd (idx := 2470) (target := 2464) (off := 2097128) (by decide) (by decide) (by decide) (by decide))
    have h7c : s7.getReg .x29 = BitVec.ofNat 64 (8*(c+1)) := by rw [g7 .x29,l6]; congr 1
    have h7frame : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x29 → s7.getReg r = s.getReg r := by
      intro r h5 h6 h7 h29
      rw [g7 r,g6 r h29,g5 r,g4 r h7,g3 r h6,g2 r h5,g1 r]
    have h7write : rdW s7 (dst+8*c) = rdW s (src+8*c) := by
      rw [rdW_of_mem_eq m7,rdW_of_mem_eq m6,w5,g4 .x6 (by decide),l3,rdW_of_mem_eq m2,rdW_of_mem_eq m1]
    have h7rest : ∀ u < 2^64, u ≠ dst+8*c → rdW s7 u = rdW s u := by
      intro u hu hne
      rw [rdW_of_mem_eq m7,rdW_of_mem_eq m6,m5 u hu hne,rdW_of_mem_eq m4,rdW_of_mem_eq m3,rdW_of_mem_eq m2,rdW_of_mem_eq m1]
    have hss : BufOk regions (src+8*(c+1)) n false := by
      have hh := hs.sub (off := 1) (n := n) (by omega)
      convert hh using 1 <;> omega
    have hds : BufOk regions (dst+8*(c+1)) n true := by
      have hh := hd.sub (off := 1) (n := n) (by omega)
      convert hh using 1 <;> omega
    obtain ⟨sf,rf,pf,mf,wf,gf⟩ := ih (c:=c+1) (by omega) hss hds p7 h7c
      ((h7frame .x27 (by decide) (by decide) (by decide) (by decide)).trans h27)
      ((h7frame .x20 (by decide) (by decide) (by decide) (by decide)).trans h20)
      ((h7frame .x28 (by decide) (by decide) (by decide) (by decide)).trans h28)
    have hr := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo rf
    refine ⟨sf,hr.mono (by omega) (by omega),pf,?_,?_,?_⟩
    · intro u hu hdisj
      rw [mf u hu (by omega),h7rest u hu (by omega)]
    · intro j hj
      cases j with
      | zero => rw [Nat.add_zero,mf _ (by have := hd.lt_pow64; omega) (by omega),h7write]
      | succ j =>
        rw [show c+(j+1)=c+1+j by omega,wf j (by omega),h7rest _ (by have := hs.lt_pow64; omega) (by omega)]
    · intro r hr5 hr6 hr7 hr29
      rw [gf r hr5 hr6 hr7 hr29,h7frame r hr5 hr6 hr7 hr29]

#print axioms run_bkz_insert_copy
end HermiteSVP.Gen
