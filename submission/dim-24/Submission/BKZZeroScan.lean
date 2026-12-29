import Submission.BKZFetch
import Submission.BigIntLeaf
import Submission.FPHelpers

/-! Exact zero test before deletion of a dependent row. A row is deleted
only when every stored limb is zero; a zero diagonal alone is not enough. -/
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option autoImplicit false
set_option maxHeartbeats 0

theorem run_bkz_zero_scan {regions : MemoryRegions} (n : Nat)
    {s : State} {src : Nat}
    (hn : 0 < n) (hlim : src+8*n < 2^63)
    (hsrc : BufOk regions src n false)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2340))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 src)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (src+8*n)) :
    ∃ sf : State, GuardedRunsLe regions s sf (4*n) (4*n) ∧
      (sf.pc = BitVec.ofNat 64 (4096+4*2344) ∧ (∀ j < n, rdW s (src+8*j) = 0#64) ∨
       sf.pc = BitVec.ofNat 64 (4096+4*2355) ∧ (∃ j < n, rdW s (src+8*j) ≠ 0#64)) ∧
      sf.mem = s.mem ∧
      (∀ r, r ≠ .x28 → r ≠ .x29 → sf.getReg r = s.getReg r) := by
  induction n generalizing s src with
  | zero => omega
  | succ n ih =>
    have hw := hsrc.word (i := 0) (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at hw
    obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 2340) (addr := src)
      (by decide) hpc dec_2340 (by rw [h28,sext12_zero,BitVec.add_zero]) hw.1 hw.2.1 hw.2.2 (by decide)
    by_cases hz : rdW s src = 0#64
    · obtain ⟨s2,r2,p2,m2,g2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 2341) (target := 2342)
        (by decide) p1 dec_2341 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [l1,hz,getReg_x0,p1,pc_add4]; rfl)
      obtain ⟨s3,r3,p3,m3,h3,g3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 2342)
        (rd := .x28) (val := BitVec.ofNat 64 (src+8)) (by decide) p2 dec_2342 rfl (by simp) (by simp)
        ⟨by simp,by simp,by simp⟩ (by
        dsimp only [execInstrBr]; rw [(g2 .x28).trans ((g1 .x28 (by decide)).trans h28)]
        exact congrArg (fun v => (s2.setReg .x28 v).setPC (s2.pc+4)) (bv64_add_sext12_nat (a := src) (off := 8) (by decide))) (by decide)
      have h37 : s3.getReg .x7 = BitVec.ofNat 64 (src+8*(n+1)) :=
        (g3 .x7 (by decide)).trans ((g2 .x7).trans ((g1 .x7 (by decide)).trans h7))
      by_cases hn0 : n = 0
      · subst n
        have hcmp : (BitVec.ofNat 64 (src+8)).ult (BitVec.ofNat 64 (src+8*1)) = false := by simp [BitVec.ult]
        obtain ⟨sf,rf,pf,mf,gf⟩ := step_br_ex (regions := regions) (s := s3) (idx := 2343) (target := 2344)
          (by decide) p3 dec_2343 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [h3,h37,hcmp,p3,pc_add4]; rfl)
        have hr := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact rf)
        refine ⟨sf,hr.mono (by decide) (by decide),Or.inl ⟨pf,?_⟩,mf.trans (m3.trans (m2.trans m1)),?_⟩
        · intro j hj
          have hj0 : j = 0 := by omega
          subst j
          simpa using hz
        · intro r hr28 hr29; rw [gf r,g3 r hr28,g2 r,g1 r hr29]
      · have hcmp : (BitVec.ofNat 64 (src+8)).ult (BitVec.ofNat 64 (src+8*(n+1))) = true := by
          apply (bv64_ult_iff _ _).mpr
          rw [bv64_toNat_eq (by omega),bv64_toNat_eq (by omega)]
          omega
        obtain ⟨s4,r4,p4,m4,g4⟩ := step_br_ex (regions := regions) (s := s3) (idx := 2343) (target := 2340)
          (by decide) p3 dec_2343 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [h3,h37,hcmp,p3]; rfl)
        have hsub : BufOk regions (src+8) n false := by simpa using hsrc.sub (off := 1) (n := n) (by omega)
        have h47 : s4.getReg .x7 = BitVec.ofNat 64 (src+8+8*n) := by
          rw [g4 .x7,h37]; congr 1; omega
        obtain ⟨sf,rf,hrf,mf,gf⟩ := ih (by omega) (by omega) hsub p4 ((g4 .x28).trans h3) h47
        have hr := ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo rf
        have hm : s4.mem = s.mem := m4.trans (m3.trans (m2.trans m1))
        refine ⟨sf,hr.mono (by omega) (by simp only [instructionCycles]; omega),?_,mf.trans hm,?_⟩
        · rcases hrf with ⟨hp,hzall⟩|⟨hp,j,hj,hne⟩
          · refine Or.inl ⟨hp,?_⟩
            intro j hj
            cases j with
            | zero => simpa using hz
            | succ j =>
              have h := hzall j (by omega)
              rw [rdW_of_mem_eq hm,show src+8+8*j = src+8*(j+1) by omega] at h
              exact h
          · refine Or.inr ⟨hp,j+1,by omega,?_⟩
            rw [rdW_of_mem_eq hm,show src+8+8*j = src+8*(j+1) by omega] at hne
            exact hne
        · intro r h28 h29; rw [gf r h28 h29,g4 r,g3 r h28,g2 r,g1 r h29]
    · obtain ⟨sf,rf,pf,mf,gf⟩ := step_br_ex (regions := regions) (s := s1) (idx := 2341) (target := 2355)
        (by decide) p1 dec_2341 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [l1,getReg_x0,p1]; simp [hz]; rfl)
      have hr := (GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact rf)
      refine ⟨sf,hr.mono (by omega) (by omega),Or.inr ⟨pf,0,by omega,by simpa using hz⟩,mf.trans m1,?_⟩
      intro r _ h29; rw [gf r,g1 r h29]

#print axioms run_bkz_zero_scan
end HermiteSVP.Gen
