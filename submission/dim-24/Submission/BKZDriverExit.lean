import Submission.BKZDriverEntry
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option autoImplicit false
set_option maxHeartbeats 0

theorem run_bkz_input_jump {regions : MemoryRegions} {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*1884)) :
    ∃ sf : State, GuardedRunsLe regions s sf 1 1 ∧ sf.pc = BitVec.ofNat 64 (4096+4*2357) ∧
      sf.mem = s.mem ∧ (∀ r, sf.getReg r = s.getReg r) := by
  obtain ⟨sf,rf,pf,mf,gf⟩ := step_j_ex (idx := 1884) (target := 2357)
    (by decide) hpc dec_1884 (by decide)
  exact ⟨sf,GuardedRunsLe.of_exact rf,pf,mf,gf⟩

#print axioms run_bkz_input_jump

theorem run_bkz_final_lll_call {regions : MemoryRegions} {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2524)) :
    ∃ sf : State, GuardedRunsLe regions s sf 1 1 ∧ sf.pc = BitVec.ofNat 64 (4096+4*967) ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096+4*2525) ∧ sf.mem = s.mem ∧
      (∀ r, r≠.x1 → sf.getReg r = s.getReg r) := by
  obtain ⟨sf,rf,pf,mf,lf,gf⟩ := step_jal_ex (regions := regions) (s := s) (idx := 2524) (target := 967) (rd := .x1)
    (by decide) hpc dec_2524 (pc_jal_bwd (idx := 2524) (off := 2090924) (target := 967)
      (by decide) (by decide) (by decide) (by decide)) (by decide)
  exact ⟨sf,GuardedRunsLe.of_exact rf,pf,lf,mf,gf⟩

theorem run_bkz_final_enum_call {regions : MemoryRegions} {s : State} {k : Nat}
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2525)) (h8 : s.getReg .x8 = BitVec.ofNat 64 k) :
    ∃ sf : State, GuardedRunsLe regions s sf 3 3 ∧ sf.pc = BitVec.ofNat 64 (4096+4*1321) ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096+4*2528) ∧ sf.mem = s.mem ∧
      sf.getReg .x10 = 0#64 ∧ sf.getReg .x11 = BitVec.ofNat 64 k ∧
      (∀ r, r≠.x1 → r≠.x10 → r≠.x11 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_li_nat_ex (idx := 2525) (rd := .x10) (rd_nat := 0)
    (by decide) hpc dec_2525 (by decide) (by decide) (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_addi_nat_ex (idx := 2526) (rd := .x11) (off := 0)
    (by decide) p1 dec_2526 (by rw [g1 .x8 (by decide),h8]) (by decide) (by decide) (by decide)
  obtain ⟨sf,rf,pf,mf,lf,gf⟩ := step_jal_ex (regions := regions) (s := s2) (idx := 2527) (target := 1321) (rd := .x1)
    (by decide) p2 dec_2527 (pc_jal_bwd (idx := 2527) (off := 2092328) (target := 1321)
      (by decide) (by decide) (by decide) (by decide)) (by decide)
  exact ⟨sf,((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact rf),
    pf,lf,mf.trans (m2.trans m1),by rw [gf .x10 (by decide),g2 .x10 (by decide),l1],
    by rw [gf .x11 (by decide),l2,Nat.add_zero],
    fun r h1 h10 h11 => (gf r h1).trans ((g2 r h11).trans (g1 r h10))⟩

theorem run_bkz_final_output_jump {regions : MemoryRegions} {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2528)) :
    ∃ sf : State, GuardedRunsLe regions s sf 1 1 ∧ sf.pc = BitVec.ofNat 64 (4096+4*1888) ∧
      sf.mem = s.mem ∧ (∀ r, sf.getReg r = s.getReg r) := by
  obtain ⟨sf,rf,pf,mf,gf⟩ := step_j_ex (idx := 2528) (target := 1888)
    (by decide) hpc dec_2528 (pc_jal_bwd (idx := 2528) (off := 2094592) (target := 1888)
      (by decide) (by decide) (by decide) (by decide))
  exact ⟨sf,GuardedRunsLe.of_exact rf,pf,mf,gf⟩

#print axioms run_bkz_final_lll_call
#print axioms run_bkz_final_enum_call
#print axioms run_bkz_final_output_jump
end HermiteSVP.Gen
