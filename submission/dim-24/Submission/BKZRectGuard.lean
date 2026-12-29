import Submission.BKZRectLayout
import Submission.BKZFetch

namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option maxHeartbeats 0

/-- The actual cloned LLL loop tests the active prefix count (x3), not
the ambient dimension (x8). Both paths are exact two-instruction traces. -/
theorem run_rect_lll_guard {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {s : State} {i n : Nat}
    (hn : n < 2 ^ 63) (hi : i ≤ n)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1997))
    (hregs : RectRegs lay s) (h64 : rdW s (lay.sb+64) = BitVec.ofNat 64 i)
    (hnreg : lay.ctrl3 = BitVec.ofNat 64 n) :
    ∃ sf : State, GuardedRunsLe regions s sf 2 2 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (if i = n then 2333 else 1999)) ∧
      RectRegs lay sf ∧ sf.mem = s.mem := by
  have hsb_lt := lay.sb_lt_pow64
  have hs64r := lay.hdr_ok.toRead.word (show 8 < 32 by decide)
  obtain ⟨s1,r1,hpc1,hm1,hx5_1,hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1997) (addr := lay.sb + 64) (by omega) hpc dec_1997
    (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have hreg1 : RectRegs lay s1 := RectRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hr1 r hne) hregs
  by_cases he : i = n
  · subst n
    obtain ⟨s2,r2,hpc2,hm2,hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1998) (target := 2333) (by omega) hpc1 dec_1998
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hx5_1,h64,hreg1.hx3,hnreg,bv64_bge_true_of_ge (i := i) (L := i) le_rfl hn,hpc1]
          simp only [Bool.false_eq_true,not_false_eq_true,ite_true]
          exact congrArg (s1.setPC) (pc_branch_fwd (idx := 1998) (off := 1340) (target := 2333) (by decide) (by omega)))
    exact ⟨s2, (GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2),
      by simpa using hpc2, RectRegs.of_sregs (fun r _ => hr2 r) hreg1,hm2.trans hm1⟩
  · have hlt : i < n := by omega
    obtain ⟨s2,r2,hpc2,hm2,hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1998) (target := 1999) (by omega) hpc1 dec_1998
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hx5_1,h64,hreg1.hx3,hnreg,bv64_bge_false_of_lt hlt hn,hpc1,pc_add4]; rfl)
    exact ⟨s2, (GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2),
      by simpa [he] using hpc2, RectRegs.of_sregs (fun r _ => hr2 r) hreg1,hm2.trans hm1⟩

/-- Actual routine exit, restoring the saved return address from the header. -/
theorem run_rect_lll_return {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {s : State} {ret : Nat}
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2333))
    (hregs : RectRegs lay s)
    (h0 : rdW s (lay.sb+0) = BitVec.ofNat 64 (4096 + 4 * ret)) :
    ∃ sf : State, GuardedRunsLe regions s sf 2 2 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      RectRegs lay sf ∧ sf.mem = s.mem := by
  have hsb_lt := lay.sb_lt_pow64
  have hs0r := lay.hdr_ok.toRead.word (show 0 < 32 by decide)
  obtain ⟨s1,r1,hpc1,hm1,hx1,hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 2333) (addr := lay.sb + 0) (by omega) hpc dec_2333
    (by rw [hregs.hx21, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)])
    hs0r.1 hs0r.2.1 hs0r.2.2 (by decide)
  obtain ⟨sf,rf,hpcf,hmf,hrf⟩ := step_ret_ex (regions := regions) (s := s1)
    (idx := 2334) (target := ret) (by omega) hpc1 dec_2334 (hx1.trans h0) hret
  refine ⟨sf, (GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact rf), hpcf, ?_, hmf.trans hm1⟩
  exact RectRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrf r).trans (hr1 r hne)) hregs

#print axioms run_rect_lll_guard
#print axioms run_rect_lll_return
end HermiteSVP.Gen
