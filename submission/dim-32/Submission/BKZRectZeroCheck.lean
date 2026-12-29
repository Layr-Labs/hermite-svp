import Submission.BKZRectGuard
import Submission.BKZZeroScan

namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option maxHeartbeats 0

/-- The scan is over precisely one row of the expanded layout. -/
theorem RectLayout.row_ok {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {i : Nat} (hi : i < k+1) :
    BufOk regions (lay.bBase + i * lay.bStride) k true := by
  have h := lay.hsb_ok.sub (off := 32+21*FP_L_W+i*k) (n := k) (by
    have hh : (i+1)*k ≤ (k+1)*k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at hh
    simp only [FP_L_B, Nat.mul_one]; omega)
  convert h using 1
  simp only [RectLayout.bBase,RectLayout.bStride,RectLayout.tb,FP_L_B]
  ring

/-- The actual code from the post-size-reduction jump until the zero
branch or the nonzero Lovasz continuation. No register in RectRegs or
memory is modified, and the zero test is exact on the stored limbs. -/
theorem run_rect_zero_check {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {s : State} {i : Nat}
    (hi : i < k+1) (hlim : lay.btmpBase < 2^63)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4*2176))
    (hregs : RectRegs lay s) (h64 : rdW s (lay.sb+64) = BitVec.ofNat 64 i) :
    ∃ sf : State, GuardedRunsLe regions s sf (4*k+10) (4*k+10) ∧
      RectRegs lay sf ∧ sf.mem = s.mem ∧
      (sf.pc = BitVec.ofNat 64 (4096+4*2344) ∧
        sf.getReg .x6 = BitVec.ofNat 64 (lay.bBase+i*lay.bStride) ∧
        sf.getReg .x7 = BitVec.ofNat 64 (lay.bBase+(i+1)*lay.bStride) ∧
        (∀ j < k, rdW s (lay.bBase+i*lay.bStride+8*j) = 0#64) ∨
       sf.pc = BitVec.ofNat 64 (4096+4*2177) ∧ sf.getReg .x5 = BitVec.ofNat 64 1 ∧
        (∃ j < k, rdW s (lay.bBase+i*lay.bStride+8*j) ≠ 0#64)) := by
  have hsb := lay.sb_lt_pow64
  have hrow := lay.row_ok hi
  have hk := lay.hk1
  have hstride : lay.bStride = 8*k := by simp [RectLayout.bStride,FP_L_B]
  have hend : lay.bBase+i*lay.bStride+8*k = lay.bBase+(i+1)*lay.bStride := by
    rw [Nat.add_mul,one_mul,hstride]; omega
  have hlt : lay.bBase+i*lay.bStride+8*k < 2^63 := by
    have hh := Nat.mul_le_mul_right lay.bStride (show i+1 ≤ k+1 by omega)
    rw [hend]
    simp only [RectLayout.btmpBase] at hlim
    omega
  obtain ⟨s0,r0,p0,m0,g0⟩ := step_j_ex (regions := regions) (s := s)
    (idx := 2176) (target := 2335) (by decide) hpc dec_2176
    (pc_jal_fwd (idx := 2176) (off := 636) (target := 2335) (by decide) (by decide))
  have hs64r := lay.hdr_ok.toRead.word (show 8 < 32 by decide)
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_ld_ex (regions := regions) (s := s0)
    (idx := 2335) (addr := lay.sb + 64) (by omega) p0 dec_2335
    (by rw [(g0 .x21).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_mul_nat_ex (idx := 2336) (rd := .x6)
    (by decide) p1 dec_2336 (by rw [l1,rdW_of_mem_eq m0,h64])
    ((g1 .x27 (by decide)).trans ((g0 .x27).trans hregs.hx27)) (by decide)
  obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_add_nat_ex (idx := 2337) (rd := .x6)
    (by decide) p2 dec_2337
    ((g2 .x19 (by decide)).trans ((g1 .x19 (by decide)).trans ((g0 .x19).trans hregs.hx19))) l2 (by decide)
  obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_add_nat_ex (idx := 2338) (rd := .x7)
    (by decide) p3 dec_2338 l3
    ((g3 .x27 (by decide)).trans ((g2 .x27 (by decide)).trans ((g1 .x27 (by decide)).trans ((g0 .x27).trans hregs.hx27)))) (by decide)
  obtain ⟨s5,r5,p5,m5,l5,g5⟩ := step_addi_nat_ex (idx := 2339) (rd := .x28) (off := 0)
    (by decide) p4 dec_2339 ((g4 .x6 (by decide)).trans l3) (by decide) (by decide) (by decide)
  have heq5 : s5.mem = s.mem := m5.trans (m4.trans (m3.trans (m2.trans (m1.trans m0))))
  have hregs5 : RectRegs lay s5 := RectRegs.of_sregs (fun r hr => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [g5 r hn.2.2.2,g4 r hn.2.2.1,g3 r hn.2.1,g2 r hn.2.1,g1 r hn.1,g0 r]) hregs
  have hl7 : s5.getReg .x7 = BitVec.ofNat 64 (lay.bBase+i*lay.bStride+8*k) := by
    rw [g5 .x7 (by decide),l4]
    congr 1
  obtain ⟨sf,rf,hcase,hmf,gf⟩ := run_bkz_zero_scan k (by omega) hlt hrow.toRead p5
    (by simpa using l5) hl7
  have hregsf : RectRegs lay sf := RectRegs.of_sregs (fun r hr => by
    have hn : r ≠ .x28 ∧ r ≠ .x29 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact gf r hn.1 hn.2) hregs5
  have hall := ((((((GuardedRunsLe.of_exact r0).thenDo (GuardedRunsLe.of_exact r1)).thenDo
    (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo rf
  rcases hcase with ⟨hp,hzero⟩ | ⟨hp,j,hj,hne⟩
  · refine ⟨sf,hall.mono (by omega) (by omega),hregsf,hmf.trans heq5,Or.inl ⟨hp,?_,?_,?_⟩⟩
    · rw [gf .x6 (by decide) (by decide),g5 .x6 (by decide),g4 .x6 (by decide),l3]
    · rw [gf .x7 (by decide) (by decide),hl7,hend]
    · intro j hj
      simpa only [rdW_of_mem_eq heq5] using hzero j hj
  · obtain ⟨z1,rz1,pz1,mz1,lz1,gz1⟩ := step_li_nat_ex (idx := 2355) (rd := .x5) (rd_nat := 1)
      (by decide) hp dec_2355 (by decide) (by decide) (by decide)
    obtain ⟨z2,rz2,pz2,mz2,gz2⟩ := step_j_ex (regions := regions) (s := z1)
      (idx := 2356) (target := 2177) (by decide) pz1 dec_2356
      (pc_jal_bwd (idx := 2356) (off := 2096436) (target := 2177) (by decide) (by decide) (by decide) (by decide))
    have hzreg : RectRegs lay z2 := RectRegs.of_sregs (fun r hr => by
      have hh : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (gz2 r).trans (gz1 r hh)) hregsf
    have hrun := (hall.thenDo (GuardedRunsLe.of_exact rz1)).thenDo (GuardedRunsLe.of_exact rz2)
    exact ⟨z2,hrun.mono (by omega) (by omega),hzreg,mz2.trans (mz1.trans (hmf.trans heq5)),
      Or.inr ⟨pz2,(gz2 .x5).trans lz1,j,hj,by simpa only [rdW_of_mem_eq heq5] using hne⟩⟩

#print axioms RectLayout.row_ok
#print axioms run_rect_zero_check
end HermiteSVP.Gen
