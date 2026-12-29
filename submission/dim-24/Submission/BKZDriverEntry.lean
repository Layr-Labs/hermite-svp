import Submission.BKZDriverControl
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option autoImplicit false
set_option maxHeartbeats 0

def bkzCtrlAddr {regions : MemoryRegions} {k inL outL : Nat} (lay : FPLayout regions k inL outL) : Nat :=
  lay.sbEnd + 4904 + lay.bStride + 184

def bkzCtrlLayout {regions : MemoryRegions} {k inL outL : Nat} (lay : FPLayout regions k inL outL) :
    FPLayout regions k inL outL := {lay with ctrl2 := BitVec.ofNat 64 (bkzCtrlAddr lay)}

/-- Entry at the appended driver calculates the actual control-memory address
and calls the initial full-dimensional LLL routine. -/
theorem run_bkz_driver_entry {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {s : State} (hk : k ≤ 24)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2357)) (hregs : FPRegs lay s) :
    ∃ sf : State, GuardedRunsLe regions s sf 12 14 ∧
      sf.pc = BitVec.ofNat 64 (4096+4*967) ∧ sf.mem = s.mem ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096+4*2369) ∧
      FPRegs (bkzCtrlLayout lay) sf := by
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_addi_neg1_ex (idx := 2357) (rd := .x5)
    (by decide) hpc dec_2357 hregs.hx8 (by have := lay.hk1; omega) (by omega) (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_mul_nat_ex (idx := 2358) (rd := .x5)
    (by decide) p1 dec_2358 l1 (by rw [g1 .x8 (by decide),hregs.hx8]) (by decide)
  have hkprod : (k-1)*k < 2^64 := by
    have := Nat.mul_le_mul (show k-1 ≤ 24 by omega) hk
    omega
  obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_srli1_nat_ex (idx := 2359) (rd := .x5)
    (by decide) p2 dec_2359 l2 hkprod (by decide)
  obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_li_nat_ex (idx := 2360) (rd := .x6) (rd_nat := 40)
    (by decide) p3 dec_2360 (by decide) (by decide) (by decide)
  obtain ⟨s5,r5,p5,m5,l5,g5⟩ := step_mul_nat_ex (idx := 2361) (rd := .x5)
    (by decide) p4 dec_2361 (by rw [g4 .x5 (by decide),l3]) l4 (by decide)
  have h26 : s5.getReg .x26 = BitVec.ofNat 64 lay.muBase := by
    rw [g5 .x26 (by decide),g4 .x26 (by decide),g3 .x26 (by decide),g2 .x26 (by decide),g1 .x26 (by decide),hregs.hx26]
  obtain ⟨s6,r6,p6,m6,l6,g6⟩ := step_add_nat_ex (idx := 2362) (rd := .x2)
    (by decide) p5 dec_2362 h26 l5 (by decide)
  have hctrl : s6.getReg .x2 = BitVec.ofNat 64 lay.sbEnd := by
    rw [l6]
    congr 1
    simp [FPLayout.sbEnd,show FP_L_MU=5 by decide,Nat.mul_comm (k-1) k]
  obtain ⟨s7,r7,p7,m7,l7,g7⟩ := step_li_nat_ex (idx := 2363) (rd := .x6) (rd_nat := 1226)
    (by decide) p6 dec_2363 (by decide) (by decide) (by decide)
  obtain ⟨s8,r8,p8,m8,l8,g8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 2364)
    (rd := .x6) (val := BitVec.ofNat 64 4904)
    (by decide) p7 dec_2364 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩
    (by dsimp only [execInstrBr]; rw [l7]; rfl) (by decide)
  obtain ⟨s9,r9,p9,m9,l9,g9⟩ := step_add_nat_ex (idx := 2365) (rd := .x2)
    (by decide) p8 dec_2365 (by rw [g8 .x2 (by decide),g7 .x2 (by decide),hctrl]) l8 (by decide)
  have h27 : s9.getReg .x27 = BitVec.ofNat 64 lay.bStride := by
    rw [g9 .x27 (by decide),g8 .x27 (by decide),g7 .x27 (by decide),g6 .x27 (by decide),g5 .x27 (by decide),
      g4 .x27 (by decide),g3 .x27 (by decide),g2 .x27 (by decide),g1 .x27 (by decide),hregs.hx27]
  obtain ⟨s10,r10,p10,m10,l10,g10⟩ := step_add_nat_ex (idx := 2366) (rd := .x2)
    (by decide) p9 dec_2366 l9 h27 (by decide)
  obtain ⟨s11,r11,p11,m11,l11,g11⟩ := step_addi_nat_ex (idx := 2367) (rd := .x2) (off := 184)
    (by decide) p10 dec_2367 l10 (by decide) (by decide) (by decide)
  obtain ⟨sf,rf,pf,mf,lf,gf⟩ := step_jal_ex (regions := regions) (s := s11) (idx := 2368) (target := 967) (rd := .x1)
    (by decide) p11 dec_2368 (pc_jal_bwd (idx := 2368) (off := 2091548) (target := 967)
      (by decide) (by decide) (by decide) (by decide)) (by decide)
  have gr : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x2 → r ≠ .x1 → sf.getReg r = s.getReg r := by
    intro r h5 h6 h2 h1
    rw [gf r h1,g11 r h2,g10 r h2,g9 r h2,g8 r h6,g7 r h6,g6 r h2,g5 r h5,g4 r h6,g3 r h5,g2 r h5,g1 r h5]
  refine ⟨sf,?_,pf,mf.trans (m11.trans (m10.trans (m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))))))),lf,?_⟩
  · exact (((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
      (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact rf)
  · constructor
    · exact (gr .x8 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx8
    · exact (gr .x9 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx9
    · exact (gr .x18 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx18
    · exact (gr .x19 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx19
    · exact (gr .x20 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx20
    · exact (gr .x21 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx21
    · exact (gr .x22 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx22
    · exact (gr .x23 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx23
    · exact (gr .x24 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx24
    · exact (gr .x25 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx25
    · exact (gr .x26 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx26
    · exact (gr .x27 (by decide) (by decide) (by decide) (by decide)).trans hregs.hx27
    · exact (gf .x2 (by decide)).trans l11

theorem run_bkz_rank_init {regions : MemoryRegions} {s : State} {ctrl k : Nat}
    (hb : BufOk regions ctrl 1 true)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2369))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 ctrl)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 k) :
    ∃ sf : State, GuardedRunsLe regions s sf 1 1 ∧ sf.pc = BitVec.ofNat 64 (4096+4*2370) ∧
      rdW sf ctrl = BitVec.ofNat 64 k ∧ MemExcept s sf (fun u => u=ctrl) ∧
      (∀ r, sf.getReg r = s.getReg r) := by
  have hw := hb.word (i := 0) (by decide)
  simp only [Nat.mul_zero,add_zero] at hw
  obtain ⟨sf,rf,pf,wf,ff,gf⟩ := step_sd_ex (idx := 2369) (addr := ctrl)
    (by decide) hpc dec_2369 (by rw [h2,sext12_zero,BitVec.add_zero]) hw.1 hw.2.1 hw.2.2
  exact ⟨sf,GuardedRunsLe.of_exact rf,pf,by rw [wf,h8],ff,gf⟩

#print axioms run_bkz_driver_entry
#print axioms run_bkz_rank_init
end HermiteSVP.Gen
