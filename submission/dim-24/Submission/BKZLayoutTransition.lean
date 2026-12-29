import Submission.BKZRectRoutine
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option maxHeartbeats 0

theorem run_bkz_layout_expand {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (rect : RectLayout regions k inL outL)
    (hs : rect.sb = lay.sb) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2420))
    (hregs : FPRegs lay s)
    (h2 : s.getReg .x2 = rect.ctrl2) (h3 : s.getReg .x3 = rect.ctrl3) (h4 : s.getReg .x4 = rect.ctrl4)
    : ∃ sf : State, GuardedRunsLe regions s sf 9 9 ∧ sf.pc = BitVec.ofNat 64 (4096+4*2429) ∧
      RectRegs rect sf ∧ sf.mem = s.mem ∧ (∀ r, r = .x2 ∨ r = .x3 ∨ r = .x4 → sf.getReg r = s.getReg r) := by
  obtain ⟨hb,hst,ht,hd,hr,hrow,hmu⟩ := rect_layout_offsets lay rect hs
  have htb : rect.tb = lay.tb := by simp [RectLayout.tb,FPLayout.tb,hs]
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_add_nat_ex (idx := 2420) (rd := .x20)
    (by decide) hpc dec_2420 hregs.hx20 hregs.hx27 (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_add_nat_ex (idx := 2421) (rd := .x23)
    (by decide) p1 dec_2421 (by rw [g1 .x23 (by decide),hregs.hx23]) (by rw [g1 .x27 (by decide),hregs.hx27]) (by decide)
  obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_add_nat_ex (idx := 2422) (rd := .x24)
    (by decide) p2 dec_2422 (by rw [g2 .x24 (by decide),g1 .x24 (by decide),hregs.hx24]) (by rw [g2 .x27 (by decide),g1 .x27 (by decide),hregs.hx27]) (by decide)
  obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_add_nat_ex (idx := 2423) (rd := .x25)
    (by decide) p3 dec_2423 (by rw [g3 .x25 (by decide),g2 .x25 (by decide),g1 .x25 (by decide),hregs.hx25]) (by rw [g3 .x27 (by decide),g2 .x27 (by decide),g1 .x27 (by decide),hregs.hx27]) (by decide)
  obtain ⟨s5,r5,p5,m5,l5,g5⟩ := step_add_nat_ex (idx := 2424) (rd := .x26)
    (by decide) p4 dec_2424 (by rw [g4 .x26 (by decide),g3 .x26 (by decide),g2 .x26 (by decide),g1 .x26 (by decide),hregs.hx26]) (by rw [g4 .x27 (by decide),g3 .x27 (by decide),g2 .x27 (by decide),g1 .x27 (by decide),hregs.hx27]) (by decide)
  obtain ⟨s6,r6,p6,m6,l6,g6⟩ := step_addi_nat_ex (idx := 2425) (rd := .x23) (off := 16)
    (by decide) p5 dec_2425 (by rw [g5 .x23 (by decide),g4 .x23 (by decide),g3 .x23 (by decide),l2]) (by decide) (by decide) (by decide)
  obtain ⟨s7,r7,p7,m7,l7,g7⟩ := step_addi_nat_ex (idx := 2426) (rd := .x24) (off := 72)
    (by decide) p6 dec_2426 (by rw [g6 .x24 (by decide),g5 .x24 (by decide),g4 .x24 (by decide),l3]) (by decide) (by decide) (by decide)
  obtain ⟨s8,r8,p8,m8,l8,g8⟩ := step_addi_nat_ex (idx := 2427) (rd := .x25) (off := 128)
    (by decide) p7 dec_2427 (by rw [g7 .x25 (by decide),g6 .x25 (by decide),g5 .x25 (by decide),l4]) (by decide) (by decide) (by decide)
  obtain ⟨s9,r9,p9,m9,l9,g9⟩ := step_addi_nat_ex (idx := 2428) (rd := .x26) (off := 184)
    (by decide) p8 dec_2428 (by rw [g8 .x26 (by decide),g7 .x26 (by decide),g6 .x26 (by decide),l5]) (by decide) (by decide) (by decide)
  refine ⟨s9,(((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)),p9,?_,m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1)))))))),?_⟩
  · constructor
    · rw [g9 .x2 (by decide),g8 .x2 (by decide),g7 .x2 (by decide),g6 .x2 (by decide),g5 .x2 (by decide),g4 .x2 (by decide),g3 .x2 (by decide),g2 .x2 (by decide),g1 .x2 (by decide),h2]
    · rw [g9 .x3 (by decide),g8 .x3 (by decide),g7 .x3 (by decide),g6 .x3 (by decide),g5 .x3 (by decide),g4 .x3 (by decide),g3 .x3 (by decide),g2 .x3 (by decide),g1 .x3 (by decide),h3]
    · rw [g9 .x4 (by decide),g8 .x4 (by decide),g7 .x4 (by decide),g6 .x4 (by decide),g5 .x4 (by decide),g4 .x4 (by decide),g3 .x4 (by decide),g2 .x4 (by decide),g1 .x4 (by decide),h4]
    · exact (by rw [g9 .x8 (by decide),g8 .x8 (by decide),g7 .x8 (by decide),g6 .x8 (by decide),g5 .x8 (by decide),g4 .x8 (by decide),g3 .x8 (by decide),g2 .x8 (by decide),g1 .x8 (by decide),hregs.hx8])
    · exact (by rw [g9 .x9 (by decide),g8 .x9 (by decide),g7 .x9 (by decide),g6 .x9 (by decide),g5 .x9 (by decide),g4 .x9 (by decide),g3 .x9 (by decide),g2 .x9 (by decide),g1 .x9 (by decide),hregs.hx9])
    · exact (by rw [g9 .x18 (by decide),g8 .x18 (by decide),g7 .x18 (by decide),g6 .x18 (by decide),g5 .x18 (by decide),g4 .x18 (by decide),g3 .x18 (by decide),g2 .x18 (by decide),g1 .x18 (by decide),hregs.hx18])
    · rw [hb]; exact (by rw [g9 .x19 (by decide),g8 .x19 (by decide),g7 .x19 (by decide),g6 .x19 (by decide),g5 .x19 (by decide),g4 .x19 (by decide),g3 .x19 (by decide),g2 .x19 (by decide),g1 .x19 (by decide),hregs.hx19])
    · rw [ht]; exact (by rw [g9 .x20 (by decide),g8 .x20 (by decide),g7 .x20 (by decide),g6 .x20 (by decide),g5 .x20 (by decide),g4 .x20 (by decide),g3 .x20 (by decide),g2 .x20 (by decide),l1])
    · rw [hs]; exact (by rw [g9 .x21 (by decide),g8 .x21 (by decide),g7 .x21 (by decide),g6 .x21 (by decide),g5 .x21 (by decide),g4 .x21 (by decide),g3 .x21 (by decide),g2 .x21 (by decide),g1 .x21 (by decide),hregs.hx21])
    · rw [htb]; exact (by rw [g9 .x22 (by decide),g8 .x22 (by decide),g7 .x22 (by decide),g6 .x22 (by decide),g5 .x22 (by decide),g4 .x22 (by decide),g3 .x22 (by decide),g2 .x22 (by decide),g1 .x22 (by decide),hregs.hx22])
    · rw [hd]; exact (by rw [g9 .x23 (by decide),g8 .x23 (by decide),g7 .x23 (by decide),l6])
    · rw [hr]; exact (by rw [g9 .x24 (by decide),g8 .x24 (by decide),l7])
    · rw [hrow]; exact (by rw [g9 .x25 (by decide),l8])
    · rw [hmu]; exact l9
    · rw [hst]; exact (by rw [g9 .x27 (by decide),g8 .x27 (by decide),g7 .x27 (by decide),g6 .x27 (by decide),g5 .x27 (by decide),g4 .x27 (by decide),g3 .x27 (by decide),g2 .x27 (by decide),g1 .x27 (by decide),hregs.hx27])
  · intro r hr; rcases hr with rfl|rfl|rfl
    · rw [g9 .x2 (by decide),g8 .x2 (by decide),g7 .x2 (by decide),g6 .x2 (by decide),g5 .x2 (by decide),g4 .x2 (by decide),g3 .x2 (by decide),g2 .x2 (by decide),g1 .x2 (by decide)]
    · rw [g9 .x3 (by decide),g8 .x3 (by decide),g7 .x3 (by decide),g6 .x3 (by decide),g5 .x3 (by decide),g4 .x3 (by decide),g3 .x3 (by decide),g2 .x3 (by decide),g1 .x3 (by decide)]
    · rw [g9 .x4 (by decide),g8 .x4 (by decide),g7 .x4 (by decide),g6 .x4 (by decide),g5 .x4 (by decide),g4 .x4 (by decide),g3 .x4 (by decide),g2 .x4 (by decide),g1 .x4 (by decide)]
#print axioms run_bkz_layout_expand

theorem run_bkz_layout_contract {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (rect : RectLayout regions k inL outL)
    (hs : rect.sb = lay.sb) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2502))
    (hregs : RectRegs rect s) (hctrl : rect.ctrl2 = lay.ctrl2)
    : ∃ sf : State, GuardedRunsLe regions s sf 9 9 ∧ sf.pc = BitVec.ofNat 64 (4096+4*2511) ∧
      FPRegs lay sf ∧ sf.mem = s.mem ∧ (∀ r, r = .x2 ∨ r = .x3 ∨ r = .x4 → sf.getReg r = s.getReg r) := by
  obtain ⟨hb,hst,ht,hd,hr,hrow,hmu⟩ := rect_layout_offsets lay rect hs
  have htb : rect.tb = lay.tb := by simp [RectLayout.tb,FPLayout.tb,hs]
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_sub_nat_ex (idx := 2502) (rd := .x20)
    (by decide) hpc dec_2502 hregs.hx20 hregs.hx27 (by rw [ht,hst]; omega) (by have hh := rect.sbEnd_lt_pow64; simp only [RectLayout.sbEnd,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase] at hh ⊢; omega) (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_sub_nat_ex (idx := 2503) (rd := .x23)
    (by decide) p1 dec_2503 (by rw [g1 .x23 (by decide),hregs.hx23]) (by rw [g1 .x27 (by decide),hregs.hx27]) (by rw [hd,hst]; omega) (by have hh := rect.sbEnd_lt_pow64; simp only [RectLayout.sbEnd,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase] at hh ⊢; omega) (by decide)
  obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_sub_nat_ex (idx := 2504) (rd := .x24)
    (by decide) p2 dec_2504 (by rw [g2 .x24 (by decide),g1 .x24 (by decide),hregs.hx24]) (by rw [g2 .x27 (by decide),g1 .x27 (by decide),hregs.hx27]) (by rw [hr,hst]; omega) (by have hh := rect.sbEnd_lt_pow64; simp only [RectLayout.sbEnd,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase] at hh ⊢; omega) (by decide)
  obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_sub_nat_ex (idx := 2505) (rd := .x25)
    (by decide) p3 dec_2505 (by rw [g3 .x25 (by decide),g2 .x25 (by decide),g1 .x25 (by decide),hregs.hx25]) (by rw [g3 .x27 (by decide),g2 .x27 (by decide),g1 .x27 (by decide),hregs.hx27]) (by rw [hrow,hst]; omega) (by have hh := rect.sbEnd_lt_pow64; simp only [RectLayout.sbEnd,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase] at hh ⊢; omega) (by decide)
  obtain ⟨s5,r5,p5,m5,l5,g5⟩ := step_sub_nat_ex (idx := 2506) (rd := .x26)
    (by decide) p4 dec_2506 (by rw [g4 .x26 (by decide),g3 .x26 (by decide),g2 .x26 (by decide),g1 .x26 (by decide),hregs.hx26]) (by rw [g4 .x27 (by decide),g3 .x27 (by decide),g2 .x27 (by decide),g1 .x27 (by decide),hregs.hx27]) (by rw [hmu,hst]; omega) (by have hh := rect.sbEnd_lt_pow64; simp only [RectLayout.sbEnd,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase] at hh ⊢; omega) (by decide)
  obtain ⟨s6,r6,p6,m6,l6,g6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 2507)
    (rd := .x23) (val := BitVec.ofNat 64 lay.dBase) (by decide) p5 dec_2507 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩
    (by dsimp only [execInstrBr]; rw [g5 .x23 (by decide),g4 .x23 (by decide),g3 .x23 (by decide),l2, hd,hst,show lay.dBase+lay.bStride+16-lay.bStride = lay.dBase+16 by omega];
        rw [show signExtend12 (4080 : BitVec 12) = -(BitVec.ofNat 64 16) by decide, BitVec.ofNat_add]; simp [BitVec.add_assoc]) (by decide)
  obtain ⟨s7,r7,p7,m7,l7,g7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 2508)
    (rd := .x24) (val := BitVec.ofNat 64 lay.rBase) (by decide) p6 dec_2508 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩
    (by dsimp only [execInstrBr]; rw [g6 .x24 (by decide),g5 .x24 (by decide),g4 .x24 (by decide),l3, hr,hst,show lay.rBase+lay.bStride+72-lay.bStride = lay.rBase+72 by omega];
        rw [show signExtend12 (4024 : BitVec 12) = -(BitVec.ofNat 64 72) by decide, BitVec.ofNat_add]; simp [BitVec.add_assoc]) (by decide)
  obtain ⟨s8,r8,p8,m8,l8,g8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 2509)
    (rd := .x25) (val := BitVec.ofNat 64 lay.muRowBase) (by decide) p7 dec_2509 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩
    (by dsimp only [execInstrBr]; rw [g7 .x25 (by decide),g6 .x25 (by decide),g5 .x25 (by decide),l4, hrow,hst,show lay.muRowBase+lay.bStride+128-lay.bStride = lay.muRowBase+128 by omega];
        rw [show signExtend12 (3968 : BitVec 12) = -(BitVec.ofNat 64 128) by decide, BitVec.ofNat_add]; simp [BitVec.add_assoc]) (by decide)
  obtain ⟨s9,r9,p9,m9,l9,g9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 2510)
    (rd := .x26) (val := BitVec.ofNat 64 lay.muBase) (by decide) p8 dec_2510 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩
    (by dsimp only [execInstrBr]; rw [g8 .x26 (by decide),g7 .x26 (by decide),g6 .x26 (by decide),l5, hmu,hst,show lay.muBase+lay.bStride+184-lay.bStride = lay.muBase+184 by omega];
        rw [show signExtend12 (3912 : BitVec 12) = -(BitVec.ofNat 64 184) by decide, BitVec.ofNat_add]; simp [BitVec.add_assoc]) (by decide)
  refine ⟨s9,(((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)),p9,?_,m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1)))))))),?_⟩
  · constructor
    · exact (by rw [g9 .x8 (by decide),g8 .x8 (by decide),g7 .x8 (by decide),g6 .x8 (by decide),g5 .x8 (by decide),g4 .x8 (by decide),g3 .x8 (by decide),g2 .x8 (by decide),g1 .x8 (by decide),hregs.hx8])
    · exact (by rw [g9 .x9 (by decide),g8 .x9 (by decide),g7 .x9 (by decide),g6 .x9 (by decide),g5 .x9 (by decide),g4 .x9 (by decide),g3 .x9 (by decide),g2 .x9 (by decide),g1 .x9 (by decide),hregs.hx9])
    · exact (by rw [g9 .x18 (by decide),g8 .x18 (by decide),g7 .x18 (by decide),g6 .x18 (by decide),g5 .x18 (by decide),g4 .x18 (by decide),g3 .x18 (by decide),g2 .x18 (by decide),g1 .x18 (by decide),hregs.hx18])
    · rw [← hb]; exact (by rw [g9 .x19 (by decide),g8 .x19 (by decide),g7 .x19 (by decide),g6 .x19 (by decide),g5 .x19 (by decide),g4 .x19 (by decide),g3 .x19 (by decide),g2 .x19 (by decide),g1 .x19 (by decide),hregs.hx19])
    · exact (by rw [g9 .x20 (by decide),g8 .x20 (by decide),g7 .x20 (by decide),g6 .x20 (by decide),g5 .x20 (by decide),g4 .x20 (by decide),g3 .x20 (by decide),g2 .x20 (by decide),l1,ht,hst,Nat.add_sub_cancel])
    · rw [← hs]; exact (by rw [g9 .x21 (by decide),g8 .x21 (by decide),g7 .x21 (by decide),g6 .x21 (by decide),g5 .x21 (by decide),g4 .x21 (by decide),g3 .x21 (by decide),g2 .x21 (by decide),g1 .x21 (by decide),hregs.hx21])
    · rw [← htb]; exact (by rw [g9 .x22 (by decide),g8 .x22 (by decide),g7 .x22 (by decide),g6 .x22 (by decide),g5 .x22 (by decide),g4 .x22 (by decide),g3 .x22 (by decide),g2 .x22 (by decide),g1 .x22 (by decide),hregs.hx22])
    · exact (by rw [g9 .x23 (by decide),g8 .x23 (by decide),g7 .x23 (by decide),l6])
    · exact (by rw [g9 .x24 (by decide),g8 .x24 (by decide),l7])
    · exact (by rw [g9 .x25 (by decide),l8])
    · exact l9
    · rw [← hst]; exact (by rw [g9 .x27 (by decide),g8 .x27 (by decide),g7 .x27 (by decide),g6 .x27 (by decide),g5 .x27 (by decide),g4 .x27 (by decide),g3 .x27 (by decide),g2 .x27 (by decide),g1 .x27 (by decide),hregs.hx27])
    · rw [g9 .x2 (by decide),g8 .x2 (by decide),g7 .x2 (by decide),g6 .x2 (by decide),g5 .x2 (by decide),g4 .x2 (by decide),g3 .x2 (by decide),g2 .x2 (by decide),g1 .x2 (by decide),hregs.hx2,hctrl]
  · intro r hr; rcases hr with rfl|rfl|rfl
    · rw [g9 .x2 (by decide),g8 .x2 (by decide),g7 .x2 (by decide),g6 .x2 (by decide),g5 .x2 (by decide),g4 .x2 (by decide),g3 .x2 (by decide),g2 .x2 (by decide),g1 .x2 (by decide)]
    · rw [g9 .x3 (by decide),g8 .x3 (by decide),g7 .x3 (by decide),g6 .x3 (by decide),g5 .x3 (by decide),g4 .x3 (by decide),g3 .x3 (by decide),g2 .x3 (by decide),g1 .x3 (by decide)]
    · rw [g9 .x4 (by decide),g8 .x4 (by decide),g7 .x4 (by decide),g6 .x4 (by decide),g5 .x4 (by decide),g4 .x4 (by decide),g3 .x4 (by decide),g2 .x4 (by decide),g1 .x4 (by decide)]
#print axioms run_bkz_layout_contract

end HermiteSVP.Gen
