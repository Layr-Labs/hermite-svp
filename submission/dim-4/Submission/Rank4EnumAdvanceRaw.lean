import Submission.Rank4EnumPrepRaw
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_mul W64_add)
set_option maxHeartbeats 0
set_option maxRecDepth 8192


theorem enum_adv_unit_raw {s : State} (pc : s.pc=pcAt 363)
    (hb : s.getReg .x15=eb) (ho : s.getReg .x11=eo)
    (c1 : ((s.getMem (workAddr eb 456)) == ((0#64)+signExtend12 (1:BitVec 12)))=true)
    : ∃ t, GuardedRuns er s t 3 3 ∧ t.pc=pcAt 371 ∧
      RFrame s t [.x6,.x30] ∧ EFrame s t [] := by
  let s1 := (s.setReg .x30 (s.getMem (workAddr eb 456))).setPC (pcAt 364)
  have e1 : GuardedRuns er s s1 1 1 := step_ld (regions:=er) (idx:=363) (rd:=.x30) (rs1:=.x15) (off:=456) (addr:=(workAddr eb 456)) (by decide) pc rfl (by rw [show s.getReg .x15=_ from (hb)]<;> decide) (by decide) (by decide)
  obtain ⟨p1,a1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x30) (v:=s.getMem (workAddr eb 456)) (p:=pcAt 364) (by decide)
  have v1 : s1.getReg .x30=s.getMem (workAddr eb 456) := a1.trans (rfl)
  let s2 := (s1.setReg .x6 ((0#64)+signExtend12 (1:BitVec 12))).setPC (pcAt 365)
  have e2 : GuardedRuns er s1 s2 1 1 := step_addi (regions:=er) (idx:=364) (rd:=.x6) (rs1:=.x0) (imm:=1) (by decide) p1 rfl (getReg_x0_eq s1)
  obtain ⟨p2,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x6) (v:=(0#64)+signExtend12 (1:BitVec 12)) (p:=pcAt 365) (by decide)
  let s3 := s2.setPC (pcAt 371)
  have e3 : GuardedRuns er s2 s3 1 1 := step_beq_true (regions:=er) (idx:=365) (rs1:=.x30) (rs2:=.x6) (target:=pcAt 371) (by decide) p2 rfl (by rw [show s2.getReg .x30=_ from ((f2 .x30 (by decide)) |>.trans v1),show s2.getReg .x6=_ from (v2)]; exact c1) (by decide)
  have p3 : s3.pc=pcAt 371 := rfl
  have f3 : ∀ r, s3.getReg r=s2.getReg r := by intro r; rfl
  have m3 : ∀ a, s3.getMem a=s2.getMem a := by intro a; rfl
  refine ⟨s3,e1 |>.thenDo e2 |>.thenDo e3,p3,?_,?_⟩
  · intro r hr
    have h6 : r≠.x6 := fun h => hr (by rw [h]; decide)
    have h30 : r≠.x30 := fun h => hr (by rw [h]; decide)
    exact (f3 r) |>.trans (f2 r h6) |>.trans (f1 r h30)
  · intro a ha
    exact (m3 a) |>.trans (m2 a) |>.trans (m1 a)

theorem enum_adv_more_raw {s : State} (pc : s.pc=pcAt 363)
    (hb : s.getReg .x15=eb) (ho : s.getReg .x11=eo)
    (c1 : ((s.getMem (workAddr eb 456)) == ((0#64)+signExtend12 (1:BitVec 12)))=false)
    (c2 : BitVec.slt ((s.getMem (workAddr eb 448))+signExtend12 (1:BitVec 12)) ((0#64)+signExtend12 (10:BitVec 12))=true)
    : ∃ t, GuardedRuns er s t 8 8 ∧ t.pc=pcAt 323 ∧
      t.getMem (workAddr eb 448)=(s.getMem (workAddr eb 448))+signExtend12 (1:BitVec 12) ∧
      RFrame s t [.x6,.x7,.x30] ∧ EFrame s t [(workAddr eb 448)] := by
  let s1 := (s.setReg .x30 (s.getMem (workAddr eb 456))).setPC (pcAt 364)
  have e1 : GuardedRuns er s s1 1 1 := step_ld (regions:=er) (idx:=363) (rd:=.x30) (rs1:=.x15) (off:=456) (addr:=(workAddr eb 456)) (by decide) pc rfl (by rw [show s.getReg .x15=_ from (hb)]<;> decide) (by decide) (by decide)
  obtain ⟨p1,a1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x30) (v:=s.getMem (workAddr eb 456)) (p:=pcAt 364) (by decide)
  have v1 : s1.getReg .x30=s.getMem (workAddr eb 456) := a1.trans (rfl)
  let s2 := (s1.setReg .x6 ((0#64)+signExtend12 (1:BitVec 12))).setPC (pcAt 365)
  have e2 : GuardedRuns er s1 s2 1 1 := step_addi (regions:=er) (idx:=364) (rd:=.x6) (rs1:=.x0) (imm:=1) (by decide) p1 rfl (getReg_x0_eq s1)
  obtain ⟨p2,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x6) (v:=(0#64)+signExtend12 (1:BitVec 12)) (p:=pcAt 365) (by decide)
  let s3 := s2.setPC (pcAt 366)
  have e3 : GuardedRuns er s2 s3 1 1 := step_beq_false (regions:=er) (idx:=365) (rs1:=.x30) (rs2:=.x6) (by decide) p2 rfl (by rw [show s2.getReg .x30=_ from ((f2 .x30 (by decide)) |>.trans v1),show s2.getReg .x6=_ from (v2)]; exact c1)
  have p3 : s3.pc=pcAt 366 := rfl
  have f3 : ∀ r, s3.getReg r=s2.getReg r := by intro r; rfl
  have m3 : ∀ a, s3.getMem a=s2.getMem a := by intro a; rfl
  let s4 := (s3.setReg .x6 (s3.getMem (workAddr eb 448))).setPC (pcAt 367)
  have e4 : GuardedRuns er s3 s4 1 1 := step_ld (regions:=er) (idx:=366) (rd:=.x6) (rs1:=.x15) (off:=448) (addr:=(workAddr eb 448)) (by decide) p3 rfl (by rw [show s3.getReg .x15=_ from ((f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb)]<;> decide) (by decide) (by decide)
  obtain ⟨p4,a4,f4,m4⟩ := reg_write_spec (s:=s3) (rd:=.x6) (v:=s3.getMem (workAddr eb 448)) (p:=pcAt 367) (by decide)
  have v4 : s4.getReg .x6=s.getMem (workAddr eb 448) := a4.trans ((m3 (workAddr eb 448)) |>.trans (m2 (workAddr eb 448)) |>.trans (m1 (workAddr eb 448)) |>.trans rfl)
  let s5 := (s4.setReg .x6 ((s.getMem (workAddr eb 448))+signExtend12 (1:BitVec 12))).setPC (pcAt 368)
  have e5 : GuardedRuns er s4 s5 1 1 := step_addi (regions:=er) (idx:=367) (rd:=.x6) (rs1:=.x6) (imm:=1) (by decide) p4 rfl (v4)
  obtain ⟨p5,v5,f5,m5⟩ := reg_write_spec (s:=s4) (rd:=.x6) (v:=(s.getMem (workAddr eb 448))+signExtend12 (1:BitVec 12)) (p:=pcAt 368) (by decide)
  let s6 := (s5.setMem (workAddr eb 448) (s5.getReg .x6)).setPC (pcAt 369)
  have e6 : GuardedRuns er s5 s6 1 1 := step_sd (regions:=er) (idx:=368) (rs1:=.x15) (rs2:=.x6) (off:=448) (addr:=(workAddr eb 448)) (by decide) p5 rfl (by rw [show s5.getReg .x15=_ from ((f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb)] <;> decide) (by decide) (by decide)
  obtain ⟨p6,f6,a6,m6⟩ := mem_write_spec (s:=s5) (addr:=(workAddr eb 448)) (v:=s5.getReg .x6) (p:=pcAt 369)
  have v6 : s6.getMem (workAddr eb 448)=(s.getMem (workAddr eb 448))+signExtend12 (1:BitVec 12) := a6.trans (v5)
  let s7 := (s6.setReg .x7 ((0#64)+signExtend12 (10:BitVec 12))).setPC (pcAt 370)
  have e7 : GuardedRuns er s6 s7 1 1 := step_addi (regions:=er) (idx:=369) (rd:=.x7) (rs1:=.x0) (imm:=10) (by decide) p6 rfl (getReg_x0_eq s6)
  obtain ⟨p7,v7,f7,m7⟩ := reg_write_spec (s:=s6) (rd:=.x7) (v:=(0#64)+signExtend12 (10:BitVec 12)) (p:=pcAt 370) (by decide)
  let s8 := s7.setPC (pcAt 323)
  have e8 : GuardedRuns er s7 s8 1 1 := step_blt_true (regions:=er) (idx:=370) (rs1:=.x6) (rs2:=.x7) (target:=pcAt 323) (by decide) p7 rfl (by rw [show s7.getReg .x6=_ from ((f7 .x6 (by decide)) |>.trans (f6 .x6) |>.trans v5),show s7.getReg .x7=_ from (v7)]; exact c2) (by decide)
  have p8 : s8.pc=pcAt 323 := rfl
  have f8 : ∀ r, s8.getReg r=s7.getReg r := by intro r; rfl
  have m8 : ∀ a, s8.getMem a=s7.getMem a := by intro a; rfl
  refine ⟨s8,e1 |>.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo e6 |>.thenDo e7 |>.thenDo e8,p8,?_,?_,?_⟩
  · exact ((m8 (workAddr eb 448)) |>.trans (m7 (workAddr eb 448)) |>.trans v6)
  · intro r hr
    have h6 : r≠.x6 := fun h => hr (by rw [h]; decide)
    have h7 : r≠.x7 := fun h => hr (by rw [h]; decide)
    have h30 : r≠.x30 := fun h => hr (by rw [h]; decide)
    exact (f8 r) |>.trans (f7 r h7) |>.trans (f6 r) |>.trans (f5 r h6) |>.trans (f4 r h6) |>.trans (f3 r) |>.trans (f2 r h6) |>.trans (f1 r h30)
  · intro a ha
    have ha0 : a≠(workAddr eb 448) := fun h => ha (by rw [h]; decide)
    exact (m8 a) |>.trans (m7 a) |>.trans (m6 a ha0) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

theorem enum_adv_end_raw {s : State} (pc : s.pc=pcAt 363)
    (hb : s.getReg .x15=eb) (ho : s.getReg .x11=eo)
    (c1 : ((s.getMem (workAddr eb 456)) == ((0#64)+signExtend12 (1:BitVec 12)))=false)
    (c2 : BitVec.slt ((s.getMem (workAddr eb 448))+signExtend12 (1:BitVec 12)) ((0#64)+signExtend12 (10:BitVec 12))=false)
    : ∃ t, GuardedRuns er s t 8 8 ∧ t.pc=pcAt 371 ∧
      t.getMem (workAddr eb 448)=(s.getMem (workAddr eb 448))+signExtend12 (1:BitVec 12) ∧
      RFrame s t [.x6,.x7,.x30] ∧ EFrame s t [(workAddr eb 448)] := by
  let s1 := (s.setReg .x30 (s.getMem (workAddr eb 456))).setPC (pcAt 364)
  have e1 : GuardedRuns er s s1 1 1 := step_ld (regions:=er) (idx:=363) (rd:=.x30) (rs1:=.x15) (off:=456) (addr:=(workAddr eb 456)) (by decide) pc rfl (by rw [show s.getReg .x15=_ from (hb)]<;> decide) (by decide) (by decide)
  obtain ⟨p1,a1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x30) (v:=s.getMem (workAddr eb 456)) (p:=pcAt 364) (by decide)
  have v1 : s1.getReg .x30=s.getMem (workAddr eb 456) := a1.trans (rfl)
  let s2 := (s1.setReg .x6 ((0#64)+signExtend12 (1:BitVec 12))).setPC (pcAt 365)
  have e2 : GuardedRuns er s1 s2 1 1 := step_addi (regions:=er) (idx:=364) (rd:=.x6) (rs1:=.x0) (imm:=1) (by decide) p1 rfl (getReg_x0_eq s1)
  obtain ⟨p2,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x6) (v:=(0#64)+signExtend12 (1:BitVec 12)) (p:=pcAt 365) (by decide)
  let s3 := s2.setPC (pcAt 366)
  have e3 : GuardedRuns er s2 s3 1 1 := step_beq_false (regions:=er) (idx:=365) (rs1:=.x30) (rs2:=.x6) (by decide) p2 rfl (by rw [show s2.getReg .x30=_ from ((f2 .x30 (by decide)) |>.trans v1),show s2.getReg .x6=_ from (v2)]; exact c1)
  have p3 : s3.pc=pcAt 366 := rfl
  have f3 : ∀ r, s3.getReg r=s2.getReg r := by intro r; rfl
  have m3 : ∀ a, s3.getMem a=s2.getMem a := by intro a; rfl
  let s4 := (s3.setReg .x6 (s3.getMem (workAddr eb 448))).setPC (pcAt 367)
  have e4 : GuardedRuns er s3 s4 1 1 := step_ld (regions:=er) (idx:=366) (rd:=.x6) (rs1:=.x15) (off:=448) (addr:=(workAddr eb 448)) (by decide) p3 rfl (by rw [show s3.getReg .x15=_ from ((f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb)]<;> decide) (by decide) (by decide)
  obtain ⟨p4,a4,f4,m4⟩ := reg_write_spec (s:=s3) (rd:=.x6) (v:=s3.getMem (workAddr eb 448)) (p:=pcAt 367) (by decide)
  have v4 : s4.getReg .x6=s.getMem (workAddr eb 448) := a4.trans ((m3 (workAddr eb 448)) |>.trans (m2 (workAddr eb 448)) |>.trans (m1 (workAddr eb 448)) |>.trans rfl)
  let s5 := (s4.setReg .x6 ((s.getMem (workAddr eb 448))+signExtend12 (1:BitVec 12))).setPC (pcAt 368)
  have e5 : GuardedRuns er s4 s5 1 1 := step_addi (regions:=er) (idx:=367) (rd:=.x6) (rs1:=.x6) (imm:=1) (by decide) p4 rfl (v4)
  obtain ⟨p5,v5,f5,m5⟩ := reg_write_spec (s:=s4) (rd:=.x6) (v:=(s.getMem (workAddr eb 448))+signExtend12 (1:BitVec 12)) (p:=pcAt 368) (by decide)
  let s6 := (s5.setMem (workAddr eb 448) (s5.getReg .x6)).setPC (pcAt 369)
  have e6 : GuardedRuns er s5 s6 1 1 := step_sd (regions:=er) (idx:=368) (rs1:=.x15) (rs2:=.x6) (off:=448) (addr:=(workAddr eb 448)) (by decide) p5 rfl (by rw [show s5.getReg .x15=_ from ((f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb)] <;> decide) (by decide) (by decide)
  obtain ⟨p6,f6,a6,m6⟩ := mem_write_spec (s:=s5) (addr:=(workAddr eb 448)) (v:=s5.getReg .x6) (p:=pcAt 369)
  have v6 : s6.getMem (workAddr eb 448)=(s.getMem (workAddr eb 448))+signExtend12 (1:BitVec 12) := a6.trans (v5)
  let s7 := (s6.setReg .x7 ((0#64)+signExtend12 (10:BitVec 12))).setPC (pcAt 370)
  have e7 : GuardedRuns er s6 s7 1 1 := step_addi (regions:=er) (idx:=369) (rd:=.x7) (rs1:=.x0) (imm:=10) (by decide) p6 rfl (getReg_x0_eq s6)
  obtain ⟨p7,v7,f7,m7⟩ := reg_write_spec (s:=s6) (rd:=.x7) (v:=(0#64)+signExtend12 (10:BitVec 12)) (p:=pcAt 370) (by decide)
  let s8 := s7.setPC (pcAt 371)
  have e8 : GuardedRuns er s7 s8 1 1 := step_blt_false (regions:=er) (idx:=370) (rs1:=.x6) (rs2:=.x7) (by decide) p7 rfl (by rw [show s7.getReg .x6=_ from ((f7 .x6 (by decide)) |>.trans (f6 .x6) |>.trans v5),show s7.getReg .x7=_ from (v7)]; exact c2)
  have p8 : s8.pc=pcAt 371 := rfl
  have f8 : ∀ r, s8.getReg r=s7.getReg r := by intro r; rfl
  have m8 : ∀ a, s8.getMem a=s7.getMem a := by intro a; rfl
  refine ⟨s8,e1 |>.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo e6 |>.thenDo e7 |>.thenDo e8,p8,?_,?_,?_⟩
  · exact ((m8 (workAddr eb 448)) |>.trans (m7 (workAddr eb 448)) |>.trans v6)
  · intro r hr
    have h6 : r≠.x6 := fun h => hr (by rw [h]; decide)
    have h7 : r≠.x7 := fun h => hr (by rw [h]; decide)
    have h30 : r≠.x30 := fun h => hr (by rw [h]; decide)
    exact (f8 r) |>.trans (f7 r h7) |>.trans (f6 r) |>.trans (f5 r h6) |>.trans (f4 r h6) |>.trans (f3 r) |>.trans (f2 r h6) |>.trans (f1 r h30)
  · intro a ha
    have ha0 : a≠(workAddr eb 448) := fun h => ha (by rw [h]; decide)
    exact (m8 a) |>.trans (m7 a) |>.trans (m6 a ha0) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

theorem enum_halt_raw {s : State} (pc : s.pc=pcAt 371)
    (hb : s.getReg .x15=eb) (ho : s.getReg .x11=eo)
    : ∃ t, GuardedRuns er s t 2 2 ∧ t.pc=pcAt 373 ∧
      t.getReg .x5=(0#64)+signExtend12 (1:BitVec 12) ∧
      t.getReg .x10=0#64 ∧
      RFrame s t [.x5,.x10] ∧ EFrame s t [] := by
  let s1 := (s.setReg .x5 ((0#64)+signExtend12 (1:BitVec 12))).setPC (pcAt 372)
  have e1 : GuardedRuns er s s1 1 1 := step_addi (regions:=er) (idx:=371) (rd:=.x5) (rs1:=.x0) (imm:=1) (by decide) pc rfl (getReg_x0_eq s)
  obtain ⟨p1,v1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x5) (v:=(0#64)+signExtend12 (1:BitVec 12)) (p:=pcAt 372) (by decide)
  let s2 := (s1.setReg .x10 (0#64)).setPC (pcAt 373)
  have e2 : GuardedRuns er s1 s2 1 1 := step_mv (regions:=er) (idx:=372) (rd:=.x10) (rs1:=.x0) (by decide) p1 rfl (getReg_x0_eq s1)
  obtain ⟨p2,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x10) (v:=0#64) (p:=pcAt 373) (by decide)
  refine ⟨s2,e1 |>.thenDo e2,p2,?_,?_,?_,?_⟩
  · exact ((f2 .x5 (by decide)) |>.trans v1)
  · exact (v2)
  · intro r hr
    have h5 : r≠.x5 := fun h => hr (by rw [h]; decide)
    have h10 : r≠.x10 := fun h => hr (by rw [h]; decide)
    exact (f2 r h10) |>.trans (f1 r h5)
  · intro a ha
    exact (m2 a) |>.trans (m1 a)
end HermiteSVP.Rank4Research
