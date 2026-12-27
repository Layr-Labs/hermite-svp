import Submission.Rank4EnumPrepRaw
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_mul W64_add)
set_option maxHeartbeats 0
set_option maxRecDepth 8192


theorem enum_ret_keep_raw {s : State} (pc : s.pc=pcAt 351)
    (hb : s.getReg .x15=eb) (ho : s.getReg .x11=eo)
    (h8 : s.getReg .x8=workAddr eb 408)
    (c1 : BitVec.slt (s.getMem (workAddr eb 440)) (s.getMem (workAddr eb 456))=false)
    : ∃ t, GuardedRuns er s t 3 3 ∧ t.pc=pcAt 363 ∧
      RFrame s t [.x17,.x30] ∧ EFrame s t [] := by
  let s1 := (s.setReg .x30 (s.getMem (workAddr eb 440))).setPC (pcAt 352)
  have e1 : GuardedRuns er s s1 1 1 := step_ld (regions:=er) (idx:=351) (rd:=.x30) (rs1:=.x8) (off:=32) (addr:=(workAddr eb 440)) (by decide) pc rfl (by rw [show s.getReg .x8=_ from (h8)]<;> decide) (by decide) (by decide)
  obtain ⟨p1,a1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x30) (v:=s.getMem (workAddr eb 440)) (p:=pcAt 352) (by decide)
  have v1 : s1.getReg .x30=s.getMem (workAddr eb 440) := a1.trans (rfl)
  let s2 := (s1.setReg .x17 (s1.getMem (workAddr eb 456))).setPC (pcAt 353)
  have e2 : GuardedRuns er s1 s2 1 1 := step_ld (regions:=er) (idx:=352) (rd:=.x17) (rs1:=.x15) (off:=456) (addr:=(workAddr eb 456)) (by decide) p1 rfl (by rw [show s1.getReg .x15=_ from ((f1 .x15 (by decide)) |>.trans hb)]<;> decide) (by decide) (by decide)
  obtain ⟨p2,a2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x17) (v:=s1.getMem (workAddr eb 456)) (p:=pcAt 353) (by decide)
  have v2 : s2.getReg .x17=s.getMem (workAddr eb 456) := a2.trans ((m1 (workAddr eb 456)) |>.trans rfl)
  let s3 := s2.setPC (pcAt 363)
  have e3 : GuardedRuns er s2 s3 1 1 := step_bge_true (regions:=er) (idx:=353) (rs1:=.x30) (rs2:=.x17) (target:=pcAt 363) (by decide) p2 rfl (by rw [show s2.getReg .x30=_ from ((f2 .x30 (by decide)) |>.trans v1),show s2.getReg .x17=_ from (v2)]; exact c1) (by decide)
  have p3 : s3.pc=pcAt 363 := rfl
  have f3 : ∀ r, s3.getReg r=s2.getReg r := by intro r; rfl
  have m3 : ∀ a, s3.getMem a=s2.getMem a := by intro a; rfl
  refine ⟨s3,e1 |>.thenDo e2 |>.thenDo e3,p3,?_,?_⟩
  · intro r hr
    have h17 : r≠.x17 := fun h => hr (by rw [h]; decide)
    have h30 : r≠.x30 := fun h => hr (by rw [h]; decide)
    exact (f3 r) |>.trans (f2 r h17) |>.trans (f1 r h30)
  · intro a ha
    exact (m3 a) |>.trans (m2 a) |>.trans (m1 a)

theorem enum_ret_update_raw {s : State} (pc : s.pc=pcAt 351)
    (hb : s.getReg .x15=eb) (ho : s.getReg .x11=eo)
    (h8 : s.getReg .x8=workAddr eb 408)
    (c1 : BitVec.slt (s.getMem (workAddr eb 440)) (s.getMem (workAddr eb 456))=true)
    : ∃ t, GuardedRuns er s t 12 12 ∧ t.pc=pcAt 363 ∧
      t.getMem (workAddr eb 456)=s.getMem (workAddr eb 440) ∧
      t.getMem (outputAddr 4 4 0)=s.getMem (workAddr eb 408) ∧
      t.getMem (outputAddr 4 4 1)=s.getMem (workAddr eb 416) ∧
      t.getMem (outputAddr 4 4 2)=s.getMem (workAddr eb 424) ∧
      t.getMem (outputAddr 4 4 3)=s.getMem (workAddr eb 432) ∧
      RFrame s t [.x17,.x30,.x31] ∧ EFrame s t [(workAddr eb 456),(outputAddr 4 4 0),(outputAddr 4 4 1),(outputAddr 4 4 2),(outputAddr 4 4 3)] := by
  let s1 := (s.setReg .x30 (s.getMem (workAddr eb 440))).setPC (pcAt 352)
  have e1 : GuardedRuns er s s1 1 1 := step_ld (regions:=er) (idx:=351) (rd:=.x30) (rs1:=.x8) (off:=32) (addr:=(workAddr eb 440)) (by decide) pc rfl (by rw [show s.getReg .x8=_ from (h8)]<;> decide) (by decide) (by decide)
  obtain ⟨p1,a1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x30) (v:=s.getMem (workAddr eb 440)) (p:=pcAt 352) (by decide)
  have v1 : s1.getReg .x30=s.getMem (workAddr eb 440) := a1.trans (rfl)
  let s2 := (s1.setReg .x17 (s1.getMem (workAddr eb 456))).setPC (pcAt 353)
  have e2 : GuardedRuns er s1 s2 1 1 := step_ld (regions:=er) (idx:=352) (rd:=.x17) (rs1:=.x15) (off:=456) (addr:=(workAddr eb 456)) (by decide) p1 rfl (by rw [show s1.getReg .x15=_ from ((f1 .x15 (by decide)) |>.trans hb)]<;> decide) (by decide) (by decide)
  obtain ⟨p2,a2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x17) (v:=s1.getMem (workAddr eb 456)) (p:=pcAt 353) (by decide)
  have v2 : s2.getReg .x17=s.getMem (workAddr eb 456) := a2.trans ((m1 (workAddr eb 456)) |>.trans rfl)
  let s3 := s2.setPC (pcAt 354)
  have e3 : GuardedRuns er s2 s3 1 1 := step_bge_false (regions:=er) (idx:=353) (rs1:=.x30) (rs2:=.x17) (by decide) p2 rfl (by rw [show s2.getReg .x30=_ from ((f2 .x30 (by decide)) |>.trans v1),show s2.getReg .x17=_ from (v2)]; exact c1)
  have p3 : s3.pc=pcAt 354 := rfl
  have f3 : ∀ r, s3.getReg r=s2.getReg r := by intro r; rfl
  have m3 : ∀ a, s3.getMem a=s2.getMem a := by intro a; rfl
  let s4 := (s3.setMem (workAddr eb 456) (s3.getReg .x30)).setPC (pcAt 355)
  have e4 : GuardedRuns er s3 s4 1 1 := step_sd (regions:=er) (idx:=354) (rs1:=.x15) (rs2:=.x30) (off:=456) (addr:=(workAddr eb 456)) (by decide) p3 rfl (by rw [show s3.getReg .x15=_ from ((f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb)] <;> decide) (by decide) (by decide)
  obtain ⟨p4,f4,a4,m4⟩ := mem_write_spec (s:=s3) (addr:=(workAddr eb 456)) (v:=s3.getReg .x30) (p:=pcAt 355)
  have v4 : s4.getMem (workAddr eb 456)=s.getMem (workAddr eb 440) := a4.trans ((f3 .x30) |>.trans (f2 .x30 (by decide)) |>.trans v1)
  let s5 := (s4.setReg .x31 (s4.getMem (workAddr eb 408))).setPC (pcAt 356)
  have e5 : GuardedRuns er s4 s5 1 1 := step_ld (regions:=er) (idx:=355) (rd:=.x31) (rs1:=.x8) (off:=0) (addr:=(workAddr eb 408)) (by decide) p4 rfl (by rw [show s4.getReg .x8=_ from ((f4 .x8) |>.trans (f3 .x8) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans h8)]<;> decide) (by decide) (by decide)
  obtain ⟨p5,a5,f5,m5⟩ := reg_write_spec (s:=s4) (rd:=.x31) (v:=s4.getMem (workAddr eb 408)) (p:=pcAt 356) (by decide)
  have v5 : s5.getReg .x31=s.getMem (workAddr eb 408) := a5.trans ((m4 (workAddr eb 408) (by decide)) |>.trans (m3 (workAddr eb 408)) |>.trans (m2 (workAddr eb 408)) |>.trans (m1 (workAddr eb 408)) |>.trans rfl)
  let s6 := (s5.setMem (outputAddr 4 4 0) (s5.getReg .x31)).setPC (pcAt 357)
  have e6 : GuardedRuns er s5 s6 1 1 := step_sd (regions:=er) (idx:=356) (rs1:=.x11) (rs2:=.x31) (off:=0) (addr:=(outputAddr 4 4 0)) (by decide) p5 rfl (by rw [show s5.getReg .x11=_ from ((f5 .x11 (by decide)) |>.trans (f4 .x11) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p6,f6,a6,m6⟩ := mem_write_spec (s:=s5) (addr:=(outputAddr 4 4 0)) (v:=s5.getReg .x31) (p:=pcAt 357)
  have v6 : s6.getMem (outputAddr 4 4 0)=s.getMem (workAddr eb 408) := a6.trans (v5)
  let s7 := (s6.setReg .x31 (s6.getMem (workAddr eb 416))).setPC (pcAt 358)
  have e7 : GuardedRuns er s6 s7 1 1 := step_ld (regions:=er) (idx:=357) (rd:=.x31) (rs1:=.x8) (off:=8) (addr:=(workAddr eb 416)) (by decide) p6 rfl (by rw [show s6.getReg .x8=_ from ((f6 .x8) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8) |>.trans (f3 .x8) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans h8)]<;> decide) (by decide) (by decide)
  obtain ⟨p7,a7,f7,m7⟩ := reg_write_spec (s:=s6) (rd:=.x31) (v:=s6.getMem (workAddr eb 416)) (p:=pcAt 358) (by decide)
  have v7 : s7.getReg .x31=s.getMem (workAddr eb 416) := a7.trans ((m6 (workAddr eb 416) (by decide)) |>.trans (m5 (workAddr eb 416)) |>.trans (m4 (workAddr eb 416) (by decide)) |>.trans (m3 (workAddr eb 416)) |>.trans (m2 (workAddr eb 416)) |>.trans (m1 (workAddr eb 416)) |>.trans rfl)
  let s8 := (s7.setMem (outputAddr 4 4 1) (s7.getReg .x31)).setPC (pcAt 359)
  have e8 : GuardedRuns er s7 s8 1 1 := step_sd (regions:=er) (idx:=358) (rs1:=.x11) (rs2:=.x31) (off:=8) (addr:=(outputAddr 4 4 1)) (by decide) p7 rfl (by rw [show s7.getReg .x11=_ from ((f7 .x11 (by decide)) |>.trans (f6 .x11) |>.trans (f5 .x11 (by decide)) |>.trans (f4 .x11) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p8,f8,a8,m8⟩ := mem_write_spec (s:=s7) (addr:=(outputAddr 4 4 1)) (v:=s7.getReg .x31) (p:=pcAt 359)
  have v8 : s8.getMem (outputAddr 4 4 1)=s.getMem (workAddr eb 416) := a8.trans (v7)
  let s9 := (s8.setReg .x31 (s8.getMem (workAddr eb 424))).setPC (pcAt 360)
  have e9 : GuardedRuns er s8 s9 1 1 := step_ld (regions:=er) (idx:=359) (rd:=.x31) (rs1:=.x8) (off:=16) (addr:=(workAddr eb 424)) (by decide) p8 rfl (by rw [show s8.getReg .x8=_ from ((f8 .x8) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8) |>.trans (f3 .x8) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans h8)]<;> decide) (by decide) (by decide)
  obtain ⟨p9,a9,f9,m9⟩ := reg_write_spec (s:=s8) (rd:=.x31) (v:=s8.getMem (workAddr eb 424)) (p:=pcAt 360) (by decide)
  have v9 : s9.getReg .x31=s.getMem (workAddr eb 424) := a9.trans ((m8 (workAddr eb 424) (by decide)) |>.trans (m7 (workAddr eb 424)) |>.trans (m6 (workAddr eb 424) (by decide)) |>.trans (m5 (workAddr eb 424)) |>.trans (m4 (workAddr eb 424) (by decide)) |>.trans (m3 (workAddr eb 424)) |>.trans (m2 (workAddr eb 424)) |>.trans (m1 (workAddr eb 424)) |>.trans rfl)
  let s10 := (s9.setMem (outputAddr 4 4 2) (s9.getReg .x31)).setPC (pcAt 361)
  have e10 : GuardedRuns er s9 s10 1 1 := step_sd (regions:=er) (idx:=360) (rs1:=.x11) (rs2:=.x31) (off:=16) (addr:=(outputAddr 4 4 2)) (by decide) p9 rfl (by rw [show s9.getReg .x11=_ from ((f9 .x11 (by decide)) |>.trans (f8 .x11) |>.trans (f7 .x11 (by decide)) |>.trans (f6 .x11) |>.trans (f5 .x11 (by decide)) |>.trans (f4 .x11) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p10,f10,a10,m10⟩ := mem_write_spec (s:=s9) (addr:=(outputAddr 4 4 2)) (v:=s9.getReg .x31) (p:=pcAt 361)
  have v10 : s10.getMem (outputAddr 4 4 2)=s.getMem (workAddr eb 424) := a10.trans (v9)
  let s11 := (s10.setReg .x31 (s10.getMem (workAddr eb 432))).setPC (pcAt 362)
  have e11 : GuardedRuns er s10 s11 1 1 := step_ld (regions:=er) (idx:=361) (rd:=.x31) (rs1:=.x8) (off:=24) (addr:=(workAddr eb 432)) (by decide) p10 rfl (by rw [show s10.getReg .x8=_ from ((f10 .x8) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8) |>.trans (f3 .x8) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans h8)]<;> decide) (by decide) (by decide)
  obtain ⟨p11,a11,f11,m11⟩ := reg_write_spec (s:=s10) (rd:=.x31) (v:=s10.getMem (workAddr eb 432)) (p:=pcAt 362) (by decide)
  have v11 : s11.getReg .x31=s.getMem (workAddr eb 432) := a11.trans ((m10 (workAddr eb 432) (by decide)) |>.trans (m9 (workAddr eb 432)) |>.trans (m8 (workAddr eb 432) (by decide)) |>.trans (m7 (workAddr eb 432)) |>.trans (m6 (workAddr eb 432) (by decide)) |>.trans (m5 (workAddr eb 432)) |>.trans (m4 (workAddr eb 432) (by decide)) |>.trans (m3 (workAddr eb 432)) |>.trans (m2 (workAddr eb 432)) |>.trans (m1 (workAddr eb 432)) |>.trans rfl)
  let s12 := (s11.setMem (outputAddr 4 4 3) (s11.getReg .x31)).setPC (pcAt 363)
  have e12 : GuardedRuns er s11 s12 1 1 := step_sd (regions:=er) (idx:=362) (rs1:=.x11) (rs2:=.x31) (off:=24) (addr:=(outputAddr 4 4 3)) (by decide) p11 rfl (by rw [show s11.getReg .x11=_ from ((f11 .x11 (by decide)) |>.trans (f10 .x11) |>.trans (f9 .x11 (by decide)) |>.trans (f8 .x11) |>.trans (f7 .x11 (by decide)) |>.trans (f6 .x11) |>.trans (f5 .x11 (by decide)) |>.trans (f4 .x11) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p12,f12,a12,m12⟩ := mem_write_spec (s:=s11) (addr:=(outputAddr 4 4 3)) (v:=s11.getReg .x31) (p:=pcAt 363)
  have v12 : s12.getMem (outputAddr 4 4 3)=s.getMem (workAddr eb 432) := a12.trans (v11)
  refine ⟨s12,e1 |>.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo e6 |>.thenDo e7 |>.thenDo e8 |>.thenDo e9 |>.thenDo e10 |>.thenDo e11 |>.thenDo e12,p12,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((m12 (workAddr eb 456) (by decide)) |>.trans (m11 (workAddr eb 456)) |>.trans (m10 (workAddr eb 456) (by decide)) |>.trans (m9 (workAddr eb 456)) |>.trans (m8 (workAddr eb 456) (by decide)) |>.trans (m7 (workAddr eb 456)) |>.trans (m6 (workAddr eb 456) (by decide)) |>.trans (m5 (workAddr eb 456)) |>.trans v4)
  · exact ((m12 (outputAddr 4 4 0) (by decide)) |>.trans (m11 (outputAddr 4 4 0)) |>.trans (m10 (outputAddr 4 4 0) (by decide)) |>.trans (m9 (outputAddr 4 4 0)) |>.trans (m8 (outputAddr 4 4 0) (by decide)) |>.trans (m7 (outputAddr 4 4 0)) |>.trans v6)
  · exact ((m12 (outputAddr 4 4 1) (by decide)) |>.trans (m11 (outputAddr 4 4 1)) |>.trans (m10 (outputAddr 4 4 1) (by decide)) |>.trans (m9 (outputAddr 4 4 1)) |>.trans v8)
  · exact ((m12 (outputAddr 4 4 2) (by decide)) |>.trans (m11 (outputAddr 4 4 2)) |>.trans v10)
  · exact (v12)
  · intro r hr
    have h17 : r≠.x17 := fun h => hr (by rw [h]; decide)
    have h30 : r≠.x30 := fun h => hr (by rw [h]; decide)
    have h31 : r≠.x31 := fun h => hr (by rw [h]; decide)
    exact (f12 r) |>.trans (f11 r h31) |>.trans (f10 r) |>.trans (f9 r h31) |>.trans (f8 r) |>.trans (f7 r h31) |>.trans (f6 r) |>.trans (f5 r h31) |>.trans (f4 r) |>.trans (f3 r) |>.trans (f2 r h17) |>.trans (f1 r h30)
  · intro a ha
    have ha0 : a≠(workAddr eb 456) := fun h => ha (by rw [h]; decide)
    have ha1 : a≠(outputAddr 4 4 0) := fun h => ha (by rw [h]; decide)
    have ha2 : a≠(outputAddr 4 4 1) := fun h => ha (by rw [h]; decide)
    have ha3 : a≠(outputAddr 4 4 2) := fun h => ha (by rw [h]; decide)
    have ha4 : a≠(outputAddr 4 4 3) := fun h => ha (by rw [h]; decide)
    exact (m12 a ha4) |>.trans (m11 a) |>.trans (m10 a ha3) |>.trans (m9 a) |>.trans (m8 a ha2) |>.trans (m7 a) |>.trans (m6 a ha1) |>.trans (m5 a) |>.trans (m4 a ha0) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)
end HermiteSVP.Rank4Research
