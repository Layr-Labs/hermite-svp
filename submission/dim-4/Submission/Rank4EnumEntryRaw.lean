import Submission.Rank4EnumPrepRaw
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_mul W64_add)
set_option maxHeartbeats 0
set_option maxRecDepth 8192


theorem enum_entry_unit_raw {s : State} (pc : s.pc=pcAt 303)
    (hb : s.getReg .x15=eb) (ho : s.getReg .x11=eo)
    (h8 : s.getReg .x8=workAddr eb 120)
    (c1 : ((s.getMem (workAddr eb 32)) == ((0#64)+signExtend12 (1:BitVec 12)))=true)
    : ∃ t, GuardedRuns er s t 3 3 ∧ t.pc=pcAt 116 ∧
      RFrame s t [.x6,.x17] ∧ EFrame s t [] := by
  let s1 := (s.setReg .x17 (s.getMem (workAddr eb 32))).setPC (pcAt 304)
  have e1 : GuardedRuns er s s1 1 1 := step_ld (regions:=er) (idx:=303) (rd:=.x17) (rs1:=.x15) (off:=32) (addr:=(workAddr eb 32)) (by decide) pc rfl (by rw [show s.getReg .x15=_ from (hb)]<;> decide) (by decide) (by decide)
  obtain ⟨p1,a1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x17) (v:=s.getMem (workAddr eb 32)) (p:=pcAt 304) (by decide)
  have v1 : s1.getReg .x17=s.getMem (workAddr eb 32) := a1.trans (rfl)
  let s2 := (s1.setReg .x6 ((0#64)+signExtend12 (1:BitVec 12))).setPC (pcAt 305)
  have e2 : GuardedRuns er s1 s2 1 1 := step_addi (regions:=er) (idx:=304) (rd:=.x6) (rs1:=.x0) (imm:=1) (by decide) p1 rfl (getReg_x0_eq s1)
  obtain ⟨p2,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x6) (v:=(0#64)+signExtend12 (1:BitVec 12)) (p:=pcAt 305) (by decide)
  let s3 := s2.setPC (pcAt 116)
  have e3 : GuardedRuns er s2 s3 1 1 := step_beq_true (regions:=er) (idx:=305) (rs1:=.x17) (rs2:=.x6) (target:=pcAt 116) (by decide) p2 rfl (by rw [show s2.getReg .x17=_ from ((f2 .x17 (by decide)) |>.trans v1),show s2.getReg .x6=_ from (v2)]; exact c1) (by decide)
  have p3 : s3.pc=pcAt 116 := rfl
  have f3 : ∀ r, s3.getReg r=s2.getReg r := by intro r; rfl
  have m3 : ∀ a, s3.getMem a=s2.getMem a := by intro a; rfl
  refine ⟨s3,e1 |>.thenDo e2 |>.thenDo e3,p3,?_,?_⟩
  · intro r hr
    have h6 : r≠.x6 := fun h => hr (by rw [h]; decide)
    have h17 : r≠.x17 := fun h => hr (by rw [h]; decide)
    exact (f3 r) |>.trans (f2 r h6) |>.trans (f1 r h17)
  · intro a ha
    exact (m3 a) |>.trans (m2 a) |>.trans (m1 a)

theorem enum_entry_b1_raw {s : State} (pc : s.pc=pcAt 303)
    (hb : s.getReg .x15=eb) (ho : s.getReg .x11=eo)
    (h8 : s.getReg .x8=workAddr eb 120)
    (c1 : ((s.getMem (workAddr eb 32)) == ((0#64)+signExtend12 (1:BitVec 12)))=false)
    (c2 : BitVec.slt (s.getMem (workAddr eb 152)) (s.getMem (workAddr eb 32))=true)
    : ∃ t, GuardedRuns er s t 19 19 ∧ t.pc=pcAt 323 ∧
      t.getMem (workAddr eb 456)=s.getMem (workAddr eb 152) ∧
      t.getMem (workAddr eb 448)=(0#64)+signExtend12 (2:BitVec 12) ∧
      t.getMem (outputAddr 4 4 0)=s.getMem (workAddr eb 120) ∧
      t.getMem (outputAddr 4 4 1)=s.getMem (workAddr eb 128) ∧
      t.getMem (outputAddr 4 4 2)=s.getMem (workAddr eb 136) ∧
      t.getMem (outputAddr 4 4 3)=s.getMem (workAddr eb 144) ∧
      RFrame s t [.x6,.x17,.x30] ∧ EFrame s t [(workAddr eb 456),(outputAddr 4 4 0),(outputAddr 4 4 1),(outputAddr 4 4 2),(outputAddr 4 4 3),(workAddr eb 448)] := by
  let s1 := (s.setReg .x17 (s.getMem (workAddr eb 32))).setPC (pcAt 304)
  have e1 : GuardedRuns er s s1 1 1 := step_ld (regions:=er) (idx:=303) (rd:=.x17) (rs1:=.x15) (off:=32) (addr:=(workAddr eb 32)) (by decide) pc rfl (by rw [show s.getReg .x15=_ from (hb)]<;> decide) (by decide) (by decide)
  obtain ⟨p1,a1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x17) (v:=s.getMem (workAddr eb 32)) (p:=pcAt 304) (by decide)
  have v1 : s1.getReg .x17=s.getMem (workAddr eb 32) := a1.trans (rfl)
  let s2 := (s1.setReg .x6 ((0#64)+signExtend12 (1:BitVec 12))).setPC (pcAt 305)
  have e2 : GuardedRuns er s1 s2 1 1 := step_addi (regions:=er) (idx:=304) (rd:=.x6) (rs1:=.x0) (imm:=1) (by decide) p1 rfl (getReg_x0_eq s1)
  obtain ⟨p2,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x6) (v:=(0#64)+signExtend12 (1:BitVec 12)) (p:=pcAt 305) (by decide)
  let s3 := s2.setPC (pcAt 306)
  have e3 : GuardedRuns er s2 s3 1 1 := step_beq_false (regions:=er) (idx:=305) (rs1:=.x17) (rs2:=.x6) (by decide) p2 rfl (by rw [show s2.getReg .x17=_ from ((f2 .x17 (by decide)) |>.trans v1),show s2.getReg .x6=_ from (v2)]; exact c1)
  have p3 : s3.pc=pcAt 306 := rfl
  have f3 : ∀ r, s3.getReg r=s2.getReg r := by intro r; rfl
  have m3 : ∀ a, s3.getMem a=s2.getMem a := by intro a; rfl
  let s4 := (s3.setReg .x30 (s3.getMem (workAddr eb 152))).setPC (pcAt 307)
  have e4 : GuardedRuns er s3 s4 1 1 := step_ld (regions:=er) (idx:=306) (rd:=.x30) (rs1:=.x8) (off:=32) (addr:=(workAddr eb 152)) (by decide) p3 rfl (by rw [show s3.getReg .x8=_ from ((f3 .x8) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans h8)]<;> decide) (by decide) (by decide)
  obtain ⟨p4,a4,f4,m4⟩ := reg_write_spec (s:=s3) (rd:=.x30) (v:=s3.getMem (workAddr eb 152)) (p:=pcAt 307) (by decide)
  have v4 : s4.getReg .x30=s.getMem (workAddr eb 152) := a4.trans ((m3 (workAddr eb 152)) |>.trans (m2 (workAddr eb 152)) |>.trans (m1 (workAddr eb 152)) |>.trans rfl)
  let s5 := s4.setPC (pcAt 308)
  have e5 : GuardedRuns er s4 s5 1 1 := step_bge_false (regions:=er) (idx:=307) (rs1:=.x30) (rs2:=.x17) (by decide) p4 rfl (by rw [show s4.getReg .x30=_ from (v4),show s4.getReg .x17=_ from ((f4 .x17 (by decide)) |>.trans (f3 .x17) |>.trans (f2 .x17 (by decide)) |>.trans v1)]; exact c2)
  have p5 : s5.pc=pcAt 308 := rfl
  have f5 : ∀ r, s5.getReg r=s4.getReg r := by intro r; rfl
  have m5 : ∀ a, s5.getMem a=s4.getMem a := by intro a; rfl
  let s6 := (s5.setReg .x17 (s.getMem (workAddr eb 152))).setPC (pcAt 309)
  have e6 : GuardedRuns er s5 s6 1 1 := step_mv (regions:=er) (idx:=308) (rd:=.x17) (rs1:=.x30) (by decide) p5 rfl ((f5 .x30) |>.trans v4)
  obtain ⟨p6,v6,f6,m6⟩ := reg_write_spec (s:=s5) (rd:=.x17) (v:=s.getMem (workAddr eb 152)) (p:=pcAt 309) (by decide)
  let s7 := (s6.setReg .x6 (workAddr eb 120)).setPC (pcAt 310)
  have e7 : GuardedRuns er s6 s7 1 1 := step_mv (regions:=er) (idx:=309) (rd:=.x6) (rs1:=.x8) (by decide) p6 rfl ((f6 .x8 (by decide)) |>.trans (f5 .x8) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans h8)
  obtain ⟨p7,v7,f7,m7⟩ := reg_write_spec (s:=s6) (rd:=.x6) (v:=workAddr eb 120) (p:=pcAt 310) (by decide)
  let s8 := s7.setPC (pcAt 312)
  have e8 : GuardedRuns er s7 s8 1 1 := step_j (regions:=er) (idx:=310) (target:=pcAt 312) (by decide) p7 rfl (by decide)
  have p8 : s8.pc=pcAt 312 := rfl
  have f8 : ∀ r, s8.getReg r=s7.getReg r := by intro r; rfl
  have m8 : ∀ a, s8.getMem a=s7.getMem a := by intro a; rfl
  let s9 := (s8.setMem (workAddr eb 456) (s8.getReg .x17)).setPC (pcAt 313)
  have e9 : GuardedRuns er s8 s9 1 1 := step_sd (regions:=er) (idx:=312) (rs1:=.x15) (rs2:=.x17) (off:=456) (addr:=(workAddr eb 456)) (by decide) p8 rfl (by rw [show s8.getReg .x15=_ from ((f8 .x15) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb)] <;> decide) (by decide) (by decide)
  obtain ⟨p9,f9,a9,m9⟩ := mem_write_spec (s:=s8) (addr:=(workAddr eb 456)) (v:=s8.getReg .x17) (p:=pcAt 313)
  have v9 : s9.getMem (workAddr eb 456)=s.getMem (workAddr eb 152) := a9.trans ((f8 .x17) |>.trans (f7 .x17 (by decide)) |>.trans v6)
  let s10 := (s9.setReg .x30 (s9.getMem (workAddr eb 120))).setPC (pcAt 314)
  have e10 : GuardedRuns er s9 s10 1 1 := step_ld (regions:=er) (idx:=313) (rd:=.x30) (rs1:=.x6) (off:=0) (addr:=(workAddr eb 120)) (by decide) p9 rfl (by rw [show s9.getReg .x6=_ from ((f9 .x6) |>.trans (f8 .x6) |>.trans v7)]<;> decide) (by decide) (by decide)
  obtain ⟨p10,a10,f10,m10⟩ := reg_write_spec (s:=s9) (rd:=.x30) (v:=s9.getMem (workAddr eb 120)) (p:=pcAt 314) (by decide)
  have v10 : s10.getReg .x30=s.getMem (workAddr eb 120) := a10.trans ((m9 (workAddr eb 120) (by decide)) |>.trans (m8 (workAddr eb 120)) |>.trans (m7 (workAddr eb 120)) |>.trans (m6 (workAddr eb 120)) |>.trans (m5 (workAddr eb 120)) |>.trans (m4 (workAddr eb 120)) |>.trans (m3 (workAddr eb 120)) |>.trans (m2 (workAddr eb 120)) |>.trans (m1 (workAddr eb 120)) |>.trans rfl)
  let s11 := (s10.setMem (outputAddr 4 4 0) (s10.getReg .x30)).setPC (pcAt 315)
  have e11 : GuardedRuns er s10 s11 1 1 := step_sd (regions:=er) (idx:=314) (rs1:=.x11) (rs2:=.x30) (off:=0) (addr:=(outputAddr 4 4 0)) (by decide) p10 rfl (by rw [show s10.getReg .x11=_ from ((f10 .x11 (by decide)) |>.trans (f9 .x11) |>.trans (f8 .x11) |>.trans (f7 .x11 (by decide)) |>.trans (f6 .x11 (by decide)) |>.trans (f5 .x11) |>.trans (f4 .x11 (by decide)) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p11,f11,a11,m11⟩ := mem_write_spec (s:=s10) (addr:=(outputAddr 4 4 0)) (v:=s10.getReg .x30) (p:=pcAt 315)
  have v11 : s11.getMem (outputAddr 4 4 0)=s.getMem (workAddr eb 120) := a11.trans (v10)
  let s12 := (s11.setReg .x30 (s11.getMem (workAddr eb 128))).setPC (pcAt 316)
  have e12 : GuardedRuns er s11 s12 1 1 := step_ld (regions:=er) (idx:=315) (rd:=.x30) (rs1:=.x6) (off:=8) (addr:=(workAddr eb 128)) (by decide) p11 rfl (by rw [show s11.getReg .x6=_ from ((f11 .x6) |>.trans (f10 .x6 (by decide)) |>.trans (f9 .x6) |>.trans (f8 .x6) |>.trans v7)]<;> decide) (by decide) (by decide)
  obtain ⟨p12,a12,f12,m12⟩ := reg_write_spec (s:=s11) (rd:=.x30) (v:=s11.getMem (workAddr eb 128)) (p:=pcAt 316) (by decide)
  have v12 : s12.getReg .x30=s.getMem (workAddr eb 128) := a12.trans ((m11 (workAddr eb 128) (by decide)) |>.trans (m10 (workAddr eb 128)) |>.trans (m9 (workAddr eb 128) (by decide)) |>.trans (m8 (workAddr eb 128)) |>.trans (m7 (workAddr eb 128)) |>.trans (m6 (workAddr eb 128)) |>.trans (m5 (workAddr eb 128)) |>.trans (m4 (workAddr eb 128)) |>.trans (m3 (workAddr eb 128)) |>.trans (m2 (workAddr eb 128)) |>.trans (m1 (workAddr eb 128)) |>.trans rfl)
  let s13 := (s12.setMem (outputAddr 4 4 1) (s12.getReg .x30)).setPC (pcAt 317)
  have e13 : GuardedRuns er s12 s13 1 1 := step_sd (regions:=er) (idx:=316) (rs1:=.x11) (rs2:=.x30) (off:=8) (addr:=(outputAddr 4 4 1)) (by decide) p12 rfl (by rw [show s12.getReg .x11=_ from ((f12 .x11 (by decide)) |>.trans (f11 .x11) |>.trans (f10 .x11 (by decide)) |>.trans (f9 .x11) |>.trans (f8 .x11) |>.trans (f7 .x11 (by decide)) |>.trans (f6 .x11 (by decide)) |>.trans (f5 .x11) |>.trans (f4 .x11 (by decide)) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p13,f13,a13,m13⟩ := mem_write_spec (s:=s12) (addr:=(outputAddr 4 4 1)) (v:=s12.getReg .x30) (p:=pcAt 317)
  have v13 : s13.getMem (outputAddr 4 4 1)=s.getMem (workAddr eb 128) := a13.trans (v12)
  let s14 := (s13.setReg .x30 (s13.getMem (workAddr eb 136))).setPC (pcAt 318)
  have e14 : GuardedRuns er s13 s14 1 1 := step_ld (regions:=er) (idx:=317) (rd:=.x30) (rs1:=.x6) (off:=16) (addr:=(workAddr eb 136)) (by decide) p13 rfl (by rw [show s13.getReg .x6=_ from ((f13 .x6) |>.trans (f12 .x6 (by decide)) |>.trans (f11 .x6) |>.trans (f10 .x6 (by decide)) |>.trans (f9 .x6) |>.trans (f8 .x6) |>.trans v7)]<;> decide) (by decide) (by decide)
  obtain ⟨p14,a14,f14,m14⟩ := reg_write_spec (s:=s13) (rd:=.x30) (v:=s13.getMem (workAddr eb 136)) (p:=pcAt 318) (by decide)
  have v14 : s14.getReg .x30=s.getMem (workAddr eb 136) := a14.trans ((m13 (workAddr eb 136) (by decide)) |>.trans (m12 (workAddr eb 136)) |>.trans (m11 (workAddr eb 136) (by decide)) |>.trans (m10 (workAddr eb 136)) |>.trans (m9 (workAddr eb 136) (by decide)) |>.trans (m8 (workAddr eb 136)) |>.trans (m7 (workAddr eb 136)) |>.trans (m6 (workAddr eb 136)) |>.trans (m5 (workAddr eb 136)) |>.trans (m4 (workAddr eb 136)) |>.trans (m3 (workAddr eb 136)) |>.trans (m2 (workAddr eb 136)) |>.trans (m1 (workAddr eb 136)) |>.trans rfl)
  let s15 := (s14.setMem (outputAddr 4 4 2) (s14.getReg .x30)).setPC (pcAt 319)
  have e15 : GuardedRuns er s14 s15 1 1 := step_sd (regions:=er) (idx:=318) (rs1:=.x11) (rs2:=.x30) (off:=16) (addr:=(outputAddr 4 4 2)) (by decide) p14 rfl (by rw [show s14.getReg .x11=_ from ((f14 .x11 (by decide)) |>.trans (f13 .x11) |>.trans (f12 .x11 (by decide)) |>.trans (f11 .x11) |>.trans (f10 .x11 (by decide)) |>.trans (f9 .x11) |>.trans (f8 .x11) |>.trans (f7 .x11 (by decide)) |>.trans (f6 .x11 (by decide)) |>.trans (f5 .x11) |>.trans (f4 .x11 (by decide)) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p15,f15,a15,m15⟩ := mem_write_spec (s:=s14) (addr:=(outputAddr 4 4 2)) (v:=s14.getReg .x30) (p:=pcAt 319)
  have v15 : s15.getMem (outputAddr 4 4 2)=s.getMem (workAddr eb 136) := a15.trans (v14)
  let s16 := (s15.setReg .x30 (s15.getMem (workAddr eb 144))).setPC (pcAt 320)
  have e16 : GuardedRuns er s15 s16 1 1 := step_ld (regions:=er) (idx:=319) (rd:=.x30) (rs1:=.x6) (off:=24) (addr:=(workAddr eb 144)) (by decide) p15 rfl (by rw [show s15.getReg .x6=_ from ((f15 .x6) |>.trans (f14 .x6 (by decide)) |>.trans (f13 .x6) |>.trans (f12 .x6 (by decide)) |>.trans (f11 .x6) |>.trans (f10 .x6 (by decide)) |>.trans (f9 .x6) |>.trans (f8 .x6) |>.trans v7)]<;> decide) (by decide) (by decide)
  obtain ⟨p16,a16,f16,m16⟩ := reg_write_spec (s:=s15) (rd:=.x30) (v:=s15.getMem (workAddr eb 144)) (p:=pcAt 320) (by decide)
  have v16 : s16.getReg .x30=s.getMem (workAddr eb 144) := a16.trans ((m15 (workAddr eb 144) (by decide)) |>.trans (m14 (workAddr eb 144)) |>.trans (m13 (workAddr eb 144) (by decide)) |>.trans (m12 (workAddr eb 144)) |>.trans (m11 (workAddr eb 144) (by decide)) |>.trans (m10 (workAddr eb 144)) |>.trans (m9 (workAddr eb 144) (by decide)) |>.trans (m8 (workAddr eb 144)) |>.trans (m7 (workAddr eb 144)) |>.trans (m6 (workAddr eb 144)) |>.trans (m5 (workAddr eb 144)) |>.trans (m4 (workAddr eb 144)) |>.trans (m3 (workAddr eb 144)) |>.trans (m2 (workAddr eb 144)) |>.trans (m1 (workAddr eb 144)) |>.trans rfl)
  let s17 := (s16.setMem (outputAddr 4 4 3) (s16.getReg .x30)).setPC (pcAt 321)
  have e17 : GuardedRuns er s16 s17 1 1 := step_sd (regions:=er) (idx:=320) (rs1:=.x11) (rs2:=.x30) (off:=24) (addr:=(outputAddr 4 4 3)) (by decide) p16 rfl (by rw [show s16.getReg .x11=_ from ((f16 .x11 (by decide)) |>.trans (f15 .x11) |>.trans (f14 .x11 (by decide)) |>.trans (f13 .x11) |>.trans (f12 .x11 (by decide)) |>.trans (f11 .x11) |>.trans (f10 .x11 (by decide)) |>.trans (f9 .x11) |>.trans (f8 .x11) |>.trans (f7 .x11 (by decide)) |>.trans (f6 .x11 (by decide)) |>.trans (f5 .x11) |>.trans (f4 .x11 (by decide)) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p17,f17,a17,m17⟩ := mem_write_spec (s:=s16) (addr:=(outputAddr 4 4 3)) (v:=s16.getReg .x30) (p:=pcAt 321)
  have v17 : s17.getMem (outputAddr 4 4 3)=s.getMem (workAddr eb 144) := a17.trans (v16)
  let s18 := (s17.setReg .x6 ((0#64)+signExtend12 (2:BitVec 12))).setPC (pcAt 322)
  have e18 : GuardedRuns er s17 s18 1 1 := step_addi (regions:=er) (idx:=321) (rd:=.x6) (rs1:=.x0) (imm:=2) (by decide) p17 rfl (getReg_x0_eq s17)
  obtain ⟨p18,v18,f18,m18⟩ := reg_write_spec (s:=s17) (rd:=.x6) (v:=(0#64)+signExtend12 (2:BitVec 12)) (p:=pcAt 322) (by decide)
  let s19 := (s18.setMem (workAddr eb 448) (s18.getReg .x6)).setPC (pcAt 323)
  have e19 : GuardedRuns er s18 s19 1 1 := step_sd (regions:=er) (idx:=322) (rs1:=.x15) (rs2:=.x6) (off:=448) (addr:=(workAddr eb 448)) (by decide) p18 rfl (by rw [show s18.getReg .x15=_ from ((f18 .x15 (by decide)) |>.trans (f17 .x15) |>.trans (f16 .x15 (by decide)) |>.trans (f15 .x15) |>.trans (f14 .x15 (by decide)) |>.trans (f13 .x15) |>.trans (f12 .x15 (by decide)) |>.trans (f11 .x15) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15) |>.trans (f8 .x15) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb)] <;> decide) (by decide) (by decide)
  obtain ⟨p19,f19,a19,m19⟩ := mem_write_spec (s:=s18) (addr:=(workAddr eb 448)) (v:=s18.getReg .x6) (p:=pcAt 323)
  have v19 : s19.getMem (workAddr eb 448)=(0#64)+signExtend12 (2:BitVec 12) := a19.trans (v18)
  refine ⟨s19,e1 |>.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo e6 |>.thenDo e7 |>.thenDo e8 |>.thenDo e9 |>.thenDo e10 |>.thenDo e11 |>.thenDo e12 |>.thenDo e13 |>.thenDo e14 |>.thenDo e15 |>.thenDo e16 |>.thenDo e17 |>.thenDo e18 |>.thenDo e19,p19,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((m19 (workAddr eb 456) (by decide)) |>.trans (m18 (workAddr eb 456)) |>.trans (m17 (workAddr eb 456) (by decide)) |>.trans (m16 (workAddr eb 456)) |>.trans (m15 (workAddr eb 456) (by decide)) |>.trans (m14 (workAddr eb 456)) |>.trans (m13 (workAddr eb 456) (by decide)) |>.trans (m12 (workAddr eb 456)) |>.trans (m11 (workAddr eb 456) (by decide)) |>.trans (m10 (workAddr eb 456)) |>.trans v9)
  · exact (v19)
  · exact ((m19 (outputAddr 4 4 0) (by decide)) |>.trans (m18 (outputAddr 4 4 0)) |>.trans (m17 (outputAddr 4 4 0) (by decide)) |>.trans (m16 (outputAddr 4 4 0)) |>.trans (m15 (outputAddr 4 4 0) (by decide)) |>.trans (m14 (outputAddr 4 4 0)) |>.trans (m13 (outputAddr 4 4 0) (by decide)) |>.trans (m12 (outputAddr 4 4 0)) |>.trans v11)
  · exact ((m19 (outputAddr 4 4 1) (by decide)) |>.trans (m18 (outputAddr 4 4 1)) |>.trans (m17 (outputAddr 4 4 1) (by decide)) |>.trans (m16 (outputAddr 4 4 1)) |>.trans (m15 (outputAddr 4 4 1) (by decide)) |>.trans (m14 (outputAddr 4 4 1)) |>.trans v13)
  · exact ((m19 (outputAddr 4 4 2) (by decide)) |>.trans (m18 (outputAddr 4 4 2)) |>.trans (m17 (outputAddr 4 4 2) (by decide)) |>.trans (m16 (outputAddr 4 4 2)) |>.trans v15)
  · exact ((m19 (outputAddr 4 4 3) (by decide)) |>.trans (m18 (outputAddr 4 4 3)) |>.trans v17)
  · intro r hr
    have h6 : r≠.x6 := fun h => hr (by rw [h]; decide)
    have h17 : r≠.x17 := fun h => hr (by rw [h]; decide)
    have h30 : r≠.x30 := fun h => hr (by rw [h]; decide)
    exact (f19 r) |>.trans (f18 r h6) |>.trans (f17 r) |>.trans (f16 r h30) |>.trans (f15 r) |>.trans (f14 r h30) |>.trans (f13 r) |>.trans (f12 r h30) |>.trans (f11 r) |>.trans (f10 r h30) |>.trans (f9 r) |>.trans (f8 r) |>.trans (f7 r h6) |>.trans (f6 r h17) |>.trans (f5 r) |>.trans (f4 r h30) |>.trans (f3 r) |>.trans (f2 r h6) |>.trans (f1 r h17)
  · intro a ha
    have ha0 : a≠(workAddr eb 456) := fun h => ha (by rw [h]; decide)
    have ha1 : a≠(outputAddr 4 4 0) := fun h => ha (by rw [h]; decide)
    have ha2 : a≠(outputAddr 4 4 1) := fun h => ha (by rw [h]; decide)
    have ha3 : a≠(outputAddr 4 4 2) := fun h => ha (by rw [h]; decide)
    have ha4 : a≠(outputAddr 4 4 3) := fun h => ha (by rw [h]; decide)
    have ha5 : a≠(workAddr eb 448) := fun h => ha (by rw [h]; decide)
    exact (m19 a ha5) |>.trans (m18 a) |>.trans (m17 a ha4) |>.trans (m16 a) |>.trans (m15 a ha3) |>.trans (m14 a) |>.trans (m13 a ha2) |>.trans (m12 a) |>.trans (m11 a ha1) |>.trans (m10 a) |>.trans (m9 a ha0) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

theorem enum_entry_b4_raw {s : State} (pc : s.pc=pcAt 303)
    (hb : s.getReg .x15=eb) (ho : s.getReg .x11=eo)
    (h8 : s.getReg .x8=workAddr eb 120)
    (c1 : ((s.getMem (workAddr eb 32)) == ((0#64)+signExtend12 (1:BitVec 12)))=false)
    (c2 : BitVec.slt (s.getMem (workAddr eb 152)) (s.getMem (workAddr eb 32))=false)
    : ∃ t, GuardedRuns er s t 17 17 ∧ t.pc=pcAt 323 ∧
      t.getMem (workAddr eb 456)=s.getMem (workAddr eb 32) ∧
      t.getMem (workAddr eb 448)=(0#64)+signExtend12 (2:BitVec 12) ∧
      t.getMem (outputAddr 4 4 0)=s.getMem (workAddr eb 0) ∧
      t.getMem (outputAddr 4 4 1)=s.getMem (workAddr eb 8) ∧
      t.getMem (outputAddr 4 4 2)=s.getMem (workAddr eb 16) ∧
      t.getMem (outputAddr 4 4 3)=s.getMem (workAddr eb 24) ∧
      RFrame s t [.x6,.x17,.x30] ∧ EFrame s t [(workAddr eb 456),(outputAddr 4 4 0),(outputAddr 4 4 1),(outputAddr 4 4 2),(outputAddr 4 4 3),(workAddr eb 448)] := by
  let s1 := (s.setReg .x17 (s.getMem (workAddr eb 32))).setPC (pcAt 304)
  have e1 : GuardedRuns er s s1 1 1 := step_ld (regions:=er) (idx:=303) (rd:=.x17) (rs1:=.x15) (off:=32) (addr:=(workAddr eb 32)) (by decide) pc rfl (by rw [show s.getReg .x15=_ from (hb)]<;> decide) (by decide) (by decide)
  obtain ⟨p1,a1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x17) (v:=s.getMem (workAddr eb 32)) (p:=pcAt 304) (by decide)
  have v1 : s1.getReg .x17=s.getMem (workAddr eb 32) := a1.trans (rfl)
  let s2 := (s1.setReg .x6 ((0#64)+signExtend12 (1:BitVec 12))).setPC (pcAt 305)
  have e2 : GuardedRuns er s1 s2 1 1 := step_addi (regions:=er) (idx:=304) (rd:=.x6) (rs1:=.x0) (imm:=1) (by decide) p1 rfl (getReg_x0_eq s1)
  obtain ⟨p2,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x6) (v:=(0#64)+signExtend12 (1:BitVec 12)) (p:=pcAt 305) (by decide)
  let s3 := s2.setPC (pcAt 306)
  have e3 : GuardedRuns er s2 s3 1 1 := step_beq_false (regions:=er) (idx:=305) (rs1:=.x17) (rs2:=.x6) (by decide) p2 rfl (by rw [show s2.getReg .x17=_ from ((f2 .x17 (by decide)) |>.trans v1),show s2.getReg .x6=_ from (v2)]; exact c1)
  have p3 : s3.pc=pcAt 306 := rfl
  have f3 : ∀ r, s3.getReg r=s2.getReg r := by intro r; rfl
  have m3 : ∀ a, s3.getMem a=s2.getMem a := by intro a; rfl
  let s4 := (s3.setReg .x30 (s3.getMem (workAddr eb 152))).setPC (pcAt 307)
  have e4 : GuardedRuns er s3 s4 1 1 := step_ld (regions:=er) (idx:=306) (rd:=.x30) (rs1:=.x8) (off:=32) (addr:=(workAddr eb 152)) (by decide) p3 rfl (by rw [show s3.getReg .x8=_ from ((f3 .x8) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans h8)]<;> decide) (by decide) (by decide)
  obtain ⟨p4,a4,f4,m4⟩ := reg_write_spec (s:=s3) (rd:=.x30) (v:=s3.getMem (workAddr eb 152)) (p:=pcAt 307) (by decide)
  have v4 : s4.getReg .x30=s.getMem (workAddr eb 152) := a4.trans ((m3 (workAddr eb 152)) |>.trans (m2 (workAddr eb 152)) |>.trans (m1 (workAddr eb 152)) |>.trans rfl)
  let s5 := s4.setPC (pcAt 311)
  have e5 : GuardedRuns er s4 s5 1 1 := step_bge_true (regions:=er) (idx:=307) (rs1:=.x30) (rs2:=.x17) (target:=pcAt 311) (by decide) p4 rfl (by rw [show s4.getReg .x30=_ from (v4),show s4.getReg .x17=_ from ((f4 .x17 (by decide)) |>.trans (f3 .x17) |>.trans (f2 .x17 (by decide)) |>.trans v1)]; exact c2) (by decide)
  have p5 : s5.pc=pcAt 311 := rfl
  have f5 : ∀ r, s5.getReg r=s4.getReg r := by intro r; rfl
  have m5 : ∀ a, s5.getMem a=s4.getMem a := by intro a; rfl
  let s6 := (s5.setReg .x6 (eb)).setPC (pcAt 312)
  have e6 : GuardedRuns er s5 s6 1 1 := step_mv (regions:=er) (idx:=311) (rd:=.x6) (rs1:=.x15) (by decide) p5 rfl ((f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb)
  obtain ⟨p6,v6,f6,m6⟩ := reg_write_spec (s:=s5) (rd:=.x6) (v:=eb) (p:=pcAt 312) (by decide)
  let s7 := (s6.setMem (workAddr eb 456) (s6.getReg .x17)).setPC (pcAt 313)
  have e7 : GuardedRuns er s6 s7 1 1 := step_sd (regions:=er) (idx:=312) (rs1:=.x15) (rs2:=.x17) (off:=456) (addr:=(workAddr eb 456)) (by decide) p6 rfl (by rw [show s6.getReg .x15=_ from ((f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb)] <;> decide) (by decide) (by decide)
  obtain ⟨p7,f7,a7,m7⟩ := mem_write_spec (s:=s6) (addr:=(workAddr eb 456)) (v:=s6.getReg .x17) (p:=pcAt 313)
  have v7 : s7.getMem (workAddr eb 456)=s.getMem (workAddr eb 32) := a7.trans ((f6 .x17 (by decide)) |>.trans (f5 .x17) |>.trans (f4 .x17 (by decide)) |>.trans (f3 .x17) |>.trans (f2 .x17 (by decide)) |>.trans v1)
  let s8 := (s7.setReg .x30 (s7.getMem (workAddr eb 0))).setPC (pcAt 314)
  have e8 : GuardedRuns er s7 s8 1 1 := step_ld (regions:=er) (idx:=313) (rd:=.x30) (rs1:=.x6) (off:=0) (addr:=(workAddr eb 0)) (by decide) p7 rfl (by rw [show s7.getReg .x6=_ from ((f7 .x6) |>.trans v6)]<;> decide) (by decide) (by decide)
  obtain ⟨p8,a8,f8,m8⟩ := reg_write_spec (s:=s7) (rd:=.x30) (v:=s7.getMem (workAddr eb 0)) (p:=pcAt 314) (by decide)
  have v8 : s8.getReg .x30=s.getMem (workAddr eb 0) := a8.trans ((m7 (workAddr eb 0) (by decide)) |>.trans (m6 (workAddr eb 0)) |>.trans (m5 (workAddr eb 0)) |>.trans (m4 (workAddr eb 0)) |>.trans (m3 (workAddr eb 0)) |>.trans (m2 (workAddr eb 0)) |>.trans (m1 (workAddr eb 0)) |>.trans rfl)
  let s9 := (s8.setMem (outputAddr 4 4 0) (s8.getReg .x30)).setPC (pcAt 315)
  have e9 : GuardedRuns er s8 s9 1 1 := step_sd (regions:=er) (idx:=314) (rs1:=.x11) (rs2:=.x30) (off:=0) (addr:=(outputAddr 4 4 0)) (by decide) p8 rfl (by rw [show s8.getReg .x11=_ from ((f8 .x11 (by decide)) |>.trans (f7 .x11) |>.trans (f6 .x11 (by decide)) |>.trans (f5 .x11) |>.trans (f4 .x11 (by decide)) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p9,f9,a9,m9⟩ := mem_write_spec (s:=s8) (addr:=(outputAddr 4 4 0)) (v:=s8.getReg .x30) (p:=pcAt 315)
  have v9 : s9.getMem (outputAddr 4 4 0)=s.getMem (workAddr eb 0) := a9.trans (v8)
  let s10 := (s9.setReg .x30 (s9.getMem (workAddr eb 8))).setPC (pcAt 316)
  have e10 : GuardedRuns er s9 s10 1 1 := step_ld (regions:=er) (idx:=315) (rd:=.x30) (rs1:=.x6) (off:=8) (addr:=(workAddr eb 8)) (by decide) p9 rfl (by rw [show s9.getReg .x6=_ from ((f9 .x6) |>.trans (f8 .x6 (by decide)) |>.trans (f7 .x6) |>.trans v6)]<;> decide) (by decide) (by decide)
  obtain ⟨p10,a10,f10,m10⟩ := reg_write_spec (s:=s9) (rd:=.x30) (v:=s9.getMem (workAddr eb 8)) (p:=pcAt 316) (by decide)
  have v10 : s10.getReg .x30=s.getMem (workAddr eb 8) := a10.trans ((m9 (workAddr eb 8) (by decide)) |>.trans (m8 (workAddr eb 8)) |>.trans (m7 (workAddr eb 8) (by decide)) |>.trans (m6 (workAddr eb 8)) |>.trans (m5 (workAddr eb 8)) |>.trans (m4 (workAddr eb 8)) |>.trans (m3 (workAddr eb 8)) |>.trans (m2 (workAddr eb 8)) |>.trans (m1 (workAddr eb 8)) |>.trans rfl)
  let s11 := (s10.setMem (outputAddr 4 4 1) (s10.getReg .x30)).setPC (pcAt 317)
  have e11 : GuardedRuns er s10 s11 1 1 := step_sd (regions:=er) (idx:=316) (rs1:=.x11) (rs2:=.x30) (off:=8) (addr:=(outputAddr 4 4 1)) (by decide) p10 rfl (by rw [show s10.getReg .x11=_ from ((f10 .x11 (by decide)) |>.trans (f9 .x11) |>.trans (f8 .x11 (by decide)) |>.trans (f7 .x11) |>.trans (f6 .x11 (by decide)) |>.trans (f5 .x11) |>.trans (f4 .x11 (by decide)) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p11,f11,a11,m11⟩ := mem_write_spec (s:=s10) (addr:=(outputAddr 4 4 1)) (v:=s10.getReg .x30) (p:=pcAt 317)
  have v11 : s11.getMem (outputAddr 4 4 1)=s.getMem (workAddr eb 8) := a11.trans (v10)
  let s12 := (s11.setReg .x30 (s11.getMem (workAddr eb 16))).setPC (pcAt 318)
  have e12 : GuardedRuns er s11 s12 1 1 := step_ld (regions:=er) (idx:=317) (rd:=.x30) (rs1:=.x6) (off:=16) (addr:=(workAddr eb 16)) (by decide) p11 rfl (by rw [show s11.getReg .x6=_ from ((f11 .x6) |>.trans (f10 .x6 (by decide)) |>.trans (f9 .x6) |>.trans (f8 .x6 (by decide)) |>.trans (f7 .x6) |>.trans v6)]<;> decide) (by decide) (by decide)
  obtain ⟨p12,a12,f12,m12⟩ := reg_write_spec (s:=s11) (rd:=.x30) (v:=s11.getMem (workAddr eb 16)) (p:=pcAt 318) (by decide)
  have v12 : s12.getReg .x30=s.getMem (workAddr eb 16) := a12.trans ((m11 (workAddr eb 16) (by decide)) |>.trans (m10 (workAddr eb 16)) |>.trans (m9 (workAddr eb 16) (by decide)) |>.trans (m8 (workAddr eb 16)) |>.trans (m7 (workAddr eb 16) (by decide)) |>.trans (m6 (workAddr eb 16)) |>.trans (m5 (workAddr eb 16)) |>.trans (m4 (workAddr eb 16)) |>.trans (m3 (workAddr eb 16)) |>.trans (m2 (workAddr eb 16)) |>.trans (m1 (workAddr eb 16)) |>.trans rfl)
  let s13 := (s12.setMem (outputAddr 4 4 2) (s12.getReg .x30)).setPC (pcAt 319)
  have e13 : GuardedRuns er s12 s13 1 1 := step_sd (regions:=er) (idx:=318) (rs1:=.x11) (rs2:=.x30) (off:=16) (addr:=(outputAddr 4 4 2)) (by decide) p12 rfl (by rw [show s12.getReg .x11=_ from ((f12 .x11 (by decide)) |>.trans (f11 .x11) |>.trans (f10 .x11 (by decide)) |>.trans (f9 .x11) |>.trans (f8 .x11 (by decide)) |>.trans (f7 .x11) |>.trans (f6 .x11 (by decide)) |>.trans (f5 .x11) |>.trans (f4 .x11 (by decide)) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p13,f13,a13,m13⟩ := mem_write_spec (s:=s12) (addr:=(outputAddr 4 4 2)) (v:=s12.getReg .x30) (p:=pcAt 319)
  have v13 : s13.getMem (outputAddr 4 4 2)=s.getMem (workAddr eb 16) := a13.trans (v12)
  let s14 := (s13.setReg .x30 (s13.getMem (workAddr eb 24))).setPC (pcAt 320)
  have e14 : GuardedRuns er s13 s14 1 1 := step_ld (regions:=er) (idx:=319) (rd:=.x30) (rs1:=.x6) (off:=24) (addr:=(workAddr eb 24)) (by decide) p13 rfl (by rw [show s13.getReg .x6=_ from ((f13 .x6) |>.trans (f12 .x6 (by decide)) |>.trans (f11 .x6) |>.trans (f10 .x6 (by decide)) |>.trans (f9 .x6) |>.trans (f8 .x6 (by decide)) |>.trans (f7 .x6) |>.trans v6)]<;> decide) (by decide) (by decide)
  obtain ⟨p14,a14,f14,m14⟩ := reg_write_spec (s:=s13) (rd:=.x30) (v:=s13.getMem (workAddr eb 24)) (p:=pcAt 320) (by decide)
  have v14 : s14.getReg .x30=s.getMem (workAddr eb 24) := a14.trans ((m13 (workAddr eb 24) (by decide)) |>.trans (m12 (workAddr eb 24)) |>.trans (m11 (workAddr eb 24) (by decide)) |>.trans (m10 (workAddr eb 24)) |>.trans (m9 (workAddr eb 24) (by decide)) |>.trans (m8 (workAddr eb 24)) |>.trans (m7 (workAddr eb 24) (by decide)) |>.trans (m6 (workAddr eb 24)) |>.trans (m5 (workAddr eb 24)) |>.trans (m4 (workAddr eb 24)) |>.trans (m3 (workAddr eb 24)) |>.trans (m2 (workAddr eb 24)) |>.trans (m1 (workAddr eb 24)) |>.trans rfl)
  let s15 := (s14.setMem (outputAddr 4 4 3) (s14.getReg .x30)).setPC (pcAt 321)
  have e15 : GuardedRuns er s14 s15 1 1 := step_sd (regions:=er) (idx:=320) (rs1:=.x11) (rs2:=.x30) (off:=24) (addr:=(outputAddr 4 4 3)) (by decide) p14 rfl (by rw [show s14.getReg .x11=_ from ((f14 .x11 (by decide)) |>.trans (f13 .x11) |>.trans (f12 .x11 (by decide)) |>.trans (f11 .x11) |>.trans (f10 .x11 (by decide)) |>.trans (f9 .x11) |>.trans (f8 .x11 (by decide)) |>.trans (f7 .x11) |>.trans (f6 .x11 (by decide)) |>.trans (f5 .x11) |>.trans (f4 .x11 (by decide)) |>.trans (f3 .x11) |>.trans (f2 .x11 (by decide)) |>.trans (f1 .x11 (by decide)) |>.trans ho)] <;> decide) (by decide) (by decide)
  obtain ⟨p15,f15,a15,m15⟩ := mem_write_spec (s:=s14) (addr:=(outputAddr 4 4 3)) (v:=s14.getReg .x30) (p:=pcAt 321)
  have v15 : s15.getMem (outputAddr 4 4 3)=s.getMem (workAddr eb 24) := a15.trans (v14)
  let s16 := (s15.setReg .x6 ((0#64)+signExtend12 (2:BitVec 12))).setPC (pcAt 322)
  have e16 : GuardedRuns er s15 s16 1 1 := step_addi (regions:=er) (idx:=321) (rd:=.x6) (rs1:=.x0) (imm:=2) (by decide) p15 rfl (getReg_x0_eq s15)
  obtain ⟨p16,v16,f16,m16⟩ := reg_write_spec (s:=s15) (rd:=.x6) (v:=(0#64)+signExtend12 (2:BitVec 12)) (p:=pcAt 322) (by decide)
  let s17 := (s16.setMem (workAddr eb 448) (s16.getReg .x6)).setPC (pcAt 323)
  have e17 : GuardedRuns er s16 s17 1 1 := step_sd (regions:=er) (idx:=322) (rs1:=.x15) (rs2:=.x6) (off:=448) (addr:=(workAddr eb 448)) (by decide) p16 rfl (by rw [show s16.getReg .x15=_ from ((f16 .x15 (by decide)) |>.trans (f15 .x15) |>.trans (f14 .x15 (by decide)) |>.trans (f13 .x15) |>.trans (f12 .x15 (by decide)) |>.trans (f11 .x15) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb)] <;> decide) (by decide) (by decide)
  obtain ⟨p17,f17,a17,m17⟩ := mem_write_spec (s:=s16) (addr:=(workAddr eb 448)) (v:=s16.getReg .x6) (p:=pcAt 323)
  have v17 : s17.getMem (workAddr eb 448)=(0#64)+signExtend12 (2:BitVec 12) := a17.trans (v16)
  refine ⟨s17,e1 |>.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo e6 |>.thenDo e7 |>.thenDo e8 |>.thenDo e9 |>.thenDo e10 |>.thenDo e11 |>.thenDo e12 |>.thenDo e13 |>.thenDo e14 |>.thenDo e15 |>.thenDo e16 |>.thenDo e17,p17,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((m17 (workAddr eb 456) (by decide)) |>.trans (m16 (workAddr eb 456)) |>.trans (m15 (workAddr eb 456) (by decide)) |>.trans (m14 (workAddr eb 456)) |>.trans (m13 (workAddr eb 456) (by decide)) |>.trans (m12 (workAddr eb 456)) |>.trans (m11 (workAddr eb 456) (by decide)) |>.trans (m10 (workAddr eb 456)) |>.trans (m9 (workAddr eb 456) (by decide)) |>.trans (m8 (workAddr eb 456)) |>.trans v7)
  · exact (v17)
  · exact ((m17 (outputAddr 4 4 0) (by decide)) |>.trans (m16 (outputAddr 4 4 0)) |>.trans (m15 (outputAddr 4 4 0) (by decide)) |>.trans (m14 (outputAddr 4 4 0)) |>.trans (m13 (outputAddr 4 4 0) (by decide)) |>.trans (m12 (outputAddr 4 4 0)) |>.trans (m11 (outputAddr 4 4 0) (by decide)) |>.trans (m10 (outputAddr 4 4 0)) |>.trans v9)
  · exact ((m17 (outputAddr 4 4 1) (by decide)) |>.trans (m16 (outputAddr 4 4 1)) |>.trans (m15 (outputAddr 4 4 1) (by decide)) |>.trans (m14 (outputAddr 4 4 1)) |>.trans (m13 (outputAddr 4 4 1) (by decide)) |>.trans (m12 (outputAddr 4 4 1)) |>.trans v11)
  · exact ((m17 (outputAddr 4 4 2) (by decide)) |>.trans (m16 (outputAddr 4 4 2)) |>.trans (m15 (outputAddr 4 4 2) (by decide)) |>.trans (m14 (outputAddr 4 4 2)) |>.trans v13)
  · exact ((m17 (outputAddr 4 4 3) (by decide)) |>.trans (m16 (outputAddr 4 4 3)) |>.trans v15)
  · intro r hr
    have h6 : r≠.x6 := fun h => hr (by rw [h]; decide)
    have h17 : r≠.x17 := fun h => hr (by rw [h]; decide)
    have h30 : r≠.x30 := fun h => hr (by rw [h]; decide)
    exact (f17 r) |>.trans (f16 r h6) |>.trans (f15 r) |>.trans (f14 r h30) |>.trans (f13 r) |>.trans (f12 r h30) |>.trans (f11 r) |>.trans (f10 r h30) |>.trans (f9 r) |>.trans (f8 r h30) |>.trans (f7 r) |>.trans (f6 r h6) |>.trans (f5 r) |>.trans (f4 r h30) |>.trans (f3 r) |>.trans (f2 r h6) |>.trans (f1 r h17)
  · intro a ha
    have ha0 : a≠(workAddr eb 456) := fun h => ha (by rw [h]; decide)
    have ha1 : a≠(outputAddr 4 4 0) := fun h => ha (by rw [h]; decide)
    have ha2 : a≠(outputAddr 4 4 1) := fun h => ha (by rw [h]; decide)
    have ha3 : a≠(outputAddr 4 4 2) := fun h => ha (by rw [h]; decide)
    have ha4 : a≠(outputAddr 4 4 3) := fun h => ha (by rw [h]; decide)
    have ha5 : a≠(workAddr eb 448) := fun h => ha (by rw [h]; decide)
    exact (m17 a ha5) |>.trans (m16 a) |>.trans (m15 a ha4) |>.trans (m14 a) |>.trans (m13 a ha3) |>.trans (m12 a) |>.trans (m11 a ha2) |>.trans (m10 a) |>.trans (m9 a ha1) |>.trans (m8 a) |>.trans (m7 a ha0) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)
end HermiteSVP.Rank4Research
