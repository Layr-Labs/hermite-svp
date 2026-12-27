import Submission.Rank4Cvp3FullEntry
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Verified exact instructions 682 through 696. -/
theorem tail_dot4_682 {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 682) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (tSafe : TargetSafe regions target) :
    ∃ t, GuardedRuns regions s t 15 19 ∧ t.pc = pcAt 697 ∧
      t.getReg .x24 = dotWord s base target 0 ∧
      (∀ r : Reg, r ∉ ([.x30,.x31,.x24] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  let s1 := (s.setReg .x30 (workWord s base 0)).setPC (pcAt 683)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 682) (off := 0) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 0) (p := pcAt 683) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 0) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 target 0)).setPC (pcAt 684)
  have ⟨ac2,pe2⟩ := target_permits tSafe (off := 0) (by decide) (by decide)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_ld (s := s1) (idx := 683) (rd := .x31) (rs1 := .x8) (off := 0) (addr := workAddr target 0) (by decide) p1 rfl (by unfold workAddr; rw [((f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe2 ac2
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 target 0) (p := pcAt 684) (by decide)
  have v2 : s2.getReg .x31 = (workWord s target 0) := raw2.trans ((m1 (workAddr target 0)))
  let s3 := (s2.setReg .x24 ((workWord s base 0) * (workWord s target 0))).setPC (pcAt 685)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 684) (rd := .x24) (rs1 := .x30) (rs2 := .x31) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) v2
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x24) (v := ((workWord s base 0) * (workWord s target 0))) (p := pcAt 685) (by decide)
  let s4 := (s3.setReg .x30 (workWord s3 base 8)).setPC (pcAt 686)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 685) (off := 8) (rd := .x30) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 8) (p := pcAt 686) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 8) := raw4.trans ((m3 (workAddr base 8)) |>.trans (m2 (workAddr base 8)) |>.trans (m1 (workAddr base 8)))
  let s5 := (s4.setReg .x31 (workWord s4 target 8)).setPC (pcAt 687)
  have ⟨ac5,pe5⟩ := target_permits tSafe (off := 8) (by decide) (by decide)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_ld (s := s4) (idx := 686) (rd := .x31) (rs1 := .x8) (off := 8) (addr := workAddr target 8) (by decide) p4 rfl (by unfold workAddr; rw [((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe5 ac5
  have ⟨p5,raw5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x31) (v := workWord s4 target 8) (p := pcAt 687) (by decide)
  have v5 : s5.getReg .x31 = (workWord s target 8) := raw5.trans ((m4 (workAddr target 8)) |>.trans (m3 (workAddr target 8)) |>.trans (m2 (workAddr target 8)) |>.trans (m1 (workAddr target 8)))
  let s6 := (s5.setReg .x30 ((workWord s base 8) * (workWord s target 8))).setPC (pcAt 688)
  have run6 : GuardedRuns regions s5 s6 1 2 := step_mul (s := s5) (idx := 687) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p5 rfl ((f5 .x30 (by decide)) |>.trans v4) v5
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x30) (v := ((workWord s base 8) * (workWord s target 8))) (p := pcAt 688) (by decide)
  let s7 := (s6.setReg .x24 (((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8)))).setPC (pcAt 689)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_add (s := s6) (idx := 688) (rd := .x24) (rs1 := .x24) (rs2 := .x30) (by decide) p6 rfl ((f6 .x24 (by decide)) |>.trans (f5 .x24 (by decide)) |>.trans (f4 .x24 (by decide)) |>.trans v3) v6
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x24) (v := (((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8)))) (p := pcAt 689) (by decide)
  let s8 := (s7.setReg .x30 (workWord s7 base 16)).setPC (pcAt 690)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_work_ld (s := s7) (idx := 689) (off := 16) (rd := .x30) (by decide) p7 ((f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p8,raw8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := workWord s7 base 16) (p := pcAt 690) (by decide)
  have v8 : s8.getReg .x30 = (workWord s base 16) := raw8.trans ((m7 (workAddr base 16)) |>.trans (m6 (workAddr base 16)) |>.trans (m5 (workAddr base 16)) |>.trans (m4 (workAddr base 16)) |>.trans (m3 (workAddr base 16)) |>.trans (m2 (workAddr base 16)) |>.trans (m1 (workAddr base 16)))
  let s9 := (s8.setReg .x31 (workWord s8 target 16)).setPC (pcAt 691)
  have ⟨ac9,pe9⟩ := target_permits tSafe (off := 16) (by decide) (by decide)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_ld (s := s8) (idx := 690) (rd := .x31) (rs1 := .x8) (off := 16) (addr := workAddr target 16) (by decide) p8 rfl (by unfold workAddr; rw [((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe9 ac9
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 target 16) (p := pcAt 691) (by decide)
  have v9 : s9.getReg .x31 = (workWord s target 16) := raw9.trans ((m8 (workAddr target 16)) |>.trans (m7 (workAddr target 16)) |>.trans (m6 (workAddr target 16)) |>.trans (m5 (workAddr target 16)) |>.trans (m4 (workAddr target 16)) |>.trans (m3 (workAddr target 16)) |>.trans (m2 (workAddr target 16)) |>.trans (m1 (workAddr target 16)))
  let s10 := (s9.setReg .x30 ((workWord s base 16) * (workWord s target 16))).setPC (pcAt 692)
  have run10 : GuardedRuns regions s9 s10 1 2 := step_mul (s := s9) (idx := 691) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p9 rfl ((f9 .x30 (by decide)) |>.trans v8) v9
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x30) (v := ((workWord s base 16) * (workWord s target 16))) (p := pcAt 692) (by decide)
  let s11 := (s10.setReg .x24 ((((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8))) + ((workWord s base 16) * (workWord s target 16)))).setPC (pcAt 693)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_add (s := s10) (idx := 692) (rd := .x24) (rs1 := .x24) (rs2 := .x30) (by decide) p10 rfl ((f10 .x24 (by decide)) |>.trans (f9 .x24 (by decide)) |>.trans (f8 .x24 (by decide)) |>.trans v7) v10
  have ⟨p11,v11,f11,m11⟩ := reg_write_spec (s := s10) (rd := .x24) (v := ((((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8))) + ((workWord s base 16) * (workWord s target 16)))) (p := pcAt 693) (by decide)
  let s12 := (s11.setReg .x30 (workWord s11 base 24)).setPC (pcAt 694)
  have run12 : GuardedRuns regions s11 s12 1 1 := step_work_ld (s := s11) (idx := 693) (off := 24) (rd := .x30) (by decide) p11 ((f11 .x15 (by decide)) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p12,raw12,f12,m12⟩ := reg_write_spec (s := s11) (rd := .x30) (v := workWord s11 base 24) (p := pcAt 694) (by decide)
  have v12 : s12.getReg .x30 = (workWord s base 24) := raw12.trans ((m11 (workAddr base 24)) |>.trans (m10 (workAddr base 24)) |>.trans (m9 (workAddr base 24)) |>.trans (m8 (workAddr base 24)) |>.trans (m7 (workAddr base 24)) |>.trans (m6 (workAddr base 24)) |>.trans (m5 (workAddr base 24)) |>.trans (m4 (workAddr base 24)) |>.trans (m3 (workAddr base 24)) |>.trans (m2 (workAddr base 24)) |>.trans (m1 (workAddr base 24)))
  let s13 := (s12.setReg .x31 (workWord s12 target 24)).setPC (pcAt 695)
  have ⟨ac13,pe13⟩ := target_permits tSafe (off := 24) (by decide) (by decide)
  have run13 : GuardedRuns regions s12 s13 1 1 := step_ld (s := s12) (idx := 694) (rd := .x31) (rs1 := .x8) (off := 24) (addr := workAddr target 24) (by decide) p12 rfl (by unfold workAddr; rw [((f12 .x8 (by decide)) |>.trans (f11 .x8 (by decide)) |>.trans (f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe13 ac13
  have ⟨p13,raw13,f13,m13⟩ := reg_write_spec (s := s12) (rd := .x31) (v := workWord s12 target 24) (p := pcAt 695) (by decide)
  have v13 : s13.getReg .x31 = (workWord s target 24) := raw13.trans ((m12 (workAddr target 24)) |>.trans (m11 (workAddr target 24)) |>.trans (m10 (workAddr target 24)) |>.trans (m9 (workAddr target 24)) |>.trans (m8 (workAddr target 24)) |>.trans (m7 (workAddr target 24)) |>.trans (m6 (workAddr target 24)) |>.trans (m5 (workAddr target 24)) |>.trans (m4 (workAddr target 24)) |>.trans (m3 (workAddr target 24)) |>.trans (m2 (workAddr target 24)) |>.trans (m1 (workAddr target 24)))
  let s14 := (s13.setReg .x30 ((workWord s base 24) * (workWord s target 24))).setPC (pcAt 696)
  have run14 : GuardedRuns regions s13 s14 1 2 := step_mul (s := s13) (idx := 695) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p13 rfl ((f13 .x30 (by decide)) |>.trans v12) v13
  have ⟨p14,v14,f14,m14⟩ := reg_write_spec (s := s13) (rd := .x30) (v := ((workWord s base 24) * (workWord s target 24))) (p := pcAt 696) (by decide)
  let s15 := (s14.setReg .x24 (((((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8))) + ((workWord s base 16) * (workWord s target 16))) + ((workWord s base 24) * (workWord s target 24)))).setPC (pcAt 697)
  have run15 : GuardedRuns regions s14 s15 1 1 := step_add (s := s14) (idx := 696) (rd := .x24) (rs1 := .x24) (rs2 := .x30) (by decide) p14 rfl ((f14 .x24 (by decide)) |>.trans (f13 .x24 (by decide)) |>.trans (f12 .x24 (by decide)) |>.trans v11) v14
  have ⟨p15,v15,f15,m15⟩ := reg_write_spec (s := s14) (rd := .x24) (v := (((((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8))) + ((workWord s base 16) * (workWord s target 16))) + ((workWord s base 24) * (workWord s target 24)))) (p := pcAt 697) (by decide)
  refine ⟨s15,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15,p15,?_,?_,?_⟩
  · exact v15
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    have h24 : r ≠ .x24 := by intro h; apply hr; simp [h]
    exact (f15 r h24) |>.trans (f14 r h30) |>.trans (f13 r h31) |>.trans (f12 r h30) |>.trans (f11 r h24) |>.trans (f10 r h30) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h24) |>.trans (f6 r h30) |>.trans (f5 r h31) |>.trans (f4 r h30) |>.trans (f3 r h24) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a
    exact (m15 a) |>.trans (m14 a) |>.trans (m13 a) |>.trans (m12 a) |>.trans (m11 a) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Verified exact instructions 697 through 711. -/
theorem tail_dot4_697 {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 697) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (tSafe : TargetSafe regions target) :
    ∃ t, GuardedRuns regions s t 15 19 ∧ t.pc = pcAt 712 ∧
      t.getReg .x25 = dotWord s base target 40 ∧
      (∀ r : Reg, r ∉ ([.x30,.x31,.x25] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  let s1 := (s.setReg .x30 (workWord s base 40)).setPC (pcAt 698)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 697) (off := 40) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 40) (p := pcAt 698) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 40) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 target 0)).setPC (pcAt 699)
  have ⟨ac2,pe2⟩ := target_permits tSafe (off := 0) (by decide) (by decide)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_ld (s := s1) (idx := 698) (rd := .x31) (rs1 := .x8) (off := 0) (addr := workAddr target 0) (by decide) p1 rfl (by unfold workAddr; rw [((f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe2 ac2
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 target 0) (p := pcAt 699) (by decide)
  have v2 : s2.getReg .x31 = (workWord s target 0) := raw2.trans ((m1 (workAddr target 0)))
  let s3 := (s2.setReg .x25 ((workWord s base 40) * (workWord s target 0))).setPC (pcAt 700)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 699) (rd := .x25) (rs1 := .x30) (rs2 := .x31) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) v2
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x25) (v := ((workWord s base 40) * (workWord s target 0))) (p := pcAt 700) (by decide)
  let s4 := (s3.setReg .x30 (workWord s3 base 48)).setPC (pcAt 701)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 700) (off := 48) (rd := .x30) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 48) (p := pcAt 701) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 48) := raw4.trans ((m3 (workAddr base 48)) |>.trans (m2 (workAddr base 48)) |>.trans (m1 (workAddr base 48)))
  let s5 := (s4.setReg .x31 (workWord s4 target 8)).setPC (pcAt 702)
  have ⟨ac5,pe5⟩ := target_permits tSafe (off := 8) (by decide) (by decide)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_ld (s := s4) (idx := 701) (rd := .x31) (rs1 := .x8) (off := 8) (addr := workAddr target 8) (by decide) p4 rfl (by unfold workAddr; rw [((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe5 ac5
  have ⟨p5,raw5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x31) (v := workWord s4 target 8) (p := pcAt 702) (by decide)
  have v5 : s5.getReg .x31 = (workWord s target 8) := raw5.trans ((m4 (workAddr target 8)) |>.trans (m3 (workAddr target 8)) |>.trans (m2 (workAddr target 8)) |>.trans (m1 (workAddr target 8)))
  let s6 := (s5.setReg .x30 ((workWord s base 48) * (workWord s target 8))).setPC (pcAt 703)
  have run6 : GuardedRuns regions s5 s6 1 2 := step_mul (s := s5) (idx := 702) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p5 rfl ((f5 .x30 (by decide)) |>.trans v4) v5
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x30) (v := ((workWord s base 48) * (workWord s target 8))) (p := pcAt 703) (by decide)
  let s7 := (s6.setReg .x25 (((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8)))).setPC (pcAt 704)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_add (s := s6) (idx := 703) (rd := .x25) (rs1 := .x25) (rs2 := .x30) (by decide) p6 rfl ((f6 .x25 (by decide)) |>.trans (f5 .x25 (by decide)) |>.trans (f4 .x25 (by decide)) |>.trans v3) v6
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x25) (v := (((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8)))) (p := pcAt 704) (by decide)
  let s8 := (s7.setReg .x30 (workWord s7 base 56)).setPC (pcAt 705)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_work_ld (s := s7) (idx := 704) (off := 56) (rd := .x30) (by decide) p7 ((f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p8,raw8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := workWord s7 base 56) (p := pcAt 705) (by decide)
  have v8 : s8.getReg .x30 = (workWord s base 56) := raw8.trans ((m7 (workAddr base 56)) |>.trans (m6 (workAddr base 56)) |>.trans (m5 (workAddr base 56)) |>.trans (m4 (workAddr base 56)) |>.trans (m3 (workAddr base 56)) |>.trans (m2 (workAddr base 56)) |>.trans (m1 (workAddr base 56)))
  let s9 := (s8.setReg .x31 (workWord s8 target 16)).setPC (pcAt 706)
  have ⟨ac9,pe9⟩ := target_permits tSafe (off := 16) (by decide) (by decide)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_ld (s := s8) (idx := 705) (rd := .x31) (rs1 := .x8) (off := 16) (addr := workAddr target 16) (by decide) p8 rfl (by unfold workAddr; rw [((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe9 ac9
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 target 16) (p := pcAt 706) (by decide)
  have v9 : s9.getReg .x31 = (workWord s target 16) := raw9.trans ((m8 (workAddr target 16)) |>.trans (m7 (workAddr target 16)) |>.trans (m6 (workAddr target 16)) |>.trans (m5 (workAddr target 16)) |>.trans (m4 (workAddr target 16)) |>.trans (m3 (workAddr target 16)) |>.trans (m2 (workAddr target 16)) |>.trans (m1 (workAddr target 16)))
  let s10 := (s9.setReg .x30 ((workWord s base 56) * (workWord s target 16))).setPC (pcAt 707)
  have run10 : GuardedRuns regions s9 s10 1 2 := step_mul (s := s9) (idx := 706) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p9 rfl ((f9 .x30 (by decide)) |>.trans v8) v9
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x30) (v := ((workWord s base 56) * (workWord s target 16))) (p := pcAt 707) (by decide)
  let s11 := (s10.setReg .x25 ((((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8))) + ((workWord s base 56) * (workWord s target 16)))).setPC (pcAt 708)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_add (s := s10) (idx := 707) (rd := .x25) (rs1 := .x25) (rs2 := .x30) (by decide) p10 rfl ((f10 .x25 (by decide)) |>.trans (f9 .x25 (by decide)) |>.trans (f8 .x25 (by decide)) |>.trans v7) v10
  have ⟨p11,v11,f11,m11⟩ := reg_write_spec (s := s10) (rd := .x25) (v := ((((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8))) + ((workWord s base 56) * (workWord s target 16)))) (p := pcAt 708) (by decide)
  let s12 := (s11.setReg .x30 (workWord s11 base 64)).setPC (pcAt 709)
  have run12 : GuardedRuns regions s11 s12 1 1 := step_work_ld (s := s11) (idx := 708) (off := 64) (rd := .x30) (by decide) p11 ((f11 .x15 (by decide)) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p12,raw12,f12,m12⟩ := reg_write_spec (s := s11) (rd := .x30) (v := workWord s11 base 64) (p := pcAt 709) (by decide)
  have v12 : s12.getReg .x30 = (workWord s base 64) := raw12.trans ((m11 (workAddr base 64)) |>.trans (m10 (workAddr base 64)) |>.trans (m9 (workAddr base 64)) |>.trans (m8 (workAddr base 64)) |>.trans (m7 (workAddr base 64)) |>.trans (m6 (workAddr base 64)) |>.trans (m5 (workAddr base 64)) |>.trans (m4 (workAddr base 64)) |>.trans (m3 (workAddr base 64)) |>.trans (m2 (workAddr base 64)) |>.trans (m1 (workAddr base 64)))
  let s13 := (s12.setReg .x31 (workWord s12 target 24)).setPC (pcAt 710)
  have ⟨ac13,pe13⟩ := target_permits tSafe (off := 24) (by decide) (by decide)
  have run13 : GuardedRuns regions s12 s13 1 1 := step_ld (s := s12) (idx := 709) (rd := .x31) (rs1 := .x8) (off := 24) (addr := workAddr target 24) (by decide) p12 rfl (by unfold workAddr; rw [((f12 .x8 (by decide)) |>.trans (f11 .x8 (by decide)) |>.trans (f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe13 ac13
  have ⟨p13,raw13,f13,m13⟩ := reg_write_spec (s := s12) (rd := .x31) (v := workWord s12 target 24) (p := pcAt 710) (by decide)
  have v13 : s13.getReg .x31 = (workWord s target 24) := raw13.trans ((m12 (workAddr target 24)) |>.trans (m11 (workAddr target 24)) |>.trans (m10 (workAddr target 24)) |>.trans (m9 (workAddr target 24)) |>.trans (m8 (workAddr target 24)) |>.trans (m7 (workAddr target 24)) |>.trans (m6 (workAddr target 24)) |>.trans (m5 (workAddr target 24)) |>.trans (m4 (workAddr target 24)) |>.trans (m3 (workAddr target 24)) |>.trans (m2 (workAddr target 24)) |>.trans (m1 (workAddr target 24)))
  let s14 := (s13.setReg .x30 ((workWord s base 64) * (workWord s target 24))).setPC (pcAt 711)
  have run14 : GuardedRuns regions s13 s14 1 2 := step_mul (s := s13) (idx := 710) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p13 rfl ((f13 .x30 (by decide)) |>.trans v12) v13
  have ⟨p14,v14,f14,m14⟩ := reg_write_spec (s := s13) (rd := .x30) (v := ((workWord s base 64) * (workWord s target 24))) (p := pcAt 711) (by decide)
  let s15 := (s14.setReg .x25 (((((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8))) + ((workWord s base 56) * (workWord s target 16))) + ((workWord s base 64) * (workWord s target 24)))).setPC (pcAt 712)
  have run15 : GuardedRuns regions s14 s15 1 1 := step_add (s := s14) (idx := 711) (rd := .x25) (rs1 := .x25) (rs2 := .x30) (by decide) p14 rfl ((f14 .x25 (by decide)) |>.trans (f13 .x25 (by decide)) |>.trans (f12 .x25 (by decide)) |>.trans v11) v14
  have ⟨p15,v15,f15,m15⟩ := reg_write_spec (s := s14) (rd := .x25) (v := (((((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8))) + ((workWord s base 56) * (workWord s target 16))) + ((workWord s base 64) * (workWord s target 24)))) (p := pcAt 712) (by decide)
  refine ⟨s15,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15,p15,?_,?_,?_⟩
  · exact v15
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    have h25 : r ≠ .x25 := by intro h; apply hr; simp [h]
    exact (f15 r h25) |>.trans (f14 r h30) |>.trans (f13 r h31) |>.trans (f12 r h30) |>.trans (f11 r h25) |>.trans (f10 r h30) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h25) |>.trans (f6 r h30) |>.trans (f5 r h31) |>.trans (f4 r h30) |>.trans (f3 r h25) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a
    exact (m15 a) |>.trans (m14 a) |>.trans (m13 a) |>.trans (m12 a) |>.trans (m11 a) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Verified exact instructions 712 through 726. -/
theorem tail_dot4_712 {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 712) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (tSafe : TargetSafe regions target) :
    ∃ t, GuardedRuns regions s t 15 19 ∧ t.pc = pcAt 727 ∧
      t.getReg .x26 = dotWord s base target 80 ∧
      (∀ r : Reg, r ∉ ([.x30,.x31,.x26] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  let s1 := (s.setReg .x30 (workWord s base 80)).setPC (pcAt 713)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 712) (off := 80) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 80) (p := pcAt 713) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 80) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 target 0)).setPC (pcAt 714)
  have ⟨ac2,pe2⟩ := target_permits tSafe (off := 0) (by decide) (by decide)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_ld (s := s1) (idx := 713) (rd := .x31) (rs1 := .x8) (off := 0) (addr := workAddr target 0) (by decide) p1 rfl (by unfold workAddr; rw [((f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe2 ac2
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 target 0) (p := pcAt 714) (by decide)
  have v2 : s2.getReg .x31 = (workWord s target 0) := raw2.trans ((m1 (workAddr target 0)))
  let s3 := (s2.setReg .x26 ((workWord s base 80) * (workWord s target 0))).setPC (pcAt 715)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 714) (rd := .x26) (rs1 := .x30) (rs2 := .x31) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) v2
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x26) (v := ((workWord s base 80) * (workWord s target 0))) (p := pcAt 715) (by decide)
  let s4 := (s3.setReg .x30 (workWord s3 base 88)).setPC (pcAt 716)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 715) (off := 88) (rd := .x30) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 88) (p := pcAt 716) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 88) := raw4.trans ((m3 (workAddr base 88)) |>.trans (m2 (workAddr base 88)) |>.trans (m1 (workAddr base 88)))
  let s5 := (s4.setReg .x31 (workWord s4 target 8)).setPC (pcAt 717)
  have ⟨ac5,pe5⟩ := target_permits tSafe (off := 8) (by decide) (by decide)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_ld (s := s4) (idx := 716) (rd := .x31) (rs1 := .x8) (off := 8) (addr := workAddr target 8) (by decide) p4 rfl (by unfold workAddr; rw [((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe5 ac5
  have ⟨p5,raw5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x31) (v := workWord s4 target 8) (p := pcAt 717) (by decide)
  have v5 : s5.getReg .x31 = (workWord s target 8) := raw5.trans ((m4 (workAddr target 8)) |>.trans (m3 (workAddr target 8)) |>.trans (m2 (workAddr target 8)) |>.trans (m1 (workAddr target 8)))
  let s6 := (s5.setReg .x30 ((workWord s base 88) * (workWord s target 8))).setPC (pcAt 718)
  have run6 : GuardedRuns regions s5 s6 1 2 := step_mul (s := s5) (idx := 717) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p5 rfl ((f5 .x30 (by decide)) |>.trans v4) v5
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x30) (v := ((workWord s base 88) * (workWord s target 8))) (p := pcAt 718) (by decide)
  let s7 := (s6.setReg .x26 (((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8)))).setPC (pcAt 719)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_add (s := s6) (idx := 718) (rd := .x26) (rs1 := .x26) (rs2 := .x30) (by decide) p6 rfl ((f6 .x26 (by decide)) |>.trans (f5 .x26 (by decide)) |>.trans (f4 .x26 (by decide)) |>.trans v3) v6
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x26) (v := (((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8)))) (p := pcAt 719) (by decide)
  let s8 := (s7.setReg .x30 (workWord s7 base 96)).setPC (pcAt 720)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_work_ld (s := s7) (idx := 719) (off := 96) (rd := .x30) (by decide) p7 ((f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p8,raw8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := workWord s7 base 96) (p := pcAt 720) (by decide)
  have v8 : s8.getReg .x30 = (workWord s base 96) := raw8.trans ((m7 (workAddr base 96)) |>.trans (m6 (workAddr base 96)) |>.trans (m5 (workAddr base 96)) |>.trans (m4 (workAddr base 96)) |>.trans (m3 (workAddr base 96)) |>.trans (m2 (workAddr base 96)) |>.trans (m1 (workAddr base 96)))
  let s9 := (s8.setReg .x31 (workWord s8 target 16)).setPC (pcAt 721)
  have ⟨ac9,pe9⟩ := target_permits tSafe (off := 16) (by decide) (by decide)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_ld (s := s8) (idx := 720) (rd := .x31) (rs1 := .x8) (off := 16) (addr := workAddr target 16) (by decide) p8 rfl (by unfold workAddr; rw [((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe9 ac9
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 target 16) (p := pcAt 721) (by decide)
  have v9 : s9.getReg .x31 = (workWord s target 16) := raw9.trans ((m8 (workAddr target 16)) |>.trans (m7 (workAddr target 16)) |>.trans (m6 (workAddr target 16)) |>.trans (m5 (workAddr target 16)) |>.trans (m4 (workAddr target 16)) |>.trans (m3 (workAddr target 16)) |>.trans (m2 (workAddr target 16)) |>.trans (m1 (workAddr target 16)))
  let s10 := (s9.setReg .x30 ((workWord s base 96) * (workWord s target 16))).setPC (pcAt 722)
  have run10 : GuardedRuns regions s9 s10 1 2 := step_mul (s := s9) (idx := 721) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p9 rfl ((f9 .x30 (by decide)) |>.trans v8) v9
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x30) (v := ((workWord s base 96) * (workWord s target 16))) (p := pcAt 722) (by decide)
  let s11 := (s10.setReg .x26 ((((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8))) + ((workWord s base 96) * (workWord s target 16)))).setPC (pcAt 723)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_add (s := s10) (idx := 722) (rd := .x26) (rs1 := .x26) (rs2 := .x30) (by decide) p10 rfl ((f10 .x26 (by decide)) |>.trans (f9 .x26 (by decide)) |>.trans (f8 .x26 (by decide)) |>.trans v7) v10
  have ⟨p11,v11,f11,m11⟩ := reg_write_spec (s := s10) (rd := .x26) (v := ((((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8))) + ((workWord s base 96) * (workWord s target 16)))) (p := pcAt 723) (by decide)
  let s12 := (s11.setReg .x30 (workWord s11 base 104)).setPC (pcAt 724)
  have run12 : GuardedRuns regions s11 s12 1 1 := step_work_ld (s := s11) (idx := 723) (off := 104) (rd := .x30) (by decide) p11 ((f11 .x15 (by decide)) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p12,raw12,f12,m12⟩ := reg_write_spec (s := s11) (rd := .x30) (v := workWord s11 base 104) (p := pcAt 724) (by decide)
  have v12 : s12.getReg .x30 = (workWord s base 104) := raw12.trans ((m11 (workAddr base 104)) |>.trans (m10 (workAddr base 104)) |>.trans (m9 (workAddr base 104)) |>.trans (m8 (workAddr base 104)) |>.trans (m7 (workAddr base 104)) |>.trans (m6 (workAddr base 104)) |>.trans (m5 (workAddr base 104)) |>.trans (m4 (workAddr base 104)) |>.trans (m3 (workAddr base 104)) |>.trans (m2 (workAddr base 104)) |>.trans (m1 (workAddr base 104)))
  let s13 := (s12.setReg .x31 (workWord s12 target 24)).setPC (pcAt 725)
  have ⟨ac13,pe13⟩ := target_permits tSafe (off := 24) (by decide) (by decide)
  have run13 : GuardedRuns regions s12 s13 1 1 := step_ld (s := s12) (idx := 724) (rd := .x31) (rs1 := .x8) (off := 24) (addr := workAddr target 24) (by decide) p12 rfl (by unfold workAddr; rw [((f12 .x8 (by decide)) |>.trans (f11 .x8 (by decide)) |>.trans (f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe13 ac13
  have ⟨p13,raw13,f13,m13⟩ := reg_write_spec (s := s12) (rd := .x31) (v := workWord s12 target 24) (p := pcAt 725) (by decide)
  have v13 : s13.getReg .x31 = (workWord s target 24) := raw13.trans ((m12 (workAddr target 24)) |>.trans (m11 (workAddr target 24)) |>.trans (m10 (workAddr target 24)) |>.trans (m9 (workAddr target 24)) |>.trans (m8 (workAddr target 24)) |>.trans (m7 (workAddr target 24)) |>.trans (m6 (workAddr target 24)) |>.trans (m5 (workAddr target 24)) |>.trans (m4 (workAddr target 24)) |>.trans (m3 (workAddr target 24)) |>.trans (m2 (workAddr target 24)) |>.trans (m1 (workAddr target 24)))
  let s14 := (s13.setReg .x30 ((workWord s base 104) * (workWord s target 24))).setPC (pcAt 726)
  have run14 : GuardedRuns regions s13 s14 1 2 := step_mul (s := s13) (idx := 725) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p13 rfl ((f13 .x30 (by decide)) |>.trans v12) v13
  have ⟨p14,v14,f14,m14⟩ := reg_write_spec (s := s13) (rd := .x30) (v := ((workWord s base 104) * (workWord s target 24))) (p := pcAt 726) (by decide)
  let s15 := (s14.setReg .x26 (((((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8))) + ((workWord s base 96) * (workWord s target 16))) + ((workWord s base 104) * (workWord s target 24)))).setPC (pcAt 727)
  have run15 : GuardedRuns regions s14 s15 1 1 := step_add (s := s14) (idx := 726) (rd := .x26) (rs1 := .x26) (rs2 := .x30) (by decide) p14 rfl ((f14 .x26 (by decide)) |>.trans (f13 .x26 (by decide)) |>.trans (f12 .x26 (by decide)) |>.trans v11) v14
  have ⟨p15,v15,f15,m15⟩ := reg_write_spec (s := s14) (rd := .x26) (v := (((((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8))) + ((workWord s base 96) * (workWord s target 16))) + ((workWord s base 104) * (workWord s target 24)))) (p := pcAt 727) (by decide)
  refine ⟨s15,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15,p15,?_,?_,?_⟩
  · exact v15
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    have h26 : r ≠ .x26 := by intro h; apply hr; simp [h]
    exact (f15 r h26) |>.trans (f14 r h30) |>.trans (f13 r h31) |>.trans (f12 r h30) |>.trans (f11 r h26) |>.trans (f10 r h30) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h26) |>.trans (f6 r h30) |>.trans (f5 r h31) |>.trans (f4 r h30) |>.trans (f3 r h26) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a
    exact (m15 a) |>.trans (m14 a) |>.trans (m13 a) |>.trans (m12 a) |>.trans (m11 a) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

end HermiteSVP.Rank4Research
