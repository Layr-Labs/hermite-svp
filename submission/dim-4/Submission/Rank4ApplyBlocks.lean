import Submission.Rank4CandidateMath
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def TargetOffset (o : Nat) : Prop := o=120 ∨ o=408

theorem target_offset_bounds {o : Nat} (h : TargetOffset o) : 120≤o ∧ o≤408 ∧ o%8=0 := by
  rcases h with rfl|rfl <;> decide

theorem step_target_ld {regions : MemoryRegions} {s : State} {base : Word} {idx o off : Nat} {rd : Reg}
    (hidx : idx<755) (hpc : s.pc = pcAt idx) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (rec : TargetOffset o) (hal : off%8=0) (hhi : off<40)
    (hexp : expectedInstr idx = some (.base (.LD rd .x8 (BitVec.ofNat 12 off)))) :
    GuardedRuns regions s ((s.setReg rd (workWord s base (o+off))).setPC (pcAt (idx+1))) 1 1 := by
  have ⟨_,ho,ha⟩ := target_offset_bounds rec
  have ⟨ac,pe,_⟩ := scratch_permits safe (off := o+off) (by omega) (by omega)
  exact step_ld hidx hpc hexp (addr := workAddr base (o+off)) (by rw [ht,← workAddr_shift base o off (by omega)]; rfl) pe ac

theorem step_target_sd {regions : MemoryRegions} {s : State} {base : Word} {idx o off : Nat} {rs : Reg}
    (hidx : idx<755) (hpc : s.pc = pcAt idx) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (rec : TargetOffset o) (hal : off%8=0) (hhi : off<40)
    (hexp : expectedInstr idx = some (.base (.SD .x8 rs (BitVec.ofNat 12 off)))) :
    GuardedRuns regions s ((s.setMem (workAddr base (o+off)) (s.getReg rs)).setPC (pcAt (idx+1))) 1 1 := by
  have ⟨_,ho,ha⟩ := target_offset_bounds rec
  have ⟨ac,_,pe⟩ := scratch_permits safe (off := o+off) (by omega) (by omega)
  exact step_sd hidx hpc hexp (addr := workAddr base (o+off)) (by rw [ht,← workAddr_shift base o off (by omega)]; rfl) pe ac

/-- Exact execution of instructions 626 through 626. -/
theorem apply_32_raw {regions : MemoryRegions} {s : State} {base : Word} {o : Nat}
    (hpc : s.pc = pcAt 626) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (rec : TargetOffset o) :
    ∃ t, GuardedRuns regions s t 1 1 ∧ t.pc = pcAt 627 ∧
      workWord t base (o+32) = (s.getReg .x30) ∧
      RFrame s t [] ∧ MFrame s t base [o+32] := by
  let s1 := (s.setMem (workAddr base (o+32)) (s.getReg .x30)).setPC (pcAt 627)
  have run1 : GuardedRuns regions s s1 1 1 := step_target_sd (s := s) (idx := 626) (off := 32) (rs := .x30) (by decide) hpc ht safe rec (by decide) (by decide) rfl
  have ⟨p1,f1,v1,m1⟩ := mem_write_spec (s := s) (addr := workAddr base (o+32)) (v := s.getReg .x30) (p := pcAt 627)
  have hstore : workWord s1 base (o+32) = (s.getReg .x30) := v1.trans (rfl)
  refine ⟨s1,run1,p1,hstore,?_,?_⟩
  · intro r hr
    exact (f1 r)
  · intro a ha
    exact (m1 a (ha (o+32) (by simp)))

/-- Exact execution of instructions 627 through 637. -/
theorem apply_0_raw {regions : MemoryRegions} {s : State} {base : Word} {o : Nat}
    (hpc : s.pc = pcAt 627) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (rec : TargetOffset o) :
    ∃ t, GuardedRuns regions s t 11 14 ∧ t.pc = pcAt 638 ∧
      workWord t base (o+0) = ((workWord s base (o+0)) - ((((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16))) + ((workWord s base 80) * (s.getReg .x17)))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [o+0] := by
  let s1 := (s.setReg .x30 (workWord s base 0)).setPC (pcAt 628)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 627) (off := 0) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 0) (p := pcAt 628) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 0) := raw1.trans rfl
  let s2 := (s1.setReg .x30 ((workWord s base 0) * (s.getReg .x14))).setPC (pcAt 629)
  have run2 : GuardedRuns regions s1 s2 1 2 := step_mul (s := s1) (idx := 628) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p1 rfl v1 ((f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x30) (v := ((workWord s base 0) * (s.getReg .x14))) (p := pcAt 629) (by decide)
  let s3 := (s2.setReg .x31 (workWord s2 base 40)).setPC (pcAt 630)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_ld (s := s2) (idx := 629) (off := 40) (rd := .x31) (by decide) p2 ((f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x31) (v := workWord s2 base 40) (p := pcAt 630) (by decide)
  have v3 : s3.getReg .x31 = (workWord s base 40) := raw3.trans ((m2 (workAddr base 40)) |>.trans (m1 (workAddr base 40)))
  let s4 := (s3.setReg .x31 ((workWord s base 40) * (s.getReg .x16))).setPC (pcAt 631)
  have run4 : GuardedRuns regions s3 s4 1 2 := step_mul (s := s3) (idx := 630) (rd := .x31) (rs1 := .x31) (rs2 := .x16) (by decide) p3 rfl v3 ((f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans (f1 .x16 (by decide)) |>.trans rfl)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 40) * (s.getReg .x16))) (p := pcAt 631) (by decide)
  let s5 := (s4.setReg .x30 (((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16)))).setPC (pcAt 632)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_add (s := s4) (idx := 631) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p4 rfl ((f4 .x30 (by decide)) |>.trans (f3 .x30 (by decide)) |>.trans v2) v4
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x30) (v := (((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16)))) (p := pcAt 632) (by decide)
  let s6 := (s5.setReg .x31 (workWord s5 base 80)).setPC (pcAt 633)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_work_ld (s := s5) (idx := 632) (off := 80) (rd := .x31) (by decide) p5 ((f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x31) (v := workWord s5 base 80) (p := pcAt 633) (by decide)
  have v6 : s6.getReg .x31 = (workWord s base 80) := raw6.trans ((m5 (workAddr base 80)) |>.trans (m4 (workAddr base 80)) |>.trans (m3 (workAddr base 80)) |>.trans (m2 (workAddr base 80)) |>.trans (m1 (workAddr base 80)))
  let s7 := (s6.setReg .x31 ((workWord s base 80) * (s.getReg .x17))).setPC (pcAt 634)
  have run7 : GuardedRuns regions s6 s7 1 2 := step_mul (s := s6) (idx := 633) (rd := .x31) (rs1 := .x31) (rs2 := .x17) (by decide) p6 rfl v6 ((f6 .x17 (by decide)) |>.trans (f5 .x17 (by decide)) |>.trans (f4 .x17 (by decide)) |>.trans (f3 .x17 (by decide)) |>.trans (f2 .x17 (by decide)) |>.trans (f1 .x17 (by decide)) |>.trans rfl)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x31) (v := ((workWord s base 80) * (s.getReg .x17))) (p := pcAt 634) (by decide)
  let s8 := (s7.setReg .x30 ((((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16))) + ((workWord s base 80) * (s.getReg .x17)))).setPC (pcAt 635)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_add (s := s7) (idx := 634) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p7 rfl ((f7 .x30 (by decide)) |>.trans (f6 .x30 (by decide)) |>.trans v5) v7
  have ⟨p8,v8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := ((((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16))) + ((workWord s base 80) * (s.getReg .x17)))) (p := pcAt 635) (by decide)
  let s9 := (s8.setReg .x31 (workWord s8 base (o+0))).setPC (pcAt 636)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_target_ld (s := s8) (idx := 635) (off := 0) (rd := .x31) (by decide) p8 ((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe rec (by decide) (by decide) rfl
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 base (o+0)) (p := pcAt 636) (by decide)
  have v9 : s9.getReg .x31 = (workWord s base (o+0)) := raw9.trans ((m8 (workAddr base (o+0))) |>.trans (m7 (workAddr base (o+0))) |>.trans (m6 (workAddr base (o+0))) |>.trans (m5 (workAddr base (o+0))) |>.trans (m4 (workAddr base (o+0))) |>.trans (m3 (workAddr base (o+0))) |>.trans (m2 (workAddr base (o+0))) |>.trans (m1 (workAddr base (o+0))))
  let s10 := (s9.setReg .x31 ((workWord s base (o+0)) - ((((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16))) + ((workWord s base 80) * (s.getReg .x17))))).setPC (pcAt 637)
  have run10 : GuardedRuns regions s9 s10 1 1 := step_sub (s := s9) (idx := 636) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p9 rfl v9 ((f9 .x30 (by decide)) |>.trans v8)
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x31) (v := ((workWord s base (o+0)) - ((((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16))) + ((workWord s base 80) * (s.getReg .x17))))) (p := pcAt 637) (by decide)
  let s11 := (s10.setMem (workAddr base (o+0)) (s10.getReg .x31)).setPC (pcAt 638)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_target_sd (s := s10) (idx := 637) (off := 0) (rs := .x31) (by decide) p10 ((f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe rec (by decide) (by decide) rfl
  have ⟨p11,f11,v11,m11⟩ := mem_write_spec (s := s10) (addr := workAddr base (o+0)) (v := s10.getReg .x31) (p := pcAt 638)
  have hstore : workWord s11 base (o+0) = ((workWord s base (o+0)) - ((((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16))) + ((workWord s base 80) * (s.getReg .x17)))) := v11.trans (v10)
  refine ⟨s11,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11,p11,hstore,?_,?_⟩
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f11 r) |>.trans (f10 r h31) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h31) |>.trans (f6 r h31) |>.trans (f5 r h30) |>.trans (f4 r h31) |>.trans (f3 r h31) |>.trans (f2 r h30) |>.trans (f1 r h30)
  · intro a ha
    exact (m11 a (ha (o+0) (by simp))) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 638 through 648. -/
theorem apply_8_raw {regions : MemoryRegions} {s : State} {base : Word} {o : Nat}
    (hpc : s.pc = pcAt 638) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (rec : TargetOffset o) :
    ∃ t, GuardedRuns regions s t 11 14 ∧ t.pc = pcAt 649 ∧
      workWord t base (o+8) = ((workWord s base (o+8)) - ((((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16))) + ((workWord s base 88) * (s.getReg .x17)))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [o+8] := by
  let s1 := (s.setReg .x30 (workWord s base 8)).setPC (pcAt 639)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 638) (off := 8) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 8) (p := pcAt 639) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 8) := raw1.trans rfl
  let s2 := (s1.setReg .x30 ((workWord s base 8) * (s.getReg .x14))).setPC (pcAt 640)
  have run2 : GuardedRuns regions s1 s2 1 2 := step_mul (s := s1) (idx := 639) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p1 rfl v1 ((f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x30) (v := ((workWord s base 8) * (s.getReg .x14))) (p := pcAt 640) (by decide)
  let s3 := (s2.setReg .x31 (workWord s2 base 48)).setPC (pcAt 641)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_ld (s := s2) (idx := 640) (off := 48) (rd := .x31) (by decide) p2 ((f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x31) (v := workWord s2 base 48) (p := pcAt 641) (by decide)
  have v3 : s3.getReg .x31 = (workWord s base 48) := raw3.trans ((m2 (workAddr base 48)) |>.trans (m1 (workAddr base 48)))
  let s4 := (s3.setReg .x31 ((workWord s base 48) * (s.getReg .x16))).setPC (pcAt 642)
  have run4 : GuardedRuns regions s3 s4 1 2 := step_mul (s := s3) (idx := 641) (rd := .x31) (rs1 := .x31) (rs2 := .x16) (by decide) p3 rfl v3 ((f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans (f1 .x16 (by decide)) |>.trans rfl)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 48) * (s.getReg .x16))) (p := pcAt 642) (by decide)
  let s5 := (s4.setReg .x30 (((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16)))).setPC (pcAt 643)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_add (s := s4) (idx := 642) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p4 rfl ((f4 .x30 (by decide)) |>.trans (f3 .x30 (by decide)) |>.trans v2) v4
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x30) (v := (((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16)))) (p := pcAt 643) (by decide)
  let s6 := (s5.setReg .x31 (workWord s5 base 88)).setPC (pcAt 644)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_work_ld (s := s5) (idx := 643) (off := 88) (rd := .x31) (by decide) p5 ((f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x31) (v := workWord s5 base 88) (p := pcAt 644) (by decide)
  have v6 : s6.getReg .x31 = (workWord s base 88) := raw6.trans ((m5 (workAddr base 88)) |>.trans (m4 (workAddr base 88)) |>.trans (m3 (workAddr base 88)) |>.trans (m2 (workAddr base 88)) |>.trans (m1 (workAddr base 88)))
  let s7 := (s6.setReg .x31 ((workWord s base 88) * (s.getReg .x17))).setPC (pcAt 645)
  have run7 : GuardedRuns regions s6 s7 1 2 := step_mul (s := s6) (idx := 644) (rd := .x31) (rs1 := .x31) (rs2 := .x17) (by decide) p6 rfl v6 ((f6 .x17 (by decide)) |>.trans (f5 .x17 (by decide)) |>.trans (f4 .x17 (by decide)) |>.trans (f3 .x17 (by decide)) |>.trans (f2 .x17 (by decide)) |>.trans (f1 .x17 (by decide)) |>.trans rfl)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x31) (v := ((workWord s base 88) * (s.getReg .x17))) (p := pcAt 645) (by decide)
  let s8 := (s7.setReg .x30 ((((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16))) + ((workWord s base 88) * (s.getReg .x17)))).setPC (pcAt 646)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_add (s := s7) (idx := 645) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p7 rfl ((f7 .x30 (by decide)) |>.trans (f6 .x30 (by decide)) |>.trans v5) v7
  have ⟨p8,v8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := ((((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16))) + ((workWord s base 88) * (s.getReg .x17)))) (p := pcAt 646) (by decide)
  let s9 := (s8.setReg .x31 (workWord s8 base (o+8))).setPC (pcAt 647)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_target_ld (s := s8) (idx := 646) (off := 8) (rd := .x31) (by decide) p8 ((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe rec (by decide) (by decide) rfl
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 base (o+8)) (p := pcAt 647) (by decide)
  have v9 : s9.getReg .x31 = (workWord s base (o+8)) := raw9.trans ((m8 (workAddr base (o+8))) |>.trans (m7 (workAddr base (o+8))) |>.trans (m6 (workAddr base (o+8))) |>.trans (m5 (workAddr base (o+8))) |>.trans (m4 (workAddr base (o+8))) |>.trans (m3 (workAddr base (o+8))) |>.trans (m2 (workAddr base (o+8))) |>.trans (m1 (workAddr base (o+8))))
  let s10 := (s9.setReg .x31 ((workWord s base (o+8)) - ((((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16))) + ((workWord s base 88) * (s.getReg .x17))))).setPC (pcAt 648)
  have run10 : GuardedRuns regions s9 s10 1 1 := step_sub (s := s9) (idx := 647) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p9 rfl v9 ((f9 .x30 (by decide)) |>.trans v8)
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x31) (v := ((workWord s base (o+8)) - ((((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16))) + ((workWord s base 88) * (s.getReg .x17))))) (p := pcAt 648) (by decide)
  let s11 := (s10.setMem (workAddr base (o+8)) (s10.getReg .x31)).setPC (pcAt 649)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_target_sd (s := s10) (idx := 648) (off := 8) (rs := .x31) (by decide) p10 ((f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe rec (by decide) (by decide) rfl
  have ⟨p11,f11,v11,m11⟩ := mem_write_spec (s := s10) (addr := workAddr base (o+8)) (v := s10.getReg .x31) (p := pcAt 649)
  have hstore : workWord s11 base (o+8) = ((workWord s base (o+8)) - ((((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16))) + ((workWord s base 88) * (s.getReg .x17)))) := v11.trans (v10)
  refine ⟨s11,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11,p11,hstore,?_,?_⟩
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f11 r) |>.trans (f10 r h31) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h31) |>.trans (f6 r h31) |>.trans (f5 r h30) |>.trans (f4 r h31) |>.trans (f3 r h31) |>.trans (f2 r h30) |>.trans (f1 r h30)
  · intro a ha
    exact (m11 a (ha (o+8) (by simp))) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 649 through 659. -/
theorem apply_16_raw {regions : MemoryRegions} {s : State} {base : Word} {o : Nat}
    (hpc : s.pc = pcAt 649) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (rec : TargetOffset o) :
    ∃ t, GuardedRuns regions s t 11 14 ∧ t.pc = pcAt 660 ∧
      workWord t base (o+16) = ((workWord s base (o+16)) - ((((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16))) + ((workWord s base 96) * (s.getReg .x17)))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [o+16] := by
  let s1 := (s.setReg .x30 (workWord s base 16)).setPC (pcAt 650)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 649) (off := 16) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 16) (p := pcAt 650) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 16) := raw1.trans rfl
  let s2 := (s1.setReg .x30 ((workWord s base 16) * (s.getReg .x14))).setPC (pcAt 651)
  have run2 : GuardedRuns regions s1 s2 1 2 := step_mul (s := s1) (idx := 650) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p1 rfl v1 ((f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x30) (v := ((workWord s base 16) * (s.getReg .x14))) (p := pcAt 651) (by decide)
  let s3 := (s2.setReg .x31 (workWord s2 base 56)).setPC (pcAt 652)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_ld (s := s2) (idx := 651) (off := 56) (rd := .x31) (by decide) p2 ((f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x31) (v := workWord s2 base 56) (p := pcAt 652) (by decide)
  have v3 : s3.getReg .x31 = (workWord s base 56) := raw3.trans ((m2 (workAddr base 56)) |>.trans (m1 (workAddr base 56)))
  let s4 := (s3.setReg .x31 ((workWord s base 56) * (s.getReg .x16))).setPC (pcAt 653)
  have run4 : GuardedRuns regions s3 s4 1 2 := step_mul (s := s3) (idx := 652) (rd := .x31) (rs1 := .x31) (rs2 := .x16) (by decide) p3 rfl v3 ((f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans (f1 .x16 (by decide)) |>.trans rfl)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 56) * (s.getReg .x16))) (p := pcAt 653) (by decide)
  let s5 := (s4.setReg .x30 (((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16)))).setPC (pcAt 654)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_add (s := s4) (idx := 653) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p4 rfl ((f4 .x30 (by decide)) |>.trans (f3 .x30 (by decide)) |>.trans v2) v4
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x30) (v := (((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16)))) (p := pcAt 654) (by decide)
  let s6 := (s5.setReg .x31 (workWord s5 base 96)).setPC (pcAt 655)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_work_ld (s := s5) (idx := 654) (off := 96) (rd := .x31) (by decide) p5 ((f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x31) (v := workWord s5 base 96) (p := pcAt 655) (by decide)
  have v6 : s6.getReg .x31 = (workWord s base 96) := raw6.trans ((m5 (workAddr base 96)) |>.trans (m4 (workAddr base 96)) |>.trans (m3 (workAddr base 96)) |>.trans (m2 (workAddr base 96)) |>.trans (m1 (workAddr base 96)))
  let s7 := (s6.setReg .x31 ((workWord s base 96) * (s.getReg .x17))).setPC (pcAt 656)
  have run7 : GuardedRuns regions s6 s7 1 2 := step_mul (s := s6) (idx := 655) (rd := .x31) (rs1 := .x31) (rs2 := .x17) (by decide) p6 rfl v6 ((f6 .x17 (by decide)) |>.trans (f5 .x17 (by decide)) |>.trans (f4 .x17 (by decide)) |>.trans (f3 .x17 (by decide)) |>.trans (f2 .x17 (by decide)) |>.trans (f1 .x17 (by decide)) |>.trans rfl)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x31) (v := ((workWord s base 96) * (s.getReg .x17))) (p := pcAt 656) (by decide)
  let s8 := (s7.setReg .x30 ((((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16))) + ((workWord s base 96) * (s.getReg .x17)))).setPC (pcAt 657)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_add (s := s7) (idx := 656) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p7 rfl ((f7 .x30 (by decide)) |>.trans (f6 .x30 (by decide)) |>.trans v5) v7
  have ⟨p8,v8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := ((((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16))) + ((workWord s base 96) * (s.getReg .x17)))) (p := pcAt 657) (by decide)
  let s9 := (s8.setReg .x31 (workWord s8 base (o+16))).setPC (pcAt 658)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_target_ld (s := s8) (idx := 657) (off := 16) (rd := .x31) (by decide) p8 ((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe rec (by decide) (by decide) rfl
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 base (o+16)) (p := pcAt 658) (by decide)
  have v9 : s9.getReg .x31 = (workWord s base (o+16)) := raw9.trans ((m8 (workAddr base (o+16))) |>.trans (m7 (workAddr base (o+16))) |>.trans (m6 (workAddr base (o+16))) |>.trans (m5 (workAddr base (o+16))) |>.trans (m4 (workAddr base (o+16))) |>.trans (m3 (workAddr base (o+16))) |>.trans (m2 (workAddr base (o+16))) |>.trans (m1 (workAddr base (o+16))))
  let s10 := (s9.setReg .x31 ((workWord s base (o+16)) - ((((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16))) + ((workWord s base 96) * (s.getReg .x17))))).setPC (pcAt 659)
  have run10 : GuardedRuns regions s9 s10 1 1 := step_sub (s := s9) (idx := 658) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p9 rfl v9 ((f9 .x30 (by decide)) |>.trans v8)
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x31) (v := ((workWord s base (o+16)) - ((((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16))) + ((workWord s base 96) * (s.getReg .x17))))) (p := pcAt 659) (by decide)
  let s11 := (s10.setMem (workAddr base (o+16)) (s10.getReg .x31)).setPC (pcAt 660)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_target_sd (s := s10) (idx := 659) (off := 16) (rs := .x31) (by decide) p10 ((f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe rec (by decide) (by decide) rfl
  have ⟨p11,f11,v11,m11⟩ := mem_write_spec (s := s10) (addr := workAddr base (o+16)) (v := s10.getReg .x31) (p := pcAt 660)
  have hstore : workWord s11 base (o+16) = ((workWord s base (o+16)) - ((((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16))) + ((workWord s base 96) * (s.getReg .x17)))) := v11.trans (v10)
  refine ⟨s11,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11,p11,hstore,?_,?_⟩
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f11 r) |>.trans (f10 r h31) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h31) |>.trans (f6 r h31) |>.trans (f5 r h30) |>.trans (f4 r h31) |>.trans (f3 r h31) |>.trans (f2 r h30) |>.trans (f1 r h30)
  · intro a ha
    exact (m11 a (ha (o+16) (by simp))) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 660 through 670. -/
theorem apply_24_raw {regions : MemoryRegions} {s : State} {base : Word} {o : Nat}
    (hpc : s.pc = pcAt 660) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (rec : TargetOffset o) :
    ∃ t, GuardedRuns regions s t 11 14 ∧ t.pc = pcAt 671 ∧
      workWord t base (o+24) = ((workWord s base (o+24)) - ((((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16))) + ((workWord s base 104) * (s.getReg .x17)))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [o+24] := by
  let s1 := (s.setReg .x30 (workWord s base 24)).setPC (pcAt 661)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 660) (off := 24) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 24) (p := pcAt 661) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 24) := raw1.trans rfl
  let s2 := (s1.setReg .x30 ((workWord s base 24) * (s.getReg .x14))).setPC (pcAt 662)
  have run2 : GuardedRuns regions s1 s2 1 2 := step_mul (s := s1) (idx := 661) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p1 rfl v1 ((f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x30) (v := ((workWord s base 24) * (s.getReg .x14))) (p := pcAt 662) (by decide)
  let s3 := (s2.setReg .x31 (workWord s2 base 64)).setPC (pcAt 663)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_ld (s := s2) (idx := 662) (off := 64) (rd := .x31) (by decide) p2 ((f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x31) (v := workWord s2 base 64) (p := pcAt 663) (by decide)
  have v3 : s3.getReg .x31 = (workWord s base 64) := raw3.trans ((m2 (workAddr base 64)) |>.trans (m1 (workAddr base 64)))
  let s4 := (s3.setReg .x31 ((workWord s base 64) * (s.getReg .x16))).setPC (pcAt 664)
  have run4 : GuardedRuns regions s3 s4 1 2 := step_mul (s := s3) (idx := 663) (rd := .x31) (rs1 := .x31) (rs2 := .x16) (by decide) p3 rfl v3 ((f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans (f1 .x16 (by decide)) |>.trans rfl)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 64) * (s.getReg .x16))) (p := pcAt 664) (by decide)
  let s5 := (s4.setReg .x30 (((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16)))).setPC (pcAt 665)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_add (s := s4) (idx := 664) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p4 rfl ((f4 .x30 (by decide)) |>.trans (f3 .x30 (by decide)) |>.trans v2) v4
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x30) (v := (((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16)))) (p := pcAt 665) (by decide)
  let s6 := (s5.setReg .x31 (workWord s5 base 104)).setPC (pcAt 666)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_work_ld (s := s5) (idx := 665) (off := 104) (rd := .x31) (by decide) p5 ((f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x31) (v := workWord s5 base 104) (p := pcAt 666) (by decide)
  have v6 : s6.getReg .x31 = (workWord s base 104) := raw6.trans ((m5 (workAddr base 104)) |>.trans (m4 (workAddr base 104)) |>.trans (m3 (workAddr base 104)) |>.trans (m2 (workAddr base 104)) |>.trans (m1 (workAddr base 104)))
  let s7 := (s6.setReg .x31 ((workWord s base 104) * (s.getReg .x17))).setPC (pcAt 667)
  have run7 : GuardedRuns regions s6 s7 1 2 := step_mul (s := s6) (idx := 666) (rd := .x31) (rs1 := .x31) (rs2 := .x17) (by decide) p6 rfl v6 ((f6 .x17 (by decide)) |>.trans (f5 .x17 (by decide)) |>.trans (f4 .x17 (by decide)) |>.trans (f3 .x17 (by decide)) |>.trans (f2 .x17 (by decide)) |>.trans (f1 .x17 (by decide)) |>.trans rfl)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x31) (v := ((workWord s base 104) * (s.getReg .x17))) (p := pcAt 667) (by decide)
  let s8 := (s7.setReg .x30 ((((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16))) + ((workWord s base 104) * (s.getReg .x17)))).setPC (pcAt 668)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_add (s := s7) (idx := 667) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p7 rfl ((f7 .x30 (by decide)) |>.trans (f6 .x30 (by decide)) |>.trans v5) v7
  have ⟨p8,v8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := ((((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16))) + ((workWord s base 104) * (s.getReg .x17)))) (p := pcAt 668) (by decide)
  let s9 := (s8.setReg .x31 (workWord s8 base (o+24))).setPC (pcAt 669)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_target_ld (s := s8) (idx := 668) (off := 24) (rd := .x31) (by decide) p8 ((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe rec (by decide) (by decide) rfl
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 base (o+24)) (p := pcAt 669) (by decide)
  have v9 : s9.getReg .x31 = (workWord s base (o+24)) := raw9.trans ((m8 (workAddr base (o+24))) |>.trans (m7 (workAddr base (o+24))) |>.trans (m6 (workAddr base (o+24))) |>.trans (m5 (workAddr base (o+24))) |>.trans (m4 (workAddr base (o+24))) |>.trans (m3 (workAddr base (o+24))) |>.trans (m2 (workAddr base (o+24))) |>.trans (m1 (workAddr base (o+24))))
  let s10 := (s9.setReg .x31 ((workWord s base (o+24)) - ((((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16))) + ((workWord s base 104) * (s.getReg .x17))))).setPC (pcAt 670)
  have run10 : GuardedRuns regions s9 s10 1 1 := step_sub (s := s9) (idx := 669) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p9 rfl v9 ((f9 .x30 (by decide)) |>.trans v8)
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x31) (v := ((workWord s base (o+24)) - ((((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16))) + ((workWord s base 104) * (s.getReg .x17))))) (p := pcAt 670) (by decide)
  let s11 := (s10.setMem (workAddr base (o+24)) (s10.getReg .x31)).setPC (pcAt 671)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_target_sd (s := s10) (idx := 670) (off := 24) (rs := .x31) (by decide) p10 ((f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe rec (by decide) (by decide) rfl
  have ⟨p11,f11,v11,m11⟩ := mem_write_spec (s := s10) (addr := workAddr base (o+24)) (v := s10.getReg .x31) (p := pcAt 671)
  have hstore : workWord s11 base (o+24) = ((workWord s base (o+24)) - ((((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16))) + ((workWord s base 104) * (s.getReg .x17)))) := v11.trans (v10)
  refine ⟨s11,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11,p11,hstore,?_,?_⟩
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f11 r) |>.trans (f10 r h31) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h31) |>.trans (f6 r h31) |>.trans (f5 r h30) |>.trans (f4 r h31) |>.trans (f3 r h31) |>.trans (f2 r h30) |>.trans (f1 r h30)
  · intro a ha
    exact (m11 a (ha (o+24) (by simp))) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

end HermiteSVP.Rank4Research
