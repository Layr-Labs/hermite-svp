import Submission.Rank4Cvp3Entry
import Submission.Rank4Round64
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Register and memory frames for composing exact candidate blocks. -/
def RFrame (s t : State) (rs : List Reg) : Prop :=
  ∀ r : Reg, r ∉ rs → t.getReg r = s.getReg r

def MFrame (s t : State) (base : Word) (offs : List Nat) : Prop :=
  ∀ a : Word, (∀ o ∈ offs, a ≠ workAddr base o) → t.getMem a = s.getMem a

theorem RFrame.comp {s t u : State} {rs rt : List Reg} (h : RFrame s t rs)
    (h' : RFrame t u rt) : RFrame s u (rs++rt) := by
  intro r hr
  rw [List.mem_append,not_or] at hr
  rw [h' r hr.2,h r hr.1]

theorem MFrame.comp {s t u : State} {base : Word} {os ot : List Nat} (h : MFrame s t base os)
    (h' : MFrame t u base ot) : MFrame s u base (os++ot) := by
  intro a ha
  rw [h' a (fun o ho => ha o (List.mem_append_right _ ho)),h a (fun o ho => ha o (List.mem_append_left _ ho))]

theorem MFrame.read {s t : State} {base : Word} {os : List Nat} {off : Nat}
    (h : MFrame s t base os) (ho : off<464) (hmax : ∀ o ∈ os, o<464) (hne : off ∉ os) :
    workWord t base off = workWord s base off := by
  unfold workWord
  apply h
  intro o hm
  exact workAddr_distinct base ho (hmax o hm) (by intro eq; apply hne; rwa [eq])

theorem MFrame.empty {s t : State} {base : Word} (h : ∀ a, t.getMem a = s.getMem a) : MFrame s t base [] :=
  fun a _ => h a

theorem RFrame.weaken {s t : State} {xs ys : List Reg} (h : RFrame s t xs) (sub : ∀ r ∈ xs, r ∈ ys) : RFrame s t ys :=
  fun r hr => h r (fun h => hr (sub r h))

theorem MFrame.weaken {s t : State} {base : Word} {xs ys : List Nat} (h : MFrame s t base xs)
    (sub : ∀ o ∈ xs, o ∈ ys) : MFrame s t base ys :=
  fun a ha => h a (fun o ho => ha o (sub o ho))

-- Shifts and ADDI constants are expressed as word arithmetic in all contracts.

/-- Exact execution of instructions 542 through 545. -/
theorem window3_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 542) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 4 4 ∧ t.pc = pcAt 546 ∧
      t.getReg .x31 = (((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) + signExtend12 (3 : BitVec 12)) ∧
      workWord t base 320 = ((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) ∧
      workWord t base 328 = (((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) + signExtend12 (3 : BitVec 12)) ∧
      RFrame s t [.x31] ∧ MFrame s t base [320,328] := by
  let s1 := (s.setReg .x31 ((s.getReg .x31) + signExtend12 (-1 : BitVec 12))).setPC (pcAt 543)
  have run1 : GuardedRuns regions s s1 1 1 := step_addi (s := s) (idx := 542) (rd := .x31) (rs1 := .x31) (imm := (-1 : BitVec 12)) (by decide) hpc rfl rfl
  have ⟨p1,v1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x31) (v := ((s.getReg .x31) + signExtend12 (-1 : BitVec 12))) (p := pcAt 543) (by decide)
  let s2 := (s1.setMem (workAddr base 320) (s1.getReg .x31)).setPC (pcAt 544)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_sd (s := s1) (idx := 543) (off := 320) (rs := .x31) (by decide) p1 ((f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,f2,v2,m2⟩ := mem_write_spec (s := s1) (addr := workAddr base 320) (v := s1.getReg .x31) (p := pcAt 544)
  have stored2 : workWord s2 base 320 = ((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) := v2.trans (v1)
  let s3 := (s2.setReg .x31 (((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) + signExtend12 (3 : BitVec 12))).setPC (pcAt 545)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_addi (s := s2) (idx := 544) (rd := .x31) (rs1 := .x31) (imm := (3 : BitVec 12)) (by decide) p2 rfl ((f2 .x31) |>.trans v1)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x31) (v := (((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) + signExtend12 (3 : BitVec 12))) (p := pcAt 545) (by decide)
  let s4 := (s3.setMem (workAddr base 328) (s3.getReg .x31)).setPC (pcAt 546)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_sd (s := s3) (idx := 545) (off := 328) (rs := .x31) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,f4,v4,m4⟩ := mem_write_spec (s := s3) (addr := workAddr base 328) (v := s3.getReg .x31) (p := pcAt 546)
  have stored4 : workWord s4 base 328 = (((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) + signExtend12 (3 : BitVec 12)) := v4.trans (v3)
  refine ⟨s4,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4,p4,?_,?_,?_,?_,?_⟩
  · exact ((f4 .x31) |>.trans v3)
  · exact ((m4 (workAddr base 320) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m3 (workAddr base 320)) |>.trans stored2)
  · exact (stored4)
  · intro r hr
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f4 r) |>.trans (f3 r h31) |>.trans (f2 r) |>.trans (f1 r h31)
  · intro a ha
    exact (m4 a (ha 328 (by simp))) |>.trans (m3 a) |>.trans (m2 a (ha 320 (by simp))) |>.trans (m1 a)

/-- Exact execution of instructions 546 through 567. -/
theorem q3_adjust_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 546) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 22 26 ∧ t.pc = pcAt 568 ∧
      t.getReg .x14 = (workWord s base 320) ∧
      t.getReg .x18 = (workWord s base 160) ∧
      t.getReg .x19 = (workWord s base 184) ∧
      t.getReg .x21 = ((workWord s base 208) - ((workWord s base 320) * (workWord s base 192))) ∧
      t.getReg .x22 = ((workWord s base 216) - ((workWord s base 320) * (workWord s base 200))) ∧
      t.getReg .x24 = ((workWord s base 232) - ((((workWord s base 224) <<< 1) - ((workWord s base 320) * (workWord s base 176))) * (workWord s base 320))) ∧
      workWord t base 352 = ((workWord s base 208) - ((workWord s base 320) * (workWord s base 192))) ∧
      workWord t base 360 = ((workWord s base 216) - ((workWord s base 320) * (workWord s base 200))) ∧
      workWord t base 368 = ((workWord s base 232) - ((((workWord s base 224) <<< 1) - ((workWord s base 320) * (workWord s base 176))) * (workWord s base 320))) ∧
      RFrame s t [.x14,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x27] ∧ MFrame s t base [352,360,368] := by
  let s1 := (s.setReg .x14 (workWord s base 320)).setPC (pcAt 547)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 546) (off := 320) (rd := .x14) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x14) (v := workWord s base 320) (p := pcAt 547) (by decide)
  have v1 : s1.getReg .x14 = (workWord s base 320) := raw1.trans rfl
  let s2 := (s1.setReg .x18 (workWord s1 base 192)).setPC (pcAt 548)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_ld (s := s1) (idx := 547) (off := 192) (rd := .x18) (by decide) p1 ((f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x18) (v := workWord s1 base 192) (p := pcAt 548) (by decide)
  have v2 : s2.getReg .x18 = (workWord s base 192) := raw2.trans ((m1 (workAddr base 192)))
  let s3 := (s2.setReg .x19 (workWord s2 base 200)).setPC (pcAt 549)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_ld (s := s2) (idx := 548) (off := 200) (rd := .x19) (by decide) p2 ((f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x19) (v := workWord s2 base 200) (p := pcAt 549) (by decide)
  have v3 : s3.getReg .x19 = (workWord s base 200) := raw3.trans ((m2 (workAddr base 200)) |>.trans (m1 (workAddr base 200)))
  let s4 := (s3.setReg .x20 (workWord s3 base 176)).setPC (pcAt 550)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 549) (off := 176) (rd := .x20) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x20) (v := workWord s3 base 176) (p := pcAt 550) (by decide)
  have v4 : s4.getReg .x20 = (workWord s base 176) := raw4.trans ((m3 (workAddr base 176)) |>.trans (m2 (workAddr base 176)) |>.trans (m1 (workAddr base 176)))
  let s5 := (s4.setReg .x21 (workWord s4 base 208)).setPC (pcAt 551)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_work_ld (s := s4) (idx := 550) (off := 208) (rd := .x21) (by decide) p4 ((f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p5,raw5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x21) (v := workWord s4 base 208) (p := pcAt 551) (by decide)
  have v5 : s5.getReg .x21 = (workWord s base 208) := raw5.trans ((m4 (workAddr base 208)) |>.trans (m3 (workAddr base 208)) |>.trans (m2 (workAddr base 208)) |>.trans (m1 (workAddr base 208)))
  let s6 := (s5.setReg .x22 (workWord s5 base 216)).setPC (pcAt 552)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_work_ld (s := s5) (idx := 551) (off := 216) (rd := .x22) (by decide) p5 ((f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x22) (v := workWord s5 base 216) (p := pcAt 552) (by decide)
  have v6 : s6.getReg .x22 = (workWord s base 216) := raw6.trans ((m5 (workAddr base 216)) |>.trans (m4 (workAddr base 216)) |>.trans (m3 (workAddr base 216)) |>.trans (m2 (workAddr base 216)) |>.trans (m1 (workAddr base 216)))
  let s7 := (s6.setReg .x23 (workWord s6 base 224)).setPC (pcAt 553)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_work_ld (s := s6) (idx := 552) (off := 224) (rd := .x23) (by decide) p6 ((f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p7,raw7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x23) (v := workWord s6 base 224) (p := pcAt 553) (by decide)
  have v7 : s7.getReg .x23 = (workWord s base 224) := raw7.trans ((m6 (workAddr base 224)) |>.trans (m5 (workAddr base 224)) |>.trans (m4 (workAddr base 224)) |>.trans (m3 (workAddr base 224)) |>.trans (m2 (workAddr base 224)) |>.trans (m1 (workAddr base 224)))
  let s8 := (s7.setReg .x24 (workWord s7 base 232)).setPC (pcAt 554)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_work_ld (s := s7) (idx := 553) (off := 232) (rd := .x24) (by decide) p7 ((f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p8,raw8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x24) (v := workWord s7 base 232) (p := pcAt 554) (by decide)
  have v8 : s8.getReg .x24 = (workWord s base 232) := raw8.trans ((m7 (workAddr base 232)) |>.trans (m6 (workAddr base 232)) |>.trans (m5 (workAddr base 232)) |>.trans (m4 (workAddr base 232)) |>.trans (m3 (workAddr base 232)) |>.trans (m2 (workAddr base 232)) |>.trans (m1 (workAddr base 232)))
  let s9 := (s8.setReg .x27 ((workWord s base 320) * (workWord s base 192))).setPC (pcAt 555)
  have run9 : GuardedRuns regions s8 s9 1 2 := step_mul (s := s8) (idx := 554) (rd := .x27) (rs1 := .x14) (rs2 := .x18) (by decide) p8 rfl ((f8 .x14 (by decide)) |>.trans (f7 .x14 (by decide)) |>.trans (f6 .x14 (by decide)) |>.trans (f5 .x14 (by decide)) |>.trans (f4 .x14 (by decide)) |>.trans (f3 .x14 (by decide)) |>.trans (f2 .x14 (by decide)) |>.trans v1) ((f8 .x18 (by decide)) |>.trans (f7 .x18 (by decide)) |>.trans (f6 .x18 (by decide)) |>.trans (f5 .x18 (by decide)) |>.trans (f4 .x18 (by decide)) |>.trans (f3 .x18 (by decide)) |>.trans v2)
  have ⟨p9,v9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x27) (v := ((workWord s base 320) * (workWord s base 192))) (p := pcAt 555) (by decide)
  let s10 := (s9.setReg .x21 ((workWord s base 208) - ((workWord s base 320) * (workWord s base 192)))).setPC (pcAt 556)
  have run10 : GuardedRuns regions s9 s10 1 1 := step_sub (s := s9) (idx := 555) (rd := .x21) (rs1 := .x21) (rs2 := .x27) (by decide) p9 rfl ((f9 .x21 (by decide)) |>.trans (f8 .x21 (by decide)) |>.trans (f7 .x21 (by decide)) |>.trans (f6 .x21 (by decide)) |>.trans v5) v9
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x21) (v := ((workWord s base 208) - ((workWord s base 320) * (workWord s base 192)))) (p := pcAt 556) (by decide)
  let s11 := (s10.setMem (workAddr base 352) (s10.getReg .x21)).setPC (pcAt 557)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_work_sd (s := s10) (idx := 556) (off := 352) (rs := .x21) (by decide) p10 ((f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p11,f11,v11,m11⟩ := mem_write_spec (s := s10) (addr := workAddr base 352) (v := s10.getReg .x21) (p := pcAt 557)
  have stored11 : workWord s11 base 352 = ((workWord s base 208) - ((workWord s base 320) * (workWord s base 192))) := v11.trans (v10)
  let s12 := (s11.setReg .x27 ((workWord s base 320) * (workWord s base 200))).setPC (pcAt 558)
  have run12 : GuardedRuns regions s11 s12 1 2 := step_mul (s := s11) (idx := 557) (rd := .x27) (rs1 := .x14) (rs2 := .x19) (by decide) p11 rfl ((f11 .x14) |>.trans (f10 .x14 (by decide)) |>.trans (f9 .x14 (by decide)) |>.trans (f8 .x14 (by decide)) |>.trans (f7 .x14 (by decide)) |>.trans (f6 .x14 (by decide)) |>.trans (f5 .x14 (by decide)) |>.trans (f4 .x14 (by decide)) |>.trans (f3 .x14 (by decide)) |>.trans (f2 .x14 (by decide)) |>.trans v1) ((f11 .x19) |>.trans (f10 .x19 (by decide)) |>.trans (f9 .x19 (by decide)) |>.trans (f8 .x19 (by decide)) |>.trans (f7 .x19 (by decide)) |>.trans (f6 .x19 (by decide)) |>.trans (f5 .x19 (by decide)) |>.trans (f4 .x19 (by decide)) |>.trans v3)
  have ⟨p12,v12,f12,m12⟩ := reg_write_spec (s := s11) (rd := .x27) (v := ((workWord s base 320) * (workWord s base 200))) (p := pcAt 558) (by decide)
  let s13 := (s12.setReg .x22 ((workWord s base 216) - ((workWord s base 320) * (workWord s base 200)))).setPC (pcAt 559)
  have run13 : GuardedRuns regions s12 s13 1 1 := step_sub (s := s12) (idx := 558) (rd := .x22) (rs1 := .x22) (rs2 := .x27) (by decide) p12 rfl ((f12 .x22 (by decide)) |>.trans (f11 .x22) |>.trans (f10 .x22 (by decide)) |>.trans (f9 .x22 (by decide)) |>.trans (f8 .x22 (by decide)) |>.trans (f7 .x22 (by decide)) |>.trans v6) v12
  have ⟨p13,v13,f13,m13⟩ := reg_write_spec (s := s12) (rd := .x22) (v := ((workWord s base 216) - ((workWord s base 320) * (workWord s base 200)))) (p := pcAt 559) (by decide)
  let s14 := (s13.setMem (workAddr base 360) (s13.getReg .x22)).setPC (pcAt 560)
  have run14 : GuardedRuns regions s13 s14 1 1 := step_work_sd (s := s13) (idx := 559) (off := 360) (rs := .x22) (by decide) p13 ((f13 .x15 (by decide)) |>.trans (f12 .x15 (by decide)) |>.trans (f11 .x15) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p14,f14,v14,m14⟩ := mem_write_spec (s := s13) (addr := workAddr base 360) (v := s13.getReg .x22) (p := pcAt 560)
  have stored14 : workWord s14 base 360 = ((workWord s base 216) - ((workWord s base 320) * (workWord s base 200))) := v14.trans (v13)
  let s15 := (s14.setReg .x27 ((workWord s base 320) * (workWord s base 176))).setPC (pcAt 561)
  have run15 : GuardedRuns regions s14 s15 1 2 := step_mul (s := s14) (idx := 560) (rd := .x27) (rs1 := .x14) (rs2 := .x20) (by decide) p14 rfl ((f14 .x14) |>.trans (f13 .x14 (by decide)) |>.trans (f12 .x14 (by decide)) |>.trans (f11 .x14) |>.trans (f10 .x14 (by decide)) |>.trans (f9 .x14 (by decide)) |>.trans (f8 .x14 (by decide)) |>.trans (f7 .x14 (by decide)) |>.trans (f6 .x14 (by decide)) |>.trans (f5 .x14 (by decide)) |>.trans (f4 .x14 (by decide)) |>.trans (f3 .x14 (by decide)) |>.trans (f2 .x14 (by decide)) |>.trans v1) ((f14 .x20) |>.trans (f13 .x20 (by decide)) |>.trans (f12 .x20 (by decide)) |>.trans (f11 .x20) |>.trans (f10 .x20 (by decide)) |>.trans (f9 .x20 (by decide)) |>.trans (f8 .x20 (by decide)) |>.trans (f7 .x20 (by decide)) |>.trans (f6 .x20 (by decide)) |>.trans (f5 .x20 (by decide)) |>.trans v4)
  have ⟨p15,v15,f15,m15⟩ := reg_write_spec (s := s14) (rd := .x27) (v := ((workWord s base 320) * (workWord s base 176))) (p := pcAt 561) (by decide)
  let s16 := (s15.setReg .x23 ((workWord s base 224) <<< 1)).setPC (pcAt 562)
  have run16 : GuardedRuns regions s15 s16 1 1 := step_slli (s := s15) (idx := 561) (rd := .x23) (rs1 := .x23) (sh := 1) (by decide) p15 rfl ((f15 .x23 (by decide)) |>.trans (f14 .x23) |>.trans (f13 .x23 (by decide)) |>.trans (f12 .x23 (by decide)) |>.trans (f11 .x23) |>.trans (f10 .x23 (by decide)) |>.trans (f9 .x23 (by decide)) |>.trans (f8 .x23 (by decide)) |>.trans v7)
  have ⟨p16,v16,f16,m16⟩ := reg_write_spec (s := s15) (rd := .x23) (v := ((workWord s base 224) <<< 1)) (p := pcAt 562) (by decide)
  let s17 := (s16.setReg .x23 (((workWord s base 224) <<< 1) - ((workWord s base 320) * (workWord s base 176)))).setPC (pcAt 563)
  have run17 : GuardedRuns regions s16 s17 1 1 := step_sub (s := s16) (idx := 562) (rd := .x23) (rs1 := .x23) (rs2 := .x27) (by decide) p16 rfl v16 ((f16 .x27 (by decide)) |>.trans v15)
  have ⟨p17,v17,f17,m17⟩ := reg_write_spec (s := s16) (rd := .x23) (v := (((workWord s base 224) <<< 1) - ((workWord s base 320) * (workWord s base 176)))) (p := pcAt 563) (by decide)
  let s18 := (s17.setReg .x23 ((((workWord s base 224) <<< 1) - ((workWord s base 320) * (workWord s base 176))) * (workWord s base 320))).setPC (pcAt 564)
  have run18 : GuardedRuns regions s17 s18 1 2 := step_mul (s := s17) (idx := 563) (rd := .x23) (rs1 := .x23) (rs2 := .x14) (by decide) p17 rfl v17 ((f17 .x14 (by decide)) |>.trans (f16 .x14 (by decide)) |>.trans (f15 .x14 (by decide)) |>.trans (f14 .x14) |>.trans (f13 .x14 (by decide)) |>.trans (f12 .x14 (by decide)) |>.trans (f11 .x14) |>.trans (f10 .x14 (by decide)) |>.trans (f9 .x14 (by decide)) |>.trans (f8 .x14 (by decide)) |>.trans (f7 .x14 (by decide)) |>.trans (f6 .x14 (by decide)) |>.trans (f5 .x14 (by decide)) |>.trans (f4 .x14 (by decide)) |>.trans (f3 .x14 (by decide)) |>.trans (f2 .x14 (by decide)) |>.trans v1)
  have ⟨p18,v18,f18,m18⟩ := reg_write_spec (s := s17) (rd := .x23) (v := ((((workWord s base 224) <<< 1) - ((workWord s base 320) * (workWord s base 176))) * (workWord s base 320))) (p := pcAt 564) (by decide)
  let s19 := (s18.setReg .x24 ((workWord s base 232) - ((((workWord s base 224) <<< 1) - ((workWord s base 320) * (workWord s base 176))) * (workWord s base 320)))).setPC (pcAt 565)
  have run19 : GuardedRuns regions s18 s19 1 1 := step_sub (s := s18) (idx := 564) (rd := .x24) (rs1 := .x24) (rs2 := .x23) (by decide) p18 rfl ((f18 .x24 (by decide)) |>.trans (f17 .x24 (by decide)) |>.trans (f16 .x24 (by decide)) |>.trans (f15 .x24 (by decide)) |>.trans (f14 .x24) |>.trans (f13 .x24 (by decide)) |>.trans (f12 .x24 (by decide)) |>.trans (f11 .x24) |>.trans (f10 .x24 (by decide)) |>.trans (f9 .x24 (by decide)) |>.trans v8) v18
  have ⟨p19,v19,f19,m19⟩ := reg_write_spec (s := s18) (rd := .x24) (v := ((workWord s base 232) - ((((workWord s base 224) <<< 1) - ((workWord s base 320) * (workWord s base 176))) * (workWord s base 320)))) (p := pcAt 565) (by decide)
  let s20 := (s19.setMem (workAddr base 368) (s19.getReg .x24)).setPC (pcAt 566)
  have run20 : GuardedRuns regions s19 s20 1 1 := step_work_sd (s := s19) (idx := 565) (off := 368) (rs := .x24) (by decide) p19 ((f19 .x15 (by decide)) |>.trans (f18 .x15 (by decide)) |>.trans (f17 .x15 (by decide)) |>.trans (f16 .x15 (by decide)) |>.trans (f15 .x15 (by decide)) |>.trans (f14 .x15) |>.trans (f13 .x15 (by decide)) |>.trans (f12 .x15 (by decide)) |>.trans (f11 .x15) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p20,f20,v20,m20⟩ := mem_write_spec (s := s19) (addr := workAddr base 368) (v := s19.getReg .x24) (p := pcAt 566)
  have stored20 : workWord s20 base 368 = ((workWord s base 232) - ((((workWord s base 224) <<< 1) - ((workWord s base 320) * (workWord s base 176))) * (workWord s base 320))) := v20.trans (v19)
  let s21 := (s20.setReg .x18 (workWord s20 base 160)).setPC (pcAt 567)
  have run21 : GuardedRuns regions s20 s21 1 1 := step_work_ld (s := s20) (idx := 566) (off := 160) (rd := .x18) (by decide) p20 ((f20 .x15) |>.trans (f19 .x15 (by decide)) |>.trans (f18 .x15 (by decide)) |>.trans (f17 .x15 (by decide)) |>.trans (f16 .x15 (by decide)) |>.trans (f15 .x15 (by decide)) |>.trans (f14 .x15) |>.trans (f13 .x15 (by decide)) |>.trans (f12 .x15 (by decide)) |>.trans (f11 .x15) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p21,raw21,f21,m21⟩ := reg_write_spec (s := s20) (rd := .x18) (v := workWord s20 base 160) (p := pcAt 567) (by decide)
  have v21 : s21.getReg .x18 = (workWord s base 160) := raw21.trans ((m20 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m19 (workAddr base 160)) |>.trans (m18 (workAddr base 160)) |>.trans (m17 (workAddr base 160)) |>.trans (m16 (workAddr base 160)) |>.trans (m15 (workAddr base 160)) |>.trans (m14 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 160)) |>.trans (m12 (workAddr base 160)) |>.trans (m11 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m10 (workAddr base 160)) |>.trans (m9 (workAddr base 160)) |>.trans (m8 (workAddr base 160)) |>.trans (m7 (workAddr base 160)) |>.trans (m6 (workAddr base 160)) |>.trans (m5 (workAddr base 160)) |>.trans (m4 (workAddr base 160)) |>.trans (m3 (workAddr base 160)) |>.trans (m2 (workAddr base 160)) |>.trans (m1 (workAddr base 160)))
  let s22 := (s21.setReg .x19 (workWord s21 base 184)).setPC (pcAt 568)
  have run22 : GuardedRuns regions s21 s22 1 1 := step_work_ld (s := s21) (idx := 567) (off := 184) (rd := .x19) (by decide) p21 ((f21 .x15 (by decide)) |>.trans (f20 .x15) |>.trans (f19 .x15 (by decide)) |>.trans (f18 .x15 (by decide)) |>.trans (f17 .x15 (by decide)) |>.trans (f16 .x15 (by decide)) |>.trans (f15 .x15 (by decide)) |>.trans (f14 .x15) |>.trans (f13 .x15 (by decide)) |>.trans (f12 .x15 (by decide)) |>.trans (f11 .x15) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p22,raw22,f22,m22⟩ := reg_write_spec (s := s21) (rd := .x19) (v := workWord s21 base 184) (p := pcAt 568) (by decide)
  have v22 : s22.getReg .x19 = (workWord s base 184) := raw22.trans ((m21 (workAddr base 184)) |>.trans (m20 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m19 (workAddr base 184)) |>.trans (m18 (workAddr base 184)) |>.trans (m17 (workAddr base 184)) |>.trans (m16 (workAddr base 184)) |>.trans (m15 (workAddr base 184)) |>.trans (m14 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 184)) |>.trans (m12 (workAddr base 184)) |>.trans (m11 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m10 (workAddr base 184)) |>.trans (m9 (workAddr base 184)) |>.trans (m8 (workAddr base 184)) |>.trans (m7 (workAddr base 184)) |>.trans (m6 (workAddr base 184)) |>.trans (m5 (workAddr base 184)) |>.trans (m4 (workAddr base 184)) |>.trans (m3 (workAddr base 184)) |>.trans (m2 (workAddr base 184)) |>.trans (m1 (workAddr base 184)))
  refine ⟨s22,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15 |>.thenDo run16 |>.thenDo run17 |>.thenDo run18 |>.thenDo run19 |>.thenDo run20 |>.thenDo run21 |>.thenDo run22,p22,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((f22 .x14 (by decide)) |>.trans (f21 .x14 (by decide)) |>.trans (f20 .x14) |>.trans (f19 .x14 (by decide)) |>.trans (f18 .x14 (by decide)) |>.trans (f17 .x14 (by decide)) |>.trans (f16 .x14 (by decide)) |>.trans (f15 .x14 (by decide)) |>.trans (f14 .x14) |>.trans (f13 .x14 (by decide)) |>.trans (f12 .x14 (by decide)) |>.trans (f11 .x14) |>.trans (f10 .x14 (by decide)) |>.trans (f9 .x14 (by decide)) |>.trans (f8 .x14 (by decide)) |>.trans (f7 .x14 (by decide)) |>.trans (f6 .x14 (by decide)) |>.trans (f5 .x14 (by decide)) |>.trans (f4 .x14 (by decide)) |>.trans (f3 .x14 (by decide)) |>.trans (f2 .x14 (by decide)) |>.trans v1)
  · exact ((f22 .x18 (by decide)) |>.trans v21)
  · exact v22
  · exact ((f22 .x21 (by decide)) |>.trans (f21 .x21 (by decide)) |>.trans (f20 .x21) |>.trans (f19 .x21 (by decide)) |>.trans (f18 .x21 (by decide)) |>.trans (f17 .x21 (by decide)) |>.trans (f16 .x21 (by decide)) |>.trans (f15 .x21 (by decide)) |>.trans (f14 .x21) |>.trans (f13 .x21 (by decide)) |>.trans (f12 .x21 (by decide)) |>.trans (f11 .x21) |>.trans v10)
  · exact ((f22 .x22 (by decide)) |>.trans (f21 .x22 (by decide)) |>.trans (f20 .x22) |>.trans (f19 .x22 (by decide)) |>.trans (f18 .x22 (by decide)) |>.trans (f17 .x22 (by decide)) |>.trans (f16 .x22 (by decide)) |>.trans (f15 .x22 (by decide)) |>.trans (f14 .x22) |>.trans v13)
  · exact ((f22 .x24 (by decide)) |>.trans (f21 .x24 (by decide)) |>.trans (f20 .x24) |>.trans v19)
  · exact ((m22 (workAddr base 352)) |>.trans (m21 (workAddr base 352)) |>.trans (m20 (workAddr base 352) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m19 (workAddr base 352)) |>.trans (m18 (workAddr base 352)) |>.trans (m17 (workAddr base 352)) |>.trans (m16 (workAddr base 352)) |>.trans (m15 (workAddr base 352)) |>.trans (m14 (workAddr base 352) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 352)) |>.trans (m12 (workAddr base 352)) |>.trans stored11)
  · exact ((m22 (workAddr base 360)) |>.trans (m21 (workAddr base 360)) |>.trans (m20 (workAddr base 360) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m19 (workAddr base 360)) |>.trans (m18 (workAddr base 360)) |>.trans (m17 (workAddr base 360)) |>.trans (m16 (workAddr base 360)) |>.trans (m15 (workAddr base 360)) |>.trans stored14)
  · exact ((m22 (workAddr base 368)) |>.trans (m21 (workAddr base 368)) |>.trans stored20)
  · intro r hr
    have h14 : r ≠ .x14 := by intro h; apply hr; simp [h]
    have h18 : r ≠ .x18 := by intro h; apply hr; simp [h]
    have h19 : r ≠ .x19 := by intro h; apply hr; simp [h]
    have h20 : r ≠ .x20 := by intro h; apply hr; simp [h]
    have h21 : r ≠ .x21 := by intro h; apply hr; simp [h]
    have h22 : r ≠ .x22 := by intro h; apply hr; simp [h]
    have h23 : r ≠ .x23 := by intro h; apply hr; simp [h]
    have h24 : r ≠ .x24 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    exact (f22 r h19) |>.trans (f21 r h18) |>.trans (f20 r) |>.trans (f19 r h24) |>.trans (f18 r h23) |>.trans (f17 r h23) |>.trans (f16 r h23) |>.trans (f15 r h27) |>.trans (f14 r) |>.trans (f13 r h22) |>.trans (f12 r h27) |>.trans (f11 r) |>.trans (f10 r h21) |>.trans (f9 r h27) |>.trans (f8 r h24) |>.trans (f7 r h23) |>.trans (f6 r h22) |>.trans (f5 r h21) |>.trans (f4 r h20) |>.trans (f3 r h19) |>.trans (f2 r h18) |>.trans (f1 r h14)
  · intro a ha
    exact (m22 a) |>.trans (m21 a) |>.trans (m20 a (ha 368 (by simp))) |>.trans (m19 a) |>.trans (m18 a) |>.trans (m17 a) |>.trans (m16 a) |>.trans (m15 a) |>.trans (m14 a (ha 360 (by simp))) |>.trans (m13 a) |>.trans (m12 a) |>.trans (m11 a (ha 352 (by simp))) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 579 through 582. -/
theorem window2_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 579) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 4 4 ∧ t.pc = pcAt 583 ∧
      t.getReg .x31 = (((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) + signExtend12 (3 : BitVec 12)) ∧
      workWord t base 336 = ((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) ∧
      workWord t base 344 = (((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) + signExtend12 (3 : BitVec 12)) ∧
      RFrame s t [.x31] ∧ MFrame s t base [336,344] := by
  let s1 := (s.setReg .x31 ((s.getReg .x31) + signExtend12 (-1 : BitVec 12))).setPC (pcAt 580)
  have run1 : GuardedRuns regions s s1 1 1 := step_addi (s := s) (idx := 579) (rd := .x31) (rs1 := .x31) (imm := (-1 : BitVec 12)) (by decide) hpc rfl rfl
  have ⟨p1,v1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x31) (v := ((s.getReg .x31) + signExtend12 (-1 : BitVec 12))) (p := pcAt 580) (by decide)
  let s2 := (s1.setMem (workAddr base 336) (s1.getReg .x31)).setPC (pcAt 581)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_sd (s := s1) (idx := 580) (off := 336) (rs := .x31) (by decide) p1 ((f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,f2,v2,m2⟩ := mem_write_spec (s := s1) (addr := workAddr base 336) (v := s1.getReg .x31) (p := pcAt 581)
  have stored2 : workWord s2 base 336 = ((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) := v2.trans (v1)
  let s3 := (s2.setReg .x31 (((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) + signExtend12 (3 : BitVec 12))).setPC (pcAt 582)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_addi (s := s2) (idx := 581) (rd := .x31) (rs1 := .x31) (imm := (3 : BitVec 12)) (by decide) p2 rfl ((f2 .x31) |>.trans v1)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x31) (v := (((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) + signExtend12 (3 : BitVec 12))) (p := pcAt 582) (by decide)
  let s4 := (s3.setMem (workAddr base 344) (s3.getReg .x31)).setPC (pcAt 583)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_sd (s := s3) (idx := 582) (off := 344) (rs := .x31) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,f4,v4,m4⟩ := mem_write_spec (s := s3) (addr := workAddr base 344) (v := s3.getReg .x31) (p := pcAt 583)
  have stored4 : workWord s4 base 344 = (((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) + signExtend12 (3 : BitVec 12)) := v4.trans (v3)
  refine ⟨s4,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4,p4,?_,?_,?_,?_,?_⟩
  · exact ((f4 .x31) |>.trans v3)
  · exact ((m4 (workAddr base 336) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m3 (workAddr base 336)) |>.trans stored2)
  · exact (stored4)
  · intro r hr
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f4 r) |>.trans (f3 r h31) |>.trans (f2 r) |>.trans (f1 r h31)
  · intro a ha
    exact (m4 a (ha 344 (by simp))) |>.trans (m3 a) |>.trans (m2 a (ha 336 (by simp))) |>.trans (m1 a)

/-- Exact execution of instructions 583 through 592. -/
theorem leaf_inputs_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 583) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 10 11 ∧ t.pc = pcAt 593 ∧
      t.getReg .x16 = (workWord s base 336) ∧
      t.getReg .x18 = (workWord s base 160) ∧
      t.getReg .x19 = (workWord s base 168) ∧
      t.getReg .x20 = (workWord s base 184) ∧
      t.getReg .x21 = (workWord s base 352) ∧
      t.getReg .x22 = (workWord s base 360) ∧
      t.getReg .x23 = (workWord s base 368) ∧
      t.getReg .x27 = ((workWord s base 160) + signExtend12 (0 : BitVec 12)) ∧
      t.getReg .x28 = ((workWord s base 352) - ((workWord s base 336) * (workWord s base 184))) ∧
      RFrame s t [.x16,.x18,.x19,.x20,.x21,.x22,.x23,.x28,.x27] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x16 (workWord s base 336)).setPC (pcAt 584)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 583) (off := 336) (rd := .x16) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x16) (v := workWord s base 336) (p := pcAt 584) (by decide)
  have v1 : s1.getReg .x16 = (workWord s base 336) := raw1.trans rfl
  let s2 := (s1.setReg .x18 (workWord s1 base 160)).setPC (pcAt 585)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_ld (s := s1) (idx := 584) (off := 160) (rd := .x18) (by decide) p1 ((f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x18) (v := workWord s1 base 160) (p := pcAt 585) (by decide)
  have v2 : s2.getReg .x18 = (workWord s base 160) := raw2.trans ((m1 (workAddr base 160)))
  let s3 := (s2.setReg .x19 (workWord s2 base 168)).setPC (pcAt 586)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_ld (s := s2) (idx := 585) (off := 168) (rd := .x19) (by decide) p2 ((f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x19) (v := workWord s2 base 168) (p := pcAt 586) (by decide)
  have v3 : s3.getReg .x19 = (workWord s base 168) := raw3.trans ((m2 (workAddr base 168)) |>.trans (m1 (workAddr base 168)))
  let s4 := (s3.setReg .x20 (workWord s3 base 184)).setPC (pcAt 587)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 586) (off := 184) (rd := .x20) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x20) (v := workWord s3 base 184) (p := pcAt 587) (by decide)
  have v4 : s4.getReg .x20 = (workWord s base 184) := raw4.trans ((m3 (workAddr base 184)) |>.trans (m2 (workAddr base 184)) |>.trans (m1 (workAddr base 184)))
  let s5 := (s4.setReg .x21 (workWord s4 base 352)).setPC (pcAt 588)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_work_ld (s := s4) (idx := 587) (off := 352) (rd := .x21) (by decide) p4 ((f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p5,raw5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x21) (v := workWord s4 base 352) (p := pcAt 588) (by decide)
  have v5 : s5.getReg .x21 = (workWord s base 352) := raw5.trans ((m4 (workAddr base 352)) |>.trans (m3 (workAddr base 352)) |>.trans (m2 (workAddr base 352)) |>.trans (m1 (workAddr base 352)))
  let s6 := (s5.setReg .x22 (workWord s5 base 360)).setPC (pcAt 589)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_work_ld (s := s5) (idx := 588) (off := 360) (rd := .x22) (by decide) p5 ((f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x22) (v := workWord s5 base 360) (p := pcAt 589) (by decide)
  have v6 : s6.getReg .x22 = (workWord s base 360) := raw6.trans ((m5 (workAddr base 360)) |>.trans (m4 (workAddr base 360)) |>.trans (m3 (workAddr base 360)) |>.trans (m2 (workAddr base 360)) |>.trans (m1 (workAddr base 360)))
  let s7 := (s6.setReg .x23 (workWord s6 base 368)).setPC (pcAt 590)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_work_ld (s := s6) (idx := 589) (off := 368) (rd := .x23) (by decide) p6 ((f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p7,raw7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x23) (v := workWord s6 base 368) (p := pcAt 590) (by decide)
  have v7 : s7.getReg .x23 = (workWord s base 368) := raw7.trans ((m6 (workAddr base 368)) |>.trans (m5 (workAddr base 368)) |>.trans (m4 (workAddr base 368)) |>.trans (m3 (workAddr base 368)) |>.trans (m2 (workAddr base 368)) |>.trans (m1 (workAddr base 368)))
  let s8 := (s7.setReg .x28 ((workWord s base 336) * (workWord s base 184))).setPC (pcAt 591)
  have run8 : GuardedRuns regions s7 s8 1 2 := step_mul (s := s7) (idx := 590) (rd := .x28) (rs1 := .x16) (rs2 := .x20) (by decide) p7 rfl ((f7 .x16 (by decide)) |>.trans (f6 .x16 (by decide)) |>.trans (f5 .x16 (by decide)) |>.trans (f4 .x16 (by decide)) |>.trans (f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans v1) ((f7 .x20 (by decide)) |>.trans (f6 .x20 (by decide)) |>.trans (f5 .x20 (by decide)) |>.trans v4)
  have ⟨p8,v8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x28) (v := ((workWord s base 336) * (workWord s base 184))) (p := pcAt 591) (by decide)
  let s9 := (s8.setReg .x28 ((workWord s base 352) - ((workWord s base 336) * (workWord s base 184)))).setPC (pcAt 592)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_sub (s := s8) (idx := 591) (rd := .x28) (rs1 := .x21) (rs2 := .x28) (by decide) p8 rfl ((f8 .x21 (by decide)) |>.trans (f7 .x21 (by decide)) |>.trans (f6 .x21 (by decide)) |>.trans v5) v8
  have ⟨p9,v9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x28) (v := ((workWord s base 352) - ((workWord s base 336) * (workWord s base 184)))) (p := pcAt 592) (by decide)
  let s10 := (s9.setReg .x27 ((workWord s base 160) + signExtend12 (0 : BitVec 12))).setPC (pcAt 593)
  have run10 : GuardedRuns regions s9 s10 1 1 := step_addi (s := s9) (idx := 592) (rd := .x27) (rs1 := .x18) (imm := (0 : BitVec 12)) (by decide) p9 rfl ((f9 .x18 (by decide)) |>.trans (f8 .x18 (by decide)) |>.trans (f7 .x18 (by decide)) |>.trans (f6 .x18 (by decide)) |>.trans (f5 .x18 (by decide)) |>.trans (f4 .x18 (by decide)) |>.trans (f3 .x18 (by decide)) |>.trans v2)
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x27) (v := ((workWord s base 160) + signExtend12 (0 : BitVec 12))) (p := pcAt 593) (by decide)
  refine ⟨s10,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10,p10,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((f10 .x16 (by decide)) |>.trans (f9 .x16 (by decide)) |>.trans (f8 .x16 (by decide)) |>.trans (f7 .x16 (by decide)) |>.trans (f6 .x16 (by decide)) |>.trans (f5 .x16 (by decide)) |>.trans (f4 .x16 (by decide)) |>.trans (f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans v1)
  · exact ((f10 .x18 (by decide)) |>.trans (f9 .x18 (by decide)) |>.trans (f8 .x18 (by decide)) |>.trans (f7 .x18 (by decide)) |>.trans (f6 .x18 (by decide)) |>.trans (f5 .x18 (by decide)) |>.trans (f4 .x18 (by decide)) |>.trans (f3 .x18 (by decide)) |>.trans v2)
  · exact ((f10 .x19 (by decide)) |>.trans (f9 .x19 (by decide)) |>.trans (f8 .x19 (by decide)) |>.trans (f7 .x19 (by decide)) |>.trans (f6 .x19 (by decide)) |>.trans (f5 .x19 (by decide)) |>.trans (f4 .x19 (by decide)) |>.trans v3)
  · exact ((f10 .x20 (by decide)) |>.trans (f9 .x20 (by decide)) |>.trans (f8 .x20 (by decide)) |>.trans (f7 .x20 (by decide)) |>.trans (f6 .x20 (by decide)) |>.trans (f5 .x20 (by decide)) |>.trans v4)
  · exact ((f10 .x21 (by decide)) |>.trans (f9 .x21 (by decide)) |>.trans (f8 .x21 (by decide)) |>.trans (f7 .x21 (by decide)) |>.trans (f6 .x21 (by decide)) |>.trans v5)
  · exact ((f10 .x22 (by decide)) |>.trans (f9 .x22 (by decide)) |>.trans (f8 .x22 (by decide)) |>.trans (f7 .x22 (by decide)) |>.trans v6)
  · exact ((f10 .x23 (by decide)) |>.trans (f9 .x23 (by decide)) |>.trans (f8 .x23 (by decide)) |>.trans v7)
  · exact v10
  · exact ((f10 .x28 (by decide)) |>.trans v9)
  · intro r hr
    have h16 : r ≠ .x16 := by intro h; apply hr; simp [h]
    have h18 : r ≠ .x18 := by intro h; apply hr; simp [h]
    have h19 : r ≠ .x19 := by intro h; apply hr; simp [h]
    have h20 : r ≠ .x20 := by intro h; apply hr; simp [h]
    have h21 : r ≠ .x21 := by intro h; apply hr; simp [h]
    have h22 : r ≠ .x22 := by intro h; apply hr; simp [h]
    have h23 : r ≠ .x23 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    exact (f10 r h27) |>.trans (f9 r h28) |>.trans (f8 r h28) |>.trans (f7 r h23) |>.trans (f6 r h22) |>.trans (f5 r h21) |>.trans (f4 r h20) |>.trans (f3 r h19) |>.trans (f2 r h18) |>.trans (f1 r h16)
  · intro a ha
    exact (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 594 through 605. -/
theorem leaf_cost_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 594) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 12 16 ∧ t.pc = pcAt 606 ∧
      t.getReg .x14 = ((s.getReg .x31) + signExtend12 (0 : BitVec 12)) ∧
      t.getReg .x23 = ((s.getReg .x23) - (((((s.getReg .x22) <<< 1) - ((s.getReg .x16) * (s.getReg .x19))) * (s.getReg .x16)) + ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12))))) ∧
      t.getReg .x30 = (workWord s base 376) ∧
      RFrame s t [.x14,.x30,.x28,.x27,.x23] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x14 ((s.getReg .x31) + signExtend12 (0 : BitVec 12))).setPC (pcAt 595)
  have run1 : GuardedRuns regions s s1 1 1 := step_addi (s := s) (idx := 594) (rd := .x14) (rs1 := .x31) (imm := (0 : BitVec 12)) (by decide) hpc rfl rfl
  have ⟨p1,v1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x14) (v := ((s.getReg .x31) + signExtend12 (0 : BitVec 12))) (p := pcAt 595) (by decide)
  let s2 := (s1.setReg .x30 (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))).setPC (pcAt 596)
  have run2 : GuardedRuns regions s1 s2 1 2 := step_mul (s := s1) (idx := 595) (rd := .x30) (rs1 := .x14) (rs2 := .x18) (by decide) p1 rfl v1 ((f1 .x18 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x30) (v := (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) (p := pcAt 596) (by decide)
  let s3 := (s2.setReg .x28 ((s.getReg .x28) <<< 1)).setPC (pcAt 597)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_slli (s := s2) (idx := 596) (rd := .x28) (rs1 := .x28) (sh := 1) (by decide) p2 rfl ((f2 .x28 (by decide)) |>.trans (f1 .x28 (by decide)) |>.trans rfl)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x28) (v := ((s.getReg .x28) <<< 1)) (p := pcAt 597) (by decide)
  let s4 := (s3.setReg .x28 (((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18)))).setPC (pcAt 598)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_sub (s := s3) (idx := 597) (rd := .x28) (rs1 := .x28) (rs2 := .x30) (by decide) p3 rfl v3 ((f3 .x30 (by decide)) |>.trans v2)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x28) (v := (((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18)))) (p := pcAt 598) (by decide)
  let s5 := (s4.setReg .x28 ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12)))).setPC (pcAt 599)
  have run5 : GuardedRuns regions s4 s5 1 2 := step_mul (s := s4) (idx := 598) (rd := .x28) (rs1 := .x28) (rs2 := .x14) (by decide) p4 rfl v4 ((f4 .x14 (by decide)) |>.trans (f3 .x14 (by decide)) |>.trans (f2 .x14 (by decide)) |>.trans v1)
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x28) (v := ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12)))) (p := pcAt 599) (by decide)
  let s6 := (s5.setReg .x30 ((s.getReg .x16) * (s.getReg .x19))).setPC (pcAt 600)
  have run6 : GuardedRuns regions s5 s6 1 2 := step_mul (s := s5) (idx := 599) (rd := .x30) (rs1 := .x16) (rs2 := .x19) (by decide) p5 rfl ((f5 .x16 (by decide)) |>.trans (f4 .x16 (by decide)) |>.trans (f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans (f1 .x16 (by decide)) |>.trans rfl) ((f5 .x19 (by decide)) |>.trans (f4 .x19 (by decide)) |>.trans (f3 .x19 (by decide)) |>.trans (f2 .x19 (by decide)) |>.trans (f1 .x19 (by decide)) |>.trans rfl)
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x30) (v := ((s.getReg .x16) * (s.getReg .x19))) (p := pcAt 600) (by decide)
  let s7 := (s6.setReg .x27 ((s.getReg .x22) <<< 1)).setPC (pcAt 601)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_slli (s := s6) (idx := 600) (rd := .x27) (rs1 := .x22) (sh := 1) (by decide) p6 rfl ((f6 .x22 (by decide)) |>.trans (f5 .x22 (by decide)) |>.trans (f4 .x22 (by decide)) |>.trans (f3 .x22 (by decide)) |>.trans (f2 .x22 (by decide)) |>.trans (f1 .x22 (by decide)) |>.trans rfl)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x27) (v := ((s.getReg .x22) <<< 1)) (p := pcAt 601) (by decide)
  let s8 := (s7.setReg .x27 (((s.getReg .x22) <<< 1) - ((s.getReg .x16) * (s.getReg .x19)))).setPC (pcAt 602)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_sub (s := s7) (idx := 601) (rd := .x27) (rs1 := .x27) (rs2 := .x30) (by decide) p7 rfl v7 ((f7 .x30 (by decide)) |>.trans v6)
  have ⟨p8,v8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x27) (v := (((s.getReg .x22) <<< 1) - ((s.getReg .x16) * (s.getReg .x19)))) (p := pcAt 602) (by decide)
  let s9 := (s8.setReg .x27 ((((s.getReg .x22) <<< 1) - ((s.getReg .x16) * (s.getReg .x19))) * (s.getReg .x16))).setPC (pcAt 603)
  have run9 : GuardedRuns regions s8 s9 1 2 := step_mul (s := s8) (idx := 602) (rd := .x27) (rs1 := .x27) (rs2 := .x16) (by decide) p8 rfl v8 ((f8 .x16 (by decide)) |>.trans (f7 .x16 (by decide)) |>.trans (f6 .x16 (by decide)) |>.trans (f5 .x16 (by decide)) |>.trans (f4 .x16 (by decide)) |>.trans (f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans (f1 .x16 (by decide)) |>.trans rfl)
  have ⟨p9,v9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x27) (v := ((((s.getReg .x22) <<< 1) - ((s.getReg .x16) * (s.getReg .x19))) * (s.getReg .x16))) (p := pcAt 603) (by decide)
  let s10 := (s9.setReg .x27 (((((s.getReg .x22) <<< 1) - ((s.getReg .x16) * (s.getReg .x19))) * (s.getReg .x16)) + ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12))))).setPC (pcAt 604)
  have run10 : GuardedRuns regions s9 s10 1 1 := step_add (s := s9) (idx := 603) (rd := .x27) (rs1 := .x27) (rs2 := .x28) (by decide) p9 rfl v9 ((f9 .x28 (by decide)) |>.trans (f8 .x28 (by decide)) |>.trans (f7 .x28 (by decide)) |>.trans (f6 .x28 (by decide)) |>.trans v5)
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x27) (v := (((((s.getReg .x22) <<< 1) - ((s.getReg .x16) * (s.getReg .x19))) * (s.getReg .x16)) + ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12))))) (p := pcAt 604) (by decide)
  let s11 := (s10.setReg .x23 ((s.getReg .x23) - (((((s.getReg .x22) <<< 1) - ((s.getReg .x16) * (s.getReg .x19))) * (s.getReg .x16)) + ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12)))))).setPC (pcAt 605)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_sub (s := s10) (idx := 604) (rd := .x23) (rs1 := .x23) (rs2 := .x27) (by decide) p10 rfl ((f10 .x23 (by decide)) |>.trans (f9 .x23 (by decide)) |>.trans (f8 .x23 (by decide)) |>.trans (f7 .x23 (by decide)) |>.trans (f6 .x23 (by decide)) |>.trans (f5 .x23 (by decide)) |>.trans (f4 .x23 (by decide)) |>.trans (f3 .x23 (by decide)) |>.trans (f2 .x23 (by decide)) |>.trans (f1 .x23 (by decide)) |>.trans rfl) v10
  have ⟨p11,v11,f11,m11⟩ := reg_write_spec (s := s10) (rd := .x23) (v := ((s.getReg .x23) - (((((s.getReg .x22) <<< 1) - ((s.getReg .x16) * (s.getReg .x19))) * (s.getReg .x16)) + ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12)))))) (p := pcAt 605) (by decide)
  let s12 := (s11.setReg .x30 (workWord s11 base 376)).setPC (pcAt 606)
  have run12 : GuardedRuns regions s11 s12 1 1 := step_work_ld (s := s11) (idx := 605) (off := 376) (rd := .x30) (by decide) p11 ((f11 .x15 (by decide)) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p12,raw12,f12,m12⟩ := reg_write_spec (s := s11) (rd := .x30) (v := workWord s11 base 376) (p := pcAt 606) (by decide)
  have v12 : s12.getReg .x30 = (workWord s base 376) := raw12.trans ((m11 (workAddr base 376)) |>.trans (m10 (workAddr base 376)) |>.trans (m9 (workAddr base 376)) |>.trans (m8 (workAddr base 376)) |>.trans (m7 (workAddr base 376)) |>.trans (m6 (workAddr base 376)) |>.trans (m5 (workAddr base 376)) |>.trans (m4 (workAddr base 376)) |>.trans (m3 (workAddr base 376)) |>.trans (m2 (workAddr base 376)) |>.trans (m1 (workAddr base 376)))
  refine ⟨s12,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12,p12,?_,?_,?_,?_,?_⟩
  · exact ((f12 .x14 (by decide)) |>.trans (f11 .x14 (by decide)) |>.trans (f10 .x14 (by decide)) |>.trans (f9 .x14 (by decide)) |>.trans (f8 .x14 (by decide)) |>.trans (f7 .x14 (by decide)) |>.trans (f6 .x14 (by decide)) |>.trans (f5 .x14 (by decide)) |>.trans (f4 .x14 (by decide)) |>.trans (f3 .x14 (by decide)) |>.trans (f2 .x14 (by decide)) |>.trans v1)
  · exact ((f12 .x23 (by decide)) |>.trans v11)
  · exact v12
  · intro r hr
    have h14 : r ≠ .x14 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h23 : r ≠ .x23 := by intro h; apply hr; simp [h]
    exact (f12 r h30) |>.trans (f11 r h23) |>.trans (f10 r h27) |>.trans (f9 r h27) |>.trans (f8 r h27) |>.trans (f7 r h27) |>.trans (f6 r h30) |>.trans (f5 r h28) |>.trans (f4 r h28) |>.trans (f3 r h28) |>.trans (f2 r h30) |>.trans (f1 r h14)
  · intro a ha
    exact (m12 a) |>.trans (m11 a) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 607 through 611. -/
theorem leaf_record_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 607) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 5 5 ∧ t.pc = pcAt 612 ∧
      workWord t base 376 = (s.getReg .x23) ∧
      workWord t base 384 = (s.getReg .x14) ∧
      workWord t base 392 = (s.getReg .x16) ∧
      workWord t base 400 = (workWord s base 320) ∧
      RFrame s t [.x30] ∧ MFrame s t base [376,384,392,400] := by
  let s1 := (s.setMem (workAddr base 376) (s.getReg .x23)).setPC (pcAt 608)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_sd (s := s) (idx := 607) (off := 376) (rs := .x23) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,f1,v1,m1⟩ := mem_write_spec (s := s) (addr := workAddr base 376) (v := s.getReg .x23) (p := pcAt 608)
  have stored1 : workWord s1 base 376 = (s.getReg .x23) := v1.trans (rfl)
  let s2 := (s1.setMem (workAddr base 384) (s1.getReg .x14)).setPC (pcAt 609)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_sd (s := s1) (idx := 608) (off := 384) (rs := .x14) (by decide) p1 ((f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,f2,v2,m2⟩ := mem_write_spec (s := s1) (addr := workAddr base 384) (v := s1.getReg .x14) (p := pcAt 609)
  have stored2 : workWord s2 base 384 = (s.getReg .x14) := v2.trans (((f1 .x14) |>.trans rfl))
  let s3 := (s2.setMem (workAddr base 392) (s2.getReg .x16)).setPC (pcAt 610)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_sd (s := s2) (idx := 609) (off := 392) (rs := .x16) (by decide) p2 ((f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,f3,v3,m3⟩ := mem_write_spec (s := s2) (addr := workAddr base 392) (v := s2.getReg .x16) (p := pcAt 610)
  have stored3 : workWord s3 base 392 = (s.getReg .x16) := v3.trans (((f2 .x16) |>.trans (f1 .x16) |>.trans rfl))
  let s4 := (s3.setReg .x30 (workWord s3 base 320)).setPC (pcAt 611)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 610) (off := 320) (rd := .x30) (by decide) p3 ((f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 320) (p := pcAt 611) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 320) := raw4.trans ((m3 (workAddr base 320) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m2 (workAddr base 320) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m1 (workAddr base 320) (workAddr_distinct base (by decide) (by decide) (by decide))))
  let s5 := (s4.setMem (workAddr base 400) (s4.getReg .x30)).setPC (pcAt 612)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_work_sd (s := s4) (idx := 611) (off := 400) (rs := .x30) (by decide) p4 ((f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p5,f5,v5,m5⟩ := mem_write_spec (s := s4) (addr := workAddr base 400) (v := s4.getReg .x30) (p := pcAt 612)
  have stored5 : workWord s5 base 400 = (workWord s base 320) := v5.trans (v4)
  refine ⟨s5,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5,p5,?_,?_,?_,?_,?_,?_⟩
  · exact ((m5 (workAddr base 376) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m4 (workAddr base 376)) |>.trans (m3 (workAddr base 376) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m2 (workAddr base 376) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans stored1)
  · exact ((m5 (workAddr base 384) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m4 (workAddr base 384)) |>.trans (m3 (workAddr base 384) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans stored2)
  · exact ((m5 (workAddr base 392) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m4 (workAddr base 392)) |>.trans stored3)
  · exact (stored5)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    exact (f5 r) |>.trans (f4 r h30) |>.trans (f3 r) |>.trans (f2 r) |>.trans (f1 r)
  · intro a ha
    exact (m5 a (ha 400 (by simp))) |>.trans (m4 a) |>.trans (m3 a (ha 392 (by simp))) |>.trans (m2 a (ha 384 (by simp))) |>.trans (m1 a (ha 376 (by simp)))

/-- Exact execution of instructions 612 through 615. -/
theorem q2_inc_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 612) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 4 4 ∧ t.pc = pcAt 616 ∧
      t.getReg .x16 = ((workWord s base 336) + signExtend12 (1 : BitVec 12)) ∧
      t.getReg .x30 = (workWord s base 344) ∧
      workWord t base 336 = ((workWord s base 336) + signExtend12 (1 : BitVec 12)) ∧
      RFrame s t [.x16,.x30] ∧ MFrame s t base [336] := by
  let s1 := (s.setReg .x16 (workWord s base 336)).setPC (pcAt 613)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 612) (off := 336) (rd := .x16) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x16) (v := workWord s base 336) (p := pcAt 613) (by decide)
  have v1 : s1.getReg .x16 = (workWord s base 336) := raw1.trans rfl
  let s2 := (s1.setReg .x16 ((workWord s base 336) + signExtend12 (1 : BitVec 12))).setPC (pcAt 614)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_addi (s := s1) (idx := 613) (rd := .x16) (rs1 := .x16) (imm := (1 : BitVec 12)) (by decide) p1 rfl v1
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x16) (v := ((workWord s base 336) + signExtend12 (1 : BitVec 12))) (p := pcAt 614) (by decide)
  let s3 := (s2.setMem (workAddr base 336) (s2.getReg .x16)).setPC (pcAt 615)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_sd (s := s2) (idx := 614) (off := 336) (rs := .x16) (by decide) p2 ((f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,f3,v3,m3⟩ := mem_write_spec (s := s2) (addr := workAddr base 336) (v := s2.getReg .x16) (p := pcAt 615)
  have stored3 : workWord s3 base 336 = ((workWord s base 336) + signExtend12 (1 : BitVec 12)) := v3.trans (v2)
  let s4 := (s3.setReg .x30 (workWord s3 base 344)).setPC (pcAt 616)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 615) (off := 344) (rd := .x30) (by decide) p3 ((f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 344) (p := pcAt 616) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 344) := raw4.trans ((m3 (workAddr base 344) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m2 (workAddr base 344)) |>.trans (m1 (workAddr base 344)))
  refine ⟨s4,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4,p4,?_,?_,?_,?_,?_⟩
  · exact ((f4 .x16 (by decide)) |>.trans (f3 .x16) |>.trans v2)
  · exact v4
  · exact ((m4 (workAddr base 336)) |>.trans stored3)
  · intro r hr
    have h16 : r ≠ .x16 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    exact (f4 r h30) |>.trans (f3 r) |>.trans (f2 r h16) |>.trans (f1 r h16)
  · intro a ha
    exact (m4 a) |>.trans (m3 a (ha 336 (by simp))) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 617 through 620. -/
theorem q3_inc_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 617) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 4 4 ∧ t.pc = pcAt 621 ∧
      t.getReg .x16 = ((workWord s base 320) + signExtend12 (1 : BitVec 12)) ∧
      t.getReg .x30 = (workWord s base 328) ∧
      workWord t base 320 = ((workWord s base 320) + signExtend12 (1 : BitVec 12)) ∧
      RFrame s t [.x16,.x30] ∧ MFrame s t base [320] := by
  let s1 := (s.setReg .x16 (workWord s base 320)).setPC (pcAt 618)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 617) (off := 320) (rd := .x16) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x16) (v := workWord s base 320) (p := pcAt 618) (by decide)
  have v1 : s1.getReg .x16 = (workWord s base 320) := raw1.trans rfl
  let s2 := (s1.setReg .x16 ((workWord s base 320) + signExtend12 (1 : BitVec 12))).setPC (pcAt 619)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_addi (s := s1) (idx := 618) (rd := .x16) (rs1 := .x16) (imm := (1 : BitVec 12)) (by decide) p1 rfl v1
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x16) (v := ((workWord s base 320) + signExtend12 (1 : BitVec 12))) (p := pcAt 619) (by decide)
  let s3 := (s2.setMem (workAddr base 320) (s2.getReg .x16)).setPC (pcAt 620)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_sd (s := s2) (idx := 619) (off := 320) (rs := .x16) (by decide) p2 ((f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,f3,v3,m3⟩ := mem_write_spec (s := s2) (addr := workAddr base 320) (v := s2.getReg .x16) (p := pcAt 620)
  have stored3 : workWord s3 base 320 = ((workWord s base 320) + signExtend12 (1 : BitVec 12)) := v3.trans (v2)
  let s4 := (s3.setReg .x30 (workWord s3 base 328)).setPC (pcAt 621)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 620) (off := 328) (rd := .x30) (by decide) p3 ((f3 .x15) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 328) (p := pcAt 621) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 328) := raw4.trans ((m3 (workAddr base 328) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m2 (workAddr base 328)) |>.trans (m1 (workAddr base 328)))
  refine ⟨s4,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4,p4,?_,?_,?_,?_,?_⟩
  · exact ((f4 .x16 (by decide)) |>.trans (f3 .x16) |>.trans v2)
  · exact v4
  · exact ((m4 (workAddr base 320)) |>.trans stored3)
  · intro r hr
    have h16 : r ≠ .x16 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    exact (f4 r h30) |>.trans (f3 r) |>.trans (f2 r h16) |>.trans (f1 r h16)
  · intro a ha
    exact (m4 a) |>.trans (m3 a (ha 320 (by simp))) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 622 through 625. -/
theorem apply_load_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 622) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 4 4 ∧ t.pc = pcAt 626 ∧
      t.getReg .x14 = (workWord s base 384) ∧
      t.getReg .x16 = (workWord s base 392) ∧
      t.getReg .x17 = (workWord s base 400) ∧
      t.getReg .x30 = (workWord s base 376) ∧
      RFrame s t [.x14,.x16,.x17,.x30] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x14 (workWord s base 384)).setPC (pcAt 623)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 622) (off := 384) (rd := .x14) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x14) (v := workWord s base 384) (p := pcAt 623) (by decide)
  have v1 : s1.getReg .x14 = (workWord s base 384) := raw1.trans rfl
  let s2 := (s1.setReg .x16 (workWord s1 base 392)).setPC (pcAt 624)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_ld (s := s1) (idx := 623) (off := 392) (rd := .x16) (by decide) p1 ((f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x16) (v := workWord s1 base 392) (p := pcAt 624) (by decide)
  have v2 : s2.getReg .x16 = (workWord s base 392) := raw2.trans ((m1 (workAddr base 392)))
  let s3 := (s2.setReg .x17 (workWord s2 base 400)).setPC (pcAt 625)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_ld (s := s2) (idx := 624) (off := 400) (rd := .x17) (by decide) p2 ((f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x17) (v := workWord s2 base 400) (p := pcAt 625) (by decide)
  have v3 : s3.getReg .x17 = (workWord s base 400) := raw3.trans ((m2 (workAddr base 400)) |>.trans (m1 (workAddr base 400)))
  let s4 := (s3.setReg .x30 (workWord s3 base 376)).setPC (pcAt 626)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 625) (off := 376) (rd := .x30) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 376) (p := pcAt 626) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 376) := raw4.trans ((m3 (workAddr base 376)) |>.trans (m2 (workAddr base 376)) |>.trans (m1 (workAddr base 376)))
  refine ⟨s4,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4,p4,?_,?_,?_,?_,?_,?_⟩
  · exact ((f4 .x14 (by decide)) |>.trans (f3 .x14 (by decide)) |>.trans (f2 .x14 (by decide)) |>.trans v1)
  · exact ((f4 .x16 (by decide)) |>.trans (f3 .x16 (by decide)) |>.trans v2)
  · exact ((f4 .x17 (by decide)) |>.trans v3)
  · exact v4
  · intro r hr
    have h14 : r ≠ .x14 := by intro h; apply hr; simp [h]
    have h16 : r ≠ .x16 := by intro h; apply hr; simp [h]
    have h17 : r ≠ .x17 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    exact (f4 r h30) |>.trans (f3 r h17) |>.trans (f2 r h16) |>.trans (f1 r h14)
  · intro a ha
    exact (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 673 through 681. -/
theorem restore_gram_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 673) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 9 9 ∧ t.pc = pcAt 682 ∧
      t.getReg .x18 = (workWord s base 160) ∧
      t.getReg .x19 = (workWord s base 168) ∧
      t.getReg .x20 = (workWord s base 176) ∧
      t.getReg .x21 = ((workWord s base 184) <<< 1) ∧
      t.getReg .x22 = ((workWord s base 192) <<< 1) ∧
      t.getReg .x23 = ((workWord s base 200) <<< 1) ∧
      RFrame s t [.x18,.x19,.x20,.x21,.x22,.x23] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x18 (workWord s base 160)).setPC (pcAt 674)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 673) (off := 160) (rd := .x18) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x18) (v := workWord s base 160) (p := pcAt 674) (by decide)
  have v1 : s1.getReg .x18 = (workWord s base 160) := raw1.trans rfl
  let s2 := (s1.setReg .x19 (workWord s1 base 168)).setPC (pcAt 675)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_ld (s := s1) (idx := 674) (off := 168) (rd := .x19) (by decide) p1 ((f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x19) (v := workWord s1 base 168) (p := pcAt 675) (by decide)
  have v2 : s2.getReg .x19 = (workWord s base 168) := raw2.trans ((m1 (workAddr base 168)))
  let s3 := (s2.setReg .x20 (workWord s2 base 176)).setPC (pcAt 676)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_ld (s := s2) (idx := 675) (off := 176) (rd := .x20) (by decide) p2 ((f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x20) (v := workWord s2 base 176) (p := pcAt 676) (by decide)
  have v3 : s3.getReg .x20 = (workWord s base 176) := raw3.trans ((m2 (workAddr base 176)) |>.trans (m1 (workAddr base 176)))
  let s4 := (s3.setReg .x21 (workWord s3 base 184)).setPC (pcAt 677)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 676) (off := 184) (rd := .x21) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x21) (v := workWord s3 base 184) (p := pcAt 677) (by decide)
  have v4 : s4.getReg .x21 = (workWord s base 184) := raw4.trans ((m3 (workAddr base 184)) |>.trans (m2 (workAddr base 184)) |>.trans (m1 (workAddr base 184)))
  let s5 := (s4.setReg .x21 ((workWord s base 184) <<< 1)).setPC (pcAt 678)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_slli (s := s4) (idx := 677) (rd := .x21) (rs1 := .x21) (sh := 1) (by decide) p4 rfl v4
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x21) (v := ((workWord s base 184) <<< 1)) (p := pcAt 678) (by decide)
  let s6 := (s5.setReg .x22 (workWord s5 base 192)).setPC (pcAt 679)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_work_ld (s := s5) (idx := 678) (off := 192) (rd := .x22) (by decide) p5 ((f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x22) (v := workWord s5 base 192) (p := pcAt 679) (by decide)
  have v6 : s6.getReg .x22 = (workWord s base 192) := raw6.trans ((m5 (workAddr base 192)) |>.trans (m4 (workAddr base 192)) |>.trans (m3 (workAddr base 192)) |>.trans (m2 (workAddr base 192)) |>.trans (m1 (workAddr base 192)))
  let s7 := (s6.setReg .x22 ((workWord s base 192) <<< 1)).setPC (pcAt 680)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_slli (s := s6) (idx := 679) (rd := .x22) (rs1 := .x22) (sh := 1) (by decide) p6 rfl v6
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x22) (v := ((workWord s base 192) <<< 1)) (p := pcAt 680) (by decide)
  let s8 := (s7.setReg .x23 (workWord s7 base 200)).setPC (pcAt 681)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_work_ld (s := s7) (idx := 680) (off := 200) (rd := .x23) (by decide) p7 ((f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p8,raw8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x23) (v := workWord s7 base 200) (p := pcAt 681) (by decide)
  have v8 : s8.getReg .x23 = (workWord s base 200) := raw8.trans ((m7 (workAddr base 200)) |>.trans (m6 (workAddr base 200)) |>.trans (m5 (workAddr base 200)) |>.trans (m4 (workAddr base 200)) |>.trans (m3 (workAddr base 200)) |>.trans (m2 (workAddr base 200)) |>.trans (m1 (workAddr base 200)))
  let s9 := (s8.setReg .x23 ((workWord s base 200) <<< 1)).setPC (pcAt 682)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_slli (s := s8) (idx := 681) (rd := .x23) (rs1 := .x23) (sh := 1) (by decide) p8 rfl v8
  have ⟨p9,v9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x23) (v := ((workWord s base 200) <<< 1)) (p := pcAt 682) (by decide)
  refine ⟨s9,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9,p9,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((f9 .x18 (by decide)) |>.trans (f8 .x18 (by decide)) |>.trans (f7 .x18 (by decide)) |>.trans (f6 .x18 (by decide)) |>.trans (f5 .x18 (by decide)) |>.trans (f4 .x18 (by decide)) |>.trans (f3 .x18 (by decide)) |>.trans (f2 .x18 (by decide)) |>.trans v1)
  · exact ((f9 .x19 (by decide)) |>.trans (f8 .x19 (by decide)) |>.trans (f7 .x19 (by decide)) |>.trans (f6 .x19 (by decide)) |>.trans (f5 .x19 (by decide)) |>.trans (f4 .x19 (by decide)) |>.trans (f3 .x19 (by decide)) |>.trans v2)
  · exact ((f9 .x20 (by decide)) |>.trans (f8 .x20 (by decide)) |>.trans (f7 .x20 (by decide)) |>.trans (f6 .x20 (by decide)) |>.trans (f5 .x20 (by decide)) |>.trans (f4 .x20 (by decide)) |>.trans v3)
  · exact ((f9 .x21 (by decide)) |>.trans (f8 .x21 (by decide)) |>.trans (f7 .x21 (by decide)) |>.trans (f6 .x21 (by decide)) |>.trans v5)
  · exact ((f9 .x22 (by decide)) |>.trans (f8 .x22 (by decide)) |>.trans v7)
  · exact v9
  · intro r hr
    have h18 : r ≠ .x18 := by intro h; apply hr; simp [h]
    have h19 : r ≠ .x19 := by intro h; apply hr; simp [h]
    have h20 : r ≠ .x20 := by intro h; apply hr; simp [h]
    have h21 : r ≠ .x21 := by intro h; apply hr; simp [h]
    have h22 : r ≠ .x22 := by intro h; apply hr; simp [h]
    have h23 : r ≠ .x23 := by intro h; apply hr; simp [h]
    exact (f9 r h23) |>.trans (f8 r h23) |>.trans (f7 r h22) |>.trans (f6 r h22) |>.trans (f5 r h21) |>.trans (f4 r h21) |>.trans (f3 r h20) |>.trans (f2 r h19) |>.trans (f1 r h18)
  · intro a ha
    exact (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

end HermiteSVP.Rank4Research
