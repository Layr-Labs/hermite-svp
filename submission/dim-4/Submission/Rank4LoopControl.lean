import Submission.Rank4Best
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- The actual increment and conditional back edge for q2. -/
theorem q2_advance {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 612) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 5 5 ∧
      t.pc = (if workWord s base 336+1#64 = workWord s base 344 then pcAt 617 else pcAt 583) ∧
      workWord t base 336 = workWord s base 336+1#64 ∧
      RFrame s t [.x16,.x30] ∧ MFrame s t base [336] := by
  obtain ⟨u,run,pc,r16,r30,inc,rf,mf⟩ := q2_inc_raw hpc hb safe
  have h16 : u.getReg .x16 = workWord s base 336+1#64 := r16
  have hInc : workWord u base 336 = workWord s base 336+1#64 := inc
  by_cases he : workWord s base 336+1#64 = workWord s base 344
  · have cmp : (u.getReg .x16 != u.getReg .x30) = false := by rw [h16,r30,he]; simp
    let t := u.setPC (pcAt 617)
    have r : GuardedRuns regions u t 1 1 := step_bne_false (idx := 616) (rs1 := .x16) (rs2 := .x30) (off := -132) (by decide) pc rfl cmp
    refine ⟨t,run.thenDo r,by simp [t,he],hInc,rf,mf⟩
  · have cmp : (u.getReg .x16 != u.getReg .x30) = true := by rw [h16,r30]; simp [he]
    let t := u.setPC (pcAt 583)
    have r : GuardedRuns regions u t 1 1 := step_bne_true (idx := 616) (rs1 := .x16) (rs2 := .x30) (off := -132)
      (target := pcAt 583) (by decide) pc rfl cmp (by decide)
    refine ⟨t,run.thenDo r,by simp [t,he],hInc,rf,mf⟩

/-- The actual increment and conditional back edge for q3. -/
theorem q3_advance {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 617) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 5 5 ∧
      t.pc = (if workWord s base 320+1#64 = workWord s base 328 then pcAt 622 else pcAt 546) ∧
      workWord t base 320 = workWord s base 320+1#64 ∧
      RFrame s t [.x16,.x30] ∧ MFrame s t base [320] := by
  obtain ⟨u,run,pc,r16,r30,inc,rf,mf⟩ := q3_inc_raw hpc hb safe
  have h16 : u.getReg .x16 = workWord s base 320+1#64 := r16
  have hInc : workWord u base 320 = workWord s base 320+1#64 := inc
  by_cases he : workWord s base 320+1#64 = workWord s base 328
  · have cmp : (u.getReg .x16 != u.getReg .x30) = false := by rw [h16,r30,he]; simp
    let t := u.setPC (pcAt 622)
    have r : GuardedRuns regions u t 1 1 := step_bne_false (idx := 621) (rs1 := .x16) (rs2 := .x30) (off := -300) (by decide) pc rfl cmp
    refine ⟨t,run.thenDo r,by simp [t,he],hInc,rf,mf⟩
  · have cmp : (u.getReg .x16 != u.getReg .x30) = true := by rw [h16,r30]; simp [he]
    let t := u.setPC (pcAt 546)
    have r : GuardedRuns regions u t 1 1 := step_bne_true (idx := 621) (rs1 := .x16) (rs2 := .x30) (off := -300)
      (target := pcAt 546) (by decide) pc rfl cmp (by decide)
    refine ⟨t,run.thenDo r,by simp [t,he],hInc,rf,mf⟩

/-- Window initialization uses a half-open interval of exactly three words. -/
theorem q3_window {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 542) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 4 4 ∧ t.pc = pcAt 546 ∧
      workWord t base 320 = s.getReg .x31-1#64 ∧
      workWord t base 328 = (s.getReg .x31-1#64)+3#64 ∧
      RFrame s t [.x31] ∧ MFrame s t base [320,328] := by
  obtain ⟨t,run,pc,_,lo,hi,rf,mf⟩ := window3_raw hpc hb safe
  refine ⟨t,run,pc,?_,?_,rf,mf⟩
  · rw [lo,BitVec.sub_eq_add_neg]; rfl
  · rw [hi,BitVec.sub_eq_add_neg]; rfl

/-- Window initialization uses a half-open interval of exactly three words. -/
theorem q2_window {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 579) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 4 4 ∧ t.pc = pcAt 583 ∧
      workWord t base 336 = s.getReg .x31-1#64 ∧
      workWord t base 344 = (s.getReg .x31-1#64)+3#64 ∧
      RFrame s t [.x31] ∧ MFrame s t base [336,344] := by
  obtain ⟨t,run,pc,_,lo,hi,rf,mf⟩ := window2_raw hpc hb safe
  refine ⟨t,run,pc,?_,?_,rf,mf⟩
  · rw [lo,BitVec.sub_eq_add_neg]; rfl
  · rw [hi,BitVec.sub_eq_add_neg]; rfl

end HermiteSVP.Rank4Research
