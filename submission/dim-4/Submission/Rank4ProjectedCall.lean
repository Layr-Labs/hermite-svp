import Submission.Rank4GramInteger

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- End-to-end local contract for the main projected-coordinate computation:
    exactly the candidate's PC 437..541 followed by its round128 call.
    Result is the signed center in x31 with error at most 0.51; all
    scratch permissions and machine cycles are included. The CVP invariant
    must establish GramCache, GramBounds, positivity and the ratio bound. -/
theorem cofactor_round_call {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 437) (hb : s.getReg .x15 = base)
    (safe : ScratchSafe regions base) (cache : GramCache s base) (bounds : GramBounds s)
    (hd : 0 < gramDenI s) (hr : |gramNumI s| ≤ 8388608 * gramDenI s) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 249 ∧ cycles ≤ 282 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 542 ∧
      100*|gramNumI s - (t.getReg .x31).toInt*gramDenI s| ≤ 51*gramDenI s ∧
      (∀ r : Reg, r ∉ ([.x1,.x6,.x7,.x10,.x17,.x27,.x28,.x29,.x30,.x31] : List Reg) →
        t.getReg r = s.getReg r) ∧
      (∀ a, a ∉ ([workAddr base 240,workAddr base 248,workAddr base 256,workAddr base 264,
        workAddr base 272,workAddr base 280,workAddr base 304,workAddr base 312] : List Word) →
        t.getMem a = s.getMem a) := by
  obtain ⟨v,run,pc,hnum,hden,frame,mem⟩ := cofactor_prepare (regions := regions) hpc hb safe cache
  let w := (v.setReg .x1 (pcAt 542)).setPC (pcAt 728)
  have run' : GuardedRuns regions v w 1 1 :=
    step_jal (s := v) (idx := 541) (rd := .x1) (off := 748) (target := pcAt 728)
      (by decide) pc rfl (by decide)
  have sp := reg_write_spec (s := v) (rd := .x1) (v := pcAt 542) (p := pcAt 728) (by decide)
  have hn : accWord w = gramNum s := by
    unfold accWord at *
    rw [sp.2.2.1 .x28 (by decide),sp.2.2.1 .x27 (by decide)]
    exact hnum
  have hd' : denWord w = gramDen s := by
    unfold denWord at *
    rw [sp.2.2.1 .x30 (by decide),sp.2.2.1 .x29 (by decide)]
    exact hden
  obtain ⟨hN,hD⟩ := cofactor_integer_result bounds hd hn hd'
  have positive : 0 < den128 w := by omega
  have ratio : magnitude128 w ≤ 8388608*den128 w := by
    have hh : (magnitude128 w : Int) ≤ 8388608*(den128 w : Int) := by
      rw [← abs_magnitude,hN,hD]; exact hr
    exact_mod_cast hh
  obtain ⟨t,steps,cycles,hst,hcy,run'',pc'',out,frame'',mem''⟩ :=
    round128_error_spec (regions := regions) w (retIdx := 542) (by decide) rfl sp.2.1 positive ratio
  refine ⟨t,104+1+steps,134+1+cycles,by omega,by omega,
    (run.thenDo run').thenDo run'',pc'',?_,?_,?_⟩
  · rw [hN,hD] at out; exact out
  · intro r hh
    have h1 : r ≠ .x1 := by intro h; apply hh; simp [h]
    have hr1 : r ∉ macClobber := by simp [macClobber] at hh ⊢; tauto
    have hr2 : r ∉ ([.x6,.x17,.x27,.x28,.x29,.x30,.x31] : List Reg) := by
      simp at hh ⊢; tauto
    rw [frame'' r hr2,sp.2.2.1 r h1,frame r hr1]
  · intro a ha; rw [mem'' a,sp.2.2.2 a,mem a ha]

/-- Every closest-vector candidate satisfying the Gram--Schmidt radius
    inequality must be in the three-integer window centered at x31. -/
theorem cofactor_round_center {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 437) (hb : s.getReg .x15 = base)
    (safe : ScratchSafe regions base) (cache : GramCache s base) (bounds : GramBounds s)
    (hd : 0 < gramDenI s) (hr : |gramNumI s| ≤ 8388608 * gramDenI s) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 249 ∧ cycles ≤ 282 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 542 ∧
      (∀ z : Int, 4*(gramNumI s-gramDenI s*z)^2 ≤ 5*(gramDenI s)^2 →
        |z-(t.getReg .x31).toInt|≤1) := by
  obtain ⟨t,steps,cycles,hst,hcy,run,pc,out,_,_⟩ :=
    cofactor_round_call (regions := regions) hpc hb safe cache bounds hd hr
  refine ⟨t,steps,cycles,hst,hcy,run,pc,?_⟩
  intro z hz
  apply HermiteSVP.Rank4Cycles.projected_center_three hd ?_ hz
  simpa [mul_comm] using out

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cofactor_round_call
#print axioms HermiteSVP.Rank4Research.cofactor_round_center
