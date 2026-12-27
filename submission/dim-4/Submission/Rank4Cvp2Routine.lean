import Submission.Rank4Cvp2Entry
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def low2Result (s : State) (base : Word) (j : Nat) (b : Low2Best) : Word :=
  if b.gain = 0#64 then workWord s base (80+j)
  else workWord s base (80+j) - (workWord s base j*b.q1 + workWord s base (40+j)*b.q2)

theorem cvp2_finish_low {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 266) (hb : s.getReg .x15 = base)
    (ht : s.getReg .x8 = workAddr base 80) (safe : ScratchSafe regions base) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 37 ∧ cycles ≤ 45 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 95 ∧
      workWord t base 112 = workWord s base 112 - (low2Best s).gain ∧
      workWord t base 80 = low2Result s base 0 (low2Best s) ∧
      workWord t base 88 = low2Result s base 8 (low2Best s) ∧
      workWord t base 96 = low2Result s base 16 (low2Best s) ∧
      workWord t base 104 = low2Result s base 24 (low2Best s) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [112,80,88,96,104] := by
  by_cases hz : s.getReg .x17 = 0#64
  · let t := s.setPC (pcAt 95)
    have cmp : (s.getReg .x17 == s.getReg .x0) = true := by rw [hz]; simp
    have r0 : GuardedRuns regions s t 1 1 := step_beq_true (idx := 266) (off := (-684 : BitVec 13)) (by decide) hpc rfl cmp (by decide)
    refine ⟨t,1,1,by decide,by decide,r0,rfl,?_,?_,?_,?_,?_,?_,?_⟩
    · change workWord s base 112 = _
      simp [low2Best,hz]
    · change workWord s base 80 = _
      simp [low2Result,low2Best,hz]
    · change workWord s base 88 = _
      simp [low2Result,low2Best,hz]
    · change workWord s base 96 = _
      simp [low2Result,low2Best,hz]
    · change workWord s base 104 = _
      simp [low2Result,low2Best,hz]
    · intro r _; rfl
    · intro a _; rfl
  · let u := s.setPC (pcAt 267)
    have cmp : (s.getReg .x17 == s.getReg .x0) = false := by simp [hz]
    have r0 : GuardedRuns regions s u 1 1 := step_beq_false (idx := 266) (off := (-684 : BitVec 13)) (by decide) hpc rfl cmp
    obtain ⟨t,r1,p,n,a0,a8,a16,a24,f,m⟩ := cvp2_apply_low (s := u) rfl hb ht safe
    refine ⟨t,37,45,by decide,by decide,r0.thenDo r1,p,n,?_,?_,?_,?_,f,m⟩
    · simpa [low2Result,low2Best,hz,u,workWord] using a0
    · simpa [low2Result,low2Best,hz,u,workWord] using a8
    · simpa [low2Result,low2Best,hz,u,workWord] using a16
    · simpa [low2Result,low2Best,hz,u,workWord] using a24

def low2Winner (s : State) (base : Word) : Low2Best :=
  low2Three (low2EntryContext s base) ⟨0#64,0#64,0#64⟩ (low2Start (low2EntryContext s base))

/-- The entire rank-two routine, covering actual instructions 203--302,
    the three scalar rounding calls inside the candidate loop, the projected
    rounding call, all branches, and the final vector update. -/
theorem cvp2_routine {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 203) (hb : s.getReg .x15 = base)
    (ht : s.getReg .x8 = workAddr base 80) (safe : ScratchSafe regions base)
    (bounds : Low2EntryBounds (low2EntryContext s base)) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 166 ∧ cycles ≤ 214 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 95 ∧
      workWord t base 112 = workWord s base 112 - (low2Winner s base).gain ∧
      workWord t base 80 = low2Result s base 0 (low2Winner s base) ∧
      workWord t base 88 = low2Result s base 8 (low2Winner s base) ∧
      workWord t base 96 = low2Result s base 16 (low2Winner s base) ∧
      workWord t base 104 = low2Result s base 24 (low2Winner s base) ∧
      RFrame s t cvp2EntryClobber ∧ MFrame s t base [112,80,88,96,104] := by
  obtain ⟨u,n0,c0,hn0,hc0,r0,p0,ctx,j,lim,best0,f0,m0⟩ := cvp2_entry_low hpc hb ht safe bounds.1
  have b0 : Low2Bounds (low2Context u) (u.getReg .x26) := by rw [ctx,j]; exact bounds.2.1
  have b1 : Low2Bounds (low2Context u) (u.getReg .x26+1#64) := by rw [ctx,j]; exact bounds.2.2.1
  have b2 : Low2Bounds (low2Context u) (u.getReg .x26+2#64) := by rw [ctx,j]; exact bounds.2.2.2
  obtain ⟨v,n1,c1,hn1,hc1,r1,p1,j1,best1,f1,m1⟩ := cvp2_three_visits p0 ((f0 .x15 (by decide)).trans hb) safe lim b0 b1 b2
  rw [ctx,best0,j] at best1
  change low2Best v = low2Winner s base at best1
  have f01 := f0.comp f1
  obtain ⟨t,n2,c2,hn2,hc2,r2,p2,n,a0,a8,a16,a24,f2,m2⟩ :=
    cvp2_finish_low p1 ((f01 .x15 (by decide)).trans hb) ((f01 .x8 (by decide)).trans ht) safe
  have mm := m0.comp m1
  have mem (j : Nat) : workWord v base j = workWord s base j := mm _ (by simp)
  have out (j : Nat) : low2Result v base j (low2Best v) = low2Result s base j (low2Winner s base) := by
    unfold low2Result
    rw [best1,mem,mem,mem]
  refine ⟨t,n0+n1+n2,c0+c1+c2,by omega,by omega,r0.thenDo r1 |>.thenDo r2,p2,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [mem,best1] at n
  · exact a0.trans (out 0)
  · exact a8.trans (out 8)
  · exact a16.trans (out 16)
  · exact a24.trans (out 24)
  · exact (f01.comp f2).weaken (by decide)
  · exact mm.comp m2

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp2_routine
