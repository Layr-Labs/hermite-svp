import Submission.Rank4Cvp3FullEntry
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def firstClobber : List Reg := [.x1,.x6,.x7,.x10,.x17,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]
def firstWrites : List Nat := [160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,304,312,376,384,392,400]
def searchClobber : List Reg := firstClobber++q3Clobber
def searchWrites : List Nat := firstWrites++[320,328]++q3Writes

def FirstCenterGood (s : State) (base target q : Word) : Prop :=
  100*|entryNum s base target-q.toInt*entryDen s base target| ≤ 51*entryDen s base target

/-- The arithmetic obligations for the full three-by-three search, stated
    at the routine entry before the machine computes either center. -/
structure Cvp3SearchBounds (s : State) (base target : Word) : Prop where
  gram : ∀ r : Reg, r ∈ ([.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26] : List Reg) → |entryInt s base target r| ≤ (2:Int)^40
  denPos : 0 < entryDen s base target
  ratio : |entryNum s base target| ≤ 8388608*entryDen s base target
  window : ∀ q : Word, FirstCenterGood s base target q →
    Q3Bounds (entryThirdContext s base target) (q-1#64) ∧
    Q3Bounds (entryThirdContext s base target) ((q-1#64)+1#64) ∧
    Q3Bounds (entryThirdContext s base target) ((q-1#64)+2#64)

theorem window3_context {s t : State} {base : Word} (h : MFrame s t base [320,328]) : thirdContext t base = thirdContext s base := by
  unfold thirdContext workWide
  rw [h.read_small (off := 160) (by decide) (by decide) (by decide),
    h.read_small (off := 168) (by decide) (by decide) (by decide),
    h.read_small (off := 176) (by decide) (by decide) (by decide),
    h.read_small (off := 184) (by decide) (by decide) (by decide),
    h.read_small (off := 192) (by decide) (by decide) (by decide),
    h.read_small (off := 200) (by decide) (by decide) (by decide),
    h.read_small (off := 208) (by decide) (by decide) (by decide),
    h.read_small (off := 216) (by decide) (by decide) (by decide),
    h.read_small (off := 224) (by decide) (by decide) (by decide),
    h.read_small (off := 232) (by decide) (by decide) (by decide),
    h.read_small (off := 240) (by decide) (by decide) (by decide),
    h.read_small (off := 248) (by decide) (by decide) (by decide)]

/-- The entire search part of the actual CVP3 routine, from PC 374 to PC 622.
    No loop or comparison is abstracted away: the machine visits all nine
    leaves and retains the actual minimum. The remaining premises are purely
    numeric and concern the entry Gram data and the permitted center windows. -/
theorem cvp3_search {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 374) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (record : TargetRecord base target)
    (bounds : Cvp3SearchBounds s base target) :
    ∃ t, ∃ q q0 q1 q2 : Word, ∃ steps cycles : Nat, steps ≤ 1243 ∧ cycles ≤ 1393 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 622 ∧
      FirstCenterGood s base target q ∧
      SecondCenterGood (entryThirdContext s base target) (q-1#64) q0 ∧
      SecondCenterGood (entryThirdContext s base target) ((q-1#64)+1#64) q1 ∧
      SecondCenterGood (entryThirdContext s base target) ((q-1#64)+2#64) q2 ∧
      thirdContext t base = entryThirdContext s base target ∧
      bestRecord t base = nineBest (entryBest s target) (entryThirdContext s base target) (q-1#64) q0 q1 q2 ∧
      RFrame s t searchClobber ∧ MFrame s t base searchWrites := by
  obtain ⟨u,s0,c0,hs0,hc0,r0,p0,err,_,ctx,best,f0,gm0⟩ :=
    cvp3_entry_full hpc hb ht safe record bounds.gram bounds.denPos bounds.ratio
  let q := u.getReg .x31
  have good : FirstCenterGood s base target q := err
  have bu := (f0 .x15 (by decide)).trans hb
  obtain ⟨v,r1,p1,lo,hi,f1,g1⟩ := q3_window p0 bu safe
  have ctx' : thirdContext v base = entryThirdContext s base target := (window3_context g1).trans ctx
  have best' : bestRecord v base = entryBest s target := (bestRecord_frame g1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans best
  have lim : workWord v base 328 = workWord v base 320+3#64 := by rw [hi,lo]
  have bv := (f1 .x15 (by decide)).trans bu
  have ⟨h0,h1,h2⟩ := bounds.window q good
  have b0 : Q3Bounds (thirdContext v base) (workWord v base 320) := by rw [ctx',lo]; exact h0
  have b1 : Q3Bounds (thirdContext v base) (workWord v base 320+1#64) := by rw [ctx',lo]; exact h1
  have b2 : Q3Bounds (thirdContext v base) (workWord v base 320+2#64) := by rw [ctx',lo]; exact h2
  obtain ⟨t,q0,q1,q2,s2,c2,hs2,hc2,r2,p2,_,e0,e1,e2,best2,f2,g2⟩ := q3_three p1 bv safe lim b0 b1 b2
  have g0 : MFrame s u base firstWrites := by
    intro a ha
    apply gm0 a
    intro h
    have h' : a ∈ firstWrites.map (workAddr base) := h
    obtain ⟨o,ho,eq⟩ := List.mem_map.mp h'
    exact ha o ho eq.symm
  have f0' : RFrame s u firstClobber := f0
  refine ⟨t,q,q0,q1,q2,s0+4+s2,c0+4+c2,by omega,by omega,r0.thenDo r1 |>.thenDo r2,p2,good,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [ctx',lo] at e0
  · rwa [ctx',lo] at e1
  · rwa [ctx',lo] at e2
  · exact (q3_frame_context g2).trans ctx'
  · rwa [ctx',lo,best'] at best2
  · apply (f0'.comp f1 |>.comp f2).weaken
    intro r h
    have hh := List.mem_append.mp h
    apply List.mem_append.mpr
    rcases hh with hh|hh
    · left
      rcases List.mem_append.mp hh with hh|hh
      · exact hh
      · simp at hh
        subst r
        decide
    · exact Or.inr hh
  · exact g0.comp g1 |>.comp g2

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_search
