import Submission.Rank4LoopControl
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def leafClobber : List Reg := [.x1,.x14,.x16,.x18,.x19,.x20,.x21,.x22,.x23,.x27,.x28,.x30,.x31]
def q2Writes : List Nat := [336,376,384,392,400]

theorem q2_frame_context {s t : State} {base : Word} (h : MFrame s t base q2Writes) :
    leafContext t base = leafContext s base := by
  unfold leafContext
  have h160 := h.read_small (off := 160) (by decide) (by decide) (by decide)
  have h168 := h.read_small (off := 168) (by decide) (by decide) (by decide)
  have h184 := h.read_small (off := 184) (by decide) (by decide) (by decide)
  have h352 := h.read_small (off := 352) (by decide) (by decide) (by decide)
  have h360 := h.read_small (off := 360) (by decide) (by decide) (by decide)
  have h368 := h.read_small (off := 368) (by decide) (by decide) (by decide)
  have h320 := h.read_small (off := 320) (by decide) (by decide) (by decide)
  rw [h160,h168,h184,h352,h360,h368,h320]

theorem q2_frame_limit {s t : State} {base : Word} (h : MFrame s t base q2Writes) :
    workWord t base 344 = workWord s base 344 := h.read_small (by decide) (by decide) (by decide)

/-- One complete q2 leaf, the strict incumbent comparison, and its loop
    back edge (or exit). All writes are exactly the counter and incumbent. -/
theorem q2_iteration {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 583) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base)
    (bounds : LeafBounds (leafContext s base) (workWord s base 336)) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 41 ∧ cycles ≤ 49 ∧ GuardedRuns regions s t steps cycles ∧
      t.pc = (if workWord s base 336+1#64 = workWord s base 344 then pcAt 617 else pcAt 583) ∧
      workWord t base 336 = workWord s base 336+1#64 ∧
      bestRecord t base = bestChoose (bestRecord s base) (paramCandidate (leafContext s base) (workWord s base 336)) ∧
      RFrame s t leafClobber ∧ MFrame s t base q2Writes := by
  obtain ⟨u,steps,cycles,hs,hc,r0,p0,best,rf0,mf0⟩ := cvp3_leaf hpc hb safe bounds
  have bu := (rf0 .x15 (by decide)).trans hb
  obtain ⟨t,r1,p1,inc,rf1,mf1⟩ := q2_advance p0 bu safe
  have ej := mf0.read_small (off := 336) (by decide) (by decide) (by decide)
  have el := mf0.read_small (off := 344) (by decide) (by decide) (by decide)
  refine ⟨t,steps+5,cycles+5,by omega,by omega,r0.thenDo r1,?_,?_,?_,?_,?_⟩
  · rwa [ej,el] at p1
  · rwa [ej] at inc
  · unfold bestRecord at *
    rw [mf1.read_small (off := 376) (by decide) (by decide) (by decide),
      mf1.read_small (off := 384) (by decide) (by decide) (by decide),
      mf1.read_small (off := 392) (by decide) (by decide) (by decide),
      mf1.read_small (off := 400) (by decide) (by decide) (by decide)]
    exact best
  · exact (rf0.comp rf1).weaken (by intro r h; simp [leafClobber] at h ⊢; tauto)
  · exact (mf0.comp mf1).weaken (by intro o h; simp [q2Writes] at h ⊢; tauto)

/-- Pure deterministic fold over the three q2 words. -/
def threeBest (old : BestRecord) (p : LeafContext) (j : Word) : BestRecord :=
  bestChoose (bestChoose (bestChoose old (paramCandidate p j)) (paramCandidate p (j+1#64)))
    (paramCandidate p (j+2#64))

/-- Three visits exactly, with no numerical assumption on counter words:
    addition modulo 2^64 cannot hit the end after only one or two steps.
    Arithmetic bounds concern the cost calculation, not loop termination. -/
theorem q2_three {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 583) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base)
    (limit : workWord s base 344 = workWord s base 336+3#64)
    (b0 : LeafBounds (leafContext s base) (workWord s base 336))
    (b1 : LeafBounds (leafContext s base) (workWord s base 336+1#64))
    (b2 : LeafBounds (leafContext s base) (workWord s base 336+2#64)) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 123 ∧ cycles ≤ 147 ∧ GuardedRuns regions s t steps cycles ∧
      t.pc = pcAt 617 ∧ workWord t base 336 = workWord s base 344 ∧
      bestRecord t base = threeBest (bestRecord s base) (leafContext s base) (workWord s base 336) ∧
      RFrame s t leafClobber ∧ MFrame s t base q2Writes := by
  let j := workWord s base 336
  have hne1 : j+1#64 ≠ j+3#64 := by intro h; exact (by decide : (1#64 : Word) ≠ 3#64) ((BitVec.add_right_inj j).mp h)
  have hne2 : j+2#64 ≠ j+3#64 := by intro h; exact (by decide : (2#64 : Word) ≠ 3#64) ((BitVec.add_right_inj j).mp h)
  obtain ⟨u,s0,c0,hs0,hc0,r0,p0,j0,m0,f0,g0⟩ := q2_iteration hpc hb safe b0
  have pc0 : u.pc = pcAt 583 := by rw [p0,limit]; exact if_neg hne1
  have bu := (f0 .x15 (by decide)).trans hb
  have b1' : LeafBounds (leafContext u base) (workWord u base 336) := by rw [q2_frame_context g0,j0]; exact b1
  obtain ⟨v,s1,c1,hs1,hc1,r1,p1,j1,m1,f1,g1⟩ := q2_iteration pc0 bu safe b1'
  have sum2 : (j+1#64)+1#64 = j+2#64 := by rw [BitVec.add_assoc]; rfl
  have jv : workWord v base 336 = j+2#64 := by rw [j1,j0]; exact sum2
  have pc1 : v.pc = pcAt 583 := by
    rw [p1,j0,q2_frame_limit g0,limit]
    change (if (j+1#64)+1#64 = j+3#64 then _ else _) = _
    rw [sum2,if_neg hne2]
  have bv := (f1 .x15 (by decide)).trans bu
  have b2' : LeafBounds (leafContext v base) (workWord v base 336) := by rw [q2_frame_context g1,q2_frame_context g0,jv]; exact b2
  obtain ⟨t,s2,c2,hs2,hc2,r2,p2,j2,m2,f2,g2⟩ := q2_iteration pc1 bv safe b2'
  have sum3 : (j+2#64)+1#64 = j+3#64 := by rw [BitVec.add_assoc]; rfl
  have pc2 : t.pc = pcAt 617 := by
    rw [p2,jv,q2_frame_limit g1,q2_frame_limit g0,limit]
    change (if (j+2#64)+1#64 = j+3#64 then _ else _) = _
    rw [sum3,if_pos rfl]
  have jt : workWord t base 336 = workWord s base 344 := by rw [j2,jv,limit]; exact sum3
  refine ⟨t,s0+s1+s2,c0+c1+c2,by omega,by omega,r0.thenDo r1 |>.thenDo r2,pc2,jt,?_,?_,?_⟩
  · rw [m2,m1,m0,q2_frame_context g1,q2_frame_context g0,jv,j0]; rfl
  · exact (f0.comp f1 |>.comp f2).weaken (by intro r h; simp at h; tauto)
  · exact (g0.comp g1 |>.comp g2).weaken (by intro o h; simp at h; tauto)

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.q2_three
