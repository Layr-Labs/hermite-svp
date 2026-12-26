import Submission.Rank4Q3Iteration
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- The exact nine-leaf fold uses the actual three second-center words. -/
def nineBest (old : BestRecord) (p : ThirdContext) (i q0 q1 q2 : Word) : BestRecord :=
  threeBest (threeBest (threeBest old (p.leaf i) (q0-1#64)) (p.leaf (i+1#64)) (q1-1#64))
    (p.leaf (i+2#64)) (q2-1#64)

/-- All three q3 visits and their nine q2 leaves, including exact exit at
    the apply block (PC 622). The numeric premises describe the three
    fixed q3 values, independent of the incumbent chosen at previous visits. -/
theorem q3_three {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 546) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base)
    (limit : workWord s base 328 = workWord s base 320+3#64)
    (b0 : Q3Bounds (thirdContext s base) (workWord s base 320))
    (b1 : Q3Bounds (thirdContext s base) (workWord s base 320+1#64))
    (b2 : Q3Bounds (thirdContext s base) (workWord s base 320+2#64)) :
    ∃ t, ∃ q0 q1 q2 : Word, ∃ steps cycles : Nat, steps ≤ 927 ∧ cycles ≤ 1032 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 622 ∧
      workWord t base 320 = workWord s base 328 ∧
      SecondCenterGood (thirdContext s base) (workWord s base 320) q0 ∧
      SecondCenterGood (thirdContext s base) (workWord s base 320+1#64) q1 ∧
      SecondCenterGood (thirdContext s base) (workWord s base 320+2#64) q2 ∧
      bestRecord t base = nineBest (bestRecord s base) (thirdContext s base) (workWord s base 320) q0 q1 q2 ∧
      RFrame s t q3Clobber ∧ MFrame s t base q3Writes := by
  let j := workWord s base 320
  have hne1 : j+1#64 ≠ j+3#64 := by intro h; exact (by decide : (1#64 : Word) ≠ 3#64) ((BitVec.add_right_inj j).mp h)
  have hne2 : j+2#64 ≠ j+3#64 := by intro h; exact (by decide : (2#64 : Word) ≠ 3#64) ((BitVec.add_right_inj j).mp h)
  obtain ⟨u,q0,s0,c0,hs0,hc0,r0,p0,j0,e0,m0,f0,g0⟩ := q3_iteration hpc hb safe b0
  have pc0 : u.pc = pcAt 546 := by rw [p0,limit]; exact if_neg hne1
  have bu := (f0 .x15 (by decide)).trans hb
  have b1' : Q3Bounds (thirdContext u base) (workWord u base 320) := by rw [q3_frame_context g0,j0]; exact b1
  obtain ⟨v,q1,s1,c1,hs1,hc1,r1,p1,j1,e1,m1,f1,g1⟩ := q3_iteration pc0 bu safe b1'
  have sum2 : (j+1#64)+1#64 = j+2#64 := by rw [BitVec.add_assoc]; rfl
  have jv : workWord v base 320 = j+2#64 := by rw [j1,j0]; exact sum2
  have pc1 : v.pc = pcAt 546 := by
    rw [p1,j0,q3_frame_limit g0,limit]
    change (if (j+1#64)+1#64 = j+3#64 then _ else _) = _
    rw [sum2,if_neg hne2]
  have bv := (f1 .x15 (by decide)).trans bu
  have b2' : Q3Bounds (thirdContext v base) (workWord v base 320) := by rw [q3_frame_context g1,q3_frame_context g0,jv]; exact b2
  obtain ⟨t,q2,s2,c2,hs2,hc2,r2,p2,j2,e2,m2,f2,g2⟩ := q3_iteration pc1 bv safe b2'
  have sum3 : (j+2#64)+1#64 = j+3#64 := by rw [BitVec.add_assoc]; rfl
  have pc2 : t.pc = pcAt 622 := by
    rw [p2,jv,q3_frame_limit g1,q3_frame_limit g0,limit]
    change (if (j+2#64)+1#64 = j+3#64 then _ else _) = _
    rw [sum3,if_pos rfl]
  have jt : workWord t base 320 = workWord s base 328 := by rw [j2,jv,limit]; exact sum3
  refine ⟨t,q0,q1,q2,s0+s1+s2,c0+c1+c2,by omega,by omega,r0.thenDo r1 |>.thenDo r2,pc2,jt,e0,?_,?_,?_,?_,?_⟩
  · rwa [q3_frame_context g0,j0] at e1
  · rwa [q3_frame_context g1,q3_frame_context g0,jv] at e2
  · rw [m2,m1,m0,q3_frame_context g1,q3_frame_context g0,jv,j0]; rfl
  · exact (f0.comp f1 |>.comp f2).weaken (by intro r h; simp at h; tauto)
  · exact (g0.comp g1 |>.comp g2).weaken (by intro o h; simp at h; tauto)

/-- Abstract fold really does take the minimum over the incumbent and all nine costs. -/
theorem threeBest_min (old : BestRecord) (p : LeafContext) (j : Word) :
    (threeBest old p j).cost.toInt =
      min (min (min old.cost.toInt (paramCandidate p j).cost.toInt)
        (paramCandidate p (j+1#64)).cost.toInt) (paramCandidate p (j+2#64)).cost.toInt := by
  unfold threeBest
  rw [bestChoose_cost,bestChoose_cost,bestChoose_cost]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.q3_three
