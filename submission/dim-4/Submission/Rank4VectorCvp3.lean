import Submission.Rank4VectorContext
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_add W64_sub W64_mul)
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

theorem cvp3_prefix_frame {s t : State} {base : Word} {o : Nat}
    (rec : TargetOffset o) (frame : MFrame s t base (routineWrites o)) :
    workVec t base 0=workVec s base 0 ∧ workVec t base 40=workVec s base 40 ∧
    workVec t base 80=workVec s base 80 := by
  rcases rec with rfl|rfl <;> simp only [workVec,Nat.reduceAdd,Nat.zero_add]
  all_goals
    rw [frame.read_small (off := 0) (by decide) (by decide) (by decide),
      frame.read_small (off := 8) (by decide) (by decide) (by decide),
      frame.read_small (off := 16) (by decide) (by decide) (by decide),
      frame.read_small (off := 24) (by decide) (by decide) (by decide),
      frame.read_small (off := 40) (by decide) (by decide) (by decide),
      frame.read_small (off := 48) (by decide) (by decide) (by decide),
      frame.read_small (off := 56) (by decide) (by decide) (by decide),
      frame.read_small (off := 64) (by decide) (by decide) (by decide),
      frame.read_small (off := 80) (by decide) (by decide) (by decide),
      frame.read_small (off := 88) (by decide) (by decide) (by decide),
      frame.read_small (off := 96) (by decide) (by decide) (by decide),
      frame.read_small (off := 104) (by decide) (by decide) (by decide)]
    exact ⟨rfl,rfl,rfl⟩

/-- Fully geometric CVP3 trace. The actual signed target vector is the
    exact integer residual, not only its modular encoding. All prefix
    vectors remain unchanged. The only arithmetic entry bounds are the
    squared lengths of the prefix and target, with exact prefix Gram registers. -/
theorem cvp3_vectors_correct {regions : MemoryRegions} {s : State} {base : Word} {o : Nat}
    (hpc : s.pc = pcAt 374) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (rec : TargetOffset o)
    (pr : PrefixRegs3 s base)
    (red : ReducedPrefix3 (workVec s base 0) (workVec s base 40) (workVec s base 80))
    (cap : norm4 (workVec s base 80)≤68718428164)
    (targetCap : norm4 (workVec s base o)≤81*68718428164)
    (normStored : workWord s base (o+32)=W64 (norm4 (workVec s base o))) :
    ∃ t, ∃ steps cycles : Nat, ∃ i j k : Int,
      steps≤1349 ∧ cycles≤1523 ∧ GuardedRuns regions s t steps cycles ∧
      t.pc=(if workWord s base 448=0#64 then pcAt 95 else pcAt 351) ∧
      workVec t base 0=workVec s base 0 ∧ workVec t base 40=workVec s base 40 ∧
      workVec t base 80=workVec s base 80 ∧
      workVec t base o=residual4 (workVec s base o) (workVec s base 0) (workVec s base 40) (workVec s base 80) i j k ∧
      (∀ a b c : Int, norm4 (workVec t base o)≤
        norm4 (residual4 (workVec s base o) (workVec s base 0) (workVec s base 40) (workVec s base 80) a b c)) ∧
      norm4 (workVec t base o)≤norm4 (workVec s base o) ∧
      workWord t base (o+32)=W64 (norm4 (workVec t base o)) ∧
      RFrame s t routineClobber ∧ MFrame s t base (routineWrites o) := by
  let u := workVec s base 0
  let v := workVec s base 40
  let z := workVec s base 80
  let w := workVec s base o
  let g := entryThirdContext s base (workAddr base o)
  have matchG : GramMatches g u v z w := entry_matches_vectors pr rec red cap targetCap normStored
  have physical : Cvp3Physical g := matchG.physical red cap targetCap
  obtain ⟨t,steps,cycles,hs,hc,run,pc,valid,opt,nonneg,leN,a0,a8,a16,a24,an,restore,f,m⟩ :=
    cvp3_routine_correct hpc hb ht safe rec physical
  let best := bestRecord t base
  let out := residual4 w u v z best.q1.toInt best.q2.toInt best.q3.toInt
  have eqCost : g.cost best.q1.toInt best.q2.toInt best.q3.toInt=norm4 out := matchG.cost _ _ _
  have bound : norm4 out≤norm4 w := by
    change best.cost.toInt≤g.n.toInt at leN
    change best.cost.toInt=g.cost best.q1.toInt best.q2.toInt best.q3.toInt at valid
    rwa [valid,eqCost,matchG.n] at leN
  obtain ⟨fit0,fit8,fit16,fit24⟩ := norm4_fit (bound.trans targetCap)
  have e0 : selectedInt s base o 0 best=out.1 := by simp only [selectedInt,out,residual4,workVec,w,u,v,z,vadd,vsmul,Nat.zero_add,Nat.add_zero]; ring
  have e8 : selectedInt s base o 8 best=out.2.1 := by simp only [selectedInt,out,residual4,workVec,w,u,v,z,vadd,vsmul,Nat.reduceAdd]; ring
  have e16 : selectedInt s base o 16 best=out.2.2.1 := by simp only [selectedInt,out,residual4,workVec,w,u,v,z,vadd,vsmul,Nat.reduceAdd]; ring
  have e24 : selectedInt s base o 24 best=out.2.2.2 := by simp only [selectedInt,out,residual4,workVec,w,u,v,z,vadd,vsmul,Nat.reduceAdd]; ring
  have outEq : workVec t base o=out := by
    change ((workWord t base o).toInt,(workWord t base (o+8)).toInt,(workWord t base (o+16)).toInt,(workWord t base (o+24)).toInt)=out
    have aa0 : workWord t base o = W64 (selectedInt s base o 0 best) := by simpa only [Nat.add_zero] using a0
    rw [aa0,a8,a16,a24,e0,e8,e16,e24,toInt_W64 fit0,toInt_W64 fit8,toInt_W64 fit16,toInt_W64 fit24]
  obtain ⟨p0,p1,p2⟩ := cvp3_prefix_frame rec m
  refine ⟨t,steps,cycles,best.q1.toInt,best.q2.toInt,best.q3.toInt,hs,hc,run,pc,p0,p1,p2,outEq,?_,?_,?_,f,m⟩
  · intro a b c
    rw [outEq,← eqCost,← matchG.cost]
    change best.cost.toInt=g.cost best.q1.toInt best.q2.toInt best.q3.toInt at valid
    rw [← valid]
    exact opt a b c
  · rw [outEq]
    exact bound
  · change workWord t base (o+32)=W64 (g.cost best.q1.toInt best.q2.toInt best.q3.toInt) at an
    rw [an,eqCost,outEq]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_vectors_correct
