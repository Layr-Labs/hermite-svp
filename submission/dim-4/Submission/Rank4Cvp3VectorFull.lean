import Submission.Rank4Cvp3FullContract
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_add W64_sub W64_mul)
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- The six cached unscaled Gram entries retained for enumeration. -/
structure PrefixCache3 (s : State) (base : Word) : Prop where
  a : workWord s base 160=W64 (norm4 (workVec s base 0))
  c : workWord s base 168=W64 (norm4 (workVec s base 40))
  b : workWord s base 176=W64 (norm4 (workVec s base 80))
  g : workWord s base 184=W64 (dot4 (workVec s base 0) (workVec s base 40))
  f : workWord s base 192=W64 (dot4 (workVec s base 0) (workVec s base 80))
  h : workWord s base 200=W64 (dot4 (workVec s base 40) (workVec s base 80))

theorem cvp3_routine_correct_full {regions : MemoryRegions} {s : State} {base : Word} {o : Nat}
    (hpc : s.pc = pcAt 374) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (rec : TargetOffset o)
    (physical : Cvp3Physical (entryThirdContext s base (workAddr base o))) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 1349 ∧ cycles ≤ 1523 ∧
      GuardedRuns regions s t steps cycles ∧
      t.pc = (if workWord s base 448 = 0#64 then pcAt 95 else pcAt 351) ∧
      let g := entryThirdContext s base (workAddr base o)
      let v := bestRecord t base
      Valid3Record g v ∧
      (∀ i j k : Int, v.cost.toInt≤g.cost i j k) ∧
      0≤v.cost.toInt ∧ v.cost.toInt≤g.n.toInt ∧
      workWord t base (o+0) = W64 (selectedInt s base o 0 v) ∧
      workWord t base (o+8) = W64 (selectedInt s base o 8 v) ∧
      workWord t base (o+16) = W64 (selectedInt s base o 16 v) ∧
      workWord t base (o+24) = W64 (selectedInt s base o 24 v) ∧
      workWord t base (o+32) = W64 (g.cost v.q1.toInt v.q2.toInt v.q3.toInt) ∧
      thirdContext t base = entryThirdContext s base (workAddr base o) ∧
      (workWord s base 448 = 0#64 →
        t.getReg .x18 = workWord t base 160 ∧ t.getReg .x19 = workWord t base 168 ∧ t.getReg .x20 = workWord t base 176 ∧
        t.getReg .x21 = workWord t base 184 <<< 1 ∧ t.getReg .x22 = workWord t base 192 <<< 1 ∧ t.getReg .x23 = workWord t base 200 <<< 1 ∧
        t.getReg .x24 = dotWord t base (workAddr base o) 0 ∧ t.getReg .x25 = dotWord t base (workAddr base o) 40 ∧ t.getReg .x26 = dotWord t base (workAddr base o) 80) ∧
      RFrame s t routineClobber ∧ MFrame s t base (routineWrites o) := by
  obtain ⟨t,q,q0,q1,q2,steps,cycles,hs,hc,run,pc,e,e0,e1,e2,best,a0,a8,a16,a24,an,ctx,restore,f,m⟩ :=
    cvp3_routine_full hpc hb ht safe rec (cvp3_search_physical physical)
  let g := entryThirdContext s base (workAddr base o)
  let v := bestRecord t base
  have eq : g.firstNum=entryNum s base (workAddr base o) ∧ g.firstDen=entryDen s base (workAddr base o) := entryContext_first
  have e' : 100*|g.firstNum-q.toInt*g.firstDen|≤51*g.firstDen := by rw [eq.1,eq.2]; exact e
  have stored : g.d2=BitVec.ofInt 128 g.den := entryContext_den_stored
  obtain ⟨valid,opt⟩ := cvp3_winner_correct physical stored e' e0 e1 e2
  change v=nineBest ⟨g.n,0#64,0#64,0#64⟩ g (q-1#64) q0 q1 q2 at best
  have hv : Valid3Record g v := by rw [best]; exact valid
  have hm : ∀ i j k : Int, v.cost.toInt≤g.cost i j k := by rw [best]; exact opt
  have hnon : 0≤v.cost.toInt := by rw [hv]; exact physical.cost_nonneg _ _ _
  have hn : v.cost.toInt≤g.n.toInt := by
    have hh := hm 0 0 0
    simpa [ThirdContext.cost,cvpCost3] using hh
  refine ⟨t,steps,cycles,hs,hc,run,pc,hv,hm,hnon,hn,?_,?_,?_,?_,?_,ctx,restore,f,m⟩
  · rw [a0,selectedWord_int]
  · rw [a8,selectedWord_int]
  · rw [a16,selectedWord_int]
  · rw [a24,selectedWord_int]
  · rw [an,← hv,word_as_int]


theorem cvp3_vectors_correct_full {regions : MemoryRegions} {s : State} {base : Word} {o : Nat}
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
      PrefixCache3 t base ∧ (workWord s base 448=0#64 → PrefixRegs3 t base) ∧
      RFrame s t routineClobber ∧ MFrame s t base (routineWrites o) := by
  let u := workVec s base 0
  let v := workVec s base 40
  let z := workVec s base 80
  let w := workVec s base o
  let g := entryThirdContext s base (workAddr base o)
  have matchG : GramMatches g u v z w := entry_matches_vectors pr rec red cap targetCap normStored
  have physical : Cvp3Physical g := matchG.physical red cap targetCap
  obtain ⟨t,steps,cycles,hs,hc,run,pc,valid,opt,nonneg,leN,a0,a8,a16,a24,an,ctx,restore,f,m⟩ :=
    cvp3_routine_correct_full hpc hb ht safe rec physical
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
  refine ⟨t,steps,cycles,best.q1.toInt,best.q2.toInt,best.q3.toInt,hs,hc,run,pc,p0,p1,p2,outEq,?_,?_,?_,?_,?_,f,m⟩
  · intro a b c
    rw [outEq,← eqCost,← matchG.cost]
    change best.cost.toInt=g.cost best.q1.toInt best.q2.toInt best.q3.toInt at valid
    rw [← valid]
    exact opt a b c
  · rw [outEq]
    exact bound
  · change workWord t base (o+32)=W64 (g.cost best.q1.toInt best.q2.toInt best.q3.toInt) at an
    rw [an,eqCost,outEq]

  · have eqA := congrArg ThirdContext.a ctx
    have eqC := congrArg ThirdContext.c ctx
    have eqB := congrArg ThirdContext.b ctx
    have eqG := congrArg ThirdContext.g ctx
    have eqF := congrArg ThirdContext.f ctx
    have eqH := congrArg ThirdContext.h ctx
    change workWord t base 160=g.a at eqA
    change workWord t base 168=g.c at eqC
    change workWord t base 176=g.b at eqB
    change workWord t base 184=g.g at eqG
    change workWord t base 192=g.f at eqF
    change workWord t base 200=g.h at eqH
    have wordOf {w : Word} {x : Int} (h : w.toInt=x) : w=W64 x := by rw [← h,word_as_int]
    exact ⟨eqA.trans (by rw [p0]; exact wordOf matchG.a),
      eqC.trans (by rw [p1]; exact wordOf matchG.c),
      eqB.trans (by rw [p2]; exact wordOf matchG.b),
      eqG.trans (by rw [p0,p1]; exact wordOf matchG.g),
      eqF.trans (by rw [p0,p2]; exact wordOf matchG.f),
      eqH.trans (by rw [p1,p2]; exact wordOf matchG.h)⟩
  · intro hn
    obtain ⟨aa,cc,bb,gg,ff,hh,_,_,_⟩ := restore hn
    have eqA := congrArg ThirdContext.a ctx
    have eqC := congrArg ThirdContext.c ctx
    have eqB := congrArg ThirdContext.b ctx
    have eqG := congrArg ThirdContext.g ctx
    have eqF := congrArg ThirdContext.f ctx
    have eqH := congrArg ThirdContext.h ctx
    change workWord t base 160=g.a at eqA
    change workWord t base 168=g.c at eqC
    change workWord t base 176=g.b at eqB
    change workWord t base 184=g.g at eqG
    change workWord t base 192=g.f at eqF
    change workWord t base 200=g.h at eqH
    have wordOf {w : Word} {x : Int} (h : w.toInt=x) : w=W64 x := by rw [← h,word_as_int]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [aa,eqA,p0]; exact wordOf matchG.a
    · rw [cc,eqC,p1]; exact wordOf matchG.c
    · rw [bb,eqB,p2]; exact wordOf matchG.b
    · rw [gg,eqG,wordOf matchG.g,W64_shift1,p0,p1]
    · rw [ff,eqF,wordOf matchG.f,W64_shift1,p0,p2]
    · rw [hh,eqH,wordOf matchG.h,W64_shift1,p1,p2]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_routine_correct_full
#print axioms HermiteSVP.Rank4Research.cvp3_vectors_correct_full
