import Submission.Rank4Cvp3Winner
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- Entire rank-three CVP routine, now with the true integer minimum over
    all lattice coefficient triples and the actual coordinate update,
    rather than an abstract numeric search hypothesis. The remaining
    premises are the physical Gram invariants, scratch and target layout. -/
theorem cvp3_routine_correct {regions : MemoryRegions} {s : State} {base : Word} {o : Nat}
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
      (workWord s base 448 = 0#64 →
        t.getReg .x18 = workWord t base 160 ∧ t.getReg .x19 = workWord t base 168 ∧ t.getReg .x20 = workWord t base 176 ∧
        t.getReg .x21 = workWord t base 184 <<< 1 ∧ t.getReg .x22 = workWord t base 192 <<< 1 ∧ t.getReg .x23 = workWord t base 200 <<< 1 ∧
        t.getReg .x24 = dotWord t base (workAddr base o) 0 ∧ t.getReg .x25 = dotWord t base (workAddr base o) 40 ∧ t.getReg .x26 = dotWord t base (workAddr base o) 80) ∧
      RFrame s t routineClobber ∧ MFrame s t base (routineWrites o) := by
  obtain ⟨t,q,q0,q1,q2,steps,cycles,hs,hc,run,pc,e,e0,e1,e2,best,a0,a8,a16,a24,an,restore,f,m⟩ :=
    cvp3_routine hpc hb ht safe rec (cvp3_search_physical physical)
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
  refine ⟨t,steps,cycles,hs,hc,run,pc,hv,hm,hnon,hn,?_,?_,?_,?_,?_,restore,f,m⟩
  · rw [a0,selectedWord_int]
  · rw [a8,selectedWord_int]
  · rw [a16,selectedWord_int]
  · rw [a24,selectedWord_int]
  · rw [an,← hv,word_as_int]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_routine_correct
