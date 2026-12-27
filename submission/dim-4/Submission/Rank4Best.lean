import Submission.Rank4LeafScore
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

structure BestRecord where
  cost : Word
  q1 : Word
  q2 : Word
  q3 : Word
  deriving DecidableEq

def bestRecord (s : State) (base : Word) : BestRecord :=
  ⟨workWord s base 376,workWord s base 384,workWord s base 392,workWord s base 400⟩

def regCandidate (s : State) (base : Word) : BestRecord :=
  ⟨s.getReg .x23,s.getReg .x14,s.getReg .x16,workWord s base 320⟩

def bestChoose (old candidate : BestRecord) : BestRecord :=
  if candidate.cost.toInt < old.cost.toInt then candidate else old

theorem bestChoose_cost (old cand : BestRecord) : (bestChoose old cand).cost.toInt = min old.cost.toInt cand.cost.toInt := by
  unfold bestChoose
  split <;> omega

/-- Actual BGE branch and incumbent update, including tie retention. -/
theorem cvp3_select_leaf {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 606) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base)
    (hold : s.getReg .x30 = workWord s base 376) :
    ∃ t, ∃ steps : Nat, steps ≤ 6 ∧ GuardedRuns regions s t steps steps ∧ t.pc = pcAt 612 ∧
      bestRecord t base = bestChoose (bestRecord s base) (regCandidate s base) ∧
      RFrame s t [.x30] ∧ MFrame s t base [376,384,392,400] := by
  by_cases h : (s.getReg .x23).toInt < (workWord s base 376).toInt
  · have cmp : (s.getReg .x23).slt (s.getReg .x30) = true := by rw [BitVec.slt_eq_decide,hold]; exact decide_eq_true h
    let v := s.setPC (pcAt 607)
    have r0 : GuardedRuns regions s v 1 1 := step_bge_false (idx := 606) (rs1 := .x23) (rs2 := .x30) (off := 24) (by decide) hpc rfl cmp
    obtain ⟨t,r1,p1,c,q1,q2,q3,rf,mf⟩ := leaf_record_raw (regions := regions) (s := v) (base := base) rfl hb safe
    refine ⟨t,6,by decide,r0.thenDo r1,p1,?_,rf,mf⟩
    unfold bestChoose bestRecord regCandidate
    simp only
    rw [if_pos h]
    rw [c,q1,q2,q3]
    rfl
  · have cmp : (s.getReg .x23).slt (s.getReg .x30) = false := by rw [BitVec.slt_eq_decide,hold]; exact decide_eq_false h
    let t := s.setPC (pcAt 612)
    have run : GuardedRuns regions s t 1 1 := step_bge_true (idx := 606) (rs1 := .x23) (rs2 := .x30) (off := 24)
      (target := pcAt 612) (by decide) hpc rfl cmp (by decide)
    refine ⟨t,1,by decide,run,rfl,?_,?_,?_⟩
    · unfold bestChoose bestRecord regCandidate; simp only; rw [if_neg h]; rfl
    · intro r hr; rfl
    · intro a ha; rfl

/-- All immutable leaf parameters, shared by the three q2 visits. -/
structure LeafContext where
  a : Word
  c : Word
  g : Word
  x : Word
  y : Word
  n : Word
  q3 : Word
  deriving DecidableEq

def leafContext (s : State) (base : Word) : LeafContext :=
  ⟨workWord s base 160,workWord s base 168,workWord s base 184,workWord s base 352,
    workWord s base 360,workWord s base 368,workWord s base 320⟩

def paramNum (p : LeafContext) (j : Word) : Int := p.x.toInt-j.toInt*p.g.toInt

def paramQ (p : LeafContext) (j : Word) : Int := roundTZ (paramNum p j) p.a.toInt

def paramCost (p : LeafContext) (j : Word) : Int :=
  p.n.toInt - ((2*p.y.toInt-j.toInt*p.c.toInt)*j.toInt +
     (2*paramNum p j-paramQ p j*p.a.toInt)*paramQ p j)

def paramCandidate (p : LeafContext) (j : Word) : BestRecord :=
  ⟨W64 (paramCost p j),W64 (paramQ p j),j,p.q3⟩

def LeafBounds (p : LeafContext) (j : Word) : Prop :=
  (-(2:Int)^60 ≤ paramNum p j ∧ paramNum p j < 2^60) ∧
  (0 < p.a.toInt ∧ p.a.toInt < 2^60) ∧ Fits64 (paramCost p j)

/-- A leaf score + exact comparison in at most 44 cycles. -/
theorem cvp3_leaf {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 583) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base)
    (bounds : LeafBounds (leafContext s base) (workWord s base 336)) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 36 ∧ cycles ≤ 44 ∧ GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 612 ∧
      bestRecord t base = bestChoose (bestRecord s base) (paramCandidate (leafContext s base) (workWord s base 336)) ∧
      RFrame s t [.x1,.x14,.x16,.x18,.x19,.x20,.x21,.x22,.x23,.x27,.x28,.x30,.x31] ∧
      MFrame s t base [376,384,392,400] := by
  obtain ⟨u,steps,cycles,hs,hc,r0,p0,q1,q2,c,old,rf0,mf0⟩ := cvp3_leaf_score hpc hb safe bounds.1 bounds.2.1
  have bu := (rf0 .x15 (by decide)).trans hb
  obtain ⟨t,k,hk,r1,p1,best,rf1,mf1⟩ := cvp3_select_leaf p0 bu safe (old.trans (mf0.read_small (off := 376) (by decide) (by decide) (by decide)).symm)
  have em (off : Nat) : workWord u base off = workWord s base off := by unfold workWord; exact mf0 _ (by simp)
  have oldEq : bestRecord u base = bestRecord s base := by unfold bestRecord; simp only [em]
  have candEq : regCandidate u base = paramCandidate (leafContext s base) (workWord s base 336) := by
    unfold regCandidate paramCandidate
    rw [q1,q2,c,em]
    rfl
  refine ⟨t,steps+k,cycles+k,by omega,by omega,r0.thenDo r1,p1,?_,?_,?_⟩
  · rwa [oldEq,candEq] at best
  · exact (rf0.comp rf1).weaken (by intro r h; simp at h ⊢; tauto)
  · exact mf0.comp mf1

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_leaf
