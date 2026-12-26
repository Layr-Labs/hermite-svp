import Submission.Rank4Cvp2Window
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def low2EntryContext (s : State) (base : Word) : Low2Context :=
  ⟨s.getReg .x18,s.getReg .x19,s.getReg .x20,lowDot s base 80 0,lowDot s base 80 40⟩
def low2Mu (p : Low2Context) : Word := rv64_div (p.g <<< 26) p.a
def low2ProjNum (p : Low2Context) : Word := (p.y <<< 26) - low2Mu p * p.x
def low2ProjDen (p : Low2Context) : Word := (p.c <<< 26) - low2Mu p * p.g
def low2Center (p : Low2Context) : Word :=
  W64 (roundTZ (low2ProjNum p).toInt (low2ProjDen p).toInt)
def low2Start (p : Low2Context) : Word := low2Center p - 1#64
def Low2EntryBounds (p : Low2Context) : Prop :=
  Round64Bounds (low2ProjNum p).toInt (low2ProjDen p).toInt ∧
  Low2Bounds p (low2Start p) ∧ Low2Bounds p (low2Start p+1#64) ∧ Low2Bounds p (low2Start p+2#64)

def cvp2EntryClobber : List Reg := [.x1,.x14,.x16,.x17,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]

/-- Entry computes both dot products, the fixed-point projected center,
    and initializes the exact three-candidate window. -/
theorem cvp2_entry_low {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 203) (hb : s.getReg .x15 = base)
    (ht : s.getReg .x8 = workAddr base 80) (safe : ScratchSafe regions base)
    (bounds : Round64Bounds (low2ProjNum (low2EntryContext s base)).toInt (low2ProjDen (low2EntryContext s base)).toInt) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 51 ∧ cycles ≤ 67 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 247 ∧
      low2Context t = low2EntryContext s base ∧
      t.getReg .x26 = low2Start (low2EntryContext s base) ∧
      t.getReg .x29 = t.getReg .x26+3#64 ∧ low2Best t = ⟨0#64,0#64,0#64⟩ ∧
      RFrame s t cvp2EntryClobber ∧ MFrame s t base [] := by
  obtain ⟨u,r0,p0,x,f0,m0⟩ := cvp2_dot1_raw hpc hb safe ht
  change u.getReg .x24 = lowDot s base 80 0 at x
  obtain ⟨v,r1,p1,y,f1,m1⟩ := cvp2_dot2_raw p0 ((f0 .x15 (by decide)).trans hb) safe ((f0 .x8 (by decide)).trans ht)
  change v.getReg .x25 = lowDot u base 80 40 at y
  have mm (a : Word) : u.getMem a = s.getMem a := m0 a (by simp)
  have dot : lowDot u base 80 40 = lowDot s base 80 40 := by unfold lowDot workWord; simp only [mm]
  have f01 := f0.comp f1
  have ctx : low2Context v = low2EntryContext s base := by
    unfold low2Context low2EntryContext
    rw [f01 .x18 (by decide),f01 .x19 (by decide),f01 .x20 (by decide),f1 .x24 (by decide),x,y,dot]
  obtain ⟨w,r2,p2,d,g,f2,m2⟩ := cvp2_project_raw p1 ((f01 .x15 (by decide)).trans hb) safe
  change w.getReg .x27 = low2ProjDen (low2Context v) at d
  change w.getReg .x28 = low2ProjNum (low2Context v) at g
  rw [ctx] at d g
  have f02 := f01.comp f2
  obtain ⟨z,n,c,hn,hc,r3,p3,q,f3,m3⟩ := call_round_low (base := base) (idx := 241) (off := (-368 : BitVec 21)) (by decide) p2 rfl (by decide)
    (g.trans (word_as_int _).symm) (d.trans (word_as_int _).symm) bounds
  change z.getReg .x31 = low2Center (low2EntryContext s base) at q
  have f03 := f02.comp f3
  obtain ⟨t,r4,p4,j,lim,b,q1,q2,f4,m4⟩ := cvp2_window_raw p3 ((f03 .x15 (by decide)).trans hb) safe
  have j' : t.getReg .x26 = low2Start (low2EntryContext s base) := by
    rw [j,q,show signExtend12 (-1 : BitVec 12) = (-1#64) by decide]
    rw [low2Start,BitVec.sub_eq_add_neg]
  refine ⟨t,15+15+8+n+5,19+19+13+c+5,by omega,by omega,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4,p4,?_,j',?_,?_,?_,?_⟩
  · unfold low2Context at ctx ⊢
    rw [f4 .x18 (by decide),f4 .x19 (by decide),f4 .x20 (by decide),f4 .x24 (by decide),f4 .x25 (by decide)]
    rw [f3 .x18 (by decide),f3 .x19 (by decide),f3 .x20 (by decide),f3 .x24 (by decide),f3 .x25 (by decide)]
    rw [f2 .x18 (by decide),f2 .x19 (by decide),f2 .x20 (by decide),f2 .x24 (by decide),f2 .x25 (by decide)]
    exact ctx
  · rw [lim,j',q,show signExtend12 (2 : BitVec 12) = 2#64 by decide,low2Start,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · unfold low2Best
    rw [b,q1,q2]
    rfl
  · exact (f03.comp f4).weaken (by decide)
  · exact m0.comp m1 |>.comp m2 |>.comp m3 |>.comp m4

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp2_entry_low
