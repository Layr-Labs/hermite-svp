import Submission.Rank4Cvp2Visit
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

structure Low2Context where
  a : Word
  c : Word
  g : Word
  x : Word
  y : Word

structure Low2Best where
  gain : Word
  q1 : Word
  q2 : Word

def low2Context (s : State) : Low2Context :=
  ⟨s.getReg .x18,s.getReg .x19,s.getReg .x20,s.getReg .x24,s.getReg .x25⟩
def low2Best (s : State) : Low2Best :=
  ⟨s.getReg .x17,s.getReg .x14,s.getReg .x16⟩
def low2Residual (p : Low2Context) (j : Word) : Word := p.x-j*p.g
def low2Q (p : Low2Context) (j : Word) : Word :=
  W64 (roundTZ (low2Residual p j).toInt p.a.toInt)
def low2Gain (p : Low2Context) (j q : Word) : Word :=
  (((p.y <<< 1)-j*p.c)*j) + ((((low2Residual p j) <<< 1)-q*p.a)*q)
def low2Choose (p : Low2Context) (old : Low2Best) (j : Word) : Low2Best :=
  let q := low2Q p j
  let gain := low2Gain p j q
  ⟨choose2 old.gain gain old.gain gain,choose2 old.gain gain old.q1 q,choose2 old.gain gain old.q2 j⟩
def low2Three (p : Low2Context) (old : Low2Best) (j : Word) : Low2Best :=
  low2Choose p (low2Choose p (low2Choose p old j) (j+1#64)) (j+2#64)
def Low2Bounds (p : Low2Context) (j : Word) : Prop :=
  Round64Bounds (low2Residual p j).toInt p.a.toInt

theorem cvp2_frame_context {s t : State} (h : RFrame s t cvp2VisitClobber) :
    low2Context t = low2Context s := by
  unfold low2Context
  rw [h .x18 (by decide),h .x19 (by decide),h .x20 (by decide),h .x24 (by decide),h .x25 (by decide)]

theorem cvp2_visit_record {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 247) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base)
    (bounds : Low2Bounds (low2Context s) (s.getReg .x26)) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 26 ∧ cycles ≤ 34 ∧
      GuardedRuns regions s t steps cycles ∧
      t.pc = (if s.getReg .x26 + 1#64 = s.getReg .x29 then pcAt 266 else pcAt 247) ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      low2Best t = low2Choose (low2Context s) (low2Best s) (s.getReg .x26) ∧
      RFrame s t cvp2VisitClobber ∧ MFrame s t base [] := by
  have hg : s.getReg .x24 - s.getReg .x26*s.getReg .x20 =
      W64 (low2Residual (low2Context s) (s.getReg .x26)).toInt := by rw [word_as_int]; rfl
  have hd : s.getReg .x18 = W64 (low2Context s).a.toInt := by rw [word_as_int]; rfl
  obtain ⟨t,n,c,hn,hc,r,p,j,b,q1,q2,f,m⟩ := cvp2_visit hpc hb safe hg hd bounds
  refine ⟨t,n,c,hn,hc,r,p,j,?_,f,m⟩
  unfold low2Best low2Choose
  dsimp only
  rw [b,q1,q2]
  rfl

/-- All three rank-two closest-vector candidate visits; their loop termination
    is exact even when the candidate counter crosses a word boundary. -/
theorem cvp2_three_visits {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 247) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base)
    (limit : s.getReg .x29 = s.getReg .x26+3#64)
    (b0 : Low2Bounds (low2Context s) (s.getReg .x26))
    (b1 : Low2Bounds (low2Context s) (s.getReg .x26+1#64))
    (b2 : Low2Bounds (low2Context s) (s.getReg .x26+2#64)) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 78 ∧ cycles ≤ 102 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 266 ∧
      t.getReg .x26 = s.getReg .x29 ∧
      low2Best t = low2Three (low2Context s) (low2Best s) (s.getReg .x26) ∧
      RFrame s t cvp2VisitClobber ∧ MFrame s t base [] := by
  let j := s.getReg .x26
  have hne1 : j+1#64 ≠ j+3#64 := by intro h; exact (by decide : (1#64 : Word) ≠ 3#64) ((BitVec.add_right_inj j).mp h)
  have hne2 : j+2#64 ≠ j+3#64 := by intro h; exact (by decide : (2#64 : Word) ≠ 3#64) ((BitVec.add_right_inj j).mp h)
  obtain ⟨u,n0,c0,hn0,hc0,r0,p0,j0,m0,f0,g0⟩ := cvp2_visit_record hpc hb safe b0
  have pc0 : u.pc = pcAt 247 := by rw [p0,limit]; exact if_neg hne1
  have bu := (f0 .x15 (by decide)).trans hb
  have b1' : Low2Bounds (low2Context u) (u.getReg .x26) := by rw [cvp2_frame_context f0,j0]; exact b1
  obtain ⟨v,n1,c1,hn1,hc1,r1,p1,j1,m1,f1,g1⟩ := cvp2_visit_record pc0 bu safe b1'
  have sum2 : (j+1#64)+1#64 = j+2#64 := by rw [BitVec.add_assoc]; rfl
  have jv : v.getReg .x26 = j+2#64 := by rw [j1,j0]; exact sum2
  have pc1 : v.pc = pcAt 247 := by
    rw [p1,j0,f0 .x29 (by decide),limit]
    change (if (j+1#64)+1#64 = j+3#64 then _ else _) = _
    rw [sum2,if_neg hne2]
  have bv := (f1 .x15 (by decide)).trans bu
  have b2' : Low2Bounds (low2Context v) (v.getReg .x26) := by rw [cvp2_frame_context f1,cvp2_frame_context f0,jv]; exact b2
  obtain ⟨t,n2,c2,hn2,hc2,r2,p2,j2,m2,f2,g2⟩ := cvp2_visit_record pc1 bv safe b2'
  have sum3 : (j+2#64)+1#64 = j+3#64 := by rw [BitVec.add_assoc]; rfl
  have pc2 : t.pc = pcAt 266 := by
    rw [p2,jv,f1 .x29 (by decide),f0 .x29 (by decide),limit]
    change (if (j+2#64)+1#64 = j+3#64 then _ else _) = _
    rw [sum3,if_pos rfl]
  have jt : t.getReg .x26 = s.getReg .x29 := by rw [j2,jv,limit]; exact sum3
  refine ⟨t,n0+n1+n2,c0+c1+c2,by omega,by omega,r0.thenDo r1 |>.thenDo r2,pc2,jt,?_,?_,?_⟩
  · rw [m2,m1,m0,cvp2_frame_context f1,cvp2_frame_context f0,jv,j0]; rfl
  · exact (f0.comp f1 |>.comp f2).weaken (by decide)
  · exact g0.comp g1 |>.comp g2

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp2_three_visits
