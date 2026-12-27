import Submission.Rank4Cvp3VectorFull
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def visitClobber : List Reg := [.x1,.x6,.x7,.x10,.x14,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]
def visitWrites (r : Nat) : List Nat :=
  if r=1 then [72,40,48,56,64] else if r=2 then [112,80,88,96,104] else routineWrites 120

def prefixReduced (v : Columns4) (r : Nat) : Prop :=
  0<norm4 (v 0) ∧
  (2≤r → norm4 (v 0)≤norm4 (v 1) ∧ 2*|dot4 (v 0) (v 1)|≤norm4 (v 0)) ∧
  (3≤r → norm4 (v 1)≤norm4 (v 2) ∧ ∀ i j : Int, norm4 (v 2)≤norm4 (residual2 (v 2) (v 0) (v 1) i j))

def rankResidual (v : Columns4) (r : Nat) (i j k : Int) : Vec4 :=
  if r=1 then residual1 (v r) (v 0) i else
  if r=2 then residual2 (v r) (v 0) (v 1) i j else residual4 (v r) (v 0) (v 1) (v 2) i j k

def setColumn (v : Columns4) (r : Nat) (w : Vec4) : Columns4 := fun j => if j=r then w else v j
theorem setColumn_same (v : Columns4) (r : Nat) (w : Vec4) : setColumn v r w r=w := by simp [setColumn]
theorem setColumn_other (v : Columns4) {r j : Nat} (w : Vec4) (h : j≠r) : setColumn v r w j=v j := by simp [setColumn,h]

theorem visitWrites_bound {r : Nat} (hr : 0<r) (hr3 : r≤3) :
    (visitWrites r).all (fun o => decide (o<464))=true := by interval_cases r <;> decide

theorem visitWrites_other {r j a : Nat} (hr : 0<r) (hr3 : r≤3) (hj : j<4) (hne : j≠r) (ha : a≤32) :
    40*j+a∉visitWrites r := by
  interval_cases r <;> interval_cases j <;> simp [visitWrites,routineWrites,searchWrites,firstWrites,q3Writes,applyWrites] at * <;> omega

theorem visit_record_update {s t : State} {base : Word} {k r : Nat} {v : Columns4} {w : Vec4}
    (hk : k≤4) (hr : 0<r) (hrk : r<k) (rec : RecordMatches s base k v)
    (fr : MFrame s t base (visitWrites r))
    (ve : workVec t base (40*r)=w) (ne : workWord t base (40*r+32)=W64 (norm4 w))
    (bound : norm4 w≤norm4 (v r)) :
    RecordMatches t base k (setColumn v r w) := by
  intro j hj
  by_cases h : j=r
  · subst j
    rw [setColumn_same]
    exact ⟨ve,ne,bound.trans (rec r hrk).2.2⟩
  · rw [setColumn_other v w h]
    have read (a : Nat) (ha : a≤32) : workWord t base (40*j+a)=workWord s base (40*j+a) :=
      fr.read_small (by omega) (visitWrites_bound hr (by omega)) (visitWrites_other hr (by omega) (by omega) h ha)
    have h0 : workWord t base (40*j)=workWord s base (40*j) := by simpa only [Nat.add_zero] using read 0 (by decide)
    obtain ⟨vec,norm,cap⟩ := rec j hj
    refine ⟨?_,?_,cap⟩
    · unfold workVec at vec ⊢
      rw [h0,read 8 (by decide),read 16 (by decide),read 24 (by decide)]
      exact vec
    · rw [read 32 (by decide),norm]

theorem prefixReduced3 {v : Columns4} (red : prefixReduced v 3) : ReducedPrefix3 (v 0) (v 1) (v 2) :=
  prefix3_of_cvp2 red.1 (red.2.1 (by decide)).1 (red.2.2 (by decide)).1
    (red.2.1 (by decide)).2 (red.2.2 (by decide)).2

def visitBudget (r : Nat) : Nat := if r=1 then 71 else if r=2 then 242 else 1593

/-- All target dispatch and exact CVP for any active prefix rank. The
    output target is a coset minimizer, exact vector/cache records elsewhere
    remain unchanged, and the rank-three Gram cache is retained. -/
theorem target_visit {regions : MemoryRegions} {s : State} {base : Word} {k r : Nat} {v : Columns4}
    (hk : k≤4) (hr : 0<r) (hrk : r<k)
    (pc : s.pc=pcAt 37) (hb : s.getReg .x15=base)
    (h8 : s.getReg .x8=workAddr base (40*r)) (h13 : s.getReg .x13=BitVec.ofNat 64 r)
    (safe : ScratchSafe regions base) (rec : RecordMatches s base k v)
    (red : prefixReduced v r) (notUnit : norm4 (v 0)≠1) (flag : workWord s base 448=0#64) :
    ∃ t, ∃ steps cycles : Nat, ∃ i j l : Int,
      steps≤visitBudget r ∧ cycles≤visitBudget r ∧ GuardedRuns regions s t steps cycles ∧ t.pc=pcAt 95 ∧
      RecordMatches t base k (setColumn v r (rankResidual v r i j l)) ∧
      (∀ a b c : Int, norm4 (rankResidual v r i j l)≤norm4 (rankResidual v r a b c)) ∧
      norm4 (rankResidual v r i j l)≤norm4 (v r) ∧
      (r=3 → PrefixCache3 t base ∧ PrefixRegs3 t base) ∧
      RFrame s t visitClobber ∧ MFrame s t base (visitWrites r) := by
  have hr3 : r≤3 := by omega
  have v0 : workVec s base 0=v 0 := by simpa using (rec 0 (by omega)).1
  have hn0 : workWord s base 32=W64 (norm4 (workVec s base 0)) := by
    rw [v0]; exact (rec 0 (by omega)).2.1
  obtain ⟨u,c0,hc0,e0,pc0,u18,f0,m0⟩ := target_dispatch hr hr3 pc hb h13 safe
    (by rw [v0]; exact (rec 0 (by omega)).2.2) hn0
  have urec := rec.frame m0
  have ub := (f0 .x15 (by decide)).trans hb
  have u8 := (f0 .x8 (by decide)).trans h8
  have u13 := (f0 .x13 (by decide)).trans h13
  have hNon : norm4 (workVec s base 0)≠1 := by rwa [v0]
  have ff0 : RFrame s u visitClobber := f0.weaken (by decide)
  have ex (st : State) (mem : ∀ a, st.getMem a=s.getMem a) (j : Nat) (hj : j<k) :
      workVec st base (40*j)=v j := (rec.frame mem j hj).1
  interval_cases r
  · have u0 : workVec u base 0=v 0 := by simpa using ex u m0 0 (by omega)
    have u1 : workVec u base 40=v 1 := ex u m0 1 hrk
    obtain ⟨t,st,cy,i,hs,hc,e,p,keep,res,opt,bound,nn,f,m⟩ :=
      cvp1_vectors_correct (by rw [pc0,if_neg hNon,if_pos (by decide : (1:Nat)=1)]) ub u8 safe
        (by rw [u0]; exact red.1)
        (by rw [u0]; exact (rec 0 (by omega)).2.2)
        (by rw [u1]; exact (rec 1 hrk).2.2)
        (by rw [u1]; exact (urec 1 hrk).2.1)
        (by rw [u0]; simpa only [v0] using u18)
    rw [u0,u1] at res opt
    rw [u1] at bound
    have vr : workVec t base 40=rankResidual v 1 i 0 0 := by simpa [rankResidual] using res
    have m' : MFrame s t base (visitWrites 1) := (MFrame.empty m0).comp m
    have rec' := visit_record_update hk hr hrk rec m' vr (by rw [← vr]; exact nn)
      (by rw [← vr]; exact bound)
    refine ⟨t,c0+st,c0+cy,i,0,0,?_,by simp only [visitBudget, Nat.reduceEqDiff, ite_true, ite_false]; omega,e0.thenDo e,p,rec',?_,?_,?_,?_,m'⟩
    · simp only [visitBudget, Nat.reduceEqDiff, ite_true, ite_false]; omega
    · intro a b c; simpa [rankResidual,← res] using opt a
    · rw [← vr]; exact bound
    · intro h; omega
    · exact ff0.sameComp (f.weaken (by decide))
  · have u0 : workVec u base 0=v 0 := by simpa using ex u m0 0 (by omega)
    have u1 : workVec u base 40=v 1 := ex u m0 1 (by omega)
    obtain ⟨w,e1,pc1,w19,w20,w21,f1,m1⟩ := prefix2_dispatch (r:=2) (by decide) (by decide)
      (by simpa only [if_neg hNon,if_neg (by decide : (2:Nat)≠1)] using pc0) ub u13 safe
      (by rw [u1]; exact (urec 1 (by omega)).2.1)
    have m01 : ∀ a, w.getMem a=s.getMem a := fun a => (m1 a).trans (m0 a)
    have w0 : workVec w base 0=v 0 := by simpa using ex w m01 0 (by omega)
    have w1 : workVec w base 40=v 1 := ex w m01 1 (by omega)
    have w2 : workVec w base 80=v 2 := ex w m01 2 hrk
    have wr := rec.frame m01
    have ff1 : RFrame s w visitClobber := ff0.sameComp (f1.weaken (by decide))
    obtain ⟨t,st,cy,i,j,hs,hc,e,p,keep0,keep1,res,opt,bound,nn,f,m⟩ :=
      cvp2_vectors_correct (by simpa using pc1) ((f1 .x15 (by decide)).trans ub) ((f1 .x8 (by decide)).trans u8) safe
        (by rw [w0]; exact red.1)
        (by rw [w0,w1]; exact (red.2.1 (by decide)).1)
        (by rw [w0,w1]; exact (red.2.1 (by decide)).2)
        (by rw [w1]; exact (rec 1 (by omega)).2.2)
        (by rw [w2]; exact (rec 2 hrk).2.2)
        (by rw [w2]; exact (wr 2 hrk).2.1)
        (by rw [w0]; simpa only [v0] using (f1 .x18 (by decide)).trans u18) w19 w20
    rw [w0,w1,w2] at res opt
    rw [w2] at bound
    have vr : workVec t base 80=rankResidual v 2 i j 0 := by simpa [rankResidual] using res
    have m' : MFrame s t base (visitWrites 2) := (MFrame.empty m01).comp m
    have rec' := visit_record_update hk hr hrk rec m' vr (by rw [← vr]; exact nn) (by rw [← vr]; exact bound)
    refine ⟨t,c0+20+st,c0+24+cy,i,j,0,?_,by simp only [visitBudget, Nat.reduceEqDiff, ite_true, ite_false]; omega,e0.thenDo e1 |>.thenDo e,p,rec',?_,?_,?_,?_,m'⟩
    · simp only [visitBudget, Nat.reduceEqDiff, ite_true, ite_false]; omega
    · intro a b c; simpa [rankResidual,← res] using opt a b
    · rw [← vr]; exact bound
    · intro h; omega
    · exact ff1.sameComp (f.weaken (by decide))
  · have u1 : workVec u base 40=v 1 := ex u m0 1 (by omega)
    obtain ⟨w,e1,pc1,w19,w20,w21,f1,m1⟩ := prefix2_dispatch (r:=3) (by decide) (by decide)
      (by simpa only [if_neg hNon,if_neg (by decide : (3:Nat)≠1)] using pc0) ub u13 safe
      (by rw [u1]; exact (urec 1 (by omega)).2.1)
    have m01 : ∀ a, w.getMem a=s.getMem a := fun a => (m1 a).trans (m0 a)
    have w0 : workVec w base 0=v 0 := by simpa using ex w m01 0 (by omega)
    have w2 : workVec w base 80=v 2 := ex w m01 2 (by omega)
    have wr := rec.frame m01
    have ff1 : RFrame s w visitClobber := ff0.sameComp (f1.weaken (by decide))
    obtain ⟨z,e2,pc2,pr,f2,m2⟩ := prefix3_dispatch (by simpa using pc1) ((f1 .x15 (by decide)).trans ub) safe
      (by rw [w0]; simpa only [v0] using (f1 .x18 (by decide)).trans u18) w19 w21
      (by rw [w2]; exact (wr 2 (by omega)).2.1)
    have m02 : ∀ a, z.getMem a=s.getMem a := fun a => (m2 a).trans (m01 a)
    have z0 : workVec z base 0=v 0 := by simpa using ex z m02 0 (by omega)
    have z1 : workVec z base 40=v 1 := ex z m02 1 (by omega)
    have z2 : workVec z base 80=v 2 := ex z m02 2 (by omega)
    have z3 : workVec z base 120=v 3 := ex z m02 3 hrk
    have zr := rec.frame m02
    have ff2 : RFrame s z visitClobber := ff1.sameComp (f2.weaken (by decide))
    have flagz : workWord z base 448=0#64 := (m02 _).trans flag
    obtain ⟨t,st,cy,i,j,l,hs,hc,e,p,keep0,keep1,keep2,res,opt,bound,nn,cache,regs,f,m⟩ :=
      cvp3_vectors_correct_full pc2 ((ff2 .x15 (by decide)).trans hb) ((ff2 .x8 (by decide)).trans h8) safe
        (by left; rfl) pr (by rw [z0,z1,z2]; exact prefixReduced3 red)
        (by rw [z2]; exact (rec 2 (by omega)).2.2)
        (by rw [z3]; exact (rec 3 hrk).2.2.trans (by norm_num))
        (by rw [z3]; exact (zr 3 hrk).2.1)
    rw [z0,z1,z2,z3] at res opt
    rw [z3] at bound
    have vr : workVec t base 120=rankResidual v 3 i j l := by simpa [rankResidual] using res
    have m' : MFrame s t base (visitWrites 3) := (MFrame.empty m02).comp m
    have rec' := visit_record_update hk hr hrk rec m' vr (by rw [← vr]; exact nn) (by rw [← vr]; exact bound)
    refine ⟨t,c0+20+34+st,c0+24+42+cy,i,j,l,?_,by simp only [visitBudget, Nat.reduceEqDiff, ite_true, ite_false]; omega,e0.thenDo e1 |>.thenDo e2 |>.thenDo e,by simpa [flagz] using p,rec',?_,?_,?_,?_,m'⟩
    · simp only [visitBudget, Nat.reduceEqDiff, ite_true, ite_false]; omega
    · intro a b c; simpa [rankResidual,← res] using opt a b c
    · rw [← vr]; exact bound
    · intro _; exact ⟨cache,regs flagz⟩
    · exact ff2.sameComp (f.weaken (by decide))

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.target_visit
