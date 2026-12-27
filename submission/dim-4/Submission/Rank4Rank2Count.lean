import Submission.Rank4GaussCount
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ReductionStep.cvp2_optimal {k q : Nat} {v v' w : Columns4} (s : ReductionStep k v v' w 2 q) :
    ∀ a b : Int, norm4 (v' 2)≤norm4 (residual2 (v' 2) (v 0) (v 1) a b) := by
  obtain ⟨i,j,l,eq,opt,_⟩ := s.cvp
  have he : v' 2=residual2 (v 2) (v 0) (v 1) i j := by rw [eq,setColumn_same]; simp [rankResidual]
  rw [he]
  apply residual2_reduced
  intro a b; simpa [rankResidual] using opt a b 0

noncomputable def ReductionStep.iterRec {k q : Nat} {v v' w : Columns4} (s : ReductionStep k v v' w 2 q) : IterRec := by
  let u := v 0
  let z := v 1
  let x := v' 2
  have opt : ∀ a b : Int, norm4 x≤norm4 (vadd x (vadd (vsmul a u) (vsmul b z))) := by
    intro a b
    simpa [residual2,u,z,x] using s.cvp2_optimal (-a) (-b)
  have g1 : 2*|dot4 x u|≤norm4 u := by
    rw [dot4_symm x u]
    apply min1_gauss
    intro i
    simpa [residual1,vadd,vsmul] using opt (-i) 0
  have g2 : 2*|dot4 x z|≤norm4 z := by
    rw [dot4_symm x z]
    apply min1_gauss
    intro i
    simpa [residual1,vadd,vsmul] using opt 0 (-i)
  refine ⟨u,z,x,decide (norm4 z≤norm4 x),s.reduced.1,(s.reduced.2.1 (by decide)).1,(s.reduced.2.1 (by decide)).2,g1,g2,opt,?_,by exact decide_eq_true_iff⟩
  intro a b ha hb
  have h := opt a b
  have ha2 : a^2=1 := by rcases ha with rfl|rfl <;> decide
  have hb2 : b^2=1 := by rcases hb with rfl|rfl <;> decide
  have e : norm4 (vadd x (vadd (vsmul a u) (vsmul b z)))=
      norm4 x+a^2*norm4 u+b^2*norm4 z+2*a*b*dot4 u z+2*a*dot4 x u+2*b*dot4 x z := by
    simp only [norm4,dot4,vadd,vsmul]; ring
  rw [e,ha2,hb2,one_mul,one_mul] at h
  linarith

theorem sameSpan2_refl (u v : Vec4) : SameSpan2 u v u v := by
  refine ⟨1,0,0,1,by decide,?_,?_⟩ <;> simp [vadd,vsmul]

theorem sameSpan2_trans {u v a b c d : Vec4} (h : SameSpan2 u v a b) (h' : SameSpan2 a b c d) : SameSpan2 u v c d := by
  obtain ⟨i,j,k,l,det,ea,eb⟩ := h
  obtain ⟨p,q,r,s,det',ec,ed⟩ := h'
  refine ⟨p*i+q*k,p*j+q*l,r*i+s*k,r*j+s*l,?_,?_,?_⟩
  · have eq : (p*i+q*k)*(r*j+s*l)-(p*j+q*l)*(r*i+s*k)=(i*l-j*k)*(p*s-q*r) := by ring
    rw [eq]; rcases det with h|h <;> rcases det' with h'|h' <;> rw [h,h'] <;> decide
  · rw [ec,ea,eb]; simp only [vadd,vsmul]; ext <;> ring
  · rw [ed,ea,eb]; simp only [vadd,vsmul]; ext <;> ring

/-- Rank-one visits preserve the first pair lattice and monotonically
    decrease both sorted squared norms; columns beyond the pair do not change. -/
theorem ReductionStep.gauss_frame {k q : Nat} {v v' w : Columns4} (s : ReductionStep k v v' w 1 q) :
    SameSpan2 (v 0) (v 1) (w 0) (w 1) ∧ norm4 (w 0)≤norm4 (v 0) ∧ norm4 (w 1)≤norm4 (v 1) ∧
      (∀ j, 2≤j → w j=v j) := by
  obtain ⟨i,j,l,eq,opt,cap⟩ := s.cvp
  have e0 : v' 0=v 0 := s.single_update (by decide)
  have e1 : v' 1=residual1 (v 1) (v 0) i := by rw [eq,setColumn_same]; simp [rankResidual]
  have hcap : norm4 (v' 1)≤norm4 (v 1) := by simpa [e1,rankResidual] using cap
  have hs := s.sorted 0 s.rank_lt
  have eins := s.insertion
  rw [normalInsertion] at eins
  split_ifs at eins with h
  · rw [normalInsertion] at eins
    have ew := (Prod.mk.inj eins).2.symm
    have w0 : w 0=v' 1 := by rw [ew,swapColumns_left]
    have w1 : w 1=v 0 := by rw [ew,swapColumns_right,e0]
    refine ⟨?_,by rw [w0]; simpa [e0] using h.le,by rw [w1]; exact hs,?_⟩
    · refine ⟨-i,1,1,0,by ring_nf; decide,?_,?_⟩
      · rw [w0,e1]; simp only [residual1,vadd,vsmul]; ext <;> ring
      · rw [w1]; simp [vadd,vsmul]
    · intro n hn; rw [ew,swapColumns_other v' (by omega : n≠0) (by omega : n≠1)]; exact s.single_update (by omega)
  · have ew := (Prod.mk.inj eins).2.symm
    rw [ew,e0,e1]
    refine ⟨?_,le_rfl,by rw [← e1]; exact hcap,?_⟩
    · refine ⟨1,0,-i,1,by ring_nf; decide,?_,?_⟩
      · simp [vadd,vsmul]
      · simp only [residual1,vadd,vsmul]; ext <;> ring
    · intro n hn; exact s.single_update (by omega)

/-- A possibly empty chain of rank-one visits from a rank-two insertion
    to its next rank-two visit. -/
inductive GaussChain (k : Nat) : Columns4 → Nat → Columns4 → Prop where
  | done (v : Columns4) : GaussChain k v 2 v
  | step {v v' w z : Columns4} {q : Nat} : ReductionStep k v v' w 1 q → GaussChain k w q z → GaussChain k v 1 z

theorem GaussChain.frame {k : Nat} {v w : Columns4} {q : Nat} (s : GaussChain k v q w) :
    SameSpan2 (v 0) (v 1) (w 0) (w 1) ∧ norm4 (w 0)≤norm4 (v 0) ∧ norm4 (w 1)≤norm4 (v 1) ∧
    (∀ j, 2≤j → w j=v j) := by
  induction s with
  | done => exact ⟨sameSpan2_refl _ _,le_rfl,le_rfl,fun _ _ => rfl⟩
  | step h _ ih =>
    obtain ⟨sp,lo,hi,fr⟩ := h.gauss_frame
    exact ⟨sameSpan2_trans sp ih.1,ih.2.1.trans lo,ih.2.2.1.trans hi,fun j hj => (ih.2.2.2 j hj).trans (fr j hj)⟩

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.ReductionStep.iterRec
#print axioms HermiteSVP.Rank4Research.GaussChain.frame
