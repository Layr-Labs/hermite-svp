import Submission.Rank4Rank2Count
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ReductionStep.rank2_continues {k q : Nat} {v v' w : Columns4} (s : ReductionStep k v v' w 2 q) (hq : q≤2) :
    norm4 (v' 2)<norm4 (v 1) ∧ w 2=v 1 ∧
    SameSpan2 (v 0) (v' 2) (w 0) (w 1) ∧
    norm4 (w 0)=min (norm4 (v 0)) (norm4 (v' 2)) ∧
    norm4 (w 1)=max (norm4 (v 0)) (norm4 (v' 2)) ∧
    (norm4 (v 0)≤norm4 (v' 2) → q=2 ∧ w 0=v 0 ∧ w 1=v' 2) := by
  have e0 : v' 0=v 0 := s.single_update (by decide)
  have e1 : v' 1=v 1 := s.single_update (by decide)
  have eq := s.insertion
  rw [normalInsertion] at eq
  split_ifs at eq with h
  · have hshort : norm4 (v' 2)<norm4 (v 1) := by rwa [e1] at h
    rw [normalInsertion] at eq
    have a0 : swapColumns v' 1 0=v 0 := e0
    have a1 : swapColumns v' 1 1=v' 2 := rfl
    have a2 : swapColumns v' 1 2=v 1 := e1
    split_ifs at eq with h'
    · rw [normalInsertion] at eq
      have hw := (Prod.mk.inj eq).2.symm
      have w0 : w 0=v' 2 := by rw [hw,swapColumns_left,a1]
      have w1 : w 1=v 0 := by rw [hw,swapColumns_right,a0]
      have w2 : w 2=v 1 := by rw [hw,swapColumns_other _ (by decide : (2:Nat)≠0) (by decide : (2:Nat)≠1),a2]
      have hh : norm4 (v' 2)<norm4 (v 0) := by rwa [a1,a0] at h'
      refine ⟨hshort,w2,?_,by rw [w0,min_eq_right hh.le],by rw [w1,max_eq_left hh.le],by omega⟩
      refine ⟨0,1,1,0,by decide,?_,?_⟩ <;> simp [vadd,vsmul,w0,w1]
    · have hqeq : q=2 := by have := (Prod.mk.inj eq).1; have := s.next_pos; omega
      have hw := (Prod.mk.inj eq).2.symm
      have hh : norm4 (v 0)≤norm4 (v' 2) := by rw [a1,a0] at h'; omega
      refine ⟨hshort,by rw [hw,a2],?_,by rw [hw,a0,min_eq_left hh],by rw [hw,a1,max_eq_right hh],fun _ => ⟨hqeq,by rw [hw,a0],by rw [hw,a1]⟩⟩
      rw [hw,a0,a1]; exact sameSpan2_refl _ _
  · have := (Prod.mk.inj eq).1
    omega

theorem GaussChain.start_two {k : Nat} {v w : Columns4} (h : GaussChain k v 2 w) : w=v := by cases h; rfl

theorem GaussChain.q_le_two {k q : Nat} {v w : Columns4} (h : GaussChain k v q w) : q≤2 := by cases h <;> decide

theorem rank2_validNext {k q q' : Nat} {v v' w z z' t : Columns4}
    (s : ReductionStep k v v' w 2 q) (chain : GaussChain k w q z) (s' : ReductionStep k z z' t 2 q') :
    ValidNext s.iterRec s'.iterRec := by
  obtain ⟨short,w2,span,lo,hi,branch⟩ := s.rank2_continues chain.q_le_two
  obtain ⟨span',lo',hi',frame⟩ := chain.frame
  have e2 : z 2=v 1 := (frame 2 (by decide)).trans w2
  have nt : s.iterRec.terminated=false := by
    change decide (norm4 (v 1)≤norm4 (v' 2))=false
    apply decide_eq_false; omega
  refine ⟨nt,sameSpan2_trans span span',?_,?_,?_,?_⟩
  · obtain ⟨a,b,c,he,opt,cap⟩ := s'.cvp
    refine ⟨-a,-b,?_⟩
    change z' 2=vadd (v 1) (vadd (vsmul (-a) (z 0)) (vsmul (-b) (z 1)))
    rw [he,setColumn_same]
    simp [rankResidual,residual2,e2]
  · change norm4 (z 0)≤min (norm4 (v 0)) (norm4 (v' 2)); exact lo'.trans_eq lo
  · change norm4 (z 1)≤max (norm4 (v 0)) (norm4 (v' 2)); exact hi'.trans_eq hi
  · intro h
    change norm4 (v 0)≤norm4 (v' 2) at h
    obtain ⟨hq,w0,w1⟩ := branch h
    subst q
    have eq := chain.start_two
    subst z
    exact ⟨w0,w1⟩

/-- The published two-successor contraction is now instantiated on
    the actual CVP and insertion operations of the rank-four program. -/
theorem rank2_three_half {k q q' q'' : Nat} {v v' w z z' t a a' b : Columns4}
    (s : ReductionStep k v v' w 2 q) (g : GaussChain k w q z)
    (t' : ReductionStep k z z' t 2 q') (g' : GaussChain k t q' a)
    (u : ReductionStep k a a' b 2 q'') (hq : q''≤2) : 2*prefixPot a 2≤prefixPot v 2 := by
  have tr1 := rank2_validNext s g t'
  have tr2 := rank2_validNext t' g' u
  have last : u.iterRec.terminated=false := by
    change decide (norm4 (a 1)≤norm4 (a' 2))=false
    have hh := (u.rank2_continues hq).1
    exact decide_eq_false (by omega)
  have half := two_step_product tr1 tr2 last
  change 2*(norm4 (a 0)*norm4 (a 1))<norm4 (v 0)*norm4 (v 1) at half
  simp only [prefixPot,one_mul]
  have ep : (lengthN a 0 : Int)=norm4 (a 0) := lengthN_cast _ _
  have eq : (lengthN a 1 : Int)=norm4 (a 1) := lengthN_cast _ _
  have er : (lengthN v 0 : Int)=norm4 (v 0) := lengthN_cast _ _
  have es : (lengthN v 1 : Int)=norm4 (v 1) := lengthN_cast _ _
  exact_mod_cast (show (2:Int)*((lengthN a 0: Int)*(lengthN a 1: Int))≤(lengthN v 0: Int)*(lengthN v 1: Int) by rw [ep,eq,er,es]; nlinarith only [half])

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.rank2_three_half
