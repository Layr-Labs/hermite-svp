import Submission.Rank4Potential
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ReductionStep.single_update {k r q : Nat} {v v' w : Columns4} (s : ReductionStep k v v' w r q) {i : Nat} (hi : i≠r) : v' i=v i := by
  obtain ⟨a,b,c,h,_,_⟩ := s.cvp
  rw [h]; exact setColumn_other _ _ hi

theorem ReductionStep.gauss_swap {k : Nat} {v v' w : Columns4} (s : ReductionStep k v v' w 1 1) :
    norm4 (v' 1)<norm4 (v 0) ∧ w 0=v' 1 ∧ w 1=v 0 ∧
      2*|dot4 (v 0) (v' 1)|≤norm4 (v 0) := by
  have h0 := s.single_update (i:=0) (by decide)
  have he := s.insertion
  rw [normalInsertion] at he
  split_ifs at he with h
  · rw [normalInsertion] at he
    have hw : w=swapColumns v' 0 := (Prod.mk.inj he).2.symm
    have e0 : w 0=v' 1 := by rw [hw]; rfl
    have e1 : w 1=v 0 := by rw [hw,swapColumns_right,h0]
    obtain ⟨i,j,l,eq,opt,_⟩ := s.cvp
    have g : v' 1=residual1 (v 1) (v 0) i := by rw [eq,setColumn_same]; simp [rankResidual]
    have minv : ∀ a : Int, norm4 (residual1 (v 1) (v 0) i) ≤ norm4 (residual1 (v 1) (v 0) a) := by
      intro a; simpa [rankResidual] using opt a 0 0
    refine ⟨by simpa [h0] using h,e0,e1,?_⟩
    rw [g]; exact min1_gauss (residual1_reduced minv)
  · have := (Prod.mk.inj he).1
    omega

/-- In a Gauss chain, a second strict exchange forces the first
    new squared norm below one third of the original first norm. -/
theorem gauss_two_sharp {u x : Vec4} {q : Int}
    (hu : 0<norm4 u) (hx : 0<norm4 x) (hshort : norm4 x<norm4 u)
    (hgauss : 2*|dot4 u x|≤norm4 u)
    (hnext : norm4 (residual1 u x q)<norm4 x) : 3*norm4 x<norm4 u := by
  let a := norm4 u
  let b := norm4 x
  let d := dot4 u x
  have hq : 2≤|q| := by
    by_contra hn
    have h1 := abs_le.mp (show |q|≤1 by omega)
    have hc : q=0 ∨ q=1 ∨ q= -1 := by omega
    rcases hc with rfl|rfl|rfl
    all_goals
      rw [residual1_cost] at hnext
      unfold low1Cost at hnext
      rw [dot4_symm x u] at hnext
      have hd := abs_le.mp (show |2*dot4 u x|≤norm4 u by simpa [abs_mul] using hgauss)
      norm_num only [zero_pow,one_pow,neg_one_sq,zero_mul,mul_zero,one_mul,mul_one,add_zero,sub_zero,mul_neg,neg_mul] at hnext
      linarith
  have h := mul_le_mul_of_nonneg_left hgauss (abs_nonneg q)
  have hcross : - |q| * a ≤ -2*q*d := by
    have h' := neg_abs_le (-2*q*d)
    rw [abs_mul,abs_mul,show |(-2:Int)|=2 by decide] at h'
    change |q| *(2* |d|)≤|q| *a at h
    nlinarith only [h,h']
  have he : norm4 (residual1 u x q)=a+q^2*b-2*q*d := by
    simp only [a,b,d,residual1,vadd,vsmul,norm4,dot4]; ring
  rw [he,← sq_abs q] at hnext
  have hmul : (|q|-1)*( (|q|+1)*b-a)<0 := by nlinarith only [hcross,hnext]
  have hneg : (|q|+1)*b<a := by
    by_contra hbad
    exact (not_lt_of_ge (mul_nonneg (by omega : 0≤|q|-1) (by omega : 0≤(|q|+1)*b-a))) hmul
  have hm := mul_le_mul_of_nonneg_right (show (3:Int)≤|q|+1 by omega) hx.le
  linarith only [hm,hneg]

theorem gauss_double_half {k : Nat} {v v' w w' z : Columns4}
    (s : ReductionStep k v v' w 1 1) (t : ReductionStep k w w' z 1 1) :
    2*prefixPot w 1≤prefixPot v 1 := by
  obtain ⟨short,w0,w1,gauss⟩ := s.gauss_swap
  obtain ⟨short',_,_,_⟩ := t.gauss_swap
  obtain ⟨i,j,l,eq,opt,cap⟩ := t.cvp
  have w'1 : w' 1=residual1 (v 0) (v' 1) i := by rw [eq,setColumn_same]; simp [rankResidual,w0,w1]
  have hn : norm4 (residual1 (v 0) (v' 1) i)<norm4 (v' 1) := by simpa [w'1,w0] using short'
  have h := gauss_two_sharp (s.positive 0 (by have := s.rank_lt; omega)) (s.postpositive 1 s.rank_lt) short gauss hn
  simp only [prefixPot,one_mul]
  have hcast := lengthN_cast w 0
  have hcast' := lengthN_cast v 0
  rw [w0] at hcast
  omega

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.gauss_double_half
