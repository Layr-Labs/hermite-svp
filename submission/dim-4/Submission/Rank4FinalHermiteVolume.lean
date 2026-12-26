import Submission.Rank4FinalHermiteNormal
namespace HermiteSVP.Rank4Research
open scoped Matrix
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def gram3det (U : Basis 4) : Int :=
  let a:=squaredNorm (matCol U 0)
  let b:=squaredNorm (matCol U 1)
  let c:=squaredNorm (matCol U 2)
  let g12:=matCol U 0 ⬝ᵥ matCol U 1
  let g13:=matCol U 0 ⬝ᵥ matCol U 2
  let g23:=matCol U 1 ⬝ᵥ matCol U 2
  a*(b*c-g23^2)-g12*(g12*c-g23*g13)+g13*(g12*g23-b*g13)

/-- Rank-three Gram inequality for a basis minimizing total weighted
norm in the orthogonal hyperplane. Uses Seeber's integer inequality. -/
theorem normal_min_gram {C U : Basis 4} {x : Vector 4}
    (hc : C.det≠0) (hU : NormalBasis C x U)
    (min : ∀ V, NormalBasis C x V → colObjective (fun y=>(squaredNorm y).toNat) U ≤
      colObjective (fun y=>(squaredNorm y).toNat) V) :
    squaredNorm (matCol U 0)*squaredNorm (matCol U 1)*squaredNorm (matCol U 2)≤2*gram3det U := by
  let f : Vector 4 → Nat := fun y=>(squaredNorm y).toNat
  have sort : ∀ i j : Fin 4, i<j → i<3 → j<3 → squaredNorm (matCol U i)≤squaredNorm (matCol U j) := by
    intro i j hij hi hj
    by_contra! hgt
    have hh : f (matCol U j)<f (matCol U i):=by
      have h1:=squaredNorm_nonneg (matCol U i)
      have h2:=squaredNorm_nonneg (matCol U j)
      dsimp [f]; omega
    exact (not_lt_of_ge (min _ (hU.swap hi hj))) (colObjective_swap_lt f U i j hij hh)
  have h12 := sort 0 1 (by decide) (by decide) (by decide)
  have h23 := sort 1 2 (by decide) (by decide) (by decide)
  have g12 := normal_min_gauss hU min (i:=1) (j:=0) (by decide) (by decide) (by decide)
  have g13 := normal_min_gauss hU min (i:=2) (j:=0) (by decide) (by decide) (by decide)
  have g23 := normal_min_gauss hU min (i:=2) (j:=1) (by decide) (by decide) (by decide)
  rw [dotProduct_comm] at g12 g13 g23
  have hdiag : ∀ q r : Int, 0≤squaredNorm (matCol U 0)+squaredNorm (matCol U 1)+
      2*q*r*(matCol U 0 ⬝ᵥ matCol U 1)+2*q*(matCol U 0 ⬝ᵥ matCol U 2)+2*r*(matCol U 1 ⬝ᵥ matCol U 2)
      ∨ q^2≠1 ∨ r^2≠1 := by
    intro q r
    by_cases hq : q^2=1
    · by_cases hr : r^2=1
      · left
        let V := hColAdd (hColAdd U 2 0 q) 2 1 r
        have hV : NormalBasis C x V := (hU.add (by decide) (by decide) (i:=2) (j:=0) (by decide) q).add
          (by decide) (by decide) (i:=2) (j:=1) (by decide) r
        have hv : matCol V 2=fun i=>U i 2+q*U i 0+r*U i 1 := by
          unfold V
          rw [colAdd_at]
          have e2 := colAdd_at U 2 0 q
          have e1 := colAdd_other U (i:=2) (j:=0) (l:=1) q (by decide)
          exact funext fun i=>by
            change matCol (hColAdd U 2 0 q) 2 i+r*matCol (hColAdd U 2 0 q) 1 i=_
            rw [e2,e1]; rfl
        have h0 : matCol V 0=matCol U 0 := by unfold V; rw [colAdd_other _ _ (by decide),colAdd_other _ _ (by decide)]
        have h1 : matCol V 1=matCol U 1 := by unfold V; rw [colAdd_other _ _ (by decide),colAdd_other _ _ (by decide)]
        have h3 : matCol V 3=matCol U 3 := by unfold V; rw [colAdd_other _ _ (by decide),colAdd_other _ _ (by decide)]
        have h := min V hV
        unfold colObjective at h
        rw [h0,h1,h3] at h
        dsimp only at h
        have hh : squaredNorm (matCol U 2)≤squaredNorm (matCol V 2) := by
          have hA:=squaredNorm_nonneg (matCol U 2)
          have hB:=squaredNorm_nonneg (matCol V 2)
          omega
        rw [hv] at hh
        have expand : squaredNorm (fun i=>U i 2+q*U i 0+r*U i 1)=
            squaredNorm (matCol U 2)+q^2*squaredNorm (matCol U 0)+r^2*squaredNorm (matCol U 1)+
              2*q*r*(matCol U 0 ⬝ᵥ matCol U 1)+2*q*(matCol U 0 ⬝ᵥ matCol U 2)+2*r*(matCol U 1 ⬝ᵥ matCol U 2) := by
          simp [matCol,squaredNorm,dotProduct,Fin.sum_univ_succ]; ring
        rw [expand,hq,hr] at hh
        omega
      · exact Or.inr (Or.inr hr)
    · exact Or.inr (Or.inl hq)
  unfold gram3det
  apply HermiteSVP.Dim3.hermite3d_bound (squaredNorm_pos (col_ne_zero (hU.1.det_nonzero hc) 0)) h12 h23 g12 g13 g23
  intro q r hq hr
  have hq' : q^2=1 := by rcases hq with h|h <;> norm_num [h]
  have hr' : r^2=1 := by rcases hr with h|h <;> norm_num [h]
  exact (hdiag q r).resolve_right (by simp [hq',hr'])

theorem gram3det_volume {U : Basis 4} {x : Vector 4}
    (h : ∀ j : Fin 4, j<3 → x ⬝ᵥ matCol U j=0) :
    (U.updateCol 3 x).det^2=gram3det U*squaredNorm x := by
  let V:=U.updateCol 3 x
  let G:=V.transpose*V
  have hdet : G.det=V.det^2 := by simp [G,Matrix.det_mul,Matrix.det_transpose,pow_two]
  change V.det^2=_
  rw [←hdet,Matrix.det_succ_column G 3,Fin.sum_univ_succ]
  have Gij (i j : Fin 4) : G i j=matCol V i ⬝ᵥ matCol V j := rfl
  have v3 : matCol V 3=x := by funext i; simp [V,matCol]
  have vnot (i : Fin 4) (hi : i≠3) : matCol V i=matCol U i := by
    funext j; simp [V,matCol,hi]
  have g03 : G 0 3=0 := by rw [Gij,v3,vnot _ (by decide),dotProduct_comm,h _ (by decide)]
  have g13 : G 1 3=0 := by rw [Gij,v3,vnot _ (by decide),dotProduct_comm,h _ (by decide)]
  have g23 : G 2 3=0 := by rw [Gij,v3,vnot _ (by decide),dotProduct_comm,h _ (by decide)]
  have g33 : G 3 3=squaredNorm x := by rw [Gij,v3]; simp [dotProduct,squaredNorm,pow_two]
  change (-1:ℤ)^3*G 0 3* _ + ((-1:ℤ)^4*G 1 3* _ + ((-1:ℤ)^5*G 2 3* _ + ((-1:ℤ)^6*G 3 3* _ + 0)))=_
  rw [g03,g13,g23,g33]
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,one_mul]
  have H : (G.submatrix (3:Fin 4).succAbove (3:Fin 4).succAbove).det=gram3det U := by
    rw [Matrix.det_fin_three]
    change G 0 0*G 1 1*G 2 2-G 0 0*G 1 2*G 2 1-G 0 1*G 1 0*G 2 2+
      G 0 1*G 1 2*G 2 0+G 0 2*G 1 0*G 2 1-G 0 2*G 1 1*G 2 0=_
    simp only [Gij,vnot _ (by decide : (0:Fin 4)≠3),vnot _ (by decide : (1:Fin 4)≠3),vnot _ (by decide : (2:Fin 4)≠3),gram3det]
    rw [dotProduct_comm (matCol U 2) (matCol U 1),dotProduct_comm (matCol U 1) (matCol U 0),dotProduct_comm (matCol U 2) (matCol U 0)]
    simp [dotProduct,squaredNorm,pow_two]
    ring
  change squaredNorm x*(G.submatrix (3:Fin 4).succAbove (3:Fin 4).succAbove).det=_
  rw [H]
  ring

theorem normal_dot_det {U : Basis 4} {x : Vector 4}
    (h : ∀ j : Fin 4, j<3 → x ⬝ᵥ matCol U j=0) :
    (U.updateCol 3 x).det*(x ⬝ᵥ matCol U 3)=U.det*squaredNorm x := by
  have eq := congrArg (fun y : Vector 4=>x ⬝ᵥ y) (Matrix.mulVec_cramer U x)
  rw [Matrix.dotProduct_mulVec] at eq
  have hu (j : Fin 4) : (x ᵥ* U) j=x ⬝ᵥ matCol U j := rfl
  change (x ᵥ* U) ⬝ᵥ U.cramer x=x ⬝ᵥ (U.det • x) at eq
  simp only [dotProduct,Fin.sum_univ_succ,hu] at eq
  have ha:=h 0 (by decide)
  have hb:=h 1 (by decide)
  have hc:=h 2 (by decide)
  change x ⬝ᵥ matCol U 0*U.cramer x 0+(x ⬝ᵥ matCol U 1*U.cramer x 1+
    (x ⬝ᵥ matCol U 2*U.cramer x 2+(x ⬝ᵥ matCol U 3*U.cramer x 3+0)))=_ at eq
  rw [ha,hb,hc,Matrix.cramer_apply] at eq
  simp only [zero_mul,zero_add,add_zero] at eq
  have rhs : x ⬝ᵥ (U.det • x)=U.det*squaredNorm x := by
    simp [dotProduct,squaredNorm,Fin.sum_univ_succ,pow_two]; ring
  -- eq's right hand side is the expanded dot product.
  have e : (x ⬝ᵥ matCol U 3)*(U.updateCol 3 x).det=x ⬝ᵥ (U.det • x) := by
    simpa [dotProduct,Fin.sum_univ_succ,Matrix.cramer_apply] using eq
  rw [rhs] at e
  linarith

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.normal_min_gram
#print axioms HermiteSVP.Rank4Research.gram3det_volume
#print axioms HermiteSVP.Rank4Research.normal_dot_det
