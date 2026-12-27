import Submission.Rank4FinalHermiteMordell
namespace HermiteSVP.Rank4Research
open scoped Matrix
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def colObjective2 (f : Vector 2→Nat) (U : Basis 2) : Nat :=
  2*f (matCol U 0) + f (matCol U 1)

theorem colObjective2_add_lt (f : Vector 2→Nat) (U : Basis 2) (i j : Fin 2) (a : Int)
    (h : f (fun r=>U r i+a*U r j)<f (matCol U i)) :
    colObjective2 f (hColAdd U i j a)<colObjective2 f U := by
  fin_cases i
  · change f (fun r=>U r (0:Fin 2)+a*U r j)<f (matCol U 0) at h
    change colObjective2 f (hColAdd U 0 j a)<colObjective2 f U
    unfold colObjective2
    rw [colAdd_at,colAdd_other U a (show (1:Fin 2)≠0 by decide)]
    omega
  · change f (fun r=>U r (1:Fin 2)+a*U r j)<f (matCol U 1) at h
    change colObjective2 f (hColAdd U 1 j a)<colObjective2 f U
    unfold colObjective2
    rw [colAdd_at,colAdd_other U a (show (0:Fin 2)≠1 by decide)]
    omega

theorem colObjective2_swap_lt (f : Vector 2→Nat) (U : Basis 2) (i j : Fin 2)
    (hij : i<j) (h : f (matCol U j)<f (matCol U i)) :
    colObjective2 f (colPerm U (Equiv.swap i j))<colObjective2 f U := by
  fin_cases i <;> fin_cases j <;> try contradiction
  · change f (matCol U 1)<f (matCol U 0) at h
    change colObjective2 f (colPerm U (Equiv.swap (0:Fin 2) 1))<colObjective2 f U
    simp only [colObjective2,colPerm_at]
    rw [show Equiv.swap (0:Fin 2) 1 0=1 by decide,show Equiv.swap (0:Fin 2) 1 1=0 by decide]
    omega

theorem normObjective2_add_eq (u v : Vector 2) (q : Int) :
    squaredNorm (fun i=>u i+q*v i)=squaredNorm u+2*q*(u ⬝ᵥ v)+q^2*squaredNorm v := by
  simp [squaredNorm,dotProduct,Fin.sum_univ_succ]; ring

theorem min_gauss2 {C U : Basis 2} (hU : RelatedBasis C U)
    (min : ∀ V, RelatedBasis C V → colObjective2 (fun y=>(squaredNorm y).toNat) U ≤
      colObjective2 (fun y=>(squaredNorm y).toNat) V)
    {i j : Fin 2} (hne : i≠j) :
    2*|matCol U i ⬝ᵥ matCol U j|≤squaredNorm (matCol U j) := by
  have opt (q : Int) : squaredNorm (matCol U i)≤squaredNorm (fun r=>U r i+q*U r j) := by
    by_contra! h
    have hh : (squaredNorm (fun r=>U r i+q*U r j)).toNat<(squaredNorm (matCol U i)).toNat := by
      have ha:=squaredNorm_nonneg (matCol U i)
      have hb:=squaredNorm_nonneg (fun r=>U r i+q*U r j)
      omega
    exact (not_lt_of_ge (min _ (hU.add hne q))) (colObjective2_add_lt (fun y=>(squaredNorm y).toNat) U i j q hh)
  have hp := opt 1
  have hm := opt (-1)
  change squaredNorm (matCol U i)≤squaredNorm (fun r=>matCol U i r+1*matCol U j r) at hp
  change squaredNorm (matCol U i)≤squaredNorm (fun r=>matCol U i r+(-1)*matCol U j r) at hm
  rw [normObjective2_add_eq] at hp hm
  rw [←abs_of_nonneg (by decide : (0:Int)≤2),←abs_mul,abs_le]
  constructor <;> linarith

theorem min_sorted2 {C U : Basis 2} (hU : RelatedBasis C U)
    (min : ∀ V, RelatedBasis C V → colObjective2 (fun y=>(squaredNorm y).toNat) U ≤
      colObjective2 (fun y=>(squaredNorm y).toNat) V)
    {i j : Fin 2} (hij : i<j) : squaredNorm (matCol U i)≤squaredNorm (matCol U j) := by
    by_contra! hgt
    have hh : (squaredNorm (matCol U j)).toNat<(squaredNorm (matCol U i)).toNat:=by
      have h1:=squaredNorm_nonneg (matCol U i)
      have h2:=squaredNorm_nonneg (matCol U j)
      omega
    exact (not_lt_of_ge (min _ (hU.perm (Equiv.swap i j)))) (colObjective2_swap_lt _ U i j hij hh)

def colObjective3 (f : Vector 3→Nat) (U : Basis 3) : Nat :=
  3*f (matCol U 0) + 2*f (matCol U 1) + f (matCol U 2)

theorem colObjective3_add_lt (f : Vector 3→Nat) (U : Basis 3) (i j : Fin 3) (a : Int)
    (h : f (fun r=>U r i+a*U r j)<f (matCol U i)) :
    colObjective3 f (hColAdd U i j a)<colObjective3 f U := by
  fin_cases i
  · change f (fun r=>U r (0:Fin 3)+a*U r j)<f (matCol U 0) at h
    change colObjective3 f (hColAdd U 0 j a)<colObjective3 f U
    unfold colObjective3
    rw [colAdd_at,colAdd_other U a (show (1:Fin 3)≠0 by decide),colAdd_other U a (show (2:Fin 3)≠0 by decide)]
    omega
  · change f (fun r=>U r (1:Fin 3)+a*U r j)<f (matCol U 1) at h
    change colObjective3 f (hColAdd U 1 j a)<colObjective3 f U
    unfold colObjective3
    rw [colAdd_at,colAdd_other U a (show (0:Fin 3)≠1 by decide),colAdd_other U a (show (2:Fin 3)≠1 by decide)]
    omega
  · change f (fun r=>U r (2:Fin 3)+a*U r j)<f (matCol U 2) at h
    change colObjective3 f (hColAdd U 2 j a)<colObjective3 f U
    unfold colObjective3
    rw [colAdd_at,colAdd_other U a (show (0:Fin 3)≠2 by decide),colAdd_other U a (show (1:Fin 3)≠2 by decide)]
    omega

theorem colObjective3_swap_lt (f : Vector 3→Nat) (U : Basis 3) (i j : Fin 3)
    (hij : i<j) (h : f (matCol U j)<f (matCol U i)) :
    colObjective3 f (colPerm U (Equiv.swap i j))<colObjective3 f U := by
  fin_cases i <;> fin_cases j <;> try contradiction
  · change f (matCol U 1)<f (matCol U 0) at h
    change colObjective3 f (colPerm U (Equiv.swap (0:Fin 3) 1))<colObjective3 f U
    simp only [colObjective3,colPerm_at]
    rw [show Equiv.swap (0:Fin 3) 1 0=1 by decide,show Equiv.swap (0:Fin 3) 1 1=0 by decide,show Equiv.swap (0:Fin 3) 1 2=2 by decide]
    omega
  · change f (matCol U 2)<f (matCol U 0) at h
    change colObjective3 f (colPerm U (Equiv.swap (0:Fin 3) 2))<colObjective3 f U
    simp only [colObjective3,colPerm_at]
    rw [show Equiv.swap (0:Fin 3) 2 0=2 by decide,show Equiv.swap (0:Fin 3) 2 1=1 by decide,show Equiv.swap (0:Fin 3) 2 2=0 by decide]
    omega
  · change f (matCol U 2)<f (matCol U 1) at h
    change colObjective3 f (colPerm U (Equiv.swap (1:Fin 3) 2))<colObjective3 f U
    simp only [colObjective3,colPerm_at]
    rw [show Equiv.swap (1:Fin 3) 2 0=0 by decide,show Equiv.swap (1:Fin 3) 2 1=2 by decide,show Equiv.swap (1:Fin 3) 2 2=1 by decide]
    omega

theorem normObjective3_add_eq (u v : Vector 3) (q : Int) :
    squaredNorm (fun i=>u i+q*v i)=squaredNorm u+2*q*(u ⬝ᵥ v)+q^2*squaredNorm v := by
  simp [squaredNorm,dotProduct,Fin.sum_univ_succ]; ring

theorem min_gauss3 {C U : Basis 3} (hU : RelatedBasis C U)
    (min : ∀ V, RelatedBasis C V → colObjective3 (fun y=>(squaredNorm y).toNat) U ≤
      colObjective3 (fun y=>(squaredNorm y).toNat) V)
    {i j : Fin 3} (hne : i≠j) :
    2*|matCol U i ⬝ᵥ matCol U j|≤squaredNorm (matCol U j) := by
  have opt (q : Int) : squaredNorm (matCol U i)≤squaredNorm (fun r=>U r i+q*U r j) := by
    by_contra! h
    have hh : (squaredNorm (fun r=>U r i+q*U r j)).toNat<(squaredNorm (matCol U i)).toNat := by
      have ha:=squaredNorm_nonneg (matCol U i)
      have hb:=squaredNorm_nonneg (fun r=>U r i+q*U r j)
      omega
    exact (not_lt_of_ge (min _ (hU.add hne q))) (colObjective3_add_lt (fun y=>(squaredNorm y).toNat) U i j q hh)
  have hp := opt 1
  have hm := opt (-1)
  change squaredNorm (matCol U i)≤squaredNorm (fun r=>matCol U i r+1*matCol U j r) at hp
  change squaredNorm (matCol U i)≤squaredNorm (fun r=>matCol U i r+(-1)*matCol U j r) at hm
  rw [normObjective3_add_eq] at hp hm
  rw [←abs_of_nonneg (by decide : (0:Int)≤2),←abs_mul,abs_le]
  constructor <;> linarith

theorem min_sorted3 {C U : Basis 3} (hU : RelatedBasis C U)
    (min : ∀ V, RelatedBasis C V → colObjective3 (fun y=>(squaredNorm y).toNat) U ≤
      colObjective3 (fun y=>(squaredNorm y).toNat) V)
    {i j : Fin 3} (hij : i<j) : squaredNorm (matCol U i)≤squaredNorm (matCol U j) := by
    by_contra! hgt
    have hh : (squaredNorm (matCol U j)).toNat<(squaredNorm (matCol U i)).toNat:=by
      have h1:=squaredNorm_nonneg (matCol U i)
      have h2:=squaredNorm_nonneg (matCol U j)
      omega
    exact (not_lt_of_ge (min _ (hU.perm (Equiv.swap i j)))) (colObjective3_swap_lt _ U i j hij hh)


theorem hermite2_exact {C : Basis 2} {v : Vector 2} (hc : C.det≠0)
    (hv : IsMinNorm C v) : 3*squaredNorm v^2≤4*C.det^2 := by
  obtain ⟨U,hU,min⟩:=exists_objective_min (RelatedBasis C)
    (colObjective2 (fun y=>(squaredNorm y).toNat)) ⟨C,related_self C⟩
  have hUd:=hU.det_nonzero hc
  have h0:=hv.2.2 _ (col_ne_zero hUd 0) (hU.2 0)
  have hsort:=min_sorted2 hU min (i:=0) (j:=1) (by decide)
  have hgauss:=min_gauss2 hU min (i:=1) (j:=0) (by decide)
  rw [dotProduct_comm] at hgauss
  have H := HermiteSVP.Dim3.hermite2d_bound (squaredNorm_pos (col_ne_zero hUd 0)) hsort hgauss
  have gram : squaredNorm (matCol U 0)*squaredNorm (matCol U 1)-(matCol U 0 ⬝ᵥ matCol U 1)^2=U.det^2 := by
    simp [matCol,squaredNorm,dotProduct,Fin.sum_univ_succ,Matrix.det_fin_two]; ring
  rw [gram,hU.1] at H
  have hp:=pow_le_pow_left₀ (squaredNorm_nonneg v) h0 2
  linarith only [hp,H]

theorem hermite2_min_short {C : Basis 2} {v : Vector 2} (hc : C.det≠0)
    (hv : IsMinNorm C v) : HermiteShortVector sharpA sharpB C v := by
  refine ⟨hv.1,hv.2.1,?_⟩
  apply hermiteLengthBound4_of_int (by decide) (squaredNorm_nonneg v)
  have hc' : (4:Int)*(sharpB:Int)^4≤3*(sharpA:Int)^4 := by decide
  have H:=hermite2_exact hc hv
  have H1 := mul_le_mul_of_nonneg_right H (by positivity : 0≤(sharpB:Int)^4)
  have H2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg C.det)
  norm_num only
  linarith only [H1,H2]

def gram3det3 (U : Basis 3) : Int :=
  let a:=squaredNorm (matCol U 0)
  let b:=squaredNorm (matCol U 1)
  let c:=squaredNorm (matCol U 2)
  let g12:=matCol U 0 ⬝ᵥ matCol U 1
  let g13:=matCol U 0 ⬝ᵥ matCol U 2
  let g23:=matCol U 1 ⬝ᵥ matCol U 2
  a*(b*c-g23^2)-g12*(g12*c-g23*g13)+g13*(g12*g23-b*g13)

theorem min_gram3 {C U : Basis 3}
    (hc : C.det≠0) (hU : RelatedBasis C U)
    (min : ∀ V, RelatedBasis C V → colObjective3 (fun y=>(squaredNorm y).toNat) U ≤
      colObjective3 (fun y=>(squaredNorm y).toNat) V) :
    squaredNorm (matCol U 0)*squaredNorm (matCol U 1)*squaredNorm (matCol U 2)≤2*gram3det3 U := by
  let f : Vector 3 → Nat := fun y=>(squaredNorm y).toNat
  have h12 := min_sorted3 hU min (i:=0) (j:=1) (by decide)
  have h23 := min_sorted3 hU min (i:=1) (j:=2) (by decide)
  have g12 := min_gauss3 hU min (i:=1) (j:=0) (by decide)
  have g13 := min_gauss3 hU min (i:=2) (j:=0) (by decide)
  have g23 := min_gauss3 hU min (i:=2) (j:=1) (by decide)
  rw [dotProduct_comm] at g12 g13 g23
  have hdiag : ∀ q r : Int, 0≤squaredNorm (matCol U 0)+squaredNorm (matCol U 1)+
      2*q*r*(matCol U 0 ⬝ᵥ matCol U 1)+2*q*(matCol U 0 ⬝ᵥ matCol U 2)+2*r*(matCol U 1 ⬝ᵥ matCol U 2)
      ∨ q^2≠1 ∨ r^2≠1 := by
    intro q r
    by_cases hq : q^2=1
    · by_cases hr : r^2=1
      · left
        let V := hColAdd (hColAdd U 2 0 q) 2 1 r
        have hV : RelatedBasis C V := (hU.add (i:=2) (j:=0) (by decide) q).add
          (i:=2) (j:=1) (by decide) r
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
        have h := min V hV
        unfold colObjective3 at h
        rw [h0,h1] at h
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
  unfold gram3det3
  apply HermiteSVP.Dim3.hermite3d_bound (squaredNorm_pos (col_ne_zero (hU.det_nonzero hc) 0)) h12 h23 g12 g13 g23
  intro q r hq hr
  have hq' : q^2=1 := by rcases hq with h|h <;> norm_num [h]
  have hr' : r^2=1 := by rcases hr with h|h <;> norm_num [h]
  exact (hdiag q r).resolve_right (by simp [hq',hr'])


theorem gram3det3_eq_det (U : Basis 3) : gram3det3 U=U.det^2 := by
  let G := U.transpose * U
  have hdet : G.det=U.det^2 := by simp [G,Matrix.det_mul,Matrix.det_transpose,pow_two]
  rw [←hdet,Matrix.det_fin_three]
  have Gij (i j : Fin 3) : G i j=matCol U i ⬝ᵥ matCol U j := rfl
  simp only [Gij,gram3det3]
  rw [dotProduct_comm (matCol U 2) (matCol U 1),dotProduct_comm (matCol U 2) (matCol U 0),dotProduct_comm (matCol U 1) (matCol U 0)]
  simp [dotProduct,squaredNorm,pow_two]; ring

theorem hermite3_exact {C : Basis 3} {v : Vector 3} (hc : C.det≠0)
    (hv : IsMinNorm C v) : squaredNorm v^3≤2*C.det^2 := by
  obtain ⟨U,hU,min⟩:=exists_objective_min (RelatedBasis C)
    (colObjective3 (fun y=>(squaredNorm y).toNat)) ⟨C,related_self C⟩
  have g:=min_gram3 hc hU min
  rw [gram3det3_eq_det,hU.1] at g
  have hUd:=hU.det_nonzero hc
  have h0:=hv.2.2 _ (col_ne_zero hUd 0) (hU.2 0)
  have h1:=hv.2.2 _ (col_ne_zero hUd 1) (hU.2 1)
  have h2:=hv.2.2 _ (col_ne_zero hUd 2) (hU.2 2)
  have hpos:=squaredNorm_nonneg v
  have h01:=mul_le_mul h0 h1 hpos (hpos.trans h0)
  have h012:=mul_le_mul h01 h2 hpos (mul_nonneg (hpos.trans h0) (hpos.trans h1))
  linarith only [g,h012]

theorem hermite3_min_short {C : Basis 3} {v : Vector 3} (hc : C.det≠0)
    (hv : IsMinNorm C v) : HermiteShortVector sharpA sharpB C v := by
  refine ⟨hv.1,hv.2.1,?_⟩
  apply hermiteLengthBound4_of_int (by decide) (squaredNorm_nonneg v)
  have hc' : (2:Int)*(sharpB:Int)^6≤(sharpA:Int)^6 := by decide
  have H:=hermite3_exact hc hv
  have H1 := mul_le_mul_of_nonneg_right H (by positivity : 0≤(sharpB:Int)^6)
  have H2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg C.det)
  norm_num only
  linarith only [H1,H2]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.hermite2_min_short
#print axioms HermiteSVP.Rank4Research.hermite3_min_short
