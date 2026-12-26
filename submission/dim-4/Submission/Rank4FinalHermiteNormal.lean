import Submission.Rank4FinalHermiteBase
namespace HermiteSVP.Rank4Research
open scoped Matrix
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def integralDual (C : Basis 4) : Basis 4 := C.adjugate.transpose

theorem integralDual_det (C : Basis 4) : (integralDual C).det=C.det^3 := by
  simp [integralDual,Matrix.det_adjugate]

theorem integralDual_dual (C : Basis 4) : integralDual (integralDual C)=C.det^2 • C := by
  unfold integralDual
  rw [←Matrix.adjugate_transpose,Matrix.transpose_transpose,Matrix.adjugate_adjugate]
  · simp
  · simp

theorem inLattice_mulVec {k : Nat} {C : Basis k} {x : Vector k} :
    InLattice C x ↔ ∃ a : Vector k, x=C.mulVec a := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,funext h⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,fun i=>rfl⟩

theorem dual_dot_dvd {C : Basis 4} {x y : Vector 4}
    (hx : InLattice (integralDual C) x) (hy : InLattice C y) :
    C.det ∣ x ⬝ᵥ y := by
  obtain ⟨a,rfl⟩ := inLattice_mulVec.mp hx
  obtain ⟨b,rfl⟩ := inLattice_mulVec.mp hy
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec]
  unfold integralDual
  rw [Matrix.transpose_transpose,Matrix.adjugate_mul,Matrix.vecMul_smul,Matrix.vecMul_one]
  refine ⟨a ⬝ᵥ b,?_⟩
  simp [dotProduct,Finset.mul_sum,mul_assoc]

theorem dot_add_smul4 (x u v : Vector 4) (q : Int) :
    x ⬝ᵥ (fun i=>u i+q*v i)=x ⬝ᵥ u+q*(x ⬝ᵥ v) := by
  simp [dotProduct,Fin.sum_univ_succ]; ring

/-- Each pair of nonzero pairings can be improved by Euclidean division.
A minimum weighted pairing objective consequently has all but its last
coordinate zero. This argument needs no primitive-completion axiom. -/
theorem exists_normal_basis (C : Basis 4) (x : Vector 4) :
    ∃ U, RelatedBasis C U ∧ ∀ j : Fin 4, j<3 → x ⬝ᵥ matCol U j=0 := by
  let f : Vector 4→Nat:=fun y=>(x ⬝ᵥ y).natAbs
  obtain ⟨U,hU,min⟩ := exists_objective_min (RelatedBasis C) (colObjective f) ⟨C,related_self C⟩
  have sort : ∀ i j : Fin 4, i<j → f (matCol U i)≤f (matCol U j) := by
    intro i j hij
    by_contra! hgt
    exact (not_lt_of_ge (min _ (hU.perm (Equiv.swap i j)))) (colObjective_swap_lt f U i j hij hgt)
  refine ⟨U,hU,?_⟩
  intro j hj
  let a := x ⬝ᵥ matCol U j
  let b := x ⬝ᵥ matCol U 3
  change a=0
  by_contra ha
  have hab : a.natAbs≤b.natAbs:=sort j 3 hj
  have hnon := Int.emod_nonneg b ha
  have hlt := Int.emod_lt b ha
  have hmod : b + -(b/a)*a=b%a := by linarith only [Int.emod_add_mul_ediv b a]
  have hlt' : f (fun r=>U r 3+-(b/a)*U r j)<f (matCol U 3) := by
    change (x ⬝ᵥ (fun r=>matCol U 3 r+-(b/a)*matCol U j r)).natAbs<b.natAbs
    rw [dot_add_smul4]
    change (b+ -(b/a)*a).natAbs<b.natAbs
    rw [hmod]
    omega
  have hne : (3:Fin 4)≠j:=Ne.symm (ne_of_lt hj)
  exact (not_lt_of_ge (min _ (hU.add hne (-(b/a))))) (colObjective_add_lt f U 3 j (-(b/a)) hlt')

/-- Orthogonal-prefix bases can undergo all CVP column operations and
permutations within the first three columns. -/
def NormalBasis (C : Basis 4) (x : Vector 4) (U : Basis 4) : Prop :=
  RelatedBasis C U ∧ ∀ j : Fin 4, j<3 → x ⬝ᵥ matCol U j=0

theorem NormalBasis.add {C U : Basis 4} {x : Vector 4} (h : NormalBasis C x U)
    {i j : Fin 4} (hi : i<3) (hj : j<3) (hne : i≠j) (q : Int) : NormalBasis C x (hColAdd U i j q) := by
  refine ⟨h.1.add hne q,?_⟩
  intro l hl
  by_cases e : l=i
  · subst l
    rw [colAdd_at]
    change x ⬝ᵥ (fun r=>matCol U i r+q*matCol U j r)=0
    rw [dot_add_smul4,h.2 i hi,h.2 j hj]; ring
  · rw [colAdd_other U q e]
    exact h.2 l hl

theorem NormalBasis.swap {C U : Basis 4} {x : Vector 4} (h : NormalBasis C x U)
    {i j : Fin 4} (hi : i<3) (hj : j<3) : NormalBasis C x (colPerm U (Equiv.swap i j)) := by
  refine ⟨h.1.perm _,?_⟩
  intro l hl
  rw [colPerm_at]
  apply h.2
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

theorem normObjective_add_eq (u v : Vector 4) (q : Int) :
    squaredNorm (fun i=>u i+q*v i)=squaredNorm u+2*q*(u ⬝ᵥ v)+q^2*squaredNorm v := by
  simp [squaredNorm,dotProduct,Fin.sum_univ_succ]; ring

theorem normal_min_gauss {C U : Basis 4} {x : Vector 4} (hU : NormalBasis C x U)
    (min : ∀ V, NormalBasis C x V → colObjective (fun y=>(squaredNorm y).toNat) U ≤
      colObjective (fun y=>(squaredNorm y).toNat) V)
    {i j : Fin 4} (hi : i<3) (hj : j<3) (hne : i≠j) :
    2*|matCol U i ⬝ᵥ matCol U j|≤squaredNorm (matCol U j) := by
  have opt (q : Int) : squaredNorm (matCol U i)≤squaredNorm (fun r=>U r i+q*U r j) := by
    by_contra! h
    have hh : (squaredNorm (fun r=>U r i+q*U r j)).toNat<(squaredNorm (matCol U i)).toNat := by
      have ha:=squaredNorm_nonneg (matCol U i)
      have hb:=squaredNorm_nonneg (fun r=>U r i+q*U r j)
      omega
    exact (not_lt_of_ge (min _ (hU.add hi hj hne q))) (colObjective_add_lt (fun y=>(squaredNorm y).toNat) U i j q hh)
  have hp := opt 1
  have hm := opt (-1)
  change squaredNorm (matCol U i)≤squaredNorm (fun r=>matCol U i r+1*matCol U j r) at hp
  change squaredNorm (matCol U i)≤squaredNorm (fun r=>matCol U i r+(-1)*matCol U j r) at hm
  rw [normObjective_add_eq] at hp hm
  rw [←abs_of_nonneg (by decide : (0:Int)≤2),←abs_mul,abs_le]
  constructor <;> linarith

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.exists_normal_basis
