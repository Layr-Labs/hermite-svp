import Submission.Rank4FinalMathMinimum
import Submission.Rank4OutputK1
import Mathlib.LinearAlgebra.Matrix.Adjugate
namespace HermiteSVP.Rank4Research
open scoped Matrix
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- A nonzero lattice vector attaining the minimum squared norm. -/
def IsMinNorm {k : Nat} (C : Basis k) (v : Vector k) : Prop :=
  v≠0 ∧ InLattice C v ∧ ∀ x : Vector k, x≠0 → InLattice C x → squaredNorm v≤squaredNorm x

def matCol {k : Nat} (C : Basis k) (j : Fin k) : Vector k := fun i=>C i j

theorem col_in_lattice {k : Nat} (C : Basis k) (j : Fin k) : InLattice C (matCol C j) := by
  refine ⟨Pi.single j 1,?_⟩
  intro i
  simp [matCol,dotProduct,Pi.single_apply,Finset.mul_sum,Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem col_ne_zero {k : Nat} {C : Basis k} (h : C.det≠0) (j : Fin k) : matCol C j≠0 := by
  intro e
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero j (fun i=>congrFun e i)

theorem squaredNorm_nonneg {k : Nat} (x : Vector k) : 0≤squaredNorm x := by
  exact Finset.sum_nonneg fun i _=>sq_nonneg (x i)

theorem squaredNorm_pos {k : Nat} {x : Vector k} (h : x≠0) : 0<squaredNorm x := by
  have hn := squaredNorm_nonneg x
  by_contra! hh
  have H : squaredNorm x=0:=le_antisymm hh hn
  apply h
  funext i
  have hi : x i ^ 2≤squaredNorm x := by
    exact Finset.single_le_sum (f:=fun i=>x i^2) (fun j _=>sq_nonneg _) (Finset.mem_univ _)
  rw [H] at hi
  change x i=0
  nlinarith only [hi]

theorem exists_min_norm {k : Nat} (hk : 0<k) (C : Basis k) (h : C.det≠0) :
    ∃ x : Vector k, IsMinNorm C x := by
  classical
  let P : Nat→Prop := fun n=>∃ x : Vector k, x≠0 ∧ InLattice C x ∧ (squaredNorm x).toNat=n
  let j : Fin k:=⟨0,hk⟩
  have he : ∃ n, P n := ⟨_,matCol C j,col_ne_zero h j,col_in_lattice C j,rfl⟩
  obtain ⟨x,hx,hl,eq⟩ := Nat.find_spec he
  refine ⟨x,hx,hl,?_⟩
  intro y hy hyl
  have hm := Nat.find_min' he (show P (squaredNorm y).toNat from ⟨y,hy,hyl,rfl⟩)
  rw [←eq] at hm
  have hx0:=squaredNorm_nonneg x
  have hy0:=squaredNorm_nonneg y
  omega

theorem lattice_add_smul {k : Nat} {C : Basis k} {x y : Vector k} (hx : InLattice C x) (hy : InLattice C y) (c : Int) :
    InLattice C (fun i=>x i+c*y i) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨fun j=>a j+c*b j,?_⟩
  intro i
  change x i+c*y i=∑ j, C i j*(a j+c*b j)
  rw [ha i,hb i]
  simp_rw [mul_add,mul_left_comm (C i _),Finset.sum_add_distrib,←Finset.mul_sum]

/-- Auxiliary bases need only retain full volume and have columns in
the original lattice. This invariant is preserved by column operations. -/
def RelatedBasis {k : Nat} (C U : Basis k) : Prop :=
  U.det^2=C.det^2 ∧ ∀ i, InLattice C (matCol U i)

theorem related_self {k : Nat} (C : Basis k) : RelatedBasis C C :=
  ⟨rfl,col_in_lattice C⟩

theorem RelatedBasis.det_nonzero {k : Nat} {C U : Basis k} (h : RelatedBasis C U) (hc : C.det≠0) : U.det≠0 := by
  intro hu
  have H:=h.1
  rw [hu] at H
  simp at H
  exact hc (eq_zero_of_pow_eq_zero H.symm)

def hColAdd {k : Nat} (U : Basis k) (i j : Fin k) (a : Int) : Basis k :=
  U.updateCol i (fun r=>U r i+a*U r j)

theorem colAdd_at {k : Nat} (U : Basis k) (i j : Fin k) (a : Int) :
    matCol (hColAdd U i j a) i=fun r=>U r i+a*U r j := by
  funext r
  simp [matCol,hColAdd]
theorem colAdd_other {k : Nat} (U : Basis k) {i j l : Fin k} (a : Int) (h : l≠i) :
    matCol (hColAdd U i j a) l=matCol U l := by
  funext r
  simp [matCol,hColAdd,Matrix.updateCol_apply,h]

theorem RelatedBasis.add {k : Nat} {C U : Basis k} (h : RelatedBasis C U) {i j : Fin k} (hn : i≠j) (a : Int) :
    RelatedBasis C (hColAdd U i j a) := by
  refine ⟨?_,?_⟩
  · have H := Matrix.det_updateCol_add_smul_self U hn a
    change (hColAdd U i j a).det=U.det at H
    rw [H,h.1]
  · intro l
    by_cases hl : l=i
    · subst l; rw [colAdd_at]
      exact lattice_add_smul (h.2 i) (h.2 j) a
    · rw [colAdd_other U a hl]
      exact h.2 l

def colPerm {k : Nat} (U : Basis k) (e : Equiv.Perm (Fin k)) : Basis k :=
  U.submatrix id e

theorem colPerm_at {k : Nat} (U : Basis k) (e : Equiv.Perm (Fin k)) (i : Fin k) :
    matCol (colPerm U e) i=matCol U (e i) := rfl

theorem RelatedBasis.perm {k : Nat} {C U : Basis k} (h : RelatedBasis C U) (e : Equiv.Perm (Fin k)) :
    RelatedBasis C (colPerm U e) := by
  refine ⟨?_,fun i=>h.2 (e i)⟩
  have H := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl (Fin k)) e U
  change |(colPerm U e).det|=|U.det| at H
  rw [←sq_abs (colPerm U e).det,H,sq_abs,h.1]

/-- Existence of an auxiliary basis minimizing any natural-valued objective
 over a nonempty collection. -/
theorem exists_objective_min {k : Nat} (P : Basis k→Prop) (f : Basis k→Nat)
    (hex : ∃ U, P U) :
    ∃ U, P U ∧ ∀ V, P V → f U≤f V := by
  classical
  let Q : Nat→Prop:=fun n=>∃ U, P U ∧ f U=n
  obtain ⟨V,hV⟩:=hex
  have ex : ∃ n,Q n:=⟨_,V,hV,rfl⟩
  obtain ⟨U,hU,eq⟩:=Nat.find_spec ex
  exact ⟨U,hU,fun V hV=>eq.trans_le (Nat.find_min' ex (show Q (f V) from ⟨V,hV,rfl⟩))⟩

def colObjective (f : Vector 4→Nat) (U : Basis 4) : Nat :=
  4*f (matCol U 0)+3*f (matCol U 1)+2*f (matCol U 2)+f (matCol U 3)

theorem colObjective_add_lt (f : Vector 4→Nat) (U : Basis 4) (i j : Fin 4) (a : Int)
    (h : f (fun r=>U r i+a*U r j)<f (matCol U i)) :
    colObjective f (hColAdd U i j a)<colObjective f U := by
  fin_cases i
  · change f (fun r=>U r (0:Fin 4)+a*U r j)<f (matCol U 0) at h
    change colObjective f (hColAdd U 0 j a)<colObjective f U
    unfold colObjective
    rw [colAdd_at,colAdd_other U a (show (1:Fin 4)≠0 by decide),colAdd_other U a (show (2:Fin 4)≠0 by decide),colAdd_other U a (show (3:Fin 4)≠0 by decide)]
    omega
  · change f (fun r=>U r (1:Fin 4)+a*U r j)<f (matCol U 1) at h
    change colObjective f (hColAdd U 1 j a)<colObjective f U
    unfold colObjective
    rw [colAdd_at,colAdd_other U a (show (0:Fin 4)≠1 by decide),colAdd_other U a (show (2:Fin 4)≠1 by decide),colAdd_other U a (show (3:Fin 4)≠1 by decide)]
    omega
  · change f (fun r=>U r (2:Fin 4)+a*U r j)<f (matCol U 2) at h
    change colObjective f (hColAdd U 2 j a)<colObjective f U
    unfold colObjective
    rw [colAdd_at,colAdd_other U a (show (0:Fin 4)≠2 by decide),colAdd_other U a (show (1:Fin 4)≠2 by decide),colAdd_other U a (show (3:Fin 4)≠2 by decide)]
    omega
  · change f (fun r=>U r (3:Fin 4)+a*U r j)<f (matCol U 3) at h
    change colObjective f (hColAdd U 3 j a)<colObjective f U
    unfold colObjective
    rw [colAdd_at,colAdd_other U a (show (0:Fin 4)≠3 by decide),colAdd_other U a (show (1:Fin 4)≠3 by decide),colAdd_other U a (show (2:Fin 4)≠3 by decide)]
    omega

theorem colObjective_swap_lt (f : Vector 4→Nat) (U : Basis 4) (i j : Fin 4)
    (hij : i<j) (h : f (matCol U j)<f (matCol U i)) :
    colObjective f (colPerm U (Equiv.swap i j))<colObjective f U := by
  fin_cases i <;> fin_cases j <;> try contradiction
  · change f (matCol U 1)<f (matCol U 0) at h
    change colObjective f (colPerm U (Equiv.swap (0:Fin 4) 1))<colObjective f U
    simp only [colObjective,colPerm_at]
    rw [show Equiv.swap (0:Fin 4) 1 0=1 by decide,show Equiv.swap (0:Fin 4) 1 1=0 by decide,show Equiv.swap (0:Fin 4) 1 2=2 by decide,show Equiv.swap (0:Fin 4) 1 3=3 by decide]
    omega
  · change f (matCol U 2)<f (matCol U 0) at h
    change colObjective f (colPerm U (Equiv.swap (0:Fin 4) 2))<colObjective f U
    simp only [colObjective,colPerm_at]
    rw [show Equiv.swap (0:Fin 4) 2 0=2 by decide,show Equiv.swap (0:Fin 4) 2 1=1 by decide,show Equiv.swap (0:Fin 4) 2 2=0 by decide,show Equiv.swap (0:Fin 4) 2 3=3 by decide]
    omega
  · change f (matCol U 3)<f (matCol U 0) at h
    change colObjective f (colPerm U (Equiv.swap (0:Fin 4) 3))<colObjective f U
    simp only [colObjective,colPerm_at]
    rw [show Equiv.swap (0:Fin 4) 3 0=3 by decide,show Equiv.swap (0:Fin 4) 3 1=1 by decide,show Equiv.swap (0:Fin 4) 3 2=2 by decide,show Equiv.swap (0:Fin 4) 3 3=0 by decide]
    omega
  · change f (matCol U 2)<f (matCol U 1) at h
    change colObjective f (colPerm U (Equiv.swap (1:Fin 4) 2))<colObjective f U
    simp only [colObjective,colPerm_at]
    rw [show Equiv.swap (1:Fin 4) 2 0=0 by decide,show Equiv.swap (1:Fin 4) 2 1=2 by decide,show Equiv.swap (1:Fin 4) 2 2=1 by decide,show Equiv.swap (1:Fin 4) 2 3=3 by decide]
    omega
  · change f (matCol U 3)<f (matCol U 1) at h
    change colObjective f (colPerm U (Equiv.swap (1:Fin 4) 3))<colObjective f U
    simp only [colObjective,colPerm_at]
    rw [show Equiv.swap (1:Fin 4) 3 0=0 by decide,show Equiv.swap (1:Fin 4) 3 1=3 by decide,show Equiv.swap (1:Fin 4) 3 2=2 by decide,show Equiv.swap (1:Fin 4) 3 3=1 by decide]
    omega
  · change f (matCol U 3)<f (matCol U 2) at h
    change colObjective f (colPerm U (Equiv.swap (2:Fin 4) 3))<colObjective f U
    simp only [colObjective,colPerm_at]
    rw [show Equiv.swap (2:Fin 4) 3 0=0 by decide,show Equiv.swap (2:Fin 4) 3 1=1 by decide,show Equiv.swap (2:Fin 4) 3 2=3 by decide,show Equiv.swap (2:Fin 4) 3 3=2 by decide]
    omega

end HermiteSVP.Rank4Research
