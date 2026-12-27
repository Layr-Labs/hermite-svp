import Submission.Rank4ReductionAbstract
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def projectVec {k : Nat} (hk4 : k≤4) (v : Vec4) : Vector k :=
  fun i => officialVec v ⟨i.val,by omega⟩

def activeBasis {k : Nat} (hk4 : k≤4) (v : Columns4) : Basis k :=
  fun i j => projectVec hk4 (v j.val) i

def PaddedColumns (k : Nat) (v : Columns4) : Prop :=
  ∀ j<k, ∀ i : Fin 4, k ≤ i.val → officialVec (v j) i=0

theorem project_vadd {k : Nat} (hk4 : k≤4) (u v : Vec4) :
    projectVec hk4 (vadd u v)=projectVec hk4 u + projectVec hk4 v := by
  ext i
  have hi : i.val<4 := by omega
  change officialVec (vadd u v) ⟨i.val,hi⟩ = officialVec u ⟨i.val,hi⟩ + officialVec v ⟨i.val,hi⟩
  generalize (⟨i.val,hi⟩ : Fin 4)=j
  fin_cases j <;> rfl

theorem project_vsmul {k : Nat} (hk4 : k≤4) (c : Int) (v : Vec4) :
    projectVec hk4 (vsmul c v)=c • projectVec hk4 v := by
  ext i
  have hi : i.val<4 := by omega
  change officialVec (vsmul c v) ⟨i.val,hi⟩ = c * officialVec v ⟨i.val,hi⟩
  generalize (⟨i.val,hi⟩ : Fin 4)=j
  fin_cases j <;> rfl

theorem official_vadd (u v : Vec4) : officialVec (vadd u v)=officialVec u+officialVec v := by
  ext i; fin_cases i <;> rfl

theorem official_vsmul (c : Int) (v : Vec4) : officialVec (vsmul c v)=c • officialVec v := by
  ext i; fin_cases i <;> rfl

theorem active_padColumn {k : Nat} (hk4 : k≤4) (B0 : Basis k) :
    activeBasis hk4 (padColumn B0)=B0 := by
  ext i j
  change officialVec (padColumn B0 j.val) ⟨i.val,by omega⟩=B0 i j
  have he : padEntry B0 i.val j.val=B0 i j := by simp [padEntry,i.isLt,j.isLt]
  have hidx : i.val<4 := by omega
  rw [← he]
  generalize he' : (⟨i.val,hidx⟩ : Fin 4)=a
  have he'' := congrArg Fin.val he'
  simp at he''
  rw [he'']
  fin_cases a <;> rfl

theorem padded_padColumn {k : Nat} (B0 : Basis k) : PaddedColumns k (padColumn B0) := by
  intro j hj i hi
  fin_cases i <;> simp [officialVec,padColumn,padEntry] at hi ⊢ <;> omega

theorem project_norm {k : Nat} (hk : 0<k) (hk4 : k≤4) (v : Vec4)
    (pad : ∀ i : Fin 4, k ≤ i.val → officialVec v i=0) :
    squaredNorm (projectVec hk4 v)=norm4 v := by
  interval_cases k
  · have e1 := pad 1 (by decide)
    have e2 := pad 2 (by decide)
    have e3 := pad 3 (by decide)
    simp [officialVec] at e1 e2 e3
    simp [projectVec,squaredNorm,officialVec,Fin.sum_univ_succ,norm4,dot4,e1,e2,e3,pow_two]
  · have e2 := pad 2 (by decide)
    have e3 := pad 3 (by decide)
    simp [officialVec] at e2 e3
    simp [projectVec,squaredNorm,officialVec,Fin.sum_univ_succ,norm4,dot4,e2,e3,pow_two]
  · have e3 := pad 3 (by decide)
    simp [officialVec] at e3
    simp [projectVec,squaredNorm,officialVec,Fin.sum_univ_succ,norm4,dot4,e3,pow_two]
    ring
  · exact official_norm v

/-- Two full-rank coordinate matrices for the same integer lattice, with
    identical absolute determinant. -/
def BasisEquivalent {k : Nat} (B0 B1 : Basis k) : Prop :=
  |B0.det|=|B1.det| ∧ ∀ x : Vector k, InLattice B0 x ↔ InLattice B1 x

theorem BasisEquivalent.refl {k : Nat} (M : Basis k) : BasisEquivalent M M :=
  ⟨rfl,fun _ => Iff.rfl⟩

theorem BasisEquivalent.trans {k : Nat} {L M N : Basis k}
    (h : BasisEquivalent L M) (h' : BasisEquivalent M N) : BasisEquivalent L N :=
  ⟨h.1.trans h'.1,fun x => (h.2 x).trans (h'.2 x)⟩

theorem basis_inclusion_matrix {k : Nat} {M N : Basis k}
    (h : ∃ U : Basis k, N=M*U) : ∀ x : Vector k, InLattice N x → InLattice M x := by
  obtain ⟨U,rfl⟩ := h
  rintro x ⟨coef,hcoef⟩
  have hx : x=(M*U).mulVec coef := funext hcoef
  refine ⟨U.mulVec coef,?_⟩
  intro j
  change x j = (M.mulVec (U.mulVec coef)) j
  rw [Matrix.mulVec_mulVec,hx]

theorem basis_equiv_matrix {k : Nat} {M N : Basis k}
    (h : ∃ U : Basis k, N=M*U) (h' : ∃ U : Basis k, M=N*U) :
    BasisEquivalent M N := by
  refine ⟨?_,fun x => ⟨basis_inclusion_matrix h' x,basis_inclusion_matrix h x⟩⟩
  obtain ⟨U,hu⟩ := h
  obtain ⟨V,hv⟩ := h'
  have e1 : |N.det|=|M.det| * |U.det| := by rw [hu,Matrix.det_mul,abs_mul]
  have e2 : |M.det|=|N.det| * |V.det| := by rw [hv,Matrix.det_mul,abs_mul]
  by_cases hz : M.det=0
  · simp [hz] at e1; simp [hz,e1]
  · have hp := abs_pos.mpr hz
    have hu1 : 0 < |U.det| := by
      by_contra hn
      have h0 := abs_nonneg U.det
      have he : |U.det|=0 := by omega
      rw [he,mul_zero] at e1
      rw [e1,zero_mul] at e2
      omega
    have hv1 : 0 < |V.det| := by
      by_contra hn
      have h0 := abs_nonneg V.det
      have he : |V.det|=0 := by omega
      rw [he,mul_zero] at e2
      omega
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ |U.det| by omega) hp.le
    have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ |V.det| by omega) (abs_nonneg N.det)
    omega

/-- Elementary column replacement with explicit inverse column operation. -/
def colAdd {k : Nat} (M : Basis k) (t j : Fin k) (c : Int) : Basis k :=
  Matrix.updateCol M t (fun i => M i t+c*M i j)

theorem colAdd_eq_mul {k : Nat} (M : Basis k) (t j : Fin k) (c : Int) :
    colAdd M t j c = M * colAdd 1 t j c := by
  unfold colAdd
  rw [Matrix.mul_updateCol]
  congr 1
  · simp
  · ext i
    change M i t+c*M i j=∑ x, M i x*((1:Basis k) x t+c*(1:Basis k) x j)
    simp only [mul_add,Finset.sum_add_distrib,Matrix.one_apply]
    rw [show (∑ x : Fin k, M i x*(if x=t then 1 else 0))=M i t by simp [mul_ite]]
    rw [show (∑ x : Fin k, M i x*(c*(if x=j then 1 else 0)))=c*M i j by simp [mul_ite,mul_ite,mul_comm]]

theorem colAdd_inverse {k : Nat} (M : Basis k) {t j : Fin k} (h : t≠j) (c : Int) :
    colAdd (colAdd M t j c) t j (-c)=M := by
  ext i l
  by_cases hl : l=t
  · subst l; simp [colAdd,Matrix.updateCol_apply,h.symm]
  · simp [colAdd,Matrix.updateCol_apply,hl]

theorem colAdd_equiv {k : Nat} (M : Basis k) {t j : Fin k} (h : t≠j) (c : Int) :
    BasisEquivalent M (colAdd M t j c) := by
  apply basis_equiv_matrix
  · exact ⟨_,colAdd_eq_mul M t j c⟩
  · refine ⟨colAdd 1 t j (-c),?_⟩
    rw [← colAdd_eq_mul,colAdd_inverse M h c]

def addColumn (v : Columns4) (r j : Nat) (c : Int) : Columns4 :=
  setColumn v r (vadd (v r) (vsmul c (v j)))

theorem active_addColumn {k r j : Nat} (hk4 : k≤4) (hr : r<k) (hj : j<k) (v : Columns4) (c : Int) :
    activeBasis hk4 (addColumn v r j c)=colAdd (activeBasis hk4 v) ⟨r,hr⟩ ⟨j,hj⟩ c := by
  ext i l
  change projectVec hk4 (addColumn v r j c l.val) i=_
  by_cases hl : l.val=r
  · have he : l=⟨r,hr⟩ := Fin.ext hl
    subst l
    simp only [addColumn,setColumn_same,project_vadd,project_vsmul]
    simp [colAdd,activeBasis,Matrix.updateCol_apply]
  · have he : l≠⟨r,hr⟩ := by intro h; exact hl (congrArg Fin.val h)
    simp [addColumn,setColumn,hl,colAdd,activeBasis,Matrix.updateCol_apply,he]

theorem addColumn_equiv {k r j : Nat} (hk4 : k≤4) (hr : r<k) (hj : j<r) (v : Columns4) (c : Int) :
    BasisEquivalent (activeBasis hk4 v) (activeBasis hk4 (addColumn v r j c)) := by
  rw [active_addColumn hk4 hr (by omega : j<k)]
  exact colAdd_equiv _ (by intro h; have hh : r=j := congrArg Fin.val h; omega) c

theorem addColumn_padded {k r j : Nat} (hr : r<k) (hj : j<r) {v : Columns4} (pad : PaddedColumns k v) (c : Int) :
    PaddedColumns k (addColumn v r j c) := by
  intro l hl i hi
  by_cases h : l=r
  · subst l
    rw [addColumn,setColumn_same,official_vadd,official_vsmul]
    simp [pad r hr i hi,pad j (by omega) i hi]
  · simpa [addColumn,setColumn,h] using pad l hl i hi

theorem perm_active {k : Nat} (hk4 : k≤4) {v w : Columns4} (perm : PermColumns k v w) :
    BasisEquivalent (activeBasis hk4 v) (activeBasis hk4 w) := by
  obtain ⟨e,he⟩ := perm
  let M := activeBasis hk4 v
  let N := activeBasis hk4 w
  have hN : N=M.submatrix id e := by
    ext i j; simp [N,M,activeBasis,he]
  change BasisEquivalent M N
  refine ⟨?_,?_⟩
  · rw [hN,Matrix.det_permute',abs_mul,abs_unit_intCast,one_mul]
  · intro x
    constructor
    · rintro ⟨coef,hc⟩
      refine ⟨fun i => coef (e i),?_⟩
      intro i
      rw [hN]
      exact (hc i).trans (Equiv.sum_comp e (fun j => M i j*coef j)).symm
    · rintro ⟨coef,hc⟩
      refine ⟨fun i => coef (e.symm i),?_⟩
      intro i
      rw [hN] at hc
      have hh := Equiv.sum_comp e (fun j => M i j*coef (e.symm j))
      simp only [Equiv.symm_apply_apply] at hh
      exact (hc i).trans hh

theorem perm_padded {k : Nat} {v w : Columns4} (perm : PermColumns k v w)
    (pad : PaddedColumns k v) : PaddedColumns k w := by
  obtain ⟨e,he⟩ := perm
  intro j hj i hi
  rw [show w j=v (e ⟨j,hj⟩).val from he ⟨j,hj⟩]
  exact pad _ (e ⟨j,hj⟩).isLt i hi

theorem active_positive {k : Nat} (hk4 : k≤4) {v : Columns4}
    (hd : (activeBasis hk4 v).det≠0) : ∀ j<k, 0<norm4 (v j) := by
  intro j hj
  by_contra hneg
  have he : norm4 (v j)=0 := by have := norm4_nonneg (v j); omega
  have hs : ∀ i : Fin 4, officialVec (v j) i=0 := by
    intro i
    have e := norm4_component_bounds (v j)
    simp only [he] at e
    fin_cases i <;> simp [officialVec] <;> nlinarith [e.1,e.2.1,e.2.2.1,e.2.2.2]
  apply hd
  apply Matrix.det_eq_zero_of_column_eq_zero ⟨j,hj⟩
  intro i
  exact hs ⟨i.val,by omega⟩

theorem residual_addColumn {r : Nat} (hr : 0<r) (hr3 : r≤3)
    (v : Columns4) (i j l : Int) :
    setColumn v r (rankResidual v r i j l) =
      if r=1 then addColumn v 1 0 (-i) else
      if r=2 then addColumn (addColumn v 2 0 (-i)) 2 1 (-j) else
      addColumn (addColumn (addColumn v 3 0 (-i)) 3 1 (-j)) 3 2 (-l) := by
  interval_cases r
  · funext n; by_cases he : n=1 <;> simp [addColumn,rankResidual,setColumn,residual1,he]
  · funext n; by_cases he : n=2 <;> simp [addColumn,rankResidual,setColumn,residual2,he] <;> try ring <;> simp
  · funext n; by_cases he : n=3 <;> simp [addColumn,rankResidual,setColumn,residual4,he] <;> try ring <;> simp

theorem cvp_active {k r : Nat} (hk4 : k≤4) (hr : 0<r) (hrk : r<k) (v : Columns4) (i j l : Int) :
    BasisEquivalent (activeBasis hk4 v) (activeBasis hk4 (setColumn v r (rankResidual v r i j l))) := by
  have hr3 : r≤3 := by omega
  rw [residual_addColumn hr hr3]
  interval_cases r <;> simp only [Nat.reduceEqDiff,ite_true,ite_false]
  · exact addColumn_equiv hk4 hrk (by decide) _ _
  · exact (addColumn_equiv hk4 hrk (by decide) _ _).trans (addColumn_equiv hk4 hrk (by decide) _ _)
  · exact ((addColumn_equiv hk4 hrk (by decide) _ _).trans (addColumn_equiv hk4 hrk (by decide) _ _)).trans (addColumn_equiv hk4 hrk (by decide) _ _)

theorem cvp_padded {k r : Nat} (hk4 : k≤4) (hr : 0<r) (hrk : r<k) {v : Columns4} (pad : PaddedColumns k v) (i j l : Int) :
    PaddedColumns k (setColumn v r (rankResidual v r i j l)) := by
  have hr3 : r≤3 := by omega
  rw [residual_addColumn hr hr3]
  interval_cases r <;> simp only [Nat.reduceEqDiff,ite_true,ite_false]
  · exact addColumn_padded hrk (by decide) pad _
  · exact addColumn_padded hrk (by decide) (addColumn_padded hrk (by decide) pad _) _
  · exact addColumn_padded hrk (by decide) (addColumn_padded hrk (by decide) (addColumn_padded hrk (by decide) pad _) _) _

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp_active
#print axioms HermiteSVP.Rank4Research.cvp_padded
