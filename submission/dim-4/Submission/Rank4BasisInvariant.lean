import Submission.Rank4VectorLow
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- Exact coset minima are invariant under changing the representative. -/
theorem residual1_reduced {u w : Vec4} {i : Int}
    (h : ∀ a : Int, norm4 (residual1 w u i)≤norm4 (residual1 w u a)) :
    ∀ a : Int, norm4 (residual1 w u i)≤norm4 (residual1 (residual1 w u i) u a) := by
  intro a
  have he : residual1 (residual1 w u i) u a=residual1 w u (i+a) := by
    simp only [residual1,vadd,vsmul]; ext <;> ring
  rw [he]
  exact h _

theorem residual2_reduced {u v w : Vec4} {i j : Int}
    (h : ∀ a b : Int, norm4 (residual2 w u v i j)≤norm4 (residual2 w u v a b)) :
    ∀ a b : Int, norm4 (residual2 w u v i j)≤norm4 (residual2 (residual2 w u v i j) u v a b) := by
  intro a b
  have he : residual2 (residual2 w u v i j) u v a b=residual2 w u v (i+a) (j+b) := by
    simp only [residual2,vadd,vsmul]; ext <;> ring
  rw [he]
  exact h _ _

theorem residual3_reduced {u v z w : Vec4} {i j k : Int}
    (h : ∀ a b c : Int, norm4 (residual4 w u v z i j k)≤norm4 (residual4 w u v z a b c)) :
    ∀ a b c : Int, norm4 (residual4 w u v z i j k)≤norm4 (residual4 (residual4 w u v z i j k) u v z a b c) := by
  intro a b c
  have he : residual4 (residual4 w u v z i j k) u v z a b c=residual4 w u v z (i+a) (j+b) (k+c) := by
    simp only [residual4,vadd,vsmul]; ext <;> ring
  rw [he]
  exact h _ _ _

/-- Exact one-dimensional closest-vector reduction implies the Gauss
    inner-product inequality, by comparing against both unit shifts. -/
theorem min1_gauss {u w : Vec4}
    (h : ∀ a : Int, norm4 w≤norm4 (residual1 w u a)) :
    2*|dot4 u w|≤norm4 u := by
  have h1 := h 1
  have hm := h (-1)
  rw [residual1_cost] at h1 hm
  unfold low1Cost at h1 hm
  have hh : -norm4 u≤2*dot4 u w ∧ 2*dot4 u w≤norm4 u := by constructor <;> nlinarith only [h1,hm]
  rw [← abs_of_nonneg (by norm_num : (0:Int)≤2),← abs_mul]
  exact abs_le.mpr ⟨by linarith [hh.1],hh.2⟩

/-- A completed sorted CVP2 visit establishes precisely the greedy-prefix
    hypothesis consumed by CVP3, including exact reduction of vector 3. -/
theorem prefix3_of_cvp2 {u v z : Vec4}
    (pos : 0<norm4 u) (sorted12 : norm4 u≤norm4 v) (sorted23 : norm4 v≤norm4 z)
    (gauss : 2*|dot4 u v|≤norm4 u)
    (red : ∀ i j : Int, norm4 z≤norm4 (residual2 z u v i j)) :
    ReducedPrefix3 u v z := by
  refine ⟨pos,sorted12,sorted23,gauss,?_⟩
  intro i j
  have eq : residual4 z u v z i j 0=residual2 z u v i j := by simp [residual4,residual2,vadd,vsmul]
  rw [eq]
  exact red i j

/-- Exact integral combination of four columns. -/
def comb4 (u v z w : Vec4) (a b c d : Int) : Vec4 :=
  vadd (vsmul a u) (vadd (vsmul b v) (vadd (vsmul c z) (vsmul d w)))

def Lattice4 (u v z w x : Vec4) : Prop :=
  ∃ a b c d : Int, x=comb4 u v z w a b c d

def SameLattice4 (u v z w u' v' z' w' : Vec4) : Prop :=
  ∀ x : Vec4, Lattice4 u v z w x ↔ Lattice4 u' v' z' w' x

theorem cvp1_lattice (u v z w : Vec4) (i : Int) :
    SameLattice4 u v z w u (residual1 v u i) z w := by
  intro x
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨a+b*i,b,c,d,?_⟩
    simp only [comb4,residual1,vadd,vsmul]; ext <;> ring
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨a-b*i,b,c,d,?_⟩
    simp only [comb4,residual1,vadd,vsmul]; ext <;> ring

theorem cvp2_lattice (u v z w : Vec4) (i j : Int) :
    SameLattice4 u v z w u v (residual2 z u v i j) w := by
  intro x
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨a+c*i,b+c*j,c,d,?_⟩
    simp only [comb4,residual2,vadd,vsmul]; ext <;> ring
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨a-c*i,b-c*j,c,d,?_⟩
    simp only [comb4,residual2,vadd,vsmul]; ext <;> ring

theorem cvp3_lattice (u v z w : Vec4) (i j k : Int) :
    SameLattice4 u v z w u v z (residual4 w u v z i j k) := by
  intro x
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨a+d*i,b+d*j,c+d*k,d,?_⟩
    simp only [comb4,residual4,vadd,vsmul]; ext <;> ring
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨a-d*i,b-d*j,c-d*k,d,?_⟩
    simp only [comb4,residual4,vadd,vsmul]; ext <;> ring

theorem swap01_lattice (u v z w : Vec4) : SameLattice4 u v z w v u z w := by
  intro x
  constructor <;> rintro ⟨a,b,c,d,rfl⟩ <;> refine ⟨b,a,c,d,?_⟩ <;>
    simp only [comb4,vadd,vsmul] <;> ext <;> ring

theorem swap12_lattice (u v z w : Vec4) : SameLattice4 u v z w u z v w := by
  intro x
  constructor <;> rintro ⟨a,b,c,d,rfl⟩ <;> refine ⟨a,c,b,d,?_⟩ <;>
    simp only [comb4,vadd,vsmul] <;> ext <;> ring

theorem swap23_lattice (u v z w : Vec4) : SameLattice4 u v z w u v w z := by
  intro x
  constructor <;> rintro ⟨a,b,c,d,rfl⟩ <;> refine ⟨a,b,d,c,?_⟩ <;>
    simp only [comb4,vadd,vsmul] <;> ext <;> ring

/-- Identification with the official challenge's dimension-four vector. -/
def officialVec (u : Vec4) : Vector 4 := ![u.1,u.2.1,u.2.2.1,u.2.2.2]
def officialBasis (u v z w : Vec4) : Basis 4 := fun row col =>
  (![officialVec u,officialVec v,officialVec z,officialVec w] : Fin 4 → Vector 4) col row

theorem official_norm (u : Vec4) : squaredNorm (officialVec u)=norm4 u := by
  unfold squaredNorm officialVec
  simp [Fin.sum_univ_succ,norm4,dot4]
  ring

theorem official_lattice (u v z w x : Vec4) :
    InLattice (officialBasis u v z w) (officialVec x) ↔ Lattice4 u v z w x := by
  constructor
  · rintro ⟨coeff,h⟩
    refine ⟨coeff 0,coeff 1,coeff 2,coeff 3,?_⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [Fin.sum_univ_succ,officialVec,officialBasis] at h0 h1 h2 h3
    simp only [comb4,vadd,vsmul]
    ext <;> first | linarith only [h0] | linarith only [h1] | linarith only [h2] | linarith only [h3]
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨![a,b,c,d],?_⟩
    intro i
    fin_cases i <;> simp [Fin.sum_univ_succ,officialVec,officialBasis,comb4,vadd,vsmul] <;> ring

/-- Lattice preservation across every elementary CVP update and adjacent
    basis swap transfers to the official InLattice predicate. -/
theorem SameLattice4.official {u v z w u' v' z' w' : Vec4}
    (h : SameLattice4 u v z w u' v' z' w') (x : Vec4) :
    InLattice (officialBasis u v z w) (officialVec x) ↔
      InLattice (officialBasis u' v' z' w') (officialVec x) := by
  rw [official_lattice,official_lattice]
  exact h x

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.prefix3_of_cvp2
#print axioms HermiteSVP.Rank4Research.SameLattice4.official
