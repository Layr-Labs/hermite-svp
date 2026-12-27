import Submission.Rank4VectorMath
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- Sorted, positively normed prefix with Gauss reduction in its first
    pair and exact closest-vector reduction of its third vector. -/
structure ReducedPrefix3 (u v z : Vec4) : Prop where
  positive : 0<norm4 u
  sorted12 : norm4 u≤norm4 v
  sorted23 : norm4 v≤norm4 z
  gauss : 2*|dot4 u v|≤norm4 u
  closest : ∀ i j : Int, norm4 z≤norm4 (residual4 z u v z i j 0)

/-- The squared length of the orthogonal projection of the third basis
    vector is bounded below using a two-coordinate nearest-plane choice. -/
theorem greedy_covering_scalar {a c b g f h : Int}
    (ha : 0<a) (hac : a≤c) (hg : 2*|g|≤a)
    (closest : ∀ i j : Int, b≤cvpCost3 b a c b g f h f h b i j 0) :
    let p := gramTri (a:ℚ) c b g f h 0 0 0
    (b:ℚ)-(p.d1+p.d2)/4≤p.d3 := by
  dsimp only
  let d := (c:ℚ)-(g:ℚ)^2/a
  let m := (h:ℚ)-(g:ℚ)*f/a
  have ha' : 0<(a:ℚ) := by exact_mod_cast ha
  have hd : 0<d := (gauss_d2 ha hac hg).1
  let j := nearestRat (m/d)
  let i := nearestRat ((f:ℚ)/a-(g:ℚ)/a*(j:ℚ))
  have e1 := nearestRat_error ((f:ℚ)/a-(g:ℚ)/a*(j:ℚ))
  change |(i:ℚ)-((f:ℚ)/a-(g:ℚ)/a*(j:ℚ))|≤1/2 at e1
  have e2 := nearestRat_error (m/d)
  change |(j:ℚ)-m/d|≤1/2 at e2
  have h1 := mul_le_mul_of_nonneg_left (err_sq_quarter e1) ha'.le
  have h2 := mul_le_mul_of_nonneg_left (err_sq_quarter e2) hd.le
  have hc : (b:ℚ)≤(cvpCost3 b a c b g f h f h b i j 0:ℚ) := by exact_mod_cast closest i j
  have eq : (cvpCost3 b a c b g f h f h b i j 0:ℚ)=
      (b:ℚ)-(f:ℚ)^2/a-m^2/d+(a:ℚ)*((i:ℚ)-((f:ℚ)/a-(g:ℚ)/a*(j:ℚ)))^2+d*((j:ℚ)-m/d)^2 := by
    push_cast [cvpCost3]
    have Hd : (c:ℚ)-(g:ℚ)^2/a≠0 := hd.ne'
    have HD : (a:ℚ)*(c:ℚ)-(g:ℚ)^2≠0 := by
      intro hh
      apply Hd
      field_simp [ha'.ne']
      linarith
    dsimp [d,m]
    field_simp [ha'.ne',Hd,HD]
    <;> ring
  rw [eq] at hc
  change (b:ℚ)-((a:ℚ)+d)/4≤(b:ℚ)-(f:ℚ)^2/a-m^2/d
  linarith only [hc,h1,h2]

def vectorGram (u v z w : Vec4) : TriGram :=
  gramTri (norm4 u) (norm4 v) (norm4 z) (dot4 u v) (dot4 u z) (dot4 v z)
    (dot4 u w) (dot4 v w) (dot4 z w)

theorem ReducedPrefix3.covering {u v z w : Vec4} (r : ReducedPrefix3 u v z) :
    (norm4 z:ℚ)-((vectorGram u v z w).d1+(vectorGram u v z w).d2)/4≤
      (vectorGram u v z w).d3 := by
  have h := greedy_covering_scalar r.positive r.sorted12 r.gauss
    (b := norm4 z) (f := dot4 u z) (h := dot4 v z) (by
      intro i j
      have hh := r.closest i j
      rw [residual4_cost] at hh
      exact hh)
  exact h

theorem ReducedPrefix3.gso_pos {u v z w : Vec4} (r : ReducedPrefix3 u v z) :
    0<(vectorGram u v z w).d1 ∧ 0<(vectorGram u v z w).d2 ∧ 0<(vectorGram u v z w).d3 := by
  have h1 : 0<(norm4 u:ℚ) := by exact_mod_cast r.positive
  have hc : (norm4 u:ℚ)≤norm4 v := by exact_mod_cast r.sorted12
  have hb : (norm4 v:ℚ)≤norm4 z := by exact_mod_cast r.sorted23
  have h2 := gauss_d2 r.positive r.sorted12 r.gauss
  change 0<(vectorGram u v z w).d2 ∧ 3*(norm4 v:ℚ)≤4*(vectorGram u v z w).d2 ∧
    (vectorGram u v z w).d2≤norm4 v at h2
  have h1' : (vectorGram u v z w).d1=norm4 u := rfl
  have h3 := r.covering (w:=w)
  exact ⟨by linarith,h2.1,by linarith [h2.2.2]⟩

/-- The rational loss identity extends to arbitrary rational coefficients,
    which permits using the continuous projection for a nonnegativity proof. -/
theorem ratCost3_decomp (n a c b g f h x y z i j k : ℚ)
    (ha : a≠0) (h2 : c-g^2/a≠0) (h3 : b-f^2/a-(h-g*f/a)^2/(c-g^2/a)≠0) :
    let p := gramTri a c b g f h x y z
    ratCost3 n a c b g f h x y z i j k =
    n-(p.d1*p.t1^2+p.d2*p.t2^2+p.d3*p.t3^2)+
      p.d1*(i+p.m21*j+p.m31*k-p.t1)^2+p.d2*(j+p.m32*k-p.t2)^2+p.d3*(k-p.t3)^2 := by
  dsimp only
  obtain ⟨ha',hc,hb,hg,hf,hh,hx,hy,hz⟩ := gramTri_coeffs a c b g f h x y z ha h2 h3
  calc
    _ = n+(gramTri a c b g f h x y z).d1*i^2+
      ((gramTri a c b g f h x y z).d1*(gramTri a c b g f h x y z).m21^2+(gramTri a c b g f h x y z).d2)*j^2+
      ((gramTri a c b g f h x y z).d1*(gramTri a c b g f h x y z).m31^2+(gramTri a c b g f h x y z).d2*(gramTri a c b g f h x y z).m32^2+(gramTri a c b g f h x y z).d3)*k^2+
      2*((gramTri a c b g f h x y z).d1*(gramTri a c b g f h x y z).m21)*i*j+
      2*((gramTri a c b g f h x y z).d1*(gramTri a c b g f h x y z).m31)*i*k+
      2*((gramTri a c b g f h x y z).d1*(gramTri a c b g f h x y z).m21*(gramTri a c b g f h x y z).m31+(gramTri a c b g f h x y z).d2*(gramTri a c b g f h x y z).m32)*j*k-
      2*((gramTri a c b g f h x y z).d1*(gramTri a c b g f h x y z).t1)*i-
      2*((gramTri a c b g f h x y z).d1*(gramTri a c b g f h x y z).m21*(gramTri a c b g f h x y z).t1+(gramTri a c b g f h x y z).d2*(gramTri a c b g f h x y z).t2)*j-
      2*((gramTri a c b g f h x y z).d1*(gramTri a c b g f h x y z).m31*(gramTri a c b g f h x y z).t1+(gramTri a c b g f h x y z).d2*(gramTri a c b g f h x y z).m32*(gramTri a c b g f h x y z).t2+(gramTri a c b g f h x y z).d3*(gramTri a c b g f h x y z).t3)*k := by
      rw [hc,hb,hh,hy,hz,hg,hf,hx,ha']; rfl
    _ = _ := by ring

/-- Pythagoras: the squared length of the continuous projection cannot
    exceed the target length. No independent energy hypothesis is needed. -/
theorem ReducedPrefix3.energy {u v z w : Vec4} (r : ReducedPrefix3 u v z) :
    let p := vectorGram u v z w
    p.d1*p.t1^2+p.d2*p.t2^2+p.d3*p.t3^2≤(norm4 w:ℚ) := by
  dsimp only
  let p := vectorGram u v z w
  have hpos := r.gso_pos (w:=w)
  let k := p.t3
  let j := p.t2-p.m32*k
  let i := p.t1-p.m21*j-p.m31*k
  have eq := ratCost3_decomp (norm4 w) (norm4 u) (norm4 v) (norm4 z)
    (dot4 u v) (dot4 u z) (dot4 v z) (dot4 u w) (dot4 v w) (dot4 z w) i j k
    hpos.1.ne' hpos.2.1.ne' hpos.2.2.ne'
  change ratCost3 (norm4 w) (norm4 u) (norm4 v) (norm4 z) (dot4 u v) (dot4 u z) (dot4 v z) (dot4 u w) (dot4 v w) (dot4 z w) i j k =
    (norm4 w:ℚ)-(p.d1*p.t1^2+p.d2*p.t2^2+p.d3*p.t3^2)+
      p.d1*(i+p.m21*j+p.m31*k-p.t1)^2+p.d2*(j+p.m32*k-p.t2)^2+p.d3*(k-p.t3)^2 at eq
  have h0 := ratCost3_nonneg w u v z i j k
  rw [eq] at h0
  have ei : i+p.m21*j+p.m31*k-p.t1=0 := by dsimp [i]; ring
  have ej : j+p.m32*k-p.t2=0 := by dsimp [j]; ring
  have ek : k-p.t3=0 := sub_self _
  rw [ei,ej,ek] at h0
  simp at h0
  simpa [p] using h0

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.ReducedPrefix3.covering
#print axioms HermiteSVP.Rank4Research.ReducedPrefix3.energy
