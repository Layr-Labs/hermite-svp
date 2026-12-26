import Submission.Rank4Cvp3Correct
import Submission.Rank4LowCorrect
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- Subtract the prefix combination from a target in the four-dimensional
    ambient integer space. -/
def residual4 (w u v z : Vec4) (i j k : Int) : Vec4 :=
  vadd w (vadd (vsmul (-i) u) (vadd (vsmul (-j) v) (vsmul (-k) z)))

theorem dot4_symm (u v : Vec4) : dot4 u v=dot4 v u := by simp only [dot4]; ring

theorem norm4_component_bounds (u : Vec4) :
    u.1^2≤norm4 u ∧ u.2.1^2≤norm4 u ∧ u.2.2.1^2≤norm4 u ∧ u.2.2.2^2≤norm4 u := by
  simp only [norm4,dot4]
  constructor
  · nlinarith [sq_nonneg u.2.1,sq_nonneg u.2.2.1,sq_nonneg u.2.2.2]
  constructor
  · nlinarith [sq_nonneg u.1,sq_nonneg u.2.2.1,sq_nonneg u.2.2.2]
  constructor
  · nlinarith [sq_nonneg u.1,sq_nonneg u.2.1,sq_nonneg u.2.2.2]
  · nlinarith [sq_nonneg u.1,sq_nonneg u.2.1,sq_nonneg u.2.2.1]

theorem dot4_CS (u v : Vec4) : dot4 u v^2≤norm4 u*norm4 v := by
  simp only [norm4,dot4]
  nlinarith only [sq_nonneg (u.1*v.2.1-u.2.1*v.1),
    sq_nonneg (u.1*v.2.2.1-u.2.2.1*v.1),
    sq_nonneg (u.1*v.2.2.2-u.2.2.2*v.1),
    sq_nonneg (u.2.1*v.2.2.1-u.2.2.1*v.2.1),
    sq_nonneg (u.2.1*v.2.2.2-u.2.2.2*v.2.1),
    sq_nonneg (u.2.2.1*v.2.2.2-u.2.2.2*v.2.2.1)]

theorem dot4_cap {u v : Vec4} {A B : Int} (ha : 0≤A) (hb : 0≤B)
    (hu : norm4 u≤A^2) (hv : norm4 v≤B^2) : |dot4 u v|≤A*B := by
  have hc := dot4_CS u v
  have hc' := mul_le_mul hu hv (norm4_nonneg _) (sq_nonneg A)
  by_contra hn
  have hp := mul_pos (show 0 < |dot4 u v|-A*B by omega)
    (show 0 < |dot4 u v|+A*B by have := mul_nonneg ha hb; linarith)
  nlinarith only [hc,hc',hp,sq_abs (dot4 u v)]

theorem dot4_cap_scaled {u v : Vec4} {M k : Int} (hm : 0≤M) (hk : 0≤k)
    (hu : norm4 u≤M) (hv : norm4 v≤k^2*M) : |dot4 u v|≤k*M := by
  have hc := dot4_CS u v
  have hc' := mul_le_mul hu hv (norm4_nonneg _) hm
  by_contra hn
  have hp := mul_pos (show 0 < |dot4 u v|-k*M by linarith)
    (show 0 < |dot4 u v|+k*M by have := mul_nonneg hk hm; linarith)
  nlinarith only [hc,hc',hp,sq_abs (dot4 u v)]

theorem residual4_cost (w u v z : Vec4) (i j k : Int) :
    norm4 (residual4 w u v z i j k) =
    cvpCost3 (norm4 w) (norm4 u) (norm4 v) (norm4 z) (dot4 u v) (dot4 u z)
      (dot4 v z) (dot4 u w) (dot4 v w) (dot4 z w) i j k := by
  simp only [residual4,vadd,vsmul,norm4,dot4,cvpCost3]
  ring

def ratCost3 (n a c b g f h x y z i j k : ℚ) : ℚ :=
  n+a*i^2+c*j^2+b*k^2+2*g*i*j+2*f*i*k+2*h*j*k-2*x*i-2*y*j-2*z*k

theorem ratCost3_nonneg (w u v z : Vec4) (i j k : ℚ) :
    0≤ratCost3 (norm4 w) (norm4 u) (norm4 v) (norm4 z) (dot4 u v) (dot4 u z)
      (dot4 v z) (dot4 u w) (dot4 v w) (dot4 z w) i j k := by
  simp only [ratCost3,norm4,dot4]
  push_cast
  nlinarith only [sq_nonneg ((w.1:ℚ)-i*u.1-j*v.1-k*z.1),
    sq_nonneg ((w.2.1:ℚ)-i*u.2.1-j*v.2.1-k*z.2.1),
    sq_nonneg ((w.2.2.1:ℚ)-i*u.2.2.1-j*v.2.2.1-k*z.2.2.1),
    sq_nonneg ((w.2.2.2:ℚ)-i*u.2.2.2-j*v.2.2.2-k*z.2.2.2)]

/-- GSO squared norm of the second vector is positive and at most its
    squared norm, using only the ordinary Gauss invariant. -/
theorem gauss_d2 {a c g : Int} (ha : 0<a) (hac : a≤c) (hg : 2*|g|≤a) :
    let d := (c:ℚ)-(g:ℚ)^2/(a:ℚ)
    0<d ∧ 3*(c:ℚ)≤4*d ∧ d≤c := by
  dsimp only
  have ha' : 0<(a:ℚ) := by exact_mod_cast ha
  have hac' : (a:ℚ)≤c := by exact_mod_cast hac
  have hg' : 2*|(g:ℚ)|≤a := by exact_mod_cast hg
  have hm := mul_nonneg (show 0≤(a:ℚ)-2*|(g:ℚ)| by linarith) (show 0≤(a:ℚ)+2*|(g:ℚ)| by positivity)
  have hc := mul_le_mul_of_nonneg_left hac' ha'.le
  have hsq : 4*(g:ℚ)^2≤(a:ℚ)*(c:ℚ) := by nlinarith only [hm,sq_abs (g:ℚ),hc]
  have hdiv : 4*((g:ℚ)^2/(a:ℚ))≤c := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ha').2
    simpa [mul_comm] using hsq
  have hnn : 0≤(g:ℚ)^2/(a:ℚ) := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

end HermiteSVP.Rank4Research
