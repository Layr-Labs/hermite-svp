import Submission.Rank4Cvp3Routine
namespace HermiteSVP.Rank4Research
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Tie convention is irrelevant to the covering argument. -/
def nearestRat (x : ℚ) : Int := ⌊x+1/2⌋

theorem nearestRat_error (x : ℚ) : |(nearestRat x : ℚ)-x| ≤ 1/2 := by
  have h0 := Int.floor_le (x+1/2)
  have h1 := Int.lt_floor_add_one (x+1/2)
  unfold nearestRat
  apply abs_le.mpr
  constructor <;> linarith

theorem err_sq_quarter {x : ℚ} (h : |x| ≤ 1/2) : x^2 ≤ 1/4 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hm := mul_nonneg (show 0≤1/2-x by linarith) (show 0≤1/2+x by linarith)
  nlinarith only [hm]

/-- Three-dimensional Gram--Schmidt coordinates, with arbitrary target in
    the linear span (its perpendicular component contributes a constant). -/
structure TriGram where
  d1 : ℚ
  d2 : ℚ
  d3 : ℚ
  m21 : ℚ
  m31 : ℚ
  m32 : ℚ
  t1 : ℚ
  t2 : ℚ
  t3 : ℚ

def TriGram.loss2 (p : TriGram) (i j k : Int) : ℚ :=
  p.d1*((i:ℚ)+p.m21*(j:ℚ)+p.m31*(k:ℚ)-p.t1)^2 + p.d2*((j:ℚ)+p.m32*(k:ℚ)-p.t2)^2

def TriGram.loss (p : TriGram) (i j k : Int) : ℚ := p.loss2 i j k+p.d3*((k:ℚ)-p.t3)^2

/-- Nearest-plane covering bound in the two-dimensional slice with fixed k. -/
theorem nearest_plane2 (p : TriGram) (h1 : 0≤p.d1) (h2 : 0≤p.d2) (k : Int) :
    ∃ i j : Int, p.loss2 i j k ≤ (p.d1+p.d2)/4 := by
  let j := nearestRat (p.t2-p.m32*(k:ℚ))
  let i := nearestRat (p.t1-p.m21*(j:ℚ)-p.m31*(k:ℚ))
  have e1 : |(i:ℚ)+p.m21*(j:ℚ)+p.m31*(k:ℚ)-p.t1| ≤ 1/2 := by
    have h := nearestRat_error (p.t1-p.m21*(j:ℚ)-p.m31*(k:ℚ))
    change |(i:ℚ)-(p.t1-p.m21*(j:ℚ)-p.m31*(k:ℚ))| ≤ _ at h
    convert h using 2 <;> ring
  have e2 : |(j:ℚ)+p.m32*(k:ℚ)-p.t2| ≤ 1/2 := by
    have h := nearestRat_error (p.t2-p.m32*(k:ℚ))
    change |(j:ℚ)-(p.t2-p.m32*(k:ℚ))| ≤ _ at h
    convert h using 2 <;> ring
  have hle1 := mul_le_mul_of_nonneg_left (err_sq_quarter e1) h1
  have hle2 := mul_le_mul_of_nonneg_left (err_sq_quarter e2) h2
  refine ⟨i,j,?_⟩
  unfold TriGram.loss2
  linarith only [hle1,hle2]

/-- Three nearest-plane choices give the full projected covering radius. -/
theorem nearest_plane3 (p : TriGram) (h1 : 0≤p.d1) (h2 : 0≤p.d2) (h3 : 0≤p.d3) :
    ∃ i j k : Int, p.loss i j k ≤ (p.d1+p.d2+p.d3)/4 := by
  let k := nearestRat p.t3
  obtain ⟨i,j,hij⟩ := nearest_plane2 p h1 h2 k
  have hk := mul_le_mul_of_nonneg_left (err_sq_quarter (nearestRat_error p.t3)) h3
  exact ⟨i,j,k,by unfold TriGram.loss; change p.loss2 i j k+p.d3*((k:ℚ)-p.t3)^2 ≤ _; linarith only [hij,hk]⟩

/-- A nearest-plane radius at most sqrt(5/4) is enough for the approximate
    center (error <= 0.51) used by the actual two-word rounding routine. -/
theorem rat_center_three {x : ℚ} {q z : Int} (hq : 100*|x-(q:ℚ)|≤51)
    (hz : 4*((z:ℚ)-x)^2≤5) : |z-q|≤1 := by
  by_contra hn
  have hzi : 2≤|z-q| := by omega
  have hzr : (2:ℚ)≤|(z:ℚ)-(q:ℚ)| := by exact_mod_cast hzi
  have htri := abs_sub (x-(q:ℚ)) (x-(z:ℚ))
  rw [show x-(q:ℚ)-(x-(z:ℚ)) = (z:ℚ)-(q:ℚ) by ring] at htri
  rw [abs_sub_comm x (z:ℚ)] at htri
  have he : (149:ℚ)≤100*|(z:ℚ)-x| := by linarith only [hq,hzr,htri]
  have hs := mul_nonneg (show 0≤100*|(z:ℚ)-x|-149 by linarith) (show 0≤100*|(z:ℚ)-x|+149 by positivity)
  nlinarith only [hs,sq_abs ((z:ℚ)-x),hz]

/-- The third and second coefficients of any global minimizer lie in the
    actual three-integer windows, assuming the Gram--Schmidt ratios that
    follow from a sorted greedily reduced prefix. -/
theorem greedy_cvp3_windows (p : TriGram) (h1 : 0<p.d1) (h2 : 0<p.d2) (h3 : 0<p.d3)
    (ratio3 : p.d1+p.d2≤4*p.d3) (ratio2 : p.d1≤4*p.d2)
    {i j k q3 q2 : Int} (minimum : ∀ a b c : Int, p.loss i j k≤p.loss a b c)
    (center3 : 100*|p.t3-(q3:ℚ)|≤51)
    (center2 : 100*|p.t2-p.m32*(k:ℚ)-(q2:ℚ)|≤51) : |k-q3|≤1 ∧ |j-q2|≤1 := by
  obtain ⟨a,b,c,hcover⟩ := nearest_plane3 p h1.le h2.le h3.le
  have hl := (minimum a b c).trans hcover
  have hn : 0≤p.loss2 i j k := by unfold TriGram.loss2; positivity
  have hk : 4*((k:ℚ)-p.t3)^2≤5 := by
    unfold TriGram.loss at hl
    by_contra h
    have hp := mul_pos (show 0<4*((k:ℚ)-p.t3)^2-5 by linarith) h3
    nlinarith only [hl,hn,hp,ratio3]
  obtain ⟨a',b',hcover2⟩ := nearest_plane2 p h1.le h2.le k
  have hm2 := minimum a' b' k
  unfold TriGram.loss at hm2
  have hmin2 : p.loss2 i j k ≤ (p.d1+p.d2)/4 := by linarith only [hm2,hcover2]
  have hj : 4*((j:ℚ)-(p.t2-p.m32*(k:ℚ)))^2≤5 := by
    unfold TriGram.loss2 at hmin2
    have hx : 0≤p.d1*((i:ℚ)+p.m21*(j:ℚ)+p.m31*(k:ℚ)-p.t1)^2 := by positivity
    by_contra hh
    have hp := mul_pos (show 0<4*((j:ℚ)-(p.t2-p.m32*(k:ℚ)))^2-5 by linarith) h2
    nlinarith only [hmin2,hx,hp,ratio2]
  exact ⟨rat_center_three center3 hk,rat_center_three center2 hj⟩

/-- The fixed constants arising from greedy prefix reduction: the third
    covering radius bound and the Gauss lower bound imply the two ratios. -/
theorem greedy_gso_ratios {a c b d1 d2 d3 : ℚ}
    (ha : d1=a) (hac : a≤c) (hcb : c≤b) (h2lo : 3*c≤4*d2) (h2hi : d2≤c)
    (h3lo : b-(d1+d2)/4≤d3) : d1+d2≤4*d3 ∧ d1≤4*d2 := by
  constructor <;> linarith

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.greedy_cvp3_windows
