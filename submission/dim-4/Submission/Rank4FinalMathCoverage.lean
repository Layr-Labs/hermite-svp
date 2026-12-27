import Submission.Rank4BasisInvariant
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- The orthogonal squared length of the fourth column. -/
def fourthGSO (u v z w : Vec4) : ℚ :=
  let p := vectorGram u v z w
  (norm4 w:ℚ)-(p.d1*p.t1^2+p.d2*p.t2^2+p.d3*p.t3^2)

def Closest4 (u v z w : Vec4) : Prop := ∀ i j k : Int, norm4 w≤norm4 (residual4 w u v z i j k)

theorem fourth_cover {u v z w : Vec4} (r : ReducedPrefix3 u v z) (red : Closest4 u v z w) :
    let p := vectorGram u v z w
    (norm4 w:ℚ)-(p.d1+p.d2+p.d3)/4≤fourthGSO u v z w := by
  dsimp only
  let p := vectorGram u v z w
  obtain ⟨h1,h2,h3⟩ := r.gso_pos (w:=w)
  obtain ⟨i,j,k,hcover⟩ := nearest_plane3 p h1.le h2.le h3.le
  have h := red i j k
  rw [residual4_cost] at h
  have hq : (norm4 w:ℚ)≤(cvpCost3 (norm4 w) (norm4 u) (norm4 v) (norm4 z) (dot4 u v) (dot4 u z) (dot4 v z) (dot4 u w) (dot4 v w) (dot4 z w) i j k:ℚ) := by exact_mod_cast h
  have he := gramTri_cost (norm4 w) (norm4 u) (norm4 v) (norm4 z) (dot4 u v) (dot4 u z) (dot4 v z) (dot4 u w) (dot4 v w) (dot4 z w) i j k h1.ne' h2.ne' h3.ne'
  change _ = fourthGSO u v z w + p.loss i j k at he
  rw [he] at hq
  change (norm4 w:ℚ)-(p.d1+p.d2+p.d3)/4≤fourthGSO u v z w
  linarith

theorem gso_upper_sum {u v z w : Vec4} (r : ReducedPrefix3 u v z) :
    let p := vectorGram u v z w
    p.d1+p.d2+p.d3≤3*(norm4 z:ℚ) := by
  dsimp only
  let p := vectorGram u v z w
  obtain ⟨h1,h2,h3⟩ := r.gso_pos (w:=w)
  obtain ⟨e1,e2,e3,_,_,_,_,_,_⟩ := gramTri_coeffs (norm4 u) (norm4 v) (norm4 z) (dot4 u v) (dot4 u z) (dot4 v z) (dot4 u w) (dot4 v w) (dot4 z w) h1.ne' h2.ne' h3.ne'
  change p.d1=(norm4 u:ℚ) at e1
  change p.d1*p.m21^2+p.d2=(norm4 v:ℚ) at e2
  change p.d1*p.m31^2+p.d2*p.m32^2+p.d3=(norm4 z:ℚ) at e3
  have hp1 : 0≤p.d1*p.m21^2 := by positivity
  have hp2 : 0≤p.d1*p.m31^2 := by positivity
  have hp3 : 0≤p.d2*p.m32^2 := by positivity
  have h12 : (norm4 u:ℚ)≤norm4 v := by exact_mod_cast r.sorted12
  have h23 : (norm4 v:ℚ)≤norm4 z := by exact_mod_cast r.sorted23
  change p.d1+p.d2+p.d3≤_
  linarith

/-- Orthogonal projection inequality, established by the three-coordinate
    square decomposition with target equal to the last column's multiple. -/
theorem fourth_decomp {u v z w : Vec4} (r : ReducedPrefix3 u v z) (a b c d : Int) :
    let p := vectorGram u v z w
    (norm4 (comb4 u v z w a b c d):ℚ) =
      (d:ℚ)^2*fourthGSO u v z w + p.d1*((a:ℚ)+p.m21*b+p.m31*c+p.t1*d)^2 + p.d2*((b:ℚ)+p.m32*c+p.t2*d)^2 + p.d3*((c:ℚ)+p.t3*d)^2 := by
  dsimp only
  let p := vectorGram u v z w
  obtain ⟨h1,h2,h3⟩ := r.gso_pos (w:=w)
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := gramTri_coeffs (norm4 u) (norm4 v) (norm4 z) (dot4 u v) (dot4 u z) (dot4 v z) (dot4 u w) (dot4 v w) (dot4 z w) h1.ne' h2.ne' h3.ne'
  change p.d1=(norm4 u:ℚ) at e1
  change p.d1*p.m21^2+p.d2=(norm4 v:ℚ) at e2
  change p.d1*p.m31^2+p.d2*p.m32^2+p.d3=(norm4 z:ℚ) at e3
  change p.d1*p.m21=(dot4 u v:ℚ) at e4
  change p.d1*p.m31=(dot4 u z:ℚ) at e5
  change p.d1*p.m21*p.m31+p.d2*p.m32=(dot4 v z:ℚ) at e6
  change p.d1*p.t1=(dot4 u w:ℚ) at e7
  change p.d1*p.m21*p.t1+p.d2*p.t2=(dot4 v w:ℚ) at e8
  change p.d1*p.m31*p.t1+p.d2*p.m32*p.t2+p.d3*p.t3=(dot4 z w:ℚ) at e9
  have E : (norm4 (comb4 u v z w a b c d):ℚ) =
      (d:ℚ)^2*fourthGSO u v z w + p.d1*((a:ℚ)+p.m21*b+p.m31*c+p.t1*d)^2 + p.d2*((b:ℚ)+p.m32*c+p.t2*d)^2 + p.d3*((c:ℚ)+p.t3*d)^2 := by
    calc
      _ = (norm4 u:ℚ)*a^2+(norm4 v:ℚ)*b^2+(norm4 z:ℚ)*c^2+(norm4 w:ℚ)*d^2+
          2*(dot4 u v:ℚ)*a*b+2*(dot4 u z:ℚ)*a*c+2*(dot4 v z:ℚ)*b*c+
          2*(dot4 u w:ℚ)*a*d+2*(dot4 v w:ℚ)*b*d+2*(dot4 z w:ℚ)*c*d := by
        simp only [norm4,comb4,dot4,vadd,vsmul]; push_cast; ring
      _ = _ := by
        rw [←e1,←e2,←e3,←e4,←e5,←e6,←e7,←e8,←e9]
        change _ = (d:ℚ)^2*((norm4 w:ℚ)-(p.d1*p.t1^2+p.d2*p.t2^2+p.d3*p.t3^2)) + _ + _ + _
        ring
  exact E

theorem fourth_projection {u v z w : Vec4} (r : ReducedPrefix3 u v z) (a b c d : Int) :
    (d:ℚ)^2*fourthGSO u v z w≤(norm4 (comb4 u v z w a b c d):ℚ) := by
  let p := vectorGram u v z w
  obtain ⟨h1,h2,h3⟩ := r.gso_pos (w:=w)
  have E := fourth_decomp (w:=w) r a b c d
  change _ = _ + p.d1*((a:ℚ)+p.m21*b+p.m31*c+p.t1*d)^2 + p.d2*((b:ℚ)+p.m32*c+p.t2*d)^2 + p.d3*((c:ℚ)+p.t3*d)^2 at E
  rw [E]
  have t1 : 0≤p.d1*((a:ℚ)+p.m21*b+p.m31*c+p.t1*d)^2 := by positivity
  have t2 : 0≤p.d2*((b:ℚ)+p.m32*c+p.t2*d)^2 := by positivity
  have t3 : 0≤p.d3*((c:ℚ)+p.t3*d)^2 := by positivity
  linarith

/-- First weak visit: the actual machine threshold forces the fourth
    coefficient of any vector no longer than w into [-9,9]. -/
theorem weak_coeff9 {u v z w : Vec4} (r : ReducedPrefix3 u v z) (red : Closest4 u v z w)
    (hw : 97*norm4 z≤128*norm4 w) (a b c d : Int)
    (hlen : norm4 (comb4 u v z w a b c d)≤norm4 w) : |d|≤9 := by
  have h1 := fourth_cover r red
  have h2 := gso_upper_sum (w:=w) r
  have h3 : (97:ℚ)*norm4 z≤128*norm4 w := by exact_mod_cast hw
  have h4 : (0:ℚ)<norm4 z := by exact_mod_cast (r.positive.trans_le (r.sorted12.trans r.sorted23))
  have hn : (0:ℚ)<norm4 w := by linarith
  have g : (norm4 w:ℚ)≤97*fourthGSO u v z w := by linarith only [h1,h2,h3]
  have hp := fourth_projection r (w:=w) a b c d
  have hlen' : (norm4 (comb4 u v z w a b c d):ℚ)≤norm4 w := by exact_mod_cast hlen
  by_contra hh
  have hab : 10≤|d| := by omega
  have hab' : (10:ℚ)≤|(d:ℚ)| := by exact_mod_cast hab
  have hsq : (100:ℚ)≤(d:ℚ)^2 := by
    have H := mul_nonneg (show 0≤|(d:ℚ)|-10 by linarith) (show 0≤|(d:ℚ)|+10 by positivity)
    nlinarith only [H,sq_abs (d:ℚ)]
  have hpos : 0<fourthGSO u v z w := by linarith
  have H := mul_le_mul_of_nonneg_right hsq hpos.le
  linarith only [hp,hlen',g,H,hpos]

/-- For sorted rank-four finishing (w is no shorter than z), last
    coefficients of magnitude >=2 cannot improve on the first column. -/
theorem strong_last_large {u v z w : Vec4} (r : ReducedPrefix3 u v z) (red : Closest4 u v z w)
    (hw : norm4 z≤norm4 w) (a b c d : Int) (hd : 2≤|d|) :
    norm4 u≤norm4 (comb4 u v z w a b c d) := by
  have h1 := fourth_cover r red
  have h2 := gso_upper_sum (w:=w) r
  have h3 : (norm4 z:ℚ)≤norm4 w := by exact_mod_cast hw
  have h4 : (0:ℚ)<norm4 w := by exact_mod_cast (r.positive.trans_le (r.sorted12.trans (r.sorted23.trans hw)))
  have g : (norm4 w:ℚ)≤4*fourthGSO u v z w := by linarith only [h1,h2,h3]
  have hp := fourth_projection r (w:=w) a b c d
  have hab' : (2:ℚ)≤|(d:ℚ)| := by exact_mod_cast hd
  have hsq : (4:ℚ)≤(d:ℚ)^2 := by
    have H := mul_nonneg (show 0≤|(d:ℚ)|-2 by linarith) (show 0≤|(d:ℚ)|+2 by positivity)
    nlinarith only [H,sq_abs (d:ℚ)]
  have hpos : 0<fourthGSO u v z w := by linarith
  have H := mul_le_mul_of_nonneg_right hsq hpos.le
  have out : (norm4 w:ℚ)≤norm4 (comb4 u v z w a b c d) := by linarith only [hp,g,H]
  exact r.sorted12.trans (r.sorted23.trans (hw.trans (by exact_mod_cast out)))

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.weak_coeff9
#print axioms HermiteSVP.Rank4Research.strong_last_large
