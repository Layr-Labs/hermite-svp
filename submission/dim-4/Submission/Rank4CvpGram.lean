import Submission.Rank4CvpGeometry
namespace HermiteSVP.Rank4Research
open HermiteSVP.Dim3
open RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- The scalar cost actually calculated by the nine candidate leaves. -/
def cvpCost3 (n a c b g f h x y z i j k : Int) : Int :=
  n+a*i^2+c*j^2+b*k^2+2*g*i*j+2*f*i*k+2*h*j*k-2*x*i-2*y*j-2*z*k

def gramTri (a c b g f h x y z : ℚ) : TriGram :=
  let d2 := c-g^2/a
  let d3 := b-f^2/a-(h-g*f/a)^2/d2
  ⟨a,d2,d3,g/a,f/a,(h-g*f/a)/d2,x/a,(y-g*x/a)/d2,
    (z-f*x/a-(h-g*f/a)*(y-g*x/a)/d2)/d3⟩

theorem tri_loss_expand (p : TriGram) (i j k : Int) :
  p.loss i j k =
    p.d1*(i:ℚ)^2 + (p.d1*p.m21^2+p.d2)*(j:ℚ)^2 + (p.d1*p.m31^2+p.d2*p.m32^2+p.d3)*(k:ℚ)^2 +
    2*(p.d1*p.m21)*(i:ℚ)*(j:ℚ) + 2*(p.d1*p.m31)*(i:ℚ)*(k:ℚ) +
    2*(p.d1*p.m21*p.m31+p.d2*p.m32)*(j:ℚ)*(k:ℚ) -
    2*(p.d1*p.t1)*(i:ℚ) - 2*(p.d1*p.m21*p.t1+p.d2*p.t2)*(j:ℚ) -
    2*(p.d1*p.m31*p.t1+p.d2*p.m32*p.t2+p.d3*p.t3)*(k:ℚ) +
    (p.d1*p.t1^2+p.d2*p.t2^2+p.d3*p.t3^2) := by
  unfold TriGram.loss TriGram.loss2
  ring

/-- Exact rational Gram--Schmidt decomposition of the integral cost. -/
theorem gramTri_coeffs (a c b g f h x y z : ℚ) (ha : a≠0)
    (h2 : c-g^2/a≠0) (h3 : b-f^2/a-(h-g*f/a)^2/(c-g^2/a)≠0) :
    let p := gramTri a c b g f h x y z
    p.d1 = a ∧ p.d1*p.m21^2+p.d2 = c ∧ p.d1*p.m31^2+p.d2*p.m32^2+p.d3 = b ∧
    p.d1*p.m21 = g ∧ p.d1*p.m31 = f ∧ p.d1*p.m21*p.m31+p.d2*p.m32 = h ∧
    p.d1*p.t1 = x ∧ p.d1*p.m21*p.t1+p.d2*p.t2 = y ∧ p.d1*p.m31*p.t1+p.d2*p.m32*p.t2+p.d3*p.t3 = z := by
  have canc (d v : ℚ) (hd : d≠0) : d*(v/d)=v := by field_simp
  have sqc (d v : ℚ) (hd : d≠0) : d*(v/d)^2=v^2/d := by field_simp
  have mixc (d u v : ℚ) (hd : d≠0) : d*(u/d)*(v/d)=u*v/d := by field_simp
  dsimp only [gramTri]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sqc a g ha]; ring
  · rw [sqc a f ha,sqc _ _ h2]; ring
  · exact canc a g ha
  · exact canc a f ha
  · rw [mixc a g f ha,canc _ _ h2]; ring
  · exact canc a x ha
  · rw [mixc a g x ha,canc _ _ h2]; ring
  · rw [mixc a f x ha,mixc _ _ _ h2,canc _ _ h3]; ring

theorem gramTri_cost (n a c b g f h x y z i j k : Int)
    (ha : (a:ℚ)≠0) (h2 : (c:ℚ)-(g:ℚ)^2/(a:ℚ)≠0)
    (h3 : (b:ℚ)-(f:ℚ)^2/(a:ℚ)-((h:ℚ)-(g:ℚ)*(f:ℚ)/(a:ℚ))^2/((c:ℚ)-(g:ℚ)^2/(a:ℚ))≠0) :
    let p := gramTri a c b g f h x y z
    (cvpCost3 n a c b g f h x y z i j k : ℚ) =
       (n:ℚ) - (p.d1*p.t1^2+p.d2*p.t2^2+p.d3*p.t3^2) + p.loss i j k := by
  dsimp only
  obtain ⟨ha',hc,hb,hg,hf,hh,hx,hy,hz⟩ := gramTri_coeffs a c b g f h x y z ha h2 h3
  rw [tri_loss_expand,hc,hb,hh,hy,hz,hg,hf,hx,ha']
  push_cast [cvpCost3]
  ring

/-- Exact formula for the second projected quotient after choosing k. -/
theorem gramTri_second (a c b g f h x y z k : ℚ) (ha : a≠0) (hd : a*c-g^2≠0) :
    let p := gramTri a c b g f h x y z
    p.t2-p.m32*k = (a*(y-k*h)-g*(x-k*f))/(a*c-g^2) := by
  dsimp [gramTri]
  have h2 : c-g^2/a≠0 := by
    intro he
    apply hd
    have hh : a*(c-g^2/a) = a*c-g^2 := by field_simp [ha]
    rw [he,mul_zero] at hh
    exact hh.symm
  field_simp [ha,hd,h2]
  ring

/-- The first projected quotient is the exact cofactor quotient. -/
theorem gramTri_third (a c b g f h x y z : ℚ) (ha : a≠0) (hd : a*c-g^2≠0)
    (h3 : b-f^2/a-(h-g*f/a)^2/(c-g^2/a)≠0) :
    let p := gramTri a c b g f h x y z
    p.t3 = ((a*c-g^2)*z+(g*h-c*f)*x+(g*f-a*h)*y)/((a*c-g^2)*b+(g*h-c*f)*f+(g*f-a*h)*h) := by
  obtain ⟨num,den⟩ := HermiteSVP.Rank4Cycles.projected_cvp3_identity a c b g f h x y z ha hd
  dsimp [gramTri]
  rw [← num,← den]
  have canc (v d e : ℚ) (hd : d≠0) (he : e≠0) : v/d=(v*e)/(d*e) := by field_simp
  exact canc _ _ _ h3 hd

/-- Exact q1 leaf optimality for each fixed pair (j,k). -/
theorem cvp3_first_optimal (n a c b g f h x y z i j k : Int) (ha : 0<a) :
    cvpCost3 n a c b g f h x y z (roundTZ (x-k*f-j*g) a) j k ≤ cvpCost3 n a c b g f h x y z i j k := by
  let n' := n + b*k^2-2*z*k
  let x' := x-k*f
  let y' := y-k*h
  have hr := roundTZ_rem_bound (g := x-k*f-j*g) (den := a) ha
  have hopt := HermiteSVP.Rank4Cycles.cvp2_first_optimal (n := n') (a := a) (c := c) (g := g) (x := x') (y := y') (i := i) (j := j)
    (r := roundTZ (x-k*f-j*g) a) ha (by simpa [x',mul_comm] using hr)
  have E (i' : Int) : cvpCost3 n a c b g f h x y z i' j k = HermiteSVP.Rank4Cycles.cvpCost n' a c g x' y' i' j := by
    unfold cvpCost3 HermiteSVP.Rank4Cycles.cvpCost n' x' y'; ring
  rw [E,E]; exact hopt

/-- The machine's signed center is far away from wrapping; all three
    successive word coefficients are exactly the intended signed integers. -/
theorem center_word_window {N D : Int} {q : Word} (hd : 0<D)
    (ratio : |N|≤8388608*D) (he : 100*|N-q.toInt*D|≤51*D) :
    |q.toInt|≤8388609 ∧ (q-1#64).toInt=q.toInt-1 ∧
      ((q-1#64)+1#64).toInt=q.toInt ∧ ((q-1#64)+2#64).toInt=q.toInt+1 := by
  have htri := abs_sub N (N-q.toInt*D)
  rw [show N-(N-q.toInt*D)=q.toInt*D by ring,abs_mul,abs_of_pos hd] at htri
  have hq : |q.toInt|≤8388609 := by
    by_contra hn
    have hm := mul_le_mul_of_nonneg_right (show 8388610≤|q.toInt| by omega) hd.le
    nlinarith only [htri,ratio,he,hm,hd]
  have fits0 : Fits64 (q.toInt-1) := by have := abs_le.mp hq; unfold Fits64; omega
  have fits1 : Fits64 (q.toInt) := by have := abs_le.mp hq; unfold Fits64; omega
  have fits2 : Fits64 (q.toInt+1) := by have := abs_le.mp hq; unfold Fits64; omega
  have w0 : q-1#64=W64 (q.toInt-1) := by rw [← W64_sub,word_as_int]; rfl
  have w1 : (q-1#64)+1#64=W64 q.toInt := by rw [w0,show 1#64=W64 1 by rfl,W64_add]; congr 1; omega
  have w2 : (q-1#64)+2#64=W64 (q.toInt+1) := by rw [w0,show 2#64=W64 2 by rfl,W64_add]; congr 1; omega
  exact ⟨hq,by rw [w0,toInt_W64 fits0],by rw [w1,toInt_W64 fits1],by rw [w2,toInt_W64 fits2]⟩

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.gramTri_cost
#print axioms HermiteSVP.Rank4Research.cvp3_first_optimal
#print axioms HermiteSVP.Rank4Research.center_word_window
