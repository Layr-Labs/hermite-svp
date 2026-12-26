import Submission.Rank4Cvp2Bounds
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
open HermiteSVP.Rank4Cycles
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- The signed gain of every one of the three CVP2 candidates is small.
    This uses the residual of the projected center, not a bound on the
    individual large products in the machine expansion. -/
theorem cvp2_cost_upper {n a c g x y q j r : Int}
    (ha : 0<a) (hac : a≤c) (hg : 2*|g|≤a)
    (he : 1000*|a*y-g*x-q*(a*c-g^2)| ≤ 511*(a*c-g^2))
    (hj : |j-q|≤1) (hr : 2*|x-g*j-a*r|≤a) :
    cvpCost n a c g x y r j ≤ n+5*c := by
  let D := a*c-g^2
  let K := a*y-g*x
  let e := K-q*D
  let k := j-q
  have hd := hermite2d_bound ha hac hg
  have hdpos : 0<D := by dsimp [D]; nlinarith only [hd,sq_pos_of_pos ha]
  have hDle : D≤a*c := by dsimp [D]; nlinarith [sq_nonneg g]
  change 1000*|e|≤511*D at he
  have he' : |e|≤D := by have := abs_nonneg e; omega
  change |k|≤1 at hj
  have hkk : k^2≤1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hj
    nlinarith only [mul_nonneg (show 0≤1-k by omega) (show 0≤1+k by omega)]
  have hkD := mul_le_mul_of_nonneg_left hkk hdpos.le
  have hek : |e*k|≤D := by
    rw [abs_mul]
    simpa using mul_le_mul he' hj (abs_nonneg k) hdpos.le
  have heq : |e*q|≤D*|q| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right he' (abs_nonneg q)
  have hq : 2*|q|≤q^2+1 := by nlinarith only [sq_nonneg (|q|-1),sq_abs q]
  have hqD := mul_le_mul_of_nonneg_left hq hdpos.le
  have hpart : D*j^2-2*K*j≤4*D := by
    have eq : D*j^2-2*K*j = D*k^2-2*e*k-D*q^2-2*e*q := by dsimp [k,e]; ring
    have ek := neg_abs_le (e*k)
    have eq' := neg_abs_le (e*q)
    nlinarith only [eq,hkD,hek,heq,hqD,ek,eq']
  have hr' : (a*r+g*j-x)^2≤a^2 := by
    have hab := abs_le.mp (show |x-g*j-a*r|≤a by have := abs_nonneg (x-g*j-a*r); omega)
    have h := mul_nonneg (show 0≤a-(x-g*j-a*r) by omega) (show 0≤a+(x-g*j-a*r) by omega)
    nlinarith only [h]
  have heq' : a*(cvpCost n a c g x y r j-n) = (a*r+g*j-x)^2-x^2+D*j^2-2*K*j := by
    unfold cvpCost
    dsimp [D,K]
    ring
  have hmul := mul_le_mul_of_nonneg_left hac ha.le
  have hfin : a*(cvpCost n a c g x y r j-n)≤a*(5*c) := by
    nlinarith only [heq',hr',hpart,hDle,hmul,sq_nonneg x]
  have := le_of_mul_le_mul_left hfin ha
  omega

theorem cvp2_gain_fits {n a c g x y q j r : Int}
    (ha : 0<a) (hac : a≤c) (hc : c≤68718428164) (hn : 0≤n) (hnM : n≤68718428164)
    (hg : 2*|g|≤a)
    (he : 1000*|a*y-g*x-q*(a*c-g^2)| ≤ 511*(a*c-g^2))
    (hj : |j-q|≤1) (hr : 2*|x-g*j-a*r|≤a)
    (hcost : 0≤cvpCost n a c g x y r j) :
    Fits64 (n-cvpCost n a c g x y r j) := by
  have hu := cvp2_cost_upper (n := n) ha hac hg he hj hr
  unfold Fits64
  omega

/-- The modular machine gain is precisely the difference of mathematical
    squared norms; the separate representability lemma makes its signed
    comparison sound even when the intermediate products overflow. -/
theorem cvp2_gain_word (n a c g x y i j : Int) :
    low2Gain (low2IntContext a c g x y) (W64 j) (W64 i) =
      W64 (n-cvpCost n a c g x y i j) := by
  unfold low2Gain low2Residual low2IntContext
  dsimp only
  simp only [W64_shift1,W64_mul,W64_sub,W64_add]
  congr 1
  unfold cvpCost
  ring

theorem cvp2_q_word {a c g x y j : Int} (ha : Fits64 a) (hr : Fits64 (x-j*g)) :
    low2Q (low2IntContext a c g x y) (W64 j) = W64 (roundTZ (x-j*g) a) := by
  unfold low2Q low2Residual low2IntContext
  dsimp only
  rw [W64_mul,W64_sub,toInt_W64 hr,toInt_W64 ha]

/-- Every residual used in the three-candidate window fits signed 64 bits. -/
theorem cvp2_residual_fits {g x j : Int}
    (hg : |g|≤68718428164) (hx : |x|≤68718428164) (hj : |j|≤524289) :
    Fits64 (x-j*g) := by
  have hjg : |j*g|≤524289*68718428164 := by
    rw [abs_mul]
    exact mul_le_mul hj hg (abs_nonneg g) (by decide)
  have h := abs_sub x (j*g)
  have := neg_abs_le (x-j*g)
  have := le_abs_self (x-j*g)
  unfold Fits64
  omega

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp2_gain_fits
#print axioms HermiteSVP.Rank4Research.cvp2_gain_word
