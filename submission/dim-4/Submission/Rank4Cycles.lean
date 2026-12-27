import Submission.Math3D

/-! Scalar mathematics for the rank-four cycle-oriented prototype.
Not an RV64IM execution certificate. -/
set_option exponentiation.threshold 512
namespace HermiteSVP.Rank4Cycles
open HermiteSVP.Dim3

private theorem abs_scaled {a x : Int} (ha : 0 < a) (hx : x^2 ≤ a*68718428164) :
    |x| ≤ 262144*a := by
  have ha1 : 0 ≤ a-1 := by omega
  have hmul := mul_nonneg ha1 ha.le
  have hsq : x^2 ≤ (262144*a)^2 := by nlinarith only [hx, hmul, ha]
  by_contra hn
  have hp := mul_pos (show 0 < |x|-262144*a by omega) (show 0 < |x|+262144*a by have := abs_nonneg x; omega)
  nlinarith only [hp, hsq, sq_abs x]

/-- The actual signed truncating division used for fixed point. -/
theorem mu26_spec {a g : Int} (ha : 0 < a) (hg : 2*|g| ≤ a) :
    let t := (67108864*g).tdiv a
    |a*t-67108864*g| < a ∧ |t| ≤ 33554432 := by
  dsimp only
  let t := (67108864*g).tdiv a
  have he := Int.tdiv_mul_add_tmod (67108864*g) a
  have h1 := Int.tmod_lt_of_pos (67108864*g) ha
  have h2 := Int.lt_tmod_of_pos (67108864*g) ha
  change t*a + (67108864*g).tmod a = 67108864*g at he
  have hr : |a*t-67108864*g| < a := abs_lt.mpr ⟨by nlinarith only [he,h1], by nlinarith only [he,h2]⟩
  refine ⟨hr, ?_⟩
  obtain ⟨hg1,hg2⟩ := abs_le.mp (show |g| ≤ a by have := abs_nonneg g; omega)
  have hab := abs_le.mp (show |a*t-67108864*g| ≤ a by omega)
  have hgl := (abs_le.mp (show |2*g| ≤ a by simpa [abs_mul] using hg)).1
  have hgu := (abs_le.mp (show |2*g| ≤ a by simpa [abs_mul] using hg)).2
  obtain ⟨hr1,hr2⟩ := abs_lt.mp hr
  apply abs_le.mpr
  constructor
  · by_contra hn
    have H := mul_le_mul_of_nonneg_left (show t ≤ -33554433 by omega) ha.le
    nlinarith only [H,hgl,hr1]
  · by_contra hn
    have H := mul_le_mul_of_nonneg_left (show 33554433 ≤ t by omega) ha.le
    nlinarith only [H,hgu,hr2]

/-- Fixed point denominator, and bound on the nearest projected quotient. -/
theorem projected_round_bound {a c g x y t : Int} (ha : 0 < a) (hac : a ≤ c)
    (hg : 2*|g| ≤ a) (hx : x^2 ≤ a*68718428164) (hy : y^2 ≤ c*68718428164)
    (ht : |t| ≤ 33554432) :
    let den := 67108864*c-t*g
    let num := 67108864*y-t*x
    0 < den ∧ |roundTZ num den| ≤ 524288 := by
  dsimp only
  let den := 67108864*c-t*g
  let num := 67108864*y-t*x
  have hc := ha.trans_le hac
  have htg : |t*g| ≤ 16777216*a := by
    rw [abs_mul]
    have hmul := mul_le_mul_of_nonneg_right ht (abs_nonneg g)
    omega
  have hden : 50331648*c ≤ den := by
    have h := (abs_le.mp htg).2
    dsimp [den]; omega
  have hdpos : 0 < den := by omega
  have hx' := abs_scaled ha hx
  have hy' := abs_scaled hc hy
  have htx : |t*x| ≤ 33554432*262144*c := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_right ht (abs_nonneg x)
    omega
  have hnum : |num| ≤ 67108864*393216*c := by
    dsimp [num]
    have h := abs_sub (67108864*y) (t*x)
    rw [abs_mul, abs_of_nonneg (by decide : (0:Int)≤67108864)] at h
    omega
  have hnumd : |num| ≤ 524288*den := by omega
  refine ⟨hdpos, ?_⟩
  set q := roundTZ num den
  have hres := roundTZ_rem_bound (g:=num) hdpos
  change 2*|num-q*den| ≤ den at hres
  have hqmul : |q*den| ≤ |num|+|num-q*den| := by
    have h := abs_sub num (num-q*den)
    rwa [show num-(num-q*den)=q*den by ring] at h
  rw [abs_mul,abs_of_pos hdpos] at hqmul
  by_contra hn
  have h := mul_le_mul_of_nonneg_right (show 524289 ≤ |q| by omega) hdpos.le
  nlinarith only [h,hqmul,hnumd,hres,hdpos]

/-- The projected dot product after the approximate quotient is within
511/1000 of the squared Gram--Schmidt norm. -/
theorem projected_residual {a c g x y t q : Int} (ha : 0 < a) (hac : a ≤ c)
    (hg : 2*|g| ≤ a) (hx : x^2 ≤ a*68718428164)
    (hmu : |a*t-67108864*g| < a) (hq : |q| ≤ 524288)
    (hrem : 2*|67108864*y-t*x-q*(67108864*c-t*g)| ≤ 67108864*c-t*g) :
    1000*|a*y-g*x-q*(a*c-g^2)| ≤ 511*(a*c-g^2) := by
  let d := a*c-g^2
  let e := a*y-g*x-q*d
  let eps := a*t-67108864*g
  let rem := 67108864*y-t*x-q*(67108864*c-t*g)
  let den := 67108864*c-t*g
  have hd : 3*a^2 ≤ 4*d := hermite2d_bound ha hac hg
  have hx' := abs_scaled ha hx
  have hqg : |q*g| ≤ 262144*a := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_right hq (abs_nonneg g)
    omega
  have hxx : |x-q*g| ≤ 524288*a := (abs_sub _ _).trans (by omega)
  have heps : |eps| ≤ a := hmu.le
  have h_eps_x : |eps*(x-q*g)| ≤ 524288*a^2 := by
    rw [abs_mul]
    have h := mul_le_mul heps hxx (abs_nonneg _) ha.le
    nlinarith only [h]
  have h_eps_g : 2*|eps*g| ≤ a^2 := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_right heps (abs_nonneg g)
    have h' := mul_le_mul_of_nonneg_left hg ha.le
    nlinarith only [h,h']
  have heq : 67108864*e = a*rem+eps*(x-q*g) := by dsimp [e,d,rem,eps]; ring
  have hdeq : a*den = 67108864*d-eps*g := by dsimp [den,d,eps]; ring
  have he_abs : 67108864*|e| ≤ a*|rem|+|eps*(x-q*g)| := by
    have h := abs_add_le (a*rem) (eps*(x-q*g))
    rw [← heq, abs_mul, abs_of_nonneg (by decide : (0:Int)≤67108864), abs_mul, abs_of_pos ha] at h
    exact h
  have hrem' : 2*|rem| ≤ den := hrem
  have hremmul := mul_le_mul_of_nonneg_left hrem' ha.le
  have hepsg := (abs_le.mp (show |eps*g| ≤ |eps*g| by rfl)).1
  have he2 : 2*67108864*|e| ≤ 67108864*d+1048577*a^2 := by
    nlinarith only [he_abs,h_eps_x,h_eps_g,hremmul,hdeq,hepsg]
  change 1000*|e| ≤ 511*d
  nlinarith only [he2,hd]

/-- The scaled dot and denominator, including rounding bias, fit signed
64-bit under the original squared-norm cap. -/
theorem projected_word_bound {c g x y t : Int} (hc : 0 ≤ c) (hcm : c≤68718428164)
    (hg : |g|≤68718428164) (hx : |x|≤68718428164) (hy : |y|≤68718428164)
    (ht : |t|≤33554432) (htg0 : 0≤t*g) (hden0 : 0≤67108864*c-t*g) :
    |67108864*y-t*x| + |67108864*c-t*g| / 2 < 2^63 := by
  have htx : |t*x|≤33554432*68718428164 := by
    rw [abs_mul]
    exact mul_le_mul ht hx (abs_nonneg x) (by decide)
  have htg : |t*g|≤33554432*68718428164 := by
    rw [abs_mul]
    exact mul_le_mul ht hg (abs_nonneg g) (by decide)
  have hn := abs_sub (67108864*y) (t*x)
  have hd := abs_sub (67108864*c) (t*g)
  rw [abs_mul,abs_of_nonneg (by decide : (0:Int)≤67108864)] at hn hd
  rw [abs_of_nonneg hc] at hd
  change |t*x| ≤ 2305807824975822848 at htx
  change |t*g| ≤ 2305807824975822848 at htg
  rw [abs_of_nonneg hden0]
  omega

/-- The residual norm for a two-vector lattice, in Gram coordinates. -/
def cvpCost (n a c g x y i j : Int) : Int :=
  n + a*i^2 + c*j^2 + 2*g*i*j - 2*x*i - 2*y*j

/-- A fixed-point projected center with residual at most 0.511 D needs
only the three adjacent coefficient values in exact rank-two CVP. -/
theorem cvp2_three_candidates {n a c g x y q r i j : Int}
    (ha : 0 < a) (hac : a ≤ c) (hg : 2*|g| ≤ a)
    (he : 1000*|a*y-g*x-q*(a*c-g^2)| ≤ 511*(a*c-g^2))
    (hr : 2*|x-g*q-a*r| ≤ a) (hj : 2 ≤ |j-q|) :
    cvpCost n a c g x y r q < cvpCost n a c g x y i j := by
  let d := a*c-g^2
  let e := a*y-g*x-q*d
  let k := j-q
  have hd : 3*a^2 ≤ 4*d := hermite2d_bound ha hac hg
  have hd0 : 0 < d := by nlinarith only [hd, sq_pos_of_pos ha]
  change 1000*|e| ≤ 511*d at he
  change 2 ≤ |k| at hj
  have hkk : 2*|k| ≤ k^2 := by
    have h := mul_nonneg (show 0 ≤ |k|-2 by omega) (abs_nonneg k)
    nlinarith only [h, sq_abs k]
  have hDk := mul_le_mul_of_nonneg_left hkk hd0.le
  have hDk2 := mul_le_mul_of_nonneg_left hj hd0.le
  have hek : 1000*(e*k) ≤ 511*d*|k| := by
    have h := mul_le_mul_of_nonneg_right he (abs_nonneg k)
    have h2 := le_abs_self (e*k)
    rw [abs_mul] at h2
    nlinarith only [h,h2]
  have hgain : d ≤ d*k^2-2*e*k := by
    set A := d*|k|
    set B := d*k^2
    set E := e*k
    have hb : 2*A≤B := by simpa [A,B,mul_assoc,mul_comm,mul_left_comm] using hDk
    have ha2 : 2*d≤A := by simpa [A,mul_comm] using hDk2
    have he2 : 1000*E≤511*A := by simpa [A,E,mul_assoc] using hek
    have hfinal : d≤B-2*E := by omega
    dsimp [B,E] at hfinal
    linarith only [hfinal]
  have hres : 4*(a*r+g*q-x)^2 ≤ a^2 := by
    have h := mul_nonneg (show 0 ≤ a-2*(x-g*q-a*r) by have := abs_le.mp (show |2*(x-g*q-a*r)| ≤ a by simpa [abs_mul] using hr); omega)
      (show 0 ≤ a+2*(x-g*q-a*r) by have := abs_le.mp (show |2*(x-g*q-a*r)| ≤ a by simpa [abs_mul] using hr); omega)
    nlinarith only [h]
  have hid : a*(cvpCost n a c g x y i j-cvpCost n a c g x y r q) =
      (a*i+g*j-x)^2-(a*r+g*q-x)^2 + d*k^2-2*e*k := by
    unfold cvpCost; dsimp [d,k,e]; ring
  have hpos : 0 < a*(cvpCost n a c g x y i j-cvpCost n a c g x y r q) := by
    nlinarith only [hid,hgain,hres,hd,sq_nonneg (a*i+g*j-x),sq_pos_of_pos ha]
  have hh := pos_of_mul_pos_right hpos ha.le
  omega

/-- Nearest integer rounding on the first vector optimizes the scalar cost
for each fixed second coefficient. -/
theorem cvp2_first_optimal {n a c g x y i j r : Int} (ha : 0<a)
    (hr : 2*|x-g*j-a*r|≤a) : cvpCost n a c g x y r j≤cvpCost n a c g x y i j := by
  let k := i-r
  let e := x-g*j-a*r
  change 2*|e|≤a at hr
  have hkk : |k|≤k^2 := by
    by_cases hz : k=0
    · simp [hz]
    · have h1 : 1≤|k| := by have hp : 0 < |k| := abs_pos.mpr hz; omega
      have hm := mul_nonneg (show 0≤|k|-1 by omega) (abs_nonneg k)
      nlinarith only [hm,sq_abs k]
  have h1 := mul_le_mul_of_nonneg_left hkk ha.le
  have h2 := mul_le_mul_of_nonneg_right hr (abs_nonneg k)
  have h3 := le_abs_self (e*k)
  rw [abs_mul] at h3
  have hid : cvpCost n a c g x y i j-cvpCost n a c g x y r j = a*k^2-2*e*k := by
    unfold cvpCost; dsimp [e,k]; ring
  nlinarith only [h1,h2,h3,hid]

/-- The final weak rank-four visit has a bounded orthogonality defect.
Here d is the three-vector Gram determinant and D the four-vector Gram
determinant. The projection covering-radius estimate is the hypothesis hcover. -/
theorem weak_determinant_bound {a b c n d D : Int}
    (_ha : 0<a) (_hb : 0<b) (_hc : 0<c) (hn : 0<n) (hd : 0<d)
    (hac : a≤c) (hbc : b≤c) (hp : a*b*c≤2*d)
    (hw : 4*c≤5*n) (hcover : (4*n-a-b-c)*d≤4*D) :
    a*b*c*n≤32*D := by
  have h1 : n≤4*(4*n-a-b-c) := by omega
  have h2 := mul_le_mul_of_nonneg_right h1 hd.le
  have h3 := mul_le_mul_of_nonneg_right hp hn.le
  nlinarith only [h2,h3,hcover]

/-- Cramer's rule plus Hadamard gives z²D ≤ product for a shortest vector.
The weak-phase bound then restricts every integer coefficient to [-5,5]. -/
theorem weak_coefficient_bound {z D P : Int} (hd : 0<D)
    (hcramer : z^2*D≤P) (hp : P≤32*D) : |z|≤5 := by
  by_contra hn
  have h6 : 6≤|z| := by omega
  have hsq : 36≤z^2 := by
    have h := mul_nonneg (show 0≤|z|-6 by omega) (show 0≤|z|+6 by positivity)
    nlinarith only [h,sq_abs z]
  have h := mul_le_mul_of_nonneg_right hsq hd.le
  nlinarith only [h,hcramer,hp,hd]

/-- Product potential for the strong phase, counted separately from the
one bounded enumeration. -/
theorem strong_product_power (P : Nat → Nat) (m : Nat)
    (hs : ∀ i<m, 5*P (i+1)≤4*P i) : 5^m * P m ≤ 4^m * P 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 := ih (fun i hi => hs i (by omega))
    have h1 := Nat.mul_le_mul_left (5^m) (hs m (by omega))
    have h2 := Nat.mul_le_mul_left 4 h0
    calc
      5^(m+1)*P (m+1) = 5^m*(5*P (m+1)) := by rw [pow_succ]; ring
      _ ≤ 5^m*(4*P m) := h1
      _ = 4*(5^m*P m) := by ring
      _ ≤ 4*(4^m*P 0) := h2
      _ = 4^(m+1)*P 0 := by rw [pow_succ]; ring

/-- At most 335 strict rank-four replacements before the weak/terminal visit. -/
theorem strong_visits_le_335 (P : Nat → Nat) (m : Nat)
    (h0 : P 0 ≤ 68718428164^3) (hp : ∀ i≤m, 1≤P i)
    (hs : ∀ i<m, 5*P (i+1)≤4*P i) : m≤335 := by
  by_contra hn
  have hm : 336≤m := by omega
  have h := strong_product_power P 336 (fun i hi => hs i (by omega))
  have h1 := Nat.mul_le_mul_left (5^336) (hp 336 hm)
  have h2 := Nat.mul_le_mul_left (4^336) h0
  have hbad : 68718428164^3 * 4^336 < (5:Nat)^336 := by decide
  have h3 : 5^336 ≤ 4^336*(68718428164^3) := by simpa using h1.trans (h.trans h2)
  exact (not_le_of_gt (by simpa [Nat.mul_comm] using hbad)) h3

/-- The rational target rounds the optimal length multiplier 2^(1/4) upward. -/
theorem gamma4_rational : 4*(1000000000:Int)^8 ≤ 1189207116^8 := by decide

/-- The arithmetic step in Mordell's dimension-four Hermite bound. `D` is
squared covolume; `s` and `t` are the primal and dual squared minima.
The two hypotheses are the dimension-three bounds on the orthogonal
primitive sublattices. Their lattice-geometric derivation is separate. -/
theorem mordell4_arithmetic {s t D : ℝ} (hs : 0<s) (ht : 0<t) (hD : 0<D)
    (hp : s^3 ≤ 2*D*t) (hd : D*t^3 ≤ 2*s) : s^4≤4*D := by
  have hm := mul_le_mul hp hd (by positivity) (by positivity)
  have he : D*(s*t)^3 ≤ D*(4*(s*t)) := by nlinarith only [hm]
  have h1 := le_of_mul_le_mul_left he hD
  have hst : 0<s*t := mul_pos hs ht
  have h2 : (s*t)^2≤4 := by
    have hh : (s*t)*((s*t)^2)≤(s*t)*4 := by nlinarith only [h1]
    exact le_of_mul_le_mul_left hh hst
  have h3 : s*t≤2 := by
    by_contra hn
    have hh := mul_pos (show 0<s*t-2 by linarith) (show 0<s*t+2 by positivity)
    nlinarith only [hh,h2]
  have h4 := mul_le_mul_of_nonneg_right hp hs.le
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0≤2*D by positivity)
  nlinarith only [h4,h5]

/-- The quotient computed after common power-of-two truncation is accurate
 to 0.51, provided the truncated denominator dominates the quotient.
 The zero-shift case is ordinary exact rounding. -/
theorem scale128_residual {F N D np dp q : Int} (hF : 0<F) (hD : 0<D) (hdp : 0<dp)
    (hn : 0≤N-F*np) (hn' : N-F*np<F) (hd : 0≤D-F*dp) (hd' : D-F*dp<F)
    (hsmall : 100*(1+|q|)≤dp) (hr : 2*|np-q*dp|≤dp) :
    100*|N-q*D|≤51*D := by
  let rn := N-F*np
  let rd := D-F*dp
  have hnr : |rn|≤F := by rw [abs_of_nonneg hn]; exact hn'.le
  have hdr : |rd|≤F := by rw [abs_of_nonneg hd]; exact hd'.le
  have hqrd : |q*rd|≤|q| * F := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdr (abs_nonneg q)
  have he : |rn-q*rd|≤F*(1+|q|) := (abs_sub _ _).trans (by nlinarith only [hnr,hqrd])
  have hid : N-q*D=F*(np-q*dp)+(rn-q*rd) := by dsimp [rn,rd]; ring
  have hab := abs_add_le (F*(np-q*dp)) (rn-q*rd)
  rw [← hid, abs_mul, abs_of_pos hF] at hab
  have h1 := mul_le_mul_of_nonneg_left hr hF.le
  have h2 := mul_le_mul_of_nonneg_left hsmall hF.le
  have h3 : F*dp≤D := by omega
  nlinarith only [hab,h1,h2,h3,he]

/-- The projected coordinate of an exact closest vector is necessarily among
q-1, q, q+1, from the covering-radius bound (rank 3: 5/4 times d3) and
 the error guarantee of the scaled quotient. -/
theorem projected_center_three {N D q z : Int} (hd : 0<D)
    (hq : 100*|N-D*q|≤51*D) (hz : 4*(N-D*z)^2≤5*D^2) : |z-q|≤1 := by
  by_contra hn
  have hz2 : 2≤|z-q| := by omega
  have h1 := mul_le_mul_of_nonneg_left hz2 hd.le
  have h := abs_sub (N-D*q) (N-D*z)
  rw [show N-D*q-(N-D*z)=D*(z-q) by ring, abs_mul, abs_of_pos hd] at h
  have h2 : 149*D≤100*|N-D*z| := by omega
  have hh := mul_nonneg (show 0≤100*|N-D*z|-149*D by omega)
    (show 0≤100*|N-D*z|+149*D by positivity)
  nlinarith only [hh,sq_abs (N-D*z),hz,sq_pos_of_pos hd]

/-- For the 97/128 weak-phase threshold, the last Gram-Schmidt norm
is at least 1/97 of the current fourth squared norm. d = prefix Gram
 determinant; D = full Gram determinant. -/
theorem weak_last_projection {a b c n d D : Int} (hd : 0<d)
    (hac : a≤c) (hbc : b≤c) (hw : 97*c≤128*n)
    (hcover : (4*n-a-b-c)*d≤4*D) : n*d≤97*D := by
  have h1 : 4*n≤97*(4*n-a-b-c) := by omega
  have h2 := mul_le_mul_of_nonneg_right h1 hd.le
  nlinarith only [h2,hcover]

/-- A shortest vector's last coefficient lies between -9 and 9.  The
orthogonal projection inequality is hproj, with squared length N≤n. -/
theorem weak_last_coefficient {z D d n N : Int} (hD : 0<D) (hd : 0<d)
    (hlen : N≤n) (hproj : z^2*D≤N*d) (hw : n*d≤97*D) : |z|≤9 := by
  have h := mul_le_mul_of_nonneg_right hlen hd.le
  by_contra hn
  have hz : 10≤|z| := by omega
  have hsq : 100≤z^2 := by
    have hh := mul_nonneg (show 0≤|z|-10 by omega) (show 0≤|z|+10 by positivity)
    nlinarith only [hh,sq_abs z]
  have h3 := mul_le_mul_of_nonneg_right hsq hD.le
  nlinarith only [h,h3,hproj,hw,hD]

/-- Generic positive-product accounting (ratio m/n). -/
theorem ratio_product_power (P : Nat → Nat) (m n k : Nat)
    (hs : ∀ i<k, m*P (i+1)≤n*P i) : m^k * P k ≤ n^k * P 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 := ih (fun i hi => hs i (by omega))
    have h1 := Nat.mul_le_mul_left (m^k) (hs k (by omega))
    have h2 := Nat.mul_le_mul_left n h0
    calc
      m^(k+1)*P (k+1) = m^k*(m*P (k+1)) := by rw [pow_succ]; ring
      _ ≤ m^k*(n*P k) := h1
      _ = n*(m^k*P k) := by ring
      _ ≤ n*(n^k*P 0) := h2
      _ = n^(k+1)*P 0 := by rw [pow_succ]; ring

/-- Strong top-rank bound for the final 97/128 threshold. -/
theorem strong_visits_le_269 (P : Nat → Nat) (k : Nat)
    (h0 : P 0 ≤ 68718428164^3) (hp : ∀ i≤k, 1≤P i)
    (hs : ∀ i<k, 128*P (i+1)≤97*P i) : k≤269 := by
  by_contra hn
  have hk : 270≤k := by omega
  have h := ratio_product_power P 128 97 270 (fun i hi => hs i (by omega))
  have h1 := Nat.mul_le_mul_left (128^270) (hp 270 hk)
  have h2 := Nat.mul_le_mul_left (97^270) h0
  have hbad : 97^270 * 68718428164^3 < (128:Nat)^270 := by decide
  have h3 : 128^270 ≤ 97^270*68718428164^3 := by simpa using h1.trans (h.trans h2)
  exact (not_le_of_gt hbad) h3

/-- Every disjoint half-product event consumes one of 143 global halvings. -/
theorem global_halvings_le_143 (P : Nat → Nat) (k : Nat)
    (h0 : P 0 ≤ 68718428164^4) (hp : ∀ i≤k, 1≤P i)
    (hs : ∀ i<k, 2*P (i+1)≤P i) : k≤143 := by
  by_contra hn
  have hk : 144≤k := by omega
  have h := ratio_product_power P 2 1 144 (fun i hi => by simpa using hs i (by omega))
  have h1 := Nat.mul_le_mul_left (2^144) (hp 144 hk)
  have hbad : 68718428164^4 < (2:Nat)^144 := by decide
  have h2 : 2^144≤P 0 := by simpa using h1.trans h
  exact (not_le_of_gt hbad) (h2.trans h0)

/-- A common right-shift by eight bits leaves a large divisor whenever
scaling was needed. With a true quotient at most 2^23, the scaled
numerator is at most 2^23*(dp+1), so a 54-bit maximum implies a divisor
of at least 2^31-1. -/
theorem scale128_divisor_large {np dp : Int}
    (hr : np≤8388608*(dp+1)) (hmax : 18014398509481984≤np ∨ 18014398509481984≤dp) :
    2147483647≤dp := by omega

/-- The nonnegative rounded scaled quotient is small enough for the
residual-error theorem. -/
theorem scale128_small_hypothesis {np dp q : Int} (hq : 0≤q)
    (hd : 2147483647≤dp) (hn : np≤8388608*(dp+1))
    (hr : 2*|np-q*dp|≤dp) : 100*(1+|q|)≤dp := by
  have h : q≤8388609 := by
    by_contra hb
    have h1 := mul_le_mul_of_nonneg_right (show 8388610≤q by omega) (show 0≤dp by omega)
    have h2 := (abs_le.mp (show |2*(np-q*dp)|≤dp by simpa [abs_mul] using hr)).1
    nlinarith only [h1,h2,hn,hd]
  rw [abs_of_nonneg hq]
  omega

/-- The two-word cofactor calculation used by `cvp3_exact` is the
Gram determinant and the numerator of the last projected coefficient.
The latter is the determinant with the last column replaced by the target. -/
theorem cvp3_cofactor_identities (a c b g f h x y z : Int) :
    let C0 := a*c-g^2
    let C1 := g*h-c*f
    let C2 := g*f-a*h
    C0*b+C1*f+C2*h = a*(c*b-h^2)-g*(g*b-h*f)+f*(g*h-c*f) ∧
    C0*z+C1*x+C2*y = a*(c*z-h*y)-g*(g*z-h*x)+f*(g*y-c*x) := by
  dsimp; constructor <;> ring

/-- The same cofactor numerator and denominator are obtained by eliminating
the first two Gram-Schmidt coordinates, with no numerical approximation. -/
theorem projected_cvp3_identity (a c b g f h x y z : ℚ)
    (ha : a≠0) (hd : a*c-g^2≠0) :
    let C0 := a*c-g^2
    let C1 := g*h-c*f
    let C2 := g*f-a*h
    (z-f*x/a-(h-g*f/a)*(y-g*x/a)/(c-g^2/a))*C0 = C0*z+C1*x+C2*y ∧
    (b-f^2/a-(h-g*f/a)^2/(c-g^2/a))*C0 = C0*b+C1*f+C2*h := by
  dsimp only
  have hh : c-g^2/a≠0 := by
    intro hz
    have he : a*(c-g^2/a)=a*c-g^2 := by field_simp [ha]
    rw [hz,mul_zero] at he
    exact hd he.symm
  constructor <;> field_simp [ha,hh] <;> ring

end HermiteSVP.Rank4Cycles
#print axioms HermiteSVP.Rank4Cycles.cvp2_three_candidates
#print axioms HermiteSVP.Rank4Cycles.cvp2_first_optimal
#print axioms HermiteSVP.Rank4Cycles.projected_word_bound
#print axioms HermiteSVP.Rank4Cycles.weak_determinant_bound
#print axioms HermiteSVP.Rank4Cycles.weak_coefficient_bound
#print axioms HermiteSVP.Rank4Cycles.strong_visits_le_335

#print axioms HermiteSVP.Rank4Cycles.mordell4_arithmetic

#print axioms HermiteSVP.Rank4Cycles.scale128_residual
#print axioms HermiteSVP.Rank4Cycles.projected_center_three
#print axioms HermiteSVP.Rank4Cycles.weak_last_projection
#print axioms HermiteSVP.Rank4Cycles.weak_last_coefficient
#print axioms HermiteSVP.Rank4Cycles.strong_visits_le_269
#print axioms HermiteSVP.Rank4Cycles.global_halvings_le_143

#print axioms HermiteSVP.Rank4Cycles.scale128_small_hypothesis

#print axioms HermiteSVP.Rank4Cycles.projected_cvp3_identity
