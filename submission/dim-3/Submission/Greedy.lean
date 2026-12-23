import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 1000000

/-!
# Mathematics layer of the dim-3 greedy-reduction certificate

The submitted RV64IM program keeps a basis `b_0 .. b_{k-1}` of the input lattice and
repeatedly replaces `b_r` by `b_r + i*b_s + j*b_t` (`r != s`, `r != t`, `i,j` in
`{-1,0,1}`) whenever that is strictly shorter, then outputs the shortest `b_r`.

On exit no such replacement shortens anything. Relabelling the basis by increasing
norm and writing the Gram data as
  a = <b1,b1>, g = <b1,b2>, b = <b2,b2>, c1 = <b3,b1>, c2 = <b3,b2>, c = <b3,b3>
the exit state gives `a <= b <= c`, `|2g| <= a`, and local optimality of `b3` against
`i*b1 + j*b2`. `pi_bound` and `hermite_chain` turn that into `27*a^3 <= 64*det(G)`,
and `length_bound_three` turns that into the scored inequality with
`gamma = 9863382151/8541939510 >= 2/sqrt 3`.
-/



/-!
Feasibility probe for the dim-3 certified reduction.

Gram data of a basis (b1,b2,b3):
  a = <b1,b1>, g = <b1,b2>, b = <b2,b2>, c1 = <b3,b1>, c2 = <b3,b2>, c = <b3,b3>.
  d2 = a*b - g^2  (= a * ||b2*||^2),  e = a*c2 - g*c1  (= a * <b3,b2*>).
-/

/-- Rounding: from `|x| ≤ m`, `m > 0`, some `q ∈ {-1,0,1}` has `|2(x - q*m)| ≤ m`. -/
theorem round_once (x m : ℤ) (hx : -m ≤ x) (hx' : x ≤ m) :
    ∃ q : ℤ, -1 ≤ q ∧ q ≤ 1 ∧ -m ≤ 2*(x - q*m) ∧ 2*(x - q*m) ≤ m := by
  rcases le_or_gt (2*x) m with h1 | h1
  · rcases le_or_gt (-m) (2*x) with h2 | h2
    · exact ⟨0, by norm_num, by norm_num, by linarith, by linarith⟩
    · exact ⟨-1, by norm_num, by norm_num, by linarith, by linarith⟩
  · exact ⟨1, by norm_num, by norm_num, by linarith, by linarith⟩

/-- Two half-range bounds give the quadratic bound. -/
theorem abs_quad (a d2 x y : ℤ) (ha : 0 ≤ a) (hd2 : 0 ≤ d2)
    (hx1 : -a ≤ 2*x) (hx2 : 2*x ≤ a) (hy1 : -d2 ≤ 2*y) (hy2 : 2*y ≤ d2) :
    4*(d2*x^2 + y^2) ≤ d2*(a^2 + d2) := by
  have h1 : 4*x^2 ≤ a^2 := by nlinarith
  have h2 : 4*y^2 ≤ d2^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hd2]

/-- The projection bound: if `b3` is no longer than `b3 + i*b1 + j*b2` for all
`i,j ∈ {-1,0,1}` and `(b1,b2)` is Lagrange reduced, then the squared length of the
projection of `b3` on `span(b1,b2)` is at most `(D1 + D2)/4`. -/
theorem pi_bound (a g b c1 c2 : ℤ) (ha : 0 < a) (hab : a ≤ b)
    (hg1 : 2*g ≤ a) (hg2 : -a ≤ 2*g)
    (hbox : ∀ i j : ℤ, -1 ≤ i → i ≤ 1 → -1 ≤ j → j ≤ 1 →
      0 ≤ 2*(i*c1+j*c2) + i^2*a + j^2*b + 2*i*j*g) :
    4*((a*b-g^2)*c1^2 + (a*c2-g*c1)^2) ≤ (a*b-g^2)*(a^2 + (a*b-g^2)) := by
  have hc1a : 2*c1 ≤ a := by
    have := hbox (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num); linarith
  have hc1b : -a ≤ 2*c1 := by
    have := hbox 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num); linarith
  have hc2a : 2*c2 ≤ b := by
    have := hbox 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num); linarith
  have hc2b : -b ≤ 2*c2 := by
    have := hbox 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num); linarith
  have h4g : 4*g^2 ≤ a^2 := by nlinarith
  have habpos : 0 < a*b := by nlinarith
  have hd2lo : 4*(a*b-g^2) ≥ 3*(a*b) := by nlinarith
  have hd2pos : 0 < a*b-g^2 := by linarith
  -- |e| ≤ d2
  have he1 : a*c2 - g*c1 ≤ a*b-g^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hc2a (le_of_lt ha),
      mul_nonneg (by linarith : (0:ℤ) ≤ a - 2*c1) (by linarith : (0:ℤ) ≤ a - 2*g),
      mul_nonneg (by linarith : (0:ℤ) ≤ a + 2*c1) (by linarith : (0:ℤ) ≤ a + 2*g)]
  have he2 : -(a*b-g^2) ≤ a*c2 - g*c1 := by
    nlinarith [mul_le_mul_of_nonneg_left hc2b (le_of_lt ha),
      mul_nonneg (by linarith : (0:ℤ) ≤ a - 2*c1) (by linarith : (0:ℤ) ≤ a + 2*g),
      mul_nonneg (by linarith : (0:ℤ) ≤ a + 2*c1) (by linarith : (0:ℤ) ≤ a - 2*g)]
  obtain ⟨q, hqlo, hqhi, hq1, hq2⟩ := round_once (a*c2 - g*c1) (a*b-g^2) he2 he1
  -- |c1 - q*g| ≤ a
  have hqg1 : 2*(q*g) ≤ a := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 1 - q) (by linarith : (0:ℤ) ≤ a + 2*g),
      mul_nonneg (by linarith : (0:ℤ) ≤ 1 + q) (by linarith : (0:ℤ) ≤ a - 2*g)]
  have hqg2 : -a ≤ 2*(q*g) := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 1 - q) (by linarith : (0:ℤ) ≤ a - 2*g),
      mul_nonneg (by linarith : (0:ℤ) ≤ 1 + q) (by linarith : (0:ℤ) ≤ a + 2*g)]
  obtain ⟨p, hplo, hphi, hp1, hp2⟩ := round_once (c1 - q*g) a (by linarith) (by linarith)
  have hbpq := hbox (-p) (-q) (by linarith) (by linarith) (by linarith) (by linarith)
  -- one box step, in projected coordinates
  have hstep : (a*b-g^2)*c1^2 + (a*c2-g*c1)^2
      ≤ (a*b-g^2)*(c1 - q*g - p*a)^2 + ((a*c2-g*c1) - q*(a*b-g^2))^2 := by
    have hid : (a*b-g^2)*(c1 - q*g - p*a)^2 + ((a*c2-g*c1) - q*(a*b-g^2))^2
        - ((a*b-g^2)*c1^2 + (a*c2-g*c1)^2)
        = a*(a*b-g^2)*(2*((-p)*c1+(-q)*c2) + (-p)^2*a + (-q)^2*b + 2*(-p)*(-q)*g) := by
      ring
    have hmul : 0 ≤ a*(a*b-g^2)*(2*((-p)*c1+(-q)*c2) + (-p)^2*a + (-q)^2*b + 2*(-p)*(-q)*g) :=
      mul_nonneg (by positivity) hbpq
    linarith [hid, hmul]
  have := abs_quad a (a*b-g^2) (c1 - q*g - p*a) ((a*c2-g*c1) - q*(a*b-g^2))
    (le_of_lt ha) (le_of_lt hd2pos) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith [hstep, this]

/-- From the projection bound to the Hermite bound: `64 * det G ≥ 27 * a^3`. -/
theorem hermite_chain (a g b c c1 c2 : ℤ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hg1 : 2*g ≤ a) (hg2 : -a ≤ 2*g)
    (hpi : 4*((a*b-g^2)*c1^2 + (a*c2-g*c1)^2) ≤ (a*b-g^2)*(a^2 + (a*b-g^2))) :
    27*a^3 ≤ 64*(c*(a*b-g^2) - (b*c1^2 - 2*g*c1*c2 + a*c2^2)) := by
  have h4g : 4*g^2 ≤ a^2 := by nlinarith
  have habpos : 0 < a*b := by nlinarith
  have hd2pos : 0 < a*b-g^2 := by nlinarith
  have hid : a*(b*c1^2 - 2*g*c1*c2 + a*c2^2) = (a*b-g^2)*c1^2 + (a*c2-g*c1)^2 := by ring
  -- 4*a*det ≥ d2*(4ab - a^2 - d2)
  have hdet : 4*a*(c*(a*b-g^2) - (b*c1^2 - 2*g*c1*c2 + a*c2^2))
      ≥ (a*b-g^2)*(4*(a*b) - a^2 - (a*b-g^2)) := by
    have hcb : 0 ≤ (c - b)*(a*b-g^2) := mul_nonneg (by linarith) (le_of_lt hd2pos)
    nlinarith [hid, hpi, hcb, ha]
  -- 16*d2*(4ab - a^2 - d2) ≥ 27*a^4 via (4s-M)(3M-4s) ≥ 0 with M = 4ab - a^2
  have hA : 0 ≤ 4*(a*b-g^2) - (4*(a*b) - a^2) := by nlinarith
  have hB : 0 ≤ 3*(4*(a*b) - a^2) - 4*(a*b-g^2) := by nlinarith
  have hM : 3*a^2 ≤ 4*(a*b) - a^2 := by nlinarith
  have hsq : 9*a^4 ≤ (4*(a*b) - a^2)^2 := by nlinarith
  have hquad : 16*((a*b-g^2)*(4*(a*b) - a^2 - (a*b-g^2))) ≥ 27*a^4 := by
    nlinarith [mul_nonneg hA hB, hsq]
  nlinarith [hdet, hquad, ha]


/-- Dimension three. Bridge from the integer certificate `27*n2^3 ≤ 64*d^2` to the scored bound
`sqrt n2 ≤ (A/B) * |d|^(1/3)`, with `A/B = 9863382151/8541939510 ≥ 2/√3`. -/
theorem length_bound_three (n2 d : ℤ) (hn : 0 ≤ n2) (h : 27*n2^3 ≤ 64*d^2) :
    Real.sqrt (n2 : ℝ) ≤ (9863382151 : ℝ)/8541939510 * ((|d| : ℤ) : ℝ) ^ ((3:ℝ)⁻¹) := by
  have hdabs : (0:ℝ) ≤ ((|d| : ℤ) : ℝ) := by positivity
  set γ : ℝ := (9863382151 : ℝ)/8541939510 with hγdef
  set x : ℝ := ((|d| : ℤ) : ℝ) ^ ((3:ℝ)⁻¹) with hxdef
  have hγpos : 0 < γ := by rw [hγdef]; norm_num
  have hγ2 : (4:ℝ)/3 ≤ γ^2 := by rw [hγdef]; norm_num
  have hxpos : 0 ≤ x := Real.rpow_nonneg hdabs _
  have hx3 : x ^ (3:ℕ) = ((|d| : ℤ) : ℝ) := by
    rw [hxdef]; exact Real.rpow_inv_natCast_pow hdabs (by norm_num)
  have hd2 : (((|d| : ℤ) : ℝ))^2 = (d : ℝ)^2 := by
    push_cast [abs_mul_abs_self]
    rw [sq_abs]
  have hnR : (0:ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hn
  have hfromh : (27:ℝ) * (n2:ℝ)^3 ≤ 64 * (d:ℝ)^2 := by exact_mod_cast h
  clear_value γ x
  -- n2 ≤ γ^2 * x^2
  have hkey : (n2 : ℝ) ≤ γ^2 * x^2 := by
    by_contra hc
    push_neg at hc
    have h0 : (0:ℝ) ≤ γ^2 * x^2 := by positivity
    have hvpos : (0:ℝ) < (n2:ℝ) := lt_of_le_of_lt h0 hc
    have hfac : (0:ℝ) < (n2:ℝ)^2 + (γ^2*x^2)*(n2:ℝ) + (γ^2*x^2)^2 := by positivity
    have hcube : (γ^2*x^2)^3 < (n2:ℝ)^3 := by
      nlinarith [mul_pos (sub_pos.2 hc) hfac]
    have hx6 : (x^2)^3 = (((|d| : ℤ) : ℝ))^2 := by
      have h1 : (x^(3:ℕ))^2 = (((|d| : ℤ) : ℝ))^2 := by rw [hx3]
      calc (x^2)^3 = (x^(3:ℕ))^2 := by ring
        _ = (((|d| : ℤ) : ℝ))^2 := h1
    have hq : (0:ℝ) ≤ (γ^2)^2 + ((4:ℝ)/3)*γ^2 + ((4:ℝ)/3)^2 := by positivity
    have h1 : ((4:ℝ)/3)^3 ≤ (γ^2)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hγ2) hq]
    have hge : (64:ℝ)/27 * (((|d| : ℤ) : ℝ))^2 ≤ (γ^2*x^2)^3 := by
      calc (64:ℝ)/27 * (((|d| : ℤ) : ℝ))^2 = ((4:ℝ)/3)^3 * (x^2)^3 := by rw [hx6]; ring
        _ ≤ (γ^2)^3 * (x^2)^3 := by
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (γ^2*x^2)^3 := by ring
    rw [hd2] at hge
    linarith
  calc Real.sqrt (n2:ℝ) ≤ Real.sqrt (γ^2*x^2) := Real.sqrt_le_sqrt hkey
    _ = γ * x := by
        rw [show γ^2*x^2 = (γ*x)^2 by ring]
        exact Real.sqrt_sq (by positivity)


/-! ## Dimension two and dimension one -/

/-- At `k = 2` the exit state gives `a ≤ b` and `|2g| ≤ a`, hence `3*a^2 ≤ 4*det^2`. -/
theorem lagrange_chain (a g b : ℤ) (ha : 0 < a) (hab : a ≤ b)
    (hg1 : 2*g ≤ a) (hg2 : -a ≤ 2*g) : 3*a^2 ≤ 4*(a*b - g^2) := by
  nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ a - 2*g) (by linarith : (0:ℤ) ≤ a + 2*g)]

theorem length_bound_two (n2 d : ℤ) (hn : 0 ≤ n2) (h : 3*n2^2 ≤ 4*d^2) :
    Real.sqrt (n2 : ℝ) ≤ (9863382151 : ℝ)/8541939510 * ((|d| : ℤ) : ℝ) ^ ((2:ℝ)⁻¹) := by
  have hdabs : (0:ℝ) ≤ ((|d| : ℤ) : ℝ) := by positivity
  set γ : ℝ := (9863382151 : ℝ)/8541939510 with hγdef
  set x : ℝ := ((|d| : ℤ) : ℝ) ^ ((2:ℝ)⁻¹) with hxdef
  have hγpos : 0 < γ := by rw [hγdef]; norm_num
  have hγ4 : (4:ℝ)/3 ≤ (γ^2)^2 := by rw [hγdef]; norm_num
  have hxpos : 0 ≤ x := Real.rpow_nonneg hdabs _
  have hx2 : x ^ (2:ℕ) = ((|d| : ℤ) : ℝ) := by
    rw [hxdef]; exact Real.rpow_inv_natCast_pow hdabs (by norm_num)
  have hd2 : (((|d| : ℤ) : ℝ))^2 = (d : ℝ)^2 := by push_cast [abs_mul_abs_self]; rw [sq_abs]
  have hnR : (0:ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hn
  have hfromh : (3:ℝ) * (n2:ℝ)^2 ≤ 4 * (d:ℝ)^2 := by exact_mod_cast h
  clear_value γ x
  have hkey : (n2 : ℝ) ≤ γ^2 * x^2 := by
    by_contra hc
    push_neg at hc
    have h0 : (0:ℝ) ≤ γ^2 * x^2 := by positivity
    have hsq : (γ^2*x^2)^2 < (n2:ℝ)^2 := by nlinarith
    have hx4 : (x^2)^2 = (((|d| : ℤ) : ℝ))^2 := by
      calc (x^2)^2 = (x^(2:ℕ))^2 := by ring
        _ = (((|d| : ℤ) : ℝ))^2 := by rw [hx2]
    have hge : (4:ℝ)/3 * (((|d| : ℤ) : ℝ))^2 ≤ (γ^2*x^2)^2 := by
      calc (4:ℝ)/3 * (((|d| : ℤ) : ℝ))^2 = (4:ℝ)/3 * (x^2)^2 := by rw [hx4]
        _ ≤ (γ^2)^2 * (x^2)^2 := by exact mul_le_mul_of_nonneg_right hγ4 (by positivity)
        _ = (γ^2*x^2)^2 := by ring
    rw [hd2] at hge
    linarith
  calc Real.sqrt (n2:ℝ) ≤ Real.sqrt (γ^2*x^2) := Real.sqrt_le_sqrt hkey
    _ = γ * x := by
        rw [show γ^2*x^2 = (γ*x)^2 by ring]
        exact Real.sqrt_sq (by positivity)

/-- At `k = 1` the single basis vector is the determinant itself. -/
theorem length_bound_one (d : ℤ) (hd : d ≠ 0) :
    Real.sqrt ((d^2 : ℤ) : ℝ) ≤ (9863382151 : ℝ)/8541939510 * ((|d| : ℤ) : ℝ) ^ ((1:ℝ)⁻¹) := by
  have hdabs : (0:ℝ) ≤ ((|d| : ℤ) : ℝ) := by positivity
  have h1 : ((|d| : ℤ) : ℝ) ^ ((1:ℝ)⁻¹) = ((|d| : ℤ) : ℝ) := by
    norm_num
  have h2 : Real.sqrt ((d^2 : ℤ) : ℝ) = ((|d| : ℤ) : ℝ) := by
    push_cast
    rw [Real.sqrt_sq_eq_abs]
  rw [h1, h2]
  nlinarith [hdabs]

