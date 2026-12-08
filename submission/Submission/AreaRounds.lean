import Submission.ReduceMath

namespace HermiteSVP.PlanarReduction

/-- The dominant coordinate of the residual has magnitude at most `m/2`. The
 determinant controls the transverse coordinate and bounds the next column. -/
private theorem coordinate_estimates {m s t z w : Int} (hm : 0 < m) (hs : |s| = m)
    (ht : |t| ≤ m) (hz : 2*|z| ≤ m) :
    2*m*max |z| |w| ≤ m^2 + 2*|s*w-t*z| ∧
    2*|s*w-t*z| ≤ 2*m*max |z| |w| + m^2 := by
  have tri : m*|w| ≤ |s*w-t*z| + m*|z| := by
    calc m * |w| = |(s*w - t*z) + t*z| := by rw [← hs, ← abs_mul]; ring_nf
         _ ≤ |s*w - t*z| + |t*z| := abs_add_le _ _
         _ ≤ |s*w - t*z| + m*|z| := by rw [abs_mul]; gcongr
  have half := mul_le_mul_of_nonneg_left hz hm.le
  have crossLe : |s*w-t*z| ≤ m*|w| + m*|z| := by
    calc |s*w-t*z| ≤ |s*w| + |t*z| := abs_sub _ _
         _ ≤ m*|w| + m*|z| := by rw [abs_mul, abs_mul, hs]; gcongr
  constructor
  · rcases le_total |z| |w| with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith [abs_nonneg (s*w - t*z)]
  · have := mul_le_mul_of_nonneg_left (le_max_right |z| |w|) hm.le
    nlinarith

private theorem area_estimates {B : Basis 2} {p q : Point} (v : Valid B p q) :
    2*magnitude q*magnitude (remainder p q) ≤ magnitude q^2 + 2*|B.det| ∧
    2*|B.det| ≤ 2*magnitude q*magnitude (remainder p q) + magnitude q^2 := by
  let r := remainder p q
  have hm := magnitude_pos v
  have e : cross q r = -cross p q := by dsimp [cross, r, remainder]; ring
  have det : |cross q r| = |B.det| := by rw [e, abs_neg, v.determinant]
  rw [← det]
  by_cases dom : |q.y| ≤ |q.x|
  · have mag : |q.x| = magnitude q := (max_eq_left dom).symm
    have nz : q.x ≠ 0 := abs_pos.mp (mag ▸ hm)
    have eq : 2*|r.x| ≤ magnitude q := by simpa [r,remainder,quotient,dom,←mag] using nearest_error p.x q.x nz
    exact coordinate_estimates hm mag (le_max_right _ _) eq
  · have mag : |q.y| = magnitude q := (max_eq_right (le_of_not_ge dom)).symm
    have nz : q.y ≠ 0 := abs_pos.mp (mag ▸ hm)
    have eq : 2*|r.y| ≤ magnitude q := by simpa [r,remainder,quotient,dom,←mag] using nearest_error p.y q.y nz
    have both := coordinate_estimates (w := r.x) hm mag (le_max_left _ _) eq
    simpa [magnitude, cross, r, max_comm, abs_sub_comm] using both

/-- For a repeated round, `1024*m²/|det|` is already at least 708.
 This is a weaker integer form of the rational lower bound `1024*9/13`. -/
private theorem repeat_floor {B : Basis 2} {p q : Point} (v : Valid B p q) (h : Shrinks p q) :
    708*|B.det| ≤ 1024*magnitude q^2 := by
  have hm := magnitude_pos v
  have geometry := (area_estimates v).2
  change 18*magnitude (remainder p q) ≤ 17*magnitude q at h
  nlinarith [mul_le_mul_of_nonneg_left h hm.le, sq_nonneg (magnitude q)]

/-- `threshold k` lower-bounds `1024*m²/|det|` when at least `k+1`
 consecutive rounds repeat. Each recurrence takes the stronger estimate from
 the 17/18 shrink test and the determinant's transverse-coordinate bound. -/
def threshold : Nat → Int
  | 0 => 708
  | k+1 =>
    let t := threshold k
    let a := (324*t) / 289
    max a ((4*t*a^2)/(a+2048)^2)

private theorem threshold_pos (k : Nat) : 0 < threshold k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < (324*threshold k) / 289 := by omega
    exact lt_of_lt_of_le hpos (le_max_left _ _)

/-- Given the threshold at the next column, bound today's column from below.
 This argument only multiplies inequalities by nonnegative integer factors. -/
private theorem grow {m r d t : Int} (hm : 0 < m) (hr : 0 ≤ r) (hd : 0 < d) (ht : 0 < t)
    (shrink : 18*r ≤ 17*m) (area : 2*m*r ≤ m^2+2*d) (survive : t*d ≤ 1024*r^2) :
    let a := (324*t)/289
    max a ((4*t*a^2)/(a+2048)^2) * d ≤ 1024*m^2 := by
  let a := (324*t)/289
  change max a ((4*t*a^2)/(a+2048)^2) * d ≤ 1024*m^2
  have apos : 0 < a := by dsimp [a]; omega
  have adm : 289*a ≤ 324*t := by dsimp [a]; omega
  have rawshrink := pow_le_pow_left₀ (show 0 ≤ 18*r by omega) shrink 2
  have lower : a*d ≤ 1024*m^2 := by
    nlinarith [mul_le_mul_of_nonneg_right adm hd.le]
  have hab : a*(2*m*r) ≤ (a+2048)*m^2 := by
    nlinarith [mul_le_mul_of_nonneg_left area apos.le]
  have ha2 := pow_le_pow_left₀ (show 0 ≤ a*(2*m*r) by positivity) hab 2
  let b := (4*t*a^2)/(a+2048)^2
  have hden : 0 < (a+2048)^2 := by positivity
  have hfloor : b*(a+2048)^2 ≤ 4*t*a^2 := Int.ediv_mul_le _ (ne_of_gt hden)
  have h4 : 4*(t*d)*m^2*a^2 ≤ 4*(1024*r^2)*m^2*a^2 := by gcongr
  have h5 := mul_le_mul_of_nonneg_right hfloor (show 0 ≤ d*m^2 by positivity)
  have bb : b*d ≤ 1024*m^2 := by
    by_contra! copy
    have e := mul_lt_mul_of_pos_right copy (show 0 < m^2*(a+2048)^2 by positivity)
    nlinarith only [e, h5, h4, ha2]
  rcases le_total a b with h | h
  · rw [show max a ((4*t*a^2)/(a+2048)^2) = b from max_eq_right h]; exact bb
  · rw [show max a ((4*t*a^2)/(a+2048)^2) = a from max_eq_left h]; exact lower

/-- The round count is positive and its previous threshold strictly exceeds
 today's normalized magnitude. Consecutive repeat steps consume one count. -/
def AreaFuel (B : Basis 2) (q : Point) (k : Nat) : Prop :=
  0 < k ∧ 1024*magnitude q^2 < threshold (k-1) * |B.det|

set_option maxRecDepth 16000 in
theorem area_initial {B : Basis 2} {p q : Point} (v : Valid B p q) : AreaFuel B q 46 := by
  have numeric : threshold 45 = 56739011586036881254493 := by decide
  have det1 : 1 ≤ |B.det| := by have := abs_pos.mpr v.fullRank; omega
  have mmax : magnitude q ≤ 4294967295 := by have := v.q_bound; omega
  have m2 := pow_le_pow_left₀ (magnitude_pos v).le mmax 2
  refine ⟨by decide, ?_⟩
  change 1024*magnitude q^2 < threshold 45 * |B.det|
  rw [numeric]
  nlinarith

theorem area_step {B : Basis 2} {p q : Point} {k : Nat} (v : Valid B p q) (h : Shrinks p q)
    (fuel : AreaFuel B q (k+1)) : AreaFuel B (remainder p q) k := by
  cases k with
  | zero =>
    have bad := fuel.2
    change 1024*magnitude q^2 < 708*|B.det| at bad
    have := repeat_floor v h
    omega
  | succ k =>
    refine ⟨by omega, ?_⟩
    change 1024*magnitude (remainder p q)^2 < threshold k * |B.det|
    by_contra! next
    have hm := magnitude_pos v
    have hr := (magnitude_pos (step_valid v h)).le
    have bad := fuel.2
    change 1024*magnitude q^2 < threshold (k+1)*|B.det| at bad
    have lower := grow hm hr (abs_pos.mpr v.fullRank) (threshold_pos k) h (area_estimates v).1 next
    exact bad.not_ge lower

end HermiteSVP.PlanarReduction
