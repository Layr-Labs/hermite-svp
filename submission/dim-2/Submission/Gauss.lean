import Challenge

namespace HermiteSVP.Gauss35

structure Vec2 where
  x : Int
  y : Int
  deriving DecidableEq

def Vec2.dot (u v : Vec2) : Int := u.x * v.x + u.y * v.y
def Vec2.norm (u : Vec2) : Int := u.x ^ 2 + u.y ^ 2
def Vec2.det (u v : Vec2) : Int := u.x * v.y - u.y * v.x
def Vec2.subMul (v : Vec2) (q : Int) (u : Vec2) : Vec2 := ⟨v.x - q * u.x, v.y - q * u.y⟩

theorem Vec2.norm_nonneg (u : Vec2) : 0 ≤ u.norm := by unfold Vec2.norm; positivity

theorem Vec2.norm_eq_zero_iff (u : Vec2) : u.norm = 0 ↔ u.x = 0 ∧ u.y = 0 := by
  unfold Vec2.norm
  constructor
  · intro h; constructor <;> nlinarith
  · rintro ⟨hx, hy⟩; rw [hx, hy]; ring

theorem Vec2.lagrange (u v : Vec2) : u.norm * v.norm = u.dot v ^ 2 + u.det v ^ 2 := by
  unfold Vec2.norm Vec2.dot Vec2.det; ring

theorem Vec2.dot_comm (u v : Vec2) : u.dot v = v.dot u := by
  unfold Vec2.dot; ring

theorem Vec2.det_subMul (u v : Vec2) (q : Int) : u.det (v.subMul q u) = u.det v := by
  unfold Vec2.det Vec2.subMul; ring

theorem Vec2.det_swap (u v : Vec2) : v.det u = -u.det v := by
  unfold Vec2.det; ring

theorem Vec2.dot_subMul (u v : Vec2) (q : Int) :
    u.dot (v.subMul q u) = u.dot v - q * u.norm := by
  unfold Vec2.dot Vec2.subMul Vec2.norm; ring

theorem Vec2.norm_subMul (u v : Vec2) (q : Int) :
    (v.subMul q u).norm = v.norm - q * (2 * u.dot v - q * u.norm) := by
  unfold Vec2.norm Vec2.subMul Vec2.dot; ring

/-- Exact 5-instruction branchless signed rounding: `m = tdiv(2*dot, nu)`, `q = (m + [m > 0]) / 2`. -/
def roundAway (dot nu : Int) : Int :=
  let m := (2 * dot).tdiv nu
  (m + if 0 < m then 1 else 0) / 2

theorem roundAway_rem_bound {dot nu : Int} (hnu : 0 < nu) :
    |2 * (dot - roundAway dot nu * nu)| ≤ nu := by
  unfold roundAway
  set m := (2 * dot).tdiv nu
  set r := (2 * dot).tmod nu
  have hdiv : nu * m + r = 2 * dot := Int.mul_tdiv_add_tmod (2 * dot) nu
  have hr_abs : |r| < nu := by
    have h1 := Int.tmod_lt_of_pos (2 * dot) hnu
    have h2 : -nu < r := by
      by_cases hneg : 0 ≤ 2 * dot
      · have := Int.tmod_nonneg (b := nu) hneg; omega
      · have hneg' : 2 * dot ≤ 0 := by omega
        have := Int.tmod_lt_of_pos (-(2 * dot)) hnu
        rw [Int.neg_tmod] at this
        omega
    exact abs_lt.mpr ⟨h2, h1⟩
  have hsign_r : (0 ≤ 2 * dot → 0 ≤ r) ∧ (2 * dot ≤ 0 → r ≤ 0) := by
    constructor
    · intro h; exact Int.tmod_nonneg (b := nu) h
    · intro h
      have h' := Int.tmod_nonneg (b := nu) (show 0 ≤ -(2 * dot) by omega)
      rw [Int.neg_tmod] at h'
      omega
  have hsign_m : (0 < m → 0 ≤ 2 * dot) ∧ (m < 0 → 2 * dot ≤ 0) := by
    constructor
    · intro hm
      by_contra h
      have h1 : 0 ≤ -(2 * dot) := by omega
      have h2 := Int.tdiv_nonneg h1 (by omega : 0 ≤ nu)
      rw [Int.neg_tdiv] at h2
      omega
    · intro hm
      by_contra h
      have h1 : 0 ≤ 2 * dot := by omega
      have h2 := Int.tdiv_nonneg h1 (by omega : 0 ≤ nu)
      omega
  have hgoal : 2 * (dot - ((m + if 0 < m then 1 else 0) / 2) * nu) =
      (m - 2 * ((m + if 0 < m then 1 else 0) / 2)) * nu + r := by linarith
  rw [hgoal, abs_le]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceIte]
    have hr0 : 0 ≤ r := hsign_r.1 (hsign_m.1 hm)
    have hr1 : r < nu := (abs_lt.mp hr_abs).2
    have hpar : m - 2 * ((m + 1) / 2) = 0 ∨ m - 2 * ((m + 1) / 2) = -1 := by omega
    rcases hpar with h0 | h1
    · rw [h0]; constructor <;> linarith
    · rw [h1]; constructor <;> linarith
  · simp only [hm, ↓reduceIte]
    by_cases hm0 : m = 0
    · rw [hm0]; simp; exact ⟨by linarith [(abs_lt.mp hr_abs).1], by linarith [(abs_lt.mp hr_abs).2]⟩
    · have hmneg : m < 0 := by omega
      have hr0 : r ≤ 0 := hsign_r.2 (hsign_m.2 hmneg)
      have hr1 : -nu < r := (abs_lt.mp hr_abs).1
      have hpar : m - 2 * ((m + 0) / 2) = 0 ∨ m - 2 * ((m + 0) / 2) = 1 := by omega
      rcases hpar with h0 | h1
      · rw [h0]; constructor <;> linarith
      · rw [h1]; constructor <;> linarith

theorem roundAway_mul_bound {dot nu : Int} (hnu : 0 < nu) :
    0 ≤ roundAway dot nu * (2 * dot - roundAway dot nu * nu) := by
  set q := roundAway dot nu
  have hrem := abs_le.mp (roundAway_rem_bound (dot := dot) hnu)
  have h1 : 2 * dot - 2 * q * nu ≤ nu := by linarith
  have h2 : -nu ≤ 2 * dot - 2 * q * nu := by linarith
  by_cases hq : 0 ≤ q
  · by_cases hq0 : q = 0
    · rw [hq0]; norm_num
    · have hq1 : 1 ≤ q := by omega
      have hpos : 0 ≤ 2 * dot - q * nu := by nlinarith
      exact mul_nonneg hq hpos
  · have hq1 : q ≤ -1 := by omega
    have hneg : 2 * dot - q * nu ≤ 0 := by nlinarith
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) hneg

theorem norm_subMul_le (u v : Vec2) (hnu : 0 < u.norm) :
    (v.subMul (roundAway (u.dot v) u.norm) u).norm ≤ v.norm := by
  rw [Vec2.norm_subMul]
  linarith [roundAway_mul_bound (dot := u.dot v) hnu]

theorem roundAway_abs_ge2 {dot nu : Int} (hnu : 0 < nu) (h : 3 * nu ≤ 2 * |dot|) :
    2 ≤ |roundAway dot nu| := by
  unfold roundAway
  dsimp only
  set m := (2 * dot).tdiv nu
  have hdiv : nu * m + (2 * dot).tmod nu = 2 * dot := Int.mul_tdiv_add_tmod (2 * dot) nu
  by_cases hpos : 0 ≤ dot
  · rw [abs_of_nonneg hpos] at h
    have hr1 : (2 * dot).tmod nu < nu := Int.tmod_lt_of_pos (2 * dot) hnu
    have hm3 : 3 ≤ m := by nlinarith
    have hm_pos : 0 < m := by omega
    simp only [hm_pos, ↓reduceIte]
    rw [abs_of_nonneg (by omega)]
    omega
  · rw [abs_of_neg (by omega : dot < 0)] at h
    have hr1 : -nu < (2 * dot).tmod nu := by
      have := Int.tmod_lt_of_pos (-(2 * dot)) hnu
      rw [Int.neg_tmod] at this; omega
    have hm3 : m ≤ -3 := by nlinarith
    have hm_npos : ¬ 0 < m := by omega
    simp only [hm_npos, ↓reduceIte]
    rw [abs_of_neg (by omega)]
    omega

theorem roundAway_abs_ge3 {dot nu : Int} (hnu : 0 < nu) (h : 5 * nu ≤ 2 * |dot|) :
    3 ≤ |roundAway dot nu| := by
  unfold roundAway
  dsimp only
  set m := (2 * dot).tdiv nu
  have hdiv : nu * m + (2 * dot).tmod nu = 2 * dot := Int.mul_tdiv_add_tmod (2 * dot) nu
  by_cases hpos : 0 ≤ dot
  · rw [abs_of_nonneg hpos] at h
    have hr1 : (2 * dot).tmod nu < nu := Int.tmod_lt_of_pos (2 * dot) hnu
    have hm5 : 5 ≤ m := by nlinarith
    have hm_pos : 0 < m := by omega
    simp only [hm_pos, ↓reduceIte]
    rw [abs_of_nonneg (by omega)]
    omega
  · rw [abs_of_neg (by omega : dot < 0)] at h
    have hr1 : -nu < (2 * dot).tmod nu := by
      have := Int.tmod_lt_of_pos (-(2 * dot)) hnu
      rw [Int.neg_tmod] at this; omega
    have hm5 : m ≤ -5 := by nlinarith
    have hm_npos : ¬ 0 < m := by omega
    simp only [hm_npos, ↓reduceIte]
    rw [abs_of_neg (by omega)]
    omega

/-- Exact Hermite-2 bound: if `(u, v)` is Gauss-reduced (`u.norm ≤ v.norm` and `|2 * u.dot v| ≤ u.norm`),
then `3 * u.norm^2 ≤ 4 * (u.det v)^2`, certifying `γ = 87967528 / 81863009`. -/
theorem reduced_short (basis : Basis 2) (u v : Vec2)
    (hdet : |u.det v| = |basis.det|) (hdet_nz : basis.det ≠ 0)
    (hlat : InLattice basis (fun i => match i with | ⟨0, _⟩ => u.x | ⟨1, _⟩ => u.y))
    (hle : u.norm ≤ v.norm) (hred : |2 * u.dot v| ≤ u.norm) :
    HermiteShortVector 87967528 81863009 basis
      (fun i => match i with | ⟨0, _⟩ => u.x | ⟨1, _⟩ => u.y) := by
  let vec : Vector 2 := fun i => match i with | ⟨0, _⟩ => u.x | ⟨1, _⟩ => u.y
  have hnu_pos : 0 < u.norm := by
    have hnn := u.norm_nonneg
    by_contra hle0
    have h0 : u.norm = 0 := by omega
    obtain ⟨hx, hy⟩ := (Vec2.norm_eq_zero_iff u).mp h0
    have hd0 : u.det v = 0 := by unfold Vec2.det; rw [hx, hy]; ring
    rw [hd0, abs_zero] at hdet
    exact hdet_nz (abs_eq_zero.mp hdet.symm)
  have hvec_ne : vec ≠ 0 := by
    intro h0
    have hx : u.x = 0 := congrFun h0 0
    have hy : u.y = 0 := congrFun h0 1
    have : u.norm = 0 := (Vec2.norm_eq_zero_iff u).mpr ⟨hx, hy⟩
    omega
  have hlag := Vec2.lagrange u v
  have hdot_sq : 4 * (u.dot v)^2 ≤ u.norm^2 := by
    have h1 : (2 * u.dot v)^2 ≤ u.norm^2 := by
      rw [← sq_abs (2 * u.dot v)]
      exact pow_le_pow_left₀ (abs_nonneg _) hred 2
    linarith
  have h34 : 3 * u.norm^2 ≤ 4 * (basis.det)^2 := by
    have hdet_sq : (u.det v)^2 = (basis.det)^2 := by
      rw [← sq_abs (u.det v), hdet, sq_abs]
    have hmul : u.norm^2 ≤ u.norm * v.norm := by nlinarith
    nlinarith
  refine ⟨hvec_ne, hlat, ?_⟩
  unfold HermiteLengthBound
  have hsq : squaredNorm vec = u.norm := by
    simp [squaredNorm, vec, Vec2.norm, Fin.sum_univ_two]
  rw [hsq]
  have hdet_nn : (0 : ℝ) ≤ (|basis.det| : ℝ) := by positivity
  have hsqrt_det : (|basis.det| : ℝ) ^ ((2 : ℝ)⁻¹) = Real.sqrt (|basis.det| : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div]
  rw [show ((2 : Nat) : ℝ) = (2 : ℝ) by norm_num, hsqrt_det, Real.sqrt_le_iff]
  constructor
  · positivity
  · norm_num only [Nat.cast_ofNat]
    rw [mul_pow, Real.sq_sqrt hdet_nn, div_pow, div_mul_eq_mul_div,
      le_div_iff₀ (by norm_num : (0 : ℝ) < (81863009 : ℝ)^2)]
    -- Prove (u.norm * 81863009^2)^2 ≤ (87967528^2 * |det|)^2
    have h4 : (81863009 : ℝ)^4 * (u.norm : ℝ)^2 ≤ (87967528 : ℝ)^4 * (|basis.det| : ℝ)^2 := by
      have h34_r : (3 : ℝ) * (u.norm : ℝ)^2 ≤ 4 * (|basis.det| : ℝ)^2 := by
        have h1 : (3 : Int) * u.norm^2 ≤ 4 * |basis.det|^2 := by rwa [sq_abs]
        exact_mod_cast h1
      have hnum : (4 : ℝ) * (81863009 : ℝ)^4 ≤ 3 * (87967528 : ℝ)^4 := by norm_num
      nlinarith [sq_nonneg (u.norm : ℝ), sq_nonneg (|basis.det| : ℝ)]
    have hlhs_nn : 0 ≤ (u.norm : ℝ) * (81863009 : ℝ)^2 := by
      have : (0 : ℝ) ≤ (u.norm : ℝ) := by exact_mod_cast u.norm_nonneg
      positivity
    have hrhs_nn : 0 ≤ (87967528 : ℝ)^2 * (|basis.det| : ℝ) := by positivity
    nlinarith

end HermiteSVP.Gauss35
