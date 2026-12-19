import Challenge

namespace HermiteSVP.Gauss37

structure Vec2 where
  x : Int
  y : Int
  deriving DecidableEq

def Vec2.norm (v : Vec2) : Int := v.x ^ 2 + v.y ^ 2
def Vec2.dot (u v : Vec2) : Int := u.x * v.x + u.y * v.y
def Vec2.det (u v : Vec2) : Int := u.x * v.y - u.y * v.x
def Vec2.subMul (v : Vec2) (q : Int) (u : Vec2) : Vec2 := ⟨v.x - q * u.x, v.y - q * u.y⟩
def Vec2.toVector (v : Vec2) : Vector 2 := fun i => if i.val = 0 then v.x else v.y

/-- Branchless round-away-from-zero quotient matching RV64IM
`slli t1, dot, 1; div q, t1, nu; slt t1, x0, q; add q, q, t1; srai q, q, 1`. -/
def roundAway (d nu : Int) : Int :=
  let m := (2 * d).tdiv nu
  (m + if 0 < m then 1 else 0) / 2

theorem Vec2.norm_nonneg (v : Vec2) : 0 ≤ v.norm := by
  unfold Vec2.norm; positivity

theorem Vec2.dot_comm (u v : Vec2) : u.dot v = v.dot u := by
  unfold Vec2.dot; ring

theorem Vec2.det_swap (u v : Vec2) : v.det u = -u.det v := by
  unfold Vec2.det; ring

theorem Vec2.det_subMul (u v : Vec2) (q : Int) : u.det (v.subMul q u) = u.det v := by
  unfold Vec2.det Vec2.subMul; ring

theorem Vec2.dot_subMul (u v : Vec2) (q : Int) : u.dot (v.subMul q u) = u.dot v - q * u.norm := by
  unfold Vec2.dot Vec2.subMul Vec2.norm; ring

theorem Vec2.norm_subMul (u v : Vec2) (q : Int) :
    (v.subMul q u).norm = v.norm - 2 * q * u.dot v + q ^ 2 * u.norm := by
  unfold Vec2.norm Vec2.subMul Vec2.dot; ring

theorem Vec2.lagrange (u v : Vec2) : u.norm * v.norm = u.dot v ^ 2 + u.det v ^ 2 := by
  unfold Vec2.norm Vec2.dot Vec2.det; ring

theorem Vec2.norm_pos_of_det_ne_zero {u v : Vec2} (h : u.det v ≠ 0) : 0 < u.norm ∧ 0 < v.norm := by
  have hlag := Vec2.lagrange u v
  have hdet : 0 < u.det v ^ 2 := by positivity
  have hu : 0 ≤ u.norm := u.norm_nonneg
  have hv : 0 ≤ v.norm := v.norm_nonneg
  constructor <;> nlinarith

theorem Vec2.dot_sq_le (u v : Vec2) : u.dot v ^ 2 ≤ u.norm * v.norm := by
  have hlag := Vec2.lagrange u v
  have : 0 ≤ u.det v ^ 2 := by positivity
  linarith

theorem Vec2.abs_coords_le {v : Vec2} {B : Int} (hB : 0 ≤ B) (h : v.norm < B ^ 2) :
    |v.x| < B ∧ |v.y| < B := by
  unfold Vec2.norm at h
  have hx : v.x ^ 2 < B ^ 2 := by nlinarith [sq_nonneg v.y]
  have hy : v.y ^ 2 < B ^ 2 := by nlinarith [sq_nonneg v.x]
  constructor
  · rw [← sq_abs] at hx; nlinarith [abs_nonneg v.x]
  · rw [← sq_abs] at hy; nlinarith [abs_nonneg v.y]

theorem Vec2.abs_dot_lt {u v : Vec2} {M : Int} (hM : 0 ≤ M) (hu : u.norm < M) (hv : v.norm < M) :
    |u.dot v| < M := by
  have h1 := Vec2.dot_sq_le u v
  have h2 : u.norm * v.norm < M ^ 2 := by nlinarith [u.norm_nonneg, v.norm_nonneg]
  have h3 : |u.dot v| ^ 2 < M ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (u.dot v)]

/-! ## Properties of `roundAway` -/

private theorem tdiv_bounds_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) :
    a.tdiv b * b ≤ a ∧ a < (a.tdiv b + 1) * b := by
  have h1 : a.tdiv b = a / b := Int.tdiv_eq_ediv_of_nonneg ha
  rw [h1]
  have hmod1 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  have hmod2 : a % b < b := Int.emod_lt_of_pos a hb
  have hdiv := Int.emod_add_mul_ediv a b
  constructor <;> nlinarith

private theorem tdiv_bounds_nonpos {a b : Int} (ha : a ≤ 0) (hb : 0 < b) :
    (a.tdiv b - 1) * b < a ∧ a ≤ a.tdiv b * b := by
  have hneg : 0 ≤ -a := by omega
  have ⟨h1, h2⟩ := tdiv_bounds_nonneg hneg hb
  rw [Int.neg_tdiv] at h1 h2
  constructor <;> nlinarith

private theorem tdiv_nonpos {a b : Int} (ha : a ≤ 0) (hb : 0 < b) : a.tdiv b ≤ 0 := by
  have : 0 ≤ (-a).tdiv b := Int.tdiv_nonneg (by omega) (by omega)
  rw [Int.neg_tdiv] at this
  omega

theorem roundAway_rem_bound {d nu : Int} (hnu : 0 < nu) :
    |2 * (d - roundAway d nu * nu)| ≤ nu := by
  unfold roundAway
  dsimp only
  set m := (2 * d).tdiv nu
  by_cases hd : 0 ≤ d
  · have ⟨hlo, hhi⟩ := tdiv_bounds_nonneg (a := 2 * d) (by omega) hnu
    have hm : 0 ≤ m := Int.tdiv_nonneg (by omega) (by omega)
    by_cases hm0 : 0 < m
    · simp only [hm0, ite_true]
      set q := (m + 1) / 2
      have hmq : m = 2 * q - 1 ∨ m = 2 * q := by omega
      rcases hmq with h | h <;> rw [abs_le] <;> constructor <;> nlinarith
    · simp only [hm0, ite_false, Int.add_zero]
      have hm_eq : m = 0 := by omega
      rw [hm_eq]; simp only [Int.zero_ediv, zero_mul, sub_zero]
      rw [abs_le]; constructor <;> nlinarith
  · have ⟨hlo, hhi⟩ := tdiv_bounds_nonpos (a := 2 * d) (by omega) hnu
    have hm : m ≤ 0 := tdiv_nonpos (by omega) hnu
    have hm_notpos : ¬ (0 < m) := by omega
    simp only [hm_notpos, ite_false, Int.add_zero]
    set q := m / 2
    have hmq : m = 2 * q ∨ m = 2 * q + 1 := by omega
    rcases hmq with h | h <;> rw [abs_le] <;> constructor <;> nlinarith

theorem roundAway_mul_bound {d nu : Int} (hnu : 0 < nu) :
    0 ≤ roundAway d nu * (2 * d - roundAway d nu * nu) := by
  unfold roundAway
  dsimp only
  set m := (2 * d).tdiv nu
  by_cases hd : 0 ≤ d
  · have ⟨hlo, hhi⟩ := tdiv_bounds_nonneg (a := 2 * d) (by omega) hnu
    have hm : 0 ≤ m := Int.tdiv_nonneg (by omega) (by omega)
    by_cases hm0 : 0 < m
    · simp only [hm0, ite_true]
      set q := (m + 1) / 2
      have hq : 1 ≤ q := by omega
      have hmq : 2 * q - 1 ≤ m := by omega
      have h1 : (2 * q - 1) * nu ≤ 2 * d := by nlinarith
      have h2 : q * nu ≤ (2 * q - 1) * nu := by nlinarith
      nlinarith
    · simp only [hm0, ite_false, Int.add_zero]
      have : m = 0 := by omega
      rw [this]; simp
  · have ⟨hlo, hhi⟩ := tdiv_bounds_nonpos (a := 2 * d) (by omega) hnu
    have hm : m ≤ 0 := tdiv_nonpos (by omega) hnu
    have hm_notpos : ¬ (0 < m) := by omega
    simp only [hm_notpos, ite_false, Int.add_zero]
    set q := m / 2
    by_cases hq0 : q = 0
    · rw [hq0]; simp
    · have hq : q ≤ -1 := by omega
      have hmq : m ≤ 2 * q + 1 := by omega
      have h1 : 2 * d ≤ (2 * q + 1) * nu := by nlinarith
      have h2 : (2 * q + 1) * nu ≤ q * nu := by nlinarith
      nlinarith

theorem roundAway_norm_le {u v : Vec2} (hu : 0 < u.norm) :
    (v.subMul (roundAway (u.dot v) u.norm) u).norm ≤ v.norm := by
  rw [Vec2.norm_subMul]
  have h := roundAway_mul_bound (d := u.dot v) hu
  nlinarith

theorem roundAway_abs_ge_two_iff {d nu : Int} (hnu : 0 < nu) :
    2 ≤ |roundAway d nu| ↔ 3 * nu ≤ 2 * |d| := by
  unfold roundAway
  dsimp only
  set m := (2 * d).tdiv nu
  by_cases hd : 0 ≤ d
  · have ⟨hlo, hhi⟩ := tdiv_bounds_nonneg (a := 2 * d) (by omega) hnu
    have hm : 0 ≤ m := Int.tdiv_nonneg (by omega) (by omega)
    rw [abs_of_nonneg hd]
    by_cases hm0 : 0 < m
    · simp only [hm0, ite_true]
      have hq : 0 ≤ (m + 1) / 2 := by omega
      rw [abs_of_nonneg hq]
      constructor <;> intro h
      · have : 3 ≤ m := by omega
        nlinarith
      · have : 3 ≤ m := by nlinarith
        omega
    · simp only [hm0, ite_false, Int.add_zero]
      have hm_eq : m = 0 := by omega
      rw [hm_eq]; simp; nlinarith
  · have ⟨hlo, hhi⟩ := tdiv_bounds_nonpos (a := 2 * d) (by omega) hnu
    have hm : m ≤ 0 := tdiv_nonpos (by omega) hnu
    have hm_notpos : ¬ (0 < m) := by omega
    rw [abs_of_neg (show d < 0 by omega)]
    simp only [hm_notpos, ite_false, Int.add_zero]
    have hq : m / 2 ≤ 0 := by omega
    rw [abs_of_nonpos hq]
    constructor <;> intro h
    · have : m ≤ -3 := by omega
      nlinarith
    · have : m ≤ -3 := by nlinarith
      omega

theorem roundAway_abs_ge_three_iff {d nu : Int} (hnu : 0 < nu) :
    3 ≤ |roundAway d nu| ↔ 5 * nu ≤ 2 * |d| := by
  unfold roundAway
  dsimp only
  set m := (2 * d).tdiv nu
  by_cases hd : 0 ≤ d
  · have ⟨hlo, hhi⟩ := tdiv_bounds_nonneg (a := 2 * d) (by omega) hnu
    have hm : 0 ≤ m := Int.tdiv_nonneg (by omega) (by omega)
    rw [abs_of_nonneg hd]
    by_cases hm0 : 0 < m
    · simp only [hm0, ite_true]
      have hq : 0 ≤ (m + 1) / 2 := by omega
      rw [abs_of_nonneg hq]
      constructor <;> intro h
      · have : 5 ≤ m := by omega
        nlinarith
      · have : 5 ≤ m := by nlinarith
        omega
    · simp only [hm0, ite_false, Int.add_zero]
      have hm_eq : m = 0 := by omega
      rw [hm_eq]; simp; nlinarith
  · have ⟨hlo, hhi⟩ := tdiv_bounds_nonpos (a := 2 * d) (by omega) hnu
    have hm : m ≤ 0 := tdiv_nonpos (by omega) hnu
    have hm_notpos : ¬ (0 < m) := by omega
    rw [abs_of_neg (show d < 0 by omega)]
    simp only [hm_notpos, ite_false, Int.add_zero]
    have hq : m / 2 ≤ 0 := by omega
    rw [abs_of_nonpos hq]
    constructor <;> intro h
    · have : m ≤ -5 := by omega
      nlinarith
    · have : m ≤ -5 := by nlinarith
      omega

theorem roundAway_abs_le {d nu : Int} (hnu : 0 < nu) :
    |roundAway d nu| ≤ |d| + 1 := by
  have hrem := roundAway_rem_bound (d := d) hnu
  rw [abs_le] at hrem
  have h1 : 2 * |roundAway d nu| * nu ≤ 2 * |d| + nu := by
    have ha : |2 * (roundAway d nu * nu)| = 2 * |roundAway d nu| * nu := by
      rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : Int) < 2), abs_of_pos hnu]
      ring
    have hb : |2 * d| = 2 * |d| := by rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)]
    rw [← ha, ← hb, abs_le]
    have hd1 := le_abs_self (2 * d)
    have hd2 := neg_le_abs (2 * d)
    constructor <;> linarith
  have h2 : 2 * |d| ≤ 2 * |d| * nu := by nlinarith [abs_nonneg d]
  have h3 : 2 * |roundAway d nu| * nu ≤ (2 * |d| + 1) * nu := by linarith
  have h4 : 2 * |roundAway d nu| ≤ 2 * |d| + 1 := by nlinarith
  omega

/-! ## Lattice membership and Hermite-Lagrange bound -/

def basisCol0 (basis : Basis 2) : Vec2 := ⟨basis 0 0, basis 1 0⟩
def basisCol1 (basis : Basis 2) : Vec2 := ⟨basis 0 1, basis 1 1⟩

theorem basis_det_eq (basis : Basis 2) :
    (basisCol0 basis).det (basisCol1 basis) = basis.det := by
  rw [Matrix.det_fin_two]
  unfold basisCol0 basisCol1 Vec2.det
  simp only [mul_comm]

theorem inLattice_col0 (basis : Basis 2) : InLattice basis (basisCol0 basis).toVector := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, fun i => ?_⟩
  fin_cases i <;> simp [basisCol0, Vec2.toVector, Fin.sum_univ_two]

theorem inLattice_col1 (basis : Basis 2) : InLattice basis (basisCol1 basis).toVector := by
  refine ⟨fun j => if j.val = 1 then 1 else 0, fun i => ?_⟩
  fin_cases i <;> simp [basisCol1, Vec2.toVector, Fin.sum_univ_two]

theorem inLattice_subMul {basis : Basis 2} {u v : Vec2} (q : Int)
    (hu : InLattice basis u.toVector) (hv : InLattice basis v.toVector) :
    InLattice basis (v.subMul q u).toVector := by
  obtain ⟨cu, hcu⟩ := hu
  obtain ⟨cv, hcv⟩ := hv
  refine ⟨fun j => cv j - q * cu j, fun i => ?_⟩
  have h1 := hcu i
  have h2 := hcv i
  fin_cases i
  · simp [Vec2.toVector, Vec2.subMul, Fin.sum_univ_two] at h1 h2 ⊢
    rw [h1, h2]; ring
  · simp [Vec2.toVector, Vec2.subMul, Fin.sum_univ_two] at h1 h2 ⊢
    rw [h1, h2]; ring

theorem squaredNorm_toVector (v : Vec2) : squaredNorm v.toVector = v.norm := by
  simp [squaredNorm, Vec2.toVector, Vec2.norm, Fin.sum_univ_two]

theorem reduced_hermite_int {u v : Vec2}
    (hle : u.norm ≤ v.norm) (hdot : |2 * u.dot v| ≤ u.norm) :
    3 * u.norm ^ 2 ≤ 4 * u.det v ^ 2 := by
  have hlag := Vec2.lagrange u v
  have hdsq : (2 * u.dot v) ^ 2 ≤ u.norm ^ 2 := by
    rw [← sq_abs (2 * u.dot v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdot 2
  have hu : 0 ≤ u.norm := u.norm_nonneg
  nlinarith

theorem reduced_short {basis : Basis 2} {u v : Vec2}
    (hdet : |u.det v| = |basis.det|) (hdet_ne : basis.det ≠ 0)
    (hu_lat : InLattice basis u.toVector)
    (hle : u.norm ≤ v.norm) (hdot : |2 * u.dot v| ≤ u.norm) :
    HermiteShortVector 87967528 81863009 basis u.toVector := by
  have hudet_ne : u.det v ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet; exact hdet_ne (abs_eq_zero.mp hdet.symm)
  have hu_pos : 0 < u.norm := (Vec2.norm_pos_of_det_ne_zero hudet_ne).1
  refine ⟨?_, hu_lat, ?_⟩
  · intro h0
    have hsq : squaredNorm u.toVector = 0 := by
      rw [h0]; simp [squaredNorm]
    rw [squaredNorm_toVector] at hsq
    omega
  · unfold HermiteLengthBound
    rw [squaredNorm_toVector]
    have hherm := reduced_hermite_int hle hdot
    have hdet_sq : u.det v ^ 2 = basis.det ^ 2 := by
      rw [← sq_abs, ← sq_abs basis.det, hdet]
    rw [hdet_sq] at hherm
    have hconst : (4 : Int) * (81863009 : Int) ^ 4 ≤ 3 * (87967528 : Int) ^ 4 := by decide
    have hint4 : (81863009 : Int) ^ 4 * u.norm ^ 2 ≤ (87967528 : Int) ^ 4 * basis.det ^ 2 := by
      nlinarith
    have hreal4 : ((81863009 : ℝ) ^ 4) * (u.norm : ℝ) ^ 2 ≤
        ((87967528 : ℝ) ^ 4) * (basis.det : ℝ) ^ 2 := by
      have h := (Int.cast_le (R := ℝ)).mpr hint4
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
      exact h
    have hreal2 : (81863009 : ℝ) ^ 2 * (u.norm : ℝ) ≤
        (87967528 : ℝ) ^ 2 * |(basis.det : ℝ)| := by
      have hl : 0 ≤ (81863009 : ℝ) ^ 2 * (u.norm : ℝ) := by positivity
      have hr : 0 ≤ (87967528 : ℝ) ^ 2 * |(basis.det : ℝ)| := by positivity
      have hsq : ((81863009 : ℝ) ^ 2 * (u.norm : ℝ)) ^ 2 ≤
          ((87967528 : ℝ) ^ 2 * |(basis.det : ℝ)|) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
        linarith
      nlinarith
    have hdiv : (u.norm : ℝ) ≤ ((87967528 : ℝ) / (81863009 : ℝ)) ^ 2 * |(basis.det : ℝ)| := by
      have hpos : (0 : ℝ) < (81863009 : ℝ) ^ 2 := by positivity
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
      linarith
    have hrhs_nonneg : 0 ≤ (87967528 : ℝ) / (81863009 : ℝ) * |(basis.det : ℝ)| ^ ((2 : ℝ)⁻¹) := by
      positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nonneg, ?_⟩
    change (u.norm : ℝ) ≤ ((87967528 : ℝ) / (81863009 : ℝ) * |(basis.det : ℝ)| ^ ((2 : ℝ)⁻¹)) ^ 2
    rw [mul_pow, ← Real.rpow_natCast (|(basis.det : ℝ)| ^ (2 : ℝ)⁻¹) 2,
        ← Real.rpow_mul (abs_nonneg _)]
    have hhalf : (2 : ℝ)⁻¹ * (2 : Nat) = 1 := by norm_num
    rw [hhalf, Real.rpow_one]
    exact hdiv

end HermiteSVP.Gauss37
