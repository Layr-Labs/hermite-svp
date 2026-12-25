import Mathlib.Tactic

/-!
# Pure Integer Mathematics for Exact 3D Greedy Hermite-SVP (`dim-3`)

All core mathematical theorems over `Int` (zero `Real`, zero `BitVec`, zero division
in the Hermite / projection / contraction inequalities):
- `roundTZ`: nearest integer with ties rounded toward zero (matching RV64IM `DIV`).
- `hermite2d_bound`: `3 * g11^2 ≤ 4 * (g11*g22 - g12^2)`.
- `hermite3d_bound`: `a * b * c ≤ 2 * det(G)` via explicit nonnegative polynomial sums.
- `cvp2d_minimal` & `diag_step_complete`: 1D fixed point + single diagonal check = exact 2D-CVP.
- `proj_lower_bound`, `branch1_drop`, `branch3_drop`: `3 * M_{t+2} < 2 * M_t` (`T ≤ 119`).
- `proj1d_pair_step`, `proj1d_unit_tail`, `proj1d_telescope_drop`: `4×` contraction + `≤ 3` tail + `16^{d_t}` telescoping.
- `M0_max` & overflow bounds (`< 2^41 ≪ 2^63`).
-/

namespace HermiteSVP.Dim3

abbrev Vec3 := Int × Int × Int

@[simp] def vzero : Vec3 := (0, 0, 0)
@[simp] def vadd (u v : Vec3) : Vec3 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
@[simp] def vsub (u v : Vec3) : Vec3 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
@[simp] def vneg (u : Vec3) : Vec3 := (-u.1, -u.2.1, -u.2.2)
@[simp] def vsmul (c : Int) (u : Vec3) : Vec3 := (c * u.1, c * u.2.1, c * u.2.2)
@[simp] def subMul3 (u : Vec3) (q : Int) (v : Vec3) : Vec3 :=
  (u.1 - q * v.1, u.2.1 - q * v.2.1, u.2.2 - q * v.2.2)
@[simp] def dot3 (u v : Vec3) : Int := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
@[simp] def norm3 (u : Vec3) : Int := dot3 u u
@[simp] def det3 (v1 v2 v3 : Vec3) : Int :=
  v1.1 * (v2.2.1 * v3.2.2 - v3.2.1 * v2.2.2)
  - v2.1 * (v1.2.1 * v3.2.2 - v3.2.1 * v1.2.2)
  + v3.1 * (v1.2.1 * v2.2.2 - v2.2.1 * v1.2.2)

/-- Maximum possible initial squared norm for `|B_ij| < 2^17` in dimension `≤ 3`. -/
def M0_max : Int := 3 * 131071 ^ 2
def M0_max_nat : Nat := 51538821123

theorem M0_max_val : M0_max = (M0_max_nat : Int) := by decide

theorem two_abs_le_iff {x b : Int} : 2 * |x| ≤ b ↔ -b ≤ 2 * x ∧ 2 * x ≤ b := by
  have : 2 * |x| = |2 * x| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Int) ≤ 2)]
  rw [this, abs_le]

theorem norm3_nonneg (u : Vec3) : 0 ≤ norm3 u := by
  simp only [norm3, dot3]; nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]

theorem dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

theorem cauchy_schwarz3 (u v : Vec3) : dot3 u v ^ 2 ≤ norm3 u * norm3 v := by
  simp only [dot3, norm3]
  nlinarith [sq_nonneg (u.1 * v.2.1 - u.2.1 * v.1),
             sq_nonneg (u.1 * v.2.2 - u.2.2 * v.1),
             sq_nonneg (u.2.1 * v.2.2 - u.2.2 * v.2.1)]

theorem norm3_subMul3 (u v : Vec3) (q : Int) :
    norm3 (subMul3 u q v) = norm3 u - 2 * q * dot3 u v + q ^ 2 * norm3 v := by
  simp only [norm3, dot3, subMul3]; ring

theorem dot3_subMul3_left (u v w : Vec3) (q : Int) :
    dot3 (subMul3 u q v) w = dot3 u w - q * dot3 v w := by
  simp only [dot3, subMul3]; ring

theorem dot3_subMul3_right (w u v : Vec3) (q : Int) :
    dot3 w (subMul3 u q v) = dot3 w u - q * dot3 w v := by
  simp only [dot3, subMul3]; ring

theorem norm3_add_comb (v3 v1 v2 : Vec3) (x1 x2 : Int) :
    norm3 (vadd v3 (vadd (vsmul x1 v1) (vsmul x2 v2))) =
      norm3 v3 + x1 ^ 2 * norm3 v1 + x2 ^ 2 * norm3 v2 +
      2 * x1 * x2 * dot3 v1 v2 + 2 * x1 * dot3 v3 v1 + 2 * x2 * dot3 v3 v2 := by
  simp only [norm3, dot3, vadd, vsmul]; ring

theorem det3_sq_eq_gram (v1 v2 v3 : Vec3) :
    det3 v1 v2 v3 ^ 2 =
      norm3 v1 * (norm3 v2 * norm3 v3 - dot3 v2 v3 ^ 2)
      - dot3 v1 v2 * (dot3 v1 v2 * norm3 v3 - dot3 v2 v3 * dot3 v1 v3)
      + dot3 v1 v3 * (dot3 v1 v2 * dot3 v2 v3 - norm3 v2 * dot3 v1 v3) := by
  simp only [det3, norm3, dot3]; ring

theorem det3_swap12 (v1 v2 v3 : Vec3) : det3 v2 v1 v3 = -det3 v1 v2 v3 := by
  simp only [det3]; ring

theorem det3_swap23 (v1 v2 v3 : Vec3) : det3 v1 v3 v2 = -det3 v1 v2 v3 := by
  simp only [det3]; ring

theorem det3_subMul_21 (v1 v2 v3 : Vec3) (q : Int) :
    det3 v1 (subMul3 v2 q v1) v3 = det3 v1 v2 v3 := by
  simp only [det3, subMul3]; ring

theorem det3_subMul_31 (v1 v2 v3 : Vec3) (q : Int) :
    det3 v1 v2 (subMul3 v3 q v1) = det3 v1 v2 v3 := by
  simp only [det3, subMul3]; ring

theorem det3_subMul_32 (v1 v2 v3 : Vec3) (q : Int) :
    det3 v1 v2 (subMul3 v3 q v2) = det3 v1 v2 v3 := by
  simp only [det3, subMul3]; ring

theorem det3_add_comb3 (v1 v2 v3 : Vec3) (c1 c2 : Int) :
    det3 v1 v2 (vadd v3 (vadd (vsmul c1 v1) (vsmul c2 v2))) = det3 v1 v2 v3 := by
  simp only [det3, vadd, vsmul]; ring

theorem norm3_pos_of_det3_ne_zero {v1 v2 v3 : Vec3} (h : det3 v1 v2 v3 ≠ 0) :
    0 < norm3 v1 ∧ 0 < norm3 v2 ∧ 0 < norm3 v3 := by
  have h1 := norm3_nonneg v1
  have h2 := norm3_nonneg v2
  have h3 := norm3_nonneg v3
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle
    have hz : norm3 v1 = 0 := by omega
    simp only [norm3, dot3] at hz
    have : v1.1 = 0 ∧ v1.2.1 = 0 ∧ v1.2.2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg v1.1, sq_nonneg v1.2.1, sq_nonneg v1.2.2]
    rcases this with ⟨a, b, c⟩
    apply h; simp [det3, a, b, c]
  · by_contra hle
    have hz : norm3 v2 = 0 := by omega
    simp only [norm3, dot3] at hz
    have : v2.1 = 0 ∧ v2.2.1 = 0 ∧ v2.2.2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg v2.1, sq_nonneg v2.2.1, sq_nonneg v2.2.2]
    rcases this with ⟨a, b, c⟩
    apply h; simp [det3, a, b, c]
  · by_contra hle
    have hz : norm3 v3 = 0 := by omega
    simp only [norm3, dot3] at hz
    have : v3.1 = 0 ∧ v3.2.1 = 0 ∧ v3.2.2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg v3.1, sq_nonneg v3.2.1, sq_nonneg v3.2.2]
    rcases this with ⟨a, b, c⟩
    apply h; simp [det3, a, b, c]

/-! ## Rounding nearest integer with ties toward zero -/

/-- Exact integer specification of our RV64IM `round_tz`. -/
def roundTZ (g den : Int) : Int :=
  let h := (den - 1) / 2
  if 0 ≤ g then (g + h).tdiv den else (g - h).tdiv den

theorem roundTZ_pos_spec {g den : Int} (hd : 0 < den) (hg : 0 ≤ g) :
    let q := roundTZ g den
    0 ≤ q ∧ 2 * q * den - den < 2 * g ∧ 2 * g ≤ 2 * q * den + den := by
  have hdef : roundTZ g den = (g + (den - 1) / 2) / den := by
    simp only [roundTZ, hg, ↓reduceIte]
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  dsimp only
  rw [hdef]
  set h := (den - 1) / 2
  have hh1 : 2 * h ≤ den - 1 := by omega
  have hh2 : den - 2 ≤ 2 * h := by omega
  have hq0 : 0 ≤ (g + h) / den := Int.ediv_nonneg (by omega) (by omega)
  have hmod1 : 0 ≤ (g + h) % den := Int.emod_nonneg _ (by omega)
  have hmod2 : (g + h) % den < den := Int.emod_lt_of_pos _ hd
  have hdiv : den * ((g + h) / den) + (g + h) % den = g + h := Int.mul_ediv_add_emod (g + h) den
  refine ⟨hq0, by nlinarith, by nlinarith⟩

theorem roundTZ_neg_spec {g den : Int} (hd : 0 < den) (hg : g < 0) :
    let q := roundTZ g den
    q ≤ 0 ∧ 2 * q * den - den ≤ 2 * g ∧ 2 * g < 2 * q * den + den := by
  have hdef : roundTZ g den = -((-g + (den - 1) / 2) / den) := by
    simp only [roundTZ, not_le.mpr hg, ↓reduceIte]
    set h := (den - 1) / 2
    have hneg : g - h = -(-g + h) := by ring
    rw [hneg, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  dsimp only
  rw [hdef]
  set h := (den - 1) / 2
  set q0 := (-g + h) / den
  have hh1 : 2 * h ≤ den - 1 := by omega
  have hh2 : den - 2 ≤ 2 * h := by omega
  have hq0 : 0 ≤ q0 := Int.ediv_nonneg (by omega) (by omega)
  have hmod1 : 0 ≤ (-g + h) % den := Int.emod_nonneg _ (by omega)
  have hmod2 : (-g + h) % den < den := Int.emod_lt_of_pos _ hd
  have hdiv : den * q0 + (-g + h) % den = -g + h := Int.mul_ediv_add_emod (-g + h) den
  refine ⟨by omega, by nlinarith, by nlinarith⟩

theorem roundTZ_rem_bound {g den : Int} (hd : 0 < den) :
    2 * |g - roundTZ g den * den| ≤ den := by
  rw [two_abs_le_iff]
  by_cases hg : 0 ≤ g
  · obtain ⟨_, h1, h2⟩ := roundTZ_pos_spec hd hg
    constructor <;> linarith
  · obtain ⟨_, h1, h2⟩ := roundTZ_neg_spec hd (not_le.mp hg)
    constructor <;> linarith

theorem roundTZ_eq_zero_iff {g den : Int} (hd : 0 < den) :
    roundTZ g den = 0 ↔ 2 * |g| ≤ den := by
  by_cases hg : 0 ≤ g
  · obtain ⟨hq0, h1, h2⟩ := roundTZ_pos_spec hd hg
    rw [abs_of_nonneg hg]
    constructor
    · intro hq; rw [hq] at h2; linarith
    · intro hle
      by_contra hne
      have : 1 ≤ roundTZ g den := by omega
      nlinarith
  · have hg' : g < 0 := not_le.mp hg
    obtain ⟨hq0, h1, h2⟩ := roundTZ_neg_spec hd hg'
    rw [abs_of_neg hg']
    constructor
    · intro hq; rw [hq] at h1; linarith
    · intro hle
      by_contra hne
      have : roundTZ g den ≤ -1 := by omega
      nlinarith

theorem roundTZ_ge_two_iff {g den : Int} (hd : 0 < den) :
    2 ≤ |roundTZ g den| ↔ 3 * den < 2 * |g| := by
  by_cases hg : 0 ≤ g
  · obtain ⟨hq0, h1, h2⟩ := roundTZ_pos_spec hd hg
    rw [abs_of_nonneg hg, abs_of_nonneg hq0]
    constructor
    · intro hq; nlinarith
    · intro hlt
      by_contra hle
      have : roundTZ g den ≤ 1 := by omega
      nlinarith
  · have hg' : g < 0 := not_le.mp hg
    obtain ⟨hq0, h1, h2⟩ := roundTZ_neg_spec hd hg'
    rw [abs_of_neg hg', abs_of_nonpos hq0]
    constructor
    · intro hq; nlinarith
    · intro hlt
      by_contra hle
      have : -1 ≤ roundTZ g den := by omega
      nlinarith

theorem roundTZ_abs_le {g den k : Int} (hd : 0 < den) (_hk : 0 ≤ k)
    (h : 2 * |g| ≤ (2 * k + 1) * den) : |roundTZ g den| ≤ k := by
  by_cases hg : 0 ≤ g
  · obtain ⟨hq0, h1, _⟩ := roundTZ_pos_spec hd hg
    rw [abs_of_nonneg hg] at h
    rw [abs_of_nonneg hq0]
    by_contra hgt
    have : k + 1 ≤ roundTZ g den := by omega
    nlinarith
  · have hg' : g < 0 := not_le.mp hg
    obtain ⟨hq0, _, h2⟩ := roundTZ_neg_spec hd hg'
    rw [abs_of_neg hg'] at h
    rw [abs_of_nonpos hq0]
    by_contra hgt
    have : roundTZ g den ≤ -(k + 1) := by omega
    nlinarith

theorem roundTZ_lower_of_abs_ge {g den k : Int} (hd : 0 < den) (_hk : 1 ≤ k)
    (hq : k ≤ |roundTZ g den|) : (2 * k - 1) * den < 2 * |g| := by
  by_cases hg : 0 ≤ g
  · obtain ⟨hq0, h1, _⟩ := roundTZ_pos_spec hd hg
    rw [abs_of_nonneg hg]
    rw [abs_of_nonneg hq0] at hq
    nlinarith
  · have hg' : g < 0 := not_le.mp hg
    obtain ⟨hq0, _, h2⟩ := roundTZ_neg_spec hd hg'
    rw [abs_of_neg hg']
    rw [abs_of_nonpos hq0] at hq
    nlinarith

theorem norm3_subMul3_lt {u v : Vec3} (hv : 0 < norm3 v)
    (hne : roundTZ (dot3 u v) (norm3 v) ≠ 0) :
    norm3 (subMul3 u (roundTZ (dot3 u v) (norm3 v)) v) < norm3 u := by
  rw [norm3_subMul3]
  set g := dot3 u v
  set d := norm3 v
  set q := roundTZ g d
  by_cases hg : 0 ≤ g
  · obtain ⟨hq0, h1, _⟩ := roundTZ_pos_spec hv hg
    have hq1 : 1 ≤ q := by omega
    nlinarith
  · obtain ⟨hq0, _, h2⟩ := roundTZ_neg_spec hv (not_le.mp hg)
    have hq1 : q ≤ -1 := by omega
    nlinarith

theorem norm3_subMul3_le {u v : Vec3} (hv : 0 < norm3 v) :
    norm3 (subMul3 u (roundTZ (dot3 u v) (norm3 v)) v) ≤ norm3 u := by
  by_cases hne : roundTZ (dot3 u v) (norm3 v) = 0
  · rw [norm3_subMul3, hne]; simp
  · exact (norm3_subMul3_lt hv hne).le

/-! ## Exact 2D and 3D Hermite Inequalities (Pure Polynomial Identities) -/

theorem hermite2d_bound {a b g12 : Int} (ha : 0 < a) (hab : a ≤ b) (h12 : 2 * |g12| ≤ a) :
    3 * a ^ 2 ≤ 4 * (a * b - g12 ^ 2) := by
  have hg : 4 * g12 ^ 2 ≤ a ^ 2 := by
    have := two_abs_le_iff.mp h12
    nlinarith
  nlinarith

/-- Pure-integer proof of Seeber's 1831 exact 3D Hermite inequality `a*b*c ≤ 2*det(G)`
using explicit sums of nonnegative products! -/
theorem hermite3d_bound {a b c g12 g13 g23 : Int}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (h12 : 2 * |g12| ≤ a) (h13 : 2 * |g13| ≤ a) (h23 : 2 * |g23| ≤ b)
    (hdiag : ∀ c1 c2 : Int, (c1 = 1 ∨ c1 = -1) → (c2 = 1 ∨ c2 = -1) →
      0 ≤ a + b + 2 * c1 * c2 * g12 + 2 * c1 * g13 + 2 * c2 * g23) :
    a * b * c ≤ 2 * (a * (b * c - g23 ^ 2) - g12 * (g12 * c - g23 * g13)
      + g13 * (g12 * g23 - b * g13)) := by
  set x := 2 * |g12|
  set y := 2 * |g13|
  set z := 2 * |g23|
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hxa : x ≤ a := h12
  have hya : y ≤ a := h13
  have hzb : z ≤ b := h23
  have hx2 : 4 * g12 ^ 2 = x ^ 2 := by dsimp only [x]; nlinarith [sq_abs g12]
  have hy2 : 4 * g13 ^ 2 = y ^ 2 := by dsimp only [y]; nlinarith [sq_abs g13]
  have hz2 : 4 * g23 ^ 2 = z ^ 2 := by dsimp only [z]; nlinarith [sq_abs g23]
  have hprod : 8 * |g12 * g13 * g23| = x * y * z := by
    dsimp only [x, y, z]; rw [abs_mul, abs_mul]; ring
  suffices hmain : 0 ≤ 2 * a * b * c + 8 * g12 * g13 * g23 - a * z ^ 2 - b * y ^ 2 - c * x ^ 2 by
    nlinarith
  have hcb : 0 ≤ (c - b) * (2 * a * b - x ^ 2) := by
    have : x ^ 2 ≤ a * b := by nlinarith
    exact mul_nonneg (by omega) (by nlinarith)
  suffices hcb0 : 0 ≤ 2 * a * b ^ 2 + 8 * g12 * g13 * g23 - a * z ^ 2 - b * y ^ 2 - b * x ^ 2 by
    nlinarith
  by_cases hsign : 0 ≤ g12 * g13 * g23
  · have h8 : 8 * g12 * g13 * g23 = x * y * z := by
      have : |g12 * g13 * g23| = g12 * g13 * g23 := abs_of_nonneg hsign
      linarith
    rw [h8]
    have hsplit :
        b * (2 * a * b ^ 2 + x * y * z - a * z ^ 2 - b * y ^ 2 - b * x ^ 2) =
          a * (b - a) * (2 * b ^ 2 - z ^ 2)
          + (b - z) * (a ^ 2 * (b + z) - b * x * y)
          + b ^ 2 * (a - x) * (a + x - y)
          + b ^ 2 * y * (a - y) := by ring
    have ht1 : 0 ≤ a * (b - a) * (2 * b ^ 2 - z ^ 2) :=
      mul_nonneg (mul_nonneg ha.le (by omega)) (by nlinarith)
    have ht2 : 0 ≤ (b - z) * (a ^ 2 * (b + z) - b * x * y) := by
      have hxy_le : x * y ≤ a ^ 2 := by nlinarith
      have hbxy : b * (x * y) ≤ b * a ^ 2 := mul_le_mul_of_nonneg_left hxy_le hb0.le
      have hsub : 0 ≤ a ^ 2 * (b + z) - b * x * y := by nlinarith [sq_nonneg a]
      exact mul_nonneg (by omega) hsub
    have ht3 : 0 ≤ b ^ 2 * (a - x) * (a + x - y) :=
      mul_nonneg (mul_nonneg (sq_nonneg b) (by omega)) (by omega)
    have ht4 : 0 ≤ b ^ 2 * y * (a - y) :=
      mul_nonneg (mul_nonneg (sq_nonneg b) hy0) (by omega)
    nlinarith
  · have hneg : g12 * g13 * g23 < 0 := not_le.mp hsign
    have h8 : 8 * g12 * g13 * g23 = -(x * y * z) := by
      have : |g12 * g13 * g23| = -(g12 * g13 * g23) := abs_of_neg hneg
      linarith
    rw [h8]
    have hxyz : x + y + z ≤ a + b := by
      have hg12_ne : g12 ≠ 0 := by intro h0; simp [h0] at hneg
      have hg13_ne : g13 ≠ 0 := by intro h0; simp [h0] at hneg
      have hg23_ne : g23 ≠ 0 := by intro h0; simp [h0] at hneg
      rcases lt_or_gt_of_ne hg13_ne with h13lt | h13gt <;>
      rcases lt_or_gt_of_ne hg23_ne with h23lt | h23gt
      · have h12lt : g12 < 0 := by
          have hp : 0 < g13 * g23 := mul_pos_of_neg_of_neg h13lt h23lt
          have hmul : g12 * (g13 * g23) < 0 := by linarith [mul_assoc g12 g13 g23]
          nlinarith
        have hd := hdiag 1 1 (Or.inl rfl) (Or.inl rfl)
        dsimp only [x, y, z]
        rw [abs_of_neg h12lt, abs_of_neg h13lt, abs_of_neg h23lt]; linarith
      · have h12gt : 0 < g12 := by
          have hp : g13 * g23 < 0 := mul_neg_of_neg_of_pos h13lt h23gt
          have hmul : g12 * (g13 * g23) < 0 := by linarith [mul_assoc g12 g13 g23]
          nlinarith
        have hd := hdiag 1 (-1) (Or.inl rfl) (Or.inr rfl)
        dsimp only [x, y, z]
        rw [abs_of_pos h12gt, abs_of_neg h13lt, abs_of_pos h23gt]; linarith
      · have h12gt : 0 < g12 := by
          have hp : g13 * g23 < 0 := mul_neg_of_pos_of_neg h13gt h23lt
          have hmul : g12 * (g13 * g23) < 0 := by linarith [mul_assoc g12 g13 g23]
          nlinarith
        have hd := hdiag (-1) 1 (Or.inr rfl) (Or.inl rfl)
        dsimp only [x, y, z]
        rw [abs_of_pos h12gt, abs_of_pos h13gt, abs_of_neg h23lt]; linarith
      · have h12lt : g12 < 0 := by
          have hp : 0 < g13 * g23 := mul_pos h13gt h23gt
          have hmul : g12 * (g13 * g23) < 0 := by linarith [mul_assoc g12 g13 g23]
          nlinarith
        have hd := hdiag (-1) (-1) (Or.inr rfl) (Or.inr rfl)
        dsimp only [x, y, z]
        rw [abs_of_neg h12lt, abs_of_pos h13gt, abs_of_pos h23gt]; linarith
    by_cases hxy : x + y ≤ a
    · have hid : 2 * a * b ^ 2 + -(x * y * z) - a * z ^ 2 - b * y ^ 2 - b * x ^ 2 =
          a * (b - z) * (b + z) + b * (a - x - y) * (a + x + y)
          + (2 * b - z) * x * y + a * b * (b - a) := by ring
      rw [hid]
      have t1 : 0 ≤ a * (b - z) * (b + z) := mul_nonneg (mul_nonneg ha.le (by omega)) (by omega)
      have t2 : 0 ≤ b * (a - x - y) * (a + x + y) := mul_nonneg (mul_nonneg hb0.le (by omega)) (by omega)
      have t3 : 0 ≤ (2 * b - z) * x * y := mul_nonneg (mul_nonneg (by omega) hx0) hy0
      have t4 : 0 ≤ a * b * (b - a) := mul_nonneg (mul_nonneg ha.le hb0.le) (by omega)
      linarith
    · have hid : 2 * a * b ^ 2 + -(x * y * z) - a * z ^ 2 - b * y ^ 2 - b * x ^ 2 =
          (2 * b - z) * (a - x) * (a - y) + a * (a + b - x - y - z) * (b + z)
          + a * b * (b - a) + b * (x + y - a) * (2 * a - x - y) := by ring
      rw [hid]
      have t1 : 0 ≤ (2 * b - z) * (a - x) * (a - y) := mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      have t2 : 0 ≤ a * (a + b - x - y - z) * (b + z) := mul_nonneg (mul_nonneg ha.le (by omega)) (by omega)
      have t3 : 0 ≤ a * b * (b - a) := mul_nonneg (mul_nonneg ha.le hb0.le) (by omega)
      have t4 : 0 ≤ b * (x + y - a) * (2 * a - x - y) := mul_nonneg (mul_nonneg hb0.le (by omega)) (by omega)
      linarith

/-! ## Exact 2D-CVP Minimality & Diagonal Preservation -/

theorem cvp2d_minimal {v1 v2 v3 : Vec3}
    (h1 : 0 < norm3 v1) (h12le : norm3 v1 ≤ norm3 v2)
    (hg12 : 2 * |dot3 v1 v2| ≤ norm3 v1)
    (hg13 : 2 * |dot3 v3 v1| ≤ norm3 v1)
    (hg23 : 2 * |dot3 v3 v2| ≤ norm3 v2)
    (hdiag : ∀ c1 c2 : Int, (c1 = 1 ∨ c1 = -1) → (c2 = 1 ∨ c2 = -1) →
      norm3 v3 ≤ norm3 (vadd v3 (vadd (vsmul c1 v1) (vsmul c2 v2))))
    (x1 x2 : Int) :
    norm3 v3 ≤ norm3 (vadd v3 (vadd (vsmul x1 v1) (vsmul x2 v2))) := by
  rw [norm3_add_comb]
  set g11 := norm3 v1
  set g22 := norm3 v2
  set g12 := dot3 v1 v2
  set g13 := dot3 v3 v1
  set g23 := dot3 v3 v2
  set a := |x1|
  set b := |x2|
  have ha0 : 0 ≤ a := abs_nonneg x1
  have hb0 : 0 ≤ b := abs_nonneg x2
  by_cases h11 : a = 1 ∧ b = 1
  · have hc1 : x1 = 1 ∨ x1 = -1 := abs_eq (by norm_num) |>.mp h11.1
    have hc2 : x2 = 1 ∨ x2 = -1 := abs_eq (by norm_num) |>.mp h11.2
    have hd := hdiag x1 x2 hc1 hc2
    rw [norm3_add_comb] at hd
    linarith
  · have h12_abs : 2 * x1 * x2 * g12 ≥ -(a * b * g11) := by
      have hle : |2 * x1 * x2 * g12| ≤ a * b * g11 := by
        calc |2 * x1 * x2 * g12| = (a * b) * (2 * |g12|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : Int) ≤ 2)]
              dsimp only [a, b]; ring
          _ ≤ (a * b) * g11 := mul_le_mul_of_nonneg_left hg12 (mul_nonneg ha0 hb0)
      linarith [(abs_le.mp hle).1]
    have h13_abs : 2 * x1 * g13 ≥ -(a * g11) := by
      have hle : |2 * x1 * g13| ≤ a * g11 := by
        calc |2 * x1 * g13| = a * (2 * |g13|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : Int) ≤ 2)]
              dsimp only [a]; ring
          _ ≤ a * g11 := mul_le_mul_of_nonneg_left hg13 ha0
      linarith [(abs_le.mp hle).1]
    have h23_abs : 2 * x2 * g23 ≥ -(b * g22) := by
      have hle : |2 * x2 * g23| ≤ b * g22 := by
        calc |2 * x2 * g23| = b * (2 * |g23|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : Int) ≤ 2)]
              dsimp only [b]; ring
          _ ≤ b * g22 := mul_le_mul_of_nonneg_left hg23 hb0
      linarith [(abs_le.mp hle).1]
    have hx1sq : x1 ^ 2 = a ^ 2 := (sq_abs x1).symm
    have hx2sq : x2 ^ 2 = b ^ 2 := (sq_abs x2).symm
    have hbb : 0 ≤ b ^ 2 - b := by
      by_cases hb1 : b = 0
      · rw [hb1]; norm_num
      · have : 1 ≤ b := by omega
        nlinarith
    have hquad : 0 ≤ a ^ 2 - a * b + b ^ 2 - a - b := by
      by_cases ha0' : a = 0
      · rw [ha0']; nlinarith
      · by_cases hb0' : b = 0
        · rw [hb0']; have : 1 ≤ a := by omega
          nlinarith
        · have ha1 : 1 ≤ a := by omega
          have hb1 : 1 ≤ b := by omega
          have hne : a ≠ 1 ∨ b ≠ 1 := by tauto
          rcases hne with ha2 | hb2
          · have : 2 ≤ a := by omega
            nlinarith [sq_nonneg (a - b), sq_nonneg (a - 2), sq_nonneg (b - 1)]
          · have : 2 ≤ b := by omega
            nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1), sq_nonneg (b - 2)]
    nlinarith

def diagSign (g : Int) : Int := if g < 0 then 1 else -1

theorem diagSign_spec (g : Int) :
    (diagSign g = 1 ∨ diagSign g = -1) ∧ diagSign g * g = -|g| := by
  unfold diagSign
  split_ifs with h
  · exact ⟨Or.inl rfl, by rw [abs_of_neg h]; ring⟩
  · exact ⟨Or.inr rfl, by rw [abs_of_nonneg (not_lt.mp h)]; ring⟩

theorem diag_step_complete {v1 v2 v3 : Vec3}
    (_h1 : 0 < norm3 v1) (_h12le : norm3 v1 ≤ norm3 v2)
    (hg12 : 2 * |dot3 v1 v2| ≤ norm3 v1)
    (hg13 : 2 * |dot3 v3 v1| ≤ norm3 v1)
    (hg23 : 2 * |dot3 v3 v2| ≤ norm3 v2) :
    let c1 := diagSign (dot3 v3 v1)
    let c2 := diagSign (dot3 v3 v2)
    let cand := vadd v3 (vadd (vsmul c1 v1) (vsmul c2 v2))
    let w := if norm3 cand < norm3 v3 then cand else v3
    norm3 w ≤ norm3 v3 ∧
    2 * |dot3 w v1| ≤ norm3 v1 ∧
    2 * |dot3 w v2| ≤ norm3 v2 ∧
    (∀ d1 d2 : Int, (d1 = 1 ∨ d1 = -1) → (d2 = 1 ∨ d2 = -1) →
      norm3 w ≤ norm3 (vadd w (vadd (vsmul d1 v1) (vsmul d2 v2)))) := by
  dsimp only
  set c1 := diagSign (dot3 v3 v1) with hc1_def
  set c2 := diagSign (dot3 v3 v2) with hc2_def
  set cand := vadd v3 (vadd (vsmul c1 v1) (vsmul c2 v2))
  have ⟨hc1s, hc1g⟩ := diagSign_spec (dot3 v3 v1)
  have ⟨hc2s, hc2g⟩ := diagSign_spec (dot3 v3 v2)
  rw [← hc1_def] at hc1s hc1g
  rw [← hc2_def] at hc2s hc2g
  have hc1sq : c1 ^ 2 = 1 := by rcases hc1s with h | h <;> simp [h]
  have hc2sq : c2 ^ 2 = 1 := by rcases hc2s with h | h <;> simp [h]
  have hcand_norm : norm3 cand = norm3 v3 + norm3 v1 + norm3 v2
      + 2 * c1 * c2 * dot3 v1 v2 - 2 * |dot3 v3 v1| - 2 * |dot3 v3 v2| := by
    dsimp only [cand]; rw [norm3_add_comb, hc1sq, hc2sq]; linarith
  have h12' := two_abs_le_iff.mp hg12
  have h13' := two_abs_le_iff.mp hg13
  have h23' := two_abs_le_iff.mp hg23
  by_cases hlt : norm3 cand < norm3 v3
  · simp only [hlt, ↓reduceIte]
    have hprod_neg : c1 * c2 * dot3 v1 v2 < 0 := by linarith
    have hprod_abs : c1 * c2 * dot3 v1 v2 = -|dot3 v1 v2| := by
      have hpm : c1 * c2 = 1 ∨ c1 * c2 = -1 := by
        rcases hc1s with h | h <;> rcases hc2s with h' | h' <;> simp [h, h']
      rcases hpm with hp | hm
      · rw [hp, one_mul] at hprod_neg ⊢; rw [abs_of_neg hprod_neg]; ring
      · rw [hm] at hprod_neg ⊢; have : 0 < dot3 v1 v2 := by linarith
        rw [abs_of_pos this]; ring
    have hsum_gt : norm3 v1 + norm3 v2 < 2 * |dot3 v1 v2| + 2 * |dot3 v3 v1| + 2 * |dot3 v3 v2| := by
      linarith
    have hdot1 : c1 * dot3 cand v1 = norm3 v1 - |dot3 v3 v1| - |dot3 v1 v2| := by
      have hraw : dot3 cand v1 = dot3 v3 v1 + c1 * norm3 v1 + c2 * dot3 v1 v2 := by
        simp only [cand, dot3, norm3, vadd, vsmul]; ring
      calc c1 * dot3 cand v1
          = c1 * dot3 v3 v1 + c1 ^ 2 * norm3 v1 + (c1 * c2 * dot3 v1 v2) := by rw [hraw]; ring
        _ = norm3 v1 - |dot3 v3 v1| - |dot3 v1 v2| := by rw [hc1g, hc1sq, hprod_abs]; ring
    have hdot2 : c2 * dot3 cand v2 = norm3 v2 - |dot3 v3 v2| - |dot3 v1 v2| := by
      have hraw : dot3 cand v2 = dot3 v3 v2 + c1 * dot3 v1 v2 + c2 * norm3 v2 := by
        simp only [cand, dot3, norm3, vadd, vsmul]; ring
      calc c2 * dot3 cand v2
          = c2 * dot3 v3 v2 + (c1 * c2 * dot3 v1 v2) + c2 ^ 2 * norm3 v2 := by rw [hraw]; ring
        _ = norm3 v2 - |dot3 v3 v2| - |dot3 v1 v2| := by rw [hc2g, hc2sq, hprod_abs]; ring
    have hdw1 : 2 * |dot3 cand v1| ≤ norm3 v1 := by
      have h1eq : |dot3 cand v1| = |c1 * dot3 cand v1| := by
        rw [abs_mul]; rcases hc1s with h | h <;> simp [h]
      rw [h1eq, hdot1, two_abs_le_iff]; constructor <;> linarith
    have hdw2 : 2 * |dot3 cand v2| ≤ norm3 v2 := by
      have h2eq : |dot3 cand v2| = |c2 * dot3 cand v2| := by
        rw [abs_mul]; rcases hc2s with h | h <;> simp [h]
      rw [h2eq, hdot2, two_abs_le_iff]; constructor <;> linarith
    refine ⟨hlt.le, hdw1, hdw2, ?_⟩
    intro d1 d2 hd1 hd2
    have heq : vadd cand (vadd (vsmul d1 v1) (vsmul d2 v2)) =
        vadd v3 (vadd (vsmul (c1 + d1) v1) (vsmul (c2 + d2) v2)) := by
      simp only [cand, vadd, vsmul]; ext <;> ring
    rw [heq]
    have hge_v3 : norm3 v3 ≤ norm3 (vadd v3 (vadd (vsmul (c1 + d1) v1) (vsmul (c2 + d2) v2))) := by
      rw [norm3_add_comb]
      rcases hc1s with h1' | h1' <;> rcases hd1 with h2' | h2' <;>
      rcases hc2s with h3' | h3' <;> rcases hd2 with h4' | h4' <;>
      simp only [h1', h2', h3', h4'] <;> linarith
    exact hlt.le.trans hge_v3
  · simp only [hlt, ↓reduceIte]
    have hge : norm3 v3 ≤ norm3 cand := not_lt.mp hlt
    refine ⟨le_rfl, hg13, hg23, ?_⟩
    intro d1 d2 hd1 hd2
    rw [norm3_add_comb]
    have hd1sq : d1 ^ 2 = 1 := by rcases hd1 with h | h <;> simp [h]
    have hd2sq : d2 ^ 2 = 1 := by rcases hd2 with h | h <;> simp [h]
    rw [hd1sq, hd2sq]
    by_cases hsame : d1 = c1 ∧ d2 = c2
    · rw [hsame.1, hsame.2]; linarith
    · have hcase : d1 * dot3 v3 v1 ≥ 0 ∨ d2 * dot3 v3 v2 ≥ 0 := by
        by_cases h1eq : d1 = c1
        · have h2ne : d2 ≠ c2 := fun h2eq => hsame ⟨h1eq, h2eq⟩
          have h2neg : d2 = -c2 := by rcases hc2s with h | h <;> rcases hd2 with h' | h' <;> omega
          right; rw [h2neg]; linarith [abs_nonneg (dot3 v3 v2)]
        · have h1neg : d1 = -c1 := by rcases hc1s with h | h <;> rcases hd1 with h' | h' <;> omega
          left; rw [h1neg]; linarith [abs_nonneg (dot3 v3 v1)]
      have h12b : -norm3 v1 ≤ 2 * d1 * d2 * dot3 v1 v2 := by
        rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;> linarith
      have h13b : -norm3 v1 ≤ 2 * d1 * dot3 v3 v1 := by
        rcases hd1 with rfl | rfl <;> linarith
      have h23b : -norm3 v2 ≤ 2 * d2 * dot3 v3 v2 := by
        rcases hd2 with rfl | rfl <;> linarith
      rcases hcase with hpos | hpos <;> linarith

/-! ## Projection Lower Bound & 2-Step Outer Contraction (`3 * M_{t+2} < 2 * M_t`) -/

theorem proj_lower_bound {v1 v2 v3 : Vec3}
    (ha : 0 < norm3 v1) (_hac : norm3 v1 ≤ norm3 v2)
    (hg12 : 2 * |dot3 v1 v2| ≤ norm3 v1)
    (hg13 : 2 * |dot3 v3 v1| ≤ norm3 v1)
    (hg23 : 2 * |dot3 v3 v2| ≤ norm3 v2)
    (hdiag : ∀ c1 c2 : Int, (c1 = 1 ∨ c1 = -1) → (c2 = 1 ∨ c2 = -1) →
      0 ≤ norm3 v1 + norm3 v2 + 2 * c1 * c2 * dot3 v1 v2 + 2 * c1 * dot3 v3 v1 + 2 * c2 * dot3 v3 v2)
    {y1 y3 : Int} (hk : 2 ≤ |y3|) :
    let a := norm3 v1
    let c := norm3 v2
    let b := norm3 v3
    let k := |y3|
    a * (4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a) ≤
      4 * a * norm3 (vadd v2 (vadd (vsmul y1 v1) (vsmul y3 v3))) := by
  dsimp only
  set a := norm3 v1
  set c := norm3 v2
  set b := norm3 v3
  set g12 := dot3 v1 v2
  set g13 := dot3 v3 v1
  set g23 := dot3 v3 v2
  set k := |y3|
  have hcs : a * norm3 (vadd v2 (vadd (vsmul y1 v1) (vsmul y3 v3))) ≥
      (a * c - g12 ^ 2) + y3 ^ 2 * (a * b - g13 ^ 2) + 2 * y3 * (a * g23 - g12 * g13) := by
    have hexp : a * norm3 (vadd v2 (vadd (vsmul y1 v1) (vsmul y3 v3))) -
        ((a * c - g12 ^ 2) + y3 ^ 2 * (a * b - g13 ^ 2) + 2 * y3 * (a * g23 - g12 * g13)) =
        (a * y1 + g12 + y3 * g13) ^ 2 := by
      simp only [a, c, b, g12, g13, g23, norm3, dot3, vadd, vsmul]; ring
    nlinarith [sq_nonneg (a * y1 + g12 + y3 * g13)]
  set s : Int := if 0 ≤ y3 then 1 else -1
  have hs_pm : s = 1 ∨ s = -1 := by unfold s; split_ifs <;> simp
  have hs2 : s ^ 2 = 1 := by rcases hs_pm with h | h <;> simp [h]
  have hy3_eq : y3 = s * k := by
    unfold s k
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  set x := 2 * g12
  set y := 2 * s * g13
  set z := 2 * s * g23
  suffices hcore : 0 ≤ 4 * k * a * (c + z) + k ^ 2 * a ^ 2 - (x + k * y) ^ 2 by
    have hlin : 4 * ((a * c - g12 ^ 2) + (s * k) ^ 2 * (a * b - g13 ^ 2)
        + 2 * (s * k) * (a * g23 - g12 * g13))
        - a * (4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a) =
        4 * k * a * (c + z) + k ^ 2 * a ^ 2 - (x + k * y) ^ 2 := by
      dsimp only [x, y, z]
      calc 4 * ((a * c - g12 ^ 2) + (s * k) ^ 2 * (a * b - g13 ^ 2)
              + 2 * (s * k) * (a * g23 - g12 * g13))
              - a * (4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a)
          = 4 * k * a * (c + 2 * s * g23) + k ^ 2 * a ^ 2
              - (2 * g12 + k * (2 * s * g13)) ^ 2
              + 4 * k ^ 2 * (a * b - g13 ^ 2) * (s ^ 2 - 1)
              + 4 * k ^ 2 * g13 ^ 2 * (s ^ 2 - 1) := by ring
        _ = 4 * k * a * (c + 2 * s * g23) + k ^ 2 * a ^ 2
              - (2 * g12 + k * (2 * s * g13)) ^ 2 := by rw [hs2]; ring
    rw [hy3_eq] at hcs ⊢
    linarith
  have hx : |x| ≤ a := by dsimp only [x]; rw [abs_mul, abs_of_nonneg (by norm_num)]; exact hg12
  have hy : |y| ≤ a := by
    dsimp only [y]; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    rcases hs_pm with h | h <;> simp [h, hg13]
  have hz : |z| ≤ c := by
    dsimp only [z]; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    rcases hs_pm with h | h <;> simp [h, hg23]
  have hcz : 0 ≤ c + z := by linarith [(abs_le.mp hz).1]
  by_cases hxy : x * y ≤ 0
  · have hbound : (x + k * y) ^ 2 ≤ k ^ 2 * a ^ 2 := by
      have habs : |x + k * y| ≤ k * a := by
        rw [abs_le]
        have hx' := abs_le.mp hx
        have hy' := abs_le.mp hy
        by_cases hxn : 0 ≤ x
        · by_cases hyn : y ≤ 0
          · constructor <;> nlinarith
          · have hypos : 0 < y := not_le.mp hyn
            have hx0 : x = 0 := by
              by_contra hxne
              have : 0 < x := lt_of_le_of_ne hxn (Ne.symm hxne)
              exact not_lt.mpr hxy (mul_pos this hypos)
            rw [hx0]; constructor <;> nlinarith
        · have hxneg : x < 0 := not_le.mp hxn
          have hyn : 0 ≤ y := by
            by_contra hylt
            exact not_lt.mpr hxy (mul_pos_of_neg_of_neg hxneg (not_le.mp hylt))
          constructor <;> nlinarith
      have hsq1 : (x + k * y) ^ 2 = |x + k * y| ^ 2 := (sq_abs _).symm
      have hpos : 0 ≤ |x + k * y| := abs_nonneg _
      have hka0 : 0 ≤ k * a := mul_nonneg (by omega) ha.le
      rw [hsq1]
      have hle2 := mul_le_mul habs habs hpos hka0
      linarith [show (k * a) * (k * a) = k ^ 2 * a ^ 2 by ring,
                show |x + k * y| * |x + k * y| = |x + k * y| ^ 2 by ring]
    have h4ka : 0 ≤ 4 * k * a * (c + z) := mul_nonneg (mul_nonneg (by omega) ha.le) hcz
    linarith
  · have hxy_pos : 0 < x * y := not_le.mp hxy
    set u := |x|
    set v := |y|
    have hsq : (x + k * y) ^ 2 = (u + k * v) ^ 2 := by
      have hxy_eq : x * y = u * v := (abs_of_pos hxy_pos).symm.trans (abs_mul x y)
      calc (x + k * y) ^ 2 = x ^ 2 + 2 * k * (x * y) + k ^ 2 * y ^ 2 := by ring
        _ = u ^ 2 + 2 * k * (u * v) + k ^ 2 * v ^ 2 := by rw [← sq_abs x, ← sq_abs y, hxy_eq]
        _ = (u + k * v) ^ 2 := by ring
    rw [hsq]
    have hu0 : 0 ≤ u := abs_nonneg x
    have hv0 : 0 ≤ v := abs_nonneg y
    have hua : u ≤ a := hx
    have hva : v ≤ a := hy
    by_cases huv : u + v ≤ a
    · have hle1 : u + k * v ≤ k * a := by
        have : (k - 1) * v ≤ (k - 1) * a := mul_le_mul_of_nonneg_left hva (by omega)
        linarith
      have hpos : 0 ≤ u + k * v := add_nonneg hu0 (mul_nonneg (by omega) hv0)
      have hka0 : 0 ≤ k * a := mul_nonneg (by omega) ha.le
      have hle2 := mul_le_mul hle1 hle1 hpos hka0
      have h4ka : 0 ≤ 4 * k * a * (c + z) := mul_nonneg (mul_nonneg (by omega) ha.le) hcz
      linarith [show (u + k * v) * (u + k * v) = (u + k * v) ^ 2 by ring,
                show (k * a) * (k * a) = k ^ 2 * a ^ 2 by ring]
    · have hcz_diag : u + v - a ≤ c + z := by
        set σ : Int := if 0 < x then 1 else -1
        have hσ_pm : σ = 1 ∨ σ = -1 := by unfold σ; split_ifs <;> simp
        have hxσ : σ * x = u := by
          unfold σ u; split_ifs with h
          · rw [one_mul, abs_of_pos h]
          · have hxn : x < 0 := by
              rcases lt_or_eq_of_le (not_lt.mp h) with hlt | heq
              · exact hlt
              · exfalso; rw [heq, zero_mul] at hxy_pos; exact lt_irrefl 0 hxy_pos
            rw [abs_of_neg hxn]; ring
        have hyσ : σ * y = v := by
          unfold σ v; split_ifs with h
          · have hyp : 0 < y := by nlinarith
            rw [one_mul, abs_of_pos hyp]
          · have hxn : x < 0 := by
              rcases lt_or_eq_of_le (not_lt.mp h) with hlt | heq
              · exact hlt
              · exfalso; rw [heq, zero_mul] at hxy_pos; exact lt_irrefl 0 hxy_pos
            have hyn : y < 0 := by nlinarith
            rw [abs_of_neg hyn]; ring
        have hd := hdiag (-(σ * s)) s
          (by rcases hσ_pm with h1 | h1 <;> rcases hs_pm with h2 | h2 <;> simp [h1, h2])
          hs_pm
        have heq1 : 2 * (-(σ * s)) * s * g12 = -(σ * x) := by
          dsimp only [x]; calc 2 * (-(σ * s)) * s * g12 = -(σ * (s ^ 2) * (2 * g12)) := by ring
            _ = -(σ * (2 * g12)) := by rw [hs2, mul_one]
        have heq2 : 2 * (-(σ * s)) * g13 = -(σ * y) := by dsimp only [y]; ring
        have heq3 : 2 * s * g23 = z := rfl
        linarith
      set p := u + v - a
      set q := a - v
      have hp0 : 0 ≤ p := by omega
      have hpa : p ≤ a := by omega
      have hq0 : 0 ≤ q := by omega
      have hqa : q ≤ a := by omega
      have hlin : u + k * v = k * a + p - (k - 1) * q := by dsimp only [p, q]; ring
      rw [hlin]
      have hid : 4 * k * a * p + k ^ 2 * a ^ 2 - (k * a + p - (k - 1) * q) ^ 2 =
          p * (2 * k * a - p) + (k - 1) * q * (2 * k * a - (k - 1) * q) + 2 * (k - 1) * p * q := by
        ring
      have hka_ge : a ≤ k * a := by nlinarith only [ha, hk]
      have hterm1 : 0 ≤ p * (2 * k * a - p) := mul_nonneg hp0 (by linarith)
      have hterm2 : 0 ≤ (k - 1) * q * (2 * k * a - (k - 1) * q) := by
        have h1 : (k - 1) * q ≤ (k - 1) * a := mul_le_mul_of_nonneg_left hqa (by omega)
        have h2 : (k - 1) * a ≤ 2 * k * a := by linarith
        exact mul_nonneg (mul_nonneg (by omega) hq0) (by linarith)
      have hterm3 : 0 ≤ 2 * (k - 1) * p * q :=
        mul_nonneg (mul_nonneg (by omega) hp0) hq0
      have hmono : 4 * k * a * p ≤ 4 * k * a * (c + z) :=
        mul_le_mul_of_nonneg_left hcz_diag (mul_nonneg (by omega) ha.le)
      linarith

theorem branch1_drop {a b c nw k : Int} (ha : 0 < a) (hab : a ≤ b) (hk : 2 ≤ k)
    (hproj : a * (4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a) ≤ 4 * a * nw)
    (hshort : nw < b) : 2 * b < c := by
  have h1 : 4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a ≤ 4 * nw := by nlinarith
  have hk_id : 8 * (k - 1) ≤ 3 * k ^ 2 - 4 := by nlinarith [sq_nonneg (k - 2)]
  nlinarith

theorem branch3_drop {a b c nw k : Int} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hk : 2 ≤ k)
    (hproj : a * (4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a) ≤ 4 * a * nw)
    (hshort : nw < b) : 3 * b < 2 * c := by
  have h1 : 4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a ≤ 4 * nw := by nlinarith
  have hk_id : 3 * (k ^ 2 + 4 * k - 4) ≤ 8 * (k ^ 2 - 1) := by nlinarith
  nlinarith

/-! ## Exact Integer Jump Bounds (Outer `T ≤ 119`, Gauss `G ≤ 142`, 1D-Proj `P ≤ 746`) -/

def drop23 (M : Nat) : Nat := (2 * M - 1) / 3

def drop23N : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m => drop23N n (drop23 m)

theorem drop23N_59_eq_zero : drop23N 59 M0_max_nat = 0 := by
  norm_num [drop23N, drop23, M0_max_nat]

theorem drop23_mono {a b : Nat} (h : a ≤ b) : drop23 a ≤ drop23 b := by
  unfold drop23; omega

theorem drop23N_mono (n : Nat) {a b : Nat} (h : a ≤ b) : drop23N n a ≤ drop23N n b := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih (drop23_mono h)

theorem drop23_of_lt {m1 m2 : Int} (h : 3 * m2 < 2 * m1) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) :
    m2.toNat ≤ drop23 m1.toNat := by
  unfold drop23; omega

theorem pow3_23_gt_M0 : M0_max < 3 ^ 23 := by decide
theorem pow16_9_gt_M0 : M0_max < 16 ^ 9 := by decide

/-! ## 1D Alternating Projection Contraction (`|q2'| ≤ (|q2| + 3) / 4` & `|q2|=1` Tail) -/

theorem proj1d_half_step {g_prev g_cross q den_next : Int}
    (hden : 0 < den_next)
    (hprev : 2 * |g_prev| ≤ den_next)
    (hcross : 2 * |g_cross| ≤ den_next) :
    |roundTZ (g_prev - q * g_cross) den_next| ≤ (|q| + 1) / 2 := by
  have h1 : 2 * |g_prev - q * g_cross| ≤ (|q| + 1) * den_next := by
    have htri : |g_prev - q * g_cross| ≤ |g_prev| + |q * g_cross| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le g_prev (-(q * g_cross))
    rw [abs_mul] at htri
    nlinarith [abs_nonneg q]
  have hq0 : 0 ≤ |q| := abs_nonneg q
  set k := (|q| + 1) / 2
  have hk0 : 0 ≤ k := by dsimp only [k]; omega
  have hk_bound : |q| + 1 ≤ 2 * k + 1 := by dsimp only [k]; omega
  exact roundTZ_abs_le hden hk0 (by nlinarith)

theorem proj1d_pair_step {g13_0 g12 g23_1 q2 q1 g11 g22 : Int}
    (hg11 : 0 < g11) (h12le : g11 ≤ g22)
    (h12 : 2 * |g12| ≤ g11)
    (h13 : 2 * |g13_0| ≤ g11)
    (hq1 : q1 = roundTZ (g13_0 - q2 * g12) g11)
    (h23 : 2 * |g23_1| ≤ g22) :
    |roundTZ (g23_1 - q1 * g12) g22| ≤ (|q2| + 3) / 4 := by
  have hq1_le : |q1| ≤ (|q2| + 1) / 2 := by
    rw [hq1]; exact proj1d_half_step hg11 h13 h12
  have h12_2 : 2 * |g12| ≤ g22 := h12.trans h12le
  have hq2_le : |roundTZ (g23_1 - q1 * g12) g22| ≤ (|q1| + 1) / 2 :=
    proj1d_half_step (by omega) h23 h12_2
  omega

theorem proj1d_unit_tail {g13_0 g23_0 g12 g11 g22 q2 q1 q2' : Int}
    (hg11 : 0 < g11) (h12le : g11 ≤ g22)
    (h12 : 2 * |g12| ≤ g11)
    (h13_0 : 2 * |g13_0| ≤ g11)
    (hq2_def : q2 = roundTZ g23_0 g22) (hq2_unit : |q2| = 1)
    (hq1_def : q1 = roundTZ (g13_0 - q2 * g12) g11) (hq1_ne : q1 ≠ 0)
    (hq2'_def : q2' = roundTZ ((g23_0 - q2 * g22) - q1 * g12) g22) (hq2'_ne : q2' ≠ 0) :
    roundTZ (((g13_0 - q2 * g12) - q1 * g11) - q2' * g12) g11 = 0 := by
  rw [roundTZ_eq_zero_iff hg11, two_abs_le_iff]
  have hq1_le : |q1| ≤ 1 := by
    have := proj1d_half_step (q := q2) hg11 h13_0 h12
    rw [← hq1_def, hq2_unit] at this; omega
  have hq1_unit : |q1| = 1 := by
    have hpos : 0 < |q1| := abs_pos.mpr hq1_ne
    omega
  have hg23_1_rem : 2 * |g23_0 - q2 * g22| ≤ g22 := by
    rw [hq2_def]; exact roundTZ_rem_bound (by omega)
  have hq2'_le : |q2'| ≤ 1 := by
    have := proj1d_half_step (q := q1) (by omega : 0 < g22) hg23_1_rem (h12.trans h12le)
    rw [← hq2'_def, hq1_unit] at this; omega
  have hq2'_unit : |q2'| = 1 := by
    have hpos : 0 < |q2'| := abs_pos.mpr hq2'_ne
    omega
  have hq2_strict : -g22 < 2 * q2 * (g23_0 - q2 * g22) := by
    by_cases h0 : 0 ≤ g23_0
    · obtain ⟨hpos, hlo, _⟩ := roundTZ_pos_spec (by omega : 0 < g22) h0
      rw [← hq2_def] at hpos hlo
      have hq2_eq : q2 = 1 := by rw [abs_of_nonneg hpos] at hq2_unit; exact hq2_unit
      rw [hq2_eq] at hlo ⊢; linarith
    · obtain ⟨hneg, _, hhi⟩ := roundTZ_neg_spec (by omega : 0 < g22) (not_le.mp h0)
      rw [← hq2_def] at hneg hhi
      have hq2_eq : q2 = -1 := by rw [abs_of_nonpos hneg] at hq2_unit; omega
      rw [hq2_eq] at hhi ⊢; linarith
  have hq1_strict : g11 < 2 * q1 * (g13_0 - q2 * g12) := by
    by_cases h0 : 0 ≤ g13_0 - q2 * g12
    · obtain ⟨hpos, hlo, _⟩ := roundTZ_pos_spec hg11 h0
      rw [← hq1_def] at hpos hlo
      have hq1_eq : q1 = 1 := by rw [abs_of_nonneg hpos] at hq1_unit; exact hq1_unit
      rw [hq1_eq] at hlo ⊢; linarith
    · obtain ⟨hneg, _, hhi⟩ := roundTZ_neg_spec hg11 (not_le.mp h0)
      rw [← hq1_def] at hneg hhi
      have hq1_eq : q1 = -1 := by rw [abs_of_nonpos hneg] at hq1_unit; omega
      rw [hq1_eq] at hhi ⊢; linarith
  have hq2'_strict : g22 < 2 * q2' * ((g23_0 - q2 * g22) - q1 * g12) := by
    by_cases h0 : 0 ≤ (g23_0 - q2 * g22) - q1 * g12
    · obtain ⟨hpos, hlo, _⟩ := roundTZ_pos_spec (by omega : 0 < g22) h0
      rw [← hq2'_def] at hpos hlo
      have hq2'_eq : q2' = 1 := by rw [abs_of_nonneg hpos] at hq2'_unit; exact hq2'_unit
      rw [hq2'_eq] at hlo ⊢; linarith
    · obtain ⟨hneg, _, hhi⟩ := roundTZ_neg_spec (by omega : 0 < g22) (not_le.mp h0)
      rw [← hq2'_def] at hneg hhi
      have hq2'_eq : q2' = -1 := by rw [abs_of_nonpos hneg] at hq2'_unit; omega
      rw [hq2'_eq] at hhi ⊢; linarith
  have h12' := two_abs_le_iff.mp h12
  have h13' := two_abs_le_iff.mp h13_0
  have h23' := two_abs_le_iff.mp hg23_1_rem
  rcases abs_eq (by norm_num : (0 : Int) ≤ 1) |>.mp hq2_unit with rfl | rfl <;>
  rcases abs_eq (by norm_num : (0 : Int) ≤ 1) |>.mp hq1_unit with rfl | rfl <;>
  rcases abs_eq (by norm_num : (0 : Int) ≤ 1) |>.mp hq2'_unit with rfl | rfl <;>
  constructor <;> linarith

theorem proj1d_telescope_drop {v3' v2 : Vec3} {n3_in : Int} {d : Nat}
    (hn2 : 0 < norm3 v2) (hle : norm3 v3' ≤ n3_in) (_hd : 1 ≤ d)
    (hk : (4 : Int) ^ d + 1 ≤ |roundTZ (dot3 v3' v2) (norm3 v2)|) :
    (16 : Int) ^ d * norm3 v2 < n3_in := by
  have h4d : (1 : Int) ≤ (4 : Int) ^ d := one_le_pow₀ (by norm_num)
  have h4 : (1 : Int) ≤ (4 : Int) ^ d + 1 := by linarith
  have hdot := roundTZ_lower_of_abs_ge hn2 h4 hk
  have hcs := cauchy_schwarz3 v3' v2
  have hsq : ((2 * ((4 : Int) ^ d + 1) - 1) * norm3 v2) ^ 2 < 4 * (dot3 v3' v2) ^ 2 := by
    have hpos : 0 ≤ (2 * ((4 : Int) ^ d + 1) - 1) * norm3 v2 := by nlinarith
    nlinarith [sq_abs (dot3 v3' v2)]
  have hpow : (16 : Int) ^ d = ((4 : Int) ^ d) ^ 2 := by
    rw [show (16 : Int) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  rw [hpow]
  have hge : 4 * ((4 : Int) ^ d) ^ 2 * norm3 v2 ^ 2 < ((2 * ((4 : Int) ^ d + 1) - 1) * norm3 v2) ^ 2 := by
    have hcoef : 4 * ((4 : Int) ^ d) ^ 2 < (2 * ((4 : Int) ^ d + 1) - 1) ^ 2 := by nlinarith
    have hn2sq : 0 < norm3 v2 ^ 2 := by nlinarith
    nlinarith
  have hlt_sq : 4 * ((4 : Int) ^ d) ^ 2 * norm3 v2 ^ 2 < 4 * n3_in * norm3 v2 := by nlinarith
  nlinarith

/-! ## Overflow Headroom Bounds (`< 2^41 ≪ 2^63`) -/

theorem coord_bound_of_norm {v : Vec3} (h : norm3 v ≤ M0_max) :
    |v.1| < 2 ^ 18 ∧ |v.2.1| < 2 ^ 18 ∧ |v.2.2| < 2 ^ 18 := by
  simp only [norm3, dot3, M0_max] at h
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;>
    nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]

theorem dot3_bound_of_norm {u v : Vec3} (hu : norm3 u ≤ M0_max) (hv : norm3 v ≤ M0_max) :
    |dot3 u v| ≤ M0_max := by
  have hcs := cauchy_schwarz3 u v
  have : dot3 u v ^ 2 ≤ M0_max ^ 2 := hcs.trans (by nlinarith [norm3_nonneg u, norm3_nonneg v])
  rw [abs_le]; constructor <;> nlinarith [M0_max_val]

theorem roundTZ_bound_of_norm {u v : Vec3} (hu : norm3 u ≤ M0_max) (hv0 : 0 < norm3 v) :
    |roundTZ (dot3 u v) (norm3 v)| < 2 ^ 18 := by
  have hcs := cauchy_schwarz3 u v
  have hq : |roundTZ (dot3 u v) (norm3 v)| ≤ 2 ^ 18 - 1 := by
    apply roundTZ_abs_le hv0 (by norm_num)
    have : (2 * |dot3 u v|) ^ 2 ≤ (2 * (2 ^ 18 - 1) + 1) ^ 2 * norm3 v ^ 2 := by
      have h1 : (2 * |dot3 u v|) ^ 2 = 4 * dot3 u v ^ 2 := by nlinarith [sq_abs (dot3 u v)]
      rw [h1]
      have : 4 * M0_max ≤ (2 * (2 ^ 18 - 1) + 1) ^ 2 := by decide
      nlinarith [norm3_nonneg u]
    nlinarith [abs_nonneg (dot3 u v)]
  omega

theorem diag_cand_norm_bound {v1 v2 v3 : Vec3} {c1 c2 : Int}
    (h1 : norm3 v1 ≤ M0_max) (h2 : norm3 v2 ≤ M0_max) (h3 : norm3 v3 ≤ M0_max)
    (hc1 : c1 = 1 ∨ c1 = -1) (hc2 : c2 = 1 ∨ c2 = -1) :
    norm3 (vadd v3 (vadd (vsmul c1 v1) (vsmul c2 v2))) ≤ 9 * M0_max := by
  rw [norm3_add_comb]
  have hc1s : c1 ^ 2 = 1 := by rcases hc1 with h | h <;> simp [h]
  have hc2s : c2 ^ 2 = 1 := by rcases hc2 with h | h <;> simp [h]
  have d12 := abs_le.mp (dot3_bound_of_norm h1 h2)
  have d13 := abs_le.mp (dot3_bound_of_norm h3 h1)
  have d23 := abs_le.mp (dot3_bound_of_norm h3 h2)
  rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> nlinarith

end HermiteSVP.Dim3
