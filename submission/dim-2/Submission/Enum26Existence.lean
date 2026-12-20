import Submission.Gauss

namespace HermiteSVP.Enum26

open HermiteSVP.Gauss35

/-- Unimodular 2D Gauss reduction by well-founded descent on `u.norm`. -/
private theorem exists_reduced_pair (u0 v0 : Vec2) (hdet0 : u0.det v0 ≠ 0) :
    ∃ (a0 a1 : Int) (u v : Vec2),
      u.x = a0 * u0.x + a1 * v0.x ∧ u.y = a0 * u0.y + a1 * v0.y ∧
      |u.det v| = |u0.det v0| ∧ u.norm ≤ v.norm ∧ |2 * u.dot v| ≤ u.norm := by
  suffices h : ∀ (m : Nat) (a0 a1 b0 b1 : Int) (u v : Vec2),
      u.norm.toNat = m →
      u.x = a0 * u0.x + a1 * v0.x → u.y = a0 * u0.y + a1 * v0.y →
      v.x = b0 * u0.x + b1 * v0.x → v.y = b0 * u0.y + b1 * v0.y →
      |u.det v| = |u0.det v0| →
      ∃ (c0 c1 : Int) (w w' : Vec2),
        w.x = c0 * u0.x + c1 * v0.x ∧ w.y = c0 * u0.y + c1 * v0.y ∧
        |w.det w'| = |u0.det v0| ∧ w.norm ≤ w'.norm ∧ |2 * w.dot w'| ≤ w.norm by
    exact h u0.norm.toNat 1 0 0 1 u0 v0 rfl (by ring) (by ring) (by ring) (by ring) rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a0 a1 b0 b1 u v hm hux huy hvx hvy hdet
    have hu_pos : 0 < u.norm := by
      have hnn := u.norm_nonneg
      by_contra hle
      have h0 : u.norm = 0 := by omega
      obtain ⟨hx, hy⟩ := (Vec2.norm_eq_zero_iff u).mp h0
      have hd0 : u.det v = 0 := by unfold Vec2.det; rw [hx, hy]; ring
      rw [hd0, abs_zero] at hdet
      exact hdet0 (abs_eq_zero.mp hdet.symm)
    set q := roundAway (u.dot v) u.norm
    set v' := v.subMul q u
    have hred : |2 * u.dot v'| ≤ u.norm := by
      dsimp only [v', q]; rw [Vec2.dot_subMul]; exact roundAway_rem_bound hu_pos
    have hdet' : |u.det v'| = |u0.det v0| := by
      dsimp only [v']; rw [Vec2.det_subMul]; exact hdet
    by_cases hle : u.norm ≤ v'.norm
    · exact ⟨a0, a1, u, v', hux, huy, hdet', hle, hred⟩
    · have hlt : v'.norm < u.norm := by omega
      have hm' : v'.norm.toNat < m := by
        have hnn_v' := v'.norm_nonneg
        omega
      have hv'x : v'.x = (b0 - q * a0) * u0.x + (b1 - q * a1) * v0.x := by
        dsimp only [v', Vec2.subMul]; rw [hux, hvx]; ring
      have hv'y : v'.y = (b0 - q * a0) * u0.y + (b1 - q * a1) * v0.y := by
        dsimp only [v', Vec2.subMul]; rw [huy, hvy]; ring
      have hdet_sw : |v'.det u| = |u0.det v0| := by
        rw [Vec2.det_swap, abs_neg]; exact hdet'
      exact ih v'.norm.toNat hm' (b0 - q * a0) (b1 - q * a1) a0 a1 v' u rfl
        hv'x hv'y hux huy hdet_sw

/-- Existence of a Gauss-reduced target `(c0, c1)` with `|c0|, |c1| < 2^18`, `0 ≤ wx < 2^18`,
`|wy| < 2^18`, and `3 * (wx^2 + wy^2)^2 ≤ 4 * (basis.det)^2`. -/
theorem exists_target_k2 (basis : Basis 2) (hdet : basis.det ≠ 0) (hfit : EntriesFit 17 basis) :
    ∃ c0 c1 : Int,
      -(2^18 : Int) < c0 ∧ c0 < 2^18 ∧
      -(2^18 : Int) < c1 ∧ c1 < 2^18 ∧
      (c0 ≠ 0 ∨ c1 ≠ 0) ∧
      let wx := c0 * basis 0 0 + c1 * basis 0 1
      let wy := c0 * basis 1 0 + c1 * basis 1 1
      0 ≤ wx ∧ wx < 2^18 ∧ -(2^18 : Int) < wy ∧ wy < 2^18 ∧
      1 ≤ wx^2 + wy^2 ∧ 3 * (wx^2 + wy^2)^2 ≤ 4 * (basis.det)^2 := by
  let u0 : Vec2 := ⟨basis 0 0, basis 1 0⟩
  let v0 : Vec2 := ⟨basis 0 1, basis 1 1⟩
  have hdet0_eq : u0.det v0 = basis.det := by
    simp only [u0, v0, Vec2.det, Matrix.det_fin_two]; ring
  have hdet0 : u0.det v0 ≠ 0 := hdet0_eq.symm ▸ hdet
  obtain ⟨a0, a1, u, v, hux, huy, hdet_uv, hle_uv, hred⟩ := exists_reduced_pair u0 v0 hdet0
  have hu_pos : 1 ≤ u.norm := by
    have hnn := u.norm_nonneg
    by_contra hlt
    have h0 : u.norm = 0 := by omega
    obtain ⟨hx, hy⟩ := (Vec2.norm_eq_zero_iff u).mp h0
    have hd0 : u.det v = 0 := by unfold Vec2.det; rw [hx, hy]; ring
    rw [hd0, abs_zero] at hdet_uv
    exact hdet0 (abs_eq_zero.mp hdet_uv.symm)
  have hlag := Vec2.lagrange u v
  have hdot_sq : 4 * (u.dot v)^2 ≤ u.norm^2 := by
    have h1 : (2 * u.dot v)^2 ≤ u.norm^2 := by
      rw [← sq_abs (2 * u.dot v)]; exact pow_le_pow_left₀ (abs_nonneg _) hred 2
    linarith
  have hdet_sq : (u.det v)^2 = (basis.det)^2 := by
    rw [← sq_abs (u.det v), hdet_uv, hdet0_eq, sq_abs]
  have h34 : 3 * u.norm^2 ≤ 4 * (basis.det)^2 := by
    have hmul : u.norm^2 ≤ u.norm * v.norm := by nlinarith
    nlinarith
  -- Bound column norms and |det|
  have hcol_norm : ∀ j : Fin 2, (basis 0 j)^2 + (basis 1 j)^2 ≤ 2 * 131071^2 := fun j => by
    have h0 := hfit 0 j; have h1 := hfit 1 j
    have ha0 : |basis 0 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have ha1 : |basis 1 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have hs0 : (basis 0 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha0 2
    have hs1 : (basis 1 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
    linarith
  have hu0_norm : u0.norm ≤ 2 * 131071^2 := hcol_norm 0
  have hv0_norm : v0.norm ≤ 2 * 131071^2 := hcol_norm 1
  have hdet_le : (basis.det)^2 ≤ (2 * 131071^2)^2 := by
    have hl := Vec2.lagrange u0 v0
    rw [hdet0_eq] at hl
    have hmul : u0.norm * v0.norm ≤ (2 * 131071^2)^2 := by
      nlinarith [u0.norm_nonneg, v0.norm_nonneg]
    nlinarith [sq_nonneg (u0.dot v0)]
  have hdet_ge1 : 1 ≤ (basis.det)^2 := by
    have : 1 ≤ |basis.det| := Int.one_le_abs hdet
    rw [← sq_abs]; nlinarith
  -- Coordinate bound: u.norm < (2^18)^2 => |u.x| < 2^18, |u.y| < 2^18
  have hunorm_lt : u.norm < (2^18 : Int)^2 := by
    have hnum : (4 : Int) * (2 * 131071^2)^2 < 3 * ((2^18)^2)^2 := by norm_num
    nlinarith [u.norm_nonneg]
  have hux_abs : |u.x| < 2^18 := by
    have : u.x^2 < (2^18 : Int)^2 := by unfold Vec2.norm at hunorm_lt; linarith [sq_nonneg u.y]
    nlinarith [sq_abs u.x, abs_nonneg u.x]
  have huy_abs : |u.y| < 2^18 := by
    have : u.y^2 < (2^18 : Int)^2 := by unfold Vec2.norm at hunorm_lt; linarith [sq_nonneg u.x]
    nlinarith [sq_abs u.y, abs_nonneg u.y]
  -- Helper: from `det^2 * a^2 ≤ u.norm * N` and `N ≤ 2*131071^2`, deduce `|a| < 2^18`!
  have cramer_bound : ∀ (a N : Int), 0 ≤ N → N ≤ 2 * 131071^2 →
      (basis.det)^2 * a^2 ≤ u.norm * N → |a| < 2^18 := by
    intro a N hN0 hN_le h1
    have hsq1 : ((basis.det)^2 * a^2)^2 ≤ (u.norm * N)^2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hsq2 : 3 * (u.norm * N)^2 ≤ 4 * (basis.det)^2 * N^2 := by
      have hN2 : 0 ≤ N^2 := sq_nonneg N
      have h := mul_le_mul_of_nonneg_right h34 hN2
      linarith [show 3 * (u.norm * N)^2 = 3 * u.norm^2 * N^2 by ring,
                show 4 * (basis.det)^2 * N^2 = 4 * (basis.det)^2 * N^2 by ring]
    have hsq3 : (basis.det)^2 * (3 * (basis.det)^2 * a^4) ≤ (basis.det)^2 * (4 * N^2) := by
      have hmul : 3 * ((basis.det)^2 * a^2)^2 = (basis.det)^2 * (3 * (basis.det)^2 * a^4) := by ring
      linarith
    have hsq4 : 3 * (basis.det)^2 * a^4 ≤ 4 * N^2 :=
      le_of_mul_le_mul_left hsq3 (by linarith : 0 < (basis.det)^2)
    have hsq5 : 3 * a^4 ≤ 3 * (basis.det)^2 * a^4 := by
      have ha4 : 0 ≤ 3 * a^4 := by positivity
      have := mul_le_mul_of_nonneg_right hdet_ge1 ha4
      linarith
    have hN2_le : N^2 ≤ (2 * 131071^2)^2 := pow_le_pow_left₀ hN0 hN_le 2
    have hnum : (4 : Int) * (2 * 131071^2)^2 < 3 * (2^18)^4 := by norm_num
    have ha4_lt : a^4 < (2^18 : Int)^4 := by linarith
    have ha2_lt : a^2 < (2^18 : Int)^2 := by
      by_contra hge
      have : ((2^18 : Int)^2)^2 ≤ (a^2)^2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
      linarith [show (a^2)^2 = a^4 by ring, show ((2^18 : Int)^2)^2 = (2^18 : Int)^4 by ring]
    nlinarith [sq_abs a, abs_nonneg a]
  have ha0_abs : |a0| < 2^18 := by
    apply cramer_bound a0 v0.norm v0.norm_nonneg hv0_norm
    have hcram : basis.det * a0 = u.det v0 := by
      rw [← hdet0_eq]; unfold Vec2.det; rw [hux, huy]; ring
    have hcs : (u.det v0)^2 ≤ u.norm * v0.norm := by
      linarith only [Vec2.lagrange u v0, sq_nonneg (u.dot v0)]
    rw [show (basis.det)^2 * a0^2 = (basis.det * a0)^2 by ring, hcram]; exact hcs
  have ha1_abs : |a1| < 2^18 := by
    apply cramer_bound a1 u0.norm u0.norm_nonneg hu0_norm
    have hcram : basis.det * a1 = u0.det u := by
      rw [← hdet0_eq]; unfold Vec2.det; rw [hux, huy]; ring
    have hcs : (u0.det u)^2 ≤ u.norm * u0.norm := by
      linarith only [Vec2.lagrange u0 u, sq_nonneg (u0.dot u), mul_comm u0.norm u.norm]
    rw [show (basis.det)^2 * a1^2 = (basis.det * a1)^2 by ring, hcram]; exact hcs
  have hne_a : a0 ≠ 0 ∨ a1 ≠ 0 := by
    by_contra h0; push_neg at h0
    obtain ⟨h0a, h1a⟩ := h0
    rw [h0a, h1a] at hux huy
    have : u.norm = 0 := by unfold Vec2.norm; rw [hux, huy]; ring
    omega
  -- Ensure wx ≥ 0 by negating (a0, a1) if u.x < 0!
  by_cases hx_nn : 0 ≤ u.x
  · refine ⟨a0, a1, (abs_lt.mp ha0_abs).1, (abs_lt.mp ha0_abs).2,
      (abs_lt.mp ha1_abs).1, (abs_lt.mp ha1_abs).2, hne_a, ?_⟩
    dsimp only
    rw [← hux, ← huy]
    exact ⟨hx_nn, (abs_lt.mp hux_abs).2, (abs_lt.mp huy_abs).1, (abs_lt.mp huy_abs).2, hu_pos, h34⟩
  · refine ⟨-a0, -a1, by linarith [(abs_lt.mp ha0_abs).2], by linarith [(abs_lt.mp ha0_abs).1],
      by linarith [(abs_lt.mp ha1_abs).2], by linarith [(abs_lt.mp ha1_abs).1],
      by rcases hne_a with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)], ?_⟩
    dsimp only
    have hx' : (-a0) * basis 0 0 + (-a1) * basis 0 1 = -u.x := by rw [hux]; dsimp [u0, v0]; ring
    have hy' : (-a0) * basis 1 0 + (-a1) * basis 1 1 = -u.y := by rw [huy]; dsimp [u0, v0]; ring
    rw [hx', hy']
    have hsq : (-u.x)^2 + (-u.y)^2 = u.norm := by unfold Vec2.norm; ring
    rw [hsq]
    exact ⟨by omega, by linarith [(abs_lt.mp hux_abs).1],
      by linarith [(abs_lt.mp huy_abs).2], by linarith [(abs_lt.mp huy_abs).1], hu_pos, h34⟩

/-- Any nonzero 2D lattice vector satisfying `3 * norm^2 ≤ 4 * (basis.det)^2` certifies
`HermiteShortVector 87967528 81863009`. -/
theorem hermite_of_sq_le (basis : Basis 2) (wx wy : Int)
    (hlat : InLattice basis (fun i => match i with | ⟨0, _⟩ => wx | ⟨1, _⟩ => wy))
    (hpos : 1 ≤ wx^2 + wy^2) (h34 : 3 * (wx^2 + wy^2)^2 ≤ 4 * (basis.det)^2) :
    HermiteShortVector 87967528 81863009 basis
      (fun i => match i with | ⟨0, _⟩ => wx | ⟨1, _⟩ => wy) := by
  let vec : Vector 2 := fun i => match i with | ⟨0, _⟩ => wx | ⟨1, _⟩ => wy
  have hne : vec ≠ 0 := by
    intro h0
    have hx : wx = 0 := congrFun h0 0
    have hy : wy = 0 := congrFun h0 1
    rw [hx, hy] at hpos; norm_num at hpos
  refine ⟨hne, hlat, ?_⟩
  unfold HermiteLengthBound
  have hsq : squaredNorm vec = wx^2 + wy^2 := by simp [squaredNorm, vec, Fin.sum_univ_two]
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
    have h4 : (81863009 : ℝ)^4 * ((wx^2 + wy^2 : Int) : ℝ)^2 ≤ (87967528 : ℝ)^4 * (|basis.det| : ℝ)^2 := by
      have h34_r : (3 : ℝ) * ((wx^2 + wy^2 : Int) : ℝ)^2 ≤ 4 * (|basis.det| : ℝ)^2 := by
        have h1 : (3 : Int) * (wx^2 + wy^2)^2 ≤ 4 * |basis.det|^2 := by rwa [sq_abs]
        exact_mod_cast h1
      have hnum : (4 : ℝ) * (81863009 : ℝ)^4 ≤ 3 * (87967528 : ℝ)^4 := by norm_num
      nlinarith [sq_nonneg ((wx^2 + wy^2 : Int) : ℝ), sq_nonneg (|basis.det| : ℝ)]
    have hlhs_nn : 0 ≤ ((wx^2 + wy^2 : Int) : ℝ) * (81863009 : ℝ)^2 := by
      have : (0 : ℝ) ≤ ((wx^2 + wy^2 : Int) : ℝ) := by exact_mod_cast (show 0 ≤ wx^2 + wy^2 by omega)
      positivity
    have hrhs_nn : 0 ≤ (87967528 : ℝ)^2 * (|basis.det| : ℝ) := by positivity
    nlinarith

end HermiteSVP.Enum26
