import Submission.Spec

namespace HermiteSVP.RiscvChallenge

/-- Net correction selector produced by the two `slt` comparisons. -/
def sel (a r : Int) : Int :=
  (if a < r + r then (1 : Int) else 0) - (if r + r < -a then (1 : Int) else 0)

/-- Centred representative of `r` modulo `a`. -/
def cen (a r : Int) : Int := r - a * sel a r

/-- The arithmetic image of `Spec.prog` with the determinant abstracted. -/
def body (d b0 b1 : Int) : Int × Int :=
  let a := |d|
  let w0 := cen a (Int.tmod b0 d)
  let w1 := cen a (Int.tmod b1 d)
  let z : Int := if w0 = 0 ∧ w1 = 0 then 1 else 0
  let c : Int := if 262144 < a then 1 else 0
  (w0 + a * z + (b0 - (w0 + a * z)) * c, w1 + (b1 - w1) * c)

theorem prog_eq (b00 b01 b10 b11 : Int) :
    Spec.prog b00 b01 b10 b11 = body (b00 * b11 - b01 * b10) b00 b10 := by
  simp only [Spec.prog, body, cen, sel, Spec.abs_spec, zero_sub]
  rfl


/-! ## (A) Shift structure -/

theorem exists_of_dvd {d b x : Int} (h : d ∣ b - x) : ∃ m : Int, x = b - d * m := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by linear_combination -hm⟩

theorem dvd_abs_self (d : Int) : d ∣ |d| := (dvd_abs d d).mpr dvd_rfl

theorem dvd_blend {d b x c : Int} (h : d ∣ b - x) : d ∣ b - (x + (b - x) * c) := by
  have e : b - (x + (b - x) * c) = (b - x) * (1 - c) := by ring
  rw [e]; exact h.mul_right _

theorem dvd_cen (d b s : Int) : d ∣ b - (Int.tmod b d - |d| * s) := by
  have e : b - (Int.tmod b d - |d| * s) = (b - Int.tmod b d) + |d| * s := by ring
  rw [e]
  exact dvd_add Int.dvd_self_sub_tmod ((dvd_abs_self d).mul_right _)

theorem dvd_cen_z (d b s zz : Int) : d ∣ b - (Int.tmod b d - |d| * s + |d| * zz) := by
  have e : b - (Int.tmod b d - |d| * s + |d| * zz)
      = (b - Int.tmod b d) + |d| * (s - zz) := by ring
  rw [e]
  exact dvd_add Int.dvd_self_sub_tmod ((dvd_abs_self d).mul_right _)

theorem body_shift (d b0 b1 : Int) : ∃ m0 m1 : Int,
    (body d b0 b1).1 = b0 - d * m0 ∧ (body d b0 b1).2 = b1 - d * m1 := by
  simp only [body, cen]
  obtain ⟨m0, h0⟩ := exists_of_dvd (dvd_blend (dvd_cen_z d b0 _ _))
  obtain ⟨m1, h1⟩ := exists_of_dvd (dvd_blend (dvd_cen d b1 _))
  exact ⟨m0, m1, h0, h1⟩

/-- Every output coordinate is the input coordinate shifted by a multiple of the
determinant.  Geometrically `d • e₁ = b₁₁·b₁ - b₁₀·b₂` and `d • e₂ = -b₀₁·b₁ + b₀₀·b₂`,
so `d • ℤ² ⊆ L` and the shift stays in the lattice. -/
theorem prog_shift (b00 b01 b10 b11 : Int) : ∃ m0 m1 : Int,
    (Spec.prog b00 b01 b10 b11).1 = b00 - (b00 * b11 - b01 * b10) * m0 ∧
    (Spec.prog b00 b01 b10 b11).2 = b10 - (b00 * b11 - b01 * b10) * m1 := by
  rw [prog_eq]; exact body_shift _ _ _


/-! ## (B) Squared-norm bound -/

theorem abs_tmod_lt {b d : Int} (hd : d ≠ 0) : |Int.tmod b d| < |d| := by
  have h : (Int.tmod b d).natAbs < d.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (Int.natAbs_pos.mpr hd)
  calc |Int.tmod b d| = ((Int.tmod b d).natAbs : Int) := (Int.natCast_natAbs _).symm
    _ < (d.natAbs : Int) := by exact_mod_cast h
    _ = |d| := Int.natCast_natAbs _

/-- The two `slt` corrections really do pull `r` into `(-a/2, a/2]`. -/
theorem cen_bounds {a r : Int} (h : |r| < a) :
    -a ≤ cen a r + cen a r ∧ cen a r + cen a r ≤ a := by
  rw [abs_lt] at h
  simp only [cen, sel]
  constructor <;> split_ifs <;> omega

theorem sq_four_le {w a : Int} (h1 : -a ≤ w + w) (h2 : w + w ≤ a) : 4 * w ^ 2 ≤ a ^ 2 := by
  nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ a - (w + w))
    (by linarith : (0 : Int) ≤ a + (w + w))]

private theorem blend1 (x b : Int) : x + (b - x) * 1 = b := by ring
private theorem blend0 (x b : Int) : x + (b - x) * 0 = x := by ring

theorem body_sq_le {d b0 b1 : Int} (hb0 : |b0| ≤ 131071) (hb1 : |b1| ≤ 131071)
    (hd : d ≠ 0) (hcol : b0 ≠ 0 ∨ b1 ≠ 0) :
    (body d b0 b1).1 ^ 2 + (body d b0 b1).2 ^ 2 ≤ 131072 * |d| := by
  have ha1 : 1 ≤ |d| := Int.one_le_abs hd
  obtain ⟨c0l, c0r⟩ := cen_bounds (abs_tmod_lt (b := b0) hd)
  obtain ⟨c1l, c1r⟩ := cen_bounds (abs_tmod_lt (b := b1) hd)
  have e0 : b0 ^ 2 ≤ 131071 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb0 2
  have e1 : b1 ^ 2 ≤ 131071 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
  simp only [body]
  split_ifs with hz hc hc'
  · rw [blend1, blend1]; linarith
  · -- degenerate rescue: `w = 0` forces `d ∣ b₀` and `d ∣ b₁`, so `|d| ≤ 131071`
    rw [blend0, blend0, hz.1, hz.2]
    have hdvd0 : d ∣ b0 := by
      have h := dvd_cen d b0 (sel |d| (Int.tmod b0 d))
      rw [show Int.tmod b0 d - |d| * sel |d| (Int.tmod b0 d) = cen |d| (Int.tmod b0 d) from rfl,
        hz.1, sub_zero] at h
      exact h
    have hdvd1 : d ∣ b1 := by
      have h := dvd_cen d b1 (sel |d| (Int.tmod b1 d))
      rw [show Int.tmod b1 d - |d| * sel |d| (Int.tmod b1 d) = cen |d| (Int.tmod b1 d) from rfl,
        hz.2, sub_zero] at h
      exact h
    have hale : |d| ≤ 131071 := by
      rcases hcol with h | h
      · exact le_trans (Int.le_of_dvd (abs_pos.mpr h)
          ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr hdvd0))) hb0
      · exact le_trans (Int.le_of_dvd (abs_pos.mpr h)
          ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr hdvd1))) hb1
    have : (0 + |d| * 1) ^ 2 + (0 : Int) ^ 2 = |d| * |d| := by ring
    rw [this]
    nlinarith
  · rw [blend1, blend1]; linarith
  · rw [blend0, blend0]
    simp only [mul_zero, add_zero]
    have hale : |d| ≤ 262144 := not_lt.mp hc'
    nlinarith [sq_four_le c0l c0r, sq_four_le c1l c1r]

/-- The centred remainder has squared norm at most `131072 · |det|`, which is the
bound `γ² ≥ 131072` behind `γ = 363`. -/
theorem prog_sq_le (b00 b01 b10 b11 : Int)
    (h00 : |b00| ≤ 131071) (h10 : |b10| ≤ 131071)
    (hd : b00 * b11 - b01 * b10 ≠ 0) :
    (Spec.prog b00 b01 b10 b11).1 ^ 2 + (Spec.prog b00 b01 b10 b11).2 ^ 2
      ≤ 131072 * |b00 * b11 - b01 * b10| := by
  rw [prog_eq]
  refine body_sq_le h00 h10 hd ?_
  by_contra hcon
  push Not at hcon
  exact hd (by rw [hcon.1, hcon.2]; ring)


/-! ## (D) Nonzero output -/

theorem body_ne {d b0 b1 : Int} (hd : d ≠ 0) (hcol : b0 ≠ 0 ∨ b1 ≠ 0) :
    (body d b0 b1).1 ≠ 0 ∨ (body d b0 b1).2 ≠ 0 := by
  have ha1 : 1 ≤ |d| := Int.one_le_abs hd
  simp only [body]
  split_ifs with hz hc hc'
  · rw [blend1, blend1]; exact hcol
  · rw [blend0, blend0, hz.1, hz.2]
    exact Or.inl (by intro h; rw [zero_add, mul_one] at h; linarith)
  · rw [blend1, blend1]; exact hcol
  · rw [blend0, blend0]
    simp only [mul_zero, add_zero]
    exact (not_and_or.mp hz).imp id id

theorem prog_ne (b00 b01 b10 b11 : Int) (hd : b00 * b11 - b01 * b10 ≠ 0) :
    (Spec.prog b00 b01 b10 b11).1 ≠ 0 ∨ (Spec.prog b00 b01 b10 b11).2 ≠ 0 := by
  rw [prog_eq]
  refine body_ne hd ?_
  by_contra hcon
  push Not at hcon
  exact hd (by rw [hcon.1, hcon.2]; ring)

/-! ## (C) Endgame -/

/-- Dimension one: the single entry is the determinant itself, so `|v| = |det|^(1/1)`. -/
theorem short_one_core (basis : Basis 1) (hdet : basis.det ≠ 0) (v : Vector 1)
    (hv0 : v 0 = basis 0 0) : HermiteShortVector 363 1 basis v := by
  have hdet1 : basis.det = basis 0 0 := Matrix.det_fin_one basis
  refine ⟨?_, ⟨fun _ => 1, ?_⟩, ?_⟩
  · intro h
    exact hdet (by rw [hdet1, ← hv0]; simpa using congrFun h (0 : Fin 1))
  · rw [Fin.forall_fin_one]
    simpa using hv0
  · have hs : squaredNorm v = v 0 ^ 2 := by simp [squaredNorm]
    have hvd : v 0 = basis.det := by rw [hv0, hdet1]
    unfold HermiteLengthBound
    rw [hs, hvd]
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one, Int.cast_pow, inv_one,
      Real.rpow_one]
    rw [Real.sqrt_sq_eq_abs, ← Int.cast_abs]
    have h1 : (1 : ℝ) ≤ ((|basis.det| : Int) : ℝ) := by
      have : (1 : Int) ≤ |basis.det| := Int.one_le_abs hdet
      exact_mod_cast this
    nlinarith

/-- Dimension two: the centred remainder has squared norm at most `131072 ≤ 363²`
times `|det|`, so its length is at most `363 · |det|^(1/2)`. -/
theorem short_two_core (basis : Basis 2) (hdet : basis.det ≠ 0)
    (hfit : ∀ i j : Fin 2, |basis i j| ≤ 131071) (v : Vector 2)
    (hv0 : v 0 = (Spec.prog (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 1)).1)
    (hv1 : v 1 = (Spec.prog (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 1)).2) :
    HermiteShortVector 363 1 basis v := by
  have hdet2 : basis.det = basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 :=
    Matrix.det_fin_two basis
  have hd : basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 ≠ 0 := by rw [← hdet2]; exact hdet
  obtain ⟨m0, m1, hm0, hm1⟩ := prog_shift (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 1)
  have hsq := prog_sq_le (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 1)
    (hfit 0 0) (hfit 1 0) hd
  refine ⟨?_, ⟨![1 - m0 * basis 1 1 + m1 * basis 0 1, m0 * basis 1 0 - m1 * basis 0 0], ?_⟩, ?_⟩
  · intro h
    rcases prog_ne (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 1) hd with hne | hne
    · exact hne (by rw [← hv0]; simpa using congrFun h (0 : Fin 2))
    · exact hne (by rw [← hv1]; simpa using congrFun h (1 : Fin 2))
  · rw [Fin.forall_fin_two]
    constructor
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hv0, hm0]; ring
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hv1, hm1]; ring
  · have hs : squaredNorm v = v 0 ^ 2 + v 1 ^ 2 := by simp [squaredNorm, Fin.sum_univ_two]
    have hnorm : squaredNorm v ≤ 363 ^ 2 * |basis.det| := by
      rw [hs, hv0, hv1, hdet2]
      have hpos := abs_nonneg (basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0)
      nlinarith
    have hdn : (0 : ℝ) ≤ ((|basis.det| : Int) : ℝ) := by
      have : (0 : Int) ≤ |basis.det| := abs_nonneg _
      exact_mod_cast this
    have hcast : ((squaredNorm v : Int) : ℝ) ≤ (363 : ℝ) ^ 2 * ((|basis.det| : Int) : ℝ) := by
      exact_mod_cast hnorm
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one]
    rw [← Int.cast_abs, ← Real.sqrt_eq_rpow]
    calc Real.sqrt ((squaredNorm v : Int) : ℝ)
        ≤ Real.sqrt ((363 : ℝ) ^ 2 * ((|basis.det| : Int) : ℝ)) := Real.sqrt_le_sqrt hcast
      _ = 363 * Real.sqrt ((|basis.det| : Int) : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 363)]


/-! ## Packaged statements -/

/-- At cutoff two every admitted precision has `b(p) = 17`, so each entry has
magnitude at most `2^17 - 1 = 131071`. -/
theorem entries_le {p n : Nat} (hpn : n ≤ p) (hp : p ≤ 2) (basis : Basis n)
    (input : RiscvDimensionInput p basis) (hn : 0 < n) : ∀ i j : Fin n, |basis i j| ≤ 131071 := by
  obtain ⟨_, entries⟩ := input
  have width : riscvDimensionEntryBits p = 17 := by
    have : 0 < p := by omega
    interval_cases p <;> rfl
  rw [width] at entries
  intro i j
  have h := entries i j
  change (basis i j).natAbs < 131072 at h
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.lt_succ_iff.mp h

set_option linter.unusedVariables false in
theorem prog_short_one {p : Nat} (hpn : 1 ≤ p) (hp : p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) (v : Vector 1)
    (hv : ∀ i : Fin 1, v i = basis i ⟨0, Nat.one_pos⟩) :
    HermiteShortVector 363 1 basis v :=
  short_one_core basis input.1 v (by simpa using hv 0)

theorem prog_short_two {p : Nat} (hpn : 2 ≤ p) (hp : p ≤ 2) (basis : Basis 2)
    (input : RiscvDimensionInput p basis) (v : Vector 2)
    (hv : ∀ i : Fin 2, v i =
      if i.val = 0 then (Spec.prog (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 1)).1
      else (Spec.prog (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 1)).2) :
    HermiteShortVector 363 1 basis v :=
  short_two_core basis input.1 (entries_le hpn hp basis input (by norm_num)) v
    (by simpa using hv 0) (by simpa using hv 1)

/-- The statement the machine proof consumes: at cutoff two the centred-mod image
returns a nonzero lattice vector of length at most `363 · |det B|^(1/k)`. -/
theorem prog_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 2)
    (basis : Basis n) (input : RiscvDimensionInput p basis)
    (v : Vector n)
    (hv : ∀ i : Fin n, v i =
      if h : (1 : Nat) < n then
        (if i.val = 0 then (Spec.prog (basis ⟨0, hn⟩ ⟨0, hn⟩) (basis ⟨0, hn⟩ ⟨1, h⟩)
                                      (basis ⟨1, h⟩ ⟨0, hn⟩) (basis ⟨1, h⟩ ⟨1, h⟩)).1
         else (Spec.prog (basis ⟨0, hn⟩ ⟨0, hn⟩) (basis ⟨0, hn⟩ ⟨1, h⟩)
                         (basis ⟨1, h⟩ ⟨0, hn⟩) (basis ⟨1, h⟩ ⟨1, h⟩)).2)
      else basis i ⟨0, hn⟩) :
    HermiteShortVector 363 1 basis v := by
  have hn2 : n = 1 ∨ n = 2 := by omega
  rcases hn2 with rfl | rfl
  · refine short_one_core basis input.1 v ?_
    have h0 := hv 0
    simp only [Nat.lt_irrefl, dite_false] at h0
    simpa using h0
  · refine short_two_core basis input.1 (entries_le hpn hp basis input (by norm_num)) v ?_ ?_
    · have h0 := hv 0
      simp only [Nat.one_lt_two, dite_true] at h0
      simpa using h0
    · have h1 := hv 1
      simp only [Nat.one_lt_two, dite_true] at h1
      simpa using h1

#print axioms prog_shift
#print axioms prog_sq_le
#print axioms prog_short_one
#print axioms prog_short_two
#print axioms prog_short

end HermiteSVP.RiscvChallenge
