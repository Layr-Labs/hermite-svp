import Submission.Spec

/-!
# The determinant-relative length bound at `γ = 3548`

The image returns the first column of the identity-padded matrix `M'`, reduced
coordinatewise into the centred window modulo `d = det M'`, with the degenerate
all-zero representative rescued to `(|d|, 0, 0)`.

Two bounds on the squared norm `N` straddle every `|d| = a ≥ 1`:

* **window bound** `|2 wᵢ| ≤ a`, because `|Int.tmod cᵢ d| < a`, hence `4N ≤ k a²`;
* **entry bound** `|wᵢ| ≤ 131071`, because `Int.tmod` never grows its dividend
  and a nonzero correction forces `a < 2|rᵢ| ≤ 2·131071`, hence `N ≤ k·131071²`.

The Hermite requirement at actual dimension `k` is `N^k ≤ γ^(2k)·det²`. At
`k = 3` the window bound discharges it for `a ≤ 262228` (because
`27·262228⁴ ≤ 64·3548⁶`) and the entry bound for `a ≥ 262229` (because
`27·131071⁶ ≤ 3548⁶·262229²`). The two ranges overlap, so every `a` is covered —
and `γ = 3547` would leave a gap, so `3548` is exactly minimal for this scheme.
-/

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Spec

/-! ## `Spec.out` with the absolute value simplified -/

/-- One centred coordinate of the first column. -/
def wv (d c : Int) : Int := cen |d| (Int.tmod c d)

/-- The three stored words, with `absArith d` already rewritten to `|d|`. -/
def body (d c0 c1 c2 : Int) : Int × Int × Int :=
  let z : Int := if (wv d c0 = 0 ∧ wv d c1 = 0) ∧ wv d c2 = 0 then 1 else 0
  (wv d c0 + |d| * z, wv d c1, wv d c2)

theorem out_eq_body (d c0 c1 c2 : Int) : Spec.out d c0 c1 c2 = body d c0 c1 c2 := by
  unfold Spec.out body wv
  rw [Spec.absArith_eq]

/-! ## Elementary facts about the centring step -/

/-- `Int.tmod` never grows its dividend, uniformly in the divisor — including
`b = 0`, where `Int.tmod a 0 = a`. -/
theorem abs_tmod_le (a b : Int) : |Int.tmod a b| ≤ |a| := by
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs a, Int.natAbs_tmod]
  exact_mod_cast Nat.mod_le a.natAbs b.natAbs

/-- With a nonzero divisor the remainder is strictly smaller than it. -/
theorem abs_tmod_lt {b d : Int} (hd : d ≠ 0) : |Int.tmod b d| < |d| := by
  have h : (Int.tmod b d).natAbs < d.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (Int.natAbs_pos.mpr hd)
  calc |Int.tmod b d| = ((Int.tmod b d).natAbs : Int) := (Int.natCast_natAbs _).symm
    _ < (d.natAbs : Int) := by exact_mod_cast h
    _ = |d| := Int.natCast_natAbs _

/-- **Window bound.** The two `slt` corrections pull `r` into the centred window. -/
theorem cen_bounds {a r : Int} (h : |r| < a) :
    -a ≤ cen a r + cen a r ∧ cen a r + cen a r ≤ a := by
  rw [abs_lt] at h
  simp only [cen, sel]
  constructor <;> split_ifs <;> omega

/-- **Entry bound.** The centred value never exceeds the entry bound: when the
correction is zero it *is* the remainder, and when the correction fires the
window itself is below `2·131071`. -/
theorem cen_abs_le {a r : Int} (hr : |r| ≤ 131071) (hlt : |r| < a) :
    |cen a r| ≤ 131071 := by
  rw [abs_le] at hr ⊢
  rw [abs_lt] at hlt
  simp only [cen, sel]
  constructor <;> split_ifs <;> omega

/-- A zero coordinate stays zero: `sel a 0 = 0` whenever `a ≥ 0`. -/
theorem cen_zero {a : Int} (ha : 0 ≤ a) : cen a 0 = 0 := by
  simp only [cen, sel]
  rw [if_neg (by omega : ¬ a < (0 : Int) + 0), if_neg (by omega : ¬ (0 : Int) + 0 < 0 - a)]
  ring

/-- Squaring the window bound. -/
theorem sq_four_le {w a : Int} (h1 : -a ≤ w + w) (h2 : w + w ≤ a) : 4 * w ^ 2 ≤ a ^ 2 := by
  nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ a - (w + w))
    (by linarith : (0 : Int) ≤ a + (w + w))]

/-! ## Divisibility — what puts the answer in the lattice -/

theorem dvd_abs_self (d : Int) : d ∣ |d| := (dvd_abs d d).mpr dvd_rfl

/-- Every centred coordinate is the input coordinate shifted by a multiple of `d`. -/
theorem dvd_cen (d c s : Int) : d ∣ c - (Int.tmod c d - |d| * s) := by
  have e : c - (Int.tmod c d - |d| * s) = (c - Int.tmod c d) + |d| * s := by ring
  rw [e]
  exact dvd_add Int.dvd_self_sub_tmod ((dvd_abs_self d).mul_right _)

/-- … and so is the rescued first coordinate. -/
theorem dvd_cen_z (d c s zz : Int) : d ∣ c - (Int.tmod c d - |d| * s + |d| * zz) := by
  have e : c - (Int.tmod c d - |d| * s + |d| * zz)
      = (c - Int.tmod c d) + |d| * (s - zz) := by ring
  rw [e]
  exact dvd_add Int.dvd_self_sub_tmod ((dvd_abs_self d).mul_right _)

theorem exists_of_dvd {d b x : Int} (h : d ∣ b - x) : ∃ m : Int, x = b - d * m := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by linear_combination -hm⟩

/-- `w = 0` forces the divisor to divide the coordinate. -/
theorem dvd_of_cen_eq_zero {d c : Int} (h : cen |d| (Int.tmod c d) = 0) : d ∣ c := by
  have hh := dvd_cen d c (sel |d| (Int.tmod c d))
  rw [show Int.tmod c d - |d| * sel |d| (Int.tmod c d) = cen |d| (Int.tmod c d) from rfl,
    h, sub_zero] at hh
  exact hh

/-- Each stored word is its input coordinate shifted by a multiple of `d`. -/
theorem body_shift (d c0 c1 c2 : Int) : ∃ m0 m1 m2 : Int,
    (body d c0 c1 c2).1 = c0 - d * m0 ∧ (body d c0 c1 c2).2.1 = c1 - d * m1 ∧
      (body d c0 c1 c2).2.2 = c2 - d * m2 := by
  simp only [body, wv, cen]
  obtain ⟨m0, h0⟩ := exists_of_dvd (dvd_cen_z d c0 _ _)
  obtain ⟨m1, h1⟩ := exists_of_dvd (dvd_cen d c1 _)
  obtain ⟨m2, h2⟩ := exists_of_dvd (dvd_cen d c2 _)
  exact ⟨m0, m1, m2, h0, h1, h2⟩

/-! ## The integer Hermite inequalities

`N` is the squared norm over the first `k` coordinates, `a = |det|`. -/

/-- `k = 1`: the rescued vector has `N = a²`, and `γ ≥ 1`. -/
theorem hermite_int_one {N a : Int} (h : N ≤ a ^ 2) : N ≤ 3548 ^ 2 * a ^ 2 := by
  nlinarith [sq_nonneg a]

/-- `k = 2`: window bound below `2γ² = 25176608`, entry bound above it. -/
theorem hermite_int_two {N a : Int} (hN : 0 ≤ N) (ha : 1 ≤ a)
    (h1 : 4 * N ≤ 2 * a ^ 2) (h2 : N ≤ 2 * 131071 ^ 2) :
    N ^ 2 ≤ 3548 ^ 4 * a ^ 2 := by
  by_cases hc : a ≤ 25176608
  · -- window bound: `2N ≤ a²`, so `4N² ≤ a⁴ = a²·a² ≤ 4γ⁴·a²`
    have h2N : 2 * N ≤ a ^ 2 := by linarith
    have hsq : (2 * N) ^ 2 ≤ (a ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h2N 2
    have ha2 : a ^ 2 ≤ 4 * 3548 ^ 4 := by nlinarith
    have key : (a ^ 2) ^ 2 ≤ 4 * 3548 ^ 4 * a ^ 2 := by
      calc (a ^ 2) ^ 2 = a ^ 2 * a ^ 2 := by ring
        _ ≤ (4 * 3548 ^ 4) * a ^ 2 := mul_le_mul_of_nonneg_right ha2 (sq_nonneg a)
        _ = 4 * 3548 ^ 4 * a ^ 2 := by ring
    nlinarith
  · -- entry bound: `N ≤ 2·131071²`, and `a ≥ 25176609`
    push_neg at hc
    have hsq : N ^ 2 ≤ (2 * 131071 ^ 2) ^ 2 := pow_le_pow_left₀ hN h2 2
    have haa : (25176609 : Int) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
    calc N ^ 2 ≤ (2 * 131071 ^ 2) ^ 2 := hsq
      _ ≤ 3548 ^ 4 * 25176609 ^ 2 := by norm_num
      _ ≤ 3548 ^ 4 * a ^ 2 := by
          exact mul_le_mul_of_nonneg_left haa (by norm_num)

/-- `k = 3`: window bound for `a ≤ 262228`, entry bound for `a ≥ 262229`.
This is the binding case; `γ = 3547` would leave a gap between the two ranges. -/
theorem hermite_int_three {N a : Int} (hN : 0 ≤ N) (ha : 1 ≤ a)
    (h1 : 4 * N ≤ 3 * a ^ 2) (h2 : N ≤ 3 * 131071 ^ 2) :
    N ^ 3 ≤ 3548 ^ 6 * a ^ 2 := by
  by_cases hc : a ≤ 262228
  · -- window bound: `64N³ ≤ 27a⁶ = 27a⁴·a² ≤ 64γ⁶·a²`
    have hcube : (4 * N) ^ 3 ≤ (3 * a ^ 2) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
    have e1 : (4 * N) ^ 3 = 64 * N ^ 3 := by ring
    have e2 : (3 * a ^ 2) ^ 3 = 27 * (a ^ 2) ^ 3 := by ring
    rw [e1, e2] at hcube
    have ha4 : 27 * (a ^ 2) ^ 2 ≤ 64 * 3548 ^ 6 := by
      have h4 : (a ^ 2) ^ 2 ≤ (262228 ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg a) (pow_le_pow_left₀ (by linarith) hc 2) 2
      calc 27 * (a ^ 2) ^ 2 ≤ 27 * (262228 ^ 2) ^ 2 := by linarith
        _ ≤ 64 * 3548 ^ 6 := by norm_num
    have key : 27 * (a ^ 2) ^ 3 ≤ 64 * 3548 ^ 6 * a ^ 2 := by
      calc 27 * (a ^ 2) ^ 3 = (27 * (a ^ 2) ^ 2) * a ^ 2 := by ring
        _ ≤ (64 * 3548 ^ 6) * a ^ 2 := mul_le_mul_of_nonneg_right ha4 (sq_nonneg a)
        _ = 64 * 3548 ^ 6 * a ^ 2 := by ring
    linarith
  · -- entry bound
    push_neg at hc
    have hcube : N ^ 3 ≤ (3 * 131071 ^ 2) ^ 3 := pow_le_pow_left₀ hN h2 3
    have haa : (262229 : Int) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
    calc N ^ 3 ≤ (3 * 131071 ^ 2) ^ 3 := hcube
      _ ≤ 3548 ^ 6 * 262229 ^ 2 := by norm_num
      _ ≤ 3548 ^ 6 * a ^ 2 := mul_le_mul_of_nonneg_left haa (by norm_num)

/-! ## From the integer inequality to the real length bound -/

theorem squaredNorm_nonneg {k : Nat} (v : Vector k) : 0 ≤ squaredNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `N^k ≤ γ^(2k)·det²` is exactly `√N ≤ γ·|det|^(1/k)`. -/
theorem length_bound_of_pow {k : Nat} (hk : 0 < k) (basis : Basis k) (v : Vector k)
    (h : squaredNorm v ^ k ≤ 3548 ^ (2 * k) * basis.det ^ 2) :
    HermiteLengthBound 3548 1 basis v := by
  have hkne : ((k : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hDn : (0 : ℝ) ≤ ((|basis.det| : Int) : ℝ) := by
    exact_mod_cast abs_nonneg basis.det
  set D : ℝ := ((|basis.det| : Int) : ℝ) with hD
  -- the right-hand side and its `k`-th power
  have hy : (0 : ℝ) ≤ 3548 * D ^ ((k : ℝ)⁻¹) := by positivity
  have hsq : (3548 * D ^ ((k : ℝ)⁻¹)) ^ 2 = 3548 ^ 2 * D ^ (2 * (k : ℝ)⁻¹) := by
    rw [mul_pow, ← Real.rpow_natCast (D ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hDn]
    norm_num
    ring_nf
  -- the core inequality, obtained by raising to the `k`-th power
  have hcore : ((squaredNorm v : Int) : ℝ) ≤ 3548 ^ 2 * D ^ (2 * (k : ℝ)⁻¹) := by
    refine le_of_pow_le_pow_left₀ hk.ne' (by positivity) ?_
    have hrhs : (3548 ^ 2 * D ^ (2 * (k : ℝ)⁻¹)) ^ k = 3548 ^ (2 * k) * D ^ (2 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (D ^ (2 * (k : ℝ)⁻¹)) k, ← Real.rpow_mul hDn,
        mul_assoc, inv_mul_cancel₀ hkne, mul_one, Real.rpow_two, ← pow_mul]
    rw [hrhs, ← Int.cast_pow]
    have hcast : ((squaredNorm v ^ k : Int) : ℝ)
        ≤ ((3548 ^ (2 * k) * basis.det ^ 2 : Int) : ℝ) := Int.cast_le.mpr h
    refine hcast.trans (le_of_eq ?_)
    push_cast
    rw [hD]
    push_cast
    rw [sq_abs]
  unfold HermiteLengthBound
  rw [Nat.cast_one, div_one, Nat.cast_ofNat, ← Int.cast_abs, ← hD]
  calc Real.sqrt ((squaredNorm v : Int) : ℝ)
      ≤ Real.sqrt ((3548 * D ^ ((k : ℝ)⁻¹)) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [hsq]; exact hcore
    _ = 3548 * D ^ ((k : ℝ)⁻¹) := Real.sqrt_sq hy

/-! ## Membership in the lattice -/

/-- A vector that is the `j₀`-th basis column shifted by `det • m` lies in the
lattice, because `B · adj B = det • 1` exhibits `det • ℤᵏ ⊆ L`. -/
theorem inLattice_of_shift {k : Nat} (basis : Basis k) (v : Vector k) (j0 : Fin k)
    (m : Vector k) (hv : ∀ i, v i = basis i j0 - basis.det * m i) : InLattice basis v := by
  classical
  refine ⟨fun j => (if j = j0 then 1 else 0) - (basis.adjugate.mulVec m) j, ?_⟩
  intro i
  have hsplit : (∑ j, basis i j * ((if j = j0 then (1 : Int) else 0)
        - (basis.adjugate.mulVec m) j))
      = (∑ j, basis i j * (if j = j0 then (1 : Int) else 0))
        - ∑ j, basis i j * (basis.adjugate.mulVec m) j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hδ : (∑ j, basis i j * (if j = j0 then (1 : Int) else 0)) = basis i j0 := by
    rw [Finset.sum_eq_single j0]
    · rw [if_pos rfl, mul_one]
    · intro b _ hb; rw [if_neg hb, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ j0) hb
  have hadj : (∑ j, basis i j * (basis.adjugate.mulVec m) j) = basis.det * m i := by
    have hmm : Matrix.mulVec basis (Matrix.mulVec basis.adjugate m) i = basis.det * m i := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate]
      simp
    simpa [Matrix.mulVec, dotProduct] using hmm
  rw [hv i, hsplit, hδ, hadj]

/-! ## Per-coordinate facts about the centred first column -/

section Coord
variable {d c : Int}

/-- The centring window, in squared form. -/
theorem wv_sq (hd : d ≠ 0) : 4 * (wv d c) ^ 2 ≤ |d| ^ 2 := by
  obtain ⟨l, r⟩ := cen_bounds (abs_tmod_lt (b := c) hd)
  exact sq_four_le l r

/-- The entry bound, in squared form. -/
theorem wv_sq_entry (hd : d ≠ 0) (hc : |c| ≤ 131071) : (wv d c) ^ 2 ≤ 131071 ^ 2 := by
  have h := cen_abs_le ((abs_tmod_le c d).trans hc) (abs_tmod_lt (b := c) hd)
  calc (wv d c) ^ 2 = |wv d c| ^ 2 := (sq_abs _).symm
    _ ≤ 131071 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2

/-- A vanishing centred coordinate forces divisibility. -/
theorem wv_eq_zero_dvd (h : wv d c = 0) : d ∣ c := dvd_of_cen_eq_zero h

/-- A padded (zero) coordinate reduces to zero. -/
theorem wv_zero : wv d 0 = 0 := by
  unfold wv
  rw [Int.zero_tmod]
  exact cen_zero (abs_nonneg d)

/-- The pivot coordinate at dimension one reduces to zero. -/
theorem wv_self : wv d d = 0 := by
  unfold wv
  rw [Int.tmod_self]
  exact cen_zero (abs_nonneg d)

end Coord

/-! ## The degenerate rescue is short at every covered dimension -/

/-- When `w = 0` the divisor divides a nonzero entry, so `|d| ≤ 131071`, and the
rescued vector `(|d|, 0, 0)` meets the bound with room to spare. -/
theorem degenerate_le {a : Int} (ha : 1 ≤ a) (hle : a ≤ 131071) :
    (a ^ 2) ^ 3 ≤ 3548 ^ 6 * a ^ 2 ∧ (a ^ 2) ^ 2 ≤ 3548 ^ 4 * a ^ 2 := by
  have h4 : a ^ 4 ≤ 131071 ^ 4 := pow_le_pow_left₀ (by linarith) hle 4
  have h2 : a ^ 2 ≤ 131071 ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
  have hsq : (0 : Int) ≤ a ^ 2 := sq_nonneg a
  constructor
  · calc (a ^ 2) ^ 3 = a ^ 4 * a ^ 2 := by ring
      _ ≤ 131071 ^ 4 * a ^ 2 := mul_le_mul_of_nonneg_right h4 hsq
      _ ≤ 3548 ^ 6 * a ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) hsq
  · calc (a ^ 2) ^ 2 = a ^ 2 * a ^ 2 := by ring
      _ ≤ 131071 ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right h2 hsq
      _ ≤ 3548 ^ 4 * a ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) hsq

/-- `|d|` is bounded by any nonzero entry it divides. -/
theorem abs_le_of_dvd {d c : Int} (hdvd : d ∣ c) (hc : c ≠ 0) (hb : |c| ≤ 131071) :
    |d| ≤ 131071 :=
  le_trans (Int.le_of_dvd (abs_pos.mpr hc) ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr hdvd))) hb

/-! ## Reading off the three stored words -/

/-- When the centred column vanishes the rescue fires and the first word is `|d|`. -/
theorem body_fst_degenerate {d c0 c1 c2 : Int}
    (h : (wv d c0 = 0 ∧ wv d c1 = 0) ∧ wv d c2 = 0) :
    (body d c0 c1 c2).1 = |d| := by
  show wv d c0 + |d| * (if (wv d c0 = 0 ∧ wv d c1 = 0) ∧ wv d c2 = 0 then 1 else 0) = |d|
  rw [if_pos h, h.1.1]; ring

/-- Otherwise the first word is the centred coordinate itself. -/
theorem body_fst_plain {d c0 c1 c2 : Int}
    (h : ¬((wv d c0 = 0 ∧ wv d c1 = 0) ∧ wv d c2 = 0)) :
    (body d c0 c1 c2).1 = wv d c0 := by
  show wv d c0 + |d| * (if (wv d c0 = 0 ∧ wv d c1 = 0) ∧ wv d c2 = 0 then 1 else 0) = wv d c0
  rw [if_neg h]; ring

theorem body_snd (d c0 c1 c2 : Int) : (body d c0 c1 c2).2.1 = wv d c1 := rfl
theorem body_thd (d c0 c1 c2 : Int) : (body d c0 c1 c2).2.2 = wv d c2 := rfl

/-! ## Determinant bridges -/

theorem det1_eq (basis : Basis 1) : basis 0 0 = basis.det := (Matrix.det_fin_one basis).symm

theorem det2_eq (basis : Basis 2) :
    basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 = basis.det :=
  (Matrix.det_fin_two basis).symm

theorem det3_eq (basis : Basis 3) :
    Spec.det3 (basis 0 0) (basis 0 1) (basis 0 2) (basis 1 0) (basis 1 1) (basis 1 2)
      (basis 2 0) (basis 2 1) (basis 2 2) = basis.det := by
  rw [Matrix.det_fin_three]; unfold Spec.det3; ring

/-! ## The three dimension cores -/

/-- **Dimension one.** The pivot reduces to zero and both padded coordinates are
zero, so the rescue fires and the stored word is `|B₀₀| = |det B|`. -/
theorem short_one_core (basis : Basis 1) (hdet : basis.det ≠ 0) (v : Vector 1)
    (hv0 : v 0 = (body (basis 0 0) (basis 0 0) 0 0).1) :
    HermiteShortVector 3548 1 basis v := by
  have hd1 : basis 0 0 = basis.det := det1_eq basis
  have hb : basis 0 0 ≠ 0 := by rw [hd1]; exact hdet
  have ha1 : 1 ≤ |basis 0 0| := Int.one_le_abs hb
  have hz : (wv (basis 0 0) (basis 0 0) = 0 ∧ wv (basis 0 0) 0 = 0)
      ∧ wv (basis 0 0) 0 = 0 := ⟨⟨wv_self, wv_zero⟩, wv_zero⟩
  have hval : v 0 = |basis 0 0| := by rw [hv0, body_fst_degenerate hz]
  refine ⟨?_, ?_, ?_⟩
  · intro hvz
    have := congrFun hvz 0
    rw [hval] at this
    simp only [Pi.zero_apply] at this
    omega
  · obtain ⟨m0, _, _, e0, _, _⟩ := body_shift (basis 0 0) (basis 0 0) 0 0
    refine inLattice_of_shift basis v 0 ![m0] ?_
    intro i
    fin_cases i
    -- `hd1` must not be handed to `simp`: rewriting `basis 0 0 → basis.det` loops
    -- against `Matrix.det_fin_one`. Orient it by hand on the goal instead.
    rw [← hd1]
    simpa using hv0.trans e0
  · refine length_bound_of_pow Nat.one_pos basis v ?_
    have hsn : squaredNorm v = v 0 ^ 2 := by simp [squaredNorm]
    rw [pow_one, hsn, hval, sq_abs, hd1, show 2 * 1 = 2 from rfl]
    calc basis.det ^ 2 = 1 * basis.det ^ 2 := (one_mul _).symm
      _ ≤ 3548 ^ 2 * basis.det ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- **Dimension two.** The third coordinate is padded with zero, so the rescue
condition is the dim-2 one; the window bound covers `|det| ≤ 25176608` and the
entry bound covers everything above it. -/
theorem short_two_core (basis : Basis 2) (hdet : basis.det ≠ 0)
    (hfit : ∀ i j : Fin 2, |basis i j| ≤ 131071) (v : Vector 2)
    (hv0 : v 0 = (body basis.det (basis 0 0) (basis 1 0) 0).1)
    (hv1 : v 1 = (body basis.det (basis 0 0) (basis 1 0) 0).2.1) :
    HermiteShortVector 3548 1 basis v := by
  have ha1 : 1 ≤ |basis.det| := Int.one_le_abs hdet
  have hcolne : ¬ (basis 0 0 = 0 ∧ basis 1 0 = 0) := by
    rintro ⟨h0, h1⟩
    refine hdet (Matrix.det_eq_zero_of_column_eq_zero 0 ?_)
    intro i; fin_cases i <;> assumption
  have hsn : squaredNorm v = v 0 ^ 2 + v 1 ^ 2 := by simp [squaredNorm, Fin.sum_univ_two]
  have hlat : InLattice basis v := by
    obtain ⟨m0, m1, _, e0, e1, _⟩ := body_shift basis.det (basis 0 0) (basis 1 0) 0
    refine inLattice_of_shift basis v 0 ![m0, m1] ?_
    intro i
    fin_cases i
    · simpa using hv0.trans e0
    · simpa using hv1.trans e1
  by_cases hz : (wv basis.det (basis 0 0) = 0 ∧ wv basis.det (basis 1 0) = 0)
      ∧ wv basis.det 0 = 0
  · -- degenerate rescue
    have e0 : v 0 = |basis.det| := by rw [hv0, body_fst_degenerate hz]
    have e1 : v 1 = 0 := by rw [hv1, body_snd]; exact hz.1.2
    have hdle : |basis.det| ≤ 131071 := by
      by_cases q0 : basis 0 0 = 0
      · have q1 : basis 1 0 ≠ 0 := fun h => hcolne ⟨q0, h⟩
        exact abs_le_of_dvd (wv_eq_zero_dvd hz.1.2) q1 (hfit 1 0)
      · exact abs_le_of_dvd (wv_eq_zero_dvd hz.1.1) q0 (hfit 0 0)
    refine ⟨?_, hlat, ?_⟩
    · intro hvz
      have := congrFun hvz 0
      rw [e0] at this; simp only [Pi.zero_apply] at this; omega
    · refine length_bound_of_pow (by norm_num) basis v ?_
      rw [show 2 * 2 = 4 from rfl, hsn, e0, e1, ← sq_abs basis.det]
      have := (degenerate_le ha1 hdle).2
      calc (|basis.det| ^ 2 + (0 : Int) ^ 2) ^ 2 = (|basis.det| ^ 2) ^ 2 := by ring
        _ ≤ 3548 ^ 4 * |basis.det| ^ 2 := this
  · -- the genuine centred reduction
    have e0 : v 0 = wv basis.det (basis 0 0) := by rw [hv0, body_fst_plain hz]
    have e1 : v 1 = wv basis.det (basis 1 0) := by rw [hv1, body_snd]
    have hw2 : wv basis.det 0 = 0 := wv_zero
    refine ⟨?_, hlat, ?_⟩
    · intro hvz
      rcases not_and_or.mp hz with hq | hq
      · rcases not_and_or.mp hq with hq' | hq'
        · exact hq' (by rw [← e0]; simpa using congrFun hvz 0)
        · exact hq' (by rw [← e1]; simpa using congrFun hvz 1)
      · exact hq hw2
    · refine length_bound_of_pow (by norm_num) basis v ?_
      rw [show 2 * 2 = 4 from rfl, hsn, e0, e1, ← sq_abs basis.det]
      refine hermite_int_two (by positivity) ha1 ?_ ?_
      · have s0 := wv_sq (c := basis 0 0) hdet
        have s1 := wv_sq (c := basis 1 0) hdet
        linarith
      · have s0 := wv_sq_entry (c := basis 0 0) hdet (hfit 0 0)
        have s1 := wv_sq_entry (c := basis 1 0) hdet (hfit 1 0)
        linarith

/-- **Dimension three.** The binding case: the window bound covers
`|det| ≤ 262228` and the entry bound covers `|det| ≥ 262229`. -/
theorem short_three_core (basis : Basis 3) (hdet : basis.det ≠ 0)
    (hfit : ∀ i j : Fin 3, |basis i j| ≤ 131071) (v : Vector 3)
    (hv0 : v 0 = (body basis.det (basis 0 0) (basis 1 0) (basis 2 0)).1)
    (hv1 : v 1 = (body basis.det (basis 0 0) (basis 1 0) (basis 2 0)).2.1)
    (hv2 : v 2 = (body basis.det (basis 0 0) (basis 1 0) (basis 2 0)).2.2) :
    HermiteShortVector 3548 1 basis v := by
  have ha1 : 1 ≤ |basis.det| := Int.one_le_abs hdet
  have hcolne : ¬ (basis 0 0 = 0 ∧ basis 1 0 = 0 ∧ basis 2 0 = 0) := by
    rintro ⟨h0, h1, h2⟩
    refine hdet (Matrix.det_eq_zero_of_column_eq_zero 0 ?_)
    intro i; fin_cases i <;> assumption
  have hsn : squaredNorm v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [squaredNorm, Fin.sum_univ_three]
  have hlat : InLattice basis v := by
    obtain ⟨m0, m1, m2, e0, e1, e2⟩ :=
      body_shift basis.det (basis 0 0) (basis 1 0) (basis 2 0)
    refine inLattice_of_shift basis v 0 ![m0, m1, m2] ?_
    intro i
    fin_cases i
    · simpa using hv0.trans e0
    · simpa using hv1.trans e1
    · simpa using hv2.trans e2
  by_cases hz : (wv basis.det (basis 0 0) = 0 ∧ wv basis.det (basis 1 0) = 0)
      ∧ wv basis.det (basis 2 0) = 0
  · -- degenerate rescue
    have e0 : v 0 = |basis.det| := by rw [hv0, body_fst_degenerate hz]
    have e1 : v 1 = 0 := by rw [hv1, body_snd]; exact hz.1.2
    have e2 : v 2 = 0 := by rw [hv2, body_thd]; exact hz.2
    have hdle : |basis.det| ≤ 131071 := by
      by_cases q0 : basis 0 0 = 0
      · by_cases q1 : basis 1 0 = 0
        · have q2 : basis 2 0 ≠ 0 := fun h => hcolne ⟨q0, q1, h⟩
          exact abs_le_of_dvd (wv_eq_zero_dvd hz.2) q2 (hfit 2 0)
        · exact abs_le_of_dvd (wv_eq_zero_dvd hz.1.2) q1 (hfit 1 0)
      · exact abs_le_of_dvd (wv_eq_zero_dvd hz.1.1) q0 (hfit 0 0)
    refine ⟨?_, hlat, ?_⟩
    · intro hvz
      have := congrFun hvz 0
      rw [e0] at this; simp only [Pi.zero_apply] at this; omega
    · refine length_bound_of_pow (by norm_num) basis v ?_
      rw [show 2 * 3 = 6 from rfl, hsn, e0, e1, e2, ← sq_abs basis.det]
      have := (degenerate_le ha1 hdle).1
      calc (|basis.det| ^ 2 + (0 : Int) ^ 2 + (0 : Int) ^ 2) ^ 3
          = (|basis.det| ^ 2) ^ 3 := by ring
        _ ≤ 3548 ^ 6 * |basis.det| ^ 2 := this
  · -- the genuine centred reduction
    have e0 : v 0 = wv basis.det (basis 0 0) := by rw [hv0, body_fst_plain hz]
    have e1 : v 1 = wv basis.det (basis 1 0) := by rw [hv1, body_snd]
    have e2 : v 2 = wv basis.det (basis 2 0) := by rw [hv2, body_thd]
    refine ⟨?_, hlat, ?_⟩
    · intro hvz
      rcases not_and_or.mp hz with hq | hq
      · rcases not_and_or.mp hq with hq' | hq'
        · exact hq' (by rw [← e0]; simpa using congrFun hvz 0)
        · exact hq' (by rw [← e1]; simpa using congrFun hvz 1)
      · exact hq (by rw [← e2]; simpa using congrFun hvz 2)
    · refine length_bound_of_pow (by norm_num) basis v ?_
      rw [show 2 * 3 = 6 from rfl, hsn, e0, e1, e2, ← sq_abs basis.det]
      refine hermite_int_three (by positivity) ha1 ?_ ?_
      · have s0 := wv_sq (c := basis 0 0) hdet
        have s1 := wv_sq (c := basis 1 0) hdet
        have s2 := wv_sq (c := basis 2 0) hdet
        linarith
      · have s0 := wv_sq_entry (c := basis 0 0) hdet (hfit 0 0)
        have s1 := wv_sq_entry (c := basis 1 0) hdet (hfit 1 0)
        have s2 := wv_sq_entry (c := basis 2 0) hdet (hfit 2 0)
        linarith

/-! ## Packaged statements -/

/-- At cutoff three every admitted precision has `b(p) = 17`, so each entry has
magnitude at most `2^17 - 1 = 131071`. -/
theorem entries_le {p n : Nat} (hpn : n ≤ p) (hp : p ≤ 3) (basis : Basis n)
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

/-! ## The image-level shortness wrappers

`Solve.lean` reads the three committed words back as `Spec.prog`'s coordinates,
so each dimension core is wrapped in the `Spec.prog` form once, here, instead of
re-deriving `prog_one` / `prog_two` / `prog_three` at each of the six admitted
layouts. -/

theorem prog_short_one (basis : Basis 1) (hdet : basis.det ≠ 0) (v : Vector 1)
    (hv0 : v 0 = (Spec.prog 1 (basis 0 0) 0 0 0 0 0 0 0 0).1) :
    HermiteShortVector 3548 1 basis v :=
  short_one_core basis hdet v (by rw [hv0, Spec.prog_one, out_eq_body])

theorem prog_short_two (basis : Basis 2) (hdet : basis.det ≠ 0)
    (hentries : ∀ i j : Fin 2, |basis i j| ≤ 131071) (v : Vector 2)
    (hv0 : v 0 = (Spec.prog 2 (basis 0 0) (basis 0 1) (basis 1 0)
      (basis 1 0) (basis 1 1) 0 0 0 0).1)
    (hv1 : v 1 = (Spec.prog 2 (basis 0 0) (basis 0 1) (basis 1 0)
      (basis 1 0) (basis 1 1) 0 0 0 0).2.1) :
    HermiteShortVector 3548 1 basis v :=
  short_two_core basis hdet hentries v
    (by rw [hv0, Spec.prog_two, out_eq_body, det2_eq])
    (by rw [hv1, Spec.prog_two, out_eq_body, det2_eq])

theorem prog_short_three (basis : Basis 3) (hdet : basis.det ≠ 0)
    (hentries : ∀ i j : Fin 3, |basis i j| ≤ 131071) (v : Vector 3)
    (hv0 : v 0 = (Spec.prog 3 (basis 0 0) (basis 0 1) (basis 0 2) (basis 1 0) (basis 1 1)
      (basis 1 2) (basis 2 0) (basis 2 1) (basis 2 2)).1)
    (hv1 : v 1 = (Spec.prog 3 (basis 0 0) (basis 0 1) (basis 0 2) (basis 1 0) (basis 1 1)
      (basis 1 2) (basis 2 0) (basis 2 1) (basis 2 2)).2.1)
    (hv2 : v 2 = (Spec.prog 3 (basis 0 0) (basis 0 1) (basis 0 2) (basis 1 0) (basis 1 1)
      (basis 1 2) (basis 2 0) (basis 2 1) (basis 2 2)).2.2) :
    HermiteShortVector 3548 1 basis v :=
  short_three_core basis hdet hentries v
    (by rw [hv0, Spec.prog_three, out_eq_body, det3_eq])
    (by rw [hv1, Spec.prog_three, out_eq_body, det3_eq])
    (by rw [hv2, Spec.prog_three, out_eq_body, det3_eq])

end HermiteSVP.RiscvChallenge
