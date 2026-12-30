import Mathlib.Tactic
import Submission.GammaPell

/-!
# `ModDetMath` — Mathematical core for `mod |det| → HNF → Gauss` in dimension 2

Combines:
1. Gauss–Lagrange reduction and `pnguyen2026`'s `29/5`-contracting potential
   `6·‖v‖² + ‖u‖² + 5·|u·v|`, generalized with the determinant-scaled lower bound
   `53·|det(u, v)| ≤ 2·potential(u, v)` (`D > 287 ⇒ ≤ 10` known-loop steps).
2. Centered-Euclidean 1D HNF reduction after `B mod |det|` (`D ≤ 287`):
   Pell lower bound proving `s1 + s2 ≤ 7` combined steps, exact lattice/unimodularity
   preservation, and `≤ 2` known-loop Gauss steps on HNF.
3. Exact `GammaPell` bridge (`γ = 151232273264067 / 140737488355328`).
-/

namespace HermiteSVP.ModDet2
set_option autoImplicit false
set_option linter.unusedSimpArgs false

abbrev V := Int × Int
def norm (u : V) : Int := u.1 ^ 2 + u.2 ^ 2
def dot (u v : V) : Int := u.1 * v.1 + u.2 * v.2
def det (u v : V) : Int := u.1 * v.2 - u.2 * v.1
def neg (u : V) : V := (-u.1, -u.2)
def red (u v : V) (q : Int) : V := (v.1 - q * u.1, v.2 - q * u.2)
def oriented (u v : V) : V := if dot u v < 0 then neg v else v
def quotient (u v : V) : Int := (2 * dot u v + norm u) / (2 * norm u)
def reduced (u v : V) : V := red u (oriented u v) (quotient u (oriented u v))

theorem norm_nonneg (u : V) : 0 ≤ norm u := by unfold norm; positivity

theorem norm_pos {u v : V} (h : det u v ≠ 0) : 0 < norm u := by
  by_contra hn
  have hx : u.1 = 0 := by unfold norm at hn; nlinarith
  have hy : u.2 = 0 := by unfold norm at hn; nlinarith
  exact h (by simp [det, hx, hy])

theorem swap_det (u v : V) : det v u = -det u v := by unfold det; ring
theorem swap_dot (u v : V) : dot v u = dot u v := by unfold dot; ring

theorem orient_norm (u v : V) : norm (oriented u v) = norm v := by
  unfold oriented; split <;> simp [norm, neg]

theorem orient_dot (u v : V) : dot u (oriented u v) = |dot u v| := by
  unfold oriented; split
  · rw [abs_of_neg (by assumption)]; unfold dot neg; dsimp; ring
  · rw [abs_of_nonneg (by omega)]

theorem orient_det (u v : V) : |det u (oriented u v)| = |det u v| := by
  unfold oriented; split
  · have h : det u (neg v) = -det u v := by unfold det neg; dsimp; ring
    rw [h, abs_neg]
  · rfl

theorem red_det (u v : V) (q : Int) : det u (red u v q) = det u v := by
  unfold det red; dsimp; ring

theorem red_dot (u v : V) (q : Int) : dot u (red u v q) = dot u v - q * norm u := by
  unfold dot red norm; dsimp; ring

theorem red_norm (u v : V) (q : Int) :
    norm (red u v q) = norm v + q * (q * norm u - 2 * dot u v) := by
  unfold norm red dot; dsimp; ring

theorem quotient_spec {u v : V} (hn : 0 < norm u) (hd : 0 ≤ dot u v) :
    0 ≤ quotient u v ∧
    2 * quotient u v * norm u ≤ 2 * dot u v + norm u ∧
    2 * dot u v + norm u < 2 * (quotient u v + 1) * norm u := by
  let m := 2 * dot u v + norm u
  let d := 2 * norm u
  have hd' : 0 < d := by dsimp [d]; omega
  have hm : 0 ≤ m := by dsimp [m]; omega
  have he := Int.emod_add_mul_ediv m d
  have h0 := Int.emod_nonneg m (by omega : d ≠ 0)
  have h1 := Int.emod_lt_of_pos m hd'
  have hq : 0 ≤ m / d := Int.ediv_nonneg hm hd'.le
  change 0 ≤ m / d ∧ 2 * (m / d) * norm u ≤ m ∧ m < 2 * (m / d + 1) * norm u
  have e : d * (m / d) = 2 * (m / d) * norm u := by dsimp [d]; ring
  rw [e] at he
  dsimp [d] at h1
  exact ⟨hq, by omega, by nlinarith only [he, h1]⟩

theorem reduced_dot {u v : V} (hn : 0 < norm u) :
    2 * |dot u (reduced u v)| ≤ norm u := by
  obtain ⟨_, h1, h2⟩ := quotient_spec (u := u) (v := oriented u v) hn (by rw [orient_dot]; positivity)
  unfold reduced
  rw [red_dot]
  rcases le_or_gt 0 (dot u (oriented u v) - quotient u (oriented u v) * norm u) with hs | hs
  · rw [abs_of_nonneg hs]; nlinarith only [h1, h2]
  · rw [abs_of_neg hs]; nlinarith only [h1, h2]

theorem reduced_norm {u v : V} (hn : 0 < norm u) : norm (reduced u v) ≤ norm v := by
  let o := oriented u v
  let q := quotient u o
  have hd : 0 ≤ dot u o := by dsimp [o]; rw [orient_dot]; positivity
  obtain ⟨hq, h1, _⟩ := quotient_spec hn hd
  change 0 ≤ q at hq
  change 2 * q * norm u ≤ 2 * dot u o + norm u at h1
  have h : q * (q * norm u - 2 * dot u o) ≤ 0 := by
    by_cases hz : q = 0
    · simp [hz]
    · have hq1 : 0 ≤ q - 1 := by omega
      have hh := mul_nonneg hq1 hn.le
      apply mul_nonpos_of_nonneg_of_nonpos hq
      nlinarith only [h1, hh]
  change norm (red u o q) ≤ norm v
  rw [red_norm, show norm o = norm v from orient_norm u v]
  omega

theorem reduced_det (u v : V) : |det u (reduced u v)| = |det u v| := by
  unfold reduced; rw [red_det, orient_det]

theorem dot_bound (u v : V) : 2 * |dot u v| ≤ norm u + norm v := by
  unfold norm dot
  rcases le_or_gt 0 (u.1 * v.1 + u.2 * v.2) with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (u.1 + v.1), sq_nonneg (u.2 + v.2)]

theorem next_shrink {u v : V} (hn : 0 < norm u)
    (order : norm u ≤ norm v) (prev : 2 * |dot u v| ≤ norm v) (hshort : norm (reduced u v) < norm u) :
    3 * norm u ≤ norm v := by
  let o := oriented u v
  let q := quotient u o
  have hd : 0 ≤ dot u o := by dsimp [o]; rw [orient_dot]; positivity
  obtain ⟨hq, h1, _⟩ := quotient_spec hn hd
  have hn' : norm o = norm v := orient_norm u v
  have hd' : dot u o = |dot u v| := orient_dot u v
  change norm (red u o q) < norm u at hshort
  change 0 ≤ q at hq
  change 2 * q * norm u ≤ 2 * dot u o + norm u at h1
  rw [red_norm, hn'] at hshort
  have hq2 : 2 ≤ q := by
    by_contra h
    have hcases : q = 0 ∨ q = 1 := by omega
    rcases hcases with hzero | hone
    · simp [hzero] at hshort; omega
    · rw [hone] at hshort; nlinarith only [hshort, prev, hd']
  have hh := mul_nonneg (show 0 ≤ q - 2 by omega) hn.le
  nlinarith only [h1, prev, hd', hh]

theorem quotient_at_least_two {u v : V} (hn : 0 < norm u)
    (order : norm u ≤ norm v) (prev : 2 * |dot u v| ≤ norm v)
    (hshort : norm (reduced u v) < norm u) :
    2 ≤ quotient u (oriented u v) := by
  let o := oriented u v
  let q := quotient u o
  have hd : 0 ≤ dot u o := by dsimp [o]; rw [orient_dot]; positivity
  obtain ⟨hq, _, _⟩ := quotient_spec hn hd
  have hn' : norm o = norm v := orient_norm u v
  have hd' : dot u o = |dot u v| := orient_dot u v
  change norm (red u o q) < norm u at hshort
  change 0 ≤ q at hq
  rw [red_norm, hn'] at hshort
  change 2 ≤ q
  by_contra h
  have hcases : q = 0 ∨ q = 1 := by omega
  rcases hcases with hzero | hone
  · simp [hzero] at hshort; omega
  · rw [hone] at hshort; nlinarith only [hshort, prev, hd']

def potential (u v : V) : Int := 6 * norm v + norm u + 5 * |dot u v|

/-- Determinant-scaled lower bound on the `6·N(v) + N(u) + 5·|u·v|` potential:
any continuing Gauss pass has `|det(u, v)| < N(u)` and `53·|det(u, v)| ≤ 2·potential(u, v)`. -/
theorem potential_min_det {u v : V} (hn : 0 < norm u)
    (order : norm u ≤ norm v) (prev : 2 * |dot u v| ≤ norm v)
    (hshort : norm (reduced u v) < norm u) :
    53 * |det u v| ≤ 2 * potential u v := by
  have shr := next_shrink hn order prev hshort
  have hq := quotient_at_least_two hn order prev hshort
  obtain ⟨_, h1, _⟩ := quotient_spec hn (show 0 ≤ dot u (oriented u v) by rw [orient_dot]; positivity)
  rw [orient_dot] at h1
  have hmul := mul_nonneg (show 0 ≤ quotient u (oriented u v) - 2 by omega) hn.le
  have hdot : 3 * norm u ≤ 2 * |dot u v| := by nlinarith only [h1, hmul]
  -- `det(u, w)^2 = norm u * norm w - dot(u, w)^2 < norm u ^ 2`, so `|det u v| ≤ norm u`.
  have hdet_eq : det u (reduced u v) ^ 2 = norm u * norm (reduced u v) - dot u (reduced u v) ^ 2 := by
    unfold det norm dot; ring
  have hdet_abs : |det u (reduced u v)| = |det u v| := reduced_det u v
  have hdet_sq : |det u v| ^ 2 = det u (reduced u v) ^ 2 := by rw [← hdet_abs, sq_abs]
  have hdet_le : |det u v| ≤ norm u := by
    by_contra hc
    have hgt : norm u < |det u v| := by omega
    have hsq : norm u ^ 2 < |det u v| ^ 2 := by nlinarith only [hgt, hn]
    have hnw : norm u * norm (reduced u v) < norm u ^ 2 := by nlinarith only [hshort, hn]
    nlinarith only [hdet_eq, hdet_sq, hsq, hnw, sq_nonneg (dot u (reduced u v))]
  unfold potential
  nlinarith only [shr, hdot, hdet_le]

theorem potential_shrink {u v : V} (hn : 0 < norm u)
    (order : norm u ≤ norm v) (prev : 2 * |dot u v| ≤ norm v)
    (hshort : norm (reduced u v) < norm u)
    (hw : 0 < norm (reduced u v))
    (hnext : norm (reduced (reduced u v) u) < norm (reduced u v)) :
    29 * potential (reduced u v) u ≤ 5 * potential u v := by
  let w := reduced u v
  let o := oriented u v
  let q := quotient u o
  have hq : 2 ≤ q := quotient_at_least_two hn order prev hshort
  have hq' := quotient_at_least_two hw hshort.le
    (by rw [swap_dot]; exact reduced_dot hn) hnext
  change 2 ≤ quotient w (oriented w u) at hq'
  change 0 < norm w at hw
  obtain ⟨_, hb, _⟩ := quotient_spec hw (show 0 ≤ dot w (oriented w u) by rw [orient_dot]; positivity)
  change 2 * quotient w (oriented w u) * norm w ≤ 2 * dot w (oriented w u) + norm w at hb
  rw [orient_dot, swap_dot] at hb
  have hmul := mul_nonneg (show 0 ≤ quotient w (oriented w u) - 2 by omega) hw.le
  have hr : 3 * norm w ≤ 2 * |dot u w| := by nlinarith only [hb, hmul]
  have dp : dot u o = |dot u v| := orient_dot u v
  have nv : norm o = norm v := orient_norm u v
  have nw : norm w = norm v + q * (q * norm u - 2 * dot u o) := by
    change norm (red u o q) = _
    rw [red_norm, nv]
  have dw : dot u w = dot u o - q * norm u := by
    change dot u (red u o q) = _
    rw [red_dot]
  have ev : norm v = norm w + q * q * norm u + 2 * q * dot u w := by rw [dw, nw]; ring
  have ep : |dot u v| = q * norm u + dot u w := by rw [dw, ← dp]; ring
  change 29 * potential w u ≤ 5 * potential u v
  unfold potential
  rw [swap_dot u w, ev, ep]
  by_cases ds : 0 ≤ dot u w
  · rw [abs_of_nonneg ds]
    have ha := mul_nonneg (mul_nonneg (show 0 ≤ q - 2 by omega)
      (show 0 ≤ 30 * q + 85 by omega)) hn.le
    have hc := mul_nonneg (show 0 ≤ 60 * (q - 2) by omega) ds
    nlinarith only [ha, hc, hn, hw]
  · have dn : dot u w < 0 := by omega
    rw [abs_of_neg dn] at hr ⊢
    have q3 : 3 ≤ q := by
      by_contra h
      have q2 : q = 2 := by omega
      rw [q2] at nw dw
      nlinarith only [nw, dw, prev, dp, hr, hw]
    have hd := reduced_dot (v := v) hn
    change 2 * |dot u w| ≤ norm u at hd
    rw [abs_of_neg dn] at hd
    have ha := mul_nonneg (mul_nonneg (show 0 ≤ q - 3 by omega)
      (show 0 ≤ 30 * q + 85 by omega)) hn.le
    have hc := mul_nonneg (show 0 ≤ 30 * q + 85 by omega)
      (show 0 ≤ norm u + 2 * dot u w by omega)
    nlinarith only [ha, hc, hn, hw]

/-! ## Branch 1 (`D ≥ 288`) and Branch 2 HNF (`D ≤ 287`) potential cutoffs -/

theorem branch1_exp {u w : V} {D : Int} (hD : 288 ≤ D)
    (hu : norm u < 34359738368) (hw : norm w < norm u) (hd : 2 * |dot w u| ≤ norm u) :
    (5 : Int) ^ 10 * (2 * potential w u) < 53 * D * (29 : Int) ^ 10 := by
  unfold potential
  nlinarith only [hD, hu, hw, hd]

theorem hnf_min_norm {D g r : Int} (hD : 1 ≤ D) (hg : 1 ≤ g) (hgd : g ∣ D)
    (hr : 2 * |r| ≤ D / g) :
    4 * min (norm (r, g)) (norm (D / g, 0)) ≤ D ^ 2 + 4 := by
  obtain ⟨q, hq⟩ := hgd
  have hqg : D / g = q := by rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
  rw [hqg] at hr ⊢
  have hqpos : 1 ≤ q := by nlinarith only [hD, hg, hq]
  by_cases hg1 : g = 1
  · subst hg1
    have hqD : D = q := by linarith
    rw [hqD]
    have h1 : 4 * norm (r, 1) ≤ q ^ 2 + 4 := by
      unfold norm; dsimp
      have hsq : 4 * r ^ 2 ≤ q ^ 2 := by
        have h := mul_self_le_mul_self (by positivity : 0 ≤ 2 * |r|) hr
        have h' : (2 * |r|) ^ 2 = 4 * r ^ 2 := by rw [mul_pow, sq_abs]; ring
        nlinarith only [h, h']
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) h1
  · have hg2 : 2 ≤ g := by omega
    have h2q : 2 * q ≤ D := by nlinarith only [hg2, hq, hqpos]
    have h2 : 4 * norm (q, 0) ≤ D ^ 2 + 4 := by
      unfold norm; dsimp
      nlinarith only [h2q, hqpos]
    exact le_trans (by exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) h2

theorem hnf_exp {D g r : Int} {u v w : V}
    (hD1 : 1 ≤ D) (hD2 : D ≤ 287) (hg1 : 1 ≤ g) (hgd : g ∣ D)
    (hr : 2 * |r| ≤ D / g)
    (huv : (u = (r, g) ∧ v = (D / g, 0)) ∨ (u = (D / g, 0) ∧ v = (r, g)))
    (hord : norm u ≤ norm v) (hw : norm w < norm u) (hd : 2 * |dot w u| ≤ norm u) :
    (5 : Int) ^ 2 * (2 * potential w u) < 53 * D * (29 : Int) ^ 2 := by
  have hmin := hnf_min_norm hD1 hg1 hgd hr
  have hu : 4 * norm u ≤ D ^ 2 + 4 := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [min_eq_left hord] at hmin; exact hmin
    · rw [min_eq_right hord] at hmin; exact hmin
  have hpot : 2 * potential w u ≤ 19 * norm u := by
    unfold potential; linarith
  nlinarith only [hD1, hD2, hu, hpot]

/-! ## Lattice span, unimodularity, and `GammaPell` bridge -/

def combo (a b z : V) : Prop :=
  ∃ m n : Int, z.1 = m * a.1 + n * b.1 ∧ z.2 = m * a.2 + n * b.2

theorem combo_left (a b : V) : combo a b a := ⟨1, 0, by ring, by ring⟩
theorem combo_right (a b : V) : combo a b b := ⟨0, 1, by ring, by ring⟩

theorem combo_neg {a b u : V} (h : combo a b u) : combo a b (neg u) := by
  obtain ⟨m, n, hx, hy⟩ := h
  exact ⟨-m, -n, by simp [neg, hx]; ring, by simp [neg, hy]; ring⟩

theorem combo_add {a b u v : V} (hu : combo a b u) (hv : combo a b v) :
    combo a b (u.1 + v.1, u.2 + v.2) := by
  obtain ⟨m1, n1, hx1, hy1⟩ := hu
  obtain ⟨m2, n2, hx2, hy2⟩ := hv
  exact ⟨m1 + m2, n1 + n2, by dsimp; rw [hx1, hx2]; ring, by dsimp; rw [hy1, hy2]; ring⟩

theorem combo_subMul {a b u v : V} (hu : combo a b u) (hv : combo a b v) (q : Int) :
    combo a b (red u v q) := by
  obtain ⟨m1, n1, hx1, hy1⟩ := hu
  obtain ⟨m2, n2, hx2, hy2⟩ := hv
  exact ⟨m2 - q * m1, n2 - q * n1, by simp [red, hx1, hx2]; ring, by simp [red, hy1, hy2]; ring⟩

theorem combo_reduced {a b u v : V} (hu : combo a b u) (hv : combo a b v) :
    combo a b (reduced u v) := by
  unfold reduced oriented
  split
  · exact combo_subMul hu (combo_neg hv) _
  · exact combo_subMul hu hv _

theorem combo_det_e1 (a b : V) : combo a b (|det a b|, 0) := by
  rcases le_or_gt 0 (det a b) with h | h
  · rw [abs_of_nonneg h]
    exact ⟨b.2, -a.2, by unfold det; ring, by ring⟩
  · rw [abs_of_neg h]
    exact ⟨-b.2, a.2, by unfold det; ring, by ring⟩

theorem combo_det_e2 (a b : V) : combo a b (0, |det a b|) := by
  rcases le_or_gt 0 (det a b) with h | h
  · rw [abs_of_nonneg h]
    exact ⟨-b.1, a.1, by ring, by unfold det; ring⟩
  · rw [abs_of_neg h]
    exact ⟨b.1, -a.1, by ring, by unfold det; ring⟩

theorem combo_scale_e1 {a b : V} {k : Int} : combo a b (k * |det a b|, 0) := by
  obtain ⟨m, n, hx, hy⟩ := combo_det_e1 a b
  exact ⟨k * m, k * n, by dsimp at hx ⊢; linear_combination k * hx,
    by dsimp at hy ⊢; linear_combination k * hy⟩

theorem combo_scale_e2 {a b : V} {k : Int} : combo a b (0, k * |det a b|) := by
  obtain ⟨m, n, hx, hy⟩ := combo_det_e2 a b
  exact ⟨k * m, k * n, by dsimp at hx ⊢; linear_combination k * hx,
    by dsimp at hy ⊢; linear_combination k * hy⟩

theorem combo_mod_det {a b u : V} (hu : combo a b u) (qx qy : Int) :
    combo a b (u.1 - qx * |det a b|, u.2 - qy * |det a b|) := by
  have h1 : combo a b (-qx * |det a b|, 0) := combo_scale_e1
  have h2 : combo a b (0, -qy * |det a b|) := combo_scale_e2
  have h12 := combo_add (combo_add hu h1) h2
  convert h12 using 1
  ext <;> dsimp <;> ring

/-- If `g > 0` divides both `a.2` and `b.2`, then `(|det a b| / g, 0) ∈ L`. -/
theorem combo_hnf_h1 {a b : V} {g : Int} (hg : 0 < g) (ha : g ∣ a.2) (hb : g ∣ b.2) :
    combo a b (|det a b| / g, 0) ∧ g ∣ |det a b| := by
  obtain ⟨c0, hc0⟩ := ha
  obtain ⟨d0, hd0⟩ := hb
  have hdet_eq : det a b = g * (a.1 * d0 - c0 * b.1) := by
    unfold det; rw [hc0, hd0]; ring
  have hdvd_raw : g ∣ det a b := ⟨a.1 * d0 - c0 * b.1, hdet_eq⟩
  have hdvd : g ∣ |det a b| := by
    rcases le_or_gt 0 (det a b) with h | h
    · rw [abs_of_nonneg h]; exact hdvd_raw
    · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd_raw
  constructor
  · rcases le_or_gt 0 (det a b) with h | h
    · rw [abs_of_nonneg h, hdet_eq, Int.mul_ediv_cancel_left _ (by omega)]
      exact ⟨d0, -c0, by ring, by rw [hc0, hd0]; ring⟩
    · have hneg : -det a b = g * (-(a.1 * d0 - c0 * b.1)) := by rw [hdet_eq]; ring
      rw [abs_of_neg h, hneg, Int.mul_ediv_cancel_left _ (by omega)]
      exact ⟨-d0, c0, by ring, by rw [hc0, hd0]; ring⟩
  · exact hdvd

/-- When `|det a b|` divides both `a.2` and `b.2`, `(1, 0)` is directly in `L`! -/
theorem combo_unit_e1 {a b : V} (hdet : det a b ≠ 0)
    (ha : |det a b| ∣ a.2) (hb : |det a b| ∣ b.2) :
    combo a b (1, 0) := by
  have hD : 0 < |det a b| := abs_pos.mpr hdet
  have h := (combo_hnf_h1 hD ha hb).1
  rw [Int.ediv_self (by omega)] at h
  exact h

structure SameLat (a b u v : V) : Prop where
  left : combo a b u
  right : combo a b v
  det_eq : |det u v| = |det a b|

theorem SameLat.swapped {a b u v : V} (h : SameLat a b u v) : SameLat a b v u :=
  ⟨h.right, h.left, by rw [swap_det, abs_neg, h.det_eq]⟩

theorem SameLat.updated {a b u v : V} (h : SameLat a b u v) : SameLat a b u (reduced u v) :=
  ⟨h.left, combo_reduced h.left h.right, by rw [reduced_det, h.det_eq]⟩

theorem SameLat.nonzero {a b u v : V} (h : SameLat a b u v) (hdet : det a b ≠ 0) : det u v ≠ 0 := by
  intro hz
  have he := h.det_eq
  rw [hz, abs_zero] at he
  exact hdet (abs_eq_zero.mp he.symm)

/-- HNF basis `((|det|/g, 0), (r, g))` has exact determinant `|det|` and lies in `L`. -/
theorem hnf_sameLat {a b : V} {g x2 r : Int} (hdet : det a b ≠ 0) (hg : 0 < g)
    (ha : g ∣ a.2) (hb : g ∣ b.2)
    (hx2 : combo a b (x2, g)) (hr : ∃ k : Int, r = x2 - k * (|det a b| / g)) :
    SameLat a b (r, g) (|det a b| / g, 0) := by
  obtain ⟨hh1, hdvd⟩ := combo_hnf_h1 hg ha hb
  obtain ⟨k, rfl⟩ := hr
  have hh2 : combo a b (x2 - k * (|det a b| / g), g) := by
    have := combo_subMul hh1 hx2 k
    convert this using 1
    unfold red; ext <;> dsimp <;> ring
  have hmul : |det a b| / g * g = |det a b| := Int.ediv_mul_cancel hdvd
  refine ⟨hh2, hh1, ?_⟩
  have heq : det (x2 - k * (|det a b| / g), g) (|det a b| / g, 0) = -|det a b| := by
    change (x2 - k * (|det a b| / g)) * 0 - g * (|det a b| / g) = -|det a b|
    linarith [mul_comm g (|det a b| / g), hmul]
  rw [heq, abs_neg, abs_abs]

/-- Any Gauss-reduced basis `SameLat a b u v` from bounded inputs satisfies `GammaPell`! -/
theorem gamma_pell_of_sameLat {a b u v : V}
    (hdet : det a b ≠ 0)
    (ha1 : a.1 ^ 2 ≤ 17179607041) (ha2 : a.2 ^ 2 ≤ 17179607041)
    (hb1 : b.1 ^ 2 ≤ 17179607041) (hb2 : b.2 ^ 2 ≤ 17179607041)
    (lat : SameLat a b u v)
    (hord : norm u ≤ norm v) (hred : 2 * |dot u v| ≤ norm u) :
    (140737488355328 : Int) ^ 2 * norm u ≤ (151232273264067 : Int) ^ 2 * |det a b| := by
  obtain ⟨al, be, hux, huy⟩ := lat.left
  obtain ⟨ga, de, hvx, hvy⟩ := lat.right
  have hdet_mul : det u v = (al * de - be * ga) * det a b := by
    unfold det; rw [hux, huy, hvx, hvy]; ring
  have huni_abs : |al * de - be * ga| = 1 := by
    have h1 : |al * de - be * ga| * |det a b| = 1 * |det a b| := by
      rw [← abs_mul, ← hdet_mul, lat.det_eq, one_mul]
    have hD : 0 < |det a b| := abs_pos.mpr hdet
    nlinarith only [h1, hD]
  have huni : al * de - be * ga = 1 ∨ al * de - be * ga = -1 := by
    rcases le_or_gt 0 (al * de - be * ga) with h | h
    · left; rw [abs_of_nonneg h] at huni_abs; exact huni_abs
    · right; rw [abs_of_neg h] at huni_abs; omega
  have hpos : 0 < u.1 ^ 2 + u.2 ^ 2 := norm_pos (lat.nonzero hdet)
  -- Since `a ∈ L` is nonzero and `(u, v)` is Gauss-reduced, `norm u ≤ norm a ≤ 2 · 131071²`.
  have hN2 : u.1 ^ 2 + u.2 ^ 2 ≤ 34359214082 := by
    -- Express `a = m*u + n*v` using the unimodular inverse.
    set s := al * de - be * ga
    have hs2 : s * s = 1 := by rcases huni with h | h <;> simp [s, h]
    set m := s * de
    set n := -s * be
    have hax : a.1 = m * u.1 + n * v.1 := by
      dsimp [m, n]; rw [hux, hvx]
      have : s * de * (al * a.1 + be * b.1) + -s * be * (ga * a.1 + de * b.1) = (s * s) * a.1 := by
        dsimp [s]; ring
      rw [this, hs2, one_mul]
    have hay : a.2 = m * u.2 + n * v.2 := by
      dsimp [m, n]; rw [huy, hvy]
      have : s * de * (al * a.2 + be * b.2) + -s * be * (ga * a.2 + de * b.2) = (s * s) * a.2 := by
        dsimp [s]; ring
      rw [this, hs2, one_mul]
    have hmn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra h0
      have hm0 : m = 0 := by by_contra hm; exact h0 (Or.inl hm)
      have hn0 : n = 0 := by by_contra hn; exact h0 (Or.inr hn)
      have ha0 : a.1 = 0 ∧ a.2 = 0 := by rw [hax, hay, hm0, hn0]; simp
      exact hdet (by unfold det; rw [ha0.1, ha0.2]; ring)
    have hna : norm a = m ^ 2 * norm u + 2 * m * n * dot u v + n ^ 2 * norm v := by
      unfold norm dot; rw [hax, hay]; ring
    have hle_a : norm u ≤ norm a := by
      have hred' : |2 * dot u v| ≤ norm u := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Int) ≤ 2)]; exact hred
      have habs := abs_le.mp hred'
      have hcoef : 1 ≤ m ^ 2 + n ^ 2 - |m * n| := by
        rcases le_or_gt 0 (m * n) with h | h
        · rw [abs_of_nonneg h]
          by_cases hm : m = 0
          · have hn' : n ≠ 0 := by omega
            have hnsq : 1 ≤ n ^ 2 := by nlinarith only [sq_pos_of_ne_zero hn']
            rw [hm]; nlinarith only [hnsq]
          · have hmsq : 1 ≤ m ^ 2 := by nlinarith only [sq_pos_of_ne_zero hm]
            nlinarith only [sq_nonneg (m - n), hmsq, sq_nonneg n]
        · rw [abs_of_neg h]
          by_cases hm : m = 0
          · have hn' : n ≠ 0 := by omega
            have hnsq : 1 ≤ n ^ 2 := by nlinarith only [sq_pos_of_ne_zero hn']
            rw [hm]; nlinarith only [hnsq]
          · have hmsq : 1 ≤ m ^ 2 := by nlinarith only [sq_pos_of_ne_zero hm]
            nlinarith only [sq_nonneg (m + n), hmsq, sq_nonneg n]
      have hpos' : 0 < norm u := hpos
      have h1 : norm u ≤ (m ^ 2 + n ^ 2 - |m * n|) * norm u := by
        nlinarith only [hcoef, hpos']
      have h2 : -(|m * n| * norm u) ≤ 2 * m * n * dot u v := by
        rcases le_or_gt 0 (m * n) with h | h
        · rw [abs_of_nonneg h]; nlinarith only [h, habs.1]
        · rw [abs_of_neg h]; nlinarith only [h, habs.2]
      have h3 : n ^ 2 * norm u ≤ n ^ 2 * norm v := mul_le_mul_of_nonneg_left hord (sq_nonneg n)
      linarith only [hna, h1, h2, h3]
    unfold norm at hle_a
    linarith only [hle_a, ha1, ha2]
  have hred' : |2 * (u.1 * v.1 + u.2 * v.2)| ≤ u.1 ^ 2 + u.2 ^ 2 := by
    change |2 * dot u v| ≤ norm u
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Int) ≤ 2)]; exact hred
  have hlo : -(u.1 ^ 2 + u.2 ^ 2) ≤ 2 * (u.1 * v.1 + u.2 * v.2) :=
    (abs_le.mp hred').1
  have hhi : 2 * (u.1 * v.1 + u.2 * v.2) ≤ u.1 ^ 2 + u.2 ^ 2 :=
    (abs_le.mp hred').2
  have hres := HermiteSVP.WorldRecord.gamma_bound_int_pell
    ha1 ha2 hb1 hb2 hux huy hvx hvy huni hpos hN2 hord hlo hhi
  simpa [norm, det, mul_comm] using hres

/-! ## Centered Euclidean Pell step bound & 3^s overflow bound -/

def pell : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

def Hseq : Nat → Int
  | 0 => 1
  | 1 => 1
  | n + 2 => pell (n + 2) + pell (n + 1)

theorem pell_nonneg (n : Nat) : 0 ≤ pell n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      unfold pell; omega

theorem pell_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ pell n := by
  match n with
  | 0 => omega
  | 1 => decide
  | m + 2 =>
    have h1 := pell_pos (n := m + 1) (by omega)
    have h0 := pell_nonneg m
    unfold pell; omega

/-- Centered Euclidean step on `0 < y_lo ≤ y_hi`:
`q = (y_hi + y_lo / 2) / y_lo`, signed remainder `r0 = y_hi - q * y_lo`,
`r = |r0|`, and updated vector `(x', r)`. -/
def ceucQ (y_hi y_lo : Int) : Int := (y_hi + y_lo / 2) / y_lo

theorem ceuc_step_spec {y_hi y_lo : Int} (hlo : 0 < y_lo) (hle : y_lo ≤ y_hi) :
    let q := ceucQ y_hi y_lo
    let r0 := y_hi - q * y_lo
    let r := |r0|
    1 ≤ q ∧ q * y_lo ≤ y_hi + y_lo / 2 ∧
    2 * r ≤ y_lo ∧
    (0 < r → y_lo + r ≤ y_hi) ∧
    (2 * y_lo ≤ y_hi → 0 < r → 2 * y_lo + r ≤ y_hi) := by
  intro q r0 r
  have hdiv : y_lo * q + (y_hi + y_lo / 2) % y_lo = y_hi + y_lo / 2 :=
    Int.mul_ediv_add_emod (y_hi + y_lo / 2) y_lo
  have hrem0 : 0 ≤ (y_hi + y_lo / 2) % y_lo := Int.emod_nonneg _ (by omega)
  have hrem1 : (y_hi + y_lo / 2) % y_lo < y_lo := Int.emod_lt_of_pos _ hlo
  have hqmul : q * y_lo ≤ y_hi + y_lo / 2 := by nlinarith only [hdiv, hrem0]
  have hqmul2 : y_hi + y_lo / 2 < (q + 1) * y_lo := by nlinarith only [hdiv, hrem1]
  have hhalf : 2 * (y_lo / 2) ≤ y_lo ∧ y_lo - 1 ≤ 2 * (y_lo / 2) := by omega
  have hq1 : 1 ≤ q := by nlinarith only [hqmul2, hle, hlo, hhalf.1, hhalf.2]
  have hr_bnd : 2 * r ≤ y_lo := by
    dsimp [r, r0]
    rcases le_or_gt 0 (y_hi - q * y_lo) with h | h
    · rw [abs_of_nonneg h]; nlinarith only [hqmul2, hhalf.2]
    · rw [abs_of_neg h]; nlinarith only [hqmul, hhalf.1]
  have hgt1 : 0 < r → y_lo + r ≤ y_hi := by
    intro hrpos
    dsimp [r, r0] at hrpos hr_bnd ⊢
    rcases le_or_gt 0 (y_hi - q * y_lo) with h | h
    · rw [abs_of_nonneg h] at hrpos ⊢
      nlinarith only [hq1, hlo, h]
    · rw [abs_of_neg h] at hrpos hr_bnd ⊢
      have hq2 : 2 ≤ q := by
        by_contra hc
        have : q = 1 := by omega
        rw [this] at h; omega
      nlinarith only [hq2, hlo, hr_bnd]
  have hgt2 : 2 * y_lo ≤ y_hi → 0 < r → 2 * y_lo + r ≤ y_hi := by
    intro h2 hrpos
    dsimp [r, r0] at hrpos hr_bnd ⊢
    rcases le_or_gt 0 (y_hi - q * y_lo) with h | h
    · rw [abs_of_nonneg h] at hrpos ⊢
      have hq2 : 2 ≤ q := by
        by_contra hc
        have : q = 1 := by omega
        rw [this] at hqmul2; omega
      nlinarith only [hq2, hlo, h]
    · rw [abs_of_neg h] at hrpos hr_bnd ⊢
      have hq3 : 3 ≤ q := by
        by_contra hc
        have : q ≤ 2 := by omega
        nlinarith only [this, h, h2, hlo]
      nlinarith only [hq3, hlo, hr_bnd]
  exact ⟨hq1, hqmul, hr_bnd, hgt1, hgt2⟩

/-- Divisibility preservation of a centered Euclidean step: `g ∣ y_lo ∧ g ∣ r ↔ g ∣ y_hi ∧ g ∣ y_lo`. -/
theorem ceuc_dvd_iff {y_hi y_lo q g : Int} :
    (g ∣ y_lo ∧ g ∣ |y_hi - q * y_lo|) ↔ (g ∣ y_hi ∧ g ∣ y_lo) := by
  have habs : g ∣ |y_hi - q * y_lo| ↔ g ∣ (y_hi - q * y_lo) := dvd_abs g (y_hi - q * y_lo)
  rw [habs]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    have := dvd_add h2 (dvd_mul_of_dvd_right h1 q)
    simpa [sub_add_cancel] using this
  · rintro ⟨h1, h2⟩
    exact ⟨h2, dvd_sub h1 (dvd_mul_of_dvd_right h2 q)⟩

/-- Key Pell arithmetic contradiction: no `s1 + s2 = 8` (with `s2 ≥ 1`) is possible for `D ≤ 287`! -/
theorem no_8_ceuc_steps {D d g1 g : Int} {s1 s2 : Nat}
    (hD : D ≤ 287) (hg : 1 ≤ g) (hdD : 2 * d ≤ D)
    (hs1 : g1 * Hseq s1 ≤ d)
    (hs2_g1 : g * pell s2 ≤ g1)
    (hs2_D : g * pell (s2 + 1) ≤ D)
    (hsum : s1 + s2 = 8) (hs2_pos : 1 ≤ s2) : False := by
  have hs1_le : s1 ≤ 7 := by omega
  have h1 : 2 * (g * pell s2) * Hseq s1 ≤ D := by
    have hH : 0 ≤ Hseq s1 := by interval_cases s1 <;> decide
    have hmul : g * pell s2 * Hseq s1 ≤ g1 * Hseq s1 := mul_le_mul_of_nonneg_right hs2_g1 hH
    linarith
  interval_cases s1 <;>
    (have hs2_le : s2 ≤ 8 := by omega;
     interval_cases s2 <;> simp only [pell, Hseq] at hs2_D h1 <;> omega)

end HermiteSVP.ModDet2
