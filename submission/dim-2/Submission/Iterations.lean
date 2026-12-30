import Submission.GaussMath
import Mathlib.Tactic

/-!
# Hermite-SVP dim-2 Step 1: normalized two-dimensional Gauss iterations

This module defines the normalized two-dimensional Gauss model used by the
Step-1 kernel proof and proves the sharp termination bound: for any normalized
pair with both squared norms below `2^35`, the loop reaches its stopping test
within `15` loop-head checks (`14` reductions).

The proof maintains the two-component Pell invariant
`(N_i ≥ pellN (k-1-i), 5 N_i - N_{i+1} ≥ pellY (k-1-i))` along a chain of
nonterminal states, where `pellN = 1, 2, 13, 74, 433, ...` and
`pellY k = 5 * pellN k - pellN (k-1)` (`pellY 0 = 4`). The three possible
recurrence branches on consecutive nearest-integer quotients are:
* `q₁ ≥ 3`: `6 N₁ + N₂ ≤ N₀`;
* `q₁ = 2` and `q₂ = 2`: `N₀ = 5 N₁ + 5 N₂ - N₃`;
* `q₁ = 2` and `q₂ ≥ 3`: `35 N₂ + 4 N₃ ≤ N₀`.
-/

namespace HermiteSVP.Step1

open HermiteSVP

/-! ## 1. The normalized Gauss model -/

/-- A normalized Gauss pair: `u` is no longer than `v`, the dot product is
nonnegative, and the two vectors are linearly independent. -/
structure NormalizedPair where
  u : Vector 2
  v : Vector 2
  order : squaredNorm u ≤ squaredNorm v
  angle : 0 ≤ pairDot u v
  independent : pairDet u v ≠ 0

namespace NormalizedPair

/-- Squared norm of the first (shorter) vector. -/
def normU (s : NormalizedPair) : ℤ := squaredNorm s.u

/-- Squared norm of the second vector. -/
def normV (s : NormalizedPair) : ℤ := squaredNorm s.v

/-- Dot product of the two vectors. -/
def dot (s : NormalizedPair) : ℤ := pairDot s.u s.v

/-- The Gauss stopping condition `2 ⟨u,v⟩ ≤ ‖u‖²`. -/
def terminal (s : NormalizedPair) : Prop :=
  2 * pairDot s.u s.v ≤ squaredNorm s.u

/-- Nearest-integer quotient `⌊(D + ⌊A/2⌋) / A⌋` with `A = ‖u‖²`, `D = ⟨u,v⟩`. -/
def quotient (s : NormalizedPair) : ℤ :=
  (pairDot s.u s.v + squaredNorm s.u / 2) / squaredNorm s.u

/-- The vector `v - q u` produced by one reduction. -/
def reduced (s : NormalizedPair) : Vector 2 :=
  fun i => s.v i - s.quotient * s.u i

end NormalizedPair

/-- The terminal predicate is decidable (it is an integer inequality). -/
instance NormalizedPair.decTerminal (s : NormalizedPair) : Decidable s.terminal :=
  inferInstanceAs (Decidable (2 * pairDot s.u s.v ≤ squaredNorm s.u))

/-! ## 2. Elementary vector algebra -/

theorem squaredNorm_neg (w : Vector 2) :
    squaredNorm (fun i => -w i) = squaredNorm w := by
  simp [squaredNorm, Fin.sum_univ_two]

theorem pairDot_neg_left (u v : Vector 2) :
    pairDot (fun i => -u i) v = - pairDot u v := by
  simp [pairDot]
  ring

theorem pairDot_neg_right (u v : Vector 2) :
    pairDot u (fun i => -v i) = - pairDot u v := by
  simp [pairDot]
  ring

theorem pairDot_swap (u v : Vector 2) : pairDot v u = pairDot u v := by
  simp [pairDot]
  ring

theorem pairDet_neg_left (u v : Vector 2) :
    pairDet (fun i => -u i) v = - pairDet u v := by
  simp [pairDet]
  ring

theorem pairDet_eq_zero_of_u_eq_zero (u v : Vector 2) (h : u = 0) :
    pairDet u v = 0 := by
  simp [pairDet, h]

theorem pairDet_eq_zero_of_v_eq_zero (u v : Vector 2) (h : v = 0) :
    pairDet u v = 0 := by
  simp [pairDet, h]

/-! ## 3. Basic invariants of a normalized pair -/

theorem NormalizedPair.normU_pos (s : NormalizedPair) : 1 ≤ squaredNorm s.u := by
  have hu : s.u ≠ 0 := by
    intro h
    exact s.independent (pairDet_eq_zero_of_u_eq_zero s.u s.v h)
  have hcoord : s.u 0 ≠ 0 ∨ s.u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  rw [squaredNorm_two]
  rcases hcoord with h | h
  · have hsq : 0 < s.u 0 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (s.u 1)]
  · have hsq : 0 < s.u 1 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (s.u 0)]

theorem NormalizedPair.normV_pos (s : NormalizedPair) : 1 ≤ squaredNorm s.v := by
  have hv : s.v ≠ 0 := by
    intro h
    exact s.independent (pairDet_eq_zero_of_v_eq_zero s.u s.v h)
  have hcoord : s.v 0 ≠ 0 ∨ s.v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  rw [squaredNorm_two]
  rcases hcoord with h | h
  · have hsq : 0 < s.v 0 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (s.v 1)]
  · have hsq : 0 < s.v 1 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (s.v 0)]

theorem NormalizedPair.normU_nonneg (s : NormalizedPair) : 0 ≤ squaredNorm s.u :=
  squaredNorm_nonneg_two s.u

theorem NormalizedPair.dot_nonneg (s : NormalizedPair) : 0 ≤ pairDot s.u s.v := s.angle

theorem NormalizedPair.order_dot (s : NormalizedPair) :
    squaredNorm s.u ≤ squaredNorm s.v := s.order

/-! ## 4. Nearest-integer quotient and residual bounds -/

/-- For `N > 0` and `D ≥ 0`, the nearest-integer quotient `(D + ⌊N/2⌋) / N`
satisfies `|D - q N| ≤ N / 2`. -/
theorem residual_abs_le {N D : ℤ} (hN : 0 < N) (_hD : 0 ≤ D) :
    |D - (D + N / 2) / N * N| ≤ N / 2 := by
  have hNne : N ≠ 0 := by omega
  have hm0 : 0 ≤ (D + N / 2) % N := Int.emod_nonneg _ hNne
  have hmN : (D + N / 2) % N < N := Int.emod_lt_of_pos _ hN
  have hdecomp : (D + N / 2) / N * N + (D + N / 2) % N = D + N / 2 :=
    Int.ediv_mul_add_emod (D + N / 2) N
  have hhalf : N / 2 * 2 + N % 2 = N := Int.ediv_mul_add_emod N 2
  have hmod2 : N % 2 = 0 ∨ N % 2 = 1 := Int.emod_two_eq_zero_or_one N
  have hrem : D - (D + N / 2) / N * N = (D + N / 2) % N - N / 2 := by omega
  rw [hrem, abs_le]
  constructor <;> omega

/-- The residual of a normalized pair is bounded by half of `‖u‖²`. -/
theorem NormalizedPair.residual_bound (s : NormalizedPair) :
    |pairDot s.u s.v - s.quotient * squaredNorm s.u| ≤ squaredNorm s.u / 2 := by
  have hN : 0 < squaredNorm s.u := by
    have := s.normU_pos
    omega
  exact residual_abs_le hN s.angle

/-- A nonterminal pair has quotient at least one. -/
theorem NormalizedPair.quotient_ge_one (s : NormalizedPair) (h : ¬ s.terminal) :
    1 ≤ s.quotient := by
  unfold NormalizedPair.quotient
  have hN : 0 < squaredNorm s.u := by
    have := s.normU_pos
    omega
  rw [Int.le_ediv_iff_mul_le hN]
  have h2 : squaredNorm s.u < 2 * pairDot s.u s.v := by
    unfold NormalizedPair.terminal at h
    omega
  have hhalf : squaredNorm s.u / 2 * 2 + squaredNorm s.u % 2 = squaredNorm s.u :=
    Int.ediv_mul_add_emod (squaredNorm s.u) 2
  have hmod2 : squaredNorm s.u % 2 = 0 ∨ squaredNorm s.u % 2 = 1 :=
    Int.emod_two_eq_zero_or_one (squaredNorm s.u)
  omega

/-- For any pair and its quotient, `(2q - 1) N ≤ 2 D`. -/
theorem NormalizedPair.quotient_lower (s : NormalizedPair) :
    (2 * s.quotient - 1) * squaredNorm s.u ≤ 2 * pairDot s.u s.v := by
  have hN : 0 < squaredNorm s.u := by
    have := s.normU_pos
    omega
  have hNne : squaredNorm s.u ≠ 0 := by omega
  have hdecomp :
      (pairDot s.u s.v + squaredNorm s.u / 2) / squaredNorm s.u * squaredNorm s.u +
        (pairDot s.u s.v + squaredNorm s.u / 2) % squaredNorm s.u =
      pairDot s.u s.v + squaredNorm s.u / 2 :=
    Int.ediv_mul_add_emod (pairDot s.u s.v + squaredNorm s.u / 2) (squaredNorm s.u)
  have hm0 : 0 ≤ (pairDot s.u s.v + squaredNorm s.u / 2) % squaredNorm s.u :=
    Int.emod_nonneg _ hNne
  have hhalf : squaredNorm s.u / 2 * 2 + squaredNorm s.u % 2 = squaredNorm s.u :=
    Int.ediv_mul_add_emod (squaredNorm s.u) 2
  have hmod2 : squaredNorm s.u % 2 = 0 ∨ squaredNorm s.u % 2 = 1 :=
    Int.emod_two_eq_zero_or_one (squaredNorm s.u)
  show (2 * ((pairDot s.u s.v + squaredNorm s.u / 2) / squaredNorm s.u) - 1) *
      squaredNorm s.u ≤ 2 * pairDot s.u s.v
  have hrewrite :
      (2 * ((pairDot s.u s.v + squaredNorm s.u / 2) / squaredNorm s.u) - 1) *
          squaredNorm s.u =
        2 * (((pairDot s.u s.v + squaredNorm s.u / 2) / squaredNorm s.u) *
          squaredNorm s.u) - squaredNorm s.u := by
    ring
  rw [hrewrite]
  omega

/-! ## 5. Reduction algebra for the model -/

theorem squaredNorm_reduced (s : NormalizedPair) :
    squaredNorm s.reduced =
      squaredNorm s.v - 2 * s.quotient * pairDot s.u s.v
        + s.quotient ^ 2 * squaredNorm s.u := by
  unfold NormalizedPair.reduced
  exact squaredNorm_update_v s.u s.v s.quotient

theorem pairDot_u_reduced (s : NormalizedPair) :
    pairDot s.u s.reduced =
      pairDot s.u s.v - s.quotient * squaredNorm s.u := by
  unfold NormalizedPair.reduced
  exact pairDot_update_v s.u s.v s.quotient

theorem pairDot_reduced_u (s : NormalizedPair) :
    pairDot s.reduced s.u =
      pairDot s.u s.v - s.quotient * squaredNorm s.u := by
  rw [pairDot_swap]
  exact pairDot_u_reduced s

theorem pairDet_u_reduced (s : NormalizedPair) :
    pairDet s.u s.reduced = pairDet s.u s.v := by
  unfold NormalizedPair.reduced
  exact pairDet_update_v s.u s.v s.quotient

theorem pairDet_reduced_u (s : NormalizedPair) :
    pairDet s.reduced s.u = - pairDet s.u s.v := by
  rw [pairDet_swap, pairDet_u_reduced]

theorem NormalizedPair.pairDet_reduced_ne_zero (s : NormalizedPair) :
    pairDet s.reduced s.u ≠ 0 := by
  rw [pairDet_reduced_u]
  intro h
  exact s.independent (neg_eq_zero.mp h)

/-! ## 6. The Gauss step relation -/

/-- One loop iteration of the normalized two-dimensional Gauss reduction. If the
reduced vector `v - q u` is strictly shorter than `u`, it becomes the new first
vector (up to sign) and `u` becomes the second; otherwise `u` stays first and the
reduced vector becomes second, which is a terminal state. -/
def GaussStep (s t : NormalizedPair) : Prop :=
  ¬ s.terminal ∧
    ((squaredNorm s.reduced < squaredNorm s.u ∧
        t.v = s.u ∧
        (t.u = s.reduced ∨ t.u = fun i => - s.reduced i))
     ∨ (squaredNorm s.u ≤ squaredNorm s.reduced ∧
        t.u = s.u ∧
        (t.v = s.reduced ∨ t.v = fun i => - s.reduced i)))

theorem GaussStep.not_terminal_left {s t : NormalizedPair} (h : GaussStep s t) :
    ¬ s.terminal := h.1

/-- The squared norm of the next first vector is the minimum of `‖u‖²` and
`‖v - q u‖²`. -/
theorem GaussStep.normU_next {s t : NormalizedPair} (h : GaussStep s t) :
    squaredNorm t.u = min (squaredNorm s.u) (squaredNorm s.reduced) := by
  rcases h.2 with ⟨hlt, -, hu | hu⟩ | ⟨hle, hu, -⟩
  · rw [hu]
    simp only [min_eq_right (le_of_lt hlt)]
  · rw [hu]
    simp only [squaredNorm_neg, min_eq_right (le_of_lt hlt)]
  · rw [hu]
    exact (min_eq_left hle).symm

/-- The squared norm of the next second vector is the maximum of `‖u‖²` and
`‖v - q u‖²`. -/
theorem GaussStep.normV_next {s t : NormalizedPair} (h : GaussStep s t) :
    squaredNorm t.v = max (squaredNorm s.u) (squaredNorm s.reduced) := by
  rcases h.2 with ⟨hlt, hv, -⟩ | ⟨hle, -, hv | hv⟩
  · rw [hv]
    exact (max_eq_left (le_of_lt hlt)).symm
  · rw [hv]
    exact (max_eq_right hle).symm
  · rw [hv]
    simp only [squaredNorm_neg, max_eq_right hle]

/-- The next first vector is never longer than the current first vector. -/
theorem GaussStep.normU_le {s t : NormalizedPair} (h : GaussStep s t) :
    squaredNorm t.u ≤ squaredNorm s.u := by
  rw [h.normU_next]
  exact min_le_left _ _

/-- If the reduced vector is not shorter than `u`, the next state is terminal. -/
theorem GaussStep.terminal_of_le {s t : NormalizedPair} (h : GaussStep s t)
    (hle : squaredNorm s.u ≤ squaredNorm s.reduced) : t.terminal := by
  have hres := s.residual_bound
  have hhalf : squaredNorm s.u / 2 * 2 + squaredNorm s.u % 2 = squaredNorm s.u :=
    Int.ediv_mul_add_emod (squaredNorm s.u) 2
  have hmod2 : squaredNorm s.u % 2 = 0 ∨ squaredNorm s.u % 2 = 1 :=
    Int.emod_two_eq_zero_or_one (squaredNorm s.u)
  rcases h.2 with ⟨hlt, -, -⟩ | ⟨-, hu, hv | hv⟩
  · omega
  · unfold NormalizedPair.terminal
    rw [hu, hv, pairDot_u_reduced]
    have hN : 0 ≤ squaredNorm s.u := squaredNorm_nonneg_two s.u
    have hD : pairDot s.u s.v - s.quotient * squaredNorm s.u ≤
        squaredNorm s.u / 2 := (abs_le.mp hres).2
    omega
  · unfold NormalizedPair.terminal
    rw [hu, hv, pairDot_neg_right, pairDot_u_reduced]
    have hN : 0 ≤ squaredNorm s.u := squaredNorm_nonneg_two s.u
    have hD : pairDot s.u s.v - s.quotient * squaredNorm s.u ≥
        -(squaredNorm s.u / 2) := (abs_le.mp hres).1
    omega

/-- A nonterminal next state must have been produced by the shorter-vector case. -/
theorem GaussStep.normU_eq_reduced_of_not_terminal {s t : NormalizedPair}
    (h : GaussStep s t) (ht : ¬ t.terminal) :
    squaredNorm t.u = squaredNorm s.reduced := by
  rcases h.2 with ⟨-, -, hu | hu⟩ | ⟨hle, -, -⟩
  · rw [hu]
  · rw [hu, squaredNorm_neg]
  · exact absurd (h.terminal_of_le hle) ht

/-- A nonterminal next state has `t.v = ± s.u`, hence `‖t.v‖² = ‖s.u‖²`. -/
theorem GaussStep.normV_eq_of_not_terminal {s t : NormalizedPair}
    (h : GaussStep s t) (ht : ¬ t.terminal) :
    squaredNorm t.v = squaredNorm s.u := by
  rcases h.2 with ⟨-, hv, -⟩ | ⟨hle, -, -⟩
  · rw [hv]
  · exact absurd (h.terminal_of_le hle) ht

/-- A nonterminal next state is strictly shorter. -/
theorem GaussStep.normU_lt_of_not_terminal {s t : NormalizedPair}
    (h : GaussStep s t) (ht : ¬ t.terminal) :
    squaredNorm t.u < squaredNorm s.u := by
  have hn := h.normU_next
  rcases h.2 with ⟨hlt, -, -⟩ | ⟨hle, -, -⟩
  · rw [hn]
    rw [min_eq_right (le_of_lt hlt)]
    exact hlt
  · exact absurd (h.terminal_of_le hle) ht

/-- The dot product of the next state is the absolute residual. -/
theorem GaussStep.dot_eq {s t : NormalizedPair} (h : GaussStep s t) :
    pairDot t.u t.v =
      |pairDot s.u s.v - s.quotient * squaredNorm s.u| := by
  have hnonneg : 0 ≤ pairDot t.u t.v := t.angle
  have hsign : pairDot t.u t.v =
      pairDot s.u s.v - s.quotient * squaredNorm s.u ∨
      pairDot t.u t.v = -(pairDot s.u s.v - s.quotient * squaredNorm s.u) := by
    rcases h.2 with ⟨-, hv, hu | hu⟩ | ⟨-, hu, hv | hv⟩
    · exact Or.inl (by rw [hu, hv, pairDot_reduced_u])
    · exact Or.inr (by rw [hu, hv, pairDot_neg_left, pairDot_reduced_u])
    · exact Or.inl (by rw [hu, hv, pairDot_u_reduced])
    · exact Or.inr (by rw [hu, hv, pairDot_neg_right, pairDot_u_reduced])
  rcases hsign with hs | hs
  · have hnn : 0 ≤ pairDot s.u s.v - s.quotient * squaredNorm s.u := by omega
    rw [hs, abs_of_nonneg hnn]
  · have hnp : pairDot s.u s.v - s.quotient * squaredNorm s.u ≤ 0 := by omega
    rw [hs, abs_of_nonpos hnp]

/-- The next state's dot product is at most `‖s.u‖² / 2`. -/
theorem GaussStep.dot_le_half {s t : NormalizedPair} (h : GaussStep s t) :
    pairDot t.u t.v ≤ squaredNorm s.u / 2 := by
  rw [h.dot_eq]
  exact s.residual_bound

/-- The absolute determinant is preserved by a Gauss step. -/
theorem GaussStep.det_abs {s t : NormalizedPair} (h : GaussStep s t) :
    |pairDet t.u t.v| = |pairDet s.u s.v| := by
  rcases h.2 with ⟨-, hv, hu | hu⟩ | ⟨-, hu, hv | hv⟩
  · rw [hu, hv]
    simp only [pairDet_reduced_u, abs_neg]
  · rw [hu, hv, pairDet_neg_left, pairDet_reduced_u]
    simp only [abs_neg]
  · rw [hu, hv]
    simp only [pairDet_u_reduced]
  · rw [hu, hv, pairDet_neg_right, pairDet_u_reduced]
    simp only [abs_neg]

/-! ## 7. The exact norm identity and the three recurrence branches -/

/-- The exact norm identity linking three consecutive nonterminal states:
`N_i = N_{i+2} + 2 q_{i+1} D_{i+1} - q_{i+1}^2 N_{i+1}`. -/
theorem norm_identity {s0 s1 s2 : NormalizedPair}
    (h01 : GaussStep s0 s1) (h12 : GaussStep s1 s2) (hs2 : ¬ s2.terminal) :
    squaredNorm s0.u =
      squaredNorm s2.u
        + 2 * s1.quotient * pairDot s1.u s1.v
        - s1.quotient ^ 2 * squaredNorm s1.u := by
  have h1 : ¬ s1.terminal := h12.1
  have hv : squaredNorm s1.v = squaredNorm s0.u :=
    h01.normV_eq_of_not_terminal h1
  have hu : squaredNorm s2.u = squaredNorm s1.reduced :=
    h12.normU_eq_reduced_of_not_terminal hs2
  have hred := squaredNorm_reduced s1
  rw [hu, hred, hv]
  ring

/-- If the quotient of `t` is one, the state after `t` is terminal. -/
theorem GaussStep.terminal_of_quotient_one {s t u : NormalizedPair}
    (h12 : GaussStep s t) (h23 : GaussStep t u) (hq : t.quotient = 1) :
    u.terminal := by
  have ht : ¬ t.terminal := h23.1
  by_contra hu
  have hN2 : squaredNorm u.u = squaredNorm t.reduced :=
    h23.normU_eq_reduced_of_not_terminal hu
  have hnv : squaredNorm t.v = squaredNorm s.u :=
    h12.normV_eq_of_not_terminal ht
  have hDle : pairDot t.u t.v ≤ squaredNorm t.v / 2 := by
    rw [hnv]
    exact h12.dot_le_half
  have hred : squaredNorm t.reduced =
      squaredNorm t.v - 2 * pairDot t.u t.v + squaredNorm t.u := by
    rw [squaredNorm_reduced, hq]
    ring
  have hNu : squaredNorm t.u ≤ squaredNorm u.u := by
    rw [hN2, hred]
    omega
  have hDu : pairDot u.u u.v ≤ squaredNorm t.u / 2 := by
    have hres := t.residual_bound
    rw [hq] at hres
    rw [h23.dot_eq, hq]
    simpa using hres
  have hterm : 2 * pairDot u.u u.v ≤ squaredNorm u.u := by omega
  exact hu (by unfold NormalizedPair.terminal; exact hterm)

/-- A nonterminal pair whose successor is also nonterminal has quotient at
least two. -/
theorem quotient_ge_two_of_next_not_terminal {s t u : NormalizedPair}
    (h12 : GaussStep s t) (h23 : GaussStep t u) (hu : ¬ u.terminal) :
    2 ≤ t.quotient := by
  have hq := t.quotient_ge_one h23.1
  by_contra hlt
  have hq1 : t.quotient = 1 := by omega
  exact hu (GaussStep.terminal_of_quotient_one h12 h23 hq1)

/-- Branch `q = 2` predecessor: if the quotient of `s1` is two and the next state
is nonterminal, then `2 ‖s1.u‖² ≤ ⟨s1.u, s1.v⟩`. -/
theorem two_mul_normU_le_dot_of_quotient_two {s0 s1 s2 : NormalizedPair}
    (h01 : GaussStep s0 s1) (h12 : GaussStep s1 s2) (hs2 : ¬ s2.terminal)
    (hq : s1.quotient = 2) :
    2 * squaredNorm s1.u ≤ pairDot s1.u s1.v := by
  by_contra hlt
  have hD1le : pairDot s1.u s1.v ≤ squaredNorm s0.u / 2 := h01.dot_le_half
  have hN0 : squaredNorm s0.u =
      squaredNorm s2.u + 4 * pairDot s1.u s1.v - 4 * squaredNorm s1.u := by
    have := norm_identity h01 h12 hs2
    rw [hq] at this
    linarith
  have hD2eq : pairDot s2.u s2.v =
      2 * squaredNorm s1.u - pairDot s1.u s1.v := by
    have hdot := h12.dot_eq
    rw [hq] at hdot
    rw [hdot, abs_of_neg (by omega)]
    omega
  have hN2 : 2 * pairDot s2.u s2.v ≤ squaredNorm s2.u := by
    have h2D1 : 2 * pairDot s1.u s1.v ≤ squaredNorm s0.u := by omega
    omega
  exact hs2 (by unfold NormalizedPair.terminal; exact hN2)

/-- A nonterminal pair with a nonterminal successor has
`2 ‖u‖² ≤ ⟨u,v⟩`. -/
theorem two_mul_normU_le_dot_of_next_not_terminal {s0 s1 s2 : NormalizedPair}
    (h01 : GaussStep s0 s1) (h12 : GaussStep s1 s2) (hs2 : ¬ s2.terminal) :
    2 * squaredNorm s1.u ≤ pairDot s1.u s1.v := by
  have hq := quotient_ge_two_of_next_not_terminal h01 h12 hs2
  by_cases hq2 : s1.quotient = 2
  · exact two_mul_normU_le_dot_of_quotient_two h01 h12 hs2 hq2
  · have hq3 : 3 ≤ s1.quotient := by omega
    have hlow := s1.quotient_lower
    have hN : 0 ≤ squaredNorm s1.u := squaredNorm_nonneg_two s1.u
    nlinarith

/-- **Branch 1** (`q₁ ≥ 3`): `6 N₁ + N₂ ≤ N₀`. -/
theorem case_q_ge_three {s0 s1 s2 : NormalizedPair}
    (h01 : GaussStep s0 s1) (h12 : GaussStep s1 s2) (hs2 : ¬ s2.terminal)
    (hq : 3 ≤ s1.quotient) :
    6 * squaredNorm s1.u + squaredNorm s2.u ≤ squaredNorm s0.u := by
  have hid := norm_identity h01 h12 hs2
  have hlow := s1.quotient_lower
  have hN : 1 ≤ squaredNorm s1.u := s1.normU_pos
  have hx : (s1.quotient - 1) * squaredNorm s1.u ≤
      2 * pairDot s1.u s1.v - s1.quotient * squaredNorm s1.u := by
    nlinarith
  have hQpos : 0 ≤ s1.quotient := by omega
  have hmul := mul_le_mul_of_nonneg_left hx hQpos
  have hQ2 : 6 ≤ s1.quotient * (s1.quotient - 1) := by nlinarith
  have h6 : 6 * squaredNorm s1.u ≤
      s1.quotient * (2 * pairDot s1.u s1.v - s1.quotient * squaredNorm s1.u) := by
    have := mul_le_mul_of_nonneg_right hQ2 (by omega : (0 : ℤ) ≤ squaredNorm s1.u)
    nlinarith [hmul, this]
  have hdiff' : squaredNorm s0.u - squaredNorm s2.u =
      s1.quotient * (2 * pairDot s1.u s1.v - s1.quotient * squaredNorm s1.u) := by
    have h1 : squaredNorm s0.u - squaredNorm s2.u =
        2 * s1.quotient * pairDot s1.u s1.v - s1.quotient ^ 2 * squaredNorm s1.u := by
      omega
    rw [h1]
    ring
  omega

/-- **Branch 1**, second invariant component: `29 N₁ + 5 N₂ ≤ 5 N₀ - N₁`. -/
theorem case_q_ge_three_G {s0 s1 s2 : NormalizedPair}
    (h01 : GaussStep s0 s1) (h12 : GaussStep s1 s2) (hs2 : ¬ s2.terminal)
    (hq : 3 ≤ s1.quotient) :
    29 * squaredNorm s1.u + 5 * squaredNorm s2.u ≤
      5 * squaredNorm s0.u - squaredNorm s1.u := by
  have h := case_q_ge_three h01 h12 hs2 hq
  omega

/-- **Branch 2** (`q₁ = q₂ = 2`): exact Pell recurrence
`N₀ = 5 N₁ + 5 N₂ - N₃`. -/
theorem case_q_two_two {s0 s1 s2 s3 : NormalizedPair}
    (h01 : GaussStep s0 s1) (h12 : GaussStep s1 s2) (h23 : GaussStep s2 s3)
    (hs3 : ¬ s3.terminal)
    (h1 : s1.quotient = 2) (h2 : s2.quotient = 2) :
    squaredNorm s0.u =
      5 * squaredNorm s1.u + 5 * squaredNorm s2.u - squaredNorm s3.u := by
  have hs2 : ¬ s2.terminal := h23.1
  have hid0 := norm_identity h01 h12 hs2
  have hid1 := norm_identity h12 h23 hs3
  have hD1 : 2 * squaredNorm s1.u ≤ pairDot s1.u s1.v :=
    two_mul_normU_le_dot_of_quotient_two h01 h12 hs2 h1
  have hD2 : pairDot s2.u s2.v =
      pairDot s1.u s1.v - 2 * squaredNorm s1.u := by
    have hdot := h12.dot_eq
    rw [h1] at hdot
    rw [hdot, abs_of_nonneg]
    omega
  have hD1' : pairDot s1.u s1.v = pairDot s2.u s2.v + 2 * squaredNorm s1.u := by omega
  rw [h1] at hid0
  rw [h2] at hid1
  linarith

/-- **Branch 2**, second invariant component:
`5 N₀ - N₁ = 24 N₁ + 5 (5 N₂ - N₃)`. -/
theorem case_q_two_two_G {s0 s1 s2 s3 : NormalizedPair}
    (h01 : GaussStep s0 s1) (h12 : GaussStep s1 s2) (h23 : GaussStep s2 s3)
    (hs3 : ¬ s3.terminal)
    (h1 : s1.quotient = 2) (h2 : s2.quotient = 2) :
    5 * squaredNorm s0.u - squaredNorm s1.u =
      24 * squaredNorm s1.u + 5 * (5 * squaredNorm s2.u - squaredNorm s3.u) := by
  have h := case_q_two_two h01 h12 h23 hs3 h1 h2
  omega

/-- **Branch 3** (`q₁ = 2`, `q₂ ≥ 3`): `35 N₂ + 4 N₃ ≤ N₀`. -/
theorem case_q_two_then_ge_three {s0 s1 s2 s3 : NormalizedPair}
    (h01 : GaussStep s0 s1) (h12 : GaussStep s1 s2) (h23 : GaussStep s2 s3)
    (hs3 : ¬ s3.terminal)
    (h1 : s1.quotient = 2) (h2 : 3 ≤ s2.quotient) :
    35 * squaredNorm s2.u + 4 * squaredNorm s3.u ≤ squaredNorm s0.u := by
  have hs2 : ¬ s2.terminal := h23.1
  have hid := norm_identity h01 h12 hs2
  rw [h1] at hid
  have hD1 : 2 * squaredNorm s1.u ≤ pairDot s1.u s1.v :=
    two_mul_normU_le_dot_of_quotient_two h01 h12 hs2 h1
  have hD2 : pairDot s2.u s2.v =
      pairDot s1.u s1.v - 2 * squaredNorm s1.u := by
    have hdot := h12.dot_eq
    rw [h1] at hdot
    rw [hdot, abs_of_nonneg]
    omega
  have hbranchA := case_q_ge_three h12 h23 hs3 h2
  have hlow2 := s2.quotient_lower
  have hN2nonneg : 0 ≤ squaredNorm s2.u := squaredNorm_nonneg_two s2.u
  have hQ2 : 5 ≤ 2 * s2.quotient - 1 := by omega
  have hD2half : 5 * squaredNorm s2.u ≤ 2 * pairDot s2.u s2.v :=
    le_trans (mul_le_mul_of_nonneg_right hQ2 hN2nonneg) hlow2
  have hN0 : squaredNorm s0.u =
      squaredNorm s2.u + 4 * pairDot s2.u s2.v + 4 * squaredNorm s1.u := by
    have hD2' : pairDot s2.u s2.v = pairDot s1.u s1.v - 2 * squaredNorm s1.u := hD2
    linarith
  have hstep1 : 10 * squaredNorm s2.u ≤ 4 * pairDot s2.u s2.v := by linarith
  have hstep2 : 24 * squaredNorm s2.u + 4 * squaredNorm s3.u ≤
      4 * squaredNorm s1.u := by linarith
  linarith

/-- **Branch 3**, second invariant component:
`169 N₂ + 19 N₃ ≤ 5 N₀ - N₁`. -/
theorem case_q_two_then_ge_three_G {s0 s1 s2 s3 : NormalizedPair}
    (h01 : GaussStep s0 s1) (h12 : GaussStep s1 s2) (h23 : GaussStep s2 s3)
    (hs3 : ¬ s3.terminal)
    (h1 : s1.quotient = 2) (h2 : 3 ≤ s2.quotient) :
    169 * squaredNorm s2.u + 19 * squaredNorm s3.u ≤
      5 * squaredNorm s0.u - squaredNorm s1.u := by
  have hs2 : ¬ s2.terminal := h23.1
  have hbranchA := case_q_ge_three h12 h23 hs3 h2
  have hlow2 := s2.quotient_lower
  have hN2nonneg : 0 ≤ squaredNorm s2.u := squaredNorm_nonneg_two s2.u
  have hQ2 : 5 ≤ 2 * s2.quotient - 1 := by omega
  have hD2half : 5 * squaredNorm s2.u ≤ 2 * pairDot s2.u s2.v :=
    le_trans (mul_le_mul_of_nonneg_right hQ2 hN2nonneg) hlow2
  have hD1 : 2 * squaredNorm s1.u ≤ pairDot s1.u s1.v :=
    two_mul_normU_le_dot_of_quotient_two h01 h12 hs2 h1
  have hD2 : pairDot s2.u s2.v =
      pairDot s1.u s1.v - 2 * squaredNorm s1.u := by
    have hdot := h12.dot_eq
    rw [h1] at hdot
    rw [hdot, abs_of_nonneg]
    omega
  have hid := norm_identity h01 h12 hs2
  rw [h1] at hid
  have hN0 : squaredNorm s0.u =
      squaredNorm s2.u + 4 * squaredNorm s1.u + 4 * pairDot s2.u s2.v := by
    linarith
  have hstep1 : 50 * squaredNorm s2.u ≤ 20 * pairDot s2.u s2.v := by linarith
  have hstep2 : 114 * squaredNorm s2.u + 19 * squaredNorm s3.u ≤
      19 * squaredNorm s1.u := by linarith
  linarith

/-- With `q₁ = 2`, the next state satisfies
`N₀ = N₂ + 4 N₁ + 4 D₂` and `5 N₀ - N₁ = 5 N₂ + 19 N₁ + 20 D₂`. This uses
only the first two states and does not need the state after `s2`. -/
theorem case_q_two_bounds {s0 s1 s2 : NormalizedPair}
    (h01 : GaussStep s0 s1) (h12 : GaussStep s1 s2) (hs2 : ¬ s2.terminal)
    (h1 : s1.quotient = 2) :
    squaredNorm s0.u = squaredNorm s2.u + 4 * squaredNorm s1.u + 4 * pairDot s2.u s2.v ∧
    5 * squaredNorm s0.u - squaredNorm s1.u =
      5 * squaredNorm s2.u + 19 * squaredNorm s1.u + 20 * pairDot s2.u s2.v := by
  have hD1 : 2 * squaredNorm s1.u ≤ pairDot s1.u s1.v :=
    two_mul_normU_le_dot_of_quotient_two h01 h12 hs2 h1
  have hD2 : pairDot s2.u s2.v =
      pairDot s1.u s1.v - 2 * squaredNorm s1.u := by
    have hdot := h12.dot_eq
    rw [h1] at hdot
    rw [hdot, abs_of_nonneg]
    omega
  have hid := norm_identity h01 h12 hs2
  rw [h1] at hid
  have hN0 : squaredNorm s0.u =
      squaredNorm s2.u + 4 * squaredNorm s1.u + 4 * pairDot s2.u s2.v := by
    linarith
  constructor
  · exact hN0
  · rw [hN0]
    ring

/-- Base case `j = 2` with `q₁ = 2` and `q₂ = 1` (the quotient-one branch).
It still yields `13 ≤ N₀` and `63 ≤ 5 N₀ - N₁`. -/
theorem case_q_two_one {s0 s1 s2 : NormalizedPair}
    (h01 : GaussStep s0 s1) (h12 : GaussStep s1 s2) (hs2 : ¬ s2.terminal)
    (hN1 : 2 ≤ squaredNorm s1.u)
    (h1 : s1.quotient = 2) (h2 : s2.quotient = 1) :
    13 ≤ squaredNorm s0.u ∧ 63 ≤ 5 * squaredNorm s0.u - squaredNorm s1.u := by
  obtain ⟨hN0, hG0⟩ := case_q_two_bounds h01 h12 hs2 h1
  have hlow2 := s2.quotient_lower
  rw [h2] at hlow2
  have hN2 : 1 ≤ squaredNorm s2.u := s2.normU_pos
  have hD2pos : 1 ≤ pairDot s2.u s2.v := by omega
  constructor
  · omega
  · omega

/-! ## 8. The Pell invariant -/

/-- Second Pell invariant sequence: `pellY 0 = 4` and
`pellY (k+1) = 5 * pellN (k+1) - pellN k`. -/
def pellY : ℕ → ℕ
  | 0 => 4
  | k + 1 => 5 * pellN (k + 1) - pellN k

theorem pellY_0 : pellY 0 = 4 := rfl
theorem pellY_1 : pellY 1 = 9 := by decide
theorem pellY_2 : pellY 2 = 63 := by decide
theorem pellY_3 : pellY 3 = 357 := by decide
theorem pellY_13 : pellY 13 = 16218279009 := by decide
theorem pellY_14 : pellY 14 = 94527057303 := by decide

/-- Arithmetic step for branch 1. -/
theorem pell_arith_one (j : ℕ) (h3 : 3 ≤ j) (h15 : j ≤ 15) :
    pellN j ≤ 6 * pellN (j - 1) + pellN (j - 2) := by
  interval_cases j <;> decide

/-- Arithmetic step for branch 1, second component. -/
theorem pell_arith_one_G (j : ℕ) (h3 : 3 ≤ j) (h15 : j ≤ 15) :
    pellY j ≤ 29 * pellN (j - 1) + 5 * pellN (j - 2) := by
  interval_cases j <;> decide

/-- Arithmetic step for branch 2. -/
theorem pell_arith_two (j : ℕ) (h3 : 3 ≤ j) (h15 : j ≤ 15) :
    pellN j ≤ 5 * pellN (j - 1) + pellY (j - 2) := by
  interval_cases j <;> decide

/-- Arithmetic step for branch 2, second component. -/
theorem pell_arith_two_G (j : ℕ) (h3 : 3 ≤ j) (h15 : j ≤ 15) :
    pellY j ≤ 24 * pellN (j - 1) + 5 * pellY (j - 2) := by
  interval_cases j <;> decide

/-- Arithmetic step for branch 3. -/
theorem pell_arith_three (j : ℕ) (h3 : 3 ≤ j) (h15 : j ≤ 15) :
    pellN j ≤ 35 * pellN (j - 2) + 4 * pellN (j - 3) := by
  interval_cases j <;> decide

/-- Arithmetic step for branch 3, second component. -/
theorem pell_arith_three_G (j : ℕ) (h3 : 3 ≤ j) (h15 : j ≤ 15) :
    pellY j ≤ 169 * pellN (j - 2) + 19 * pellN (j - 3) := by
  interval_cases j <;> decide

/-- The Pell invariant along a chain of `k` nonterminal states:
`N_i ≥ pellN (k - 1 - i)` and `5 N_i - N_{i+1} ≥ pellY (k - 1 - i)`. -/
def ChainInvariant (s : ℕ → NormalizedPair) (k : ℕ) : Prop :=
  ∀ i, i < k →
    (pellN (k - 1 - i) : ℤ) ≤ squaredNorm (s i).u ∧
    (pellY (k - 1 - i) : ℤ) ≤ 5 * squaredNorm (s i).u - squaredNorm (s (i + 1)).u

/-- The Pell invariant holds for every chain of `k ≤ 15` nonterminal states. -/
theorem chain_invariant (k : ℕ) (hk : k ≤ 15) :
    ∀ (s : ℕ → NormalizedPair),
      (∀ i, ¬ (s i).terminal → GaussStep (s i) (s (i + 1))) →
      (∀ i, i < k → ¬ (s i).terminal) →
      ChainInvariant s k := by
  induction k with
  | zero =>
      intro s hstep hnt i hi
      omega
  | succ k ih =>
      intro s hstep hnt i hi
      have hnt' : ∀ i, i < k → ¬ (s (i + 1)).terminal := fun i hi => hnt (i + 1) (by omega)
      have hstep' : ∀ i, ¬ (s (i + 1)).terminal → GaussStep (s (i + 1)) (s (i + 2)) :=
        fun i hi => hstep (i + 1) hi
      have htail := ih (by omega) (fun i => s (i + 1)) hstep' hnt'
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · -- i = 0
        have hsub : k + 1 - 1 - 0 = k := by omega
        rw [hsub]
        simp only [Nat.zero_add]
        have hs0 : ¬ (s 0).terminal := hnt 0 (by omega)
        have h01 : GaussStep (s 0) (s 1) := hstep 0 hs0
        by_cases hk0 : k = 0
        · -- j = 0
          subst hk0
          have hN0 : (1 : ℤ) ≤ squaredNorm (s 0).u := (s 0).normU_pos
          have hN1 : squaredNorm (s 1).u ≤ squaredNorm (s 0).u := h01.normU_le
          have hN0' : 0 ≤ squaredNorm (s 0).u := squaredNorm_nonneg_two _
          constructor
          · simpa [pellN] using hN0
          · simp only [pellY_0]
            omega
        · by_cases hk1 : k = 1
          · -- j = 1
            subst hk1
            have hat1 := htail 0 (by omega)
            have hs1 : ¬ (s 1).terminal := hnt 1 (by omega)
            have hN1 : (1 : ℤ) ≤ squaredNorm (s 1).u := by
              simpa [pellN] using hat1.1
            have hN0le : squaredNorm (s 1).u ≤ squaredNorm (s 0).u := h01.normU_le
            have hD1le : pairDot (s 1).u (s 1).v ≤ squaredNorm (s 0).u / 2 :=
              h01.dot_le_half
            have hN0 : (2 : ℤ) ≤ squaredNorm (s 0).u := by
              by_contra hlt
              push Not at hlt
              have heq : squaredNorm (s 0).u = 1 := by
                have hpos := (s 0).normU_pos
                omega
              have hM1 : squaredNorm (s 1).v = squaredNorm (s 0).u :=
                h01.normV_eq_of_not_terminal hs1
              have hN1le : squaredNorm (s 1).u ≤ 1 := by omega
              have hN1eq : squaredNorm (s 1).u = 1 := by omega
              have hD1zero : pairDot (s 1).u (s 1).v ≤ 0 := by omega
              have hterm : (s 1).terminal := by
                unfold NormalizedPair.terminal
                omega
              exact hs1 hterm
            constructor
            · simpa [pellN] using hN0
            · simp only [pellY_1]
              by_cases hN0eq : squaredNorm (s 0).u = 2
              · have hN1le1 : squaredNorm (s 1).u ≤ 1 := by
                  by_contra hgt
                  push Not at hgt
                  have hN1eq : squaredNorm (s 1).u = 2 := by omega
                  have hDle : pairDot (s 1).u (s 1).v ≤ 1 := by omega
                  have hterm : (s 1).terminal := by
                    unfold NormalizedPair.terminal
                    omega
                  exact hs1 hterm
                omega
              · have hN0ge3 : 3 ≤ squaredNorm (s 0).u := by omega
                omega
          · by_cases hk2 : k = 2
            · -- j = 2
              subst hk2
              have h1 := htail 0 (by omega)
              have h2 := htail 1 (by omega)
              have hs1 : ¬ (s 1).terminal := hnt 1 (by omega)
              have hs2 : ¬ (s 2).terminal := hnt 2 (by omega)
              have h12 : GaussStep (s 1) (s 2) := hstep 1 hs1
              have hN1 : (2 : ℤ) ≤ squaredNorm (s 1).u := by
                have := h1.1
                simpa [pellN] using this
              have hN2 : (1 : ℤ) ≤ squaredNorm (s 2).u := by
                have := h2.1
                simpa [pellN] using this
              have hq1 : 2 ≤ (s 1).quotient :=
                quotient_ge_two_of_next_not_terminal h01 h12 hs2
              by_cases hq3 : 3 ≤ (s 1).quotient
              · have hA := case_q_ge_three h01 h12 hs2 hq3
                have hAG := case_q_ge_three_G h01 h12 hs2 hq3
                constructor
                · show (13 : ℤ) ≤ squaredNorm (s 0).u
                  omega
                · show (63 : ℤ) ≤ 5 * squaredNorm (s 0).u - squaredNorm (s 1).u
                  omega
              · have hq1eq : (s 1).quotient = 2 := by omega
                have hb := case_q_two_bounds h01 h12 hs2 hq1eq
                have hlow2 := (s 2).quotient_lower
                by_cases hq2eq : (s 2).quotient = 2
                · have hlow2' : 3 * squaredNorm (s 2).u ≤
                      2 * pairDot (s 2).u (s 2).v := by
                    rw [hq2eq] at hlow2
                    linarith
                  constructor
                  · show (13 : ℤ) ≤ squaredNorm (s 0).u
                    omega
                  · show (63 : ℤ) ≤ 5 * squaredNorm (s 0).u - squaredNorm (s 1).u
                    omega
                · by_cases hq2ge : 3 ≤ (s 2).quotient
                  · have hN2nonneg : 0 ≤ squaredNorm (s 2).u := squaredNorm_nonneg_two _
                    have hQ : 5 ≤ 2 * (s 2).quotient - 1 := by omega
                    have hlow2' : 5 * squaredNorm (s 2).u ≤
                        2 * pairDot (s 2).u (s 2).v :=
                      le_trans (mul_le_mul_of_nonneg_right hQ hN2nonneg) hlow2
                    constructor
                    · show (13 : ℤ) ≤ squaredNorm (s 0).u
                      omega
                    · show (63 : ℤ) ≤ 5 * squaredNorm (s 0).u - squaredNorm (s 1).u
                      omega
                  · have hq2eq1 : (s 2).quotient = 1 := by
                      have := (s 2).quotient_ge_one hs2
                      omega
                    have hlow := case_q_two_one h01 h12 hs2 hN1 hq1eq hq2eq1
                    exact ⟨hlow.1, hlow.2⟩
            · -- j = k ≥ 3
              have hk3 : 3 ≤ k := by omega
              have hN1 : (pellN (k - 1) : ℤ) ≤ squaredNorm (s 1).u := by
                have := (htail 0 (by omega)).1
                simpa [Nat.sub_zero] using this
              have hN2 : (pellN (k - 2) : ℤ) ≤ squaredNorm (s 2).u := by
                have := (htail 1 (by omega)).1
                have hsub : k - 1 - 1 = k - 2 := by omega
                simpa [hsub] using this
              have hN3 : (pellN (k - 3) : ℤ) ≤ squaredNorm (s 3).u := by
                have := (htail 2 (by omega)).1
                have hsub : k - 1 - 2 = k - 3 := by omega
                simpa [hsub] using this
              have hG2 : (pellY (k - 2) : ℤ) ≤
                  5 * squaredNorm (s 2).u - squaredNorm (s 3).u := by
                have := (htail 1 (by omega)).2
                have hsub : k - 1 - 1 = k - 2 := by omega
                simpa [hsub] using this
              have hs1 : ¬ (s 1).terminal := hnt 1 (by omega)
              have hs2 : ¬ (s 2).terminal := hnt 2 (by omega)
              have hs3 : ¬ (s 3).terminal := hnt 3 (by omega)
              have h12 : GaussStep (s 1) (s 2) := hstep 1 hs1
              have h23 : GaussStep (s 2) (s 3) := hstep 2 hs2
              have h34 : GaussStep (s 3) (s 4) := hstep 3 hs3
              have hA := pell_arith_one k hk3 (by omega)
              have hAG := pell_arith_one_G k hk3 (by omega)
              have hB := pell_arith_two k hk3 (by omega)
              have hBG := pell_arith_two_G k hk3 (by omega)
              have hC := pell_arith_three k hk3 (by omega)
              have hCG := pell_arith_three_G k hk3 (by omega)
              have hA' : (pellN k : ℤ) ≤
                  6 * (pellN (k - 1) : ℤ) + (pellN (k - 2) : ℤ) := by
                exact_mod_cast hA
              have hAG' : (pellY k : ℤ) ≤
                  29 * (pellN (k - 1) : ℤ) + 5 * (pellN (k - 2) : ℤ) := by
                exact_mod_cast hAG
              have hB' : (pellN k : ℤ) ≤
                  5 * (pellN (k - 1) : ℤ) + (pellY (k - 2) : ℤ) := by
                exact_mod_cast hB
              have hBG' : (pellY k : ℤ) ≤
                  24 * (pellN (k - 1) : ℤ) + 5 * (pellY (k - 2) : ℤ) := by
                exact_mod_cast hBG
              have hC' : (pellN k : ℤ) ≤
                  35 * (pellN (k - 2) : ℤ) + 4 * (pellN (k - 3) : ℤ) := by
                exact_mod_cast hC
              have hCG' : (pellY k : ℤ) ≤
                  169 * (pellN (k - 2) : ℤ) + 19 * (pellN (k - 3) : ℤ) := by
                exact_mod_cast hCG
              constructor
              · show (pellN k : ℤ) ≤ squaredNorm (s 0).u
                by_cases hq3 : 3 ≤ (s 1).quotient
                · have h := case_q_ge_three h01 h12 hs2 hq3
                  omega
                · have hq1eq : (s 1).quotient = 2 := by
                    have := quotient_ge_two_of_next_not_terminal h01 h12 hs2
                    omega
                  by_cases hq2eq : (s 2).quotient = 2
                  · have h := case_q_two_two h01 h12 h23 hs3 hq1eq hq2eq
                    omega
                  · have hq2ge : 3 ≤ (s 2).quotient := by
                      have := quotient_ge_two_of_next_not_terminal h12 h23 hs3
                      omega
                    have h := case_q_two_then_ge_three h01 h12 h23 hs3 hq1eq hq2ge
                    omega
              · show (pellY k : ℤ) ≤ 5 * squaredNorm (s 0).u - squaredNorm (s 1).u
                by_cases hq3 : 3 ≤ (s 1).quotient
                · have h := case_q_ge_three_G h01 h12 hs2 hq3
                  omega
                · have hq1eq : (s 1).quotient = 2 := by
                    have := quotient_ge_two_of_next_not_terminal h01 h12 hs2
                    omega
                  by_cases hq2eq : (s 2).quotient = 2
                  · have h := case_q_two_two_G h01 h12 h23 hs3 hq1eq hq2eq
                    omega
                  · have hq2ge : 3 ≤ (s 2).quotient := by
                      have := quotient_ge_two_of_next_not_terminal h12 h23 hs3
                      omega
                    have h := case_q_two_then_ge_three_G h01 h12 h23 hs3 hq1eq hq2ge
                    omega
      · -- i ≥ 1
        have hi1 : i - 1 < k := by omega
        have hgo := htail (i - 1) hi1
        have hiadd : i - 1 + 1 = i := by omega
        have hsub : k - 1 - (i - 1) = k + 1 - 1 - i := by omega
        simpa only [hiadd, hsub] using hgo

/-! ## 9. The termination theorems -/

/-- **Sharp termination bound**: no chain of Gauss steps starting with both
squared norms below `2^35` can have `15` consecutive nonterminal states; some
state among the first `15` is terminal. -/
theorem terminal_by_fourteen (s : Nat → NormalizedPair)
    (hinit : squaredNorm (s 0).u < 2 ^ 35 ∧ squaredNorm (s 0).v < 2 ^ 35)
    (hstep : ∀ i, ¬ (s i).terminal → GaussStep (s i) (s (i + 1))) :
    ∃ i, i ≤ 14 ∧ (s i).terminal := by
  by_contra hcon
  push Not at hcon
  have hnt : ∀ i, i < 15 → ¬ (s i).terminal := fun i hi => hcon i (by omega)
  have hinv := chain_invariant 15 (by omega) s hstep hnt
  have h0 := hinv 0 (by omega)
  have h1 := hinv 1 (by omega)
  have hN0 : (19577194573 : ℤ) ≤ squaredNorm (s 0).u := by
    have := h0.1
    rw [show (15 : ℕ) - 1 - 0 = 14 by omega, pellN_14] at this
    exact this
  have hN1 : (3358915562 : ℤ) ≤ squaredNorm (s 1).u := by
    have := h1.1
    rw [show (15 : ℕ) - 1 - 1 = 13 by omega, pellN_13] at this
    exact this
  have hs0 : ¬ (s 0).terminal := hnt 0 (by omega)
  have hs1 : ¬ (s 1).terminal := hnt 1 (by omega)
  have hs2 : ¬ (s 2).terminal := hnt 2 (by omega)
  have h01 : GaussStep (s 0) (s 1) := hstep 0 hs0
  have h12 : GaussStep (s 1) (s 2) := hstep 1 hs1
  have hD1 : 2 * squaredNorm (s 1).u ≤ pairDot (s 1).u (s 1).v :=
    two_mul_normU_le_dot_of_next_not_terminal h01 h12 hs2
  have hq0 : 1 ≤ (s 0).quotient := (s 0).quotient_ge_one hs0
  have hD1le : pairDot (s 1).u (s 1).v ≤ squaredNorm (s 0).u / 2 := h01.dot_le_half
  have hdot : pairDot (s 1).u (s 1).v =
      |pairDot (s 0).u (s 0).v - (s 0).quotient * squaredNorm (s 0).u| := h01.dot_eq
  have hrel : pairDot (s 0).u (s 0).v - (s 0).quotient * squaredNorm (s 0).u =
      pairDot (s 1).u (s 1).v ∨
      pairDot (s 0).u (s 0).v - (s 0).quotient * squaredNorm (s 0).u =
        - pairDot (s 1).u (s 1).v := eq_or_eq_neg_of_abs_eq hdot.symm
  have hM0 : squaredNorm (s 0).v =
      squaredNorm (s 1).u + 2 * (s 0).quotient * pairDot (s 0).u (s 0).v
        - (s 0).quotient ^ 2 * squaredNorm (s 0).u := by
    have hred := squaredNorm_reduced (s 0)
    have hN1red : squaredNorm (s 1).u = squaredNorm (s 0).reduced :=
      h01.normU_eq_reduced_of_not_terminal hs1
    rw [hN1red, hred]
    ring
  rcases hrel with hplus | hminus
  · -- D0 = q0 N0 + D1
    have hdot0 : pairDot (s 0).u (s 0).v =
        (s 0).quotient * squaredNorm (s 0).u + pairDot (s 1).u (s 1).v := by omega
    have hM0plus : squaredNorm (s 0).v =
        squaredNorm (s 1).u + (s 0).quotient ^ 2 * squaredNorm (s 0).u
          + 2 * (s 0).quotient * pairDot (s 1).u (s 1).v := by
      rw [hM0, hdot0]
      ring
    have hQ2 : (1 : ℤ) ≤ (s 0).quotient ^ 2 := by
      have : 1 ≤ (s 0).quotient := hq0
      nlinarith
    have h1 : (s 0).quotient ^ 2 * squaredNorm (s 0).u ≥ squaredNorm (s 0).u := by
      nlinarith [squaredNorm_nonneg_two (s 0).u]
    have h2 : 2 * (s 0).quotient * pairDot (s 1).u (s 1).v ≥
        4 * squaredNorm (s 1).u := by nlinarith
    have hM0ge : (36371772383 : ℤ) ≤ squaredNorm (s 0).v := by
      linarith
    have hlt := hinit.2
    omega
  · -- D0 = q0 N0 - D1
    have hdot0 : pairDot (s 0).u (s 0).v =
        (s 0).quotient * squaredNorm (s 0).u - pairDot (s 1).u (s 1).v := by omega
    have hM0minus : squaredNorm (s 0).v =
        squaredNorm (s 1).u + (s 0).quotient ^ 2 * squaredNorm (s 0).u
          - 2 * (s 0).quotient * pairDot (s 1).u (s 1).v := by
      rw [hM0, hdot0]
      ring
    by_cases hq0eq : (s 0).quotient = 1
    · have hM0lt : squaredNorm (s 0).v < squaredNorm (s 0).u := by
        rw [hM0minus, hq0eq]
        nlinarith [hD1, (s 1).normU_pos]
      have horder := (s 0).order
      omega
    · have hq0ge : 2 ≤ (s 0).quotient := by omega
      have hD1nonneg : 0 ≤ pairDot (s 1).u (s 1).v := (s 1).angle
      have hD0bound : 2 * (s 0).quotient * pairDot (s 1).u (s 1).v ≤
          (s 0).quotient * squaredNorm (s 0).u := by
        have h2D1 : 2 * pairDot (s 1).u (s 1).v ≤ squaredNorm (s 0).u := by omega
        have hqpos : 0 ≤ (s 0).quotient := by omega
        nlinarith
      have hM0ge : (42513304708 : ℤ) ≤ squaredNorm (s 0).v := by
        have hqsq : (s 0).quotient ^ 2 - (s 0).quotient ≥ 2 := by nlinarith
        have h1 : ((s 0).quotient ^ 2 - (s 0).quotient) * squaredNorm (s 0).u ≥
            2 * squaredNorm (s 0).u := by
          exact mul_le_mul_of_nonneg_right hqsq (squaredNorm_nonneg_two (s 0).u)
        have h2 : squaredNorm (s 1).u + 2 * squaredNorm (s 0).u ≤
            squaredNorm (s 0).v := by linarith
        omega
      have hlt := hinit.2
      omega

/-! ## 10. The executable loop model and loop-check count -/

/-- One full normalized Gauss iteration: a terminal state is kept; otherwise
`v` is reduced by the nearest multiple of `u` and the pair is renormalized
(swap when the reduced vector is shorter, negate when the dot product is
negative). -/
def reducePair (s : NormalizedPair) : NormalizedPair :=
  if hs : s.terminal then s
  else
    if hshort : squaredNorm s.reduced < squaredNorm s.u then
      { u := if pairDot s.reduced s.u < 0 then fun i => - s.reduced i else s.reduced
        v := s.u
        order := by
          split_ifs with hsign
          · rw [squaredNorm_neg]
            exact le_of_lt hshort
          · exact le_of_lt hshort
        angle := by
          split_ifs with hsign
          · rw [pairDot_neg_left]
            omega
          · exact le_of_not_gt hsign
        independent := by
          split_ifs with hsign
          · intro h
            apply s.pairDet_reduced_ne_zero
            have hdet := pairDet_neg_left s.reduced s.u
            rw [h] at hdet
            omega
          · exact s.pairDet_reduced_ne_zero }
    else
      { u := s.u
        v := if pairDot s.u s.reduced < 0 then fun i => - s.reduced i else s.reduced
        order := by
          split_ifs with hsign
          · rw [squaredNorm_neg]
            exact le_of_not_gt hshort
          · exact le_of_not_gt hshort
        angle := by
          split_ifs with hsign
          · rw [pairDot_neg_right]
            omega
          · exact le_of_not_gt hsign
        independent := by
          split_ifs with hsign
          · intro h
            apply s.independent
            have hdet := pairDet_neg_right s.u s.reduced
            rw [h] at hdet
            rw [← pairDet_u_reduced]
            omega
          · intro h
            apply s.independent
            rw [← pairDet_u_reduced]
            exact h }

/-- `reducePair` produces a valid Gauss step. -/
theorem GaussStep_reducePair (s : NormalizedPair) (hs : ¬ s.terminal) :
    GaussStep s (reducePair s) := by
  refine ⟨hs, ?_⟩
  by_cases hshort : squaredNorm s.reduced < squaredNorm s.u
  · left
    refine ⟨hshort, ?_, ?_⟩
    · simp [reducePair, hs, hshort]
    · by_cases hsign : pairDot s.reduced s.u < 0
      · right
        simp [reducePair, hs, hshort, hsign]
      · left
        simp [reducePair, hs, hshort, hsign]
  · right
    refine ⟨le_of_not_gt hshort, ?_, ?_⟩
    · simp [reducePair, hs, hshort]
    · by_cases hsign : pairDot s.u s.reduced < 0
      · right
        simp [reducePair, hs, hshort, hsign]
      · left
        simp [reducePair, hs, hshort, hsign]

/-- Iterated reduction. -/
def iterateReduce : ℕ → NormalizedPair → NormalizedPair
  | 0, s => s
  | k + 1, s => reducePair (iterateReduce k s)

/-- Shifting the iteration by one equals applying `reducePair` first. -/
theorem iterateReduce_reducePair (k : ℕ) (s : NormalizedPair) :
    iterateReduce k (reducePair s) = iterateReduce (k + 1) s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact congrArg reducePair (ih s)

/-- Number of loop-head checks performed by the normalized Gauss loop,
counting the final (terminal) check. Well-founded because each nonterminal step
strictly decreases `‖u‖²`. -/
def loopChecks (s : NormalizedPair) : ℕ :=
  if s.terminal then 1 else 1 + loopChecks (reducePair s)
termination_by if s.terminal then 0 else (squaredNorm s.u).toNat + 1
decreasing_by
  have hs : ¬ s.terminal := by assumption
  by_cases hnext : (reducePair s).terminal
  · simp only [ite_eq_left hnext, ite_eq_right hs]
    omega
  · simp only [ite_eq_right hnext, ite_eq_right hs]
    have hlt : squaredNorm (reducePair s).u < squaredNorm s.u :=
      GaussStep.normU_lt_of_not_terminal (GaussStep_reducePair s hs) hnext
    have h1 : 0 < squaredNorm s.u := by
      have := s.normU_pos
      omega
    have h2 : (squaredNorm (reducePair s).u).toNat < (squaredNorm s.u).toNat :=
      (Int.toNat_lt_toNat h1).mpr hlt
    omega

/-- If the first `i` iterates are nonterminal, `loopChecks` splits at `i`. -/
theorem loopChecks_iterate : ∀ (i : ℕ) (s : NormalizedPair),
    (∀ j < i, ¬ (iterateReduce j s).terminal) →
    loopChecks s = i + loopChecks (iterateReduce i s) := by
  intro i
  induction i with
  | zero =>
      intro s hprev
      simp [iterateReduce]
  | succ i ih =>
      intro s hprev
      have h0 : ¬ s.terminal := hprev 0 (by omega)
      have htail : ∀ j < i, ¬ (iterateReduce j (reducePair s)).terminal := by
        intro j hj
        rw [iterateReduce_reducePair j s]
        exact hprev (j + 1) (by omega)
      have hrec : loopChecks s = 1 + loopChecks (reducePair s) := by
        rw [loopChecks]
        rw [ite_eq_right h0]
      have hih := ih (reducePair s) htail
      rw [iterateReduce_reducePair i s] at hih
      rw [hrec, hih]
      omega

/-- **Sharp 15-round loop bound**: any normalized pair with both squared norms
below `2^35` reaches its terminal check within `15` loop-head checks. -/
theorem rounds_bounded_sharp (s : NormalizedPair)
    (hu : squaredNorm s.u < 2 ^ 35) (hv : squaredNorm s.v < 2 ^ 35) :
    loopChecks s ≤ 15 := by
  classical
  have hterm : ∃ i, i ≤ 14 ∧ (iterateReduce i s).terminal :=
    terminal_by_fourteen (fun i => iterateReduce i s)
      ⟨by simpa [iterateReduce] using hu, by simpa [iterateReduce] using hv⟩
      (fun i hnt => by
        have hstep := GaussStep_reducePair (iterateReduce i s) hnt
        simpa [iterateReduce] using hstep)
  obtain ⟨i, hi, hiterm⟩ := hterm
  have hex : ∃ n, (iterateReduce n s).terminal := ⟨i, hiterm⟩
  let m := Nat.find hex
  have hm_spec : (iterateReduce m s).terminal := Nat.find_spec hex
  have hm_le : m ≤ i := Nat.find_min' hex hiterm
  have hm_prev : ∀ j < m, ¬ (iterateReduce j s).terminal := by
    intro j hj
    exact Nat.find_min hex hj
  have hsplit := loopChecks_iterate m s hm_prev
  have hlast : loopChecks (iterateReduce m s) = 1 := by
    rw [loopChecks]
    rw [ite_eq_left hm_spec]
  omega

/-! ## 11. Executable sharpness example -/

/-- An explicit 2-D integer vector for executable evaluation of the model. -/
structure V2 where
  x : ℤ
  y : ℤ
  deriving DecidableEq, Repr

def V2.dot (a b : V2) : ℤ := a.x * b.x + a.y * b.y
def V2.norm (a : V2) : ℤ := a.x ^ 2 + a.y ^ 2
def V2.det (a b : V2) : ℤ := a.x * b.y - a.y * b.x
def V2.neg (a : V2) : V2 := ⟨-a.x, -a.y⟩
def V2.subMul (b : V2) (q : ℤ) (a : V2) : V2 := ⟨b.x - q * a.x, b.y - q * a.y⟩

/-- Order by squared norm and make the dot product nonnegative. -/
def normalizePair (a b : V2) : V2 × V2 :=
  let p := if b.norm < a.norm then (b, a) else (a, b)
  if p.1.dot p.2 < 0 then (p.1, p.2.neg) else p

/-- Nearest-integer quotient `(D + floor(A/2)) / A` for `A = ‖a‖^2 > 0`. -/
def quotient2 (a b : V2) : ℤ :=
  let A := a.norm
  let D := a.dot b
  (D + A / 2) / A

/-- The Gauss stopping predicate on a normalized pair. -/
def terminalPair (a b : V2) : Bool :=
  let p := normalizePair a b
  decide (2 * p.1.dot p.2 ≤ p.1.norm)

/-- Does the loop reach its terminal check within `n` loop-head checks? -/
def terminatesWithin : ℕ → V2 → V2 → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
      if terminalPair a b then true
      else
        let p := normalizePair a b
        terminatesWithin n p.1 (p.2.subMul (quotient2 p.1 p.2) p.1)

/-- The sharp basis: columns `(47321, 33461)` and `(114243, 80782)`. -/
def pellU : V2 := ⟨47321, 33461⟩
def pellV : V2 := ⟨114243, 80782⟩

theorem pell_terminal_within_15 :
    terminatesWithin 15 pellU pellV = true := by decide

theorem pell_not_terminal_within_14 :
    terminatesWithin 14 pellU pellV = false := by decide

theorem pell_det : V2.det pellU pellV = -1 := by decide

theorem pell_normU : V2.norm pellU = 3358915562 := by decide

theorem pell_normV : V2.norm pellV = 19577194573 := by decide

theorem pell_norms_below_bound :
    V2.norm pellU < 2 ^ 35 ∧ V2.norm pellV < 2 ^ 35 := by decide

/-! ## 12. The sharp pair in the normalized model -/

/-- A terminal normalized pair yields a lattice vector satisfying the Step-1
output bound, provided it is a nonzero lattice vector with full-rank
determinant. -/
theorem NormalizedPair.output_short {basis : Basis 2} (s : NormalizedPair)
    (hnonzero : s.u ≠ 0) (hL : InLattice basis s.u)
    (hdet : |pairDet s.u s.v| = |basis.det|) (hterm : s.terminal) :
    HermiteShortVector 107457 100000 basis s.u :=
  gauss_output_short basis s.u s.v hnonzero hL hdet s.order (by linarith [s.angle])
    hterm

/-- The sharp basis `u = (47321, 33461)`, `v = (114243, 80782)` as a
normalized pair. -/
def pellPair : NormalizedPair where
  u := fun i => if i = (0 : Fin 2) then 47321 else 33461
  v := fun i => if i = (0 : Fin 2) then 114243 else 80782
  order := by
    rw [squaredNorm_two, squaredNorm_two]
    norm_num
  angle := by
    rw [pairDot]
    norm_num
  independent := by
    rw [pairDet]
    norm_num

theorem pellPair_normU : squaredNorm pellPair.u = 3358915562 := by
  rw [squaredNorm_two]
  norm_num [pellPair]

theorem pellPair_normV : squaredNorm pellPair.v = 19577194573 := by
  rw [squaredNorm_two]
  norm_num [pellPair]

theorem pellPair_dot : pairDot pellPair.u pellPair.v = 8109139505 := by
  rw [pairDot]
  norm_num [pellPair]

theorem pellPair_norms_below_bound :
    squaredNorm pellPair.u < 2 ^ 35 ∧ squaredNorm pellPair.v < 2 ^ 35 := by
  rw [pellPair_normU, pellPair_normV]
  norm_num

theorem pellPair_not_terminal : ¬ pellPair.terminal := by
  unfold NormalizedPair.terminal
  rw [pellPair_dot, pellPair_normU]
  norm_num

theorem pellPair_quotient : pellPair.quotient = 2 := by
  unfold NormalizedPair.quotient
  rw [pellPair_dot, pellPair_normU]
  norm_num

end HermiteSVP.Step1
