import Challenge

/-!
# Integer core of two-dimensional Gauss reduction

Everything here is about mathematical integers; no machine state appears.

The reduction keeps a pair of lattice vectors `b₁ = (x₁, y₁)`, `b₂ = (x₂, y₂)`.
One step replaces `b₂` by `b₂ - μ b₁` for a `μ` that makes the inner product
small, then exchanges the two vectors. The determinant `x₁ y₂ - y₁ x₂` is
invariant up to sign, and the squared length of the first vector shrinks by a
factor of three on every step that is followed by another one. That is what
bounds the number of iterations, and the exit test
`q * ‖b₁‖² ≤ p * |det|` is itself the Hermite certificate.
-/

namespace HermiteSVP.Gauss

/-- Numerator of the machine's exit threshold: `p / q ≥ 2 / √3`. -/
def pNum : Int := 262087

/-- Denominator of the machine's exit threshold. -/
def qDen : Int := 226974

theorem threshold_sound : 4 * qDen * qDen ≤ 3 * pNum * pNum := by decide

theorem qDen_pos : 0 < qDen := by decide

theorem pNum_pos : 0 < pNum := by decide

theorem qDen_lt_pNum : qDen < pNum := by decide

/-- Lagrange's identity in dimension two. -/
theorem lagrange (x₁ y₁ x₂ y₂ : Int) :
    (x₁ * x₁ + y₁ * y₁) * (x₂ * x₂ + y₂ * y₂) =
      (x₁ * x₂ + y₁ * y₂) ^ 2 + (x₁ * y₂ - y₁ * x₂) ^ 2 := by
  ring

/-- A squared length vanishes only for the zero vector. -/
theorem sq_sum_pos {x y : Int} (h : x ≠ 0 ∨ y ≠ 0) : 0 < x * x + y * y := by
  have hx : 0 ≤ x * x := mul_self_nonneg x
  have hy : 0 ≤ y * y := mul_self_nonneg y
  rcases h with h | h
  · have : 0 < x * x := mul_self_pos.mpr h
    omega
  · have : 0 < y * y := mul_self_pos.mpr h
    omega

/-- The determinant of the pair is unchanged by reducing the second vector. -/
theorem det_reduce (x₁ y₁ x₂ y₂ μ : Int) :
    x₁ * (y₂ - μ * y₁) - y₁ * (x₂ - μ * x₁) = x₁ * y₂ - y₁ * x₂ := by
  ring

/-- The inner product after reduction. -/
theorem ip_reduce (x₁ y₁ x₂ y₂ μ : Int) :
    x₁ * (x₂ - μ * x₁) + y₁ * (y₂ - μ * y₁) =
      (x₁ * x₂ + y₁ * y₂) - μ * (x₁ * x₁ + y₁ * y₁) := by
  ring

/-- The key one-step estimate. If the reduced inner product `ip'` satisfies
`|2 ip'| ≤ n₁`, the new squared length `n₂` obeys `4 n₁ n₂ ≤ 4 det² + n₁²`. -/
theorem step_bound {n₁ n₂ ip' d : Int} (hlag : n₁ * n₂ = ip' ^ 2 + d ^ 2)
    (hround : 2 * ip' ≤ n₁ ∧ -n₁ ≤ 2 * ip') :
    4 * (n₁ * n₂) ≤ 4 * (d * d) + n₁ * n₁ := by
  obtain ⟨hu, hl⟩ := hround
  nlinarith [sq_nonneg (n₁ - 2 * ip'), sq_nonneg (n₁ + 2 * ip')]

/-- While the exit test fails the next squared length is strictly smaller. -/
theorem next_lt {n₁ n₂ d : Int} (hn₁ : 0 < n₁) (htest : 4 * (d * d) < 3 * (n₁ * n₁))
    (hstep : 4 * (n₁ * n₂) ≤ 4 * (d * d) + n₁ * n₁) : n₂ < n₁ := by
  nlinarith

/-- If the exit test fails twice in a row, the squared length drops by a
factor of three. This is what makes the iteration count logarithmic. -/
theorem next_third {n₁ n₂ d : Int} (_hn₂ : 0 < n₂) (hlt : n₂ < n₁)
    (htest : 4 * (d * d) < 3 * (n₂ * n₂))
    (hstep : 4 * (n₁ * n₂) ≤ 4 * (d * d) + n₁ * n₁) : 3 * n₂ < n₁ := by
  nlinarith [mul_pos (sub_pos.mpr hlt) _hn₂]

/-- A failing exit test forces the squared length well above the determinant.
This is the hypothesis both decrease lemmas need, and it is exactly where
`p / q ≥ 2 / √3` is used. -/
theorem test_fail_strict {n₁ d : Int} (hn₁ : 0 < n₁) (hd : 0 < d)
    (hfail : pNum * d < qDen * n₁) : 4 * (d * d) < 3 * (n₁ * n₁) := by
  have hq : 0 < qDen := qDen_pos
  have hp : 0 < pNum := pNum_pos
  have h₁ : 0 < pNum * d := mul_pos hp hd
  have hsq : pNum * d * (pNum * d) < qDen * n₁ * (qDen * n₁) :=
    mul_self_lt_mul_self h₁.le hfail
  have hthr : 4 * qDen * qDen ≤ 3 * pNum * pNum := threshold_sound
  have hq2 : 0 < qDen * qDen := mul_pos hq hq
  have key : 4 * (d * d) * (qDen * qDen) < 3 * (n₁ * n₁) * (qDen * qDen) := by nlinarith
  exact lt_of_mul_lt_mul_right (by linarith [key]) (le_of_lt hq2)

/-! ## Rounding

The machine computes `μ = ⌊(2 ip + n₁) / (2 n₁)⌋` with an unsigned division
after an offset that makes the numerator nonnegative. -/

/-- Round-to-nearest gives a small residue. -/
theorem round_residue {ip n₁ μ : Int} (_hn₁ : 0 < n₁)
    (hdiv : 2 * n₁ * μ ≤ 2 * ip + n₁ ∧ 2 * ip + n₁ < 2 * n₁ * (μ + 1)) :
    2 * (ip - μ * n₁) ≤ n₁ ∧ -n₁ ≤ 2 * (ip - μ * n₁) := by
  obtain ⟨hlo, hhi⟩ := hdiv
  constructor <;> nlinarith

/-- From `a² ≤ b²` with `b` nonnegative, `a` lies in `[-b, b]`. -/
theorem abs_bound {a b : Int} (hb : 0 ≤ b) (h : a * a ≤ b * b) : -b ≤ a ∧ a ≤ b := by
  constructor <;> nlinarith [h, hb]

/-- A positive integer bounded by `2^70` in square is bounded by `2^35`. -/
theorem le_of_sq_le {a c : Int} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a * a ≤ c * c) : a ≤ c :=
  (abs_bound hc h).2

end HermiteSVP.Gauss
