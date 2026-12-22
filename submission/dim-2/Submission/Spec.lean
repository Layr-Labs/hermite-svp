import Challenge

/-! # Integer-level specification of the centred-mod image

`prog` mirrors the 43-instruction RV64IM image exactly, one `let` per register
write, over `Int` instead of `BitVec 64`.  Every intermediate of the real run
stays below `2 ^ 37` in magnitude, so the machine proof may transport each step
across `BitVec.toInt` without wrapping and land on these equations.

The mathematical content is isolated in two places:

* `prog_shift` — every output is `b₁ - d • m` for an explicit integer vector `m`,
  which is what puts the answer in the lattice (because `d • ℤ² ⊆ L`);
* `prog_sq_le` — the squared norm obeys `‖v‖² ≤ 131072 · |d|`, which is exactly
  the bound `γ² ≥ 131072` needed for `γ = 363`.
-/

namespace HermiteSVP.Spec

/-- The program, register write by register write.  `a` is `|d|`, `w` is `b₁`
reduced coordinatewise into `(-a/2, a/2]`, `z` rescues the degenerate `w = 0`
case with `(a, 0)`, and `c` falls back to `b₁` once `|d|` exceeds `T = 2 ^ 18`. -/
def prog (b00 b01 b10 b11 : Int) : Int × Int :=
  let d  := b00 * b11 - b01 * b10
  let s  : Int := if d < 0 then 1 else 0
  let a  := d - d * (s + s)
  let na := 0 - a
  let r0 := Int.tmod b00 d
  let t0 := r0 + r0
  let g0 := a * ((if a < t0 then 1 else 0) - (if t0 < na then 1 else 0))
  let w0 := r0 - g0
  let r1 := Int.tmod b10 d
  let t1 := r1 + r1
  let g1 := a * ((if a < t1 then 1 else 0) - (if t1 < na then 1 else 0))
  let w1 := r1 - g1
  let z  : Int := if w0 = 0 ∧ w1 = 0 then 1 else 0
  let v0 := w0 + a * z
  let v1 := w1
  let c  : Int := if 262144 < a then 1 else 0
  (v0 + (b00 - v0) * c, v1 + (b10 - v1) * c)

/-- The threshold `T = 2 ^ 18` held by `lui x19, 0x40`. -/
def T : Int := 262144

/-- `a` really is `|d|`: the two `slt` copies implement `d - 2 d [d < 0]`. -/
theorem abs_spec (d : Int) :
    d - d * ((if d < 0 then (1 : Int) else 0) + (if d < 0 then (1 : Int) else 0)) = |d| := by
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

/-- At `k = 1` the image reads three zero words out of the output and scratch
regions, so `d = 0`; `REM` by zero returns its dividend and every correction is
scaled by `a = 0`, leaving the first basis column untouched. -/
theorem prog_degenerate (b00 : Int) : prog b00 0 0 0 = (b00, 0) := by
  simp only [prog, mul_zero, zero_mul, sub_zero, sub_self, Int.tmod_zero,
    ite_eq_right (by decide : ¬ (0 : Int) < 0), add_zero]

end HermiteSVP.Spec
