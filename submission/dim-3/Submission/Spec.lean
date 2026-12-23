import Challenge

/-! # Integer-level specification of the `dim-3` centred-mod image

`prog` mirrors the 74-instruction RV64IM image exactly, one `let` per register
write, over `Int` instead of `BitVec 64`.

The image is straight-line and branchless. It builds a virtual `3 × 3` matrix
`M'` from memory — the actual `k × k` basis padded with an identity block,
because every read past the basis buffer lands in the zero-initialised
output/scratch region — computes `d = det M'` by cofactor expansion along row
zero, and returns the centred representative of the first column of `M'` modulo
`d`, rescuing the degenerate all-zero representative with `(|d|, 0, 0)`.

There is **no** fallback blend to the raw basis column: the two bounds

* `|2 wᵢ| ≤ a`  (the centring window), and
* `|wᵢ| ≤ 131071`  (because `Int.tmod` never grows its dividend),

already straddle every `a ≥ 1` at `γ = 3548`, which `Short.lean` makes exact.

Every intermediate of the real run stays below `2 ^ 55` in magnitude, so the
machine proof may transport each step across `BitVec.toInt` without wrapping and
land on these equations.

The constants `2` and `3` appear as `0 + 2` and `0 + 3` because the image
materialises them with `addi rd, x0, imm`, and `x0`'s snapshot is literally `0`.
-/

namespace HermiteSVP.Spec

/-! ## Primitive blocks -/

/-- Net correction produced by the image's two `slt` comparisons; lies in `{-1, 0, 1}`.
`0 - a` is the register the image actually holds (`sub rd, x0, rs`). -/
def sel (a r : Int) : Int :=
  (if a < r + r then (1 : Int) else 0) - (if r + r < 0 - a then (1 : Int) else 0)

/-- Centred representative of `r` modulo `a`, as computed by `r - a * sel a r`. -/
def cen (a r : Int) : Int := r - a * sel a r

/-- Absolute value exactly as the image computes it: `d - d * (2 * [d < 0])`.
Using `slt`/`add`/`mul`/`sub` rather than `srai`/`xor` keeps the machine-level
transport inside plain integer arithmetic, where `BitVec.ofInt 64` is a ring hom. -/
def absArith (d : Int) : Int :=
  d - d * ((if d < 0 then (1 : Int) else 0) + (if d < 0 then (1 : Int) else 0))

theorem absArith_eq (d : Int) : absArith d = |d| := by
  unfold absArith
  by_cases h : d < 0
  · rw [if_pos h, abs_of_neg h]; ring
  · rw [if_neg h, abs_of_nonneg (not_lt.mp h)]; ring

/-- Cofactor expansion along row zero, in the image's exact multiply/add order. -/
def det3 (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) : Int :=
  m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20)
    + m02 * (m10 * m21 - m11 * m20)

/-! ## The three stored output words -/

/-- Given the determinant and the first column, the three words the image stores.
`a` is `|d|`, `w` is the column reduced coordinatewise into the centring window,
and `z` rescues the degenerate `w = 0` case with `(a, 0, 0)`. -/
def out (d c0 c1 c2 : Int) : Int × Int × Int :=
  let a  := absArith d
  let w0 := cen a (Int.tmod c0 d)
  let w1 := cen a (Int.tmod c1 d)
  let w2 := cen a (Int.tmod c2 d)
  let z  : Int := if (w0 = 0 ∧ w1 = 0) ∧ w2 = 0 then 1 else 0
  (w0 + a * z, w1, w2)

/-- The whole image as a function of the dimension word and the nine loaded
words, register write by register write. -/
def prog (kk m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) : Int × Int × Int :=
  let c2  : Int := 0 + 2
  let c3  : Int := 0 + 3
  let n1  : Int := if kk < c2 then 1 else 0
  let n2  : Int := if kk < c3 then 1 else 0
  let in2 : Int := if c2 < kk then 1 else 0
  let p02 := m02 * in2
  let p11 := m11 + n1
  let p22 := m22 + n2
  let cA  := p11 * p22 - m12 * m21
  let cB  := m10 * p22 - m12 * m20
  let cC  := m10 * m21 - p11 * m20
  let d   := m00 * cA - m01 * cB + p02 * cC
  out d m00 m10 m20

/-- `prog` really is `out` of the identity-padded determinant. -/
theorem prog_eq_out (kk m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) :
    prog kk m00 m01 m02 m10 m11 m12 m20 m21 m22 =
      out (det3 m00 m01 (m02 * (if (2 : Int) < kk then 1 else 0))
            m10 (m11 + if kk < (2 : Int) then 1 else 0) m12
            m20 m21 (m22 + if kk < (3 : Int) then 1 else 0))
        m00 m10 m20 := by
  simp only [prog, det3]
  norm_num

/-! ## Reduction of the identity padding at each covered dimension -/

/-- At `k = 1` only `m00` is a basis entry; the padded determinant is that entry
and the padded first column is `(b₀₀, 0, 0)`. -/
theorem prog_one (b00 : Int) : prog 1 b00 0 0 0 0 0 0 0 0 = out b00 b00 0 0 := by
  rw [prog_eq_out]
  norm_num [det3]

/-- At `k = 2` the row stride is `16`, so the third slot of row zero aliases
`B₁₀`; the mask `m02 * [3 ≤ k]` clears it and the padded determinant is `det B`.
The padded first column is `(b₀₀, b₁₀, 0)`. -/
theorem prog_two (b00 b01 b10 b11 : Int) :
    prog 2 b00 b01 b10 b10 b11 0 0 0 0 = out (b00 * b11 - b01 * b10) b00 b10 0 := by
  rw [prog_eq_out]
  norm_num [det3]

/-- At `k = 3` the virtual matrix is the basis itself. -/
theorem prog_three (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) :
    prog 3 m00 m01 m02 m10 m11 m12 m20 m21 m22 =
      out (det3 m00 m01 m02 m10 m11 m12 m20 m21 m22) m00 m10 m20 := by
  rw [prog_eq_out]
  norm_num

end HermiteSVP.Spec
