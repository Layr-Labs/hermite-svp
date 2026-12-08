import Submission.ReduceChoice

namespace HermiteSVP.PlanarReduction

/-- A planar integer combination of the current basis vectors. -/
def combo (x y : Point) (i j : Int) : Point := ⟨i*x.x+j*y.x, i*x.y+j*y.y⟩

/-- A shortest vector in a planar basis gives the sharp Hermite discriminant:
 reduce its mate's dot product to at most half its squared norm, then apply the
 two-dimensional Gram identity. -/
theorem reduced_hermite (x y : Point) (hx : 0 < norm2 x)
    (minor : ∀ j : Int, norm2 x ≤ norm2 (combo y x 1 j)) : 3*(norm2 x)^2 ≤ 4*(cross x y)^2 := by
  let c := x.x*y.x+x.y*y.y
  let a := norm2 x
  let k := nearest c a
  let z := combo y x 1 (-k)
  have centered := nearest_error c a (ne_of_gt hx)
  rw [abs_of_pos hx] at centered
  change 2*|c-k*a| ≤ a at centered
  have dz : x.x*z.x+x.y*z.y = c-k*a := by dsimp [z,combo,c,a,norm2]; ring
  have det : cross x z = cross x y := by dsimp [z,combo,cross]; ring
  have gram : a * norm2 z = (c-k*a)^2+(cross x y)^2 := by
    rw [← dz, ← det]; dsimp [a,norm2,cross]; ring
  have sq := pow_le_pow_left₀ (show 0 ≤ 2*|c-k*a| by positivity) centered 2
  rw [mul_pow,sq_abs] at sq
  have shortest : a ≤ norm2 z := minor (-k)
  have lower := mul_le_mul_of_nonneg_left shortest hx.le
  change 3*a^2 ≤ 4*(cross x y)^2
  change a*a ≤ a*norm2 z at lower
  nlinarith only [sq,gram,lower]

end HermiteSVP.PlanarReduction
