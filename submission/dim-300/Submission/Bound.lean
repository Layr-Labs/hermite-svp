import Mathlib

set_option exponentiation.threshold 1024

/-! Integer bounds for the fixed four-dimensional exact LLL implementation.
The arithmetic lemmas below use the same nearest-quotient and fraction-free
updates as the pinned Hex core. The state adapter and invariant induction are
added separately below; none of these local lemmas alone asserts termination
or correctness of a machine program. -/

namespace HermiteSVP.LLLBounds

/-- Every initial row has squared norm strictly below this bound. -/
def A : Int := 2 ^ 36
/-- Coarse coordinate bound for an outer-loop row of squared norm at most `2*A`. -/
def coordinateLimit : Int := 2 ^ 19
/-- Initial absolute Gram–Schmidt coefficient bound at an outer-loop boundary. -/
def coefficientLimit : Int := 2 * A ^ 2

private theorem A_pos : 0 < A := by norm_num [A]
private theorem A_one : 1 ≤ A := by norm_num [A]
private theorem coordinateLimit_pos : 0 < coordinateLimit := by norm_num [coordinateLimit]
private theorem coefficientLimit_pos : 0 < coefficientLimit := by
  norm_num [coefficientLimit, A]

/-- Bounds on the positive leading Gram determinants, stated without division. -/
structure GramGrowth (n : Nat) (d : Nat → Int) : Prop where
  first : d 0 = 1
  positive : ∀ i ≤ n, 0 < d i
  growth : ∀ i < n, d (i+1) ≤ A * d i

theorem GramGrowth.power {n : Nat} {d : Nat → Int} (h : GramGrowth n d)
    (j : Nat) (hj : j ≤ n) : d j ≤ A ^ j := by
  induction j with
  | zero => simpa [h.first]
  | succ j ih =>
    have lower : j ≤ n := by omega
    calc
      d (j+1) ≤ A * d j := h.growth j (by omega)
      _ ≤ A * A^j := mul_le_mul_of_nonneg_left (ih lower) A_pos.le
      _ = A^(j+1) := by ring

/-- The only changed Gram determinant after a Lovász swap remains compatible
with all neighboring norm-ratio bounds. Exact numerator division is explicit. -/
theorem GramGrowth.swap {n k : Nat} {d : Nat → Int} (h : GramGrowth n d)
    (hk : 0 < k) (hkn : k < n) (next pivot : Int)
    (positive : 0 < next) (decreases : next ≤ d k)
    (exactDivision : next * d k = d (k+1) * d (k-1) + pivot^2) :
    GramGrowth n (fun i => if i = k then next else d i) := by
  constructor
  · simpa [show 0 ≠ k by omega] using h.first
  · intro i hi
    split
    · exact positive
    · exact h.positive i hi
  · intro i hi
    by_cases current : i = k
    · subst i
      simp only [ite_true, show k+1 ≠ k by omega, ite_false]
      have previous := h.growth (k-1) (by omega)
      rw [show k-1+1 = k by omega] at previous
      have prevPositive := h.positive (k-1) (by omega)
      have productBound := mul_le_mul_of_nonneg_left previous positive.le
      have product : d (k+1) * d (k-1) ≤ (A * next) * d (k-1) := by
        nlinarith [sq_nonneg pivot]
      exact (mul_le_mul_iff_left₀ prevPositive).mp product
    · by_cases upper : i+1 = k
      · simp only [upper, ite_true, current, ite_false]
        exact decreases.trans (by simpa only [upper] using h.growth i hi)
      · simpa only [current, upper, ite_false] using h.growth i hi

/-- Mathematical nearest-integer quotient; the executable core's positive
floor-division denominator will be related to this expression by the adapter. -/
def nearest (z d : Int) : Int := (2*z+d) / (2*d)

theorem nearest_abs_le {z d M : Int} (positive : 0 < d) (bound : |z| ≤ M*d) :
    |nearest z d| ≤ M := by
  have limits := abs_le.mp bound
  have denom : 0 < 2*d := by omega
  rw [abs_le]
  constructor
  · unfold nearest
    apply (Int.le_ediv_iff_mul_le denom).mpr
    nlinarith
  · unfold nearest
    apply (Int.ediv_le_iff_le_mul denom).mpr
    nlinarith

theorem nearest_centered {z d : Int} (positive : 0 < d) :
    2 * |z - nearest z d * d| ≤ d := by
  have denom : 0 < 2*d := by omega
  have lower := Int.ediv_mul_le (2*z+d) (ne_of_gt denom)
  have upper : 2*z+d < (nearest z d + 1)*(2*d) := by
    apply (Int.ediv_lt_iff_lt_mul denom).mp
    change nearest z d < nearest z d + 1
    omega
  change nearest z d * (2*d) ≤ 2*z+d at lower
  by_cases sign : 0 ≤ z - nearest z d * d
  · rw [abs_of_nonneg sign]
    nlinarith
  · rw [abs_of_neg (by omega)]
    nlinarith

/-- A descending size reduction at most doubles a common coefficient bound,
because every earlier prior row is already size-reduced. -/
theorem coefficient_update {z v q d M : Int} (nonnegative : 0 ≤ M)
    (target : |z| ≤ M*d) (prior : 2*|v| ≤ d) (quotient : |q| ≤ M) :
    |z-q*v| ≤ (2*M)*d := by
  have dNonneg : 0 ≤ d := le_trans (by positivity) prior
  have product := mul_le_mul_of_nonneg_right quotient (abs_nonneg v)
  have weighted := mul_le_mul_of_nonneg_left prior nonnegative
  have triangle := abs_sub z (q*v)
  rw [abs_mul] at triangle
  nlinarith

/-- The same quotient bound controls every in-place integer basis update. -/
theorem coordinate_update {z v q M L : Int} (nonnegative : 0 ≤ M)
    (target : |z| ≤ M*L) (prior : |v| ≤ L) (quotient : |q| ≤ M) :
    |z-q*v| ≤ (2*M)*L := by
  have product := mul_le_mul quotient prior (abs_nonneg v) nonnegative
  have triangle := abs_sub z (q*v)
  rw [abs_mul] at triangle
  nlinarith

theorem coordinate_from_norm {x normSq : Int} (coordinate : x^2 ≤ normSq)
    (bounded : normSq ≤ 2*A) : |x| < coordinateLimit := by
  have square : |x|^2 = x^2 := sq_abs x
  have nonnegative := abs_nonneg x
  norm_num only [A, coordinateLimit, show (2 : Int)^36 = 68719476736 from rfl,
    show (2 : Int)^19 = 524288 from rfl] at bounded ⊢
  nlinarith

/-- The common coefficient bound after `j` descending size-reduction updates. -/
def stageLimit (j : Nat) : Int := 2 ^ j * coefficientLimit

theorem stageLimit_positive (j : Nat) : 0 < stageLimit j := by
  unfold stageLimit
  exact mul_pos (pow_pos (by decide : (0 : Int) < 2) j) coefficientLimit_pos

theorem stageLimit_succ (j : Nat) : stageLimit (j+1) = 2*stageLimit j := by
  unfold stageLimit
  ring

theorem stageLimit_le {j : Nat} (steps : j ≤ 3) : stageLimit j ≤ 16*A^2 := by
  interval_cases j <;> norm_num [stageLimit, coefficientLimit, A]

/-- Cauchy's projection inequality plus positive integral Gram determinants
provides the initial common coefficient bound used during size reduction. -/
theorem coefficient_at_boundary {z rowNorm dj dj1 : Int}
    (rowNonnegative : 0 ≤ rowNorm) (rowBound : rowNorm ≤ 2*A)
    (djPositive : 0 < dj) (djBound : dj ≤ A^3) (dj1Positive : 0 < dj1)
    (projection : z^2 ≤ rowNorm*dj*dj1) : |z| ≤ coefficientLimit*dj1 := by
  have smallProduct : rowNorm*dj ≤ (2*A)*(A^3) :=
    mul_le_mul rowBound djBound djPositive.le (mul_nonneg (by decide) A_pos.le)
  have scaled := mul_le_mul_of_nonneg_right smallProduct dj1Positive.le
  have zBound : z^2 ≤ (2*A^4)*dj1 := by nlinarith
  have one : 1 ≤ dj1 := by omega
  have absolute : |z|^2 = z^2 := sq_abs z
  have sign := abs_nonneg z
  norm_num only [A, coefficientLimit] at zBound ⊢
  nlinarith

theorem coefficient_storage {j : Nat} {z d : Int} (steps : j ≤ 3)
    (positive : 0 < d) (detBound : d ≤ A^4) (bound : |z| ≤ stageLimit j*d) :
    |z| < (2 : Int)^221 := by
  have sizes := stageLimit_le steps
  have product := mul_le_mul sizes detBound positive.le (by positivity : 0 ≤ 16*A^2)
  have result : |z| ≤ 16*A^6 := by nlinarith
  exact lt_of_le_of_lt result (by norm_num [A])

theorem quotient_storage {j : Nat} {q : Int} (steps : j ≤ 3)
    (bound : |q| ≤ stageLimit j) : |q| < (2 : Int)^77 := by
  have sizes := stageLimit_le steps
  exact lt_of_le_of_lt (bound.trans sizes) (by norm_num [A])

theorem coordinate_storage {j : Nat} {x : Int} (steps : j ≤ 3)
    (bound : |x| ≤ stageLimit j*coordinateLimit) : |x| < (2 : Int)^96 := by
  have sizes := stageLimit_le steps
  have product := mul_le_mul_of_nonneg_right sizes coordinateLimit_pos.le
  exact lt_of_le_of_lt (bound.trans product) (by norm_num [A, coordinateLimit])

/-- Products of stored fraction-free coefficients, their signed sums, and the
small integer Lovász scaling all fit in the eight-word temporary buffer. -/
theorem product_sum_storage {a b c d : Int}
    (ha : |a| < (2 : Int)^221) (hb : |b| < (2 : Int)^221)
    (hc : |c| < (2 : Int)^221) (hd : |d| < (2 : Int)^221) :
    |a*b+c*d| < (2 : Int)^443 ∧ |a*b-c*d| < (2 : Int)^443 := by
  have ab : |a*b| < (2 : Int)^442 := by
    rw [abs_mul]
    have product := mul_lt_mul_of_nonneg_of_pos ha hb (abs_nonneg _) (by positivity)
    norm_num at product ⊢
    nlinarith [abs_nonneg a]
  have cd : |c*d| < (2 : Int)^442 := by
    rw [abs_mul]
    have product := mul_lt_mul_of_nonneg_of_pos hc hd (abs_nonneg _) (by positivity)
    norm_num at product ⊢
    nlinarith [abs_nonneg c]
  norm_num at ab cd ⊢
  constructor
  · have triangle := abs_add_le (a*b) (c*d)
    simp only [abs_mul] at triangle
    nlinarith
  · have triangle := abs_sub (a*b) (c*d)
    simp only [abs_mul] at triangle
    nlinarith

theorem scaled_temporary_storage {x : Int} (bound : |x| < (2 : Int)^443) :
    |4*x| < (2 : Int)^445 := by
  rw [abs_mul]
  norm_num only [abs_of_pos (by decide : (0 : Int) < 4)]
  norm_num at bound ⊢
  omega

private theorem abs_product_bound {a b X Y : Int} (ha : |a| ≤ X) (hb : |b| ≤ Y) :
    |a*b| ≤ X*Y := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem abs_quotient_le (a b : Int) : |a/b| ≤ |a| := by
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_ediv_le_natAbs a b

/-- First nontrivial Schur sigma update. These bounds deliberately use only
integer division's magnitude bound, independently of exact-divisibility. -/
theorem schur_sigma_one {pivot sigma x y previous : Int}
    (hp : |pivot| ≤ 2*A^2) (hs : |sigma| ≤ A^2)
    (hx : |x| ≤ 2*A^2) (hy : |y| ≤ 2*A^2) :
    |(pivot*sigma+x*y)/previous| ≤ 6*A^4 := by
  calc
    |(pivot*sigma+x*y)/previous| ≤ |pivot*sigma+x*y| := abs_quotient_le _ _
    _ ≤ |pivot*sigma|+|x*y| := abs_add_le _ _
    _ ≤ (2*A^2)*(A^2)+(2*A^2)*(2*A^2) :=
      add_le_add (abs_product_bound hp hs) (abs_product_bound hx hy)
    _ = 6*A^4 := by ring

/-- The last sigma update in dimension four uses only multiplicands below147
bits, even though its result needs a wider temporary slot. -/
theorem schur_sigma_two {pivot sigma x y previous : Int}
    (hp : |pivot| ≤ 8*A^4) (hs : |sigma| ≤ 6*A^4)
    (hx : |x| ≤ 8*A^4) (hy : |y| ≤ 8*A^4) :
    |(pivot*sigma+x*y)/previous| ≤ 112*A^8 := by
  calc
    |(pivot*sigma+x*y)/previous| ≤ |pivot*sigma+x*y| := abs_quotient_le _ _
    _ ≤ |pivot*sigma|+|x*y| := abs_add_le _ _
    _ ≤ (8*A^4)*(6*A^4)+(8*A^4)*(8*A^4) :=
      add_le_add (abs_product_bound hp hs) (abs_product_bound hx hy)
    _ = 112*A^8 := by ring

theorem schur_entry_one {pivot gram sigma : Int}
    (hp : |pivot| ≤ A) (hg : |gram| ≤ A) (hs : |sigma| ≤ A^2) :
    |pivot*gram-sigma| ≤ 2*A^2 := by
  have triangle := abs_sub (pivot*gram) sigma
  have product := abs_product_bound hp hg
  nlinarith

theorem schur_entry_two {pivot gram sigma : Int}
    (hp : |pivot| ≤ 2*A^2) (hg : |gram| ≤ A) (hs : |sigma| ≤ 6*A^4) :
    |pivot*gram-sigma| ≤ 8*A^4 := by
  have triangle := abs_sub (pivot*gram) sigma
  have product := abs_product_bound hp hg
  have constants : (2*A^2)*A+6*A^4 ≤ 8*A^4 := by norm_num [A]
  omega

theorem schur_entry_three {pivot gram sigma : Int}
    (hp : |pivot| ≤ 8*A^4) (hg : |gram| ≤ A) (hs : |sigma| ≤ 112*A^8) :
    |pivot*gram-sigma| ≤ 128*A^8 := by
  have triangle := abs_sub (pivot*gram) sigma
  have product := abs_product_bound hp hg
  have constants : (8*A^4)*A+112*A^8 ≤ 128*A^8 := by norm_num [A]
  omega

theorem schur_multiplicand_bits {x : Int} (bound : |x| ≤ 8*A^4) :
    |x| < (2 : Int)^148 :=
  lt_of_le_of_lt bound (by norm_num [A])

theorem schur_final_bits {x : Int} (bound : |x| ≤ 128*A^8) :
    |x| < (2 : Int)^296 :=
  lt_of_le_of_lt bound (by norm_num [A])

end HermiteSVP.LLLBounds
