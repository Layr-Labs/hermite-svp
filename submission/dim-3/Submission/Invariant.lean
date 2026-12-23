import Submission.Step

/-!
# Arithmetic of the scan invariant

Three quantities travel with the working basis: the squared column lengths
`colNorm`, their sum `pot` (the potential that every commit strictly decreases),
and the candidate `normAcc`. All are integers, and the bounds here are what let
the machine's signed comparisons be read as comparisons of integers.
-/

set_option maxHeartbeats 1000000

namespace HermiteSVP.Greedy

/-- `Σ_{c < n} ‖b_c‖²` over the first `n` columns, each of height `k`. -/
def pot (M : Nat → Nat → Int) (k : Nat) : Nat → Int
  | 0 => 0
  | c + 1 => pot M k c + colNorm M c k

theorem colNorm_nonneg (M : Nat → Nat → Int) (c : Nat) :
    ∀ n, 0 ≤ colNorm M c n
  | 0 => le_refl 0
  | n + 1 => by
    have := colNorm_nonneg M c n
    have h : 0 ≤ M n c * M n c := mul_self_nonneg _
    simp only [colNorm]
    omega

theorem normAcc_nonneg (M : Nat → Nat → Int) (i j : Int) (r s t : Nat) :
    ∀ n, 0 ≤ normAcc M i j r s t n
  | 0 => le_refl 0
  | n + 1 => by
    have := normAcc_nonneg M i j r s t n
    have h : 0 ≤ comb M i j r s t n * comb M i j r s t n := mul_self_nonneg _
    simp only [normAcc]
    omega

theorem pot_nonneg (M : Nat → Nat → Int) (k : Nat) : ∀ n, 0 ≤ pot M k n
  | 0 => le_refl 0
  | n + 1 => by
    have := pot_nonneg M k n
    have := colNorm_nonneg M n k
    simp only [pot]
    omega

/-- A `±1` combination of three columns is at most three times as long as the
sum of their squared lengths. -/
theorem normAcc_le (M : Nat → Nat → Int) {i j : Int}
    (hi1 : -1 ≤ i) (hi2 : i ≤ 1) (hj1 : -1 ≤ j) (hj2 : j ≤ 1) (r s t : Nat) :
    ∀ n, normAcc M i j r s t n
      ≤ 3 * (colNorm M r n + colNorm M s n + colNorm M t n)
  | 0 => by simp [normAcc, colNorm]
  | n + 1 => by
    have ih := normAcc_le M hi1 hi2 hj1 hj2 r s t n
    have hstep : comb M i j r s t n * comb M i j r s t n
        ≤ 3 * (M n r * M n r + M n s * M n s + M n t * M n t) := by
      simp only [comb]
      nlinarith [sq_nonneg (M n r - M n s * i), sq_nonneg (M n r - M n t * j),
        sq_nonneg (M n s * i - M n t * j), sq_nonneg (M n s), sq_nonneg (M n t),
        mul_self_nonneg (M n s), mul_self_nonneg (M n t),
        mul_nonneg (sub_nonneg.2 hi2) (sub_nonneg.2 (neg_le_iff_add_nonneg.1 hi1)),
        mul_nonneg (sub_nonneg.2 hj2) (sub_nonneg.2 (neg_le_iff_add_nonneg.1 hj1))]
    simp only [normAcc, colNorm]
    linarith

theorem colNorm_commit_self (M : Nat → Nat → Int) (i j : Int) (r s t : Nat) :
    ∀ n, colNorm (commitM M i j r s t) r n = normAcc M i j r s t n
  | 0 => rfl
  | n + 1 => by
    simp only [colNorm, normAcc, colNorm_commit_self M i j r s t n, commitM]
    simp

theorem colNorm_commit_other (M : Nat → Nat → Int) (i j : Int) (r s t c : Nat)
    (hc : c ≠ r) : ∀ n, colNorm (commitM M i j r s t) c n = colNorm M c n
  | 0 => rfl
  | n + 1 => by
    simp only [colNorm, colNorm_commit_other M i j r s t c hc n, commitM, if_neg hc]

/-- Away from column `r` the potential is unchanged. -/
theorem pot_commit_of_le (M : Nat → Nat → Int) (i j : Int) (r s t k : Nat) :
    ∀ n, n ≤ r → pot (commitM M i j r s t) k n = pot M k n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [pot, pot_commit_of_le M i j r s t k n (by omega),
      colNorm_commit_other M i j r s t n (by omega) k]

theorem pot_commit_shift (M : Nat → Nat → Int) (i j : Int) (r s t k : Nat) :
    ∀ n, r < n → pot (commitM M i j r s t) k n - pot M k n
      = normAcc M i j r s t k - colNorm M r k
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    rcases Nat.lt_or_ge r n with hr | hr
    · have ih := pot_commit_shift M i j r s t k n hr
      simp only [pot, colNorm_commit_other M i j r s t n (by omega) k]
      omega
    · have hrn : r = n := by omega
      subst hrn
      simp only [pot, pot_commit_of_le M i j r s t k r (le_refl r),
        colNorm_commit_self M i j r s t k]
      omega

/-- The potential strictly decreases when a shorter combination is committed. -/
theorem pot_commit_lt (M : Nat → Nat → Int) (i j : Int) (r s t k : Nat) (hr : r < k)
    (himp : normAcc M i j r s t k < colNorm M r k) :
    pot (commitM M i j r s t) k k < pot M k k := by
  have := pot_commit_shift M i j r s t k k hr
  omega

end HermiteSVP.Greedy
