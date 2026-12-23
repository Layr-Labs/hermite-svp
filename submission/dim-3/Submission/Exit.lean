import Submission.Prologue

/-!
# From the exit condition to the certified bound

The scan leaves a basis in which no admissible `±1` combination of two other
columns shortens a column. Here that is turned into the integer Hermite
inequality of `Greedy.lean`, with the determinant and the lattice relation
carried along unchanged.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace HermiteSVP.Greedy

open Riscv RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.Starter HermiteSVP.GreedyBits

/-- Determinant of the leading `k × k` block, written out for `k ≤ 3`. -/
def detK : (Nat → Nat → Int) → Nat → Int
  | _, 0 => 1
  | M, 1 => M 0 0
  | M, 2 => M 0 0 * M 1 1 - M 0 1 * M 1 0
  | M, 3 => M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)
      - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0)
      + M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)
  | _, _ => 0

/-- A column operation that adds multiples of two other columns leaves the
determinant alone, `s = t` included. -/
theorem detK_commit {M : Nat → Nat → Int} {i j : Int} {k r s t : Nat}
    (hk0 : 0 < k) (hk : k ≤ 3) (hr : r < k) (hs : s < k) (ht : t < k)
    (hsr : s ≠ r) (htr : t ≠ r) :
    detK (commitM M i j r s t) k = detK M k := by
  interval_cases k
  · omega
  · interval_cases r <;> interval_cases s <;> interval_cases t <;>
      first
        | omega
        | (simp only [detK, commitM, comb]; norm_num; ring)
  · interval_cases r <;> interval_cases s <;> interval_cases t <;>
      first
        | omega
        | (simp only [detK, commitM, comb]; norm_num; ring)

/-- Inner product of two columns in dimension three. -/
def dot3 (M : Nat → Nat → Int) (c d : Nat) : Int :=
  M 0 c * M 0 d + M 1 c * M 1 d + M 2 c * M 2 d

theorem dot3_comm (M : Nat → Nat → Int) (c d : Nat) : dot3 M c d = dot3 M d c := by
  simp only [dot3]; ring

theorem colNorm_three (M : Nat → Nat → Int) (c : Nat) : colNorm M c 3 = dot3 M c c := by
  simp only [colNorm, dot3]; ring

theorem normAcc_expand (M : Nat → Nat → Int) (i j : Int) (r s t : Nat) :
    normAcc M i j r s t 3 = colNorm M r 3 + i ^ 2 * colNorm M s 3 + j ^ 2 * colNorm M t 3
      + 2 * i * dot3 M r s + 2 * j * dot3 M r t + 2 * i * j * dot3 M s t := by
  simp only [normAcc, colNorm, comb, dot3]; ring

/-- The Gram determinant of three columns is the squared determinant. -/
theorem gram_three {M : Nat → Nat → Int} {x y w : Nat}
    (hx : x < 3) (hy : y < 3) (hw : w < 3) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    colNorm M w 3 * (colNorm M x 3 * colNorm M y 3 - dot3 M x y ^ 2)
        - (colNorm M y 3 * dot3 M x w ^ 2
          - 2 * dot3 M x y * dot3 M x w * dot3 M y w
          + colNorm M x 3 * dot3 M y w ^ 2)
      = detK M 3 ^ 2 := by
  interval_cases x <;> interval_cases y <;> interval_cases w <;>
    first
      | omega
      | (simp only [colNorm, dot3, detK]; ring)

/-- The exit condition in dimension three gives the integer Hermite inequality. -/
theorem chain_core {M : Nat → Nat → Int} {x y w : Nat}
    (hx : x < 3) (hy : y < 3) (hw : w < 3) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (h1 : colNorm M x 3 ≤ colNorm M y 3) (h2 : colNorm M y 3 ≤ colNorm M w 3)
    (hpos : 0 < colNorm M x 3)
    (hno : ∀ r s t : Nat, r < 3 → s < 3 → t < 3 → s ≠ r → t ≠ r →
      ∀ i j : Int, -1 ≤ i → i ≤ 1 → -1 ≤ j → j ≤ 1 →
        colNorm M r 3 ≤ normAcc M i j r s t 3) :
    27 * colNorm M x 3 ^ 3 ≤ 64 * detK M 3 ^ 2 := by
  -- the two pair conditions
  have hpair : ∀ i : Int, -1 ≤ i → i ≤ 1 →
      0 ≤ i ^ 2 * colNorm M x 3 + 2 * i * dot3 M x y := by
    intro i hi1 hi2
    have := hno y x x hy hx hx hxy hxy i 0
      hi1 hi2 (by norm_num) (by norm_num)
    rw [normAcc_expand] at this
    rw [dot3_comm M x y]
    nlinarith [this]
  have hg1 : 2 * dot3 M x y ≤ colNorm M x 3 := by
    have := hpair (-1) (by norm_num) (by norm_num); nlinarith [this]
  have hg2 : -colNorm M x 3 ≤ 2 * dot3 M x y := by
    have := hpair 1 (by norm_num) (by norm_num); nlinarith [this]
  -- the box condition on the third column
  have hbox : ∀ i j : Int, -1 ≤ i → i ≤ 1 → -1 ≤ j → j ≤ 1 →
      0 ≤ 2 * (i * dot3 M x w + j * dot3 M y w) + i ^ 2 * colNorm M x 3
        + j ^ 2 * colNorm M y 3 + 2 * i * j * dot3 M x y := by
    intro i j hi1 hi2 hj1 hj2
    have := hno w x y hw hx hy hxw hyw i j hi1 hi2 hj1 hj2
    rw [normAcc_expand] at this
    rw [dot3_comm M x w, dot3_comm M y w]
    nlinarith [this]
  rw [← gram_three hx hy hw hxy hxw hyw]
  exact hermite_chain _ _ _ _ _ _ hpos h1 h2 hg1 hg2
    (pi_bound _ _ _ _ _ hpos h1 hg1 hg2 hbox)

/-- Dimension three, with the shortest column named. -/
theorem exit_min_three {M : Nat → Nat → Int} {x : Nat} (hx : x < 3)
    (hmin : ∀ c, c < 3 → colNorm M x 3 ≤ colNorm M c 3) (hpos : 0 < colNorm M x 3)
    (hno : ∀ r s t : Nat, r < 3 → s < 3 → t < 3 → s ≠ r → t ≠ r →
      ∀ i j : Int, -1 ≤ i → i ≤ 1 → -1 ≤ j → j ≤ 1 →
        colNorm M r 3 ≤ normAcc M i j r s t 3) :
    27 * colNorm M x 3 ^ 3 ≤ 64 * detK M 3 ^ 2 := by
  have main : ∀ y w : Nat, y < 3 → w < 3 → x ≠ y → x ≠ w → y ≠ w →
      colNorm M y 3 ≤ colNorm M w 3 → 27 * colNorm M x 3 ^ 3 ≤ 64 * detK M 3 ^ 2 :=
    fun y w hy hw hxy hxw hyw h2 =>
      chain_core hx hy hw hxy hxw hyw (hmin y hy) h2 hpos hno
  have hx3 : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx3 with rfl | rfl | rfl
  · rcases le_total (colNorm M 1 3) (colNorm M 2 3) with h | h
    · exact main 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) h
    · exact main 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) h
  · rcases le_total (colNorm M 0 3) (colNorm M 2 3) with h | h
    · exact main 0 2 (by omega) (by omega) (by omega) (by omega) (by omega) h
    · exact main 2 0 (by omega) (by omega) (by omega) (by omega) (by omega) h
  · rcases le_total (colNorm M 0 3) (colNorm M 1 3) with h | h
    · exact main 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) h
    · exact main 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) h

/-! ## Dimension two -/

def dot2 (M : Nat → Nat → Int) (c d : Nat) : Int := M 0 c * M 0 d + M 1 c * M 1 d

theorem dot2_comm (M : Nat → Nat → Int) (c d : Nat) : dot2 M c d = dot2 M d c := by
  simp only [dot2]; ring

theorem normAcc_expand_two (M : Nat → Nat → Int) (i j : Int) (r s t : Nat) :
    normAcc M i j r s t 2 = colNorm M r 2 + i ^ 2 * colNorm M s 2 + j ^ 2 * colNorm M t 2
      + 2 * i * dot2 M r s + 2 * j * dot2 M r t + 2 * i * j * dot2 M s t := by
  simp only [normAcc, colNorm, comb, dot2]; ring

theorem gram_two {M : Nat → Nat → Int} {x y : Nat}
    (hx : x < 2) (hy : y < 2) (hxy : x ≠ y) :
    colNorm M x 2 * colNorm M y 2 - dot2 M x y ^ 2 = detK M 2 ^ 2 := by
  interval_cases x <;> interval_cases y <;>
    first
      | omega
      | (simp only [colNorm, dot2, detK]; ring)

/-- Dimension two: the exit state is Lagrange reduced. -/
theorem exit_min_two {M : Nat → Nat → Int} {x : Nat} (hx : x < 2)
    (hmin : ∀ c, c < 2 → colNorm M x 2 ≤ colNorm M c 2) (hpos : 0 < colNorm M x 2)
    (hno : ∀ r s t : Nat, r < 2 → s < 2 → t < 2 → s ≠ r → t ≠ r →
      ∀ i j : Int, -1 ≤ i → i ≤ 1 → -1 ≤ j → j ≤ 1 →
        colNorm M r 2 ≤ normAcc M i j r s t 2) :
    3 * colNorm M x 2 ^ 2 ≤ 4 * detK M 2 ^ 2 := by
  have main : ∀ y : Nat, y < 2 → x ≠ y → 3 * colNorm M x 2 ^ 2 ≤ 4 * detK M 2 ^ 2 := by
    intro y hy hxy
    have hpair : ∀ i : Int, -1 ≤ i → i ≤ 1 →
        0 ≤ i ^ 2 * colNorm M x 2 + 2 * i * dot2 M x y := by
      intro i hi1 hi2
      have := hno y x x hy hx hx hxy hxy i 0 hi1 hi2 (by norm_num) (by norm_num)
      rw [normAcc_expand_two] at this
      rw [dot2_comm M x y]
      nlinarith [this]
    have hg1 : 2 * dot2 M x y ≤ colNorm M x 2 := by
      have := hpair (-1) (by norm_num) (by norm_num); nlinarith [this]
    have hg2 : -colNorm M x 2 ≤ 2 * dot2 M x y := by
      have := hpair 1 (by norm_num) (by norm_num); nlinarith [this]
    rw [← gram_two hx hy hxy]
    exact lagrange_chain _ _ _ hpos (hmin y hy) hg1 hg2
  have hx2 : x = 0 ∨ x = 1 := by omega
  rcases hx2 with rfl | rfl
  · exact main 1 (by omega) (by omega)
  · exact main 0 (by omega) (by omega)

/-! ## Dimension one -/

theorem exit_one (M : Nat → Nat → Int) : colNorm M 0 1 = detK M 1 ^ 2 := by
  simp only [colNorm, detK]; ring

/-! ## Lattice membership

Every column stays an integer combination of the original basis: the same
column operation is applied to the coefficient matrix. -/

/-- `M` is the original basis times the integer matrix `X`. -/
def Rel {k : Nat} (basis : Basis k) (M X : Nat → Nat → Int) : Prop :=
  ∀ m c, m < k → c < k → M m c = ∑ l : Fin k, basisM basis m (l : Nat) * X (l : Nat) c

def idX : Nat → Nat → Int := fun l c => if l = c then 1 else 0

theorem rel_init {k : Nat} (basis : Basis k) : Rel basis (basisM basis) idX := by
  intro m c hm hc
  rw [Finset.sum_eq_single (⟨c, hc⟩ : Fin k)]
  · simp [idX]
  · intro l _ hne
    have : (l : Nat) ≠ c := fun h => hne (Fin.ext h)
    simp [idX, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem rel_commit {k : Nat} {basis : Basis k} {M X : Nat → Nat → Int}
    (hrel : Rel basis M X) (i j : Int) {r s t : Nat}
    (hr : r < k) (hs : s < k) (ht : t < k) :
    Rel basis (commitM M i j r s t) (commitM X i j r s t) := by
  intro m c hm hc
  by_cases hcr : c = r
  · subst hcr
    simp only [commitM, comb, eq_self_iff_true, if_true]
    rw [hrel m c hm hc, hrel m s hm hs, hrel m t hm ht, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  · simp only [commitM, if_neg hcr]
    exact hrel m c hm hc

/-- The chosen column is a lattice vector. -/
theorem inLattice_of_rel {k : Nat} {basis : Basis k} {M X : Nat → Nat → Int}
    (hrel : Rel basis M X) {b : Nat} (hb : b < k) :
    InLattice basis (fun m : Fin k => M (m : Nat) b) := by
  refine ⟨fun l : Fin k => X (l : Nat) b, ?_⟩
  intro m
  dsimp only
  rw [hrel (m : Nat) b m.isLt hb]
  exact Finset.sum_congr rfl (fun l _ => by rw [basisM_eq basis m.isLt l.isLt])

end HermiteSVP.Greedy
