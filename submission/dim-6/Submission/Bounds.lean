import Submission.TraceBase

namespace HermiteSVP.RiscvChallenge

 theorem abs_list_sum_le (B : Int) (xs : List Int) (h : ∀ x ∈ xs, |x| ≤ B) :
    |xs.sum| ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha : |a| ≤ B := h a (by simp)
    have hx : ∀ x ∈ xs, |x| ≤ B := by intro x hx; exact h x (by simp [hx])
    have hi := ih hx
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      |a + xs.sum| ≤ |a| + |xs.sum| := abs_add_le _ _
      _ ≤ B + xs.length * B := add_le_add ha hi
      _ = (↑(xs.length + 1) : Int) * B := by push_cast; ring

def entryBound : Int := 262143

theorem entryBound_nonneg : 0 ≤ entryBound := by norm_num [entryBound]

 theorem entry_abs {p k : Nat} (hp : p ≤ 6) (basis : Basis k)
    (input : RiscvDimensionInput p basis) (i j : Fin k) : |basis i j| ≤ entryBound := by
  have he := input.2 i j
  have hb : riscvDimensionEntryBits p ≤ 18 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    have hc : p ⌈/⌉ 4 ≤ 2 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
    omega
  have hn : (basis i j).natAbs ≤ 262143 := by
    have hp2 : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hb
    omega
  rw [entryBound, ← Int.natCast_natAbs]
  exact_mod_cast hn

 theorem abs_prod1 (a0 : Int) (A : Int) (hA : 0 ≤ A) (h0 : |a0| ≤ A) : |a0| ≤ A^1 := by
  simpa using h0

 theorem abs_prod2 (a0 : Int) (a1 : Int) (A : Int) (hA : 0 ≤ A) (h0 : |a0| ≤ A) (h1 : |a1| ≤ A) : |a0*a1| ≤ A^2 := by
  have p1 : |a0*a1| ≤ A^2 := by
    rw [abs_mul]
    calc
      |a0| * |a1| ≤ A^1 * A := mul_le_mul (by simpa using h0) h1 (abs_nonneg _) (by positivity)
      _ = A^2 := by ring
  exact p1

 theorem abs_prod3 (a0 : Int) (a1 : Int) (a2 : Int) (A : Int) (hA : 0 ≤ A) (h0 : |a0| ≤ A) (h1 : |a1| ≤ A) (h2 : |a2| ≤ A) : |a0*a1*a2| ≤ A^3 := by
  have p1 : |a0*a1| ≤ A^2 := by
    rw [abs_mul]
    calc
      |a0| * |a1| ≤ A^1 * A := mul_le_mul (by simpa using h0) h1 (abs_nonneg _) (by positivity)
      _ = A^2 := by ring
  have p2 : |a0*a1*a2| ≤ A^3 := by
    rw [abs_mul]
    calc
      |a0*a1| * |a2| ≤ A^2 * A := mul_le_mul p1 h2 (abs_nonneg _) (by positivity)
      _ = A^3 := by ring
  exact p2

 theorem abs_prod4 (a0 : Int) (a1 : Int) (a2 : Int) (a3 : Int) (A : Int) (hA : 0 ≤ A) (h0 : |a0| ≤ A) (h1 : |a1| ≤ A) (h2 : |a2| ≤ A) (h3 : |a3| ≤ A) : |a0*a1*a2*a3| ≤ A^4 := by
  have p1 : |a0*a1| ≤ A^2 := by
    rw [abs_mul]
    calc
      |a0| * |a1| ≤ A^1 * A := mul_le_mul (by simpa using h0) h1 (abs_nonneg _) (by positivity)
      _ = A^2 := by ring
  have p2 : |a0*a1*a2| ≤ A^3 := by
    rw [abs_mul]
    calc
      |a0*a1| * |a2| ≤ A^2 * A := mul_le_mul p1 h2 (abs_nonneg _) (by positivity)
      _ = A^3 := by ring
  have p3 : |a0*a1*a2*a3| ≤ A^4 := by
    rw [abs_mul]
    calc
      |a0*a1*a2| * |a3| ≤ A^3 * A := mul_le_mul p2 h3 (abs_nonneg _) (by positivity)
      _ = A^4 := by ring
  exact p3

 theorem abs_prod5 (a0 : Int) (a1 : Int) (a2 : Int) (a3 : Int) (a4 : Int) (A : Int) (hA : 0 ≤ A) (h0 : |a0| ≤ A) (h1 : |a1| ≤ A) (h2 : |a2| ≤ A) (h3 : |a3| ≤ A) (h4 : |a4| ≤ A) : |a0*a1*a2*a3*a4| ≤ A^5 := by
  have p1 : |a0*a1| ≤ A^2 := by
    rw [abs_mul]
    calc
      |a0| * |a1| ≤ A^1 * A := mul_le_mul (by simpa using h0) h1 (abs_nonneg _) (by positivity)
      _ = A^2 := by ring
  have p2 : |a0*a1*a2| ≤ A^3 := by
    rw [abs_mul]
    calc
      |a0*a1| * |a2| ≤ A^2 * A := mul_le_mul p1 h2 (abs_nonneg _) (by positivity)
      _ = A^3 := by ring
  have p3 : |a0*a1*a2*a3| ≤ A^4 := by
    rw [abs_mul]
    calc
      |a0*a1*a2| * |a3| ≤ A^3 * A := mul_le_mul p2 h3 (abs_nonneg _) (by positivity)
      _ = A^4 := by ring
  have p4 : |a0*a1*a2*a3*a4| ≤ A^5 := by
    rw [abs_mul]
    calc
      |a0*a1*a2*a3| * |a4| ≤ A^4 * A := mul_le_mul p3 h4 (abs_nonneg _) (by positivity)
      _ = A^5 := by ring
  exact p4

 theorem abs_det2 {p : Nat} (hp : p ≤ 6) (basis : Basis 2)
    (input : RiscvDimensionInput p basis) : |basis.det| ≤ 2 * entryBound^2 := by
  let xs : List Int := [basis 0 0*basis 1 1, -(basis 0 1*basis 1 0)]
  have expansion : xs.sum = basis.det := by
    simp only [xs, List.sum_cons, List.sum_nil]
    rw [det2 basis]
    ring
  rw [← expansion]
  apply (abs_list_sum_le (entryBound^2) xs ?_).trans_eq (by simp [xs])
  intro x hx
  have he (i j : Fin 2) : |basis i j| ≤ entryBound := entry_abs hp basis input i j
  simp only [xs, List.mem_cons, List.mem_singleton] at hx
  rcases hx with rfl | rfl | hx
  · simpa only [] using abs_prod2 (basis 0 0) (basis 1 1) entryBound entryBound_nonneg (he 0 0) (he 1 1)
  · simpa only [abs_neg, ] using abs_prod2 (basis 0 1) (basis 1 0) entryBound entryBound_nonneg (he 0 1) (he 1 0)
  · simp at hx

 theorem abs_det3 {p : Nat} (hp : p ≤ 6) (basis : Basis 3)
    (input : RiscvDimensionInput p basis) : |basis.det| ≤ 6 * entryBound^3 := by
  let xs : List Int := [basis 0 0*basis 1 1*basis 2 2, -(basis 0 0*basis 1 2*basis 2 1), -(basis 0 1*basis 1 0*basis 2 2), basis 0 1*basis 1 2*basis 2 0, basis 0 2*basis 1 0*basis 2 1, -(basis 0 2*basis 1 1*basis 2 0)]
  have expansion : xs.sum = basis.det := by
    simp only [xs, List.sum_cons, List.sum_nil]
    rw [det3 basis]
    ring
  rw [← expansion]
  apply (abs_list_sum_le (entryBound^3) xs ?_).trans_eq (by simp [xs])
  intro x hx
  have he (i j : Fin 3) : |basis i j| ≤ entryBound := entry_abs hp basis input i j
  simp only [xs, List.mem_cons, List.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
  · simpa only [] using abs_prod3 (basis 0 0) (basis 1 1) (basis 2 2) entryBound entryBound_nonneg (he 0 0) (he 1 1) (he 2 2)
  · simpa only [abs_neg, ] using abs_prod3 (basis 0 0) (basis 1 2) (basis 2 1) entryBound entryBound_nonneg (he 0 0) (he 1 2) (he 2 1)
  · simpa only [abs_neg, ] using abs_prod3 (basis 0 1) (basis 1 0) (basis 2 2) entryBound entryBound_nonneg (he 0 1) (he 1 0) (he 2 2)
  · simpa only [] using abs_prod3 (basis 0 1) (basis 1 2) (basis 2 0) entryBound entryBound_nonneg (he 0 1) (he 1 2) (he 2 0)
  · simpa only [] using abs_prod3 (basis 0 2) (basis 1 0) (basis 2 1) entryBound entryBound_nonneg (he 0 2) (he 1 0) (he 2 1)
  · simpa only [abs_neg, ] using abs_prod3 (basis 0 2) (basis 1 1) (basis 2 0) entryBound entryBound_nonneg (he 0 2) (he 1 1) (he 2 0)
  · simp at hx

 theorem abs_det4 {p : Nat} (hp : p ≤ 6) (basis : Basis 4)
    (input : RiscvDimensionInput p basis) : |basis.det| ≤ 24 * entryBound^4 := by
  let xs : List Int := [basis 0 0*basis 1 1*basis 2 2*basis 3 3, -(basis 0 0*basis 1 1*basis 2 3*basis 3 2), -(basis 0 0*basis 1 2*basis 2 1*basis 3 3), basis 0 0*basis 1 2*basis 2 3*basis 3 1, basis 0 0*basis 1 3*basis 2 1*basis 3 2, -(basis 0 0*basis 1 3*basis 2 2*basis 3 1), -(basis 0 1*basis 1 0*basis 2 2*basis 3 3), basis 0 1*basis 1 0*basis 2 3*basis 3 2, basis 0 1*basis 1 2*basis 2 0*basis 3 3, -(basis 0 1*basis 1 2*basis 2 3*basis 3 0), -(basis 0 1*basis 1 3*basis 2 0*basis 3 2), basis 0 1*basis 1 3*basis 2 2*basis 3 0, basis 0 2*basis 1 0*basis 2 1*basis 3 3, -(basis 0 2*basis 1 0*basis 2 3*basis 3 1), -(basis 0 2*basis 1 1*basis 2 0*basis 3 3), basis 0 2*basis 1 1*basis 2 3*basis 3 0, basis 0 2*basis 1 3*basis 2 0*basis 3 1, -(basis 0 2*basis 1 3*basis 2 1*basis 3 0), -(basis 0 3*basis 1 0*basis 2 1*basis 3 2), basis 0 3*basis 1 0*basis 2 2*basis 3 1, basis 0 3*basis 1 1*basis 2 0*basis 3 2, -(basis 0 3*basis 1 1*basis 2 2*basis 3 0), -(basis 0 3*basis 1 2*basis 2 0*basis 3 1), basis 0 3*basis 1 2*basis 2 1*basis 3 0]
  have expansion : xs.sum = basis.det := by
    simp only [xs, List.sum_cons, List.sum_nil]
    rw [det4 basis]
    ring
  rw [← expansion]
  apply (abs_list_sum_le (entryBound^4) xs ?_).trans_eq (by simp [xs])
  intro x hx
  have he (i j : Fin 4) : |basis i j| ≤ entryBound := entry_abs hp basis input i j
  simp only [xs, List.mem_cons, List.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
  · simpa only [] using abs_prod4 (basis 0 0) (basis 1 1) (basis 2 2) (basis 3 3) entryBound entryBound_nonneg (he 0 0) (he 1 1) (he 2 2) (he 3 3)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 0) (basis 1 1) (basis 2 3) (basis 3 2) entryBound entryBound_nonneg (he 0 0) (he 1 1) (he 2 3) (he 3 2)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 0) (basis 1 2) (basis 2 1) (basis 3 3) entryBound entryBound_nonneg (he 0 0) (he 1 2) (he 2 1) (he 3 3)
  · simpa only [] using abs_prod4 (basis 0 0) (basis 1 2) (basis 2 3) (basis 3 1) entryBound entryBound_nonneg (he 0 0) (he 1 2) (he 2 3) (he 3 1)
  · simpa only [] using abs_prod4 (basis 0 0) (basis 1 3) (basis 2 1) (basis 3 2) entryBound entryBound_nonneg (he 0 0) (he 1 3) (he 2 1) (he 3 2)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 0) (basis 1 3) (basis 2 2) (basis 3 1) entryBound entryBound_nonneg (he 0 0) (he 1 3) (he 2 2) (he 3 1)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 1) (basis 1 0) (basis 2 2) (basis 3 3) entryBound entryBound_nonneg (he 0 1) (he 1 0) (he 2 2) (he 3 3)
  · simpa only [] using abs_prod4 (basis 0 1) (basis 1 0) (basis 2 3) (basis 3 2) entryBound entryBound_nonneg (he 0 1) (he 1 0) (he 2 3) (he 3 2)
  · simpa only [] using abs_prod4 (basis 0 1) (basis 1 2) (basis 2 0) (basis 3 3) entryBound entryBound_nonneg (he 0 1) (he 1 2) (he 2 0) (he 3 3)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 1) (basis 1 2) (basis 2 3) (basis 3 0) entryBound entryBound_nonneg (he 0 1) (he 1 2) (he 2 3) (he 3 0)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 1) (basis 1 3) (basis 2 0) (basis 3 2) entryBound entryBound_nonneg (he 0 1) (he 1 3) (he 2 0) (he 3 2)
  · simpa only [] using abs_prod4 (basis 0 1) (basis 1 3) (basis 2 2) (basis 3 0) entryBound entryBound_nonneg (he 0 1) (he 1 3) (he 2 2) (he 3 0)
  · simpa only [] using abs_prod4 (basis 0 2) (basis 1 0) (basis 2 1) (basis 3 3) entryBound entryBound_nonneg (he 0 2) (he 1 0) (he 2 1) (he 3 3)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 2) (basis 1 0) (basis 2 3) (basis 3 1) entryBound entryBound_nonneg (he 0 2) (he 1 0) (he 2 3) (he 3 1)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 2) (basis 1 1) (basis 2 0) (basis 3 3) entryBound entryBound_nonneg (he 0 2) (he 1 1) (he 2 0) (he 3 3)
  · simpa only [] using abs_prod4 (basis 0 2) (basis 1 1) (basis 2 3) (basis 3 0) entryBound entryBound_nonneg (he 0 2) (he 1 1) (he 2 3) (he 3 0)
  · simpa only [] using abs_prod4 (basis 0 2) (basis 1 3) (basis 2 0) (basis 3 1) entryBound entryBound_nonneg (he 0 2) (he 1 3) (he 2 0) (he 3 1)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 2) (basis 1 3) (basis 2 1) (basis 3 0) entryBound entryBound_nonneg (he 0 2) (he 1 3) (he 2 1) (he 3 0)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 3) (basis 1 0) (basis 2 1) (basis 3 2) entryBound entryBound_nonneg (he 0 3) (he 1 0) (he 2 1) (he 3 2)
  · simpa only [] using abs_prod4 (basis 0 3) (basis 1 0) (basis 2 2) (basis 3 1) entryBound entryBound_nonneg (he 0 3) (he 1 0) (he 2 2) (he 3 1)
  · simpa only [] using abs_prod4 (basis 0 3) (basis 1 1) (basis 2 0) (basis 3 2) entryBound entryBound_nonneg (he 0 3) (he 1 1) (he 2 0) (he 3 2)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 3) (basis 1 1) (basis 2 2) (basis 3 0) entryBound entryBound_nonneg (he 0 3) (he 1 1) (he 2 2) (he 3 0)
  · simpa only [abs_neg, ] using abs_prod4 (basis 0 3) (basis 1 2) (basis 2 0) (basis 3 1) entryBound entryBound_nonneg (he 0 3) (he 1 2) (he 2 0) (he 3 1)
  · simpa only [] using abs_prod4 (basis 0 3) (basis 1 2) (basis 2 1) (basis 3 0) entryBound entryBound_nonneg (he 0 3) (he 1 2) (he 2 1) (he 3 0)
  · simp at hx

 theorem abs_det5 {p : Nat} (hp : p ≤ 6) (basis : Basis 5)
    (input : RiscvDimensionInput p basis) : |basis.det| ≤ 120 * entryBound^5 := by
  let xs : List Int := [basis 0 0*basis 1 1*basis 2 2*basis 3 3*basis 4 4, -(basis 0 0*basis 1 1*basis 2 2*basis 3 4*basis 4 3), -(basis 0 0*basis 1 1*basis 2 3*basis 3 2*basis 4 4), basis 0 0*basis 1 1*basis 2 3*basis 3 4*basis 4 2, basis 0 0*basis 1 1*basis 2 4*basis 3 2*basis 4 3, -(basis 0 0*basis 1 1*basis 2 4*basis 3 3*basis 4 2), -(basis 0 0*basis 1 2*basis 2 1*basis 3 3*basis 4 4), basis 0 0*basis 1 2*basis 2 1*basis 3 4*basis 4 3, basis 0 0*basis 1 2*basis 2 3*basis 3 1*basis 4 4, -(basis 0 0*basis 1 2*basis 2 3*basis 3 4*basis 4 1), -(basis 0 0*basis 1 2*basis 2 4*basis 3 1*basis 4 3), basis 0 0*basis 1 2*basis 2 4*basis 3 3*basis 4 1, basis 0 0*basis 1 3*basis 2 1*basis 3 2*basis 4 4, -(basis 0 0*basis 1 3*basis 2 1*basis 3 4*basis 4 2), -(basis 0 0*basis 1 3*basis 2 2*basis 3 1*basis 4 4), basis 0 0*basis 1 3*basis 2 2*basis 3 4*basis 4 1, basis 0 0*basis 1 3*basis 2 4*basis 3 1*basis 4 2, -(basis 0 0*basis 1 3*basis 2 4*basis 3 2*basis 4 1), -(basis 0 0*basis 1 4*basis 2 1*basis 3 2*basis 4 3), basis 0 0*basis 1 4*basis 2 1*basis 3 3*basis 4 2, basis 0 0*basis 1 4*basis 2 2*basis 3 1*basis 4 3, -(basis 0 0*basis 1 4*basis 2 2*basis 3 3*basis 4 1), -(basis 0 0*basis 1 4*basis 2 3*basis 3 1*basis 4 2), basis 0 0*basis 1 4*basis 2 3*basis 3 2*basis 4 1, -(basis 0 1*basis 1 0*basis 2 2*basis 3 3*basis 4 4), basis 0 1*basis 1 0*basis 2 2*basis 3 4*basis 4 3, basis 0 1*basis 1 0*basis 2 3*basis 3 2*basis 4 4, -(basis 0 1*basis 1 0*basis 2 3*basis 3 4*basis 4 2), -(basis 0 1*basis 1 0*basis 2 4*basis 3 2*basis 4 3), basis 0 1*basis 1 0*basis 2 4*basis 3 3*basis 4 2, basis 0 1*basis 1 2*basis 2 0*basis 3 3*basis 4 4, -(basis 0 1*basis 1 2*basis 2 0*basis 3 4*basis 4 3), -(basis 0 1*basis 1 2*basis 2 3*basis 3 0*basis 4 4), basis 0 1*basis 1 2*basis 2 3*basis 3 4*basis 4 0, basis 0 1*basis 1 2*basis 2 4*basis 3 0*basis 4 3, -(basis 0 1*basis 1 2*basis 2 4*basis 3 3*basis 4 0), -(basis 0 1*basis 1 3*basis 2 0*basis 3 2*basis 4 4), basis 0 1*basis 1 3*basis 2 0*basis 3 4*basis 4 2, basis 0 1*basis 1 3*basis 2 2*basis 3 0*basis 4 4, -(basis 0 1*basis 1 3*basis 2 2*basis 3 4*basis 4 0), -(basis 0 1*basis 1 3*basis 2 4*basis 3 0*basis 4 2), basis 0 1*basis 1 3*basis 2 4*basis 3 2*basis 4 0, basis 0 1*basis 1 4*basis 2 0*basis 3 2*basis 4 3, -(basis 0 1*basis 1 4*basis 2 0*basis 3 3*basis 4 2), -(basis 0 1*basis 1 4*basis 2 2*basis 3 0*basis 4 3), basis 0 1*basis 1 4*basis 2 2*basis 3 3*basis 4 0, basis 0 1*basis 1 4*basis 2 3*basis 3 0*basis 4 2, -(basis 0 1*basis 1 4*basis 2 3*basis 3 2*basis 4 0), basis 0 2*basis 1 0*basis 2 1*basis 3 3*basis 4 4, -(basis 0 2*basis 1 0*basis 2 1*basis 3 4*basis 4 3), -(basis 0 2*basis 1 0*basis 2 3*basis 3 1*basis 4 4), basis 0 2*basis 1 0*basis 2 3*basis 3 4*basis 4 1, basis 0 2*basis 1 0*basis 2 4*basis 3 1*basis 4 3, -(basis 0 2*basis 1 0*basis 2 4*basis 3 3*basis 4 1), -(basis 0 2*basis 1 1*basis 2 0*basis 3 3*basis 4 4), basis 0 2*basis 1 1*basis 2 0*basis 3 4*basis 4 3, basis 0 2*basis 1 1*basis 2 3*basis 3 0*basis 4 4, -(basis 0 2*basis 1 1*basis 2 3*basis 3 4*basis 4 0), -(basis 0 2*basis 1 1*basis 2 4*basis 3 0*basis 4 3), basis 0 2*basis 1 1*basis 2 4*basis 3 3*basis 4 0, basis 0 2*basis 1 3*basis 2 0*basis 3 1*basis 4 4, -(basis 0 2*basis 1 3*basis 2 0*basis 3 4*basis 4 1), -(basis 0 2*basis 1 3*basis 2 1*basis 3 0*basis 4 4), basis 0 2*basis 1 3*basis 2 1*basis 3 4*basis 4 0, basis 0 2*basis 1 3*basis 2 4*basis 3 0*basis 4 1, -(basis 0 2*basis 1 3*basis 2 4*basis 3 1*basis 4 0), -(basis 0 2*basis 1 4*basis 2 0*basis 3 1*basis 4 3), basis 0 2*basis 1 4*basis 2 0*basis 3 3*basis 4 1, basis 0 2*basis 1 4*basis 2 1*basis 3 0*basis 4 3, -(basis 0 2*basis 1 4*basis 2 1*basis 3 3*basis 4 0), -(basis 0 2*basis 1 4*basis 2 3*basis 3 0*basis 4 1), basis 0 2*basis 1 4*basis 2 3*basis 3 1*basis 4 0, -(basis 0 3*basis 1 0*basis 2 1*basis 3 2*basis 4 4), basis 0 3*basis 1 0*basis 2 1*basis 3 4*basis 4 2, basis 0 3*basis 1 0*basis 2 2*basis 3 1*basis 4 4, -(basis 0 3*basis 1 0*basis 2 2*basis 3 4*basis 4 1), -(basis 0 3*basis 1 0*basis 2 4*basis 3 1*basis 4 2), basis 0 3*basis 1 0*basis 2 4*basis 3 2*basis 4 1, basis 0 3*basis 1 1*basis 2 0*basis 3 2*basis 4 4, -(basis 0 3*basis 1 1*basis 2 0*basis 3 4*basis 4 2), -(basis 0 3*basis 1 1*basis 2 2*basis 3 0*basis 4 4), basis 0 3*basis 1 1*basis 2 2*basis 3 4*basis 4 0, basis 0 3*basis 1 1*basis 2 4*basis 3 0*basis 4 2, -(basis 0 3*basis 1 1*basis 2 4*basis 3 2*basis 4 0), -(basis 0 3*basis 1 2*basis 2 0*basis 3 1*basis 4 4), basis 0 3*basis 1 2*basis 2 0*basis 3 4*basis 4 1, basis 0 3*basis 1 2*basis 2 1*basis 3 0*basis 4 4, -(basis 0 3*basis 1 2*basis 2 1*basis 3 4*basis 4 0), -(basis 0 3*basis 1 2*basis 2 4*basis 3 0*basis 4 1), basis 0 3*basis 1 2*basis 2 4*basis 3 1*basis 4 0, basis 0 3*basis 1 4*basis 2 0*basis 3 1*basis 4 2, -(basis 0 3*basis 1 4*basis 2 0*basis 3 2*basis 4 1), -(basis 0 3*basis 1 4*basis 2 1*basis 3 0*basis 4 2), basis 0 3*basis 1 4*basis 2 1*basis 3 2*basis 4 0, basis 0 3*basis 1 4*basis 2 2*basis 3 0*basis 4 1, -(basis 0 3*basis 1 4*basis 2 2*basis 3 1*basis 4 0), basis 0 4*basis 1 0*basis 2 1*basis 3 2*basis 4 3, -(basis 0 4*basis 1 0*basis 2 1*basis 3 3*basis 4 2), -(basis 0 4*basis 1 0*basis 2 2*basis 3 1*basis 4 3), basis 0 4*basis 1 0*basis 2 2*basis 3 3*basis 4 1, basis 0 4*basis 1 0*basis 2 3*basis 3 1*basis 4 2, -(basis 0 4*basis 1 0*basis 2 3*basis 3 2*basis 4 1), -(basis 0 4*basis 1 1*basis 2 0*basis 3 2*basis 4 3), basis 0 4*basis 1 1*basis 2 0*basis 3 3*basis 4 2, basis 0 4*basis 1 1*basis 2 2*basis 3 0*basis 4 3, -(basis 0 4*basis 1 1*basis 2 2*basis 3 3*basis 4 0), -(basis 0 4*basis 1 1*basis 2 3*basis 3 0*basis 4 2), basis 0 4*basis 1 1*basis 2 3*basis 3 2*basis 4 0, basis 0 4*basis 1 2*basis 2 0*basis 3 1*basis 4 3, -(basis 0 4*basis 1 2*basis 2 0*basis 3 3*basis 4 1), -(basis 0 4*basis 1 2*basis 2 1*basis 3 0*basis 4 3), basis 0 4*basis 1 2*basis 2 1*basis 3 3*basis 4 0, basis 0 4*basis 1 2*basis 2 3*basis 3 0*basis 4 1, -(basis 0 4*basis 1 2*basis 2 3*basis 3 1*basis 4 0), -(basis 0 4*basis 1 3*basis 2 0*basis 3 1*basis 4 2), basis 0 4*basis 1 3*basis 2 0*basis 3 2*basis 4 1, basis 0 4*basis 1 3*basis 2 1*basis 3 0*basis 4 2, -(basis 0 4*basis 1 3*basis 2 1*basis 3 2*basis 4 0), -(basis 0 4*basis 1 3*basis 2 2*basis 3 0*basis 4 1), basis 0 4*basis 1 3*basis 2 2*basis 3 1*basis 4 0]
  have expansion : xs.sum = basis.det := by
    simp only [xs, List.sum_cons, List.sum_nil]
    rw [det5 basis]
    ring
  rw [← expansion]
  apply (abs_list_sum_le (entryBound^5) xs ?_).trans_eq (by simp [xs])
  intro x hx
  have he (i j : Fin 5) : |basis i j| ≤ entryBound := entry_abs hp basis input i j
  simp only [xs, List.mem_cons, List.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 1) (basis 2 2) (basis 3 3) (basis 4 4) entryBound entryBound_nonneg (he 0 0) (he 1 1) (he 2 2) (he 3 3) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 1) (basis 2 2) (basis 3 4) (basis 4 3) entryBound entryBound_nonneg (he 0 0) (he 1 1) (he 2 2) (he 3 4) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 1) (basis 2 3) (basis 3 2) (basis 4 4) entryBound entryBound_nonneg (he 0 0) (he 1 1) (he 2 3) (he 3 2) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 1) (basis 2 3) (basis 3 4) (basis 4 2) entryBound entryBound_nonneg (he 0 0) (he 1 1) (he 2 3) (he 3 4) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 1) (basis 2 4) (basis 3 2) (basis 4 3) entryBound entryBound_nonneg (he 0 0) (he 1 1) (he 2 4) (he 3 2) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 1) (basis 2 4) (basis 3 3) (basis 4 2) entryBound entryBound_nonneg (he 0 0) (he 1 1) (he 2 4) (he 3 3) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 2) (basis 2 1) (basis 3 3) (basis 4 4) entryBound entryBound_nonneg (he 0 0) (he 1 2) (he 2 1) (he 3 3) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 2) (basis 2 1) (basis 3 4) (basis 4 3) entryBound entryBound_nonneg (he 0 0) (he 1 2) (he 2 1) (he 3 4) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 2) (basis 2 3) (basis 3 1) (basis 4 4) entryBound entryBound_nonneg (he 0 0) (he 1 2) (he 2 3) (he 3 1) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 2) (basis 2 3) (basis 3 4) (basis 4 1) entryBound entryBound_nonneg (he 0 0) (he 1 2) (he 2 3) (he 3 4) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 2) (basis 2 4) (basis 3 1) (basis 4 3) entryBound entryBound_nonneg (he 0 0) (he 1 2) (he 2 4) (he 3 1) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 2) (basis 2 4) (basis 3 3) (basis 4 1) entryBound entryBound_nonneg (he 0 0) (he 1 2) (he 2 4) (he 3 3) (he 4 1)
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 3) (basis 2 1) (basis 3 2) (basis 4 4) entryBound entryBound_nonneg (he 0 0) (he 1 3) (he 2 1) (he 3 2) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 3) (basis 2 1) (basis 3 4) (basis 4 2) entryBound entryBound_nonneg (he 0 0) (he 1 3) (he 2 1) (he 3 4) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 3) (basis 2 2) (basis 3 1) (basis 4 4) entryBound entryBound_nonneg (he 0 0) (he 1 3) (he 2 2) (he 3 1) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 3) (basis 2 2) (basis 3 4) (basis 4 1) entryBound entryBound_nonneg (he 0 0) (he 1 3) (he 2 2) (he 3 4) (he 4 1)
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 3) (basis 2 4) (basis 3 1) (basis 4 2) entryBound entryBound_nonneg (he 0 0) (he 1 3) (he 2 4) (he 3 1) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 3) (basis 2 4) (basis 3 2) (basis 4 1) entryBound entryBound_nonneg (he 0 0) (he 1 3) (he 2 4) (he 3 2) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 4) (basis 2 1) (basis 3 2) (basis 4 3) entryBound entryBound_nonneg (he 0 0) (he 1 4) (he 2 1) (he 3 2) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 4) (basis 2 1) (basis 3 3) (basis 4 2) entryBound entryBound_nonneg (he 0 0) (he 1 4) (he 2 1) (he 3 3) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 4) (basis 2 2) (basis 3 1) (basis 4 3) entryBound entryBound_nonneg (he 0 0) (he 1 4) (he 2 2) (he 3 1) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 4) (basis 2 2) (basis 3 3) (basis 4 1) entryBound entryBound_nonneg (he 0 0) (he 1 4) (he 2 2) (he 3 3) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 0) (basis 1 4) (basis 2 3) (basis 3 1) (basis 4 2) entryBound entryBound_nonneg (he 0 0) (he 1 4) (he 2 3) (he 3 1) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 0) (basis 1 4) (basis 2 3) (basis 3 2) (basis 4 1) entryBound entryBound_nonneg (he 0 0) (he 1 4) (he 2 3) (he 3 2) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 0) (basis 2 2) (basis 3 3) (basis 4 4) entryBound entryBound_nonneg (he 0 1) (he 1 0) (he 2 2) (he 3 3) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 0) (basis 2 2) (basis 3 4) (basis 4 3) entryBound entryBound_nonneg (he 0 1) (he 1 0) (he 2 2) (he 3 4) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 0) (basis 2 3) (basis 3 2) (basis 4 4) entryBound entryBound_nonneg (he 0 1) (he 1 0) (he 2 3) (he 3 2) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 0) (basis 2 3) (basis 3 4) (basis 4 2) entryBound entryBound_nonneg (he 0 1) (he 1 0) (he 2 3) (he 3 4) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 0) (basis 2 4) (basis 3 2) (basis 4 3) entryBound entryBound_nonneg (he 0 1) (he 1 0) (he 2 4) (he 3 2) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 0) (basis 2 4) (basis 3 3) (basis 4 2) entryBound entryBound_nonneg (he 0 1) (he 1 0) (he 2 4) (he 3 3) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 2) (basis 2 0) (basis 3 3) (basis 4 4) entryBound entryBound_nonneg (he 0 1) (he 1 2) (he 2 0) (he 3 3) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 2) (basis 2 0) (basis 3 4) (basis 4 3) entryBound entryBound_nonneg (he 0 1) (he 1 2) (he 2 0) (he 3 4) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 2) (basis 2 3) (basis 3 0) (basis 4 4) entryBound entryBound_nonneg (he 0 1) (he 1 2) (he 2 3) (he 3 0) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 2) (basis 2 3) (basis 3 4) (basis 4 0) entryBound entryBound_nonneg (he 0 1) (he 1 2) (he 2 3) (he 3 4) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 2) (basis 2 4) (basis 3 0) (basis 4 3) entryBound entryBound_nonneg (he 0 1) (he 1 2) (he 2 4) (he 3 0) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 2) (basis 2 4) (basis 3 3) (basis 4 0) entryBound entryBound_nonneg (he 0 1) (he 1 2) (he 2 4) (he 3 3) (he 4 0)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 3) (basis 2 0) (basis 3 2) (basis 4 4) entryBound entryBound_nonneg (he 0 1) (he 1 3) (he 2 0) (he 3 2) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 3) (basis 2 0) (basis 3 4) (basis 4 2) entryBound entryBound_nonneg (he 0 1) (he 1 3) (he 2 0) (he 3 4) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 3) (basis 2 2) (basis 3 0) (basis 4 4) entryBound entryBound_nonneg (he 0 1) (he 1 3) (he 2 2) (he 3 0) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 3) (basis 2 2) (basis 3 4) (basis 4 0) entryBound entryBound_nonneg (he 0 1) (he 1 3) (he 2 2) (he 3 4) (he 4 0)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 3) (basis 2 4) (basis 3 0) (basis 4 2) entryBound entryBound_nonneg (he 0 1) (he 1 3) (he 2 4) (he 3 0) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 3) (basis 2 4) (basis 3 2) (basis 4 0) entryBound entryBound_nonneg (he 0 1) (he 1 3) (he 2 4) (he 3 2) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 4) (basis 2 0) (basis 3 2) (basis 4 3) entryBound entryBound_nonneg (he 0 1) (he 1 4) (he 2 0) (he 3 2) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 4) (basis 2 0) (basis 3 3) (basis 4 2) entryBound entryBound_nonneg (he 0 1) (he 1 4) (he 2 0) (he 3 3) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 4) (basis 2 2) (basis 3 0) (basis 4 3) entryBound entryBound_nonneg (he 0 1) (he 1 4) (he 2 2) (he 3 0) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 4) (basis 2 2) (basis 3 3) (basis 4 0) entryBound entryBound_nonneg (he 0 1) (he 1 4) (he 2 2) (he 3 3) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 1) (basis 1 4) (basis 2 3) (basis 3 0) (basis 4 2) entryBound entryBound_nonneg (he 0 1) (he 1 4) (he 2 3) (he 3 0) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 1) (basis 1 4) (basis 2 3) (basis 3 2) (basis 4 0) entryBound entryBound_nonneg (he 0 1) (he 1 4) (he 2 3) (he 3 2) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 0) (basis 2 1) (basis 3 3) (basis 4 4) entryBound entryBound_nonneg (he 0 2) (he 1 0) (he 2 1) (he 3 3) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 0) (basis 2 1) (basis 3 4) (basis 4 3) entryBound entryBound_nonneg (he 0 2) (he 1 0) (he 2 1) (he 3 4) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 0) (basis 2 3) (basis 3 1) (basis 4 4) entryBound entryBound_nonneg (he 0 2) (he 1 0) (he 2 3) (he 3 1) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 0) (basis 2 3) (basis 3 4) (basis 4 1) entryBound entryBound_nonneg (he 0 2) (he 1 0) (he 2 3) (he 3 4) (he 4 1)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 0) (basis 2 4) (basis 3 1) (basis 4 3) entryBound entryBound_nonneg (he 0 2) (he 1 0) (he 2 4) (he 3 1) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 0) (basis 2 4) (basis 3 3) (basis 4 1) entryBound entryBound_nonneg (he 0 2) (he 1 0) (he 2 4) (he 3 3) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 1) (basis 2 0) (basis 3 3) (basis 4 4) entryBound entryBound_nonneg (he 0 2) (he 1 1) (he 2 0) (he 3 3) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 1) (basis 2 0) (basis 3 4) (basis 4 3) entryBound entryBound_nonneg (he 0 2) (he 1 1) (he 2 0) (he 3 4) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 1) (basis 2 3) (basis 3 0) (basis 4 4) entryBound entryBound_nonneg (he 0 2) (he 1 1) (he 2 3) (he 3 0) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 1) (basis 2 3) (basis 3 4) (basis 4 0) entryBound entryBound_nonneg (he 0 2) (he 1 1) (he 2 3) (he 3 4) (he 4 0)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 1) (basis 2 4) (basis 3 0) (basis 4 3) entryBound entryBound_nonneg (he 0 2) (he 1 1) (he 2 4) (he 3 0) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 1) (basis 2 4) (basis 3 3) (basis 4 0) entryBound entryBound_nonneg (he 0 2) (he 1 1) (he 2 4) (he 3 3) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 3) (basis 2 0) (basis 3 1) (basis 4 4) entryBound entryBound_nonneg (he 0 2) (he 1 3) (he 2 0) (he 3 1) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 3) (basis 2 0) (basis 3 4) (basis 4 1) entryBound entryBound_nonneg (he 0 2) (he 1 3) (he 2 0) (he 3 4) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 3) (basis 2 1) (basis 3 0) (basis 4 4) entryBound entryBound_nonneg (he 0 2) (he 1 3) (he 2 1) (he 3 0) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 3) (basis 2 1) (basis 3 4) (basis 4 0) entryBound entryBound_nonneg (he 0 2) (he 1 3) (he 2 1) (he 3 4) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 3) (basis 2 4) (basis 3 0) (basis 4 1) entryBound entryBound_nonneg (he 0 2) (he 1 3) (he 2 4) (he 3 0) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 3) (basis 2 4) (basis 3 1) (basis 4 0) entryBound entryBound_nonneg (he 0 2) (he 1 3) (he 2 4) (he 3 1) (he 4 0)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 4) (basis 2 0) (basis 3 1) (basis 4 3) entryBound entryBound_nonneg (he 0 2) (he 1 4) (he 2 0) (he 3 1) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 4) (basis 2 0) (basis 3 3) (basis 4 1) entryBound entryBound_nonneg (he 0 2) (he 1 4) (he 2 0) (he 3 3) (he 4 1)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 4) (basis 2 1) (basis 3 0) (basis 4 3) entryBound entryBound_nonneg (he 0 2) (he 1 4) (he 2 1) (he 3 0) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 4) (basis 2 1) (basis 3 3) (basis 4 0) entryBound entryBound_nonneg (he 0 2) (he 1 4) (he 2 1) (he 3 3) (he 4 0)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 2) (basis 1 4) (basis 2 3) (basis 3 0) (basis 4 1) entryBound entryBound_nonneg (he 0 2) (he 1 4) (he 2 3) (he 3 0) (he 4 1)
  · simpa only [] using abs_prod5 (basis 0 2) (basis 1 4) (basis 2 3) (basis 3 1) (basis 4 0) entryBound entryBound_nonneg (he 0 2) (he 1 4) (he 2 3) (he 3 1) (he 4 0)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 0) (basis 2 1) (basis 3 2) (basis 4 4) entryBound entryBound_nonneg (he 0 3) (he 1 0) (he 2 1) (he 3 2) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 0) (basis 2 1) (basis 3 4) (basis 4 2) entryBound entryBound_nonneg (he 0 3) (he 1 0) (he 2 1) (he 3 4) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 0) (basis 2 2) (basis 3 1) (basis 4 4) entryBound entryBound_nonneg (he 0 3) (he 1 0) (he 2 2) (he 3 1) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 0) (basis 2 2) (basis 3 4) (basis 4 1) entryBound entryBound_nonneg (he 0 3) (he 1 0) (he 2 2) (he 3 4) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 0) (basis 2 4) (basis 3 1) (basis 4 2) entryBound entryBound_nonneg (he 0 3) (he 1 0) (he 2 4) (he 3 1) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 0) (basis 2 4) (basis 3 2) (basis 4 1) entryBound entryBound_nonneg (he 0 3) (he 1 0) (he 2 4) (he 3 2) (he 4 1)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 1) (basis 2 0) (basis 3 2) (basis 4 4) entryBound entryBound_nonneg (he 0 3) (he 1 1) (he 2 0) (he 3 2) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 1) (basis 2 0) (basis 3 4) (basis 4 2) entryBound entryBound_nonneg (he 0 3) (he 1 1) (he 2 0) (he 3 4) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 1) (basis 2 2) (basis 3 0) (basis 4 4) entryBound entryBound_nonneg (he 0 3) (he 1 1) (he 2 2) (he 3 0) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 1) (basis 2 2) (basis 3 4) (basis 4 0) entryBound entryBound_nonneg (he 0 3) (he 1 1) (he 2 2) (he 3 4) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 1) (basis 2 4) (basis 3 0) (basis 4 2) entryBound entryBound_nonneg (he 0 3) (he 1 1) (he 2 4) (he 3 0) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 1) (basis 2 4) (basis 3 2) (basis 4 0) entryBound entryBound_nonneg (he 0 3) (he 1 1) (he 2 4) (he 3 2) (he 4 0)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 2) (basis 2 0) (basis 3 1) (basis 4 4) entryBound entryBound_nonneg (he 0 3) (he 1 2) (he 2 0) (he 3 1) (he 4 4)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 2) (basis 2 0) (basis 3 4) (basis 4 1) entryBound entryBound_nonneg (he 0 3) (he 1 2) (he 2 0) (he 3 4) (he 4 1)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 2) (basis 2 1) (basis 3 0) (basis 4 4) entryBound entryBound_nonneg (he 0 3) (he 1 2) (he 2 1) (he 3 0) (he 4 4)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 2) (basis 2 1) (basis 3 4) (basis 4 0) entryBound entryBound_nonneg (he 0 3) (he 1 2) (he 2 1) (he 3 4) (he 4 0)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 2) (basis 2 4) (basis 3 0) (basis 4 1) entryBound entryBound_nonneg (he 0 3) (he 1 2) (he 2 4) (he 3 0) (he 4 1)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 2) (basis 2 4) (basis 3 1) (basis 4 0) entryBound entryBound_nonneg (he 0 3) (he 1 2) (he 2 4) (he 3 1) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 4) (basis 2 0) (basis 3 1) (basis 4 2) entryBound entryBound_nonneg (he 0 3) (he 1 4) (he 2 0) (he 3 1) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 4) (basis 2 0) (basis 3 2) (basis 4 1) entryBound entryBound_nonneg (he 0 3) (he 1 4) (he 2 0) (he 3 2) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 4) (basis 2 1) (basis 3 0) (basis 4 2) entryBound entryBound_nonneg (he 0 3) (he 1 4) (he 2 1) (he 3 0) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 4) (basis 2 1) (basis 3 2) (basis 4 0) entryBound entryBound_nonneg (he 0 3) (he 1 4) (he 2 1) (he 3 2) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 3) (basis 1 4) (basis 2 2) (basis 3 0) (basis 4 1) entryBound entryBound_nonneg (he 0 3) (he 1 4) (he 2 2) (he 3 0) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 3) (basis 1 4) (basis 2 2) (basis 3 1) (basis 4 0) entryBound entryBound_nonneg (he 0 3) (he 1 4) (he 2 2) (he 3 1) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 0) (basis 2 1) (basis 3 2) (basis 4 3) entryBound entryBound_nonneg (he 0 4) (he 1 0) (he 2 1) (he 3 2) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 0) (basis 2 1) (basis 3 3) (basis 4 2) entryBound entryBound_nonneg (he 0 4) (he 1 0) (he 2 1) (he 3 3) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 0) (basis 2 2) (basis 3 1) (basis 4 3) entryBound entryBound_nonneg (he 0 4) (he 1 0) (he 2 2) (he 3 1) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 0) (basis 2 2) (basis 3 3) (basis 4 1) entryBound entryBound_nonneg (he 0 4) (he 1 0) (he 2 2) (he 3 3) (he 4 1)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 0) (basis 2 3) (basis 3 1) (basis 4 2) entryBound entryBound_nonneg (he 0 4) (he 1 0) (he 2 3) (he 3 1) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 0) (basis 2 3) (basis 3 2) (basis 4 1) entryBound entryBound_nonneg (he 0 4) (he 1 0) (he 2 3) (he 3 2) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 1) (basis 2 0) (basis 3 2) (basis 4 3) entryBound entryBound_nonneg (he 0 4) (he 1 1) (he 2 0) (he 3 2) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 1) (basis 2 0) (basis 3 3) (basis 4 2) entryBound entryBound_nonneg (he 0 4) (he 1 1) (he 2 0) (he 3 3) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 1) (basis 2 2) (basis 3 0) (basis 4 3) entryBound entryBound_nonneg (he 0 4) (he 1 1) (he 2 2) (he 3 0) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 1) (basis 2 2) (basis 3 3) (basis 4 0) entryBound entryBound_nonneg (he 0 4) (he 1 1) (he 2 2) (he 3 3) (he 4 0)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 1) (basis 2 3) (basis 3 0) (basis 4 2) entryBound entryBound_nonneg (he 0 4) (he 1 1) (he 2 3) (he 3 0) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 1) (basis 2 3) (basis 3 2) (basis 4 0) entryBound entryBound_nonneg (he 0 4) (he 1 1) (he 2 3) (he 3 2) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 2) (basis 2 0) (basis 3 1) (basis 4 3) entryBound entryBound_nonneg (he 0 4) (he 1 2) (he 2 0) (he 3 1) (he 4 3)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 2) (basis 2 0) (basis 3 3) (basis 4 1) entryBound entryBound_nonneg (he 0 4) (he 1 2) (he 2 0) (he 3 3) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 2) (basis 2 1) (basis 3 0) (basis 4 3) entryBound entryBound_nonneg (he 0 4) (he 1 2) (he 2 1) (he 3 0) (he 4 3)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 2) (basis 2 1) (basis 3 3) (basis 4 0) entryBound entryBound_nonneg (he 0 4) (he 1 2) (he 2 1) (he 3 3) (he 4 0)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 2) (basis 2 3) (basis 3 0) (basis 4 1) entryBound entryBound_nonneg (he 0 4) (he 1 2) (he 2 3) (he 3 0) (he 4 1)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 2) (basis 2 3) (basis 3 1) (basis 4 0) entryBound entryBound_nonneg (he 0 4) (he 1 2) (he 2 3) (he 3 1) (he 4 0)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 3) (basis 2 0) (basis 3 1) (basis 4 2) entryBound entryBound_nonneg (he 0 4) (he 1 3) (he 2 0) (he 3 1) (he 4 2)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 3) (basis 2 0) (basis 3 2) (basis 4 1) entryBound entryBound_nonneg (he 0 4) (he 1 3) (he 2 0) (he 3 2) (he 4 1)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 3) (basis 2 1) (basis 3 0) (basis 4 2) entryBound entryBound_nonneg (he 0 4) (he 1 3) (he 2 1) (he 3 0) (he 4 2)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 3) (basis 2 1) (basis 3 2) (basis 4 0) entryBound entryBound_nonneg (he 0 4) (he 1 3) (he 2 1) (he 3 2) (he 4 0)
  · simpa only [abs_neg, ] using abs_prod5 (basis 0 4) (basis 1 3) (basis 2 2) (basis 3 0) (basis 4 1) entryBound entryBound_nonneg (he 0 4) (he 1 3) (he 2 2) (he 3 0) (he 4 1)
  · simpa only [] using abs_prod5 (basis 0 4) (basis 1 3) (basis 2 2) (basis 3 1) (basis 4 0) entryBound entryBound_nonneg (he 0 4) (he 1 3) (he 2 2) (he 3 1) (he 4 0)
  · simp at hx

 theorem abs_sub_bound (a b : Int) : |a - b| ≤ |a| + |b| := by
  rw [Int.sub_eq_add_neg]
  simpa only [abs_neg] using abs_add_le a (-b)

 theorem abs_three (x y z : Int) : |x-y+z| ≤ |x|+|y|+|z| := by
  calc
    |x-y+z| ≤ |x-y|+|z| := abs_add_le (x-y) z
    _ ≤ (|x|+|y|)+|z| := add_le_add (abs_sub_bound x y) (le_refl |z|)

 theorem abs_minor2 (a b c d A : Int) (hA : 0 ≤ A)
    (ha : |a| ≤ A) (hb : |b| ≤ A) (hc : |c| ≤ A) (hd : |d| ≤ A) :
    |a*d-b*c| ≤ 2*A^2 := by
  have p := abs_prod2 a d A hA ha hd
  have q := abs_prod2 b c A hA hb hc
  calc
    |a*d-b*c| ≤ |a*d|+|b*c| := abs_sub_bound _ _
    _ ≤ A^2+A^2 := add_le_add p q
    _ = 2*A^2 := by ring

 theorem abs_minor3 (a b c d e f g h i A : Int) (hA : 0 ≤ A)
    (ha : |a| ≤ A) (hb : |b| ≤ A) (hc : |c| ≤ A) (hd : |d| ≤ A)
    (he : |e| ≤ A) (hf : |f| ≤ A) (hg : |g| ≤ A) (hh : |h| ≤ A) (hi : |i| ≤ A) :
    |a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)| ≤ 6*A^3 := by
  have m1 := abs_minor2 e f h i A hA he hf hh hi
  have m2 := abs_minor2 d f g i A hA hd hf hg hi
  have m3 := abs_minor2 d e g h A hA hd he hg hh
  have p : |a*(e*i-f*h)| ≤ A*(2*A^2) := by
    rw [abs_mul]
    exact mul_le_mul ha m1 (abs_nonneg _) hA
  have q : |b*(d*i-f*g)| ≤ A*(2*A^2) := by
    rw [abs_mul]
    exact mul_le_mul hb m2 (abs_nonneg _) hA
  have r : |c*(d*h-e*g)| ≤ A*(2*A^2) := by
    rw [abs_mul]
    exact mul_le_mul hc m3 (abs_nonneg _) hA
  have t := abs_three (a*(e*i-f*h)) (b*(d*i-f*g)) (c*(d*h-e*g))
  exact t.trans ((add_le_add (add_le_add p q) r).trans_eq (by ring))


 theorem signExtend_minor2 {p k : Nat} (hp : p ≤ 6) (basis : Basis k)
    (input : RiscvDimensionInput p basis) (a0 : Fin k) (a1 : Fin k) (a2 : Fin k) (a3 : Fin k) (a4 : Fin k) (a5 : Fin k) (a6 : Fin k) (a7 : Fin k) :
    (BitVec.ofInt 64 ((basis a0 a1)*(basis a6 a7)-(basis a2 a3)*(basis a4 a5))).signExtend 128 = BitVec.ofInt 128 ((basis a0 a1)*(basis a6 a7)-(basis a2 a3)*(basis a4 a5)) := by
  apply signExtend64_of_abs
  have h := abs_minor2 (basis a0 a1) (basis a2 a3) (basis a4 a5) (basis a6 a7) entryBound entryBound_nonneg
    (entry_abs hp basis input a0 a1) (entry_abs hp basis input a2 a3)
    (entry_abs hp basis input a4 a5) (entry_abs hp basis input a6 a7)
  have hb : (2:Int) * entryBound^2 < 2^63 := by norm_num [entryBound]
  exact h.trans_lt hb

 theorem signExtend_minor3 {p k : Nat} (hp : p ≤ 6) (basis : Basis k)
    (input : RiscvDimensionInput p basis) (a0 : Fin k) (a1 : Fin k) (a2 : Fin k) (a3 : Fin k) (a4 : Fin k) (a5 : Fin k) (a6 : Fin k) (a7 : Fin k) (a8 : Fin k) (a9 : Fin k) (a10 : Fin k) (a11 : Fin k) (a12 : Fin k) (a13 : Fin k) (a14 : Fin k) (a15 : Fin k) (a16 : Fin k) (a17 : Fin k) :
    (BitVec.ofInt 64 ((basis a0 a1)*((basis a8 a9)*(basis a16 a17)-(basis a10 a11)*(basis a14 a15))-(basis a2 a3)*((basis a6 a7)*(basis a16 a17)-(basis a10 a11)*(basis a12 a13))+(basis a4 a5)*((basis a6 a7)*(basis a14 a15)-(basis a8 a9)*(basis a12 a13)))).signExtend 128 = BitVec.ofInt 128 ((basis a0 a1)*((basis a8 a9)*(basis a16 a17)-(basis a10 a11)*(basis a14 a15))-(basis a2 a3)*((basis a6 a7)*(basis a16 a17)-(basis a10 a11)*(basis a12 a13))+(basis a4 a5)*((basis a6 a7)*(basis a14 a15)-(basis a8 a9)*(basis a12 a13))) := by
  apply signExtend64_of_abs
  have hb := abs_minor3 (basis a0 a1) (basis a2 a3) (basis a4 a5) (basis a6 a7) (basis a8 a9) (basis a10 a11) (basis a12 a13) (basis a14 a15) (basis a16 a17) entryBound entryBound_nonneg
    (entry_abs hp basis input a0 a1) (entry_abs hp basis input a2 a3) (entry_abs hp basis input a4 a5) (entry_abs hp basis input a6 a7) (entry_abs hp basis input a8 a9) (entry_abs hp basis input a10 a11) (entry_abs hp basis input a12 a13) (entry_abs hp basis input a14 a15) (entry_abs hp basis input a16 a17)
  have hlt : (6:Int) * entryBound^3 < 2^63 := by norm_num [entryBound]
  exact hb.trans_lt hlt

 theorem signExtend_zero_sub_ofInt64 (x : Int) (h : |x| < 2^63) :
    (0 - BitVec.ofInt 64 x).signExtend 128 = -(BitVec.ofInt 128 x) := by
  have hxlo : -(2:Int)^63 < x := by
    have hx := neg_abs_le x
    omega
  have hxhi : x < 2^63 := by
    have hx := le_abs_self x
    omega
  have hnlo : -(2:Int)^63 ≤ -x := by omega
  have hnhi : -x < 2^63 := by omega
  have he : (0 : BitVec 64) - BitVec.ofInt 64 x = BitVec.ofInt 64 (-x) := by
    calc
      (0 : BitVec 64) - BitVec.ofInt 64 x = BitVec.ofInt 64 0 - BitVec.ofInt 64 x := by rfl
      _ = BitVec.ofInt 64 (0 - x) := (ofInt_sub64 0 x).symm
      _ = BitVec.ofInt 64 (-x) := by rw [Int.zero_sub]
  rw [he, signExtend_ofInt64 (-x) hnlo hnhi, BitVec.ofInt_neg]

 theorem signExtend_neg_minor2 {p k : Nat} (hp : p ≤ 6) (basis : Basis k)
    (input : RiscvDimensionInput p basis) (a0 : Fin k) (a1 : Fin k) (a2 : Fin k) (a3 : Fin k) (a4 : Fin k) (a5 : Fin k) (a6 : Fin k) (a7 : Fin k) :
    (0 - BitVec.ofInt 64 ((basis a0 a1)*(basis a6 a7)-(basis a2 a3)*(basis a4 a5))).signExtend 128 = -(BitVec.ofInt 128 ((basis a0 a1)*(basis a6 a7)-(basis a2 a3)*(basis a4 a5))) := by
  have h := abs_minor2 (basis a0 a1) (basis a2 a3) (basis a4 a5) (basis a6 a7) entryBound entryBound_nonneg
    (entry_abs hp basis input a0 a1) (entry_abs hp basis input a2 a3)
    (entry_abs hp basis input a4 a5) (entry_abs hp basis input a6 a7)
  have hb : (2:Int) * entryBound^2 < 2^63 := by norm_num [entryBound]
  exact signExtend_zero_sub_ofInt64 _ (h.trans_lt hb)

 theorem signExtend_neg_minor3 {p k : Nat} (hp : p ≤ 6) (basis : Basis k)
    (input : RiscvDimensionInput p basis) (a0 : Fin k) (a1 : Fin k) (a2 : Fin k) (a3 : Fin k) (a4 : Fin k) (a5 : Fin k) (a6 : Fin k) (a7 : Fin k) (a8 : Fin k) (a9 : Fin k) (a10 : Fin k) (a11 : Fin k) (a12 : Fin k) (a13 : Fin k) (a14 : Fin k) (a15 : Fin k) (a16 : Fin k) (a17 : Fin k) :
    (0 - BitVec.ofInt 64 ((basis a0 a1)*((basis a8 a9)*(basis a16 a17)-(basis a10 a11)*(basis a14 a15))-(basis a2 a3)*((basis a6 a7)*(basis a16 a17)-(basis a10 a11)*(basis a12 a13))+(basis a4 a5)*((basis a6 a7)*(basis a14 a15)-(basis a8 a9)*(basis a12 a13)))).signExtend 128 = -(BitVec.ofInt 128 ((basis a0 a1)*((basis a8 a9)*(basis a16 a17)-(basis a10 a11)*(basis a14 a15))-(basis a2 a3)*((basis a6 a7)*(basis a16 a17)-(basis a10 a11)*(basis a12 a13))+(basis a4 a5)*((basis a6 a7)*(basis a14 a15)-(basis a8 a9)*(basis a12 a13)))) := by
  have h := abs_minor3 (basis a0 a1) (basis a2 a3) (basis a4 a5) (basis a6 a7) (basis a8 a9) (basis a10 a11) (basis a12 a13) (basis a14 a15) (basis a16 a17) entryBound entryBound_nonneg
    (entry_abs hp basis input a0 a1) (entry_abs hp basis input a2 a3) (entry_abs hp basis input a4 a5) (entry_abs hp basis input a6 a7) (entry_abs hp basis input a8 a9) (entry_abs hp basis input a10 a11) (entry_abs hp basis input a12 a13) (entry_abs hp basis input a14 a15) (entry_abs hp basis input a16 a17)
  have hb : (6:Int) * entryBound^3 < 2^63 := by norm_num [entryBound]
  exact signExtend_zero_sub_ofInt64 _ (h.trans_lt hb)






/-- The 20 complementary products have exact absolute-value bound 720 * entryBound^6. -/
theorem abs_det6 {p : Nat} (hp : p ≤ 6) (basis : Basis 6)
    (input : RiscvDimensionInput p basis) : |basis.det| ≤ 720 * entryBound^6 := by
  let xs : List Int := [(basis 0 0 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1) - basis 0 1 * (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0) + basis 0 2 * (basis 1 0 * basis 2 1 - basis 1 1 * basis 2 0)) * (basis 3 3 * (basis 4 4 * basis 5 5 - basis 4 5 * basis 5 4) - basis 3 4 * (basis 4 3 * basis 5 5 - basis 4 5 * basis 5 3) + basis 3 5 * (basis 4 3 * basis 5 4 - basis 4 4 * basis 5 3)), -((basis 0 0 * (basis 1 1 * basis 2 3 - basis 1 3 * basis 2 1) - basis 0 1 * (basis 1 0 * basis 2 3 - basis 1 3 * basis 2 0) + basis 0 3 * (basis 1 0 * basis 2 1 - basis 1 1 * basis 2 0)) * (basis 3 2 * (basis 4 4 * basis 5 5 - basis 4 5 * basis 5 4) - basis 3 4 * (basis 4 2 * basis 5 5 - basis 4 5 * basis 5 2) + basis 3 5 * (basis 4 2 * basis 5 4 - basis 4 4 * basis 5 2))), (basis 0 0 * (basis 1 1 * basis 2 4 - basis 1 4 * basis 2 1) - basis 0 1 * (basis 1 0 * basis 2 4 - basis 1 4 * basis 2 0) + basis 0 4 * (basis 1 0 * basis 2 1 - basis 1 1 * basis 2 0)) * (basis 3 2 * (basis 4 3 * basis 5 5 - basis 4 5 * basis 5 3) - basis 3 3 * (basis 4 2 * basis 5 5 - basis 4 5 * basis 5 2) + basis 3 5 * (basis 4 2 * basis 5 3 - basis 4 3 * basis 5 2)), -((basis 0 0 * (basis 1 1 * basis 2 5 - basis 1 5 * basis 2 1) - basis 0 1 * (basis 1 0 * basis 2 5 - basis 1 5 * basis 2 0) + basis 0 5 * (basis 1 0 * basis 2 1 - basis 1 1 * basis 2 0)) * (basis 3 2 * (basis 4 3 * basis 5 4 - basis 4 4 * basis 5 3) - basis 3 3 * (basis 4 2 * basis 5 4 - basis 4 4 * basis 5 2) + basis 3 4 * (basis 4 2 * basis 5 3 - basis 4 3 * basis 5 2))), (basis 0 0 * (basis 1 2 * basis 2 3 - basis 1 3 * basis 2 2) - basis 0 2 * (basis 1 0 * basis 2 3 - basis 1 3 * basis 2 0) + basis 0 3 * (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0)) * (basis 3 1 * (basis 4 4 * basis 5 5 - basis 4 5 * basis 5 4) - basis 3 4 * (basis 4 1 * basis 5 5 - basis 4 5 * basis 5 1) + basis 3 5 * (basis 4 1 * basis 5 4 - basis 4 4 * basis 5 1)), -((basis 0 0 * (basis 1 2 * basis 2 4 - basis 1 4 * basis 2 2) - basis 0 2 * (basis 1 0 * basis 2 4 - basis 1 4 * basis 2 0) + basis 0 4 * (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0)) * (basis 3 1 * (basis 4 3 * basis 5 5 - basis 4 5 * basis 5 3) - basis 3 3 * (basis 4 1 * basis 5 5 - basis 4 5 * basis 5 1) + basis 3 5 * (basis 4 1 * basis 5 3 - basis 4 3 * basis 5 1))), (basis 0 0 * (basis 1 2 * basis 2 5 - basis 1 5 * basis 2 2) - basis 0 2 * (basis 1 0 * basis 2 5 - basis 1 5 * basis 2 0) + basis 0 5 * (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0)) * (basis 3 1 * (basis 4 3 * basis 5 4 - basis 4 4 * basis 5 3) - basis 3 3 * (basis 4 1 * basis 5 4 - basis 4 4 * basis 5 1) + basis 3 4 * (basis 4 1 * basis 5 3 - basis 4 3 * basis 5 1)), (basis 0 0 * (basis 1 3 * basis 2 4 - basis 1 4 * basis 2 3) - basis 0 3 * (basis 1 0 * basis 2 4 - basis 1 4 * basis 2 0) + basis 0 4 * (basis 1 0 * basis 2 3 - basis 1 3 * basis 2 0)) * (basis 3 1 * (basis 4 2 * basis 5 5 - basis 4 5 * basis 5 2) - basis 3 2 * (basis 4 1 * basis 5 5 - basis 4 5 * basis 5 1) + basis 3 5 * (basis 4 1 * basis 5 2 - basis 4 2 * basis 5 1)), -((basis 0 0 * (basis 1 3 * basis 2 5 - basis 1 5 * basis 2 3) - basis 0 3 * (basis 1 0 * basis 2 5 - basis 1 5 * basis 2 0) + basis 0 5 * (basis 1 0 * basis 2 3 - basis 1 3 * basis 2 0)) * (basis 3 1 * (basis 4 2 * basis 5 4 - basis 4 4 * basis 5 2) - basis 3 2 * (basis 4 1 * basis 5 4 - basis 4 4 * basis 5 1) + basis 3 4 * (basis 4 1 * basis 5 2 - basis 4 2 * basis 5 1))), (basis 0 0 * (basis 1 4 * basis 2 5 - basis 1 5 * basis 2 4) - basis 0 4 * (basis 1 0 * basis 2 5 - basis 1 5 * basis 2 0) + basis 0 5 * (basis 1 0 * basis 2 4 - basis 1 4 * basis 2 0)) * (basis 3 1 * (basis 4 2 * basis 5 3 - basis 4 3 * basis 5 2) - basis 3 2 * (basis 4 1 * basis 5 3 - basis 4 3 * basis 5 1) + basis 3 3 * (basis 4 1 * basis 5 2 - basis 4 2 * basis 5 1)), -((basis 0 1 * (basis 1 2 * basis 2 3 - basis 1 3 * basis 2 2) - basis 0 2 * (basis 1 1 * basis 2 3 - basis 1 3 * basis 2 1) + basis 0 3 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1)) * (basis 3 0 * (basis 4 4 * basis 5 5 - basis 4 5 * basis 5 4) - basis 3 4 * (basis 4 0 * basis 5 5 - basis 4 5 * basis 5 0) + basis 3 5 * (basis 4 0 * basis 5 4 - basis 4 4 * basis 5 0))), (basis 0 1 * (basis 1 2 * basis 2 4 - basis 1 4 * basis 2 2) - basis 0 2 * (basis 1 1 * basis 2 4 - basis 1 4 * basis 2 1) + basis 0 4 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1)) * (basis 3 0 * (basis 4 3 * basis 5 5 - basis 4 5 * basis 5 3) - basis 3 3 * (basis 4 0 * basis 5 5 - basis 4 5 * basis 5 0) + basis 3 5 * (basis 4 0 * basis 5 3 - basis 4 3 * basis 5 0)), -((basis 0 1 * (basis 1 2 * basis 2 5 - basis 1 5 * basis 2 2) - basis 0 2 * (basis 1 1 * basis 2 5 - basis 1 5 * basis 2 1) + basis 0 5 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1)) * (basis 3 0 * (basis 4 3 * basis 5 4 - basis 4 4 * basis 5 3) - basis 3 3 * (basis 4 0 * basis 5 4 - basis 4 4 * basis 5 0) + basis 3 4 * (basis 4 0 * basis 5 3 - basis 4 3 * basis 5 0))), -((basis 0 1 * (basis 1 3 * basis 2 4 - basis 1 4 * basis 2 3) - basis 0 3 * (basis 1 1 * basis 2 4 - basis 1 4 * basis 2 1) + basis 0 4 * (basis 1 1 * basis 2 3 - basis 1 3 * basis 2 1)) * (basis 3 0 * (basis 4 2 * basis 5 5 - basis 4 5 * basis 5 2) - basis 3 2 * (basis 4 0 * basis 5 5 - basis 4 5 * basis 5 0) + basis 3 5 * (basis 4 0 * basis 5 2 - basis 4 2 * basis 5 0))), (basis 0 1 * (basis 1 3 * basis 2 5 - basis 1 5 * basis 2 3) - basis 0 3 * (basis 1 1 * basis 2 5 - basis 1 5 * basis 2 1) + basis 0 5 * (basis 1 1 * basis 2 3 - basis 1 3 * basis 2 1)) * (basis 3 0 * (basis 4 2 * basis 5 4 - basis 4 4 * basis 5 2) - basis 3 2 * (basis 4 0 * basis 5 4 - basis 4 4 * basis 5 0) + basis 3 4 * (basis 4 0 * basis 5 2 - basis 4 2 * basis 5 0)), -((basis 0 1 * (basis 1 4 * basis 2 5 - basis 1 5 * basis 2 4) - basis 0 4 * (basis 1 1 * basis 2 5 - basis 1 5 * basis 2 1) + basis 0 5 * (basis 1 1 * basis 2 4 - basis 1 4 * basis 2 1)) * (basis 3 0 * (basis 4 2 * basis 5 3 - basis 4 3 * basis 5 2) - basis 3 2 * (basis 4 0 * basis 5 3 - basis 4 3 * basis 5 0) + basis 3 3 * (basis 4 0 * basis 5 2 - basis 4 2 * basis 5 0))), (basis 0 2 * (basis 1 3 * basis 2 4 - basis 1 4 * basis 2 3) - basis 0 3 * (basis 1 2 * basis 2 4 - basis 1 4 * basis 2 2) + basis 0 4 * (basis 1 2 * basis 2 3 - basis 1 3 * basis 2 2)) * (basis 3 0 * (basis 4 1 * basis 5 5 - basis 4 5 * basis 5 1) - basis 3 1 * (basis 4 0 * basis 5 5 - basis 4 5 * basis 5 0) + basis 3 5 * (basis 4 0 * basis 5 1 - basis 4 1 * basis 5 0)), -((basis 0 2 * (basis 1 3 * basis 2 5 - basis 1 5 * basis 2 3) - basis 0 3 * (basis 1 2 * basis 2 5 - basis 1 5 * basis 2 2) + basis 0 5 * (basis 1 2 * basis 2 3 - basis 1 3 * basis 2 2)) * (basis 3 0 * (basis 4 1 * basis 5 4 - basis 4 4 * basis 5 1) - basis 3 1 * (basis 4 0 * basis 5 4 - basis 4 4 * basis 5 0) + basis 3 4 * (basis 4 0 * basis 5 1 - basis 4 1 * basis 5 0))), (basis 0 2 * (basis 1 4 * basis 2 5 - basis 1 5 * basis 2 4) - basis 0 4 * (basis 1 2 * basis 2 5 - basis 1 5 * basis 2 2) + basis 0 5 * (basis 1 2 * basis 2 4 - basis 1 4 * basis 2 2)) * (basis 3 0 * (basis 4 1 * basis 5 3 - basis 4 3 * basis 5 1) - basis 3 1 * (basis 4 0 * basis 5 3 - basis 4 3 * basis 5 0) + basis 3 3 * (basis 4 0 * basis 5 1 - basis 4 1 * basis 5 0)), -((basis 0 3 * (basis 1 4 * basis 2 5 - basis 1 5 * basis 2 4) - basis 0 4 * (basis 1 3 * basis 2 5 - basis 1 5 * basis 2 3) + basis 0 5 * (basis 1 3 * basis 2 4 - basis 1 4 * basis 2 3)) * (basis 3 0 * (basis 4 1 * basis 5 2 - basis 4 2 * basis 5 1) - basis 3 1 * (basis 4 0 * basis 5 2 - basis 4 2 * basis 5 0) + basis 3 2 * (basis 4 0 * basis 5 1 - basis 4 1 * basis 5 0)))]
  have expansion : xs.sum = basis.det := by
    simp only [xs, List.sum_cons, List.sum_nil]
    rw [det6 basis]
    ring
  rw [← expansion]
  apply (abs_list_sum_le (36 * entryBound^6) xs ?_).trans_eq (by simp [xs]; ring)
  intro x hx
  have he (i j : Fin 6) : |basis i j| ≤ entryBound := entry_abs hp basis input i j
  simp only [xs, List.mem_cons, List.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
  · have ht := abs_minor3 (basis 0 0) (basis 0 1) (basis 0 2) (basis 1 0) (basis 1 1) (basis 1 2) (basis 2 0) (basis 2 1) (basis 2 2) entryBound entryBound_nonneg (he 0 0) (he 0 1) (he 0 2) (he 1 0) (he 1 1) (he 1 2) (he 2 0) (he 2 1) (he 2 2)
    have hb := abs_minor3 (basis 3 3) (basis 3 4) (basis 3 5) (basis 4 3) (basis 4 4) (basis 4 5) (basis 5 3) (basis 5 4) (basis 5 5) entryBound entryBound_nonneg (he 3 3) (he 3 4) (he 3 5) (he 4 3) (he 4 4) (he 4 5) (he 5 3) (he 5 4) (he 5 5)
    simpa only [abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 0) (basis 0 1) (basis 0 3) (basis 1 0) (basis 1 1) (basis 1 3) (basis 2 0) (basis 2 1) (basis 2 3) entryBound entryBound_nonneg (he 0 0) (he 0 1) (he 0 3) (he 1 0) (he 1 1) (he 1 3) (he 2 0) (he 2 1) (he 2 3)
    have hb := abs_minor3 (basis 3 2) (basis 3 4) (basis 3 5) (basis 4 2) (basis 4 4) (basis 4 5) (basis 5 2) (basis 5 4) (basis 5 5) entryBound entryBound_nonneg (he 3 2) (he 3 4) (he 3 5) (he 4 2) (he 4 4) (he 4 5) (he 5 2) (he 5 4) (he 5 5)
    simpa only [abs_neg, abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 0) (basis 0 1) (basis 0 4) (basis 1 0) (basis 1 1) (basis 1 4) (basis 2 0) (basis 2 1) (basis 2 4) entryBound entryBound_nonneg (he 0 0) (he 0 1) (he 0 4) (he 1 0) (he 1 1) (he 1 4) (he 2 0) (he 2 1) (he 2 4)
    have hb := abs_minor3 (basis 3 2) (basis 3 3) (basis 3 5) (basis 4 2) (basis 4 3) (basis 4 5) (basis 5 2) (basis 5 3) (basis 5 5) entryBound entryBound_nonneg (he 3 2) (he 3 3) (he 3 5) (he 4 2) (he 4 3) (he 4 5) (he 5 2) (he 5 3) (he 5 5)
    simpa only [abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 0) (basis 0 1) (basis 0 5) (basis 1 0) (basis 1 1) (basis 1 5) (basis 2 0) (basis 2 1) (basis 2 5) entryBound entryBound_nonneg (he 0 0) (he 0 1) (he 0 5) (he 1 0) (he 1 1) (he 1 5) (he 2 0) (he 2 1) (he 2 5)
    have hb := abs_minor3 (basis 3 2) (basis 3 3) (basis 3 4) (basis 4 2) (basis 4 3) (basis 4 4) (basis 5 2) (basis 5 3) (basis 5 4) entryBound entryBound_nonneg (he 3 2) (he 3 3) (he 3 4) (he 4 2) (he 4 3) (he 4 4) (he 5 2) (he 5 3) (he 5 4)
    simpa only [abs_neg, abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 0) (basis 0 2) (basis 0 3) (basis 1 0) (basis 1 2) (basis 1 3) (basis 2 0) (basis 2 2) (basis 2 3) entryBound entryBound_nonneg (he 0 0) (he 0 2) (he 0 3) (he 1 0) (he 1 2) (he 1 3) (he 2 0) (he 2 2) (he 2 3)
    have hb := abs_minor3 (basis 3 1) (basis 3 4) (basis 3 5) (basis 4 1) (basis 4 4) (basis 4 5) (basis 5 1) (basis 5 4) (basis 5 5) entryBound entryBound_nonneg (he 3 1) (he 3 4) (he 3 5) (he 4 1) (he 4 4) (he 4 5) (he 5 1) (he 5 4) (he 5 5)
    simpa only [abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 0) (basis 0 2) (basis 0 4) (basis 1 0) (basis 1 2) (basis 1 4) (basis 2 0) (basis 2 2) (basis 2 4) entryBound entryBound_nonneg (he 0 0) (he 0 2) (he 0 4) (he 1 0) (he 1 2) (he 1 4) (he 2 0) (he 2 2) (he 2 4)
    have hb := abs_minor3 (basis 3 1) (basis 3 3) (basis 3 5) (basis 4 1) (basis 4 3) (basis 4 5) (basis 5 1) (basis 5 3) (basis 5 5) entryBound entryBound_nonneg (he 3 1) (he 3 3) (he 3 5) (he 4 1) (he 4 3) (he 4 5) (he 5 1) (he 5 3) (he 5 5)
    simpa only [abs_neg, abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 0) (basis 0 2) (basis 0 5) (basis 1 0) (basis 1 2) (basis 1 5) (basis 2 0) (basis 2 2) (basis 2 5) entryBound entryBound_nonneg (he 0 0) (he 0 2) (he 0 5) (he 1 0) (he 1 2) (he 1 5) (he 2 0) (he 2 2) (he 2 5)
    have hb := abs_minor3 (basis 3 1) (basis 3 3) (basis 3 4) (basis 4 1) (basis 4 3) (basis 4 4) (basis 5 1) (basis 5 3) (basis 5 4) entryBound entryBound_nonneg (he 3 1) (he 3 3) (he 3 4) (he 4 1) (he 4 3) (he 4 4) (he 5 1) (he 5 3) (he 5 4)
    simpa only [abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 0) (basis 0 3) (basis 0 4) (basis 1 0) (basis 1 3) (basis 1 4) (basis 2 0) (basis 2 3) (basis 2 4) entryBound entryBound_nonneg (he 0 0) (he 0 3) (he 0 4) (he 1 0) (he 1 3) (he 1 4) (he 2 0) (he 2 3) (he 2 4)
    have hb := abs_minor3 (basis 3 1) (basis 3 2) (basis 3 5) (basis 4 1) (basis 4 2) (basis 4 5) (basis 5 1) (basis 5 2) (basis 5 5) entryBound entryBound_nonneg (he 3 1) (he 3 2) (he 3 5) (he 4 1) (he 4 2) (he 4 5) (he 5 1) (he 5 2) (he 5 5)
    simpa only [abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 0) (basis 0 3) (basis 0 5) (basis 1 0) (basis 1 3) (basis 1 5) (basis 2 0) (basis 2 3) (basis 2 5) entryBound entryBound_nonneg (he 0 0) (he 0 3) (he 0 5) (he 1 0) (he 1 3) (he 1 5) (he 2 0) (he 2 3) (he 2 5)
    have hb := abs_minor3 (basis 3 1) (basis 3 2) (basis 3 4) (basis 4 1) (basis 4 2) (basis 4 4) (basis 5 1) (basis 5 2) (basis 5 4) entryBound entryBound_nonneg (he 3 1) (he 3 2) (he 3 4) (he 4 1) (he 4 2) (he 4 4) (he 5 1) (he 5 2) (he 5 4)
    simpa only [abs_neg, abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 0) (basis 0 4) (basis 0 5) (basis 1 0) (basis 1 4) (basis 1 5) (basis 2 0) (basis 2 4) (basis 2 5) entryBound entryBound_nonneg (he 0 0) (he 0 4) (he 0 5) (he 1 0) (he 1 4) (he 1 5) (he 2 0) (he 2 4) (he 2 5)
    have hb := abs_minor3 (basis 3 1) (basis 3 2) (basis 3 3) (basis 4 1) (basis 4 2) (basis 4 3) (basis 5 1) (basis 5 2) (basis 5 3) entryBound entryBound_nonneg (he 3 1) (he 3 2) (he 3 3) (he 4 1) (he 4 2) (he 4 3) (he 5 1) (he 5 2) (he 5 3)
    simpa only [abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 1) (basis 0 2) (basis 0 3) (basis 1 1) (basis 1 2) (basis 1 3) (basis 2 1) (basis 2 2) (basis 2 3) entryBound entryBound_nonneg (he 0 1) (he 0 2) (he 0 3) (he 1 1) (he 1 2) (he 1 3) (he 2 1) (he 2 2) (he 2 3)
    have hb := abs_minor3 (basis 3 0) (basis 3 4) (basis 3 5) (basis 4 0) (basis 4 4) (basis 4 5) (basis 5 0) (basis 5 4) (basis 5 5) entryBound entryBound_nonneg (he 3 0) (he 3 4) (he 3 5) (he 4 0) (he 4 4) (he 4 5) (he 5 0) (he 5 4) (he 5 5)
    simpa only [abs_neg, abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 1) (basis 0 2) (basis 0 4) (basis 1 1) (basis 1 2) (basis 1 4) (basis 2 1) (basis 2 2) (basis 2 4) entryBound entryBound_nonneg (he 0 1) (he 0 2) (he 0 4) (he 1 1) (he 1 2) (he 1 4) (he 2 1) (he 2 2) (he 2 4)
    have hb := abs_minor3 (basis 3 0) (basis 3 3) (basis 3 5) (basis 4 0) (basis 4 3) (basis 4 5) (basis 5 0) (basis 5 3) (basis 5 5) entryBound entryBound_nonneg (he 3 0) (he 3 3) (he 3 5) (he 4 0) (he 4 3) (he 4 5) (he 5 0) (he 5 3) (he 5 5)
    simpa only [abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 1) (basis 0 2) (basis 0 5) (basis 1 1) (basis 1 2) (basis 1 5) (basis 2 1) (basis 2 2) (basis 2 5) entryBound entryBound_nonneg (he 0 1) (he 0 2) (he 0 5) (he 1 1) (he 1 2) (he 1 5) (he 2 1) (he 2 2) (he 2 5)
    have hb := abs_minor3 (basis 3 0) (basis 3 3) (basis 3 4) (basis 4 0) (basis 4 3) (basis 4 4) (basis 5 0) (basis 5 3) (basis 5 4) entryBound entryBound_nonneg (he 3 0) (he 3 3) (he 3 4) (he 4 0) (he 4 3) (he 4 4) (he 5 0) (he 5 3) (he 5 4)
    simpa only [abs_neg, abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 1) (basis 0 3) (basis 0 4) (basis 1 1) (basis 1 3) (basis 1 4) (basis 2 1) (basis 2 3) (basis 2 4) entryBound entryBound_nonneg (he 0 1) (he 0 3) (he 0 4) (he 1 1) (he 1 3) (he 1 4) (he 2 1) (he 2 3) (he 2 4)
    have hb := abs_minor3 (basis 3 0) (basis 3 2) (basis 3 5) (basis 4 0) (basis 4 2) (basis 4 5) (basis 5 0) (basis 5 2) (basis 5 5) entryBound entryBound_nonneg (he 3 0) (he 3 2) (he 3 5) (he 4 0) (he 4 2) (he 4 5) (he 5 0) (he 5 2) (he 5 5)
    simpa only [abs_neg, abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 1) (basis 0 3) (basis 0 5) (basis 1 1) (basis 1 3) (basis 1 5) (basis 2 1) (basis 2 3) (basis 2 5) entryBound entryBound_nonneg (he 0 1) (he 0 3) (he 0 5) (he 1 1) (he 1 3) (he 1 5) (he 2 1) (he 2 3) (he 2 5)
    have hb := abs_minor3 (basis 3 0) (basis 3 2) (basis 3 4) (basis 4 0) (basis 4 2) (basis 4 4) (basis 5 0) (basis 5 2) (basis 5 4) entryBound entryBound_nonneg (he 3 0) (he 3 2) (he 3 4) (he 4 0) (he 4 2) (he 4 4) (he 5 0) (he 5 2) (he 5 4)
    simpa only [abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 1) (basis 0 4) (basis 0 5) (basis 1 1) (basis 1 4) (basis 1 5) (basis 2 1) (basis 2 4) (basis 2 5) entryBound entryBound_nonneg (he 0 1) (he 0 4) (he 0 5) (he 1 1) (he 1 4) (he 1 5) (he 2 1) (he 2 4) (he 2 5)
    have hb := abs_minor3 (basis 3 0) (basis 3 2) (basis 3 3) (basis 4 0) (basis 4 2) (basis 4 3) (basis 5 0) (basis 5 2) (basis 5 3) entryBound entryBound_nonneg (he 3 0) (he 3 2) (he 3 3) (he 4 0) (he 4 2) (he 4 3) (he 5 0) (he 5 2) (he 5 3)
    simpa only [abs_neg, abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 2) (basis 0 3) (basis 0 4) (basis 1 2) (basis 1 3) (basis 1 4) (basis 2 2) (basis 2 3) (basis 2 4) entryBound entryBound_nonneg (he 0 2) (he 0 3) (he 0 4) (he 1 2) (he 1 3) (he 1 4) (he 2 2) (he 2 3) (he 2 4)
    have hb := abs_minor3 (basis 3 0) (basis 3 1) (basis 3 5) (basis 4 0) (basis 4 1) (basis 4 5) (basis 5 0) (basis 5 1) (basis 5 5) entryBound entryBound_nonneg (he 3 0) (he 3 1) (he 3 5) (he 4 0) (he 4 1) (he 4 5) (he 5 0) (he 5 1) (he 5 5)
    simpa only [abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 2) (basis 0 3) (basis 0 5) (basis 1 2) (basis 1 3) (basis 1 5) (basis 2 2) (basis 2 3) (basis 2 5) entryBound entryBound_nonneg (he 0 2) (he 0 3) (he 0 5) (he 1 2) (he 1 3) (he 1 5) (he 2 2) (he 2 3) (he 2 5)
    have hb := abs_minor3 (basis 3 0) (basis 3 1) (basis 3 4) (basis 4 0) (basis 4 1) (basis 4 4) (basis 5 0) (basis 5 1) (basis 5 4) entryBound entryBound_nonneg (he 3 0) (he 3 1) (he 3 4) (he 4 0) (he 4 1) (he 4 4) (he 5 0) (he 5 1) (he 5 4)
    simpa only [abs_neg, abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 2) (basis 0 4) (basis 0 5) (basis 1 2) (basis 1 4) (basis 1 5) (basis 2 2) (basis 2 4) (basis 2 5) entryBound entryBound_nonneg (he 0 2) (he 0 4) (he 0 5) (he 1 2) (he 1 4) (he 1 5) (he 2 2) (he 2 4) (he 2 5)
    have hb := abs_minor3 (basis 3 0) (basis 3 1) (basis 3 3) (basis 4 0) (basis 4 1) (basis 4 3) (basis 5 0) (basis 5 1) (basis 5 3) entryBound entryBound_nonneg (he 3 0) (he 3 1) (he 3 3) (he 4 0) (he 4 1) (he 4 3) (he 5 0) (he 5 1) (he 5 3)
    simpa only [abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · have ht := abs_minor3 (basis 0 3) (basis 0 4) (basis 0 5) (basis 1 3) (basis 1 4) (basis 1 5) (basis 2 3) (basis 2 4) (basis 2 5) entryBound entryBound_nonneg (he 0 3) (he 0 4) (he 0 5) (he 1 3) (he 1 4) (he 1 5) (he 2 3) (he 2 4) (he 2 5)
    have hb := abs_minor3 (basis 3 0) (basis 3 1) (basis 3 2) (basis 4 0) (basis 4 1) (basis 4 2) (basis 5 0) (basis 5 1) (basis 5 2) entryBound entryBound_nonneg (he 3 0) (he 3 1) (he 3 2) (he 4 0) (he 4 1) (he 4 2) (he 5 0) (he 5 1) (he 5 2)
    simpa only [abs_neg, abs_mul] using (mul_le_mul ht hb (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg entryBound_nonneg 3))).trans_eq (by ring : (6 * entryBound^3) * (6 * entryBound^3) = 36 * entryBound^6)
  · simp at hx

 theorem det128_bounds {p k : Nat} (hk0 : 0 < k) (hk6 : k ≤ 6) (hp : p ≤ 6)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    -(2:Int)^127 ≤ basis.det ∧ basis.det < 2^127 := by
  have he : |basis.det| ≤ 720 * entryBound^6 := by
    interval_cases k
    · rw [Matrix.det_fin_one]
      exact (entry_abs hp basis input 0 0).trans (by norm_num [entryBound])
    · exact (abs_det2 hp basis input).trans (by norm_num [entryBound])
    · exact (abs_det3 hp basis input).trans (by norm_num [entryBound])
    · exact (abs_det4 hp basis input).trans (by norm_num [entryBound])
    · exact (abs_det5 hp basis input).trans (by norm_num [entryBound])
    · exact abs_det6 hp basis input
  have hb : (720 : Int) * entryBound^6 < 2^127 := by norm_num [entryBound]
  constructor
  · have h := neg_abs_le basis.det
    omega
  · have h := le_abs_self basis.det
    omega

 theorem det23_bounds {p k : Nat} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hp : p ≤ 6)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    -(2:Int)^63 ≤ basis.det ∧ basis.det < 2^63 := by
  have he : |basis.det| ≤ 6 * entryBound^3 := by
    interval_cases k
    · exact (abs_det2 hp basis input).trans (by norm_num [entryBound])
    · exact abs_det3 hp basis input
  have hb : (6 : Int) * entryBound^3 < 2^63 := by norm_num [entryBound]
  constructor
  · have h := neg_abs_le basis.det
    omega
  · have h := le_abs_self basis.det
    omega

end HermiteSVP.RiscvChallenge
