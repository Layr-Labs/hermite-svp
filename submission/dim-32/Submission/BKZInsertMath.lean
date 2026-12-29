import Submission.BKZBlockQuality

/-! Local lattice and row-reconstruction lemmas for insertion followed by
dependent-row extraction. No assertion about a complete machine trace. -/
namespace HermiteSVP.Gen
open scoped BigOperators Classical
set_option maxHeartbeats 0

/-- Adding an integral combination of existing generators leaves the span unchanged. -/
theorem insert_span {d q : Nat} (B : Fin q → Fin d → Int) (x : Fin q → Int) :
    Submodule.span Int (insert (∑ i, x i • B i) (Set.range B)) =
    Submodule.span Int (Set.range B) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    rcases Set.mem_insert_iff.mp hv with h | h
    · subst v
      exact Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
    · exact Submodule.subset_span h
  · exact Submodule.span_mono (Set.subset_insert _ _)

/-- Removing an actual zero generator never changes the lattice. -/
theorem delete_zero_span {d : Nat} (S : Set (Fin d → Int)) :
    Submodule.span Int (insert 0 S) = Submodule.span Int S := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    rcases Set.mem_insert_iff.mp hv with h | h
    · subst v; exact Submodule.zero_mem _
    · exact Submodule.subset_span h
  · exact Submodule.span_mono (Set.subset_insert _ _)

/-- The coefficient bound also controls every intermediate prefix sum in the
RV64 multiply-add reconstruction. With stored entries at most 2^30, no
signed 64-bit overflow occurs, even before size reduction of the new row. -/
theorem insertion_sum_bound {q : Nat} (x b : Nat → Int)
    (hx : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ)^29)
    (hb : ∀ t < q, |b t| ≤ (2 : Int)^30) :
    ∀ m ≤ q, |∑ t ∈ Finset.range m, x t*b t| ≤ (2 : Int)^59 := by
  intro m hm
  have hxI : ∑ t ∈ Finset.range q, |x t| ≤ (2 : Int)^29 := by exact_mod_cast hx
  have hs : ∑ t ∈ Finset.range m, |x t| ≤ (2 : Int)^29 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (fun _ _ _ => abs_nonneg _)).trans hxI
  calc |∑ t ∈ Finset.range m, x t*b t|
      ≤ ∑ t ∈ Finset.range m, |x t*b t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range m, |x t| * (2 : Int)^30 := Finset.sum_le_sum fun t ht => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb t (lt_of_lt_of_le (Finset.mem_range.mp ht) hm)) (abs_nonneg _)
    _ = (∑ t ∈ Finset.range m, |x t|)*(2 : Int)^30 := by rw [Finset.sum_mul]
    _ ≤ (2 : Int)^29*(2 : Int)^30 := mul_le_mul_of_nonneg_right hs (by norm_num)
    _ = _ := by norm_num

theorem insertion_sum_fits {q : Nat} (x b : Nat → Int)
    (hx : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ)^29)
    (hb : ∀ t < q, |b t| ≤ (2 : Int)^30) (m : Nat) (hm : m ≤ q) :
    (BitVec.ofInt 64 (∑ t ∈ Finset.range m, x t*b t)).toInt = ∑ t ∈ Finset.range m, x t*b t := by
  have hh := abs_le.mp (insertion_sum_bound x b hx hb m hm)
  exact BitVec.toInt_ofInt_eq_self (by decide) (by norm_num at hh ⊢; omega) (by norm_num at hh ⊢; omega)

#print axioms insert_span
#print axioms delete_zero_span
#print axioms insertion_sum_fits
end HermiteSVP.Gen
