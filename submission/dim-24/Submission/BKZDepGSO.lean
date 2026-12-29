import Submission.BKZDependentSize
namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0

/-- Gram–Schmidt orthogonality also holds when some earlier vectors
are zero: the zero projection is defined by the field's zero inverse. -/
theorem dep_orth_all {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k) :
    ∀ j (hj : j < i), gsDot (bStar B i hi) (bStar B j (by omega)) = 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro l hl
    rw [show bStar B i hi = fun r => (B ⟨i, hi⟩ r : ℚ) -
          ∑ t : Fin i, gsMuQ B i t.val hi (by omega) * bStar B t.val (by omega) r from by
            funext r; rw [bStar]; rfl]
    rw [gsDot_sub_left, gsDot_sum_left]
    have hsum : ∑ t : Fin i,
          gsDot (fun r => gsMuQ B i t.val hi (by omega) * bStar B t.val (by omega) r)
            (bStar B l (by omega)) =
          gsDot (fun r => (B ⟨i, hi⟩ r : ℚ)) (bStar B l (by omega)) := by
        rw [Finset.sum_eq_single ⟨l, hl⟩]
        · rw [gsDot_smul_left, gsMuQ]
          by_cases hzero : bStar B l (by omega) = 0
          · rw [hzero]; simp [gsDot]
          · have hpos_l : gsDot (bStar B l (by omega)) (bStar B l (by omega)) ≠ 0 :=
              (gsDot_self_pos_of_ne hzero).ne'
            field_simp
        · intro t _ hne
          rw [gsDot_smul_left]
          have htv : t.val ≠ l := fun h => hne (Fin.ext h)
          by_cases hlt : t.val < l
          · rw [gsDot_comm, ih l hl (by omega) t.val hlt, mul_zero]
          · rw [ih t.val t.isLt (by omega) l (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, sub_self]


/-- Prefix span, allowing arbitrary dependent or zero rows. -/
def depPrefixSpan {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) : Submodule ℚ (Fin k → ℚ) :=
  Submodule.span ℚ {v | ∃ (j : Fin k), j.val < i ∧ v = fun r => (B j r : ℚ)}

theorem depPrefixSpan_mono {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat} (h : i ≤ j) :
    depPrefixSpan B i ≤ depPrefixSpan B j := by
  apply Submodule.span_mono
  rintro v ⟨t,ht,rfl⟩
  exact ⟨t,by omega,rfl⟩

theorem dep_row_mem {k : Nat} (B : Fin k → Fin k → Int) {i : Nat} (t : Fin k) (ht : t.val < i) :
    (fun r => (B t r : ℚ)) ∈ depPrefixSpan B i :=
  Submodule.subset_span ⟨t,ht,rfl⟩

theorem dep_bStar_mem {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k) :
    bStar B i hi ∈ depPrefixSpan B (i+1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [show bStar B i hi = (fun r => (B ⟨i,hi⟩ r : ℚ)) -
        ∑ t : Fin i, gsMuQ B i t.val hi (by omega) • bStar B t.val (by omega) from by
          funext r; rw [bStar]; simp [gsMuQ,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]]
    apply Submodule.sub_mem
    · exact dep_row_mem B ⟨i,hi⟩ (by simp)
    · apply Submodule.sum_mem
      intro t _
      apply Submodule.smul_mem
      exact depPrefixSpan_mono B (by omega) (ih t.val t.isLt (by omega))

theorem dep_residual_mem {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k) :
    (fun r => (B ⟨i,hi⟩ r : ℚ)) - bStar B i hi ∈ depPrefixSpan B i := by
  rw [show (fun r => (B ⟨i,hi⟩ r : ℚ)) - bStar B i hi =
      ∑ t : Fin i, gsMuQ B i t.val hi (by omega) • bStar B t.val (by omega) from by
        funext r; rw [bStar]; simp [gsMuQ,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]]
  apply Submodule.sum_mem
  intro t _
  apply Submodule.smul_mem
  exact depPrefixSpan_mono B (by omega) (dep_bStar_mem B t.val (by omega))

/-- Orthogonality to every vector in the earlier row span. -/
theorem dep_orth_span {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k)
    (v : Fin k → ℚ) (hv : v ∈ depPrefixSpan B i) :
    gsDot v (bStar B i hi) = 0 := by
  change v ∈ Submodule.span ℚ _ at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht,rfl⟩ := hx
    rw [show (fun r => (B t r : ℚ)) = fun r => bStar B t.val t.isLt r +
        ∑ l : Fin t.val, gsMuQ B t.val l.val t.isLt (by omega) * bStar B l.val (by omega) r from by
          funext r; exact row_eq_bStar_sum B t.isLt r]
    have hsplit : gsDot (fun r => bStar B t.val t.isLt r +
        ∑ l : Fin t.val, gsMuQ B t.val l.val t.isLt (by omega) * bStar B l.val (by omega) r)
        (bStar B i hi) =
      gsDot (bStar B t.val t.isLt) (bStar B i hi) +
        ∑ l : Fin t.val, gsMuQ B t.val l.val t.isLt (by omega) *
          gsDot (bStar B l.val (by omega)) (bStar B i hi) := by
      simp only [gsDot,add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit,gsDot_comm,dep_orth_all B i hi t.val ht,zero_add]
    exact Finset.sum_eq_zero fun l _ => by
      rw [gsDot_comm,dep_orth_all B i hi l.val (by omega),mul_zero]
  | zero => simp [gsDot]
  | add x y _ _ hx hy =>
    have h : gsDot (x+y) (bStar B i hi) = gsDot x (bStar B i hi) + gsDot y (bStar B i hi) := by
      simp [gsDot,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    rw [h,hx,hy,zero_add]
  | smul a x _ hx =>
    rw [show a • x = fun r => a * x r from rfl,gsDot_smul_left,hx,mul_zero]

/-- Characterization of the pivot by its residual and orthogonality.
It is independent of the particular generators used for the prefix. -/
theorem dep_bStar_unique {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k)
    (u : Fin k → ℚ)
    (hu : (fun r => (B ⟨i,hi⟩ r : ℚ))-u ∈ depPrefixSpan B i)
    (ho : ∀ v ∈ depPrefixSpan B i, gsDot v u = 0) :
    u = bStar B i hi := by
  have hd : u - bStar B i hi ∈ depPrefixSpan B i := by
    have hh := Submodule.sub_mem (depPrefixSpan B i) (dep_residual_mem B i hi) hu
    convert hh using 1
    abel
  have h1 := ho _ hd
  have h2 := dep_orth_span B i hi _ hd
  have hz : gsDot (u-bStar B i hi) (u-bStar B i hi) = 0 := by
    rw [gsDot_comm,show u-bStar B i hi = fun r => u r - bStar B i hi r from rfl,gsDot_sub_left,
      gsDot_comm u, gsDot_comm (bStar B i hi),← show u-bStar B i hi = (fun r => u r - bStar B i hi r) from rfl,h1,h2,sub_self]
  by_contra hne
  exact (gsDot_self_pos_of_ne (sub_ne_zero.mpr hne)).ne' hz

/-- The orthogonal projection residual has minimum squared norm
among all residuals obtained by subtracting an earlier-row combination. -/
theorem dep_gso_min {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k)
    (u : Fin k → ℚ)
    (hu : (fun r => (B ⟨i,hi⟩ r : ℚ))-u ∈ depPrefixSpan B i) :
    gsSqQ B i hi ≤ gsDot u u := by
  let v := u-bStar B i hi
  have hd : v ∈ depPrefixSpan B i := by
    have hh := Submodule.sub_mem (depPrefixSpan B i) (dep_residual_mem B i hi) hu
    convert hh using 1
    dsimp [v]; abel
  have hzero := dep_orth_span B i hi v hd
  have hu' : u = bStar B i hi + v := by dsimp [v]; abel
  conv_rhs => rw [hu']
  simp only [gsSqQ,gsDot,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  have h1 : ∑ r : Fin k, v r * bStar B i hi r = 0 := hzero
  have h2 : ∑ r : Fin k, bStar B i hi r * v r = 0 := by
    simpa only [gsDot] using (gsDot_comm (bStar B i hi) v).trans hzero
  rw [h1,h2]
  have hn := gsDot_self_nonneg v
  unfold gsDot at hn
  linarith

theorem dep_rowUpdate_span_le {k : Nat} (B : Fin k → Fin k → Int)
    (i j : Fin k) (hji : j.val < i.val) (q : Int) (n : Nat) :
    depPrefixSpan (rowUpdate B i j q) n ≤ depPrefixSpan B n := by
  apply Submodule.span_le.mpr
  rintro v ⟨t,ht,rfl⟩
  by_cases hti : t = i
  · subst t
    have he : (fun r => (rowUpdate B i j q i r : ℚ)) =
      (fun r => (B i r : ℚ)) - (q : ℚ) • (fun r => (B j r : ℚ)) := by
      funext r; simp [rowUpdate]
    rw [he]
    exact Submodule.sub_mem _ (dep_row_mem B i ht)
      (Submodule.smul_mem _ _ (dep_row_mem B j (by omega)))
  · change (fun r => (rowUpdate B i j q t r : ℚ)) ∈ depPrefixSpan B n
    simpa only [rowUpdate,if_neg hti] using dep_row_mem B t ht

theorem dep_rowUpdate_span {k : Nat} (B : Fin k → Fin k → Int)
    (i j : Fin k) (hji : j.val < i.val) (q : Int) (n : Nat) :
    depPrefixSpan (rowUpdate B i j q) n = depPrefixSpan B n := by
  apply le_antisymm (dep_rowUpdate_span_le B i j hji q n)
  have he : rowUpdate (rowUpdate B i j q) i j (-q) = B := by
    have hne : j ≠ i := by intro h; rw [h] at hji; omega
    funext a r; by_cases ha : a = i
    · subst a; simp [rowUpdate,hne]
    · simp [rowUpdate,ha]
  have hh := dep_rowUpdate_span_le (rowUpdate B i j q) i j hji (-q) n
  rwa [he] at hh

/-- All GSO squares are preserved by size reduction, even past a
dependent pivot. This avoids division by a vanishing leading minor. -/
theorem dep_rowUpdate_gso_all {k : Nat} (B : Fin k → Fin k → Int)
    (i j : Fin k) (hji : j.val < i.val) (q : Int) (t : Nat) (ht : t < k) :
    gsSqQ (rowUpdate B i j q) t ht = gsSqQ B t ht := by
  have hs := dep_rowUpdate_span B i j hji q t
  have he := dep_bStar_unique (rowUpdate B i j q) t ht (bStar B t ht) (by
    rw [hs]
    by_cases hti : (⟨t,ht⟩ : Fin k) = i
    · have htv : t = i.val := congrArg Fin.val hti
      have hrow : (fun r => (rowUpdate B i j q ⟨t,ht⟩ r : ℚ)) =
          (fun r => (B ⟨t,ht⟩ r : ℚ)) - (q : ℚ) • (fun r => (B j r : ℚ)) := by
        funext r
        simp [rowUpdate,hti]
      rw [hrow,sub_right_comm]
      exact Submodule.sub_mem _ (dep_residual_mem B t ht) (Submodule.smul_mem _ _ (dep_row_mem B j (by omega)))
    · simpa only [rowUpdate,if_neg hti] using dep_residual_mem B t ht)
    (by intro v hv; rw [hs] at hv; exact dep_orth_span B t ht v hv)
  unfold gsSqQ; rw [← he]

#print axioms dep_orth_all
#print axioms dep_bStar_unique
#print axioms dep_rowUpdate_gso_all
#print axioms dep_gso_min
end HermiteSVP.FP
