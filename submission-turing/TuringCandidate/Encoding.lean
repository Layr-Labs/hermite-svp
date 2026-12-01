import Challenge
import TuringCandidate.Defs
import TuringCandidate.Far
import TuringCandidate.Minkowski

/-!
# Bridges between the challenge statement and the abstract algorithm

* the columns of a full-rank basis are independent and span `InLattice`;
* the input length bounds the dimension and the bit length of every entry;
* hence the tower scale `2 ^ J` makes every scaled column `Far` (`far_colsOf`);
* a shortest nonzero lattice vector meets the challenge bound
  (`shortVector_of_shortest`).
-/

namespace HermiteSVP.Candidate

open Matrix

/-! ## Columns of the basis -/

theorem colMat_colsOf {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : colMat (colsOf B) n = B := by
  ext l i
  simp [colMat, colsOf]

theorem indep_colsOf {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hdet : B.det ≠ 0) :
    Indep (colsOf B) n := by
  apply Indep.of_mulVec
  intro a ha
  rw [colMat_colsOf] at ha
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet ha

theorem mem_lat_colsOf_iff {n : ℕ} (B : HermiteSVP.Basis n) (v : Vec n) :
    v ∈ lat (colsOf B) n ↔ HermiteSVP.InLattice B v := by
  rw [mem_lat_iff, colMat_colsOf]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun i => rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, funext ha⟩

/-- Independence passes to an initial segment of the generators. -/
theorem Indep.mono {n : ℕ} {G : ℕ → Vec n} {k k' : ℕ} (h : Indep G k') (hk : k ≤ k') :
    Indep G k := by
  intro z hz i hi
  have h1 : comb G k' (fun i => if i < k then z i else 0) = 0 := by
    rw [← hz]
    unfold comb
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr hk)]
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      simp only [if_pos hj']
    · intro j _ hj
      have hj' : ¬ j < k := fun h => hj (Finset.mem_range.mpr h)
      simp only [if_neg hj', zero_smul]
  have := h _ h1 i (lt_of_lt_of_le hi hk)
  simpa [hi] using this

/-! ## Input length -/

theorem length_le_length_flatMap {α β : Type*} (f : α → List β) (l : List α) (a : α)
    (ha : a ∈ l) : (f a).length ≤ (l.flatMap f).length := by
  rw [List.flatMap_def]
  exact (List.sublist_flatten_of_mem (List.mem_map_of_mem ha)).length_le

theorem length_le_length_flatMap_of_pos {α β : Type*} (f : α → List β) (l : List α)
    (hf : ∀ a ∈ l, 1 ≤ (f a).length) : l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := hf a (by simp)
    have h2 := ih fun b hb => hf b (by simp [hb])
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem length_encodeInt (x : ℤ) :
    (HermiteSVP.encodeInt x).length = 2 * (Nat.digits 2 x.natAbs).length + 2 := by
  simp [HermiteSVP.encodeInt, HermiteSVP.encodeNat]
  omega

theorem entries_lt_two_pow_length {n : ℕ} (B : HermiteSVP.Basis n) (i j : Fin n) :
    (B i j).natAbs < 2 ^ (HermiteSVP.encodeInput B).length := by
  have h1 : (HermiteSVP.encodeInt (B i j)).length ≤ (HermiteSVP.encodeInput B).length := by
    unfold HermiteSVP.encodeInput
    rw [List.length_append]
    refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (length_le_length_flatMap _ _ i (List.mem_finRange i))
    exact length_le_length_flatMap (fun j => HermiteSVP.encodeInt (B i j)) _ j
      (List.mem_finRange j)
  have h2 := Nat.lt_base_pow_length_digits (b := 2) (m := (B i j).natAbs) (by norm_num)
  refine lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) ?_)
  rw [length_encodeInt] at h1
  omega

theorem dim_le_length {n : ℕ} (B : HermiteSVP.Basis n) :
    n ≤ (HermiteSVP.encodeInput B).length := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · have hrow : n ≤ ((List.finRange n).flatMap fun j =>
        HermiteSVP.encodeInt (B ⟨0, hn⟩ j)).length := by
      have := length_le_length_flatMap_of_pos
        (fun j => HermiteSVP.encodeInt (B ⟨0, hn⟩ j)) (List.finRange n) (by
          intro a _
          rw [length_encodeInt]
          omega)
      simpa using this
    unfold HermiteSVP.encodeInput
    rw [List.length_append]
    refine le_trans hrow (le_trans ?_ (Nat.le_add_left _ _))
    exact length_le_length_flatMap
      (fun i => (List.finRange n).flatMap fun j => HermiteSVP.encodeInt (B i j)) _ ⟨0, hn⟩
      (List.mem_finRange _)

/-! ## Assembled bridges -/

/-- Assembled bridge used by the main proof. -/
theorem far_colsOf {n : ℕ} (B : HermiteSVP.Basis n) (hdet : B.det ≠ 0) (J : ℕ)
    (hJ : 8 * (HermiteSVP.encodeInput B).length ^ 2 ≤ J) :
    ∀ k < n, Far (lat (colsOf B) k) ((2 : ℤ) ^ J • colsOf B k) := by
  intro k hk
  refine far_of_bound ((indep_colsOf B hdet).mono hk) hk (HermiteSVP.encodeInput B).length
    ?_ (dim_le_length B) J hJ
  intro j hj i
  have hjn : j < n := lt_of_le_of_lt hj hk
  have : colsOf B j i = B i ⟨j, hjn⟩ := by simp [colsOf, hjn]
  rw [this]
  exact entries_lt_two_pow_length B i ⟨j, hjn⟩

theorem squaredNorm_eq_dotProduct {n : ℕ} (v : Vec n) : HermiteSVP.squaredNorm v = v ⬝ᵥ v := by
  simp [HermiteSVP.squaredNorm, dotProduct, sq]

/-- If `s` is a shortest nonzero lattice vector then it meets the challenge bound. -/
theorem shortVector_of_shortest {n : ℕ} (hn : 0 < n) (B : HermiteSVP.Basis n) (hdet : B.det ≠ 0)
    (s : Vec n) (hs : s ∈ lat (colsOf B) n) (hs0 : s ≠ 0)
    (hmin : ∀ y ∈ lat (colsOf B) n, y ≠ 0 → s ⬝ᵥ s ≤ y ⬝ᵥ y) :
    HermiteSVP.ShortVector B s := by
  obtain ⟨v, hv0, hvL, hvB⟩ := exists_shortVector hn B hdet
  refine ⟨hs0, (mem_lat_colsOf_iff B s).1 hs, ?_⟩
  have h1 : HermiteSVP.squaredNorm s ≤ HermiteSVP.squaredNorm v := by
    rw [squaredNorm_eq_dotProduct, squaredNorm_eq_dotProduct]
    exact hmin v ((mem_lat_colsOf_iff B v).2 hvL) hv0
  have h0 : 0 ≤ HermiteSVP.squaredNorm s := Finset.sum_nonneg fun i _ => sq_nonneg _
  exact le_trans (pow_le_pow_left₀ h0 h1 n) hvB

-- #print axioms far_colsOf
-- #print axioms shortVector_of_shortest

end HermiteSVP.Candidate
