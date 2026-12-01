import TuringCandidate.VoronoiLemma

/-!
# The slicer returns a shortest vector of `u + 2L`
-/

namespace HermiteSVP.Candidate

open Matrix

variable {n : ℕ}

/-! ## Membership in `2L` -/

theorem InTwo.add {L : AddSubgroup (Vec n)} {a b : Vec n} (ha : InTwo L a) (hb : InTwo L b) :
    InTwo L (a + b) := by
  obtain ⟨x, hx, rfl⟩ := inTwo_iff.1 ha
  obtain ⟨y, hy, rfl⟩ := inTwo_iff.1 hb
  exact inTwo_iff.2 ⟨x + y, L.add_mem hx hy, by abel⟩

theorem InTwo.neg {L : AddSubgroup (Vec n)} {a : Vec n} (ha : InTwo L a) : InTwo L (-a) := by
  obtain ⟨x, hx, rfl⟩ := inTwo_iff.1 ha
  exact inTwo_iff.2 ⟨-x, L.neg_mem hx, by abel⟩

theorem InTwo.sub {L : AddSubgroup (Vec n)} {a b : Vec n} (ha : InTwo L a) (hb : InTwo L b) :
    InTwo L (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem InTwo.mem {L : AddSubgroup (Vec n)} {a : Vec n} (ha : InTwo L a) : a ∈ L := by
  obtain ⟨x, hx, rfl⟩ := inTwo_iff.1 ha
  exact L.add_mem hx hx

theorem InTwo.mono {L L' : AddSubgroup (Vec n)} (h : L ≤ L') {a : Vec n} (ha : InTwo L a) :
    InTwo L' a := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact ⟨x, h hx, rfl⟩

theorem inTwo_zero (L : AddSubgroup (Vec n)) : InTwo L 0 :=
  ⟨0, L.zero_mem, by simp⟩

/-! ## The starting scale -/

theorem int_abs_le_mul_self (a : ℤ) : |a| ≤ a * a := by
  rw [← abs_mul_abs_self a]
  rcases eq_or_lt_of_le (abs_nonneg a) with h | h
  · rw [← h]; simp
  · nlinarith [Int.add_one_le_iff.2 h]

theorem cell_of_sum_abs (L : AddSubgroup (Vec n)) (u : Vec n) (M : ℤ)
    (hM : ∑ i, |u i| ≤ M) : Cell L (2 * M) u := by
  intro y _
  have hD := dot_self_nonneg y
  have h1 : u ⬝ᵥ y ≤ ∑ i, |u i| * (y ⬝ᵥ y) := by
    unfold dotProduct
    apply Finset.sum_le_sum
    intro i _
    have h2 : y i * y i ≤ ∑ j, y j * y j :=
      Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j))
        (Finset.mem_univ i)
    have h3 := int_abs_le_mul_self (y i)
    calc u i * y i ≤ |u i * y i| := le_abs_self _
      _ = |u i| * |y i| := abs_mul _ _
      _ ≤ |u i| * ∑ j, y j * y j :=
        mul_le_mul_of_nonneg_left (h3.trans h2) (abs_nonneg _)
  rw [← Finset.sum_mul] at h1
  have h4 := mul_le_mul_of_nonneg_right hM hD
  linarith

theorem sum_abs_le_startScale (u : Vec n) : ∑ i, |u i| ≤ (2 : ℤ) ^ startScale u := by
  have h : (∑ i, (u i).natAbs) ≤ 2 ^ startScale u := Nat.le_pow_clog (by norm_num) _
  have h' : ((∑ i, (u i).natAbs : ℕ) : ℤ) ≤ ((2 ^ startScale u : ℕ) : ℤ) := by exact_mod_cast h
  simpa [Nat.cast_sum] using h'

/-! ## The slicer -/

theorem slice_spec {G : ℕ → Vec n} {k : ℕ} {V : List (Vec n)} (hV : IsTable (lat G k) V) :
    ∀ (e : ℕ) (t : Vec n), Cell (lat G k) (2 * 2 ^ e) t →
      Cell (lat G k) 2 (slice V k e t) ∧ InTwo (lat G k) (slice V k e t - t) ∧
        (slice V k e t) ⬝ᵥ (slice V k e t) ≤ t ⬝ᵥ t := by
  intro e
  induction e with
  | zero =>
    intro t ht
    refine ⟨by simpa [slice] using ht, ?_, le_rfl⟩
    simp only [slice, sub_self]
    exact inTwo_zero _
  | succ e ih =>
    intro t ht
    obtain ⟨m, -, -, -, -, hc, ⟨x, hx, hxe⟩, hn⟩ :=
      stage_spec hV (s := 2 ^ (e + 1)) (by positivity) ht
    have hc' : Cell (lat G k) (2 * 2 ^ e) (stage V k (2 ^ (e + 1)) t) := by
      have e2 : (2 : ℤ) * 2 ^ e = 2 ^ (e + 1) := by rw [pow_succ, mul_comm]
      rw [e2]; exact hc
    obtain ⟨h1, h2, h3⟩ := ih _ hc'
    simp only [slice]
    refine ⟨h1, ?_, h3.trans hn⟩
    have h4 : InTwo (lat G k) (stage V k (2 ^ (e + 1)) t - t) := by
      rw [hxe]
      refine inTwo_iff.2 ⟨(2 : ℤ) ^ e • x, (lat G k).zsmul_mem hx _, ?_⟩
      rw [pow_succ, mul_two, add_smul]
    have := h2.add h4
    rwa [sub_add_sub_cancel] at this

theorem slicer_spec {G : ℕ → Vec n} {k : ℕ} {V : List (Vec n)} (hV : IsTable (lat G k) V)
    (u : Vec n) :
    Cell (lat G k) 2 (slicer V k u) ∧ InTwo (lat G k) (slicer V k u - u) ∧
      (slicer V k u) ⬝ᵥ (slicer V k u) ≤ u ⬝ᵥ u :=
  slice_spec hV (startScale u) u (cell_of_sum_abs _ u _ (sum_abs_le_startScale u))

/-- A vector of `Cell L 2` is a shortest element of its coset of `2L`. -/
theorem cell_two_min {L : AddSubgroup (Vec n)} {t : Vec n} (ht : Cell L 2 t) (y : Vec n)
    (hy : InTwo L (y - t)) : t ⬝ᵥ t ≤ y ⬝ᵥ y := by
  obtain ⟨x, hx, hxe⟩ := inTwo_iff.1 hy
  obtain rfl : y = x + x + t := eq_add_of_sub_eq hxe
  have h := ht (-x) (L.neg_mem hx)
  rw [dotProduct_neg, neg_dotProduct, dotProduct_neg, neg_neg] at h
  rw [dot_add_self, dot_add_self, add_dotProduct, dotProduct_comm x t]
  linarith

/-- Consequence: the slicer output is a shortest element of `u + 2L`. -/
theorem slicer_min {G : ℕ → Vec n} {k : ℕ} {V : List (Vec n)} (hV : IsTable (lat G k) V)
    (u y : Vec n) (hy : InTwo (lat G k) (y - u)) :
    (slicer V k u) ⬝ᵥ (slicer V k u) ≤ y ⬝ᵥ y := by
  obtain ⟨hc, h2, -⟩ := slicer_spec hV u
  apply cell_two_min hc
  have := hy.sub h2
  rwa [sub_sub_sub_cancel_right] at this

end HermiteSVP.Candidate
