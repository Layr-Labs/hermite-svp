import Submission.BKZDependentPotential

/-! Explicit swap and iteration accounting for the dependent LLL phase.
The initial-minor upper bound must be instantiated from the insertion
invariant when assembling the machine theorem. -/
namespace HermiteSVP.FP
open HermiteSVP.Gen
open scoped BigOperators Classical
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

theorem contraction693 : 2*999^693 < 1000^693 := by decide

theorem contraction_iter (p : Nat → Nat) (t : Nat)
    (hstep : ∀ i, i<t → 1000*p (i+1) ≤ 999*p i) :
    1000^t*p t ≤ 999^t*p 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp := ih (fun i hi => hstep i (by omega))
    have h := hstep t (by omega)
    calc
      1000^(t+1)*p (t+1) = 1000^t*(1000*p (t+1)) := by simp [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ 1000^t*(999*p t) := Nat.mul_le_mul_left _ h
      _ = 999*(1000^t*p t) := by ac_rfl
      _ ≤ 999*(999^t*p 0) := Nat.mul_le_mul_left _ hp
      _ = 999^(t+1)*p 0 := by simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm]

theorem half_block (p : Nat → Nat) (start : Nat)
    (hstep : ∀ i, i<693 → 1000*p (start+i+1) ≤ 999*p (start+i)) :
    2*p (start+693) ≤ p start := by
  have h := contraction_iter (fun i => p (start+i)) 693 (by
    intro i hi; simpa [Nat.add_assoc] using hstep i hi)
  have h1 := Nat.mul_le_mul_left 2 h
  have h2 := Nat.mul_le_mul_right (p start) (Nat.le_of_lt contraction693)
  have hh : 1000^693*(2*p (start+693)) ≤ 1000^693*p start := by
    change 2*(1000^693*p (start+693)) ≤ 2*(999^693*p (start+0)) at h1
    simp only [Nat.add_zero] at h1
    calc
      _ = 2*(1000^693*p (start+693)) := by ac_rfl
      _ ≤ 2*(999^693*p start) := h1
      _ = (2*999^693)*p start := by ac_rfl
      _ ≤ _ := h2
  exact Nat.le_of_mul_le_mul_left hh (by decide)

theorem half_iter (p : Nat → Nat) (r : Nat)
    (hstep : ∀ i, i<693*r → 1000*p (i+1) ≤ 999*p i) :
    2^r*p (693*r) ≤ p 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : 693*(r+1) = 693*r+693 := by omega
    have hb := half_block p (693*r) (fun i hi => hstep (693*r+i) (by omega))
    have hr := ih (fun i hi => hstep i (by omega))
    rw [he, Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hb) hr

theorem swap_count_from_phi {p : Nat → Nat} {b : Nat}
    (h0 : p 0 ≤ 2^b)
    (hpos : 0 < p (693*(b+1)))
    (hstep : ∀ i, i<693*(b+1) → 1000*p (i+1) ≤ 999*p i) : False := by
  have hh := half_iter p (b+1) hstep
  have hm := Nat.mul_le_mul_left (2^(b+1)) (show 1 ≤ p (693*(b+1)) by omega)
  simp only [Nat.mul_one] at hm
  have hlt : 2^b < (2 : Nat)^(b+1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  exact (Nat.not_le_of_lt hlt) (hm.trans (hh.trans h0))

/-- If every initial leading Gram determinant is at most 2^(53*m),
the rank-32 expanded potential costs at most 28,016 bits. -/
theorem depPhi_initial_24 {k : Nat} (B : Fin k → Fin k → Int)
    (hk : k ≤ 33)
    (h : ∀ m ∈ Finset.Ico 1 k, bD (gramMat B) m ≤ (2 : Int)^(53*m)) :
    depPhi B ≤ (2 : Int)^28016 := by
  have hs : ∑ m ∈ Finset.Ico 1 k, (53*m+1) ≤ ∑ m ∈ Finset.Ico 1 33, (53*m+1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1, by have := (Finset.mem_Ico.mp hm).2; omega⟩
    · intro m _ _; omega
  have hsum : ∑ m ∈ Finset.Ico 1 33, (53*m+1) = 28016 := by decide
  rw [hsum] at hs
  exact (depPhi_le_pow B 53 h).trans (pow_le_pow_right₀ (by decide : (1 : Int) ≤ 2) hs)

/-- Before zero-row removal, fewer than 19,415,781 swaps are possible
under the stated initial-minor bound. All intermediate matrices may be
singular. Non-swap size reductions can be included by grouping each one
with the subsequent swap using depPhi_rowUpdate. -/
theorem depPhi_swap_bound_24 {k : Nat} (B : Nat → Fin k → Fin k → Int)
    (hk : k ≤ 33)
    (h0 : ∀ m ∈ Finset.Ico 1 k, bD (gramMat (B 0)) m ≤ (2 : Int)^(53*m))
    (hstep : ∀ s < 19415781, 1000 * depPhi (B (s+1)) ≤ 999 * depPhi (B s)) :
    False := by
  let p := fun s => (depPhi (B s)).toNat
  have hp : ∀ s, (p s : Int) = depPhi (B s) := fun s => Int.toNat_of_nonneg (depPhi_pos _).le
  have h0' : p 0 ≤ 2^28016 := by
    exact_mod_cast (show (p 0 : Int) ≤ (2 : Int)^28016 by rw [hp]; exact depPhi_initial_24 _ hk h0)
  have hpos : 0 < p 19415781 := by
    exact_mod_cast (show (0 : Int) < (p 19415781 : Int) by rw [hp]; exact depPhi_pos _)
  have hstep' : ∀ s < 19415781, 1000*p (s+1) ≤ 999*p s := by
    intro s hs
    exact_mod_cast (show (1000 : Int)*(p (s+1) : Int) ≤ 999*(p s : Int) by simp only [hp]; exact hstep s hs)
  exact swap_count_from_phi (b := 28016) h0' hpos hstep'

/-- The scan index can advance, retreat by at most one on a charged swap,
or remain fixed when an actual zero row is removed. Each such loop
iteration strictly decreases the accounting budget. -/
def depLoopBudget (swaps rows i : Nat) := 2*swaps + (rows-i)

theorem depLoopBudget_pass {swaps rows i : Nat} (hi : i < rows) :
    depLoopBudget swaps rows (i+1) < depLoopBudget swaps rows i := by
  unfold depLoopBudget; omega

theorem depLoopBudget_swap {swaps rows i j : Nat}
    (hs : 0 < swaps) (hi : i ≤ rows) (hj : i ≤ j+1) :
    depLoopBudget (swaps-1) rows j < depLoopBudget swaps rows i := by
  unfold depLoopBudget; omega

theorem depLoopBudget_delete {swaps rows i : Nat} (hi : i < rows) :
    depLoopBudget swaps (rows-1) i < depLoopBudget swaps rows i := by
  unfold depLoopBudget; omega

#print axioms depPhi_initial_24
#print axioms depPhi_swap_bound_24
#print axioms depLoopBudget_pass
#print axioms depLoopBudget_swap
#print axioms depLoopBudget_delete

end HermiteSVP.FP
