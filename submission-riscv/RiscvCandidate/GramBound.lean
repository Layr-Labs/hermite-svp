import RiscvCandidate.HermiteFactor

/-!
The determinant-form LLL estimate from its Gram–Schmidt inequalities.
All arithmetic is rational, and the resulting `LLLLengthBound` is an exact
integer inequality. The algorithm proof must supply the Gram–Schmidt facts.
-/

namespace HermiteSVP.RiscvCandidate

theorem gram_growth (n : Nat) (g : Nat → Rat)
    (hstep : ∀ k : Nat, k + 1 < n → 5 * g k ≤ 8 * g (k + 1)) :
    ∀ k : Nat, k < n → (5 : Rat) ^ k * g 0 ≤ (8 : Rat) ^ k * g k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hi := ih (by omega)
    have hs := hstep k hk
    calc
      (5 : Rat) ^ (k + 1) * g 0 = 5 * (5 ^ k * g 0) := by ring
      _ ≤ 5 * (8 ^ k * g k) := mul_le_mul_of_nonneg_left hi (by norm_num)
      _ = 8 ^ k * (5 * g k) := by ring
      _ ≤ 8 ^ k * (8 * g (k + 1)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 8 ^ (k + 1) * g (k + 1) := by ring

theorem gram_product_bound (n : Nat) (g : Nat → Rat) (hg : 0 ≤ g 0)
    (hstep : ∀ k : Nat, k + 1 < n → 5 * g k ≤ 8 * g (k + 1)) :
    (5 : Rat) ^ hermiteExponent n * (g 0) ^ n ≤
      (8 : Rat) ^ hermiteExponent n * ∏ i : Fin n, g i.val := by
  have hsum : (∑ i : Fin n, i.val) = hermiteExponent n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
    rfl
  have hp := Finset.prod_le_prod
    (s := Finset.univ)
    (f := fun i : Fin n => (5 : Rat) ^ i.val * g 0)
    (g := fun i : Fin n => (8 : Rat) ^ i.val * g i.val)
    (fun i _ => by positivity)
    (fun i _ => gram_growth n g hstep i.val i.isLt)
  simpa only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsum] using hp

theorem lllLengthBound_of_gram {n : Nat} (basis : Basis n) (vector : Vector n)
    (g : Nat → Rat)
    (hfirst : g 0 = (squaredNorm vector : Rat))
    (hstep : ∀ k : Nat, k + 1 < n → 5 * g k ≤ 8 * g (k + 1))
    (hdet : (∏ i : Fin n, g i.val) = (basis.det : Rat) ^ 2) :
    LLLLengthBound basis vector := by
  have hn : 0 ≤ squaredNorm vector :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ g 0 := by
    rw [hfirst]
    exact_mod_cast hn
  have hp := gram_product_bound n g hg hstep
  rw [hfirst, hdet] at hp
  unfold LLLLengthBound
  exact_mod_cast hp

end HermiteSVP.RiscvCandidate
