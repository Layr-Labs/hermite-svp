import Challenge

/-!
# `GammaA` — Lemma A and its strict refinement (pure `Int`)

Let `(u, v)` be a Gauss-reduced pair: `N = |u|² ≥ 1`, `Mv = |v|² ≥ N`, `t = u·v` with
`2|t| ≤ N`, and `D = det(u, v)`, so that `D² = N·Mv - t²`.

* `lemA`        : `4D² ≥ 3N² + 2N - 1`.
* `lemA_strict` : the same with `+4N-4` in place of `+2N-1`, **unless** the configuration
  is the single extremal one `Mv = N ∧ 2|t| = N - 1` (which forces `N` odd).

Writing `Mv = N + m` with `m ≥ 0`,
`4D² = 4N(N+m) - 4t² = 3N² + 4Nm + (N - 2t)(N + 2t)`.
`m ≥ 1` already gives `4D² ≥ 3N² + 4N`. For `m = 0` the slack is `(N-2t)(N+2t)`:
`2|t| = N` collapses it to `4D² = 3N²`, i.e. `(2D)² = 3N²`, impossible for `N ≥ 1`
because `3` is not a square; otherwise `2|t| ≤ N - 1` leaves `≥ 2N - 1`, and when `N`
is even `2t` is even too, so `2|t| ≤ N - 2` and the slack is `≥ 4N - 4`.
-/

namespace HermiteSVP.WorldRecord

/-! ## `3` is not a perfect square -/

/-- `3` is prime in `ℤ`, so it divides any integer whose square it divides. -/
private theorem three_dvd_of_dvd_sq {x : Int} (h : (3 : Int) ∣ x ^ 2) : (3 : Int) ∣ x :=
  Int.prime_three.dvd_of_dvd_pow h

/-- Infinite descent on `|k|`. -/
private theorem no_three_square_aux :
    ∀ n : Nat, ∀ D k : Int, k.natAbs ≤ n → D ^ 2 = 3 * k ^ 2 → k = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D k hk h
    by_contra hk0
    -- `3 ∣ D² = 3k²`, so `3 ∣ D`; write `D = 3e`.
    obtain ⟨e, he⟩ := three_dvd_of_dvd_sq (x := D) ⟨k ^ 2, h⟩
    have h2 : k ^ 2 = 3 * e ^ 2 := by
      refine mul_left_cancel₀ (by norm_num : (3 : Int) ≠ 0) ?_
      rw [he] at h
      linear_combination -h
    -- hence `3 ∣ k²`, so `3 ∣ k`; write `k = 3f`.
    obtain ⟨f, hf⟩ := three_dvd_of_dvd_sq (x := k) ⟨e ^ 2, h2⟩
    have h3 : e ^ 2 = 3 * f ^ 2 := by
      refine mul_left_cancel₀ (by norm_num : (3 : Int) ≠ 0) ?_
      rw [hf] at h2
      linear_combination -h2
    -- `|f| < |k| ≤ n`, so the induction hypothesis applies and forces `f = 0`.
    have hkn : k.natAbs = 3 * f.natAbs := by
      rw [hf, Int.natAbs_mul]
      norm_num
    have hkne : k.natAbs ≠ 0 := fun hh => hk0 (Int.natAbs_eq_zero.mp hh)
    have hlt : f.natAbs < n := by omega
    exact hk0 (by rw [hf, ih f.natAbs hlt e f le_rfl h3, mul_zero])

/-- No nonzero integer pair satisfies `D² = 3k²`. This is what rules out the
`Mv = N`, `2|t| = N` configuration, where `D² = 3·(N/2)²`. -/
theorem no_three_square {D k : Int} (h : D ^ 2 = 3 * k ^ 2) : k = 0 :=
  no_three_square_aux k.natAbs D k le_rfl h

/-! ## Lemma A — the bound that holds for every `N ≥ 1` -/

/-- The `2|t| = N`, `Mv = N` configuration is impossible: it forces `(2D)² = 3N²`. -/
private theorem extremal_absurd {N t D : Int} (hN : 1 ≤ N) (hD : D ^ 2 = N * N - t ^ 2)
    (h4 : 4 * t ^ 2 = N ^ 2) : False := by
  have key : (2 * D) ^ 2 = 3 * N ^ 2 := by linear_combination 4 * hD - h4
  have hN0 : N = 0 := no_three_square key
  omega

/-- `4D² ≥ 3N² + 2N - 1` for every Gauss-reduced pair with `N ≥ 1`. -/
theorem lemA {N Mv t D : Int} (hN : 1 ≤ N) (hMv : N ≤ Mv)
    (hlo : -N ≤ 2 * t) (hhi : 2 * t ≤ N) (hD : D ^ 2 = N * Mv - t ^ 2) :
    3 * N ^ 2 + 2 * N - 1 ≤ 4 * D ^ 2 := by
  rcases eq_or_lt_of_le hMv with hm | hm
  · -- `Mv = N`: the whole slack is `(N - 2t)(N + 2t)`.
    rw [← hm] at hD
    rcases eq_or_lt_of_le hhi with h1 | h1
    · exact (extremal_absurd hN hD (by linear_combination (2 * t + N) * h1)).elim
    rcases eq_or_lt_of_le hlo with h2 | h2
    · exact (extremal_absurd hN hD (by linear_combination (N - 2 * t) * h2)).elim
    · -- `1 - N ≤ 2t ≤ N - 1`, so `(N-2t)(N+2t) ≥ 2N - 1`.
      nlinarith [mul_nonneg (show (0 : Int) ≤ N - 2 * t - 1 by omega)
        (show (0 : Int) ≤ N + 2 * t - 1 by omega)]
  · -- `N < Mv`: already `4D² ≥ 3N² + 4N`.
    nlinarith [mul_nonneg (show (0 : Int) ≤ N by omega) (show (0 : Int) ≤ Mv - N - 1 by omega),
      mul_nonneg (show (0 : Int) ≤ N - 2 * t by omega) (show (0 : Int) ≤ N + 2 * t by omega)]

/-- The refinement of `lemA`: the stronger bound holds **unless** the configuration is
the extremal `Mv = N`, `2|t| = N - 1`. -/
theorem lemA_strict {N Mv t D : Int} (hN : 1 ≤ N) (hMv : N ≤ Mv)
    (hlo : -N ≤ 2 * t) (hhi : 2 * t ≤ N) (hD : D ^ 2 = N * Mv - t ^ 2) :
    3 * N ^ 2 + 4 * N - 4 ≤ 4 * D ^ 2 ∨ (Mv = N ∧ (2 * t = N - 1 ∨ 2 * t = 1 - N)) := by
  rcases eq_or_lt_of_le hMv with hm | hm
  · -- `Mv = N`: the whole slack is `(N - 2t)(N + 2t)`.
    rw [← hm] at hD
    rcases eq_or_lt_of_le hhi with h1 | h1
    · exact (extremal_absurd hN hD (by linear_combination (2 * t + N) * h1)).elim
    rcases eq_or_lt_of_le hlo with h2 | h2
    · exact (extremal_absurd hN hD (by linear_combination (N - 2 * t) * h2)).elim
    by_cases e1 : 2 * t = N - 1
    · exact Or.inr ⟨hm.symm, Or.inl e1⟩
    by_cases e2 : 2 * t = 1 - N
    · exact Or.inr ⟨hm.symm, Or.inr e2⟩
    · -- `2 - N ≤ 2t ≤ N - 2`, so `(N-2t)(N+2t) ≥ 4N - 4`.
      refine Or.inl ?_
      nlinarith [mul_nonneg (show (0 : Int) ≤ N - 2 * t - 2 by omega)
        (show (0 : Int) ≤ N + 2 * t - 2 by omega)]
  · -- `N < Mv`: already `4D² ≥ 3N² + 4N`.
    refine Or.inl ?_
    nlinarith [mul_nonneg (show (0 : Int) ≤ N by omega) (show (0 : Int) ≤ Mv - N - 1 by omega),
      mul_nonneg (show (0 : Int) ≤ N - 2 * t by omega) (show (0 : Int) ≤ N + 2 * t by omega)]

end HermiteSVP.WorldRecord
