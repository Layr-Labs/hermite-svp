import Submission.LLLMath

/-! Exact bit-width overflow bounds for `dim-4` Bareiss LLL and enumeration.

Every input entry satisfies `|B i r| < 2^17`, so initially `G i i < 4 * 2^34 = 2^36`.
Under the loop invariant `∀ l < k, gsNorm G l ≤ 2^36` (preserved by `rowUpdate_bD` and
`rowSwap_gsNorm_le`) and `∀ i < k, G i i ≤ 2^37` (true initially and whenever rows `< s3`
are size-reduced and row `s3` is original or swapped from `s3 ± 1`):
- `|G i j| < 2^37`
- `1 ≤ bD G m ≤ 2^(36 * m)` (`≤ 2^144` for `m ≤ 4`; initially `P0 = d1*d2*d3 < 2^216`)
- `|bminor G i j m| ≤ bD G m * 2^37 ≤ 2^(36*m + 37)` (`≤ 2^145` for `m ≤ 3`)
- Bareiss intermediate `d[m+1] * bminor[i,j,m] - lam[i,m] * lam[j,m]` fits in `±2^219 << 2^255`
- Lovász LHS/RHS fit in `2^219 << 2^255`
- `sr_loop` size-reduction `|q| < 2^21`, transient `|B[s3][r]| < 2^40 << 2^63`,
  transient `|lam[s3][m]| < 2^130 << 2^255`
- Enumeration `|x_j| ≤ 5`, `n2 < 2^46 << 2^63`, output `|v_r| < 2^24 << 2^63`.
-/

namespace HermiteSVP.Dim4

/-- Rational Cauchy–Schwarz in `Fin k`. -/
private theorem q_cs {k : Nat} (u v : Fin k → ℚ) :
    (∑ r : Fin k, u r * v r) ^ 2 ≤ (∑ r : Fin k, u r ^ 2) * (∑ r : Fin k, v r ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Integer Cauchy–Schwarz for `gramMat B`. -/
theorem gramMat_cs {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) :
    gramMat B i j ^ 2 ≤ gramMat B i i * gramMat B j j := by
  have hQ := q_cs (fun r => (B i r : ℚ)) (fun r => (B j r : ℚ))
  have : ((gramMat B i j : Int) : ℚ) ^ 2 ≤ ((gramMat B i i * gramMat B j j : Int) : ℚ) := by
    simpa [gramMat, vdot, sq] using hQ
  exact_mod_cast this

/-- `bminor` Cauchy–Schwarz and projection monotonicity for `m = 0, 1, 2`. -/
theorem bminor_cs {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 1 ≤ k ∧ k ≤ 4) {m i j : Nat} (hm : m ≤ 2) (hi : i < k) (hj : j < k) (hmi : m ≤ i) (hmj : m ≤ j) :
    bminor (gramMat B) i j m ^ 2 ≤ bminor (gramMat B) i i m * bminor (gramMat B) j j m := by
  let G := gramMat B
  have hpos : ∀ s ≤ k, 0 < bD G s := fun _ hs => bD_pos B hdet hk hs
  have hsym : ∀ a b : Fin k, G a b = G b a := fun a b => by simp [G, gramMat, vdot, mul_comm]
  interval_cases m
  · simpa [bminor, hi, hj] using gramMat_cs B ⟨i, hi⟩ ⟨j, hj⟩
  · have h0k : 0 < k := by omega
    let b0 : Fin k → ℚ := fun r => (B ⟨0, h0k⟩ r : ℚ)
    have hd1 : 0 < (bD G 1 : ℚ) := by exact_mod_cast hpos 1 (by omega)
    have hb0 : (∑ r : Fin k, b0 r * b0 r) = (bD G 1 : ℚ) := by
      simp [bD, bminor, G, gramMat, vdot, b0, h0k]
    let p (a : Nat) (ha : a < k) : Fin k → ℚ := fun r =>
      (B ⟨a, ha⟩ r : ℚ) - ((G ⟨a, ha⟩ ⟨0, h0k⟩ : ℚ) / (bD G 1 : ℚ)) * b0 r
    have hdot : ∀ (a b : Nat) (ha : a < k) (hb : b < k),
        (bD G 1 : ℚ) * (∑ r : Fin k, p a ha r * p b hb r) = (bminor G a b 1 : ℚ) := by
      intro a b ha hb
      have hba : (∑ r : Fin k, (B ⟨a, ha⟩ r : ℚ) * (B ⟨b, hb⟩ r : ℚ)) = (G ⟨a, ha⟩ ⟨b, hb⟩ : ℚ) := by
        simp [G, gramMat, vdot]
      have ha0 : (∑ r : Fin k, (B ⟨a, ha⟩ r : ℚ) * b0 r) = (G ⟨a, ha⟩ ⟨0, h0k⟩ : ℚ) := by
        simp [G, gramMat, vdot, b0]
      have h0b : (∑ r : Fin k, b0 r * (B ⟨b, hb⟩ r : ℚ)) = (G ⟨0, h0k⟩ ⟨b, hb⟩ : ℚ) := by
        simp [G, gramMat, vdot, b0]
      have hexp : ∑ r : Fin k, p a ha r * p b hb r =
          (∑ r : Fin k, (B ⟨a, ha⟩ r : ℚ) * (B ⟨b, hb⟩ r : ℚ)) -
          ((G ⟨b, hb⟩ ⟨0, h0k⟩ : ℚ) / (bD G 1 : ℚ)) * (∑ r : Fin k, (B ⟨a, ha⟩ r : ℚ) * b0 r) -
          ((G ⟨a, ha⟩ ⟨0, h0k⟩ : ℚ) / (bD G 1 : ℚ)) * (∑ r : Fin k, b0 r * (B ⟨b, hb⟩ r : ℚ)) +
          ((G ⟨a, ha⟩ ⟨0, h0k⟩ : ℚ) / (bD G 1 : ℚ)) * ((G ⟨b, hb⟩ ⟨0, h0k⟩ : ℚ) / (bD G 1 : ℚ)) *
            (∑ r : Fin k, b0 r * b0 r) := by
        simp only [p, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hexp, hba, ha0, h0b, hb0]
      simp only [bD, bminor, det2, h0k, ha, hb, and_self, dite_true] at hd1 ⊢
      rw [hsym ⟨b, hb⟩ ⟨0, h0k⟩]; field_simp
      rw [show (G ⟨0, h0k⟩ ⟨0, h0k⟩ : ℚ) * (G ⟨a, ha⟩ ⟨b, hb⟩ : ℚ) - (G ⟨0, h0k⟩ ⟨b, hb⟩ : ℚ) * (G ⟨a, ha⟩ ⟨0, h0k⟩ : ℚ) =
        ((G ⟨0, h0k⟩ ⟨0, h0k⟩ * G ⟨a, ha⟩ ⟨b, hb⟩ - G ⟨0, h0k⟩ ⟨b, hb⟩ * G ⟨a, ha⟩ ⟨0, h0k⟩ : Int) : ℚ) by push_cast; ring]
      simp [and_self]
    have hcs := q_cs (p i hi) (p j hj)
    have hmul : (bD G 1 : ℚ) ^ 2 * (∑ r : Fin k, p i hi r * p j hj r) ^ 2 ≤
        ((bD G 1 : ℚ) * ∑ r : Fin k, p i hi r ^ 2) * ((bD G 1 : ℚ) * ∑ r : Fin k, p j hj r ^ 2) := by
      have : 0 ≤ (bD G 1 : ℚ) ^ 2 := sq_nonneg _
      nlinarith
    have hi' := hdot i i hi hi; have hj' := hdot j j hj hj; have hij' := hdot i j hi hj
    simp_rw [← sq] at hi' hj'
    have hQ : (bminor G i j 1 : ℚ) ^ 2 ≤ (bminor G i i 1 : ℚ) * (bminor G j j 1 : ℚ) := by
      calc (bminor G i j 1 : ℚ) ^ 2 = ((bD G 1 : ℚ) * ∑ r : Fin k, p i hi r * p j hj r) ^ 2 := by rw [hij']
        _ = (bD G 1 : ℚ) ^ 2 * (∑ r : Fin k, p i hi r * p j hj r) ^ 2 := by ring
        _ ≤ _ := hmul
        _ = _ := by rw [hi', hj']
    exact_mod_cast hQ
  · have h0k : 0 < k := by omega
    have h1k : 1 < k := by omega
    have hd1 : 0 < (bD G 1 : ℚ) := by exact_mod_cast hpos 1 (by omega)
    have hd2 : 0 < (bD G 2 : ℚ) := by exact_mod_cast hpos 2 (by omega)
    let b0 : Fin k → ℚ := fun r => (B ⟨0, h0k⟩ r : ℚ)
    let p (a : Nat) (ha : a < k) : Fin k → ℚ := fun r =>
      (B ⟨a, ha⟩ r : ℚ) - ((G ⟨a, ha⟩ ⟨0, h0k⟩ : ℚ) / (bD G 1 : ℚ)) * b0 r
    have hdot1 : ∀ (a b : Nat) (ha : a < k) (hb : b < k),
        (bD G 1 : ℚ) * (∑ r : Fin k, p a ha r * p b hb r) = (bminor G a b 1 : ℚ) := by
      intro a b ha hb
      have hb0 : (∑ r : Fin k, b0 r * b0 r) = (bD G 1 : ℚ) := by
        simp [bD, bminor, G, gramMat, vdot, b0, h0k]
      have hba : (∑ r : Fin k, (B ⟨a, ha⟩ r : ℚ) * (B ⟨b, hb⟩ r : ℚ)) = (G ⟨a, ha⟩ ⟨b, hb⟩ : ℚ) := by
        simp [G, gramMat, vdot]
      have ha0 : (∑ r : Fin k, (B ⟨a, ha⟩ r : ℚ) * b0 r) = (G ⟨a, ha⟩ ⟨0, h0k⟩ : ℚ) := by
        simp [G, gramMat, vdot, b0]
      have h0b : (∑ r : Fin k, b0 r * (B ⟨b, hb⟩ r : ℚ)) = (G ⟨0, h0k⟩ ⟨b, hb⟩ : ℚ) := by
        simp [G, gramMat, vdot, b0]
      have hexp : ∑ r : Fin k, p a ha r * p b hb r =
          (∑ r : Fin k, (B ⟨a, ha⟩ r : ℚ) * (B ⟨b, hb⟩ r : ℚ)) -
          ((G ⟨b, hb⟩ ⟨0, h0k⟩ : ℚ) / (bD G 1 : ℚ)) * (∑ r : Fin k, (B ⟨a, ha⟩ r : ℚ) * b0 r) -
          ((G ⟨a, ha⟩ ⟨0, h0k⟩ : ℚ) / (bD G 1 : ℚ)) * (∑ r : Fin k, b0 r * (B ⟨b, hb⟩ r : ℚ)) +
          ((G ⟨a, ha⟩ ⟨0, h0k⟩ : ℚ) / (bD G 1 : ℚ)) * ((G ⟨b, hb⟩ ⟨0, h0k⟩ : ℚ) / (bD G 1 : ℚ)) *
            (∑ r : Fin k, b0 r * b0 r) := by
        simp only [p, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hexp, hba, ha0, h0b, hb0]
      simp only [bD, bminor, det2, h0k, ha, hb, and_self, dite_true] at hd1 ⊢
      rw [hsym ⟨b, hb⟩ ⟨0, h0k⟩]; field_simp
      rw [show (G ⟨0, h0k⟩ ⟨0, h0k⟩ : ℚ) * (G ⟨a, ha⟩ ⟨b, hb⟩ : ℚ) - (G ⟨0, h0k⟩ ⟨b, hb⟩ : ℚ) * (G ⟨a, ha⟩ ⟨0, h0k⟩ : ℚ) =
        ((G ⟨0, h0k⟩ ⟨0, h0k⟩ * G ⟨a, ha⟩ ⟨b, hb⟩ - G ⟨0, h0k⟩ ⟨b, hb⟩ * G ⟨a, ha⟩ ⟨0, h0k⟩ : Int) : ℚ) by push_cast; ring]
      simp [and_self]
    let q (a : Nat) (ha : a < k) : Fin k → ℚ := fun r =>
      p a ha r - ((bminor G a 1 1 : ℚ) / (bD G 2 : ℚ)) * p 1 h1k r
    have hdot2 : ∀ (a b : Nat) (ha : a < k) (hb : b < k),
        (bD G 2 : ℚ) * (∑ r : Fin k, q a ha r * q b hb r) = (bminor G a b 2 : ℚ) := by
      intro a b ha hb
      have hsum : ∀ (x y : Nat) (hx : x < k) (hy : y < k),
          ∑ r : Fin k, p x hx r * p y hy r = (bminor G x y 1 : ℚ) / (bD G 1 : ℚ) := fun x y hx hy => by
        have := hdot1 x y hx hy; field_simp [hd1.ne'] at this ⊢; linarith
      have hexp : ∑ r : Fin k, q a ha r * q b hb r =
          (∑ r : Fin k, p a ha r * p b hb r) -
          ((bminor G b 1 1 : ℚ) / (bD G 2 : ℚ)) * (∑ r : Fin k, p a ha r * p 1 h1k r) -
          ((bminor G a 1 1 : ℚ) / (bD G 2 : ℚ)) * (∑ r : Fin k, p 1 h1k r * p b hb r) +
          ((bminor G a 1 1 : ℚ) / (bD G 2 : ℚ)) * ((bminor G b 1 1 : ℚ) / (bD G 2 : ℚ)) *
            (∑ r : Fin k, p 1 h1k r * p 1 h1k r) := by
        simp only [q, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      have hsym1 : bminor G 1 b 1 = bminor G b 1 1 := by
        simp [bminor, det2, h0k, h1k, hb, hsym ⟨1, h1k⟩ ⟨0, h0k⟩, hsym ⟨b, hb⟩ ⟨0, h0k⟩, hsym ⟨1, h1k⟩ ⟨b, hb⟩]; ring
      have h11 : bminor G 1 1 1 = bD G 2 := rfl
      rw [hexp, hsum a b ha hb, hsum a 1 ha h1k, hsum 1 b h1k hb, hsum 1 1 h1k h1k, hsym1, h11]
      have hstep := bareiss_step_1 G hsym h1k ha hb
      have hstepQ : (bD G 2 : ℚ) * bminor G a b 1 - (bLam G a 1 : ℚ) * bLam G b 1 = (bD G 1 : ℚ) * bminor G a b 2 := by
        exact_mod_cast hstep
      unfold bLam at hstepQ
      field_simp [hd1.ne', hd2.ne']
      linarith [hstepQ]
    have hcs := q_cs (q i hi) (q j hj)
    have hmul : (bD G 2 : ℚ) ^ 2 * (∑ r : Fin k, q i hi r * q j hj r) ^ 2 ≤
        ((bD G 2 : ℚ) * ∑ r : Fin k, q i hi r ^ 2) * ((bD G 2 : ℚ) * ∑ r : Fin k, q j hj r ^ 2) := by
      have : 0 ≤ (bD G 2 : ℚ) ^ 2 := sq_nonneg _
      nlinarith
    have hi' := hdot2 i i hi hi; have hj' := hdot2 j j hj hj; have hij' := hdot2 i j hi hj
    simp_rw [← sq] at hi' hj'
    have hQ : (bminor G i j 2 : ℚ) ^ 2 ≤ (bminor G i i 2 : ℚ) * (bminor G j j 2 : ℚ) := by
      calc (bminor G i j 2 : ℚ) ^ 2 = ((bD G 2 : ℚ) * ∑ r : Fin k, q i hi r * q j hj r) ^ 2 := by rw [hij']
        _ = (bD G 2 : ℚ) ^ 2 * (∑ r : Fin k, q i hi r * q j hj r) ^ 2 := by ring
        _ ≤ _ := hmul
        _ = _ := by rw [hi', hj']
    exact_mod_cast hQ

/-- Projection monotonicity: `0 ≤ bminor G i i m ≤ bD G m * G i i` for `m ≤ 2`. -/
theorem bminor_diag_le {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 1 ≤ k ∧ k ≤ 4) {m i : Nat} (hm : m ≤ 2) (hi : i < k) :
    0 ≤ bminor (gramMat B) i i m ∧ bminor (gramMat B) i i m ≤ bD (gramMat B) m * gramMat B ⟨i, hi⟩ ⟨i, hi⟩ := by
  let G := gramMat B
  have hpos : ∀ s ≤ k, 0 < bD G s := fun _ hs => bD_pos B hdet hk hs
  have hsym : ∀ a b : Fin k, G a b = G b a := fun a b => by simp [G, gramMat, vdot, mul_comm]
  interval_cases m
  · have hnn : 0 ≤ G ⟨i, hi⟩ ⟨i, hi⟩ := by
      simp only [G, gramMat, Matrix.of_apply, vdot]
      exact Finset.sum_nonneg fun r _ => mul_self_nonneg (B ⟨i, hi⟩ r)
    exact ⟨by simpa [bminor, hi] using hnn, by simp [bminor, bD, hi, hnn]⟩
  · have h0k : 0 < k := by omega
    have hs := bareiss_step_0 G hsym h0k hi hi
    have hd1 : 0 < bD G 1 := hpos 1 (by omega)
    have hnn : 0 ≤ bminor G i i 1 := by
      have hcs := gramMat_cs B ⟨i, hi⟩ ⟨0, h0k⟩
      have : bminor G i i 1 = G ⟨0, h0k⟩ ⟨0, h0k⟩ * G ⟨i, hi⟩ ⟨i, hi⟩ - G ⟨i, hi⟩ ⟨0, h0k⟩ ^ 2 := by
        simp [bminor, det2, h0k, hi, hsym ⟨i, hi⟩ ⟨0, h0k⟩]; ring
      rw [this]; nlinarith
    have hle : bminor G i i 1 ≤ bD G 1 * G ⟨i, hi⟩ ⟨i, hi⟩ := by
      have : 0 ≤ bLam G i 0 * bLam G i 0 := mul_self_nonneg _
      have hb0 : bminor G i i 0 = G ⟨i, hi⟩ ⟨i, hi⟩ := by simp [bminor, hi]
      rw [hb0] at hs; linarith
    exact ⟨hnn, hle⟩
  · by_cases h2k : 2 ≤ i
    · have h0k : 0 < k := by omega
      have h1k : 1 < k := by omega
      have hd1 : 0 < bD G 1 := hpos 1 (by omega)
      have hd2 : 0 < bD G 2 := hpos 2 (by omega)
      have hprev : 0 ≤ bminor G i i 1 ∧ bminor G i i 1 ≤ bD G 1 * G ⟨i, hi⟩ ⟨i, hi⟩ := by
        have hcs := gramMat_cs B ⟨i, hi⟩ ⟨0, h0k⟩
        have heq : bminor G i i 1 = G ⟨0, h0k⟩ ⟨0, h0k⟩ * G ⟨i, hi⟩ ⟨i, hi⟩ - G ⟨i, hi⟩ ⟨0, h0k⟩ ^ 2 := by
          simp [bminor, det2, h0k, hi, hsym ⟨i, hi⟩ ⟨0, h0k⟩]; ring
        have hb1 : bD G 1 = G ⟨0, h0k⟩ ⟨0, h0k⟩ := by simp [bD, bminor, h0k]
        constructor <;> (rw [heq]; nlinarith [sq_nonneg (G ⟨i, hi⟩ ⟨0, h0k⟩)])
      have hnn : 0 ≤ bminor G i i 2 := by
        have hcs := bminor_cs B hdet hk (m := 1) (by omega) hi h1k (by omega) (by omega)
        have hs := bareiss_step_1 G hsym h1k hi hi
        have h11 : bminor G 1 1 1 = bD G 2 := rfl
        have hlam : bLam G i 1 = bminor G i 1 1 := rfl
        rw [h11] at hcs
        have hcs' : bLam G i 1 * bLam G i 1 ≤ bminor G i i 1 * bD G 2 := by
          simpa [G, hlam, sq] using hcs
        nlinarith
      have hle : bminor G i i 2 ≤ bD G 2 * G ⟨i, hi⟩ ⟨i, hi⟩ := by
        have hs := bareiss_step_1 G hsym h1k hi hi
        have : 0 ≤ bLam G i 1 ^ 2 := sq_nonneg _
        have : bD G 1 * bminor G i i 2 ≤ bD G 1 * (bD G 2 * G ⟨i, hi⟩ ⟨i, hi⟩) := by nlinarith
        nlinarith
      exact ⟨hnn, hle⟩
    · have hzero : bminor G i i 2 = 0 := by
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · by_cases h1k : 1 < k
          · simp only [bminor, det3, show (0 : Nat) < k by omega, h1k, and_self, dite_true, det2,
              hsym ⟨1, h1k⟩ ⟨0, by omega⟩]; ring
          · simp [bminor, h1k]
        · simp only [bminor, det3, hi, and_self, dite_true, det2]; ring
      rw [hzero]
      have hGnn : 0 ≤ G ⟨i, hi⟩ ⟨i, hi⟩ := by
        simp only [G, gramMat, Matrix.of_apply, vdot]
        exact Finset.sum_nonneg fun r _ => mul_self_nonneg (B ⟨i, hi⟩ r)
      have hbd2_nn : 0 ≤ bD G 2 := by
        by_cases h2 : 2 ≤ k
        · exact (hpos 2 h2).le
        · have : bD G 2 = 0 := by simp [bD, bminor, show ¬(1 < k) by omega]
          rw [this]
      exact ⟨le_rfl, mul_nonneg hbd2_nn hGnn⟩

/-- Unified `|bminor G i j m| ≤ bD G m * max(G i i, G j j)` for `m ≤ 2`. -/
theorem abs_bminor_le {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 1 ≤ k ∧ k ≤ 4) {m i j : Nat} (hm : m ≤ 2) (hi : i < k) (hj : j < k) (hmi : m ≤ i) (hmj : m ≤ j)
    {M : Int} (hM : 0 ≤ M) (hGi : gramMat B ⟨i, hi⟩ ⟨i, hi⟩ ≤ M) (hGj : gramMat B ⟨j, hj⟩ ⟨j, hj⟩ ≤ M) :
    |bminor (gramMat B) i j m| ≤ bD (gramMat B) m * M := by
  have hd_pos : 0 < bD (gramMat B) m := bD_pos B hdet hk (by omega)
  have h1 := bminor_diag_le B hdet hk hm hi
  have h2 := bminor_diag_le B hdet hk hm hj
  have hcs := bminor_cs B hdet hk hm hi hj hmi hmj
  have hb1 : bminor (gramMat B) i i m ≤ bD (gramMat B) m * M := h1.2.trans (mul_le_mul_of_nonneg_left hGi hd_pos.le)
  have hb2 : bminor (gramMat B) j j m ≤ bD (gramMat B) m * M := h2.2.trans (mul_le_mul_of_nonneg_left hGj hd_pos.le)
  have hsq : bminor (gramMat B) i j m ^ 2 ≤ (bD (gramMat B) m * M) ^ 2 := by
    nlinarith
  have hnn : 0 ≤ bD (gramMat B) m * M := mul_nonneg hd_pos.le hM
  nlinarith [sq_abs (bminor (gramMat B) i j m), abs_nonneg (bminor (gramMat B) i j m)]

/-- Product bound `bD G m ≤ 2^(36*m)` from `∀ l < k, gsNorm G l ≤ 2^36`. -/
theorem bD_le_pow {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    (hpos : ∀ m ≤ k, 0 < bD G m)
    (hgs : ∀ l < k, gsNorm G l ≤ (2 ^ 36 : ℚ)) {m : Nat} (hm : m ≤ k) :
    bD G m ≤ 2 ^ (36 * m) := by
  induction m with
  | zero => simp [bD]
  | succ s ih =>
    have hprev : (bD G s : ℚ) ≤ (2 ^ (36 * s) : ℚ) := by exact_mod_cast ih (by omega)
    have hds : (0 : ℚ) < bD G s := by exact_mod_cast hpos s (by omega)
    have hg := hgs s (by omega)
    unfold gsNorm at hg
    have hmul : (bD G (s + 1) : ℚ) ≤ (2 ^ 36 : ℚ) * (bD G s : ℚ) := (div_le_iff₀ hds).mp hg
    have hfin : (bD G (s + 1) : ℚ) ≤ (2 ^ (36 * (s + 1)) : ℚ) := calc
      (bD G (s + 1) : ℚ) ≤ (2 ^ 36 : ℚ) * (bD G s : ℚ) := hmul
      _ ≤ (2 ^ 36 : ℚ) * (2 ^ (36 * s) : ℚ) := mul_le_mul_of_nonneg_left hprev (by norm_num)
      _ = (2 ^ (36 * (s + 1)) : ℚ) := by rw [← pow_add]; congr 1; omega
    exact_mod_cast hfin

/-- `diag_gs_eq` upper bound: for any size-reduced row `i` (`|2 * lam[i][j]| ≤ d[j+1]` for `j < i`),
`G i i ≤ 2^37` whenever `∀ l < k, gsNorm G l ≤ 2^36` and `k ≤ 4`! -/
theorem diag_le_2p37_of_reduced {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    (hS : ∀ a b, G a b = G b a)
    (hpos : ∀ j < k, 0 < bD G (j + 1)) (hk : 1 ≤ k ∧ k ≤ 4) (i : Fin k)
    (hgs : ∀ l < k, gsNorm G l ≤ (2 ^ 36 : ℚ))
    (hred : ∀ j < i.val, |2 * bLam G i.val j| ≤ bD G (j + 1)) :
    G i i ≤ 2 ^ 37 := by
  have hdeq := diag_gs_eq G hS hpos hk i
  have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
      gsMu G i.val j.val ^ 2 * gsNorm G j.val ≤ (i.val : ℚ) * ((1 / 4 : ℚ) * 2 ^ 36) := by
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
        gsMu G i.val j.val ^ 2 * gsNorm G j.val ≤ (1 / 4 : ℚ) * 2 ^ 36 := by
      intro j hj
      have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
      have hd : (0 : ℚ) < bD G (j.val + 1) := by exact_mod_cast hpos j.val j.isLt
      have hmu : |gsMu G i.val j.val| ≤ 1 / 2 := by
        have hQ : |2 * (bLam G i.val j.val : ℚ)| ≤ (bD G (j.val + 1) : ℚ) := by
          exact_mod_cast hred j.val hlt
        unfold gsMu; rw [abs_div, abs_of_pos hd, div_le_div_iff₀ hd (by norm_num : (0 : ℚ) < 2)]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)] at hQ; linarith
      have hmu2 : gsMu G i.val j.val ^ 2 ≤ 1 / 4 := by
        have ha := abs_le.mp hmu; nlinarith
      have hgn_nn : 0 ≤ gsNorm G j.val := by
        have h0 : (0 : ℚ) < bD G j.val := by
          cases h : j.val with
          | zero => simp [bD]
          | succ s => exact_mod_cast hpos s (by omega)
        exact div_nonneg hd.le h0.le
      exact mul_le_mul hmu2 (hgs j.val j.isLt) hgn_nn (by norm_num)
    have hcard : (Finset.univ.filter (fun j : Fin k => j.val < i.val)).card ≤ i.val := by
      have hsub : (Finset.univ.filter (fun j : Fin k => j.val < i.val)).image Fin.val ⊆ Finset.range i.val := by
        intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      calc (Finset.univ.filter (fun j : Fin k => j.val < i.val)).card
          = ((Finset.univ.filter (fun j : Fin k => j.val < i.val)).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range i.val).card := Finset.card_le_card hsub
        _ = i.val := Finset.card_range _
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), gsMu G i.val j.val ^ 2 * gsNorm G j.val
        ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), ((1 / 4 : ℚ) * 2 ^ 36) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.filter (fun j : Fin k => j.val < i.val)).card : ℚ) * ((1 / 4 : ℚ) * 2 ^ 36) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (i.val : ℚ) * ((1 / 4 : ℚ) * 2 ^ 36) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
  have hi3 : (i.val : ℚ) ≤ 3 := by exact_mod_cast (by omega : i.val ≤ 3)
  have hQ : (G i i : ℚ) ≤ (2 ^ 37 : ℚ) := by
    have hgi := hgs i.val i.isLt
    linarith [hdeq, hsum_le, hgi, hi3]
  exact_mod_cast hQ

/-- Entry norm bound `|B i r| < 2^19` from `G i i ≤ 2^37`. -/
theorem abs_entry_lt_2p19 {k : Nat} (B : Fin k → Fin k → Int) (i r : Fin k)
    (hG : gramMat B i i ≤ 2 ^ 37) : |B i r| < 2 ^ 19 := by
  have hle : B i r ^ 2 ≤ gramMat B i i := by
    have := Finset.single_le_sum (f := fun c : Fin k => B i c * B i c)
      (fun c _ => mul_self_nonneg (B i c)) (Finset.mem_univ r)
    simpa [gramMat, vdot, sq] using this
  have hsq : B i r ^ 2 < (2 ^ 19 : Int) ^ 2 := by linarith
  nlinarith [sq_abs (B i r), abs_nonneg (B i r)]

/-- Enumeration coordinate bound `|x_j| ≤ 5` from `enum_box_complete`'s constraints. -/
theorem enum_x_abs_le_5 {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 2 ≤ k ∧ k ≤ 4) (hG_bd : ∀ i : Fin k, gramMat B i i ≤ 2 ^ 37)
    (hred : ∀ i j : Nat, j < i → i < k → |2 * bLam (gramMat B) i j| ≤ bD (gramMat B) (j + 1))
    (y : Fin k → Int)
    (hy0 : y ⟨0, by omega⟩ = roundSym (-(∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val),
      bLam (gramMat B) t.val 0 * y t)) (bD (gramMat B) 1))
    (hcoords : if h4 : k = 4 then
      (0 ≤ y ⟨3, by omega⟩ ∧ y ⟨3, by omega⟩ ≤ 2) ∧
      |y ⟨2, by omega⟩ - roundSym (-(bLam (gramMat B) 3 2 * y ⟨3, by omega⟩)) (bD (gramMat B) 3)| ≤ 2 ∧
      |y ⟨1, by omega⟩ - roundSym (-(bLam (gramMat B) 2 1 * y ⟨2, by omega⟩ + bLam (gramMat B) 3 1 * y ⟨3, by omega⟩)) (bD (gramMat B) 2)| ≤ 1
    else if h3 : k = 3 then
      (0 ≤ y ⟨2, by omega⟩ ∧ y ⟨2, by omega⟩ ≤ 2) ∧
      |y ⟨1, by omega⟩ - roundSym (-(bLam (gramMat B) 2 1 * y ⟨2, by omega⟩)) (bD (gramMat B) 2)| ≤ 1
    else
      0 ≤ y ⟨1, by omega⟩ ∧ y ⟨1, by omega⟩ ≤ 1) :
    ∀ j : Fin k, |y j| ≤ 5 := by
  let G := gramMat B
  have hpos : ∀ s ≤ k, 0 < bD G s := fun _ hs => bD_pos B hdet ⟨by omega, hk.2⟩ hs
  -- Helper: `|roundSym (-num) d| ≤ S` whenever `|2 * num| ≤ (2 * S + 1) * d`?
  -- Exact: `roundSym` rounds half-away-from-zero, so `|2 * num| < (2 * S + 1) * d → |roundSym (-num) d| ≤ S`!
  -- Even simpler: from `roundSym_spec`, `|2 * (-num - r * d)| ≤ d`, so `2 * |r| * d ≤ 2 * |num| + d`!
  -- Thus if `2 * |num| ≤ C * d` and `C + 1 < 2 * (S + 1)`, then `|r| ≤ S`!
  have hround_bd : ∀ (num d S : Int), 0 < d → 0 ≤ S → 2 * |num| ≤ (2 * S) * d → |roundSym (-num) d| ≤ S := by
    intro num d S hd _ hle
    have hsp := abs_le.mp (roundSym_spec (-num) d hd)
    have hna := abs_le.mp (le_refl |num|)
    by_cases hr : 0 ≤ roundSym (-num) d
    · rw [abs_of_nonneg hr]; nlinarith
    · push Not at hr; rw [abs_of_neg hr]; nlinarith
  have hround_bd_strict : ∀ (num d S : Int), 0 < d → 0 ≤ S → 2 * |num| < (2 * S + 1) * d → |roundSym (-num) d| ≤ S := by
    intro num d S hd _ hlt
    have hsp := abs_le.mp (roundSym_spec (-num) d hd)
    have hna := abs_le.mp (le_refl |num|)
    by_cases hr : 0 ≤ roundSym (-num) d
    · rw [abs_of_nonneg hr]; nlinarith
    · push Not at hr; rw [abs_of_neg hr]; nlinarith
  split_ifs at hcoords with h4 h3
  · subst h4
    obtain ⟨⟨h3l, h3u⟩, h2c, h1c⟩ := hcoords
    have hd1 := hpos 1 (by omega); have hd2 := hpos 2 (by omega); have hd3 := hpos 3 (by omega)
    have hr32 := hred 3 2 (by decide) (by decide)
    have hr21 := hred 2 1 (by decide) (by decide)
    have hr31 := hred 3 1 (by decide) (by decide)
    have hr10 := hred 1 0 (by decide) (by decide)
    have hr20 := hred 2 0 (by decide) (by decide)
    have hr30 := hred 3 0 (by decide) (by decide)
    have hc2 : |roundSym (-(bLam G 3 2 * y 3)) (bD G 3)| ≤ 1 := by
      apply hround_bd _ _ 1 hd3 (by decide)
      rw [abs_mul, show (3 : Fin 4) = ⟨3, by decide⟩ from rfl, abs_of_nonneg h3l]
      have : 2 * |bLam G 3 2| ≤ bD G 3 := by simpa [abs_mul] using hr32
      nlinarith
    have hy2 : |y 2| ≤ 3 := by
      have h2c' : |y 2 - roundSym (-(bLam G 3 2 * y 3)) (bD G 3)| ≤ 2 := h2c
      rw [abs_le] at h2c' hc2 ⊢; constructor <;> omega
    have hc1 : |roundSym (-(bLam G 2 1 * y 2 + bLam G 3 1 * y 3)) (bD G 2)| ≤ 3 := by
      apply hround_bd_strict _ _ 3 hd2 (by decide)
      have htri := abs_add_le (bLam G 2 1 * y 2) (bLam G 3 1 * y 3)
      rw [abs_mul, abs_mul, show (3 : Fin 4) = ⟨3, by decide⟩ from rfl, abs_of_nonneg h3l] at htri
      have h21' : 2 * |bLam G 2 1| ≤ bD G 2 := by simpa [abs_mul] using hr21
      have h31' : 2 * |bLam G 3 1| ≤ bD G 2 := by simpa [abs_mul] using hr31
      have h3_eq : y ⟨3, by decide⟩ = y 3 := rfl
      rw [h3_eq] at htri
      nlinarith [abs_nonneg (bLam G 2 1), abs_nonneg (bLam G 3 1)]
    have hy1 : |y 1| ≤ 4 := by
      have h1c' : |y 1 - roundSym (-(bLam G 2 1 * y 2 + bLam G 3 1 * y 3)) (bD G 2)| ≤ 1 := h1c
      rw [abs_le] at h1c' hc1 ⊢; constructor <;> omega
    have hy0' : y 0 = roundSym (-(bLam G 1 0 * y 1 + bLam G 2 0 * y 2 + bLam G 3 0 * y 3)) (bD G 1) := by
      have hf : Finset.univ.filter (fun t : Fin 4 => (0 : Nat) < t.val) = {1, 2, 3} := by decide
      change y ⟨0, by decide⟩ = _
      rw [hy0, hf, Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      change roundSym (-(bLam G 1 0 * y 1 + (bLam G 2 0 * y 2 + bLam G 3 0 * y 3))) (bD G 1) = _
      congr 1; ring
    have hy0_bd : |y 0| ≤ 5 := by
      rw [hy0']
      apply hround_bd_strict _ _ 5 hd1 (by decide)
      have ht1 := abs_add_le (bLam G 1 0 * y 1 + bLam G 2 0 * y 2) (bLam G 3 0 * y 3)
      have ht2 := abs_add_le (bLam G 1 0 * y 1) (bLam G 2 0 * y 2)
      rw [abs_mul, show (3 : Fin 4) = ⟨3, by decide⟩ from rfl, abs_of_nonneg h3l] at ht1
      rw [abs_mul, abs_mul] at ht2
      have h10' : 2 * |bLam G 1 0| ≤ bD G 1 := by simpa [abs_mul] using hr10
      have h20' : 2 * |bLam G 2 0| ≤ bD G 1 := by simpa [abs_mul] using hr20
      have h30' : 2 * |bLam G 3 0| ≤ bD G 1 := by simpa [abs_mul] using hr30
      have h3_eq : y ⟨3, by decide⟩ = y 3 := rfl
      rw [h3_eq] at ht1
      nlinarith [abs_nonneg (bLam G 1 0), abs_nonneg (bLam G 2 0), abs_nonneg (bLam G 3 0)]
    intro j; fin_cases j
    · exact hy0_bd
    · exact hy1.trans (by decide)
    · exact hy2.trans (by decide)
    · rw [abs_of_nonneg h3l]; omega
  · subst h3
    obtain ⟨⟨h2l, h2u⟩, h1c⟩ := hcoords
    have hd1 := hpos 1 (by omega); have hd2 := hpos 2 (by omega)
    have hr21 := hred 2 1 (by decide) (by decide)
    have hr10 := hred 1 0 (by decide) (by decide)
    have hr20 := hred 2 0 (by decide) (by decide)
    have hc1 : |roundSym (-(bLam G 2 1 * y 2)) (bD G 2)| ≤ 1 := by
      apply hround_bd_strict _ _ 1 hd2 (by decide)
      rw [abs_mul, show (2 : Fin 3) = ⟨2, by decide⟩ from rfl, abs_of_nonneg h2l]
      have : 2 * |bLam G 2 1| ≤ bD G 2 := by simpa [abs_mul] using hr21
      nlinarith
    have hy1 : |y 1| ≤ 2 := by
      have h1c' : |y 1 - roundSym (-(bLam G 2 1 * y 2)) (bD G 2)| ≤ 1 := h1c
      rw [abs_le] at h1c' hc1 ⊢; constructor <;> omega
    have hy0' : y 0 = roundSym (-(bLam G 1 0 * y 1 + bLam G 2 0 * y 2)) (bD G 1) := by
      have hf : Finset.univ.filter (fun t : Fin 3 => (0 : Nat) < t.val) = {1, 2} := by decide
      change y ⟨0, by decide⟩ = _
      rw [hy0, hf, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; rfl
    have hy0_bd : |y 0| ≤ 2 := by
      rw [hy0']
      apply hround_bd_strict _ _ 2 hd1 (by decide)
      have ht := abs_add_le (bLam G 1 0 * y 1) (bLam G 2 0 * y 2)
      rw [abs_mul, abs_mul, show (2 : Fin 3) = ⟨2, by decide⟩ from rfl, abs_of_nonneg h2l] at ht
      have h10' : 2 * |bLam G 1 0| ≤ bD G 1 := by simpa [abs_mul] using hr10
      have h20' : 2 * |bLam G 2 0| ≤ bD G 1 := by simpa [abs_mul] using hr20
      have h2_eq : y ⟨2, by decide⟩ = y 2 := rfl
      rw [h2_eq] at ht
      nlinarith [abs_nonneg (bLam G 1 0), abs_nonneg (bLam G 2 0)]
    intro j; fin_cases j
    · exact hy0_bd.trans (by decide)
    · exact hy1.trans (by decide)
    · rw [abs_of_nonneg h2l]; omega
  · have h2 : k = 2 := by omega
    subst h2
    obtain ⟨h1l, h1u⟩ := hcoords
    have hd1 := hpos 1 (by omega)
    have hr10 := hred 1 0 (by decide) (by decide)
    have hy0' : y 0 = roundSym (-(bLam G 1 0 * y 1)) (bD G 1) := by
      have hf : Finset.univ.filter (fun t : Fin 2 => (0 : Nat) < t.val) = {1} := by decide
      change y ⟨0, by decide⟩ = _
      rw [hy0, hf, Finset.sum_singleton]; rfl
    have hy0_bd : |y 0| ≤ 1 := by
      rw [hy0']
      apply hround_bd_strict _ _ 1 hd1 (by decide)
      rw [abs_mul, show (1 : Fin 2) = ⟨1, by decide⟩ from rfl, abs_of_nonneg h1l]
      have : 2 * |bLam G 1 0| ≤ bD G 1 := by simpa [abs_mul] using hr10
      nlinarith
    intro j; fin_cases j
    · exact hy0_bd.trans (by decide)
    · rw [abs_of_nonneg h1l]; omega

end HermiteSVP.Dim4
