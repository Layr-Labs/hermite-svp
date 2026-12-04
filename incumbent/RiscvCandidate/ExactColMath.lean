import RiscvCandidate.ExactDivMath

/-!
Arithmetic model of the column (product-scanning) Hensel loop of `exact_div`.

Column `c` sums the already known products `q_(c-i) · D_i` for `1 ≤ i ≤ min(c, E-1)`
on top of the incoming carry, chooses `q_c` so that the column digit matches the
numerator digit `R_c`, and passes the rest of the column on as the next carry.
With `low c = Σ_{j<c} q_j · B^j · (D mod B^(c-j))`, the loop keeps
`low c = R mod B^c + carry_c · B^c`, so at the end `q · D ≡ R (mod B^Q)`.
-/
namespace HermiteSVP.RiscvCandidate.ExactDivMath

open HermiteSVP.RiscvCandidate

/-- `Σ_{i<m} q_(c-1-i) · D_(i+1)`: the first `m` known products of column `c`. -/
def colTerms (Df qd : ℕ → ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => colTerms Df qd c m + qd (c - (m + 1)) * Df (m + 1)

/-- The part of `q · D` below column `c`, column by column. -/
def low (Df qd : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => low Df qd c + B ^ c * (colTerms Df qd c c + qd c * Df 0)

/-- The column loop: digits and outgoing carry after `c` columns. -/
def colRun (Df : ℕ → ℕ) (E inv : ℕ) (Rf : ℕ → ℕ) : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (fun _ => 0, 0)
  | c + 1 =>
    let p := colRun Df E inv Rf c
    let S := p.2 + colTerms Df p.1 c (min c (E - 1))
    let q := (Rf c + B - S % B) % B * inv % B
    (Function.update p.1 c q, (S + q * Df 0) / B)

theorem colTerms_congr (Df qd qd' : ℕ → ℕ) (c : ℕ) :
    ∀ m, m ≤ c → (∀ j, j < c → qd j = qd' j) → colTerms Df qd c m = colTerms Df qd' c m
  | 0, _, _ => rfl
  | m + 1, hm, h => by
    rw [colTerms, colTerms, colTerms_congr Df qd qd' c m (by omega) h, h _ (by omega)]

theorem low_congr (Df qd qd' : ℕ → ℕ) :
    ∀ c, (∀ j, j < c → qd j = qd' j) → low Df qd c = low Df qd' c
  | 0, _ => rfl
  | c + 1, h => by
    rw [low, low, low_congr Df qd qd' c (fun j hj => h j (by omega)),
      colTerms_congr Df qd qd' c c le_rfl (fun j hj => h j (by omega)), h c (by omega)]

/-- Known products beyond the divisor length vanish. -/
theorem colTerms_trunc (Df qd : ℕ → ℕ) (c E : ℕ) (hDE : ∀ i, E ≤ i → Df i = 0) :
    ∀ m, min c (E - 1) ≤ m → m ≤ c → colTerms Df qd c m = colTerms Df qd c (min c (E - 1))
  | 0, h, _ => by rw [show min c (E - 1) = 0 by omega]
  | m + 1, h, hc => by
    by_cases e : min c (E - 1) = m + 1
    · rw [e]
    · rw [colTerms, colTerms_trunc Df qd c E hDE m (by omega) (by omega), hDE (m + 1) (by omega), mul_zero,
        add_zero]

theorem colTerms_bound (Df qd : ℕ → ℕ) (c : ℕ) (hD : ∀ i, Df i < B) (hq : ∀ i, qd i < B) :
    ∀ m, colTerms Df qd c m ≤ m * ((B - 1) * (B - 1))
  | 0 => by simp [colTerms]
  | m + 1 => by
    rw [colTerms]
    have ih := colTerms_bound Df qd c hD hq m
    have a := hq (c - (m + 1)); have b := hD (m + 1)
    have : qd (c - (m + 1)) * Df (m + 1) ≤ (B - 1) * (B - 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.succ_mul]; omega

/-- The invariant of the column loop. -/
theorem colRun_spec (Df : ℕ → ℕ) (E inv : ℕ) (Rf : ℕ → ℕ) (hD : ∀ i, Df i < B) (hR : ∀ i, Rf i < B)
    (hDE : ∀ i, E ≤ i → Df i = 0) (hE : 1 ≤ E) (hinv : Df 0 * inv % B = 1) :
    ∀ c, (∀ x, (colRun Df E inv Rf c).1 x < B) ∧ (∀ x, c ≤ x → (colRun Df E inv Rf c).1 x = 0) ∧
      low Df (colRun Df E inv Rf c).1 c = arrVal Rf c + (colRun Df E inv Rf c).2 * B ^ c ∧
      (colRun Df E inv Rf c).2 < E * B
  | 0 => ⟨fun _ => B_pos, fun _ _ => rfl, by simp [low, arrVal, colRun], show 0 < E * B from Nat.mul_pos hE B_pos⟩
  | c + 1 => by
    obtain ⟨dl, zr, inv_c, cb⟩ := colRun_spec Df E inv Rf hD hR hDE hE hinv c
    set p := colRun Df E inv Rf c with hp
    set S := p.2 + colTerms Df p.1 c (min c (E - 1)) with hS
    set q := (Rf c + B - S % B) % B * inv % B with hq
    have run : colRun Df E inv Rf (c + 1) = (Function.update p.1 c q, (S + q * Df 0) / B) := rfl
    rw [run]
    have qB : q < B := Nat.mod_lt _ B_pos
    have upd_lt : ∀ x, Function.update p.1 c q x < B := by
      intro x; by_cases h : x = c
      · subst h; rw [Function.update_self]; exact qB
      · rw [Function.update_of_ne h]; exact dl x
    -- the column digit matches
    have digit : (S + q * Df 0) % B = Rf c := by
      have h1 : q * Df 0 % B = (Rf c + B - S % B) % B := by
        rw [hq, Nat.mod_mul_mod, mul_assoc, Nat.mul_mod,
          show inv * Df 0 % B = 1 by rw [mul_comm]; exact hinv, mul_one, Nat.mod_mod, Nat.mod_mod]
      have h2 := Nat.mod_lt S B_pos
      have h3 := hR c
      rw [Nat.add_mod, h1, ← Nat.add_mod]
      have e : S + (Rf c + B - S % B) = Rf c + B + B * (S / B) := by
        have := Nat.mod_add_div S B; omega
      rw [e, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt h3]
    refine ⟨upd_lt, fun x hx => ?_, ?_, ?_⟩
    · show Function.update p.1 c q x = 0
      rw [Function.update_of_ne (by omega)]; exact zr x (by omega)
    · -- low (c+1) of the updated digits
      have lowc : low Df (Function.update p.1 c q) c = low Df p.1 c :=
        low_congr _ _ _ c (fun j hj => by rw [Function.update_of_ne (by omega)])
      have termc : colTerms Df (Function.update p.1 c q) c c = colTerms Df p.1 c (min c (E - 1)) := by
        rw [colTerms_congr Df _ p.1 c c le_rfl (fun j hj => by rw [Function.update_of_ne (by omega)])]
        exact colTerms_trunc Df p.1 c E hDE c (by omega) le_rfl
      show low Df (Function.update p.1 c q) (c + 1) = arrVal Rf (c + 1) + (S + q * Df 0) / B * B ^ (c + 1)
      rw [low, lowc, termc, Function.update_self, inv_c]
      have split : S + q * Df 0 = Rf c + (S + q * Df 0) / B * B := by
        have := Nat.mod_add_div (S + q * Df 0) B; rw [digit] at this; linarith
      rw [arrVal]
      have e1 : p.2 + colTerms Df p.1 c (min c (E - 1)) + q * Df 0 = S + q * Df 0 := by rw [hS]
      calc arrVal Rf c + p.2 * B ^ c + B ^ c * (colTerms Df p.1 c (min c (E - 1)) + q * Df 0)
          = arrVal Rf c + B ^ c * (S + q * Df 0) := by rw [hS]; ring
        _ = arrVal Rf c + B ^ c * (Rf c + (S + q * Df 0) / B * B) := by rw [← split]
        _ = arrVal Rf c + Rf c * B ^ c + (S + q * Df 0) / B * B ^ (c + 1) := by rw [pow_succ]; ring
    · -- carry bound
      have tb := colTerms_bound Df p.1 c hD dl (min c (E - 1))
      have hm : min c (E - 1) * ((B - 1) * (B - 1)) ≤ (E - 1) * ((B - 1) * (B - 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have qd0 : q * Df 0 ≤ (B - 1) * (B - 1) := Nat.mul_le_mul (by omega) (by have := hD 0; omega)
      have total : S + q * Df 0 < E * B * B := by
        have hB : 2 ≤ B := by rw [B_eq]; omega
        have e : (E - 1) * ((B - 1) * (B - 1)) + (B - 1) * (B - 1) = E * ((B - 1) * (B - 1)) := by
          rw [← Nat.succ_mul, show (E - 1).succ = E by omega]
        have : E * ((B - 1) * (B - 1)) + E * B ≤ E * B * B := by
          rw [mul_assoc, ← Nat.mul_add]; apply Nat.mul_le_mul_left
          rw [B_eq]; norm_num
        omega
      exact (Nat.div_lt_iff_lt_mul B_pos).mpr total

theorem arrVal_sum (f : ℕ → ℕ) : ∀ n, arrVal f n = ∑ j ∈ Finset.range n, f j * B ^ j
  | 0 => rfl
  | n + 1 => by rw [arrVal, Finset.sum_range_succ, arrVal_sum f n]

theorem colTerms_sum (Df qd : ℕ → ℕ) (c : ℕ) :
    ∀ m, colTerms Df qd c m = ∑ i ∈ Finset.range m, qd (c - (i + 1)) * Df (i + 1)
  | 0 => rfl
  | m + 1 => by rw [colTerms, Finset.sum_range_succ, colTerms_sum Df qd c m]

theorem low_sum (Df qd : ℕ → ℕ) :
    ∀ c, low Df qd c = ∑ j ∈ Finset.range c, qd j * B ^ j * arrVal Df (c - j)
  | 0 => rfl
  | c + 1 => by
    rw [low, low_sum Df qd c, colTerms_sum, Finset.sum_range_succ (fun j => qd j * B ^ j * arrVal Df (c + 1 - j))]
    have reflE : ∑ i ∈ Finset.range c, qd (c - (i + 1)) * Df (i + 1) =
        ∑ j ∈ Finset.range c, qd j * Df (c - j) := by
      rw [← Finset.sum_range_reflect (fun j => qd j * Df (c - j)) c]
      apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
      congr 2 <;> omega
    rw [reflE, show c + 1 - c = 1 by omega]
    have step : ∀ j ∈ Finset.range c, qd j * B ^ j * arrVal Df (c + 1 - j) =
        qd j * B ^ j * arrVal Df (c - j) + B ^ c * (qd j * Df (c - j)) := by
      intro j hj; rw [Finset.mem_range] at hj
      rw [show c + 1 - j = (c - j) + 1 by omega, arrVal]
      have : B ^ c = B ^ j * B ^ (c - j) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [arrVal, zero_add, pow_zero, mul_one, Nat.sub_zero]
    ring

/-- The low part is congruent to the full product. -/
theorem low_mod (Df qd : ℕ → ℕ) (dv Q : ℕ) (hDf : ∀ k, arrVal Df k = dv % B ^ k) :
    low Df qd Q % B ^ Q = arrVal qd Q * dv % B ^ Q := by
  have h1 := Finset.sum_nat_mod (Finset.range Q) (B ^ Q) (fun j => qd j * B ^ j * arrVal Df (Q - j))
  have h2 := Finset.sum_nat_mod (Finset.range Q) (B ^ Q) (fun j => qd j * B ^ j * dv)
  rw [low_sum, arrVal_sum, Finset.sum_mul, h1, h2]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj; rw [Finset.mem_range] at hj
  rw [hDf]
  have hp : B ^ Q = B ^ j * B ^ (Q - j) := by rw [← pow_add]; congr 1; omega
  -- qd j * B^j * (dv % B^(Q-j)) ≡ qd j * B^j * dv  (mod B^Q)
  have key : qd j * B ^ j * (dv % B ^ (Q - j)) ≡ qd j * B ^ j * dv [MOD B ^ Q] := by
    rw [hp, show qd j * B ^ j * (dv % B ^ (Q - j)) = qd j * (B ^ j * (dv % B ^ (Q - j))) by ring,
      show qd j * B ^ j * dv = qd j * (B ^ j * dv) by ring]
    apply Nat.ModEq.mul_left
    exact Nat.ModEq.mul_left' _ (Nat.mod_modEq dv _)
  exact key

/-- The column loop recovers the exact quotient. -/
theorem column_quotient (Df Rf : ℕ → ℕ) (hD : ∀ j, Df j < B) (hR : ∀ x, Rf x < B)
    (E inv Q d' q : ℕ) (hE : 1 ≤ E) (hDE : ∀ i, E ≤ i → Df i = 0) (odd : d' % 2 = 1)
    (hinv : Df 0 * inv % B = 1) (hDf : ∀ k, arrVal Df k = d' % B ^ k)
    (hRf : arrVal Rf Q = (q * d') % B ^ Q) (hq : q < B ^ Q) :
    (∀ x, (colRun Df E inv Rf Q).1 x < B) ∧ arrVal (colRun Df E inv Rf Q).1 Q = q := by
  obtain ⟨digits, _, inv_Q, _⟩ := colRun_spec Df E inv Rf hD hR hDE hE hinv Q
  refine ⟨digits, ?_⟩
  set qd := (colRun Df E inv Rf Q).1
  apply quotient_recovery d' q _ Q odd hq (arrVal_lt _ _ (fun j _ => digits j))
  have m1 := low_mod Df qd d' Q hDf
  rw [inv_Q, Nat.add_mul_mod_self_right, hRf, Nat.mod_mod] at m1
  -- m1 : q * d' % B^Q = arrVal qd Q * d' % B^Q
  show d' * arrVal qd Q % B ^ Q = d' * q % B ^ Q
  rw [mul_comm d', mul_comm d', ← m1]
