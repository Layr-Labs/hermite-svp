import RiscvCandidate.AxpyMath

/-!
Arithmetic model of the lazy coefficient catch-up (`LazyCode.lean`): the target's digits are
widened into raw signed 64-bit words, every pending term `e·|S|` is added word by word without
carries, one normalisation pass produces 32-bit digits and a signed carry, and the tail negates
the digits when the carry is negative.
-/
namespace HermiteSVP.RiscvCandidate.Lazy

open HermiteSVP.RiscvCandidate ExactDivMath AxpyMath

/-- Value of `n` raw signed words. -/
def rawVal (W : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => rawVal W n + W n * (B : ℤ) ^ n

theorem rawVal_congr (W V : ℕ → ℤ) : ∀ n, (∀ x < n, W x = V x) → rawVal W n = rawVal V n
  | 0, _ => rfl
  | n + 1, h => by
    rw [rawVal, rawVal, rawVal_congr W V n (fun x hx => h x (by omega)), h n (by omega)]

theorem rawVal_nat (W : ℕ → ℤ) (f : ℕ → ℕ) : ∀ n, (∀ x < n, W x = f x) → rawVal W n = arrVal f n
  | 0, _ => by simp [rawVal, arrVal]
  | n + 1, h => by
    rw [rawVal, arrVal, rawVal_nat W f n (fun x hx => h x (by omega)), h n (by omega)]
    push_cast; ring

/-- One pending term added to the first `L` words. -/
def addTerm (W : ℕ → ℤ) (e : ℤ) (s : ℕ → ℕ) (L : ℕ) : ℕ → ℤ :=
  fun i => if i < L then W i + e * (s i : ℤ) else W i

theorem rawVal_addTerm (W : ℕ → ℤ) (e : ℤ) (s : ℕ → ℕ) (L : ℕ) :
    ∀ n, rawVal (addTerm W e s L) n = rawVal W n + e * arrVal s (min n L)
  | 0 => by simp [rawVal, arrVal]
  | n + 1 => by
    rw [rawVal, rawVal, rawVal_addTerm W e s L n]
    unfold addTerm
    by_cases h : n < L
    · rw [if_pos h, show min (n + 1) L = min n L + 1 by omega, arrVal, show min n L = n by omega]
      push_cast; ring
    · rw [if_neg h, show min (n + 1) L = min n L by omega]
      ring

/-- Normalisation pass: digit `t` is `(W t + c) mod 2^32`, the carry is the floor quotient. -/
def nc (W : ℕ → ℤ) : ℕ → (ℕ → ℕ) × ℤ
  | 0 => (fun _ => 0, 0)
  | t + 1 =>
    let s : ℤ := W t + (nc W t).2
    (Function.update (nc W t).1 t (s % 4294967296).toNat, s / 4294967296)

theorem nc_spec (W : ℕ → ℤ) (hW : ∀ x, -2 ^ 62 ≤ W x ∧ W x ≤ 2 ^ 62) :
    ∀ t, ((arrVal (nc W t).1 t : ℤ) + (nc W t).2 * (B : ℤ) ^ t = rawVal W t) ∧
      (∀ x, (nc W t).1 x < B) ∧ -2 ^ 31 ≤ (nc W t).2 ∧ (nc W t).2 ≤ 2 ^ 31 := by
  intro t
  induction t with
  | zero => simp [nc, arrVal, rawVal, B_pos]
  | succ t ih =>
    obtain ⟨value, digits, c1, c2⟩ := ih
    set c := (nc W t).2 with hc
    set D := (nc W t).1 with hD
    have hw := hW t
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((arrVal (Function.update D t _) (t + 1) : ℕ) : ℤ) + _ * _ = _
      rw [arrVal_update_succ]
      push_cast
      rw [emod_toNat, rawVal]
      have split := Int.emod_add_mul_ediv (W t + c) 4294967296
      rw [pow_succ]
      have hB : ((B : ℕ) : ℤ) = 4294967296 := B_int
      have e2 : (nc W (t + 1)).2 = (W t + c) / 4294967296 := rfl
      rw [e2]
      rw [hB] at value ⊢
      linear_combination value + (4294967296 : ℤ) ^ t * split
    · exact update_lt D t _ digits
    · show -2 ^ 31 ≤ (W t + c) / 4294967296
      omega
    · show (W t + c) / 4294967296 ≤ 2 ^ 31
      omega

theorem nc_stable (W : ℕ → ℤ) (t : ℕ) : ∀ k x, x < t → (nc W (t + k)).1 x = (nc W t).1 x
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    show Function.update (nc W (t + k)).1 (t + k) _ x = _
    rw [Function.update_of_ne (by omega), nc_stable W t k x hx]

/-- Final digits: the optional negation of `D` and the top digit at index `n`. -/
def tailDigits (D : ℕ → ℕ) (c : ℤ) (n : ℕ) : ℕ → ℕ :=
  Function.update (p2 D (decide (c < 0)) n).1 n (|c| + (p2 D (decide (c < 0)) n).2).toNat

theorem tailDigits_spec (D : ℕ → ℕ) (c : ℤ) (n : ℕ) (hD : ∀ x, D x < B)
    (hc1 : -2 ^ 31 ≤ c) (hc2 : c ≤ 2 ^ 31) :
    (arrVal (tailDigits D c n) (n + 1) : ℤ) = |(arrVal D n : ℤ) + c * (B : ℤ) ^ n| ∧
      (∀ x, tailDigits D c n x < B) ∧
      (decide (c < 0) = decide ((arrVal D n : ℤ) + c * (B : ℤ) ^ n < 0)) ∧
      (0 ≤ |c| + (p2 D (decide (c < 0)) n).2) := by
  set R : ℤ := (arrVal D n : ℤ) + c * (B : ℤ) ^ n with hR
  obtain ⟨v2, d2, b1, b2⟩ := p2_spec D (decide (c < 0)) hD n
  have Wlt := arrVal_lt D n (fun j _ => hD j)
  have Wnn : (0 : ℤ) ≤ arrVal D n := by positivity
  have Wlt' : (arrVal D n : ℤ) < (B : ℤ) ^ n := by exact_mod_cast Wlt
  have W2lt := arrVal_lt (p2 D (decide (c < 0)) n).1 n (fun j _ => d2 j)
  have W2lt' : (arrVal (p2 D (decide (c < 0)) n).1 n : ℤ) < (B : ℤ) ^ n := by exact_mod_cast W2lt
  have Bn : (0 : ℤ) < (B : ℤ) ^ n := by have := B_pos; positivity
  have sign : c < 0 ↔ R < 0 := by
    constructor
    · intro h
      have : c * (B : ℤ) ^ n ≤ -((B : ℤ) ^ n) := by nlinarith
      rw [hR]; linarith
    · intro h
      by_contra hn
      push_neg at hn
      have : 0 ≤ c * (B : ℤ) ^ n := by positivity
      rw [hR] at h; linarith
  have topNonneg : 0 ≤ |c| + (p2 D (decide (c < 0)) n).2 := by
    by_cases h : c < 0
    · rw [abs_of_neg h]; omega
    · have hd : decide (c < 0) = false := by simp [h]
      rw [hd] at v2 b1 b2 W2lt' ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at v2
      have : (p2 D false n).2 = 0 := by
        by_contra hne
        have hle : (p2 D false n).2 ≤ -1 := by omega
        have : (B : ℤ) ^ n ≤ -(p2 D false n).2 * (B : ℤ) ^ n := by nlinarith
        linarith
      rw [this]; positivity
  refine ⟨?_, ?_, decide_eq_decide.2 sign, topNonneg⟩
  · unfold tailDigits
    rw [arrVal_update_succ]
    push_cast
    rw [Int.toNat_of_nonneg topNonneg]
    by_cases h : c < 0
    · have hR' : R < 0 := sign.1 h
      rw [abs_of_neg h, abs_of_neg hR']
      have hd : decide (c < 0) = true := by simp [h]
      rw [hd] at v2 ⊢
      simp only [↓reduceIte] at v2
      rw [hR]
      linear_combination v2
    · have hR' : ¬ R < 0 := fun r => h (sign.2 r)
      push_neg at h hR'
      rw [abs_of_nonneg h, abs_of_nonneg hR']
      have hn : ¬ c < 0 := not_lt.2 h
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] at v2 ⊢
      rw [hR]
      linear_combination v2
  · intro x
    unfold tailDigits
    by_cases hx : x = n
    · rw [hx, Function.update_self]
      have : |c| + (p2 D (decide (c < 0)) n).2 ≤ 2 ^ 31 := by
        rcases abs_cases c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
      rw [B_eq]
      exact (Int.toNat_lt' (by norm_num)).2 (by push_cast; omega)
    · rw [Function.update_of_ne hx]; exact d2 x

/-- Positive branch: no negation, the digits are unchanged and the borrow is zero. -/
theorem p2_false (D : ℕ → ℕ) (hD : ∀ x, D x < B) : ∀ n, (∀ x < n, (p2 D false n).1 x = D x) ∧ (p2 D false n).2 = 0
  | 0 => ⟨fun _ h => by omega, rfl⟩
  | n + 1 => by
    obtain ⟨d, c⟩ := p2_false D hD n
    have hd := hD n
    rw [B_eq] at hd
    have s : (D n : ℤ) + (p2 D false n).2 = D n := by rw [c]; ring
    refine ⟨?_, ?_⟩
    · intro x hx
      show Function.update (p2 D false n).1 n (((if false = true then -(D n : ℤ) else (D n : ℤ)) +
        (p2 D false n).2) % 4294967296).toNat x = D x
      simp only [Bool.false_eq_true, ↓reduceIte, s]
      by_cases e : x = n
      · subst e; rw [Function.update_self, Int.emod_eq_of_lt (by positivity) (by omega)]; simp
      · rw [Function.update_of_ne e]; exact d x (by omega)
    · show (((if false = true then -(D n : ℤ) else (D n : ℤ)) + (p2 D false n).2) / 4294967296) = 0
      simp only [Bool.false_eq_true, ↓reduceIte, s]
      exact Int.ediv_eq_zero_of_lt (by positivity) (by omega)

/-- Negative branch below the first nonzero digit: zeros and no borrow. -/
theorem p2_true_zero (D : ℕ → ℕ) : ∀ n, (∀ x < n, D x = 0) →
    (∀ x < n, (p2 D true n).1 x = 0) ∧ (p2 D true n).2 = 0
  | 0, _ => ⟨fun _ h => by omega, rfl⟩
  | n + 1, hz => by
    obtain ⟨d, c⟩ := p2_true_zero D n (fun x hx => hz x (by omega))
    have z := hz n (by omega)
    refine ⟨?_, ?_⟩
    · intro x hx
      show Function.update (p2 D true n).1 n (((if true = true then -(D n : ℤ) else (D n : ℤ)) +
        (p2 D true n).2) % 4294967296).toNat x = 0
      simp only [↓reduceIte, z, c]
      by_cases e : x = n
      · subst e; rw [Function.update_self]; rfl
      · rw [Function.update_of_ne e]; exact d x (by omega)
    · show (((if true = true then -(D n : ℤ) else (D n : ℤ)) + (p2 D true n).2) / 4294967296) = 0
      simp only [↓reduceIte, z, c]; rfl

/-- One more step of the negation once the borrow is known. -/
theorem p2_true_step (D : ℕ → ℕ) (n : ℕ) (hd : D n < B) :
    (p2 D true (n + 1)).1 n = ((-(D n : ℤ) + (p2 D true n).2) % 4294967296).toNat ∧
    (p2 D true (n + 1)).2 = (-(D n : ℤ) + (p2 D true n).2) / 4294967296 ∧
    (∀ x < n, (p2 D true (n + 1)).1 x = (p2 D true n).1 x) := by
  refine ⟨?_, rfl, ?_⟩
  · show Function.update (p2 D true n).1 n _ n = _
    rw [Function.update_self]; rfl
  · intro x hx
    show Function.update (p2 D true n).1 n _ x = _
    rw [Function.update_of_ne (by omega)]

end HermiteSVP.RiscvCandidate.Lazy
