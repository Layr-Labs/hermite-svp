import RiscvCandidate.ExactDivTheory

/-!
Arithmetic model of the fused update `T ← T - q·S` on sign/length/32-bit-limb
integers. The first pass computes `|T| + e·|S|` (with `e = ±q`) digit by digit
with a signed carry; the second pass negates the digits when the final carry is
negative, so the stored magnitude is `| |T| + e·|S| |`.
-/
namespace HermiteSVP.RiscvCandidate.AxpyMath

open HermiteSVP.RiscvCandidate ExactDivMath

theorem B_int : ((B : ℕ) : ℤ) = 4294967296 := rfl

/-- First pass: `n` signed multiply-add steps. -/
def p1 (tf sf : ℕ → ℕ) (e : ℤ) : ℕ → (ℕ → ℕ) × ℤ
  | 0 => (fun _ => 0, 0)
  | m + 1 =>
    let a : ℤ := (tf m : ℤ) + e * (sf m : ℤ) + (p1 tf sf e m).2
    (Function.update (p1 tf sf e m).1 m (a % 4294967296).toNat, a / 4294967296)

/-- Second pass: optional negation with a signed borrow. -/
def p2 (W : ℕ → ℕ) (neg : Bool) : ℕ → (ℕ → ℕ) × ℤ
  | 0 => (fun _ => 0, 0)
  | m + 1 =>
    let a : ℤ := (if neg then -(W m : ℤ) else (W m : ℤ)) + (p2 W neg m).2
    (Function.update (p2 W neg m).1 m (a % 4294967296).toNat, a / 4294967296)

theorem arrVal_update_succ (f : ℕ → ℕ) (m v : ℕ) :
    arrVal (Function.update f m v) (m + 1) = arrVal f m + v * B ^ m := by
  rw [arrVal, arrVal_congr (Function.update f m v) f m (fun j hj => by
    rw [Function.update_of_ne (by omega)]), Function.update_self]

theorem emod_toNat (a : ℤ) : (((a % 4294967296).toNat : ℕ) : ℤ) = a % 4294967296 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))

theorem emod_toNat_lt (a : ℤ) : (a % 4294967296).toNat < B := by
  have h1 := Int.emod_lt_of_pos a (show (0 : ℤ) < 4294967296 by norm_num)
  have h0 := Int.emod_nonneg a (show (4294967296 : ℤ) ≠ 0 by norm_num)
  rw [B_eq]; omega

theorem update_lt (f : ℕ → ℕ) (m : ℕ) (a : ℤ) (hf : ∀ x, f x < B) :
    ∀ x, Function.update f m (a % 4294967296).toNat x < B := by
  intro x
  by_cases hx : x = m
  · subst hx; rw [Function.update_self]; exact emod_toNat_lt a
  · rw [Function.update_of_ne hx]; exact hf x

theorem p1_spec (tf sf : ℕ → ℕ) (e : ℤ) (E : ℕ) (ht : ∀ x, tf x < B) (hs : ∀ x, sf x < B)
    (he1 : -(E : ℤ) ≤ e) (he2 : e ≤ E) :
    ∀ m, ((arrVal (p1 tf sf e m).1 m : ℤ) + (p1 tf sf e m).2 * (B : ℤ) ^ m =
        arrVal tf m + e * arrVal sf m) ∧
      (∀ x, (p1 tf sf e m).1 x < B) ∧
      -((E : ℤ) + 1) ≤ (p1 tf sf e m).2 ∧ (p1 tf sf e m).2 ≤ E + 1 := by
  intro m
  induction m with
  | zero => simp [p1, arrVal, B_pos]; omega
  | succ m ih =>
    obtain ⟨value, digits, c1, c2⟩ := ih
    set c := (p1 tf sf e m).2 with hc
    set W := (p1 tf sf e m).1 with hW
    have hts := ht m
    have hss := hs m
    rw [B_eq] at hts hss
    have p_le : e * (sf m : ℤ) ≤ E * 4294967295 := by
      have : (sf m : ℤ) ≤ 4294967295 := by omega
      have : (0 : ℤ) ≤ sf m := by positivity
      nlinarith
    have p_ge : -(E * 4294967295 : ℤ) ≤ e * (sf m : ℤ) := by
      have : (sf m : ℤ) ≤ 4294967295 := by omega
      have : (0 : ℤ) ≤ sf m := by positivity
      nlinarith
    set p := e * (sf m : ℤ) with hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((arrVal (Function.update W m _) (m + 1) : ℕ) : ℤ) + _ * _ = _
      rw [arrVal_update_succ]
      push_cast
      rw [emod_toNat, arrVal, arrVal]
      push_cast
      have split := Int.emod_add_mul_ediv ((tf m : ℤ) + p + c) 4294967296
      rw [pow_succ]
      have hB : ((B : ℕ) : ℤ) = 4294967296 := B_int
      have e2 : (p1 tf sf e (m + 1)).2 = ((tf m : ℤ) + p + c) / 4294967296 := rfl
      rw [e2]
      rw [hB] at value ⊢
      linear_combination value + (4294967296 : ℤ) ^ m * split
    · exact update_lt W m _ digits
    · show -((E : ℤ) + 1) ≤ ((tf m : ℤ) + p + c) / 4294967296
      omega
    · show ((tf m : ℤ) + p + c) / 4294967296 ≤ E + 1
      omega

theorem p2_spec (W : ℕ → ℕ) (neg : Bool) (hw : ∀ x, W x < B) :
    ∀ m, ((arrVal (p2 W neg m).1 m : ℤ) + (p2 W neg m).2 * (B : ℤ) ^ m =
        if neg then -(arrVal W m : ℤ) else arrVal W m) ∧
      (∀ x, (p2 W neg m).1 x < B) ∧
      -1 ≤ (p2 W neg m).2 ∧ (p2 W neg m).2 ≤ 0 := by
  intro m
  induction m with
  | zero => cases neg <;> simp [p2, arrVal, B_pos]
  | succ m ih =>
    obtain ⟨value, digits, c1, c2⟩ := ih
    set c := (p2 W neg m).2 with hc
    set V := (p2 W neg m).1 with hV
    have hwm := hw m
    rw [B_eq] at hwm
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((arrVal (Function.update V m _) (m + 1) : ℕ) : ℤ) + _ * _ = _
      rw [arrVal_update_succ]
      push_cast
      rw [emod_toNat, arrVal]
      have split := Int.emod_add_mul_ediv ((if neg then -(W m : ℤ) else (W m : ℤ)) + c) 4294967296
      rw [pow_succ]
      have hB : ((B : ℕ) : ℤ) = 4294967296 := B_int
      have e2 : (p2 W neg (m + 1)).2 = ((if neg then -(W m : ℤ) else (W m : ℤ)) + c) / 4294967296 := rfl
      rw [e2]
      rw [hB] at value ⊢
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte] at value split ⊢
        push_cast
        rw [hB]
        linear_combination value + (4294967296 : ℤ) ^ m * split
      · simp only [↓reduceIte] at value split ⊢
        push_cast
        rw [hB]
        linear_combination value + (4294967296 : ℤ) ^ m * split
    · exact update_lt V m _ digits
    · show -1 ≤ ((if neg then -(W m : ℤ) else (W m : ℤ)) + c) / 4294967296
      cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · show ((if neg then -(W m : ℤ) else (W m : ℤ)) + c) / 4294967296 ≤ 0
      cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The digits stored by both passes and the top digit. -/
def finalDigits (tf sf : ℕ → ℕ) (e : ℤ) (n : ℕ) : ℕ → ℕ :=
  let c := (p1 tf sf e n).2
  let r := p2 (p1 tf sf e n).1 (decide (c < 0)) n
  Function.update r.1 n (|c| + r.2).toNat

theorem finalDigits_spec (tf sf : ℕ → ℕ) (e : ℤ) (E n : ℕ) (ht : ∀ x, tf x < B) (hs : ∀ x, sf x < B)
    (he1 : -(E : ℤ) ≤ e) (he2 : e ≤ E) (hE : E ≤ 2 ^ 30) :
    let R : ℤ := arrVal tf n + e * arrVal sf n
    (arrVal (finalDigits tf sf e n) (n + 1) : ℤ) = |R| ∧
      (∀ x, finalDigits tf sf e n x < B) ∧
      (decide ((p1 tf sf e n).2 < 0) = decide (R < 0)) ∧
      ((p1 tf sf e n).2 ≤ 2 ^ 30 + 1) ∧ (-(2 ^ 30 + 1 : ℤ) ≤ (p1 tf sf e n).2) ∧
      (0 ≤ |(p1 tf sf e n).2| + (p2 (p1 tf sf e n).1 (decide ((p1 tf sf e n).2 < 0)) n).2) := by
  intro R
  obtain ⟨v1, d1, c1, c2⟩ := p1_spec tf sf e E ht hs he1 he2 n
  set c := (p1 tf sf e n).2 with hc
  set W := (p1 tf sf e n).1 with hW
  obtain ⟨v2, d2, b1, b2⟩ := p2_spec W (decide (c < 0)) d1 n
  have Wlt := arrVal_lt W n (fun j _ => d1 j)
  have Wnn : (0 : ℤ) ≤ arrVal W n := by positivity
  have Wlt' : (arrVal W n : ℤ) < (B : ℤ) ^ n := by exact_mod_cast Wlt
  have W2lt := arrVal_lt (p2 W (decide (c < 0)) n).1 n (fun j _ => d2 j)
  have W2lt' : (arrVal (p2 W (decide (c < 0)) n).1 n : ℤ) < (B : ℤ) ^ n := by exact_mod_cast W2lt
  have Bn : (0 : ℤ) < (B : ℤ) ^ n := by have := B_pos; positivity
  have sign : c < 0 ↔ R < 0 := by
    constructor
    · intro h
      have : c * (B : ℤ) ^ n ≤ -((B : ℤ) ^ n) := by nlinarith
      show (arrVal tf n : ℤ) + e * arrVal sf n < 0
      linarith
    · intro h
      by_contra hn
      push_neg at hn
      have : 0 ≤ c * (B : ℤ) ^ n := by positivity
      have : (0 : ℤ) ≤ arrVal W n + c * (B : ℤ) ^ n := by linarith
      have : (arrVal tf n : ℤ) + e * arrVal sf n < 0 := h
      linarith
  have topNonneg : 0 ≤ |c| + (p2 W (decide (c < 0)) n).2 := by
    by_cases h : c < 0
    · rw [abs_of_neg h]; omega
    · have hd : decide (c < 0) = false := by simp [h]
      rw [hd] at v2 b1 b2 W2lt' ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at v2
      have : (p2 W false n).2 = 0 := by
        by_contra hne
        have hle : (p2 W false n).2 ≤ -1 := by omega
        have : (B : ℤ) ^ n ≤ -(p2 W false n).2 * (B : ℤ) ^ n := by nlinarith
        linarith
      rw [this]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, topNonneg⟩
  · unfold finalDigits
    simp only
    rw [arrVal_update_succ]
    push_cast
    rw [Int.toNat_of_nonneg topNonneg]
    show (arrVal (p2 W (decide (c < 0)) n).1 n : ℤ) + (|c| + (p2 W (decide (c < 0)) n).2) * (B : ℤ) ^ n = |R|
    by_cases h : c < 0
    · have hR : R < 0 := sign.1 h
      rw [abs_of_neg h, abs_of_neg hR]
      have hd : decide (c < 0) = true := by simp [h]
      rw [hd] at v2 ⊢
      simp only [↓reduceIte] at v2
      show _ = -((arrVal tf n : ℤ) + e * arrVal sf n)
      linear_combination v2 - v1
    · have hR : ¬ R < 0 := fun r => h (sign.2 r)
      push_neg at h hR
      rw [abs_of_nonneg h, abs_of_nonneg hR]
      have hn : ¬ c < 0 := not_lt.2 h
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] at v2 ⊢
      show _ = (arrVal tf n : ℤ) + e * arrVal sf n
      linear_combination v2 + v1
  · intro x
    show Function.update (p2 W (decide (c < 0)) n).1 n (|c| + (p2 W (decide (c < 0)) n).2).toNat x < B
    by_cases hx : x = n
    · rw [hx, Function.update_self]
      have : |c| + (p2 W (decide (c < 0)) n).2 ≤ E + 1 := by
        rcases abs_cases c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
      rw [B_eq]
      exact (Int.toNat_lt' (by norm_num)).2 (by push_cast; omega)
    · rw [Function.update_of_ne hx]; exact d2 x
  · exact decide_eq_decide.2 sign
  · omega
  · omega

end HermiteSVP.RiscvCandidate.AxpyMath
