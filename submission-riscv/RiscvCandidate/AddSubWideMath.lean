import RiscvCandidate.MulWideMath

/-!
Arithmetic model of the frame-free signed addition/subtraction block `addsub`:
a carry-propagating magnitude addition, a borrow-propagating magnitude
subtraction, and the top-down magnitude comparison.
-/
namespace HermiteSVP.RiscvCandidate.AddSubWide

open HermiteSVP.RiscvCandidate ExactDivMath

/-- Digits and carry after adding the low `k` digits. -/
def addStep (a b : ℕ → ℕ) : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (fun _ => 0, 0)
  | k + 1 =>
    (Function.update (addStep a b k).1 k ((a k + b k + (addStep a b k).2) % B),
      (a k + b k + (addStep a b k).2) / B)

theorem arrVal_update_low (f : ℕ → ℕ) (k v : ℕ) : arrVal (Function.update f k v) k = arrVal f k :=
  arrVal_congr _ _ k (fun j hj => Function.update_of_ne (by omega) _ _)

theorem addStep_spec (a b : ℕ → ℕ) (ha : ∀ x, a x < B) (hb : ∀ x, b x < B) : ∀ k,
    (addStep a b k).2 ≤ 1 ∧ (∀ x, (addStep a b k).1 x < B) ∧
    (∀ x, k ≤ x → (addStep a b k).1 x = 0) ∧
    arrVal (addStep a b k).1 k + (addStep a b k).2 * B ^ k = arrVal a k + arrVal b k
  | 0 => ⟨Nat.zero_le 1, fun _ => B_pos, fun _ _ => rfl, by simp [addStep, arrVal]⟩
  | k + 1 => by
    obtain ⟨c1, dl, zr, val⟩ := addStep_spec a b ha hb k
    set o := (addStep a b k).1
    set c := (addStep a b k).2
    have hs : a k + b k + c < 2 * B := by have := ha k; have := hb k; omega
    refine ⟨?_, fun x => ?_, fun x hx => ?_, ?_⟩
    · show (a k + b k + c) / B ≤ 1
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hs))
    · show Function.update o k _ x < B
      by_cases h : x = k
      · subst h; rw [Function.update_self]; exact Nat.mod_lt _ B_pos
      · rw [Function.update_of_ne h]; exact dl x
    · show Function.update o k _ x = 0
      rw [Function.update_of_ne (by omega)]; exact zr x (by omega)
    · show arrVal (Function.update o k ((a k + b k + c) % B)) (k + 1) + (a k + b k + c) / B * B ^ (k + 1) =
        arrVal a (k + 1) + arrVal b (k + 1)
      rw [arrVal, arrVal_update_low, Function.update_self, arrVal, arrVal, pow_succ]
      have dm := Nat.div_add_mod (a k + b k + c) B
      have e : (a k + b k + c) % B * B ^ k + (a k + b k + c) / B * (B ^ k * B) =
          (a k + b k + c) * B ^ k := by
        rw [← dm]; ring_nf; rw [Nat.div_add_mod]
      nlinarith [e, val]

/-- Digits and borrow after subtracting the low `k` digits. -/
def subStep (a b : ℕ → ℕ) : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (fun _ => 0, 0)
  | k + 1 =>
    (Function.update (subStep a b k).1 k ((a k + B - b k - (subStep a b k).2) % B),
      if a k < b k + (subStep a b k).2 then 1 else 0)

theorem sub_digit (x y c : ℕ) (hx : x < B) (hy : y < B) (hc : c ≤ 1) :
    (x + B - y - c) % B + y + c = x + (if x < y + c then 1 else 0) * B := by
  by_cases h : x < y + c
  · rw [if_pos h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [if_neg h, show x + B - y - c = (x - y - c) + B * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]; omega

theorem subStep_spec (a b : ℕ → ℕ) (ha : ∀ x, a x < B) (hb : ∀ x, b x < B) : ∀ k,
    (subStep a b k).2 ≤ 1 ∧ (∀ x, (subStep a b k).1 x < B) ∧
    (∀ x, k ≤ x → (subStep a b k).1 x = 0) ∧
    arrVal (subStep a b k).1 k + arrVal b k = arrVal a k + (subStep a b k).2 * B ^ k
  | 0 => ⟨Nat.zero_le 1, fun _ => B_pos, fun _ _ => rfl, by simp [subStep, arrVal]⟩
  | k + 1 => by
    obtain ⟨c1, dl, zr, val⟩ := subStep_spec a b ha hb k
    set o := (subStep a b k).1
    set c := (subStep a b k).2
    refine ⟨?_, fun x => ?_, fun x hx => ?_, ?_⟩
    · show (if a k < b k + c then 1 else 0) ≤ 1
      split <;> omega
    · show Function.update o k _ x < B
      by_cases h : x = k
      · subst h; rw [Function.update_self]; exact Nat.mod_lt _ B_pos
      · rw [Function.update_of_ne h]; exact dl x
    · show Function.update o k _ x = 0
      rw [Function.update_of_ne (by omega)]; exact zr x (by omega)
    · show arrVal (Function.update o k ((a k + B - b k - c) % B)) (k + 1) + arrVal b (k + 1) =
        arrVal a (k + 1) + (if a k < b k + c then 1 else 0) * B ^ (k + 1)
      rw [arrVal, arrVal_update_low, Function.update_self, arrVal, arrVal, pow_succ]
      have d := sub_digit (a k) (b k) c (ha k) (hb k) c1
      have e : ((a k + B - b k - c) % B + b k + c) * B ^ k =
          (a k + (if a k < b k + c then 1 else 0) * B) * B ^ k := by rw [d]
      nlinarith [e, val]

theorem subStep_no_borrow (a b : ℕ → ℕ) (ha : ∀ x, a x < B) (hb : ∀ x, b x < B) (k : ℕ)
    (ge : arrVal b k ≤ arrVal a k) : (subStep a b k).2 = 0 := by
  obtain ⟨c1, dl, _, val⟩ := subStep_spec a b ha hb k
  have lt := arrVal_lt _ k (fun j _ => dl j)
  rcases (show (subStep a b k).2 = 0 ∨ (subStep a b k).2 = 1 by omega) with h | h
  · exact h
  · rw [h, one_mul] at val; omega

/-- Equal digits above `j` cancel in a comparison. -/
theorem arrVal_top_cancel (a b : ℕ → ℕ) (L j : ℕ) (hj : j < L)
    (eq : ∀ x, j < x → x < L → a x = b x) :
    arrVal a L + arrVal b (j + 1) = arrVal b L + arrVal a (j + 1) := by
  rw [winVal_mod_split a (j + 1) L (by omega), winVal_mod_split b (j + 1) L (by omega),
    winVal_congr a b (j + 1) (L - (j + 1)) (fun i hi => eq _ (by omega) (by omega))]
  ring

theorem arrVal_lt_top (a b : ℕ → ℕ) (ha : ∀ x, a x < B) (j : ℕ) (h : a j < b j) :
    arrVal a (j + 1) < arrVal b (j + 1) := by
  rw [arrVal, arrVal]
  have l1 := arrVal_lt a j (fun x _ => ha x)
  have : (a j + 1) * B ^ j ≤ b j * B ^ j := Nat.mul_le_mul_right _ h
  nlinarith

end HermiteSVP.RiscvCandidate.AddSubWide
