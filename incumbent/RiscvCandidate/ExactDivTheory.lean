import RiscvCandidate.ExactDivCode

/-!
Arithmetic facts connecting the limb lists of the operands with the arrays the
exact division routine computes: shifted digit windows, the odd part of the
divisor, and the uniqueness of the Hensel quotient.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open ExactDivMath

theorem B_val : B = 2 ^ 32 := rfl

theorem limbValue_digit (digits : List Nat) (valid : ValidLimbs digits) :
    ∀ k, limbValue digits / B ^ k % B = digits.getD k 0 := by
  induction digits with
  | nil => intro k; simp [limbValue]
  | cons d rest ih =>
    have hd : d < B := valid d (by simp)
    have tail : ValidLimbs rest := fun x hx => valid x (by simp [hx])
    intro k
    cases k with
    | zero =>
      simp only [limbValue, pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    | succ k =>
      simp only [limbValue, List.getD_cons_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, show d + limbBase * limbValue rest =
        d + B * limbValue rest from rfl, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hd, zero_add]
      exact ih tail k

theorem arrVal_digits (W : Nat) : ∀ Q, arrVal (fun i => W / B ^ i % B) Q = W % B ^ Q := by
  intro Q
  induction Q with
  | zero => simp [arrVal, Nat.mod_one]
  | succ Q ih =>
    rw [arrVal, ih, Nat.mod_pow_succ]
    ring

theorem two_pow_split (t : Nat) (ht : t ≤ 32) : B = 2 ^ t * 2 ^ (32 - t) := by
  rw [B_val, ← pow_add]; congr 1; omega

/-- The shifted digit window is digit `i` of the value shifted right by `32·a + t` bits. -/
theorem shiftedDigit_eq (digits : List Nat) (valid : ValidLimbs digits) (a t i : Nat) (ht : t < 32) :
    shiftedDigit (fun k => digits.getD k 0) digits.length a t i =
      limbValue digits / 2 ^ (32 * a + t) / B ^ i % B := by
  set V := limbValue digits
  have fzEq : ∀ k, fz (fun k => digits.getD k 0) digits.length k = V / B ^ k % B := by
    intro k
    unfold fz
    rw [limbValue_digit digits valid k]
    split
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]
  unfold shiftedDigit
  rw [fzEq, fzEq]
  set X := V / B ^ (a + i)
  have hX1 : V / B ^ (a + i + 1) = X / B := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hX1]
  have low : X % B + X / B % B * 2 ^ 32 = X % (B * B) := by
    rw [Nat.mod_mul, B_val]; ring
  rw [low]
  have whole : V / 2 ^ (32 * a + t) / B ^ i = X / 2 ^ t := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    congr 1
    rw [pow_add, pow_add, B_val, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  rw [whole]
  -- (X % B²) / 2^t ≡ X / 2^t (mod B)
  obtain ⟨c, hc⟩ : ∃ c, B * B = 2 ^ t * (B * c) := ⟨2 ^ (32 - t), by
    rw [two_pow_split t ht.le]; ring⟩
  set M := X / (B * B) with hM
  have split : X = X % (B * B) + 2 ^ t * (B * (c * M)) := by
    have h1 := Nat.mod_add_div X (B * B)
    rw [← hM] at h1
    rw [show 2 ^ t * (B * (c * M)) = (2 ^ t * (B * c)) * M by ring, ← hc]
    exact h1.symm
  rw [← B_val]
  conv_rhs => rw [split]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

/-- Value of the shifted window array. -/
theorem shifted_arrVal (digits : List Nat) (valid : ValidLimbs digits) (a t Q : Nat) (ht : t < 32) :
    arrVal (shiftedDigit (fun k => digits.getD k 0) digits.length a t) Q =
      limbValue digits / 2 ^ (32 * a + t) % B ^ Q := by
  rw [arrVal_congr _ (fun i => limbValue digits / 2 ^ (32 * a + t) / B ^ i % B) Q
    (fun j _ => shiftedDigit_eq digits valid a t j ht), arrVal_digits]

/-- The divisor has `32·a + t` trailing zero bits and an odd remaining part. -/
theorem divisor_odd_part (digits : List Nat) (valid : ValidLimbs digits) (a : Nat)
    (low : ∀ k < a, digits.getD k 0 = 0) (w : Nat) (hw : digits.getD a 0 = w) (h0 : 0 < w) :
    2 ^ (32 * a + (ctzAll w).2) ∣ limbValue digits ∧
      limbValue digits / 2 ^ (32 * a + (ctzAll w).2) % 2 = 1 := by
  have hwB : w < 2 ^ 32 := by
    rw [← hw, ← limbValue_digit digits valid a]; exact Nat.mod_lt _ B_pos
  obtain ⟨ht, hsplit, hodd, _⟩ := ctzAll_spec w h0 hwB
  set t := (ctzAll w).2 with htdef
  set V := limbValue digits
  set w' := (ctzAll w).1
  have lowZero : V % B ^ a = 0 := by
    rw [← arrVal_digits V a]
    rw [arrVal_congr _ (fun _ => 0) a (fun j hj => by
      rw [limbValue_digit digits valid j, low j hj])]
    exact arrVal_zero_fun a
  set Y := V / B ^ a
  have hV : V = B ^ a * Y := by
    have := Nat.mod_add_div V (B ^ a); rw [lowZero, zero_add] at this; exact this.symm
  set K := Y / B with hK
  have hY : Y = w + B * K := by
    have := Nat.mod_add_div Y B
    have digit : Y % B = w := by rw [← hw, ← limbValue_digit digits valid a]
    rw [digit, ← hK] at this; exact this.symm
  set Z := w' + 2 ^ (32 - t) * K
  have hpow : 2 ^ (32 * a + t) = B ^ a * 2 ^ t := by
    rw [pow_add, B_val, ← pow_mul]
  have hVZ : V = 2 ^ (32 * a + t) * Z := by
    rw [hpow, hV, mul_assoc]
    congr 1
    rw [hY, hsplit, two_pow_split t ht.le]
    simp only [Z]
    ring
  have hZ : Z % 2 = 1 := by
    have even : 2 ^ (32 - t) % 2 = 0 := by
      obtain ⟨u, hu⟩ : ∃ u, 32 - t = u + 1 := ⟨31 - t, by omega⟩
      rw [hu, pow_succ]; simp
    simp only [Z]
    rw [Nat.add_mod, Nat.mul_mod, even, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, hodd]
  refine ⟨⟨Z, hVZ⟩, ?_⟩
  rw [hVZ, Nat.mul_div_cancel_left _ (by positivity)]
  exact hZ

/-- Digits `g i, …, g (i+count-1)` as a little-endian list. -/
def digitList (g : ℕ → ℕ) : ℕ → ℕ → List Nat
  | _, 0 => []
  | i, count + 1 => g i :: digitList g (i + 1) count

theorem digitList_length (g : ℕ → ℕ) : ∀ i count, (digitList g i count).length = count := by
  intro i count
  induction count generalizing i with
  | zero => rfl
  | succ count ih => simp [digitList, ih]

theorem digitList_getElem (g : ℕ → ℕ) : ∀ count i k (hk : k < (digitList g i count).length),
    (digitList g i count)[k] = g (i + k) := by
  intro count
  induction count with
  | zero => intro i k hk; simp [digitList] at hk
  | succ count ih =>
    intro i k hk
    cases k with
    | zero => simp [digitList]
    | succ k =>
      simp only [digitList, List.getElem_cons_succ]
      rw [ih (i + 1) k]; congr 1; ring

theorem digitList_value (g : ℕ → ℕ) : ∀ count i, limbValue (digitList g i count) = winVal g i count := by
  intro count
  induction count with
  | zero => intro i; rfl
  | succ count ih =>
    intro i
    rw [winVal_succ_shift, digitList, limbValue, ih]
    show g i + B * winVal g (i + 1) count = _
    ring

theorem digitList_valid (g : ℕ → ℕ) (hg : ∀ x, g x < B) (i count : ℕ) : ValidLimbs (digitList g i count) := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [digitList_getElem]; exact hg _

/-- Digits of an array agree with the digits of its value. -/
theorem arrVal_digit (g : ℕ → ℕ) (hg : ∀ x, g x < B) (Q x : ℕ) (hx : x < Q) :
    arrVal g Q / B ^ x % B = g x := by
  have value := digitList_value g Q 0
  rw [winVal_zero_start] at value
  rw [← value, limbValue_digit _ (digitList_valid g hg 0 Q) x,
    List.getD_eq_getElem _ _ (by rw [digitList_length]; exact hx), digitList_getElem, zero_add]

theorem limbValue_last_lower' (digits : List Nat) (nonempty : digits ≠ [])
    (top : digits.getLast! ≠ 0) : B ^ (digits.length - 1) ≤ limbValue digits := by
  induction digits with
  | nil => exact absurd rfl nonempty
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [limbValue] at top ⊢
      omega
    | cons b tail =>
      have inner := ih (by simp) (by simpa using top)
      simp only [List.length_cons, Nat.add_sub_cancel] at inner ⊢
      rw [limbValue]
      calc B ^ (tail.length + 1) = B * B ^ tail.length := by ring
        _ ≤ B * limbValue (b :: tail) := Nat.mul_le_mul_left B inner
        _ ≤ a + limbBase * limbValue (b :: tail) := Nat.le_add_left _ _

/-- Length bounds for an exact quotient. -/
theorem quotient_lengths (V Dv N D : ℕ) (hV : V < B ^ N) (hDv : B ^ (D - 1) ≤ Dv) (hD : 0 < D)
    (dvd : Dv ∣ V) (nonzero : V ≠ 0) :
    D ≤ N ∧ V / Dv < B ^ (N - D + 1) ∧ 0 < V / Dv := by
  obtain ⟨q, hq⟩ := dvd
  have Dpos : 0 < Dv := lt_of_lt_of_le (pow_pos B_pos _) hDv
  have qpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hq; exact absurd hq nonzero
    · exact h
  have hdiv : V / Dv = q := by rw [hq, Nat.mul_div_cancel_left _ Dpos]
  have DvleV : Dv ≤ V := by rw [hq]; exact Nat.le_mul_of_pos_right _ qpos
  have DleN : D ≤ N := by
    by_contra h
    have : B ^ N ≤ B ^ (D - 1) := Nat.pow_le_pow_right B_pos (by omega)
    omega
  refine ⟨DleN, ?_, by rw [hdiv]; exact qpos⟩
  rw [hdiv]
  by_contra h
  push Not at h
  have big : B ^ (N - D + 1) * B ^ (D - 1) ≤ q * Dv := Nat.mul_le_mul h hDv
  rw [← pow_add, show N - D + 1 + (D - 1) = N by omega, mul_comm q Dv, ← hq] at big
  omega

/-- The Hensel loops recover the exact quotient. -/
theorem hensel_quotient (Df Rf : ℕ → ℕ) (hD : ∀ j, Df j < B) (hR : ∀ x, Rf x < B)
    (inv Q d' q : ℕ) (odd : d' % 2 = 1) (hinv : Df 0 * inv % B = 1)
    (hDf : arrVal Df Q = d' % B ^ Q) (hRf : arrVal Rf Q = (q * d') % B ^ Q) (hq : q < B ^ Q) :
    let out := outer Df inv Q 0 Q Rf (fun _ => 0)
    (∀ x, out.2 x < B) ∧ arrVal out.2 Q = q := by
  intro out
  obtain ⟨digits, _, cong⟩ := outer_spec Df inv Q hD hinv Q 0 Rf (fun _ => 0) hR (fun _ => B_pos) (by omega)
    (fun x hx => by omega)
  simp only [pow_zero, mul_one, winVal_zero_start] at cong
  refine ⟨digits, ?_⟩
  apply quotient_recovery d' q _ Q odd hq (arrVal_lt _ _ (fun j _ => digits j))
  rw [hDf, hRf] at cong
  -- (d' % B^Q) * qv ≡ (q * d') % B^Q
  have c1 : d' % B ^ Q * arrVal out.2 Q ≡ d' * arrVal out.2 Q [MOD B ^ Q] :=
    Nat.ModEq.mul_right _ (Nat.mod_modEq d' _)
  have c2 : q * d' % B ^ Q ≡ d' * q [MOD B ^ Q] := by
    rw [mul_comm q d']; exact Nat.mod_modEq _ _
  exact (c1.symm.trans cong).trans c2

/-- Number of base-`B` digits of a positive value below `B^Q`. -/
theorem digit_count (q Q : ℕ) (pos : 0 < q) (hq : q < B ^ Q) :
    ∃ len, 0 < len ∧ len ≤ Q ∧ q < B ^ len ∧ B ^ (len - 1) ≤ q := by
  classical
  have ex : ∃ l, q < B ^ l := ⟨Q, hq⟩
  refine ⟨Nat.find ex, ?_, Nat.find_min' ex hq, Nat.find_spec ex, ?_⟩
  · by_contra h
    push Not at h
    have : Nat.find ex = 0 := by omega
    have spec := Nat.find_spec ex
    rw [this] at spec
    simp at spec; omega
  · have := Nat.find_min ex (m := Nat.find ex - 1) (by
      by_contra h; push Not at h
      have : Nat.find ex = 0 := by omega
      have spec := Nat.find_spec ex
      rw [this] at spec; simp at spec; omega)
    push Not at this; exact this

end HermiteSVP.RiscvCandidate.ExactDiv
