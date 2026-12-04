import RiscvCandidate.ExactDivMath

/-!
Arithmetic model of the 64-bit-word schoolbook multiplication `mul64`.

The right operand is packed into 64-bit words (two 32-bit limbs each). Every
row multiplies one packed word of the left operand by the packed right operand
and accumulates into a 64-bit-word array `P`; the final array is unpacked back
into 32-bit limbs.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open HermiteSVP.RiscvCandidate ExactDivMath

abbrev W : Nat := 2 ^ 64

theorem W_eq : W = B * B := by unfold W B limbBase; norm_num

/-- Value of the first `n` words of a base-`2^64` array. -/
def val64 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => val64 f n + f n * W ^ n

theorem val64_congr (f g : ℕ → ℕ) : ∀ n, (∀ j < n, f j = g j) → val64 f n = val64 g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [val64, val64, val64_congr f g n (fun j hj => h j (by omega)), h n (by omega)]

theorem val64_lt (f : ℕ → ℕ) : ∀ n, (∀ j < n, f j < W) → val64 f n < W ^ n
  | 0, _ => by simp [val64]
  | n + 1, h => by
    have ih := val64_lt f n (fun j hj => h j (by omega))
    have d := h n (by omega)
    rw [val64, pow_succ]
    have : f n * W ^ n ≤ (W - 1) * W ^ n := Nat.mul_le_mul_right _ (by omega)
    have e : (W - 1) * W ^ n + W ^ n = W ^ n * W := by
      rw [Nat.sub_mul, one_mul, mul_comm]
      have : W ^ n ≤ W ^ n * W := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    omega

theorem val64_update_lt (f : ℕ → ℕ) (n m v : ℕ) (h : n ≤ m) :
    val64 (Function.update f m v) n = val64 f n :=
  val64_congr _ _ n (fun j hj => by rw [Function.update_of_ne (by omega)])

/-- Pack two 32-bit limbs per word. -/
def pack (f : ℕ → ℕ) (w : ℕ) : ℕ := f (2 * w) + B * f (2 * w + 1)

theorem val64_pack (f : ℕ → ℕ) : ∀ m, val64 (pack f) m = arrVal f (2 * m)
  | 0 => rfl
  | m + 1 => by
    rw [val64, val64_pack f m, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, arrVal, arrVal, pack, W_eq]
    rw [mul_pow, ← pow_add, ← two_mul, pow_succ]
    ring

theorem pack_lt (f : ℕ → ℕ) (h : ∀ x, f x < B) (w : ℕ) : pack f w < W := by
  unfold pack; rw [W_eq]
  have a := h (2 * w); have b := h (2 * w + 1)
  have : B * f (2 * w + 1) ≤ B * (B - 1) := Nat.mul_le_mul_left _ (by omega)
  have : B * (B - 1) + B = B * B := by
    rw [Nat.mul_sub, mul_one]; have : B ≤ B * B := Nat.le_mul_of_pos_left _ B_pos; omega
  omega

/-- Unpack words into limbs. -/
def unpack (P : ℕ → ℕ) (k : ℕ) : ℕ := if k % 2 = 0 then P (k / 2) % B else P (k / 2) / B

theorem unpack_lt (P : ℕ → ℕ) (h : ∀ x, P x < W) (k : ℕ) : unpack P k < B := by
  unfold unpack; split
  · exact Nat.mod_lt _ B_pos
  · have := h (k / 2); rw [W_eq] at this; exact Nat.div_lt_of_lt_mul this

theorem arrVal_unpack (P : ℕ → ℕ) : ∀ m, arrVal (unpack P) (2 * m) = val64 P m
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, arrVal, arrVal, arrVal_unpack P m, val64]
    have e1 : unpack P (2 * m) = P m % B := by
      unfold unpack; rw [if_pos (by omega), show 2 * m / 2 = m by omega]
    have e2 : unpack P (2 * m + 1) = P m / B := by
      unfold unpack; rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega]
    rw [e1, e2, W_eq, mul_pow, ← pow_add, ← two_mul, pow_succ]
    have := Nat.mod_add_div (P m) B
    conv_rhs => rw [← this]
    ring

/-! ### Schoolbook rows -/

/-- Inner loop of row `i`: `j` multiply-accumulate steps with a word carry. -/
def inner (P : ℕ → ℕ) (a : ℕ) (Bf : ℕ → ℕ) (i : ℕ) : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (P, 0)
  | j + 1 =>
    let r := inner P a Bf i j
    let s := r.1 (i + j) + a * Bf j + r.2
    (Function.update r.1 (i + j) (s % W), s / W)

theorem inner_spec (P : ℕ → ℕ) (a : ℕ) (Bf : ℕ → ℕ) (i : ℕ) (hP : ∀ x, P x < W) (ha : a < W)
    (hB : ∀ x, Bf x < W) : ∀ j,
    val64 (inner P a Bf i j).1 (i + j) + (inner P a Bf i j).2 * W ^ (i + j) =
      val64 P (i + j) + a * val64 Bf j * W ^ i ∧
    (∀ x, (inner P a Bf i j).1 x < W) ∧ (inner P a Bf i j).2 < W ∧
    (∀ x, (x < i ∨ i + j ≤ x) → (inner P a Bf i j).1 x = P x)
  | 0 => ⟨by simp [inner, val64], by simpa [inner] using hP, by simp [inner], by simp [inner]⟩
  | j + 1 => by
    obtain ⟨v, d, c, f⟩ := inner_spec P a Bf i hP ha hB j
    set r := inner P a Bf i j with hr
    have step : inner P a Bf i (j + 1) =
        (Function.update r.1 (i + j) ((r.1 (i + j) + a * Bf j + r.2) % W),
          (r.1 (i + j) + a * Bf j + r.2) / W) := rfl
    have rij : r.1 (i + j) = P (i + j) := f _ (Or.inr le_rfl)
    set s := r.1 (i + j) + a * Bf j + r.2 with hs
    have sB : s < W * W := by
      have h1 := hP (i + j); have h2 := hB j
      have : a * Bf j ≤ (W - 1) * (W - 1) := Nat.mul_le_mul (by omega) (by omega)
      have : (W - 1) * (W - 1) + (W - 1) + (W - 1) < W * W := by
        have : (W - 1) * (W - 1) + 2 * (W - 1) + 1 = W * W := by
          have hW : 1 ≤ W := Nat.one_le_two_pow
          zify [hW]; ring
        omega
      omega
    rw [step]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show i + (j + 1) = i + j + 1 by ring, val64, val64_update_lt _ _ _ _ le_rfl,
        Function.update_self, val64, val64, ← rij]
      have dm := Nat.mod_add_div s W
      have e : (s % W + W * (s / W)) * W ^ (i + j) = s * W ^ (i + j) := by rw [dm]
      calc val64 r.1 (i + j) + s % W * W ^ (i + j) + s / W * W ^ (i + j + 1)
          = val64 r.1 (i + j) + (s % W + W * (s / W)) * W ^ (i + j) := by ring
        _ = val64 r.1 (i + j) + s * W ^ (i + j) := by rw [e]
        _ = (val64 r.1 (i + j) + r.2 * W ^ (i + j)) + (r.1 (i + j) + a * Bf j) * W ^ (i + j) := by
            rw [hs]; ring
        _ = _ := by rw [v, pow_add]; ring
    · intro x
      by_cases hx : x = i + j
      · subst hx; rw [Function.update_self]; exact Nat.mod_lt _ (by positivity)
      · rw [Function.update_of_ne hx]; exact d x
    · exact Nat.div_lt_of_lt_mul sB
    · intro x hx
      rw [Function.update_of_ne (by omega)]; exact f x (by omega)

/-- A complete row: inner loop, then the carry stored at word `i + WB`. -/
def rowRes (P : ℕ → ℕ) (a : ℕ) (Bf : ℕ → ℕ) (i WB : ℕ) : ℕ → ℕ :=
  Function.update (inner P a Bf i WB).1 (i + WB) (inner P a Bf i WB).2

/-- All rows. -/
def rows (P0 : ℕ → ℕ) (A Bf : ℕ → ℕ) (WB : ℕ) : ℕ → (ℕ → ℕ)
  | 0 => P0
  | i + 1 => rowRes (rows P0 A Bf WB i) (A i) Bf i WB

theorem rows_spec (P0 : ℕ → ℕ) (A Bf : ℕ → ℕ) (WB : ℕ) (hP : ∀ x, P0 x < W) (zero : ∀ x < WB, P0 x = 0)
    (hA : ∀ x, A x < W) (hB : ∀ x, Bf x < W) : ∀ i,
    val64 (rows P0 A Bf WB i) (i + WB) = val64 A i * val64 Bf WB ∧ (∀ x, rows P0 A Bf WB i x < W)
  | 0 => by
    refine ⟨?_, hP⟩
    simp only [rows, zero_add, val64, zero_mul]
    rw [val64_congr P0 (fun _ => 0) WB zero]
    clear zero; induction WB with
    | zero => rfl
    | succ n ih => simp [val64, ih]
  | i + 1 => by
    obtain ⟨v, d⟩ := rows_spec P0 A Bf WB hP zero hA hB i
    obtain ⟨v1, d1, c1, _⟩ := inner_spec (rows P0 A Bf WB i) (A i) Bf i d (hA i) hB WB
    refine ⟨?_, ?_⟩
    · show val64 (Function.update _ _ _) _ = _
      rw [show i + 1 + WB = i + WB + 1 by ring, val64, val64_update_lt _ _ _ _ le_rfl,
        Function.update_self, v1, v, val64]
      ring
    · intro x
      show rowRes _ _ _ _ _ x < W
      unfold rowRes
      by_cases hx : x = i + WB
      · subst hx; rw [Function.update_self]; exact c1
      · rw [Function.update_of_ne hx]; exact d1 x

/-! ### Limb lists -/

def fz (f : ℕ → ℕ) (L k : ℕ) : ℕ := if k < L then f k else 0

theorem fz_lt (f : ℕ → ℕ) (L : ℕ) (hf : ∀ x, f x < B) (x : ℕ) : fz f L x < B := by
  unfold fz; split
  · exact hf x
  · exact B_pos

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

theorem getD_lt (d : List Nat) (valid : ValidLimbs d) (k : Nat) : d.getD k 0 < B := by
  rw [← limbValue_digit d valid k]; exact Nat.mod_lt _ B_pos

theorem arrVal_digits (V : Nat) : ∀ Q, arrVal (fun i => V / B ^ i % B) Q = V % B ^ Q := by
  intro Q
  induction Q with
  | zero => simp [arrVal, Nat.mod_one]
  | succ Q ih =>
    rw [arrVal, ih, Nat.mod_pow_succ]
    ring

theorem arrVal_stored (d : List Nat) (valid : ValidLimbs d) (n : Nat) (hn : d.length ≤ n) :
    arrVal (fz (fun k => d.getD k 0) d.length) n = limbValue d := by
  have fzEq : ∀ k, fz (fun k => d.getD k 0) d.length k = limbValue d / B ^ k % B := by
    intro k; unfold fz; rw [limbValue_digit d valid k]; split
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  rw [arrVal_congr _ _ n (fun j _ => fzEq j), arrVal_digits]
  apply Nat.mod_eq_of_lt
  have h := limbValue_lt_pow d valid
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hn)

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

theorem limbValue_last_lower (digits : List Nat) (nonempty : digits ≠ [])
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

/-- Truncating an array with zero digits above `n`. -/
theorem arrVal_trunc (g : ℕ → ℕ) (n : ℕ) : ∀ m, (∀ x, n ≤ x → x < n + m → g x = 0) →
    arrVal g (n + m) = arrVal g n
  | 0, _ => rfl
  | m + 1, h => by
    rw [← Nat.add_assoc, arrVal, h (n + m) (by omega) (by omega), zero_mul, add_zero]
    exact arrVal_trunc g n m (fun x a b => h x a (by omega))

/-- Digits above the length of a value are zero. -/
theorem high_digit_zero (g : ℕ → ℕ) (hg : ∀ x, g x < B) (N L : ℕ) (hL : L ≤ N)
    (small : arrVal g N < B ^ L) : ∀ x, L ≤ x → x < N → g x = 0 := by
  intro x h1 h2
  by_contra hne
  have split : arrVal g N ≥ g x * B ^ x := by
    have key : ∀ m, x < m → arrVal g m ≥ g x * B ^ x := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rw [arrVal]
        by_cases hxm : x = m
        · subst hxm; omega
        · have := ih (by omega); omega
    exact key N h2
  have : B ^ L ≤ g x * B ^ x :=
    calc B ^ L ≤ B ^ x := Nat.pow_le_pow_right B_pos h1
      _ ≤ g x * B ^ x := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
  omega

end HermiteSVP.RiscvCandidate.MulWide
