import RiscvCandidate.LimbArithmetic
import Mathlib.Tactic

/-!
Arithmetic model of the Hensel (2-adic) exact division routine `exact_div`.

Limb arrays are functions `ℕ → ℕ` with 32-bit digits. The inner loop subtracts
`q · D[0..count)` from the window `R[start..start+count)` with a running carry,
the outer loop chooses each quotient digit `q_i = R[i] · inv mod 2^32`, which
clears `R[i]`, and the final quotient is the unique digit string `qd` with
`D · qd ≡ R₀ (mod 2^(32·Q))`.
-/
namespace HermiteSVP.RiscvCandidate.ExactDivMath

open HermiteSVP.RiscvCandidate

abbrev B : Nat := limbBase

theorem B_pos : 0 < B := by unfold B limbBase; positivity

/-- Value of the first `len` digits of an array. -/
def arrVal (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => arrVal f len + f len * B ^ len

/-- Value of the window `f[start..start+len)`. -/
def winVal (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => winVal f start len + f (start + len) * B ^ len

theorem winVal_zero_start (f : ℕ → ℕ) (len : ℕ) : winVal f 0 len = arrVal f len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [winVal, arrVal, ih]

theorem arrVal_lt (f : ℕ → ℕ) (len : ℕ) (digits : ∀ j < len, f j < B) : arrVal f len < B ^ len := by
  induction len with
  | zero => simp [arrVal]
  | succ len ih =>
    have h := ih (fun j hj => digits j (by omega))
    have d := digits len (by omega)
    simp only [arrVal, pow_succ]
    have : f len * B ^ len ≤ (B - 1) * B ^ len := Nat.mul_le_mul_right _ (by omega)
    have : (B - 1) * B ^ len + B ^ len = B ^ len * B := by
      have hB := B_pos
      rw [Nat.sub_mul, one_mul, mul_comm]
      have : B ^ len ≤ B ^ len * B := Nat.le_mul_of_pos_right _ hB
      omega
    omega

theorem winVal_congr (f g : ℕ → ℕ) (start len : ℕ) (same : ∀ j < len, f (start + j) = g (start + j)) :
    winVal f start len = winVal g start len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [winVal, ih (fun j hj => same j (by omega)), same len (by omega)]

theorem arrVal_congr (f g : ℕ → ℕ) (len : ℕ) (same : ∀ j < len, f j = g j) :
    arrVal f len = arrVal g len := by
  rw [← winVal_zero_start, ← winVal_zero_start]
  exact winVal_congr f g 0 len (by simpa using same)

/-- Splitting an array value at `start`. -/
theorem arrVal_split (f : ℕ → ℕ) (start len : ℕ) :
    arrVal f (start + len) = arrVal f start + winVal f start len * B ^ start := by
  induction len with
  | zero => simp [winVal]
  | succ len ih =>
    rw [← Nat.add_assoc, arrVal, ih, winVal, pow_add]
    ring

/-! ### One multiply-subtract step and the inner loop -/

/-- Digit written by one inner step: `(r - lo) mod 2^32`. -/
def stepDigit (r lo : ℕ) : ℕ := (r + B - lo) % B
/-- Carry produced by one inner step. -/
def stepCarry (r p : ℕ) : ℕ := p / B + (if r < p % B then 1 else 0)

theorem B_eq : B = 4294967296 := rfl

theorem step_identity (r p : ℕ) (hr : r < B) :
    stepDigit r (p % B) + p = r + stepCarry r p * B := by
  unfold stepDigit stepCarry
  rw [B_eq] at *
  split <;> omega

theorem stepDigit_lt (r lo : ℕ) : stepDigit r lo < B := Nat.mod_lt _ B_pos

/-- The inner loop: positions `start + j₀ + j` for `j < count`, using `D (j₀ + j)`. -/
def inner (D : ℕ → ℕ) (q start : ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ → (ℕ → ℕ) × ℕ
  | _, 0, R, c => (R, c)
  | j, count + 1, R, c =>
    let p := q * D j + c
    let r := R (start + j)
    inner D q start (j + 1) count (Function.update R (start + j) (stepDigit r (p % B))) (stepCarry r p)

theorem carry_bound (q d c r : ℕ) (hq : q < B) (hd : d < B) (hc : c < B) (hr : r < B) :
    stepCarry r (q * d + c) < B := by
  have hqd : q * d ≤ (B - 1) * (B - 1) := Nat.mul_le_mul (by omega) (by omega)
  unfold stepCarry
  rw [B_eq] at *
  generalize q * d = x at *
  split <;> omega

theorem winVal_succ_shift (f : ℕ → ℕ) (i count : ℕ) :
    winVal f i (count + 1) = f i + winVal f (i + 1) count * B := by
  induction count with
  | zero => simp [winVal]
  | succ m ihm =>
    rw [winVal, ihm, winVal, pow_succ]
    simp only [Nat.add_assoc, Nat.add_comm 1 m]
    ring

/-- Frame, digit and carry facts for the inner loop. -/
theorem inner_spec (D : ℕ → ℕ) (q start : ℕ) (hq : q < B) (hD : ∀ j, D j < B) :
    ∀ (count j : ℕ) (R : ℕ → ℕ) (c : ℕ), (∀ x, R x < B) → c < B →
      let out := inner D q start j count R c
      (∀ x, out.1 x < B) ∧ out.2 < B ∧
      (∀ x, (x < start + j ∨ start + j + count ≤ x) → out.1 x = R x) ∧
      winVal out.1 (start + j) count + q * winVal D j count + c =
        winVal R (start + j) count + out.2 * B ^ count := by
  intro count
  induction count with
  | zero =>
    intro j R c hR hc
    simp [inner, winVal, hR, hc]
  | succ count ih =>
    intro j R c hR hc
    simp only [inner]
    set p := q * D j + c
    set r := R (start + j)
    set R' := Function.update R (start + j) (stepDigit r (p % B))
    have hR' : ∀ x, R' x < B := by
      intro x
      by_cases hx : x = start + j
      · subst hx; simp [R', stepDigit_lt]
      · simp [R', hx, hR]
    have hc' : stepCarry r p < B := carry_bound q (D j) c r hq (hD j) hc (hR _)
    obtain ⟨d1, d2, d3, d4⟩ := ih (j + 1) R' (stepCarry r p) hR' hc'
    refine ⟨d1, d2, ?_, ?_⟩
    · intro x hx
      rw [d3 x (by omega)]
      have : x ≠ start + j := by omega
      simp [R', this]
    · -- shift the window by one
      set out := inner D q start (j + 1) count R' (stepCarry r p)
      have first : out.1 (start + j) = R' (start + j) := d3 _ (by omega)
      have firstVal : R' (start + j) = stepDigit r (p % B) := by simp [R']
      have restR : winVal R' (start + j + 1) count = winVal R (start + j + 1) count := by
        apply winVal_congr
        intro m hm
        have : start + j + 1 + m ≠ start + j := by omega
        simp [R', this]
      rw [winVal_succ_shift out.1 (start + j), winVal_succ_shift D j, winVal_succ_shift R (start + j), first, firstVal]
      have key := step_identity r p (hR _)
      have d4' : winVal out.1 (start + j + 1) count + q * winVal D (j + 1) count + stepCarry r p =
          winVal R (start + j + 1) count + out.2 * B ^ count := by
        rw [← restR]; simpa [Nat.add_assoc] using d4
      have hp : p = q * D j + c := rfl
      rw [pow_succ]
      nlinarith [d4', key]

theorem inner_first (D : ℕ → ℕ) (q start m : ℕ) (R : ℕ → ℕ) (c : ℕ) (hq : q < B) (hD : ∀ j, D j < B)
    (hR : ∀ x, R x < B) (hc : c < B) :
    (inner D q start 0 (m + 1) R c).1 start = stepDigit (R start) ((q * D 0 + c) % B) := by
  simp only [inner]
  have hR' : ∀ x, (Function.update R (start + 0) (stepDigit (R (start + 0)) ((q * D 0 + c) % B))) x < B := by
    intro x; by_cases hx : x = start + 0
    · subst hx; simp [stepDigit_lt]
    · rw [Function.update_of_ne hx]; exact hR x
  have frame := (inner_spec D q start hq hD m (0 + 1) _ _ hR'
    (carry_bound q (D 0) c (R (start + 0)) hq (hD 0) hc (hR _))).2.2.1 start (by omega)
  rw [frame]
  simp

/-! ### The outer loop -/

/-- One outer step at position `i`: choose `qᵢ`, run the inner loop on `[i, Q)`. -/
def outerStep (D : ℕ → ℕ) (inv Q i : ℕ) (R qd : ℕ → ℕ) : (ℕ → ℕ) × (ℕ → ℕ) :=
  let qi := R i * inv % B
  ((inner D qi i 0 (Q - i) R 0).1, Function.update qd i qi)

/-- Outer steps for `i = i₀, …, i₀+count-1`. -/
def outer (D : ℕ → ℕ) (inv Q : ℕ) : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) × (ℕ → ℕ)
  | _, 0, R, qd => (R, qd)
  | i, count + 1, R, qd =>
    let s := outerStep D inv Q i R qd
    outer D inv Q (i + 1) count s.1 s.2

theorem winVal_mod_split (f : ℕ → ℕ) (i Q : ℕ) (hi : i ≤ Q) :
    arrVal f Q = arrVal f i + winVal f i (Q - i) * B ^ i := by
  have := arrVal_split f i (Q - i)
  rwa [Nat.add_sub_cancel' hi] at this

/-- The invariant of one outer step, modulo `B^Q`. -/
theorem outerStep_spec (D : ℕ → ℕ) (inv Q i : ℕ) (R qd : ℕ → ℕ)
    (hD : ∀ j, D j < B) (hR : ∀ x, R x < B) (hi : i < Q)
    (hinv : D 0 * inv % B = 1) :
    let s := outerStep D inv Q i R qd
    (∀ x, s.1 x < B) ∧ (∀ x, x < i → s.1 x = R x) ∧ s.1 i = 0 ∧
    (∀ x, x ≠ i → s.2 x = qd x) ∧ s.2 i < B ∧
    (arrVal s.1 Q + arrVal D Q * (s.2 i * B ^ i)) % B ^ Q = arrVal R Q % B ^ Q := by
  intro s
  set qi := R i * inv % B with hqi
  have hq : qi < B := Nat.mod_lt _ B_pos
  obtain ⟨d1, _, d3, d4⟩ := inner_spec D qi i hq hD (Q - i) 0 R 0 hR B_pos
  simp only [Nat.add_zero] at d3 d4
  have s1 : s.1 = (inner D qi i 0 (Q - i) R 0).1 := rfl
  have s2 : s.2 = Function.update qd i qi := rfl
  refine ⟨by rw [s1]; exact d1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [s1]; exact d3 x (Or.inl hx)
  · -- the first digit becomes zero
    rw [s1]
    obtain ⟨m, hm⟩ : ∃ m, Q - i = m + 1 := ⟨Q - i - 1, by omega⟩
    rw [hm, inner_first D qi i m R 0 hq hD hR B_pos, Nat.add_zero]
    unfold stepDigit
    have : qi * D 0 % B = R i % B := by
      rw [hqi, Nat.mod_mul_mod, mul_assoc, mul_comm inv, Nat.mul_mod, hinv, mul_one, Nat.mod_mod]
    rw [this, Nat.mod_eq_of_lt (hR i)]
    simp
  · intro x hx; rw [s2]; simp [hx]
  · rw [s2]; simpa using hq
  · rw [s2, Function.update_self]
    set out := inner D qi i 0 (Q - i) R 0 with hout
    have e1 := winVal_mod_split s.1 i Q hi.le
    have e2 := winVal_mod_split R i Q hi.le
    have e3 := winVal_mod_split D (Q - i) Q (by omega)
    rw [show Q - (Q - i) = i by omega] at e3
    have low : arrVal s.1 i = arrVal R i := by
      apply arrVal_congr; intro j hj; rw [s1]; exact d3 j (Or.inl hj)
    have hs1 : winVal s.1 i (Q - i) = winVal out.1 i (Q - i) := by rw [s1]
    rw [winVal_zero_start] at d4
    have hQ : B ^ Q = B ^ (Q - i) * B ^ i := by rw [← pow_add, Nat.sub_add_cancel hi.le]
    have key : arrVal s.1 Q + arrVal D Q * (qi * B ^ i) =
        arrVal R Q + (out.2 + winVal D (Q - i) i * qi) * B ^ Q := by
      rw [e1, e2, e3, low, hs1, hQ]
      have h4 : (winVal out.1 i (Q - i) + qi * arrVal D (Q - i)) * B ^ i =
          (winVal R i (Q - i) + out.2 * B ^ (Q - i)) * B ^ i := by rw [d4]
      nlinarith [h4]
    rw [key, Nat.add_mul_mod_self_right]

theorem arrVal_zero_fun (Q : ℕ) : arrVal (fun _ => 0) Q = 0 := by
  induction Q with
  | zero => rfl
  | succ m ihm => simp [arrVal, ihm]

/-- After the outer steps from position `i` to `Q`, the quotient digits solve the congruence. -/
theorem outer_spec (D : ℕ → ℕ) (inv Q : ℕ) (hD : ∀ j, D j < B) (hinv : D 0 * inv % B = 1) :
    ∀ (count i : ℕ) (R qd : ℕ → ℕ), (∀ x, R x < B) → (∀ x, qd x < B) → i + count = Q →
      (∀ x, x < i → R x = 0) →
      let out := outer D inv Q i count R qd
      (∀ x, out.2 x < B) ∧ (∀ x, x < i → out.2 x = qd x) ∧
      arrVal D Q * (winVal out.2 i count * B ^ i) ≡ arrVal R Q [MOD B ^ Q] := by
  intro count
  induction count with
  | zero =>
    intro i R qd hR hqd hiQ hzero
    simp only [outer, winVal, zero_mul, mul_zero]
    refine ⟨hqd, fun _ _ => by trivial, ?_⟩
    have : arrVal R Q = 0 := by
      rw [arrVal_congr R (fun _ => 0) Q (fun j hj => hzero j (by omega)), arrVal_zero_fun]
    rw [this]
  | succ count ih =>
    intro i R qd hR hqd hiQ hzero
    simp only [outer]
    have hi : i < Q := by omega
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := outerStep_spec D inv Q i R qd hD hR hi hinv
    set s := outerStep D inv Q i R qd
    have hqd' : ∀ x, s.2 x < B := by
      intro x; by_cases hx : x = i
      · subst hx; exact s5
      · rw [s4 x hx]; exact hqd x
    have hzero' : ∀ x, x < i + 1 → s.1 x = 0 := by
      intro x hx
      by_cases hxi : x = i
      · subst hxi; exact s3
      · rw [s2 x (by omega)]; exact hzero x (by omega)
    obtain ⟨o2, o3, o6⟩ := ih (i + 1) s.1 s.2 s1 hqd' (by omega) hzero'
    set out := outer D inv Q (i + 1) count s.1 s.2
    refine ⟨o2, ?_, ?_⟩
    · intro x hx
      rw [o3 x (by omega), s4 x (by omega)]
    · have outi : out.2 i = s.2 i := o3 i (by omega)
      rw [winVal_succ_shift, outi]
      have expand : arrVal D Q * ((s.2 i + winVal out.2 (i + 1) count * B) * B ^ i) =
          arrVal D Q * (s.2 i * B ^ i) + arrVal D Q * (winVal out.2 (i + 1) count * B ^ (i + 1)) := by
        rw [pow_succ]; ring
      rw [expand]
      have step : arrVal s.1 Q + arrVal D Q * (s.2 i * B ^ i) ≡ arrVal R Q [MOD B ^ Q] := s6
      calc arrVal D Q * (s.2 i * B ^ i) + arrVal D Q * (winVal out.2 (i + 1) count * B ^ (i + 1))
          ≡ arrVal D Q * (s.2 i * B ^ i) + arrVal s.1 Q [MOD B ^ Q] := Nat.ModEq.add_left _ o6
        _ = arrVal s.1 Q + arrVal D Q * (s.2 i * B ^ i) := by ring
        _ ≡ arrVal R Q [MOD B ^ Q] := step

/-- Final quotient recovery: an odd divisor and a quotient below `B^Q`. -/
theorem quotient_recovery (d q qp Q : ℕ) (odd : d % 2 = 1) (hq : q < B ^ Q) (hqp : qp < B ^ Q)
    (cong : d * qp ≡ d * q [MOD B ^ Q]) : qp = q := by
  have coprime : Nat.Coprime d (B ^ Q) := by
    apply Nat.Coprime.pow_right
    show Nat.Coprime d (2 ^ 32)
    apply Nat.Coprime.pow_right
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  have := Nat.ModEq.cancel_left_of_coprime (by
    rw [Nat.gcd_comm]; exact coprime) cong
  exact Nat.ModEq.eq_of_lt_of_lt this hqp hq

end HermiteSVP.RiscvCandidate.ExactDivMath
