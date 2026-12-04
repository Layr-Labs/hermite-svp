import RiscvCandidate.MulFastBits

/-!
Fifth `mul64` fast path: the canonical 9..12-limb result of a product in `[2^256, 2^384)`.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

/-- The first `n` base-`2^32` digits of `P`. -/
def digitsOf (P : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => P % 2 ^ 32 :: digitsOf (P / 2 ^ 32) n

theorem digitsOf_value (n : Nat) : ∀ P, limbValue (digitsOf P n) = P % 2 ^ (32 * n) := by
  induction n with
  | zero => intro P; simp [digitsOf, limbValue, Nat.mod_one]
  | succ n ih =>
    intro P
    simp only [digitsOf, limbValue, ih, limbBase]
    rw [show 32 * (n + 1) = 32 + 32 * n by ring, pow_add, Nat.mod_mul]

theorem digitsOf_eq (n : Nat) : ∀ P, digitsOf P n = (List.range n).map (fun i => P / 2 ^ (32 * i) % 2 ^ 32) := by
  induction n with
  | zero => intro P; rfl
  | succ n ih =>
    intro P
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, digitsOf, ih]
    congr 1
    · simp
    · apply List.map_congr_left; intro i _
      simp only [Function.comp, Nat.div_div_eq_div_mul, ← pow_add]
      congr 3; simp only [Nat.succ_eq_add_one]; ring

/-- Canonical limbs of a product in `[2^256, 2^384)`: nine to twelve of them. -/
def dodecDigits (P : Nat) : List Nat :=
  (List.range (fastLength (P / 2 ^ 256) + 8)).map (fun i => P / 2 ^ (32 * i) % 2 ^ 32)

theorem dodecDigits_length (P : Nat) : (dodecDigits P).length = fastLength (P / 2 ^ 256) + 8 := by
  simp [dodecDigits]

theorem dodecDigits_get (P : Nat) (i : Nat) (hi : i < (dodecDigits P).length) :
    (dodecDigits P)[i] = P / 2 ^ (32 * i) % 2 ^ 32 := by
  simp [dodecDigits]

theorem dodecDigits_valid (P : Nat) : ValidLimbs (dodecDigits P) := by
  unfold ValidLimbs
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [dodecDigits_get P i hi]
  unfold limbBase; omega

theorem fastLength_cases (Q : Nat) :
    (fastLength Q = 1 ∧ Q < 2 ^ 32) ∨ (fastLength Q = 2 ∧ 2 ^ 32 ≤ Q ∧ Q < 2 ^ 64) ∨
      (fastLength Q = 3 ∧ 2 ^ 64 ≤ Q ∧ Q < 2 ^ 96) ∨ (fastLength Q = 4 ∧ 2 ^ 96 ≤ Q) := by
  unfold fastLength; split_ifs <;> omega

theorem dodecDigits_value (P : Nat) (hP : P < 2 ^ 384) : limbValue (dodecDigits P) = P := by
  unfold dodecDigits
  rw [← digitsOf_eq, digitsOf_value]
  apply Nat.mod_eq_of_lt
  rcases fastLength_cases (P / 2 ^ 256) with ⟨e, h⟩ | ⟨e, _, h⟩ | ⟨e, _, h⟩ | ⟨e, _⟩ <;> rw [e] <;> norm_num <;> omega

theorem dodecDigits_last (P : Nat) (hP : P < 2 ^ 384) (big : 2 ^ 256 ≤ P) :
    (dodecDigits P).getLast! ≠ 0 := by
  have hne : dodecDigits P ≠ [] := by simp [dodecDigits]
  have hl : (dodecDigits P).length - 1 < (dodecDigits P).length := by
    have := List.length_pos_of_ne_nil hne; omega
  rw [List.getLast!_eq_getElem!, getElem!_pos (dodecDigits P) _ hl, dodecDigits_get, dodecDigits_length]
  rcases fastLength_cases (P / 2 ^ 256) with ⟨e, h⟩ | ⟨e, h1, h⟩ | ⟨e, h1, h⟩ | ⟨e, h1⟩ <;> rw [e] <;>
    norm_num <;> omega

theorem dodecDigits_ne (P : Nat) : dodecDigits P ≠ [] := by
  simp [dodecDigits]

theorem dodec_length_le (A B l r : Nat) (hl : 5 ≤ l) (hl2 : l ≤ 6) (hr : 5 ≤ r) (hr2 : r ≤ 6)
    (hA : A < 2 ^ (32 * l)) (hB : B < 2 ^ (32 * r)) :
    fastLength (A * B / 2 ^ 256) + 8 ≤ l + r := by
  have hP : A * B < 2 ^ (32 * (l + r)) := by
    rw [show 32 * (l + r) = 32 * l + 32 * r by ring, pow_add]; exact Nat.mul_lt_mul'' hA hB
  unfold fastLength
  interval_cases l <;> interval_cases r <;> norm_num at hP ⊢ <;> split_ifs <;> omega

theorem prod384 (A0 A1 A2 B0 B1 B2 : Nat) (h0 : A0 < 2 ^ 64) (h1 : A1 < 2 ^ 64) (h2 : A2 < 2 ^ 64)
    (g0 : B0 < 2 ^ 64) (g1 : B1 < 2 ^ 64) (g2 : B2 < 2 ^ 64) :
    (A0 + 2 ^ 64 * A1 + 2 ^ 128 * A2) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2) < 2 ^ 384 := by
  have : (A0 + 2 ^ 64 * A1 + 2 ^ 128 * A2) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2) < 2 ^ 192 * 2 ^ 192 :=
    Nat.mul_lt_mul'' (by omega) (by omega)
  omega

theorem prod_expand33 (A0 A1 A2 B0 B1 B2 : Nat) :
    (A0 + 2 ^ 64 * A1 + 2 ^ 128 * A2) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2) =
      A0 * B0 + 2 ^ 64 * (A0 * B1 + A1 * B0) + 2 ^ 128 * (A0 * B2 + A1 * B1 + A2 * B0) +
      2 ^ 192 * (A1 * B2 + A2 * B1) + 2 ^ 256 * (A2 * B2) := by
  ring

theorem big256 (A B : Nat) (pa : 2 ^ 128 ≤ A) (pb : 2 ^ 128 ≤ B) : 2 ^ 256 ≤ A * B := by
  have : 2 ^ 128 * 2 ^ 128 ≤ A * B := Nat.mul_le_mul pa pb
  omega

end HermiteSVP.RiscvCandidate.MulWide
