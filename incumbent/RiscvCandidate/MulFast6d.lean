import RiscvCandidate.MulFast5d

/-!
Canonical limb lists for the sixth and seventh `mul64` fast paths: the first `n` base-`2^32`
digits of a product `P` with `2^(32(n-1)) ≤ P < 2^(32n)`.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 500

def limbsOf (P n : Nat) : List Nat := (List.range n).map (fun i => P / 2 ^ (32 * i) % 2 ^ 32)

theorem limbsOf_length (P n : Nat) : (limbsOf P n).length = n := by simp [limbsOf]

theorem limbsOf_get (P n i : Nat) (hi : i < (limbsOf P n).length) :
    (limbsOf P n)[i] = P / 2 ^ (32 * i) % 2 ^ 32 := by
  simp [limbsOf]

theorem limbsOf_valid (P n : Nat) : ValidLimbs (limbsOf P n) := by
  unfold ValidLimbs
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [limbsOf_get P n i hi]
  unfold limbBase; omega

theorem limbsOf_value (P n : Nat) (hP : P < 2 ^ (32 * n)) : limbValue (limbsOf P n) = P := by
  unfold limbsOf
  rw [← digitsOf_eq, digitsOf_value]
  exact Nat.mod_eq_of_lt hP

theorem limbsOf_ne (P n : Nat) (hn : 0 < n) : limbsOf P n ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [limbsOf_length] at this
  simp at this; omega

theorem limbsOf_last (P n : Nat) (hn : 0 < n) (lo : 2 ^ (32 * (n - 1)) ≤ P) (hi : P < 2 ^ (32 * n)) :
    (limbsOf P n).getLast! ≠ 0 := by
  have hne := limbsOf_ne P n hn
  have hl : (limbsOf P n).length - 1 < (limbsOf P n).length := by
    have := List.length_pos_of_ne_nil hne; omega
  rw [List.getLast!_eq_getElem!, getElem!_pos (limbsOf P n) _ hl, limbsOf_get, limbsOf_length]
  have e : 32 * n = 32 * (n - 1) + 32 := by omega
  rw [e, pow_add] at hi
  have h1 : 1 ≤ P / 2 ^ (32 * (n - 1)) := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
  have h2 : P / 2 ^ (32 * (n - 1)) < 2 ^ 32 := Nat.div_lt_of_lt_mul hi
  rw [Nat.mod_eq_of_lt h2]; omega

end HermiteSVP.RiscvCandidate.MulWide
