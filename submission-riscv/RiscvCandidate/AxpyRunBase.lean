import RiscvCandidate.AxpyCode2
import RiscvCandidate.ExactDivWork

/-! Limb-array helpers shared by the fused update and the Lovász test. -/
namespace HermiteSVP.RiscvCandidate.Axpy

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv
  ExactDivMath AxpyMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem getD_lt (d : List Nat) (valid : ValidLimbs d) (k : Nat) : d.getD k 0 < B := by
  rw [← limbValue_digit d valid k]; exact Nat.mod_lt _ B_pos

theorem fz_lt (f : ℕ → ℕ) (L : ℕ) (hf : ∀ x, f x < B) : ∀ x, fz f L x < B := by
  intro x; unfold fz; split
  · exact hf x
  · exact B_pos

theorem arrVal_stored (d : List Nat) (valid : ValidLimbs d) (n : Nat) (hn : d.length ≤ n) :
    arrVal (fz (fun k => d.getD k 0) d.length) n = limbValue d := by
  have fzEq : ∀ k, fz (fun k => d.getD k 0) d.length k = limbValue d / B ^ k % B := by
    intro k; unfold fz; rw [limbValue_digit d valid k]; split
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]
  rw [arrVal_congr _ _ n (fun j _ => fzEq j), arrVal_digits]
  apply Nat.mod_eq_of_lt
  have h := limbValue_lt_pow d valid
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hn)

end HermiteSVP.RiscvCandidate.Axpy
