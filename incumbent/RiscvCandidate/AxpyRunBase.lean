import RiscvCandidate.AxpyCode2
import RiscvCandidate.ProgramFast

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

theorem run_jalZ (state : State) (index : Nat) (offset : BitVec 21)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (fastCode (index)).bind decodeInstruction = some (.base (.JAL .x0 offset))) :
    Runs Program.image state (execInstrBr state (.JAL .x0 offset)) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state index _ bounded pc decoded) (by rfl)

theorem jalZ_regs (state : State) (offset : BitVec 21) (reg : Reg) :
    (execInstrBr state (.JAL .x0 offset)).getReg reg = state.getReg reg := by
  cases reg <;> simp [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]

theorem jalZ_mem (state : State) (offset : BitVec 21) (a : BitVec 64) :
    (execInstrBr state (.JAL .x0 offset)).getMem a = state.getMem a := rfl

theorem storesZ_digits {state : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores state address negative digits) :
    ∀ k < digits.length, state.getMem (wordAddress address (16 + 8 * k)) = BitVec.ofNat 64 (digits.getD k 0) := by
  intro k hk
  rw [List.getD_eq_getElem _ _ hk]
  exact stored.2.2.2.2.2.2 ⟨k, hk⟩

end HermiteSVP.RiscvCandidate.Axpy
