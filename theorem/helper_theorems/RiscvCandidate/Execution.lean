import RiscvMachine

/-! Instruction fetch and cycle accounting lemmas used by the dimension-indexed starter.
Adapted from Layr-Labs/commit.golf at `181f74f6b24a913bdca4ea4488709f4b1e8eade7`
(Apache-2.0). -/

namespace HermiteSVP.RiscvCandidate

open Riscv RiscvZkvm.Rv64

theorem charge_zero (result : Riscv.Execution) : result.charge 0 = result := by
  cases result
  simp [Riscv.Execution.charge]

theorem charge_add (result : Riscv.Execution) (first second : Nat) :
    (result.charge second).charge first = result.charge (first + second) := by
  cases result
  simp [Riscv.Execution.charge, Nat.add_assoc]

/-- Decode an actual word at a bounded instruction position. -/
theorem fetch_of_code (image : Image) (state : State)
    (index : Nat) (instruction : Instruction) (bounded : index < 2 ^ 40)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index))
    (decoded : (image.code[index]?).bind decodeInstruction = some instruction) :
    fetch image state = some instruction := by
  have numeric : state.pc.toNat = 4096 + 4 * index := by
    rw [pc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    omega
  rw [fetch, numeric, if_pos (by omega)]
  rw [show (4096 + 4 * index - 4096) / 4 = index by omega]
  cases entry : image.code[index]? with
  | none => simp [entry] at decoded
  | some word => simpa only [entry, Option.bind_some] using decoded

end HermiteSVP.RiscvCandidate
