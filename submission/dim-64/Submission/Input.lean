import InputLayout
import RiscvCandidate.Execution

namespace HermiteSVP.Starter

open Riscv RiscvZkvm.Rv64 RiscvCandidate

/-- A block runs for exactly `steps` ordinary instructions and charges `cycles`,
then leaves all remaining fuel to its continuation. -/
def GuardedRuns (regions : MemoryRegions) (image : Image) (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start (some regions) =
    (execute image fuel finish (some regions)).charge cycles

theorem GuardedRuns.zero (regions : MemoryRegions) (image : Image) (state : State) : GuardedRuns regions image state state 0 0 := by
  intro fuel
  simp [charge_zero]

theorem GuardedRuns.thenDo {regions : MemoryRegions} {image : Image} {start middle finish : State}
    {steps₁ cycles₁ steps₂ cycles₂ : Nat}
    (first : GuardedRuns regions image start middle steps₁ cycles₁)
    (second : GuardedRuns regions image middle finish steps₂ cycles₂) :
    GuardedRuns regions image start finish (steps₁ + steps₂) (cycles₁ + cycles₂) := by
  intro fuel
  rw [Nat.add_assoc, first, second, charge_add]

/-- One checked ordinary instruction with its precise modeled price. -/
theorem execute_allowed_step (regions : MemoryRegions) (image : Image) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state (some regions) =
      (execute image fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction =>
      cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem GuardedRuns.ordinary {regions : MemoryRegions} {image : Image} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRuns regions image state next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions image instruction state next fuel fetched allowed stepped

/-- HALT success requires the exact syscall and exit status from the contract. -/
theorem execute_guarded_halt_success (regions : MemoryRegions) (image : Image) (state : State) (fuel : Nat)
    (fetched : fetch image state = some (.base .ECALL))
    (halt : state.getReg .x5 = 1) (status : state.getReg .x10 = 0) :
    execute image (fuel + 1) state (some regions) =
      { exit := .success, state := state, cycles := 1 } := by
  simp [execute, fetched, halt, status]

theorem GuardedRuns.halt_success {regions : MemoryRegions} {image : Image} {start finish : State}
    {steps cycles : Nat} (run : GuardedRuns regions image start finish steps cycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (extra : Nat) :
    execute image (steps + (extra + 1)) start (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run, execute_guarded_halt_success regions image finish extra fetched halt status]
  rfl

/-- Through cutoff sixty-four the input format uses one signed limb per entry. -/
theorem initial_firstColumn {p n : Nat} (image : Image) (basis : Basis n)
    (hn : n ≤ p) (hp : p ≤ 64) (S : Nat) (i : Fin n) :
    (riscvDimensionInitial p image basis S 34359738360 1).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + n * i.val))) =
        BitVec.ofInt 64 (basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) := by
  have width : inputLimbs p = 1 := by interval_cases p <;> decide
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hn image basis S 34359738360 1 i
    ⟨0, Nat.zero_lt_of_lt i.isLt⟩ 0 (by omega)
  simpa only [width, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, signedLimb] using limb

/-- `a4` carries the output limb count at entry. -/
theorem riscvDimensionInitial_limbs {n : Nat} (p : Nat) (image : Image) (basis : Basis n) (S a b : Nat) :
    (riscvDimensionInitial p image basis S a b).getReg Reg.x14 = BitVec.ofNat 64 (outputLimbs p a b) := by
  simp [riscvDimensionInitial, MachineState.getReg, MachineState.setReg]

/-- With no embedded data every byte outside the input buffer starts at zero,
including the untouched high limbs of the two-limb output slots. -/
theorem initial_highZero {p n : Nat} (image : Image) (hdata : image.data = []) (basis : Basis n)
    (hn : n ≤ p) (hp : p ≤ 64) (S : Nat) (i : Fin n) :
    (riscvDimensionInitial p image basis S 34359738360 1).getMem
        (BitVec.ofNat 64 (riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1))) = 0 := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have haddr : riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) < 2 ^ 64 := by
    simp only [riscvDimensionOutputBase, inputBytes, iw]
    have hsize : n * n ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
    unfold DIMENSION_INPUT_BASE
    omega
  have dataBaseTop : Riscv.dataBase image = 2 ^ 64 := by
    simp [Riscv.dataBase, Riscv.MEMORY_BYTES, hdata]
  simp only [riscvDimensionInitial, MachineState.getMem, MachineState.setReg]
  rw [show BitVec.toNat (BitVec.ofNat 64 (riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1)))
      = riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) from
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt haddr)]
  have notInput : ¬ (DIMENSION_INPUT_BASE ≤ riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) ∧
      riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) < riscvDimensionOutputBase p n) := by
    simp only [riscvDimensionOutputBase, inputBytes, iw]; omega
  have notData : ¬ (Riscv.dataBase image ≤ riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1)) := by
    rw [dataBaseTop]; omega
  simp only [notInput, notData, ite_false]

end HermiteSVP.Starter
