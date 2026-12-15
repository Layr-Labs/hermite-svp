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

/-- All precisions through cutoff 36 fit one signed input limb. -/
theorem entryBits_le {p : Nat} (hp : p ≤ 36) :
    riscvDimensionEntryBits p ≤ 25 := by
  change (p ⌈/⌉ 4) + 16 ≤ 25
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inputWidth {p : Nat} (hp : p ≤ 36) : inputLimbs p = 1 := by
  have upper := entryBits_le hp
  have lower : 16 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS
    omega
  change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = 1
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outputWidth {p : Nat} (hp : p ≤ 36) : outputLimbs p 201326586 1 = 1 := by
  have upper := entryBits_le hp
  have lower : 16 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS
    omega
  change (riscvDimensionEntryBits p + 10 + 28 + 1) ⌈/⌉ 64 = 1
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

/-- Through cutoff 36 the input format uses one signed limb per entry. -/
theorem initial_firstColumn {p n : Nat} (image : Image) (basis : Basis n)
    (hn : n ≤ p) (hp : p ≤ 36) (S : Nat) (i : Fin n) :
    (riscvDimensionInitial p image basis S 201326586 1).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + n * i.val))) =
        BitVec.ofInt 64 (basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) := by
  have width : inputLimbs p = 1 := inputWidth hp
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hn image basis S 201326586 1 i
    ⟨0, Nat.zero_lt_of_lt i.isLt⟩ 0 (by omega)
  simpa only [width, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, signedLimb] using limb

end HermiteSVP.Starter
