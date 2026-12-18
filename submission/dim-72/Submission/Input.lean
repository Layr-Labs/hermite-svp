import InputLayout
import RiscvCandidate.Execution

namespace HermiteSVP.MidDim

open Riscv RiscvZkvm.Rv64 RiscvCandidate

/-- A block runs for exactly `steps` ordinary instructions and charges `cycles`,
then leaves all remaining fuel to its continuation. -/
def GuardedRuns (regions : MemoryRegions) (image : Image) (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start (some regions) =
    (execute image fuel finish (some regions)).charge cycles

theorem GuardedRuns.zero (regions : MemoryRegions) (image : Image) (state : State) :
    GuardedRuns regions image state state 0 0 := by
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

/-- Entry bit width is between 17 and 56 for all `1 <= p <= 160`. -/
theorem entryBits_bounds {p : Nat} (hp0 : 0 < p) (hp : p ≤ 160) :
    17 ≤ riscvDimensionEntryBits p ∧ riscvDimensionEntryBits p ≤ 56 := by
  have hhi : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ 40 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).2
      (by unfold BASIS_DIMENSION_DIVISOR; omega)
  have hlo : 1 ≤ p ⌈/⌉ BASIS_DIMENSION_DIVISOR := by
    by_contra! h
    have h0 : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).1 h0
    omega
  unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS
  omega

/-- Through cutoff 160 every input entry fits in a single signed 64-bit limb. -/
theorem inputLimbs_eq_one {p : Nat} (hp0 : 0 < p) (hp : p ≤ 160) :
    inputLimbs p = 1 := by
  obtain ⟨blo, bhi⟩ := entryBits_bounds hp0 hp
  have hhi : inputLimbs p ≤ 1 := by
    unfold inputLimbs
    apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).2
    unfold SIGN_BIT_COUNT WORD_BITS; omega
  have hlo : 1 ≤ inputLimbs p := by
    by_contra! h
    have h0 : inputLimbs p ≤ 0 := by omega
    unfold inputLimbs at h0
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 h0
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  omega

/-- When `2^36 <= ceil(a/b) < 2^60` and `1 <= p <= 160`, every output slot uses two limbs. -/
theorem outputLimbs_eq_two {p a b : Nat} (hp0 : 0 < p) (hp : p ≤ 160)
    (hb : 0 < b) (hlo : b * (2 ^ 36 - 1) < a) (hhi : a ≤ b * (2 ^ 60 - 1)) :
    outputLimbs p a b = 2 := by
  obtain ⟨blo, bhi⟩ := entryBits_bounds hp0 hp
  have hp36 : 0 < 2 ^ 36 := by decide
  have c_lo : 2 ^ 36 ≤ a ⌈/⌉ b := by
    by_contra! h
    have hle : a ⌈/⌉ b ≤ 2 ^ 36 - 1 := by omega
    have := (ceilDiv_le_iff_le_mul hb).1 hle
    omega
  have c_hi : a ⌈/⌉ b < 2 ^ 60 := by
    have hle : a ⌈/⌉ b ≤ 2 ^ 60 - 1 := (ceilDiv_le_iff_le_mul hb).2 hhi
    have hp60 : 0 < 2 ^ 60 := by decide
    omega
  have c_ne : a ⌈/⌉ b ≠ 0 := by omega
  have log_lo : 36 ≤ (a ⌈/⌉ b).log2 := (Nat.le_log2 c_ne).2 c_lo
  have log_hi : (a ⌈/⌉ b).log2 < 60 := (Nat.log2_lt c_ne).2 c_hi
  have ohi : outputLimbs p a b ≤ 2 := by
    unfold outputLimbs
    dsimp only
    apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).2
    unfold OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS; omega
  have olo : 2 ≤ outputLimbs p a b := by
    by_contra! h
    have h1 : outputLimbs p a b ≤ 1 := by omega
    unfold outputLimbs at h1
    dsimp only at h1
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 h1
    unfold OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS at this; omega
  omega

/-- Initial memory holds limb 0 of the first column at row stride `8 * k`. -/
theorem initial_firstColumn {p k a b : Nat} (image : Image) (basis : Basis k)
    (hk : k ≤ p) (hp : p ≤ 160) (S : Nat) (i : Fin k) :
    (riscvDimensionInitial p image basis S a b).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * i.val))) =
        BitVec.ofInt 64 (basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt i.isLt) hk
  have width : inputLimbs p = 1 := inputLimbs_eq_one hp0 hp
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hk image basis S a b i
    ⟨0, Nat.zero_lt_of_lt i.isLt⟩ 0 (by omega)
  simpa only [width, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, signedLimb] using limb

/-- Arithmetic right shift by 63 produces the high sign limb of any signed 64-bit value. -/
theorem sshiftRight63_ofInt {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < (2 ^ 63 : Int)) :
    (BitVec.ofInt 64 x).sshiftRight 63 = signedLimb x 1 := by
  rw [BitVec.sshiftRight_eq, BitVec.toInt_ofInt_eq_self (by decide) hlo hhi, Int.shiftRight_eq_div_pow]
  change BitVec.ofInt 64 (x / 9223372036854775808) = BitVec.ofInt 64 (x / 18446744073709551616)
  have hlo' : -9223372036854775808 ≤ x := by simpa using hlo
  have hhi' : x < 9223372036854775808 := by simpa using hhi
  congr 1
  omega

/-- Decoding the low limb and `srai 63` high limb recovers `x`. -/
theorem decodeSigned_two_srai {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < (2 ^ 63 : Int))
    (w : Nat → BitVec 64)
    (hw0 : w 0 = BitVec.ofInt 64 x)
    (hw1 : w 1 = (BitVec.ofInt 64 x).sshiftRight 63) :
    decodeSigned 2 w = x := by
  have h1 : w 1 = signedLimb x 1 := hw1.trans (sshiftRight63_ofInt hlo hhi)
  have h0 : w 0 = signedLimb x 0 := hw0
  have heq : decodeSigned 2 w = decodeSigned 2 (signedLimb x) := by
    simp [decodeSigned, h0, h1]
  rw [heq]
  have hbound : (2 : Int) ^ 63 ≤ (2 : Int) ^ (64 * 2 - 1) := by decide
  exact decodeSigned_signedLimb (by decide : 0 < 2) x (by linarith) (by linarith)

end HermiteSVP.MidDim
