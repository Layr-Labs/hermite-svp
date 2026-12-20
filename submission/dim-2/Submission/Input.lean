import InputLayout
import RiscvCandidate.Execution

namespace HermiteSVP.Starter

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

theorem entryBits_le_twentyFive {p : Nat} (hp : p ≤ 36) :
    riscvDimensionEntryBits p ≤ 25 := by
  unfold riscvDimensionEntryBits
  have hq : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ 9 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).2
      (by unfold BASIS_DIMENSION_DIVISOR; omega)
  unfold BASIS_ROUNDING_BITS
  omega

theorem inputLimbs_eq_one {p : Nat} (hp : p ≤ 36) : inputLimbs p = 1 := by
  have hbits := entryBits_le_twentyFive hp
  unfold inputLimbs
  have hle : (riscvDimensionEntryBits p + SIGN_BIT_COUNT) ⌈/⌉ WORD_BITS ≤ 1 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).2
      (by unfold SIGN_BIT_COUNT WORD_BITS; omega)
  have hge_mul : riscvDimensionEntryBits p + SIGN_BIT_COUNT ≤
      WORD_BITS * ((riscvDimensionEntryBits p + SIGN_BIT_COUNT) ⌈/⌉ WORD_BITS) :=
    (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _
  unfold SIGN_BIT_COUNT WORD_BITS at hle hge_mul ⊢
  omega

theorem outputLimbs_eq_one {p a b : Nat} (hp : p ≤ 36) (ha : 0 < a) (hb : 0 < b)
    (hceil : a ≤ b * (2 ^ 28 - 1)) : outputLimbs p a b = 1 := by
  have hbits := entryBits_le_twentyFive hp
  have hc_le : a ⌈/⌉ b ≤ 2 ^ 28 - 1 := (ceilDiv_le_iff_le_mul hb).2 hceil
  have hc_pos_mul : a ≤ b * (a ⌈/⌉ b) := (gc_mul_ceilDiv hb).le_u_l a
  have hc_ne : a ⌈/⌉ b ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hc_pos_mul
    omega
  have hlog : (a ⌈/⌉ b).log2 < 28 :=
    (Nat.log2_lt hc_ne).2 (show a ⌈/⌉ b < 2 ^ 28 by omega)
  unfold outputLimbs
  dsimp only
  have hle : (riscvDimensionEntryBits p + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT) ⌈/⌉ WORD_BITS ≤ 1 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).2
      (by unfold OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS; omega)
  have hge_mul : riscvDimensionEntryBits p + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT ≤
      WORD_BITS * ((riscvDimensionEntryBits p + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT) ⌈/⌉ WORD_BITS) :=
    (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _
  unfold OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS at hle hge_mul ⊢
  omega

theorem toInt_ofInt_entry {p k : Nat} (hp : p ≤ 36) {basis : Basis k}
    (input : RiscvDimensionInput p basis) (i j : Fin k) :
    (BitVec.ofInt 64 (basis i j)).toInt = basis i j := by
  have hbits := entryBits_le_twentyFive hp
  have hentry := (input.2 i j).trans_le
    (Nat.pow_le_pow_right (by decide) (show riscvDimensionEntryBits p ≤ 63 by omega))
  have habs : |basis i j| < (2 : Int) ^ 63 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hentry
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  exact BitVec.toInt_ofInt_eq_self (by decide) hlo.le hhi

/-- Through cutoff 36 the input format uses one signed limb per entry. -/
theorem initial_firstColumn {p k : Nat} (image : Image) (basis : Basis k)
    (hk : k ≤ p) (hp : p ≤ 36) (S a b : Nat) (i : Fin k) :
    (riscvDimensionInitial p image basis S a b).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * i.val))) =
        BitVec.ofInt 64 (basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) := by
  have width : inputLimbs p = 1 := inputLimbs_eq_one hp
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hk image basis S a b i
    ⟨0, Nat.zero_lt_of_lt i.isLt⟩ 0 (by omega)
  simpa only [width, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, signedLimb] using limb

theorem dimensionLayoutValid_oneLimb {N p k S a b : Nat} (image : Image)
    (hN : N ≤ 36) (hk : k ≤ p) (hp : p ≤ N)
    (ha : 0 < a) (hb : 0 < b) (hceil : a ≤ b * (2 ^ 28 - 1))
    (hdata : image.data = []) (hcode : image.byteSize ≤ 64)
    (hS_lo : 33 * WORD_BITS + 8 * (image.byteSize + 8 * (1 + N * N) + 8 * N) ≤ S)
    (hS_hi : S ≤ 1000000) :
    DimensionLayoutValid p k image S a b := by
  have iw : inputLimbs p = 1 := inputLimbs_eq_one (hp.trans hN)
  have ow : outputLimbs p a b = 1 := outputLimbs_eq_one (hp.trans hN) ha hb hceil
  have hkn : k ≤ N := hk.trans hp
  have hkk : k * k ≤ N * N := Nat.mul_le_mul hkn hkn
  have hbase : Riscv.dataBase image = 2 ^ 64 := by
    simp [Riscv.dataBase, Riscv.MEMORY_BYTES, hdata]
  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
    inputBytes outputBytes DIMENSION_INPUT_BASE Riscv.MAX_PROGRAM_BYTES WORD_BITS at *
  dsimp only
  rw [iw, ow, hbase]
  refine ⟨by omega, by omega, by omega⟩

end HermiteSVP.Starter
