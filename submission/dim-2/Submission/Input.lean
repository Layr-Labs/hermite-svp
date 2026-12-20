import InputLayout
import RiscvCandidate.Execution

namespace HermiteSVP.Enum23

open Riscv RiscvZkvm.Rv64 RiscvCandidate

/-- Bounded-cycle deterministic execution relation: from `start`, reaches `finish`
with at most `maxSteps` fuel consumed and at most `maxCycles` modeled cycles. -/
def GuardedRunsLE (regions : MemoryRegions) (image : Image) (start finish : State)
    (maxSteps maxCycles : Nat) : Prop :=
  ∃ steps cycles, steps ≤ maxSteps ∧ cycles ≤ maxCycles ∧
    ∀ fuel, execute image (steps + fuel) start (some regions) =
      (execute image fuel finish (some regions)).charge cycles

theorem GuardedRunsLE.zero (regions : MemoryRegions) (image : Image) (state : State) :
    GuardedRunsLE regions image state state 0 0 :=
  ⟨0, 0, le_rfl, le_rfl, fun _ => by simp [charge_zero]⟩

theorem GuardedRunsLE.thenDo {regions : MemoryRegions} {image : Image} {start middle finish : State}
    {s₁ c₁ s₂ c₂ : Nat}
    (h₁ : GuardedRunsLE regions image start middle s₁ c₁)
    (h₂ : GuardedRunsLE regions image middle finish s₂ c₂) :
    GuardedRunsLE regions image start finish (s₁ + s₂) (c₁ + c₂) := by
  obtain ⟨st₁, cy₁, hs₁, hc₁, f₁⟩ := h₁
  obtain ⟨st₂, cy₂, hs₂, hc₂, f₂⟩ := h₂
  refine ⟨st₁ + st₂, cy₁ + cy₂, Nat.add_le_add hs₁ hs₂, Nat.add_le_add hc₁ hc₂, fun fuel => ?_⟩
  rw [Nat.add_assoc, f₁, f₂, charge_add]

theorem GuardedRunsLE.weaken {regions : MemoryRegions} {image : Image} {start finish : State}
    {s₁ c₁ s₂ c₂ : Nat}
    (h : GuardedRunsLE regions image start finish s₁ c₁) (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂) :
    GuardedRunsLE regions image start finish s₂ c₂ := by
  obtain ⟨st, cy, hst, hcy, f⟩ := h
  exact ⟨st, cy, hst.trans hs, hcy.trans hc, f⟩

theorem execute_allowed_step (regions : MemoryRegions) (image : Image) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state (some regions) =
      (execute image fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction => cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem GuardedRunsLE.ordinary {regions : MemoryRegions} {image : Image} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRunsLE regions image state next 1 (instructionCycles instruction) :=
  ⟨1, instructionCycles instruction, le_rfl, le_rfl, fun fuel => by
    rw [Nat.add_comm 1 fuel]
    exact execute_allowed_step regions image instruction state next fuel fetched allowed stepped⟩

theorem GuardedRunsLE.halt_success {regions : MemoryRegions} {image : Image} {start finish : State}
    {maxSteps maxCycles fuel : Nat}
    (run : GuardedRunsLE regions image start finish maxSteps maxCycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (hf : maxSteps + 1 ≤ fuel) :
    let result := execute image fuel start (some regions)
    result.exit = .success ∧ result.state = finish ∧ result.cycles ≤ maxCycles + 1 := by
  obtain ⟨st, cy, hst, hcy, f⟩ := run
  have hsplit : fuel = st + (fuel - st - 1 + 1) := by omega
  dsimp only
  rw [hsplit, f]
  have hec : execute image (fuel - st - 1 + 1) finish (some regions) =
      { exit := .success, state := finish, cycles := 1 } := by
    simp [execute, fetched, halt, status]
  rw [hec]
  exact ⟨rfl, rfl, by dsimp [Execution.charge]; omega⟩

/-! ## BitVec 64 arithmetic bridges -/

theorem ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
  rw [BitVec.ofInt_add]

theorem ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]; bv_omega

theorem ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) := by
  rw [BitVec.ofInt_mul]

/-- Exact `SRLIW rd, rs1, 21` value: extracts unsigned bits `[31:21]`, yielding a value in `[0, 2047]`. -/
def unpackC0 (w : BitVec 64) : Int :=
  (((w.toNat % 2^32) / 2^21 : Nat) : Int)

/-- Exact `SRAI rd, rs1, 50` value: extracts signed bits `[63:50]`, yielding a value in `[-8192, 8191]`. -/
def unpackC1 (w : BitVec 64) : Int :=
  w.toInt / (2^50 : Int)

theorem unpackC0_bounds (w : BitVec 64) : 0 ≤ unpackC0 w ∧ unpackC0 w ≤ 2047 := by
  unfold unpackC0
  have h : (w.toNat % 2^32) / 2^21 < 2048 := by omega
  omega

theorem unpackC1_bounds (w : BitVec 64) : -8192 ≤ unpackC1 w ∧ unpackC1 w ≤ 8191 := by
  unfold unpackC1
  have h1 : -(2^63 : Int) ≤ w.toInt := by
    have := BitVec.le_toInt w; simpa using this
  have h2 : w.toInt < (2^63 : Int) := by
    have := w.toInt_lt; simpa using this
  omega

theorem srliw21_eq_ofInt (w : BitVec 64) :
    (((w.truncate 32 : BitVec 32) >>> 21).signExtend 64) = BitVec.ofInt 64 (unpackC0 w) := by
  apply BitVec.eq_of_toNat_eq
  unfold unpackC0
  have hnat : ((w.truncate 32 : BitVec 32) >>> 21).toNat = (w.toNat % 2^32) / 2^21 := by
    simp [BitVec.toNat_ushiftRight, BitVec.truncate, Nat.shiftRight_eq_div_pow]
  have hlt : ((w.truncate 32 : BitVec 32) >>> 21).toNat < 2^31 := by
    rw [hnat]; omega
  have hmsb : ((w.truncate 32 : BitVec 32) >>> 21).msb = false := by
    rw [BitVec.msb_eq_decide]
    simpa using hlt
  rw [BitVec.toNat_signExtend]
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.toNat_setWidth, hnat,
    BitVec.toNat_ofInt]
  have hmod : (((w.toNat % 2^32) / 2^21 : Nat) : Int) % ((2^64 : Nat) : Int) =
      (((w.toNat % 2^32) / 2^21 : Nat) : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  rw [hmod, Int.toNat_natCast]
  omega

theorem srai50_eq_ofInt (w : BitVec 64) :
    w.sshiftRight 50 = BitVec.ofInt 64 (unpackC1 w) := by
  apply BitVec.eq_of_toInt_eq
  unfold unpackC1
  rw [BitVec.toInt_sshiftRight]
  have h1 : -(2^63 : Int) ≤ w.toInt / 2^50 := by
    have := BitVec.le_toInt w; omega
  have h2 : w.toInt / 2^50 < (2^63 : Int) := by
    have := w.toInt_lt; omega
  rw [BitVec.toInt_ofInt_eq_self (by decide) h1 h2]
  simp [Int.shiftRight_eq_div_pow]

/-- Negated squared norm `(-n) mod 2^64` for `0 ≤ n < 2^63`. -/
theorem ofInt_neg_norm_toNat {n : Int} (h0 : 0 ≤ n) (hlt : n < 2^63) :
    (BitVec.ofInt 64 (-n)).toNat = if n = 0 then 0 else (2^64 - n).toNat := by
  by_cases hz : n = 0
  · subst hz; decide
  · rw [if_neg hz, BitVec.toNat_ofInt]
    have hmod : (-n) % ((2^64 : Nat) : Int) = 2^64 - n := by
      have hcast : ((2^64 : Nat) : Int) = (2^64 : Int) := by norm_num
      rw [hcast, show (-n : Int) = (2^64 - n) + (-1) * 2^64 by omega,
        Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]

theorem initial_entry_k2 {p : Nat} (hp : p = 2) (image : Image) (basis : Basis 2)
    (S a b : Nat) (i j : Fin 2) :
    (riscvDimensionInitial p image basis S a b).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 2 * i.val + j.val))) =
        BitVec.ofInt 64 (basis i j) := by
  subst hp
  have limb := dimensionInitial_limb (by omega : 2 ≤ 1024) (le_refl 2) image basis S a b i j 0
    (by decide)
  have iw : inputLimbs 2 = 1 := by decide
  simpa only [iw, Nat.mul_one, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1, signedLimb] using limb

theorem initial_entry_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (image : Image) (basis : Basis 1)
    (S a b : Nat) :
    (riscvDimensionInitial p image basis S a b).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)) =
        BitVec.ofInt 64 (basis 0 0) := by
  have iw : inputLimbs p = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) (by omega : 1 ≤ p) image basis S a b 0 0 0
    (by omega)
  simpa only [iw, Fin.val_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.add_zero, signedLimb] using limb

theorem initial_zero_above_input_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (image : Image) (basis : Basis 1)
    (S a b : Nat) (offset : Nat) (hoff : offset = 16 ∨ offset = 24 ∨ offset = 32)
    (hdata : DIMENSION_INPUT_BASE + 40 ≤ Riscv.dataBase image) :
    (riscvDimensionInitial p image basis S a b).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + offset)) = 0 := by
  have iw : inputLimbs p = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hout : riscvDimensionOutputBase p 1 = DIMENSION_INPUT_BASE + 16 := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have hlt : DIMENSION_INPUT_BASE + offset < 2^64 := by
    unfold DIMENSION_INPUT_BASE; omega
  dsimp only [riscvDimensionInitial, MachineState.getMem, MachineState.setReg]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hout]
  rw [if_neg (by omega), if_neg (by omega)]

end HermiteSVP.Enum23
