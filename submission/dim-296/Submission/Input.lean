import InputLayout
import RiscvCandidate.Execution

/-! Shared scaffolding for the multi-limb first-column copy images:
block composition for the guarded executor, the exact initial-buffer limb read,
and the arithmetic of signed limbs above the input width. -/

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

/-- The limb `l` of the first-column entry `basis i 0`, read from the initial
input buffer at its exact aligned byte address. -/
theorem initial_firstColumn {p k : Nat} (hp : p ≤ 1024) (hn : k ≤ p) (image : Image)
    (basis : Basis k) (S a b : Nat) (i : Fin k) (l : Nat) (hl : l < inputLimbs p) :
    (riscvDimensionInitial p image basis S a b).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val * inputLimbs p + l + 1))) =
        signedLimb (basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) l := by
  have limb := dimensionInitial_limb hp hn image basis S a b i
    ⟨0, Nat.zero_lt_of_lt i.isLt⟩ l hl
  simpa only [Nat.add_zero] using limb

/-- Every limb is the corresponding truncated quotient, including limb zero. -/
theorem signedLimb_eq_ediv (x : Int) (m : Nat) :
    signedLimb x m = BitVec.ofInt 64 (x / 2 ^ (64 * m)) := by
  cases m with
  | zero => simp [signedLimb]
  | succ j => rfl

/-- A value that fits in `s` signed bits divides down to its sign. -/
theorem sign_ediv {x : Int} {s : Nat} (lo : -(2:Int) ^ s ≤ x) (hi : x < 2 ^ s) :
    x / 2 ^ s = if x < 0 then -1 else 0 := by
  by_cases hneg : x < 0
  · rw [if_pos hneg]
    have hc : (2:Int) ^ s ≠ 0 := by positivity
    have h1 : (x + 1 * 2 ^ s) / 2 ^ s = x / 2 ^ s + 1 := Int.add_mul_ediv_right x 1 hc
    rw [show x + 1 * (2:Int) ^ s = x + 2 ^ s by ring] at h1
    have h3 : (x + 2 ^ s) / (2:Int) ^ s = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    omega
  · rw [if_neg hneg]
    exact Int.ediv_eq_zero_of_lt (by omega) hi

/-- Above the input width every limb of a signed value is the arithmetic shift
of its top input limb: exactly the word an `srai _, _, 63` materialises. -/
theorem signedLimb_high {x : Int} {w j : Nat} (hw : 0 < w)
    (lo : -(2:Int) ^ (64 * w - 1) ≤ x) (hi : x < (2:Int) ^ (64 * w - 1)) (hj : w ≤ j) :
    signedLimb x j = BitVec.sshiftRight (signedLimb x (w - 1)) 63 := by
  have hsplit : 64 * w - 1 = 64 * (w - 1) + 63 := by omega
  have hdpos : (0:Int) < 2 ^ (64 * (w - 1)) := by positivity
  -- the top input limb, as an integer
  have hylo : -(2:Int) ^ 63 ≤ x / 2 ^ (64 * (w - 1)) := by
    refine (Int.le_ediv_iff_mul_le hdpos).mpr ?_
    calc -(2:Int) ^ 63 * 2 ^ (64 * (w - 1)) = -(2 ^ (64 * (w - 1) + 63)) := by
          rw [pow_add]; ring
      _ ≤ x := by rw [← hsplit]; exact lo
  have hyhi : x / 2 ^ (64 * (w - 1)) < (2:Int) ^ 63 := by
    refine (Int.ediv_lt_iff_lt_mul hdpos).mpr ?_
    calc x < (2:Int) ^ (64 * (w - 1) + 63) := by rw [← hsplit]; exact hi
      _ = 2 ^ 63 * 2 ^ (64 * (w - 1)) := by rw [pow_add]; ring
  have htop : (signedLimb x (w - 1)).toInt = x / 2 ^ (64 * (w - 1)) := by
    rw [signedLimb_eq_ediv]
    exact BitVec.toInt_ofInt_eq_self (by decide) hylo hyhi
  -- the shift of the top limb is the sign
  have hshift : x / 2 ^ (64 * (w - 1)) / 2 ^ 63 = if x < 0 then -1 else 0 := by
    rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add, ← hsplit]
    exact sign_ediv lo hi
  -- and so is every limb at or above the input width
  have hwide : (2:Int) ^ (64 * w - 1) ≤ 2 ^ (64 * j) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hhigh : x / 2 ^ (64 * j) = if x < 0 then -1 else 0 :=
    sign_ediv (by omega) (by omega)
  rw [signedLimb_eq_ediv, BitVec.sshiftRight, htop, Int.shiftRight_eq_div_pow, Nat.cast_pow,
    Nat.cast_ofNat, hshift, hhigh]

/-- `decodeSigned` only inspects the first `m` words. -/
theorem decodeSigned_congr : ∀ (m : Nat) (f g : Nat → Word), (∀ j, j < m → f j = g j) →
    decodeSigned m f = decodeSigned m g
  | 0, _, _, _ => rfl
  | 1, f, g, h => by simp only [decodeSigned, h 0 (by omega)]
  | m + 2, f, g, h => by
      simp only [decodeSigned, h 0 (by omega),
        decodeSigned_congr (m + 1) (fun i => f (i + 1)) (fun i => g (i + 1))
          (fun j hj => h (j + 1) (by omega))]

end HermiteSVP.Starter
