import InputLayout
import RiscvCandidate.Execution

namespace HermiteSVP.Enum23

open Riscv RiscvZkvm.Rv64 RiscvCandidate

abbrev gammaNum : Nat := 45301
abbrev gammaDen : Nat := 250
abbrev spaceVal : Nat := 3296
abbrev numItersK1 : Nat := 2251782633947136
abbrev numItersK2 : Nat := 2269093633505624064
abbrev cycleVal : Nat := 54458247204134977541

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

def GuardedRunsLE (regions : MemoryRegions) (image : Image) (start finish : State) (maxCycles : Nat) : Prop :=
  ∃ steps cycles, cycles ≤ maxCycles ∧ steps ≤ cycles ∧
    GuardedRuns regions image start finish steps cycles

theorem GuardedRunsLE.zero (regions : MemoryRegions) (image : Image) (state : State) :
    GuardedRunsLE regions image state state 0 :=
  ⟨0, 0, le_rfl, le_rfl, GuardedRuns.zero regions image state⟩

theorem GuardedRunsLE.mono {regions : MemoryRegions} {image : Image} {start finish : State}
    {c₁ c₂ : Nat} (h : GuardedRunsLE regions image start finish c₁) (hle : c₁ ≤ c₂) :
    GuardedRunsLE regions image start finish c₂ := by
  rcases h with ⟨s, c, hc, hsc, hrun⟩
  exact ⟨s, c, le_trans hc hle, hsc, hrun⟩

theorem GuardedRunsLE.thenDo {regions : MemoryRegions} {image : Image} {start middle finish : State}
    {c₁ c₂ : Nat}
    (h1 : GuardedRunsLE regions image start middle c₁)
    (h2 : GuardedRunsLE regions image middle finish c₂) :
    GuardedRunsLE regions image start finish (c₁ + c₂) := by
  rcases h1 with ⟨s1, cyc1, hc1, hsc1, hrun1⟩
  rcases h2 with ⟨s2, cyc2, hc2, hsc2, hrun2⟩
  exact ⟨s1 + s2, cyc1 + cyc2, Nat.add_le_add hc1 hc2, Nat.add_le_add hsc1 hsc2, hrun1.thenDo hrun2⟩

theorem instructionCycles_pos (instruction : Instruction) : 1 ≤ instructionCycles instruction := by
  cases instruction with
  | base i => cases i <;> simp [instructionCycles]
  | word op _ _ _ => cases op <;> simp [instructionCycles]
  | sraiw _ _ _ => simp [instructionCycles]

theorem GuardedRunsLE.ordinary {regions : MemoryRegions} {image : Image} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRunsLE regions image state next (instructionCycles instruction) :=
  ⟨1, instructionCycles instruction, le_rfl, instructionCycles_pos instruction,
    GuardedRuns.ordinary fetched allowed stepped⟩

theorem GuardedRunsLE.halt_success {regions : MemoryRegions} {image : Image} {start finish : State}
    {maxCycles : Nat} (run : GuardedRunsLE regions image start finish maxCycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0) :
    ∃ cycles, cycles ≤ maxCycles + 1 ∧
      execute image (maxCycles + 1) start (some regions) =
        { exit := .success, state := finish, cycles := cycles } := by
  rcases run with ⟨steps, cycles, hcle, hsc, hrun⟩
  have hsteps : steps ≤ maxCycles := le_trans hsc hcle
  refine ⟨cycles + 1, Nat.add_le_add_right hcle 1, ?_⟩
  have hfuel : maxCycles + 1 = steps + ((maxCycles - steps) + 1) := by omega
  rw [hfuel]
  exact hrun.halt_success fetched halt status (maxCycles - steps)

theorem initial_entry {p k : Nat} (image : Image) (basis : Basis k)
    (hkp : k ≤ p) (hp : p ≤ 2) (i j : Fin k) :
    (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val + j.val + 1))) =
        BitVec.ofInt 64 (basis i j) := by
  have width : inputLimbs p = 1 := by interval_cases p <;> decide
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hkp image basis spaceVal gammaNum gammaDen i j 0 (by omega)
  simpa only [width, Nat.add_zero, Nat.mul_one, signedLimb] using limb

theorem initial_zero_ge_outputBase {p k : Nat} (image : Image) (hdata : image.data = [])
    (basis : Basis k) (addr : BitVec 64)
    (hge : riscvDimensionOutputBase p k ≤ addr.toNat) :
    (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen).getMem addr = 0#64 := by
  have hdb : dataBase image = 2 ^ 64 := by
    simp [dataBase, MEMORY_BYTES, hdata]
  have hlt : ¬ addr.toNat < riscvDimensionOutputBase p k := by omega
  have hlt2 : ¬ dataBase image ≤ addr.toNat := by
    rw [hdb]
    have := addr.isLt
    omega
  change (if DIMENSION_INPUT_BASE ≤ addr.toNat ∧ addr.toNat < riscvDimensionOutputBase p k then _
    else if dataBase image ≤ addr.toNat then _
    else 0#64) = 0#64
  simp [hlt, hlt2]

/-! ## BitVec 64 arithmetic bridge lemmas -/

theorem ofInt_sub (a b : Int) : BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem srli51_eq_ofInt (a : BitVec 64) :
    a >>> 51 = BitVec.ofInt 64 (a.toNat / 2 ^ 51 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt]
  have hlt : a.toNat / 2 ^ 51 < 2 ^ 64 := by
    have := a.isLt
    omega
  have hmod : ((a.toNat / 2 ^ 51 : Nat) : Int) % (2 ^ 64 : Nat) = (a.toNat / 2 ^ 51 : Nat) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  rw [hmod, Int.toNat_natCast]
  simp [Nat.shiftRight_eq_div_pow]

theorem sraiw21_eq_ofInt (a : BitVec 64) :
    ((a.truncate 32).sshiftRight 21).signExtend 64 =
      BitVec.ofInt 64 ((a.truncate 32).toInt / 2 ^ 21) := by
  apply BitVec.eq_of_toInt_eq
  set v := a.truncate 32
  have h1 : -(2 : Int) ^ 31 ≤ v.toInt := by simpa using BitVec.le_toInt v
  have h2 : v.toInt < (2 : Int) ^ 31 := by simpa using @BitVec.toInt_lt 32 v
  have hlo : -(2 : Int) ^ 63 ≤ v.toInt / 2 ^ 21 := by omega
  have hhi : v.toInt / 2 ^ 21 < (2 : Int) ^ 63 := by omega
  rw [BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
      BitVec.toInt_sshiftRight,
      BitVec.toInt_ofInt_eq_self (by decide) hlo hhi,
      Int.shiftRight_eq_div_pow]
  norm_cast

theorem sraiw21_bounds (a : BitVec 64) :
    -(2 : Int) ^ 10 ≤ (a.truncate 32).toInt / 2 ^ 21 ∧
      (a.truncate 32).toInt / 2 ^ 21 < (2 : Int) ^ 10 := by
  set v := a.truncate 32
  have h1 : -(2 : Int) ^ 31 ≤ v.toInt := by simpa using BitVec.le_toInt v
  have h2 : v.toInt < (2 : Int) ^ 31 := by simpa using @BitVec.toInt_lt 32 v
  omega

theorem ofInt_neg_norm_toNat {n : Int} (hlo : 1 ≤ n) (hhi : n ≤ (2 : Int) ^ 63) :
    (BitVec.ofInt 64 (-n)).toNat = 2 ^ 64 - n.toNat := by
  rw [BitVec.toNat_ofInt]
  have hpow : ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 := by norm_num
  rw [hpow]
  have hmod : (-n) % ((2 : Int) ^ 64) = (2 : Int) ^ 64 - n := by
    rw [show (-n) % ((2 : Int) ^ 64) = (-n + (2 : Int) ^ 64) % ((2 : Int) ^ 64) by
      rw [Int.add_emod_right]]
    rw [show -n + (2 : Int) ^ 64 = (2 : Int) ^ 64 - n by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  omega

theorem ofInt_zero_toNat : (BitVec.ofInt 64 0).toNat = 0 := by decide

end HermiteSVP.Enum23
