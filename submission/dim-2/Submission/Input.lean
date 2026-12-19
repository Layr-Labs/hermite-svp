import InputLayout
import RiscvCandidate.Execution

namespace HermiteSVP.Gauss37

open Riscv RiscvZkvm.Rv64 RiscvCandidate

abbrev gammaNum : Nat := 87967528
abbrev gammaDen : Nat := 81863009
abbrev spaceVal : Nat := 4288
abbrev cycleVal : Nat := 290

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

theorem initial_entry {p k : Nat} (image : Image) (basis : Basis k)
    (hkp : k ≤ p) (hp : p ≤ 2) (i j : Fin k) :
    (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val + j.val + 1))) =
        BitVec.ofInt 64 (basis i j) := by
  have width : inputLimbs p = 1 := by interval_cases p <;> decide
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hkp image basis spaceVal gammaNum gammaDen i j 0 (by omega)
  simpa only [width, Nat.add_zero, Nat.mul_one, signedLimb] using limb

/-! ## BitVec 64 signed/unsigned arithmetic bridge lemmas -/

theorem ofInt_sub (a b : Int) : BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem ofInt_slli1 (x : Int) : BitVec.ofInt 64 x <<< 1 = BitVec.ofInt 64 (2 * x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofInt 64 x * BitVec.ofInt 64 2 = BitVec.ofInt 64 (2 * x)
  rw [← BitVec.ofInt_mul, Int.mul_comm]

theorem ofInt_slli32 (x : Int) : BitVec.ofInt 64 x <<< 32 = BitVec.ofInt 64 (x * 2 ^ 32) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofInt 64 x * BitVec.ofInt 64 (2 ^ 32) = BitVec.ofInt 64 (x * 2 ^ 32)
  rw [← BitVec.ofInt_mul]

theorem ofInt_srai32 {x : Int} (hx1 : -(2 : Int) ^ 31 ≤ x) (hx2 : x < (2 : Int) ^ 31) :
    BitVec.sshiftRight (BitVec.ofInt 64 (x * 2 ^ 32)) 32 = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toInt_eq
  have h1 : -(2 : Int) ^ 63 ≤ x * 2 ^ 32 := by nlinarith
  have h2 : x * 2 ^ 32 < (2 : Int) ^ 63 := by nlinarith
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt_eq_self (by decide) h1 h2,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  simp only [Int.shiftRight_eq_div_pow]
  exact Int.mul_ediv_cancel x (by decide : (2 : Int) ^ 32 ≠ 0)

theorem ofInt_addiw0_pack {x y : Int} (hy1 : -(2 : Int) ^ 31 ≤ y) (hy2 : y < (2 : Int) ^ 31) :
    (((BitVec.ofInt 64 (x * 2 ^ 32 + y)).truncate 32) + ((signExtend12 0).truncate 32)).signExtend 64 =
      BitVec.ofInt 64 y := by
  have h0 : ((signExtend12 0).truncate 32 : BitVec 32) = 0#32 := by decide
  rw [h0, BitVec.add_zero]
  have htrunc : (BitVec.ofInt 64 (x * 2 ^ 32 + y)).truncate 32 = BitVec.ofInt 32 y := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    have hnn1 : 0 ≤ (x * 2 ^ 32 + y) % (2 ^ 64 : Nat) := Int.emod_nonneg _ (by decide)
    have hnn2 : 0 ≤ y % (2 ^ 32 : Nat) := Int.emod_nonneg _ (by decide)
    have hd : (2 ^ 32 : Int) ∣ (2 ^ 64 : Int) := by decide
    have hmod : ((x * 2 ^ 32 + y) % (2 ^ 64 : Int)) % (2 ^ 32 : Int) = y % (2 ^ 32 : Int) := by
      rw [Int.emod_emod_of_dvd _ hd]; omega
    omega
  rw [htrunc]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
      BitVec.toInt_ofInt_eq_self (by decide) hy1 hy2,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

theorem ofInt_sdiv {a b : Int}
    (ha1 : -(2 : Int) ^ 63 ≤ a) (ha2 : a < (2 : Int) ^ 63)
    (hb1 : 0 < b) (hb2 : b < (2 : Int) ^ 63) :
    rv64_div (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = BitVec.ofInt 64 (a.tdiv b) := by
  unfold rv64_div
  have hb_ne : (BitVec.ofInt 64 b == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have hto := congrArg BitVec.toInt h
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) hb2] at hto
    simp at hto
    omega
  rw [hb_ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toInt_eq
  have ha_eq : (BitVec.ofInt 64 a).toInt = a := BitVec.toInt_ofInt_eq_self (by decide) ha1 ha2
  have hb_eq : (BitVec.ofInt 64 b).toInt = b := BitVec.toInt_ofInt_eq_self (by decide) (by omega) hb2
  have hq_lo : -(2 : Int) ^ 63 ≤ a.tdiv b := by
    by_cases ha0 : 0 ≤ a
    · have : 0 ≤ a.tdiv b := Int.tdiv_nonneg ha0 (by omega)
      omega
    · have : (-a).tdiv b ≤ -a := Int.tdiv_le_self b (by omega)
      rw [Int.neg_tdiv] at this
      omega
  have hq_hi : a.tdiv b < (2 : Int) ^ 63 := by
    by_cases ha0 : 0 ≤ a
    · have : a.tdiv b ≤ a := Int.tdiv_le_self b ha0
      omega
    · have : 0 ≤ (-a).tdiv b := Int.tdiv_nonneg (by omega) (by omega)
      rw [Int.neg_tdiv] at this
      omega
  rw [BitVec.toInt_sdiv, ha_eq, hb_eq, BitVec.toInt_ofInt_eq_self (by decide) hq_lo hq_hi]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem ofInt_slt_zero {m : Int} (hm1 : -(2 : Int) ^ 63 ≤ m) (hm2 : m < (2 : Int) ^ 63) :
    (if BitVec.slt 0#64 (BitVec.ofInt 64 m) then (1 : Word) else 0) =
      BitVec.ofInt 64 (if 0 < m then 1 else 0) := by
  have h : BitVec.slt 0#64 (BitVec.ofInt 64 m) = decide (0 < m) := by
    rw [BitVec.slt_eq_decide]
    rw [BitVec.toInt_ofInt_eq_self (by decide) hm1 hm2]
    rfl
  rw [h]
  by_cases hm0 : 0 < m <;> simp [hm0]

theorem ofInt_srai1 {x : Int} (hx1 : -(2 : Int) ^ 63 ≤ x) (hx2 : x < (2 : Int) ^ 63) :
    BitVec.sshiftRight (BitVec.ofInt 64 x) 1 = BitVec.ofInt 64 (x / 2) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt_eq_self (by decide) hx1 hx2]
  have hq1 : -(2 : Int) ^ 63 ≤ x / 2 := by omega
  have hq2 : x / 2 < (2 : Int) ^ 63 := by omega
  rw [BitVec.toInt_ofInt_eq_self (by decide) hq1 hq2]
  simp [Int.shiftRight_eq_div_pow]

theorem ofInt_ult_iff {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < (2 : Int) ^ 63)
    (hb1 : 0 ≤ b) (hb2 : b < (2 : Int) ^ 63) :
    BitVec.ult (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = decide (a < b) := by
  rw [BitVec.ult_eq_decide]
  have ha_nat : (BitVec.ofInt 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_ofInt]
    have hmod : a % (2 ^ 64 : Nat) = a := Int.emod_eq_of_lt ha1 (by omega)
    rw [hmod]
  have hb_nat : (BitVec.ofInt 64 b).toNat = b.toNat := by
    rw [BitVec.toNat_ofInt]
    have hmod : b % (2 ^ 64 : Nat) = b := Int.emod_eq_of_lt hb1 (by omega)
    rw [hmod]
  rw [ha_nat, hb_nat]
  by_cases h : a < b <;> simp [h] <;> omega

end HermiteSVP.Gauss37
