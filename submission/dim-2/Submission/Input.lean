import InputLayout
import RiscvCandidate.Execution

namespace HermiteSVP.Gauss35

open Riscv RiscvZkvm.Rv64 RiscvCandidate

/-- Exact bounded-cycle deterministic execution relation. -/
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

/-! ## BitVec 64 signed/unsigned bridges -/

theorem ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
  rw [BitVec.ofInt_add]

theorem ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]; bv_omega

theorem ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) := by
  rw [BitVec.ofInt_mul]

theorem ofInt_slli1 (a : Int) :
    BitVec.ofInt 64 a <<< (1 : Nat) = BitVec.ofInt 64 (2 * a) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofInt 64 a * BitVec.ofInt 64 2 = BitVec.ofInt 64 (2 * a)
  rw [ofInt_mul, Int.mul_comm]

theorem ofInt_sdiv {a b : Int}
    (ha1 : -2^63 + 1 ≤ a) (ha2 : a < 2^63) (hb1 : 1 ≤ b) (hb2 : b < 2^63) :
    (BitVec.ofInt 64 a).sdiv (BitVec.ofInt 64 b) = BitVec.ofInt 64 (a.tdiv b) := by
  apply BitVec.eq_of_toInt_eq
  have ha_lo : -(2^63 : Int) ≤ a := by linarith
  have hb_lo : -(2^63 : Int) ≤ b := by linarith
  have hta : (BitVec.ofInt 64 a).toInt = a := BitVec.toInt_ofInt_eq_self (by decide) ha_lo ha2
  have htb : (BitVec.ofInt 64 b).toInt = b := BitVec.toInt_ofInt_eq_self (by decide) hb_lo hb2
  have hq_lo : -(2^63 : Int) ≤ a.tdiv b := by
    have hdiv := Int.mul_tdiv_add_tmod a b
    have hr := Int.tmod_lt_of_pos a (by omega : 0 < b)
    nlinarith
  have hq_hi : a.tdiv b < 2^63 := by
    have hdiv := Int.mul_tdiv_add_tmod a b
    have hr : -b < a.tmod b := by
      by_cases h0 : 0 ≤ a
      · have := Int.tmod_nonneg (b := b) h0; omega
      · have := Int.tmod_lt_of_pos (-a) (by omega : 0 < b)
        rw [Int.neg_tmod] at this; omega
    nlinarith
  rw [BitVec.toInt_ofInt_eq_self (by decide) hq_lo hq_hi]
  have hne : BitVec.ofInt 64 b ≠ -1#64 := by
    intro h
    have := congrArg BitVec.toInt h
    rw [htb] at this
    have hm1 : (-1#64 : BitVec 64).toInt = -1 := by decide
    rw [hm1] at this; omega
  rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr hne), hta, htb]

theorem ofInt_slt_zero {a : Int} (ha1 : -(2^63 : Int) ≤ a) (ha2 : a < 2^63) :
    (if (0#64 : BitVec 64).slt (BitVec.ofInt 64 a) then (1#64 : BitVec 64) else 0#64) =
      BitVec.ofInt 64 (if 0 < a then 1 else 0) := by
  have hta : (BitVec.ofInt 64 a).toInt = a := BitVec.toInt_ofInt_eq_self (by decide) ha1 ha2
  have hslt : (0#64 : BitVec 64).slt (BitVec.ofInt 64 a) = decide (0 < a) := by
    rw [BitVec.slt_eq_decide, hta]; rfl
  rw [hslt]
  by_cases h : 0 < a <;> simp [h]

theorem ofInt_srai1 {a : Int} (ha1 : -(2^63 : Int) ≤ a) (ha2 : a < 2^63) :
    (BitVec.ofInt 64 a).sshiftRight 1 = BitVec.ofInt 64 (a / 2) := by
  apply BitVec.eq_of_toInt_eq
  have hta : (BitVec.ofInt 64 a).toInt = a := BitVec.toInt_ofInt_eq_self (by decide) ha1 ha2
  rw [BitVec.toInt_sshiftRight, hta, Int.shiftRight_eq_div_pow]
  have hlo : -(2^63 : Int) ≤ a / 2 := by omega
  have hhi : a / 2 < 2^63 := by omega
  rw [show ((2^1 : Nat) : Int) = 2 by norm_num, BitVec.toInt_ofInt_eq_self (by decide) hlo hhi]

theorem ofInt_ult_iff {a b : Int} (ha0 : 0 ≤ a) (ha64 : a < 2^64)
    (hb0 : 0 ≤ b) (hb64 : b < 2^64) :
    (BitVec.ofInt 64 a).ult (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hcast : ((2^64 : Nat) : Int) = (2^64 : Int) := by norm_num
  rw [hcast, Int.emod_eq_of_lt ha0 ha64, Int.emod_eq_of_lt hb0 hb64]
  omega

theorem initial_entry_k2 (image : Image) (basis : Basis 2) (S a b : Nat) (i j : Fin 2) :
    (riscvDimensionInitial 2 image basis S a b).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 2 * i.val + j.val))) =
        BitVec.ofInt 64 (basis i j) := by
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

end HermiteSVP.Gauss35
