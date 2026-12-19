import InputLayout
import OutputCapacity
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

theorem ceilDiv_mono_left {x y d : Nat} (hd : 0 < d) (h : x ≤ y) : x ⌈/⌉ d ≤ y ⌈/⌉ d :=
  (ceilDiv_le_iff_le_mul hd).2 (h.trans ((gc_mul_ceilDiv hd).le_u_l y))

theorem entryBits_mono {p N : Nat} (h : p ≤ N) :
    riscvDimensionEntryBits p ≤ riscvDimensionEntryBits N := by
  unfold riscvDimensionEntryBits
  have := ceilDiv_mono_left (by decide : 0 < BASIS_DIMENSION_DIVISOR) h
  omega

theorem inputLimbs_pos (p : Nat) : 1 ≤ inputLimbs p := by
  by_contra! h
  have h0 : inputLimbs p ≤ 0 := by omega
  have room := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 h0
  simp [SIGN_BIT_COUNT, WORD_BITS] at room

theorem inputLimbs_mono {p N : Nat} (h : p ≤ N) : inputLimbs p ≤ inputLimbs N := by
  unfold inputLimbs
  apply ceilDiv_mono_left (by decide : 0 < WORD_BITS)
  have := entryBits_mono h
  omega

theorem inputLimbs_le_five {p : Nat} (hp : p ≤ 1024) : inputLimbs p ≤ 5 := by
  have hq : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ 256 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).2 hp
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).2
  simp only [riscvDimensionEntryBits, BASIS_ROUNDING_BITS, SIGN_BIT_COUNT, WORD_BITS]
  omega

theorem outputLimbs_mono {p N a b : Nat} (h : p ≤ N) : outputLimbs p a b ≤ outputLimbs N a b := by
  unfold outputLimbs
  dsimp only
  apply ceilDiv_mono_left (by decide : 0 < WORD_BITS)
  have := entryBits_mono h
  omega


/-- Direct width order for tight-gamma submissions without the huge gamma hypothesis. -/
theorem inputLimbs_lt_outputLimbs_of_H {p N a b H : Nat} (hp0 : 1 ≤ p) (hpN : p ≤ N)
    (hc : (a ⌈/⌉ b).log2 + 1 = H)
    (hsmall : 37 ≤ H)
    (hcase : 54 ≤ H ∨ riscvDimensionEntryBits N ≤ 63) :
    inputLimbs p + 1 ≤ outputLimbs p a b := by
  have ebmono := entryBits_mono hpN
  have hbpos : 17 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS BASIS_DIMENSION_DIVISOR
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have iw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
    change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
    rfl
  have ow : outputLimbs p a b =
      (riscvDimensionEntryBits p + 10 + H + 1 + 64 - 1) / 64 := by
    unfold outputLimbs
    dsimp only
    rw [hc]
    rfl
  rw [iw, ow]
  rcases hcase with h54 | hbN
  · omega
  · have hbp : riscvDimensionEntryBits p ≤ 63 := by omega
    omega

theorem inputLimbs_lt_outputLimbs {p a b : Nat} (hceil : 2 ^ 60 ≤ a ⌈/⌉ b) :
    inputLimbs p + 1 ≤ outputLimbs p a b := by
  let c := a ⌈/⌉ b
  have hc0 : c ≠ 0 := by dsimp [c]; omega
  have hlog : 60 ≤ c.log2 := (Nat.le_log2 hc0).2 hceil
  let X := riscvDimensionEntryBits p + SIGN_BIT_COUNT
  let Y := riscvDimensionEntryBits p + OUTPUT_DIMENSION_BITS + (c.log2 + 1) + SIGN_BIT_COUNT
  have hXY : X + 64 ≤ Y := by dsimp [X, Y, OUTPUT_DIMENSION_BITS, SIGN_BIT_COUNT]; omega
  have hY : Y ≤ WORD_BITS * outputLimbs p a b :=
    (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l Y
  have hq1 : 1 ≤ outputLimbs p a b := by
    simp only [WORD_BITS] at hY
    omega
  have hX : X ≤ WORD_BITS * (outputLimbs p a b - 1) := by
    simp only [WORD_BITS] at hY ⊢
    omega
  have hle : inputLimbs p ≤ outputLimbs p a b - 1 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).2 hX
  omega

theorem decodeSigned_congr (limbs : Nat) (f g : Nat → BitVec 64)
    (h : ∀ j < limbs, f j = g j) : decodeSigned limbs f = decodeSigned limbs g := by
  induction limbs generalizing f g with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [decodeSigned, h 0 (by omega)]
    | succ m =>
      simp only [decodeSigned, h 0 (by omega)]
      rw [ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun j hj => h (j + 1) (by omega))]

theorem signedLimb_eq (x : Int) (m : Nat) :
    signedLimb x m = BitVec.ofInt 64 (x / (2 : Int) ^ (64 * m)) := by
  cases m with
  | zero => simp [signedLimb]
  | succ k => rfl

private theorem ediv_eq_sign {x D : Int} (hD : 0 < D) (hlo : -D ≤ x) (hhi : x < D) :
    x / D = if 0 ≤ x then 0 else -1 := by
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left_iff.mpr fun h => False.elim (h hx)]
    have h1 : 0 ≤ x / D := (Int.le_ediv_iff_mul_le hD).2 (by simpa using hx)
    have h2 : x / D < 1 := (Int.ediv_lt_iff_lt_mul hD).2 (by simpa using hhi)
    omega
  · rw [ite_eq_right_iff.mpr fun h => False.elim (hx h)]
    have h1 : -1 ≤ x / D := (Int.le_ediv_iff_mul_le hD).2 (by linarith)
    have h2 : x / D < 0 := (Int.ediv_lt_iff_lt_mul hD).2 (by linarith)
    omega

/-- Arithmetic shift right by 63 of the top input limb `mi - 1` produces the exact
sign-extension limb `signedLimb x j` for every higher output limb `j ≥ mi`. -/
theorem signLimb_sshiftRight_eq {p : Nat} {x : Int}
    (hx : x.natAbs < 2 ^ riscvDimensionEntryBits p)
    {j : Nat} (hj : inputLimbs p ≤ j) :
    (signedLimb x (inputLimbs p - 1)).sshiftRight 63 = signedLimb x j := by
  let mi := inputLimbs p
  have hmi : 1 ≤ mi := inputLimbs_pos p
  have hroom : riscvDimensionEntryBits p + SIGN_BIT_COUNT ≤ WORD_BITS * mi :=
    (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _
  have hbits : riscvDimensionEntryBits p ≤ 64 * mi - 1 := by
    simp only [SIGN_BIT_COUNT, WORD_BITS] at hroom
    omega
  have habs_nat : x.natAbs < 2 ^ (64 * mi - 1) :=
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hbits)
  have habs_int : |x| < (2 : Int) ^ (64 * mi - 1) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast habs_nat
  obtain ⟨hlo_strict, hhi⟩ := abs_lt.mp habs_int
  have hlo : -(2 : Int) ^ (64 * mi - 1) ≤ x := hlo_strict.le
  have hsplit : (2 : Int) ^ (64 * mi - 1) = (2 : Int) ^ 63 * (2 : Int) ^ (64 * (mi - 1)) := by
    rw [← pow_add]
    congr 1
    omega
  let P : Int := (2 : Int) ^ (64 * (mi - 1))
  have hP : 0 < P := by positivity
  let q : Int := x / P
  have hq_lo : -(2 : Int) ^ 63 ≤ q := by
    apply (Int.le_ediv_iff_mul_le hP).2
    linarith
  have hq_hi : q < (2 : Int) ^ 63 := by
    apply (Int.ediv_lt_iff_lt_mul hP).2
    linarith
  have htoInt : ((signedLimb x (mi - 1)).sshiftRight 63).toInt = x / (2 : Int) ^ (64 * mi - 1) := by
    rw [BitVec.toInt_sshiftRight, signedLimb_eq]
    change (BitVec.ofInt 64 q).toInt >>> 63 = _
    rw [BitVec.toInt_ofInt_eq_self (by decide) hq_lo hq_hi, Int.shiftRight_eq_div_pow]
    dsimp only [q]
    rw [Int.ediv_ediv_of_nonneg hP.le]
    congr 1
    rw [hsplit]
    dsimp only [P]
    ring
  have h1 : x / (2 : Int) ^ (64 * mi - 1) = if 0 ≤ x then 0 else -1 :=
    ediv_eq_sign (by positivity) hlo hhi
  have hDj : (2 : Int) ^ (64 * mi - 1) ≤ (2 : Int) ^ (64 * j) :=
    pow_le_pow_right₀ (by decide) (by omega)
  have h2 : x / (2 : Int) ^ (64 * j) = if 0 ≤ x then 0 else -1 :=
    ediv_eq_sign (by positivity) (by linarith) (lt_of_lt_of_le hhi hDj)
  calc
    (signedLimb x (mi - 1)).sshiftRight 63
      = BitVec.ofInt 64 ((signedLimb x (mi - 1)).sshiftRight 63).toInt := BitVec.ofInt_toInt.symm
    _ = BitVec.ofInt 64 (x / (2 : Int) ^ (64 * j)) := by rw [htoInt, h1, ← h2]
    _ = signedLimb x j := (signedLimb_eq x j).symm

theorem initial_firstColumn_limb {p k : Nat} (hp : p ≤ 1024) (hk0 : 0 < k) (hk : k ≤ p)
    (image : Image) (basis : Basis k) (S a b : Nat) (i : Fin k) (l : Nat) (hl : l < inputLimbs p) :
    (riscvDimensionInitial p image basis S a b).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + i.val * k * inputLimbs p + l))) =
        signedLimb (basis i ⟨0, hk0⟩) l := by
  have limb := dimensionInitial_limb hp hk image basis S a b i ⟨0, hk0⟩ l hl
  dsimp only at limb
  convert limb using 3
  ring

end HermiteSVP.Starter
