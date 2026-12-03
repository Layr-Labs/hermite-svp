import RiscvCandidate.ExactColCode

/-!
Straight-line segments of the packed 64-bit column Hensel loop `h64` (image words 3202..3282).

Word 1849 of `hs` jumps to 3202. For `Q < 4` the block returns to the 32-bit column loop at 1850. Otherwise it
packs the divisor window two limbs per word into slot 280 (`pAddr`), lifts the 32-bit inverse to a 64-bit one
with one Newton step, and runs the column loop over 64-bit words, keeping the quotient words in slot 280
(`qpAddr`) and storing their two 32-bit halves into the destination slot.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def pAddr (k : Nat) : BitVec 64 := wordAddress (workSlot 280) (16 + 8 * k)
def qpAddr (k : Nat) : BitVec 64 := wordAddress (workSlot 280) (1040 + 8 * k)

theorem extM8h : signExtend12 (BitVec.ofInt 12 (-8)) = -8#64 := by decide
theorem ext32h : signExtend12 (32 : BitVec 12) = 32#64 := by decide
theorem ext2h : signExtend12 (2 : BitVec 12) = 2#64 := by decide
theorem ext1040h : signExtend12 (1040 : BitVec 12) = 1040#64 := by decide
theorem extM1h : signExtend12 (BitVec.ofInt 12 (-1)) = -1#64 := by decide
theorem sh32 : (32 : BitVec 6).toNat = 32 := rfl

theorem run_bltu_taken' (state : State) (index : Nat) (rs1 rs2 : Reg) (offset : BitVec 13)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 offset)))
    (less : BitVec.ult (state.getReg rs1) (state.getReg rs2) = true) :
    Runs Program.image state (state.setPC (state.pc + signExtend13 offset)) 1 1 := by
  have h := Runs.ordinary (fetch_of_code _ state index _ bounded pc decoded)
    (next := state.setPC (state.pc + signExtend13 offset)) (by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, less])
  simpa [instructionCycles] using h

theorem run_bltu_fall' (state : State) (index : Nat) (rs1 rs2 : Reg) (offset : BitVec 13)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 offset)))
    (notLess : BitVec.ult (state.getReg rs1) (state.getReg rs2) = false) :
    Runs Program.image state (state.setPC (BitVec.ofNat 64 (4096 + 4 * (index + 1)))) 1 1 := by
  have h := Runs.ordinary (fetch_of_code _ state index _ bounded pc decoded)
    (next := state.setPC (BitVec.ofNat 64 (4096 + 4 * (index + 1)))) (by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, notLess,
        Bool.false_eq_true, ↓reduceIte, pc]
      congr 2
      rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 1)
  simpa [instructionCycles] using h

theorem mulhu_toNat' (a b : BitVec 64) : (rv64_mulhu a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  unfold rv64_mulhu
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega)]
  have hp : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by norm_num
  rw [Nat.mod_eq_of_lt hp, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  exact Nat.div_lt_of_lt_mul (by simpa [pow_add] using hp)

/-! ### Entry: the `Q < 4` dispatch (3202..3205) -/

def hentryInstructions : List Instr := [.ADDI .x4 .x0 0, .SUB .x13 .x1 .x14, .SLTIU .x13 .x13 32]
def hentryEnd (state : State) : State := hentryInstructions.foldl execInstrBr state

theorem hentryEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3202)) :
    (hentryEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3205) ∧
    (hentryEnd state).getReg .x4 = BitVec.ofNat 64 0 ∧
    (hentryEnd state).getReg .x13 =
      (if BitVec.ult (state.getReg .x1 - state.getReg .x14) 32#64 then (1 : BitVec 64) else 0) ∧
    (∀ address, (hentryEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x13 → (hentryEnd state).getReg reg = state.getReg reg) := by
  simp only [hentryEnd, hentryInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext32h,
    BitVec.add_zero, reg_zero]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  all_goals try (intro reg h4 h13; cases reg <;> simp_all [reg_zero]; done)

theorem run_hentry (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3202)) :
    Runs Program.image state (hentryEnd state) 3 3 := by
  apply run_path hentryInstructions [3202,3203,3204] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [hentryInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem qAddr_diff (dest Q : Nat) (hQ : 16 + 8 * Q < 4096) :
    qAddr dest Q - qAddr dest 0 = BitVec.ofNat 64 (8 * Q) := by
  unfold qAddr wordAddress
  have e : ∀ (x a b : BitVec 64), x + a - (x + b) = a - b := by intro x a b; bv_omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem small_quot (Q : Nat) (hQ : 8 * Q < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 (8 * Q)) 32#64 = decide (Q < 4) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hQ]
  by_cases h : Q < 4
  · simp [h]; omega
  · simp [h]; omega

/-! ### Divisor setup (3207..3209) -/

def hgoInstructions : List Instr := [.ADDI .x9 .x9 (BitVec.ofInt 12 (-8)), .LUI .x6 536, .ADDI .x8 .x6 16]
def hgoEnd (state : State) : State := hgoInstructions.foldl execInstrBr state

theorem hgoEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3207))
    (r9 : state.getReg .x9 = dAddr 1) :
    (hgoEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3210) ∧
    (hgoEnd state).getReg .x9 = dAddr 0 ∧
    (hgoEnd state).getReg .x6 = workSlot 280 ∧
    (hgoEnd state).getReg .x8 = pAddr 0 ∧
    (∀ address, (hgoEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → (hgoEnd state).getReg reg = state.getReg reg) := by
  simp only [hgoEnd, hgoInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, extM8h, ext16, lui536,
    BitVec.add_zero, reg_zero, r9]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  all_goals try (simp only [dAddr, pAddr, wordAddress, slot281, slot280]; bv_omega)
  all_goals try (intro reg h6 h8 h9; cases reg <;> simp_all [reg_zero]; done)

theorem run_hgo (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3207)) :
    Runs Program.image state (hgoEnd state) 3 3 := by
  apply run_path hgoInstructions [3207,3208,3209] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [hgoInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Packing one divisor word (3210..3220) -/

def hpkInstructions : List Instr :=
  [.LD .x13 .x9 0, .LD .x15 .x9 8, .ADDI .x5 .x9 8, .SLTU .x5 .x5 .x12, .SUB .x5 .x0 .x5,
   .AND .x15 .x15 .x5, .SLLI .x15 .x15 32, .ADD .x13 .x13 .x15, .SD .x8 .x13 0, .ADDI .x8 .x8 8,
   .ADDI .x9 .x9 16]
def hpkEnd (state : State) : State := hpkInstructions.foldl execInstrBr state

def pkWord (state : State) : BitVec 64 :=
  state.getMem (state.getReg .x9) +
    (state.getMem (state.getReg .x9 + 8#64) &&&
      (0#64 - (if BitVec.ult (state.getReg .x9 + 8#64) (state.getReg .x12) then (1 : BitVec 64) else 0)))
      <<< (32 : BitVec 6).toNat

theorem hpkEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3210)) :
    (hpkEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3221) ∧
    (hpkEnd state).getReg .x8 = state.getReg .x8 + 8#64 ∧
    (hpkEnd state).getReg .x9 = state.getReg .x9 + 16#64 ∧
    (∀ address, (hpkEnd state).getMem address =
      if address = state.getReg .x8 then pkWord state else state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
      (hpkEnd state).getReg reg = state.getReg reg) := by
  simp only [hpkEnd, hpkInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, reduceCtorEq,
    ↓reduceIte, pc, ext0, ext8, ext16, BitVec.add_zero, reg_zero, pkWord]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  all_goals try (intro reg h5 h8 h9 h13 h15; cases reg <;> simp_all [reg_zero]; done)

theorem run_hpk (state : State) (k : Nat) (hk : 2 * k + 2 ≤ 508) (hk' : k < 128)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3210))
    (r9 : state.getReg .x9 = dAddr (2 * k)) (r8 : state.getReg .x8 = pAddr k) :
    Runs Program.image state (hpkEnd state) 11 11 := by
  apply run_path hpkInstructions [3210,3211,3212,3213,3214,3215,3216,3217,3218,3219,3220] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [hpkInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    all_goals try rfl
    · refine load_valid _ _ _ _ 281 (16 + 8 * (2 * k)) (by decide) (by omega) (by omega) ?_
      simp [hpkInstructions, r9, ext0', dAddr]
    · refine load_valid _ _ _ _ 281 (16 + 8 * (2 * k) + 8) (by decide) (by omega) (by omega) ?_
      simp [hpkInstructions, execInstrBr, reg_pc, reg_set, r9, ext8', dAddr, wordAddress_add]
    · refine store_valid _ _ _ _ 280 (16 + 8 * k) (by decide) (by omega) (by omega) ?_
      simp [hpkInstructions, execInstrBr, reg_pc, reg_set, r8, ext0', pAddr]
  · intro i; fin_cases i <;> rfl

/-! ### Saving `x10` and the 64-bit inverse (3222..3232) -/

def hpinvInstructions : List Instr :=
  [.SD .x6 .x10 8, .ADDI .x10 .x8 0, .LD .x11 .x6 16, .MUL .x13 .x11 .x7, .SUB .x13 .x0 .x13,
   .ADDI .x13 .x13 2, .MUL .x7 .x7 .x13, .ADDI .x9 .x6 24, .ADDI .x6 .x6 1040, .ADDI .x4 .x0 0,
   .ADDI .x15 .x0 0]
def hpinvEnd (state : State) : State := hpinvInstructions.foldl execInstrBr state

theorem hpinvEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3222))
    (r6 : state.getReg .x6 = workSlot 280) :
    (hpinvEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3233) ∧
    (hpinvEnd state).getReg .x10 = state.getReg .x8 ∧
    (hpinvEnd state).getReg .x11 = state.getMem (pAddr 0) ∧
    (hpinvEnd state).getReg .x7 = state.getReg .x7 *
      (0#64 - state.getMem (pAddr 0) * state.getReg .x7 + 2#64) ∧
    (hpinvEnd state).getReg .x9 = pAddr 1 ∧
    (hpinvEnd state).getReg .x6 = qpAddr 0 ∧
    (hpinvEnd state).getReg .x4 = BitVec.ofNat 64 0 ∧
    (hpinvEnd state).getReg .x15 = BitVec.ofNat 64 0 ∧
    (∀ address, (hpinvEnd state).getMem address =
      if address = wordAddress (workSlot 280) 8 then state.getReg .x10 else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 →
      reg ≠ .x15 → (hpinvEnd state).getReg reg = state.getReg reg) := by
  have ne : wordAddress (workSlot 280) 16 ≠ wordAddress (workSlot 280) 8 :=
    wordAddress_ne 280 16 8 (by decide) (by decide) (by decide) (by decide)
  simp only [hpinvEnd, hpinvInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, reduceCtorEq,
    ↓reduceIte, pc, ext0, ext8, ext16, ext24, ext2h, ext1040h, BitVec.add_zero, reg_zero, r6]
  have e16 : workSlot 280 + 16#64 = wordAddress (workSlot 280) 16 := rfl
  have e8 : workSlot 280 + 8#64 = wordAddress (workSlot 280) 8 := rfl
  rw [e16, e8, if_neg ne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  all_goals try (simp only [pAddr, qpAddr, wordAddress, slot280]; bv_omega)
  all_goals try (intro reg h4 h6 h7 h9 h10 h11 h13 h15; cases reg <;> simp_all [reg_zero]; done)

theorem run_hpinv (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3222))
    (r6 : state.getReg .x6 = workSlot 280) :
    Runs Program.image state (hpinvEnd state) 11 17 := by
  have h := run_pathPriced hpinvInstructions
    [3222,3223,3224,3225,3226,3227,3228,3229,3230,3231,3232] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [hpinvInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine store_valid _ _ _ _ 280 8 (by decide) (by decide) (by decide) ?_
        simp [hpinvInstructions, r6, ext8', wordAddress]
      · rfl
      · refine load_valid _ _ _ _ 280 16 (by decide) (by decide) (by decide) ?_
        simp [hpinvInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r6, ext16', wordAddress]
      all_goals rfl)
  exact h

/-! ### Column head (3233..3236) -/

def hheadInstructions : List Instr :=
  [.ADDI .x12 .x0 0, .ADDI .x5 .x6 (BitVec.ofInt 12 (-8)), .LUI .x8 536, .ADDI .x8 .x8 24]
def hheadEnd (state : State) : State := hheadInstructions.foldl execInstrBr state

theorem hheadEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3233)) :
    (hheadEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3237) ∧
    (hheadEnd state).getReg .x12 = BitVec.ofNat 64 0 ∧
    (hheadEnd state).getReg .x5 = state.getReg .x6 + -8#64 ∧
    (hheadEnd state).getReg .x8 = pAddr 1 ∧
    (∀ address, (hheadEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x12 → (hheadEnd state).getReg reg = state.getReg reg) := by
  simp only [hheadEnd, hheadInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext24, extM8h,
    lui536, BitVec.add_zero, reg_zero]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  all_goals try (simp only [pAddr, wordAddress, slot280]; bv_omega)
  all_goals try (intro reg h5 h8 h12; cases reg <;> simp_all [reg_zero]; done)

theorem run_hhead (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3233)) :
    Runs Program.image state (hheadEnd state) 4 4 := by
  apply run_path hheadInstructions [3233,3234,3235,3236] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [hheadInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### One inner product (3238..3249) -/

def hinInstructions : List Instr :=
  [.LD .x13 .x5 0, .LD .x3 .x8 0, .MUL .x11 .x13 .x3, .MULHU .x13 .x13 .x3, .ADD .x4 .x4 .x11,
   .SLTU .x11 .x4 .x11, .ADD .x13 .x13 .x11, .ADD .x15 .x15 .x13, .SLTU .x13 .x15 .x13, .ADD .x12 .x12 .x13,
   .ADDI .x5 .x5 (BitVec.ofInt 12 (-8)), .ADDI .x8 .x8 8]
def hinEnd (state : State) : State := hinInstructions.foldl execInstrBr state

def hinA (state : State) : BitVec 64 := state.getMem (state.getReg .x5)
def hinB (state : State) : BitVec 64 := state.getMem (state.getReg .x8)
def hinC1 (state : State) : BitVec 64 :=
  if BitVec.ult (state.getReg .x4 + hinA state * hinB state) (hinA state * hinB state) then 1 else 0
def hinT (state : State) : BitVec 64 := rv64_mulhu (hinA state) (hinB state) + hinC1 state

theorem hinEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3238)) :
    (hinEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3250) ∧
    (hinEnd state).getReg .x4 = state.getReg .x4 + hinA state * hinB state ∧
    (hinEnd state).getReg .x15 = state.getReg .x15 + hinT state ∧
    (hinEnd state).getReg .x12 = state.getReg .x12 +
      (if BitVec.ult (state.getReg .x15 + hinT state) (hinT state) then (1 : BitVec 64) else 0) ∧
    (hinEnd state).getReg .x5 = state.getReg .x5 + -8#64 ∧
    (hinEnd state).getReg .x8 = state.getReg .x8 + 8#64 ∧
    (∀ address, (hinEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
      reg ≠ .x15 → (hinEnd state).getReg reg = state.getReg reg) := by
  simp only [hinEnd, hinInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext8, extM8h,
    BitVec.add_zero, reg_zero, hinA, hinB, hinC1, hinT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  all_goals try (intro reg h3 h4 h5 h8 h11 h12 h13 h15; cases reg <;> simp_all [reg_zero]; done)

theorem run_hin (state : State) (i j : Nat) (hi : i < 382) (hj : j < 128)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3238))
    (r5 : state.getReg .x5 = qpAddr i) (r8 : state.getReg .x8 = pAddr j) :
    Runs Program.image state (hinEnd state) 12 18 := by
  have h := run_pathPriced hinInstructions
    [3238,3239,3240,3241,3242,3243,3244,3245,3246,3247,3248,3249] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [hinInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ 280 (1040 + 8 * i) (by decide) (by omega) (by omega) ?_
        simp [hinInstructions, r5, ext0', qpAddr]
      · refine load_valid _ _ _ _ 280 (16 + 8 * j) (by decide) (by omega) (by omega) ?_
        simp [hinInstructions, execInstrBr, reg_pc, reg_set, r8, ext0', pAddr]
      all_goals rfl)
  exact h

/-! ### Column tail: the quotient word, its two limbs, and the next carry (3251..3272) -/

def ht1Instructions : List Instr :=
  [.LD .x13 .x14 0, .LD .x3 .x14 8, .SLLI .x3 .x3 32, .ADD .x13 .x13 .x3, .SLTU .x11 .x13 .x4,
   .SUB .x3 .x13 .x4, .MUL .x3 .x3 .x7, .SD .x6 .x3 0]
def ht2Instructions : List Instr :=
  [.SLLI .x13 .x3 32, .SRLI .x13 .x13 32, .SD .x14 .x13 0, .SRLI .x13 .x3 32, .SD .x14 .x13 8]
def ht3Instructions : List Instr :=
  [.LUI .x13 536, .LD .x13 .x13 16, .MULHU .x3 .x3 .x13, .ADD .x3 .x3 .x11, .ADD .x4 .x15 .x3,
   .SLTU .x3 .x4 .x3, .ADD .x15 .x12 .x3, .ADDI .x14 .x14 16, .ADDI .x6 .x6 8]
def ht1End (state : State) : State := ht1Instructions.foldl execInstrBr state
def ht2End (state : State) : State := ht2Instructions.foldl execInstrBr state
def ht3End (state : State) : State := ht3Instructions.foldl execInstrBr state
def htailEnd (state : State) : State := ht3End (ht2End (ht1End state))

/-- The numerator word `R_lo + R_hi · 2^32`. -/
def htR (state : State) : BitVec 64 :=
  state.getMem (state.getReg .x14) + state.getMem (state.getReg .x14 + 8#64) <<< (32 : BitVec 6).toNat
/-- The quotient word. -/
def htQ (state : State) : BitVec 64 := (htR state - state.getReg .x4) * state.getReg .x7
/-- `hi(q · D0) + borrow`. -/
def htH (state : State) (D0 : BitVec 64) : BitVec 64 :=
  rv64_mulhu (htQ state) D0 + (if BitVec.ult (htR state) (state.getReg .x4) then 1 else 0)

theorem ht1End_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3251)) :
    (ht1End state).pc = BitVec.ofNat 64 (4096 + 4 * 3259) ∧
    (ht1End state).getReg .x3 = htQ state ∧
    (ht1End state).getReg .x11 = (if BitVec.ult (htR state) (state.getReg .x4) then 1 else 0) ∧
    (∀ address, (ht1End state).getMem address =
      if address = state.getReg .x6 then htQ state else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x11 → reg ≠ .x13 → (ht1End state).getReg reg = state.getReg reg) := by
  simp only [ht1End, ht1Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, reduceCtorEq,
    ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, htR, htQ]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  all_goals try (intro reg h3 h11 h13; cases reg <;> simp_all [reg_zero]; done)

theorem ht2End_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3259)) :
    (ht2End state).pc = BitVec.ofNat 64 (4096 + 4 * 3264) ∧
    (∀ address, (ht2End state).getMem address =
      if address = state.getReg .x14 + 8#64 then state.getReg .x3 >>> (32 : BitVec 6).toNat
      else if address = state.getReg .x14 then
        state.getReg .x3 <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x13 → (ht2End state).getReg reg = state.getReg reg) := by
  simp only [ht2End, ht2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, reduceCtorEq,
    ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero]
  refine ⟨?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  all_goals try (intro reg h13; cases reg <;> simp_all [reg_zero]; done)

theorem ht3End_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3264)) :
    (ht3End state).pc = BitVec.ofNat 64 (4096 + 4 * 3273) ∧
    (ht3End state).getReg .x4 = state.getReg .x15 +
      (rv64_mulhu (state.getReg .x3) (state.getMem (pAddr 0)) + state.getReg .x11) ∧
    (ht3End state).getReg .x15 = state.getReg .x12 +
      (if BitVec.ult (state.getReg .x15 + (rv64_mulhu (state.getReg .x3) (state.getMem (pAddr 0)) +
          state.getReg .x11)) (rv64_mulhu (state.getReg .x3) (state.getMem (pAddr 0)) + state.getReg .x11)
        then (1 : BitVec 64) else 0) ∧
    (ht3End state).getReg .x14 = state.getReg .x14 + 16#64 ∧
    (ht3End state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (∀ address, (ht3End state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (ht3End state).getReg reg = state.getReg reg) := by
  have e16 : (0x218000#64 : BitVec 64) + 16#64 = pAddr 0 := by
    simp only [pAddr, wordAddress, slot280]
  simp only [ht3End, ht3Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq,
    ↓reduceIte, pc, ext16, ext8, lui536, BitVec.add_zero, reg_zero, e16]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  all_goals try (intro reg h3 h4 h6 h13 h14 h15; cases reg <;> simp_all [reg_zero]; done)

theorem htailEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3251))
    (n0 : state.getReg .x6 ≠ pAddr 0) (n1 : state.getReg .x14 ≠ pAddr 0)
    (n2 : state.getReg .x14 + 8#64 ≠ pAddr 0) :
    (htailEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3273) ∧
    (htailEnd state).getReg .x4 = state.getReg .x15 + htH state (state.getMem (pAddr 0)) ∧
    (htailEnd state).getReg .x15 = state.getReg .x12 +
      (if BitVec.ult (state.getReg .x15 + htH state (state.getMem (pAddr 0))) (htH state (state.getMem (pAddr 0)))
        then (1 : BitVec 64) else 0) ∧
    (htailEnd state).getReg .x14 = state.getReg .x14 + 16#64 ∧
    (htailEnd state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (∀ address, (htailEnd state).getMem address =
      if address = state.getReg .x14 + 8#64 then htQ state >>> (32 : BitVec 6).toNat
      else if address = state.getReg .x14 then htQ state <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat
      else if address = state.getReg .x6 then htQ state else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (htailEnd state).getReg reg = state.getReg reg) := by
  obtain ⟨p1, a3, a11, m1, k1⟩ := ht1End_fields state pc
  obtain ⟨p2, m2, k2⟩ := ht2End_fields (ht1End state) p1
  obtain ⟨p3, b4, b15, b14, b6, m3, k3⟩ := ht3End_fields (ht2End (ht1End state)) p2
  have r3 : (ht2End (ht1End state)).getReg .x3 = htQ state := by rw [k2 .x3 (by decide), a3]
  have r11 : (ht2End (ht1End state)).getReg .x11 = (if BitVec.ult (htR state) (state.getReg .x4) then 1 else 0) := by
    rw [k2 .x11 (by decide), a11]
  have rk : ∀ reg, reg ≠ .x3 → reg ≠ .x11 → reg ≠ .x13 → (ht2End (ht1End state)).getReg reg = state.getReg reg :=
    fun reg h3 h11 h13 => by rw [k2 reg h13, k1 reg h3 h11 h13]
  have d0 : (ht2End (ht1End state)).getMem (pAddr 0) = state.getMem (pAddr 0) := by
    rw [m2, k1 .x14 (by decide) (by decide) (by decide), if_neg (Ne.symm n2), if_neg (Ne.symm n1), m1,
      if_neg (Ne.symm n0)]
  have hH : rv64_mulhu ((ht2End (ht1End state)).getReg .x3) ((ht2End (ht1End state)).getMem (pAddr 0)) +
      (ht2End (ht1End state)).getReg .x11 = htH state (state.getMem (pAddr 0)) := by
    rw [r3, d0, r11]; rfl
  unfold htailEnd
  refine ⟨p3, ?_, ?_, ?_, ?_, fun address => ?_, ?_⟩
  · rw [b4, hH, rk .x15 (by decide) (by decide) (by decide)]
  · rw [b15, hH, rk .x15 (by decide) (by decide) (by decide), rk .x12 (by decide) (by decide) (by decide)]
  · rw [b14, rk .x14 (by decide) (by decide) (by decide)]
  · rw [b6, rk .x6 (by decide) (by decide) (by decide)]
  · rw [m3, m2, k1 .x14 (by decide) (by decide) (by decide), a3, m1]
  · intro reg h3 h4 h6 h11 h13 h14 h15
    rw [k3 reg h3 h4 h6 h13 h14 h15, rk reg h3 h11 h13]

theorem run_htail (state : State) (dest c k : Nat) (hd : dest < 280) (hc : 16 + 8 * (2 * c + 1) + 8 ≤ 4096)
    (hk : k < 382)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3251))
    (r14 : state.getReg .x14 = qAddr dest (2 * c)) (r6 : state.getReg .x6 = qpAddr k) :
    Runs Program.image state (htailEnd state) 22 28 := by
  have h1 : Runs Program.image state (ht1End state) 8 11 := by
    have h := run_pathPriced ht1Instructions [3251,3252,3253,3254,3255,3256,3257,3258] state rfl
      (by intro i; fin_cases i <;> rfl)
      (by intro i; fin_cases i <;>
        simp [ht1Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
      (by intro i; fin_cases i <;> decide)
      (by
        intro i; fin_cases i
        · refine load_valid _ _ _ _ dest (16 + 8 * (2 * c)) (by omega) (by omega) (by omega) ?_
          simp [ht1Instructions, r14, ext0', qAddr]
        · refine load_valid _ _ _ _ dest (16 + 8 * (2 * c) + 8) (by omega) (by omega) (by omega) ?_
          simp [ht1Instructions, execInstrBr, reg_set, r14, ext8', qAddr, wordAddress_add]
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · refine store_valid _ _ _ _ 280 (1040 + 8 * k) (by decide) (by omega) (by omega) ?_
          simp [ht1Instructions, execInstrBr, reg_pc, reg_set, r6, ext0', qpAddr])
    exact h
  obtain ⟨p1, _, _, _, k1⟩ := ht1End_fields state pc
  have r14' : (ht1End state).getReg .x14 = qAddr dest (2 * c) := by
    rw [k1 .x14 (by decide) (by decide) (by decide), r14]
  have h2 : Runs Program.image (ht1End state) (ht2End (ht1End state)) 5 5 := by
    apply run_path ht2Instructions [3259,3260,3261,3262,3263] (ht1End state) rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;>
        simp [ht2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, p1] <;> bv_omega
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      all_goals try rfl
      · refine store_valid _ _ _ _ dest (16 + 8 * (2 * c)) (by omega) (by omega) (by omega) ?_
        simp [ht2Instructions, execInstrBr, reg_set, r14', ext0', qAddr]
      · refine store_valid _ _ _ _ dest (16 + 8 * (2 * c) + 8) (by omega) (by omega) (by omega) ?_
        simp [ht2Instructions, execInstrBr, reg_set, reg_setMem, r14', ext8', qAddr, wordAddress_add]
    · intro i; fin_cases i <;> rfl
  obtain ⟨p2, _, _⟩ := ht2End_fields (ht1End state) p1
  have h3 : Runs Program.image (ht2End (ht1End state)) (ht3End (ht2End (ht1End state))) 9 12 := by
    have h := run_pathPriced ht3Instructions [3264,3265,3266,3267,3268,3269,3270,3271,3272]
      (ht2End (ht1End state)) rfl
      (by intro i; fin_cases i <;> rfl)
      (by intro i; fin_cases i <;>
        simp [ht3Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, p2] <;> bv_omega)
      (by intro i; fin_cases i <;> decide)
      (by
        intro i; fin_cases i
        · rfl
        · refine load_valid _ _ _ _ 280 16 (by decide) (by decide) (by decide) ?_
          simp [ht3Instructions, execInstrBr, reg_set, ext16', lui536, wordAddress, slot280]
        all_goals rfl)
    exact h
  exact (h1.thenDo h2).thenDo h3

/-! ### Exit (3276..3281) -/

def hexitInstructions : List Instr :=
  [.ADD .x14 .x1 .x0, .LUI .x13 536, .LD .x1 .x13 0, .LD .x10 .x13 8, .ADDI .x3 .x0 (BitVec.ofInt 12 (-1)),
   .SRLI .x3 .x3 32]
def hexitEnd (state : State) : State := hexitInstructions.foldl execInstrBr state

theorem hexitEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3276)) :
    (hexitEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3282) ∧
    (hexitEnd state).getReg .x14 = state.getReg .x1 ∧
    (hexitEnd state).getReg .x1 = state.getMem (workSlot 280) ∧
    (hexitEnd state).getReg .x10 = state.getMem (wordAddress (workSlot 280) 8) ∧
    (hexitEnd state).getReg .x3 = mask32 ∧
    (∀ address, (hexitEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 →
      (hexitEnd state).getReg reg = state.getReg reg) := by
  simp only [hexitEnd, hexitInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext8, extM1h, lui536,
    BitVec.add_zero, reg_zero, slot280]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  all_goals try (intro reg h1 h3 h10 h13 h14; cases reg <;> simp_all [reg_zero]; done)

theorem run_hexit (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3276)) :
    Runs Program.image state (hexitEnd state) 6 6 := by
  have h := run_pathPriced hexitInstructions [3276,3277,3278,3279,3280,3281] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [hexitInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · rfl
      · refine load_valid _ _ _ _ 280 0 (by decide) (by decide) (by decide) ?_
        simp [hexitInstructions, execInstrBr, reg_pc, reg_set, ext0', lui536, wordAddress, slot280]
      · refine load_valid _ _ _ _ 280 8 (by decide) (by decide) (by decide) ?_
        simp [hexitInstructions, execInstrBr, reg_pc, reg_set, ext8', lui536, wordAddress, slot280]
      all_goals rfl)
  exact h

end HermiteSVP.RiscvCandidate.ExactDiv
