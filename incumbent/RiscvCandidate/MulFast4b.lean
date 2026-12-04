import RiscvCandidate.MulFastBits

/-!
Fourth `mul64` fast path, product block 2679..2716: six `MUL`/`MULHU` pairs and the column
carry chain, with the digit identity `hex_words`.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

/-! ### Products (2679..2716) -/

def dtArithInstructions : List Instr :=
  [.SD .x10 .x15 0,
   .MUL .x11 .x5 .x7,
   .MULHU .x13 .x5 .x7, .MUL .x12 .x5 .x8, .ADD .x13 .x13 .x12, .SLTU .x14 .x13 .x12,
   .MUL .x12 .x6 .x7, .ADD .x13 .x13 .x12, .SLTU .x12 .x13 .x12, .ADD .x14 .x14 .x12,
   .MULHU .x12 .x5 .x8, .ADD .x14 .x14 .x12, .SLTU .x15 .x14 .x12,
   .MULHU .x12 .x6 .x7, .ADD .x14 .x14 .x12, .SLTU .x12 .x14 .x12, .ADD .x15 .x15 .x12,
   .MUL .x12 .x5 .x9, .ADD .x14 .x14 .x12, .SLTU .x12 .x14 .x12, .ADD .x15 .x15 .x12,
   .MUL .x12 .x6 .x8, .ADD .x14 .x14 .x12, .SLTU .x12 .x14 .x12, .ADD .x15 .x15 .x12,
   .MULHU .x12 .x5 .x9, .ADD .x15 .x15 .x12, .SLTU .x3 .x15 .x12,
   .MULHU .x12 .x6 .x8, .ADD .x15 .x15 .x12, .SLTU .x12 .x15 .x12, .ADD .x3 .x3 .x12,
   .MUL .x12 .x6 .x9, .ADD .x15 .x15 .x12, .SLTU .x12 .x15 .x12, .ADD .x3 .x3 .x12,
   .MULHU .x12 .x6 .x9, .ADD .x3 .x3 .x12]
def dtArithEnd (state : State) : State := dtArithInstructions.foldl execInstrBr state

theorem dtArithCycles : pathCycles dtArithInstructions = 74 := by decide

/-- The five result words, as the machine forms them. -/
def dtS (a0 b0 b1 : BitVec 64) : BitVec 64 := rv64_mulhu a0 b0 + a0 * b1
def dtW1 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := dtS a0 b0 b1 + a1 * b0
def dtC1 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 :=
  bit ((dtS a0 b0 b1).ult (a0 * b1)) + bit ((dtW1 a0 a1 b0 b1).ult (a1 * b0))
def dtU1 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := dtC1 a0 a1 b0 b1 + rv64_mulhu a0 b1
def dtU2 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := dtU1 a0 a1 b0 b1 + rv64_mulhu a1 b0
def dtU3 (a0 a1 b0 b1 b2 : BitVec 64) : BitVec 64 := dtU2 a0 a1 b0 b1 + a0 * b2
def dtW2 (a0 a1 b0 b1 b2 : BitVec 64) : BitVec 64 := dtU3 a0 a1 b0 b1 b2 + a1 * b1
def dtC2 (a0 a1 b0 b1 b2 : BitVec 64) : BitVec 64 :=
  ((bit ((dtU1 a0 a1 b0 b1).ult (rv64_mulhu a0 b1)) + bit ((dtU2 a0 a1 b0 b1).ult (rv64_mulhu a1 b0))) +
    bit ((dtU3 a0 a1 b0 b1 b2).ult (a0 * b2))) + bit ((dtW2 a0 a1 b0 b1 b2).ult (a1 * b1))
def dtV1 (a0 a1 b0 b1 b2 : BitVec 64) : BitVec 64 := dtC2 a0 a1 b0 b1 b2 + rv64_mulhu a0 b2
def dtV2 (a0 a1 b0 b1 b2 : BitVec 64) : BitVec 64 := dtV1 a0 a1 b0 b1 b2 + rv64_mulhu a1 b1
def dtW3 (a0 a1 b0 b1 b2 : BitVec 64) : BitVec 64 := dtV2 a0 a1 b0 b1 b2 + a1 * b2
def dtW4 (a0 a1 b0 b1 b2 : BitVec 64) : BitVec 64 :=
  ((bit ((dtV1 a0 a1 b0 b1 b2).ult (rv64_mulhu a0 b2)) + bit ((dtV2 a0 a1 b0 b1 b2).ult (rv64_mulhu a1 b1))) +
    bit ((dtW3 a0 a1 b0 b1 b2).ult (a1 * b2))) + rv64_mulhu a1 b2

set_option maxRecDepth 100000 in
theorem dtArithEnd_fields (state : State) (D a0 a1 b0 b1 b2 : BitVec 64) (r10 : state.getReg .x10 = D)
    (r5 : state.getReg .x5 = a0) (r6 : state.getReg .x6 = a1) (r7 : state.getReg .x7 = b0)
    (r8 : state.getReg .x8 = b1) (r9 : state.getReg .x9 = b2) :
    (dtArithEnd state).getReg .x11 = a0 * b0 ∧
    (dtArithEnd state).getReg .x13 = dtW1 a0 a1 b0 b1 ∧
    (dtArithEnd state).getReg .x14 = dtW2 a0 a1 b0 b1 b2 ∧
    (dtArithEnd state).getReg .x15 = dtW3 a0 a1 b0 b1 b2 ∧
    (dtArithEnd state).getReg .x3 = dtW4 a0 a1 b0 b1 b2 ∧
    (dtArithEnd state).getReg .x10 = D ∧ (dtArithEnd state).getReg .x1 = state.getReg .x1 ∧
    (dtArithEnd state).pc = state.pc + 152#64 ∧
    (∀ address, (dtArithEnd state).getMem address =
      if address = D then state.getReg .x15 else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (dtArithEnd state).getReg reg = state.getReg reg) := by
  simp only [dtArithEnd, dtArithInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, BitVec.add_zero, reg_zero, r10, r5, r6, r7, r8, r9, and_true, true_and]
  and_intros
  all_goals try (unfold dtW4 dtW3 dtV2 dtV1 dtC2 dtW2 dtU3 dtU2 dtU1 dtC1 dtW1 dtS bit; with_reducible rfl)
  all_goals try (unfold dtW3 dtV2 dtV1 dtC2 dtW2 dtU3 dtU2 dtU1 dtC1 dtW1 dtS bit; with_reducible rfl)
  all_goals try (unfold dtW2 dtU3 dtU2 dtU1 dtC1 dtW1 dtS bit; with_reducible rfl)
  all_goals try (unfold dtW1 dtS; with_reducible rfl)
  all_goals try (intro _; trivial)
  · bv_omega
  · intro reg h3 h11 h12 h13 h14 h15
    by_cases h0 : reg = .x0
    · rw [if_pos h0, h0, reg_zero]; rfl
    · simp only [h0, h3, h11, h12, h13, h14, h15, ↓reduceIte]

theorem add_carry (z x y : BitVec 64) (hz : z = x + y) :
    z.toNat + 2 ^ 64 * (bit (z.ult y)).toNat = x.toNat + y.toNat := by
  subst hz
  have := carry_bit x y
  rw [BitVec.toNat_add] at *
  omega

theorem bits_add (x y : BitVec 64) (hx : x.toNat ≤ 3) (hy : y.toNat ≤ 1) : (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; omega

theorem digits5 (P w0 w1 w2 w3 w4 : Nat) (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64) (h2 : w2 < 2 ^ 64)
    (h3 : w3 < 2 ^ 64) (e : P = w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 + 2 ^ 256 * w4) :
    w0 = P % 2 ^ 64 ∧ w1 = P / 2 ^ 64 % 2 ^ 64 ∧ w2 = P / 2 ^ 128 % 2 ^ 64 ∧ w3 = P / 2 ^ 192 % 2 ^ 64 ∧
      w4 = P / 2 ^ 256 := by
  subst e; omega

theorem hex_words (a0 a1 b0 b1 b2 : BitVec 64) (X00 X01 X02 X10 X11 X12 : Nat)
    (b00 : X00 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1)) (b01 : X01 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (b02 : X02 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (b10 : X10 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1)) (b11 : X11 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (b12 : X12 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (l00 : (a0 * b0).toNat = X00 % 2 ^ 64) (h00 : (rv64_mulhu a0 b0).toNat = X00 / 2 ^ 64)
    (l01 : (a0 * b1).toNat = X01 % 2 ^ 64) (h01 : (rv64_mulhu a0 b1).toNat = X01 / 2 ^ 64)
    (l02 : (a0 * b2).toNat = X02 % 2 ^ 64) (h02 : (rv64_mulhu a0 b2).toNat = X02 / 2 ^ 64)
    (l10 : (a1 * b0).toNat = X10 % 2 ^ 64) (h10 : (rv64_mulhu a1 b0).toNat = X10 / 2 ^ 64)
    (l11 : (a1 * b1).toNat = X11 % 2 ^ 64) (h11 : (rv64_mulhu a1 b1).toNat = X11 / 2 ^ 64)
    (l12 : (a1 * b2).toNat = X12 % 2 ^ 64) (h12 : (rv64_mulhu a1 b2).toNat = X12 / 2 ^ 64) :
    (a0 * b0).toNat = (X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * (X02 + X11) + 2 ^ 192 * X12) % 2 ^ 64 ∧
    (dtW1 a0 a1 b0 b1).toNat =
      (X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * (X02 + X11) + 2 ^ 192 * X12) / 2 ^ 64 % 2 ^ 64 ∧
    (dtW2 a0 a1 b0 b1 b2).toNat =
      (X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * (X02 + X11) + 2 ^ 192 * X12) / 2 ^ 128 % 2 ^ 64 ∧
    (dtW3 a0 a1 b0 b1 b2).toNat =
      (X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * (X02 + X11) + 2 ^ 192 * X12) / 2 ^ 192 % 2 ^ 64 ∧
    (dtW4 a0 a1 b0 b1 b2).toNat =
      (X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * (X02 + X11) + 2 ^ 192 * X12) / 2 ^ 256 := by
  -- column identities, each a small linear fact
  have e1 := add_carry (dtS a0 b0 b1) (rv64_mulhu a0 b0) (a0 * b1) rfl
  have e2 := add_carry (dtW1 a0 a1 b0 b1) (dtS a0 b0 b1) (a1 * b0) rfl
  have c1 : (dtC1 a0 a1 b0 b1).toNat = _ := bits_add (bit ((dtS a0 b0 b1).ult (a0 * b1)))
    (bit ((dtW1 a0 a1 b0 b1).ult (a1 * b0)))
    (by have := bit_le ((dtS a0 b0 b1).ult (a0 * b1)); omega) (bit_le _)
  have e3 := add_carry (dtU1 a0 a1 b0 b1) (dtC1 a0 a1 b0 b1) (rv64_mulhu a0 b1) rfl
  have e4 := add_carry (dtU2 a0 a1 b0 b1) (dtU1 a0 a1 b0 b1) (rv64_mulhu a1 b0) rfl
  have e5 := add_carry (dtU3 a0 a1 b0 b1 b2) (dtU2 a0 a1 b0 b1) (a0 * b2) rfl
  have e6 := add_carry (dtW2 a0 a1 b0 b1 b2) (dtU3 a0 a1 b0 b1 b2) (a1 * b1) rfl
  have k1 := bit_le ((dtU1 a0 a1 b0 b1).ult (rv64_mulhu a0 b1))
  have k2 := bit_le ((dtU2 a0 a1 b0 b1).ult (rv64_mulhu a1 b0))
  have k3 := bit_le ((dtU3 a0 a1 b0 b1 b2).ult (a0 * b2))
  have k4 := bit_le ((dtW2 a0 a1 b0 b1 b2).ult (a1 * b1))
  have c2a := bits_add (bit ((dtU1 a0 a1 b0 b1).ult (rv64_mulhu a0 b1)))
    (bit ((dtU2 a0 a1 b0 b1).ult (rv64_mulhu a1 b0))) (by omega) k2
  have c2b := bits_add (bit ((dtU1 a0 a1 b0 b1).ult (rv64_mulhu a0 b1)) +
    bit ((dtU2 a0 a1 b0 b1).ult (rv64_mulhu a1 b0))) (bit ((dtU3 a0 a1 b0 b1 b2).ult (a0 * b2))) (by omega) k3
  have c2 : (dtC2 a0 a1 b0 b1 b2).toNat = _ := bits_add ((bit ((dtU1 a0 a1 b0 b1).ult (rv64_mulhu a0 b1)) +
    bit ((dtU2 a0 a1 b0 b1).ult (rv64_mulhu a1 b0))) + bit ((dtU3 a0 a1 b0 b1 b2).ult (a0 * b2)))
    (bit ((dtW2 a0 a1 b0 b1 b2).ult (a1 * b1))) (by omega) k4
  have e7 := add_carry (dtV1 a0 a1 b0 b1 b2) (dtC2 a0 a1 b0 b1 b2) (rv64_mulhu a0 b2) rfl
  have e8 := add_carry (dtV2 a0 a1 b0 b1 b2) (dtV1 a0 a1 b0 b1 b2) (rv64_mulhu a1 b1) rfl
  have e9 := add_carry (dtW3 a0 a1 b0 b1 b2) (dtV2 a0 a1 b0 b1 b2) (a1 * b2) rfl
  have j2 := bit_le ((dtV2 a0 a1 b0 b1 b2).ult (rv64_mulhu a1 b1))
  have j3 := bit_le ((dtW3 a0 a1 b0 b1 b2).ult (a1 * b2))
  have c3a := bits_add (bit ((dtV1 a0 a1 b0 b1 b2).ult (rv64_mulhu a0 b2)))
    (bit ((dtV2 a0 a1 b0 b1 b2).ult (rv64_mulhu a1 b1))) (by have := bit_le ((dtV1 a0 a1 b0 b1 b2).ult (rv64_mulhu a0 b2)); omega) j2
  have c3 := bits_add (bit ((dtV1 a0 a1 b0 b1 b2).ult (rv64_mulhu a0 b2)) +
    bit ((dtV2 a0 a1 b0 b1 b2).ult (rv64_mulhu a1 b1))) (bit ((dtW3 a0 a1 b0 b1 b2).ult (a1 * b2))) (by omega) j3
  have e10 : (dtW4 a0 a1 b0 b1 b2).toNat =
      (((bit ((dtV1 a0 a1 b0 b1 b2).ult (rv64_mulhu a0 b2)) + bit ((dtV2 a0 a1 b0 b1 b2).ult (rv64_mulhu a1 b1))) +
        bit ((dtW3 a0 a1 b0 b1 b2).ult (a1 * b2))).toNat + (rv64_mulhu a1 b2).toNat) % 2 ^ 64 := by
    unfold dtW4; rw [BitVec.toNat_add]
  have key : (a0 * b0).toNat + 2 ^ 64 * (dtW1 a0 a1 b0 b1).toNat + 2 ^ 128 * (dtW2 a0 a1 b0 b1 b2).toNat +
      2 ^ 192 * (dtW3 a0 a1 b0 b1 b2).toNat + 2 ^ 256 * (dtW4 a0 a1 b0 b1 b2).toNat =
      X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * (X02 + X11) + 2 ^ 192 * X12 := by
    rw [l00] at *; rw [h00, l01] at e1; rw [l10] at e2; rw [h01] at e3; rw [h10] at e4; rw [l02] at e5
    rw [l11] at e6; rw [h02] at e7; rw [h11] at e8; rw [l12] at e9; rw [h12] at e10
    omega
  exact digits5 _ _ _ _ _ _ (a0 * b0).isLt (dtW1 a0 a1 b0 b1).isLt (dtW2 a0 a1 b0 b1 b2).isLt
    (dtW3 a0 a1 b0 b1 b2).isLt key.symm


set_option maxRecDepth 100000 in
theorem run_dtArith (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2679)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (dtArithEnd state) 38 74 := by
  have h := run_pathPriced dtArithInstructions
    [2679,2680,2681,2682,2683,2684,2685,2686,2687,2688,2689,2690,2691,2692,2693,2694,2695,2696,2697,2698,
     2699,2700,2701,2702,2703,2704,2705,2706,2707,2708,2709,2710,2711,2712,2713,2714,2715,2716] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [dtArithInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem, pc] <;>
        bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by simp [dtArithInstructions, r10, ext0', wordAddress])
      all_goals rfl)
  rwa [dtArithCycles] at h

end HermiteSVP.RiscvCandidate.MulWide
