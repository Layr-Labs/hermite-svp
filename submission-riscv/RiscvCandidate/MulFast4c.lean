import RiscvCandidate.MulFastBits

/-!
Fourth `mul64` fast path, store tail 2717..2755: the ten 32-bit limbs of the 320-bit product
and the branch-free length 5..10 (`hexDigits`).
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

/-! ### Stores and length (2717..2755) -/

def tailTInstructions : List Instr :=
  [.ADDI .x5 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x5 .x5 32,
   .AND .x4 .x11 .x5, .SD .x10 .x4 16, .SRLI .x4 .x11 32, .SD .x10 .x4 24,
   .AND .x4 .x13 .x5, .SD .x10 .x4 32, .SRLI .x4 .x13 32, .SD .x10 .x4 40,
   .AND .x4 .x14 .x5, .SD .x10 .x4 48, .SRLI .x4 .x14 32, .SD .x10 .x4 56,
   .AND .x4 .x15 .x5, .SD .x10 .x4 64, .SRLI .x4 .x15 32, .SD .x10 .x4 72,
   .AND .x4 .x3 .x5, .SD .x10 .x4 80, .SRLI .x6 .x3 32, .SD .x10 .x6 88,
   .OR .x7 .x15 .x3, .SRLI .x4 .x14 32, .OR .x4 .x4 .x7, .SLTU .x4 .x0 .x4,
   .SLTU .x7 .x0 .x7,
   .SRLI .x8 .x15 32, .OR .x8 .x8 .x3, .SLTU .x8 .x0 .x8,
   .SLTU .x9 .x0 .x3, .SLTU .x6 .x0 .x6,
   .ADD .x4 .x4 .x7, .ADD .x4 .x4 .x8, .ADD .x4 .x4 .x9, .ADD .x4 .x4 .x6, .ADDI .x4 .x4 5,
   .SD .x10 .x4 8, .JALR .x0 .x1 0]
def tailTEnd (state : State) : State := tailTInstructions.foldl execInstrBr state

theorem tailTCycles : pathCycles tailTInstructions = 39 := by decide

theorem ext80g : signExtend12 (80 : BitVec 12) = 80#64 := by decide
theorem ext88g : signExtend12 (88 : BitVec 12) = 88#64 := by decide

/-- Limb count of a value in `[2^128, 2^320)`, from its top three words. -/
def hexLen (Q : Nat) : Nat :=
  5 + (if 2 ^ 32 ≤ Q then 1 else 0) + (if 2 ^ 64 ≤ Q then 1 else 0) + (if 2 ^ 96 ≤ Q then 1 else 0) +
    (if 2 ^ 128 ≤ Q then 1 else 0) + (if 2 ^ 160 ≤ Q then 1 else 0)

theorem ind_word (x : BitVec 64) (c : Prop) [Decidable c] (h : 0 < x.toNat ↔ c) :
    (if (0#64).ult x = true then (1 : BitVec 64) else 0).toNat = if c then 1 else 0 := by
  by_cases hc : c
  · rw [if_pos hc, if_pos (by simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]; exact h.mpr hc)]; rfl
  · rw [if_neg hc, if_neg (by simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]; exact fun h' => hc (h.mp h'))]; rfl

/-- The five `sltu` tests of the tail add up to `hexLen`. -/
theorem hlen_word (w2 w3 w4 : BitVec 64) (Q : Nat) (hQ : Q < 2 ^ 192)
    (h2 : w2.toNat = Q % 2 ^ 64) (h3 : w3.toNat = Q / 2 ^ 64 % 2 ^ 64) (h4 : w4.toNat = Q / 2 ^ 128) :
    ((((if (0#64).ult (w2 >>> (32 : BitVec 6).toNat ||| (w3 ||| w4)) = true then (1 : BitVec 64) else 0) +
        if (0#64).ult (w3 ||| w4) = true then (1 : BitVec 64) else 0) +
        if (0#64).ult (w3 >>> (32 : BitVec 6).toNat ||| w4) = true then (1 : BitVec 64) else 0) +
        if (0#64).ult w4 = true then (1 : BitVec 64) else 0) +
      (if (0#64).ult (w4 >>> (32 : BitVec 6).toNat) = true then (1 : BitVec 64) else 0) + 5#64 =
      BitVec.ofNat 64 (hexLen Q) := by
  have e1 := ind_word (w2 >>> (32 : BitVec 6).toNat ||| (w3 ||| w4)) (2 ^ 32 ≤ Q) (by
    simp only [BitVec.toNat_or, BitVec.toNat_ushiftRight, h2, h3, h4, fpos_or, Nat.shiftRight_eq_div_pow,
      show (32 : BitVec 6).toNat = 32 from rfl]; omega)
  have e2 := ind_word (w3 ||| w4) (2 ^ 64 ≤ Q) (by
    simp only [BitVec.toNat_or, h3, h4, fpos_or]; omega)
  have e3 := ind_word (w3 >>> (32 : BitVec 6).toNat ||| w4) (2 ^ 96 ≤ Q) (by
    simp only [BitVec.toNat_or, BitVec.toNat_ushiftRight, h3, h4, fpos_or, Nat.shiftRight_eq_div_pow,
      show (32 : BitVec 6).toNat = 32 from rfl]; omega)
  have e4 := ind_word w4 (2 ^ 128 ≤ Q) (by rw [h4]; omega)
  have e5 := ind_word (w4 >>> (32 : BitVec 6).toNat) (2 ^ 160 ≤ Q) (by
    simp only [BitVec.toNat_ushiftRight, h4, Nat.shiftRight_eq_div_pow,
      show (32 : BitVec 6).toNat = 32 from rfl]; omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, e1, e2, e3, e4, e5, BitVec.toNat_ofNat]
  unfold hexLen
  generalize (if 2 ^ 32 ≤ Q then 1 else 0) = a1 at *
  split_ifs <;> omega

def hexDigits (P : Nat) : List Nat :=
  if P < 2 ^ 160 then
    [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32]
  else if P < 2 ^ 192 then
    [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32, P / 2 ^ 160 % 2 ^ 32]
  else if P < 2 ^ 224 then
    [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32, P / 2 ^ 160 % 2 ^ 32, P / 2 ^ 192 % 2 ^ 32]
  else if P < 2 ^ 256 then
    [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32, P / 2 ^ 160 % 2 ^ 32, P / 2 ^ 192 % 2 ^ 32, P / 2 ^ 224 % 2 ^ 32]
  else if P < 2 ^ 288 then
    [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32, P / 2 ^ 160 % 2 ^ 32, P / 2 ^ 192 % 2 ^ 32, P / 2 ^ 224 % 2 ^ 32, P / 2 ^ 256 % 2 ^ 32]
  else
    [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32, P / 2 ^ 160 % 2 ^ 32, P / 2 ^ 192 % 2 ^ 32, P / 2 ^ 224 % 2 ^ 32, P / 2 ^ 256 % 2 ^ 32, P / 2 ^ 288 % 2 ^ 32]

theorem hexDigits_length (P : Nat) : (hexDigits P).length = hexLen (P / 2 ^ 128) := by
  unfold hexDigits hexLen
  split_ifs <;> simp <;> omega

theorem hexDigits_get (P : Nat) (i : Nat) (hi : i < (hexDigits P).length) :
    (hexDigits P)[i] = P / 2 ^ (32 * i) % 2 ^ 32 := by
  unfold hexDigits at hi ⊢
  split_ifs at hi ⊢ <;> simp at hi <;> interval_cases i <;> simp

theorem hexDigits_valid (P : Nat) : ValidLimbs (hexDigits P) := by
  unfold ValidLimbs
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [hexDigits_get P i hi]
  unfold limbBase; omega

theorem hexDigits_value (P : Nat) (hP : P < 2 ^ 320) : limbValue (hexDigits P) = P := by
  unfold hexDigits
  split_ifs <;> simp [limbValue, limbBase] <;> omega

theorem hexDigits_last (P : Nat) (hP : P < 2 ^ 320) (big : 2 ^ 128 ≤ P) : (hexDigits P).getLast! ≠ 0 := by
  unfold hexDigits
  split_ifs <;> simp <;> omega

theorem hexDigits_ne (P : Nat) : hexDigits P ≠ [] := by
  unfold hexDigits; split_ifs <;> simp

theorem hex_length_le (A B l r : Nat) (hl : 1 ≤ l) (hl2 : l ≤ 4) (hr : 5 ≤ r) (hr2 : r ≤ 6)
    (hA : A < 2 ^ (32 * l)) (hB : B < 2 ^ (32 * r)) (big : 2 ^ 128 ≤ A * B) :
    hexLen (A * B / 2 ^ 128) ≤ l + r := by
  have hP : A * B < 2 ^ (32 * (l + r)) := by
    rw [show 32 * (l + r) = 32 * l + 32 * r by ring, pow_add]; exact Nat.mul_lt_mul'' hA hB
  unfold hexLen
  interval_cases l <;> interval_cases r <;> norm_num at hP ⊢ <;> split_ifs <;> omega

set_option maxRecDepth 100000 in
theorem tailTEnd_fields (state : State) (D w0 w1 w2 w3 w4 : BitVec 64) (P : Nat) (hP : P < 2 ^ 320)
    (hw0 : w0.toNat = P % 2 ^ 64) (hw1 : w1.toNat = P / 2 ^ 64 % 2 ^ 64)
    (hw2 : w2.toNat = P / 2 ^ 128 % 2 ^ 64) (hw3 : w3.toNat = P / 2 ^ 192 % 2 ^ 64)
    (hw4 : w4.toNat = P / 2 ^ 256)
    (r11 : state.getReg .x11 = w0) (r13 : state.getReg .x13 = w1) (r14 : state.getReg .x14 = w2)
    (r15 : state.getReg .x15 = w3) (r3 : state.getReg .x3 = w4) (r10 : state.getReg .x10 = D) :
    (tailTEnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (tailTEnd state).getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (hexLen (P / 2 ^ 128))
      else if address = D + 88#64 then BitVec.ofNat 64 (P / 2 ^ 256 / 2 ^ 32)
      else if address = D + 80#64 then BitVec.ofNat 64 (P / 2 ^ 256 % 2 ^ 32)
      else if address = D + 72#64 then BitVec.ofNat 64 (P / 2 ^ 192 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 64#64 then BitVec.ofNat 64 (P / 2 ^ 192 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 56#64 then BitVec.ofNat 64 (P / 2 ^ 128 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 48#64 then BitVec.ofNat 64 (P / 2 ^ 128 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 40#64 then BitVec.ofNat 64 (P / 2 ^ 64 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 (P / 2 ^ 64 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 (P % 2 ^ 64 / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 (P % 2 ^ 64 % 2 ^ 32)
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      (tailTEnd state).getReg reg = state.getReg reg) := by
  have len := hlen_word w2 w3 w4 (P / 2 ^ 128) (by omega) (by rw [hw2])
    (by rw [hw3, Nat.div_div_eq_div_mul]; norm_num) (by rw [hw4, Nat.div_div_eq_div_mul]; norm_num)
  simp only [tailTEnd, tailTInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext8, ext16, ext24f, ext32f, ext40f, ext48g, ext56g, ext64g, ext72g, ext80g,
    ext88g, ext5g, BitVec.add_zero, reg_zero, r11, r13, r14, r15, r3, r10]
  refine ⟨by first | trivial | rfl, fun address => ?_, ?_⟩
  · rw [len]
    simp only [show (0#64 + signExtend12 (BitVec.ofInt 12 (-1))) >>> (32 : BitVec 6).toNat =
      BitVec.ofNat 64 (2 ^ 32 - 1) from fmask_const, fand_mask, fshr32, hw0, hw1, hw2, hw3, hw4]
  · intro reg h4 h5 h6 h7 h8 h9; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_tailT (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2717)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (tailTEnd state) 39 39 := by
  have h := run_pathPriced tailTInstructions
    [2717,2718,2719,2720,2721,2722,2723,2724,2725,2726,2727,2728,2729,2730,2731,2732,2733,2734,2735,2736,
     2737,2738,2739,2740,2741,2742,2743,2744,2745,2746,2747,2748,2749,2750,2751,2752,2753,2754,2755] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [tailTInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem, pc] <;>
        bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals try rfl
      · exact store_ok _ _ _ _ D 16 sD (by decide) (by decide) (by
          simp [tailTInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext16', wordAddress])
      · exact store_ok _ _ _ _ D 24 sD (by decide) (by decide) (by
          simp [tailTInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext24f', wordAddress])
      · exact store_ok _ _ _ _ D 32 sD (by decide) (by decide) (by
          simp [tailTInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext32f', wordAddress])
      · exact store_ok _ _ _ _ D 40 sD (by decide) (by decide) (by
          simp [tailTInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext40f', wordAddress])
      · exact store_ok _ _ _ _ D 48 sD (by decide) (by decide) (by
          simp [tailTInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 48#12 = 48#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 56 sD (by decide) (by decide) (by
          simp [tailTInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 56#12 = 56#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 64 sD (by decide) (by decide) (by
          simp [tailTInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 64#12 = 64#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 72 sD (by decide) (by decide) (by
          simp [tailTInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 72#12 = 72#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 80 sD (by decide) (by decide) (by
          simp [tailTInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 80#12 = 80#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 88 sD (by decide) (by decide) (by
          simp [tailTInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 88#12 = 88#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
          simp [tailTInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext8', wordAddress]))
  rwa [tailTCycles] at h
end HermiteSVP.RiscvCandidate.MulWide
