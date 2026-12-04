import RiscvCandidate.MulFast

/-!
Small word facts shared by the `mul64` fast paths (`MulFast2` .. `MulFast4`): sign-extended
offsets, length masks, the `sltu` carry bit and its value.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

theorem fmask4_eq (L : Nat) (hL : L < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 L) (signExtend12 4) then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = if L < 4 then 0#64 else BitVec.allOnes 64 := by
  rw [show signExtend12 (4 : BitVec 12) = BitVec.ofNat 64 4 by decide, fult_ofNat _ _ hL (by norm_num),
    show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 by decide]
  by_cases h : L < 4
  · simp only [h, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide

theorem ext32g : signExtend12 (32 : BitVec 12) = 32#64 := by decide

theorem ext40g : signExtend12 (40 : BitVec 12) = 40#64 := by decide

theorem ext48g : signExtend12 (48 : BitVec 12) = 48#64 := by decide

theorem ext56g : signExtend12 (56 : BitVec 12) = 56#64 := by decide

def bit (c : Bool) : BitVec 64 := if c then 1 else 0

theorem carry_bit (x y : BitVec 64) :
    (bit ((x + y).ult y)).toNat = (x.toNat + y.toNat) / 2 ^ 64 := by
  unfold bit
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  split_ifs with h <;> simp at h ⊢ <;> omega

theorem bit_le (c : Bool) : (bit c).toNat ≤ 1 := by
  unfold bit; split_ifs <;> simp

theorem ext64g : signExtend12 (64 : BitVec 12) = 64#64 := by decide

theorem ext72g : signExtend12 (72 : BitVec 12) = 72#64 := by decide

theorem ext5g : signExtend12 (5 : BitVec 12) = 5#64 := by decide

theorem big128 (A B : Nat) (pa : 2 ^ 64 ≤ A) (pb : 2 ^ 64 ≤ B) : 2 ^ 128 ≤ A * B := by
  have : 2 ^ 64 * 2 ^ 64 ≤ A * B := Nat.mul_le_mul pa pb
  omega

theorem cword_lt (c : Prop) [Decidable c] (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (if c then x else 0) * 2 ^ 32 + y < 2 ^ 64 := by
  split_ifs <;> omega

theorem sq_bound (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

theorem word_lt (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * 2 ^ 32 + y < 2 ^ 64 := by
  omega

theorem operand_words6 (st : State) (Y : BitVec 64) (sg : Bool) (rd : List Nat) (h : Stores st Y sg rd)
    (h5 : 5 ≤ rd.length) (h6 : rd.length ≤ 6) :
    ∃ b0 b1 b2 b3 b4 b5, b0 < 2 ^ 32 ∧ b1 < 2 ^ 32 ∧ b2 < 2 ^ 32 ∧ b3 < 2 ^ 32 ∧ b4 < 2 ^ 32 ∧
      b5 < 2 ^ 32 ∧
      st.getMem (Y + 16#64) = BitVec.ofNat 64 b0 ∧ st.getMem (Y + 24#64) = BitVec.ofNat 64 b1 ∧
      st.getMem (Y + 32#64) = BitVec.ofNat 64 b2 ∧ st.getMem (Y + 40#64) = BitVec.ofNat 64 b3 ∧
      st.getMem (Y + 48#64) = BitVec.ofNat 64 b4 ∧
      (6 ≤ rd.length → st.getMem (Y + 56#64) = BitVec.ofNat 64 b5) ∧
      limbValue rd = (b1 * 2 ^ 32 + b0) + 2 ^ 64 * (b3 * 2 ^ 32 + b2) +
        2 ^ 128 * ((if 6 ≤ rd.length then b5 else 0) * 2 ^ 32 + b4) ∧
      2 ^ 128 ≤ limbValue rd := by
  obtain ⟨_, _, _, valid, _, last, limbs⟩ := h
  rcases rd with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6, t⟩⟩⟩⟩⟩⟩⟩
  · simp at h5
  · simp at h5
  · simp at h5
  · simp at h5
  · simp at h5
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have v2 : d2 < 2 ^ 32 := valid d2 (by simp)
    have v3 : d3 < 2 ^ 32 := valid d3 (by simp)
    have v4 : d4 < 2 ^ 32 := valid d4 (by simp)
    have l4 : d4 ≠ 0 := by simpa using last (by simp)
    refine ⟨d0, d1, d2, d3, d4, 0, v0, v1, v2, v3, v4, by norm_num,
      by simpa [limbAddress] using limbs ⟨0, by simp⟩, by simpa [limbAddress] using limbs ⟨1, by simp⟩,
      by simpa [limbAddress] using limbs ⟨2, by simp⟩, by simpa [limbAddress] using limbs ⟨3, by simp⟩,
      by simpa [limbAddress] using limbs ⟨4, by simp⟩, by simp, ?_, ?_⟩
    · simp [limbValue, limbBase]; ring
    · simp [limbValue, limbBase]; omega
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have v2 : d2 < 2 ^ 32 := valid d2 (by simp)
    have v3 : d3 < 2 ^ 32 := valid d3 (by simp)
    have v4 : d4 < 2 ^ 32 := valid d4 (by simp)
    have v5 : d5 < 2 ^ 32 := valid d5 (by simp)
    have l5 : d5 ≠ 0 := by simpa using last (by simp)
    refine ⟨d0, d1, d2, d3, d4, d5, v0, v1, v2, v3, v4, v5,
      by simpa [limbAddress] using limbs ⟨0, by simp⟩, by simpa [limbAddress] using limbs ⟨1, by simp⟩,
      by simpa [limbAddress] using limbs ⟨2, by simp⟩, by simpa [limbAddress] using limbs ⟨3, by simp⟩,
      by simpa [limbAddress] using limbs ⟨4, by simp⟩, fun _ => by simpa [limbAddress] using limbs ⟨5, by simp⟩,
      ?_, ?_⟩
    · simp [limbValue, limbBase]; ring
    · simp [limbValue, limbBase]; omega
  · simp at h6; omega

theorem fmask6_eq (L : Nat) (hL : L < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 L) (signExtend12 6) then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = if L < 6 then 0#64 else BitVec.allOnes 64 := by
  rw [show signExtend12 (6 : BitVec 12) = BitVec.ofNat 64 6 by decide, fult_ofNat _ _ hL (by norm_num),
    show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 by decide]
  by_cases h : L < 6
  · simp only [h, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide

theorem word_ofNat_value6 (r b4 b5 : Nat) (hb4 : b4 < 2 ^ 32) (hb5 : b5 < 2 ^ 32) (g : BitVec 64)
    (hg : 6 ≤ r → g = BitVec.ofNat 64 b5) :
    (if r < 6 then 0#64 else g) <<< (32 : BitVec 6).toNat + BitVec.ofNat 64 b4 =
      BitVec.ofNat 64 ((if 6 ≤ r then b5 else 0) * 2 ^ 32 + b4) := by
  by_cases h : r < 6
  · rw [if_pos h, if_neg (by omega), ← fhi_lo 0 b4 (by norm_num) hb4]
  · rw [if_neg h, if_pos (by omega), hg (by omega)]; exact fhi_lo b5 b4 hb5 hb4

theorem long6_pow (R b0 b1 b2 b3 b4 b5 : Nat) (h5 : 5 ≤ R) (h6 : R ≤ 6) (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32)
    (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32) (hb4 : b4 < 2 ^ 32) (hb5 : b5 < 2 ^ 32) :
    (b1 * 2 ^ 32 + b0) + 2 ^ 64 * (b3 * 2 ^ 32 + b2) + 2 ^ 128 * ((if 6 ≤ R then b5 else 0) * 2 ^ 32 + b4) <
      2 ^ (32 * R) := by
  rcases (show R = 5 ∨ R = 6 by omega) with e | e <;> subst e <;> norm_num <;> omega

/-- Running sum of a column. -/
def accW : BitVec 64 → List (BitVec 64) → BitVec 64
  | x, [] => x
  | x, t :: ts => accW (x + t) ts

/-- Carry count of a column: one `sltu` per addition. -/
def accC : BitVec 64 → BitVec 64 → List (BitVec 64) → BitVec 64
  | _, c, [] => c
  | x, c, t :: ts => accC (x + t) (c + bit ((x + t).ult t)) ts

theorem add_carry' (x y : BitVec 64) :
    (x + y).toNat + 2 ^ 64 * (bit ((x + y).ult y)).toNat = x.toNat + y.toNat := by
  have := carry_bit x y
  rw [BitVec.toNat_add] at *
  omega

theorem acc_spec (ts : List (BitVec 64)) : ∀ (x c : BitVec 64), c.toNat + ts.length < 2 ^ 64 →
    (accW x ts).toNat + 2 ^ 64 * (accC x c ts).toNat =
      x.toNat + (ts.map BitVec.toNat).sum + 2 ^ 64 * c.toNat := by
  induction ts with
  | nil => intro x c _; simp [accW, accC]
  | cons t ts ih =>
    intro x c hc
    simp only [List.length_cons] at hc
    have hb := bit_le ((x + t).ult t)
    have e := add_carry' x t
    have hc' : (c + bit ((x + t).ult t)).toNat = c.toNat + (bit ((x + t).ult t)).toNat := by
      rw [BitVec.toNat_add]; omega
    have := ih (x + t) (c + bit ((x + t).ult t)) (by rw [hc']; omega)
    simp only [accW, accC, List.map_cons, List.sum_cons]
    rw [this, hc']; omega

/-- A column: the first addition starts the carry count. -/
def colW (b f : BitVec 64) (ts : List (BitVec 64)) : BitVec 64 := accW (b + f) ts
def colC (b f : BitVec 64) (ts : List (BitVec 64)) : BitVec 64 := accC (b + f) (bit ((b + f).ult f)) ts

theorem col_spec (b f : BitVec 64) (ts : List (BitVec 64)) (h : ts.length < 2 ^ 32) :
    (colW b f ts).toNat + 2 ^ 64 * (colC b f ts).toNat = b.toNat + f.toNat + (ts.map BitVec.toNat).sum := by
  have hb := bit_le ((b + f).ult f)
  have := acc_spec ts (b + f) (bit ((b + f).ult f)) (by omega)
  have e := add_carry' b f
  unfold colW colC; omega

theorem fmask_const' : BitVec.ofNat 64 ((0#64 + signExtend12 (BitVec.ofInt 12 (-1))).toNat / 2 ^ 32) =
    BitVec.ofNat 64 (2 ^ 32 - 1) := by decide

/-! ### Straight-line steps: the pc and untouched registers -/

theorem xpc_ADD (s : State) (rd a b : Reg) : (execInstrBr s (.ADD rd a b)).pc = s.pc + 4 := rfl
theorem xrg_ADD (s : State) (rd a b r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.ADD rd a b)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_AND (s : State) (rd a b : Reg) : (execInstrBr s (.AND rd a b)).pc = s.pc + 4 := rfl
theorem xrg_AND (s : State) (rd a b r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.AND rd a b)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_OR (s : State) (rd a b : Reg) : (execInstrBr s (.OR rd a b)).pc = s.pc + 4 := rfl
theorem xrg_OR (s : State) (rd a b r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.OR rd a b)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_XOR (s : State) (rd a b : Reg) : (execInstrBr s (.XOR rd a b)).pc = s.pc + 4 := rfl
theorem xrg_XOR (s : State) (rd a b r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.XOR rd a b)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_SLTU (s : State) (rd a b : Reg) : (execInstrBr s (.SLTU rd a b)).pc = s.pc + 4 := rfl
theorem xrg_SLTU (s : State) (rd a b r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.SLTU rd a b)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_MUL (s : State) (rd a b : Reg) : (execInstrBr s (.MUL rd a b)).pc = s.pc + 4 := rfl
theorem xrg_MUL (s : State) (rd a b r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.MUL rd a b)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_MULHU (s : State) (rd a b : Reg) : (execInstrBr s (.MULHU rd a b)).pc = s.pc + 4 := rfl
theorem xrg_MULHU (s : State) (rd a b r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.MULHU rd a b)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_ADDI (s : State) (rd a : Reg) (k) : (execInstrBr s (.ADDI rd a k)).pc = s.pc + 4 := rfl
theorem xrg_ADDI (s : State) (rd a r : Reg) (k) (h : r ≠ rd) :
    (execInstrBr s (.ADDI rd a k)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_SLTIU (s : State) (rd a : Reg) (k) : (execInstrBr s (.SLTIU rd a k)).pc = s.pc + 4 := rfl
theorem xrg_SLTIU (s : State) (rd a r : Reg) (k) (h : r ≠ rd) :
    (execInstrBr s (.SLTIU rd a k)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_SLLI (s : State) (rd a : Reg) (k) : (execInstrBr s (.SLLI rd a k)).pc = s.pc + 4 := rfl
theorem xrg_SLLI (s : State) (rd a r : Reg) (k) (h : r ≠ rd) :
    (execInstrBr s (.SLLI rd a k)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_SRLI (s : State) (rd a : Reg) (k) : (execInstrBr s (.SRLI rd a k)).pc = s.pc + 4 := rfl
theorem xrg_SRLI (s : State) (rd a r : Reg) (k) (h : r ≠ rd) :
    (execInstrBr s (.SRLI rd a k)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_LD (s : State) (rd a : Reg) (k) : (execInstrBr s (.LD rd a k)).pc = s.pc + 4 := rfl
theorem xrg_LD (s : State) (rd a r : Reg) (k) (h : r ≠ rd) :
    (execInstrBr s (.LD rd a k)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_SD (s : State) (a b : Reg) (k) : (execInstrBr s (.SD a b k)).pc = s.pc + 4 := rfl
theorem xrg_SD (s : State) (a b r : Reg) (k) : (execInstrBr s (.SD a b k)).getReg r = s.getReg r := rfl

theorem se0 : signExtend12 (0#12) = 0#64 := by decide
theorem se8 : signExtend12 (8#12) = 8#64 := by decide
theorem se16 : signExtend12 (16#12) = 16#64 := by decide
theorem se24 : signExtend12 (24#12) = 24#64 := by decide
theorem se32 : signExtend12 (32#12) = 32#64 := by decide
theorem se40 : signExtend12 (40#12) = 40#64 := by decide
theorem se48 : signExtend12 (48#12) = 48#64 := by decide
theorem se56 : signExtend12 (56#12) = 56#64 := by decide
theorem se64 : signExtend12 (64#12) = 64#64 := by decide
theorem se72 : signExtend12 (72#12) = 72#64 := by decide
theorem se80 : signExtend12 (80#12) = 80#64 := by decide
theorem se88 : signExtend12 (88#12) = 88#64 := by decide
theorem se96 : signExtend12 (96#12) = 96#64 := by decide
theorem se104 : signExtend12 (104#12) = 104#64 := by decide

theorem operand_words4 (st : State) (X : BitVec 64) (sg : Bool) (ld : List Nat) (h : Stores st X sg ld)
    (h1 : 1 ≤ ld.length) (h4 : ld.length ≤ 4) :
    ∃ a0 a1 a2 a3, a0 < 2 ^ 32 ∧ a1 < 2 ^ 32 ∧ a2 < 2 ^ 32 ∧ a3 < 2 ^ 32 ∧
      st.getMem (X + 16#64) = BitVec.ofNat 64 a0 ∧
      (2 ≤ ld.length → st.getMem (X + 24#64) = BitVec.ofNat 64 a1) ∧
      (3 ≤ ld.length → st.getMem (X + 32#64) = BitVec.ofNat 64 a2) ∧
      (4 ≤ ld.length → st.getMem (X + 40#64) = BitVec.ofNat 64 a3) ∧
      limbValue ld = ((if 2 ≤ ld.length then a1 else 0) * 2 ^ 32 + a0) +
        2 ^ 64 * ((if 4 ≤ ld.length then a3 else 0) * 2 ^ 32 + (if 3 ≤ ld.length then a2 else 0)) ∧
      0 < limbValue ld := by
  obtain ⟨_, _, _, valid, _, last, limbs⟩ := h
  rcases ld with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, t⟩⟩⟩⟩⟩
  · simp at h1
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have l0 : d0 ≠ 0 := by simpa using last (by simp)
    refine ⟨d0, 0, 0, 0, v0, by norm_num, by norm_num, by norm_num,
      by simpa [limbAddress] using limbs ⟨0, by simp⟩, by simp, by simp, by simp, ?_, ?_⟩
    · simp [limbValue, limbBase]
    · simp [limbValue, limbBase]; omega
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have l1 : d1 ≠ 0 := by simpa using last (by simp)
    refine ⟨d0, d1, 0, 0, v0, v1, by norm_num, by norm_num,
      by simpa [limbAddress] using limbs ⟨0, by simp⟩, fun _ => by simpa [limbAddress] using limbs ⟨1, by simp⟩,
      by simp, by simp, ?_, ?_⟩
    · simp [limbValue, limbBase]; ring
    · simp [limbValue, limbBase]; omega
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have v2 : d2 < 2 ^ 32 := valid d2 (by simp)
    have l2 : d2 ≠ 0 := by simpa using last (by simp)
    refine ⟨d0, d1, d2, 0, v0, v1, v2, by norm_num,
      by simpa [limbAddress] using limbs ⟨0, by simp⟩, fun _ => by simpa [limbAddress] using limbs ⟨1, by simp⟩,
      fun _ => by simpa [limbAddress] using limbs ⟨2, by simp⟩, by simp, ?_, ?_⟩
    · simp [limbValue, limbBase]; ring
    · simp [limbValue, limbBase]; omega
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have v2 : d2 < 2 ^ 32 := valid d2 (by simp)
    have v3 : d3 < 2 ^ 32 := valid d3 (by simp)
    have l3 : d3 ≠ 0 := by simpa using last (by simp)
    refine ⟨d0, d1, d2, d3, v0, v1, v2, v3,
      by simpa [limbAddress] using limbs ⟨0, by simp⟩, fun _ => by simpa [limbAddress] using limbs ⟨1, by simp⟩,
      fun _ => by simpa [limbAddress] using limbs ⟨2, by simp⟩, fun _ => by simpa [limbAddress] using limbs ⟨3, by simp⟩,
      ?_, ?_⟩
    · simp [limbValue, limbBase]; ring
    · simp [limbValue, limbBase]; omega
  · simp at h4; omega

theorem fmask3_eq (L : Nat) (hL : L < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 L) (signExtend12 3) then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = if L < 3 then 0#64 else BitVec.allOnes 64 := by
  rw [show signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 3 by decide, fult_ofNat _ _ hL (by norm_num),
    show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 by decide]
  by_cases h : L < 3
  · simp only [h, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide

theorem word_ofNat_value34 (l a2 a3 : Nat) (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32) (g2 g3 : BitVec 64)
    (hg2 : 3 ≤ l → g2 = BitVec.ofNat 64 a2) (hg3 : 4 ≤ l → g3 = BitVec.ofNat 64 a3) :
    (if l < 4 then 0#64 else g3) <<< (32 : BitVec 6).toNat + (if l < 3 then 0#64 else g2) =
      BitVec.ofNat 64 ((if 4 ≤ l then a3 else 0) * 2 ^ 32 + (if 3 ≤ l then a2 else 0)) := by
  by_cases h3 : l < 3
  · rw [if_pos (show l < 3 from h3), if_pos (show l < 4 by omega), if_neg (show ¬ 4 ≤ l by omega),
      if_neg (show ¬ 3 ≤ l by omega)]
    exact fhi_lo 0 0 (by norm_num) (by norm_num)
  · rw [if_neg (show ¬ l < 3 from h3), if_pos (show 3 ≤ l by omega), hg2 (by omega)]
    by_cases h4 : l < 4
    · rw [if_pos (show l < 4 from h4), if_neg (show ¬ 4 ≤ l by omega)]; exact fhi_lo 0 a2 (by norm_num) ha2
    · rw [if_neg (show ¬ l < 4 from h4), if_pos (show 4 ≤ l by omega), hg3 (by omega)]; exact fhi_lo a3 a2 ha3 ha2

theorem short4_pow (L a0 a1 a2 a3 : Nat) (h1 : 1 ≤ L) (h4 : L ≤ 4) (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32)
    (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32) :
    ((if 2 ≤ L then a1 else 0) * 2 ^ 32 + a0) +
      2 ^ 64 * ((if 4 ≤ L then a3 else 0) * 2 ^ 32 + (if 3 ≤ L then a2 else 0)) < 2 ^ (32 * L) := by
  rcases (show L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 by omega) with e | e | e | e <;> subst e <;> norm_num <;> omega

theorem fmask8_eq (L : Nat) (hL : L < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 L) (signExtend12 8) then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = if L < 8 then 0#64 else BitVec.allOnes 64 := by
  rw [show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, fult_ofNat _ _ hL (by norm_num),
    show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 by decide]
  by_cases h : L < 8
  · simp only [h, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide

theorem word_ofNat_value8 (r b6 b7 : Nat) (hb6 : b6 < 2 ^ 32) (hb7 : b7 < 2 ^ 32) (g : BitVec 64)
    (hg : 8 ≤ r → g = BitVec.ofNat 64 b7) :
    (if r < 8 then 0#64 else g) <<< (32 : BitVec 6).toNat + BitVec.ofNat 64 b6 =
      BitVec.ofNat 64 ((if 8 ≤ r then b7 else 0) * 2 ^ 32 + b6) := by
  by_cases h : r < 8
  · rw [if_pos h, if_neg (by omega), ← fhi_lo 0 b6 (by norm_num) hb6]
  · rw [if_neg h, if_pos (by omega), hg (by omega)]; exact fhi_lo b7 b6 hb7 hb6

theorem long8_pow (R b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (h7 : 7 ≤ R) (h8 : R ≤ 8) (hb0 : b0 < 2 ^ 32)
    (hb1 : b1 < 2 ^ 32) (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32) (hb4 : b4 < 2 ^ 32) (hb5 : b5 < 2 ^ 32)
    (hb6 : b6 < 2 ^ 32) (hb7 : b7 < 2 ^ 32) :
    (b1 * 2 ^ 32 + b0) + 2 ^ 64 * (b3 * 2 ^ 32 + b2) + 2 ^ 128 * (b5 * 2 ^ 32 + b4) +
      2 ^ 192 * ((if 8 ≤ R then b7 else 0) * 2 ^ 32 + b6) < 2 ^ (32 * R) := by
  rcases (show R = 7 ∨ R = 8 by omega) with e | e <;> subst e <;> norm_num <;> omega

theorem operand_words8 (st : State) (Y : BitVec 64) (sg : Bool) (rd : List Nat) (h : Stores st Y sg rd)
    (h7 : 7 ≤ rd.length) (h8 : rd.length ≤ 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, b0 < 2 ^ 32 ∧ b1 < 2 ^ 32 ∧ b2 < 2 ^ 32 ∧ b3 < 2 ^ 32 ∧ b4 < 2 ^ 32 ∧
      b5 < 2 ^ 32 ∧ b6 < 2 ^ 32 ∧ b7 < 2 ^ 32 ∧
      st.getMem (Y + 16#64) = BitVec.ofNat 64 b0 ∧ st.getMem (Y + 24#64) = BitVec.ofNat 64 b1 ∧
      st.getMem (Y + 32#64) = BitVec.ofNat 64 b2 ∧ st.getMem (Y + 40#64) = BitVec.ofNat 64 b3 ∧
      st.getMem (Y + 48#64) = BitVec.ofNat 64 b4 ∧ st.getMem (Y + 56#64) = BitVec.ofNat 64 b5 ∧
      st.getMem (Y + 64#64) = BitVec.ofNat 64 b6 ∧
      (8 ≤ rd.length → st.getMem (Y + 72#64) = BitVec.ofNat 64 b7) ∧
      limbValue rd = (b1 * 2 ^ 32 + b0) + 2 ^ 64 * (b3 * 2 ^ 32 + b2) + 2 ^ 128 * (b5 * 2 ^ 32 + b4) +
        2 ^ 192 * ((if 8 ≤ rd.length then b7 else 0) * 2 ^ 32 + b6) ∧
      2 ^ 192 ≤ limbValue rd := by
  obtain ⟨_, _, _, valid, _, last, limbs⟩ := h
  rcases rd with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6, _ | ⟨d7, _ | ⟨d8, t⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at h7
  · simp at h7
  · simp at h7
  · simp at h7
  · simp at h7
  · simp at h7
  · simp at h7
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have v2 : d2 < 2 ^ 32 := valid d2 (by simp)
    have v3 : d3 < 2 ^ 32 := valid d3 (by simp)
    have v4 : d4 < 2 ^ 32 := valid d4 (by simp)
    have v5 : d5 < 2 ^ 32 := valid d5 (by simp)
    have v6 : d6 < 2 ^ 32 := valid d6 (by simp)
    have l6 : d6 ≠ 0 := by simpa using last (by simp)
    refine ⟨d0, d1, d2, d3, d4, d5, d6, 0, v0, v1, v2, v3, v4, v5, v6, by norm_num,
      by simpa [limbAddress] using limbs ⟨0, by simp⟩, by simpa [limbAddress] using limbs ⟨1, by simp⟩,
      by simpa [limbAddress] using limbs ⟨2, by simp⟩, by simpa [limbAddress] using limbs ⟨3, by simp⟩,
      by simpa [limbAddress] using limbs ⟨4, by simp⟩, by simpa [limbAddress] using limbs ⟨5, by simp⟩,
      by simpa [limbAddress] using limbs ⟨6, by simp⟩, by simp, ?_, ?_⟩
    · simp [limbValue, limbBase]; ring
    · simp [limbValue, limbBase]; omega
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have v2 : d2 < 2 ^ 32 := valid d2 (by simp)
    have v3 : d3 < 2 ^ 32 := valid d3 (by simp)
    have v4 : d4 < 2 ^ 32 := valid d4 (by simp)
    have v5 : d5 < 2 ^ 32 := valid d5 (by simp)
    have v6 : d6 < 2 ^ 32 := valid d6 (by simp)
    have v7 : d7 < 2 ^ 32 := valid d7 (by simp)
    have l7 : d7 ≠ 0 := by simpa using last (by simp)
    refine ⟨d0, d1, d2, d3, d4, d5, d6, d7, v0, v1, v2, v3, v4, v5, v6, v7,
      by simpa [limbAddress] using limbs ⟨0, by simp⟩, by simpa [limbAddress] using limbs ⟨1, by simp⟩,
      by simpa [limbAddress] using limbs ⟨2, by simp⟩, by simpa [limbAddress] using limbs ⟨3, by simp⟩,
      by simpa [limbAddress] using limbs ⟨4, by simp⟩, by simpa [limbAddress] using limbs ⟨5, by simp⟩,
      by simpa [limbAddress] using limbs ⟨6, by simp⟩, fun _ => by simpa [limbAddress] using limbs ⟨7, by simp⟩,
      ?_, ?_⟩
    · simp [limbValue, limbBase]; ring
    · simp [limbValue, limbBase]; omega
  · simp at h8; omega

theorem ind_word (x : BitVec 64) (c : Prop) [Decidable c] (h : 0 < x.toNat ↔ c) :
    (if (0#64).ult x = true then (1 : BitVec 64) else 0).toNat = if c then 1 else 0 := by
  by_cases hc : c
  · rw [if_pos hc, if_pos (by simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]; exact h.mpr hc)]; rfl
  · rw [if_neg hc, if_neg (by simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]; exact fun h' => hc (h.mp h'))]; rfl

end HermiteSVP.RiscvCandidate.MulWide
