import RiscvCandidate.MulFastBits

/-!
Fourth `mul64` fast path, operand side: packing one to four limbs into two 64-bit words
and five or six limbs into three, the loads at 2644..2678, and the product range facts.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

/-! ### Operands of one to four limbs and of five or six limbs -/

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

/-! ### Loads (2644..2678) -/

theorem fmask3_eq (L : Nat) (hL : L < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 L) (signExtend12 3) then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = if L < 3 then 0#64 else BitVec.allOnes 64 := by
  rw [show signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 3 by decide, fult_ofNat _ _ hL (by norm_num),
    show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 by decide]
  by_cases h : L < 3
  · simp only [h, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide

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

def loadTInstructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x12 0, .XOR .x15 .x5 .x6,
   .LD .x5 .x11 16, .LD .x6 .x11 24, .SLTIU .x3 .x13 2, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)),
   .AND .x6 .x6 .x3, .SLLI .x6 .x6 32, .ADD .x5 .x6 .x5,
   .LD .x6 .x11 32, .SLTIU .x3 .x13 3, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)), .AND .x6 .x6 .x3,
   .LD .x7 .x11 40, .SLTIU .x3 .x13 4, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)), .AND .x7 .x7 .x3,
   .SLLI .x7 .x7 32, .ADD .x6 .x7 .x6,
   .LD .x7 .x12 16, .LD .x8 .x12 24, .SLLI .x8 .x8 32, .ADD .x7 .x8 .x7,
   .LD .x8 .x12 32, .LD .x9 .x12 40, .SLLI .x9 .x9 32, .ADD .x8 .x9 .x8,
   .LD .x9 .x12 48, .LD .x3 .x12 56, .SLTIU .x4 .x14 6, .ADDI .x4 .x4 (BitVec.ofInt 12 (-1)),
   .AND .x3 .x3 .x4, .SLLI .x3 .x3 32, .ADD .x9 .x3 .x9]
def loadTEnd (state : State) : State := loadTInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem loadTEnd_fields (state : State) (X Y : BitVec 64) (l r a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 : Nat)
    (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32)
    (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32) (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32) (hb4 : b4 < 2 ^ 32)
    (hb5 : b5 < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2644))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 l) (r14 : state.getReg .x14 = BitVec.ofNat 64 r)
    (ma0 : state.getMem (X + 16#64) = BitVec.ofNat 64 a0)
    (ma1 : 2 ≤ l → state.getMem (X + 24#64) = BitVec.ofNat 64 a1)
    (ma2 : 3 ≤ l → state.getMem (X + 32#64) = BitVec.ofNat 64 a2)
    (ma3 : 4 ≤ l → state.getMem (X + 40#64) = BitVec.ofNat 64 a3)
    (mb0 : state.getMem (Y + 16#64) = BitVec.ofNat 64 b0)
    (mb1 : state.getMem (Y + 24#64) = BitVec.ofNat 64 b1)
    (mb2 : state.getMem (Y + 32#64) = BitVec.ofNat 64 b2)
    (mb3 : state.getMem (Y + 40#64) = BitVec.ofNat 64 b3)
    (mb4 : state.getMem (Y + 48#64) = BitVec.ofNat 64 b4)
    (mb5 : 6 ≤ r → state.getMem (Y + 56#64) = BitVec.ofNat 64 b5) :
    (loadTEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2679) ∧
    (loadTEnd state).getReg .x15 = state.getMem X ^^^ state.getMem Y ∧
    (loadTEnd state).getReg .x5 = BitVec.ofNat 64 ((if 2 ≤ l then a1 else 0) * 2 ^ 32 + a0) ∧
    (loadTEnd state).getReg .x6 =
      BitVec.ofNat 64 ((if 4 ≤ l then a3 else 0) * 2 ^ 32 + (if 3 ≤ l then a2 else 0)) ∧
    (loadTEnd state).getReg .x7 = BitVec.ofNat 64 (b1 * 2 ^ 32 + b0) ∧
    (loadTEnd state).getReg .x8 = BitVec.ofNat 64 (b3 * 2 ^ 32 + b2) ∧
    (loadTEnd state).getReg .x9 = BitVec.ofNat 64 ((if 6 ≤ r then b5 else 0) * 2 ^ 32 + b4) ∧
    (∀ address, (loadTEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x15 → (loadTEnd state).getReg reg = state.getReg reg) := by
  have m2 := fmask_eq l hl
  have m3 := fmask3_eq l hl
  have m4 := fmask4_eq l hl
  have m6 := fmask6_eq r hr
  simp only [loadTEnd, loadTInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext24f, ext32g,
    ext40g, ext48g, ext56g, BitVec.add_zero, r11, r12, r13, r14, m2, m3, m4, m6, fand_ite, ma0, mb0, mb1, mb2,
    mb3, mb4]
  refine ⟨by first | trivial | bv_omega, by first | trivial | rfl, ?_, ?_, ?_, ?_, ?_,
    fun _ => by first | trivial | rfl, ?_⟩
  · exact word_ofNat_value l a0 a1 ha0 ha1 _ ma1
  · exact word_ofNat_value34 l a2 a3 ha2 ha3 _ _ ma2 ma3
  · exact fhi_lo b1 b0 hb1 hb0
  · exact fhi_lo b3 b2 hb3 hb2
  · exact word_ofNat_value6 r b4 b5 hb4 hb5 _ mb5
  · intro reg h3 h4 h5 h6 h7 h8 h9 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_loadT (state : State) (X Y : BitVec 64) (sX : SlotSafe X) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2644))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (loadTEnd state) 35 35 := by
  apply run_path loadTInstructions
    [2644,2645,2646,2647,2648,2649,2650,2651,2652,2653,2654,2655,2656,2657,2658,2659,2660,2661,2662,2663,
     2664,2665,2666,2667,2668,2669,2670,2671,2672,2673,2674,2675,2676,2677,2678] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [loadTInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ X 0 sX (by decide) (by decide) (by simp [loadTInstructions, r11, ext0', wordAddress])
    · exact load_ok _ _ _ _ Y 0 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, ext0', wordAddress])
    · rfl
    · exact load_ok _ _ _ _ X 16 sX (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r11, ext16', wordAddress])
    · exact load_ok _ _ _ _ X 24 sX (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r11, ext24f', wordAddress])
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact load_ok _ _ _ _ X 32 sX (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r11, ext32f', wordAddress])
    · rfl
    · rfl
    · rfl
    · exact load_ok _ _ _ _ X 40 sX (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r11, ext40f', wordAddress])
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact load_ok _ _ _ _ Y 16 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, ext16', wordAddress])
    · exact load_ok _ _ _ _ Y 24 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, ext24f', wordAddress])
    · rfl
    · rfl
    · exact load_ok _ _ _ _ Y 32 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, ext32f', wordAddress])
    · exact load_ok _ _ _ _ Y 40 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, ext40f', wordAddress])
    · rfl
    · rfl
    · exact load_ok _ _ _ _ Y 48 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, show signExtend12 48#12 = 48#64 by decide,
          wordAddress])
    · exact load_ok _ _ _ _ Y 56 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, show signExtend12 56#12 = 56#64 by decide,
          wordAddress])
    all_goals rfl
  · intro i; fin_cases i <;> rfl


set_option maxRecDepth 100000 in
theorem cword_lt2 (c d : Prop) [Decidable c] [Decidable d] (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (if c then x else 0) * 2 ^ 32 + (if d then y else 0) < 2 ^ 64 := by
  have h1 : (if c then x else 0) < 2 ^ 32 := by split_ifs <;> omega
  have h2 : (if d then y else 0) < 2 ^ 32 := by split_ifs <;> omega
  generalize (if c then x else 0) = u at *
  generalize (if d then y else 0) = v at *
  omega

theorem short4_pow (L a0 a1 a2 a3 : Nat) (h1 : 1 ≤ L) (h4 : L ≤ 4) (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32)
    (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32) :
    ((if 2 ≤ L then a1 else 0) * 2 ^ 32 + a0) +
      2 ^ 64 * ((if 4 ≤ L then a3 else 0) * 2 ^ 32 + (if 3 ≤ L then a2 else 0)) < 2 ^ (32 * L) := by
  rcases (show L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 by omega) with e | e | e | e <;> subst e <;> norm_num <;> omega

theorem long6_pow (R b0 b1 b2 b3 b4 b5 : Nat) (h5 : 5 ≤ R) (h6 : R ≤ 6) (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32)
    (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32) (hb4 : b4 < 2 ^ 32) (hb5 : b5 < 2 ^ 32) :
    (b1 * 2 ^ 32 + b0) + 2 ^ 64 * (b3 * 2 ^ 32 + b2) + 2 ^ 128 * ((if 6 ≤ R then b5 else 0) * 2 ^ 32 + b4) <
      2 ^ (32 * R) := by
  rcases (show R = 5 ∨ R = 6 by omega) with e | e <;> subst e <;> norm_num <;> omega

theorem prod320 (A0 A1 B0 B1 B2 : Nat) (h0 : A0 < 2 ^ 64) (h1 : A1 < 2 ^ 64) (g0 : B0 < 2 ^ 64) (g1 : B1 < 2 ^ 64)
    (g2 : B2 < 2 ^ 64) :
    (A0 + 2 ^ 64 * A1) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2) < 2 ^ 320 := by
  have : (A0 + 2 ^ 64 * A1) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2) < 2 ^ 128 * 2 ^ 192 :=
    Nat.mul_lt_mul'' (by omega) (by omega)
  omega

theorem prod_expand3 (A0 A1 B0 B1 B2 : Nat) :
    (A0 + 2 ^ 64 * A1) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2) =
      A0 * B0 + 2 ^ 64 * (A0 * B1 + A1 * B0) + 2 ^ 128 * (A0 * B2 + A1 * B1) + 2 ^ 192 * (A1 * B2) := by
  ring

theorem big128' (A B : Nat) (pa : 0 < A) (pb : 2 ^ 128 ≤ B) : 2 ^ 128 ≤ A * B := by
  have : 1 * 2 ^ 128 ≤ A * B := Nat.mul_le_mul pa pb
  omega

end HermiteSVP.RiscvCandidate.MulWide
