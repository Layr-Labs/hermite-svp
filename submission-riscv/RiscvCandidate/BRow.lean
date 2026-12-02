import RiscvCandidate.MainReduceRowLoop
import RiscvCandidate.MainReduceBasisFast
import RiscvCandidate.ExactDivCode
import RiscvCandidate.ProgramSetWordStored

/-!
Size reduction of one basis row in a single block.

Instruction 215 jumps to a block at image index 1983. The block decodes the
one-limb quotient once, then runs one loop over the `n` coordinates of the row:
it decodes the one-limb source coordinate and the (at most) two-limb target
coordinate into signed 64-bit registers, computes `target - q·source`, and writes
the result back canonically (sign, length and both limb cells) without a call.
It ends with `x21 = n` and jumps to instruction 240, after the row loop.
-/
namespace HermiteSVP.RiscvCandidate.MainExecution

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramSetWord ExactDiv
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem brow_lui528 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (528 : BitVec 20) <<< 12) = workSlot 272 := by
  decide
theorem brow_lui256 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (256 : BitVec 20) <<< 12) = 0x100000#64 := by
  decide
theorem brow_lui1 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (1 : BitVec 20) <<< 12) = 4096#64 := by
  decide
theorem brow_mask : (0#64 + signExtend12 (BitVec.ofInt 12 (-1))) >>> (32 : BitVec 6).toNat =
    BitVec.ofNat 64 (2 ^ 32 - 1) := by decide

theorem brow_rowAddr (r : Nat) (hr : r < 8) :
    BitVec.ofNat 64 r <<< (15 : BitVec 6).toNat + 0x100000#64 = workSlot (8 * r) := by
  apply BitVec.eq_of_toNat_eq
  rw [workSlot_toNat _ (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  simp only [show (15 : BitVec 6).toNat = 15 from rfl, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

theorem brow_endAddr (j n : Nat) (hj : j < 8) (hn : n ≤ 8) :
    BitVec.ofNat 64 n <<< (12 : BitVec 6).toNat + workSlot (8 * j) = workSlot (8 * j + n) := by
  apply BitVec.eq_of_toNat_eq
  rw [workSlot_toNat _ (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    workSlot_toNat _ (by omega)]
  simp only [show (12 : BitVec 6).toNat = 12 from rfl, Nat.shiftLeft_eq]
  omega

theorem brow_next (i : Nat) (hi : i < 287) : workSlot i + 4096#64 = workSlot (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [workSlot_toNat _ (by omega), BitVec.toNat_add, workSlot_toNat _ (by omega)]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ### Setup: quotient, row pointers, end pointer, mask -/

def browPreInstructions : List Instr :=
  [.LUI .x7 528, .LD .x8 .x7 8, .LD .x9 .x7 16, .SUB .x8 .x0 .x8, .AND .x9 .x9 .x8, .LD .x8 .x7 0,
   .SUB .x8 .x0 .x8, .XOR .x9 .x9 .x8, .SUB .x9 .x9 .x8, .SLLI .x5 .x20 15, .LUI .x15 256,
   .ADD .x5 .x5 .x15, .SLLI .x10 .x19 15, .ADD .x10 .x10 .x15, .LUI .x4 1, .SLLI .x3 .x18 12,
   .ADD .x3 .x3 .x5, .ADDI .x1 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x1 .x1 32]
def browPre (state : State) : State := browPreInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem browPre_fields (state : State) (k j n : Nat) (hk : k < 8) (hj : j < 8) (hn : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1983))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rn : state.getReg .x18 = BitVec.ofNat 64 n) :
    (browPre state).pc = BitVec.ofNat 64 (4096 + 4 * 2002) ∧
    (browPre state).getReg .x9 = shortWord state (workSlot 272) ∧
    (browPre state).getReg .x5 = workSlot (8 * j + 0) ∧
    (browPre state).getReg .x10 = workSlot (8 * k + 0) ∧
    (browPre state).getReg .x3 = workSlot (8 * j + n) ∧
    (browPre state).getReg .x4 = 4096#64 ∧
    (browPre state).getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
    (∀ address, (browPre state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x10 → reg ≠ .x15 → (browPre state).getReg reg = state.getReg reg) := by
  simp only [browPre, browPreInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, rk, rj, rn,
    brow_lui528, brow_lui256, brow_lui1, brow_rowAddr j hj, brow_rowAddr k hk, brow_endAddr j n hj hn,
    ExactDiv.reg_zero, brow_mask]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · decide
  · rfl
  · rfl
  · rfl
  · first | rfl | trivial
  · first | rfl | trivial
  · first | rfl | trivial
  · first | rfl | trivial
  · intro reg h1 h3 h4 h5 h7 h8 h9 h10 h15; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_browPre (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1983)) :
    Runs Program.image state (browPre state) 19 19 := by
  have h := run_pathPriced browPreInstructions
    [1983,1984,1985,1986,1987,1988,1989,1990,1991,1992,1993,1994,1995,1996,1997,1998,1999,2000,2001]
    state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [browPreInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · refine load_valid _ _ _ _ 272 8 (by decide) (by decide) (by decide) ?_
        simp only [browPreInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, brow_lui528]
        decide
      · refine load_valid _ _ _ _ 272 16 (by decide) (by decide) (by decide) ?_
        simp only [browPreInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, brow_lui528]
        decide
      · rfl
      · rfl
      · refine load_valid _ _ _ _ 272 0 (by decide) (by decide) (by decide) ?_
        simp only [browPreInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, brow_lui528]
        decide
      all_goals rfl)
  exact h

/-! ### Loop body, part A: decode, multiply, subtract -/

def browAInstructions : List Instr :=
  [.LD .x8 .x5 8, .LD .x6 .x5 16, .SUB .x8 .x0 .x8, .AND .x6 .x6 .x8, .LD .x8 .x5 0, .SUB .x8 .x0 .x8,
   .XOR .x6 .x6 .x8, .SUB .x6 .x6 .x8, .MUL .x6 .x6 .x9, .LD .x11 .x10 8, .LD .x12 .x10 16,
   .LD .x13 .x10 24, .SLTU .x14 .x0 .x11, .SUB .x14 .x0 .x14, .AND .x12 .x12 .x14, .SLTIU .x14 .x11 2,
   .ADDI .x14 .x14 (BitVec.ofInt 12 (-1)), .AND .x13 .x13 .x14, .SLLI .x13 .x13 32, .ADD .x12 .x12 .x13,
   .LD .x11 .x10 0, .SUB .x11 .x0 .x11, .XOR .x12 .x12 .x11, .SUB .x12 .x12 .x11, .SUB .x12 .x12 .x6]
def browA (state : State) : State := browAInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem browA_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2002)) :
    (browA state).pc = BitVec.ofNat 64 (4096 + 4 * 2027) ∧
    (browA state).getReg .x12 =
      longWord state (state.getReg .x10) - shortWord state (state.getReg .x5) * state.getReg .x9 ∧
    (∀ address, (browA state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (browA state).getReg reg = state.getReg reg) := by
  simp only [browA, browAInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ExactDiv.reg_zero]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  · decide
  · rfl
  · first | rfl | trivial
  · intro reg h6 h8 h11 h12 h13 h14; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_browA (state : State) (S T : Nat) (hS : S < 288) (hT : T < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2002))
    (r5 : state.getReg .x5 = workSlot S) (r10 : state.getReg .x10 = workSlot T) :
    Runs Program.image state (browA state) 25 28 := by
  have h := run_pathPriced browAInstructions
    [2002,2003,2004,2005,2006,2007,2008,2009,2010,2011,2012,2013,2014,2015,2016,2017,2018,2019,2020,2021,
     2022,2023,2024,2025,2026] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [browAInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact slot_load _ _ _ _ S hS (by simpa [browAInstructions] using r5) (by decide)
      · exact slot_load _ _ _ _ S hS (by simp [browAInstructions, execInstrBr, reg_pc, reg_set, r5]) (by decide)
      · rfl
      · rfl
      · exact slot_load _ _ _ _ S hS (by simp [browAInstructions, execInstrBr, reg_pc, reg_set, r5]) (by decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · exact slot_load _ _ _ _ T hT (by simp [browAInstructions, execInstrBr, reg_pc, reg_set, r10]) (by decide)
      · exact slot_load _ _ _ _ T hT (by simp [browAInstructions, execInstrBr, reg_pc, reg_set, r10]) (by decide)
      · exact slot_load _ _ _ _ T hT (by simp [browAInstructions, execInstrBr, reg_pc, reg_set, r10]) (by decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact slot_load _ _ _ _ T hT (by simp [browAInstructions, execInstrBr, reg_pc, reg_set, r10]) (by decide)
      all_goals rfl)
  exact h

/-! ### Loop body, part B: canonical store of a signed word -/

theorem brow_negmag (w : BitVec 64) :
    (w ^^^ (0#64 - if w.slt 0#64 = true then (1 : BitVec 64) else 0)) -
      (0#64 - if w.slt 0#64 = true then (1 : BitVec 64) else 0) = wordMagnitude w := by
  unfold wordMagnitude wordNegative
  cases h : w.slt 0#64
  · simp
  · simp only [if_true]
    rw [show (0#64 - 1 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.xor_allOnes, BitVec.neg_eq_not_add, show BitVec.allOnes 64 = -1#64 by decide, sub_neg_eq_add]
    try rfl

theorem brow_hi (m : BitVec 64) : m >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 (m.toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, show (32 : BitVec 6).toNat = 32 from rfl,
    Nat.shiftRight_eq_div_pow]
  have := m.isLt
  omega

theorem brow_lo (m : BitVec 64) : m &&& BitVec.ofNat 64 (2 ^ 32 - 1) = BitVec.ofNat 64 (m.toNat % 2 ^ 32) :=
  and_mask32 m

theorem brow_len (m : BitVec 64) :
    (if BitVec.ult 0#64 (BitVec.ofNat 64 (m.toNat / 2 ^ 32)) = true then (1 : BitVec 64) else 0) +
      (if BitVec.ult 0#64 m = true then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (wordDigits m).length := by
  have hm := m.isLt
  have e1 : BitVec.ult 0#64 (BitVec.ofNat 64 (m.toNat / 2 ^ 32)) = decide (0 < m.toNat / 2 ^ 32) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [decide_eq_decide]; try omega
  have e2 : BitVec.ult 0#64 m = decide (0 < m.toNat) := by simp [BitVec.ult]
  rw [e1, e2]
  unfold wordDigits
  rw [show limbBase = 2 ^ 32 from rfl]
  rcases (by omega : m.toNat = 0 ∨ (0 < m.toNat ∧ m.toNat < 2 ^ 32) ∨ 2 ^ 32 ≤ m.toNat) with h | ⟨h, h'⟩ | h
  · rw [decide_eq_false (by omega : ¬ 0 < m.toNat / 2 ^ 32), decide_eq_false (by omega : ¬ 0 < m.toNat),
      if_pos (by omega : m.toNat / 2 ^ 32 = 0), if_pos (by omega : m.toNat % 2 ^ 32 = 0)]; rfl
  · rw [decide_eq_false (by omega : ¬ 0 < m.toNat / 2 ^ 32), decide_eq_true (by omega : 0 < m.toNat),
      if_pos (by omega : m.toNat / 2 ^ 32 = 0), if_neg (by omega : ¬ m.toNat % 2 ^ 32 = 0)]; rfl
  · rw [decide_eq_true (by omega : 0 < m.toNat / 2 ^ 32), decide_eq_true (by omega : 0 < m.toNat),
      if_neg (by omega : ¬ m.toNat / 2 ^ 32 = 0)]; rfl

theorem brow_offs (T : BitVec 64) :
    T + 0#64 ≠ T + 8#64 ∧ T + 0#64 ≠ T + 16#64 ∧ T + 0#64 ≠ T + 24#64 ∧
    T + 8#64 ≠ T + 16#64 ∧ T + 8#64 ≠ T + 24#64 ∧ T + 16#64 ≠ T + 24#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

def browBInstructions : List Instr :=
  [.SLT .x11 .x12 .x0, .SUB .x13 .x0 .x11, .XOR .x12 .x12 .x13, .SUB .x12 .x12 .x13, .SRLI .x13 .x12 32,
   .SLTU .x14 .x0 .x13, .SLTU .x8 .x0 .x12, .ADD .x14 .x14 .x8, .AND .x8 .x12 .x1, .SD .x10 .x11 0,
   .SD .x10 .x14 8, .SD .x10 .x8 16, .SD .x10 .x13 24, .ADD .x5 .x5 .x4, .ADD .x10 .x10 .x4]
def browB (state : State) : State := browBInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem browB_fields (state : State) (w T : BitVec 64) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2027))
    (r1 : state.getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1)) (r12 : state.getReg .x12 = w)
    (r10 : state.getReg .x10 = T) :
    (browB state).pc = BitVec.ofNat 64 (4096 + 4 * 2042) ∧
    (browB state).getReg .x5 = state.getReg .x5 + state.getReg .x4 ∧
    (browB state).getReg .x10 = T + state.getReg .x4 ∧
    (browB state).getMem (T + 0#64) = (if wordNegative w then (1 : BitVec 64) else 0) ∧
    (browB state).getMem (T + 8#64) = BitVec.ofNat 64 (wordDigits (wordMagnitude w)).length ∧
    (browB state).getMem (T + 16#64) = BitVec.ofNat 64 ((wordMagnitude w).toNat % 2 ^ 32) ∧
    (browB state).getMem (T + 24#64) = BitVec.ofNat 64 ((wordMagnitude w).toNat / 2 ^ 32) ∧
    (∀ address, address ≠ T + 0#64 → address ≠ T + 8#64 → address ≠ T + 16#64 → address ≠ T + 24#64 →
      (browB state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (browB state).getReg reg = state.getReg reg) := by
  have o := brow_offs T
  simp only [browB, browBInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, ExactDiv.reg_setMem, ExactDiv.mem_set, reduceCtorEq, ↓reduceIte, pc,
    ExactDiv.reg_zero, ext0, ext8, ext16, ext24, r1, r12, r10]
  rw [brow_negmag]
  try simp only [brow_hi, brow_lo]
  try simp only [brow_len]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := o
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · first | rfl | trivial
  · first | rfl | trivial
  · simp only [o1, o2, o3, if_false]; rfl
  · simp only [o4, o5, if_false]
  · simp only [o6, if_false]
  · simp only [if_true]
  · intro address a0 a8 a16 a24; simp only [a0, a8, a16, a24, if_false]
  · intro reg h5 h8 h10 h11 h12 h13 h14; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem slot_store (state : State) (rs1 rs2 : Reg) (off : BitVec 12) (index : Nat) (inside : index < 288)
    (reg : state.getReg rs1 = workSlot index) (offs : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
    ordinaryStep state (.base (.SD rs1 rs2 off)) = some (execInstrBr state (.SD rs1 rs2 off)) := by
  change (if accessValid (state.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
  have safe := workSlot_safe index inside
  have valid : accessValid (state.getReg rs1 + signExtend12 off) 8 = true := by
    rw [reg]
    rcases offs with h|h|h|h <;> subst h
    · simpa [wordAddress, signExtend12] using slotWord_access safe 0 (by decide)
    · simpa [wordAddress, signExtend12] using slotWord_access safe 1 (by decide)
    · simpa [wordAddress, signExtend12] using slotWord_access safe 2 (by decide)
    · simpa [wordAddress, signExtend12] using slotWord_access safe 3 (by decide)
  rw [valid]; rfl

theorem run_browB (state : State) (T : Nat) (hT : T < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2027))
    (r10 : state.getReg .x10 = workSlot T) :
    Runs Program.image state (browB state) 15 15 := by
  have h := run_pathPriced browBInstructions
    [2027,2028,2029,2030,2031,2032,2033,2034,2035,2036,2037,2038,2039,2040,2041] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [browBInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals first
        | rfl
        | exact slot_store _ _ _ _ T hT (by simp [browBInstructions, execInstrBr, reg_pc, reg_set, ExactDiv.reg_setMem, mem_pc, r10]) (by decide))
  exact h

theorem brow_stores (state : State) (w base : BitVec 64)
    (m0 : state.getMem (base + 0#64) = (if wordNegative w then (1 : BitVec 64) else 0))
    (m8 : state.getMem (base + 8#64) = BitVec.ofNat 64 (wordDigits (wordMagnitude w)).length)
    (m16 : state.getMem (base + 16#64) = BitVec.ofNat 64 ((wordMagnitude w).toNat % 2 ^ 32))
    (m24 : state.getMem (base + 24#64) = BitVec.ofNat 64 ((wordMagnitude w).toNat / 2 ^ 32)) :
    StoresInt state base w.toInt := by
  refine ⟨wordNegative w, wordDigits (wordMagnitude w), ?_, ?_⟩
  · have zeroSign : wordDigits (wordMagnitude w) = [] → wordNegative w = false := by
      intro zero
      have wordZero : w = 0#64 := (wordMagnitude_zero w).mp ((wordDigits_zero _).mp zero)
      rw [wordZero]; rfl
    refine ⟨by simpa using m0, m8, ?_, wordDigits_valid _, zeroSign, wordDigits_canonical _, ?_⟩
    · have bound := wordDigits_length (wordMagnitude w)
      change (wordDigits (wordMagnitude w)).length ≤ 256
      omega
    · apply digitsAt_word state base (wordMagnitude w)
      · rw [m16]; apply BitVec.eq_of_toNat_eq; rw [lowLimb32_toNat]; simp [limbBase]; omega
      · rw [m24]; apply BitVec.eq_of_toNat_eq; rw [highLimb32_toNat]; simp [limbBase]
        have := (wordMagnitude w).isLt; omega
  · simp only [signedLimbValue, wordDigits_value]
    exact signed_wordMagnitude w

/-! ### One loop iteration -/

theorem brow_val (a b c : Int) (ha : a.natAbs ≤ 2^52) (hb : (c*b).natAbs ≤ 2^52) :
    (BitVec.ofInt 64 a - BitVec.ofInt 64 b * BitVec.ofInt 64 c).toInt = a - c*b := by
  have e : BitVec.ofInt 64 a - BitVec.ofInt 64 b * BitVec.ofInt 64 c = BitVec.ofInt 64 (a - c*b) := by
    rw [← BitVec.ofInt_mul, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg,
      Int.mul_comm]
  rw [e, BitVec.toInt_ofInt_eq_self (by decide)] <;> omega

theorem main_ne {reg : Reg} (h : MainRegister reg) (r : Reg) (hr : ¬ MainRegister r) : reg ≠ r :=
  fun e => hr (e ▸ h)

structure BRowInv (start cur : State) (k j n i : Nat) (q : Int) (bs bt : Nat → Int) : Prop where
  pc : cur.pc = BitVec.ofNat 64 (4096 + 4 * (if i < n then 2002 else 2043))
  r9 : cur.getReg .x9 = BitVec.ofInt 64 q
  r5 : cur.getReg .x5 = workSlot (8 * j + i)
  r10 : cur.getReg .x10 = workSlot (8 * k + i)
  r3 : cur.getReg .x3 = workSlot (8 * j + n)
  r4 : cur.getReg .x4 = 4096#64
  r1 : cur.getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1)
  registers : RowRegisters start cur
  memory : RowMemory start cur false k n
  sourceStored : ∀ col, col < n → StoresInt cur (workSlot (8 * j + col)) (bs col)
  targetStored : ∀ col, col < n → StoresInt cur (workSlot (8 * k + col))
    (if col < i then bt col - q * bs col else bt col)

theorem browStep (start cur : State) (k j n i : Nat) (q : Int) (bs bt : Nat → Int)
    (hk : k < 8) (hj : j < 8) (hjk : j ≠ k) (hn : n ≤ 8) (hi : i < n)
    (inv : BRowInv start cur k j n i q bs bt)
    (bsBound : ∀ col, col < n → (bs col).natAbs ≤ 2^19)
    (btBound : ∀ col, col < n → (bt col).natAbs ≤ 2^52)
    (qbsBound : ∀ col, col < n → (q * bs col).natAbs ≤ 2^52) :
    ∃ next, Runs Program.image cur next 41 44 ∧ BRowInv start next k j n (i+1) q bs bt := by
  have pcA : cur.pc = BitVec.ofNat 64 (4096 + 4 * 2002) := by simpa [hi] using inv.pc
  have runA := run_browA cur (8*j+i) (8*k+i) (by omega) (by omega) pcA inv.r5 inv.r10
  obtain ⟨aPc, aX12, aMem, aRegs⟩ := browA_fields cur pcA
  have srcVal : shortWord cur (workSlot (8*j+i)) = BitVec.ofInt 64 (bs i) := by
    obtain ⟨neg, dig, st, val⟩ := inv.sourceStored i hi
    have bound := bsBound i hi
    rw [shortWord_value st (stores_length_le st 1 (by rw [val]; simp [limbBase]; omega)), val]
  have tgtVal : longWord cur (workSlot (8*k+i)) = BitVec.ofInt 64 (bt i) := by
    obtain ⟨neg, dig, st, val⟩ := inv.targetStored i hi
    simp only [Nat.lt_irrefl, ite_false] at val
    have bound := btBound i hi
    rw [longWord_value st (stores_length_le st 2 (by rw [val]; simp [limbBase]; omega)), val]
  have wInt : ((browA cur).getReg .x12).toInt = bt i - q * bs i := by
    rw [aX12, inv.r10, inv.r5, srcVal, tgtVal, inv.r9]
    exact brow_val _ _ _ (btBound i hi) (qbsBound i hi)
  have aR1 : (browA cur).getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) :=
    (aRegs .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.r1
  have aR10 : (browA cur).getReg .x10 = workSlot (8*k+i) :=
    (aRegs .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.r10
  have aR4 : (browA cur).getReg .x4 = 4096#64 :=
    (aRegs .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.r4
  have aR5 : (browA cur).getReg .x5 = workSlot (8*j+i) :=
    (aRegs .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.r5
  obtain ⟨bPc, bX5, bX10, m0, m8, m16, m24, bMem, bRegs⟩ :=
    browB_fields (browA cur) ((browA cur).getReg .x12) (workSlot (8*k+i)) aPc aR1 rfl aR10
  have runB := run_browB (browA cur) (8*k+i) (by omega) aPc aR10
  have keep (reg : Reg) (h6 : reg ≠ .x6) (h8 : reg ≠ .x8) (h11 : reg ≠ .x11) (h12 : reg ≠ .x12)
      (h13 : reg ≠ .x13) (h14 : reg ≠ .x14) (h5 : reg ≠ .x5) (h10 : reg ≠ .x10) :
      (browB (browA cur)).getReg reg = cur.getReg reg :=
    (bRegs reg h5 h8 h10 h11 h12 h13 h14).trans (aRegs reg h6 h8 h11 h12 h13 h14)
  have x5B : (browB (browA cur)).getReg .x5 = workSlot (8*j+(i+1)) := by
    rw [bX5, aR5, aR4, brow_next _ (by omega)]; rfl
  have x10B : (browB (browA cur)).getReg .x10 = workSlot (8*k+(i+1)) := by
    rw [bX10, aR4, brow_next _ (by omega)]; rfl
  have x3B : (browB (browA cur)).getReg .x3 = workSlot (8*j+n) := by
    rw [keep .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      inv.r3]
  let target : BitVec 64 := BitVec.ofNat 64 (4096 + 4 * (if i + 1 < n then 2002 else 2043))
  have runC : Runs Program.image (browB (browA cur)) ((browB (browA cur)).setPC target) 1 1 := by
    by_cases more : i + 1 < n
    · have ne : (browB (browA cur)).getReg .x5 ≠ (browB (browA cur)).getReg .x3 := by
        rw [x5B, x3B]; intro e
        have := congrArg BitVec.toNat e
        rw [workSlot_toNat _ (by omega), workSlot_toNat _ (by omega)] at this; omega
      have h := run_bne_taken (browB (browA cur)) 2042 .x5 .x3 (BitVec.ofInt 13 (-160)) bPc (by decide) rfl ne
      have e : (browB (browA cur)).pc + signExtend13 (BitVec.ofInt 13 (-160)) = target := by
        simp only [target, more, ite_true, bPc]; decide
      rwa [e] at h
    · have same : (browB (browA cur)).getReg .x5 = (browB (browA cur)).getReg .x3 := by
        rw [x5B, x3B, show i + 1 = n by omega]
      have h := run_bne_fall (browB (browA cur)) 2042 .x5 .x3 (BitVec.ofInt 13 (-160)) bPc (by decide) rfl same
      simpa only [target, more, ite_false] using h
  have frame (index : Nat) (hidx : index < 288) (ne : index ≠ 8*k+i) :
      SlotMemoryEq cur ((browB (browA cur)).setPC target) (workSlot index) := by
    intro offset ho
    rw [mem_pc, bMem _ (slots_ne index (8*k+i) offset 0 hidx (by omega) ho (by decide) ne)
      (slots_ne index (8*k+i) offset 8 hidx (by omega) ho (by decide) ne)
      (slots_ne index (8*k+i) offset 16 hidx (by omega) ho (by decide) ne)
      (slots_ne index (8*k+i) offset 24 hidx (by omega) ho (by decide) ne), aMem]
  refine ⟨(browB (browA cur)).setPC target, (runA.thenDo runB).thenDo runC, ?_⟩
  refine ⟨by simp only [pc_set, target], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_pc, keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), inv.r9]
  · rw [reg_pc, x5B]
  · rw [reg_pc, x10B]
  · rw [reg_pc, x3B]
  · rw [reg_pc, keep .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), inv.r4]
  · rw [reg_pc, keep .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), inv.r1]
  · intro reg main ne
    have nm (r : Reg) (hr : ¬ MainRegister r) : reg ≠ r := main_ne main r hr
    rw [reg_pc, keep reg (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister]))
      (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister]))
      (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister]))]
    exact inv.registers reg main ne
  · intro index hidx h259 h260 outside
    apply (inv.memory index hidx h259 h260 outside).trans
    apply frame index hidx
    have := outside i hi
    simpa [reduceRowWork] using this
  · intro col hc
    exact (inv.sourceStored col hc).frame (frame _ (by omega) (by omega))
  · intro col hc
    by_cases same : col = i
    · subst same
      simp only [Nat.lt_succ_self, ite_true]
      rw [← wInt]
      apply brow_stores
      · rw [mem_pc]; exact m0
      · rw [mem_pc]; exact m8
      · rw [mem_pc]; exact m16
      · rw [mem_pc]; exact m24
    · have stored := (inv.targetStored col hc).frame (frame _ (by omega) (by omega))
      have iff : (col < i + 1) = (col < i) := by apply propext; omega
      simp only [iff]
      exact stored

theorem browLoop (start cur : State) (k j n : Nat) (q : Int) (bs bt : Nat → Int)
    (hk : k < 8) (hj : j < 8) (hjk : j ≠ k) (hn : n ≤ 8)
    (inv0 : BRowInv start cur k j n 0 q bs bt)
    (bsBound : ∀ col, col < n → (bs col).natAbs ≤ 2^19)
    (btBound : ∀ col, col < n → (bt col).natAbs ≤ 2^52)
    (qbsBound : ∀ col, col < n → (q * bs col).natAbs ≤ 2^52) :
    ∀ m, m ≤ n → ∃ fin, Runs Program.image cur fin (41 * m) (44 * m) ∧ BRowInv start fin k j n m q bs bt := by
  intro m
  induction m with
  | zero => intro _; exact ⟨cur, Runs.zero _ _, inv0⟩
  | succ m ih =>
    intro hm
    obtain ⟨mid, run, inv⟩ := ih (by omega)
    obtain ⟨next, run2, inv2⟩ := browStep start mid k j n m q bs bt hk hj hjk hn (by omega) inv
      bsBound btBound qbsBound
    exact ⟨next, run.thenDo run2, inv2⟩

/-! ### Entry jump and exit -/

theorem brow_jal_fields (state : State) (off : BitVec 21) :
    (execInstrBr state (.JAL .x0 off)).pc = state.pc + signExtend21 off ∧
    (∀ address, (execInstrBr state (.JAL .x0 off)).getMem address = state.getMem address) ∧
    (∀ reg, (execInstrBr state (.JAL .x0 off)).getReg reg = state.getReg reg) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq,
    ↓reduceIte]
  refine ⟨?_, fun _ => ?_, fun reg => ?_⟩
  all_goals try (first | rfl | trivial)
  cases reg <;> simp_all [ExactDiv.reg_zero]

theorem brow_tail_fields (state : State) :
    (execInstrBr state (.ADDI .x21 .x18 0)).pc = state.pc + 4 ∧
    (execInstrBr state (.ADDI .x21 .x18 0)).getReg .x21 = state.getReg .x18 ∧
    (∀ address, (execInstrBr state (.ADDI .x21 .x18 0)).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x21 → (execInstrBr state (.ADDI .x21 .x18 0)).getReg reg = state.getReg reg) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq,
    ↓reduceIte, signExtend12, BitVec.add_zero]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  · simp
  · intro reg ne; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem shortWord_frame (a b : State) (address : BitVec 64)
    (same : ∀ x, b.getMem x = a.getMem x) : shortWord b address = shortWord a address := by
  unfold shortWord; simp only [same]

/-- The whole basis-row update `b_k -= q·b_j` (all `n` coordinates), entered at 215. -/
theorem run_reduceBasisRow (state : State) (k j n : Nat) (quotient : Int) (source target : Nat → Int)
    (positive : 0 < n) (limitBound : n ≤ 8) (hk : k < 8) (hj : j < 8) (different : j ≠ k)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*215))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (qStored : StoresInt state (temporarySlot 16) quotient)
    (sourceStored : ∀ col, col < n → StoresInt state (reduceRowSlot false j col) (source col))
    (targetStored : ∀ col, col < n → StoresInt state (reduceRowSlot false k col) (target col))
    (qBound : quotient.natAbs ≤ 2^29)
    (sourceBound : ∀ col, col < n → (source col).natAbs ≤ 2^19)
    (targetBound : ∀ col, col < n → (target col).natAbs ≤ 2^52)
    (productBound : ∀ col, col < n → (quotient*source col).natAbs ≤ 2^52) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 22 + 44 * n ∧
      ReduceRowProgress state finish false k j n n quotient source target := by
  have slotEq (r c : Nat) : reduceRowSlot false r c = workSlot (8 * r + c) := by
    rw [reduceRowSlot_work]; simp [reduceRowWork]
  -- entry jump
  let s1 := execInstrBr state (.JAL .x0 7072)
  have run1 : Runs Program.image state s1 1 1 :=
    Runs.ordinary (fetch_of_code Program.image state 215 _ (by decide) pc rfl) (by rfl)
  obtain ⟨p1, m1, g1⟩ := brow_jal_fields state 7072
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1983) := by
    show (execInstrBr state (.JAL .x0 7072)).pc = _
    rw [p1, pc]; decide
  -- setup
  have run2 := run_browPre s1 pc1
  obtain ⟨p2, x9, x5, x10, x3, x4, x1, m2, g2⟩ :=
    browPre_fields s1 k j n hk hj limitBound pc1 ((g1 _).trans rk) ((g1 _).trans rj) ((g1 _).trans rn)
  have qVal : shortWord s1 (workSlot 272) = BitVec.ofInt 64 quotient := by
    rw [shortWord_frame state s1 _ m1]
    obtain ⟨neg, dig, st, val⟩ := qStored
    rw [temporarySlot_work] at st
    rw [shortWord_value st (stores_length_le st 1 (by rw [val]; simp [limbBase]; omega)), val]
  have frame2 (address : BitVec 64) : SlotMemoryEq state (browPre s1) address := by
    intro offset _; rw [m2, m1]
  have inv0 : BRowInv state (browPre s1) k j n 0 quotient source target := by
    refine ⟨by simpa [positive] using p2, x9.trans qVal, x5, x10, x3, x4, x1, ?_, ?_, ?_, ?_⟩
    · intro reg main _
      have nm (r : Reg) (hr : ¬ MainRegister r) : reg ≠ r := main_ne main r hr
      rw [g2 reg (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister]))
        (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister]))
        (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister])), g1]
    · intro index _ _ _ _; exact frame2 _
    · intro col hc; rw [← slotEq]; exact (sourceStored col hc).frame (frame2 _)
    · intro col hc; simp only [Nat.not_lt_zero, ite_false]; rw [← slotEq]
      exact (targetStored col hc).frame (frame2 _)
  -- loop
  obtain ⟨fin, run3, inv⟩ := browLoop state (browPre s1) k j n quotient source target hk hj different limitBound
    inv0 sourceBound targetBound productBound n le_rfl
  have pc3 : fin.pc = BitVec.ofNat 64 (4096 + 4 * 2043) := by simpa using inv.pc
  -- tail
  let s4 := execInstrBr fin (.ADDI .x21 .x18 0)
  have run4 : Runs Program.image fin s4 1 1 :=
    Runs.ordinary (fetch_of_code Program.image fin 2043 _ (by decide) pc3 rfl) (by rfl)
  obtain ⟨p4, c4, m4, g4⟩ := brow_tail_fields fin
  let s5 := execInstrBr s4 (.JAL .x0 (BitVec.ofInt 21 (-7216)))
  have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 2044) := by
    show (execInstrBr fin (.ADDI .x21 .x18 0)).pc = _
    rw [p4, pc3]; decide
  have run5 : Runs Program.image s4 s5 1 1 :=
    Runs.ordinary (fetch_of_code Program.image s4 2044 _ (by decide) pc4 rfl) (by rfl)
  obtain ⟨p5, m5, g5⟩ := brow_jal_fields s4 (BitVec.ofInt 21 (-7216))
  have frame45 (address : BitVec 64) : SlotMemoryEq fin s5 address := by
    intro offset _; rw [m5, m4]
  refine ⟨s5, 1 + 19 + 41 * n + 1 + 1, 1 + 19 + 44 * n + 1 + 1,
    (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (execInstrBr s4 (.JAL .x0 (BitVec.ofInt 21 (-7216)))).pc = _
    rw [p5, pc4]; simp only [Nat.lt_irrefl, ite_false, reduceRowTailIndex, Bool.false_eq_true]; decide
  · show (execInstrBr s4 (.JAL .x0 (BitVec.ofInt 21 (-7216)))).getReg .x21 = _
    rw [g5, c4, inv.registers .x18 (by simp [MainRegister]) (by decide), rn]
  · rw [temporarySlot_work]
    have stored := qStored
    rw [temporarySlot_work] at stored
    exact (stored.frame (inv.memory 272 (by decide) (by decide) (by decide)
      (by intro col hc; simp [reduceRowWork]; omega))).frame (frame45 _)
  · intro col hc; rw [slotEq]; exact (inv.sourceStored col hc).frame (frame45 _)
  · intro col hc; rw [slotEq]; exact (inv.targetStored col hc).frame (frame45 _)
  · intro reg main ne
    show (execInstrBr s4 (.JAL .x0 (BitVec.ofInt 21 (-7216)))).getReg reg = _
    rw [g5, g4 reg ne]; exact inv.registers reg main ne
  · intro index hidx h259 h260 outside
    exact (inv.memory index hidx h259 h260 outside).trans (frame45 _)

end HermiteSVP.RiscvCandidate.MainExecution
