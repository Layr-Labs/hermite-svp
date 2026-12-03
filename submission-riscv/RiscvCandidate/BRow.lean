import RiscvCandidate.MainReduceRowLoop
import RiscvCandidate.MainReduceBasisFast
import RiscvCandidate.ExactDivCode
import RiscvCandidate.ProgramSetWordStored
import RiscvCandidate.ProgramFast

/-!
Size reduction of one basis row in a single block.

Instruction 215 jumps to a block at image index 1983. The block decodes the
one-limb quotient once, then runs one loop over the `n` coordinates of the row.
During the LLL loop every basis coordinate is one signed 64-bit word at offset 0
of its slot (`ShadowStored`), so each coordinate costs one load of the source,
one `MUL`, one load, one `SUB` and one store of the target (11 cycles).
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

/-- Signed value of a slot holding exactly one limb (no length mask). -/
def oneWord (state : State) (address : BitVec 64) : BitVec 64 :=
  (state.getMem (address + signExtend12 16) ^^^ (0#64 - state.getMem (address + signExtend12 0))) -
    (0#64 - state.getMem (address + signExtend12 0))

theorem oneWord_eq (state : State) (address : BitVec 64)
    (one : state.getMem (address + signExtend12 8) = 1#64) : oneWord state address = shortWord state address := by
  unfold oneWord shortWord
  rw [one, show (0#64 - 1#64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]

def browPreInstructions : List Instr :=
  [.LUI .x7 528, .LD .x9 .x7 16, .LD .x8 .x7 0,
   .SUB .x8 .x0 .x8, .XOR .x9 .x9 .x8, .SUB .x16 .x9 .x8, .SLLI .x5 .x20 15, .LUI .x15 256,
   .ADD .x5 .x5 .x15, .SLLI .x10 .x19 15, .ADD .x10 .x10 .x15, .LUI .x4 1, .SLLI .x3 .x18 12,
   .ADD .x3 .x3 .x5]
def browPre (state : State) : State := browPreInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem browPre_fields (state : State) (k j n : Nat) (hk : k < 8) (hj : j < 8) (hn : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1988))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rn : state.getReg .x18 = BitVec.ofNat 64 n) :
    (browPre state).pc = BitVec.ofNat 64 (4096 + 4 * 2002) ∧
    (browPre state).getReg .x16 = oneWord state (workSlot 272) ∧
    (browPre state).getReg .x5 = workSlot (8 * j + 0) ∧
    (browPre state).getReg .x10 = workSlot (8 * k + 0) ∧
    (browPre state).getReg .x3 = workSlot (8 * j + n) ∧
    (browPre state).getReg .x4 = 4096#64 ∧
    (∀ address, (browPre state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x16 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x10 → reg ≠ .x15 → (browPre state).getReg reg = state.getReg reg) := by
  simp only [browPre, browPreInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, rk, rj, rn,
    brow_lui528, brow_lui256, brow_lui1, brow_rowAddr j hj, brow_rowAddr k hk, brow_endAddr j n hj hn,
    ExactDiv.reg_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · decide
  · rfl
  · rfl
  · rfl
  · first | rfl | trivial
  · first | rfl | trivial
  · first | rfl | trivial
  · intro reg h16 h3 h4 h5 h7 h8 h9 h10 h15; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_browPre (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1988)) :
    Runs Program.image state (browPre state) 14 14 := by
  have h := run_pathPriced browPreInstructions
    [1988,1989,1990,1991,1992,1993,1994,1995,1996,1997,1998,1999,2000,2001]
    state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [browPreInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · refine load_valid _ _ _ _ 272 16 (by decide) (by decide) (by decide) ?_
        simp only [browPreInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, brow_lui528]
        decide
      · refine load_valid _ _ _ _ 272 0 (by decide) (by decide) (by decide) ?_
        simp only [browPreInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, brow_lui528]
        decide
      all_goals rfl)
  exact h

/-! ### Loop body, part A: decode, multiply, subtract -/


/-! ### Canonical store of a signed word (used by the exit conversion) -/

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

/-! ### Shadow loop body -/

def bsInstructions : List Instr :=
  [.LD .x6 .x5 0, .MUL .x6 .x6 .x16, .LD .x12 .x10 0, .SUB .x12 .x12 .x6, .SD .x10 .x12 0,
   .ADD .x5 .x5 .x4, .ADD .x10 .x10 .x4]
def bsBody (state : State) : State := bsInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem bsBody_fields (state : State) (S T : BitVec 64) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2002))
    (r5 : state.getReg .x5 = S) (r10 : state.getReg .x10 = T) :
    (bsBody state).pc = BitVec.ofNat 64 (4096 + 4 * 2009) ∧
    (bsBody state).getReg .x5 = S + state.getReg .x4 ∧
    (bsBody state).getReg .x10 = T + state.getReg .x4 ∧
    (∀ address, (bsBody state).getMem address =
      if address = T then state.getMem T - state.getMem S * state.getReg .x16 else state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x12 → (bsBody state).getReg reg = state.getReg reg) := by
  simp only [bsBody, bsInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, ExactDiv.reg_setMem, ExactDiv.mem_set, reduceCtorEq, ↓reduceIte, pc,
    ExactDiv.reg_zero, ext0, BitVec.add_zero, r5, r10]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  · decide
  · first | rfl | trivial
  · first | rfl | trivial
  · first | rfl | trivial
  · intro reg h5 h6 h10 h12; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_bsBody (state : State) (S T : Nat) (hS : S < 288) (hT : T < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2002))
    (r5 : state.getReg .x5 = workSlot S) (r10 : state.getReg .x10 = workSlot T) :
    Runs Program.image state (bsBody state) 7 10 := by
  have h := run_pathPriced bsInstructions [2002,2003,2004,2005,2006,2007,2008] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [bsInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact slot_load _ _ _ _ S hS (by simpa [bsInstructions] using r5) (by decide)
      · rfl
      · exact slot_load _ _ _ _ T hT (by simp [bsInstructions, execInstrBr, reg_pc, reg_set, r10]) (by decide)
      · rfl
      · exact slot_store _ _ _ _ T hT (by simp [bsInstructions, execInstrBr, reg_pc, reg_set, r10]) (by decide)
      · rfl
      · rfl)
  exact h

theorem shadow_mulsub (a b c : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b * BitVec.ofInt 64 c = BitVec.ofInt 64 (a - c*b) := by
  rw [← BitVec.ofInt_mul, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg,
    Int.mul_comm]

theorem workSlot_inj (a b : Nat) (ha : a < 288) (hb : b < 288) (h : workSlot a = workSlot b) : a = b := by
  have := congrArg BitVec.toNat h
  rw [workSlot_toNat _ ha, workSlot_toNat _ hb] at this; omega

structure BRowInv (start cur : State) (k j n i : Nat) (q : Int) (bs bt : Nat → Int) : Prop where
  pc : cur.pc = BitVec.ofNat 64 (4096 + 4 * (if i < n then 2002 else 2010))
  r16 : cur.getReg .x16 = BitVec.ofInt 64 q
  r5 : cur.getReg .x5 = workSlot (8 * j + i)
  r10 : cur.getReg .x10 = workSlot (8 * k + i)
  r3 : cur.getReg .x3 = workSlot (8 * j + n)
  r4 : cur.getReg .x4 = 4096#64
  registers : RowRegisters start cur
  memory : RowMemory start cur false k n
  source : ∀ col, col < n → cur.getMem (workSlot (8 * j + col)) = BitVec.ofInt 64 (bs col)
  target : ∀ col, col < n → cur.getMem (workSlot (8 * k + col)) =
    BitVec.ofInt 64 (if col < i then bt col - q * bs col else bt col)

theorem browStep (start cur : State) (k j n i : Nat) (q : Int) (bs bt : Nat → Int)
    (hk : k < 8) (hj : j < 8) (hjk : j ≠ k) (hn : n ≤ 8) (hi : i < n)
    (inv : BRowInv start cur k j n i q bs bt) :
    ∃ next, Runs Program.image cur next 8 11 ∧ BRowInv start next k j n (i+1) q bs bt := by
  have pcA : cur.pc = BitVec.ofNat 64 (4096 + 4 * 2002) := by simpa [hi] using inv.pc
  have runA := run_bsBody cur (8*j+i) (8*k+i) (by omega) (by omega) pcA inv.r5 inv.r10
  obtain ⟨aPc, aX5, aX10, aMem, aRegs⟩ := bsBody_fields cur _ _ pcA inv.r5 inv.r10
  have x5B : (bsBody cur).getReg .x5 = workSlot (8*j+(i+1)) := by
    rw [aX5, inv.r4, brow_next _ (by omega)]; rfl
  have x10B : (bsBody cur).getReg .x10 = workSlot (8*k+(i+1)) := by
    rw [aX10, inv.r4, brow_next _ (by omega)]; rfl
  have keep (reg : Reg) (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h10 : reg ≠ .x10) (h12 : reg ≠ .x12) :
      (bsBody cur).getReg reg = cur.getReg reg := aRegs reg h5 h6 h10 h12
  have x3B : (bsBody cur).getReg .x3 = workSlot (8*j+n) := by
    rw [keep .x3 (by decide) (by decide) (by decide) (by decide), inv.r3]
  let target : BitVec 64 := BitVec.ofNat 64 (4096 + 4 * (if i + 1 < n then 2002 else 2010))
  have runC : Runs Program.image (bsBody cur) ((bsBody cur).setPC target) 1 1 := by
    by_cases more : i + 1 < n
    · have ne : (bsBody cur).getReg .x5 ≠ (bsBody cur).getReg .x3 := by
        rw [x5B, x3B]; intro e
        have := workSlot_inj _ _ (by omega) (by omega) e; omega
      have h := run_bne_taken (bsBody cur) 2009 .x5 .x3 (BitVec.ofInt 13 (-28)) aPc (by decide) rfl ne
      have e : (bsBody cur).pc + signExtend13 (BitVec.ofInt 13 (-28)) = target := by
        simp only [target, more, ite_true, aPc]; decide
      rwa [e] at h
    · have same : (bsBody cur).getReg .x5 = (bsBody cur).getReg .x3 := by
        rw [x5B, x3B, show i + 1 = n by omega]
      have h := run_bne_fall (bsBody cur) 2009 .x5 .x3 (BitVec.ofInt 13 (-28)) aPc (by decide) rfl same
      simpa only [target, more, ite_false] using h
  have frame (index : Nat) (hidx : index < 288) (ne : index ≠ 8*k+i) :
      SlotMemoryEq cur ((bsBody cur).setPC target) (workSlot index) := by
    intro offset ho
    rw [mem_pc, aMem, if_neg]
    have := slots_ne index (8*k+i) offset 0 hidx (by omega) ho (by decide) ne
    simpa [wordAddress] using this
  have cell : ((bsBody cur).setPC target).getMem (workSlot (8*k+i)) =
      BitVec.ofInt 64 (bt i - q * bs i) := by
    rw [mem_pc, aMem, if_pos rfl, inv.r16]
    have t := inv.target i hi
    simp only [Nat.lt_irrefl, ite_false] at t
    rw [t, inv.source i hi, shadow_mulsub]
  refine ⟨(bsBody cur).setPC target, runA.thenDo runC, ?_⟩
  refine ⟨by simp only [pc_set, target], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_pc, keep .x16 (by decide) (by decide) (by decide) (by decide), inv.r16]
  · rw [reg_pc, x5B]
  · rw [reg_pc, x10B]
  · rw [reg_pc, x3B]
  · rw [reg_pc, keep .x4 (by decide) (by decide) (by decide) (by decide), inv.r4]
  · intro reg main ne
    have nm (r : Reg) (hr : ¬ MainRegister r) : reg ≠ r := main_ne main.1 r hr
    rw [reg_pc, keep reg (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister]))
      (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister]))]
    exact inv.registers reg main ne
  · intro index hidx h259 h260 outside
    apply (inv.memory index hidx h259 h260 outside).trans
    apply frame index hidx
    have := outside i hi
    simpa [reduceRowWork] using this
  · intro col hc
    have f := frame (8*j+col) (by omega) (by omega) 0 (by decide)
    simp only [wordAddress, BitVec.add_zero] at f
    rw [f]; exact inv.source col hc
  · intro col hc
    by_cases same : col = i
    · subst same
      simp only [Nat.lt_succ_self, ite_true]
      exact cell
    · have f := frame (8*k+col) (by omega) (by omega) 0 (by decide)
      rw [show wordAddress (workSlot (8 * k + col)) 0 = workSlot (8*k+col) by simp [wordAddress]] at f
      have iff : (col < i + 1) ↔ (col < i) := by omega
      rw [f, inv.target col hc]
      simp only [iff]

theorem browLoop (start cur : State) (k j n : Nat) (q : Int) (bs bt : Nat → Int)
    (hk : k < 8) (hj : j < 8) (hjk : j ≠ k) (hn : n ≤ 8)
    (inv0 : BRowInv start cur k j n 0 q bs bt) :
    ∀ m, m ≤ n → ∃ fin, Runs Program.image cur fin (8 * m) (11 * m) ∧ BRowInv start fin k j n m q bs bt := by
  intro m
  induction m with
  | zero => intro _; exact ⟨cur, Runs.zero _ _, inv0⟩
  | succ m ih =>
    intro hm
    obtain ⟨mid, run, inv⟩ := ih (by omega)
    obtain ⟨next, run2, inv2⟩ := browStep start mid k j n m q bs bt hk hj hjk hn (by omega) inv
    exact ⟨next, run.thenDo run2, inv2⟩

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


/-- Result of the basis-row update: the target row's shadow words hold `bt - q·bs`. -/
structure BasisRowProgress (start finish : State) (k n : Nat) (quotient : Int) (source target : Nat → Int) :
    Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * 240)
  counter : finish.getReg .x21 = BitVec.ofNat 64 n
  qReg : finish.getReg .x16 = BitVec.ofInt 64 quotient
  quotientStored : StoresInt finish (temporarySlot 16) quotient
  targetStored : ∀ col, col < n → finish.getMem (basisSlot k col) =
    BitVec.ofInt 64 (target col - quotient * source col)
  registers : RowRegisters start finish
  memory : RowMemory start finish false k n

/-- The whole basis-row update `b_k -= q·b_j` (all `n` coordinates), entered at 215. -/
theorem run_reduceBasisRow (state : State) (k j n : Nat) (quotient : Int) (source target : Nat → Int)
    (positive : 0 < n) (limitBound : n ≤ 8) (hk : k < 8) (hj : j < 8) (different : j ≠ k)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*215))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (qStored : StoresInt state (temporarySlot 16) quotient) (qnz : quotient ≠ 0)
    (sourceStored : ∀ col, col < n → state.getMem (basisSlot j col) = BitVec.ofInt 64 (source col))
    (targetStored : ∀ col, col < n → state.getMem (basisSlot k col) = BitVec.ofInt 64 (target col))
    (qBound : quotient.natAbs ≤ 2^29) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 17 + 11 * n ∧
      BasisRowProgress state finish k n quotient source target := by
  -- entry jump
  let s1 := execInstrBr state (.JAL .x0 7092)
  have run1 : Runs Program.image state s1 1 1 :=
    Runs.ordinary (fetch_fast Program.image state 215 _ (by decide) pc rfl) (by rfl)
  obtain ⟨p1, m1, g1⟩ := brow_jal_fields state 7092
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1988) := by
    show (execInstrBr state (.JAL .x0 7092)).pc = _
    rw [p1, pc]; decide
  -- setup
  have run2 := run_browPre s1 pc1
  obtain ⟨p2, x16, x5, x10, x3, x4, m2, g2⟩ :=
    browPre_fields s1 k j n hk hj limitBound pc1 ((g1 _).trans rk) ((g1 _).trans rj) ((g1 _).trans rn)
  have qVal : oneWord s1 (workSlot 272) = BitVec.ofInt 64 quotient := by
    obtain ⟨neg, dig, st, val⟩ := qStored
    rw [temporarySlot_work] at st
    have short := stores_length_le st 1 (by rw [val]; simp [limbBase]; omega)
    have one : dig.length = 1 := by
      rcases Nat.lt_or_ge dig.length 1 with h | h
      · have e : dig = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst e; exfalso; apply qnz; rw [← val]; simp [signedLimbValue, limbValue]
      · omega
    rw [oneWord_eq s1 _ (by rw [m1, show signExtend12 (8 : BitVec 12) = (8 : BitVec 64) by decide]; have := st.2.1; rw [one] at this; exact this),
      shortWord_frame state s1 _ m1, shortWord_value st short, val]
  have frame2 (address : BitVec 64) : SlotMemoryEq state (browPre s1) address := by
    intro offset _; rw [m2, m1]
  have inv0 : BRowInv state (browPre s1) k j n 0 quotient source target := by
    refine ⟨by simpa [positive] using p2, x16.trans qVal, x5, x10, x3, x4, ?_, ?_, ?_, ?_⟩
    · intro reg main _
      have nm (r : Reg) (hr : ¬ MainRegister r) : reg ≠ r := main_ne main.1 r hr
      rw [g2 reg main.2.1 (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister]))
        (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister]))
        (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister])) (nm _ (by simp [MainRegister])), g1]
    · intro index _ _ _ _; exact frame2 _
    · intro col hc; rw [m2, m1]; exact sourceStored col hc
    · intro col hc; simp only [Nat.not_lt_zero, ite_false]; rw [m2, m1]; exact targetStored col hc
  -- loop
  obtain ⟨fin, run3, inv⟩ := browLoop state (browPre s1) k j n quotient source target hk hj different limitBound
    inv0 n le_rfl
  have pc3 : fin.pc = BitVec.ofNat 64 (4096 + 4 * 2010) := by simpa using inv.pc
  -- tail
  let s4 := execInstrBr fin (.ADDI .x21 .x18 0)
  have run4 : Runs Program.image fin s4 1 1 :=
    Runs.ordinary (fetch_fast Program.image fin 2010 _ (by decide) pc3 rfl) (by rfl)
  obtain ⟨p4, c4, m4, g4⟩ := brow_tail_fields fin
  let s5 := execInstrBr s4 (.JAL .x0 (BitVec.ofInt 21 (-7084)))
  have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 2011) := by
    show (execInstrBr fin (.ADDI .x21 .x18 0)).pc = _
    rw [p4, pc3]; decide
  have run5 : Runs Program.image s4 s5 1 1 :=
    Runs.ordinary (fetch_fast Program.image s4 2011 _ (by decide) pc4 rfl) (by rfl)
  obtain ⟨p5, m5, g5⟩ := brow_jal_fields s4 (BitVec.ofInt 21 (-7084))
  have frame45 (address : BitVec 64) : SlotMemoryEq fin s5 address := by
    intro offset _; rw [m5, m4]
  refine ⟨s5, 1 + 14 + 8 * n + 1 + 1, 1 + 14 + 11 * n + 1 + 1,
    (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (execInstrBr s4 (.JAL .x0 (BitVec.ofInt 21 (-7084)))).pc = _
    rw [p5, pc4]; decide
  · show (execInstrBr s4 (.JAL .x0 (BitVec.ofInt 21 (-7084)))).getReg .x21 = _
    rw [g5, c4, inv.registers .x18 (by simp [MainRegister]) (by decide), rn]
  · show (execInstrBr s4 (.JAL .x0 (BitVec.ofInt 21 (-7084)))).getReg .x16 = _
    rw [g5, g4 .x16 (by decide), inv.r16]
  · rw [temporarySlot_work]
    have stored := qStored
    rw [temporarySlot_work] at stored
    exact (stored.frame (inv.memory 272 (by decide) (by decide) (by decide)
      (by intro col hc; simp [reduceRowWork]; omega))).frame (frame45 _)
  · intro col hc
    rw [basisSlot_work, shadow_of_frame (frame45 _), inv.target col hc]
    simp [hc]
  · intro reg main ne
    show (execInstrBr s4 (.JAL .x0 (BitVec.ofInt 21 (-7084)))).getReg reg = _
    rw [g5, g4 reg ne]; exact inv.registers reg main ne
  · intro index hidx h259 h260 outside
    exact (inv.memory index hidx h259 h260 outside).trans (frame45 _)

end HermiteSVP.RiscvCandidate.MainExecution
