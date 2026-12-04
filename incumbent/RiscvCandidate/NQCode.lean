import RiscvCandidate.ExactDivRun
import RiscvCandidate.NQMath

/-!
Machine-level proof of the nearest-quotient block of size reduction (image index
1887 onward, entered from instruction 196). It reads `2a` from work slot 256 and
`d` from slot `192 + index`, estimates `⌊(|2a| - [a<0]) / d⌋` with one `DIVU` of
normalized top words, corrects it with one multiply-compare borrow chain, and
stores the rounded quotient in slot 272 before returning to instruction 214.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem lui512 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (512 : BitVec 20) <<< 12) = 0x200000#64 := by
  decide
theorem lui528 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (528 : BitVec 20) <<< 12) = 0x210000#64 := by
  decide
theorem lui448 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (448 : BitVec 20) <<< 12) = 0x1C0000#64 := by
  decide
theorem slot256 : workSlot 256 = 0x200000#64 := by decide
theorem slot272 : workSlot 272 = 0x210000#64 := by decide

theorem workSlot_toNat (i : Nat) (hi : i < 288) : (workSlot i).toNat = 0x100000 + 4096 * i := by
  unfold workSlot indexedSlot Program.basisBase
  rw [BitVec.toNat_ofNat]; omega

theorem dslot_eq (index : Nat) (hi : index ≤ 8) :
    (BitVec.ofNat 64 index <<< (12 : BitVec 6).toNat) + 0x1C0000#64 = workSlot (192 + index) := by
  apply BitVec.eq_of_toNat_eq
  rw [workSlot_toNat _ (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [show (12 : BitVec 6).toNat = 12 from rfl, Nat.shiftLeft_eq]
  omega

/-- A word address computed as `8·L + slot + offset`. -/
theorem addr8 (i L off : Nat) (hi : i < 288) (hL : 8 * L + off < 4096) :
    BitVec.ofNat 64 L * 8#64 + workSlot i + BitVec.ofNat 64 off = wordAddress (workSlot i) (8 * L + off) := by
  unfold wordAddress
  apply BitVec.eq_of_toNat_eq
  have := workSlot_toNat i hi
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, this]
  omega

/-! ### Entry -/

def nqEntryInstructions : List Instr :=
  [.LUI .x10 512, .SLLI .x11 .x24 12, .LUI .x15 448, .ADD .x11 .x11 .x15, .LD .x3 .x10 8, .LD .x4 .x11 8]
def nqEntryEnd (state : State) : State := nqEntryInstructions.foldl execInstrBr state

theorem nqEntryEnd_fields (state : State) (index : Nat) (hi : index ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1887))
    (r24 : state.getReg .x24 = BitVec.ofNat 64 index) :
    (nqEntryEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1893) ∧
    (nqEntryEnd state).getReg .x10 = workSlot 256 ∧
    (nqEntryEnd state).getReg .x11 = workSlot (192 + index) ∧
    (nqEntryEnd state).getReg .x3 = state.getMem (workSlot 256 + 8#64) ∧
    (nqEntryEnd state).getReg .x4 = state.getMem (workSlot (192 + index) + 8#64) ∧
    (∀ address, (nqEntryEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x15 →
      (nqEntryEnd state).getReg reg = state.getReg reg) := by
  have ds := dslot_eq index hi
  simp only [nqEntryEnd, nqEntryInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext8, lui512, lui448, r24,
    ds, slot256]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  all_goals try (intro reg h3 h4 h10 h11 h15; cases reg <;> simp_all [reg_zero]; done)

theorem run_nqEntry (state : State) (index : Nat) (hi : index ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1887))
    (r24 : state.getReg .x24 = BitVec.ofNat 64 index) :
    Runs Program.image state (nqEntryEnd state) 6 6 := by
  have ds := dslot_eq index hi
  have h := run_pathPriced nqEntryInstructions [1887,1888,1889,1890,1891,1892] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqEntryInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · refine load_valid _ _ _ _ 256 8 (by decide) (by decide) (by decide) ?_
        simp [nqEntryInstructions, execInstrBr, reg_pc, reg_set, ext8', lui512, slot256, wordAddress]
      · refine load_valid _ _ _ _ (192 + index) 8 (by omega) (by decide) (by decide) ?_
        simp only [nqEntryInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext8', lui448, r24, ds, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        rfl)
  exact h

theorem ult_ofNat64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem mask1_eq (L : Nat) (hL : L < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 L) (signExtend12 2) then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = if L < 2 then 0#64 else BitVec.allOnes 64 := by
  rw [show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 by decide, ult_ofNat64 _ _ hL (by norm_num),
    show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 by decide]
  by_cases h : L < 2
  · simp only [h, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide

theorem and_ite (x : BitVec 64) (p : Prop) [Decidable p] :
    (x &&& if p then 0#64 else BitVec.allOnes 64) = if p then 0#64 else x := by
  split
  · simp
  · exact BitVec.and_allOnes

theorem mask2_eq (L La : Nat) (hL : L < 2 ^ 64) (hLa : La < 2 ^ 64) :
    0#64 - (if BitVec.ult (BitVec.ofNat 64 L) (BitVec.ofNat 64 La) then (1 : BitVec 64) else 0) =
      if L < La then BitVec.allOnes 64 else 0#64 := by
  rw [ult_ofNat64 _ _ hL hLa]
  by_cases h : L < La
  · simp only [h, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide

theorem and_ite2 (x : BitVec 64) (p : Prop) [Decidable p] :
    (x &&& if p then BitVec.allOnes 64 else 0#64) = if p then x else 0#64 := by
  split
  · exact BitVec.and_allOnes
  · simp

set_option maxRecDepth 100000 in
theorem hi_lo (v a : Nat) (hv : v < 2 ^ 32) (ha : a < 2 ^ 32) :
    BitVec.ofNat 64 v <<< (32 : BitVec 6).toNat + BitVec.ofNat 64 a = BitVec.ofNat 64 (v * 2 ^ 32 + a) := by
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show (32 : BitVec 6).toNat = 32 from rfl,
    Nat.shiftLeft_eq, h32, h64] at *
  omega

/-! ### Header: top words and masks -/

def nqHeadInstructions : List Instr :=
  [.SLLI .x5 .x4 3, .ADD .x6 .x5 .x11, .ADD .x7 .x5 .x10, .LD .x8 .x6 8, .LD .x9 .x6 0, .LD .x12 .x7 16,
   .LD .x13 .x7 8, .LD .x14 .x7 0, .SLTIU .x15 .x4 2, .ADDI .x15 .x15 (BitVec.ofInt 12 (-1)),
   .AND .x9 .x9 .x15, .AND .x14 .x14 .x15, .SLTU .x3 .x4 .x3, .SUB .x3 .x0 .x3, .AND .x12 .x12 .x3,
   .SLLI .x12 .x12 32, .ADD .x12 .x12 .x13, .ADDI .x5 .x0 0]
def nqHeadEnd (state : State) : State := nqHeadInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem nqHeadEnd_fields (state : State) (index L La dtop d1 aL a1 a2 : Nat) (hi : index ≤ 8)
    (hL : 8 * L + 16 < 4096) (hLa : La < 4096)
    (hd1 : d1 < 2 ^ 32) (haL : aL < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1894))
    (r3 : state.getReg .x3 = BitVec.ofNat 64 La) (r4 : state.getReg .x4 = BitVec.ofNat 64 L)
    (r10 : state.getReg .x10 = workSlot 256) (r11 : state.getReg .x11 = workSlot (192 + index))
    (mdtop : state.getMem (wordAddress (workSlot (192 + index)) (8 * L + 8)) = BitVec.ofNat 64 dtop)
    (md1 : 2 ≤ L → state.getMem (wordAddress (workSlot (192 + index)) (8 * L + 0)) = BitVec.ofNat 64 d1)
    (maL : L < La → state.getMem (wordAddress (workSlot 256) (8 * L + 16)) = BitVec.ofNat 64 aL)
    (ma1 : state.getMem (wordAddress (workSlot 256) (8 * L + 8)) = BitVec.ofNat 64 a1)
    (ma2 : 2 ≤ L → state.getMem (wordAddress (workSlot 256) (8 * L + 0)) = BitVec.ofNat 64 a2) :
    (nqHeadEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1912) ∧
    (nqHeadEnd state).getReg .x8 = BitVec.ofNat 64 dtop ∧
    (nqHeadEnd state).getReg .x9 = BitVec.ofNat 64 (if 2 ≤ L then d1 else 0) ∧
    (nqHeadEnd state).getReg .x14 = BitVec.ofNat 64 (if 2 ≤ L then a2 else 0) ∧
    (nqHeadEnd state).getReg .x12 = BitVec.ofNat 64 ((if L < La then aL else 0) * 2 ^ 32 + a1) ∧
    (nqHeadEnd state).getReg .x3 = (if L < La then BitVec.allOnes 64 else 0#64) ∧
    (nqHeadEnd state).getReg .x5 = BitVec.ofNat 64 0 ∧
    (∀ address, (nqHeadEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x12 →
      reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → (nqHeadEnd state).getReg reg = state.getReg reg) := by
  have A8 := addr8 (192 + index) L 8 (by omega) (by omega)
  have A0 := addr8 (192 + index) L 0 (by omega) (by omega)
  have B16 := addr8 256 L 16 (by omega) (by omega)
  have B8 := addr8 256 L 8 (by omega) (by omega)
  have B0 := addr8 256 L 0 (by omega) (by omega)
  have m1 := mask1_eq L (by omega)
  have m2 := mask2_eq L La (by omega) (by omega)
  simp only [nqHeadEnd, nqHeadInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext16, reg_zero,
    shl3, r3, r4, r10, r11, A8, A0, B16, B8, B0, m1, m2, and_ite, and_ite2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · rfl
  · exact mdtop
  · by_cases h : L < 2
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega), md1 (by omega)]
  · by_cases h : L < 2
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega), ma2 (by omega)]
  · rw [ma1]
    by_cases h : L < La
    · rw [if_pos h, if_pos h, maL h]; exact hi_lo _ _ haL ha1
    · rw [if_neg h, if_neg h]; exact hi_lo 0 _ (by norm_num) ha1
  · first | trivial | rfl
  · first | trivial | rfl
  · first | trivial | rfl
  · intro reg h3 h5 h6 h7 h8 h9 h12 h13 h14 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_nqHead (state : State) (index L : Nat) (hi : index ≤ 8) (hL : 8 * L + 16 < 4088)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1894))
    (r4 : state.getReg .x4 = BitVec.ofNat 64 L)
    (r10 : state.getReg .x10 = workSlot 256) (r11 : state.getReg .x11 = workSlot (192 + index)) :
    Runs Program.image state (nqHeadEnd state) 18 18 := by
  have A8 := addr8 (192 + index) L 8 (by omega) (by omega)
  have A0 := addr8 (192 + index) L 0 (by omega) (by omega)
  have B16 := addr8 256 L 16 (by omega) (by omega)
  have B8 := addr8 256 L 8 (by omega) (by omega)
  have B0 := addr8 256 L 0 (by omega) (by omega)
  have h := run_pathPriced nqHeadInstructions
    [1894,1895,1896,1897,1898,1899,1900,1901,1902,1903,1904,1905,1906,1907,1908,1909,1910,1911] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqHeadInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · rfl
      · rfl
      · refine load_valid _ _ _ _ (192 + index) (8 * L + 8) (by omega) (by omega) (by omega) ?_
        simp only [nqHeadInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext8', shl3, r4, r10, r11, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        exact A8
      · refine load_valid _ _ _ _ (192 + index) (8 * L + 0) (by omega) (by omega) (by omega) ?_
        simp only [nqHeadInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext0', shl3, r4, r10, r11, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        exact A0
      · refine load_valid _ _ _ _ 256 (8 * L + 16) (by decide) (by omega) (by omega) ?_
        simp only [nqHeadInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext16', shl3, r4, r10, r11, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        exact B16
      · refine load_valid _ _ _ _ 256 (8 * L + 8) (by decide) (by omega) (by omega) ?_
        simp only [nqHeadInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext8', shl3, r4, r10, r11, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        exact B8
      · refine load_valid _ _ _ _ 256 (8 * L + 0) (by decide) (by omega) (by omega) ?_
        simp only [nqHeadInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext0', shl3, r4, r10, r11, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        exact B0
      all_goals rfl)
  exact h

/-! ### Leading-zero count -/

def nqStage (sh lg : BitVec 6) : List Instr :=
  [.SRLI .x13 .x8 sh, .SLTIU .x13 .x13 1, .SLLI .x13 .x13 lg, .SLL .x8 .x8 .x13, .ADD .x5 .x5 .x13]

theorem ushr_ofNat (v n : Nat) (hv : v < 2 ^ 64) : BitVec.ofNat 64 v >>> n = BitVec.ofNat 64 (v / 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hv)]

theorem shl_ofNat (v n : Nat) (h : v * 2 ^ n < 2 ^ 64) : BitVec.ofNat 64 v <<< n = BitVec.ofNat 64 (v * 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have hv : v < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.shiftLeft_eq]

theorem clzStep_lt (k v t : Nat) (hk : k ≤ 32) (hv : v < 2 ^ 32) :
    (NQMath.clzStep k (v, t)).1 < 2 ^ 32 ∧ (NQMath.clzStep k (v, t)).2 ≤ t + k := by
  unfold NQMath.clzStep
  by_cases h : v / 2 ^ (32 - k) = 0
  · simp only [h, ↓reduceIte]
    have : v < 2 ^ (32 - k) := by
      rcases Nat.lt_or_ge v (2 ^ (32 - k)) with h' | h'
      · exact h'
      · have := Nat.div_pos h' (by positivity); omega
    refine ⟨?_, le_refl _⟩
    calc v * 2 ^ k < 2 ^ (32 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right this (by positivity)
      _ = 2 ^ 32 := by rw [← pow_add]; congr 1; omega
  · simp only [h, ↓reduceIte]; omega

set_option maxRecDepth 100000 in
theorem nqStage_fields (state : State) (sh lg : BitVec 6) (k v t p : Nat) (hk : 2 ^ lg.toNat = k)
    (hk16 : k ≤ 16) (hsh : sh.toNat = 32 - k) (hv : v < 2 ^ 32) (ht : t < 64) (hp : p < 2 ^ 40)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * p))
    (r8 : state.getReg .x8 = BitVec.ofNat 64 v) (r5 : state.getReg .x5 = BitVec.ofNat 64 t) :
    ((nqStage sh lg).foldl execInstrBr state).getReg .x8 = BitVec.ofNat 64 (NQMath.clzStep k (v, t)).1 ∧
    ((nqStage sh lg).foldl execInstrBr state).getReg .x5 = BitVec.ofNat 64 (NQMath.clzStep k (v, t)).2 ∧
    ((nqStage sh lg).foldl execInstrBr state).pc = BitVec.ofNat 64 (4096 + 4 * (p + 5)) ∧
    (∀ address, ((nqStage sh lg).foldl execInstrBr state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x13 →
      ((nqStage sh lg).foldl execInstrBr state).getReg reg = state.getReg reg) := by
  simp only [nqStage, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r8, r5, pc, ult_one]
  rw [hsh, ushr_ofNat v _ (by omega)]
  have hkpos : 1 ≤ k := by rw [← hk]; exact Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_, fun _ => by first | trivial | rfl, ?_⟩
  · unfold NQMath.clzStep
    by_cases h : v / 2 ^ (32 - k) = 0
    · try simp only [h, ↓reduceIte]
      try simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, decide_true, ↓reduceIte]
      have e : ((1 : BitVec 64) <<< lg.toNat).toNat % 64 = k := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hk]
        have : 2 ^ lg.toNat ≤ 16 := by omega
        have h1 : (1 : BitVec 64).toNat = 1 := rfl
        rw [h1]; omega
      rw [e]
      apply shl_ofNat
      have := (clzStep_lt k v t (by omega) hv).1
      unfold NQMath.clzStep at this; simp only [h, ↓reduceIte] at this; omega
    · have hne : BitVec.ofNat 64 (v / 2 ^ (32 - k)) ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at this
        exact h this
      simp only [h, ↓reduceIte, hne, decide_false, Bool.false_eq_true]
      simp
  · unfold NQMath.clzStep
    by_cases h : v / 2 ^ (32 - k) = 0
    · try simp only [h, ↓reduceIte]
      try simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, decide_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hk]
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      simp only [BitVec.toNat_ofNat, h1]
      have : 2 ^ lg.toNat ≤ 16 := by omega
      omega
    · have hne : BitVec.ofNat 64 (v / 2 ^ (32 - k)) ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at this
        exact h this
      simp only [h, ↓reduceIte, hne, decide_false, Bool.false_eq_true]
      simp
  · apply BitVec.eq_of_toNat_eq
    have h4 : (4 : BitVec 64).toNat = 4 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4]
    omega
  · intro reg h5 h8 h13; cases reg <;> simp_all [reg_zero]

theorem nq_jal_fields (state : State) (off : BitVec 21) :
    (execInstrBr state (.JAL .x0 off)).pc = state.pc + signExtend21 off ∧
    (∀ address, (execInstrBr state (.JAL .x0 off)).getMem address = state.getMem address) ∧
    (∀ reg, (execInstrBr state (.JAL .x0 off)).getReg reg = state.getReg reg) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq,
    ↓reduceIte]
  refine ⟨?_, fun _ => ?_, fun reg => ?_⟩
  all_goals try (first | rfl | trivial)
  cases reg <;> simp_all [reg_zero]

/-- Four stages leave the top divisor limb in `[2^30, 2^32)`, which the estimate needs; the fifth
stage's words (1932..1936) are skipped by a jump. -/
def nqStagesInstructions : List Instr :=
  nqStage 16 4 ++ nqStage 24 3 ++ nqStage 28 2 ++ nqStage 30 1 ++ [.JAL .x0 20]
def nqStagesEnd (state : State) : State := nqStagesInstructions.foldl execInstrBr state

theorem nqStages_fields (state : State) (v : Nat) (hv : v < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1912))
    (r8 : state.getReg .x8 = BitVec.ofNat 64 v) (r5 : state.getReg .x5 = BitVec.ofNat 64 0) :
    (nqStagesEnd state).getReg .x8 = BitVec.ofNat 64 (NQMath.clzAll v).1 ∧
    (nqStagesEnd state).getReg .x5 = BitVec.ofNat 64 (NQMath.clzAll v).2 ∧
    (nqStagesEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1937) ∧
    (∀ address, (nqStagesEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x13 → (nqStagesEnd state).getReg reg = state.getReg reg) := by
  unfold nqStagesEnd nqStagesInstructions
  simp only [List.foldl_append]
  obtain ⟨a1, b1, c1, d1, e1⟩ := nqStage_fields state 16 4 16 v 0 1912 rfl (by norm_num) rfl hv (by norm_num)
    (by norm_num) pc r8 r5
  set s1 := (nqStage 16 4).foldl execInstrBr state
  have l1 := clzStep_lt 16 v 0 (by norm_num) hv
  set p1 := NQMath.clzStep 16 (v, 0)
  obtain ⟨a2, b2, c2, d2, e2⟩ := nqStage_fields s1 24 3 8 p1.1 p1.2 1917 rfl (by norm_num) rfl l1.1 (by omega)
    (by norm_num) c1 a1 b1
  set s2 := (nqStage 24 3).foldl execInstrBr s1
  have l2 := clzStep_lt 8 p1.1 p1.2 (by norm_num) l1.1
  set p2 := NQMath.clzStep 8 (p1.1, p1.2)
  obtain ⟨a3, b3, c3, d3, e3⟩ := nqStage_fields s2 28 2 4 p2.1 p2.2 1922 rfl (by norm_num) rfl l2.1 (by omega)
    (by norm_num) c2 a2 b2
  set s3 := (nqStage 28 2).foldl execInstrBr s2
  have l3 := clzStep_lt 4 p2.1 p2.2 (by norm_num) l2.1
  set p3 := NQMath.clzStep 4 (p2.1, p2.2)
  obtain ⟨a4, b4, c4, d4, e4⟩ := nqStage_fields s3 30 1 2 p3.1 p3.2 1927 rfl (by norm_num) rfl l3.1 (by omega)
    (by norm_num) c3 a3 b3
  set s4 := (nqStage 30 1).foldl execInstrBr s3
  have l4 := clzStep_lt 2 p3.1 p3.2 (by norm_num) l3.1
  set p4 := NQMath.clzStep 2 (p3.1, p3.2)
  obtain ⟨j1, j2, j3⟩ := nq_jal_fields s4 20
  simp only [List.foldl_cons, List.foldl_nil]
  refine ⟨by rw [j3]; exact a4, by rw [j3]; exact b4, by rw [j1, c4]; decide, ?_, ?_⟩
  · intro address; rw [j2, d4, d3, d2, d1]
  · intro reg h5 h8 h13
    rw [j3, e4 reg h5 h8 h13, e3 reg h5 h8 h13, e2 reg h5 h8 h13, e1 reg h5 h8 h13]

theorem run_nqStages (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1912)) :
    Runs Program.image state (nqStagesEnd state) 21 21 := by
  apply run_path nqStagesInstructions
    [1912,1913,1914,1915,1916,1917,1918,1919,1920,1921,1922,1923,1924,1925,1926,1927,1928,1929,1930,1931,
     1932] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [nqStagesInstructions, nqStage, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

end HermiteSVP.RiscvCandidate.ExactDiv
