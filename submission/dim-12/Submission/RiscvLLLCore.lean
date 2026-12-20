import Submission.BigInt20Div2
import Submission.MathLLLSwap

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

-- ============================================================================
-- 1. Scratch-Only Memory Preservation & Multi-Slot Non-Interference
-- ============================================================================

def MemOnlyScratch (s0 : Nat) (s1 s2 : State) : Prop :=
  ∀ a : Word, (∀ slot < NUM_SLOTS, ∀ j < LIMBS, a ≠ word (slotAddr s0 slot + 8 * j)) →
    s2.getMem a = s1.getMem a

theorem MemOnlyScratch.refl (s0 : Nat) (s : State) : MemOnlyScratch s0 s s :=
  fun _ _ => rfl

theorem MemOnlyScratch.trans {s0 : Nat} {s1 s2 s3 : State}
    (h1 : MemOnlyScratch s0 s1 s2) (h2 : MemOnlyScratch s0 s2 s3) :
    MemOnlyScratch s0 s1 s3 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

theorem MemOnlyScratch.of_memEq {s0 : Nat} {s1 s2 : State}
    (h : ∀ a : Word, s2.getMem a = s1.getMem a) : MemOnlyScratch s0 s1 s2 :=
  fun a _ => h a

theorem MemOnlyScratch.of_slot {s0 slot : Nat} {s1 s2 : State}
    (hsl : slot < NUM_SLOTS) (h : MemOnlySlot s0 slot s1 s2) : MemOnlyScratch s0 s1 s2 :=
  fun a ha => h a (ha slot hsl)

theorem MemOnlyScratch.of_slots {s0 : Nat} {slots : List Nat} {s1 s2 : State}
    (hsl : ∀ sl ∈ slots, sl < NUM_SLOTS) (h : MemOnlySlots s0 slots s1 s2) : MemOnlyScratch s0 s1 s2 :=
  fun a ha => h a (fun sl hmem j hj => ha sl (hsl sl hmem) j hj)

theorem MemOnlySlot.of_eq {s0 slot : Nat} {s1 s2 : State}
    (h : ∀ a : Word, s2.getMem a = s1.getMem a) : MemOnlySlot s0 slot s1 s2 :=
  fun a _ => h a

theorem MemOnlySlot.trans {s0 slot : Nat} {s1 s2 s3 : State}
    (h1 : MemOnlySlot s0 slot s1 s2) (h2 : MemOnlySlot s0 slot s2 s3) :
    MemOnlySlot s0 slot s1 s3 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

theorem MemOnlySlots.of_eq {s0 : Nat} {slots : List Nat} {s1 s2 : State}
    (h : ∀ a : Word, s2.getMem a = s1.getMem a) : MemOnlySlots s0 slots s1 s2 :=
  fun a _ => h a

theorem readS20_of_u_eq {m1 m2 : Word → Word} {a1 a2 : Nat}
    (h : readU20 m1 a1 = readU20 m2 a2) : readS20 m1 a1 = readS20 m2 a2 := by
  rw [readS20_eq_readU20, readS20_eq_readU20, h]

theorem MemOnlySlots.readS20_not_mem {s0 sl : Nat} {slots : List Nat} {s1 s2 : State}
    (hv : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES)
    (hsl : sl < NUM_SLOTS)
    (hdisj : ∀ x ∈ slots, x < NUM_SLOTS ∧ x ≠ sl)
    (hm : MemOnlySlots s0 slots s1 s2) :
    readS20 s2.getMem (slotAddr s0 sl) = readS20 s1.getMem (slotAddr s0 sl) := by
  apply readS20_congr
  intro j hj
  apply hm
  intro x hx i hi
  have ⟨hxN, hxne⟩ := hdisj x hx
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [word, slotAddr, SLOT_BYTES, LIMBS, NUM_SLOTS, MEMORY_BYTES] at hnat hv hsl hxN hj hi
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

theorem abs_le_pow_imp_half20 {x : Int} {e : Nat} (he : e < 1279) (hx : |x| ≤ (2 : Int) ^ e) :
    -(HALF20 : Int) < x ∧ x < (HALF20 : Int) := by
  have hlt : (2 : Int) ^ e < (HALF20 : Int) := by
    unfold HALF20; exact_mod_cast pow_lt_pow_right₀ (by decide : 1 < 2) he
  have ⟨h1, h2⟩ := abs_le.mp hx
  exact ⟨by linarith only [h1, hlt], by linarith only [h2, hlt]⟩

theorem abs_lt_pow_imp_half20 {x : Int} {e : Nat} (he : e ≤ 1279) (hx : |x| < (2 : Int) ^ e) :
    -(HALF20 : Int) < x ∧ x < (HALF20 : Int) := by
  have hle : (2 : Int) ^ e ≤ (HALF20 : Int) := by
    unfold HALF20; exact_mod_cast pow_le_pow_right₀ (by decide : 1 ≤ 2) he
  have ⟨h1, h2⟩ := abs_lt.mp hx
  exact ⟨by linarith only [h1, hle], by linarith only [h2, hle]⟩

-- ============================================================================
-- 2. Address Computation Macro Stepping Lemmas
-- ============================================================================

theorem word_mul_nat (a b : Nat) : word a * word b = word (a * b) := by
  unfold word; simp [BitVec.ofNat_mul]

/-- `exec_mat0_addr`: 4 instrs (`MUL rd r_i x4; ADD rd rd r_j; MUL rd rd x3; ADD rd x8 rd`), 6 cycles. -/
theorem exec_mat0_addr (regions : MemoryRegions) {s0 i j idx : Nat} {rd ri rj : Reg} {s : State}
    (hpc : s.pc = pcAt idx) (hidx : idx + 4 < 2 ^ 40)
    (hd0 : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.MUL rd ri .x4)))
    (hd1 : (RiscvArtifact.image.code[idx + 1]?).bind decodeInstruction = some (.base (.ADD rd rd rj)))
    (hd2 : (RiscvArtifact.image.code[idx + 2]?).bind decodeInstruction = some (.base (.MUL rd rd .x3)))
    (hd3 : (RiscvArtifact.image.code[idx + 3]?).bind decodeInstruction = some (.base (.ADD rd .x8 rd)))
    (hrd0 : rd ≠ .x0) (hrd3 : rd ≠ .x3) (hrd8 : rd ≠ .x8) (hrdj : rd ≠ rj)
    (hgp : s.getReg .x3 = word SLOT_BYTES)
    (htp : s.getReg .x4 = word 12)
    (hs0 : s.getReg .x8 = word s0)
    (hi : s.getReg ri = word i)
    (hj : s.getReg rj = word j) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 4 6 ∧
      s'.pc = pcAt (idx + 4) ∧
      RegUpdate s s' rd (word (slotAddr s0 (12 * i + j))) := by
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_mul (regions := regions) hpc (by omega) hd0
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_add (regions := regions) hpc1 (by omega) hd1
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_mul (regions := regions) hpc2 (by omega) hd2
  obtain ⟨s4, r4, hpc4, hu4⟩ := exec_add (regions := regions) hpc3 (by omega) hd3
  have hval : s4.getReg rd = word (slotAddr s0 (12 * i + j)) := by
    rw [hu4.get_eq hrd0, hu3.get_ne hrd8.symm, hu2.get_ne hrd8.symm, hu1.get_ne hrd8.symm, hs0,
        hu3.get_eq hrd0, hu2.get_ne hrd3.symm, hu1.get_ne hrd3.symm, hgp,
        hu2.get_eq hrd0, hu1.get_ne hrdj.symm, hj,
        hu1.get_eq hrd0, hi, htp]
    unfold slotAddr
    rw [word_mul_nat, word_add_nat, word_mul_nat, word_add_nat]
    congr 1; ring
  refine ⟨s4, (r1.thenDo r2 |>.thenDo r3 |>.thenDo r4).mono (by omega) (by omega),
    hpc4, ⟨?_, fun a => by rw [hu4.2, hu3.2, hu2.2, hu1.2]⟩⟩
  intro r
  by_cases h : r = rd
  · subst h; simp only [hrd0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hval]
  · simp only [h, ↓reduceIte, false_and]; rw [hu4.get_ne h, hu3.get_ne h, hu2.get_ne h, hu1.get_ne h]

/-- `exec_mat144_addr`: 5 instrs (`MUL rd r_i x4; ADD rd rd r_j; ADDI rd rd 144; MUL rd rd x3; ADD rd x8 rd`), 7 cycles. -/
theorem exec_mat144_addr (regions : MemoryRegions) {s0 i j idx : Nat} {rd ri rj : Reg} {s : State}
    (hpc : s.pc = pcAt idx) (hidx : idx + 5 < 2 ^ 40)
    (hd0 : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.MUL rd ri .x4)))
    (hd1 : (RiscvArtifact.image.code[idx + 1]?).bind decodeInstruction = some (.base (.ADD rd rd rj)))
    (hd2 : (RiscvArtifact.image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADDI rd rd (144#12))))
    (hd3 : (RiscvArtifact.image.code[idx + 3]?).bind decodeInstruction = some (.base (.MUL rd rd .x3)))
    (hd4 : (RiscvArtifact.image.code[idx + 4]?).bind decodeInstruction = some (.base (.ADD rd .x8 rd)))
    (hrd0 : rd ≠ .x0) (hrd3 : rd ≠ .x3) (hrd8 : rd ≠ .x8) (hrdj : rd ≠ rj)
    (hgp : s.getReg .x3 = word SLOT_BYTES)
    (htp : s.getReg .x4 = word 12)
    (hs0 : s.getReg .x8 = word s0)
    (hi : s.getReg ri = word i)
    (hj : s.getReg rj = word j) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 5 7 ∧
      s'.pc = pcAt (idx + 5) ∧
      RegUpdate s s' rd (word (slotAddr s0 (144 + 12 * i + j))) := by
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_mul (regions := regions) hpc (by omega) hd0
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_add (regions := regions) hpc1 (by omega) hd1
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by omega) hd2
  obtain ⟨s4, r4, hpc4, hu4⟩ := exec_mul (regions := regions) hpc3 (by omega) hd3
  obtain ⟨s5, r5, hpc5, hu5⟩ := exec_add (regions := regions) hpc4 (by omega) hd4
  have h144 : signExtend12 (144#12) = word 144 := by decide
  have hval : s5.getReg rd = word (slotAddr s0 (144 + 12 * i + j)) := by
    rw [hu5.get_eq hrd0, hu4.get_ne hrd8.symm, hu3.get_ne hrd8.symm, hu2.get_ne hrd8.symm, hu1.get_ne hrd8.symm, hs0,
        hu4.get_eq hrd0, hu3.get_ne hrd3.symm, hu2.get_ne hrd3.symm, hu1.get_ne hrd3.symm, hgp,
        hu3.get_eq hrd0, h144, hu2.get_eq hrd0, hu1.get_ne hrdj.symm, hj,
        hu1.get_eq hrd0, hi, htp]
    unfold slotAddr
    rw [word_mul_nat, word_add_nat, word_add_nat, word_mul_nat, word_add_nat]
    congr 1; ring
  refine ⟨s5, (r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5).mono (by omega) (by omega),
    hpc5, ⟨?_, fun a => by rw [hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]⟩⟩
  intro r
  by_cases h : r = rd
  · subst h; simp only [hrd0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hval]
  · simp only [h, ↓reduceIte, false_and]; rw [hu5.get_ne h, hu4.get_ne h, hu3.get_ne h, hu2.get_ne h, hu1.get_ne h]

/-- `exec_d_addr`: 3 instrs (`ADDI rd r_idx 288; MUL rd rd x3; ADD rd x8 rd`), 4 cycles. -/
theorem exec_d_addr (regions : MemoryRegions) {s0 dIdx idx : Nat} {rd ridx : Reg} {s : State}
    (hpc : s.pc = pcAt idx) (hidx : idx + 3 < 2 ^ 40)
    (hd0 : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd ridx (288#12))))
    (hd1 : (RiscvArtifact.image.code[idx + 1]?).bind decodeInstruction = some (.base (.MUL rd rd .x3)))
    (hd2 : (RiscvArtifact.image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD rd .x8 rd)))
    (hrd0 : rd ≠ .x0) (hrd3 : rd ≠ .x3) (hrd8 : rd ≠ .x8)
    (hgp : s.getReg .x3 = word SLOT_BYTES)
    (hs0 : s.getReg .x8 = word s0)
    (hr : s.getReg ridx = word dIdx) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 3 4 ∧
      s'.pc = pcAt (idx + 3) ∧
      RegUpdate s s' rd (word (slotAddr s0 (288 + dIdx))) := by
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by omega) hd0
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_mul (regions := regions) hpc1 (by omega) hd1
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by omega) hd2
  have h288 : signExtend12 (288#12) = word 288 := by decide
  have hval : s3.getReg rd = word (slotAddr s0 (288 + dIdx)) := by
    rw [hu3.get_eq hrd0, hu2.get_ne hrd8.symm, hu1.get_ne hrd8.symm, hs0,
        hu2.get_eq hrd0, hu1.get_ne hrd3.symm, hgp,
        hu1.get_eq hrd0, hr, h288]
    unfold slotAddr
    rw [word_add_nat, word_mul_nat, word_add_nat]
    congr 1; ring
  refine ⟨s3, (r1.thenDo r2 |>.thenDo r3).mono (by omega) (by omega),
    hpc3, ⟨?_, fun a => by rw [hu3.2, hu2.2, hu1.2]⟩⟩
  intro r
  by_cases h : r = rd
  · subst h; simp only [hrd0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hval]
  · simp only [h, ↓reduceIte, false_and]; rw [hu3.get_ne h, hu2.get_ne h, hu1.get_ne h]

-- ============================================================================
-- 3. `CoreRegs` and `StateMatchesLLL` Invariants
-- ============================================================================

/-- Constant registers held throughout the entire LLL run after prologue (PC 0..5). -/
def CoreRegs (s0 k outBase inBase : Nat) (s : State) : Prop :=
  s.getReg .x3 = word SLOT_BYTES ∧
  s.getReg .x4 = word 12 ∧
  s.getReg .x8 = word s0 ∧
  s.getReg .x9 = word k ∧
  s.getReg .x18 = word outBase ∧
  s.getReg .x19 = word inBase

theorem CoreRegs.of_sdiv {s0 k outBase inBase : Nat} {s1 s2 : State}
    (hc : CoreRegs s0 k outBase inBase s1) (hp : SdivRegsPreserved s1 s2) :
    CoreRegs s0 k outBase inBase s2 :=
  ⟨hp.1.trans hc.1, hp.2.1.trans hc.2.1, hp.2.2.1.trans hc.2.2.1,
   hp.2.2.2.1.trans hc.2.2.2.1, hp.2.2.2.2.1.trans hc.2.2.2.2.1,
   hp.2.2.2.2.2.1.trans hc.2.2.2.2.2⟩

theorem CoreRegs.of_leaf {s0 k outBase inBase : Nat} {s1 s2 : State}
    (hc : CoreRegs s0 k outBase inBase s1) (hp : LeafRegsPreserved s1 s2) :
    CoreRegs s0 k outBase inBase s2 :=
  hc.of_sdiv hp.toSdiv

theorem CoreRegs.of_regUpdate {s0 k outBase inBase : Nat} {s1 s2 : State} {rd : Reg} {v : Word}
    (hc : CoreRegs s0 k outBase inBase s1) (hu : RegUpdate s1 s2 rd v)
    (h3 : rd ≠ .x3) (h4 : rd ≠ .x4) (h8 : rd ≠ .x8)
    (h9 : rd ≠ .x9) (h18 : rd ≠ .x18) (h19 : rd ≠ .x19) :
    CoreRegs s0 k outBase inBase s2 :=
  ⟨(hu.get_ne h3.symm).trans hc.1, (hu.get_ne h4.symm).trans hc.2.1,
   (hu.get_ne h8.symm).trans hc.2.2.1, (hu.get_ne h9.symm).trans hc.2.2.2.1,
   (hu.get_ne h18.symm).trans hc.2.2.2.2.1, (hu.get_ne h19.symm).trans hc.2.2.2.2.2⟩

theorem CoreRegs.of_regEq {s0 k outBase inBase : Nat} {s1 s2 : State}
    (hc : CoreRegs s0 k outBase inBase s1) (hr : ∀ r, s2.getReg r = s1.getReg r) :
    CoreRegs s0 k outBase inBase s2 :=
  ⟨(hr .x3).trans hc.1, (hr .x4).trans hc.2.1, (hr .x8).trans hc.2.2.1,
   (hr .x9).trans hc.2.2.2.1, (hr .x18).trans hc.2.2.2.2.1, (hr .x19).trans hc.2.2.2.2.2⟩

/-- Memory matches a mathematical `LLLState k` across all active slots `B[0..k-1][0..k-1]`,
`lam[i][j]` (`j < i < k`), and `d[0..k]`. -/
structure StateMatchesLLL (s0 k : Nat) (s : State) (st : LLLState k) : Prop where
  match_B : ∀ i t : Fin k, readS20 s.getMem (slotAddr s0 (12 * i.val + t.val)) = st.B i t
  match_lam : ∀ i j : Fin k, j < i → readS20 s.getMem (slotAddr s0 (144 + 12 * i.val + j.val)) = st.lam i j
  match_d : ∀ j ≤ k, readS20 s.getMem (slotAddr s0 (288 + j)) = st.d j

theorem StateMatchesLLL.of_memEq {s0 k : Nat} {s1 s2 : State} {st : LLLState k}
    (hm : StateMatchesLLL s0 k s1 st) (heq : ∀ a, s2.getMem a = s1.getMem a) :
    StateMatchesLLL s0 k s2 st :=
  { match_B := fun i t => (readS20_congr (fun _ _ => heq _)).trans (hm.match_B i t)
    match_lam := fun i j h => (readS20_congr (fun _ _ => heq _)).trans (hm.match_lam i j h)
    match_d := fun j h => (readS20_congr (fun _ _ => heq _)).trans (hm.match_d j h) }

theorem StateMatchesLLL.preserve_temps {s0 k : Nat} {slots : List Nat} {s1 s2 : State} {st : LLLState k}
    (hv : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES) (hk12 : k ≤ 12)
    (hm : StateMatchesLLL s0 k s1 st)
    (htemps : ∀ sl ∈ slots, 301 ≤ sl ∧ sl < NUM_SLOTS)
    (hmem : MemOnlySlots s0 slots s1 s2) :
    StateMatchesLLL s0 k s2 st :=
  { match_B := fun i t =>
      (hmem.readS20_not_mem hv (by have := i.isLt; have := t.isLt; unfold NUM_SLOTS; omega)
        (fun x hx => ⟨(htemps x hx).2, by have := (htemps x hx).1; have := i.isLt; have := t.isLt; omega⟩)).trans (hm.match_B i t)
    match_lam := fun i j h =>
      (hmem.readS20_not_mem hv (by have := i.isLt; have := j.isLt; unfold NUM_SLOTS; omega)
        (fun x hx => ⟨(htemps x hx).2, by have := (htemps x hx).1; have := i.isLt; have := j.isLt; omega⟩)).trans (hm.match_lam i j h)
    match_d := fun j h =>
      (hmem.readS20_not_mem hv (by unfold NUM_SLOTS; omega)
        (fun x hx => ⟨(htemps x hx).2, by have := (htemps x hx).1; omega⟩)).trans (hm.match_d j h) }

theorem StateMatchesLLL.preserve_temp_slot {s0 k sl : Nat} {s1 s2 : State} {st : LLLState k}
    (hv : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES) (hk12 : k ≤ 12)
    (hm : StateMatchesLLL s0 k s1 st)
    (hsl1 : 301 ≤ sl) (hsl2 : sl < NUM_SLOTS)
    (hmem : MemOnlySlot s0 sl s1 s2) :
    StateMatchesLLL s0 k s2 st :=
  hm.preserve_temps hv hk12 (slots := [sl]) (by simp [hsl1, hsl2])
    (MemOnlySlots.of_slot (by simp) hmem)

/-- Signed comparison helper for small `Nat` loop counters (`a, b < 2^60`). -/
theorem bv64_slt_word_iff {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) :
    BitVec.slt (word a) (word b) = decide (a < b) := by
  unfold word BitVec.slt
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [h1, h2]
  by_cases h : a < b <;> simp [h]

theorem word_add_sext_one (a : Nat) : word a + signExtend12 (1#12) = word (a + 1) := by
  rw [show signExtend12 (1#12) = word 1 by decide, word_add_nat]

theorem word_add_sext_neg_one {a : Nat} (ha : 1 ≤ a) :
    word a + signExtend12 (BitVec.ofInt 12 (-1)) = word (a - 1) := by
  have h1 : signExtend12 (BitVec.ofInt 12 (-1)) = -(word 1) := by decide
  rw [h1, show a = (a - 1) + 1 by omega, ← word_add_nat]
  bv_omega

theorem word_add_sext_neg_two {a : Nat} (ha : 2 ≤ a) :
    word a + signExtend12 (BitVec.ofInt 12 (-2)) = word (a - 2) := by
  have h2 : signExtend12 (BitVec.ofInt 12 (-2)) = -(word 2) := by decide
  rw [h2, show a = (a - 2) + 2 by omega, ← word_add_nat]
  bv_omega

theorem bv64_slt_neg_one_zero :
    BitVec.slt (signExtend12 (BitVec.ofInt 12 (-1))) (0#64) = true := by decide

theorem word_zero_add_sext_neg_one :
    word 0 + signExtend12 (BitVec.ofInt 12 (-1)) = signExtend12 (BitVec.ofInt 12 (-1)) := by decide

end HermiteSVP.LLL12
