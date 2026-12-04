import RiscvCandidate.FwArith
import RiscvCandidate.FwFields
import RiscvCandidate.FwVal

/-!
Wide fused later-row path, routine part A (words 4983..5167): the two products `X·Y` and `B·V`
and their sum or difference modulo `2^320`, left in stash words 264..296.
-/
namespace HermiteSVP.RiscvCandidate.Fw

open Fz Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Little-endian value of two, three and five words. -/
def w2v (a b : BitVec 64) : Nat := a.toNat + b.toNat * 2 ^ 64
def w3v (a b c : BitVec 64) : Nat := a.toNat + b.toNat * 2 ^ 64 + c.toNat * 2 ^ 128
def w5v (a b c d e : BitVec 64) : Nat :=
  a.toNat + b.toNat * 2 ^ 64 + c.toNat * 2 ^ 128 + d.toNat * 2 ^ 192 + e.toNat * 2 ^ 256

theorem ST_lit : workSlot 280 = 2195456#64 := by decide

theorem stash_eq (c k : Nat) :
    wordAddress (workSlot 280) (8 * c) + BitVec.ofNat 64 k = BitVec.ofNat 64 (2195456 + (8 * c + k)) := by
  rw [ProgramMul.wordAddress_add]; unfold wordAddress; rw [ST_lit, BitVec.ofNat_add_ofNat]

theorem stash_ne (c k m : Nat) (h : 8 * c + k ≠ m) (hc : 8 * c + k < 4096) (hm : m < 4096) :
    wordAddress (workSlot 280) (8 * c) + BitVec.ofNat 64 k ≠ BitVec.ofNat 64 (2195456 + m) := by
  rw [stash_eq]; intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem stash_ne0 (c m : Nat) (h : 8 * c ≠ m) (hc : 8 * c < 4096) (hm : m < 4096) :
    wordAddress (workSlot 280) (8 * c) ≠ BitVec.ofNat 64 (2195456 + m) := by
  have := stash_ne c 0 m (by omega) (by omega) hm
  rwa [BitVec.add_zero] at this

theorem jal1_reg (s : State) (off : BitVec 21) (r : Reg) (h : r ≠ .x1) :
    (execInstrBr s (.JAL .x1 off)).getReg r = s.getReg r := Fz.jal1_reg s off r h

set_option maxRecDepth 200000 in
set_option maxRecDepth 200000 in
theorem rwA_prod (s : State) (ox oy ov : Nat) (hox : ox ≤ 9) (hoy : oy ≤ 6) (hov : ov ≤ 6) (sub : Bool)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 4983))
    (r3 : s.getReg .x3 = wordAddress (workSlot 280) (8 * ox))
    (r4 : s.getReg .x4 = wordAddress (workSlot 280) (8 * oy))
    (r5 : s.getReg .x5 = wordAddress (workSlot 280) (8 * ov))
    (r8 : (s.getReg .x8 &&& signExtend12 2) = if sub then 2#64 else 0#64) :
    ∃ s3 k c, Runs Program.image s s3 k c ∧ c = 117 + 83 + 2 ∧ s3.pc = BitVec.ofNat 64 (4096 + 4 * 5098) ∧
      (w5v (s3.getMem 2195640#64) (s3.getMem 2195648#64) (s3.getMem 2195656#64) (s3.getMem 2195664#64)
        (s3.getMem 2195672#64)) % 2 ^ 320 =
        (w3v (s.getMem (wordAddress (workSlot 280) (8 * ox)))
              (s.getMem (wordAddress (workSlot 280) (8 * ox) + 8#64))
              (s.getMem (wordAddress (workSlot 280) (8 * ox) + 16#64)) *
            w3v (s.getMem (wordAddress (workSlot 280) (8 * oy)))
              (s.getMem (wordAddress (workSlot 280) (8 * oy) + 8#64))
              (s.getMem (wordAddress (workSlot 280) (8 * oy) + 16#64))) % 2 ^ 320 ∧
      (w5v (s3.getMem 2195680#64) (s3.getMem 2195688#64) (s3.getMem 2195696#64) (s3.getMem 2195704#64)
        (s3.getMem 2195712#64)) % 2 ^ 320 =
        (w2v (s.getMem 2195552#64) (s.getMem 2195560#64) *
            w3v (s.getMem (wordAddress (workSlot 280) (8 * ov)))
              (s.getMem (wordAddress (workSlot 280) (8 * ov) + 8#64))
              (s.getMem (wordAddress (workSlot 280) (8 * ov) + 16#64))) % 2 ^ 320 ∧
      s3.getReg .x13 = (if sub then 2#64 else 0#64) ∧ s3.getReg .x15 = 2195456#64 ∧ s3.getReg .x8 = s.getReg .x8 ∧
      s3.getMem 2195776#64 = s.getReg .x8 ∧
      (∀ a, (∀ k < 15, a ≠ BitVec.ofNat 64 (2195640 + 8 * k)) → a ≠ 2195776#64 → s3.getMem a = s.getMem a) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → s3.getReg reg = s.getReg reg) := by
  set X := wordAddress (workSlot 280) (8 * ox)
  set Y := wordAddress (workSlot 280) (8 * oy)
  set V := wordAddress (workSlot 280) (8 * ov)
  -- first product
  have run1 := run_rwP1 s ox hox oy hoy pc r3 r4
  obtain ⟨pc1, -, -, -, -, -, -, -, -, -, -, x15_1, mem1, regs1⟩ := rwP1_fields s X Y r3 r4
    (stash_ne0 ox 320 (by omega) (by omega) (by norm_num)) (stash_ne ox 8 320 (by omega) (by omega) (by norm_num))
    (stash_ne ox 16 320 (by omega) (by omega) (by norm_num)) (stash_ne0 oy 320 (by omega) (by omega) (by norm_num))
    (stash_ne oy 8 320 (by omega) (by omega) (by norm_num)) (stash_ne oy 16 320 (by omega) (by omega) (by norm_num))
  set s1 := rwP1End s
  have P1 : ((w5v (s1.getMem 2195640#64) (s1.getMem 2195648#64) (s1.getMem 2195656#64) (s1.getMem 2195664#64)
      (s1.getMem 2195672#64)) % 2 ^ 320) =
      (w3v (s.getMem X) (s.getMem (X + 8#64)) (s.getMem (X + 16#64)) *
        w3v (s.getMem Y) (s.getMem (Y + 8#64)) (s.getMem (Y + 16#64))) % 2 ^ 320 := by
    simp only [w5v, w3v, mem1, ↓reduceIte, BitVec.reduceEq]
    exact rwP1_arith _ _ _ _ _ _
  have pc1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * 5049) := by rw [pc1, pc]; decide
  have r5_1 : s1.getReg .x5 = V := by
    rw [regs1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), r5]
  -- second product
  have run2 := run_rwP2 s1 ov hov pc1' (by rw [x15_1, ST_lit]) r5_1
  obtain ⟨pc2, -, -, -, -, -, -, -, -, -, mem2, regs2⟩ := rwP2_fields s1 V x15_1 r5_1
  set s2 := rwP2End s1
  have mV : ∀ k, k ≤ 16 → s1.getMem (V + BitVec.ofNat 64 k) = s.getMem (V + BitVec.ofNat 64 k) := by
    intro k hk
    rw [mem1, if_neg (stash_ne ov k 216 (by omega) (by omega) (by norm_num)),
      if_neg (stash_ne ov k 208 (by omega) (by omega) (by norm_num)),
      if_neg (stash_ne ov k 200 (by omega) (by omega) (by norm_num)),
      if_neg (stash_ne ov k 192 (by omega) (by omega) (by norm_num)),
      if_neg (stash_ne ov k 184 (by omega) (by omega) (by norm_num)),
      if_neg (stash_ne ov k 320 (by omega) (by omega) (by norm_num))]
  have mV0 : s1.getMem V = s.getMem V := by
    have := mV 0 (by norm_num); rwa [BitVec.add_zero] at this
  have P2 : ((w5v (s2.getMem 2195680#64) (s2.getMem 2195688#64) (s2.getMem 2195696#64) (s2.getMem 2195704#64)
      (s2.getMem 2195712#64)) % 2 ^ 320) =
      (w2v (s.getMem 2195552#64) (s.getMem 2195560#64) *
        w3v (s.getMem V) (s.getMem (V + 8#64)) (s.getMem (V + 16#64))) % 2 ^ 320 := by
    rw [← mV0, ← mV 8 (by norm_num), ← mV 16 (by norm_num),
      show s.getMem 2195552#64 = s1.getMem 2195552#64 by rw [mem1]; simp only [↓reduceIte, BitVec.reduceEq],
      show s.getMem 2195560#64 = s1.getMem 2195560#64 by rw [mem1]; simp only [↓reduceIte, BitVec.reduceEq]]
    simp only [w5v, w3v, w2v, mem2, ↓reduceIte, BitVec.reduceEq]
    exact rwP2_arith _ _ _ _ _
  have pc2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * 5096) := by rw [pc2, pc1']; decide
  have x15_2 : s2.getReg .x15 = 2195456#64 := by
    rw [regs2 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), x15_1]
  -- the operation test
  have runT := run_rwT s2 pc2' (by rw [x15_2, ST_lit])
  obtain ⟨pcT, x8T, x13T, memT, regsT⟩ := rwT_fields s2 x15_2
  set s3 := rwTEnd s2
  have m320 : s2.getMem 2195776#64 = s.getReg .x8 := by
    rw [mem2]; simp only [↓reduceIte, BitVec.reduceEq]; rw [mem1]; simp only [↓reduceIte, BitVec.reduceEq]
  have x13v : s3.getReg .x13 = if sub then 2#64 else 0#64 := by rw [x13T, m320, r8]
  have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 5098) := by rw [pcT, pc2']; decide
  have x15_3 : s3.getReg .x15 = 2195456#64 := by rw [regsT .x15 (by decide) (by decide), x15_2]
  have mem3 : ∀ a, s3.getMem a = s2.getMem a := memT
  -- frame of the products
  have frame12 : ∀ a, (∀ k < 15, a ≠ BitVec.ofNat 64 (2195640 + 8 * k)) → a ≠ 2195776#64 →
      s3.getMem a = s.getMem a := by
    intro a ha h320
    rw [mem3, mem2, if_neg (ha 9 (by norm_num)), if_neg (ha 8 (by norm_num)), if_neg (ha 7 (by norm_num)),
      if_neg (ha 6 (by norm_num)), if_neg (ha 5 (by norm_num)), mem1, if_neg (ha 4 (by norm_num)),
      if_neg (ha 3 (by norm_num)), if_neg (ha 2 (by norm_num)), if_neg (ha 1 (by norm_num)),
      if_neg (ha 0 (by norm_num)), if_neg h320]
  have regs3 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x10 →
      reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → s3.getReg reg = s.getReg reg := by
    intro reg h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15
    rw [regsT reg h8 h13, regs2 reg h3 h4 h6 h7 h8 h10 h11 h12 h14, regs1 reg h3 h4 h6 h7 h8 h10 h11 h12 h13 h14 h15]
  refine ⟨s3, _, _, (run1.thenDo run2).thenDo runT, rfl, pc3, ?_, ?_, x13v, x15_3, by rw [x8T, m320], by rw [mem3, m320], frame12, regs3⟩
  · rw [← P1]; simp only [w5v, mem3, mem2, ↓reduceIte, BitVec.reduceEq]
  · rw [← P2]; simp only [w5v, mem3]

set_option maxRecDepth 200000 in
theorem run_rwA (s : State) (ox oy ov : Nat) (hox : ox ≤ 9) (hoy : oy ≤ 6) (hov : ov ≤ 6) (sub : Bool)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 4983))
    (r3 : s.getReg .x3 = wordAddress (workSlot 280) (8 * ox))
    (r4 : s.getReg .x4 = wordAddress (workSlot 280) (8 * oy))
    (r5 : s.getReg .x5 = wordAddress (workSlot 280) (8 * ov))
    (r8 : (s.getReg .x8 &&& signExtend12 2) = if sub then 2#64 else 0#64) :
    ∃ f k c, Runs Program.image s f k c ∧ c ≤ 238 ∧ f.pc = BitVec.ofNat 64 (4096 + 4 * 5168) ∧
      ((w5v (f.getMem 2195720#64) (f.getMem 2195728#64) (f.getMem 2195736#64) (f.getMem 2195744#64)
          (f.getMem 2195752#64) : Nat) : Int) % 2 ^ 320 =
        (((w3v (s.getMem (wordAddress (workSlot 280) (8 * ox)))
              (s.getMem (wordAddress (workSlot 280) (8 * ox) + 8#64))
              (s.getMem (wordAddress (workSlot 280) (8 * ox) + 16#64)) *
            w3v (s.getMem (wordAddress (workSlot 280) (8 * oy)))
              (s.getMem (wordAddress (workSlot 280) (8 * oy) + 8#64))
              (s.getMem (wordAddress (workSlot 280) (8 * oy) + 16#64)) : Nat) : Int) +
          (if sub then -1 else 1) *
          ((w2v (s.getMem 2195552#64) (s.getMem 2195560#64) *
            w3v (s.getMem (wordAddress (workSlot 280) (8 * ov)))
              (s.getMem (wordAddress (workSlot 280) (8 * ov) + 8#64))
              (s.getMem (wordAddress (workSlot 280) (8 * ov) + 16#64)) : Nat) : Int)) % 2 ^ 320 ∧
      f.getMem 2195776#64 = s.getReg .x8 ∧
      (∀ a, (∀ k < 15, a ≠ BitVec.ofNat 64 (2195640 + 8 * k)) → a ≠ 2195776#64 → f.getMem a = s.getMem a) ∧
      f.getReg .x15 = workSlot 280 ∧ f.getReg .x8 = s.getReg .x8 ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → f.getReg reg = s.getReg reg) := by
  obtain ⟨s3, k3, c3, run3, c3e, pc3, hA, hB, x13v, x15_3, x8_3, m320', frame12, regs3⟩ :=
    rwA_prod s ox oy ov hox hoy hov sub pc r3 r4 r5 r8
  set X := wordAddress (workSlot 280) (8 * ox)
  set Y := wordAddress (workSlot 280) (8 * oy)
  set V := wordAddress (workSlot 280) (8 * ov)
  -- the sum words
  set A := w5v (s3.getMem 2195640#64) (s3.getMem 2195648#64) (s3.getMem 2195656#64) (s3.getMem 2195664#64)
    (s3.getMem 2195672#64)
  set B := w5v (s3.getMem 2195680#64) (s3.getMem 2195688#64) (s3.getMem 2195696#64) (s3.getMem 2195704#64)
    (s3.getMem 2195712#64)
  cases sub
  · -- addition
    have same : s3.getReg .x13 = s3.getReg .x0 := by rw [x13v, reg_zero]; rfl
    have runB := ExactDiv.run_bne_fall s3 5098 .x13 .x0 144 pc3 (by decide) rfl same
    set s4 := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (5098 + 1)))
    have m4 : ∀ a, s4.getMem a = s3.getMem a := fun a => mem_pc _ _ _
    have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 5099) := by rw [pc_set]
    have runS := run_rwAdd s4 pc4 (by rw [reg_pc, x15_3, ST_lit])
    obtain ⟨pcS, -, -, -, -, -, memS, regsS⟩ := rwAdd_fields s4 (by rw [reg_pc, x15_3])
    set s5 := rwAddEnd s4
    have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 5133) := by rw [pcS, pc4]; decide
    have runJ := AddSubWide.run_jal s5 5133 140 pc5 (by decide) rfl
    set s6 := execInstrBr s5 (.JAL .x0 140)
    have R : ((w5v (s6.getMem 2195720#64) (s6.getMem 2195728#64) (s6.getMem 2195736#64)
        (s6.getMem 2195744#64) (s6.getMem 2195752#64)) % 2 ^ 320) = (A + B) % 2 ^ 320 := by
      simp only [s6, AddSubWide.jal_mem, w5v, memS, ↓reduceIte, BitVec.reduceEq, A, B, m4]
      exact rwAdd_arith _ _ _ _ _ _ _ _ _ _
    refine ⟨s6, _, _, ((run3.thenDo runB).thenDo runS).thenDo runJ, by omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show s5.pc + signExtend21 140 = _; rw [pc5]; decide
    · have e : ((w5v (s6.getMem 2195720#64) (s6.getMem 2195728#64) (s6.getMem 2195736#64)
          (s6.getMem 2195744#64) (s6.getMem 2195752#64) : Nat) : Int) % 2 ^ 320 = ((A + B : Nat) : Int) % 2 ^ 320 := by
        exact_mod_cast congrArg (Nat.cast : Nat → Int) R
      have eA : (A : Int) % 2 ^ 320 = ((w3v (s.getMem X) (s.getMem (X + 8#64)) (s.getMem (X + 16#64)) *
          w3v (s.getMem Y) (s.getMem (Y + 8#64)) (s.getMem (Y + 16#64)) : Nat) : Int) % 2 ^ 320 := by
        exact_mod_cast congrArg (Nat.cast : Nat → Int) hA
      have eB : (B : Int) % 2 ^ 320 = ((w2v (s.getMem 2195552#64) (s.getMem 2195560#64) *
          w3v (s.getMem V) (s.getMem (V + 8#64)) (s.getMem (V + 16#64)) : Nat) : Int) % 2 ^ 320 := by
        exact_mod_cast congrArg (Nat.cast : Nat → Int) hB
      rw [e]; push_cast
      have key : ∀ (a b a' b' : Int), a % 2 ^ 320 = a' % 2 ^ 320 → b % 2 ^ 320 = b' % 2 ^ 320 →
          (a + b) % 2 ^ 320 = (a' + 1 * b') % 2 ^ 320 := by
        intro a b a' b' h1 h2; rw [one_mul]; exact Int.ModEq.add h1 h2
      exact key _ _ _ _ eA eB
    · simp only [s6, AddSubWide.jal_mem, memS, ↓reduceIte, BitVec.reduceEq, m4, m320']
    · intro a ha h320
      simp only [s6, AddSubWide.jal_mem]
      rw [memS, if_neg (ha 14 (by norm_num)), if_neg (ha 13 (by norm_num)), if_neg (ha 12 (by norm_num)),
        if_neg (ha 11 (by norm_num)), if_neg (ha 10 (by norm_num)), m4, frame12 a ha h320]
    · rw [AddSubWide.jal_regs, regsS .x15 (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc,
        x15_3, ST_lit]
    · rw [AddSubWide.jal_regs, regsS .x8 (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc, x8_3]
    · intro reg h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15
      rw [AddSubWide.jal_regs, regsS reg h3 h4 h5 h6 h7, reg_pc,
        regs3 reg h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15]
  · -- subtraction
    have diff : s3.getReg .x13 ≠ s3.getReg .x0 := by rw [x13v, reg_zero]; decide
    have runB := ExactDiv.run_bne_taken s3 5098 .x13 .x0 144 pc3 (by decide) rfl diff
    set s4 := s3.setPC (s3.pc + signExtend13 144)
    have m4 : ∀ a, s4.getMem a = s3.getMem a := fun a => mem_pc _ _ _
    have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 5134) := by show s3.pc + signExtend13 144 = _; rw [pc3]; decide
    have runS := run_rwSub s4 pc4 (by rw [reg_pc, x15_3, ST_lit])
    obtain ⟨pcS, -, -, -, -, -, memS, regsS⟩ := rwSub_fields s4 (by rw [reg_pc, x15_3])
    set s5 := rwSubEnd s4
    have R : ((w5v (s5.getMem 2195720#64) (s5.getMem 2195728#64) (s5.getMem 2195736#64)
        (s5.getMem 2195744#64) (s5.getMem 2195752#64)) + B) % 2 ^ 320 = A % 2 ^ 320 := by
      simp only [w5v, memS, ↓reduceIte, BitVec.reduceEq, A, B, m4]
      exact rwSub_arith _ _ _ _ _ _ _ _ _ _
    refine ⟨s5, _, _, (run3.thenDo runB).thenDo runS, by omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pcS, pc4]; decide
    · have e : ((w5v (s5.getMem 2195720#64) (s5.getMem 2195728#64) (s5.getMem 2195736#64)
          (s5.getMem 2195744#64) (s5.getMem 2195752#64) + B : Nat) : Int) % 2 ^ 320 = (A : Int) % 2 ^ 320 := by
        exact_mod_cast congrArg (Nat.cast : Nat → Int) R
      have eA : (A : Int) % 2 ^ 320 = ((w3v (s.getMem X) (s.getMem (X + 8#64)) (s.getMem (X + 16#64)) *
          w3v (s.getMem Y) (s.getMem (Y + 8#64)) (s.getMem (Y + 16#64)) : Nat) : Int) % 2 ^ 320 := by
        exact_mod_cast congrArg (Nat.cast : Nat → Int) hA
      have eB : (B : Int) % 2 ^ 320 = ((w2v (s.getMem 2195552#64) (s.getMem 2195560#64) *
          w3v (s.getMem V) (s.getMem (V + 8#64)) (s.getMem (V + 16#64)) : Nat) : Int) % 2 ^ 320 := by
        exact_mod_cast congrArg (Nat.cast : Nat → Int) hB
      push_cast at e
      rw [eA] at e
      have key : ∀ (r b a b' : Int), (r + b) % 2 ^ 320 = a % 2 ^ 320 → b % 2 ^ 320 = b' % 2 ^ 320 →
          r % 2 ^ 320 = (a + -1 * b') % 2 ^ 320 := by
        intro r b a b' h1 h2
        have := Int.ModEq.sub h1 h2
        simp only [Int.ModEq] at this
        rw [show r + b - b = r by ring] at this; rw [this]; ring_nf
      simp only [if_true]
      exact key _ _ _ _ e eB
    · simp only [memS, ↓reduceIte, BitVec.reduceEq, m4, m320']
    · intro a ha h320
      rw [memS, if_neg (ha 14 (by norm_num)), if_neg (ha 13 (by norm_num)), if_neg (ha 12 (by norm_num)),
        if_neg (ha 11 (by norm_num)), if_neg (ha 10 (by norm_num)), m4, frame12 a ha h320]
    · rw [regsS .x15 (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc, x15_3, ST_lit]
    · rw [regsS .x8 (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc, x8_3]
    · intro reg h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15
      rw [regsS reg h3 h4 h5 h6 h7, reg_pc, regs3 reg h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15]

end HermiteSVP.RiscvCandidate.Fw
