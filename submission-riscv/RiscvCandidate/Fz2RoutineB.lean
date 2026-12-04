import RiscvCandidate.Fz2RoutineA

/-!
Mid fused later-row routine, part B: from the routine entry (word 3944) to the window step
(word 4049). The numerator `σ₁·X·Y + σ₂·U·V` (with `X, Y, U, V < 2^128`) is left as a sign word in
`x7` and a magnitude in the five words `(x3, x5, x6, x13, x8)`.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem stash_ne (c : Nat) (hc : c ≤ 1) (k j : BitVec 12)
    (hk : k = 32 ∨ k = 40 ∨ k = 48 ∨ k = 56) (hj : j = 144 ∨ j = 152 ∨ j = 160 ∨ j = 168) :
    wordAddress (workSlot 280) (16 * c) + signExtend12 k ≠ workSlot 280 + signExtend12 j := by
  interval_cases c <;> rcases hk with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> decide

theorem split256 (P : Nat) (hP : P < 2 ^ 128) :
    (BitVec.ofNat 64 (P % 2 ^ 64)).toNat + (BitVec.ofNat 64 (P / 2 ^ 64)).toNat * 2 ^ 64 = P :=
  split128 P hP

/-- The words of slot 280 the routine uses as product scratch. -/
def TempWord (a : BitVec 64) : Prop :=
  a = workSlot 280 + signExtend12 144 ∨ a = workSlot 280 + signExtend12 152 ∨
    a = workSlot 280 + signExtend12 160 ∨ a = workSlot 280 + signExtend12 168

structure NumOut4 (s f : State) (N : Int) : Prop where
  pc : f.pc = BitVec.ofNat 64 (4096 + 4 * 4049)
  sign : ∃ S : Bool, f.getReg .x7 = signWordOf S ∧ sv S (num5 f) = N
  top : (f.getReg .x8).toNat ≤ 1
  mem : ∀ address, ¬ TempWord address → f.getMem address = s.getMem address
  regs : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
    reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → f.getReg reg = s.getReg reg

set_option maxRecDepth 100000 in
theorem run_num4 (s : State) (c X Y U V : Nat) (hc : c ≤ 1) (s1 s2 : Bool)
    (hX : X < 2 ^ 128) (hY : Y < 2 ^ 128) (hU : U < 2 ^ 128) (hV : V < 2 ^ 128)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3944))
    (r10 : s.getReg .x10 = wordAddress (workSlot 280) (16 * c))
    (r15 : s.getReg .x15 = workSlot 280)
    (r7 : s.getReg .x7 = signWordOf s1) (r8 : s.getReg .x8 = signWordOf s2)
    (mX0 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 0) = BitVec.ofNat 64 (X % 2 ^ 64))
    (mX1 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 8) = BitVec.ofNat 64 (X / 2 ^ 64))
    (mY0 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 16) = BitVec.ofNat 64 (Y % 2 ^ 64))
    (mY1 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 24) = BitVec.ofNat 64 (Y / 2 ^ 64))
    (mU0 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 32) = BitVec.ofNat 64 (U % 2 ^ 64))
    (mU1 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 40) = BitVec.ofNat 64 (U / 2 ^ 64))
    (mV0 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 48) = BitVec.ofNat 64 (V % 2 ^ 64))
    (mV1 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 56) = BitVec.ofNat 64 (V / 2 ^ 64)) :
    ∃ f steps cycles, Runs Program.image s f steps cycles ∧ cycles ≤ 135 ∧
      NumOut4 s f (sv s1 (X * Y) + sv s2 (U * V)) := by
  set A := wordAddress (workSlot 280) (16 * c)
  set W := workSlot 280
  obtain ⟨p0, p1, p2, p3, pc1, val1, mem1, regs1⟩ := rP1End_fields s A W _ _ _ _ r10 r15 mX0 mX1 mY0 mY1
  have run1 := run_rP1 s c hc pc r10 r15
  set t1 := rP1End s
  have pc1' : t1.pc = BitVec.ofNat 64 (4096 + 4 * 3972) := by rw [pc1, pc]; decide
  have keep1 : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
      t1.getReg r = s.getReg r := regs1
  have keepM : ∀ k : BitVec 12, (k = 32 ∨ k = 40 ∨ k = 48 ∨ k = 56) → t1.getMem (A + signExtend12 k) = s.getMem (A + signExtend12 k) := by
    intro k hk
    rw [mem1, if_neg (stash_ne c hc k 168 hk (by simp)), if_neg (stash_ne c hc k 160 hk (by simp)),
      if_neg (stash_ne c hc k 152 hk (by simp)), if_neg (stash_ne c hc k 144 hk (by simp))]
  have n144 : t1.getMem (W + signExtend12 144) = p0 := by
    rw [mem1, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  have n152 : t1.getMem (W + signExtend12 152) = p1 := by
    rw [mem1, if_neg (by decide), if_neg (by decide), if_pos rfl]
  have n160 : t1.getMem (W + signExtend12 160) = p2 := by
    rw [mem1, if_neg (by decide), if_pos rfl]
  have n168 : t1.getMem (W + signExtend12 168) = p3 := by rw [mem1, if_pos rfl]
  have memT1 : ∀ a, ¬ TempWord a → t1.getMem a = s.getMem a := by
    intro a h; unfold TempWord at h; push_neg at h
    rw [mem1, if_neg h.2.2.2, if_neg h.2.2.1, if_neg h.2.1, if_neg h.1]
  have r10' : t1.getReg .x10 = A := by rw [keep1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10]
  have r15' : t1.getReg .x15 = W := by rw [keep1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r15]
  obtain ⟨pc2, val2, x3_2, x5_2, x6_2, x13_2, mem2, regs2⟩ := rP2End_fields t1 A W _ _ _ _ _ _ _ _ r10' r15'
    (by rw [keepM 32 (by simp), mU0]) (by rw [keepM 40 (by simp), mU1])
    (by rw [keepM 48 (by simp), mV0]) (by rw [keepM 56 (by simp), mV1]) n144 n152 n160 n168
  have run2 := run_rP2 t1 c hc pc1' r10' r15'
  set t2 := rP2End t1
  have pc2' : t2.pc = BitVec.ofNat 64 (4096 + 4 * 4000) := by rw [pc2, pc1']; decide
  have keep2 : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
      t2.getReg r = s.getReg r := by
    intro r a b c d e f g h; rw [regs2 r a b c d e f g h, keep1 r a b c d e f g h]
  have x7_2 : t2.getReg .x7 = signWordOf s1 := by
    rw [keep2 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r7]
  have x8_2 : t2.getReg .x8 = signWordOf s2 := by
    rw [keep2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r8]
  have memT2 : ∀ a, ¬ TempWord a → t2.getMem a = s.getMem a := fun a h => by rw [mem2, memT1 a h]
  -- product values
  have P1v : val4 p0 p1 p2 p3 = X * Y := by
    unfold val4; rw [val1, split256 X hX, split256 Y hY]
  have P2v : val4 (t2.getReg .x11) (t2.getReg .x12) (t2.getReg .x14) (t2.getReg .x4) = U * V := by
    unfold val4; rw [val2, split256 U hU, split256 V hV]
  have hP1 : X * Y < 2 ^ 256 := by
    have := Nat.mul_lt_mul'' hX hY; rw [← pow_add] at this; exact this
  have hP2 : U * V < 2 ^ 256 := by
    have := Nat.mul_lt_mul'' hU hV; rw [← pow_add] at this; exact this
  have regsFin : ∀ (f : State), (∀ r, r ≠ .x3 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x13 → r ≠ .x15 → f.getReg r = t2.getReg r) →
      ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
        reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → f.getReg reg = s.getReg reg := by
    intro f hf reg h3 h4 h5 h6 h7 h8 h11 h12 h13 h14 h15
    rw [hf reg h3 h5 h6 h7 h8 h11 h12 h13 h15, keep2 reg h3 h4 h5 h6 h11 h12 h13 h14]
  by_cases same : s1 = s2
  · subst same
    have runB := ExactDiv.run_bne_fall t2 4000 .x7 .x8 76 pc2' (by decide) rfl (by rw [x7_2, x8_2])
    set t3 := t2.setPC (BitVec.ofNat 64 (4096 + 4 * (4000 + 1)))
    have pc3 : t3.pc = BitVec.ofNat 64 (4096 + 4 * 4001) := rfl
    obtain ⟨pcA, valA, topA, memA, regsA⟩ := rAddEnd_fields t3 p0 p1 p2 p3 _ _ _ _
      (by rw [reg_pc, x3_2]) (by rw [reg_pc, x5_2]) (by rw [reg_pc, x6_2]) (by rw [reg_pc, x13_2])
      (by rw [reg_pc]) (by rw [reg_pc]) (by rw [reg_pc]) (by rw [reg_pc])
    have runA := run_rAdd t3 pc3
    set t4 := rAddEnd t3
    have pc4 : t4.pc = BitVec.ofNat 64 (4096 + 4 * 4018) := by rw [pcA, pc3]; decide
    have runJ := AddSubWide.run_jal t4 4018 124 pc4 (by decide) rfl
    set t5 := execInstrBr t4 (.JAL .x0 124)
    have regs5 : ∀ reg, t5.getReg reg = t4.getReg reg := AddSubWide.jal_regs t4 124
    refine ⟨t5, _, _, (run1.thenDo run2).thenDo ((runB.thenDo runA).thenDo runJ), by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · rw [AddSubWide.jal_pc, pc4]; decide
    · refine ⟨s1, ?_, ?_⟩
      · rw [regs5, regsA .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          reg_pc, x7_2]
      · have : num5 t5 = num5 t4 := by unfold num5; simp only [regs5]
        rw [this, valA, P1v]
        rw [P2v]; unfold sv; cases s1 <;> simp only [if_true, if_false, Bool.false_eq_true] <;> push_cast <;> ring
    · rw [regs5]; exact topA
    · intro a h; rw [AddSubWide.jal_mem, memA, mem_pc, memT2 a h]
    · refine regsFin t5 ?_
      intro r a b c d e f g h i; rw [regs5, regsA r a b c e f g h, reg_pc]
  · have runB := ExactDiv.run_bne_taken t2 4000 .x7 .x8 76 pc2' (by decide) rfl (by
      rw [x7_2, x8_2]; exact fun h => same ((signWord_eq_iff _ _).mp h))
    set t3 := t2.setPC (t2.pc + signExtend13 76)
    have pc3 : t3.pc = BitVec.ofNat 64 (4096 + 4 * 4019) := by
      show t2.pc + signExtend13 76 = _; rw [pc2']; decide
    obtain ⟨pcD, valD, topD, memD, regsD⟩ := rDifEnd_fields t3 p0 p1 p2 p3 _ _ _ _
      (by rw [reg_pc, x3_2]) (by rw [reg_pc, x5_2]) (by rw [reg_pc, x6_2]) (by rw [reg_pc, x13_2])
      (by rw [reg_pc]) (by rw [reg_pc]) (by rw [reg_pc]) (by rw [reg_pc])
    have runD := run_rDif t3 pc3
    set t4 := rDifEnd t3
    have pc4 : t4.pc = BitVec.ofNat 64 (4096 + 4 * 4036) := by rw [pcD, pc3]; decide
    rw [P1v, P2v] at valD
    have x7_4 : t4.getReg .x7 = signWordOf s1 := by
      rw [regsD .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc, x7_2]
    have x8_4 : t4.getReg .x8 = signWordOf s2 := by
      rw [regsD .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc, x8_2]
    have opp : s2 = !s1 := by cases s1 <;> cases s2 <;> first | rfl | exact absurd rfl same
    have regs4 : ∀ r, r ≠ .x3 → r ≠ .x5 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x15 →
        t4.getReg r = t2.getReg r := fun r a b c d e f g => by rw [regsD r a b c d e f g, reg_pc]
    by_cases borrow : (t4.getReg .x15).toNat = 0
    · have z : t4.getReg .x15 = 0#64 := BitVec.eq_of_toNat_eq (by rw [borrow]; rfl)
      have runQ := ExactDiv.run_beq_taken t4 4036 .x15 .x0 48 pc4 (by decide) rfl (by rw [z, reg_zero])
      set t5 := t4.setPC (t4.pc + signExtend13 48)
      have pc5 : t5.pc = BitVec.ofNat 64 (4096 + 4 * 4048) := by
        show t4.pc + signExtend13 48 = _; rw [pc4]; decide
      obtain ⟨pcZ, x8Z, memZ, regsZ⟩ := rZEnd_fields t5
      have runZ := run_rZ t5 pc5
      refine ⟨rZEnd t5, _, _, (run1.thenDo run2).thenDo (((runB.thenDo runD).thenDo runQ).thenDo runZ),
        by norm_num, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pcZ, pc5]; decide
      · refine ⟨s1, ?_, ?_⟩
        · rw [regsZ .x7 (by decide), reg_pc, x7_4]
        · unfold num5; rw [x8Z, regsZ .x3 (by decide), regsZ .x5 (by decide), regsZ .x6 (by decide),
            regsZ .x13 (by decide)]
          have e5 : ∀ r, t5.getReg r = t4.getReg r := fun r => by rw [reg_pc]
          rw [e5, e5, e5, e5]
          rw [borrow] at valD
          unfold val4 at valD
          subst opp; unfold sv; cases s1 <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.not_true,
            Bool.not_false] <;> simp only [BitVec.toNat_ofNat] <;> push_cast <;> omega
      · rw [x8Z]; decide
      · intro a h; rw [memZ, mem_pc, memD, mem_pc, memT2 a h]
      · refine regsFin _ ?_
        intro r a b c d e f g h i
        rw [regsZ r e, reg_pc, regs4 r a b c f g h i]
    · have one : (t4.getReg .x15).toNat = 1 := by omega
      have nz : t4.getReg .x15 ≠ t4.getReg .x0 := by
        rw [reg_zero]; intro h; rw [h] at one; exact absurd one (by decide)
      have runQ := ExactDiv.run_beq_fall t4 4036 .x15 .x0 48 pc4 (by decide) rfl nz
      set t5 := t4.setPC (BitVec.ofNat 64 (4096 + 4 * (4036 + 1)))
      have pc5 : t5.pc = BitVec.ofNat 64 (4096 + 4 * 4037) := rfl
      obtain ⟨pcN, valN, x7N, memN, regsN⟩ := rNegEnd_fields t5 (t4.getReg .x3) (t4.getReg .x5)
        (t4.getReg .x6) (t4.getReg .x13) (by rw [reg_pc]) (by rw [reg_pc]) (by rw [reg_pc]) (by rw [reg_pc])
      have runN := run_rNeg t5 pc5
      set t6 := rNegEnd t5
      have pc6 : t6.pc = BitVec.ofNat 64 (4096 + 4 * 4048) := by rw [pcN, pc5]; decide
      obtain ⟨pcZ, x8Z, memZ, regsZ⟩ := rZEnd_fields t6
      have runZ := run_rZ t6 pc6
      refine ⟨rZEnd t6, _, _, (run1.thenDo run2).thenDo ((((runB.thenDo runD).thenDo runQ).thenDo runN).thenDo runZ),
        by norm_num, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pcZ, pc6]; decide
      · refine ⟨s2, ?_, ?_⟩
        · rw [regsZ .x7 (by decide), x7N, reg_pc, x8_4]
        · unfold num5; rw [x8Z, regsZ .x3 (by decide), regsZ .x5 (by decide), regsZ .x6 (by decide),
            regsZ .x13 (by decide)]
          rw [one] at valD
          unfold val4 at valD valN
          have := (t4.getReg .x3).isLt; have := (t4.getReg .x5).isLt; have := (t4.getReg .x6).isLt
          have := (t4.getReg .x13).isLt
          have := (t6.getReg .x3).isLt; have := (t6.getReg .x5).isLt; have := (t6.getReg .x6).isLt
          have := (t6.getReg .x13).isLt
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, zero_mul, add_zero]
          subst opp; unfold sv; cases s1 <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.not_true,
            Bool.not_false] <;> push_cast <;> omega
      · rw [x8Z]; decide
      · intro a h; rw [memZ, memN, mem_pc, memD, mem_pc, memT2 a h]
      · refine regsFin _ ?_
        intro r a b c d e f g h i
        rw [regsZ r e, regsN r a b c d f h, reg_pc, regs4 r a b c f g h i]

end HermiteSVP.RiscvCandidate.Fz
