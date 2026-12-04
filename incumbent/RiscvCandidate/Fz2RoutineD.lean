import RiscvCandidate.Fz2RoutineC

/-!
Mid fused later-row routine, part D: the short quotient (`q < 2^128`, two Hensel words, four
limbs) from the window state.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The canonical limb count of a value below `2^128`. -/
def len4 (q : Nat) : Nat :=
  (if q < 2 ^ 96 then 0 else 1) + (if q < 2 ^ 64 then 0 else 1) + (if q < 2 ^ 32 then 0 else 1) +
    (if q < 1 then 0 else 1)

theorem len4_spec (q : Nat) (hq : q < 2 ^ 128) :
    len4 q ≤ 4 ∧ q < 2 ^ (32 * len4 q) ∧ (0 < len4 q → 2 ^ (32 * (len4 q - 1)) ≤ q) ∧ (len4 q = 0 → q = 0) := by
  unfold len4
  by_cases a : q < 1
  · have : q = 0 := by omega
    subst this; norm_num
  by_cases b : q < 2 ^ 32
  · simp only [a, b, show q < 2 ^ 64 by omega, show q < 2 ^ 96 by omega, if_true, if_false]
    norm_num; omega
  by_cases c : q < 2 ^ 64
  · simp only [a, b, c, show q < 2 ^ 96 by omega, if_true, if_false]
    norm_num; omega
  by_cases d : q < 2 ^ 96
  · simp only [a, b, c, d, if_true, if_false]; norm_num; omega
  · simp only [a, b, c, d, if_true, if_false]; norm_num; omega

/-- Tail contract of the routine: the quotient is stored, the return address followed. -/
structure TailOut (f fin : State) (dst : Nat) (value : Int) : Prop where
  pc : fin.pc = f.getReg .x1 &&& ~~~(1#64)
  stored : StoresInt fin (workSlot dst) value
  mem : ∀ address, (∀ off < 4096, address ≠ wordAddress (workSlot dst) off) → fin.getMem address = f.getMem address
  regs : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
    reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → fin.getReg reg = f.getReg reg

theorem mulW (a : Nat) (b : BitVec 64) : BitVec.ofNat 64 a * b = BitVec.ofNat 64 (a % 2 ^ 64 * b.toNat % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem subW (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 ((a + (2 ^ 64 - b)) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_mod]; omega

theorem ofT (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxRecDepth 100000 in
theorem short4_tail (f1 : State) (dst : Nat) (hd : dst < 288) (q o : Nat) (inv : BitVec 64) (S : Bool)
    (hq : q < 2 ^ 128) (ho : o < 2 ^ 64) (hinv : o * inv.toNat % 2 ^ 64 = 1)
    (pc : f1.pc = BitVec.ofNat 64 (4096 + 4 * 4075))
    (r3 : f1.getReg .x3 = BitVec.ofNat 64 (q * o % 2 ^ 64))
    (r5 : f1.getReg .x5 = BitVec.ofNat 64 (q * o / 2 ^ 64 % 2 ^ 64))
    (r12 : f1.getReg .x12 = BitVec.ofNat 64 o) (r4 : f1.getReg .x4 = inv)
    (r7 : f1.getReg .x7 = signWordOf S) (r9 : f1.getReg .x9 = workSlot dst) :
    ∃ fin, Runs Program.image f1 fin 27 36 ∧ TailOut f1 fin dst (sv S q) := by
  -- Hensel words
  obtain ⟨e0, hlt, e1⟩ := hstep q o inv.toNat 1 hinv ho (le_refl 1)
  simp only [show 64 * (1 + 1) = 128 by norm_num, show 64 * 1 = 64 by norm_num] at e0 hlt e1
  have Rlo : q * o % 2 ^ 128 % 2 ^ 64 = q * o % 2 ^ 64 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mod_mul_right_mod]
  have Rhi : q * o % 2 ^ 128 / 2 ^ 64 = q * o / 2 ^ 64 % 2 ^ 64 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mod_mul_right_div_self]
  rw [Rlo] at e0 hlt e1; rw [Rhi] at e1
  set q0 := q * o % 2 ^ 64 * inv.toNat % 2 ^ 64
  have q0lt : q0 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hQ0 : BitVec.ofNat 64 (q * o % 2 ^ 64) * inv = BitVec.ofNat 64 q0 := by rw [mulW, Nat.mod_mod]
  have mh : rv64_mulhu (BitVec.ofNat 64 q0) (BitVec.ofNat 64 o) = BitVec.ofNat 64 (q0 * o / 2 ^ 64) :=
    ExactDiv.mulhu_ofNat q0 o q0lt ho
  set q1 := q / 2 ^ 64
  have q1lt : q1 < 2 ^ 64 := by omega
  have hQ1 : (BitVec.ofNat 64 (q * o / 2 ^ 64 % 2 ^ 64) - rv64_mulhu (BitVec.ofNat 64 q0) (BitVec.ofNat 64 o)) * inv =
      BitVec.ofNat 64 q1 := by
    rw [mh, subW _ _ (Nat.mod_lt _ (by positivity)) hlt, e1, mulW, Nat.mod_mod, (hensel_step q1 o inv.toNat hinv).1,
      Nat.mod_eq_of_lt q1lt]
  obtain ⟨pcH, x3H, x5H, memH, regsH⟩ := rSHEnd_fields f1 _ _ _ _ r3 r5 r12 r4
  have runH := run_rSH f1 pc
  set f2 := rSHEnd f1
  rw [hQ0] at x3H; rw [hQ0, hQ1] at x5H
  have pc2 : f2.pc = BitVec.ofNat 64 (4096 + 4 * 4079) := by rw [pcH, pc]; decide
  obtain ⟨pcS, memS, regsS⟩ := rSSEnd_fields f2 _ _ _ _ x3H x5H
    (by rw [regsH .x7 (by decide) (by decide) (by decide), r7])
    (by rw [regsH .x9 (by decide) (by decide) (by decide), r9])
  have runS := run_rSS f2 dst hd pc2 (by rw [regsH .x9 (by decide) (by decide) (by decide), r9])
  set fin := rSSEnd f2
  rw [e0] at q0lt
  have q0v : q0 = q % 2 ^ 64 := e0
  have T0 : (BitVec.ofNat 64 q0).toNat = q % 2 ^ 64 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), q0v]
  have T1 : (BitVec.ofNat 64 q1).toNat = q1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt q1lt]
  set n := len4 q
  have i3 : ltBit (BitVec.ofNat 64 q1 >>> (32 : BitVec 6).toNat) = BitVec.ofNat 64 (if q < 2 ^ 96 then 0 else 1) :=
    ind_eq _ _ (by rw [shr32_toNat, T1]; omega)
  have i2 : ltBit (BitVec.ofNat 64 q1) = BitVec.ofNat 64 (if q < 2 ^ 64 then 0 else 1) :=
    ind_eq _ _ (by rw [T1]; omega)
  have i1 : ltBit (BitVec.ofNat 64 q1 ||| BitVec.ofNat 64 q0 >>> (32 : BitVec 6).toNat) =
      BitVec.ofNat 64 (if q < 2 ^ 32 then 0 else 1) :=
    ind_eq _ _ (by rw [toNat_or_zero, T1, shr32_toNat, T0]; omega)
  have i0 : ltBit (ltBit (BitVec.ofNat 64 q1 ||| BitVec.ofNat 64 q0 >>> (32 : BitVec 6).toNat) ||| BitVec.ofNat 64 q0) =
      BitVec.ofNat 64 (if q < 1 then 0 else 1) :=
    ind_eq _ _ (by simp only [toNat_or_zero, ltBit_toNat, T1, shr32_toNat, T0]; split <;> omega)
  have lenW : ltBit (BitVec.ofNat 64 q1 >>> (32 : BitVec 6).toNat) + ltBit (BitVec.ofNat 64 q1) +
      ltBit (BitVec.ofNat 64 q1 ||| BitVec.ofNat 64 q0 >>> (32 : BitVec 6).toNat) +
      ltBit (ltBit (BitVec.ofNat 64 q1 ||| BitVec.ofNat 64 q0 >>> (32 : BitVec 6).toNat) ||| BitVec.ofNat 64 q0) =
      BitVec.ofNat 64 n := by
    rw [i0, i3, i2, i1, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; rfl
  have signW : signWordOf S &&& ltBit (ltBit (BitVec.ofNat 64 q1 ||| BitVec.ofNat 64 q0 >>> (32 : BitVec 6).toNat) |||
      BitVec.ofNat 64 q0) = signWordOf (S && decide (q ≠ 0)) := by
    rw [i0]; unfold signWordOf; cases S <;> by_cases h : q = 0 <;> simp [h] <;> first | decide | (simp at h; omega)
  have a0 : workSlot dst + signExtend12 0 = wordAddress (workSlot dst) 0 := by unfold wordAddress; congr 1
  have a8 : workSlot dst + signExtend12 8 = wordAddress (workSlot dst) 8 := by unfold wordAddress; congr 1
  have a16 : workSlot dst + signExtend12 16 = wordAddress (workSlot dst) 16 := by unfold wordAddress; congr 1
  have a24 : workSlot dst + signExtend12 24 = wordAddress (workSlot dst) 24 := by unfold wordAddress; congr 1
  have a32 : workSlot dst + signExtend12 32 = wordAddress (workSlot dst) 32 := by unfold wordAddress; congr 1
  have a40 : workSlot dst + signExtend12 40 = wordAddress (workSlot dst) 40 := by unfold wordAddress; congr 1
  have ne : ∀ p r, p < 4096 → r < 4096 → p ≠ r → wordAddress (workSlot dst) p ≠ wordAddress (workSlot dst) r :=
    fun p r hp hr h => ExactDiv.wordAddress_ne dst p r hd (by omega) (by omega) h
  have memF : ∀ a, fin.getMem a =
      if a = wordAddress (workSlot dst) 32 then BitVec.ofNat 64 (q1 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 16 then BitVec.ofNat 64 (q % 2 ^ 64 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 40 then BitVec.ofNat 64 (q1 / 2 ^ 32)
      else if a = wordAddress (workSlot dst) 24 then BitVec.ofNat 64 (q % 2 ^ 64 / 2 ^ 32)
      else if a = wordAddress (workSlot dst) 8 then BitVec.ofNat 64 n
      else if a = wordAddress (workSlot dst) 0 then signWordOf (S && decide (q ≠ 0))
      else f1.getMem a := by
    intro a
    rw [memS, a32, a16, a40, a24, a8, a0, lenW, signW, lo32_val, lo32_val, hi32_val, hi32_val, T0, T1, memH]
  obtain ⟨nle, hP, htop4, hzero⟩ := len4_spec q hq
  have lv : ∀ k : Nat, k < 4 → (fun j => q / 2 ^ (32 * j) % 2 ^ 32) k =
      [q % 2 ^ 64 % 2 ^ 32, q % 2 ^ 64 / 2 ^ 32, q1 % 2 ^ 32, q1 / 2 ^ 32].getD k 0 := by
    intro k hk; interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> norm_num <;> omega
  obtain ⟨st, vl⟩ := fz_stores fin (workSlot dst) (workSlot_safe dst hd) q n (S && decide (q ≠ 0)) (by omega)
    hP htop4 (by intro h; have := hzero h; simp [this])
    (by
      rw [← ExactDiv.wordAddress_zero (workSlot dst), memF]
      simp only [if_neg (ne 0 32 (by norm_num) (by norm_num) (by norm_num)), if_neg (ne 0 16 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 0 40 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 0 24 (by norm_num) (by norm_num) (by norm_num)), if_neg (ne 0 8 (by norm_num) (by norm_num) (by norm_num)),
        if_true])
    (by
      rw [show workSlot dst + 8 = wordAddress (workSlot dst) 8 from rfl, memF]
      simp only [if_neg (ne 8 32 (by norm_num) (by norm_num) (by norm_num)), if_neg (ne 8 16 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 8 40 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 8 24 (by norm_num) (by norm_num) (by norm_num)), if_true])
    (by
      intro i hi
      have hi4 : i < 4 := by omega
      rw [show limbAddress (workSlot dst) i = wordAddress (workSlot dst) (16 + 8 * i) from rfl, memF]
      have e := lv i hi4
      simp only at e
      rw [e]
      interval_cases i
      · simp only [if_neg (ne 16 32 (by norm_num) (by norm_num) (by norm_num)), if_true, List.getD_cons_zero]
      · simp only [if_neg (ne 24 32 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 24 16 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 24 40 (by norm_num) (by norm_num) (by norm_num)), if_true, List.getD_cons_zero, List.getD_cons_succ]
      · simp only [if_true, List.getD_cons_zero, List.getD_cons_succ]
      · simp only [if_neg (ne 40 32 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 40 16 (by norm_num) (by norm_num) (by norm_num)),
          if_true, List.getD_cons_zero, List.getD_cons_succ])
  refine ⟨fin, runH.thenDo runS, ⟨?_, ⟨_, _, st, ?_⟩, ?_, ?_⟩⟩
  · rw [pcS, regsH .x1 (by decide) (by decide) (by decide)]
  · rw [signedLimbValue, vl]
    unfold sv; cases S <;> by_cases h : q = 0 <;> simp [h]
  · intro a outside
    rw [memF, if_neg (outside 32 (by norm_num)), if_neg (outside 16 (by norm_num)),
      if_neg (outside 40 (by norm_num)), if_neg (outside 24 (by norm_num)), if_neg (outside 8 (by norm_num)),
      if_neg (outside 0 (by norm_num))]
  · intro reg h3 h4 h5 h6 h7 h8 h11 h12 h13 h14 h15
    rw [regsS reg h3 h5 h6 h7 h13 h14 h15, regsH reg h3 h5 h11]

end HermiteSVP.RiscvCandidate.Fz
