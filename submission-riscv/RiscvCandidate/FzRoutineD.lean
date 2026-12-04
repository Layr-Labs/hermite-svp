import RiscvCandidate.FzRoutineC

/-!
Fused later-row routine, part D: the three-word Hensel quotient of the long path.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- One Hensel step: the low word of an exact quotient, and the high part of its product. -/
theorem hensel_step (q o inv : Nat) (hinv : o * inv % 2 ^ 64 = 1) :
    (q * o % 2 ^ 64) * inv % 2 ^ 64 = q % 2 ^ 64 ∧
    (q % 2 ^ 64) * o = (q % 2 ^ 64) * o / 2 ^ 64 * 2 ^ 64 + q * o % 2 ^ 64 := by
  constructor
  · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
  · have e : (q % 2 ^ 64) * o % 2 ^ 64 = q * o % 2 ^ 64 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have := Nat.div_add_mod ((q % 2 ^ 64) * o) (2 ^ 64)
    rw [e] at this; linarith

theorem hensel3 (q o inv : Nat) (hq : q < 2 ^ 192) (ho : o < 2 ^ 64) (hinv : o * inv % 2 ^ 64 = 1)
    (hA : q * o < 2 ^ 192) :
    let A := q * o
    let W0 := A % 2 ^ 64
    let W1 := A / 2 ^ 64 % 2 ^ 64
    let W2 := A / 2 ^ 128 % 2 ^ 64
    let q0 := W0 * inv % 2 ^ 64
    let h0 := q0 * o / 2 ^ 64
    let R0 := (W1 + (2 ^ 64 - h0)) % 2 ^ 64
    let br := if W1 < h0 then 1 else 0
    let R1 := (W2 + (2 ^ 64 - br)) % 2 ^ 64
    let q1 := R0 * inv % 2 ^ 64
    let h1 := q1 * o / 2 ^ 64
    let R2 := (R1 + (2 ^ 64 - h1)) % 2 ^ 64
    let q2 := R2 * inv % 2 ^ 64
    q0 + q1 * 2 ^ 64 + q2 * 2 ^ 128 = q := by
  intro A W0 W1 W2 q0 h0 R0 br R1 q1 h1 R2 q2
  obtain ⟨s0, p0⟩ := hensel_step q o inv hinv
  have hq0 : q0 = q % 2 ^ 64 := s0
  set q' := q / 2 ^ 64
  have qsplit : q = q % 2 ^ 64 + q' * 2 ^ 64 := by omega
  have h0lt : h0 < 2 ^ 64 := by
    show q0 * o / 2 ^ 64 < 2 ^ 64
    apply Nat.div_lt_of_lt_mul
    have : q0 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
    calc q0 * o < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' this ho
      _ = _ := by norm_num
  -- A / 2^64 = h0 + q'·o
  have Ahi : A / 2 ^ 64 = h0 + q' * o := by
    have e : A = W0 + (h0 + q' * o) * 2 ^ 64 := by
      show q * o = q * o % 2 ^ 64 + (q0 * o / 2 ^ 64 + q' * o) * 2 ^ 64
      have := p0; rw [← hq0] at this
      conv_lhs => rw [qsplit]
      rw [← hq0]; nlinarith [this]
    rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]; ring
  have Asplit : A / 2 ^ 64 = W1 + W2 * 2 ^ 64 := by
    have : A / 2 ^ 64 < 2 ^ 128 := by
      apply Nat.div_lt_of_lt_mul; calc A < 2 ^ 192 := hA
        _ = 2 ^ 64 * 2 ^ 128 := by norm_num
    show A / 2 ^ 64 = A / 2 ^ 64 % 2 ^ 64 + A / 2 ^ 128 % 2 ^ 64 * 2 ^ 64
    rw [show A / 2 ^ 128 = A / 2 ^ 64 / 2 ^ 64 by rw [Nat.div_div_eq_div_mul]; norm_num]
    rw [Nat.mod_eq_of_lt (a := A / 2 ^ 64 / 2 ^ 64) (Nat.div_lt_of_lt_mul (by norm_num; omega))]
    omega
  set X := q' * o
  have Xlt : X < 2 ^ 128 := by omega
  have hW1 : W1 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hW2 : W2 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have Rsum : R0 + R1 * 2 ^ 64 = X := by
    show (W1 + (2 ^ 64 - h0)) % 2 ^ 64 + (W2 + (2 ^ 64 - (if W1 < h0 then 1 else 0))) % 2 ^ 64 * 2 ^ 64 = X
    split <;> omega
  -- second word
  obtain ⟨s1, p1⟩ := hensel_step q' o inv hinv
  have R0v : R0 = q' * o % 2 ^ 64 := by
    have : R0 < 2 ^ 64 := Nat.mod_lt _ (by positivity); omega
  have hq1 : q1 = q' % 2 ^ 64 := by show R0 * inv % 2 ^ 64 = _; rw [R0v]; exact s1
  set q'' := q' / 2 ^ 64
  have q'split : q' = q' % 2 ^ 64 + q'' * 2 ^ 64 := by omega
  have R1v : R1 = h1 + q'' * o := by
    have e : X = R0 + (h1 + q'' * o) * 2 ^ 64 := by
      show q' * o = R0 + (q1 * o / 2 ^ 64 + q'' * o) * 2 ^ 64
      have := p1; rw [← hq1, ← R0v] at this
      conv_lhs => rw [q'split]
      rw [← hq1]; nlinarith [this]
    have : R0 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
    omega
  have hq2v : R2 = q'' * o % 2 ^ 64 := by
    show (R1 + (2 ^ 64 - h1)) % 2 ^ 64 = _
    rw [R1v]
    have h1lt : h1 < 2 ^ 64 := by
      show q1 * o / 2 ^ 64 < 2 ^ 64
      apply Nat.div_lt_of_lt_mul
      have : q1 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
      calc q1 * o < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' this ho
        _ = _ := by norm_num
    omega
  have q''lt : q'' < 2 ^ 64 := by
    show q / 2 ^ 64 / 2 ^ 64 < 2 ^ 64
    rw [Nat.div_div_eq_div_mul]; apply Nat.div_lt_of_lt_mul; calc q < 2 ^ 192 := hq
      _ = _ := by norm_num
  have hq2 : q2 = q'' := by
    show R2 * inv % 2 ^ 64 = q''
    rw [hq2v, (hensel_step q'' o inv hinv).1, Nat.mod_eq_of_lt q''lt]
  rw [hq0, hq1, hq2]; omega

def zChain (Q0 Q1 Q2 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let z3 := Q2 ||| Q1 >>> (32 : BitVec 6).toNat
  let z2 := z3 ||| Q1
  let z1 := z2 ||| Q0 >>> (32 : BitVec 6).toNat
  (z3, z2, z1, z1 ||| Q0)

set_option maxRecDepth 100000 in
theorem rzLEnd_fields (s : State) (lo hi top t A den B Dd sw Q0 Q1 Q2 : BitVec 64)
    (r11 : s.getReg .x11 = lo) (r3 : s.getReg .x3 = hi) (r5 : s.getReg .x5 = top) (r12 : s.getReg .x12 = den)
    (r13 : s.getReg .x13 = t) (r14 : s.getReg .x14 = A)
    (r15 : s.getReg .x15 = B) (r7 : s.getReg .x7 = sw) (r9 : s.getReg .x9 = Dd)
    (hQ0 : (lo >>> (t.toNat % 64) + hi <<< (1 : BitVec 6).toNat <<< (A.toNat % 64)) * B = Q0)
    (hQ1 : (hi >>> (t.toNat % 64) + top <<< (1 : BitVec 6).toNat <<< (A.toNat % 64) -
      rv64_mulhu Q0 (den >>> (t.toNat % 64))) * B = Q1)
    (hQ2 : ((top >>> (t.toNat % 64) -
      (if (hi >>> (t.toNat % 64) + top <<< (1 : BitVec 6).toNat <<< (A.toNat % 64)).ult
        (rv64_mulhu Q0 (den >>> (t.toNat % 64))) = true then 1 else 0)) -
      rv64_mulhu Q1 (den >>> (t.toNat % 64))) * B = Q2) :
    (rzLEnd s).pc = s.getReg .x1 &&& ~~~(1#64) ∧
    (∀ a, (rzLEnd s).getMem a =
      if a = Dd + signExtend12 32 then Q1 <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 16 then Q0 <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 48 then Q2
      else if a = Dd + signExtend12 40 then Q1 >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 24 then Q0 >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 8 then
        ltBit Q2 + ltBit (zChain Q0 Q1 Q2).1 + ltBit (zChain Q0 Q1 Q2).2.1 + ltBit (zChain Q0 Q1 Q2).2.2.1 +
          ltBit (zChain Q0 Q1 Q2).2.2.2
      else if a = Dd + signExtend12 0 then sw &&& ltBit (zChain Q0 Q1 Q2).2.2.2
      else s.getMem a) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 →
      reg ≠ .x13 → reg ≠ .x14 → (rzLEnd s).getReg reg = s.getReg reg) := by
  simp only [rzLEnd, rzLInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, pc_setReg,
    reduceCtorEq, ↓reduceIte, reg_zero, r11, r3, r13, r14, r15, r7, r9, r5, r12, hQ0]
  simp only [hQ1]
  simp only [hQ2]
  refine ⟨?_, fun a => ?_, ?_⟩
  · rw [ExactDiv.ext0, BitVec.add_zero]
  · rfl
  · intro reg h3 h4 h5 h6 h7 h11 h12 h13 h14
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h3, h4, h5, h6, h7, h11, h12, h13, h14, ↓reduceIte]

theorem toNat_or_zero (x y : BitVec 64) : (x ||| y).toNat = 0 ↔ x.toNat = 0 ∧ y.toNat = 0 := by
  rw [BitVec.toNat_or, Nat.or_eq_zero_iff]

theorem shr32_toNat (x : BitVec 64) : (x >>> (32 : BitVec 6).toNat).toNat = x.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem hi32_val (x : BitVec 64) : x >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 (x.toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [shr32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

theorem lo32_val (x : BitVec 64) :
    x <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  show x.toNat * 2 ^ 32 % 2 ^ 64 / 2 ^ 32 = x.toNat % 2 ^ 32 % 2 ^ 64
  rw [Nat.mod_eq_of_lt (a := x.toNat % 2 ^ 32) (by omega), show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num,
    Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by norm_num)]

theorem ind_eq (x : BitVec 64) (c : Prop) [Decidable c] (h : x.toNat = 0 ↔ c) :
    ltBit x = BitVec.ofNat 64 (if c then 0 else 1) := by
  rw [ltBit_val]; by_cases hc : c <;> simp [hc, h]

/-- The canonical limb count of a value below `2^160`. -/
def len5 (q : Nat) : Nat :=
  (if q < 2 ^ 128 then 0 else 1) + (if q < 2 ^ 96 then 0 else 1) + (if q < 2 ^ 64 then 0 else 1) +
    (if q < 2 ^ 32 then 0 else 1) + (if q < 1 then 0 else 1)

theorem len5_spec (q : Nat) (hq : q < 2 ^ 160) :
    len5 q ≤ 5 ∧ q < 2 ^ (32 * len5 q) ∧ (0 < len5 q → 2 ^ (32 * (len5 q - 1)) ≤ q) ∧ (len5 q = 0 → q = 0) := by
  unfold len5
  by_cases a : q < 1
  · have : q = 0 := by omega
    subst this; norm_num
  by_cases b : q < 2 ^ 32
  · simp only [a, b, show q < 2 ^ 64 by omega, show q < 2 ^ 96 by omega, show q < 2 ^ 128 by omega, if_true, if_false]
    norm_num; omega
  by_cases c : q < 2 ^ 64
  · simp only [a, b, c, show q < 2 ^ 96 by omega, show q < 2 ^ 128 by omega, if_true, if_false]
    norm_num; omega
  by_cases d : q < 2 ^ 96
  · simp only [a, b, c, d, show q < 2 ^ 128 by omega, if_true, if_false]; norm_num; omega
  by_cases e : q < 2 ^ 128
  · simp only [a, b, c, d, e, if_true, if_false]; norm_num; omega
  · simp only [a, b, c, d, e, if_true, if_false]; norm_num; omega

theorem window_hi (lo hi top t : Nat) (hlo : lo < 2 ^ 64) (ht : t < 64) :
    (lo + hi * 2 ^ 64) / 2 ^ t % 2 ^ 64 = (lo + hi * 2 ^ 64 + top * 2 ^ 128) / 2 ^ t % 2 ^ 64 := by
  have e : lo + hi * 2 ^ 64 + top * 2 ^ 128 = lo + hi * 2 ^ 64 + (top * 2 ^ (128 - t - 64) * 2 ^ 64) * 2 ^ t := by
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 3; omega
  rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]

set_option maxRecDepth 100000 in
theorem long_out (s f0 : State) (dst D t : Nat) (hd : dst < 288) (inv : BitVec 64) (N : Int)
    (num : NumOut s f0 N (BitVec.ofNat 64 D) (BitVec.ofNat 64 t) (BitVec.ofNat 64 (63 - t)) inv)
    (hD : 0 < D) (hD64 : D < 2 ^ 64) (ht : t < 64) (hdvd : 2 ^ t ∣ D)
    (hinv : D / 2 ^ t * inv.toNat % 2 ^ 64 = 1) (hN : (D : Int) ∣ N)
    (r9 : f0.getReg .x9 = workSlot dst)
    (notShort : ¬ (f0.getReg .x5 = 0#64 ∧ (f0.getReg .x3).toNat < D)) :
    ∃ fin steps cycles, Runs Program.image f0 fin steps cycles ∧ cycles ≤ 64 ∧ RoutineOut f0 fin dst (N / D) := by
  obtain ⟨S, x7S, valS⟩ := num.sign
  -- reach the long block
  have reach : ∃ f2 k2 c2, Runs Program.image f0 f2 k2 c2 ∧ c2 ≤ 2 ∧ f2.pc = BitVec.ofNat 64 (4096 + 4 * 3725) ∧
      (∀ reg, f2.getReg reg = f0.getReg reg) ∧ (∀ a, f2.getMem a = f0.getMem a) := by
    by_cases top0 : f0.getReg .x5 = 0#64
    · have runA := ExactDiv.run_bne_fall f0 3723 .x5 .x0 _ num.pc (by decide) rfl (by rw [top0, reg_zero])
      set f1 := f0.setPC (BitVec.ofNat 64 (4096 + 4 * (3723 + 1)))
      have notLess : BitVec.ult (f1.getReg .x3) (f1.getReg .x12) = false := by
        rw [reg_pc, reg_pc, num.den]
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hD64, decide_eq_false_iff_not]
        exact fun h => notShort ⟨top0, h⟩
      have runB := ExactDiv.run_bltu_fall' f1 3724 .x3 .x12 192 rfl (by decide) rfl notLess
      exact ⟨_, _, _, runA.thenDo runB, le_refl _, rfl, fun reg => by rw [reg_pc, reg_pc],
        fun a => by rw [mem_pc, mem_pc]⟩
    · have runA := ExactDiv.run_bne_taken f0 3723 .x5 .x0 8 num.pc (by decide) rfl (by rw [reg_zero]; exact top0)
      refine ⟨_, _, _, runA, by norm_num, ?_, fun reg => by rw [reg_pc], fun a => by rw [mem_pc]⟩
      show f0.pc + signExtend13 8 = _; rw [num.pc]; decide
  obtain ⟨f2, k2, c2, run2, c2le, pc2, regs2, mem2⟩ := reach
  set lo := (f0.getReg .x11).toNat
  set hi := (f0.getReg .x3).toNat
  set top := (f0.getReg .x5).toNat
  have hlo : lo < 2 ^ 64 := (f0.getReg .x11).isLt
  have hhi : hi < 2 ^ 64 := (f0.getReg .x3).isLt
  have htop : top ≤ 1 := num.top
  set M := numMag f0
  have Mdef : M = lo + hi * 2 ^ 64 + top * 2 ^ 128 := rfl
  have dvdM : D ∣ M := by
    have := Int.natAbs_dvd_natAbs.mpr hN; rw [← valS, natAbs_sv] at this; simpa using this
  obtain ⟨q, hq⟩ := dvdM
  have hqD : M = q * D := by rw [hq]; ring
  have Mlt : M < 2 ^ 129 := by omega
  have qle : q ≤ M := by rw [hqD]; exact Nat.le_mul_of_pos_right q hD
  obtain ⟨o, ho⟩ := hdvd
  have hpos : 0 < 2 ^ t := by positivity
  have hodd : D / 2 ^ t = o := by rw [ho]; exact Nat.mul_div_cancel_left o hpos
  have olt : o < 2 ^ 64 := by rw [← hodd]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hD64
  have hinv' : o * inv.toNat % 2 ^ 64 = 1 := by rw [← hodd]; exact hinv
  have hA : M / 2 ^ t = q * o := by
    rw [hqD, ho, show q * (2 ^ t * o) = q * o * 2 ^ t by ring, Nat.mul_div_cancel _ hpos]
  have Alt : q * o < 2 ^ 192 := by
    rw [← hA]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  -- words of the shifted numerator
  have W0e : (lo + hi * 2 ^ 64) / 2 ^ t % 2 ^ 64 = q * o % 2 ^ 64 := by
    rw [window_hi lo hi top t hlo ht, ← Mdef, hA]
  have W1e : (hi + top * 2 ^ 64) / 2 ^ t % 2 ^ 64 = q * o / 2 ^ 64 % 2 ^ 64 := by
    rw [← hA, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm t 64, pow_add, ← Nat.div_div_eq_div_mul]
    congr 2
    rw [Mdef, show lo + hi * 2 ^ 64 + top * 2 ^ 128 = lo + (hi + top * 2 ^ 64) * 2 ^ 64 by ring,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
  have W2e : top / 2 ^ t = q * o / 2 ^ 128 % 2 ^ 64 := by
    rw [← hA, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm t 128, pow_add, ← Nat.div_div_eq_div_mul]
    have : M / 2 ^ 128 = top := by
      rw [Mdef, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
    rw [this, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  -- BitVec forms
  have x13 : f2.getReg .x13 = BitVec.ofNat 64 t := by rw [regs2, num.sh]
  have shT : (BitVec.ofNat 64 t).toNat % 64 = t := by rw [BitVec.toNat_ofNat]; omega
  have oW : BitVec.ofNat 64 D >>> ((BitVec.ofNat 64 t).toNat % 64) = BitVec.ofNat 64 o := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, shT, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hD64,
      Nat.shiftRight_eq_div_pow, hodd, Nat.mod_eq_of_lt olt]
  have W0W : (BitVec.ofNat 64 lo) >>> ((BitVec.ofNat 64 t).toNat % 64) +
      (BitVec.ofNat 64 hi) <<< (1 : BitVec 6).toNat <<< ((BitVec.ofNat 64 (63 - t)).toNat % 64) =
      BitVec.ofNat 64 (q * o % 2 ^ 64) := by rw [window2 lo hi t hlo hhi ht, W0e]
  have W1W : (BitVec.ofNat 64 hi) >>> ((BitVec.ofNat 64 t).toNat % 64) +
      (BitVec.ofNat 64 top) <<< (1 : BitVec 6).toNat <<< ((BitVec.ofNat 64 (63 - t)).toNat % 64) =
      BitVec.ofNat 64 (q * o / 2 ^ 64 % 2 ^ 64) := by rw [window2 hi top t hhi (by omega) ht, W1e]
  have W2W : (BitVec.ofNat 64 top) >>> ((BitVec.ofNat 64 t).toNat % 64) = BitVec.ofNat 64 (q * o / 2 ^ 128 % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, shT, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : top < 2 ^ 64),
      Nat.shiftRight_eq_div_pow, W2e, Nat.mod_mod]
  set W0 := q * o % 2 ^ 64
  set W1 := q * o / 2 ^ 64 % 2 ^ 64
  set W2 := q * o / 2 ^ 128 % 2 ^ 64
  set q0 := W0 * inv.toNat % 2 ^ 64
  set h0 := q0 * o / 2 ^ 64
  set br := if W1 < h0 then 1 else 0
  set q1 := (W1 + (2 ^ 64 - h0)) % 2 ^ 64 * inv.toNat % 2 ^ 64
  set h1 := q1 * o / 2 ^ 64
  set q2 := ((W2 + (2 ^ 64 - br)) % 2 ^ 64 + (2 ^ 64 - h1)) % 2 ^ 64 * inv.toNat % 2 ^ 64
  have hens : q0 + q1 * 2 ^ 64 + q2 * 2 ^ 128 = q := hensel3 q o inv.toNat (by omega) olt hinv' Alt
  have q0lt : q0 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have q1lt : q1 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have q2lt : q2 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have W1lt : W1 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have W2lt : W2 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have h0lt : h0 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    calc q0 * o < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' q0lt olt
      _ = _ := by norm_num)
  have h1lt : h1 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    calc q1 * o < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' q1lt olt
      _ = _ := by norm_num)
  set Q0 := BitVec.ofNat 64 q0
  set Q1 := BitVec.ofNat 64 q1
  set Q2 := BitVec.ofNat 64 q2
  have mulW : ∀ (a : Nat) (b : BitVec 64), BitVec.ofNat 64 a * b = BitVec.ofNat 64 (a % 2 ^ 64 * b.toNat % 2 ^ 64) := by
    intro a b; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]
  have subW : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 →
      BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 ((a + (2 ^ 64 - b)) % 2 ^ 64) := by
    intro a b ha hb; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb, Nat.mod_mod]; omega
  have hQ0 : BitVec.ofNat 64 W0 * inv = Q0 := by rw [mulW, Nat.mod_mod]
  have mh0 : rv64_mulhu Q0 (BitVec.ofNat 64 o) = BitVec.ofNat 64 h0 := ExactDiv.mulhu_ofNat q0 o q0lt olt
  have mh1 : rv64_mulhu Q1 (BitVec.ofNat 64 o) = BitVec.ofNat 64 h1 := ExactDiv.mulhu_ofNat q1 o q1lt olt
  have hQ1 : (BitVec.ofNat 64 W1 - rv64_mulhu Q0 (BitVec.ofNat 64 o)) * inv = Q1 := by
    rw [mh0, subW _ _ W1lt h0lt, mulW, Nat.mod_mod]
  have brW : (if (BitVec.ofNat 64 W1).ult (BitVec.ofNat 64 h0) = true then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 br := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt W1lt, Nat.mod_eq_of_lt h0lt, decide_eq_true_eq, br]
    split <;> rfl
  have hQ2 : ((BitVec.ofNat 64 W2 - (if (BitVec.ofNat 64 W1).ult (rv64_mulhu Q0 (BitVec.ofNat 64 o)) = true then 1 else 0)) -
      rv64_mulhu Q1 (BitVec.ofNat 64 o)) * inv = Q2 := by
    rw [mh0, brW, mh1, subW _ _ W2lt (by simp only [br]; split <;> norm_num), subW _ _ (Nat.mod_lt _ (by positivity)) h1lt,
      mulW, Nat.mod_mod]
  have ofT : ∀ x : BitVec 64, x = BitVec.ofNat 64 x.toNat := fun x => by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨pcL, memL, regsL⟩ := rzLEnd_fields f2 (BitVec.ofNat 64 lo) (BitVec.ofNat 64 hi) (BitVec.ofNat 64 top)
    (BitVec.ofNat 64 t) (BitVec.ofNat 64 (63 - t)) (BitVec.ofNat 64 D) inv (workSlot dst) (signWordOf S) Q0 Q1 Q2
    (by rw [regs2]; exact ofT _) (by rw [regs2]; exact ofT _) (by rw [regs2]; exact ofT _)
    (by rw [regs2, num.den]) x13
    (by rw [regs2, num.sh']) (by rw [regs2, num.inv]) (by rw [regs2, x7S]) (by rw [regs2, r9])
    (by rw [W0W]; exact hQ0) (by rw [W1W, oW]; exact hQ1) (by rw [W2W, W1W, oW]; exact hQ2)
  have runL := run_rzL f2 dst hd pc2 (by rw [regs2, r9])
  set fin := rzLEnd f2
  -- limbs and length
  have T0 : Q0.toNat = q0 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt q0lt]
  have T1 : Q1.toNat = q1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt q1lt]
  have T2 : Q2.toNat = q2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt q2lt]
  set n := len5 q
  have i4 : ltBit Q2 = BitVec.ofNat 64 (if q < 2 ^ 128 then 0 else 1) :=
    ind_eq _ _ (by rw [T2]; omega)
  have i3 : ltBit (zChain Q0 Q1 Q2).1 = BitVec.ofNat 64 (if q < 2 ^ 96 then 0 else 1) :=
    ind_eq _ _ (by show (Q2 ||| Q1 >>> (32 : BitVec 6).toNat).toNat = 0 ↔ _
                   rw [toNat_or_zero, T2, shr32_toNat, T1]; omega)
  have i2 : ltBit (zChain Q0 Q1 Q2).2.1 = BitVec.ofNat 64 (if q < 2 ^ 64 then 0 else 1) :=
    ind_eq _ _ (by show (Q2 ||| Q1 >>> (32 : BitVec 6).toNat ||| Q1).toNat = 0 ↔ _
                   rw [toNat_or_zero, toNat_or_zero, T2, shr32_toNat, T1]; omega)
  have i1 : ltBit (zChain Q0 Q1 Q2).2.2.1 = BitVec.ofNat 64 (if q < 2 ^ 32 then 0 else 1) :=
    ind_eq _ _ (by show (Q2 ||| Q1 >>> (32 : BitVec 6).toNat ||| Q1 ||| Q0 >>> (32 : BitVec 6).toNat).toNat = 0 ↔ _
                   rw [toNat_or_zero, toNat_or_zero, toNat_or_zero, T2, shr32_toNat, shr32_toNat, T1, T0]; omega)
  have i0 : ltBit (zChain Q0 Q1 Q2).2.2.2 = BitVec.ofNat 64 (if q < 1 then 0 else 1) :=
    ind_eq _ _ (by show (Q2 ||| Q1 >>> (32 : BitVec 6).toNat ||| Q1 ||| Q0 >>> (32 : BitVec 6).toNat ||| Q0).toNat = 0 ↔ _
                   rw [toNat_or_zero, toNat_or_zero, toNat_or_zero, toNat_or_zero, T2, shr32_toNat, shr32_toNat, T1, T0]
                   omega)
  have lenW : ltBit Q2 + ltBit (zChain Q0 Q1 Q2).1 + ltBit (zChain Q0 Q1 Q2).2.1 + ltBit (zChain Q0 Q1 Q2).2.2.1 +
      ltBit (zChain Q0 Q1 Q2).2.2.2 = BitVec.ofNat 64 n := by
    rw [i4, i3, i2, i1, i0, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; rfl
  have signW : signWordOf S &&& ltBit (zChain Q0 Q1 Q2).2.2.2 = signWordOf (S && decide (q ≠ 0)) := by
    rw [i0]; unfold signWordOf; cases S <;> by_cases h : q = 0 <;> simp [h] <;> first | decide | (simp at h; omega)
  have a0 : workSlot dst + signExtend12 0 = wordAddress (workSlot dst) 0 := by unfold wordAddress; congr 1
  have a8 : workSlot dst + signExtend12 8 = wordAddress (workSlot dst) 8 := by unfold wordAddress; congr 1
  have a16 : workSlot dst + signExtend12 16 = wordAddress (workSlot dst) 16 := by unfold wordAddress; congr 1
  have a24 : workSlot dst + signExtend12 24 = wordAddress (workSlot dst) 24 := by unfold wordAddress; congr 1
  have a32 : workSlot dst + signExtend12 32 = wordAddress (workSlot dst) 32 := by unfold wordAddress; congr 1
  have a40 : workSlot dst + signExtend12 40 = wordAddress (workSlot dst) 40 := by unfold wordAddress; congr 1
  have a48 : workSlot dst + signExtend12 48 = wordAddress (workSlot dst) 48 := by unfold wordAddress; congr 1
  have ne : ∀ p r, p < 4096 → r < 4096 → p ≠ r → wordAddress (workSlot dst) p ≠ wordAddress (workSlot dst) r :=
    fun p r hp hr h => ExactDiv.wordAddress_ne dst p r hd (by omega) (by omega) h
  have memF : ∀ a, fin.getMem a =
      if a = wordAddress (workSlot dst) 32 then BitVec.ofNat 64 (q1 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 16 then BitVec.ofNat 64 (q0 % 2 ^ 32)
      else if a = wordAddress (workSlot dst) 48 then Q2
      else if a = wordAddress (workSlot dst) 40 then BitVec.ofNat 64 (q1 / 2 ^ 32)
      else if a = wordAddress (workSlot dst) 24 then BitVec.ofNat 64 (q0 / 2 ^ 32)
      else if a = wordAddress (workSlot dst) 8 then BitVec.ofNat 64 n
      else if a = wordAddress (workSlot dst) 0 then signWordOf (S && decide (q ≠ 0))
      else f0.getMem a := by
    intro a
    rw [memL, a32, a16, a48, a40, a24, a8, a0, lenW, signW, lo32_val, lo32_val, hi32_val, hi32_val, T0, T1, mem2]
  obtain ⟨nle, hP, htop5, hzero⟩ := len5_spec q (by omega)
  have lv : ∀ k : Nat, k < 5 → (fun j => q / 2 ^ (32 * j) % 2 ^ 32) k =
      [q0 % 2 ^ 32, q0 / 2 ^ 32, q1 % 2 ^ 32, q1 / 2 ^ 32, q2 % 2 ^ 32].getD k 0 := by
    intro k hk; interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> norm_num <;> omega
  have q2s : q2 < 2 ^ 32 := by omega
  have N0 := ne 16 32 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨st, vl⟩ := fz_stores fin (workSlot dst) (workSlot_safe dst hd) q n (S && decide (q ≠ 0)) (by omega)
    hP htop5 (by intro h; have := hzero h; simp [this])
    (by
      rw [← ExactDiv.wordAddress_zero (workSlot dst), memF]
      simp only [if_neg (ne 0 32 (by norm_num) (by norm_num) (by norm_num)), if_neg (ne 0 16 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 0 48 (by norm_num) (by norm_num) (by norm_num)), if_neg (ne 0 40 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 0 24 (by norm_num) (by norm_num) (by norm_num)), if_neg (ne 0 8 (by norm_num) (by norm_num) (by norm_num)),
        if_true])
    (by
      rw [show workSlot dst + 8 = wordAddress (workSlot dst) 8 from rfl, memF]
      simp only [if_neg (ne 8 32 (by norm_num) (by norm_num) (by norm_num)), if_neg (ne 8 16 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 8 48 (by norm_num) (by norm_num) (by norm_num)), if_neg (ne 8 40 (by norm_num) (by norm_num) (by norm_num)),
        if_neg (ne 8 24 (by norm_num) (by norm_num) (by norm_num)), if_true])
    (by
      intro i hi
      have hi5 : i < 5 := by omega
      rw [show limbAddress (workSlot dst) i = wordAddress (workSlot dst) (16 + 8 * i) from rfl, memF]
      have e := lv i hi5
      simp only at e
      rw [e]
      interval_cases i
      · simp only [if_neg (ne 16 32 (by norm_num) (by norm_num) (by norm_num)), if_true, List.getD_cons_zero]
      · simp only [if_neg (ne 24 32 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 24 16 (by norm_num) (by norm_num) (by norm_num)), if_neg (ne 24 48 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 24 40 (by norm_num) (by norm_num) (by norm_num)), if_true, List.getD_cons_zero, List.getD_cons_succ]
      · simp only [if_true, List.getD_cons_zero, List.getD_cons_succ]
      · simp only [if_neg (ne 40 32 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 40 16 (by norm_num) (by norm_num) (by norm_num)), if_neg (ne 40 48 (by norm_num) (by norm_num) (by norm_num)),
          if_true, List.getD_cons_zero, List.getD_cons_succ]
      · simp only [if_neg (ne 48 32 (by norm_num) (by norm_num) (by norm_num)),
          if_neg (ne 48 16 (by norm_num) (by norm_num) (by norm_num)), if_true, List.getD_cons_zero, List.getD_cons_succ]
        rw [Nat.mod_eq_of_lt q2s])
  refine ⟨fin, _, _, run2.thenDo runL, by omega, ⟨?_, ⟨_, _, st, ?_⟩, ?_, ?_⟩⟩
  · rw [pcL, regs2]
  · rw [signedLimbValue, vl, ← valS, hqD, sv_div S q D hD]
    unfold sv; cases S <;> by_cases h : q = 0 <;> simp [h]
  · intro a outside
    rw [memF, if_neg (outside 32 (by norm_num)), if_neg (outside 16 (by norm_num)), if_neg (outside 48 (by norm_num)),
      if_neg (outside 40 (by norm_num)), if_neg (outside 24 (by norm_num)), if_neg (outside 8 (by norm_num)),
      if_neg (outside 0 (by norm_num))]
  · intro reg h3 h4 h5 h6 h7 h11 h12 h13 h14 h15
    rw [regsL reg h3 h4 h5 h6 h7 h11 h12 h13 h14, regs2]

/-- The whole quotient routine `R`: `(σ₁·X·Y + σ₂·U·V) / D`, stored at `dst`. -/
theorem run_routine (s : State) (c X Y U V : Nat) (hc : c ≤ 1) (s1 s2 : Bool)
    (hX : X < 2 ^ 64) (hY : Y < 2 ^ 64) (hU : U < 2 ^ 64) (hV : V < 2 ^ 64) (dst D t : Nat) (hd : dst < 288)
    (inv : BitVec 64)
    (hD : 0 < D) (hD64 : D < 2 ^ 64) (ht : t < 64) (hdvd : 2 ^ t ∣ D)
    (hinv : D / 2 ^ t * inv.toNat % 2 ^ 64 = 1) (hN : (D : Int) ∣ sv s1 (X * Y) + sv s2 (U * V))
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3688))
    (r9 : s.getReg .x9 = workSlot dst)
    (r10 : s.getReg .x10 = wordAddress (workSlot 280) (8 * c))
    (r15 : s.getReg .x15 = workSlot 280)
    (r7 : s.getReg .x7 = signWordOf s1) (r8 : s.getReg .x8 = signWordOf s2)
    (m0 : s.getMem (wordAddress (workSlot 280) (8 * c) + signExtend12 0) = BitVec.ofNat 64 X)
    (m1 : s.getMem (wordAddress (workSlot 280) (8 * c) + signExtend12 8) = BitVec.ofNat 64 Y)
    (m2 : s.getMem (wordAddress (workSlot 280) (8 * c) + signExtend12 16) = BitVec.ofNat 64 U)
    (m3 : s.getMem (wordAddress (workSlot 280) (8 * c) + signExtend12 24) = BitVec.ofNat 64 V)
    (d0 : s.getMem (workSlot 280 + signExtend12 64) = BitVec.ofNat 64 D)
    (d1 : s.getMem (workSlot 280 + signExtend12 72) = BitVec.ofNat 64 t)
    (d2 : s.getMem (workSlot 280 + signExtend12 80) = BitVec.ofNat 64 (63 - t))
    (d3 : s.getMem (workSlot 280 + signExtend12 88) = inv) :
    ∃ fin steps cycles, Runs Program.image s fin steps cycles ∧ cycles ≤ 103 ∧
      (((sv s1 (X * Y) + sv s2 (U * V)) / D).natAbs < 2 ^ 64 → cycles ≤ 61) ∧
      RoutineOut s fin dst ((sv s1 (X * Y) + sv s2 (U * V)) / D) := by
  obtain ⟨f0, k0, c0, run0, c0le, num⟩ :=
    run_num s c X Y U V hc s1 s2 hX hY hU hV _ _ _ _ pc r10 r15 r7 r8 m0 m1 m2 m3 d0 d1 d2 d3
  set N := sv s1 (X * Y) + sv s2 (U * V)
  have r9' : f0.getReg .x9 = workSlot dst := by
    rw [num.regs .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r9]
  have lift : ∀ fin, RoutineOut f0 fin dst (N / D) → RoutineOut s fin dst (N / D) := by
    intro fin h
    refine ⟨?_, h.stored, fun a o => by rw [h.mem a o, num.mem], fun reg a b c d e f g h' i j => ?_⟩
    · rw [h.pc, num.regs .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
    · rw [h.regs reg a b c d e f g h' i j, num.regs reg a b c d e f g h' i j]
  by_cases sh : f0.getReg .x5 = 0#64 ∧ (f0.getReg .x3).toNat < D
  · obtain ⟨fin, run1, out⟩ := short_out s f0 dst D t hd inv N num hD hD64 ht hdvd hinv hN r9' sh.1 sh.2
    exact ⟨fin, _, _, run0.thenDo run1, by omega, fun _ => by omega, lift fin out⟩
  · obtain ⟨fin, k1, c1, run1, c1le, out⟩ := long_out s f0 dst D t hd inv N num hD hD64 ht hdvd hinv hN r9' sh
    refine ⟨fin, _, _, run0.thenDo run1, by omega, fun small => absurd ?_ sh, lift fin out⟩
    obtain ⟨S, _, valS⟩ := num.sign
    have hM : (N / D).natAbs = numMag f0 / D := by
      rw [← valS]
      obtain ⟨q, hq⟩ : D ∣ numMag f0 := by
        have := Int.natAbs_dvd_natAbs.mpr hN; rw [← valS, natAbs_sv] at this; simpa using this
      rw [hq, show D * q = q * D by ring, sv_div S q D hD, natAbs_sv, Nat.mul_div_cancel _ hD]
    rw [hM] at small
    have hlt : numMag f0 < 2 ^ 64 * D := by
      have := (Nat.div_lt_iff_lt_mul hD).mp small; linarith
    have e : numMag f0 = (f0.getReg .x11).toNat + (f0.getReg .x3).toNat * 2 ^ 64 + (f0.getReg .x5).toNat * 2 ^ 128 := rfl
    have hl := (f0.getReg .x11).isLt
    have top0 : (f0.getReg .x5).toNat = 0 := by
      by_contra hz
      have : 2 ^ 128 ≤ numMag f0 := by rw [e]; have : 1 ≤ (f0.getReg .x5).toNat := Nat.pos_of_ne_zero hz; nlinarith
      have : 2 ^ 64 * D < 2 ^ 128 := by
        calc 2 ^ 64 * D < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_left hD64 (by positivity)
          _ = 2 ^ 128 := by norm_num
      omega
    refine ⟨BitVec.eq_of_toNat_eq (by rw [top0]; rfl), ?_⟩
    by_contra hh; push Not at hh
    have : 2 ^ 64 * D ≤ numMag f0 := by rw [e]; nlinarith
    omega

end HermiteSVP.RiscvCandidate.Fz
