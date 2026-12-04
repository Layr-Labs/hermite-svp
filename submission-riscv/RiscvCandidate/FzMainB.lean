import RiscvCandidate.FzMainA

/-!
Fused later-row path, main part B: values of the masked operand loads, the dispatch test and the
sign words.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem or32 (w0 w1 : BitVec 64) (h : w0.toNat < 2 ^ 32) :
    w0 ||| w1 <<< (32 : BitVec 6).toNat = w0 + w1 <<< (32 : BitVec 6).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  have e : w1.toNat <<< (32 : BitVec 6).toNat % 2 ^ 64 = 2 ^ 32 * (w1.toNat % 2 ^ 32) := by
    rw [Nat.shiftLeft_eq, show (32 : BitVec 6).toNat = 32 from rfl, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num,
      Nat.mul_comm, Nat.mul_mod_mul_left]
  have hk : w1.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  rw [e, Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt h,
    Nat.mod_eq_of_lt (by omega : w0.toNat + 2 ^ 32 * (w1.toNat % 2 ^ 32) < 2 ^ 64)]; ring

theorem mval0 (w0 w1 : BitVec 64) : mval 0#64 w0 w1 = 0#64 := by
  unfold mval
  rw [show (0 : BitVec 64) - (if BitVec.ult 0 0#64 = true then 1 else 0) = 0#64 by decide,
    show (0 : BitVec 64) - 0#64 >>> (1 : BitVec 6).toNat = 0#64 by decide]
  simp

theorem mval1 (w0 w1 : BitVec 64) (h0 : w0.toNat < 2 ^ 32) : mval 1#64 w0 w1 = w0 := by
  unfold mval
  rw [show (0 : BitVec 64) - (if BitVec.ult 0 1#64 = true then 1 else 0) = BitVec.allOnes 64 by decide,
    show (0 : BitVec 64) - 1#64 >>> (1 : BitVec 6).toNat = 0#64 by decide, BitVec.and_allOnes]
  simp

theorem mval2 (w0 w1 : BitVec 64) (h0 : w0.toNat < 2 ^ 32) :
    mval 2#64 w0 w1 = w0 + w1 <<< (32 : BitVec 6).toNat := by
  unfold mval
  rw [show (0 : BitVec 64) - (if BitVec.ult 0 2#64 = true then 1 else 0) = BitVec.allOnes 64 by decide,
    show (0 : BitVec 64) - 2#64 >>> (1 : BitVec 6).toNat = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.and_allOnes, or32 _ _ h0]

theorem dval1 (w0 w1 : BitVec 64) : dval 1#64 w0 w1 = w0 := by
  unfold dval
  rw [show (0 : BitVec 64) - 1#64 >>> (1 : BitVec 6).toNat = 0#64 by decide]
  simp

theorem dval2 (w0 w1 : BitVec 64) (h0 : w0.toNat < 2 ^ 32) :
    dval 2#64 w0 w1 = w0 + w1 <<< (32 : BitVec 6).toNat := by
  unfold dval
  rw [show (0 : BitVec 64) - 2#64 >>> (1 : BitVec 6).toNat = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, or32 _ _ h0]

theorem pair_val (d0 d1 : Nat) (h0 : d0 < 2 ^ 32) (h1 : d1 < 2 ^ 32) :
    BitVec.ofNat 64 d0 + BitVec.ofNat 64 d1 <<< (32 : BitVec 6).toNat = BitVec.ofNat 64 (d0 + 2 ^ 32 * d1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : d0 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d1 < 2 ^ 64), Nat.shiftLeft_eq,
    show (32 : BitVec 6).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (by omega : d1 * 2 ^ 32 < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring

/-- A stored integer of at most two limbs, read by the masked two-word load. -/
theorem mload_value (s : State) (P : BitVec 64) (neg : Bool) (digits : List Nat) (st : Stores s P neg digits)
    (h2 : digits.length ≤ 2) :
    mval (BitVec.ofNat 64 digits.length) (s.getMem (P + 16#64)) (s.getMem (P + 24#64)) =
      BitVec.ofNat 64 (limbValue digits) ∧ limbValue digits < 2 ^ 64 := by
  obtain ⟨_, _, _, valid, _, _, limbs⟩ := st
  match digits, h2, valid, limbs with
  | [], _, _, _ => exact ⟨mval0 _ _, by simp [limbValue]⟩
  | [d0], _, valid, limbs =>
    have m0 : s.getMem (P + 16#64) = BitVec.ofNat 64 d0 := limbs ⟨0, by simp⟩
    have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    refine ⟨?_, by simp [limbValue]; omega⟩
    rw [m0, show BitVec.ofNat 64 [d0].length = 1#64 from rfl, mval1 _ _ (by rw [BitVec.toNat_ofNat]; omega)]
    simp [limbValue]
  | [d0, d1], _, valid, limbs =>
    have m0 : s.getMem (P + 16#64) = BitVec.ofNat 64 d0 := limbs ⟨0, by simp⟩
    have m1 : s.getMem (P + 24#64) = BitVec.ofNat 64 d1 := limbs ⟨1, by simp⟩
    have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    refine ⟨?_, by simp [limbValue, limbBase]; omega⟩
    rw [m0, m1, show BitVec.ofNat 64 [d0, d1].length = 2#64 from rfl, mval2 _ _ (by rw [BitVec.toNat_ofNat]; omega),
      pair_val d0 d1 v0 v1]
    simp [limbValue, limbBase]

/-- The positive divisor (one or two limbs), read by the unmasked-low load. -/
theorem dload_value (s : State) (P : BitVec 64) (neg : Bool) (digits : List Nat) (st : Stores s P neg digits)
    (h1 : 1 ≤ digits.length) (h2 : digits.length ≤ 2) :
    dval (BitVec.ofNat 64 digits.length) (s.getMem (P + 16#64)) (s.getMem (P + 24#64)) =
      BitVec.ofNat 64 (limbValue digits) ∧ limbValue digits < 2 ^ 64 := by
  obtain ⟨_, _, _, valid, _, _, limbs⟩ := st
  match digits, h1, h2, valid, limbs with
  | [d0], _, _, valid, limbs =>
    have m0 : s.getMem (P + 16#64) = BitVec.ofNat 64 d0 := limbs ⟨0, by simp⟩
    have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    refine ⟨?_, by simp [limbValue]; omega⟩
    rw [m0, show BitVec.ofNat 64 [d0].length = 1#64 from rfl, dval1]
    simp [limbValue]
  | [d0, d1], _, _, valid, limbs =>
    have m0 : s.getMem (P + 16#64) = BitVec.ofNat 64 d0 := limbs ⟨0, by simp⟩
    have m1 : s.getMem (P + 24#64) = BitVec.ofNat 64 d1 := limbs ⟨1, by simp⟩
    have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    refine ⟨?_, by simp [limbValue, limbBase]; omega⟩
    rw [m0, m1, show BitVec.ofNat 64 [d0, d1].length = 2#64 from rfl, dval2 _ _ (by rw [BitVec.toNat_ofNat]; omega),
      pair_val d0 d1 v0 v1]
    simp [limbValue, limbBase]

theorem okBit_val (L : Nat) (hL : L < 2 ^ 64) : okBit (BitVec.ofNat 64 L) = if L < 3 then 1#64 else 0#64 := by
  unfold okBit
  have : signExtend12 (3 : BitVec 12) = 3#64 := by decide
  rw [this]; simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  by_cases h : L < 3 <;> simp [h]

theorem and6_ne_zero (a b c d e f : Bool) :
    ((if a then 1#64 else 0#64) &&& (if b then 1#64 else 0#64) &&& (if c then 1#64 else 0#64) &&&
      (if d then 1#64 else 0#64) &&& (if e then 1#64 else 0#64) &&& (if f then 1#64 else 0#64) ≠ 0#64) ↔
      (a ∧ b ∧ c ∧ d ∧ e ∧ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem signWord_xor (a b : Bool) : signWordOf a ^^^ signWordOf b = signWordOf (a ^^ b) := by
  cases a <;> cases b <;> decide

theorem signWord_not (a : Bool) : signWordOf a ^^^ 1#64 = signWordOf (!a) := by
  cases a <;> decide

theorem stores_sign (s : State) (P : BitVec 64) (neg : Bool) (digits : List Nat) (st : Stores s P neg digits) :
    s.getMem P = signWordOf neg := by
  rw [st.1]; unfold signWordOf; cases neg <;> rfl

theorem stores_len (s : State) (P : BitVec 64) (neg : Bool) (digits : List Nat) (st : Stores s P neg digits) :
    s.getMem (P + 8#64) = BitVec.ofNat 64 digits.length := st.2.1

theorem sv_signed (neg : Bool) (digits : List Nat) : sv neg (limbValue digits) = signedLimbValue neg digits := by
  unfold sv signedLimbValue; rfl

theorem sv_mul (a b : Bool) (x y : Nat) : sv (a ^^ b) (x * y) = sv a x * sv b y := by
  unfold sv; cases a <;> cases b <;> simp

theorem sv_not (a : Bool) (x : Nat) : sv (!a) x = - sv a x := by
  unfold sv; cases a <;> simp

/-- The stash shift word: `t + 32·a` and its complement `63 - (t + 32·a)`. -/
theorem shift_word (a t : Nat) (ha : a ≤ 1) (ht : t < 32) :
    BitVec.ofNat 64 t + (wordAddress (workSlot 273) (16 + 8 * a) - workSlot 273 + 0xFFFFFFFFFFFFFFF0#64) <<<
      (2 : BitVec 6).toNat = BitVec.ofNat 64 (32 * a + t) := by
  interval_cases a
  · rw [show (wordAddress (workSlot 273) (16 + 8 * 0) - workSlot 273 + 0xFFFFFFFFFFFFFFF0#64) <<<
      (2 : BitVec 6).toNat = 0#64 by decide, BitVec.add_zero, Nat.mul_zero, Nat.zero_add]
  · rw [show (wordAddress (workSlot 273) (16 + 8 * 1) - workSlot 273 + 0xFFFFFFFFFFFFFFF0#64) <<<
      (2 : BitVec 6).toNat = 32#64 by decide]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp; omega

theorem xor63_word (x : Nat) (hx : x < 64) : BitVec.ofNat 64 x ^^^ 63#64 = BitVec.ofNat 64 (63 - x) := by
  interval_cases x <;> decide

/-- Cache facts for a prepared divisor of at most two limbs. -/
theorem prep_small (s : State) (dd : List Nat) (st : Stores s (workSlot 273) false dd)
    (pd : ExactDiv.PreparedDigits s 273 dd) (h2 : dd.length ≤ 2) :
    ∃ a t, a ≤ 1 ∧ t < 32 ∧ a < dd.length ∧ s.getMem (ExactDiv.cAddr 4088) = BitVec.ofNat 64 t ∧
      s.getMem (ExactDiv.cAddr 4080) = wordAddress (workSlot 273) (16 + 8 * a) ∧
      2 ^ (32 * a + t) ∣ limbValue dd ∧
      limbValue dd / 2 ^ (32 * a + t) * (s.getMem ExactDiv.inv64Addr).toNat % 2 ^ 64 = 1 := by
  have dvalid := st.2.2.2.1
  obtain ⟨a, haD, hlow, hwne, _, c1, c2, _, _, _, c6, _⟩ := pd
  set w := dd.getD a 0 with hwdef
  have hwB : w < 2 ^ 32 := by rw [hwdef, ← ExactDiv.limbValue_digit dd dvalid a]; exact Nat.mod_lt _ B_pos
  have hw0 : 0 < w := Nat.pos_of_ne_zero hwne
  obtain ⟨ht, _, _, _⟩ := ExactDiv.ctzAll_spec w hw0 hwB
  set t := (ExactDiv.ctzAll w).2
  obtain ⟨sdvd, _⟩ := ExactDiv.divisor_odd_part dd dvalid a hlow w hwdef.symm hw0
  have Vlt : limbValue dd < 2 ^ 64 := by
    have := limbValue_lt_pow dd dvalid
    have : limbBase ^ dd.length ≤ 2 ^ 64 := by
      unfold limbBase; rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have pair0 : pairF (ExactDiv.shiftedDigit (fun k => dd.getD k 0) dd.length a t) 0 =
      limbValue dd / 2 ^ (32 * a + t) % 2 ^ 64 := by
    have := ExactDiv.shifted_arrVal dd dvalid a t 2 ht
    simp only [arrVal, pow_zero, pow_one, mul_one, zero_add] at this
    unfold pairF; rw [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, this, ExactDiv.B_val]; norm_num
  refine ⟨a, t, by omega, ht, haD, c1, c2, sdvd, ?_⟩
  have : limbValue dd / 2 ^ (32 * a + t) % 2 ^ 64 = limbValue dd / 2 ^ (32 * a + t) :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) Vlt)
  rw [← this, ← pair0]; exact c6

end HermiteSVP.RiscvCandidate.Fz
