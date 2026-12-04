import RiscvCandidate.Fz2MainC

/-! Wide fused later-row path: value lemmas (masked six-limb loads, funnel windows). -/
namespace HermiteSVP.RiscvCandidate.Fw

open Fz Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem or_window (lo hi sh : Nat) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64) (hsh : sh < 64) :
    (BitVec.ofNat 64 lo >>> ((BitVec.ofNat 64 sh).toNat % 64)) |||
      ((BitVec.ofNat 64 hi <<< (1 : BitVec 6).toNat) <<< ((BitVec.ofNat 64 (63 - sh)).toNat % 64)) =
    BitVec.ofNat 64 ((lo + hi * 2 ^ 64) / 2 ^ sh % 2 ^ 64) := by
  rw [← window2 lo hi sh hlo hhi hsh]
  apply BitVec.eq_of_toNat_eq
  have h1' : (1 : BitVec 6).toNat = 1 := rfl
  have split : 2 ^ 64 = 2 ^ sh * 2 ^ (64 - sh) := by rw [← pow_add]; congr 1; omega
  have hA : (BitVec.ofNat 64 lo >>> ((BitVec.ofNat 64 sh).toNat % 64)).toNat < 2 ^ (64 - sh) := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (a := sh) (by omega), Nat.mod_eq_of_lt (a := sh) (by omega), Nat.mod_eq_of_lt hlo]
    apply Nat.div_lt_of_lt_mul; rw [← split]; exact hlo
  have hB : ((BitVec.ofNat 64 hi <<< (1 : BitVec 6).toNat) <<< ((BitVec.ofNat 64 (63 - sh)).toNat % 64)).toNat =
      (hi % 2 ^ sh) * 2 ^ (64 - sh) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1']
    simp only [Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (a := 63 - sh) (by omega), Nat.mod_eq_of_lt (a := 63 - sh) (by omega), Nat.mod_eq_of_lt hhi,
      Nat.mod_mul_mod, mul_assoc, ← pow_add, show 1 + (63 - sh) = 64 - sh by omega, split, Nat.mul_mod_mul_right]
  rw [BitVec.toNat_or, BitVec.toNat_add, hB]
  have hm : hi % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ (by positivity)
  generalize (BitVec.ofNat 64 lo >>> ((BitVec.ofNat 64 sh).toNat % 64)).toNat = a at hA ⊢
  generalize hi % 2 ^ sh = m at hm ⊢
  rw [Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hA, Nat.shiftLeft_eq]
  have : m * 2 ^ (64 - sh) + a < 2 ^ 64 := by
    calc m * 2 ^ (64 - sh) + a < m * 2 ^ (64 - sh) + 2 ^ (64 - sh) := by omega
      _ = (m + 1) * 2 ^ (64 - sh) := by ring
      _ ≤ 2 ^ sh * 2 ^ (64 - sh) := Nat.mul_le_mul_right _ hm
      _ = 2 ^ 64 := split.symm
  rw [Nat.mod_eq_of_lt (by omega)]; ring

theorem allOnes12 : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide

theorem mskz (L : Nat) (hL : L < 2 ^ 64) :
    (0#64 - if BitVec.ult 0#64 (BitVec.ofNat 64 L) then (1 : BitVec 64) else 0) =
      if 0 < L then BitVec.allOnes 64 else 0#64 := by
  by_cases h : 0 < L
  · have : BitVec.ult 0#64 (BitVec.ofNat 64 L) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]; simpa using h
    rw [this, if_pos h]; decide
  · have : BitVec.ult 0#64 (BitVec.ofNat 64 L) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]; simp; omega
    rw [this, if_neg h]; decide

theorem mskj (L j : Nat) (hL : L < 2 ^ 64) (hj : j + 1 < 2 ^ 64) (k : BitVec 12)
    (hk : signExtend12 k = BitVec.ofNat 64 (j + 1)) :
    ((if BitVec.ult (BitVec.ofNat 64 L) (signExtend12 k) then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1))) = if j < L then BitVec.allOnes 64 else 0#64 := by
  rw [hk, allOnes12]
  by_cases h : j < L
  · have : BitVec.ult (BitVec.ofNat 64 L) (BitVec.ofNat 64 (j + 1)) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hj]; simp; omega
    rw [this, if_pos h]; simp
  · have : BitVec.ult (BitVec.ofNat 64 L) (BitVec.ofNat 64 (j + 1)) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hj]; simp; omega
    rw [this, if_neg h]; decide

theorem limb_m (s : State) (P : BitVec 64) (neg : Bool) (digits : List Nat) (st : Stores s P neg digits)
    (j : Nat) (c : BitVec 64) (hc : c = BitVec.ofNat 64 (16 + 8 * j)) :
    s.getMem (P + c) &&& (if j < digits.length then BitVec.allOnes 64 else 0#64) =
      BitVec.ofNat 64 (digits.getD j 0) := by
  by_cases h : j < digits.length
  · rw [if_pos h, BitVec.and_allOnes, hc]
    have := st.2.2.2.2.2.2 ⟨j, h⟩
    unfold limbAddress at this; rw [this, List.getD_eq_getElem _ _ h]
  · rw [if_neg h, BitVec.and_zero, List.getD_eq_default _ _ (by omega)]

theorem limb_lt (s : State) (P : BitVec 64) (neg : Bool) (digits : List Nat) (st : Stores s P neg digits)
    (j : Nat) : digits.getD j 0 < 2 ^ 32 := by
  by_cases h : j < digits.length
  · rw [List.getD_eq_getElem _ _ h]; exact st.2.2.2.1 _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; norm_num

theorem pairw (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< (32 : BitVec 6).toNat = BitVec.ofNat 64 (a + b * 2 ^ 32) := by
  rw [or32 _ _ (by rw [BitVec.toNat_ofNat]; omega), pair_val a b ha hb, Nat.mul_comm]

theorem stores_len_lt (s : State) (P : BitVec 64) (neg : Bool) (digits : List Nat) (st : Stores s P neg digits) :
    digits.length < 2 ^ 64 := by
  have := st.2.2.1; unfold Program.limbCapacity at this; omega

/-- Word `j ≥ 1` of a masked load. -/
theorem mw (s : State) (P : BitVec 64) (neg : Bool) (digits : List Nat) (st : Stores s P neg digits)
    (L : BitVec 64) (hL : L = BitVec.ofNat 64 digits.length) (j : Nat) (hj : j < 8)
    (k1 k2 : BitVec 12) (hk1 : signExtend12 k1 = BitVec.ofNat 64 (2 * j + 1))
    (hk2 : signExtend12 k2 = BitVec.ofNat 64 (2 * j + 2)) (c1 c2 : BitVec 64)
    (hc1 : c1 = BitVec.ofNat 64 (16 + 8 * (2 * j))) (hc2 : c2 = BitVec.ofNat 64 (16 + 8 * (2 * j + 1))) :
    (s.getMem (P + c1) &&& ((if BitVec.ult L (signExtend12 k1) then (1 : BitVec 64) else 0) +
        signExtend12 (BitVec.ofInt 12 (-1)))) |||
      (s.getMem (P + c2) &&& ((if BitVec.ult L (signExtend12 k2) then (1 : BitVec 64) else 0) +
        signExtend12 (BitVec.ofInt 12 (-1)))) <<< (32 : BitVec 6).toNat =
      BitVec.ofNat 64 (digits.getD (2 * j) 0 + digits.getD (2 * j + 1) 0 * 2 ^ 32) := by
  have hl := stores_len_lt s P neg digits st
  rw [hL, mskj _ (2 * j) hl (by omega) k1 hk1, mskj _ (2 * j + 1) hl (by omega) k2 (by rw [hk2]),
    limb_m s P neg digits st _ c1 hc1, limb_m s P neg digits st _ c2 hc2,
    pairw _ _ (limb_lt s P neg digits st _) (limb_lt s P neg digits st _)]

/-- Word 0 of a masked load. -/
theorem mw0 (s : State) (P : BitVec 64) (neg : Bool) (digits : List Nat) (st : Stores s P neg digits)
    (L : BitVec 64) (hL : L = BitVec.ofNat 64 digits.length) (k2 : BitVec 12)
    (hk2 : signExtend12 k2 = BitVec.ofNat 64 2) (c1 c2 : BitVec 64)
    (hc1 : c1 = BitVec.ofNat 64 16) (hc2 : c2 = BitVec.ofNat 64 24) :
    (s.getMem (P + c1) &&& (0#64 - if BitVec.ult 0#64 L then (1 : BitVec 64) else 0)) |||
      (s.getMem (P + c2) &&& ((if BitVec.ult L (signExtend12 k2) then (1 : BitVec 64) else 0) +
        signExtend12 (BitVec.ofInt 12 (-1)))) <<< (32 : BitVec 6).toNat =
      BitVec.ofNat 64 (digits.getD 0 0 + digits.getD 1 0 * 2 ^ 32) := by
  have hl := stores_len_lt s P neg digits st
  rw [hL, mskz _ hl, mskj _ 1 hl (by omega) k2 (by rw [hk2]),
    limb_m s P neg digits st 0 c1 hc1, limb_m s P neg digits st 1 c2 hc2,
    pairw _ _ (limb_lt s P neg digits st _) (limb_lt s P neg digits st _)]

theorem lv6 (l : List Nat) (h : l.length ≤ 6) :
    limbValue l = l.getD 0 0 + l.getD 1 0 * 2 ^ 32 + l.getD 2 0 * 2 ^ 64 + l.getD 3 0 * 2 ^ 96 +
      l.getD 4 0 * 2 ^ 128 + l.getD 5 0 * 2 ^ 160 := by
  match l, h with
  | [], _ => simp [limbValue]
  | [a], _ => simp [limbValue, limbBase]
  | [a, b], _ => simp [limbValue, limbBase]; ring
  | [a, b, c], _ => simp [limbValue, limbBase]; ring
  | [a, b, c, d], _ => simp [limbValue, limbBase]; ring
  | [a, b, c, d, e], _ => simp [limbValue, limbBase]; ring
  | [a, b, c, d, e, f], _ => simp [limbValue, limbBase]; ring
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => simp at h; omega

theorem negfix (q0 q1 q2 : BitVec 64) :
    let m := BitVec.sshiftRight q2 (63 : BitVec 6).toNat
    let c := 0#64 - m
    let r0 := (q0 ^^^ m) + c
    let c1 := if BitVec.ult r0 c then (1 : BitVec 64) else 0
    let r1 := (q1 ^^^ m) + c1
    let c2 := if BitVec.ult r1 c1 then (1 : BitVec 64) else 0
    let r2 := (q2 ^^^ m) + c2
    (q2.toNat < 2 ^ 63 → c = 0#64 ∧ r0 = q0 ∧ r1 = q1 ∧ r2 = q2) ∧
    (2 ^ 63 ≤ q2.toNat → c = 1#64 ∧ r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 =
      2 ^ 192 - (q0.toNat + q1.toNat * 2 ^ 64 + q2.toNat * 2 ^ 128)) := by
  intro m c r0 c1 r1 c2 r2
  constructor
  · intro h
    have hm : m = 0#64 := by
      show BitVec.sshiftRight q2 (63 : BitVec 6).toNat = 0#64
      rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp; omega
    have hc : c = 0#64 := by show 0#64 - m = 0#64; rw [hm]; rfl
    have h0 : r0 = q0 := by show (q0 ^^^ m) + c = q0; rw [hm, hc]; simp
    have h1 : c1 = 0#64 := by
      show (if BitVec.ult r0 c then (1 : BitVec 64) else 0) = 0#64
      rw [hc]; simp [BitVec.ult]
    have h1' : r1 = q1 := by show (q1 ^^^ m) + c1 = q1; rw [hm, h1]; simp
    have h2 : c2 = 0#64 := by
      show (if BitVec.ult r1 c1 then (1 : BitVec 64) else 0) = 0#64
      rw [h1]; simp [BitVec.ult]
    exact ⟨hc, h0, h1', by show (q2 ^^^ m) + c2 = q2; rw [hm, h2]; simp⟩
  · intro h
    have hm : m = BitVec.allOnes 64 := by
      show BitVec.sshiftRight q2 (63 : BitVec 6).toNat = _
      have hq : q2.msb = true := by
        have := (BitVec.msb_eq_false_iff_two_mul_lt (x := q2)).not; simp at this; rw [this]; omega
      rw [BitVec.sshiftRight_eq_of_msb_true hq]
      have : (~~~q2) >>> (63 : BitVec 6).toNat = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_not]; simp; omega
      rw [this]; decide
    have hc : c = 1#64 := by show 0#64 - m = 1#64; rw [hm]; decide
    have n0 : (q0 ^^^ m).toNat = 2 ^ 64 - 1 - q0.toNat := by rw [hm, BitVec.xor_allOnes, BitVec.toNat_not]
    have n1 : (q1 ^^^ m).toNat = 2 ^ 64 - 1 - q1.toNat := by rw [hm, BitVec.xor_allOnes, BitVec.toNat_not]
    have n2 : (q2 ^^^ m).toNat = 2 ^ 64 - 1 - q2.toNat := by rw [hm, BitVec.xor_allOnes, BitVec.toNat_not]
    obtain ⟨a0, b0⟩ := Fz.addc (q0 ^^^ m) c
    obtain ⟨a1, b1⟩ := Fz.addc (q1 ^^^ m) c1
    have a2 : r2.toNat = ((q2 ^^^ m).toNat + c2.toNat) % 2 ^ 64 := by
      show ((q2 ^^^ m) + c2).toNat = _; rw [BitVec.toNat_add]
    have b2 : c2.toNat ≤ 1 := by show (if BitVec.ult r1 c1 then (1 : BitVec 64) else 0).toNat ≤ 1; split <;> simp
    have hct : c.toNat = 1 := by rw [hc]; rfl
    have := q0.isLt; have := q1.isLt; have := q2.isLt
    refine ⟨hc, ?_⟩
    have a0' : r0.toNat + c1.toNat * 2 ^ 64 = (q0 ^^^ m).toNat + c.toNat := a0
    have a1' : r1.toNat + c2.toNat * 2 ^ 64 = (q1 ^^^ m).toNat + c1.toNat := a1
    have b0' : c1.toNat ≤ 1 := b0
    rw [a2]
    omega

theorem ind0 (x : BitVec 64) :
    (if BitVec.ult 0#64 x then (1 : BitVec 64) else 0).toNat = if 0 < x.toNat then 1 else 0 := by
  by_cases h : 0 < x.toNat
  · have : BitVec.ult 0#64 x = true := by simp [BitVec.ult, h]
    rw [this, if_pos h]; rfl
  · have : BitVec.ult 0#64 x = false := by simp [BitVec.ult]; omega
    rw [this, if_neg h]; rfl

theorem or_pos (a b : BitVec 64) : 0 < (a ||| b).toNat ↔ 0 < a.toNat ∨ 0 < b.toNat := by
  rw [BitVec.toNat_or]
  constructor
  · intro h; by_contra hc; push Not at hc
    have e1 : a.toNat = 0 := by omega
    have e2 : b.toNat = 0 := by omega
    rw [e1, e2] at h; simp at h
  · intro h; by_contra hc; push Not at hc
    have := Nat.or_eq_zero_iff.mp (by omega : a.toNat ||| b.toNat = 0); omega

theorem shr32 (w : BitVec 64) : (w >>> (32 : BitVec 6).toNat).toNat = w.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem lo32 (w : BitVec 64) : ((w <<< (32 : BitVec 6).toNat) >>> (32 : BitVec 6).toNat).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  show w.toNat * 2 ^ 32 % 2 ^ 64 / 2 ^ 32 = _
  have := w.isLt; omega

theorem add_bit (a b : BitVec 64) (ha : a.toNat ≤ 6) (hb : b.toNat ≤ 1) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]; omega

set_option maxHeartbeats 8000000 in
theorem store6 (w0 w1 w2 : BitVec 64) :
    let P := w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128
    let v1 := w2 >>> (32 : BitVec 6).toNat
    let v2 := if BitVec.ult 0#64 v1 then (1 : BitVec 64) else 0
    let v3 := if BitVec.ult 0#64 w2 then (1 : BitVec 64) else 0
    let v4 := v2 + v3
    let v5 := w1 >>> (32 : BitVec 6).toNat
    let v6 := w2 ||| v5
    let v7 := if BitVec.ult 0#64 v6 then (1 : BitVec 64) else 0
    let v8 := v4 + v7
    let v9 := w2 ||| w1
    let v10 := if BitVec.ult 0#64 v9 then (1 : BitVec 64) else 0
    let v11 := v8 + v10
    let v12 := w0 >>> (32 : BitVec 6).toNat
    let v13 := v9 ||| v12
    let v14 := if BitVec.ult 0#64 v13 then (1 : BitVec 64) else 0
    let v15 := v11 + v14
    let v16 := v13 ||| w0
    let v17 := if BitVec.ult 0#64 v16 then (1 : BitVec 64) else 0
    let v18 := v15 + v17
    (∃ n, v18 = BitVec.ofNat 64 n ∧ n ≤ 6 ∧ P < 2 ^ (32 * n) ∧ (0 < n → 2 ^ (32 * (n - 1)) ≤ P)) ∧
    v17.toNat = (if P = 0 then 0 else 1) ∧
    v12.toNat = P / 2 ^ 32 % 2 ^ 32 ∧ v5.toNat = P / 2 ^ 96 % 2 ^ 32 ∧ v1.toNat = P / 2 ^ 160 % 2 ^ 32 ∧
    ((w0 <<< (32 : BitVec 6).toNat) >>> (32 : BitVec 6).toNat).toNat = P % 2 ^ 32 ∧
    ((w1 <<< (32 : BitVec 6).toNat) >>> (32 : BitVec 6).toNat).toNat = P / 2 ^ 64 % 2 ^ 32 ∧
    ((w2 <<< (32 : BitVec 6).toNat) >>> (32 : BitVec 6).toNat).toNat = P / 2 ^ 128 % 2 ^ 32 := by
  intro P v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
  have h0 := w0.isLt; have h1 := w1.isLt; have h2 := w2.isLt
  have e1 : v1.toNat = w2.toNat / 2 ^ 32 := shr32 w2
  have e5 : v5.toNat = w1.toNat / 2 ^ 32 := shr32 w1
  have e12 : v12.toNat = w0.toNat / 2 ^ 32 := shr32 w0
  have i2 : v2.toNat = if 0 < w2.toNat / 2 ^ 32 then 1 else 0 := by rw [ind0, e1]
  have i3 : v3.toNat = if 0 < w2.toNat then 1 else 0 := ind0 w2
  have i7 : v7.toNat = if 0 < w2.toNat ∨ 0 < w1.toNat / 2 ^ 32 then 1 else 0 := by
    rw [ind0]; show (if 0 < (w2 ||| v5).toNat then 1 else 0) = _; rw [← e5]; simp only [or_pos]
  have i10 : v10.toNat = if 0 < w2.toNat ∨ 0 < w1.toNat then 1 else 0 := by
    rw [ind0]; show (if 0 < (w2 ||| w1).toNat then 1 else 0) = _; simp only [or_pos]
  have i14 : v14.toNat = if (0 < w2.toNat ∨ 0 < w1.toNat) ∨ 0 < w0.toNat / 2 ^ 32 then 1 else 0 := by
    rw [ind0]; show (if 0 < ((w2 ||| w1) ||| v12).toNat then 1 else 0) = _; rw [← e12]; simp only [or_pos]
  have i17 : v17.toNat = if ((0 < w2.toNat ∨ 0 < w1.toNat) ∨ 0 < w0.toNat / 2 ^ 32) ∨ 0 < w0.toNat then 1 else 0 := by
    rw [ind0]; show (if 0 < (((w2 ||| w1) ||| v12) ||| w0).toNat then 1 else 0) = _; rw [← e12]; simp only [or_pos]
  have I2 : (v2.toNat = 1 ∧ 2 ^ 160 ≤ P) ∨ (v2.toNat = 0 ∧ P < 2 ^ 160) := by rw [i2]; split <;> omega
  have I3 : (v3.toNat = 1 ∧ 2 ^ 128 ≤ P) ∨ (v3.toNat = 0 ∧ P < 2 ^ 128) := by rw [i3]; split <;> omega
  have I7 : (v7.toNat = 1 ∧ 2 ^ 96 ≤ P) ∨ (v7.toNat = 0 ∧ P < 2 ^ 96) := by rw [i7]; split <;> omega
  have I10 : (v10.toNat = 1 ∧ 2 ^ 64 ≤ P) ∨ (v10.toNat = 0 ∧ P < 2 ^ 64) := by rw [i10]; split <;> omega
  have I14 : (v14.toNat = 1 ∧ 2 ^ 32 ≤ P) ∨ (v14.toNat = 0 ∧ P < 2 ^ 32) := by rw [i14]; split <;> omega
  have I17 : (v17.toNat = 1 ∧ 1 ≤ P) ∨ (v17.toNat = 0 ∧ P = 0) := by rw [i17]; split <;> omega
  have s4 : v4.toNat = v2.toNat + v3.toNat := add_bit v2 v3 (by omega) (by omega)
  have s8 : v8.toNat = v4.toNat + v7.toNat := add_bit v4 v7 (by omega) (by omega)
  have s11 : v11.toNat = v8.toNat + v10.toNat := add_bit v8 v10 (by omega) (by omega)
  have s15 : v15.toNat = v11.toNat + v14.toNat := add_bit v11 v14 (by omega) (by omega)
  have s18 : v18.toNat = v15.toNat + v17.toNat := add_bit v15 v17 (by omega) (by omega)
  refine ⟨⟨v18.toNat, (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v18.isLt])), by omega, ?_, ?_⟩, by split <;> omega,
    by rw [e12]; omega, by rw [e5]; omega, by rw [e1]; omega, by rw [lo32]; omega, by rw [lo32]; omega,
    by rw [lo32]; omega⟩
  · have hn : v18.toNat ≤ 6 := by omega
    generalize hN : v18.toNat = n at *
    interval_cases n <;> norm_num <;> omega
  · have hn : v18.toNat ≤ 6 := by omega
    generalize hN : v18.toNat = n at *
    intro hpos
    interval_cases n <;> norm_num <;> omega

theorem shift_mod (R : Nat) (Z : Int) (t o : Nat) (q : Int) (ht : t ≤ 128)
    (hR : (R : Int) % 2 ^ 320 = Z % 2 ^ 320) (hZ : Z = ((2 ^ t * o : Nat) : Int) * q) :
    ((R / 2 ^ t % 2 ^ 192 : Nat) : Int) = (o * q) % 2 ^ 192 := by
  obtain ⟨k, hk⟩ : (2 ^ 320 : Int) ∣ (R : Int) - Z := Int.ModEq.dvd hR.symm
  have hRe : (R : Int) = 2 ^ t * ((o : Int) * q + 2 ^ 192 * (2 ^ (128 - t) * k)) := by
    have : (2 : Int) ^ 320 = 2 ^ t * (2 ^ 192 * 2 ^ (128 - t)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this] at hk; push_cast at hZ; linear_combination hk + hZ
  have hpos : (0 : Int) < 2 ^ t := by positivity
  push_cast
  rw [hRe, Int.mul_ediv_cancel_left _ (ne_of_gt hpos)]
  generalize (o : Int) * q = A
  generalize 2 ^ (128 - t) * k = X
  omega

theorem hensel_unique (Q W o : Nat) (q : Int) (hodd : o % 2 = 1) (hQW : (Q * o) % 2 ^ 192 = W % 2 ^ 192)
    (hW : (W : Int) % 2 ^ 192 = (o * q) % 2 ^ 192) : (Q : Int) % 2 ^ 192 = q % 2 ^ 192 := by
  have h1 : ((Q * o : Nat) : Int) % 2 ^ 192 = (W : Int) % 2 ^ 192 := by exact_mod_cast congrArg (Nat.cast : Nat → Int) hQW
  have hd : (2 ^ 192 : Int) ∣ ((Q : Int) - q) * o := by
    have := Int.ModEq.dvd (h1.trans hW).symm
    have e : (Q * o : Nat) - (o : Int) * q = ((Q : Int) - q) * o := by push_cast; ring
    rwa [e] at this
  have hc : IsCoprime (2 ^ 192 : Int) (o : Int) := by
    apply IsCoprime.pow_left
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 2 o := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
    simpa [Int.gcd] using this
  exact (Int.ModEq.symm ((Int.modEq_iff_dvd).mpr (hc.dvd_of_dvd_mul_right hd)))

theorem recover (Q : Nat) (q : Int) (hQ : Q < 2 ^ 192) (hm : (Q : Int) % 2 ^ 192 = q % 2 ^ 192)
    (hq : q.natAbs < 2 ^ 180) :
    (0 ≤ q → Q < 2 ^ 191 ∧ Q = q.natAbs) ∧ (q < 0 → 2 ^ 191 ≤ Q ∧ 2 ^ 192 - Q = q.natAbs) := by
  omega
end HermiteSVP.RiscvCandidate.Fw
