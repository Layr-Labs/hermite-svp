import RiscvMachine
import Mathlib.Tactic

/-! Pure 4-limb (256-bit) unsigned and two's-complement signed arithmetic lemmas
for our RV64IM Bareiss LLL + exact 4D SVP solver. -/

namespace HermiteSVP.Dim4

abbrev Limb := BitVec 64
def B64 : Nat := 2 ^ 64
def B256 : Nat := 2 ^ 256
def HALF256 : Nat := 2 ^ 255

/-- Unsigned value of four little-endian 64-bit limbs. -/
def toU256 (a0 a1 a2 a3 : Limb) : Nat :=
  a0.toNat + B64 * (a1.toNat + B64 * (a2.toNat + B64 * a3.toNat))

/-- Signed two's-complement value of four little-endian 64-bit limbs. -/
def toI256 (a0 a1 a2 a3 : Limb) : Int :=
  let u := toU256 a0 a1 a2 a3
  if u < HALF256 then (u : Int) else (u : Int) - (B256 : Int)

theorem toU256_lt (a0 a1 a2 a3 : Limb) : toU256 a0 a1 a2 a3 < B256 := by
  have h0 : a0.toNat < 2 ^ 64 := a0.isLt
  have h1 : a1.toNat < 2 ^ 64 := a1.isLt
  have h2 : a2.toNat < 2 ^ 64 := a2.isLt
  have h3 : a3.toNat < 2 ^ 64 := a3.isLt
  unfold toU256 B64 B256
  omega

theorem toI256_range (a0 a1 a2 a3 : Limb) :
    -(HALF256 : Int) ≤ toI256 a0 a1 a2 a3 ∧ toI256 a0 a1 a2 a3 < (HALF256 : Int) := by
  have hlt := toU256_lt a0 a1 a2 a3
  unfold toI256 HALF256 B256 at *
  dsimp only
  split <;> omega

theorem toI256_mod_eq (a0 a1 a2 a3 : Limb) :
    (toU256 a0 a1 a2 a3 : Int) % (B256 : Int) = (toI256 a0 a1 a2 a3) % (B256 : Int) := by
  unfold toI256 B256 HALF256
  dsimp only
  split <;> omega

theorem toI256_eq_of_mod_eq {a0 a1 a2 a3 : Limb} {x : Int}
    (hlo : -(HALF256 : Int) ≤ x) (hhi : x < (HALF256 : Int))
    (hmod : (toU256 a0 a1 a2 a3 : Int) ≡ x [ZMOD (B256 : Int)]) :
    toI256 a0 a1 a2 a3 = x := by
  have hlt := toU256_lt a0 a1 a2 a3
  unfold toI256 HALF256 B256 at *
  dsimp only
  change (toU256 a0 a1 a2 a3 : Int) % (2 ^ 256) = x % (2 ^ 256) at hmod
  split <;> omega

theorem toU256_eq_of_mod_eq {a0 a1 a2 a3 : Limb} {n : Nat}
    (hn : n < B256) (hmod : toU256 a0 a1 a2 a3 % B256 = n % B256) :
    toU256 a0 a1 a2 a3 = n := by
  have hlt := toU256_lt a0 a1 a2 a3
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hn] at hmod
  exact hmod

theorem toI256_nonneg_iff (a0 a1 a2 a3 : Limb) :
    0 ≤ toI256 a0 a1 a2 a3 ↔ (a3 >>> 63) = 0#64 := by
  have h0 : a0.toNat < 2 ^ 64 := a0.isLt
  have h1 : a1.toNat < 2 ^ 64 := a1.isLt
  have h2 : a2.toNat < 2 ^ 64 := a2.isLt
  have h3 : a3.toNat < 2 ^ 64 := a3.isLt
  have hshr : (a3 >>> 63).toNat = a3.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hiff : (a3 >>> 63) = 0#64 ↔ a3.toNat < 2 ^ 63 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [hshr] at this
      have : a3.toNat / 2 ^ 63 = 0 := by simpa using this
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [hshr]
      change a3.toNat / 2 ^ 63 = 0
      omega
  rw [hiff]
  unfold toI256 toU256 HALF256 B64 B256
  dsimp only
  split <;> omega

theorem toI256_neg_iff (a0 a1 a2 a3 : Limb) :
    toI256 a0 a1 a2 a3 < 0 ↔ (a3 >>> 63) = 1#64 := by
  have h3 : a3.toNat < 2 ^ 64 := a3.isLt
  have hshr : (a3 >>> 63).toNat = a3.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h01 : a3.toNat / 2 ^ 63 = 0 ∨ a3.toNat / 2 ^ 63 = 1 := by omega
  have hnn := toI256_nonneg_iff a0 a1 a2 a3
  constructor
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    rw [hshr]
    have : a3.toNat / 2 ^ 63 = 1 := by
      rcases h01 with h0 | h1
      · have : (a3 >>> 63) = 0#64 := BitVec.eq_of_toNat_eq (by rw [hshr]; simpa using h0)
        have := hnn.mpr this; omega
      · exact h1
    simpa using this
  · intro h1
    by_contra hge
    push Not at hge
    have h0 := hnn.mp hge
    have := congrArg BitVec.toNat (h0.symm.trans h1)
    norm_num at this

/-- Sign-extension of a single signed 64-bit limb into `i256`. -/
theorem toI256_signExt (x : Limb) :
    let s := x.sshiftRight 63
    toI256 x s s s = x.toInt := by
  intro s
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hneg : x.toNat < 2 ^ 63 ∨ 2 ^ 63 ≤ x.toNat := by omega
  rcases hneg with hpos | hneg
  · have hs : s = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      change (x.sshiftRight 63).toNat = 0
      rw [BitVec.toNat_sshiftRight, show x.msb = false by
        simp [BitVec.msb_eq_decide]; omega]
      simp [BitVec.toNat_ushiftRight]; omega
    have hti : x.toInt = (x.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp; omega
    rw [hs, hti]
    unfold toI256 toU256 HALF256 B64
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]
    rw [if_pos (by omega)]
  · have hs : s = BitVec.allOnes 64 := by
      apply BitVec.eq_of_toNat_eq
      change (x.sshiftRight 63).toNat = 2 ^ 64 - 1
      rw [BitVec.toNat_sshiftRight, show x.msb = true by
        simp [BitVec.msb_eq_decide]; omega]
      have : (x.toNat : Nat) / 2 ^ 63 = 1 := by omega
      simp [BitVec.toNat_ushiftRight]
      omega
    have hsval : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
    have hti : x.toInt = (x.toNat : Int) - (2 ^ 64 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp; omega
    rw [hs, hti]
    unfold toI256 toU256 HALF256 B64 B256
    rw [hsval, if_neg (by omega)]
    omega

/-- Ripple-carry single limb addition spec matching `add; sltu; add; sltu; or`. -/
theorem limb_add_carry (a b : Limb) :
    (a + b).toNat + B64 * (if BitVec.ult (a + b) b then 1 else 0) = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
  have hult : BitVec.ult (a + b) b ↔ (a + b).toNat < b.toNat := by
    simp [BitVec.ult]
  unfold B64
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [hadd, Nat.mod_eq_of_lt h, if_neg (by rw [hult]; rw [hadd, Nat.mod_eq_of_lt h]; omega)]
    omega
  · have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by omega
    rw [hadd, hmod, if_pos (by rw [hult]; rw [hadd, hmod]; omega)]
    omega

theorem limb_add_carry3 (a b c : Limb) (hc : c.toNat ≤ 1) :
    let u := a + b
    let c1 := if BitVec.ult u b then 1 else 0
    let r := u + c
    let c2 := if BitVec.ult r c then 1 else 0
    r.toNat + B64 * (c1 + c2) = a.toNat + b.toNat + c.toNat ∧ c1 + c2 ≤ 1 := by
  have h1 := limb_add_carry a b
  have h2 := limb_add_carry (a + b) c
  have ha := a.isLt; have hb := b.isLt; have hc' := c.isLt
  have h1' : (a + b).toNat + 2 ^ 64 * (if (a + b).toNat < b.toNat then 1 else 0) = a.toNat + b.toNat := by
    simpa [BitVec.ult, B64] using h1
  have h2' : (a + b + c).toNat + 2 ^ 64 * (if (a + b + c).toNat < c.toNat then 1 else 0) = (a + b).toNat + c.toNat := by
    simpa [BitVec.ult, B64] using h2
  have huv : (a + b).toNat < 2 ^ 64 := (a + b).isLt
  unfold B64 at *
  dsimp only
  simp only [BitVec.ult, decide_eq_true_eq]
  split_ifs at h1' h2' ⊢ <;> constructor <;> omega

/-- Ripple-borrow single limb subtraction spec matching `sltu; sub; sltu; sub; or`. -/
theorem limb_sub_borrow (a b : Limb) :
    (a - b).toNat + a.toNat - a.toNat = (a - b).toNat ∧
    (a - b).toNat = a.toNat + B64 * (if BitVec.ult a b then 1 else 0) - b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hsub : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  have hult : BitVec.ult a b ↔ a.toNat < b.toNat := by simp [BitVec.ult]
  unfold B64
  refine ⟨by omega, ?_⟩
  by_cases h : a.toNat < b.toNat
  · rw [if_pos (hult.mpr h), hsub]; omega
  · rw [if_neg (fun hx => h (hult.mp hx)), hsub]; omega

theorem limb_sub_borrow3 (a b c : Limb) (hc : c.toNat ≤ 1) :
    let br1 := if BitVec.ult a b then 1 else 0
    let t := a - b
    let br2 := if BitVec.ult t c then 1 else 0
    let r := t - c
    r.toNat + b.toNat + c.toNat = a.toNat + B64 * (br1 + br2) ∧ br1 + br2 ≤ 1 := by
  have h1' := (limb_sub_borrow a b).2
  have h2' := (limb_sub_borrow (a - b) c).2
  have ha := a.isLt; have hb := b.isLt
  have huv : (a - b).toNat < 2 ^ 64 := (a - b).isLt
  unfold B64 at *
  dsimp only
  simp only [BitVec.ult, decide_eq_true_eq] at h1' h2' ⊢
  split_ifs at h1' h2' ⊢ <;> constructor <;> omega

/-- Unsigned 256-bit comparison across four limbs (most significant first). -/
theorem lt_u256_iff (a0 a1 a2 a3 b0 b1 b2 b3 : Limb) :
    toU256 a0 a1 a2 a3 < toU256 b0 b1 b2 b3 ↔
      a3.toNat < b3.toNat ∨ (a3 = b3 ∧
        (a2.toNat < b2.toNat ∨ (a2 = b2 ∧
          (a1.toNat < b1.toNat ∨ (a1 = b1 ∧ a0.toNat < b0.toNat))))) := by
  have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have e3 : a3 = b3 ↔ a3.toNat = b3.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have e2 : a2 = b2 ↔ a2.toNat = b2.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have e1 : a1 = b1 ↔ a1.toNat = b1.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [e3, e2, e1]
  unfold toU256 B64
  omega

/-- Signed 256-bit comparison across four limbs (signed top limb, unsigned lower limbs). -/
theorem lt_i256_iff (a0 a1 a2 a3 b0 b1 b2 b3 : Limb) :
    toI256 a0 a1 a2 a3 < toI256 b0 b1 b2 b3 ↔
      BitVec.slt a3 b3 ∨ (a3 = b3 ∧
        (a2.toNat < b2.toNat ∨ (a2 = b2 ∧
          (a1.toNat < b1.toNat ∨ (a1 = b1 ∧ a0.toNat < b0.toNat))))) := by
  have hlt := lt_u256_iff a0 a1 a2 a3 b0 b1 b2 b3
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  have hslt : BitVec.slt a3 b3 ↔ a3.toInt < b3.toInt := by simp [BitVec.slt]
  have hta : a3.toInt = if a3.toNat < 2 ^ 63 then (a3.toNat : Int) else (a3.toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]; by_cases h : a3.toNat < 2 ^ 63 <;> simp [h] <;> omega
  have htb : b3.toInt = if b3.toNat < 2 ^ 63 then (b3.toNat : Int) else (b3.toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]; by_cases h : b3.toNat < 2 ^ 63 <;> simp [h] <;> omega
  rw [hslt, hta, htb]
  have e3 : a3 = b3 ↔ a3.toNat = b3.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have e2 : a2 = b2 ↔ a2.toNat = b2.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have e1 : a1 = b1 ↔ a1.toNat = b1.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [e3, e2, e1]
  have hna : a3.toNat < 2 ^ 63 ∨ 2 ^ 63 ≤ a3.toNat := by omega
  have hnb : b3.toNat < 2 ^ 63 ∨ 2 ^ 63 ≤ b3.toNat := by omega
  unfold toI256 toU256 HALF256 B64 B256
  dsimp only
  rcases hna with h1 | h1 <;> rcases hnb with h2 | h2
  · have ha_lt : a0.toNat + 2^64*(a1.toNat + 2^64*(a2.toNat + 2^64*a3.toNat)) < 2^255 := by omega
    have hb_lt : b0.toNat + 2^64*(b1.toNat + 2^64*(b2.toNat + 2^64*b3.toNat)) < 2^255 := by omega
    simp only [if_pos h1, if_pos h2, if_pos ha_lt, if_pos hb_lt]; omega
  · have ha_lt : a0.toNat + 2^64*(a1.toNat + 2^64*(a2.toNat + 2^64*a3.toNat)) < 2^255 := by omega
    have hb_ge : ¬b0.toNat + 2^64*(b1.toNat + 2^64*(b2.toNat + 2^64*b3.toNat)) < 2^255 := by omega
    simp only [if_pos h1, if_neg (by omega : ¬b3.toNat < 2^63), if_pos ha_lt, if_neg hb_ge]; omega
  · have ha_ge : ¬a0.toNat + 2^64*(a1.toNat + 2^64*(a2.toNat + 2^64*a3.toNat)) < 2^255 := by omega
    have hb_lt : b0.toNat + 2^64*(b1.toNat + 2^64*(b2.toNat + 2^64*b3.toNat)) < 2^255 := by omega
    simp only [if_neg (by omega : ¬a3.toNat < 2^63), if_pos h2, if_neg ha_ge, if_pos hb_lt]; omega
  · have ha_ge : ¬a0.toNat + 2^64*(a1.toNat + 2^64*(a2.toNat + 2^64*a3.toNat)) < 2^255 := by omega
    have hb_ge : ¬b0.toNat + 2^64*(b1.toNat + 2^64*(b2.toNat + 2^64*b3.toNat)) < 2^255 := by omega
    simp only [if_neg (by omega : ¬a3.toNat < 2^63), if_neg (by omega : ¬b3.toNat < 2^63), if_neg ha_ge, if_neg hb_ge]; omega

/-- Full 64x64->128 unsigned multiplication decomposition for `MUL` + `MULHU`. -/
theorem mul_mulhu_eq (a b : Limb) :
    (a * b).toNat + B64 * (RiscvZkvm.Rv64.rv64_mulhu a b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul a b
  have hhi : (RiscvZkvm.Rv64.rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
    unfold RiscvZkvm.Rv64.rv64_mulhu
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul]
    have hprod : a.toNat * b.toNat < 2 ^ 128 := by
      have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      simpa [← pow_add] using this
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
        Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow]
    have hq : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by omega
    exact Nat.mod_eq_of_lt hq
  rw [hlo, hhi]
  unfold B64
  omega

/-- Shift left of 256-bit pair `(r, n)` by 1 bit matches `mul256_shift` in `div_u256`. -/
theorem shift_left_1_limb_carry (hi lo : Limb) :
    ((hi <<< 1) ||| (lo >>> 63)).toNat = (hi.toNat * 2) % B64 + lo.toNat / 2 ^ 63 := by
  have hhi := hi.isLt; have hlo := lo.isLt
  have h1 : (hi <<< 1).toNat = (hi.toNat * 2) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h2 : (lo >>> 63).toNat = lo.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hor : ((hi <<< 1) ||| (lo >>> 63)).toNat = (hi <<< 1).toNat + (lo >>> 63).toNat := by
    rw [BitVec.toNat_or, h1, h2]
    have hb : lo.toNat / 2 ^ 63 = 0 ∨ lo.toNat / 2 ^ 63 = 1 := by omega
    rcases hb with h0 | h1'
    · rw [h0]; simp
    · rw [h1']
      have heq_or : ∀ m : Nat, (2 * m) ||| 1 = 2 * m + 1 := fun m => by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show 2 * m / 2 = m by omega,
            show (2 * m + 1) / 2 = m by omega,
            show 1 / 2 = 0 by decide, Nat.zero_testBit, Bool.or_false]
      have hdiv : (hi.toNat * 2) % 2 ^ 64 = 2 * ((hi.toNat * 2) % 2 ^ 64 / 2) := by omega
      rw [hdiv, heq_or]
  rw [hor, h1, h2]; unfold B64; rfl

theorem shift_left_256_pair (r0 r1 r2 r3 n0 n1 n2 n3 : Limb) :
    let cn := n3 >>> 63
    let n3' := (n3 <<< 1) ||| (n2 >>> 63)
    let n2' := (n2 <<< 1) ||| (n1 >>> 63)
    let n1' := (n1 <<< 1) ||| (n0 >>> 63)
    let n0' := n0 <<< 1
    let r3' := (r3 <<< 1) ||| (r2 >>> 63)
    let r2' := (r2 <<< 1) ||| (r1 >>> 63)
    let r1' := (r1 <<< 1) ||| (r0 >>> 63)
    let r0' := (r0 <<< 1) ||| cn
    toU256 n0' n1' n2' n3' = (toU256 n0 n1 n2 n3 * 2) % B256 ∧
    toU256 r0' r1' r2' r3' = (toU256 r0 r1 r2 r3 * 2 + (toU256 n0 n1 n2 n3 * 2) / B256) % B256 := by
  have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt
  have := n0.isLt; have := n1.isLt; have := n2.isLt; have := n3.isLt
  have hsn0 : (n0 <<< 1).toNat = (n0.toNat * 2) % B64 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, B64]
  have hsn1 := shift_left_1_limb_carry n1 n0
  have hsn2 := shift_left_1_limb_carry n2 n1
  have hsn3 := shift_left_1_limb_carry n3 n2
  have hsr0 := shift_left_1_limb_carry r0 n3
  have hsr1 := shift_left_1_limb_carry r1 r0
  have hsr2 := shift_left_1_limb_carry r2 r1
  have hsr3 := shift_left_1_limb_carry r3 r2
  constructor
  · unfold toU256 B64 B256 at *
    rw [hsn0, hsn1, hsn2, hsn3]
    omega
  · unfold toU256 B64 B256 at *
    rw [hsr0, hsr1, hsr2, hsr3]
    omega

/-- One restoring binary division step preserves `r * 2^(k-1) + q * d * 2^(k-1) + ...`. -/
theorem restoring_div_step (N d q r k : Nat) (hd : 0 < d) (hd_lt : d < HALF256)
    (hr_lt : r < d) (hinv : r * 2 ^ (k + 1) + (N % 2 ^ (k + 1)) + q * d * 2 ^ (k + 1) = N) :
    let bit := (N / 2 ^ k) % 2
    let r' := 2 * r + bit
    let r'' := if r' ≥ d then r' - d else r'
    let q' := if r' ≥ d then 2 * q + 1 else 2 * q
    r'' < d ∧ r'' * 2 ^ k + (N % 2 ^ k) + q' * d * 2 ^ k = N := by
  intro bit r' r'' q'
  have hbit : N % 2 ^ (k + 1) = bit * 2 ^ k + N % 2 ^ k := by
    dsimp [bit]
    have h1 := Nat.div_add_mod (N % 2 ^ (k + 1)) (2 ^ k)
    have h2 : N % 2 ^ (k + 1) % 2 ^ k = N % 2 ^ k := by
      rw [pow_succ]; exact Nat.mod_mul_right_mod N (2 ^ k) 2
    have h3 : N % 2 ^ (k + 1) / 2 ^ k = (N / 2 ^ k) % 2 := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [h2, h3] at h1; linarith
  have hbit_le : bit ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hr'_lt : r' < 2 * d := by dsimp [r']; omega
  constructor
  · dsimp [r'']; split <;> omega
  · dsimp [r'', q']
    split_ifs with h
    · have : (r' - d) * 2 ^ k + (2 * q + 1) * d * 2 ^ k = r' * 2 ^ k + 2 * q * d * 2 ^ k := by
        zify [h]; ring
      calc (r' - d) * 2 ^ k + N % 2 ^ k + (2 * q + 1) * d * 2 ^ k
          = r' * 2 ^ k + N % 2 ^ k + 2 * q * d * 2 ^ k := by linarith
        _ = r * 2 ^ (k + 1) + (bit * 2 ^ k + N % 2 ^ k) + q * d * 2 ^ (k + 1) := by
              rw [pow_succ]; dsimp [r']; ring
        _ = N := by rw [← hbit, hinv]
    · calc r' * 2 ^ k + N % 2 ^ k + 2 * q * d * 2 ^ k
          = r * 2 ^ (k + 1) + (bit * 2 ^ k + N % 2 ^ k) + q * d * 2 ^ (k + 1) := by
              rw [pow_succ]; dsimp [r']; ring
        _ = N := by rw [← hbit, hinv]

/-- Symmetric half-away-from-zero rounding satisfies `|2*(n - q*d)| ≤ d`. -/
theorem round_sym_spec (n : Int) (d : Nat) (hd : 0 < d) :
    let an := n.natAbs
    let q0 := an / d
    let r0 := an % d
    let q1 := if r0 ≥ d - r0 then q0 + 1 else q0
    let res : Int := if n < 0 then -(q1 : Int) else (q1 : Int)
    |2 * (n - res * (d : Int))| ≤ (d : Int) := by
  intro an q0 r0 q1 res
  have hdiv : q0 * d + r0 = an := by
    have := Nat.div_add_mod an d; dsimp [q0, r0]; nlinarith
  have hrlt : r0 < d := Nat.mod_lt an hd
  have hdivI : (q0 : Int) * (d : Int) + (r0 : Int) = (an : Int) := by exact_mod_cast hdiv
  have hrltI : (r0 : Int) < (d : Int) := by exact_mod_cast hrlt
  have hrnnI : (0 : Int) ≤ (r0 : Int) := Int.natCast_nonneg _
  dsimp [res, q1]
  by_cases hn : n < 0
  · have han : (an : Int) = -n := by dsimp [an]; omega
    by_cases hr : r0 ≥ d - r0
    · have hrI : 2 * (r0 : Int) ≥ (d : Int) := by omega
      rw [if_pos hn, if_pos hr, abs_le]; push_cast; constructor <;> linarith
    · have hrI : 2 * (r0 : Int) < (d : Int) := by omega
      rw [if_pos hn, if_neg hr, abs_le]; push_cast; constructor <;> linarith
  · have han : (an : Int) = n := by dsimp [an]; omega
    by_cases hr : r0 ≥ d - r0
    · have hrI : 2 * (r0 : Int) ≥ (d : Int) := by omega
      rw [if_neg hn, if_pos hr, abs_le]; push_cast; constructor <;> linarith
    · have hrI : 2 * (r0 : Int) < (d : Int) := by omega
      rw [if_neg hn, if_neg hr, abs_le]; push_cast; constructor <;> linarith

end HermiteSVP.Dim4
