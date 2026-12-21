import Submission.Riscv.Core
import Submission.Math.Bounds

/-!
# 10-Limb BigInt Representation and Leaf Subroutines (`bi_from_s64` through `bi_mul`)

Verifies exact functional correctness (mod `2^576` unsigned AND signed `Fits9`),
memory framing, register preservation, and exact cycle bounds for all 8 leaf/level-3
bigint routines in `Code.lean`.
-/

namespace HermiteSVP.LLL.BigInt

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.LLL.Code HermiteSVP.LLL.RiscvCore HermiteSVP.LLL.Math

/-! ## 10-Limb BigInt Representation in Scratch Memory -/

/-- A valid 72-byte aligned 10-limb slot inside the scratch region. -/
def ValidSlot (regions : MemoryRegions) (base : Nat) : Prop :=
  regions.scratch.1 ≤ base ∧ base + 72 ≤ regions.scratch.1 + SCRATCH_BYTES ∧ base % 8 = 0

/-- Two 72-byte slots are disjoint. -/
def SlotDisj (a b : Nat) : Prop := a + 72 ≤ b ∨ b + 72 ≤ a

/-- Two 72-byte slots are either identical or disjoint (safe for in-place aliasing). -/
def SlotAliasOrDisj (a b : Nat) : Prop := a = b ∨ SlotDisj a b

lemma SlotDisj.symm {a b : Nat} (h : SlotDisj a b) : SlotDisj b a := Or.symm h

lemma SlotAliasOrDisj.refl (a : Nat) : SlotAliasOrDisj a a := Or.inl rfl

lemma SlotAliasOrDisj.ofDisj {a b : Nat} (h : SlotDisj a b) : SlotAliasOrDisj a b := Or.inr h

lemma ValidSlot.limb_access {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {base i : Nat} (hs : ValidSlot regions base) (hi : i < 9) (store : Bool) :
    let addr : Word := BitVec.ofNat 64 (base + 8 * i)
    addr.toNat = base + 8 * i ∧
    addr.toNat + 8 ≤ MEMORY_BYTES ∧
    addr.toNat % 8 = 0 ∧
    regions.permits image addr.toNat 8 store = true := by
  rcases hs with ⟨hs1, hs2, hs3⟩
  have hal := env.scratch_base_align
  have h1 := env.scratch_access (off := base - regions.scratch.1 + 8 * i) (by omega) (by omega) store
  have heq : regions.scratch.1 + (base - regions.scratch.1 + 8 * i) = base + 8 * i := by omega
  simpa only [heq] using h1

lemma ValidSlot.base_lt {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {base : Nat} (hs : ValidSlot regions base) : base + 72 < 2 ^ 30 := by
  rcases hs with ⟨hs1, hs2, hs3⟩
  have := env.scratch_end_lt; omega

/-- Read limb `i` (`0 ≤ i < 9`) of the 10-limb slot at byte address `base`. -/
def slotLimb (s : State) (base i : Nat) : Word :=
  s.getMem (BitVec.ofNat 64 (base + 8 * i))

/-- Unsigned value of the first `n` limbs (`0 ≤ n ≤ 10`) at `base`. -/
def readBigNat (s : State) (base n : Nat) : Nat :=
  ∑ i ∈ Finset.range n, (slotLimb s base i).toNat * (2 ^ 64) ^ i

/-- Full 576-bit unsigned value of the 10-limb slot at `base`. -/
def readBigU (s : State) (base : Nat) : Nat :=
  readBigNat s base 9

/-- Full 576-bit two's-complement signed integer value of the 10-limb slot at `base`. -/
def readBigS (s : State) (base : Nat) : Int :=
  let u := readBigU s base
  if u < 2 ^ 575 then (u : Int) else (u : Int) - (2 ^ 576 : Int)

lemma readBigNat_zero (s : State) (base : Nat) : readBigNat s base 0 = 0 := by
  simp [readBigNat]

lemma readBigNat_setPC (s : State) (pc : Word) (base n : Nat) :
    readBigNat (s.setPC pc) base n = readBigNat s base n := rfl

lemma readBigU_setPC (s : State) (pc : Word) (base : Nat) :
    readBigU (s.setPC pc) base = readBigU s base := rfl

private lemma word_toNat_eq_toInt_add_of_neg (v : Word) (h : v.toInt < 0) :
    (v.toNat : Int) = v.toInt + (2 : Int) ^ 64 := by
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  have := v.isLt; split at h <;> simp_all <;> omega

private lemma word_toNat_eq_toInt_of_nonneg (v : Word) (h : ¬ v.toInt < 0) :
    (v.toNat : Int) = v.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  have := v.isLt; split at h <;> simp_all <;> omega

lemma readBigNat_succ (s : State) (base n : Nat) :
    readBigNat s base (n + 1) = readBigNat s base n + (slotLimb s base n).toNat * (2 ^ 64) ^ n := by
  simp [readBigNat, Finset.sum_range_succ]

lemma readBigNat_lt (s : State) (base : Nat) : ∀ n, readBigNat s base n < (2 ^ 64) ^ n
  | 0 => by simp [readBigNat]
  | n + 1 => by
    rw [readBigNat_succ, pow_succ]
    have ih := readBigNat_lt s base n
    have hl : (slotLimb s base n).toNat + 1 ≤ 2 ^ 64 := (slotLimb s base n).isLt
    have hmul : (slotLimb s base n).toNat * (2 ^ 64) ^ n + (2 ^ 64) ^ n =
        ((slotLimb s base n).toNat + 1) * (2 ^ 64) ^ n := by ring
    have hle : ((slotLimb s base n).toNat + 1) * (2 ^ 64) ^ n ≤ 2 ^ 64 * (2 ^ 64) ^ n :=
      Nat.mul_le_mul_right _ hl
    calc readBigNat s base n + (slotLimb s base n).toNat * (2 ^ 64) ^ n
        < (2 ^ 64) ^ n + (slotLimb s base n).toNat * (2 ^ 64) ^ n := Nat.add_lt_add_right ih _
      _ = ((slotLimb s base n).toNat + 1) * (2 ^ 64) ^ n := by ring
      _ ≤ 2 ^ 64 * (2 ^ 64) ^ n := hle
      _ = (2 ^ 64) ^ n * 2 ^ 64 := Nat.mul_comm _ _

lemma readBigU_lt (s : State) (base : Nat) : readBigU s base < 2 ^ 576 := by
  have h := readBigNat_lt s base 9
  rw [← pow_mul] at h
  exact h

lemma readBigS_range (s : State) (base : Nat) :
    -(2 : Int) ^ 575 ≤ readBigS s base ∧ readBigS s base < (2 : Int) ^ 575 := by
  unfold readBigS; dsimp only
  have hlt : readBigU s base < 2 ^ 576 := readBigU_lt s base
  have hpow : (2 : Int) ^ 576 = (2 : Int) ^ 575 + (2 : Int) ^ 575 := by
    rw [← mul_two, ← pow_succ]
  have hpnn : (0 : Int) ≤ (2 : Int) ^ 575 := pow_nonneg (by norm_num) _
  by_cases hlt575 : readBigU s base < 2 ^ 575
  · rw [if_pos hlt575]
    refine ⟨?_, by exact_mod_cast hlt575⟩
    have hu : (0 : Int) ≤ (readBigU s base : Int) := Int.natCast_nonneg _
    exact le_trans (neg_nonpos.mpr hpnn) hu
  · rw [if_neg hlt575]
    have hge' : (2 : Int) ^ 575 ≤ (readBigU s base : Int) := by exact_mod_cast Nat.le_of_not_lt hlt575
    have hlt' : (readBigU s base : Int) < (2 : Int) ^ 576 := by exact_mod_cast hlt
    constructor
    · rw [hpow]; omega
    · rw [hpow]; omega

lemma readBigS_emod (s : State) (base : Nat) :
    readBigS s base % (2 : Int) ^ 576 = (readBigU s base : Int) := by
  unfold readBigS; dsimp only
  have hlt : (readBigU s base : Int) < (2 : Int) ^ 576 := by exact_mod_cast readBigU_lt s base
  have hnn : (0 : Int) ≤ (readBigU s base : Int) := Int.natCast_nonneg _
  split
  · exact Int.emod_eq_of_lt hnn hlt
  · rw [Int.sub_emod_right, Int.emod_eq_of_lt hnn hlt]

lemma readBigS_of_emod {s : State} {base : Nat} {x : Int} (hx : Fits9 x)
    (hmod : (readBigU s base : Int) = x % (2 : Int) ^ 576) : readBigS s base = x := by
  have hpow : (2 : Int) ^ 576 = (2 : Int) ^ 575 + (2 : Int) ^ 575 := by
    rw [← mul_two, ← pow_succ]
  rcases hx with ⟨h1, h2⟩
  have hpow_pos : (0 : Int) < (2 : Int) ^ 575 := pow_pos (by norm_num) _
  unfold readBigS; dsimp only
  by_cases hxn : 0 ≤ x
  · have hlt576 : x < (2 : Int) ^ 576 := by rw [hpow]; omega
    have heq : x % (2 : Int) ^ 576 = x := Int.emod_eq_of_lt hxn hlt576
    rw [heq] at hmod
    have hlt575 : readBigU s base < 2 ^ 575 := by
      have : (readBigU s base : Int) < (2 : Int) ^ 575 := by omega
      exact_mod_cast this
    rw [if_pos hlt575, hmod]
  · push Not at hxn
    have hadd : 0 ≤ x + (2 : Int) ^ 576 := by rw [hpow]; omega
    have hlt2 : x + (2 : Int) ^ 576 < (2 : Int) ^ 576 := by omega
    have heq : x % (2 : Int) ^ 576 = x + (2 : Int) ^ 576 := by
      rw [← Int.add_emod_right x ((2 : Int) ^ 576), Int.emod_eq_of_lt hadd hlt2]
    rw [heq] at hmod
    have hge575 : ¬ readBigU s base < 2 ^ 575 := by
      intro hc
      have : (readBigU s base : Int) < (2 : Int) ^ 575 := by exact_mod_cast hc
      rw [hpow] at hmod; omega
    rw [if_neg hge575, hmod]
    ring

lemma readBigU_eq_of_limbs {s1 s2 : State} {base1 base2 : Nat}
    (h : ∀ i < 9, slotLimb s1 base1 i = slotLimb s2 base2 i) :
    readBigU s1 base1 = readBigU s2 base2 := by
  unfold readBigU readBigNat
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

lemma readBigS_eq_of_limbs {s1 s2 : State} {base1 base2 : Nat}
    (h : ∀ i < 9, slotLimb s1 base1 i = slotLimb s2 base2 i) :
    readBigS s1 base1 = readBigS s2 base2 := by
  unfold readBigS; rw [readBigU_eq_of_limbs h]

lemma readBigU_frame {s1 s2 : State} {lo hi base : Nat} (hbound : base + 72 < 2 ^ 64)
    (hdisj : base + 72 ≤ lo ∨ hi ≤ base) (hmem : MemEqOutside lo hi s1 s2) :
    readBigU s2 base = readBigU s1 base := by
  apply readBigU_eq_of_limbs
  intro i hi'
  unfold slotLimb
  apply hmem
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

lemma readBigS_frame {s1 s2 : State} {lo hi base : Nat} (hbound : base + 72 < 2 ^ 64)
    (hdisj : base + 72 ≤ lo ∨ hi ≤ base) (hmem : MemEqOutside lo hi s1 s2) :
    readBigS s2 base = readBigS s1 base := by
  unfold readBigS; rw [readBigU_frame hbound hdisj hmem]

lemma slotLimb_top_slt_zero (s : State) (base : Nat) :
    BitVec.slt (slotLimb s base 8) 0 = true ↔ readBigS s base < 0 := by
  have hsplit : readBigU s base = readBigNat s base 8 + (slotLimb s base 8).toNat * (2 ^ 64) ^ 8 :=
    readBigNat_succ s base 8
  have hlo : readBigNat s base 8 < (2 ^ 64) ^ 8 := readBigNat_lt s base 8
  have hpow2 : 2 ^ 63 * (2 ^ 64) ^ 8 = 2 ^ 575 := by
    rw [← pow_mul, ← pow_add]
  have htop_lt : (slotLimb s base 8).toNat < 2 ^ 64 := (slotLimb s base 8).isLt
  have hslt : BitVec.slt (slotLimb s base 8) 0 = true ↔ 2 ^ 63 ≤ (slotLimb s base 8).toNat := by
    rw [BitVec.slt_eq_decide]
    have h0 : (0 : Word).toInt = 0 := rfl
    rw [h0, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
    split <;> omega
  rw [hslt]
  unfold readBigS; dsimp only
  have hlt576 := readBigU_lt s base
  have hiff : 2 ^ 63 ≤ (slotLimb s base 8).toNat ↔ ¬ readBigU s base < 2 ^ 575 := by
    rw [hsplit]
    generalize hP : (2 ^ 64 : Nat) ^ 8 = P at hlo hpow2 ⊢
    rw [← hpow2]
    constructor
    · intro hge hlt
      have hmul : 2 ^ 63 * P ≤ (slotLimb s base 8).toNat * P := Nat.mul_le_mul_right P hge
      have hge2 : 2 ^ 63 * P ≤ readBigNat s base 8 + (slotLimb s base 8).toNat * P :=
        Nat.le_trans hmul (Nat.le_add_left _ _)
      exact Nat.not_lt_of_le hge2 hlt
    · intro hge
      by_contra hlt
      have hle : (slotLimb s base 8).toNat + 1 ≤ 2 ^ 63 := by omega
      have hmul : ((slotLimb s base 8).toNat + 1) * P ≤ 2 ^ 63 * P := Nat.mul_le_mul_right P hle
      have hlt2 : readBigNat s base 8 + (slotLimb s base 8).toNat * P < 2 ^ 63 * P :=
        calc readBigNat s base 8 + (slotLimb s base 8).toNat * P
            < P + (slotLimb s base 8).toNat * P := Nat.add_lt_add_right hlo _
          _ = ((slotLimb s base 8).toNat + 1) * P := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          _ ≤ 2 ^ 63 * P := hmul
      exact hge hlt2
  rw [hiff]
  by_cases hlt : readBigU s base < 2 ^ 575
  · rw [if_pos hlt]
    constructor
    · intro h; exact absurd hlt h
    · intro hc; exact absurd hc (not_lt.mpr (Int.natCast_nonneg _))
  · rw [if_neg hlt]
    have hlt' : (readBigU s base : Int) < (2 : Int) ^ 576 := by
      have h1 := Int.ofNat_lt.mpr hlt576
      rw [Nat.cast_pow, Nat.cast_ofNat] at h1
      exact h1
    exact ⟨fun _ => sub_neg.mpr hlt', fun _ => hlt⟩

private lemma readBigU_mod_2p64 (s : State) (base : Nat) :
    readBigU s base % 2 ^ 64 = (slotLimb s base 0).toNat := by
  have hsum : readBigU s base = (slotLimb s base 0).toNat +
      2 ^ 64 * ∑ i ∈ Finset.range 8, (slotLimb s base (i + 1)).toNat * (2 ^ 64) ^ i := by
    unfold readBigU readBigNat
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.add_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ' (2 ^ 64) i]; ring
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (slotLimb s base 0).isLt]

private lemma readBigS_mod_2p64 (s : State) (base : Nat) :
    readBigS s base % ((2 ^ 64 : Nat) : Int) = (readBigU s base : Int) % ((2 ^ 64 : Nat) : Int) := by
  have h64 : (2 : Int) ^ 64 ∣ (2 : Int) ^ 576 := pow_dvd_pow (2 : Int) (Nat.le_of_ble_eq_true rfl)
  rw [Nat.cast_pow, Nat.cast_ofNat]
  unfold readBigS; dsimp only
  split
  · rfl
  · rw [Int.sub_emod, Int.emod_eq_zero_of_dvd h64, sub_zero, Int.emod_emod]

lemma slotLimb_zero_eq_ofInt (s : State) (base : Nat) :
    slotLimb s base 0 = BitVec.ofInt 64 (readBigS s base) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, ← readBigU_mod_2p64 s base, readBigS_mod_2p64 s base,
      ← Int.natCast_emod, Int.toNat_natCast]

/-! ## Clobber Register Lists -/

def ClobLeaf : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28]
def ClobMul  : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def ClobUdiv : List Reg := [.x1, .x2, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def ClobSdiv : List Reg := [.x1, .x2, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

lemma ClobLeaf_sub_Mul : ∀ r, r ∈ ClobLeaf → r ∈ ClobMul := by decide
lemma ClobLeaf_sub_Udiv : ∀ r, r ∈ ClobLeaf → r ∈ ClobUdiv := by decide
lemma ClobUdiv_sub_Sdiv : ∀ r, r ∈ ClobUdiv → r ∈ ClobSdiv := by decide
lemma ClobLeaf_sub_Sdiv : ∀ r, r ∈ ClobLeaf → r ∈ ClobSdiv := by decide

/-! ## Small BitVec / Word Address Helpers -/

lemma addr_add_imm {base off : Nat} (hb : base + off < 2 ^ 64) (hoff : off < 2048) :
    BitVec.ofNat 64 base + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (base + off) := by
  rw [signExtend12_ofNat_small hoff]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show base < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hb]

lemma addr_add8 {base : Nat} (hb : base + 8 < 2 ^ 64) :
    BitVec.ofNat 64 base + signExtend12 8 = BitVec.ofNat 64 (base + 8) :=
  addr_add_imm hb (by decide)

lemma addr_add64 {base : Nat} (hb : base + 64 < 2 ^ 64) :
    BitVec.ofNat 64 base + signExtend12 64 = BitVec.ofNat 64 (base + 64) :=
  addr_add_imm hb (by decide)

lemma addr_add72 {base : Nat} (hb : base + 72 < 2 ^ 64) :
    BitVec.ofNat 64 base + signExtend12 72 = BitVec.ofNat 64 (base + 72) :=
  addr_add_imm hb (by decide)

lemma addr_add504 {base : Nat} (hb : base + 504 < 2 ^ 64) :
    BitVec.ofNat 64 base + signExtend12 504 = BitVec.ofNat 64 (base + 504) :=
  addr_add_imm hb (by decide)

lemma addr_add_zero (base : Nat) (hb : base < 2 ^ 64) :
    BitVec.ofNat 64 base + signExtend12 0 = BitVec.ofNat 64 base := by
  simpa using addr_add_imm (base := base) (off := 0) (by omega) (by decide)

lemma addr_add_nat {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt h]

lemma word_ne_of_toNat_ne {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun heq => h (congrArg BitVec.toNat heq)

lemma mem_write_in_slot {s : State} {dst i : Nat} (hdst : dst + 72 < 2 ^ 64) (hi : i < 9) (v : Word) :
    MemEqOutside dst (dst + 72) s (s.setMem (BitVec.ofNat 64 (dst + 8 * i)) v) := by
  intro a ha
  apply getMem_setMem_ne
  apply word_ne_of_toNat_ne
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 0. Lower-Triangular `m_addr` (PC 464..472) & `bi_copy` (PC 473..479) -/

/-- Lower-triangular slot index `i * (i + 1) / 2 + j ∈ [0..35]` for `0 ≤ j ≤ i < 8`. -/
def triIdx (i j : Nat) : Nat := i * (i + 1) / 2 + j

/-- Byte address of lower-triangular matrix slot `M[i, j]` (`0 ≤ j ≤ i < 8`) in scratchpad. -/
def mSlotAddr (s0 i j : Nat) : Nat := s0 + M_BASE_OFF + SLOT * triIdx i j

lemma triIdx_lt_36 {i j : Nat} (hi : i < 8) (hji : j ≤ i) : triIdx i j < 36 := by
  unfold triIdx
  have : i * (i + 1) ≤ 7 * 8 := Nat.mul_le_mul (by omega) (by omega)
  omega

lemma triIdx_inj {i1 j1 i2 j2 : Nat} (hji1 : j1 ≤ i1) (hji2 : j2 ≤ i2)
    (heq : triIdx i1 j1 = triIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  unfold triIdx at heq
  have hlt : ∀ a b : Nat, a < b → a * (a + 1) / 2 + a < b * (b + 1) / 2 := by
    intro a b hab
    have h1 : a * (a + 1) / 2 + a = (a + 1) * (a + 2) / 2 - 1 := by
      have hev1 : 2 ∣ a * (a + 1) := Nat.even_mul_succ_self a |>.two_dvd
      have hev2 : 2 ∣ (a + 1) * (a + 2) := Nat.even_mul_succ_self (a + 1) |>.two_dvd
      rcases hev1 with ⟨q1, hq1⟩; rcases hev2 with ⟨q2, hq2⟩
      have : 2 * q2 = 2 * q1 + 2 * a + 2 := by linarith
      omega
    have h2 : (a + 1) * (a + 2) ≤ b * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (a + 1) * (a + 2) / 2 ≤ b * (b + 1) / 2 := Nat.div_le_div_right h2
    have h4 : 0 < (a + 1) * (a + 2) / 2 := by
      have : 2 ≤ (a + 1) * (a + 2) := by nlinarith
      omega
    omega
  by_cases hi : i1 = i2
  · subst hi; exact ⟨rfl, by omega⟩
  · exfalso
    rcases lt_or_gt_of_ne hi with h1 | h2
    · have := hlt i1 i2 h1; omega
    · have := hlt i2 i1 h2; omega

lemma mSlot_valid {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {i j : Nat} (hi : i < 8) (hji : j ≤ i) :
    ValidSlot regions (mSlotAddr regions.scratch.1 i j) := by
  have hlt := triIdx_lt_36 hi hji
  have hal := env.scratch_base_align
  refine ⟨by unfold mSlotAddr M_BASE_OFF SLOT; omega,
          by unfold mSlotAddr M_BASE_OFF SLOT SCRATCH_BYTES; omega,
          by unfold mSlotAddr M_BASE_OFF SLOT; omega⟩

lemma mSlot_disj {s0 i1 j1 i2 j2 : Nat} (hji1 : j1 ≤ i1) (hji2 : j2 ≤ i2)
    (hne : i1 ≠ i2 ∨ j1 ≠ j2) :
    SlotDisj (mSlotAddr s0 i1 j1) (mSlotAddr s0 i2 j2) := by
  have hti : triIdx i1 j1 ≠ triIdx i2 j2 := by
    intro h; obtain ⟨hi, hj⟩ := triIdx_inj hji1 hji2 h
    rcases hne with h1 | h2
    · exact h1 hi
    · exact h2 hj
  unfold SlotDisj mSlotAddr SLOT
  rcases lt_or_gt_of_ne hti with h1 | h2
  · left; omega
  · right; omega

/-- Specification of `m_addr` (`PC 464..472`, returns to `t2 = x7`):
    computes `mSlotAddr s0 i j` in `x5` in `≤ 11` cycles, clobbering only `x5, x28`, no memory writes. -/
theorem m_addr_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {i j retIdx : Nat} (hi : i < 8) (hji : j ≤ i) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr PC_m_addr)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 j)
    (hx7 : s.getReg .x7 = pcAddr retIdx) :
    ∃ t : State,
      RunsLe regions s t 11 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside [.x5, .x28] s t ∧
      MemEq s t ∧
      t.getReg .x5 = BitVec.ofNat 64 (mSlotAddr regions.scratch.1 i j) := by
  have hltS := env.scratch_end_lt
  have h0 := step_ADDI (regions := regions) (by decide) hpc decode_464
  set s1 := (s.setReg .x28 (s.getReg .x5 + signExtend12 1)).setPC (pcAddr 465)
  have h1 := step_MUL (regions := regions) (s := s1) (by decide) rfl decode_465
  set s2 := (s1.setReg .x5 (s1.getReg .x5 * s1.getReg .x28)).setPC (pcAddr 466)
  have h2 := step_SRLI (regions := regions) (s := s2) (by decide) rfl decode_466
  set s3 := (s2.setReg .x5 (s2.getReg .x5 >>> 1)).setPC (pcAddr 467)
  have h3 := step_ADD (regions := regions) (s := s3) (by decide) rfl decode_467
  set s4 := (s3.setReg .x5 (s3.getReg .x5 + s3.getReg .x6)).setPC (pcAddr 468)
  have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_468
  set s5 := (s4.setReg .x28 (s4.getReg .x0 + signExtend12 72)).setPC (pcAddr 469)
  have h5 := step_MUL (regions := regions) (s := s5) (by decide) rfl decode_469
  set s6 := (s5.setReg .x5 (s5.getReg .x5 * s5.getReg .x28)).setPC (pcAddr 470)
  have h6 := step_ADD (regions := regions) (s := s6) (by decide) rfl decode_470
  set s7 := (s6.setReg .x5 (s6.getReg .x8 + s6.getReg .x5)).setPC (pcAddr 471)
  have h7 := step_ADDI (regions := regions) (s := s7) (by decide) rfl decode_471
  set s8 := (s7.setReg .x5 (s7.getReg .x5 + signExtend12 504)).setPC (pcAddr 472)
  have hreg_s8 : RegsEqOutside [.x5, .x28] s s8 := by
    intro r hr
    have h5r : r ≠ .x5 := fun h => hr (by simp [h])
    have h28r : r ≠ .x28 := fun h => hr (by simp [h])
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC,
      getReg_setReg_ne _ _ h5r, getReg_setReg_ne _ _ h28r]
  have hs8_x7 : s8.getReg .x7 = pcAddr retIdx := by rw [hreg_s8 .x7 (by decide), hx7]
  have h8 := step_JALR_ret (regions := regions) (s := s8) (by decide) hret rfl decode_472 hs8_x7
  set t := s8.setPC (pcAddr retIdx)
  have htri_lt : triIdx i j < 36 := triIdx_lt_36 hi hji
  have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (i + 1) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx5]
    exact addr_add_imm (base := i) (off := 1) (by omega) (by decide)
  have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 (i * (i + 1)) := by
    simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs1_x28]
    have hx5_1 : s1.getReg .x5 = BitVec.ofNat 64 i := by
      simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx5]
    rw [hx5_1]; exact (BitVec.ofNat_mul ..).symm
  have hs3_x5 : s3.getReg .x5 = BitVec.ofNat 64 (i * (i + 1) / 2) := by
    simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs2_x5]
    apply BitVec.eq_of_toNat_eq
    have hmul_lt : i * (i + 1) < 2 ^ 64 := by
      have : i * (i + 1) ≤ 7 * 8 := Nat.mul_le_mul (by omega) (by omega); omega
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have hs4_x5 : s4.getReg .x5 = BitVec.ofNat 64 (triIdx i j) := by
    simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs3_x5]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 j := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx6]
    rw [hx6_3]; exact addr_add_nat (by unfold triIdx at htri_lt; omega)
  have hs5_x28 : s5.getReg .x28 = BitVec.ofNat 64 72 := by
    simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hs6_x5 : s6.getReg .x5 = BitVec.ofNat 64 (72 * triIdx i j) := by
    simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_x28]
    have hx5_5 : s5.getReg .x5 = BitVec.ofNat 64 (triIdx i j) := by
      simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_x5]
    rw [hx5_5, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hs7_x5 : s7.getReg .x5 = BitVec.ofNat 64 (regions.scratch.1 + 72 * triIdx i j) := by
    simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs6_x5]
    have hx8_6 : s6.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
      simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    rw [hx8_6]; exact addr_add_nat (by unfold SCRATCH_BYTES at hltS; omega)
  have ht_x5 : t.getReg .x5 = BitVec.ofNat 64 (mSlotAddr regions.scratch.1 i j) := by
    simp only [t, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs7_x5]
    have h1 := addr_add504 (base := regions.scratch.1 + 72 * triIdx i j) (by unfold SCRATCH_BYTES at hltS; omega)
    simpa [mSlotAddr, M_BASE_OFF, SLOT, Nat.add_assoc, Nat.add_comm 504] using h1
  refine ⟨t, ((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).weaken (by decide),
    rfl, hreg_s8.setPC_right, fun _ => by simp only [t, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg], ht_x5⟩

private lemma bcp_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst src : Nat} (hdst : ValidSlot regions dst) (hsrc : ValidSlot regions src)
    (hds : SlotAliasOrDisj dst src) (orig : Nat → Word) :
    ∀ (rem : Nat), rem ≤ 9 → ∀ (s : State) (retIdx : Nat),
      retIdx < 2 ^ 40 →
      rem > 0 →
      s.pc = pcAddr 474 →
      s.getReg .x1 = pcAddr retIdx →
      s.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (9 - rem)) →
      s.getReg .x11 = BitVec.ofNat 64 (src + 8 * (9 - rem)) →
      s.getReg .x13 = BitVec.ofNat 64 (dst + 72) →
      (∀ i, 9 - rem ≤ i → i < 9 → slotLimb s src i = orig i) →
      (∀ i, i < 9 - rem → slotLimb s dst i = orig i) →
      ∃ t : State,
        RunsLe regions s t (5 * rem + 1) ∧
        t.pc = pcAddr retIdx ∧
        RegsEqOutside ClobLeaf s t ∧
        MemEqOutside dst (dst + 72) s t ∧
        (∀ i < 9, slotLimb t dst i = orig i)
  | 0, _, _, _, _, hpos, _, _, _, _, _, _, _ => by omega
  | rem + 1, hle, s, retIdx, hret, _, hpc, hra, hx10, hx11, hx13, hSrc, hPrev => by
    have hltD := hdst.base_lt env
    have hltS := hsrc.base_lt env
    set idx := 9 - (rem + 1)
    have hidx : idx < 9 := by omega
    have haccS := hsrc.limb_access env hidx false
    have haccD := hdst.limb_access env hidx true
    have haddrS : s.getReg .x11 + signExtend12 0 = BitVec.ofNat 64 (src + 8 * idx) := by
      rw [hx11]; exact addr_add_zero _ (by omega)
    have h0 := step_LD (regions := regions) (by decide) hpc decode_474
      (by rw [haddrS]; exact haccS.2.1) (by rw [haddrS]; exact haccS.2.2.1) (by rw [haddrS]; exact haccS.2.2.2)
    set s1 := (s.setReg .x5 (s.getMem (s.getReg .x11 + signExtend12 0))).setPC (pcAddr 475)
    have hs1_addrD : s1.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * idx) := by
      simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx10]
      exact addr_add_zero _ (by omega)
    have h1 := step_SD (regions := regions) (s := s1) (by decide) rfl decode_475
      (by rw [hs1_addrD]; exact haccD.2.1) (by rw [hs1_addrD]; exact haccD.2.2.1) (by rw [hs1_addrD]; exact haccD.2.2.2)
    set s2 := (s1.setMem (s1.getReg .x10 + signExtend12 0) (s1.getReg .x5)).setPC (pcAddr 476)
    have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_476
    set s3 := (s2.setReg .x10 (s2.getReg .x10 + signExtend12 8)).setPC (pcAddr 477)
    have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_477
    set s4 := (s3.setReg .x11 (s3.getReg .x11 + signExtend12 8)).setPC (pcAddr 478)
    have hbody : RunsLe regions s s4 4 := (((h0.trans h1).trans h2).trans h3).weaken (by decide)
    have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (idx + 1)) := by
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx10]
      have := addr_add8 (base := dst + 8 * idx) (by omega)
      simpa [show dst + 8 * idx + 8 = dst + 8 * (idx + 1) by omega] using this
    have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 (src + 8 * (idx + 1)) := by
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx11]
      have := addr_add8 (base := src + 8 * idx) (by omega)
      simpa [show src + 8 * idx + 8 = src + 8 * (idx + 1) by omega] using this
    have hs4_x13 : s4.getReg .x13 = BitVec.ofNat 64 (dst + 72) := by
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx13]
    have hreg_s4 : RegsEqOutside ClobLeaf s s4 := by
      intro r hr
      have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setMem,
        getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10, getReg_setReg_ne _ _ h5]
    have hs4_ra : s4.getReg .x1 = pcAddr retIdx := by rw [hreg_s4 .x1 (by decide), hra]
    have hmem_s4 : MemEqOutside dst (dst + 72) s s4 := by
      intro addr haddr_out
      simp only [s4, s3, s2, getMem_setPC, getMem_setReg, hs1_addrD]
      rw [getMem_setMem_ne _ _ (by
        apply word_ne_of_toNat_ne; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
      simp only [s1, getMem_setPC, getMem_setReg]
    have hval_s1 : s1.getReg .x5 = orig idx := by
      simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrS]
      exact hSrc idx (by omega) hidx
    have hPrev_next : ∀ i, i < idx + 1 → slotLimb s4 dst i = orig i := by
      intro i hi
      simp only [slotLimb, s4, s3, s2, getMem_setPC, getMem_setReg, hs1_addrD, hval_s1]
      by_cases heq : i = idx
      · subst heq; rw [getMem_setMem_self]
      · rw [getMem_setMem_ne _ _ (by
          apply word_ne_of_toNat_ne
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
        simp only [s1, getMem_setPC, getMem_setReg]
        exact hPrev i (by omega)
    cases rem with
    | zero =>
      have hidx8 : idx = 8 := by omega
      have h10eq : s4.getReg .x10 = s4.getReg .x13 := by rw [hs4_x10, hs4_x13, hidx8]
      have hbr := step_BNE_notTaken (regions := regions) (s := s4) (by decide) rfl decode_478 h10eq
      set s5 := s4.setPC (pcAddr 479)
      have hret_step := step_JALR_ret (regions := regions) (s := s5) (by decide) hret rfl decode_479 hs4_ra
      set t := s5.setPC (pcAddr retIdx)
      refine ⟨t, ((hbody.trans hbr).trans hret_step).weaken (by omega), rfl,
        hreg_s4.setPC_right.setPC_right, hmem_s4.setPC_right.setPC_right, fun i hi => hPrev_next i (by omega)⟩
    | succ rem' =>
      have hne : s4.getReg .x10 ≠ s4.getReg .x13 := by
        rw [hs4_x10, hs4_x13]; apply word_ne_of_toNat_ne
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hbr := step_BNE_taken (regions := regions) (s := s4) (target := 474) (by decide) (by decide) rfl decode_478 (by decide) hne
      set s5 := s4.setPC (pcAddr 474)
      have hSrc_next : ∀ i, 9 - (rem' + 1) ≤ i → i < 9 → slotLimb s5 src i = orig i := by
        intro i hi1 hi2
        have hne_addr : BitVec.ofNat 64 (src + 8 * i) ≠ BitVec.ofNat 64 (dst + 8 * idx) := by
          apply word_ne_of_toNat_ne
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rcases hds with rfl | hdisj | hdisj <;> omega
        simp only [slotLimb, s5, s4, s3, s2, getMem_setPC, getMem_setReg, hs1_addrD]
        rw [getMem_setMem_ne _ _ hne_addr]
        simp only [s1, getMem_setPC, getMem_setReg]
        exact hSrc i (by omega) hi2
      have hidx_eq : 9 - (rem' + 1) = idx + 1 := by omega
      obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hlim_t⟩ :=
        bcp_loop_spec env hdst hsrc hds orig (rem' + 1) (by omega) s5 retIdx hret (by omega)
          rfl hs4_ra (by rw [hidx_eq]; exact hs4_x10) (by rw [hidx_eq]; exact hs4_x11) hs4_x13
          hSrc_next (by rw [hidx_eq]; exact hPrev_next)
      refine ⟨t, ((hbody.trans hbr).trans hrec).weaken (by omega), hpc_t,
        hreg_s4.setPC_right.trans hreg_t, hmem_s4.setPC_right.trans hmem_t, hlim_t⟩

/-- Specification of `bi_copy(dst, src)` (`PC 473..479`, returns to `ra`):
    copies 9 limbs from `src` to `dst` in `≤ 47` cycles. -/
theorem bi_copy_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {dst src retIdx : Nat}
    (hdst : ValidSlot regions dst) (hsrc : ValidSlot regions src)
    (hds : SlotAliasOrDisj dst src) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr PC_bi_copy)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 src) :
    ∃ t : State,
      RunsLe regions s t 47 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobLeaf s t ∧
      MemEqOutside dst (dst + 72) s t ∧
      readBigU t dst = readBigU s src ∧
      readBigS t dst = readBigS s src := by
  have hltD := hdst.base_lt env
  have h0 := step_ADDI (regions := regions) (by decide) hpc decode_473
  set s1 := (s.setReg .x13 (s.getReg .x10 + signExtend12 72)).setPC (pcAddr 474)
  have hs1_ra : s1.getReg .x1 = pcAddr retIdx := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hra]
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (9 - 9)) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]; simp
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (src + 8 * (9 - 9)) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]; simp
  have hs1_x13 : s1.getReg .x13 = BitVec.ofNat 64 (dst + 72) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]
    exact addr_add72 (base := dst) (by omega)
  obtain ⟨t, hloop, hpc_t, hreg_t, hmem_t, hlim_t⟩ :=
    bcp_loop_spec env hdst hsrc hds (slotLimb s src) 9 le_rfl s1 retIdx hret (by decide)
      rfl hs1_ra hs1_x10 hs1_x11 hs1_x13 (fun _ _ _ => rfl) (fun _ h => by omega)
  have hu : readBigU t dst = readBigU s src := readBigU_eq_of_limbs hlim_t
  refine ⟨t, (h0.trans hloop).weaken (by omega), hpc_t, ?_, hmem_t, hu, by unfold readBigS; rw [hu]⟩
  intro r hr
  have h13 : r ≠ .x13 := fun h => hr (by subst h; decide)
  rw [hreg_t r hr]
  simp only [s1, getReg_setPC, getReg_setReg_ne _ _ h13]

/-! ## 1. `bi_from_s64` (PC 480..487): 30 cycles -/

private lemma sshiftRight_63 (v : Word) :
    BitVec.sshiftRight v 63 = if v.toInt < 0 then BitVec.allOnes 64 else 0 := by
  have h63 : v.msb = decide (v.toInt < 0) := by
    rw [BitVec.msb_eq_decide]
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt := v.isLt
    split <;> simp_all <;> omega
  ext i hi
  rw [BitVec.getElem_sshiftRight]
  have hval : (if h : 63 + i < 64 then v[63 + i] else v.msb) = v.msb := by
    by_cases hi0 : i = 0
    · subst hi0
      rw [dif_pos (by decide)]
      rw [BitVec.msb, BitVec.getMsbD]
      simp [BitVec.getLsbD_eq_getElem]
    · rw [dif_neg (by omega)]
  rw [hval, h63]
  by_cases hneg : v.toInt < 0
  · rw [if_pos hneg, decide_eq_true hneg, BitVec.getElem_allOnes]
  · rw [if_neg hneg, decide_eq_false hneg]; simp

private lemma bf64_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst : Nat} (hdst : ValidSlot regions dst) (fill : Word) :
    ∀ (rem : Nat), rem ≤ 8 → ∀ (s : State) (retIdx : Nat),
      retIdx < 2 ^ 40 →
      s.pc = pcAddr 484 →
      s.getReg .x1 = pcAddr retIdx →
      s.getReg .x5 = fill →
      s.getReg .x6 = BitVec.ofNat 64 (dst + 8 * (9 - rem)) →
      s.getReg .x7 = BitVec.ofNat 64 (dst + 72) →
      rem > 0 →
      ∃ t : State,
        RunsLe regions s t (3 * rem + 1) ∧
        t.pc = pcAddr retIdx ∧
        RegsEqOutside ClobLeaf s t ∧
        MemEqOutside dst (dst + 72) s t ∧
        (∀ i < 9 - rem, slotLimb t dst i = slotLimb s dst i) ∧
        (∀ i, 9 - rem ≤ i → i < 9 → slotLimb t dst i = fill)
  | 0, _, _, _, _, _, _, _, _, _, hpos => by omega
  | 1, _, s, retIdx, hret, hpc, hra, hx5, hx6, hx7, _ => by
    have hlt := hdst.base_lt env
    have hacc := hdst.limb_access env (i := 8) (by omega) true
    have haddr : s.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * 8) := by
      rw [hx6]; exact addr_add_zero _ (by omega)
    have h1 := step_SD (regions := regions) (by decide) hpc decode_484
      (by rw [haddr]; exact hacc.2.1) (by rw [haddr]; exact hacc.2.2.1) (by rw [haddr]; exact hacc.2.2.2)
    set s1 := (s.setMem (s.getReg .x6 + signExtend12 0) (s.getReg .x5)).setPC (pcAddr 485)
    have h2 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_485
    set s2 := (s1.setReg .x6 (s1.getReg .x6 + signExtend12 8)).setPC (pcAddr 486)
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (dst + 72) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, hx6]
      simpa [show dst + 8 * (9 - 1) + 8 = dst + 72 by omega] using addr_add8 (base := dst + 8 * 8) (by omega)
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (dst + 72) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, hx7]
    have h3 := step_BNE_notTaken (regions := regions) (s := s2) (by decide) rfl decode_486
      (by rw [hs2_x6, hs2_x7])
    set s3 := s2.setPC (pcAddr 487)
    have hs3_ra : s3.getReg .x1 = pcAddr retIdx := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, hra]
    have h4 := step_JALR_ret (regions := regions) (s := s3) (by decide) hret rfl decode_487 hs3_ra
    set t := s3.setPC (pcAddr retIdx)
    refine ⟨t, ((h1.trans h2).trans h3).trans h4, rfl, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have hne6 : r ≠ .x6 := by intro h; subst h; exact hr (by decide)
      simp only [t, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ hne6, getReg_setMem]
    · have hm := mem_write_in_slot (s := s) (dst := dst) (i := 8) (by omega) (by omega) (s.getReg .x5)
      intro a ha; simp only [t, s3, s2, s1, getMem_setPC, getMem_setReg, haddr]; exact hm a ha
    · intro i hi
      simp only [slotLimb, t, s3, s2, s1, getMem_setPC, getMem_setReg, haddr]
      apply getMem_setMem_ne; apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · intro i hi1 hi2
      have hi8 : i = 8 := by omega
      subst hi8
      simp only [slotLimb, t, s3, s2, s1, getMem_setPC, getMem_setReg, haddr, getMem_setMem_self, hx5]
  | rem + 2, hle, s, retIdx, hret, hpc, hra, hx5, hx6, hx7, _ => by
    have hlt := hdst.base_lt env
    set idx := 9 - (rem + 2)
    have hidx : idx < 9 := by omega
    have hacc := hdst.limb_access env (i := idx) hidx true
    have haddr : s.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * idx) := by
      rw [hx6]; exact addr_add_zero _ (by omega)
    have h1 := step_SD (regions := regions) (by decide) hpc decode_484
      (by rw [haddr]; exact hacc.2.1) (by rw [haddr]; exact hacc.2.2.1) (by rw [haddr]; exact hacc.2.2.2)
    set s1 := (s.setMem (s.getReg .x6 + signExtend12 0) (s.getReg .x5)).setPC (pcAddr 485)
    have h2 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_485
    set s2 := (s1.setReg .x6 (s1.getReg .x6 + signExtend12 8)).setPC (pcAddr 486)
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (dst + 8 * (9 - (rem + 1))) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, hx6]
      have h1' := addr_add8 (base := dst + 8 * idx) (by omega)
      have heq : dst + 8 * idx + 8 = dst + 8 * (9 - (rem + 1)) := by omega
      simpa only [heq] using h1'
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (dst + 72) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, hx7]
    have hne : s2.getReg .x6 ≠ s2.getReg .x7 := by
      rw [hs2_x6, hs2_x7]; apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have h3 := step_BNE_taken (regions := regions) (s := s2) (target := 484) (by decide) (by decide) rfl decode_486 (by decide) hne
    set s3 := s2.setPC (pcAddr 484)
    have hs3_ra : s3.getReg .x1 = pcAddr retIdx := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, hra]
    have hs3_x5 : s3.getReg .x5 = fill := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, hx5]
    obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hlo_t, hhi_t⟩ :=
      bf64_loop_spec env hdst fill (rem + 1) (by omega) s3 retIdx hret rfl hs3_ra hs3_x5 hs2_x6 hs2_x7 (by omega)
    refine ⟨t, (((h1.trans h2).trans h3).trans hrec).weaken (by omega), hpc_t, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have hne6 : r ≠ .x6 := by intro h; subst h; exact hr (by decide)
      rw [hreg_t r hr]
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ hne6, getReg_setMem]
    · have hm := mem_write_in_slot (s := s) (dst := dst) (i := idx) (by omega) hidx (s.getReg .x5)
      intro a ha
      rw [hmem_t a ha]
      simp only [s3, s2, s1, getMem_setPC, getMem_setReg, haddr]; exact hm a ha
    · intro i hi
      rw [hlo_t i (by omega)]
      simp only [slotLimb, s3, s2, s1, getMem_setPC, getMem_setReg, haddr]
      apply getMem_setMem_ne; apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · intro i hi1 hi2
      by_cases hcur : i = idx
      · subst hcur
        rw [hlo_t idx (by omega)]
        simp only [slotLimb, s3, s2, s1, getMem_setPC, getMem_setReg, haddr, getMem_setMem_self, hx5]
      · exact hhi_t i (by omega) hi2

/-- Full specification of `bi_from_s64(dst, val)` (`PC = 384`, returns to `ra`):
    sets `slot[dst] = val.toInt` in `≤ 32` cycles, preserving all registers outside `ClobLeaf`
    and all memory outside `[dst, dst + 72)`. -/
theorem bi_from_s64_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {dst retIdx : Nat} {v : Word}
    (hdst : ValidSlot regions dst) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr PC_bi_from_s64)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = v) :
    ∃ t : State,
      RunsLe regions s t 32 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobLeaf s t ∧
      MemEqOutside dst (dst + 72) s t ∧
      readBigS t dst = v.toInt := by
  have hlt := hdst.base_lt env
  have hacc0 := hdst.limb_access env (i := 0) (by omega) true
  have haddr0 : s.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 dst := by
    rw [ha0]; exact addr_add_zero dst (by omega)
  have h0 := step_SD (regions := regions) (by decide) hpc decode_480
    (by rw [haddr0]; exact hacc0.2.1) (by rw [haddr0]; exact hacc0.2.2.1) (by rw [haddr0]; exact hacc0.2.2.2)
  set s1 := (s.setMem (s.getReg .x10 + signExtend12 0) (s.getReg .x11)).setPC (pcAddr 481)
  have h1 := step_SRAI (regions := regions) (s := s1) (by decide) rfl decode_481
  set s2 := (s1.setReg .x5 (BitVec.sshiftRight (s1.getReg .x11) 63)).setPC (pcAddr 482)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_482
  set s3 := (s2.setReg .x6 (s2.getReg .x10 + signExtend12 8)).setPC (pcAddr 483)
  have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_483
  set s4 := (s3.setReg .x7 (s3.getReg .x10 + signExtend12 72)).setPC (pcAddr 484)
  have hs4_ra : s4.getReg .x1 = pcAddr retIdx := by
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, hra]
  have hs4_x5 : s4.getReg .x5 = BitVec.sshiftRight v 63 := by
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, ha1]
  have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 (dst + 8 * (9 - 8)) := by
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, ha0]
    exact addr_add8 (base := dst) (by omega)
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (dst + 72) := by
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, ha0]
    exact addr_add72 (base := dst) (by omega)
  obtain ⟨t, hloop, hpc_t, hreg_t, hmem_t, hlo_t, hhi_t⟩ :=
    bf64_loop_spec env hdst (BitVec.sshiftRight v 63) 8 (by decide) s4 retIdx hret rfl hs4_ra hs4_x5 hs4_x6 hs4_x7 (by omega)
  refine ⟨t, ((((h0.trans h1).trans h2).trans h3).trans hloop).weaken (by omega), hpc_t, ?_, ?_, ?_⟩
  · intro r hr
    have hne5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    have hne6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    have hne7 : r ≠ .x7 := fun h => hr (by subst h; decide)
    rw [hreg_t r hr]
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ hne7,
      getReg_setReg_ne _ _ hne6, getReg_setReg_ne _ _ hne5, getReg_setMem]
  · have hm0 := mem_write_in_slot (s := s) (dst := dst) (i := 0) (by omega) (by omega) (s.getReg .x11)
    intro a ha
    rw [hmem_t a ha]
    simp only [s4, s3, s2, s1, getMem_setPC, getMem_setReg, haddr0]; exact hm0 a ha
  · have hlimb0 : slotLimb t dst 0 = v := by
      rw [hlo_t 0 (by omega)]
      simp only [slotLimb, s4, s3, s2, s1, getMem_setPC, getMem_setReg, haddr0, Nat.mul_zero, Nat.add_zero,
        getMem_setMem_self, ha1]
    have hfill := sshiftRight_63 v
    have hv_fit : Fits9 v.toInt := by
      have hge := BitVec.le_toInt (x := v)
      have hlt' := BitVec.toInt_lt (x := v)
      have hp : (2 : Int) ^ 63 ≤ (2 : Int) ^ 575 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact ⟨le_trans (neg_le_neg hp) hge, lt_of_lt_of_le hlt' hp⟩
    apply readBigS_of_emod hv_fit
    have hsum : readBigU t dst = v.toNat +
        (if v.toInt < 0 then 2 ^ 64 - 1 else 0) * (∑ i ∈ Finset.range 8, (2 ^ 64) ^ (i + 1)) := by
      unfold readBigU readBigNat
      rw [Finset.sum_range_succ', hlimb0, pow_zero, mul_one, Nat.add_comm]
      apply congrArg (v.toNat + ·)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi8 : i < 8 := Finset.mem_range.mp hi
      rw [hhi_t (i + 1) (by omega) (by omega), hfill]
      split
      · have hall : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
        rw [hall]
      · simp
    have hgeom_gen : ∀ n : Nat, (2 ^ 64 - 1) * (∑ i ∈ Finset.range n, (2 ^ 64) ^ (i + 1)) + 2 ^ 64 = (2 ^ 64) ^ (n + 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, pow_succ (2 ^ 64) (n + 1)]
        have hstep : (2 ^ 64 - 1) * (2 ^ 64) ^ (n + 1) + (2 ^ 64) ^ (n + 1) = (2 ^ 64) ^ (n + 1) * 2 ^ 64 := by
          have : (2 ^ 64 - 1) * (2 ^ 64) ^ (n + 1) + (2 ^ 64) ^ (n + 1) = (2 ^ 64 - 1 + 1) * (2 ^ 64) ^ (n + 1) := by ring
          rw [this]; rw [show 2 ^ 64 - 1 + 1 = 2 ^ 64 by decide, Nat.mul_comm]
        omega
    have hgeom : (2 ^ 64 - 1) * (∑ i ∈ Finset.range 8, (2 ^ 64) ^ (i + 1)) = 2 ^ 576 - 2 ^ 64 := by
      have h9 := hgeom_gen 8
      have hp : (2 ^ 64 : Nat) ^ 9 = 2 ^ 576 := by rw [← pow_mul]
      rw [hp] at h9
      exact Nat.eq_sub_of_add_eq h9
    rw [hsum]
    have h575_le_576 : (2 : Int) ^ 575 ≤ (2 : Int) ^ 576 := pow_le_pow_right₀ (by norm_num) (Nat.le_succ 575)
    by_cases hneg : v.toInt < 0
    · rw [if_pos hneg, hgeom]
      have hvn : (v.toNat : Int) = v.toInt + (2 : Int) ^ 64 := word_toNat_eq_toInt_add_of_neg v hneg
      have heq : v.toInt % (2 : Int) ^ 576 = v.toInt + (2 : Int) ^ 576 := by
        have h1 : -(2 : Int) ^ 575 ≤ v.toInt := hv_fit.1
        have hsub : -(2 : Int) ^ 576 ≤ -(2 : Int) ^ 575 := neg_le_neg h575_le_576
        have hge : -(2 : Int) ^ 576 ≤ v.toInt := le_trans hsub h1
        generalize (2 : Int) ^ 576 = M at hge ⊢
        rw [← Int.add_emod_right v.toInt M, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [heq]
      have hcast : ((v.toNat + (2 ^ 576 - 2 ^ 64) : Nat) : Int) = (v.toNat : Int) + ((2 : Int) ^ 576 - (2 : Int) ^ 64) := by
        have h64le : 2 ^ 64 ≤ 2 ^ 576 := Nat.pow_le_pow_right (by decide) (by decide)
        rw [Nat.cast_add, Nat.cast_sub h64le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast, hvn]
      generalize (2 : Int) ^ 576 = M
      ring
    · rw [if_neg hneg, Nat.zero_mul, Nat.add_zero]
      have hvn : (v.toNat : Int) = v.toInt := word_toNat_eq_toInt_of_nonneg v hneg
      have h2 := hv_fit.2
      rw [hvn, Int.emod_eq_of_lt (not_lt.mp hneg) (lt_of_lt_of_le h2 h575_le_576)]

/-! ## 2. `bi_add` (PC 392..406): 123 cycles -/

private lemma add_limb_step (a b c : Word) (hc : c.toNat ≤ 1) :
    let t := a + b
    let c1 : Word := if BitVec.ult t a then 1 else 0
    let res := t + c
    let c2 : Word := if BitVec.ult res t then 1 else 0
    let cout := c2 ||| c1
    cout.toNat ≤ 1 ∧
    res.toNat + 2 ^ 64 * cout.toNat = a.toNat + b.toNat + c.toNat := by
  dsimp only
  have ⟨hc1, ht⟩ := sltu_carry a b
  have ⟨hc2, hres⟩ := sltu_carry (a + b) c
  have ha := a.isLt; have hb := b.isLt
  have hsum : a.toNat + b.toNat + c.toNat < 2 * 2 ^ 64 := by omega
  have hc1_le : (a.toNat + b.toNat) / 2 ^ 64 ≤ 1 := by omega
  have hcases : (a.toNat + b.toNat) / 2 ^ 64 = 0 ∨ (a.toNat + b.toNat) / 2 ^ 64 = 1 := by omega
  have h1val : ((if BitVec.ult (a + b) a then (1 : Word) else 0)).toNat = (a.toNat + b.toNat) / 2 ^ 64 := by
    rw [← hc1]; split <;> rfl
  have h2val : ((if BitVec.ult (a + b + c) (a + b) then (1 : Word) else 0)).toNat =
      ((a + b).toNat + c.toNat) / 2 ^ 64 := by
    rw [← hc2]; split <;> rfl
  -- Notice c1 and c2 cannot both be 1 because if c1 = 1 then (a+b).toNat ≤ 2^64 - 2 so (a+b).toNat + c.toNat < 2^64!
  by_cases hov1 : a.toNat + b.toNat < 2 ^ 64
  · have h1zero : (if BitVec.ult (a + b) a then (1 : Word) else 0) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [h1val]; exact Nat.div_eq_of_lt hov1
    rw [h1zero, BitVec.or_zero]
    rw [h2val, hres, ht, Nat.mod_eq_of_lt hov1]
    constructor <;> omega
  · have h1one : (if BitVec.ult (a + b) a then (1 : Word) else 0) = 1 := by
      apply BitVec.eq_of_toNat_eq; rw [h1val, show (1 : Word).toNat = 1 by rfl]; omega
    have h2zero : (if BitVec.ult (a + b + c) (a + b) then (1 : Word) else 0) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [h2val, ht, show (0#64 : Word).toNat = 0 by rfl]; omega
    rw [h1one, h2zero, BitVec.zero_or]
    have h1n : (1 : Word).toNat = 1 := rfl
    rw [h1n, hres, ht]
    constructor <;> omega

private lemma badd_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst a b idx : Nat} (hdst : ValidSlot regions dst) (ha : ValidSlot regions a) (hb : ValidSlot regions b)
    (hda : SlotAliasOrDisj dst a) (hdb : SlotAliasOrDisj dst b)
    (origA origB : Nat → Word) (hidx : idx < 9)
    (s : State) (retIdx cin : Nat)
    (hcin : cin ≤ 1)
    (hpc : s.pc = pcAddr 490)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 cin)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (dst + 8 * idx))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (a + 8 * idx))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (b + 8 * idx))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (dst + 72))
    (hA : ∀ i, idx ≤ i → i < 9 → slotLimb s a i = origA i)
    (hB : ∀ i, idx ≤ i → i < 9 → slotLimb s b i = origB i)
    (hinv : readBigNat s dst idx + cin * (2 ^ 64) ^ idx =
      (∑ i ∈ Finset.range idx, (origA i).toNat * (2 ^ 64) ^ i) +
      (∑ i ∈ Finset.range idx, (origB i).toNat * (2 ^ 64) ^ i)) :
    ∃ (s11 : State) (cout : Nat),
      RunsLe regions s s11 11 ∧
      s11.pc = pcAddr 501 ∧
      cout ≤ 1 ∧
      RegsEqOutside ClobLeaf s s11 ∧
      MemEqOutside dst (dst + 72) s s11 ∧
      s11.getReg .x1 = pcAddr retIdx ∧
      s11.getReg .x5 = BitVec.ofNat 64 cout ∧
      s11.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (idx + 1)) ∧
      s11.getReg .x11 = BitVec.ofNat 64 (a + 8 * (idx + 1)) ∧
      s11.getReg .x12 = BitVec.ofNat 64 (b + 8 * (idx + 1)) ∧
      s11.getReg .x13 = BitVec.ofNat 64 (dst + 72) ∧
      (∀ i, idx + 1 ≤ i → i < 9 → slotLimb s11 a i = origA i) ∧
      (∀ i, idx + 1 ≤ i → i < 9 → slotLimb s11 b i = origB i) ∧
      readBigNat s11 dst (idx + 1) + cout * (2 ^ 64) ^ (idx + 1) =
        (∑ i ∈ Finset.range (idx + 1), (origA i).toNat * (2 ^ 64) ^ i) +
        (∑ i ∈ Finset.range (idx + 1), (origB i).toNat * (2 ^ 64) ^ i) := by
  have hltD := hdst.base_lt env
  have hltA := ha.base_lt env
  have hltB := hb.base_lt env
  have haccA := ha.limb_access env hidx false
  have haccB := hb.limb_access env hidx false
  have haccD := hdst.limb_access env hidx true
  have haddrA : s.getReg .x11 + signExtend12 0 = BitVec.ofNat 64 (a + 8 * idx) := by
    rw [hx11]; exact addr_add_zero _ (by omega)
  have haddrB : s.getReg .x12 + signExtend12 0 = BitVec.ofNat 64 (b + 8 * idx) := by
    rw [hx12]; exact addr_add_zero _ (by omega)
  have haddrD : s.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * idx) := by
    rw [hx10]; exact addr_add_zero _ (by omega)
  -- Step through PC 394..404
  have h0 := step_LD (regions := regions) (by decide) hpc decode_490
    (by rw [haddrA]; exact haccA.2.1) (by rw [haddrA]; exact haccA.2.2.1) (by rw [haddrA]; exact haccA.2.2.2)
  set s1 := (s.setReg .x6 (s.getMem (s.getReg .x11 + signExtend12 0))).setPC (pcAddr 491)
  have hs1_addrB : s1.getReg .x12 + signExtend12 0 = BitVec.ofNat 64 (b + 8 * idx) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; exact haddrB
  have h1 := step_LD (regions := regions) (s := s1) (by decide) rfl decode_491
    (by rw [hs1_addrB]; exact haccB.2.1) (by rw [hs1_addrB]; exact haccB.2.2.1) (by rw [hs1_addrB]; exact haccB.2.2.2)
  set s2 := (s1.setReg .x7 (s1.getMem (s1.getReg .x12 + signExtend12 0))).setPC (pcAddr 492)
  have h2 := step_ADD (regions := regions) (s := s2) (by decide) rfl decode_492
  set s3 := (s2.setReg .x28 (s2.getReg .x6 + s2.getReg .x7)).setPC (pcAddr 493)
  have h3 := step_SLTU (regions := regions) (s := s3) (by decide) rfl decode_493
  set s4 := (s3.setReg .x6 (if BitVec.ult (s3.getReg .x28) (s3.getReg .x6) then 1 else 0)).setPC (pcAddr 494)
  have h4 := step_ADD (regions := regions) (s := s4) (by decide) rfl decode_494
  set s5 := (s4.setReg .x7 (s4.getReg .x28 + s4.getReg .x5)).setPC (pcAddr 495)
  have h5 := step_SLTU (regions := regions) (s := s5) (by decide) rfl decode_495
  set s6 := (s5.setReg .x5 (if BitVec.ult (s5.getReg .x7) (s5.getReg .x28) then 1 else 0)).setPC (pcAddr 496)
  have h6 := step_OR (regions := regions) (s := s6) (by decide) rfl decode_496
  set s7 := (s6.setReg .x5 (s6.getReg .x5 ||| s6.getReg .x6)).setPC (pcAddr 497)
  have hs7_addrD : s7.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * idx) := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; exact haddrD
  have h7 := step_SD (regions := regions) (s := s7) (by decide) rfl decode_497
    (by rw [hs7_addrD]; exact haccD.2.1) (by rw [hs7_addrD]; exact haccD.2.2.1) (by rw [hs7_addrD]; exact haccD.2.2.2)
  set s8 := (s7.setMem (s7.getReg .x10 + signExtend12 0) (s7.getReg .x7)).setPC (pcAddr 498)
  have h8 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_498
  set s9 := (s8.setReg .x10 (s8.getReg .x10 + signExtend12 8)).setPC (pcAddr 499)
  have h9 := step_ADDI (regions := regions) (s := s9) (by decide) rfl decode_499
  set s10 := (s9.setReg .x11 (s9.getReg .x11 + signExtend12 8)).setPC (pcAddr 500)
  have h10 := step_ADDI (regions := regions) (s := s10) (by decide) rfl decode_500
  set s11 := (s10.setReg .x12 (s10.getReg .x12 + signExtend12 8)).setPC (pcAddr 501)
  have hbody := ((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10)
  -- Evaluate values produced at s7/s11
  have hvA : s1.getReg .x6 = origA idx := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrA]
    exact hA idx le_rfl hidx
  have hvB : s2.getReg .x7 = origB idx := by
    simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [hs1_addrB]; simp only [s1, getMem_setPC, getMem_setReg]
    exact hB idx le_rfl hidx
  have hv28 : s3.getReg .x28 = origA idx + origB idx := by
    simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvB]
    simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvA]
  have hv6 : s4.getReg .x6 = if BitVec.ult (origA idx + origB idx) (origA idx) then 1 else 0 := by
    simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv28]
    simp only [s3, s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvA]
  have hv7 : s5.getReg .x7 = origA idx + origB idx + BitVec.ofNat 64 cin := by
    simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have h5_28 : s4.getReg .x28 = origA idx + origB idx := by
      simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv28]
    have h5_5 : s4.getReg .x5 = BitVec.ofNat 64 cin := by
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx5]
    rw [h5_28, h5_5]
  have hv5 : s7.getReg .x5 =
      (if BitVec.ult (origA idx + origB idx + BitVec.ofNat 64 cin) (origA idx + origB idx) then 1 else 0) |||
      (if BitVec.ult (origA idx + origB idx) (origA idx) then 1 else 0) := by
    simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have h6_6 : s6.getReg .x6 = if BitVec.ult (origA idx + origB idx) (origA idx) then 1 else 0 := by
      simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv6]
    have h6_5 : s6.getReg .x5 = if BitVec.ult (origA idx + origB idx + BitVec.ofNat 64 cin) (origA idx + origB idx) then 1 else 0 := by
      simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv7]
      simp only [s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv28]
    rw [h6_5, h6_6]
  have hs7_x7 : s7.getReg .x7 = origA idx + origB idx + BitVec.ofNat 64 cin := by
    simp only [s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv7]
  have hcin_nat : (BitVec.ofNat 64 cin).toNat = cin := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ⟨hcout_le, hstep_eq⟩ := add_limb_step (origA idx) (origB idx) (BitVec.ofNat 64 cin) (by omega)
  rw [hcin_nat] at hstep_eq
  set cout := (s7.getReg .x5).toNat
  have hcout_eq : s7.getReg .x5 = BitVec.ofNat 64 cout := by
    simp only [cout, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcout_le' : cout ≤ 1 := by simpa [cout, hv5] using hcout_le
  -- Memory & register facts at s11
  have hmem_s11 : MemEqOutside dst (dst + 72) s s11 := by
    have hm := mem_write_in_slot (s := s) (dst := dst) (i := idx) (by omega) hidx (s7.getReg .x7)
    intro addr haddr_out
    simp only [s11, s10, s9, s8, getMem_setPC, getMem_setReg, hs7_addrD]
    have hne : addr ≠ BitVec.ofNat 64 (dst + 8 * idx) := by
      apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [getMem_setMem_ne _ _ hne]
    simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hreg_s11 : RegsEqOutside ClobLeaf s s11 := by
    intro r hr
    have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    have h7 : r ≠ .x7 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
    have h28 : r ≠ .x28 := fun h => hr (by subst h; decide)
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10,
      getReg_setReg_ne _ _ h5, getReg_setReg_ne _ _ h7, getReg_setReg_ne _ _ h6,
      getReg_setReg_ne _ _ h28]
  have hs11_x10 : s11.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (idx + 1)) := by
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx10]
    have := addr_add8 (base := dst + 8 * idx) (by omega)
    simpa [show dst + 8 * idx + 8 = dst + 8 * (idx + 1) by omega] using this
  have hs11_x11 : s11.getReg .x11 = BitVec.ofNat 64 (a + 8 * (idx + 1)) := by
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx11]
    have := addr_add8 (base := a + 8 * idx) (by omega)
    simpa [show a + 8 * idx + 8 = a + 8 * (idx + 1) by omega] using this
  have hs11_x12 : s11.getReg .x12 = BitVec.ofNat 64 (b + 8 * (idx + 1)) := by
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx12]
    have := addr_add8 (base := b + 8 * idx) (by omega)
    simpa [show b + 8 * idx + 8 = b + 8 * (idx + 1) by omega] using this
  have hs11_x13 : s11.getReg .x13 = BitVec.ofNat 64 (dst + 72) := by
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx13]
  have hs11_x5 : s11.getReg .x5 = BitVec.ofNat 64 cout := by
    simp only [s11, s10, s9, s8, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hcout_eq]
  have hs11_ra : s11.getReg .x1 = pcAddr retIdx := by
    rw [hreg_s11 .x1 (by decide), hra]
  -- Updated partial sum invariant
  have hlimb_idx : slotLimb s11 dst idx = origA idx + origB idx + BitVec.ofNat 64 cin := by
    simp only [slotLimb, s11, s10, s9, s8, getMem_setPC, getMem_setReg, hs7_addrD, getMem_setMem_self, hs7_x7]
  have hlimb_prev : ∀ j < idx, slotLimb s11 dst j = slotLimb s dst j := by
    intro j hj
    simp only [slotLimb, s11, s10, s9, s8, getMem_setPC, getMem_setReg, hs7_addrD]
    rw [getMem_setMem_ne _ _ (by
      apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hinv_next : readBigNat s11 dst (idx + 1) + cout * (2 ^ 64) ^ (idx + 1) =
      (∑ i ∈ Finset.range (idx + 1), (origA i).toNat * (2 ^ 64) ^ i) +
      (∑ i ∈ Finset.range (idx + 1), (origB i).toNat * (2 ^ 64) ^ i) := by
    have hprev_sum : readBigNat s11 dst idx = readBigNat s dst idx := by
      unfold readBigNat
      exact Finset.sum_congr rfl fun j hj => by rw [hlimb_prev j (Finset.mem_range.mp hj)]
    rw [readBigNat_succ, hprev_sum, hlimb_idx, Finset.sum_range_succ, Finset.sum_range_succ, pow_succ' (2 ^ 64) idx]
    have hmul : (origA idx + origB idx + BitVec.ofNat 64 cin).toNat * (2 ^ 64) ^ idx +
        cout * (2 ^ 64 * (2 ^ 64) ^ idx) =
        ((origA idx + origB idx + BitVec.ofNat 64 cin).toNat + 2 ^ 64 * cout) * (2 ^ 64) ^ idx := by ring
    have hstep' : (origA idx + origB idx + BitVec.ofNat 64 cin).toNat + 2 ^ 64 * cout =
        (origA idx).toNat + (origB idx).toNat + cin := by
      simpa [cout, hv5] using hstep_eq
    rw [add_assoc, hmul, hstep']
    have : ((origA idx).toNat + (origB idx).toNat + cin) * (2 ^ 64) ^ idx =
        (origA idx).toNat * (2 ^ 64) ^ idx + (origB idx).toNat * (2 ^ 64) ^ idx + cin * (2 ^ 64) ^ idx := by ring
    omega
  have hA_next : ∀ i, idx + 1 ≤ i → i < 9 → slotLimb s11 a i = origA i := by
    intro i hi1 hi2
    have hne_addr : BitVec.ofNat 64 (a + 8 * i) ≠ BitVec.ofNat 64 (dst + 8 * idx) := by
      apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rcases hda with rfl | hdisj | hdisj <;> omega
    simp only [slotLimb, s11, s10, s9, s8, getMem_setPC, getMem_setReg, hs7_addrD]
    rw [getMem_setMem_ne _ _ hne_addr]
    simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    exact hA i (by omega) hi2
  have hB_next : ∀ i, idx + 1 ≤ i → i < 9 → slotLimb s11 b i = origB i := by
    intro i hi1 hi2
    have hne_addr : BitVec.ofNat 64 (b + 8 * i) ≠ BitVec.ofNat 64 (dst + 8 * idx) := by
      apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rcases hdb with rfl | hdisj | hdisj <;> omega
    simp only [slotLimb, s11, s10, s9, s8, getMem_setPC, getMem_setReg, hs7_addrD]
    rw [getMem_setMem_ne _ _ hne_addr]
    simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    exact hB i (by omega) hi2
  exact ⟨s11, cout, hbody.weaken (by decide), rfl, hcout_le', hreg_s11, hmem_s11,
    hs11_ra, hs11_x5, hs11_x10, hs11_x11, hs11_x12, hs11_x13, hA_next, hB_next, hinv_next⟩


private lemma badd_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst a b : Nat} (hdst : ValidSlot regions dst) (ha : ValidSlot regions a) (hb : ValidSlot regions b)
    (hda : SlotAliasOrDisj dst a) (hdb : SlotAliasOrDisj dst b)
    (origA origB : Nat → Word) :
    ∀ (rem : Nat), rem ≤ 9 → ∀ (s : State) (retIdx : Nat) (cin : Nat),
      retIdx < 2 ^ 40 →
      rem > 0 →
      cin ≤ 1 →
      s.pc = pcAddr 490 →
      s.getReg .x1 = pcAddr retIdx →
      s.getReg .x5 = BitVec.ofNat 64 cin →
      s.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (9 - rem)) →
      s.getReg .x11 = BitVec.ofNat 64 (a + 8 * (9 - rem)) →
      s.getReg .x12 = BitVec.ofNat 64 (b + 8 * (9 - rem)) →
      s.getReg .x13 = BitVec.ofNat 64 (dst + 72) →
      (∀ i, 9 - rem ≤ i → i < 9 → slotLimb s a i = origA i) →
      (∀ i, 9 - rem ≤ i → i < 9 → slotLimb s b i = origB i) →
      readBigNat s dst (9 - rem) + cin * (2 ^ 64) ^ (9 - rem) =
        (∑ i ∈ Finset.range (9 - rem), (origA i).toNat * (2 ^ 64) ^ i) +
        (∑ i ∈ Finset.range (9 - rem), (origB i).toNat * (2 ^ 64) ^ i) →
      ∃ t : State,
        RunsLe regions s t (12 * rem + 1) ∧
        t.pc = pcAddr retIdx ∧
        RegsEqOutside ClobLeaf s t ∧
        MemEqOutside dst (dst + 72) s t ∧
        readBigU t dst = ((∑ i ∈ Finset.range 9, (origA i).toNat * (2 ^ 64) ^ i) +
                          (∑ i ∈ Finset.range 9, (origB i).toNat * (2 ^ 64) ^ i)) % 2 ^ 576
  | 0, _, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, hle, s, retIdx, cin, hret, _, hcin, hpc, hra, hx5, hx10, hx11, hx12, hx13, hA, hB, hinv => by
    set idx := 9 - (rem + 1)
    have hidx : idx < 9 := by omega
    obtain ⟨s11, cout, hbody, hpc11, hcout_le, hreg11, hmem11, hra11, hx5_11, hx10_11, hx11_11, hx12_11, hx13_11,
            hA11, hB11, hinv11⟩ :=
      badd_step env hdst ha hb hda hdb origA origB hidx s retIdx cin hcin hpc hra hx5 hx10 hx11 hx12 hx13 hA hB hinv
    cases rem with
    | zero =>
      have hidx8 : idx = 8 := by omega
      have h10eq : s11.getReg .x10 = s11.getReg .x13 := by rw [hx10_11, hx13_11, hidx8]
      have hbr := step_BNE_notTaken (regions := regions) (s := s11) (by decide) hpc11 decode_501 h10eq
      set s12 := s11.setPC (pcAddr 502)
      have hret_step := step_JALR_ret (regions := regions) (s := s12) (by decide) hret rfl decode_502 hra11
      set t := s12.setPC (pcAddr retIdx)
      refine ⟨t, ((hbody.trans hbr).trans hret_step).weaken (by omega), rfl,
        hreg11.setPC_right.setPC_right, hmem11.setPC_right.setPC_right, ?_⟩
      have hmod : readBigU t dst = readBigNat s11 dst 9 := rfl
      rw [hmod]
      have h9 : idx + 1 = 9 := by omega
      have hp : (2 ^ 64 : Nat) ^ 9 = 2 ^ 576 := by rw [← pow_mul]
      rw [h9, hp] at hinv11
      have hlt576 : readBigNat s11 dst 9 < 2 ^ 576 := readBigU_lt s11 dst
      rw [← hinv11, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt576]
    | succ rem' =>
      have hltD := hdst.base_lt env
      have hne : s11.getReg .x10 ≠ s11.getReg .x13 := by
        rw [hx10_11, hx13_11]; apply word_ne_of_toNat_ne
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hbr := step_BNE_taken (regions := regions) (s := s11) (target := 490) (by decide) (by decide) hpc11 decode_501 (by decide) hne
      set s12 := s11.setPC (pcAddr 490)
      have hidx_eq : 9 - (rem' + 1) = idx + 1 := by omega
      obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
        badd_loop_spec env hdst ha hb hda hdb origA origB (rem' + 1) (by omega) s12 retIdx cout hret (by omega) hcout_le
          rfl hra11 hx5_11 (by rw [hidx_eq]; exact hx10_11) (by rw [hidx_eq]; exact hx11_11)
          (by rw [hidx_eq]; exact hx12_11) hx13_11
          (by rw [hidx_eq]; exact hA11) (by rw [hidx_eq]; exact hB11) (by rw [hidx_eq]; exact hinv11)
      refine ⟨t, ((hbody.trans hbr).trans hrec).weaken (by omega), hpc_t,
        hreg11.setPC_right.trans hreg_t, hmem11.setPC_right.trans hmem_t, hval_t⟩

/-- Full specification of `bi_add(dst, a, b)` (`PC = 392`, returns to `ra`):
    computes `(a + b) mod 2^576` in `≤ 123` cycles (safe for in-place `dst = a` or `dst = b`). -/
theorem bi_add_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {dst a b retIdx : Nat}
    (hdst : ValidSlot regions dst) (ha : ValidSlot regions a) (hb : ValidSlot regions b)
    (hda : SlotAliasOrDisj dst a) (hdb : SlotAliasOrDisj dst b) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr PC_bi_add)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 a)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 b) :
    ∃ t : State,
      RunsLe regions s t 123 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobLeaf s t ∧
      MemEqOutside dst (dst + 72) s t ∧
      readBigU t dst = (readBigU s a + readBigU s b) % 2 ^ 576 := by
  have hltD := hdst.base_lt env
  have h0 := step_ADDI (regions := regions) (by decide) hpc decode_488
  set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 0)).setPC (pcAddr 489)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_489
  set s2 := (s1.setReg .x13 (s1.getReg .x10 + signExtend12 72)).setPC (pcAddr 490)
  have hs2_ra : s2.getReg .x1 = pcAddr retIdx := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hra]
  have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 0 := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]
    decide
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (9 - 9)) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]; simp
  have hs2_x11 : s2.getReg .x11 = BitVec.ofNat 64 (a + 8 * (9 - 9)) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]; simp
  have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 (b + 8 * (9 - 9)) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2]; simp
  have hs2_x13 : s2.getReg .x13 = BitVec.ofNat 64 (dst + 72) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]
    exact addr_add72 (base := dst) (by omega)
  obtain ⟨t, hloop, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
    badd_loop_spec env hdst ha hb hda hdb (slotLimb s a) (slotLimb s b) 9 le_rfl s2 retIdx 0 hret (by decide) (by decide)
      rfl hs2_ra hs2_x5 hs2_x10 hs2_x11 hs2_x12 hs2_x13 (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by simp [readBigNat])
  refine ⟨t, ((h0.trans h1).trans hloop).weaken (by omega), hpc_t, ?_, hmem_t, hval_t⟩
  intro r hr
  have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
  have h13 : r ≠ .x13 := fun h => hr (by subst h; decide)
  rw [hreg_t r hr]
  simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h13, getReg_setReg_ne _ _ h5]

lemma bi_add_signed {s t : State} {dst a b : Nat}
    (hu : readBigU t dst = (readBigU s a + readBigU s b) % 2 ^ 576)
    (hfit : Fits9 (readBigS s a + readBigS s b)) :
    readBigS t dst = readBigS s a + readBigS s b := by
  apply readBigS_of_emod hfit
  rw [hu]
  have hmod : (readBigS s a + readBigS s b) % (2 : Int) ^ 576 =
      ((readBigU s a : Int) + (readBigU s b : Int)) % (2 : Int) ^ 576 := by
    rw [Int.add_emod, readBigS_emod, readBigS_emod]
  rw [hmod]
  push_cast; rfl

/-! ## 3. `bi_sub` (PC 407..421): 123 cycles -/

private lemma ult_sub_bin_equiv (w : Word) (bin : Nat) (hbin : bin ≤ 1) :
    BitVec.ult w (w - BitVec.ofNat 64 bin) = BitVec.ult w (BitVec.ofNat 64 bin) := by
  have hbin_nat : (BitVec.ofNat 64 bin).toNat = bin := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.ult, BitVec.toNat_sub, hbin_nat]
  have hw := w.isLt
  by_cases h0 : bin = 0
  · subst h0; rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hw]; simp
  · have h1 : bin = 1 := by omega
    subst h1
    by_cases hz : w.toNat = 0
    · rw [hz]; decide
    · have hm : (2 ^ 64 - 1 + w.toNat) % 2 ^ 64 = w.toNat - 1 := by omega
      rw [hm, decide_eq_false (by omega), decide_eq_false (by omega)]

private lemma sub_limb_step (a b bin : Word) (hbin : bin.toNat ≤ 1) :
    let t := a - b
    let b1 : Word := if BitVec.ult a b then 1 else 0
    let res := t - bin
    let b2 : Word := if BitVec.ult t bin then 1 else 0
    let bout := b2 ||| b1
    bout.toNat ≤ 1 ∧
    res.toNat + b.toNat + bin.toNat = a.toNat + 2 ^ 64 * bout.toNat := by
  dsimp only
  have ⟨hb1, ht⟩ := sltu_borrow a b
  have ⟨hb2, hres⟩ := sltu_borrow (a - b) bin
  have ha := a.isLt; have hb := b.isLt
  have h1val : ((if BitVec.ult a b then (1 : Word) else 0)).toNat = if a.toNat < b.toNat then 1 else 0 := by
    rw [← hb1]; split <;> rfl
  have h2val : ((if BitVec.ult (a - b) bin then (1 : Word) else 0)).toNat =
      if (a - b).toNat < bin.toNat then 1 else 0 := by
    rw [← hb2]; split <;> rfl
  by_cases hlt1 : a.toNat < b.toNat
  · have h1one : (if BitVec.ult a b then (1 : Word) else 0) = 1 := by
      apply BitVec.eq_of_toNat_eq; rw [h1val, if_pos hlt1]; rfl
    have ht_ge : 1 ≤ (a - b).toNat := by
      rw [if_pos hlt1] at ht; omega
    have h2zero : (if BitVec.ult (a - b) bin then (1 : Word) else 0) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [h2val, if_neg (by omega)]; rfl
    rw [h1one, h2zero, BitVec.zero_or]
    have h1n : (1 : Word).toNat = 1 := rfl
    rw [h1n]
    rw [if_pos hlt1] at ht
    rw [if_neg (by omega)] at hres
    constructor <;> omega
  · have h1zero : (if BitVec.ult a b then (1 : Word) else 0) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [h1val, if_neg hlt1]; rfl
    rw [h1zero, BitVec.or_zero, h2val]
    rw [if_neg hlt1] at ht
    by_cases hlt2 : (a - b).toNat < bin.toNat
    · rw [if_pos hlt2] at hres ⊢
      constructor <;> omega
    · rw [if_neg hlt2] at hres ⊢
      constructor <;> omega

private lemma bsub_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst a b n idx : Nat} (hdst : ValidSlot regions dst) (ha : ValidSlot regions a) (hb : ValidSlot regions b)
    (hda : SlotAliasOrDisj dst a) (hdb : SlotAliasOrDisj dst b)
    (origA origB : Nat → Word) (hn : n ≤ 9) (hidx : idx < n)
    (s : State) (retIdx bin : Nat)
    (hbin : bin ≤ 1)
    (hpc : s.pc = pcAddr 505)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 bin)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (dst + 8 * idx))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (a + 8 * idx))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (b + 8 * idx))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (dst + 8 * n))
    (hA : ∀ i, idx ≤ i → i < n → slotLimb s a i = origA i)
    (hB : ∀ i, idx ≤ i → i < n → slotLimb s b i = origB i)
    (hinv : readBigNat s dst idx + (∑ i ∈ Finset.range idx, (origB i).toNat * (2 ^ 64) ^ i) =
      (∑ i ∈ Finset.range idx, (origA i).toNat * (2 ^ 64) ^ i) + bin * (2 ^ 64) ^ idx) :
    ∃ (s11 : State) (bout : Nat),
      RunsLe regions s s11 11 ∧
      s11.pc = pcAddr 516 ∧
      bout ≤ 1 ∧
      RegsEqOutside ClobLeaf s s11 ∧
      MemEqOutside dst (dst + 8 * n) s s11 ∧
      s11.getReg .x1 = pcAddr retIdx ∧
      s11.getReg .x5 = BitVec.ofNat 64 bout ∧
      s11.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (idx + 1)) ∧
      s11.getReg .x11 = BitVec.ofNat 64 (a + 8 * (idx + 1)) ∧
      s11.getReg .x12 = BitVec.ofNat 64 (b + 8 * (idx + 1)) ∧
      s11.getReg .x13 = BitVec.ofNat 64 (dst + 8 * n) ∧
      (∀ i, idx + 1 ≤ i → i < n → slotLimb s11 a i = origA i) ∧
      (∀ i, idx + 1 ≤ i → i < n → slotLimb s11 b i = origB i) ∧
      readBigNat s11 dst (idx + 1) + (∑ i ∈ Finset.range (idx + 1), (origB i).toNat * (2 ^ 64) ^ i) =
        (∑ i ∈ Finset.range (idx + 1), (origA i).toNat * (2 ^ 64) ^ i) + bout * (2 ^ 64) ^ (idx + 1) := by
  have hltD := hdst.base_lt env
  have hidx9 : idx < 9 := by omega
  have hltA := ha.base_lt env
  have hltB := hb.base_lt env
  have haccA := ha.limb_access env hidx9 false
  have haccB := hb.limb_access env hidx9 false
  have haccD := hdst.limb_access env hidx9 true
  have haddrA : s.getReg .x11 + signExtend12 0 = BitVec.ofNat 64 (a + 8 * idx) := by
    rw [hx11]; exact addr_add_zero _ (by omega)
  have haddrB : s.getReg .x12 + signExtend12 0 = BitVec.ofNat 64 (b + 8 * idx) := by
    rw [hx12]; exact addr_add_zero _ (by omega)
  have haddrD : s.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * idx) := by
    rw [hx10]; exact addr_add_zero _ (by omega)
  have h0 := step_LD (regions := regions) (by decide) hpc decode_505
    (by rw [haddrA]; exact haccA.2.1) (by rw [haddrA]; exact haccA.2.2.1) (by rw [haddrA]; exact haccA.2.2.2)
  set s1 := (s.setReg .x6 (s.getMem (s.getReg .x11 + signExtend12 0))).setPC (pcAddr 506)
  have hs1_addrB : s1.getReg .x12 + signExtend12 0 = BitVec.ofNat 64 (b + 8 * idx) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; exact haddrB
  have h1 := step_LD (regions := regions) (s := s1) (by decide) rfl decode_506
    (by rw [hs1_addrB]; exact haccB.2.1) (by rw [hs1_addrB]; exact haccB.2.2.1) (by rw [hs1_addrB]; exact haccB.2.2.2)
  set s2 := (s1.setReg .x7 (s1.getMem (s1.getReg .x12 + signExtend12 0))).setPC (pcAddr 507)
  have h2 := step_SUB (regions := regions) (s := s2) (by decide) rfl decode_507
  set s3 := (s2.setReg .x28 (s2.getReg .x6 - s2.getReg .x7)).setPC (pcAddr 508)
  have h3 := step_SLTU (regions := regions) (s := s3) (by decide) rfl decode_508
  set s4 := (s3.setReg .x6 (if BitVec.ult (s3.getReg .x6) (s3.getReg .x7) then 1 else 0)).setPC (pcAddr 509)
  have h4 := step_SUB (regions := regions) (s := s4) (by decide) rfl decode_509
  set s5 := (s4.setReg .x7 (s4.getReg .x28 - s4.getReg .x5)).setPC (pcAddr 510)
  have h5 := step_SLTU (regions := regions) (s := s5) (by decide) rfl decode_510
  set s6 := (s5.setReg .x5 (if BitVec.ult (s5.getReg .x28) (s5.getReg .x7) then 1 else 0)).setPC (pcAddr 511)
  have h6 := step_OR (regions := regions) (s := s6) (by decide) rfl decode_511
  set s7 := (s6.setReg .x5 (s6.getReg .x5 ||| s6.getReg .x6)).setPC (pcAddr 512)
  have hs7_addrD : s7.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * idx) := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; exact haddrD
  have h7 := step_SD (regions := regions) (s := s7) (by decide) rfl decode_512
    (by rw [hs7_addrD]; exact haccD.2.1) (by rw [hs7_addrD]; exact haccD.2.2.1) (by rw [hs7_addrD]; exact haccD.2.2.2)
  set s8 := (s7.setMem (s7.getReg .x10 + signExtend12 0) (s7.getReg .x7)).setPC (pcAddr 513)
  have h8 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_513
  set s9 := (s8.setReg .x10 (s8.getReg .x10 + signExtend12 8)).setPC (pcAddr 514)
  have h9 := step_ADDI (regions := regions) (s := s9) (by decide) rfl decode_514
  set s10 := (s9.setReg .x11 (s9.getReg .x11 + signExtend12 8)).setPC (pcAddr 515)
  have h10 := step_ADDI (regions := regions) (s := s10) (by decide) rfl decode_515
  set s11 := (s10.setReg .x12 (s10.getReg .x12 + signExtend12 8)).setPC (pcAddr 516)
  have hbody := ((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10)
  have hvA : s1.getReg .x6 = origA idx := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrA]; exact hA idx le_rfl hidx
  have hvB : s2.getReg .x7 = origB idx := by
    simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [hs1_addrB]; simp only [s1, getMem_setPC, getMem_setReg]
    exact hB idx le_rfl hidx
  have hv28 : s3.getReg .x28 = origA idx - origB idx := by
    simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvB]
    simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvA]
  have hv6 : s4.getReg .x6 = if BitVec.ult (origA idx) (origB idx) then 1 else 0 := by
    simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    simp only [s3, s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvA, hvB]
  have hv7 : s5.getReg .x7 = origA idx - origB idx - BitVec.ofNat 64 bin := by
    simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have h5_28 : s4.getReg .x28 = origA idx - origB idx := by
      simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv28]
    have h5_5 : s4.getReg .x5 = BitVec.ofNat 64 bin := by
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx5]
    rw [h5_28, h5_5]
  -- NOTE: PC 414 does `SLTU x5 x28 x7` which tests `t < t - bin`, equivalent to `t < bin` since `bin ≤ 1`!
  have hult_sub_equiv := ult_sub_bin_equiv (origA idx - origB idx) bin hbin
  have hv5 : s7.getReg .x5 =
      (if BitVec.ult (origA idx - origB idx) (BitVec.ofNat 64 bin) then 1 else 0) |||
      (if BitVec.ult (origA idx) (origB idx) then 1 else 0) := by
    simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have h6_6 : s6.getReg .x6 = if BitVec.ult (origA idx) (origB idx) then 1 else 0 := by
      simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv6]
    have h6_5 : s6.getReg .x5 = if BitVec.ult (origA idx - origB idx) (BitVec.ofNat 64 bin) then 1 else 0 := by
      simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv7]
      simp only [s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv28, hult_sub_equiv]
    rw [h6_5, h6_6]
  have hs7_x7 : s7.getReg .x7 = origA idx - origB idx - BitVec.ofNat 64 bin := by
    simp only [s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv7]
  have hbin_nat : (BitVec.ofNat 64 bin).toNat = bin := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ⟨hbout_le, hstep_eq⟩ := sub_limb_step (origA idx) (origB idx) (BitVec.ofNat 64 bin) (by omega)
  rw [hbin_nat] at hstep_eq
  set bout := (s7.getReg .x5).toNat
  have hbout_eq : s7.getReg .x5 = BitVec.ofNat 64 bout := by
    simp only [bout, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbout_le' : bout ≤ 1 := by simpa [bout, hv5] using hbout_le
  have hmem_s11 : MemEqOutside dst (dst + 8 * n) s s11 := by
    intro addr haddr_out
    simp only [s11, s10, s9, s8, getMem_setPC, getMem_setReg, hs7_addrD]
    have hne : addr ≠ BitVec.ofNat 64 (dst + 8 * idx) := by
      apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [getMem_setMem_ne _ _ hne]
    simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hreg_s11 : RegsEqOutside ClobLeaf s s11 := by
    intro r hr
    have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    have h7 : r ≠ .x7 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
    have h28 : r ≠ .x28 := fun h => hr (by subst h; decide)
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_ne _ _ h12, getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10,
      getReg_setReg_ne _ _ h5, getReg_setReg_ne _ _ h7, getReg_setReg_ne _ _ h6,
      getReg_setReg_ne _ _ h28]
  have hs11_x10 : s11.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (idx + 1)) := by
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx10]
    have := addr_add8 (base := dst + 8 * idx) (by omega)
    simpa [show dst + 8 * idx + 8 = dst + 8 * (idx + 1) by omega] using this
  have hs11_x11 : s11.getReg .x11 = BitVec.ofNat 64 (a + 8 * (idx + 1)) := by
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx11]
    have := addr_add8 (base := a + 8 * idx) (by omega)
    simpa [show a + 8 * idx + 8 = a + 8 * (idx + 1) by omega] using this
  have hs11_x12 : s11.getReg .x12 = BitVec.ofNat 64 (b + 8 * (idx + 1)) := by
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx12]
    have := addr_add8 (base := b + 8 * idx) (by omega)
    simpa [show b + 8 * idx + 8 = b + 8 * (idx + 1) by omega] using this
  have hs11_x13 : s11.getReg .x13 = BitVec.ofNat 64 (dst + 8 * n) := by
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx13]
  have hs11_x5 : s11.getReg .x5 = BitVec.ofNat 64 bout := by
    simp only [s11, s10, s9, s8, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hbout_eq]
  have hs11_ra : s11.getReg .x1 = pcAddr retIdx := by
    rw [hreg_s11 .x1 (by decide), hra]
  have hlimb_idx : slotLimb s11 dst idx = origA idx - origB idx - BitVec.ofNat 64 bin := by
    simp only [slotLimb, s11, s10, s9, s8, getMem_setPC, getMem_setReg, hs7_addrD, getMem_setMem_self, hs7_x7]
  have hlimb_prev : ∀ j < idx, slotLimb s11 dst j = slotLimb s dst j := by
    intro j hj
    simp only [slotLimb, s11, s10, s9, s8, getMem_setPC, getMem_setReg, hs7_addrD]
    rw [getMem_setMem_ne _ _ (by
      apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hinv_next : readBigNat s11 dst (idx + 1) +
      (∑ i ∈ Finset.range (idx + 1), (origB i).toNat * (2 ^ 64) ^ i) =
      (∑ i ∈ Finset.range (idx + 1), (origA i).toNat * (2 ^ 64) ^ i) + bout * (2 ^ 64) ^ (idx + 1) := by
    have hprev_sum : readBigNat s11 dst idx = readBigNat s dst idx := by
      unfold readBigNat
      exact Finset.sum_congr rfl fun j hj => by rw [hlimb_prev j (Finset.mem_range.mp hj)]
    rw [readBigNat_succ, hprev_sum, hlimb_idx, Finset.sum_range_succ, Finset.sum_range_succ, pow_succ' (2 ^ 64) idx]
    have hstep' : (origA idx - origB idx - BitVec.ofNat 64 bin).toNat + (origB idx).toNat + bin =
        (origA idx).toNat + 2 ^ 64 * bout := by
      simpa [bout, hv5] using hstep_eq
    have hmul := congrArg (· * (2 ^ 64) ^ idx) hstep'
    have h1' : ((origA idx - origB idx - BitVec.ofNat 64 bin).toNat + (origB idx).toNat + bin) * (2 ^ 64) ^ idx =
        (origA idx - origB idx - BitVec.ofNat 64 bin).toNat * (2 ^ 64) ^ idx +
        (origB idx).toNat * (2 ^ 64) ^ idx + bin * (2 ^ 64) ^ idx := by ring
    have h2' : ((origA idx).toNat + 2 ^ 64 * bout) * (2 ^ 64) ^ idx =
        (origA idx).toNat * (2 ^ 64) ^ idx + bout * (2 ^ 64 * (2 ^ 64) ^ idx) := by ring
    rw [h1', h2'] at hmul; omega
  have hA_next : ∀ i, idx + 1 ≤ i → i < n → slotLimb s11 a i = origA i := by
    intro i hi1 hi2
    have hne_addr : BitVec.ofNat 64 (a + 8 * i) ≠ BitVec.ofNat 64 (dst + 8 * idx) := by
      apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rcases hda with rfl | hdisj | hdisj <;> omega
    simp only [slotLimb, s11, s10, s9, s8, getMem_setPC, getMem_setReg, hs7_addrD]
    rw [getMem_setMem_ne _ _ hne_addr]
    simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    exact hA i (by omega) hi2
  have hB_next : ∀ i, idx + 1 ≤ i → i < n → slotLimb s11 b i = origB i := by
    intro i hi1 hi2
    have hne_addr : BitVec.ofNat 64 (b + 8 * i) ≠ BitVec.ofNat 64 (dst + 8 * idx) := by
      apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rcases hdb with rfl | hdisj | hdisj <;> omega
    simp only [slotLimb, s11, s10, s9, s8, getMem_setPC, getMem_setReg, hs7_addrD]
    rw [getMem_setMem_ne _ _ hne_addr]
    simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    exact hB i (by omega) hi2
  exact ⟨s11, bout, hbody.weaken (by decide), rfl, hbout_le', hreg_s11, hmem_s11,
    hs11_ra, hs11_x5, hs11_x10, hs11_x11, hs11_x12, hs11_x13, hA_next, hB_next, hinv_next⟩


private lemma bsub_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst a b n : Nat} (hdst : ValidSlot regions dst) (ha : ValidSlot regions a) (hb : ValidSlot regions b)
    (hda : SlotAliasOrDisj dst a) (hdb : SlotAliasOrDisj dst b)
    (origA origB : Nat → Word) (hn : n ≤ 9) :
    ∀ (rem : Nat), rem ≤ n → ∀ (s : State) (retIdx : Nat) (bin : Nat),
      retIdx < 2 ^ 40 →
      rem > 0 →
      bin ≤ 1 →
      s.pc = pcAddr 505 →
      s.getReg .x1 = pcAddr retIdx →
      s.getReg .x5 = BitVec.ofNat 64 bin →
      s.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (n - rem)) →
      s.getReg .x11 = BitVec.ofNat 64 (a + 8 * (n - rem)) →
      s.getReg .x12 = BitVec.ofNat 64 (b + 8 * (n - rem)) →
      s.getReg .x13 = BitVec.ofNat 64 (dst + 8 * n) →
      (∀ i, n - rem ≤ i → i < n → slotLimb s a i = origA i) →
      (∀ i, n - rem ≤ i → i < n → slotLimb s b i = origB i) →
      readBigNat s dst (n - rem) + (∑ i ∈ Finset.range (n - rem), (origB i).toNat * (2 ^ 64) ^ i) =
        (∑ i ∈ Finset.range (n - rem), (origA i).toNat * (2 ^ 64) ^ i) + bin * (2 ^ 64) ^ (n - rem) →
      ∃ t : State,
        RunsLe regions s t (12 * rem + 1) ∧
        t.pc = pcAddr retIdx ∧
        RegsEqOutside ClobLeaf s t ∧
        MemEqOutside dst (dst + 8 * n) s t ∧
        readBigNat t dst n = ((2 ^ 64) ^ n + (∑ i ∈ Finset.range n, (origA i).toNat * (2 ^ 64) ^ i) -
                          (∑ i ∈ Finset.range n, (origB i).toNat * (2 ^ 64) ^ i)) % (2 ^ 64) ^ n
  | 0, _, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, hle, s, retIdx, bin, hret, _, hbin, hpc, hra, hx5, hx10, hx11, hx12, hx13, hA, hB, hinv => by
    set idx := n - (rem + 1)
    have hidx : idx < n := by omega
    obtain ⟨s11, bout, hbody, hpc11, hbout_le, hreg11, hmem11, hra11, hx5_11, hx10_11, hx11_11, hx12_11, hx13_11,
            hA11, hB11, hinv11⟩ :=
      bsub_step env hdst ha hb hda hdb origA origB hn hidx s retIdx bin hbin hpc hra hx5 hx10 hx11 hx12 hx13 hA hB hinv
    cases rem with
    | zero =>
      have hidx_end : idx + 1 = n := by omega
      have h10eq : s11.getReg .x10 = s11.getReg .x13 := by rw [hx10_11, hx13_11, hidx_end]
      have hbr := step_BNE_notTaken (regions := regions) (s := s11) (by decide) hpc11 decode_516 h10eq
      set s12 := s11.setPC (pcAddr 517)
      have hret_step := step_JALR_ret (regions := regions) (s := s12) (by decide) hret rfl decode_517 hra11
      set t := s12.setPC (pcAddr retIdx)
      refine ⟨t, ((hbody.trans hbr).trans hret_step).weaken (by omega), rfl,
        hreg11.setPC_right.setPC_right, hmem11.setPC_right.setPC_right, ?_⟩
      have hmod : readBigNat t dst n = readBigNat s11 dst n := rfl
      rw [hmod]
      rw [hidx_end] at hinv11
      have hltn : readBigNat s11 dst n < (2 ^ 64) ^ n := readBigNat_lt s11 dst n
      have hheq : (2 ^ 64) ^ n + (∑ i ∈ Finset.range n, (origA i).toNat * (2 ^ 64) ^ i) -
          (∑ i ∈ Finset.range n, (origB i).toNat * (2 ^ 64) ^ i) =
          readBigNat s11 dst n + (1 - bout) * (2 ^ 64) ^ n := by
        rcases (show bout = 0 ∨ bout = 1 by omega) with hbout0 | hbout1
        · rw [hbout0, Nat.zero_mul, Nat.add_zero] at hinv11
          rw [hbout0, Nat.sub_zero, Nat.one_mul]
          have hsum : readBigNat s11 dst n + (2 ^ 64) ^ n + (∑ i ∈ Finset.range n, (origB i).toNat * (2 ^ 64) ^ i) =
              (2 ^ 64) ^ n + (∑ i ∈ Finset.range n, (origA i).toNat * (2 ^ 64) ^ i) := by
            rw [← hinv11]; ring
          exact (Nat.eq_sub_of_add_eq hsum).symm
        · rw [hbout1, Nat.one_mul] at hinv11
          rw [hbout1, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
          have hsum : readBigNat s11 dst n + (∑ i ∈ Finset.range n, (origB i).toNat * (2 ^ 64) ^ i) =
              (2 ^ 64) ^ n + (∑ i ∈ Finset.range n, (origA i).toNat * (2 ^ 64) ^ i) := by
            rw [hinv11, Nat.add_comm]
          exact (Nat.eq_sub_of_add_eq hsum).symm
      rw [hheq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltn]
    | succ rem' =>
      have hltD := hdst.base_lt env
      have hne : s11.getReg .x10 ≠ s11.getReg .x13 := by
        rw [hx10_11, hx13_11]; apply word_ne_of_toNat_ne
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hbr := step_BNE_taken (regions := regions) (s := s11) (target := 505) (by decide) (by decide) hpc11 decode_516 (by decide) hne
      set s12 := s11.setPC (pcAddr 505)
      have hidx_eq : n - (rem' + 1) = idx + 1 := by omega
      obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
        bsub_loop_spec env hdst ha hb hda hdb origA origB hn (rem' + 1) (by omega) s12 retIdx bout hret (by omega) hbout_le
          rfl hra11 hx5_11 (by rw [hidx_eq]; exact hx10_11) (by rw [hidx_eq]; exact hx11_11)
          (by rw [hidx_eq]; exact hx12_11) hx13_11
          (by rw [hidx_eq]; exact hA11) (by rw [hidx_eq]; exact hB11) (by rw [hidx_eq]; exact hinv11)
      refine ⟨t, ((hbody.trans hbr).trans hrec).weaken (by omega), hpc_t,
        hreg11.setPC_right.trans hreg_t, hmem11.setPC_right.trans hmem_t, hval_t⟩

/-- Full specification of variable-limb `bi_sub_n(dst, a, b, 8*n)` (`PC = 503`, returns to `ra`):
    computes `((2^64)^n + a - b) mod (2^64)^n` in `≤ 12 * n + 3` cycles. -/
theorem bi_sub_n_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {dst a b n retIdx : Nat}
    (hdst : ValidSlot regions dst) (ha : ValidSlot regions a) (hb : ValidSlot regions b)
    (hda : SlotAliasOrDisj dst a) (hdb : SlotAliasOrDisj dst b)
    (hn1 : 1 ≤ n) (hn9 : n ≤ 9) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr PC_bi_sub_n)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 a)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 b)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (8 * n)) :
    ∃ t : State,
      RunsLe regions s t (12 * n + 3) ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobLeaf s t ∧
      MemEqOutside dst (dst + 8 * n) s t ∧
      readBigNat t dst n = ((2 ^ 64) ^ n + readBigNat s a n - readBigNat s b n) % (2 ^ 64) ^ n := by
  have hltD := hdst.base_lt env
  have h0 := step_ADDI (regions := regions) (by decide) hpc decode_503
  set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 0)).setPC (pcAddr 504)
  have h1 := step_ADD (regions := regions) (s := s1) (by decide) rfl decode_504
  set s2 := (s1.setReg .x13 (s1.getReg .x10 + s1.getReg .x13)).setPC (pcAddr 505)
  have hs2_ra : s2.getReg .x1 = pcAddr retIdx := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hra]
  have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 0 := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (n - n)) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]; simp
  have hs2_x11 : s2.getReg .x11 = BitVec.ofNat 64 (a + 8 * (n - n)) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]; simp
  have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 (b + 8 * (n - n)) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2]; simp
  have hs2_x13 : s2.getReg .x13 = BitVec.ofNat 64 (dst + 8 * n) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0, ha3]
    exact addr_add_nat (by omega)
  obtain ⟨t, hloop, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
    bsub_loop_spec env hdst ha hb hda hdb (slotLimb s a) (slotLimb s b) hn9 n le_rfl s2 retIdx 0 hret (by omega) (by decide)
      rfl hs2_ra hs2_x5 hs2_x10 hs2_x11 hs2_x12 hs2_x13 (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by simp [readBigNat])
  refine ⟨t, ((h0.trans h1).trans hloop).weaken (by omega), hpc_t, ?_, hmem_t, hval_t⟩
  intro r hr
  have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
  have h13 : r ≠ .x13 := fun h => hr (by subst h; decide)
  rw [hreg_t r hr]
  simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h13, getReg_setReg_ne _ _ h5]

/-- Full-width 9-limb specialization of `bi_sub_n(dst, a, b, 72)` (`≤ 111` cycles). -/
theorem bi_sub_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {dst a b retIdx : Nat}
    (hdst : ValidSlot regions dst) (ha : ValidSlot regions a) (hb : ValidSlot regions b)
    (hda : SlotAliasOrDisj dst a) (hdb : SlotAliasOrDisj dst b) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr PC_bi_sub_n)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 a)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 b)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 72) :
    ∃ t : State,
      RunsLe regions s t 111 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobLeaf s t ∧
      MemEqOutside dst (dst + 72) s t ∧
      readBigU t dst = (2 ^ 576 + readBigU s a - readBigU s b) % 2 ^ 576 := by
  obtain ⟨t, hr, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
    bi_sub_n_spec env hdst ha hb hda hdb (n := 9) (by decide) le_rfl hret hpc hra ha0 ha1 ha2 ha3
  have hp : (2 ^ 64 : Nat) ^ 9 = 2 ^ 576 := by rw [← pow_mul]
  rw [hp] at hval_t
  exact ⟨t, hr.weaken (by decide), hpc_t, hreg_t, hmem_t, hval_t⟩

lemma bi_sub_signed {s t : State} {dst a b : Nat}
    (hu : readBigU t dst = (2 ^ 576 + readBigU s a - readBigU s b) % 2 ^ 576)
    (hfit : Fits9 (readBigS s a - readBigS s b)) :
    readBigS t dst = readBigS s a - readBigS s b := by
  apply readBigS_of_emod hfit
  rw [hu]
  have hb_lt := readBigU_lt s b
  have hcast : (((2 ^ 576 + readBigU s a - readBigU s b) % 2 ^ 576 : Nat) : Int) =
      (((2 : Int) ^ 576 + (readBigU s a : Int) - (readBigU s b : Int)) % (2 : Int) ^ 576) := by
    have h1 : ((2 ^ 576 + readBigU s a - readBigU s b : Nat) : Int) =
        (2 : Int) ^ 576 + (readBigU s a : Int) - (readBigU s b : Int) := by omega
    rw [Int.natCast_emod, h1]; push_cast; rfl
  rw [hcast]
  have hmod : (readBigS s a - readBigS s b) % (2 : Int) ^ 576 =
      ((readBigU s a : Int) - (readBigU s b : Int)) % (2 : Int) ^ 576 := by
    rw [Int.sub_emod, readBigS_emod, readBigS_emod]
  rw [hmod]
  have : (2 : Int) ^ 576 + (readBigU s a : Int) - (readBigU s b : Int) =
      ((readBigU s a : Int) - (readBigU s b : Int)) + (2 : Int) ^ 576 := by ring
  rw [this, Int.add_emod_right]

/-! ## 4. `bi_neg` (PC 422..434): 103 cycles -/

private lemma bneg_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst a idx : Nat} (hdst : ValidSlot regions dst) (ha : ValidSlot regions a)
    (hda : SlotAliasOrDisj dst a) (origA : Nat → Word) (hidx : idx < 9)
    (s : State) (retIdx bin : Nat)
    (hbin : bin ≤ 1)
    (hpc : s.pc = pcAddr 520)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 bin)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (dst + 8 * idx))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (a + 8 * idx))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (dst + 72))
    (hA : ∀ i, idx ≤ i → i < 9 → slotLimb s a i = origA i)
    (hinv : readBigNat s dst idx + (∑ i ∈ Finset.range idx, (origA i).toNat * (2 ^ 64) ^ i) =
      bin * (2 ^ 64) ^ idx) :
    ∃ (s9 : State) (bout : Nat),
      RunsLe regions s s9 9 ∧
      s9.pc = pcAddr 529 ∧
      bout ≤ 1 ∧
      RegsEqOutside ClobLeaf s s9 ∧
      MemEqOutside dst (dst + 72) s s9 ∧
      s9.getReg .x1 = pcAddr retIdx ∧
      s9.getReg .x5 = BitVec.ofNat 64 bout ∧
      s9.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (idx + 1)) ∧
      s9.getReg .x11 = BitVec.ofNat 64 (a + 8 * (idx + 1)) ∧
      s9.getReg .x13 = BitVec.ofNat 64 (dst + 72) ∧
      (∀ i, idx + 1 ≤ i → i < 9 → slotLimb s9 a i = origA i) ∧
      readBigNat s9 dst (idx + 1) + (∑ i ∈ Finset.range (idx + 1), (origA i).toNat * (2 ^ 64) ^ i) =
        bout * (2 ^ 64) ^ (idx + 1) := by
  have hltD := hdst.base_lt env
  have hltA := ha.base_lt env
  have haccA := ha.limb_access env hidx false
  have haccD := hdst.limb_access env hidx true
  have haddrA : s.getReg .x11 + signExtend12 0 = BitVec.ofNat 64 (a + 8 * idx) := by
    rw [hx11]; exact addr_add_zero _ (by omega)
  have haddrD : s.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * idx) := by
    rw [hx10]; exact addr_add_zero _ (by omega)
  have h0 := step_LD (regions := regions) (by decide) hpc decode_520
    (by rw [haddrA]; exact haccA.2.1) (by rw [haddrA]; exact haccA.2.2.1) (by rw [haddrA]; exact haccA.2.2.2)
  set s1 := (s.setReg .x7 (s.getMem (s.getReg .x11 + signExtend12 0))).setPC (pcAddr 521)
  have h1 := step_SUB (regions := regions) (s := s1) (by decide) rfl decode_521
  set s2 := (s1.setReg .x28 (s1.getReg .x0 - s1.getReg .x7)).setPC (pcAddr 522)
  have h2 := step_SLTU (regions := regions) (s := s2) (by decide) rfl decode_522
  set s3 := (s2.setReg .x6 (if BitVec.ult (s2.getReg .x0) (s2.getReg .x7) then 1 else 0)).setPC (pcAddr 523)
  have h3 := step_SUB (regions := regions) (s := s3) (by decide) rfl decode_523
  set s4 := (s3.setReg .x7 (s3.getReg .x28 - s3.getReg .x5)).setPC (pcAddr 524)
  have h4 := step_SLTU (regions := regions) (s := s4) (by decide) rfl decode_524
  set s5 := (s4.setReg .x5 (if BitVec.ult (s4.getReg .x28) (s4.getReg .x7) then 1 else 0)).setPC (pcAddr 525)
  have h5 := step_OR (regions := regions) (s := s5) (by decide) rfl decode_525
  set s6 := (s5.setReg .x5 (s5.getReg .x5 ||| s5.getReg .x6)).setPC (pcAddr 526)
  have hs6_addrD : s6.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * idx) := by
    simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; exact haddrD
  have h6 := step_SD (regions := regions) (s := s6) (by decide) rfl decode_526
    (by rw [hs6_addrD]; exact haccD.2.1) (by rw [hs6_addrD]; exact haccD.2.2.1) (by rw [hs6_addrD]; exact haccD.2.2.2)
  set s7 := (s6.setMem (s6.getReg .x10 + signExtend12 0) (s6.getReg .x7)).setPC (pcAddr 527)
  have h7 := step_ADDI (regions := regions) (s := s7) (by decide) rfl decode_527
  set s8 := (s7.setReg .x10 (s7.getReg .x10 + signExtend12 8)).setPC (pcAddr 528)
  have h8 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_528
  set s9 := (s8.setReg .x11 (s8.getReg .x11 + signExtend12 8)).setPC (pcAddr 529)
  have hbody := ((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8)
  have hvA : s1.getReg .x7 = origA idx := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrA]; exact hA idx le_rfl hidx
  have hv28 : s2.getReg .x28 = (0 : Word) - origA idx := by
    simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0, hvA]
  have hv6 : s3.getReg .x6 = if BitVec.ult (0 : Word) (origA idx) then 1 else 0 := by
    simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]
    simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvA]
  have hv7 : s4.getReg .x7 = (0 : Word) - origA idx - BitVec.ofNat 64 bin := by
    simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have h4_28 : s3.getReg .x28 = (0 : Word) - origA idx := by
      simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv28]
    have h4_5 : s3.getReg .x5 = BitVec.ofNat 64 bin := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx5]
    rw [h4_28, h4_5]
  have hult_sub_equiv := ult_sub_bin_equiv ((0 : Word) - origA idx) bin hbin
  have hv5 : s6.getReg .x5 =
      (if BitVec.ult ((0 : Word) - origA idx) (BitVec.ofNat 64 bin) then 1 else 0) |||
      (if BitVec.ult (0 : Word) (origA idx) then 1 else 0) := by
    simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    have h5_6 : s5.getReg .x6 = if BitVec.ult (0 : Word) (origA idx) then 1 else 0 := by
      simp only [s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv6]
    have h5_5 : s5.getReg .x5 = if BitVec.ult ((0 : Word) - origA idx) (BitVec.ofNat 64 bin) then 1 else 0 := by
      simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv7]
      simp only [s4, s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv28, hult_sub_equiv]
    rw [h5_5, h5_6]
  have hs6_x7 : s6.getReg .x7 = (0 : Word) - origA idx - BitVec.ofNat 64 bin := by
    simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv7]
  have hbin_nat : (BitVec.ofNat 64 bin).toNat = bin := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ⟨hbout_le, hstep_eq⟩ := sub_limb_step (0 : Word) (origA idx) (BitVec.ofNat 64 bin) (by omega)
  rw [hbin_nat] at hstep_eq
  have h0n : (0 : Word).toNat = 0 := rfl
  rw [h0n, Nat.zero_add] at hstep_eq
  set bout := (s6.getReg .x5).toNat
  have hbout_eq : s6.getReg .x5 = BitVec.ofNat 64 bout := by
    simp only [bout, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbout_le' : bout ≤ 1 := by simpa [bout, hv5] using hbout_le
  have hmem_s9 : MemEqOutside dst (dst + 72) s s9 := by
    intro addr haddr_out
    simp only [s9, s8, s7, getMem_setPC, getMem_setReg, hs6_addrD]
    have hne : addr ≠ BitVec.ofNat 64 (dst + 8 * idx) := by
      apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [getMem_setMem_ne _ _ hne]
    simp only [s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hreg_s9 : RegsEqOutside ClobLeaf s s9 := by
    intro r hr
    have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    have h7 : r ≠ .x7 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h28 : r ≠ .x28 := fun h => hr (by subst h; decide)
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_ne _ _ h11, getReg_setReg_ne _ _ h10,
      getReg_setReg_ne _ _ h5, getReg_setReg_ne _ _ h7, getReg_setReg_ne _ _ h6,
      getReg_setReg_ne _ _ h28]
  have hs9_x10 : s9.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (idx + 1)) := by
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx10]
    have := addr_add8 (base := dst + 8 * idx) (by omega)
    simpa [show dst + 8 * idx + 8 = dst + 8 * (idx + 1) by omega] using this
  have hs9_x11 : s9.getReg .x11 = BitVec.ofNat 64 (a + 8 * (idx + 1)) := by
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx11]
    have := addr_add8 (base := a + 8 * idx) (by omega)
    simpa [show a + 8 * idx + 8 = a + 8 * (idx + 1) by omega] using this
  have hs9_x13 : s9.getReg .x13 = BitVec.ofNat 64 (dst + 72) := by
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx13]
  have hs9_x5 : s9.getReg .x5 = BitVec.ofNat 64 bout := by
    simp only [s9, s8, s7, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hbout_eq]
  have hs9_ra : s9.getReg .x1 = pcAddr retIdx := by
    rw [hreg_s9 .x1 (by decide), hra]
  have hlimb_idx : slotLimb s9 dst idx = (0 : Word) - origA idx - BitVec.ofNat 64 bin := by
    simp only [slotLimb, s9, s8, s7, getMem_setPC, getMem_setReg, hs6_addrD, getMem_setMem_self, hs6_x7]
  have hlimb_prev : ∀ j < idx, slotLimb s9 dst j = slotLimb s dst j := by
    intro j hj
    simp only [slotLimb, s9, s8, s7, getMem_setPC, getMem_setReg, hs6_addrD]
    rw [getMem_setMem_ne _ _ (by
      apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hinv_next : readBigNat s9 dst (idx + 1) +
      (∑ i ∈ Finset.range (idx + 1), (origA i).toNat * (2 ^ 64) ^ i) =
      bout * (2 ^ 64) ^ (idx + 1) := by
    have hprev_sum : readBigNat s9 dst idx = readBigNat s dst idx := by
      unfold readBigNat
      exact Finset.sum_congr rfl fun j hj => by rw [hlimb_prev j (Finset.mem_range.mp hj)]
    rw [readBigNat_succ, hprev_sum, hlimb_idx, Finset.sum_range_succ, pow_succ' (2 ^ 64) idx]
    have hstep' : ((0 : Word) - origA idx - BitVec.ofNat 64 bin).toNat + (origA idx).toNat + bin =
        2 ^ 64 * bout := by
      simpa [bout, hv5] using hstep_eq
    have hmul := congrArg (· * (2 ^ 64) ^ idx) hstep'
    have h1' : (((0 : Word) - origA idx - BitVec.ofNat 64 bin).toNat + (origA idx).toNat + bin) * (2 ^ 64) ^ idx =
        ((0 : Word) - origA idx - BitVec.ofNat 64 bin).toNat * (2 ^ 64) ^ idx +
        (origA idx).toNat * (2 ^ 64) ^ idx + bin * (2 ^ 64) ^ idx := by ring
    have h2' : (2 ^ 64 * bout) * (2 ^ 64) ^ idx = bout * (2 ^ 64 * (2 ^ 64) ^ idx) := by ring
    rw [h1', h2'] at hmul; omega
  have hA_next : ∀ i, idx + 1 ≤ i → i < 9 → slotLimb s9 a i = origA i := by
    intro i hi1 hi2
    have hne_addr : BitVec.ofNat 64 (a + 8 * i) ≠ BitVec.ofNat 64 (dst + 8 * idx) := by
      apply word_ne_of_toNat_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rcases hda with rfl | hdisj | hdisj <;> omega
    simp only [slotLimb, s9, s8, s7, getMem_setPC, getMem_setReg, hs6_addrD]
    rw [getMem_setMem_ne _ _ hne_addr]
    simp only [s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    exact hA i (by omega) hi2
  exact ⟨s9, bout, hbody.weaken (by decide), rfl, hbout_le', hreg_s9, hmem_s9,
    hs9_ra, hs9_x5, hs9_x10, hs9_x11, hs9_x13, hA_next, hinv_next⟩


private lemma bneg_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst a : Nat} (hdst : ValidSlot regions dst) (ha : ValidSlot regions a)
    (hda : SlotAliasOrDisj dst a) (origA : Nat → Word) :
    ∀ (rem : Nat), rem ≤ 9 → ∀ (s : State) (retIdx : Nat) (bin : Nat),
      retIdx < 2 ^ 40 →
      rem > 0 →
      bin ≤ 1 →
      s.pc = pcAddr 520 →
      s.getReg .x1 = pcAddr retIdx →
      s.getReg .x5 = BitVec.ofNat 64 bin →
      s.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (9 - rem)) →
      s.getReg .x11 = BitVec.ofNat 64 (a + 8 * (9 - rem)) →
      s.getReg .x13 = BitVec.ofNat 64 (dst + 72) →
      (∀ i, 9 - rem ≤ i → i < 9 → slotLimb s a i = origA i) →
      readBigNat s dst (9 - rem) + (∑ i ∈ Finset.range (9 - rem), (origA i).toNat * (2 ^ 64) ^ i) =
        bin * (2 ^ 64) ^ (9 - rem) →
      ∃ t : State,
        RunsLe regions s t (10 * rem + 1) ∧
        t.pc = pcAddr retIdx ∧
        RegsEqOutside ClobLeaf s t ∧
        MemEqOutside dst (dst + 72) s t ∧
        readBigU t dst = (2 ^ 576 - (∑ i ∈ Finset.range 9, (origA i).toNat * (2 ^ 64) ^ i)) % 2 ^ 576
  | 0, _, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, hle, s, retIdx, bin, hret, _, hbin, hpc, hra, hx5, hx10, hx11, hx13, hA, hinv => by
    set idx := 9 - (rem + 1)
    have hidx : idx < 9 := by omega
    obtain ⟨s9, bout, hbody, hpc9, hbout_le, hreg9, hmem9, hra9, hx5_9, hx10_9, hx11_9, hx13_9, hA9, hinv9⟩ :=
      bneg_step env hdst ha hda origA hidx s retIdx bin hbin hpc hra hx5 hx10 hx11 hx13 hA hinv
    cases rem with
    | zero =>
      have hidx8 : idx = 8 := by omega
      have h10eq : s9.getReg .x10 = s9.getReg .x13 := by rw [hx10_9, hx13_9, hidx8]
      have hbr := step_BNE_notTaken (regions := regions) (s := s9) (by decide) hpc9 decode_529 h10eq
      set s10 := s9.setPC (pcAddr 530)
      have hret_step := step_JALR_ret (regions := regions) (s := s10) (by decide) hret rfl decode_530 hra9
      set t := s10.setPC (pcAddr retIdx)
      refine ⟨t, ((hbody.trans hbr).trans hret_step).weaken (by omega), rfl,
        hreg9.setPC_right.setPC_right, hmem9.setPC_right.setPC_right, ?_⟩
      have hmod : readBigU t dst = readBigNat s9 dst 9 := rfl
      rw [hmod]
      have h9 : idx + 1 = 9 := by omega
      have hp : (2 ^ 64 : Nat) ^ 9 = 2 ^ 576 := by rw [← pow_mul]
      rw [h9, hp] at hinv9
      have hlt576 : readBigNat s9 dst 9 < 2 ^ 576 := readBigU_lt s9 dst
      rcases (show bout = 0 ∨ bout = 1 by omega) with hbout0 | hbout1
      · rw [hbout0, Nat.zero_mul] at hinv9
        have h0' := Nat.add_eq_zero.mp hinv9
        rw [h0'.1, h0'.2, Nat.sub_zero, Nat.mod_self]
      · rw [hbout1, Nat.one_mul] at hinv9
        have heq : 2 ^ 576 - (∑ i ∈ Finset.range 9, (origA i).toNat * (2 ^ 64) ^ i) = readBigNat s9 dst 9 :=
          (Nat.eq_sub_of_add_eq hinv9).symm
        rw [heq, Nat.mod_eq_of_lt hlt576]
    | succ rem' =>
      have hltD := hdst.base_lt env
      have hne : s9.getReg .x10 ≠ s9.getReg .x13 := by
        rw [hx10_9, hx13_9]; apply word_ne_of_toNat_ne
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hbr := step_BNE_taken (regions := regions) (s := s9) (target := 520) (by decide) (by decide) hpc9 decode_529 (by decide) hne
      set s10 := s9.setPC (pcAddr 520)
      have hidx_eq : 9 - (rem' + 1) = idx + 1 := by omega
      obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
        bneg_loop_spec env hdst ha hda origA (rem' + 1) (by omega) s10 retIdx bout hret (by omega) hbout_le
          rfl hra9 hx5_9 (by rw [hidx_eq]; exact hx10_9) (by rw [hidx_eq]; exact hx11_9)
          hx13_9 (by rw [hidx_eq]; exact hA9) (by rw [hidx_eq]; exact hinv9)
      refine ⟨t, ((hbody.trans hbr).trans hrec).weaken (by omega), hpc_t,
        hreg9.setPC_right.trans hreg_t, hmem9.setPC_right.trans hmem_t, hval_t⟩

/-- Full specification of `bi_neg(dst, a)` (`PC = 422`, returns to `ra`):
    computes `(2^576 - a) mod 2^576` in `≤ 103` cycles (safe for `dst = a`). -/
theorem bi_neg_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {dst a retIdx : Nat}
    (hdst : ValidSlot regions dst) (ha : ValidSlot regions a)
    (hda : SlotAliasOrDisj dst a) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr PC_bi_neg)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 a) :
    ∃ t : State,
      RunsLe regions s t 103 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobLeaf s t ∧
      MemEqOutside dst (dst + 72) s t ∧
      readBigU t dst = (2 ^ 576 - readBigU s a) % 2 ^ 576 := by
  have hltD := hdst.base_lt env
  have h0 := step_ADDI (regions := regions) (by decide) hpc decode_518
  set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 0)).setPC (pcAddr 519)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_519
  set s2 := (s1.setReg .x13 (s1.getReg .x10 + signExtend12 72)).setPC (pcAddr 520)
  have hs2_ra : s2.getReg .x1 = pcAddr retIdx := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hra]
  have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 0 := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]
    decide
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (9 - 9)) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]; simp
  have hs2_x11 : s2.getReg .x11 = BitVec.ofNat 64 (a + 8 * (9 - 9)) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]; simp
  have hs2_x13 : s2.getReg .x13 = BitVec.ofNat 64 (dst + 72) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]
    exact addr_add72 (base := dst) (by omega)
  obtain ⟨t, hloop, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
    bneg_loop_spec env hdst ha hda (slotLimb s a) 9 le_rfl s2 retIdx 0 hret (by decide) (by decide)
      rfl hs2_ra hs2_x5 hs2_x10 hs2_x11 hs2_x13 (fun _ _ _ => rfl) (by simp [readBigNat])
  refine ⟨t, ((h0.trans h1).trans hloop).weaken (by omega), hpc_t, ?_, hmem_t, hval_t⟩
  intro r hr
  have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
  have h13 : r ≠ .x13 := fun h => hr (by subst h; decide)
  rw [hreg_t r hr]
  simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h13, getReg_setReg_ne _ _ h5]

lemma bi_neg_signed {s t : State} {dst a : Nat}
    (hu : readBigU t dst = (2 ^ 576 - readBigU s a) % 2 ^ 576)
    (hfit : Fits9 (-readBigS s a)) :
    readBigS t dst = -readBigS s a := by
  apply readBigS_of_emod hfit
  rw [hu]
  have ha_lt := readBigU_lt s a
  have hcast : (((2 ^ 576 - readBigU s a) % 2 ^ 576 : Nat) : Int) =
      (((2 : Int) ^ 576 - (readBigU s a : Int)) % (2 : Int) ^ 576) := by
    have h1 : ((2 ^ 576 - readBigU s a : Nat) : Int) = (2 : Int) ^ 576 - (readBigU s a : Int) := by omega
    rw [Int.natCast_emod, h1]; push_cast; rfl
  rw [hcast]
  have hmod : (-readBigS s a) % (2 : Int) ^ 576 = (-(readBigU s a : Int)) % (2 : Int) ^ 576 := by
    have h1 : (-readBigS s a) = 0 - readBigS s a := by ring
    rw [h1, Int.sub_emod, readBigS_emod, Int.zero_emod, zero_sub]
  rw [hmod]
  have : (2 : Int) ^ 576 - (readBigU s a : Int) = -(readBigU s a : Int) + (2 : Int) ^ 576 := by ring
  rw [this, Int.add_emod_right]

/-! ## 5. `bi_shl1` (PC 435..444): 82 cycles -/

private lemma shl1_limb_step (w : Word) (bitIn : Nat) (hbit : bitIn ≤ 1) :
    let out := (w <<< 1) ||| BitVec.ofNat 64 bitIn
    let bitOut := w >>> 63
    bitOut.toNat ≤ 1 ∧
    out.toNat + 2 ^ 64 * bitOut.toNat = 2 * w.toNat + bitIn := by
  dsimp only
  have hw := w.isLt
  have hshl : (w <<< 1).toNat = (2 * w.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; ring_nf
  have hshr : (w >>> 63).toNat = w.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hbit_nat : (BitVec.ofNat 64 bitIn).toNat = bitIn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hor : ((w <<< 1) ||| BitVec.ofNat 64 bitIn).toNat = (w <<< 1).toNat + bitIn := by
    have heven : (w <<< 1).toNat % 2 = 0 := by rw [hshl]; omega
    by_cases h0 : bitIn = 0
    · subst h0; simp
    · have h1 : bitIn = 1 := by omega
      subst h1
      have hbv : (w <<< 1) ||| BitVec.ofNat 64 1 = (w <<< 1) + 1 := by
        apply BitVec.eq_of_toNat_eq
        have hlt2 : (w <<< 1).toNat + 1 < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, show (1 : Word).toNat = 1 by rfl, Nat.mod_eq_of_lt hlt2]
        have hnat_or : ((w <<< 1) ||| BitVec.ofNat 64 1).toNat = (w <<< 1).toNat ||| 1 := by
          rw [BitVec.toNat_or]; rfl
        rw [hnat_or]
        have heq_n : ∀ n : Nat, n % 2 = 0 → n ||| 1 = n + 1 := by
          intro n hn
          have : n = 2 * (n / 2) := by omega
          rw [this]
          apply Nat.eq_of_testBit_eq
          intro i
          cases i with
          | zero => simp [Nat.testBit_or, Nat.testBit_zero]
          | succ j =>
            rw [Nat.testBit_or]
            have h1j : Nat.testBit 1 (j + 1) = false := by
              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have : 2 ≤ 2 ^ (j + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := j); omega
              rw [Nat.div_eq_of_lt (by omega)]; rfl
            rw [h1j, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
            have hdiv : (2 * (n / 2) + 1) / 2 = (2 * (n / 2)) / 2 := by omega
            rw [hdiv]
        exact heq_n _ heven
      rw [hbv, BitVec.toNat_add, show (1 : Word).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
  rw [hor, hshl, hshr]
  constructor <;> omega

private lemma bshl_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst n : Nat} (hdst : ValidSlot regions dst) (orig : Nat → Word) (bit0 : Nat) (hb0 : bit0 ≤ 1)
    (hn : n ≤ 9) :
    ∀ (rem : Nat), rem ≤ n → ∀ (s : State) (retIdx : Nat) (cin : Nat),
      retIdx < 2 ^ 40 →
      rem > 0 →
      cin ≤ 1 →
      s.pc = pcAddr 532 →
      s.getReg .x1 = pcAddr retIdx →
      s.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (n - rem)) →
      s.getReg .x11 = BitVec.ofNat 64 cin →
      s.getReg .x13 = BitVec.ofNat 64 (dst + 8 * n) →
      (∀ i, n - rem ≤ i → i < n → slotLimb s dst i = orig i) →
      readBigNat s dst (n - rem) + cin * (2 ^ 64) ^ (n - rem) =
        2 * (∑ i ∈ Finset.range (n - rem), (orig i).toNat * (2 ^ 64) ^ i) + bit0 →
      ∃ (t : State) (cout : Nat),
        RunsLe regions s t (8 * rem + 1) ∧
        t.pc = pcAddr retIdx ∧
        cout ≤ 1 ∧
        t.getReg .x11 = BitVec.ofNat 64 cout ∧
        RegsEqOutside ClobLeaf s t ∧
        MemEqOutside dst (dst + 8 * n) s t ∧
        readBigNat t dst n + cout * (2 ^ 64) ^ n =
          2 * (∑ i ∈ Finset.range n, (orig i).toNat * (2 ^ 64) ^ i) + bit0
  | 0, _, _, _, _, _, hpos, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, hle, s, retIdx, cin, hret, _, hcin, hpc, hra, hx10, hx11, hx13, hO, hinv => by
    have hltD := hdst.base_lt env
    set idx := n - (rem + 1)
    have hidx : idx < n := by omega
    have hidx9 : idx < 9 := by omega
    have haccD_r := hdst.limb_access env hidx9 false
    have haccD_w := hdst.limb_access env hidx9 true
    have haddrD : s.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * idx) := by
      rw [hx10]; exact addr_add_zero _ (by omega)
    have h0 := step_LD (regions := regions) (by decide) hpc decode_532
      (by rw [haddrD]; exact haccD_r.2.1) (by rw [haddrD]; exact haccD_r.2.2.1) (by rw [haddrD]; exact haccD_r.2.2.2)
    set s1 := (s.setReg .x5 (s.getMem (s.getReg .x10 + signExtend12 0))).setPC (pcAddr 533)
    have h1 := step_SRLI (regions := regions) (s := s1) (by decide) rfl decode_533
    set s2 := (s1.setReg .x6 (s1.getReg .x5 >>> 63)).setPC (pcAddr 534)
    have h2 := step_SLLI (regions := regions) (s := s2) (by decide) rfl decode_534
    set s3 := (s2.setReg .x5 (s2.getReg .x5 <<< 1)).setPC (pcAddr 535)
    have h3 := step_OR (regions := regions) (s := s3) (by decide) rfl decode_535
    set s4 := (s3.setReg .x5 (s3.getReg .x5 ||| s3.getReg .x11)).setPC (pcAddr 536)
    have hs4_addrD : s4.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * idx) := by
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; exact haddrD
    have h4 := step_SD (regions := regions) (s := s4) (by decide) rfl decode_536
      (by rw [hs4_addrD]; exact haccD_w.2.1) (by rw [hs4_addrD]; exact haccD_w.2.2.1) (by rw [hs4_addrD]; exact haccD_w.2.2.2)
    set s5 := (s4.setMem (s4.getReg .x10 + signExtend12 0) (s4.getReg .x5)).setPC (pcAddr 537)
    have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_537
    set s6 := (s5.setReg .x11 (s5.getReg .x6 + signExtend12 0)).setPC (pcAddr 538)
    have h6 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_538
    set s7 := (s6.setReg .x10 (s6.getReg .x10 + signExtend12 8)).setPC (pcAddr 539)
    have hbody := ((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6)
    have hvW : s1.getReg .x5 = orig idx := by
      simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrD]; exact hO idx (by omega) hidx
    have hv6 : s2.getReg .x6 = orig idx >>> 63 := by
      simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvW]
    have hv5 : s4.getReg .x5 = (orig idx <<< 1) ||| BitVec.ofNat 64 cin := by
      simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      have h3_5 : s3.getReg .x5 = orig idx <<< 1 := by
        simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
        simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvW]
      have h3_11 : s3.getReg .x11 = BitVec.ofNat 64 cin := by
        simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx11]
      rw [h3_5, h3_11]
    have ⟨hcout_le, hstep_eq⟩ := shl1_limb_step (orig idx) cin hcin
    set cout := (orig idx >>> 63).toNat
    have hs7_x11 : s7.getReg .x11 = BitVec.ofNat 64 cout := by
      simp only [s7, s6, s5, s4, s3, getReg_setPC, getReg_setMem,
        getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hv6]
      have h0' : signExtend12 0 = (0#64 : Word) := by decide
      rw [h0', BitVec.add_zero]
      simp only [cout, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (idx + 1)) := by
      simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
        getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx10]
      have := addr_add8 (base := dst + 8 * idx) (by omega)
      simpa [show dst + 8 * idx + 8 = dst + 8 * (idx + 1) by omega] using this
    have hs7_x13 : s7.getReg .x13 = BitVec.ofNat 64 (dst + 8 * n) := by
      simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
        getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx13]
    have hmem_s7 : MemEqOutside dst (dst + 8 * n) s s7 := by
      intro addr haddr_out
      simp only [s7, s6, s5, getMem_setPC, getMem_setReg, hs4_addrD]
      have hne : addr ≠ BitVec.ofNat 64 (dst + 8 * idx) := by
        apply word_ne_of_toNat_ne
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [getMem_setMem_ne _ _ hne]
      simp only [s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    have hreg_s7 : RegsEqOutside ClobLeaf s s7 := by
      intro r hr
      have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
      have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
      simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
        getReg_setReg_ne _ _ h10, getReg_setReg_ne _ _ h11,
        getReg_setReg_ne _ _ h5, getReg_setReg_ne _ _ h6]
    have hs7_ra : s7.getReg .x1 = pcAddr retIdx := by rw [hreg_s7 .x1 (by decide), hra]
    have hlimb_idx : slotLimb s7 dst idx = (orig idx <<< 1) ||| BitVec.ofNat 64 cin := by
      simp only [slotLimb, s7, s6, s5, getMem_setPC, getMem_setReg, hs4_addrD, getMem_setMem_self, hv5]
    have hlimb_prev : ∀ j < idx, slotLimb s7 dst j = slotLimb s dst j := by
      intro j hj
      simp only [slotLimb, s7, s6, s5, getMem_setPC, getMem_setReg, hs4_addrD]
      rw [getMem_setMem_ne _ _ (by
        apply word_ne_of_toNat_ne
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
      simp only [s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    have hinv_next : readBigNat s7 dst (idx + 1) + cout * (2 ^ 64) ^ (idx + 1) =
        2 * (∑ i ∈ Finset.range (idx + 1), (orig i).toNat * (2 ^ 64) ^ i) + bit0 := by
      have hprev_sum : readBigNat s7 dst idx = readBigNat s dst idx := by
        unfold readBigNat
        exact Finset.sum_congr rfl fun j hj => by rw [hlimb_prev j (Finset.mem_range.mp hj)]
      rw [readBigNat_succ, hprev_sum, hlimb_idx, Finset.sum_range_succ, pow_succ' (2 ^ 64) idx]
      have hmul := congrArg (· * (2 ^ 64) ^ idx) hstep_eq
      have h1' : (((orig idx <<< 1) ||| BitVec.ofNat 64 cin).toNat + 2 ^ 64 * cout) * (2 ^ 64) ^ idx =
          ((orig idx <<< 1) ||| BitVec.ofNat 64 cin).toNat * (2 ^ 64) ^ idx + cout * (2 ^ 64 * (2 ^ 64) ^ idx) := by ring
      have h2' : (2 * (orig idx).toNat + cin) * (2 ^ 64) ^ idx =
          2 * ((orig idx).toNat * (2 ^ 64) ^ idx) + cin * (2 ^ 64) ^ idx := by ring
      rw [h1', h2'] at hmul; omega
    cases rem with
    | zero =>
      have hidx_end : idx + 1 = n := by omega
      have h10eq : s7.getReg .x10 = s7.getReg .x13 := by rw [hs7_x10, hs7_x13, hidx_end]
      have hbr := step_BNE_notTaken (regions := regions) (s := s7) (by decide) rfl decode_539 h10eq
      set s8 := s7.setPC (pcAddr 540)
      have hret_step := step_JALR_ret (regions := regions) (s := s8) (by decide) hret rfl decode_540 hs7_ra
      set t := s8.setPC (pcAddr retIdx)
      refine ⟨t, cout, ((hbody.trans hbr).trans hret_step).weaken (by omega), rfl, hcout_le, hs7_x11,
        hreg_s7.setPC_right.setPC_right, hmem_s7.setPC_right.setPC_right, ?_⟩
      have hmod : readBigNat t dst n = readBigNat s7 dst n := rfl
      rw [hmod, ← hidx_end]
      exact hinv_next
    | succ rem' =>
      have hne : s7.getReg .x10 ≠ s7.getReg .x13 := by
        rw [hs7_x10, hs7_x13]; apply word_ne_of_toNat_ne
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hbr := step_BNE_taken (regions := regions) (s := s7) (target := 532) (by decide) (by decide) rfl decode_539 (by decide) hne
      set s8 := s7.setPC (pcAddr 532)
      have hO_next : ∀ i, n - (rem' + 1) ≤ i → i < n → slotLimb s8 dst i = orig i := by
        intro i hi1 hi2
        have hne_addr : BitVec.ofNat 64 (dst + 8 * i) ≠ BitVec.ofNat 64 (dst + 8 * idx) := by
          apply word_ne_of_toNat_ne
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        simp only [slotLimb, s8, s7, s6, s5, getMem_setPC, getMem_setReg, hs4_addrD]
        rw [getMem_setMem_ne _ _ hne_addr]
        simp only [s4, s3, s2, s1, getMem_setPC, getMem_setReg]
        exact hO i (by omega) hi2
      have hidx_eq : n - (rem' + 1) = idx + 1 := by omega
      have hinv_s8 : readBigNat s8 dst (n - (rem' + 1)) + cout * (2 ^ 64) ^ (n - (rem' + 1)) =
          2 * (∑ i ∈ Finset.range (n - (rem' + 1)), (orig i).toNat * (2 ^ 64) ^ i) + bit0 := by
        rw [hidx_eq]; exact hinv_next
      obtain ⟨t, cout_t, hrec, hpc_t, hcout_t, hx11_t, hreg_t, hmem_t, hval_t⟩ :=
        bshl_loop_spec env hdst orig bit0 hb0 hn (rem' + 1) (by omega) s8 retIdx cout hret (by omega) hcout_le
          rfl hs7_ra (by rw [hidx_eq]; exact hs7_x10) hs7_x11 hs7_x13 hO_next hinv_s8
      refine ⟨t, cout_t, ((hbody.trans hbr).trans hrec).weaken (by omega), hpc_t, hcout_t, hx11_t,
        hreg_s7.setPC_right.trans hreg_t, hmem_s7.setPC_right.trans hmem_t, hval_t⟩

/-- Full specification of variable-limb `bi_shl1_n(dst, bitIn, 8*n)` (`PC = 531`, returns to `ra`):
    shifts `n` limbs left by 1 bit with carry-in `bitIn` and returns carry-out `cout ∈ {0, 1}` in `x11`,
    in `≤ 8 * n + 2` cycles. -/
theorem bi_shl1_n_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {dst bitIn n retIdx : Nat}
    (hdst : ValidSlot regions dst) (hbit : bitIn ≤ 1) (hn1 : 1 ≤ n) (hn9 : n ≤ 9) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr PC_bi_shl1_n)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 bitIn)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (8 * n)) :
    ∃ (t : State) (cout : Nat),
      RunsLe regions s t (8 * n + 2) ∧
      t.pc = pcAddr retIdx ∧
      cout ≤ 1 ∧
      t.getReg .x11 = BitVec.ofNat 64 cout ∧
      RegsEqOutside ClobLeaf s t ∧
      MemEqOutside dst (dst + 8 * n) s t ∧
      readBigNat t dst n + cout * (2 ^ 64) ^ n = 2 * readBigNat s dst n + bitIn := by
  have hltD := hdst.base_lt env
  have h0 := step_ADD (regions := regions) (by decide) hpc decode_531
  set s1 := (s.setReg .x13 (s.getReg .x10 + s.getReg .x12)).setPC (pcAddr 532)
  have hs1_ra : s1.getReg .x1 = pcAddr retIdx := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hra]
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 (dst + 8 * (n - n)) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]; simp
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 bitIn := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]
  have hs1_x13 : s1.getReg .x13 = BitVec.ofNat 64 (dst + 8 * n) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0, ha2]
    exact addr_add_nat (by omega)
  obtain ⟨t, cout, hloop, hpc_t, hcout, hx11_t, hreg_t, hmem_t, hval_t⟩ :=
    bshl_loop_spec env hdst (slotLimb s dst) bitIn hbit hn9 n le_rfl s1 retIdx bitIn hret (by omega) hbit
      rfl hs1_ra hs1_x10 hs1_x11 hs1_x13 (fun _ _ _ => rfl) (by simp [readBigNat])
  refine ⟨t, cout, (h0.trans hloop).weaken (by omega), hpc_t, hcout, hx11_t, ?_, hmem_t, hval_t⟩
  intro r hr
  have h13 : r ≠ .x13 := fun h => hr (by subst h; decide)
  rw [hreg_t r hr]
  simp only [s1, getReg_setPC, getReg_setReg_ne _ _ h13]

/-! ## 6. `bi_ult` (PC 445..457) and `bi_slt` (PC 458..463): ≤ 83 cycles -/

private lemma bult_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {a b : Nat} (ha : ValidSlot regions a) (hb : ValidSlot regions b) :
    ∀ (idx : Nat), idx < 9 → ∀ (s : State) (retIdx : Nat),
      retIdx < 2 ^ 40 →
      s.pc = pcAddr 542 →
      s.getReg .x1 = pcAddr retIdx →
      s.getReg .x10 = BitVec.ofNat 64 a →
      s.getReg .x11 = BitVec.ofNat 64 b →
      s.getReg .x5 = BitVec.ofNat 64 (8 * idx) →
      ∃ t : State,
        RunsLe regions s t (8 * (idx + 1) + 2) ∧
        t.pc = pcAddr retIdx ∧
        RegsEqOutside ClobLeaf s t ∧
        MemEq s t ∧
        t.getReg .x10 = if readBigNat s a (idx + 1) < readBigNat s b (idx + 1) then 1 else 0
  | idx, hidx, s, retIdx, hret, hpc, hra, ha0, ha1, hx5 => by
    have hltA := ha.base_lt env
    have hltB := hb.base_lt env
    have haccA := ha.limb_access env hidx false
    have haccB := hb.limb_access env hidx false
    have h0 := step_ADD (regions := regions) (by decide) hpc decode_542
    set s1 := (s.setReg .x6 (s.getReg .x10 + s.getReg .x5)).setPC (pcAddr 543)
    have h1 := step_ADD (regions := regions) (s := s1) (by decide) rfl decode_543
    set s2 := (s1.setReg .x7 (s1.getReg .x11 + s1.getReg .x5)).setPC (pcAddr 544)
    have hs2_addrA : s2.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (a + 8 * idx) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0, hx5]
      rw [addr_add_nat (by omega)]; exact addr_add_zero _ (by omega)
    have h2 := step_LD (regions := regions) (s := s2) (by decide) rfl decode_544
      (by rw [hs2_addrA]; exact haccA.2.1) (by rw [hs2_addrA]; exact haccA.2.2.1) (by rw [hs2_addrA]; exact haccA.2.2.2)
    set s3 := (s2.setReg .x6 (s2.getMem (s2.getReg .x6 + signExtend12 0))).setPC (pcAddr 545)
    have hs3_addrB : s3.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (b + 8 * idx) := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1, hx5]
      rw [addr_add_nat (by omega)]; exact addr_add_zero _ (by omega)
    have h3 := step_LD (regions := regions) (s := s3) (by decide) rfl decode_545
      (by rw [hs3_addrB]; exact haccB.2.1) (by rw [hs3_addrB]; exact haccB.2.2.1) (by rw [hs3_addrB]; exact haccB.2.2.2)
    set s4 := (s3.setReg .x7 (s3.getMem (s3.getReg .x7 + signExtend12 0))).setPC (pcAddr 546)
    have hpref := ((h0.trans h1).trans h2).trans h3
    have hs4_x6 : s4.getReg .x6 = slotLimb s a idx := by
      have h4_6 : s4.getReg .x6 = s3.getReg .x6 := by
        simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
      have h3_6 : s3.getReg .x6 = s2.getMem (s2.getReg .x6 + signExtend12 0) := by
        simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      rw [h4_6, h3_6, hs2_addrA]; simp only [s2, s1, getMem_setPC, getMem_setReg]; rfl
    have hs4_x7 : s4.getReg .x7 = slotLimb s b idx := by
      have h4_7 : s4.getReg .x7 = s3.getMem (s3.getReg .x7 + signExtend12 0) := by
        simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      rw [h4_7, hs3_addrB]; simp only [s3, s2, s1, getMem_setPC, getMem_setReg]; rfl
    have hreg_s4 : RegsEqOutside ClobLeaf s s4 := by
      intro r hr
      have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
      have h7 : r ≠ .x7 := fun h => hr (by subst h; decide)
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h7, getReg_setReg_ne _ _ h6]
    have hmem_s4 : MemEq s s4 := fun _ => by simp only [s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    have hloA := readBigNat_lt s a idx
    have hloB := readBigNat_lt s b idx
    by_cases hlt : (slotLimb s a idx).toNat < (slotLimb s b idx).toNat
    · have hult : BitVec.ult (s4.getReg .x6) (s4.getReg .x7) = true := by
        rw [hs4_x6, hs4_x7, BitVec.ult]; exact decide_eq_true hlt
      have h4 := step_BLTU_taken (regions := regions) (s := s4) (target := 552) (by decide) (by decide) rfl decode_546 (by decide) hult
      set s5 := s4.setPC (pcAddr 552)
      have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_552
      set s6 := (s5.setReg .x10 (s5.getReg .x0 + signExtend12 1)).setPC (pcAddr 553)
      have hs6_ra : s6.getReg .x1 = pcAddr retIdx := by
        simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg_s4 .x1 (by decide), hra]
      have h6 := step_JALR_ret (regions := regions) (s := s6) (by decide) hret rfl decode_553 hs6_ra
      set t := s6.setPC (pcAddr retIdx)
      have hnat_lt : readBigNat s a (idx + 1) < readBigNat s b (idx + 1) := by
        rw [readBigNat_succ, readBigNat_succ]
        have hstep : ((slotLimb s a idx).toNat + 1) * (2 ^ 64) ^ idx ≤ (slotLimb s b idx).toNat * (2 ^ 64) ^ idx :=
          Nat.mul_le_mul_right _ (by omega)
        have hexp : (slotLimb s a idx).toNat * (2 ^ 64) ^ idx + (2 ^ 64) ^ idx =
            ((slotLimb s a idx).toNat + 1) * (2 ^ 64) ^ idx := by ring
        omega
      refine ⟨t, (((hpref.trans h4).trans h5).trans h6).weaken (by omega), rfl, ?_, hmem_s4, ?_⟩
      · intro r hr
        have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
        simp only [t, s6, s5, getReg_setPC, getReg_setReg_ne _ _ h10]; exact hreg_s4 r hr
      · rw [if_pos hnat_lt]
        simp only [t, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
    · have hult1 : BitVec.ult (s4.getReg .x6) (s4.getReg .x7) = false := by
        rw [hs4_x6, hs4_x7, BitVec.ult]; exact decide_eq_false hlt
      have h4 := step_BLTU_notTaken (regions := regions) (s := s4) (by decide) rfl decode_546 hult1
      set s5 := s4.setPC (pcAddr 547)
      by_cases hgt : (slotLimb s b idx).toNat < (slotLimb s a idx).toNat
      · have hult2 : BitVec.ult (s5.getReg .x7) (s5.getReg .x6) = true := by
          simp only [s5, getReg_setPC, hs4_x6, hs4_x7, BitVec.ult]; exact decide_eq_true hgt
        have h5 := step_BLTU_taken (regions := regions) (s := s5) (target := 550) (by decide) (by decide) rfl decode_547 (by decide) hult2
        set s6 := s5.setPC (pcAddr 550)
        have h6 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_550
        set s7 := (s6.setReg .x10 (s6.getReg .x0 + signExtend12 0)).setPC (pcAddr 551)
        have hs7_ra : s7.getReg .x1 = pcAddr retIdx := by
          simp only [s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg_s4 .x1 (by decide), hra]
        have h7 := step_JALR_ret (regions := regions) (s := s7) (by decide) hret rfl decode_551 hs7_ra
        set t := s7.setPC (pcAddr retIdx)
        have hnat_nlt : ¬ readBigNat s a (idx + 1) < readBigNat s b (idx + 1) := by
          rw [readBigNat_succ, readBigNat_succ]
          have hstep : ((slotLimb s b idx).toNat + 1) * (2 ^ 64) ^ idx ≤ (slotLimb s a idx).toNat * (2 ^ 64) ^ idx :=
            Nat.mul_le_mul_right _ (by omega)
          have hexp : (slotLimb s b idx).toNat * (2 ^ 64) ^ idx + (2 ^ 64) ^ idx =
              ((slotLimb s b idx).toNat + 1) * (2 ^ 64) ^ idx := by ring
          omega
        refine ⟨t, ((((hpref.trans h4).trans h5).trans h6).trans h7).weaken (by omega), rfl, ?_, hmem_s4, ?_⟩
        · intro r hr
          have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
          simp only [t, s7, s6, s5, getReg_setPC, getReg_setReg_ne _ _ h10]; exact hreg_s4 r hr
        · rw [if_neg hnat_nlt]
          simp only [t, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
      · have heq_limb : (slotLimb s a idx).toNat = (slotLimb s b idx).toNat := by omega
        have hult2 : BitVec.ult (s5.getReg .x7) (s5.getReg .x6) = false := by
          simp only [s5, getReg_setPC, hs4_x6, hs4_x7, BitVec.ult]; exact decide_eq_false hgt
        have h5 := step_BLTU_notTaken (regions := regions) (s := s5) (by decide) rfl decode_547 hult2
        set s6 := s5.setPC (pcAddr 548)
        have h6 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_548
        set s7 := (s6.setReg .x5 (s6.getReg .x5 + signExtend12 (-8))).setPC (pcAddr 549)
        have hs6_x5 : s6.getReg .x5 = BitVec.ofNat 64 (8 * idx) := by
          simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx5]
        cases idx with
        | zero =>
          have hs7_x5 : s7.getReg .x5 = BitVec.ofInt 64 (-8) := by
            simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs6_x5]; decide
          have hslt : BitVec.slt (s7.getReg .x5) (s7.getReg .x0) = true := by
            rw [hs7_x5, getReg_x0]; decide
          have h7 := step_BGE_notTaken (regions := regions) (s := s7) (by decide) rfl decode_549 hslt
          set s8 := s7.setPC (pcAddr 550)
          have h8 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_550
          set s9 := (s8.setReg .x10 (s8.getReg .x0 + signExtend12 0)).setPC (pcAddr 551)
          have hs9_ra : s9.getReg .x1 = pcAddr retIdx := by
            simp only [s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
            rw [hreg_s4 .x1 (by decide), hra]
          have h9 := step_JALR_ret (regions := regions) (s := s9) (by decide) hret rfl decode_551 hs9_ra
          set t := s9.setPC (pcAddr retIdx)
          have hnat_nlt : ¬ readBigNat s a 1 < readBigNat s b 1 := by
            simp [readBigNat, heq_limb]
          refine ⟨t, ((((((hpref.trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).weaken (by omega), rfl, ?_, hmem_s4, ?_⟩
          · intro r hr
            have h5r : r ≠ .x5 := fun h => hr (by subst h; decide)
            have h10r : r ≠ .x10 := fun h => hr (by subst h; decide)
            simp only [t, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_ne _ _ h10r, getReg_setReg_ne _ _ h5r]
            exact hreg_s4 r hr
          · rw [if_neg hnat_nlt]
            simp only [t, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
        | succ idx' =>
          have hs7_x5 : s7.getReg .x5 = BitVec.ofNat 64 (8 * idx') := by
            simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs6_x5]
            have hneg8 : signExtend12 (-8 : BitVec 12) = BitVec.ofInt 64 (-8) := by decide
            rw [hneg8]
            apply BitVec.eq_of_toNat_eq
            have h1' : (BitVec.ofInt 64 (-8)).toNat = 2 ^ 64 - 8 := by decide
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1',
                Nat.mod_eq_of_lt (show 8 * (idx' + 1) < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show 8 * idx' < 2 ^ 64 by omega)]
            have h8 : 8 * (idx' + 1) = 8 * idx' + 8 := by omega
            omega
          have hslt : BitVec.slt (s7.getReg .x5) (s7.getReg .x0) = false := by
            rw [hs7_x5, getReg_x0, BitVec.slt_eq_decide]
            have h0 : (0 : Word).toInt = 0 := rfl
            rw [h0, decide_eq_false_iff_not, not_lt, BitVec.toInt_eq_toNat_cond,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * idx' < 2 ^ 64 by omega),
              if_pos (by omega)]
            exact Int.natCast_nonneg _
          have h7 := step_BGE_taken (regions := regions) (s := s7) (target := 542) (by decide) (by decide) rfl decode_549 (by decide) hslt
          set s8 := s7.setPC (pcAddr 542)
          have hreg_s8 : RegsEqOutside ClobLeaf s s8 := by
            intro r hr
            have h5r : r ≠ .x5 := fun h => hr (by subst h; decide)
            simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_ne _ _ h5r]; exact hreg_s4 r hr
          have hs8_ra : s8.getReg .x1 = pcAddr retIdx := by rw [hreg_s8 .x1 (by decide), hra]
          have hs8_a0 : s8.getReg .x10 = BitVec.ofNat 64 a := by
            simp only [s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]
          have hs8_a1 : s8.getReg .x11 = BitVec.ofNat 64 b := by
            simp only [s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]
          obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
            bult_loop_spec env ha hb idx' (by omega) s8 retIdx hret rfl hs8_ra hs8_a0 hs8_a1 hs7_x5
          have hmem_eq : MemEq s t := fun addr => (hmem_t addr).trans (hmem_s4 addr)
          have hnat_equiv : (readBigNat s8 a (idx' + 1) < readBigNat s8 b (idx' + 1)) ↔
              (readBigNat s a (idx' + 1 + 1) < readBigNat s b (idx' + 1 + 1)) := by
            have heqA : readBigNat s8 a (idx' + 1) = readBigNat s a (idx' + 1) := by
              unfold readBigNat slotLimb; apply Finset.sum_congr rfl; intro i _
              have hm : s8.getMem (BitVec.ofNat 64 (a + 8 * i)) = s.getMem (BitVec.ofNat 64 (a + 8 * i)) := hmem_s4 _
              rw [hm]
            have heqB : readBigNat s8 b (idx' + 1) = readBigNat s b (idx' + 1) := by
              unfold readBigNat slotLimb; apply Finset.sum_congr rfl; intro i _
              have hm : s8.getMem (BitVec.ofNat 64 (b + 8 * i)) = s.getMem (BitVec.ofNat 64 (b + 8 * i)) := hmem_s4 _
              rw [hm]
            rw [heqA, heqB, readBigNat_succ s a (idx' + 1), readBigNat_succ s b (idx' + 1), heq_limb]
            omega
          refine ⟨t, ((((hpref.trans h4).trans h5).trans h6).trans h7).trans hrec |>.weaken (by omega),
            hpc_t, hreg_s8.trans hreg_t, hmem_eq, ?_⟩
          rw [hval_t]; simp only [hnat_equiv]

/-- Full specification of variable-limb `bi_ult_n(a, b, 8*n)` (`PC = 541`, returns to `ra`):
    sets `a0 = 1` iff `readBigNat s a n < readBigNat s b n` else `0`, in `≤ 8 * n + 3` cycles. -/
theorem bi_ult_n_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {a b n retIdx : Nat}
    (ha : ValidSlot regions a) (hb : ValidSlot regions b)
    (hn1 : 1 ≤ n) (hn9 : n ≤ 9) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr PC_bi_ult_n)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 a)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 b)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (8 * n)) :
    ∃ t : State,
      RunsLe regions s t (8 * n + 3) ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobLeaf s t ∧
      MemEq s t ∧
      t.getReg .x10 = if readBigNat s a n < readBigNat s b n then 1 else 0 := by
  have h0 := step_ADDI (regions := regions) (by decide) hpc decode_541
  set s1 := (s.setReg .x5 (s.getReg .x12 + signExtend12 (-8))).setPC (pcAddr 542)
  have hs1_ra : s1.getReg .x1 = pcAddr retIdx := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hra]
  have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 a := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]
  have hs1_a1 : s1.getReg .x11 = BitVec.ofNat 64 b := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]
  have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 (8 * (n - 1)) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2]
    interval_cases n <;> decide
  obtain ⟨t, hloop, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
    bult_loop_spec env ha hb (n - 1) (by omega) s1 retIdx hret rfl hs1_ra hs1_a0 hs1_a1 hs1_x5
  have hnm : n - 1 + 1 = n := by omega
  rw [hnm] at hval_t
  refine ⟨t, (h0.trans hloop).weaken (by omega), hpc_t, ?_, hmem_t, hval_t⟩
  intro r hr
  have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
  rw [hreg_t r hr]
  simp only [s1, getReg_setPC, getReg_setReg_ne _ _ h5]

/-- Full specification of `bi_slt(a, b)` (`PC = 458`, returns to `ra`):
    sets `a0 = 1` iff `readBigS s a < readBigS s b` else `0`, in `≤ 72` cycles, no memory writes. -/
theorem bi_slt_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {a b retIdx : Nat}
    (ha : ValidSlot regions a) (hb : ValidSlot regions b) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr PC_bi_slt)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 a)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 b) :
    ∃ t : State,
      RunsLe regions s t 72 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobLeaf s t ∧
      MemEq s t ∧
      t.getReg .x10 = if readBigS s a < readBigS s b then 1 else 0 := by
  have hltA := ha.base_lt env
  have hltB := hb.base_lt env
  have haccA := ha.limb_access env (i := 8) (by decide) false
  have haccB := hb.limb_access env (i := 8) (by decide) false
  have haddrA : s.getReg .x10 + signExtend12 64 = BitVec.ofNat 64 (a + 8 * 8) := by
    rw [ha0]; exact addr_add64 (base := a) (by omega)
  have h0 := step_LD (regions := regions) (by decide) hpc decode_554
    (by rw [haddrA]; exact haccA.2.1) (by rw [haddrA]; exact haccA.2.2.1) (by rw [haddrA]; exact haccA.2.2.2)
  set s1 := (s.setReg .x6 (s.getMem (s.getReg .x10 + signExtend12 64))).setPC (pcAddr 555)
  have hs1_addrB : s1.getReg .x11 + signExtend12 64 = BitVec.ofNat 64 (b + 8 * 8) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]
    exact addr_add64 (base := b) (by omega)
  have h1 := step_LD (regions := regions) (s := s1) (by decide) rfl decode_555
    (by rw [hs1_addrB]; exact haccB.2.1) (by rw [hs1_addrB]; exact haccB.2.2.1) (by rw [hs1_addrB]; exact haccB.2.2.2)
  set s2 := (s1.setReg .x7 (s1.getMem (s1.getReg .x11 + signExtend12 64))).setPC (pcAddr 556)
  have hs2_x6 : s2.getReg .x6 = slotLimb s a 8 := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [haddrA]; rfl
  have hs2_x7 : s2.getReg .x7 = slotLimb s b 8 := by
    simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hs1_addrB]; simp only [s1, getMem_setPC, getMem_setReg]; rfl
  have hreg_s2 : RegsEqOutside ClobLeaf s s2 := by
    intro r hr
    have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    have h7 : r ≠ .x7 := fun h => hr (by subst h; decide)
    simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h7, getReg_setReg_ne _ _ h6]
  have hmem_s2 : MemEq s s2 := fun _ => by simp only [s2, s1, getMem_setPC, getMem_setReg]
  -- Signed value decomposition: readBigS s x = readBigNat s x 8 + (slotLimb s x 8).toInt * 2^512
  have hdecomp : ∀ x, readBigS s x = (readBigNat s x 8 : Int) + (slotLimb s x 8).toInt * (2 : Int) ^ 512 := by
    intro x
    have hsplit : readBigU s x = readBigNat s x 8 + (slotLimb s x 8).toNat * (2 ^ 64) ^ 8 := readBigNat_succ s x 8
    have hp512 : (2 ^ 64 : Nat) ^ 8 = 2 ^ 512 := by rw [← pow_mul]
    have hlo := readBigNat_lt s x 8
    rw [hp512] at hsplit hlo
    have hneg_iff := slotLimb_top_slt_zero s x
    have htop_lt := (slotLimb s x 8).isLt
    have hpow_mul : (2 : Int) ^ 64 * (2 : Int) ^ 512 = (2 : Int) ^ 576 := by rw [← pow_add]
    have hpow_63 : (2 : Int) ^ 63 * (2 : Int) ^ 512 = (2 : Int) ^ 575 := by rw [← pow_add]
    unfold readBigS
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases hsign : 2 * (slotLimb s x 8).toNat < 2 ^ 64
    · have hlt575 : readBigU s x < 2 ^ 575 := by
        rw [hsplit]
        have hle : (slotLimb s x 8).toNat + 1 ≤ 2 ^ 63 := by omega
        have hmul : ((slotLimb s x 8).toNat + 1) * 2 ^ 512 ≤ 2 ^ 575 := by
          have : 2 ^ 63 * 2 ^ 512 = 2 ^ 575 := by rw [← pow_add]
          rw [← this]; exact Nat.mul_le_mul_right _ hle
        have hexp : (slotLimb s x 8).toNat * 2 ^ 512 + 2 ^ 512 = ((slotLimb s x 8).toNat + 1) * 2 ^ 512 := by ring
        omega
      rw [if_pos hlt575, if_pos hsign, hsplit]
      push_cast; ring
    · have hge575 : ¬ readBigU s x < 2 ^ 575 := by
        rw [hsplit]
        have hmul : 2 ^ 575 ≤ (slotLimb s x 8).toNat * 2 ^ 512 := by
          have : 2 ^ 63 * 2 ^ 512 = 2 ^ 575 := by rw [← pow_add]
          rw [← this]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      rw [if_neg hge575, if_neg hsign, hsplit]
      have hcast : ((readBigNat s x 8 + (slotLimb s x 8).toNat * 2 ^ 512 : Nat) : Int) =
          (readBigNat s x 8 : Int) + ((slotLimb s x 8).toNat : Int) * (2 : Int) ^ 512 := by push_cast; rfl
      rw [hcast]
      have hsub : (((slotLimb s x 8).toNat : Int) - ((2 ^ 64 : Nat) : Int)) * (2 : Int) ^ 512 =
          ((slotLimb s x 8).toNat : Int) * (2 : Int) ^ 512 - (2 : Int) ^ 576 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, sub_mul, hpow_mul]
      rw [hsub]; ring
  have hloA : (readBigNat s a 8 : Int) < (2 : Int) ^ 512 := by
    have h := readBigNat_lt s a 8; rw [← pow_mul] at h; exact_mod_cast h
  have hloB : (readBigNat s b 8 : Int) < (2 : Int) ^ 512 := by
    have h := readBigNat_lt s b 8; rw [← pow_mul] at h; exact_mod_cast h
  by_cases hlt : (slotLimb s a 8).toInt < (slotLimb s b 8).toInt
  · have hslt : BitVec.slt (s2.getReg .x6) (s2.getReg .x7) = true := by
      rw [hs2_x6, hs2_x7, BitVec.slt_eq_decide]; exact decide_eq_true hlt
    have h2 := step_BLT_taken (regions := regions) (s := s2) (target := 552) (by decide) (by decide) rfl decode_556 (by decide) hslt
    set s3 := s2.setPC (pcAddr 552)
    have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_552
    set s4 := (s3.setReg .x10 (s3.getReg .x0 + signExtend12 1)).setPC (pcAddr 553)
    have hs4_ra : s4.getReg .x1 = pcAddr retIdx := by
      simp only [s4, s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg_s2 .x1 (by decide), hra]
    have h4 := step_JALR_ret (regions := regions) (s := s4) (by decide) hret rfl decode_553 hs4_ra
    set t := s4.setPC (pcAddr retIdx)
    have hs_lt : readBigS s a < readBigS s b := by
      rw [hdecomp a, hdecomp b]
      have hmul : ((slotLimb s a 8).toInt + 1) * (2 : Int) ^ 512 ≤ (slotLimb s b 8).toInt * (2 : Int) ^ 512 :=
        mul_le_mul_of_nonneg_right (by omega) (pow_nonneg (by norm_num) _)
      rw [add_mul, one_mul] at hmul
      have hnn : (0 : Int) ≤ (readBigNat s b 8 : Int) := Int.natCast_nonneg _
      omega
    refine ⟨t, ((((h0.trans h1).trans h2).trans h3).trans h4).weaken (by omega), rfl, ?_, hmem_s2, ?_⟩
    · intro r hr
      have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
      simp only [t, s4, s3, getReg_setPC, getReg_setReg_ne _ _ h10]; exact hreg_s2 r hr
    · rw [if_pos hs_lt]
      simp only [t, s4, s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  · have hslt1 : BitVec.slt (s2.getReg .x6) (s2.getReg .x7) = false := by
      rw [hs2_x6, hs2_x7, BitVec.slt_eq_decide]; exact decide_eq_false hlt
    have h2 := step_BLT_notTaken (regions := regions) (s := s2) (by decide) rfl decode_556 hslt1
    set s3 := s2.setPC (pcAddr 557)
    by_cases hgt : (slotLimb s b 8).toInt < (slotLimb s a 8).toInt
    · have hslt2 : BitVec.slt (s3.getReg .x7) (s3.getReg .x6) = true := by
        simp only [s3, getReg_setPC, hs2_x6, hs2_x7, BitVec.slt_eq_decide]; exact decide_eq_true hgt
      have h3 := step_BLT_taken (regions := regions) (s := s3) (target := 550) (by decide) (by decide) rfl decode_557 (by decide) hslt2
      set s4 := s3.setPC (pcAddr 550)
      have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_550
      set s5 := (s4.setReg .x10 (s4.getReg .x0 + signExtend12 0)).setPC (pcAddr 551)
      have hs5_ra : s5.getReg .x1 = pcAddr retIdx := by
        simp only [s5, s4, s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg_s2 .x1 (by decide), hra]
      have h5 := step_JALR_ret (regions := regions) (s := s5) (by decide) hret rfl decode_551 hs5_ra
      set t := s5.setPC (pcAddr retIdx)
      have hs_nlt : ¬ readBigS s a < readBigS s b := by
        rw [hdecomp a, hdecomp b]
        have hmul : ((slotLimb s b 8).toInt + 1) * (2 : Int) ^ 512 ≤ (slotLimb s a 8).toInt * (2 : Int) ^ 512 :=
          mul_le_mul_of_nonneg_right (by omega) (pow_nonneg (by norm_num) _)
        rw [add_mul, one_mul] at hmul
        have hnn : (0 : Int) ≤ (readBigNat s a 8 : Int) := Int.natCast_nonneg _
        omega
      refine ⟨t, (((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).weaken (by omega), rfl, ?_, hmem_s2, ?_⟩
      · intro r hr
        have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
        simp only [t, s5, s4, s3, getReg_setPC, getReg_setReg_ne _ _ h10]; exact hreg_s2 r hr
      · rw [if_neg hs_nlt]
        simp only [t, s5, s4, s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
    · have heq8 : (slotLimb s a 8).toInt = (slotLimb s b 8).toInt := by omega
      have hslt2 : BitVec.slt (s3.getReg .x7) (s3.getReg .x6) = false := by
        simp only [s3, getReg_setPC, hs2_x6, hs2_x7, BitVec.slt_eq_decide]; exact decide_eq_false hgt
      have h3 := step_BLT_notTaken (regions := regions) (s := s3) (by decide) rfl decode_557 hslt2
      set s4 := s3.setPC (pcAddr 558)
      have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_558
      set s5 := (s4.setReg .x5 (s4.getReg .x0 + signExtend12 56)).setPC (pcAddr 559)
      have h5 := step_JAL (regions := regions) (s := s5) (target := 542) (by decide) (by decide) rfl decode_559 (by decide)
      set s6 := (s5.setReg .x0 (pcAddr 560)).setPC (pcAddr 542)
      have hs6_eq : s6 = s5.setPC (pcAddr 542) := rfl
      have hreg_s6 : RegsEqOutside ClobLeaf s s6 := by
        intro r hr
        have h5r : r ≠ .x5 := fun h => hr (by subst h; decide)
        simp only [hs6_eq, s5, s4, s3, getReg_setPC, getReg_setReg_ne _ _ h5r]; exact hreg_s2 r hr
      have hs6_ra : s6.getReg .x1 = pcAddr retIdx := by rw [hreg_s6 .x1 (by decide), hra]
      have hs6_a0 : s6.getReg .x10 = BitVec.ofNat 64 a := by
        simp only [hs6_eq, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]
      have hs6_a1 : s6.getReg .x11 = BitVec.ofNat 64 b := by
        simp only [hs6_eq, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1]
      have hs6_x5 : s6.getReg .x5 = BitVec.ofNat 64 (8 * 7) := by
        simp only [hs6_eq, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
      obtain ⟨t, hloop, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
        bult_loop_spec env ha hb 7 (by decide) s6 retIdx hret rfl hs6_ra hs6_a0 hs6_a1 hs6_x5
      have hmem_eq : MemEq s t := fun addr => (hmem_t addr).trans (hmem_s2 addr)
      have hiff : (readBigNat s6 a 8 < readBigNat s6 b 8) ↔ (readBigS s a < readBigS s b) := by
        have hA' : readBigNat s6 a 8 = readBigNat s a 8 := by
          unfold readBigNat slotLimb; apply Finset.sum_congr rfl; intro i _
          have hm : s6.getMem (BitVec.ofNat 64 (a + 8 * i)) = s.getMem (BitVec.ofNat 64 (a + 8 * i)) := hmem_s2 _
          rw [hm]
        have hB' : readBigNat s6 b 8 = readBigNat s b 8 := by
          unfold readBigNat slotLimb; apply Finset.sum_congr rfl; intro i _
          have hm : s6.getMem (BitVec.ofNat 64 (b + 8 * i)) = s.getMem (BitVec.ofNat 64 (b + 8 * i)) := hmem_s2 _
          rw [hm]
        rw [hA', hB', hdecomp a, hdecomp b, heq8]
        constructor <;> intro h <;> exact_mod_cast (by linarith : _ < _)
      refine ⟨t, ((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans hloop).weaken (by omega),
        hpc_t, hreg_s6.trans hreg_t, hmem_eq, ?_⟩
      rw [hval_t]; simp only [hiff]

/-! ## 7. `bi_mul` (PC 464..496): ≤ 1200 cycles -/

private lemma mul_acc_step (ai bj cur carry : Word) :
    let lo := ai * bj
    let hi := rv64_mulhu ai bj
    let t1 := cur + lo
    let c1 : Word := if BitVec.ult t1 cur then 1 else 0
    let t2 := t1 + carry
    let c2 : Word := if BitVec.ult t2 t1 then 1 else 0
    let newCarry := hi + c1 + c2
    (ai.toNat * bj.toNat + cur.toNat + carry.toNat < 2 ^ 128) →
    t2.toNat + 2 ^ 64 * newCarry.toNat = ai.toNat * bj.toNat + cur.toNat + carry.toNat := by
  dsimp only
  intro hbound
  have hmul := word_mul_decomp ai bj
  have ⟨hc1, ht1⟩ := sltu_carry cur (ai * bj)
  have ⟨hc2, ht2⟩ := sltu_carry (cur + ai * bj) carry
  have h1val : ((if BitVec.ult (cur + ai * bj) cur then (1 : Word) else 0)).toNat =
      (cur.toNat + (ai * bj).toNat) / 2 ^ 64 := by rw [← hc1]; split <;> rfl
  have h2val : ((if BitVec.ult (cur + ai * bj + carry) (cur + ai * bj) then (1 : Word) else 0)).toNat =
      ((cur + ai * bj).toNat + carry.toNat) / 2 ^ 64 := by rw [← hc2]; split <;> rfl
  have hsum_step : (cur + ai * bj + carry).toNat +
      2 ^ 64 * ((cur.toNat + (ai * bj).toNat) / 2 ^ 64 + ((cur + ai * bj).toNat + carry.toNat) / 2 ^ 64) =
      cur.toNat + (ai * bj).toNat + carry.toNat := by
    omega
  have hhi_sum : (rv64_mulhu ai bj).toNat + (cur.toNat + (ai * bj).toNat) / 2 ^ 64 +
      ((cur + ai * bj).toNat + carry.toNat) / 2 ^ 64 < 2 ^ 64 := by
    omega
  have hnc : (rv64_mulhu ai bj + (if BitVec.ult (cur + ai * bj) cur then 1 else 0) +
      (if BitVec.ult (cur + ai * bj + carry) (cur + ai * bj) then 1 else 0)).toNat =
      (rv64_mulhu ai bj).toNat + (cur.toNat + (ai * bj).toNat) / 2 ^ 64 +
      ((cur + ai * bj).toNat + carry.toNat) / 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h1val, h2val,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hnc]
  omega

private lemma bmul_zloop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst : Nat} (hdst : ValidSlot regions dst) :
    ∀ (rem : Nat), rem ≤ 9 → ∀ (s : State),
      rem > 0 →
      s.pc = pcAddr 562 →
      s.getReg .x5 = BitVec.ofNat 64 (dst + 8 * (9 - rem)) →
      s.getReg .x6 = BitVec.ofNat 64 (dst + 72) →
      (∀ i < 9 - rem, slotLimb s dst i = 0) →
      ∃ t : State,
        RunsLe regions s t (3 * rem) ∧
        t.pc = pcAddr 565 ∧
        RegsEqOutside [.x5] s t ∧
        MemEqOutside dst (dst + 72) s t ∧
        readBigU t dst = 0
  | 0, _, _, hpos, _, _, _, _ => by omega
  | rem + 1, hle, s, _, hpc, hx5, hx6, hprev => by
    have hltD := hdst.base_lt env
    set idx := 9 - (rem + 1)
    have hidx : idx < 9 := by omega
    have hacc := hdst.limb_access env hidx true
    have haddr : s.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * idx) := by
      rw [hx5]; exact addr_add_zero _ (by omega)
    have h0 := step_SD (regions := regions) (by decide) hpc decode_562
      (by rw [haddr]; exact hacc.2.1) (by rw [haddr]; exact hacc.2.2.1) (by rw [haddr]; exact hacc.2.2.2)
    set s1 := (s.setMem (s.getReg .x5 + signExtend12 0) (s.getReg .x0)).setPC (pcAddr 563)
    have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_563
    set s2 := (s1.setReg .x5 (s1.getReg .x5 + signExtend12 8)).setPC (pcAddr 564)
    have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 (dst + 8 * (idx + 1)) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, hx5]
      have := addr_add8 (base := dst + 8 * idx) (by omega)
      simpa [show dst + 8 * idx + 8 = dst + 8 * (idx + 1) by omega] using this
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (dst + 72) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_setMem, hx6]
    have hreg_s2 : RegsEqOutside [.x5] s s2 := by
      intro r hr; have h5 : r ≠ .x5 := fun h => hr (by simp [h])
      simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h5, getReg_setMem]
    have hmem_s2 : MemEqOutside dst (dst + 72) s s2 := by
      have hm := mem_write_in_slot (s := s) (dst := dst) (i := idx) (by omega) hidx (s.getReg .x0)
      intro addr haddr_out
      simp only [s2, s1, getMem_setPC, getMem_setReg, haddr]; exact hm addr haddr_out
    have hprev_next : ∀ i < idx + 1, slotLimb s2 dst i = 0 := by
      intro i hi
      simp only [slotLimb, s2, s1, getMem_setPC, getMem_setReg, haddr]
      by_cases hcur : i = idx
      · subst hcur; rw [getMem_setMem_self, getReg_x0]
      · rw [getMem_setMem_ne _ _ (by
          apply word_ne_of_toNat_ne
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
        exact hprev i (by omega)
    cases rem with
    | zero =>
      have hidx8 : idx = 8 := by omega
      have h2 := step_BNE_notTaken (regions := regions) (s := s2) (by decide) rfl decode_564 (by rw [hs2_x5, hs2_x6, hidx8])
      set t := s2.setPC (pcAddr 565)
      refine ⟨t, ((h0.trans h1).trans h2).weaken (by omega), rfl, hreg_s2, hmem_s2, ?_⟩
      unfold readBigU readBigNat
      apply Finset.sum_eq_zero; intro i hi
      have hlimb : slotLimb t dst i = 0 := hprev_next i (by have := Finset.mem_range.mp hi; omega)
      rw [hlimb]; simp
    | succ rem' =>
      have hne : s2.getReg .x5 ≠ s2.getReg .x6 := by
        rw [hs2_x5, hs2_x6]; apply word_ne_of_toNat_ne
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have h2 := step_BNE_taken (regions := regions) (s := s2) (target := 562) (by decide) (by decide) rfl decode_564 (by decide) hne
      set s3 := s2.setPC (pcAddr 562)
      have hidx_eq : 9 - (rem' + 1) = idx + 1 := by omega
      have hprev_s3 : ∀ i < 9 - (rem' + 1), slotLimb s3 dst i = 0 := by
        rw [hidx_eq]; exact hprev_next
      obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hz_t⟩ :=
        bmul_zloop_spec env hdst (rem' + 1) (by omega) s3 (by omega) rfl (by rw [hidx_eq]; exact hs2_x5)
          hs2_x6 hprev_s3
      refine ⟨t, (((h0.trans h1).trans h2).trans hrec).weaken (by omega), hpc_t,
        hreg_s2.trans hreg_t, hmem_s2.trans hmem_t, hz_t⟩

private lemma bmul_jloop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst a b : Nat} (hdst : ValidSlot regions dst) (hb : ValidSlot regions b)
    (hdb : SlotDisj dst b) (ii : Nat) (hii : ii < 9) (ai : Word) (origB : Nat → Word) :
    ∀ (rem : Nat), rem ≤ 9 - ii → ∀ (s : State) (carry : Word) (baseVal : Nat),
      s.pc = pcAddr 573 →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 a →
      s.getReg .x12 = BitVec.ofNat 64 b →
      s.getReg .x13 = BitVec.ofNat 64 (8 * ii) →
      s.getReg .x14 = ai →
      s.getReg .x15 = carry →
      s.getReg .x16 = BitVec.ofNat 64 (8 * (9 - ii - rem)) →
      s.getReg .x17 = BitVec.ofNat 64 72 →
      s.getReg .x31 = BitVec.ofNat 64 (8 * (9 - ii)) →
      (∀ j < 9, slotLimb s b j = origB j) →
      readBigU s dst + carry.toNat * (2 ^ 64) ^ (ii + (9 - ii - rem)) ≡
        baseVal + ai.toNat * (∑ j ∈ Finset.range (9 - ii - rem), (origB j).toNat * (2 ^ 64) ^ j) * (2 ^ 64) ^ ii
        [MOD 2 ^ 576] →
      ∃ t : State,
        RunsLe regions s t (19 * rem + 1) ∧
        t.pc = pcAddr 590 ∧
        RegsEqOutside [.x5, .x6, .x7, .x15, .x16, .x28, .x29, .x30] s t ∧
        MemEqOutside dst (dst + 72) s t ∧
        readBigU t dst ≡
          baseVal + ai.toNat * (∑ j ∈ Finset.range (9 - ii), (origB j).toNat * (2 ^ 64) ^ j) * (2 ^ 64) ^ ii
          [MOD 2 ^ 576]
  | 0, _, s, carry, baseVal, hpc, _, _, _, _, _, _, hx16, _, hx31, _, hinv => by
    have hge : BitVec.slt (s.getReg .x16) (s.getReg .x31) = false := by
      rw [hx16, hx31, Nat.sub_zero, BitVec.slt_eq_decide]; simp
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 590) (by decide) (by decide) hpc decode_573 (by decide) hge
    set t := s.setPC (pcAddr 590)
    refine ⟨t, h0, rfl, RegsEqOutside.refl _ _, MemEqOutside.refl _ _ _, ?_⟩
    have hpow : (2 ^ 64 : Nat) ^ (ii + (9 - ii - 0)) = 2 ^ 576 := by
      have : ii + (9 - ii - 0) = 9 := by omega
      rw [this, ← pow_mul]
    rw [hpow, Nat.sub_zero] at hinv
    have hdrop : readBigU s dst + carry.toNat * 2 ^ 576 ≡ readBigU s dst [MOD 2 ^ 576] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_right]
    exact hdrop.symm.trans hinv
  | rem + 1, hle, s, carry, baseVal, hpc, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx31, hB, hinv => by
    have hltD := hdst.base_lt env
    have hltB := hb.base_lt env
    set jj := 9 - ii - (rem + 1)
    have hjj : jj < 9 := by omega
    have hij : ii + jj < 9 := by omega
    have haccB := hb.limb_access env hjj false
    have haccD_r := hdst.limb_access env hij false
    have haccD_w := hdst.limb_access env hij true
    have hslt : BitVec.slt (s.getReg .x16) (s.getReg .x31) = true := by
      rw [hx16, hx31, BitVec.slt_eq_decide]
      simp only [decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 8 * jj < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * (9 - ii) < 2 ^ 64 by omega)]
      rw [if_pos (by omega), if_pos (by omega)]; omega
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_573 hslt
    set s1 := s.setPC (pcAddr 574)
    have h1 := step_ADD (regions := regions) (s := s1) (by decide) rfl decode_574
    set s2 := (s1.setReg .x5 (s1.getReg .x12 + s1.getReg .x16)).setPC (pcAddr 575)
    have hs2_addrB : s2.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (b + 8 * jj) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx12, hx16]
      rw [addr_add_nat (by omega)]; exact addr_add_zero _ (by omega)
    have h2 := step_LD (regions := regions) (s := s2) (by decide) rfl decode_575
      (by rw [hs2_addrB]; exact haccB.2.1) (by rw [hs2_addrB]; exact haccB.2.2.1) (by rw [hs2_addrB]; exact haccB.2.2.2)
    set s3 := (s2.setReg .x5 (s2.getMem (s2.getReg .x5 + signExtend12 0))).setPC (pcAddr 576)
    have h3 := step_MUL (regions := regions) (s := s3) (by decide) rfl decode_576
    set s4 := (s3.setReg .x6 (s3.getReg .x14 * s3.getReg .x5)).setPC (pcAddr 577)
    have h4 := step_MULHU (regions := regions) (s := s4) (by decide) rfl decode_577
    set s5 := (s4.setReg .x7 (rv64_mulhu (s4.getReg .x14) (s4.getReg .x5))).setPC (pcAddr 578)
    have h5 := step_ADD (regions := regions) (s := s5) (by decide) rfl decode_578
    set s6 := (s5.setReg .x29 (s5.getReg .x13 + s5.getReg .x16)).setPC (pcAddr 579)
    have h6 := step_ADD (regions := regions) (s := s6) (by decide) rfl decode_579
    set s7 := (s6.setReg .x29 (s6.getReg .x10 + s6.getReg .x29)).setPC (pcAddr 580)
    have hs7_addrD : s7.getReg .x29 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * (ii + jj)) := by
      simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
        getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx10, hx13, hx16]
      rw [addr_add_nat (by omega), addr_add_nat (by omega)]
      have heq : dst + (8 * ii + 8 * jj) = dst + 8 * (ii + jj) := by omega
      rw [heq]; exact addr_add_zero _ (by omega)
    have h7 := step_LD (regions := regions) (s := s7) (by decide) rfl decode_580
      (by rw [hs7_addrD]; exact haccD_r.2.1) (by rw [hs7_addrD]; exact haccD_r.2.2.1) (by rw [hs7_addrD]; exact haccD_r.2.2.2)
    set s8 := (s7.setReg .x28 (s7.getMem (s7.getReg .x29 + signExtend12 0))).setPC (pcAddr 581)
    have h8 := step_ADD (regions := regions) (s := s8) (by decide) rfl decode_581
    set s9 := (s8.setReg .x30 (s8.getReg .x28 + s8.getReg .x6)).setPC (pcAddr 582)
    have h9 := step_SLTU (regions := regions) (s := s9) (by decide) rfl decode_582
    set s10 := (s9.setReg .x6 (if BitVec.ult (s9.getReg .x30) (s9.getReg .x28) then 1 else 0)).setPC (pcAddr 583)
    have h10 := step_ADD (regions := regions) (s := s10) (by decide) rfl decode_583
    set s11 := (s10.setReg .x28 (s10.getReg .x30 + s10.getReg .x15)).setPC (pcAddr 584)
    have h11 := step_SLTU (regions := regions) (s := s11) (by decide) rfl decode_584
    set s12 := (s11.setReg .x30 (if BitVec.ult (s11.getReg .x28) (s11.getReg .x30) then 1 else 0)).setPC (pcAddr 585)
    have hs12_addrD : s12.getReg .x29 + signExtend12 0 = BitVec.ofNat 64 (dst + 8 * (ii + jj)) := by
      simp only [s12, s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; exact hs7_addrD
    have h12 := step_SD (regions := regions) (s := s12) (by decide) rfl decode_585
      (by rw [hs12_addrD]; exact haccD_w.2.1) (by rw [hs12_addrD]; exact haccD_w.2.2.1) (by rw [hs12_addrD]; exact haccD_w.2.2.2)
    set s13 := (s12.setMem (s12.getReg .x29 + signExtend12 0) (s12.getReg .x28)).setPC (pcAddr 586)
    have h13 := step_ADD (regions := regions) (s := s13) (by decide) rfl decode_586
    set s14 := (s13.setReg .x15 (s13.getReg .x7 + s13.getReg .x6)).setPC (pcAddr 587)
    have h14 := step_ADD (regions := regions) (s := s14) (by decide) rfl decode_587
    set s15 := (s14.setReg .x15 (s14.getReg .x15 + s14.getReg .x30)).setPC (pcAddr 588)
    have h15 := step_ADDI (regions := regions) (s := s15) (by decide) rfl decode_588
    set s16 := (s15.setReg .x16 (s15.getReg .x16 + signExtend12 8)).setPC (pcAddr 589)
    have h16 := step_JAL (regions := regions) (s := s16) (target := 573) (by decide) (by decide) rfl decode_589 (by decide)
    set s17 := (s16.setReg .x0 (pcAddr 590)).setPC (pcAddr 573)
    have hs17_eq : s17 = s16.setPC (pcAddr 573) := rfl
    have hbody := (((((((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans h14).trans h15).trans h16
    -- Track exact computed values
    have hvB : s3.getReg .x5 = origB jj := by
      simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      rw [hs2_addrB]; simp only [s2, s1, getMem_setPC, getMem_setReg]
      exact hB jj hjj
    have hvLo : s4.getReg .x6 = ai * origB jj := by
      simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvB]
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx14]
    have hvHi : s5.getReg .x7 = rv64_mulhu ai (origB jj) := by
      simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      have h4_14 : s4.getReg .x14 = ai := by simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx14]
      have h4_5 : s4.getReg .x5 = origB jj := by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvB]
      rw [h4_14, h4_5]
    set cur := slotLimb s dst (ii + jj)
    have hvCur : s8.getReg .x28 = cur := by
      simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      rw [hs7_addrD]; simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]; rfl
    have hvT1 : s9.getReg .x30 = cur + ai * origB jj := by
      simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvCur]
      simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvLo]
    have hvC1 : s10.getReg .x6 = if BitVec.ult (cur + ai * origB jj) cur then 1 else 0 := by
      simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvT1]
      simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvCur]
    have hvT2 : s11.getReg .x28 = cur + ai * origB jj + carry := by
      simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      have h10_30 : s10.getReg .x30 = cur + ai * origB jj := by
        simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvT1]
      have h10_15 : s10.getReg .x15 = carry := by
        simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx15]
      rw [h10_30, h10_15]
    have hvC2 : s12.getReg .x30 = if BitVec.ult (cur + ai * origB jj + carry) (cur + ai * origB jj) then 1 else 0 := by
      simp only [s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvT2]
      simp only [s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvT1]
    have hs12_x28 : s12.getReg .x28 = cur + ai * origB jj + carry := by
      simp only [s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvT2]
    set newCarry := rv64_mulhu ai (origB jj) +
      (if BitVec.ult (cur + ai * origB jj) cur then 1 else 0) +
      (if BitVec.ult (cur + ai * origB jj + carry) (cur + ai * origB jj) then 1 else 0)
    have hs17_x15 : s17.getReg .x15 = newCarry := by
      simp only [hs17_eq, s16, s15, s14, s13, getReg_setPC, getReg_setMem,
        getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvC2]
      have h12_7 : s12.getReg .x7 = rv64_mulhu ai (origB jj) := by
        simp only [s12, s11, s10, s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvHi]
      have h12_6 : s12.getReg .x6 = if BitVec.ult (cur + ai * origB jj) cur then 1 else 0 := by
        simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hvC1]
      rw [h12_7, h12_6]
    have hreg_s17 : RegsEqOutside [.x5, .x6, .x7, .x15, .x16, .x28, .x29, .x30] s s17 := by
      intro r hr
      have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
      have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
      have h7 : r ≠ .x7 := fun h => hr (by subst h; decide)
      have h15 : r ≠ .x15 := fun h => hr (by subst h; decide)
      have h16 : r ≠ .x16 := fun h => hr (by subst h; decide)
      have h28 : r ≠ .x28 := fun h => hr (by subst h; decide)
      have h29 : r ≠ .x29 := fun h => hr (by subst h; decide)
      have h30 : r ≠ .x30 := fun h => hr (by subst h; decide)
      simp only [hs17_eq, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ h16, getReg_setReg_ne _ _ h15,
        getReg_setReg_ne _ _ h30, getReg_setReg_ne _ _ h28, getReg_setReg_ne _ _ h6,
        getReg_setReg_ne _ _ h29, getReg_setReg_ne _ _ h7, getReg_setReg_ne _ _ h5]
    have hmem_s17 : MemEqOutside dst (dst + 72) s s17 := by
      intro addr haddr_out
      simp only [hs17_eq, s16, s15, s14, s13, getMem_setPC, getMem_setReg, hs12_addrD]
      have hne : addr ≠ BitVec.ofNat 64 (dst + 8 * (ii + jj)) := by
        apply word_ne_of_toNat_ne
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [getMem_setMem_ne _ _ hne]
      simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    have hB_next : ∀ j < 9, slotLimb s17 b j = origB j := by
      intro j hj
      rw [show slotLimb s17 b j = slotLimb s b j from by
        unfold slotLimb; apply hmem_s17
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hdb with h1' | h1' <;> omega]
      exact hB j hj
    have hs17_x16 : s17.getReg .x16 = BitVec.ofNat 64 (8 * (9 - ii - rem)) := by
      simp only [hs17_eq, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      have h15_16 : s15.getReg .x16 = BitVec.ofNat 64 (8 * jj) := by
        simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx16]
      rw [h15_16]
      have := addr_add8 (base := 8 * jj) (by omega)
      simpa [show 8 * jj + 8 = 8 * (9 - ii - rem) by omega] using this
    -- Arithmetic update for readBigU s17 dst
    have hmul_bound : ai.toNat * (origB jj).toNat + cur.toNat + carry.toNat < 2 ^ 128 := by
      have ha := ai.isLt; have hb' := (origB jj).isLt; have hc := cur.isLt; have hd := carry.isLt
      have h1' : ai.toNat * (origB jj).toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2' : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) + (2 ^ 64 - 1) < 2 ^ 128 := by decide
      omega
    have hacc_eq := mul_acc_step ai (origB jj) cur carry hmul_bound
    have hdelta : readBigU s17 dst + cur.toNat * (2 ^ 64) ^ (ii + jj) =
        readBigU s dst + (cur + ai * origB jj + carry).toNat * (2 ^ 64) ^ (ii + jj) := by
      unfold readBigU readBigNat
      have hmem_idx : ii + jj ∈ Finset.range 9 := Finset.mem_range.mpr hij
      rw [← Finset.add_sum_erase _ _ hmem_idx, ← Finset.add_sum_erase _ _ hmem_idx]
      have hlimb_at : slotLimb s17 dst (ii + jj) = cur + ai * origB jj + carry := by
        simp only [slotLimb, hs17_eq, s16, s15, s14, s13, getMem_setPC, getMem_setReg, hs12_addrD,
          getMem_setMem_self, hs12_x28]
      have hrest : ∑ x ∈ (Finset.range 9).erase (ii + jj), (slotLimb s17 dst x).toNat * (2 ^ 64) ^ x =
          ∑ x ∈ (Finset.range 9).erase (ii + jj), (slotLimb s dst x).toNat * (2 ^ 64) ^ x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx_ne : x ≠ ii + jj := (Finset.mem_erase.mp hx).1
        have hx_lt : x < 9 := Finset.mem_range.mp (Finset.mem_erase.mp hx).2
        have hlimb_ne : slotLimb s17 dst x = slotLimb s dst x := by
          simp only [slotLimb, hs17_eq, s16, s15, s14, s13, getMem_setPC, getMem_setReg, hs12_addrD]
          rw [getMem_setMem_ne _ _ (by
            apply word_ne_of_toNat_ne
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
          simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
        rw [hlimb_ne]
      rw [hlimb_at, hrest]
      change _ + _ + cur.toNat * (2 ^ 64) ^ (ii + jj) = cur.toNat * (2 ^ 64) ^ (ii + jj) + _ + _
      ring
    have hinv_next : readBigU s17 dst + newCarry.toNat * (2 ^ 64) ^ (ii + (9 - ii - rem)) ≡
        baseVal + ai.toNat * (∑ j ∈ Finset.range (9 - ii - rem), (origB j).toNat * (2 ^ 64) ^ j) * (2 ^ 64) ^ ii
        [MOD 2 ^ 576] := by
      have hjj1 : 9 - ii - rem = jj + 1 := by omega
      rw [hjj1, Finset.sum_range_succ, mul_add, add_mul, ← add_assoc]
      have heq_step : readBigU s17 dst + newCarry.toNat * (2 ^ 64) ^ (ii + (jj + 1)) =
          readBigU s dst + carry.toNat * (2 ^ 64) ^ (ii + jj) +
          ai.toNat * ((origB jj).toNat * (2 ^ 64) ^ jj) * (2 ^ 64) ^ ii := by
        have hpow_step : (2 ^ 64 : Nat) ^ (ii + (jj + 1)) = 2 ^ 64 * (2 ^ 64) ^ (ii + jj) := by
          rw [show ii + (jj + 1) = (ii + jj) + 1 by omega, pow_succ' (2 ^ 64) (ii + jj)]
        have hpow_add' : (2 ^ 64 : Nat) ^ jj * (2 ^ 64) ^ ii = (2 ^ 64) ^ (ii + jj) := by
          rw [← pow_add, Nat.add_comm]
        rw [hpow_step]
        have hmul := congrArg (· * (2 ^ 64) ^ (ii + jj)) hacc_eq
        have h1' : ((cur + ai * origB jj + carry).toNat + 2 ^ 64 * newCarry.toNat) * (2 ^ 64) ^ (ii + jj) =
            (cur + ai * origB jj + carry).toNat * (2 ^ 64) ^ (ii + jj) + newCarry.toNat * (2 ^ 64 * (2 ^ 64) ^ (ii + jj)) := by
          dsimp only [newCarry]; ring
        have h2' : (ai.toNat * (origB jj).toNat + cur.toNat + carry.toNat) * (2 ^ 64) ^ (ii + jj) =
            ai.toNat * ((origB jj).toNat * (2 ^ 64) ^ jj) * (2 ^ 64) ^ ii +
            cur.toNat * (2 ^ 64) ^ (ii + jj) + carry.toNat * (2 ^ 64) ^ (ii + jj) := by
          calc (ai.toNat * (origB jj).toNat + cur.toNat + carry.toNat) * (2 ^ 64) ^ (ii + jj)
              = ai.toNat * (origB jj).toNat * ((2 ^ 64) ^ jj * (2 ^ 64) ^ ii) +
                cur.toNat * (2 ^ 64) ^ (ii + jj) + carry.toNat * (2 ^ 64) ^ (ii + jj) := by rw [hpow_add']; ring
            _ = _ := by ring
        rw [h1', h2'] at hmul; omega
      rw [Nat.add_assoc ii jj 1, heq_step, ← Nat.add_assoc]
      exact hinv.add_right _
    obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
      bmul_jloop_spec env hdst hb hdb ii hii ai origB rem (by omega) s17 newCarry baseVal rfl
        (by rw [hreg_s17 .x10 (by decide), hx10]) (by rw [hreg_s17 .x11 (by decide), hx11])
        (by rw [hreg_s17 .x12 (by decide), hx12]) (by rw [hreg_s17 .x13 (by decide), hx13])
        (by rw [hreg_s17 .x14 (by decide), hx14]) hs17_x15 hs17_x16
        (by rw [hreg_s17 .x17 (by decide), hx17]) (by rw [hreg_s17 .x31 (by decide), hx31])
        hB_next hinv_next
    refine ⟨t, (hbody.trans hrec).weaken (by omega), hpc_t,
      hreg_s17.trans hreg_t, hmem_s17.trans hmem_t, hval_t⟩

private lemma bmul_iloop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {dst a b : Nat} (hdst : ValidSlot regions dst) (ha : ValidSlot regions a) (hb : ValidSlot regions b)
    (hda : SlotDisj dst a) (hdb : SlotDisj dst b) (origA origB : Nat → Word) :
    ∀ (rem : Nat), rem ≤ 9 → ∀ (s : State) (retIdx : Nat),
      retIdx < 2 ^ 40 →
      s.pc = pcAddr 567 →
      s.getReg .x1 = pcAddr retIdx →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 a →
      s.getReg .x12 = BitVec.ofNat 64 b →
      s.getReg .x13 = BitVec.ofNat 64 (8 * (9 - rem)) →
      s.getReg .x17 = BitVec.ofNat 64 72 →
      (∀ i < 9, slotLimb s a i = origA i) →
      (∀ j < 9, slotLimb s b j = origB j) →
      readBigU s dst ≡
        (∑ i ∈ Finset.range (9 - rem), (origA i).toNat * (2 ^ 64) ^ i) *
        (∑ j ∈ Finset.range 9, (origB j).toNat * (2 ^ 64) ^ j) [MOD 2 ^ 576] →
      ∃ t : State,
        RunsLe regions s t (10 * rem + 19 * (rem * (rem + 1) / 2) + 2) ∧
        t.pc = pcAddr retIdx ∧
        RegsEqOutside ClobMul s t ∧
        MemEqOutside dst (dst + 72) s t ∧
        readBigU t dst =
          ((∑ i ∈ Finset.range 9, (origA i).toNat * (2 ^ 64) ^ i) *
           (∑ j ∈ Finset.range 9, (origB j).toNat * (2 ^ 64) ^ j)) % 2 ^ 576
  | 0, _, s, retIdx, hret, hpc, hra, _, _, _, hx13, hx17, _, _, hinv => by
    have hge : BitVec.slt (s.getReg .x13) (s.getReg .x17) = false := by
      rw [hx13, hx17]; decide
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 592) (by decide) (by decide) hpc decode_567 (by decide) hge
    set s1 := s.setPC (pcAddr 592)
    have h1 := step_JALR_ret (regions := regions) (s := s1) (by decide) hret rfl decode_592 hra
    set t := s1.setPC (pcAddr retIdx)
    refine ⟨t, (h0.trans h1).weaken (by omega), rfl, RegsEqOutside.refl _ _, MemEqOutside.refl _ _ _, ?_⟩
    have hlt576 : readBigU t dst < 2 ^ 576 := readBigU_lt t dst
    have hmod : readBigU t dst % 2 ^ 576 = _ % 2 ^ 576 := hinv
    rwa [Nat.mod_eq_of_lt hlt576] at hmod
  | rem + 1, hle, s, retIdx, hret, hpc, hra, hx10, hx11, hx12, hx13, hx17, hA, hB, hinv => by
    have hltA := ha.base_lt env
    set ii := 9 - (rem + 1)
    have hii : ii < 9 := by omega
    have haccA := ha.limb_access env hii false
    have hslt : BitVec.slt (s.getReg .x13) (s.getReg .x17) = true := by
      rw [hx13, hx17, BitVec.slt_eq_decide]
      simp only [decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 8 * ii < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 72 < 2 ^ 64 by decide)]
      rw [if_pos (by omega), if_pos (by decide)]; omega
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_567 hslt
    set s1 := s.setPC (pcAddr 568)
    have h1 := step_ADD (regions := regions) (s := s1) (by decide) rfl decode_568
    set s2 := (s1.setReg .x5 (s1.getReg .x11 + s1.getReg .x13)).setPC (pcAddr 569)
    have hs2_addrA : s2.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (a + 8 * ii) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx11, hx13]
      rw [addr_add_nat (by omega)]; exact addr_add_zero _ (by omega)
    have h2 := step_LD (regions := regions) (s := s2) (by decide) rfl decode_569
      (by rw [hs2_addrA]; exact haccA.2.1) (by rw [hs2_addrA]; exact haccA.2.2.1) (by rw [hs2_addrA]; exact haccA.2.2.2)
    set s3 := (s2.setReg .x14 (s2.getMem (s2.getReg .x5 + signExtend12 0))).setPC (pcAddr 570)
    have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_570
    set s4 := (s3.setReg .x15 (s3.getReg .x0 + signExtend12 0)).setPC (pcAddr 571)
    have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_571
    set s5 := (s4.setReg .x16 (s4.getReg .x0 + signExtend12 0)).setPC (pcAddr 572)
    have h5 := step_SUB (regions := regions) (s := s5) (by decide) rfl decode_572
    set s6 := (s5.setReg .x31 (s5.getReg .x17 - s5.getReg .x13)).setPC (pcAddr 573)
    have hpref := (((((h0.trans h1).trans h2).trans h3).trans h4).trans h5)
    have hreg_s6 : RegsEqOutside ClobMul s s6 := by
      intro r hr
      have h5r : r ≠ .x5 := fun h => hr (by subst h; decide)
      have h14r : r ≠ .x14 := fun h => hr (by subst h; decide)
      have h15r : r ≠ .x15 := fun h => hr (by subst h; decide)
      have h16r : r ≠ .x16 := fun h => hr (by subst h; decide)
      have h31r : r ≠ .x31 := fun h => hr (by subst h; decide)
      simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h31r,
        getReg_setReg_ne _ _ h16r, getReg_setReg_ne _ _ h15r, getReg_setReg_ne _ _ h14r,
        getReg_setReg_ne _ _ h5r]
    have hs6_x10 : s6.getReg .x10 = BitVec.ofNat 64 dst := by simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx10]
    have hs6_x11 : s6.getReg .x11 = BitVec.ofNat 64 a := by simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx11]
    have hs6_x12 : s6.getReg .x12 = BitVec.ofNat 64 b := by simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx12]
    have hs6_x13 : s6.getReg .x13 = BitVec.ofNat 64 (8 * ii) := by simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx13]
    have hs6_x14 : s6.getReg .x14 = origA ii := by
      simp only [s6, s5, s4, s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      rw [hs2_addrA]; simp only [s2, s1, getMem_setPC, getMem_setReg]
      exact hA ii hii
    have hs6_x15 : s6.getReg .x15 = 0 := by
      simp only [s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
    have hs6_x16 : s6.getReg .x16 = BitVec.ofNat 64 (8 * (9 - ii - (rem + 1))) := by
      simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]
      have : 9 - ii - (rem + 1) = 0 := by omega
      rw [this]; decide
    have hs6_x17 : s6.getReg .x17 = BitVec.ofNat 64 72 := by simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx17]
    have hs6_x31 : s6.getReg .x31 = BitVec.ofNat 64 (8 * (9 - ii)) := by
      simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
        getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx17, hx13]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show 72 < 2 ^ 64 by decide),
          Nat.mod_eq_of_lt (show 8 * ii < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 8 * (9 - ii) < 2 ^ 64 by omega)]
      have h8 : 8 * (9 - ii) = 72 - 8 * ii := by omega
      omega
    have hmem_s6 : MemEq s s6 := fun _ => by simp only [s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    set baseVal := (∑ i ∈ Finset.range ii, (origA i).toNat * (2 ^ 64) ^ i) *
        (∑ j ∈ Finset.range 9, (origB j).toNat * (2 ^ 64) ^ j)
    have hinv_j0 : readBigU s6 dst + (0 : Word).toNat * (2 ^ 64) ^ (ii + (9 - ii - (rem + 1))) ≡
        baseVal + (origA ii).toNat * (∑ j ∈ Finset.range (9 - ii - (rem + 1)), (origB j).toNat * (2 ^ 64) ^ j) * (2 ^ 64) ^ ii
        [MOD 2 ^ 576] := by
      have hz : 9 - ii - (rem + 1) = 0 := by omega
      rw [hz]; simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul, add_zero]
      have h0n : (0 : Word).toNat = 0 := rfl
      rw [h0n, zero_mul, add_zero]
      have heqU : readBigU s6 dst = readBigU s dst := readBigU_eq_of_limbs fun _ _ => hmem_s6 _
      rw [heqU]; exact hinv
    obtain ⟨s7, hjloop, hpc_s7, hreg_s7, hmem_s7, hval_s7⟩ :=
      bmul_jloop_spec env hdst hb hdb ii hii (origA ii) origB (rem + 1) (by omega) s6 0 baseVal rfl
        hs6_x10 hs6_x11 hs6_x12 hs6_x13 hs6_x14 hs6_x15 hs6_x16 hs6_x17 hs6_x31
        (fun j hj => by rw [show slotLimb s6 b j = slotLimb s b j from hmem_s6 _]; exact hB j hj)
        hinv_j0
    -- Step PC 494..495
    have h6 := step_ADDI (regions := regions) (s := s7) (by decide) hpc_s7 decode_590
    set s8 := (s7.setReg .x13 (s7.getReg .x13 + signExtend12 8)).setPC (pcAddr 591)
    have h7 := step_JAL (regions := regions) (s := s8) (target := 567) (by decide) (by decide) rfl decode_591 (by decide)
    set s9 := (s8.setReg .x0 (pcAddr 592)).setPC (pcAddr 567)
    have hs9_eq : s9 = s8.setPC (pcAddr 567) := rfl
    have hreg_step : RegsEqOutside ClobMul s s9 := by
      intro r hr
      have h13r : r ≠ .x13 := fun h => hr (by subst h; decide)
      simp only [hs9_eq, s8, getReg_setPC, getReg_setReg_ne _ _ h13r]
      have hsub_j : ∀ x : Reg, x ∈ [.x5, .x6, .x7, .x15, .x16, .x28, .x29, .x30] → x ∈ ClobMul := by decide
      have hnotj : r ∉ [.x5, .x6, .x7, .x15, .x16, .x28, .x29, .x30] := fun h => hr (hsub_j r h)
      rw [hreg_s7 r hnotj, hreg_s6 r hr]
    have hmem_step : MemEqOutside dst (dst + 72) s s9 := by
      intro addr ha_out
      simp only [hs9_eq, s8, getMem_setPC, getMem_setReg]
      rw [hmem_s7 addr ha_out, hmem_s6 addr]
    have hs9_x13 : s9.getReg .x13 = BitVec.ofNat 64 (8 * (9 - rem)) := by
      simp only [hs9_eq, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      rw [hreg_s7 .x13 (by decide), hs6_x13]
      have := addr_add8 (base := 8 * ii) (by omega)
      simpa [show 8 * ii + 8 = 8 * (9 - rem) by omega] using this
    have hA_next : ∀ i < 9, slotLimb s9 a i = origA i := by
      intro i hi
      rw [show slotLimb s9 a i = slotLimb s a i from by
        unfold slotLimb; apply hmem_step
        have := ha.base_lt env
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hda with h1' | h1' <;> omega]
      exact hA i hi
    have hB_next : ∀ j < 9, slotLimb s9 b j = origB j := by
      intro j hj
      rw [show slotLimb s9 b j = slotLimb s b j from by
        unfold slotLimb; apply hmem_step
        have := hb.base_lt env
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hdb with h1' | h1' <;> omega]
      exact hB j hj
    -- Show terms with j ≥ 9 - ii vanish mod 2^576 since (2^64)^(ii + j) is divisible by 2^576!
    have hinv_next : readBigU s9 dst ≡
        (∑ i ∈ Finset.range (9 - rem), (origA i).toNat * (2 ^ 64) ^ i) *
        (∑ j ∈ Finset.range 9, (origB j).toNat * (2 ^ 64) ^ j) [MOD 2 ^ 576] := by
      have heq8 : readBigU s9 dst = readBigU s7 dst := rfl
      rw [heq8, show 9 - rem = ii + 1 by omega, Finset.sum_range_succ, add_mul]
      have hsplitB : (∑ j ∈ Finset.range 9, (origB j).toNat * (2 ^ 64) ^ j) =
          (∑ j ∈ Finset.range (9 - ii), (origB j).toNat * (2 ^ 64) ^ j) +
          (∑ j ∈ Finset.Ico (9 - ii) 9, (origB j).toNat * (2 ^ 64) ^ j) := by
        rw [Finset.sum_range_add_sum_Ico _ (by omega)]
      have hdvd : 2 ^ 576 ∣ (origA ii).toNat * (2 ^ 64) ^ ii *
          (∑ j ∈ Finset.Ico (9 - ii) 9, (origB j).toNat * (2 ^ 64) ^ j) := by
        rw [Finset.mul_sum]
        apply Finset.dvd_sum
        intro j hj
        have hj1 := (Finset.mem_Ico.mp hj).1
        have hpow_dvd : 2 ^ 576 ∣ (2 ^ 64) ^ ii * (2 ^ 64) ^ j := by
          rw [← pow_add, ← pow_mul]
          exact Nat.pow_dvd_pow 2 (by omega)
        have hrearr : (origA ii).toNat * (2 ^ 64) ^ ii * ((origB j).toNat * (2 ^ 64) ^ j) =
            (origA ii).toNat * (origB j).toNat * ((2 ^ 64) ^ ii * (2 ^ 64) ^ j) := by ring
        rw [hrearr]
        exact dvd_mul_of_dvd_right hpow_dvd _
      have hmod_tail : baseVal + (origA ii).toNat * (∑ j ∈ Finset.range (9 - ii), (origB j).toNat * (2 ^ 64) ^ j) * (2 ^ 64) ^ ii ≡
          baseVal + (origA ii).toNat * (2 ^ 64) ^ ii * (∑ j ∈ Finset.range 9, (origB j).toNat * (2 ^ 64) ^ j) [MOD 2 ^ 576] := by
        rw [hsplitB, mul_add, ← add_assoc]
        have hcomm : (origA ii).toNat * (∑ j ∈ Finset.range (9 - ii), (origB j).toNat * (2 ^ 64) ^ j) * (2 ^ 64) ^ ii =
            (origA ii).toNat * (2 ^ 64) ^ ii * (∑ j ∈ Finset.range (9 - ii), (origB j).toNat * (2 ^ 64) ^ j) := by ring
        rw [hcomm]
        rcases hdvd with ⟨q, hq⟩
        rw [hq]
        simp [Nat.ModEq, Nat.add_mul_mod_self_left]
      exact hval_s7.trans hmod_tail
    obtain ⟨t, hrec, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
      bmul_iloop_spec env hdst ha hb hda hdb origA origB rem (by omega) s9 retIdx hret rfl
        (by rw [hreg_step .x1 (by decide), hra])
        (by simp only [hs9_eq, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg_s7 .x10 (by decide), hs6_x10])
        (by simp only [hs9_eq, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg_s7 .x11 (by decide), hs6_x11])
        (by simp only [hs9_eq, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg_s7 .x12 (by decide), hs6_x12])
        hs9_x13
        (by simp only [hs9_eq, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg_s7 .x17 (by decide), hs6_x17])
        hA_next hB_next hinv_next
    have htri : (rem + 1) * (rem + 1 + 1) / 2 = rem * (rem + 1) / 2 + (rem + 1) := by
      have : (rem + 1) * (rem + 1 + 1) = rem * (rem + 1) + 2 * (rem + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by decide)]
    refine ⟨t, ((((hpref.trans hjloop).trans h6).trans h7).trans hrec).weaken (by rw [htri]; omega),
      hpc_t, hreg_step.trans hreg_t, hmem_step.trans hmem_t, hval_t⟩

/-- Full specification of `bi_mul(dst, a, b)` (`PC = 464`, returns to `ra`):
    computes `(a * b) mod 2^576` in `≤ 1200` cycles (`dst` disjoint from `a` and `b`; `a = b` allowed!). -/
theorem bi_mul_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {dst a b retIdx : Nat}
    (hdst : ValidSlot regions dst) (ha : ValidSlot regions a) (hb : ValidSlot regions b)
    (hda : SlotDisj dst a) (hdb : SlotDisj dst b) (hret : retIdx < 2 ^ 40)
    (hpc : s.pc = pcAddr PC_bi_mul)
    (hra : s.getReg .x1 = pcAddr retIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 a)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 b) :
    ∃ t : State,
      RunsLe regions s t 1200 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobMul s t ∧
      MemEqOutside dst (dst + 72) s t ∧
      readBigU t dst = (readBigU s a * readBigU s b) % 2 ^ 576 := by
  have hltD := hdst.base_lt env
  have h0 := step_ADDI (regions := regions) (by decide) hpc decode_560
  set s1 := (s.setReg .x5 (s.getReg .x10 + signExtend12 0)).setPC (pcAddr 561)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_561
  set s2 := (s1.setReg .x6 (s1.getReg .x10 + signExtend12 72)).setPC (pcAddr 562)
  have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 (dst + 8 * (9 - 9)) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]
    simpa using addr_add_zero dst (by omega)
  have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (dst + 72) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0]
    exact addr_add72 (base := dst) (by omega)
  obtain ⟨s3, hzloop, hpc_s3, hreg_s3, hmem_s3, hz_s3⟩ :=
    bmul_zloop_spec env hdst 9 le_rfl s2 (by decide) rfl hs2_x5 hs2_x6 (fun _ hi => by omega)
  have h2 := step_ADDI (regions := regions) (s := s3) (by decide) hpc_s3 decode_565
  set s4 := (s3.setReg .x13 (s3.getReg .x0 + signExtend12 0)).setPC (pcAddr 566)
  have h3 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_566
  set s5 := (s4.setReg .x17 (s4.getReg .x0 + signExtend12 72)).setPC (pcAddr 567)
  have hreg_s5 : RegsEqOutside ClobMul s s5 := by
    intro r hr
    have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    have h13 : r ≠ .x13 := fun h => hr (by subst h; decide)
    have h17 : r ≠ .x17 := fun h => hr (by subst h; decide)
    simp only [s5, s4, getReg_setPC, getReg_setReg_ne _ _ h17, getReg_setReg_ne _ _ h13]
    rw [hreg_s3 r (by simp [h5])]
    simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h6, getReg_setReg_ne _ _ h5]
  have hmem_s5 : MemEqOutside dst (dst + 72) s s5 := by
    intro addr ha_out
    simp only [s5, s4, getMem_setPC, getMem_setReg]
    rw [hmem_s3 addr ha_out]
    simp only [s2, s1, getMem_setPC, getMem_setReg]
  have hs5_x13 : s5.getReg .x13 = BitVec.ofNat 64 (8 * (9 - 9)) := by
    simp only [s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hs5_x17 : s5.getReg .x17 = BitVec.ofNat 64 72 := by
    simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hA5 : ∀ i < 9, slotLimb s5 a i = slotLimb s a i := by
    intro i hi; unfold slotLimb; apply hmem_s5
    have := ha.base_lt env
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rcases hda with h1' | h1' <;> omega
  have hB5 : ∀ j < 9, slotLimb s5 b j = slotLimb s b j := by
    intro j hj; unfold slotLimb; apply hmem_s5
    have := hb.base_lt env
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rcases hdb with h1' | h1' <;> omega
  have hinv5 : readBigU s5 dst ≡
      (∑ i ∈ Finset.range (9 - 9), (slotLimb s a i).toNat * (2 ^ 64) ^ i) *
      (∑ j ∈ Finset.range 9, (slotLimb s b j).toNat * (2 ^ 64) ^ j) [MOD 2 ^ 576] := by
    have : readBigU s5 dst = 0 := hz_s3
    simp only [this, Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_mul]; exact Nat.ModEq.refl 0
  obtain ⟨t, hiloop, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
    bmul_iloop_spec env hdst ha hb hda hdb (slotLimb s a) (slotLimb s b) 9 le_rfl s5 retIdx hret rfl
      (by rw [hreg_s5 .x1 (by decide), hra])
      (by simp only [s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg_s3 .x10 (by decide)]; simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha0])
      (by simp only [s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg_s3 .x11 (by decide)]; simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha1])
      (by simp only [s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg_s3 .x12 (by decide)]; simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, ha2])
      hs5_x13 hs5_x17 hA5 hB5 hinv5
  refine ⟨t, (((((h0.trans h1).trans hzloop).trans h2).trans h3).trans hiloop).weaken (by omega),
    hpc_t, hreg_s5.trans hreg_t, hmem_s5.trans hmem_t, hval_t⟩

lemma bi_mul_signed {s t : State} {dst a b : Nat}
    (hu : readBigU t dst = (readBigU s a * readBigU s b) % 2 ^ 576)
    (hfit : Fits9 (readBigS s a * readBigS s b)) :
    readBigS t dst = readBigS s a * readBigS s b := by
  apply readBigS_of_emod hfit
  rw [hu]
  have hmod : (readBigS s a * readBigS s b) % (2 : Int) ^ 576 =
      ((readBigU s a : Int) * (readBigU s b : Int)) % (2 : Int) ^ 576 := by
    rw [Int.mul_emod, readBigS_emod, readBigS_emod]
  rw [hmod]
  push_cast; rfl

end HermiteSVP.LLL.BigInt
