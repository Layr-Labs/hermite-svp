import Submission.RiscvStep
import Submission.CodeDecode

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

def LIMBS : Nat := 20
def SLOT_BYTES : Nat := 160
def NUM_SLOTS : Nat := 313
def MOD20 : Nat := 2 ^ 1280
def HALF20 : Nat := 2 ^ 1279

def slotAddr (s0 slot : Nat) : Nat := s0 + SLOT_BYTES * slot

/-- Scratch memory region validity: all 313 slots of 20 aligned 64-bit limbs
fit inside the permitted scratch region without address wraparound. -/
structure ScratchValid (s0 : Nat) (regions : MemoryRegions) : Prop where
  aligned : s0 % 8 = 0
  inMem : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES
  perm : ∀ slot < NUM_SLOTS, ∀ j < LIMBS,
    regions.permits RiscvArtifact.image (slotAddr s0 slot + 8 * j) 8 false = true ∧
    regions.permits RiscvArtifact.image (slotAddr s0 slot + 8 * j) 8 true = true

theorem ScratchValid.limb_inMem {s0 : Nat} {regions : MemoryRegions}
    (hv : ScratchValid s0 regions) {slot j : Nat} (hs : slot < NUM_SLOTS) (hj : j < LIMBS) :
    slotAddr s0 slot + 8 * j + 8 ≤ MEMORY_BYTES := by
  have h1 := hv.inMem
  unfold slotAddr SLOT_BYTES NUM_SLOTS LIMBS at *
  omega

theorem ScratchValid.limb_aligned {s0 : Nat} {regions : MemoryRegions}
    (hv : ScratchValid s0 regions) (slot j : Nat) :
    (slotAddr s0 slot + 8 * j) % 8 = 0 := by
  have h1 := hv.aligned
  unfold slotAddr SLOT_BYTES
  omega

theorem slot_addr_ne {s0 slot1 slot2 j1 j2 : Nat}
    (hin : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES)
    (hs1 : slot1 < NUM_SLOTS) (hs2 : slot2 < NUM_SLOTS)
    (hj1 : j1 < LIMBS) (hj2 : j2 < LIMBS)
    (hne : slot1 ≠ slot2 ∨ j1 ≠ j2) :
    word (slotAddr s0 slot1 + 8 * j1) ≠ word (slotAddr s0 slot2 + 8 * j2) := by
  intro eq
  have h := congrArg BitVec.toNat eq
  unfold word slotAddr SLOT_BYTES NUM_SLOTS LIMBS MEMORY_BYTES at *
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem slot_addr_outside_scratch {s0 slot j a : Nat}
    (hin : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES)
    (hs : slot < NUM_SLOTS) (hj : j < LIMBS)
    (ha : a < s0) :
    word a ≠ word (slotAddr s0 slot + 8 * j) := by
  intro eq
  have h := congrArg BitVec.toNat eq
  unfold word slotAddr SLOT_BYTES NUM_SLOTS LIMBS MEMORY_BYTES at *
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- Unsigned 1280-bit value of `n` little-endian 64-bit limbs starting at `addr`. -/
def readUN (n : Nat) (mem : Word → Word) (addr : Nat) : Nat :=
  ∑ j ∈ Finset.range n, (mem (word (addr + 8 * j))).toNat * 2 ^ (64 * j)

def readU20 (mem : Word → Word) (addr : Nat) : Nat :=
  readUN LIMBS mem addr

def readS20 (mem : Word → Word) (addr : Nat) : Int :=
  decodeSigned LIMBS (fun j => mem (word (addr + 8 * j)))

theorem readUN_zero (mem : Word → Word) (addr : Nat) : readUN 0 mem addr = 0 := by
  simp [readUN]

theorem readUN_succ (n : Nat) (mem : Word → Word) (addr : Nat) :
    readUN (n + 1) mem addr = readUN n mem addr + (mem (word (addr + 8 * n))).toNat * 2 ^ (64 * n) := by
  simp [readUN, Finset.sum_range_succ]

theorem readUN_lt (n : Nat) (mem : Word → Word) (addr : Nat) :
    readUN n mem addr < 2 ^ (64 * n) := by
  induction n with
  | zero => simp [readUN]
  | succ k ih =>
    rw [readUN_succ]
    have hlimb : (mem (word (addr + 8 * k))).toNat < 2 ^ 64 := BitVec.isLt _
    have hpow : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
      rw [show 64 * (k + 1) = 64 + 64 * k by omega, pow_add]
    rw [hpow]
    have hmul : (mem (word (addr + 8 * k))).toNat * 2 ^ (64 * k) + 2 ^ (64 * k) ≤ 2 ^ 64 * 2 ^ (64 * k) := by
      rw [show (mem (word (addr + 8 * k))).toNat * 2 ^ (64 * k) + 2 ^ (64 * k) =
        ((mem (word (addr + 8 * k))).toNat + 1) * 2 ^ (64 * k) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem readU20_lt (mem : Word → Word) (addr : Nat) :
    readU20 mem addr < MOD20 :=
  readUN_lt LIMBS mem addr

theorem readUN_congr {n : Nat} {m1 m2 : Word → Word} {addr : Nat}
    (h : ∀ j < n, m1 (word (addr + 8 * j)) = m2 (word (addr + 8 * j))) :
    readUN n m1 addr = readUN n m2 addr := by
  unfold readUN
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem readU20_congr {m1 m2 : Word → Word} {addr : Nat}
    (h : ∀ j < LIMBS, m1 (word (addr + 8 * j)) = m2 (word (addr + 8 * j))) :
    readU20 m1 addr = readU20 m2 addr :=
  readUN_congr h

private theorem decodeSigned_eq_unsigned (k : Nat) (f : Nat → BitVec 64) :
    decodeSigned (k + 1) f =
      let u : Nat := ∑ j ∈ Finset.range (k + 1), (f j).toNat * 2 ^ (64 * j)
      if u < 2 ^ (64 * (k + 1) - 1) then (u : Int) else (u : Int) - (2 : Int) ^ (64 * (k + 1)) := by
  induction k generalizing f with
  | zero =>
    simp only [decodeSigned, Finset.range_one, Finset.sum_singleton, Nat.mul_zero, pow_zero,
      Nat.mul_one, Nat.zero_add]
    have hlt : (f 0).toNat < 2 ^ 64 := BitVec.isLt _
    rw [BitVec.toInt_eq_toNat_cond]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · norm_num
  | succ k ih =>
    rw [decodeSigned]
    have htail := ih (fun i => f (i + 1))
    rw [htail]
    set uTail : Nat := ∑ j ∈ Finset.range (k + 1), (f (j + 1)).toNat * 2 ^ (64 * j)
    have hu : ∑ j ∈ Finset.range (k + 1 + 1), (f j).toNat * 2 ^ (64 * j) =
        (f 0).toNat + 2 ^ 64 * uTail := by
      rw [Finset.sum_range_succ']
      simp only [Nat.mul_zero, pow_zero, Nat.mul_one, add_comm ((f 0).toNat)]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show 64 * (j + 1) = 64 + 64 * j by omega, pow_add]
      ring
    rw [hu]
    have hf0 : (f 0).toNat < 2 ^ 64 := BitVec.isLt _
    have hpow1 : 2 ^ (64 * (k + 1 + 1) - 1) = 2 ^ 64 * 2 ^ (64 * (k + 1) - 1) := by
      rw [show 64 * (k + 1 + 1) - 1 = 64 + (64 * (k + 1) - 1) by omega, pow_add]
    have hpow2 : (2 : Int) ^ (64 * (k + 1 + 1)) = 2 ^ 64 * (2 : Int) ^ (64 * (k + 1)) := by
      rw [show 64 * (k + 1 + 1) = 64 + 64 * (k + 1) by omega, pow_add]
    have hiff : (f 0).toNat + 2 ^ 64 * uTail < 2 ^ (64 * (k + 1 + 1) - 1) ↔
        uTail < 2 ^ (64 * (k + 1) - 1) := by
      rw [hpow1]; omega
    dsimp only
    split_ifs with h1 h2 h2
    · push_cast; ring
    · exact absurd (hiff.mpr h1) h2
    · exact absurd (hiff.mp h2) h1
    · rw [hpow2]; push_cast; ring

/-- Golden bridge between unsigned 1280-bit value `readU20` and signed two's complement `readS20`. -/
theorem readS20_eq_readU20 (mem : Word → Word) (addr : Nat) :
    readS20 mem addr =
      if readU20 mem addr < HALF20 then (readU20 mem addr : Int)
      else (readU20 mem addr : Int) - (MOD20 : Int) := by
  have h := decodeSigned_eq_unsigned 19 (fun j => mem (word (addr + 8 * j)))
  dsimp only at h
  have h1 : 64 * (19 + 1) - 1 = 1279 := by decide
  have h2 : 64 * (19 + 1) = 1280 := by decide
  rw [h1, h2] at h
  exact h

theorem MOD20_eq_two_mul_HALF20 : (MOD20 : Int) = 2 * (HALF20 : Int) := by
  unfold MOD20 HALF20
  rw [show (1280 : Nat) = 1 + 1279 by decide, pow_add, pow_one]
  push_cast; ring

theorem HALF20_pos : (0 : Int) < (HALF20 : Int) := by
  unfold HALF20; positivity

theorem readS20_bounds (mem : Word → Word) (addr : Nat) :
    -(HALF20 : Int) ≤ readS20 mem addr ∧ readS20 mem addr < (HALF20 : Int) := by
  rw [readS20_eq_readU20]
  have hlt : (readU20 mem addr : Int) < (MOD20 : Int) := by exact_mod_cast readU20_lt mem addr
  have hmod : (MOD20 : Int) = 2 * (HALF20 : Int) := MOD20_eq_two_mul_HALF20
  have hpos : (0 : Int) < (HALF20 : Int) := HALF20_pos
  set u : Int := (readU20 mem addr : Int)
  set H : Int := (HALF20 : Int)
  split_ifs with h
  · have hltH : u < H := Int.ofNat_lt.mpr h
    have hu0 : 0 ≤ u := Int.natCast_nonneg _
    omega
  · have hgeH : H ≤ u := Int.ofNat_le.mpr (Nat.le_of_not_lt h)
    omega

theorem readS20_modEq (mem : Word → Word) (addr : Nat) :
    ((readU20 mem addr : Int) - readS20 mem addr) % (MOD20 : Int) = 0 := by
  rw [readS20_eq_readU20]
  split_ifs
  · rw [sub_self, Int.zero_emod]
  · rw [sub_sub_cancel, Int.emod_self]

theorem readS20_of_modEq {mem : Word → Word} {addr : Nat} {z : Int}
    (hlo : -(HALF20 : Int) ≤ z) (hhi : z < (HALF20 : Int))
    (hmod : ((readU20 mem addr : Int) - z) % (MOD20 : Int) = 0) :
    readS20 mem addr = z := by
  have ⟨h1, h2⟩ := readS20_bounds mem addr
  have hm := readS20_modEq mem addr
  have hdiff : (readS20 mem addr - z) % (MOD20 : Int) = 0 := by
    have : readS20 mem addr - z = ((readU20 mem addr : Int) - z) - ((readU20 mem addr : Int) - readS20 mem addr) := by ring
    rw [this, Int.sub_emod, hmod, hm, sub_zero, Int.zero_emod]
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiff
  have hmod2 : (MOD20 : Int) = 2 * (HALF20 : Int) := MOD20_eq_two_mul_HALF20
  have hhalf_pos : (0 : Int) < (HALF20 : Int) := HALF20_pos
  set H : Int := (HALF20 : Int)
  set r : Int := readS20 mem addr
  rw [hmod2] at hq
  have hq0 : q = 0 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hneg | hpos
    · have : q ≤ -1 := by omega
      have : 2 * H * q ≤ -2 * H := by nlinarith
      omega
    · have : 1 ≤ q := by omega
      have : 2 * H ≤ 2 * H * q := by nlinarith
      omega
  rw [hq0, mul_zero] at hq
  omega

theorem readS20_congr {m1 m2 : Word → Word} {addr : Nat}
    (h : ∀ j < LIMBS, m1 (word (addr + 8 * j)) = m2 (word (addr + 8 * j))) :
    readS20 m1 addr = readS20 m2 addr := by
  rw [readS20_eq_readU20, readS20_eq_readU20, readU20_congr h]

theorem topLimb_slt_zero_iff (mem : Word → Word) (addr : Nat) :
    BitVec.slt (mem (word (addr + 152))) 0 = true ↔ readS20 mem addr < 0 := by
  rw [readS20_eq_readU20]
  have hlt : readU20 mem addr < MOD20 := readU20_lt mem addr
  have hdecomp : readU20 mem addr = readUN 19 mem addr + (mem (word (addr + 152))).toNat * 2 ^ (64 * 19) := by
    unfold readU20 LIMBS
    rw [readUN_succ]
  have hlo : readUN 19 mem addr < 2 ^ (64 * 19) := readUN_lt 19 mem addr
  have hhalf : HALF20 = 2 ^ 63 * 2 ^ (64 * 19) := by
    unfold HALF20; rw [← pow_add]
  have hslt : BitVec.slt (mem (word (addr + 152))) 0 = true ↔ 2 ^ 63 ≤ (mem (word (addr + 152))).toNat := by
    rw [BitVec.slt_iff_toInt_lt, show (0 : Word).toInt = 0 from rfl, BitVec.toInt_eq_toNat_cond]
    have h264 : (mem (word (addr + 152))).toNat < 2 ^ 64 := BitVec.isLt _
    split_ifs with h
    · constructor <;> omega
    · constructor <;> omega
  rw [hslt]
  have hPpos : 0 < 2 ^ (64 * 19) := by positivity
  set P : Nat := 2 ^ (64 * 19)
  set lo : Nat := readUN 19 mem addr
  set top : Nat := (mem (word (addr + 152))).toNat
  set u : Nat := readU20 mem addr
  have hcmp : u < HALF20 ↔ top < 2 ^ 63 := by
    rw [hdecomp, hhalf]
    constructor
    · intro h
      by_contra hge
      have hge' : 2 ^ 63 ≤ top := by omega
      have hmul : 2 ^ 63 * P ≤ top * P := Nat.mul_le_mul_right P hge'
      omega
    · intro h
      have hle : top + 1 ≤ 2 ^ 63 := by omega
      have hmul : (top + 1) * P ≤ 2 ^ 63 * P := Nat.mul_le_mul_right P hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  have hmod2 : (MOD20 : Int) = 2 * (HALF20 : Int) := MOD20_eq_two_mul_HALF20
  have hposH : (0 : Int) < (HALF20 : Int) := HALF20_pos
  have hltM : (u : Int) < (MOD20 : Int) := by exact_mod_cast hlt
  set H : Int := (HALF20 : Int)
  split_ifs with h
  · constructor
    · intro hge; exact absurd (hcmp.mp h) (by omega)
    · intro hneg; have : (0 : Int) ≤ (u : Int) := Int.natCast_nonneg _; omega
  · constructor
    · intro _; omega
    · intro _; exact Nat.le_of_not_lt (mt hcmp.mpr h)

/-- Helper: 64-bit addition with carry-in `c ∈ {0, 1}`. -/
theorem bv64_adc (x y : Word) (c : Nat) (hc : c ≤ 1) :
    let s1 := x + y
    let c1 : Word := if BitVec.ult s1 x then 1 else 0
    let s2 := s1 + word c
    let c2 : Word := if BitVec.ult s2 s1 then 1 else 0
    let cout := c1 ||| c2
    cout.toNat ≤ 1 ∧ s2.toNat + cout.toNat * 2 ^ 64 = x.toNat + y.toNat + c := by
  dsimp only
  have hx : x.toNat < 2 ^ 64 := BitVec.isLt x
  have hy : y.toNat < 2 ^ 64 := BitVec.isLt y
  have hc_eq : (word c).toNat = c := by unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs1 : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 64 := BitVec.toNat_add x y
  have hs2 : ((x + y) + word c).toNat = ((x + y).toNat + c) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hc_eq]
  have hu1 : BitVec.ult (x + y) x = true ↔ 2 ^ 64 ≤ x.toNat + y.toNat := by
    simp only [BitVec.ult, decide_eq_true_eq, hs1]; omega
  have hu2 : BitVec.ult ((x + y) + word c) (x + y) = true ↔ 2 ^ 64 ≤ (x + y).toNat + c := by
    simp only [BitVec.ult, decide_eq_true_eq, hs2]; omega
  by_cases h1 : BitVec.ult (x + y) x = true
  · by_cases h2 : BitVec.ult ((x + y) + word c) (x + y) = true
    · have := hu1.mp h1; have := hu2.mp h2; omega
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      have h1' := hu1.mp h1
      have h2' : (x + y).toNat + c < 2 ^ 64 := by
        by_contra hge; exact h2 (hu2.mpr (by omega))
      have hor : ((1 : Word) ||| (0 : Word)).toNat = 1 := by decide
      rw [hor]; refine ⟨by decide, ?_⟩; omega
  · by_cases h2 : BitVec.ult ((x + y) + word c) (x + y) = true
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      have h1' : x.toNat + y.toNat < 2 ^ 64 := by
        by_contra hge; exact h1 (hu1.mpr (by omega))
      have h2' := hu2.mp h2
      have hor : ((0 : Word) ||| (1 : Word)).toNat = 1 := by decide
      rw [hor]; refine ⟨by decide, ?_⟩; omega
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      have h1' : x.toNat + y.toNat < 2 ^ 64 := by
        by_contra hge; exact h1 (hu1.mpr (by omega))
      have h2' : (x + y).toNat + c < 2 ^ 64 := by
        by_contra hge; exact h2 (hu2.mpr (by omega))
      have hor : ((0 : Word) ||| (0 : Word)).toNat = 0 := by decide
      rw [hor]; refine ⟨by decide, ?_⟩; omega

/-- Helper: 64-bit subtraction with borrow-in `b ∈ {0, 1}`. -/
theorem bv64_sbb (x y : Word) (b : Nat) (hb : b ≤ 1) :
    let b1 : Word := if BitVec.ult x y then 1 else 0
    let d1 := x - y
    let b2 : Word := if BitVec.ult d1 (word b) then 1 else 0
    let d2 := d1 - word b
    let bout := b1 ||| b2
    bout.toNat ≤ 1 ∧ d2.toNat + y.toNat + b = x.toNat + bout.toNat * 2 ^ 64 := by
  dsimp only
  have hx : x.toNat < 2 ^ 64 := BitVec.isLt x
  have hy : y.toNat < 2 ^ 64 := BitVec.isLt y
  have hb_eq : (word b).toNat = b := by unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hd1 : (x - y).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 := BitVec.toNat_sub x y
  have hd2 : ((x - y) - word b).toNat = (2 ^ 64 - b + (x - y).toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, hb_eq]
  have hu1 : BitVec.ult x y = true ↔ x.toNat < y.toNat := by simp [BitVec.ult]
  have hu2 : BitVec.ult (x - y) (word b) = true ↔ (x - y).toNat < b := by
    simp [BitVec.ult, hb_eq]
  by_cases h1 : BitVec.ult x y = true
  · by_cases h2 : BitVec.ult (x - y) (word b) = true
    · have := hu1.mp h1; have := hu2.mp h2; omega
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      have h1' := hu1.mp h1
      have h2' : b ≤ (x - y).toNat := by by_contra hlt; exact h2 (hu2.mpr (by omega))
      have hor : ((1 : Word) ||| (0 : Word)).toNat = 1 := by decide
      rw [hor]; refine ⟨by decide, ?_⟩; omega
  · by_cases h2 : BitVec.ult (x - y) (word b) = true
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      have h1' : y.toNat ≤ x.toNat := by by_contra hlt; exact h1 (hu1.mpr (by omega))
      have h2' := hu2.mp h2
      have hor : ((0 : Word) ||| (1 : Word)).toNat = 1 := by decide
      rw [hor]; refine ⟨by decide, ?_⟩; omega
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      have h1' : y.toNat ≤ x.toNat := by by_contra hlt; exact h1 (hu1.mpr (by omega))
      have h2' : b ≤ (x - y).toNat := by by_contra hlt; exact h2 (hu2.mpr (by omega))
      have hor : ((0 : Word) ||| (0 : Word)).toNat = 0 := by decide
      rw [hor]; refine ⟨by decide, ?_⟩; omega

/-- Helper: 64-bit unsigned multiply (`MUL` and `MULHU`) exact 128-bit identity. -/
theorem bv64_mul_wide (x y : Word) :
    (x * y).toNat + (rv64_mulhu x y).toNat * 2 ^ 64 = x.toNat * y.toNat := by
  have hx : x.toNat < 2 ^ 64 := BitVec.isLt x
  have hy : y.toNat < 2 ^ 64 := BitVec.isLt y
  rw [BitVec.toNat_mul]
  unfold rv64_mulhu
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  have hlt : x.toNat * y.toNat < 2 ^ 128 := by
    have h128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [h128]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have hdivlt : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    rw [← pow_add]; exact hlt)
  have h1 : x.toNat % 2 ^ 128 = x.toNat := Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))
  have h2 : y.toNat % 2 ^ 128 = y.toNat := Nat.mod_eq_of_lt (Nat.lt_trans hy (by decide))
  rw [h1, h2, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hdivlt]
  have := Nat.mod_add_div (x.toNat * y.toNat) (2 ^ 64)
  linarith

private theorem nat_two_mul_or_one (n : Nat) : (2 * n) ||| 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    simp [show (2 * n) / 2 = n by omega, show (2 * n + 1) / 2 = n by omega]

/-- Helper: 64-bit shift-left by 1 with carry-in `c ∈ {0, 1}`. -/
theorem bv64_shl1 (x : Word) (c : Nat) (hc : c ≤ 1) :
    let cout := x >>> 63
    let y := (x <<< 1) ||| word c
    cout.toNat ≤ 1 ∧ y.toNat + cout.toNat * 2 ^ 64 = 2 * x.toNat + c := by
  dsimp only
  have hx : x.toNat < 2 ^ 64 := BitVec.isLt x
  have hc_eq : (word c).toNat = c := by unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcout : (x >>> 63).toNat = x.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hshl : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]
  have hor : ((x <<< 1) ||| word c).toNat = (x <<< 1).toNat + c := by
    rw [BitVec.toNat_or, hc_eq]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · simp
    · have heven : (x <<< 1).toNat % 2 = 0 := by rw [hshl]; omega
      have hdiv : (x <<< 1).toNat = 2 * ((x <<< 1).toNat / 2) := by omega
      rw [hdiv, nat_two_mul_or_one]
  rw [hcout, hor, hshl]
  omega

/-- Registers preserved by every leaf BigInt20 subroutine (`gp, tp, s0..s11`). -/
def LeafRegsPreserved (s1 s2 : State) : Prop :=
  s2.getReg .x3 = s1.getReg .x3 ∧
  s2.getReg .x4 = s1.getReg .x4 ∧
  s2.getReg .x8 = s1.getReg .x8 ∧
  s2.getReg .x9 = s1.getReg .x9 ∧
  s2.getReg .x18 = s1.getReg .x18 ∧
  s2.getReg .x19 = s1.getReg .x19 ∧
  s2.getReg .x20 = s1.getReg .x20 ∧
  s2.getReg .x21 = s1.getReg .x21 ∧
  s2.getReg .x22 = s1.getReg .x22 ∧
  s2.getReg .x23 = s1.getReg .x23 ∧
  s2.getReg .x24 = s1.getReg .x24 ∧
  s2.getReg .x25 = s1.getReg .x25 ∧
  s2.getReg .x26 = s1.getReg .x26 ∧
  s2.getReg .x27 = s1.getReg .x27

theorem LeafRegsPreserved.refl (s : State) : LeafRegsPreserved s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem LeafRegsPreserved.trans {s1 s2 s3 : State}
    (h1 : LeafRegsPreserved s1 s2) (h2 : LeafRegsPreserved s2 s3) :
    LeafRegsPreserved s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Memory frame: `s2` agrees with `s1` everywhere outside the 20 limbs of `dstSlot`. -/
def MemOnlySlot (s0 dstSlot : Nat) (s1 s2 : State) : Prop :=
  ∀ a : Word, (∀ j < LIMBS, a ≠ word (slotAddr s0 dstSlot + 8 * j)) → s2.getMem a = s1.getMem a

theorem MemOnlySlot.readU20_other {s0 dstSlot otherSlot : Nat} {s1 s2 : State}
    (hin : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES)
    (hdst : dstSlot < NUM_SLOTS) (hoth : otherSlot < NUM_SLOTS) (hne : otherSlot ≠ dstSlot)
    (hmem : MemOnlySlot s0 dstSlot s1 s2) :
    readU20 s2.getMem (slotAddr s0 otherSlot) = readU20 s1.getMem (slotAddr s0 otherSlot) := by
  apply readU20_congr
  intro j hj
  exact hmem _ (fun j2 hj2 => slot_addr_ne hin hoth hdst hj hj2 (Or.inl hne))

theorem MemOnlySlot.readS20_other {s0 dstSlot otherSlot : Nat} {s1 s2 : State}
    (hin : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES)
    (hdst : dstSlot < NUM_SLOTS) (hoth : otherSlot < NUM_SLOTS) (hne : otherSlot ≠ dstSlot)
    (hmem : MemOnlySlot s0 dstSlot s1 s2) :
    readS20 s2.getMem (slotAddr s0 otherSlot) = readS20 s1.getMem (slotAddr s0 otherSlot) := by
  rw [readS20_eq_readU20, readS20_eq_readU20, hmem.readU20_other hin hdst hoth hne]

-- ============================================================================
-- General `n`-limb signed decoding (`n = 5`, `n = 10`, etc.) for Fast SVP
-- ============================================================================

def readSN (n : Nat) (mem : Word → Word) (addr : Nat) : Int :=
  decodeSigned n (fun j => mem (word (addr + 8 * j)))

theorem readSN_eq_readUN {n : Nat} (hn : 0 < n) (mem : Word → Word) (addr : Nat) :
    readSN n mem addr =
      if readUN n mem addr < 2 ^ (64 * n - 1) then (readUN n mem addr : Int)
      else (readUN n mem addr : Int) - (2 : Int) ^ (64 * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact decodeSigned_eq_unsigned m (fun j => mem (word (addr + 8 * j)))

theorem readSN_congr {n : Nat} {m1 m2 : Word → Word} {addr : Nat}
    (h : ∀ j < n, m1 (word (addr + 8 * j)) = m2 (word (addr + 8 * j))) :
    readSN n m1 addr = readSN n m2 addr := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [readSN_eq_readUN (Nat.succ_pos m), readSN_eq_readUN (Nat.succ_pos m), readUN_congr h]

theorem readSN_bounds {n : Nat} (hn : 0 < n) (mem : Word → Word) (addr : Nat) :
    -((2 : Int) ^ (64 * n - 1)) ≤ readSN n mem addr ∧ readSN n mem addr < (2 : Int) ^ (64 * n - 1) := by
  rw [readSN_eq_readUN hn]
  have hlt : (readUN n mem addr : Int) < (2 : Int) ^ (64 * n) := by exact_mod_cast readUN_lt n mem addr
  have hmod : (2 : Int) ^ (64 * n) = 2 * (2 : Int) ^ (64 * n - 1) := by
    conv_lhs => rw [show 64 * n = 1 + (64 * n - 1) by omega, pow_add, pow_one]
  set u : Int := (readUN n mem addr : Int)
  set H : Int := (2 : Int) ^ (64 * n - 1)
  have hpos : (0 : Int) < H := by dsimp only [H]; positivity
  split_ifs with h
  · have hltH : u < H := Int.ofNat_lt.mpr h
    have hu0 : 0 ≤ u := Int.natCast_nonneg _
    omega
  · have hgeH : H ≤ u := Int.ofNat_le.mpr (Nat.le_of_not_lt h)
    omega

theorem readSN_modEq {n : Nat} (hn : 0 < n) (mem : Word → Word) (addr : Nat) :
    ((readUN n mem addr : Int) - readSN n mem addr) % ((2 : Int) ^ (64 * n)) = 0 := by
  rw [readSN_eq_readUN hn]
  split_ifs
  · rw [sub_self, Int.zero_emod]
  · rw [sub_sub_cancel, Int.emod_self]

theorem readSN_of_modEq {n : Nat} (hn : 0 < n) {mem : Word → Word} {addr : Nat} {z : Int}
    (hlo : -((2 : Int) ^ (64 * n - 1)) ≤ z) (hhi : z < (2 : Int) ^ (64 * n - 1))
    (hmod : ((readUN n mem addr : Int) - z) % ((2 : Int) ^ (64 * n)) = 0) :
    readSN n mem addr = z := by
  have ⟨h1, h2⟩ := readSN_bounds hn mem addr
  have hm := readSN_modEq hn mem addr
  have hdiff : (readSN n mem addr - z) % ((2 : Int) ^ (64 * n)) = 0 := by
    have : readSN n mem addr - z = ((readUN n mem addr : Int) - z) - ((readUN n mem addr : Int) - readSN n mem addr) := by ring
    rw [this, Int.sub_emod, hmod, hm, sub_zero, Int.zero_emod]
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiff
  have hmod2 : (2 : Int) ^ (64 * n) = 2 * (2 : Int) ^ (64 * n - 1) := by
    conv_lhs => rw [show 64 * n = 1 + (64 * n - 1) by omega, pow_add, pow_one]
  set H : Int := (2 : Int) ^ (64 * n - 1)
  have hhalf_pos : (0 : Int) < H := by dsimp only [H]; positivity
  set r : Int := readSN n mem addr
  rw [hmod2] at hq
  have hq0 : q = 0 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hneg | hpos
    · have : q ≤ -1 := by omega
      have : 2 * H * q ≤ -2 * H := by nlinarith
      omega
    · have : 1 ≤ q := by omega
      have : 2 * H ≤ 2 * H * q := by nlinarith
      omega
  rw [hq0, mul_zero] at hq
  omega

theorem readUN_modEq_of_le {n m : Nat} (hnm : n ≤ m) (mem : Word → Word) (addr : Nat) :
    ((readUN n mem addr : Int) - (readUN m mem addr : Int)) % ((2 : Int) ^ (64 * n)) = 0 := by
  induction m with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; rw [sub_self, Int.zero_emod]
  | succ m ih =>
    by_cases heq : n = m + 1
    · subst heq; rw [sub_self, Int.zero_emod]
    · have hle : n ≤ m := by omega
      have ih' := ih hle
      rw [readUN_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : Int) ^ (64 * m) = (2 : Int) ^ (64 * n) * (2 : Int) ^ (64 * (m - n)) := by
        rw [← pow_add]; congr 1; omega
      have hsub : (readUN n mem addr : Int) - ((readUN m mem addr : Int) +
          ((mem (word (addr + 8 * m))).toNat : Int) * (2 : Int) ^ (64 * m)) =
          ((readUN n mem addr : Int) - (readUN m mem addr : Int)) -
          (2 : Int) ^ (64 * n) * (((mem (word (addr + 8 * m))).toNat : Int) * (2 : Int) ^ (64 * (m - n))) := by
        rw [hpow]; ring
      rw [hsub, Int.sub_emod, ih', Int.mul_emod_right, sub_zero, Int.zero_emod]

theorem readUN_modEq_readU20 {n : Nat} (hn : n ≤ LIMBS) (mem : Word → Word) (addr : Nat) :
    ((readUN n mem addr : Int) - (readU20 mem addr : Int)) % ((2 : Int) ^ (64 * n)) = 0 :=
  readUN_modEq_of_le hn mem addr

theorem readSN_eq_readS20 {n : Nat} (hn0 : 0 < n) (hn : n ≤ LIMBS) (mem : Word → Word) (addr : Nat)
    (hlo : -((2 : Int) ^ (64 * n - 1)) ≤ readS20 mem addr)
    (hhi : readS20 mem addr < (2 : Int) ^ (64 * n - 1)) :
    readSN n mem addr = readS20 mem addr := by
  apply readSN_of_modEq hn0 hlo hhi
  have h1 := readUN_modEq_readU20 hn mem addr
  have h2 := readS20_modEq mem addr
  have hdvd : (2 : Int) ^ (64 * n) ∣ (MOD20 : Int) := by
    unfold MOD20
    have : (1280 : Nat) = 64 * n + (1280 - 64 * n) := by unfold LIMBS at hn; omega
    rw [this, pow_add]; push_cast; exact dvd_mul_right _ _
  have h2' : ((readU20 mem addr : Int) - readS20 mem addr) % ((2 : Int) ^ (64 * n)) = 0 :=
    Int.emod_eq_zero_of_dvd (dvd_trans hdvd (Int.dvd_of_emod_eq_zero h2))
  have hcomb : ((readUN n mem addr : Int) - readS20 mem addr) =
      ((readUN n mem addr : Int) - (readU20 mem addr : Int)) + ((readU20 mem addr : Int) - readS20 mem addr) := by ring
  rw [hcomb, Int.add_emod, h1, h2', add_zero, Int.zero_emod]

theorem topLimbN_slt_zero_iff {n : Nat} (hn : 0 < n) (mem : Word → Word) (addr : Nat) :
    BitVec.slt (mem (word (addr + 8 * (n - 1)))) 0 = true ↔ readSN n mem addr < 0 := by
  rw [readSN_eq_readUN hn]
  have hlt : readUN n mem addr < 2 ^ (64 * n) := readUN_lt n mem addr
  have hdecomp : readUN n mem addr = readUN (n - 1) mem addr + (mem (word (addr + 8 * (n - 1)))).toNat * 2 ^ (64 * (n - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa using readUN_succ m mem addr
  have hlo : readUN (n - 1) mem addr < 2 ^ (64 * (n - 1)) := readUN_lt (n - 1) mem addr
  have hhalf : 2 ^ (64 * n - 1) = 2 ^ 63 * 2 ^ (64 * (n - 1)) := by
    rw [← pow_add]; congr 1; omega
  have hslt : BitVec.slt (mem (word (addr + 8 * (n - 1)))) 0 = true ↔ 2 ^ 63 ≤ (mem (word (addr + 8 * (n - 1)))).toNat := by
    rw [BitVec.slt_iff_toInt_lt, show (0 : Word).toInt = 0 from rfl, BitVec.toInt_eq_toNat_cond]
    have h264 : (mem (word (addr + 8 * (n - 1)))).toNat < 2 ^ 64 := BitVec.isLt _
    split_ifs <;> (constructor <;> omega)
  rw [hslt]
  have hPpos : 0 < 2 ^ (64 * (n - 1)) := by positivity
  set P : Nat := 2 ^ (64 * (n - 1))
  set lo : Nat := readUN (n - 1) mem addr
  set top : Nat := (mem (word (addr + 8 * (n - 1)))).toNat
  set u : Nat := readUN n mem addr
  have hcmp : u < 2 ^ (64 * n - 1) ↔ top < 2 ^ 63 := by
    rw [hdecomp, hhalf]
    constructor
    · intro h; by_contra hge
      have : 2 ^ 63 * P ≤ top * P := Nat.mul_le_mul_right P (by omega)
      omega
    · intro h
      have : (top + 1) * P ≤ 2 ^ 63 * P := Nat.mul_le_mul_right P (by omega)
      have : top * P + P ≤ 2 ^ 63 * P := by linarith
      omega
  have hltI : (u : Int) < (2 : Int) ^ (64 * n) := by exact_mod_cast hlt
  split_ifs with h
  · constructor
    · intro hge; exact absurd (hcmp.mp h) (by omega)
    · intro hneg; omega
  · constructor
    · intro _; omega
    · intro _; have := mt hcmp.mpr h; omega

theorem MemOnlySlot.readUN_other {n : Nat} (hn : n ≤ LIMBS) {s0 dstSlot otherSlot : Nat} {s1 s2 : State}
    (hin : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES)
    (hdst : dstSlot < NUM_SLOTS) (hoth : otherSlot < NUM_SLOTS) (hne : otherSlot ≠ dstSlot)
    (hmem : MemOnlySlot s0 dstSlot s1 s2) :
    readUN n s2.getMem (slotAddr s0 otherSlot) = readUN n s1.getMem (slotAddr s0 otherSlot) := by
  apply readUN_congr
  intro j hj
  exact hmem _ (fun j2 hj2 => slot_addr_ne hin hoth hdst (lt_of_lt_of_le hj hn) hj2 (Or.inl hne))

theorem MemOnlySlot.readSN_other {n : Nat} (hn : n ≤ LIMBS) {s0 dstSlot otherSlot : Nat} {s1 s2 : State}
    (hin : s0 + SLOT_BYTES * NUM_SLOTS ≤ MEMORY_BYTES)
    (hdst : dstSlot < NUM_SLOTS) (hoth : otherSlot < NUM_SLOTS) (hne : otherSlot ≠ dstSlot)
    (hmem : MemOnlySlot s0 dstSlot s1 s2) :
    readSN n s2.getMem (slotAddr s0 otherSlot) = readSN n s1.getMem (slotAddr s0 otherSlot) := by
  apply readSN_congr
  intro j hj
  exact hmem _ (fun j2 hj2 => slot_addr_ne hin hoth hdst (lt_of_lt_of_le hj hn) hj2 (Or.inl hne))

end HermiteSVP.LLL12
