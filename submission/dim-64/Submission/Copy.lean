import Submission.Input

set_option maxRecDepth 1000000

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- `x6` holds the input row stride `8k` and `x7` the output stride `8 * limbs`
taken from `a4`. Each trip copies one signed coordinate into the low limb of
its output slot, writes the sign extension into the upper limb, advances both
pointers, and decrements the row count.

With two-limb slots (precisions five through sixty-four) the decoded value is
`low.toNat + 2^64 * sign.toInt = low.toInt`. With one-limb slots (precisions
at most four) the stride is eight, the upper-limb store of row `i` lands on
the low limb of row `i + 1`, which overwrites it, and the final row's upper
store lands in the first eight bytes of reserved scratch. Only the low limbs
are decoded, so the output is still the first column. The final ECALL is a
HALT. -/
def image : Image := ⟨[
    0x00361313,
    0x00371393,
    0x00367493,
    0x02660633,
    0x00a60633,
    0x0014f813,
    0x0014d893,
    0x00080e63,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x007585b3,
    0x00650533,
    0x02088a63,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x007585b3,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x007585b3,
    0x00650533,
    0x06c50463,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x007585b3,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x007585b3,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x007585b3,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x007585b3,
    0x00650533,
    0xfac510e3,
    0x00100293,
    0x00000513,
    0x00000073
  ], []⟩

/-! # Unrolled (x2) first-column copy for dim-64.

Entry registers: `a0 = x10` input base, `a1 = x11` output base, `a2 = x12` the
dimension `k`, `a4 = x14` the output limb count `L` (one or two through 64).

```
1000 slli x6, a2, 3      x6 = 8k           input row stride
1004 slli x7, a4, 3      x7 = 8L           output slot stride
1008 add  x16, x7, x7    x16 = 16L         (pair stride, unused by the proof)
100c andi x9, a2, 1      parity of k
1010 mul  a2, a2, x6     a2 = 8k*k         (2 cycles)
1014 add  a2, a2, a0     a2 = input end pointer
1018 beq  x9, x0, +32    even k -> 1038
101c ld   x8, 8(a0)      odd k: one single row first
1020 srai x9, x8, 63
1024 sd   x9, 8(a1)
1028 sd   x8, 0(a1)
102c add  a0, a0, x6
1030 add  a1, a1, x7
1034 beq  a0, a2, +56    k = 1 -> 106c
1038 ld   x8, 8(a0)      pair loop (two rows per iteration, 13 cycles)
103c srai x9, x8, 63
1040 sd   x9, 8(a1)
1044 sd   x8, 0(a1)
1048 add  a1, a1, x7
104c add  a0, a0, x6
1050 ld   x8, 8(a0)
1054 srai x9, x8, 63
1058 sd   x9, 8(a1)
105c sd   x8, 0(a1)
1060 add  a1, a1, x7
1064 add  a0, a0, x6
1068 bne  a0, a2, -48
106c addi t0, x0, 1
1070 addi a0, x0, 0
1074 ecall
```

Cycles: prologue `1+1+1+1+2+1+1 = 8`; each pair `13`; odd pre-row `6+1 = 7`;
epilogue `3`. So `W(k) = 13k/2 + 11` for even `k` and `13(k-1)/2 + 18` for odd `k`;
the maximum at `k = 64` is `428`. -/

/-- Through sixty-four every precision uses one or two output limbs per slot:
one limb for `p ≤ 4` and two limbs from five on. -/
theorem outputLimbs_one_or_two {p : Nat} (hp : p ≤ 64) :
    outputLimbs p 34359738360 1 = 1 ∨ outputLimbs p 34359738360 1 = 2 := by
  interval_cases p <;> decide

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)

/-- Row `row` of the output buffer with `L` limbs per slot. -/
private def destination (L n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * (L * row)

private abbrev word := BitVec.ofNat 64

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

/-- With one or two limbs per slot a row occupies at most sixteen bytes. -/
private theorem dest_upper {L n j : Nat} (hL : L ≤ 2) (dims : n ≤ 64) (hj : j < n) :
    destination L n j + 16 < MEMORY_BYTES := by
  have hn2 : n * n ≤ 4096 := by nlinarith
  have hj' : L * j ≤ 128 := Nat.le_trans (Nat.mul_le_mul hL (Nat.le_of_lt hj)) (by omega)
  unfold destination MEMORY_BYTES DIMENSION_INPUT_BASE
  have hb : (8 : Nat) * 4096 + 16 + 2097152 + 8 + 8 * 4096 < 2 ^ 64 := by decide
  have e1 : 8 * (L * j) ≤ 8 * 128 := Nat.mul_le_mul_left 8 hj'
  have e2 : 8 * (n * n) ≤ 8 * 4096 := Nat.mul_le_mul_left 8 hn2
  omega

private theorem source_upper (n i : Nat) (dims : n ≤ 64) (hi : i < n) :
    source n i + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + n * n) := by
  have h2 : n * n ≤ 4096 := by nlinarith [dims]
  have h3 : n * i < n * n := Nat.mul_lt_mul_of_pos_left hi (by omega)
  unfold source DIMENSION_INPUT_BASE
  have e2 : 8 * (n * n) ≤ 8 * 4096 := Nat.mul_le_mul_left 8 h2
  have e3 : 8 * (n * i) < 8 * (n * n) := Nat.mul_lt_mul_of_pos_left h3 (by decide)
  omega

private theorem address_bounds {L n i j : Nat} (hL : L ≤ 2) (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination L n j ∧ destination L n j + 16 < MEMORY_BYTES := by
  refine ⟨?_, dest_upper hL dims hj⟩
  have h1 := source_upper n i dims hi
  have h3 : n * i < n * n := Nat.mul_lt_mul_of_pos_left hi (by omega)
  have h3' : n * i + 1 ≤ n * n := by omega
  unfold source destination DIMENSION_INPUT_BASE
  have e3 : 8 * (n * i + 1) ≤ 8 * (n * n) := Nat.mul_le_mul_left 8 h3'
  omega

private theorem destination_lt64 {L n j : Nat} (hL : L ≤ 2) (dims : n ≤ 64) (hj : j < n) :
    destination L n j + 16 < 2 ^ 64 := by
  have h := dest_upper hL dims hj
  unfold MEMORY_BYTES at h
  exact h

private theorem destination_aligned (L n row : Nat) : destination L n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  have : 8 * (L * row) % 8 = 0 := Nat.mul_mod_right _ _
  omega

private theorem input_end_lt64 (n : Nat) (dims : n ≤ 64) :
    DIMENSION_INPUT_BASE + 8 * (1 + n * n) < 2 ^ 64 := by
  have h3 : 8 * (1 + n * n) ≤ 8 * (1 + 64 * 64) :=
    Nat.mul_le_mul_left 8 (Nat.add_le_add_left (Nat.mul_le_mul dims dims) 1)
  unfold DIMENSION_INPUT_BASE
  omega

private theorem source_lt64 (n i : Nat) (dims : n ≤ 64) (hi : i < n) : source n i < 2 ^ 64 := by
  have h := source_upper n i dims hi
  have h2 : DIMENSION_INPUT_BASE + 8 * (1 + 64 * 64) < 2 ^ 64 := by decide
  have h3 : 8 * (1 + n * n) ≤ 8 * (1 + 64 * 64) := Nat.mul_le_mul_left 8 (Nat.add_le_add_left (Nat.mul_le_mul dims dims) 1)
  have h4 : source n i + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 64 * 64) := h.trans (Nat.add_le_add_left h3 _)
  linarith

private theorem source_ne_destination {L n i j : Nat} (hL : L ≤ 2) (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination L n j) := by
  obtain ⟨h, _⟩ := address_bounds hL dims hi hj
  have hs := source_lt64 n i dims hi
  have hd : destination L n j < 2 ^ 64 := by
    have h := destination_lt64 hL dims hj; linarith
  apply encoded_ne hs hd
  linarith

private theorem destination_ne {L n i j : Nat} (hL : 0 < L) (hL2 : L ≤ 2) (dims : n ≤ 64) (hi : i < n) (hj : j < n)
    (hne : i ≠ j) : word (destination L n i) ≠ word (destination L n j) := by
  have h1 : destination L n i < 2 ^ 64 := by
    have h := destination_lt64 hL2 dims hi; linarith
  have h2 : destination L n j < 2 ^ 64 := by
    have h := destination_lt64 hL2 dims hj; linarith
  apply encoded_ne h1 h2
  unfold destination
  intro heq
  have h3 : 8 * (L * i) = 8 * (L * j) := by omega
  have h4 : L * i = L * j := Nat.eq_of_mul_eq_mul_left (by decide) h3
  exact hne (Nat.eq_of_mul_eq_mul_left hL h4)

/-- The upper limb of row `j` is never the start of an earlier or equal row
(for one limb per slot it is the start of row `j + 1`), and the upper limb of
row `i` is never the upper limb of a different row `j`. -/
private theorem high_ne_destination {L n i j : Nat} (hL : 0 < L) (hL2 : L ≤ 2) (dims : n ≤ 64) (hi : i < n) (hj : j < n)
    (hle : i ≤ j) :
    word (destination L n j + 8) ≠ word (destination L n i) ∧ (i ≠ j → word (destination L n i + 8) ≠ word (destination L n j + 8)) := by
  have h1 : destination L n i + 8 < 2 ^ 64 := by
    have h := destination_lt64 hL2 dims hi; linarith
  have hi0 : destination L n i < 2 ^ 64 := by
    have h := destination_lt64 hL2 dims hi; linarith
  have h2' : destination L n j + 8 < 2 ^ 64 := by
    have h := destination_lt64 hL2 dims hj; linarith
  constructor
  · apply encoded_ne h2' hi0
    unfold destination
    intro heq
    rcases Nat.lt_or_ge L 2 with hL1 | hL1
    · have eL : L = 1 := by omega
      subst L
      have h : i = j + 1 := by omega
      omega
    · have eL : L = 2 := by omega
      subst L
      omega
  · intro hne
    apply encoded_ne h1 h2'
    unfold destination
    intro heq
    have h3 : 8 * (L * i) = 8 * (L * j) := by omega
    have h4 : L * i = L * j := Nat.eq_of_mul_eq_mul_left (by decide) h3
    exact hne (Nat.eq_of_mul_eq_mul_left hL h4)

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (L n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, regions.permits image (word (destination L n i)).toNat 8 true = true
  storeHigh : ∀ i < n, regions.permits image (word (destination L n i + 8)).toNat 8 true = true

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

/-- Every store of the loop lands in a permitted region. For one-limb slots the
upper store of the last row lands in the first eight bytes of scratch, which
`room` guarantees to exist. -/
private theorem copyAccess {p n L : Nat} (hn : n ≤ p) (hp : p ≤ 64) (ow : outputLimbs p 34359738360 1 = L)
    (hL : 0 < L) (hL2 : L ≤ 2) (S : Nat) (room : 64 ≤ S - fixedSpaceBits p n image 34359738360 1) :
    CopyAccess L n (dimensionRegions p n image S 34359738360 1) := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have dims : n ≤ 64 := by omega
  constructor
  · intro i hi
    have haddr : source n i < 2^64 := source_lt64 n i dims hi
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      simp only [regionContains, source, inputBytes, iw, decide_eq_true_eq]
      have h1 := source_upper n i dims hi
      have hm : n * i + n ≤ n * n := by
        have := Nat.mul_le_mul_left n (show i + 1 ≤ n by omega)
        calc n * i + n = n * (i + 1) := by ring
          _ ≤ n * n := this
      omega
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have haddr : destination L n i < 2^64 := by
      have h := destination_lt64 hL2 dims hi; linarith
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 34359738360 1)
        (destination L n i) 8 = true := by
      simp only [regionContains, outputBytes, ow, riscvDimensionOutputBase, inputBytes, iw, decide_eq_true_eq]
      unfold destination DIMENSION_INPUT_BASE
      have hm : L * (i + 1) ≤ L * n := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hi)
      rw [Nat.mul_add, Nat.mul_one] at hm
      have heq : 8 * n * L = 8 * (L * n) := by ring
      omega
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have haddr : destination L n i + 8 < 2^64 := by
      have h := destination_lt64 hL2 dims hi; linarith
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    have inOutput : L * i + 2 ≤ L * n →
        (dimensionRegions p n image S 34359738360 1).permits image (destination L n i + 8) 8 true = true := by
      intro hbound
      have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 34359738360 1)
          (destination L n i + 8) 8 = true := by
        simp only [regionContains, outputBytes, ow, riscvDimensionOutputBase, inputBytes, iw, decide_eq_true_eq]
        unfold destination DIMENSION_INPUT_BASE
        have hm : 8 * (L * i + 2) ≤ 8 * (L * n) := Nat.mul_le_mul_left 8 hbound
        have heq : 8 * n * L = 8 * (L * n) := by ring
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    rcases Nat.lt_or_ge L 2 with hL1 | hL1
    · have eL : L = 1 := by omega
      rw [eL] at ow inOutput haddr ⊢
      by_cases last : i = n - 1
      · have allowed : regionContains
            (riscvDimensionOutputBase p n + outputBytes p n 34359738360 1, (S - fixedSpaceBits p n image 34359738360 1) / 8)
            (destination 1 n i + 8) 8 = true := by
          simp only [regionContains, outputBytes, ow, riscvDimensionOutputBase, inputBytes, iw,
            decide_eq_true_eq, Nat.mul_one, Nat.one_mul]
          unfold destination DIMENSION_INPUT_BASE
          omega
        simp [MemoryRegions.permits, dimensionRegions, allowed]
      · apply inOutput
        have hi' : i + 1 ≤ n := by omega
        omega
    · have eL : L = 2 := by omega
      rw [eL] at ow inOutput haddr ⊢
      apply inOutput
      have hi' : i + 1 ≤ n := by omega
      omega

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem toInt_mod (v : Int) :
    (BitVec.ofInt 64 v).toInt = v % 18446744073709551616 -
      (if v % 18446744073709551616 ≥ 9223372036854775808 then 18446744073709551616 else 0) := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_emod]
  norm_num

/-- Sign extension of a nonnegative word is zero. -/
private theorem sign_nonneg (v : Int) (h : 0 ≤ v) (h2 : v < 9223372036854775808) :
    (BitVec.ofInt 64 v).sshiftRight 63 = 0#64 := by
  simp only [BitVec.sshiftRight]
  rw [toInt_mod, Int.shiftRight_eq_div_pow]
  norm_num
  rw [if_neg (show ¬ 9223372036854775808 ≤ v % 18446744073709551616 from by omega), Int.sub_zero]
  have : v % 18446744073709551616 / 9223372036854775808 = 0 := by omega
  rw [this]; rfl

/-- Sign extension of a negative word is all ones. -/
private theorem sign_negative (v : Int) (h : -9223372036854775808 < v) (h2 : v < 0) :
    (BitVec.ofInt 64 v).sshiftRight 63 = -1#64 := by
  simp only [BitVec.sshiftRight]
  rw [toInt_mod, Int.shiftRight_eq_div_pow]
  norm_num
  rw [if_pos (show 9223372036854775808 ≤ v % 18446744073709551616 from by omega)]
  have : (v % 18446744073709551616 - 18446744073709551616) / 9223372036854775808 = -1 := by omega
  rw [this]; rfl

/-- With a sign-extended low limb and its sign in the high limb,
`decodeSigned 2` returns the original integer. -/
private theorem decode_two (v : Int) (hl : v.natAbs < 2 ^ 32) :
    ((BitVec.ofInt 64 v).toNat : Int) + (2^64 : Int) * ((BitVec.ofInt 64 v).sshiftRight 63).toInt = v := by
  have hlt32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [hlt32] at hl
  have hbound : -4294967296 < v ∧ v < 4294967296 := by
    by_cases hn : 0 ≤ v
    · have e : (v.natAbs : Int) = v := Int.natAbs_of_nonneg hn
      have : (v : Int) < 4294967296 := by omega
      omega
    · push_neg at hn
      have e : ((-v).natAbs : Int) = -v := Int.natAbs_of_nonneg (by omega)
      have hnab : v.natAbs = (-v).natAbs := (Int.natAbs_neg v).symm
      have : (-v : Int) < 4294967296 := by omega
      omega
  by_cases h : 0 ≤ v
  · rw [sign_nonneg v h (by omega)]
    norm_num
    omega
  · push_neg at h
    rw [sign_negative v (by omega) h]
    have hm : (-1#64 : BitVec 64).toInt = -1 := by decide
    rw [hm]
    rw [BitVec.toNat_ofInt]
    norm_num
    omega

/-- With a single signed limb `decodeSigned 1` returns the original integer. -/
private theorem decode_one (v : Int) (hl : v.natAbs < 2 ^ 32) : (BitVec.ofInt 64 v).toInt = v := by
  have hlt32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [hlt32] at hl
  have hbound : -4294967296 < v ∧ v < 4294967296 := by
    by_cases hn : 0 ≤ v
    · have e : (v.natAbs : Int) = v := Int.natAbs_of_nonneg hn
      have : (v : Int) < 4294967296 := by omega
      omega
    · push_neg at hn
      have e : ((-v).natAbs : Int) = -v := Int.natAbs_of_nonneg (by omega)
      have hnab : v.natAbs = (-v).natAbs := (Int.natAbs_neg v).symm
      have : (-v : Int) < 4294967296 := by omega
      omega
  rw [toInt_mod]
  by_cases h : 0 ≤ v
  · have : v % 18446744073709551616 = v := by omega
    rw [this, if_neg (by omega), Int.sub_zero]
  · push_neg at h
    have : v % 18446744073709551616 = v + 18446744073709551616 := by omega
    rw [this, if_pos (by omega)]
    omega

private theorem decrement {n i : Nat} (hi : i < n) :
    word (n - i) + signExtend12 (-1) = word (n - (i + 1)) := by
  unfold word
  rw [show n - i = (n - (i + 1)) + 1 by omega, BitVec.ofNat_add]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 1 + signExtend12 (-1) = 0#64 from rfl, BitVec.add_zero]

/-- Registers and memory at a row boundary. All source words are preserved.
The copied prefix of the output holds exactly the corresponding source words;
with two-limb slots the upper limbs hold the sign extensions. -/
private structure RowState (L n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  strideIn : s.getReg .x6 = word (8 * n)
  strideOut : s.getReg .x7 = word (8 * L)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination L n index)
  stop : s.getReg .x12 = word (DIMENSION_INPUT_BASE + 8 * (n * n))
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination L n i.val)) = input i
  high : L = 2 → ∀ i : Fin n, i.val < index →
    s.getMem (word (destination L n i.val + 8)) = (input i).sshiftRight 63

private def rowInstr : Fin 6 → Instruction :=
  ![.base (.LD .x8 .x10 8), .base (.SRAI .x9 .x8 63), .base (.SD .x11 .x9 8),
    .base (.SD .x11 .x8 0), .base (.ADD .x11 .x11 .x7), .base (.ADD .x10 .x10 .x6)]

private theorem code_at (i : Nat) (w : Nat) (ins : Instruction)
    (h : decodeInstruction w = some ins) (hw : (image.code[i]?) = some w) :
    (image.code[i]?).bind decodeInstruction = some ins := by
  rw [hw]; exact h

private theorem pc_step (a : Nat) : BitVec.ofNat 64 a + 4 = BitVec.ofNat 64 (a + 4) := by
  rw [BitVec.ofNat_add]; rfl

private theorem pc_add24 (a : Nat) : BitVec.ofNat 64 a + 24 = BitVec.ofNat 64 (a + 24) := by
  rw [BitVec.ofNat_add]; rfl

private theorem pc_add28 (a : Nat) : BitVec.ofNat 64 a + 28 = BitVec.ofNat 64 (a + 28) := by
  rw [BitVec.ofNat_add]; rfl

private theorem pc_add56 (a : Nat) : BitVec.ofNat 64 a + 56 = BitVec.ofNat 64 (a + 56) := by
  rw [BitVec.ofNat_add]; rfl

/-- `RowState` plus the control point: the quad-loop head (after the entry guard) while rows remain,
the epilogue once every row is copied. -/
private structure AtRow (L n index : Nat) (input : Fin n → Word) (s : State) : Prop extends
    RowState L n index input s where
  pc : s.pc = if index < n then 0x1070 else 0x10d4

/-- The six straight-line instructions that copy the row at `s.getReg .x10` to
`s.getReg .x11` and advance both pointers (destination first, then source).
`idx` is the image index of the `ld` and `at` its PC. Used for the odd leading
row and (twice) for a pair. -/
private theorem row_body {L n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (hi : index < n) (row : RowState L n index input s)
    (idx : Nat) (idxlt : idx + 6 < 2 ^ 40) (hcode : ∀ k : Fin 6, (image.code[idx + k]?).bind decodeInstruction = some (rowInstr k))
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    ∃ next, GuardedRuns regions image s next 6 6 ∧ RowState L n (index + 1) input next ∧ next.pc = s.pc + 24 ∧
      ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → next.getReg r = s.getReg r := by
  let s1 := execInstrBr s (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x9 .x8 63)
  let s3 := execInstrBr s2 (.SD .x11 .x9 8)
  let s4 := execInstrBr s3 (.SD .x11 .x8 0)
  let s5 := execInstrBr s4 (.ADD .x11 .x11 .x7)
  let next := execInstrBr s5 (.ADD .x10 .x10 .x6)
  have at1 : s1.pc = s.pc + 4 := rfl
  have at1' : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) := by
    rw [at1, pat, pc_step]; exact congrArg (BitVec.ofNat 64) (by omega)
  have at2 : s2.pc = s1.pc + 4 := rfl
  have at2' : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 2)) := by
    rw [at2, at1', pc_step]; exact congrArg (BitVec.ofNat 64) (by omega)
  have at3 : s3.pc = s2.pc + 4 := rfl
  have at3' : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 3)) := by
    rw [at3, at2', pc_step]; exact congrArg (BitVec.ofNat 64) (by omega)
  have at4 : s4.pc = s3.pc + 4 := rfl
  have at4' : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 4)) := by
    rw [at4, at3', pc_step]; exact congrArg (BitVec.ofNat 64) (by omega)
  have at5 : s5.pc = s4.pc + 4 := rfl
  have at5' : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 5)) := by
    rw [at5, at4', pc_step]; exact congrArg (BitVec.ofNat 64) (by omega)

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; unfold source
    change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; ring
  have storeMem : destination L n index + 16 ≤ MEMORY_BYTES :=
    Nat.le_of_lt (dest_upper hL2 dims hi)
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]
    apply access_word
    · have h1 := source_upper n index dims hi
      have h2 := input_end_lt64 n dims
      unfold MEMORY_BYTES
      linarith
    · have : source n index % 8 = 0 := by unfold source DIMENSION_INPUT_BASE; omega
      omega
  have storeOK : accessValid (s.getReg .x11 + 8#64) 8 = true := by
    rw [row.dst]
    change accessValid (BitVec.ofNat 64 (destination L n index) + 8#64) 8 = true
    rw [← BitVec.ofNat_add]
    apply access_word
    · linarith [storeMem]
    · have : destination L n index % 8 = 0 := destination_aligned _ _ _
      omega
  have storeLowOK : accessValid (s.getReg .x11) 8 = true := by
    rw [row.dst]
    exact access_word (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) storeMem)
      (destination_aligned _ _ _)
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s idx (.base (.LD .x8 .x10 8)) (by omega) pat (by exact hcode ⟨0, by decide⟩))
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 (idx + 1) (.base (.SRAI .x9 .x8 63)) ((by omega : idx + 1 < idx + 6).trans idxlt) at1' (by exact hcode ⟨1, by decide⟩)) rfl rfl
  have storeHigh : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 (idx + 2) (.base (.SD .x11 .x9 8)) ((by omega : idx + 2 < idx + 6).trans idxlt) at2' (by exact hcode ⟨2, by decide⟩))
    · change regions.permits image (s2.getReg .x11 + 8#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 8#64).toNat 8 true = true
      have eq : s.getReg .x11 + 8#64 = word (destination L n index + 8) := by
        rw [row.dst, word, ← BitVec.ofNat_add]
      rw [eq]
      exact access.storeHigh index hi
    change (if accessValid (s.getReg .x11 + 8#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have store : GuardedRuns regions image s3 s4 1 1 := by
    have same : s3.getReg .x11 = s.getReg .x11 := by
      change (s.setReg .x8 (s.getMem (s.getReg .x10 + signExtend12 8#12))).getReg .x11 = _
      simp [MachineState.getReg, MachineState.setReg]
    apply GuardedRuns.ordinary (fetch_of_code image s3 (idx + 3) (.base (.SD .x11 .x8 0)) ((by omega : idx + 3 < idx + 6).trans idxlt) at3' (by exact hcode ⟨3, by decide⟩))
    · change regions.permits image (s3.getReg .x11 + 0#64).toNat 8 true = true
      rw [same, BitVec.add_zero, row.dst]; exact access.store index hi
    change (if accessValid (s3.getReg .x11 + 0#64) 8 then some s4 else none) = _
    rw [same, BitVec.add_zero, storeLowOK]; rfl
  have advanceDst : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 (idx + 4) (.base (.ADD .x11 .x11 .x7)) ((by omega : idx + 4 < idx + 6).trans idxlt) at4' (by exact hcode ⟨4, by decide⟩)) rfl rfl
  have advanceSrc : GuardedRuns regions image s5 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 (idx + 5) (.base (.ADD .x10 .x10 .x6)) ((by omega : idx + 5 < idx + 6).trans idxlt) at5' (by exact hcode ⟨5, by decide⟩)) rfl rfl
  have signReg : s2.getReg .x9 = (input ⟨index, hi⟩).sshiftRight 63 := by
    have h8 : s1.getReg .x8 = input ⟨index, hi⟩ := by
      change (s.setReg .x8 (s.getMem (s.getReg .x10 + signExtend12 8#12))).getReg .x8 = _
      simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, eq_self_iff_true]
      change MachineState.getMem s (s.getReg .x10 + 8) = _
      rw [srcWord, row.inputs ⟨index, hi⟩]
    change (s1.setReg .x9 (BitVec.sshiftRight (s1.getReg .x8) 63)).getReg .x9 = _
    simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, eq_self_iff_true, ite_true]
    exact congrArg (fun w : Word => w.sshiftRight 63) h8
  have nextRegs (r : Reg) (h : r ≠ .x10) : next.getReg r = s5.getReg r := by
    cases r <;> simp [next, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC] <;>
      try exact absurd rfl h
  have nextX10 : next.getReg .x10 = s5.getReg .x10 + s5.getReg .x6 := by
    simp [next, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  have nextMem : ∀ w : Word, next.getMem w =
    (if w = word (destination L n index + 8) then (input ⟨index, hi⟩).sshiftRight 63
    else (if w = word (destination L n index) then input ⟨index, hi⟩ else s.getMem w)) := by
    intro w
    have m6 : next.getMem w = s4.getMem w := by simp [next, s5, execInstrBr]
    rw [m6]
    have h8' : s3.getReg .x8 = input ⟨index, hi⟩ := by
      change (s2.setMem (s2.getReg .x11 + signExtend12 8#12) (s2.getReg .x9)).getReg .x8 = _
      simp only [MachineState.getReg, MachineState.setReg]
      change (s1.setReg .x9 (BitVec.sshiftRight (s1.getReg .x8) 63)).getReg .x8 = _
      simp only [MachineState.getReg, MachineState.setReg]
      change (s.setReg .x8 (s.getMem (s.getReg .x10 + signExtend12 8#12))).getReg .x8 = _
      simp only [MachineState.getReg, MachineState.setReg]
      change MachineState.getMem s (s.getReg .x10 + signExtend12 8#12) = _
      rw [show signExtend12 8#12 = 8#64 from rfl]
      change MachineState.getMem s (s.getReg .x10 + 8) = _
      rw [srcWord, row.inputs ⟨index, hi⟩]
    have e8 : signExtend12 8#12 = 8#64 := by decide
    have e0 : signExtend12 0#12 = 0#64 := by decide
    show MachineState.getMem ((s.setMem (s.getReg .x11 + signExtend12 8#12) (s2.getReg .x9)).setMem
        (s.getReg .x11 + signExtend12 0#12) (s3.getReg .x8)) w = _
    rw [h8', e8, e0, readMem_writeMem, BitVec.add_zero]
    rw [row.dst]
    have hne : word (destination L n index) ≠ word (destination L n index + 8) :=
      (high_ne_destination hL hL2 dims hi hi (Nat.le_refl _)).1.symm
    have hiW : word (destination L n index + 8) = word (destination L n index) + 8#64 := by
      simp only [word, BitVec.ofNat_add]
    have hne' : word (destination L n index) + 8#64 ≠ word (destination L n index) := by
      rw [← hiW]; exact (high_ne_destination hL hL2 dims hi hi (Nat.le_refl _)).1
    rw [readMem_writeMem, hiW]
    by_cases hhigh : w = word (destination L n index) + 8#64
    · rw [if_pos hhigh, if_pos hhigh, hhigh, if_neg hne']
      exact signReg
    · rw [if_neg hhigh]
      by_cases hlow : w = word (destination L n index)
      · rw [if_pos hlow, if_neg hhigh]
      · rw [if_neg hlow, if_neg hhigh]
  refine ⟨next, load.thenDo shift |>.thenDo storeHigh |>.thenDo store |>.thenDo advanceDst |>.thenDo advanceSrc, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [nextRegs _ (by decide)]; exact row.strideIn
  · rw [nextRegs _ (by decide)]; exact row.strideOut
  · rw [nextX10]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.strideIn, ← BitVec.ofNat_add]; apply congrArg word; ring_nf
  · rw [nextRegs _ (by decide)]; change s.getReg .x11 + s.getReg .x7 = _
    rw [row.dst, row.strideOut, ← BitVec.ofNat_add]; apply congrArg word
    unfold destination; ring_nf
  · rw [nextRegs _ (by decide)]; exact row.stop
  · intro i; rw [nextMem]
    simp only [if_neg (source_ne_destination hL2 dims i.isLt hi)]
    have hne : word (source n i.val) ≠ word (destination L n index + 8) := by
      have hs := source_lt64 n i.val dims i.isLt
      have h8 : destination L n index + 8 < 2^64 := by
        have h := destination_lt64 hL2 dims hi; linarith
      apply encoded_ne hs h8
      obtain ⟨h, _⟩ := address_bounds hL2 dims i.isLt hi
      linarith
    rw [if_neg hne, row.inputs]
  · intro i earlier; by_cases same : i.val = index
    · subst index; rw [nextMem, if_neg (by
          intro h; have := (high_ne_destination hL hL2 dims hi hi (Nat.le_refl _)).1; exact this h.symm),
          if_pos (by rfl)]
    · have ne : word (destination L n i.val) ≠ word (destination L n index) :=
        destination_ne hL hL2 dims i.isLt hi same
      have neH : word (destination L n i.val) ≠ word (destination L n index + 8) := fun h =>
        (high_ne_destination hL hL2 dims i.isLt hi (by omega)).1 h.symm
      rw [nextMem, if_neg neH, if_neg ne, row.outputs i (by omega)]
  · intro two i earlier; subst L
    by_cases same : i.val = index
    · subst index; rw [nextMem, if_pos (by rfl)]
    · have ne : word (destination 2 n i.val + 8) ≠ word (destination 2 n index + 8) :=
        (high_ne_destination (L := 2) (by decide : 0 < 2) (by decide : 2 ≤ 2) dims i.isLt hi (by omega)).2 (fun h => same h)
      have neL : word (destination 2 n i.val + 8) ≠ word (destination 2 n index) := by
        have h1 : destination 2 n i.val + 8 < 2 ^ 64 := by
          have h := destination_lt64 (L := 2) (by decide : 2 ≤ 2) dims i.isLt; linarith
        have h2 : destination 2 n index < 2 ^ 64 := by
          have h := destination_lt64 (L := 2) (by decide : 2 ≤ 2) dims hi; linarith
        apply encoded_ne h1 h2
        unfold destination
        omega
      rw [nextMem, if_neg ne, if_neg neL, row.high rfl i (by omega)]
  have pcmem : next.pc = s.pc + 24 := by
    have h : next.pc = ((((((s.pc + 4)+4)+4)+4)+4)+4) := rfl
    rw [h]; simp only [BitVec.add_assoc]; norm_num
  · refine ⟨pcmem, ?_⟩
    intro r h8 h9 h10 h11
    cases r
    all_goals try exact absurd rfl h8
    all_goals try exact absurd rfl h9
    all_goals try exact absurd rfl h10
    all_goals try exact absurd rfl h11
    all_goals simp [next, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg,
      MachineState.getMem, MachineState.setMem, MachineState.setPC]

private theorem codeRow (idx : Nat) (h : ∀ k < 6, image.code[idx + k]? = image.code[8 + k % 6]?) :
    ∀ k : Fin 6, (image.code[idx + k]?).bind decodeInstruction = some (rowInstr k) := by
  intro k
  have hh := h k.val k.isLt
  fin_cases k <;> (simp only [Nat.reduceMod] at hh; rw [hh]; rfl)

/-- One row from image index `idx`, with absolute end PC and register preservation. -/
private theorem rowb {L n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (hi : index < n) (row : RowState L n index input s)
    (idx : Nat) (idxlt : idx + 6 < 2 ^ 40) (hcode : ∀ k < 6, image.code[idx + k]? = image.code[8 + k % 6]?)
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    ∃ next, GuardedRuns regions image s next 6 6 ∧ RowState L n (index + 1) input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 6)) ∧
      ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → next.getReg r = s.getReg r := by
  obtain ⟨next, body, row', pcm, keep⟩ := row_body access hL hL2 dims hi row idx idxlt (codeRow idx hcode) pat
  have hpc : next.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 6)) := by
    rw [pcm, pat, pc_add24]; congr 1 <;> omega
  exact ⟨next, body, row', hpc, keep⟩

/-- `count` consecutive rows from index `idx`: `6·count` cycles, ends at index `idx + 6·count`. -/
private theorem rows_block {L n index count : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (hlt : index + count ≤ n) (row : RowState L n index input s)
    (idx : Nat) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) (idxlt : idx + 6 * count < 2 ^ 40)
    (hcode : ∀ k < 6 * count, image.code[idx + k]? = image.code[8 + k % 6]?) :
    ∃ next, GuardedRuns regions image s next (6 * count) (6 * count) ∧
      RowState L n (index + count) input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 6 * count)) := by
  induction count generalizing index idx s with
  | zero => exact ⟨s, GuardedRuns.zero regions image s, row, pat⟩
  | succ count ih =>
    obtain ⟨mid, first, row1, pcm, keep⟩ := rowb access hL hL2 dims (by omega) row idx (by omega) (fun k hk => hcode k (by omega)) pat
    have pcmem : mid.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 6)) := pcm
    have step : ∀ k < 6 * count, image.code[idx + 6 + k]? = image.code[8 + k % 6]? := by
      intro k hk; have h := hcode (6 + k) (by omega); have hm : (6 + k) % 6 = k % 6 := by omega
      rw [hm] at h; simpa only [Nat.add_assoc] using h
    have ilt : idx + 6 + 6 * count < 2 ^ 40 := by omega
    obtain ⟨next, rest, row2, pcm2⟩ := ih (index := index + 1) (s := mid) (by omega) row1 (idx + 6) pcmem ilt step
    refine ⟨next, ?_, ?_, ?_⟩
    · simpa [Nat.mul_add, Nat.mul_one, Nat.add_comm] using first.thenDo rest
    · simpa only [Nat.add_assoc, Nat.add_comm count 1] using row2
    · rw [pcm2] <;> try (congr 1 <;> omega)

/-- The guarded leading-row branch at index `bidx` with the bit clear: skips one row to `bidx + 7`. -/
private theorem skip_taken {L n index bidx : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (bit : Reg) (hb : bit ≠ Reg.x0)
    (row : RowState L n index input s) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * bidx))
    (hbranch : (image.code[bidx]?).bind decodeInstruction = some (.base (.BEQ bit .x0 28)))
    (bidxlt : bidx + 7 < 2 ^ 40) (hbit : s.getReg bit = s.getReg Reg.x0) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ RowState L n index input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 7)) ∧
      ∀ r : Reg, next.getReg r = s.getReg r := by
  let next := execInstrBr s (.BEQ bit .x0 28)
  have branch : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s bidx (.base (.BEQ bit .x0 28)) (by omega) pat hbranch) rfl rfl
  have nextRegs (r : Reg) : next.getReg r = s.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem : ∀ w : Word, next.getMem w = s.getMem w := by
    intro w; dsimp [next, execInstrBr]; split <;> simp
  have pcNext : next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 7)) := by
    simp only [next, execInstrBr, MachineState.setPC, beq_iff_eq, hbit, ite_true, pat]
    change BitVec.ofNat 64 (4096 + 4 * bidx) + (signExtend13 28) = _
    rw [show (signExtend13 28) = (28 : BitVec 64) from rfl, pc_add28]; congr 1 <;> omega
  have rs : RowState L n index input next := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [nextRegs, nextMem] <;> solve
      | exact row.strideIn | exact row.strideOut | exact row.src | exact row.dst | exact row.stop
      | exact row.inputs | exact row.outputs | exact row.high
  exact ⟨next, branch, rs, pcNext, nextRegs⟩

/-- The guarded leading-row branch at index `bidx` with the bit set: falls through one row (seven cycles). -/
private theorem skip_fall {L n index bidx : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (hlt : index < n) (bit : Reg)
    (row : RowState L n index input s) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * bidx))
    (hbranch : (image.code[bidx]?).bind decodeInstruction = some (.base (.BEQ bit .x0 28)))
    (bidxlt : bidx + 7 < 2 ^ 40) (hbit : s.getReg bit ≠ s.getReg Reg.x0)
    (hc : ∀ k < 6, image.code[bidx + 1 + k]? = image.code[8 + k % 6]?) :
    ∃ next, GuardedRuns regions image s next 7 7 ∧ RowState L n (index + 1) input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 7)) ∧
      ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → next.getReg r = s.getReg r := by
  let after := execInstrBr s (.BEQ bit .x0 28)
  have branch : GuardedRuns regions image s after 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s bidx (.base (.BEQ bit .x0 28)) (by omega) pat hbranch) rfl rfl
  have afterRegs (r : Reg) : after.getReg r = s.getReg r := by
    dsimp [after, execInstrBr]; split <;> simp
  have afterMem : ∀ w : Word, after.getMem w = s.getMem w := by
    intro w; dsimp [after, execInstrBr]; split <;> simp
  have pcAfter : after.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 1)) := by
    simp only [after, execInstrBr, MachineState.setPC, beq_iff_eq]
    rw [if_neg hbit]
    simp only []
    rw [pat, pc_step] <;> (congr 1 <;> omega)
  have rs : RowState L n index input after := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [afterRegs, afterMem] <;> solve
      | exact row.strideIn | exact row.strideOut | exact row.src | exact row.dst | exact row.stop
      | exact row.inputs | exact row.outputs | exact row.high
  obtain ⟨next, body, row', pcm, keep⟩ := rowb access hL hL2 dims hlt rs (bidx + 1) (by omega) hc pcAfter
  have hpc : next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 7)) := by rw [pcm] <;> try (congr 1 <;> omega)
  exact ⟨next, branch.thenDo body, row', hpc, fun r h8 h9 h10 h11 => (afterRegs r) ▸ keep r h8 h9 h10 h11⟩

private theorem pc_add52 (a : Nat) : BitVec.ofNat 64 a + 52 = BitVec.ofNat 64 (a + 52) := by
  rw [BitVec.ofNat_add]; rfl

private theorem pc_add104 (a : Nat) : BitVec.ofNat 64 a + 104 = BitVec.ofNat 64 (a + 104) := by
  rw [BitVec.ofNat_add]; rfl

/-- The pair rows at 15..26 are two copies of the row at 8..13. -/
private theorem pair_rows_code (k : Nat) (hk : k < 12) : image.code[15 + k]? = image.code[8 + k % 6]? := by
  interval_cases k <;> decide

/-- Four rows at 28..51 are copies of the row at 8..13. -/
private theorem loop_rows_code (k : Nat) (hk : k < 24) : image.code[28 + k]? = image.code[8 + k % 6]? := by
  interval_cases k <;> decide

/-- The guarded branch at `bidx` skipping a twelve-word pair (to `bidx + 13`). -/
private theorem skip_pair_taken {L n index bidx : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (bit : Reg) (hb : bit ≠ Reg.x0)
    (row : RowState L n index input s) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * bidx))
    (hbranch : (image.code[bidx]?).bind decodeInstruction = some (.base (.BEQ bit .x0 52)))
    (bidxlt : bidx + 13 < 2 ^ 40) (hbit : s.getReg bit = s.getReg Reg.x0) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ RowState L n index input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 13)) := by
  let next := execInstrBr s (.BEQ bit .x0 52)
  have branch : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s bidx (.base (.BEQ bit .x0 52)) (by omega) pat hbranch) rfl rfl
  have nextRegs (r : Reg) : next.getReg r = s.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem : ∀ w : Word, next.getMem w = s.getMem w := by
    intro w; dsimp [next, execInstrBr]; split <;> simp
  have pcNext : next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 13)) := by
    simp only [next, execInstrBr, MachineState.setPC, beq_iff_eq, hbit, if_true, pat]
    change BitVec.ofNat 64 (4096 + 4 * bidx) + (signExtend13 52) = _
    rw [show (signExtend13 52) = (52 : BitVec 64) from rfl, pc_add52]; congr 1 <;> omega
  have rs : RowState L n index input next := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [nextRegs, nextMem] <;> solve
      | exact row.strideIn | exact row.strideOut | exact row.src | exact row.dst | exact row.stop
      | exact row.inputs | exact row.outputs | exact row.high
  exact ⟨next, branch, rs, pcNext⟩

/-- The guarded branch at `bidx` with the bit set: falls through a pair (thirteen cycles). -/
private theorem skip_pair_fall {L n index bidx : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (hlt : index + 2 ≤ n) (bit : Reg)
    (row : RowState L n index input s) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * bidx))
    (hbranch : (image.code[bidx]?).bind decodeInstruction = some (.base (.BEQ bit .x0 52)))
    (bidxlt : bidx + 13 < 2 ^ 40) (hbit : s.getReg bit ≠ s.getReg Reg.x0)
    (hcode : ∀ k < 12, image.code[bidx + 1 + k]? = image.code[8 + k % 6]?) :
    ∃ next, GuardedRuns regions image s next 13 13 ∧ RowState L n (index + 2) input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 13)) := by
  let after := execInstrBr s (.BEQ bit .x0 52)
  have branch : GuardedRuns regions image s after 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s bidx (.base (.BEQ bit .x0 52)) (by omega) pat hbranch) rfl rfl
  have afterRegs (r : Reg) : after.getReg r = s.getReg r := by
    dsimp [after, execInstrBr]; split <;> simp
  have afterMem : ∀ w : Word, after.getMem w = s.getMem w := by
    intro w; dsimp [after, execInstrBr]; split <;> simp
  have pcAfter : after.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 1)) := by
    simp only [after, execInstrBr, MachineState.setPC, beq_iff_eq]
    rw [if_neg hbit]
    simp only []
    rw [pat, pc_step] <;> (congr 1 <;> omega)
  have rs : RowState L n index input after := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [afterRegs, afterMem] <;> solve
      | exact row.strideIn | exact row.strideOut | exact row.src | exact row.dst | exact row.stop
      | exact row.inputs | exact row.outputs | exact row.high
  obtain ⟨next, body, row2, pcm⟩ := rows_block access hL hL2 dims (by omega) rs (bidx + 1) pcAfter
      (by omega) hcode
  have hpc : next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 13)) := by rw [pcm] <;> try (congr 1 <;> omega)
  exact ⟨next, branch.thenDo body, row2, hpc⟩
private theorem src_ne_stop {n i : Nat} (dims : n ≤ 64) (hi : i ≤ n) (hne : i ≠ n) :
    word (DIMENSION_INPUT_BASE + 8 * (n * i)) ≠ word (DIMENSION_INPUT_BASE + 8 * (n * n)) := by
  have hb : DIMENSION_INPUT_BASE + 8 * (n * n) < 2 ^ 64 := by
    have := input_end_lt64 n dims; omega
  have hlt : n * i < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hlt8 : 8 * (n * i) < 8 * (n * n) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have h1 : DIMENSION_INPUT_BASE + 8 * (n * i) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt hlt8) DIMENSION_INPUT_BASE) hb
  exact encoded_ne h1 hb (Nat.ne_of_lt (Nat.add_lt_add_left hlt8 _))

private theorem src_eq_stop {n i : Nat} (heq : i = n) :
    word (DIMENSION_INPUT_BASE + 8 * (n * i)) = word (DIMENSION_INPUT_BASE + 8 * (n * n)) := by
  rw [heq]

/-- One quad: four rows then the `bne` back to the loop head (index 28). -/
private theorem quad_step {L n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (hi : index + 4 ≤ n) (row : AtRow L n index input s) :
    ∃ next, GuardedRuns regions image s next 25 25 ∧ AtRow L n (index + 4) input next := by
  obtain ⟨row, pat⟩ := row
  obtain ⟨pre, body, row, pcm⟩ := rows_block access hL hL2 dims hi row 28
      (by rw [pat, if_pos (by omega)]; decide) (by decide) loop_rows_code
  let next := execInstrBr pre (.BNE .x10 .x12 (-96))
  have branch : GuardedRuns regions image pre next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image pre 52 (.base (.BNE .x10 .x12 (-96))) (by decide) pcm rfl) rfl rfl
  have pcNext : next.pc = if index + 4 < n then 0x1070 else 0x10d4 := by
    simp only [next, execInstrBr, MachineState.setPC, bne_iff_ne]
    rw [row.src, row.stop, pcm]
    split
    · next h =>
        have m : index + 4 < n := by
          by_cases m : index + 4 < n
          · exact m
          · exact (h (src_eq_stop (by have := Nat.le_of_not_gt m; omega))).elim
        rw [if_pos m]
        change BitVec.ofNat 64 (0x1000 + 4 * 52) + BitVec.signExtend 64 (-96 : BitVec 13) = _
        decide
    · next h =>
        rw [if_neg (fun m => h (src_ne_stop dims hi (by omega)))]
        change BitVec.ofNat 64 (0x1000 + 4 * 52) + 4 = _
        decide
  have nextRegs (r : Reg) : next.getReg r = pre.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem : ∀ w : Word, next.getMem w = pre.getMem w := by
    intro w; dsimp [next, execInstrBr]; split <;> simp
  have rs : RowState L n (index + 4) input next := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [nextRegs, nextMem] <;> solve
      | exact row.strideIn | exact row.strideOut | exact row.src | exact row.dst | exact row.stop
      | exact row.inputs | exact row.outputs | exact row.high
  exact ⟨next, body.thenDo branch, ⟨rs, pcNext⟩⟩

/-- `quads` quads starting from index `start`; `start + 4 * quads = n`. -/
private theorem copy_quads {L n start quads : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (row : AtRow L n start input s) (hp : start + 4 * quads = n) :
    ∃ finish, GuardedRuns regions image s finish (25 * quads) (25 * quads) ∧
      AtRow L n n input finish ∧ finish.pc = 0x10d4 := by
  induction quads generalizing start s with
  | zero =>
      obtain ⟨row, pat⟩ := row
      have hn : ¬ start < n := by omega
      have e : start = n := by omega
      subst start
      have hpc : (if n < n then (0x1070 : BitVec 64) else 0x10d4) = 0x10d4 := if_neg (Nat.lt_irrefl n)
      exact ⟨s, GuardedRuns.zero regions image s, ⟨row, pat⟩, by rw [pat, hpc]⟩
  | succ quads ih =>
      obtain ⟨finish, rest, done⟩ := quad_step access hL hL2 dims (by omega) row
      obtain ⟨finish, rest2, done2, pcd⟩ := ih (start := start + 4) (s := finish) done (by omega)
      simpa [Nat.mul_add, Nat.mul_one, Nat.add_comm] using ⟨finish, rest.thenDo rest2, done2, pcd⟩

/-- The loop guard at index 27: skips the quad loop when no full quad remains. -/
private theorem loop_entry {L n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 64) (row : RowState L n index input s)
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 27)) (hp : index + 4 * (n / 4) = n) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ AtRow L n index input next := by
  let next := execInstrBr s (.BEQ .x10 .x12 104)
  have branch : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 27 (.base (.BEQ .x10 .x12 104)) (by decide) pat rfl) rfl rfl
  have nextRegs (r : Reg) : next.getReg r = s.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem : ∀ w : Word, next.getMem w = s.getMem w := by
    intro w; dsimp [next, execInstrBr]; split <;> simp
  have pcNext : next.pc = if index < n then 0x1070 else 0x10d4 := by
    simp only [next, execInstrBr, MachineState.setPC, beq_iff_eq]
    rw [row.src, row.stop]
    by_cases more : index < n
    · rw [pat, if_pos more, if_neg (src_ne_stop dims (by omega) (by omega))]
      change BitVec.ofNat 64 (0x1000 + 4 * 27) + 4 = _
      rw [pc_step]; decide
    · have e : index = n := by omega
      subst index
      rw [pat, if_neg more, if_pos rfl]
      change BitVec.ofNat 64 (0x1000 + 4 * 27) + BitVec.signExtend 64 (104 : BitVec 13) = _
      rw [show BitVec.signExtend 64 (104 : BitVec 13) = (104 : BitVec 64) from rfl, pc_add104]
      decide
  have rs : RowState L n index input next := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [nextRegs, nextMem] <;> solve
      | exact row.strideIn | exact row.strideOut | exact row.src | exact row.dst | exact row.stop
      | exact row.inputs | exact row.outputs | exact row.high
  exact ⟨next, branch, ⟨rs, pcNext⟩⟩

private theorem execute_copy {L n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (pos : 0 < n) (dims : n ≤ 64)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination L n 0)) (count : s.getReg .x12 = word n)
    (limbs : s.getReg .x14 = word L)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i)
    (enough : 14 + 6 * (n % 2) + 12 * ((n / 2) % 2) + 25 * (n / 4) ≤ fuel) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination L n i.val)) = input i) ∧
      (L = 2 → ∀ i : Fin n, result.state.getMem (word (destination L n i.val + 8)) = (input i).sshiftRight 63) ∧
      result.cycles = 14 + 6 * (n % 2) + 12 * ((n / 2) % 2) + 25 * (n / 4) := by
  -- prologue: seven instructions, eight cycles
  let s0 := execInstrBr s (.SLLI .x6 .x12 3)
  let s1 := execInstrBr s0 (.SLLI .x7 .x14 3)
  let s2 := execInstrBr s1 (.ANDI .x9 .x12 3)
  let s3 := execInstrBr s2 (.MUL .x12 .x12 .x6)
  let s4 := execInstrBr s3 (.ADD .x12 .x12 .x10)
  let s5 := execInstrBr s4 (.ANDI .x16 .x9 1)
  let s6 := execInstrBr s5 (.SRLI .x17 .x9 1)
  have pc0 : s.pc = 0x1000 := pc
  have at0 : s0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc0]; rfl
  have at1 : s1.pc = 0x1008 := by change s0.pc + 4 = _; rw [at0]; rfl
  have at2 : s2.pc = 0x100c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1010 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1014 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1018 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x101c := by change s5.pc + 4 = _; rw [at5]; rfl
  have e0 : GuardedRuns regions image s s0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc0 rfl) rfl rfl
  have e1 : GuardedRuns regions image s0 s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s0 1 (.base (.SLLI .x7 .x14 3)) (by decide) at0 rfl) rfl rfl
  have e2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 2 (.base (.ANDI .x9 .x12 3)) (by decide) at1 rfl) rfl rfl
  have e3 : GuardedRuns regions image s2 s3 1 2 := GuardedRuns.ordinary
    (fetch_of_code image s2 3 (.base (.MUL .x12 .x12 .x6)) (by decide) at2 rfl) rfl rfl
  have e4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 4 (.base (.ADD .x12 .x12 .x10)) (by decide) at3 rfl) rfl rfl
  have e5 : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 5 (.base (.ANDI .x16 .x9 1)) (by decide) at4 rfl) rfl rfl
  have e6 : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 6 (.base (.SRLI .x17 .x9 1)) (by decide) at5 rfl) rfl rfl
  have stepsPro : GuardedRuns regions image s s6 7 8 := by
    simpa [Nat.reduceAdd] using e0.thenDo e1 |>.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo e6
  -- registers after the prologue
  have x6s0 : s0.getReg .x6 = word n <<< 3 := by
    simp only [s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    rw [if_pos (by rfl), show s.regs Reg.x12 = word n from count]; rfl
  have x6s3 : s3.getReg .x6 = s0.getReg .x6 := by
    simp only [s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    repeat rw [if_neg (by decide)]
  have x6s6 : s6.getReg .x6 = word (8 * n) := by
    simp only [s6, s5, s4, s3, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    repeat rw [if_neg (by decide)]
    have hs : s2.regs .x6 = s3.getReg .x6 := rfl
    rw [hs, x6s3, x6s0, stride_shift]
  have x7s6 : s6.getReg .x7 = word (8 * L) := by
    have h14 : s0.getReg .x14 = s.getReg .x14 := by
      simp only [s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]; repeat rw [if_neg (by decide)]
    have h : s1.getReg .x7 = s0.getReg .x14 <<< 3 := by
      simp only [s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]; rw [if_pos (by rfl)]; rfl
    have h6 : s6.getReg .x7 = s1.getReg .x7 := by
      simp only [s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      repeat rw [if_neg (by decide)]
    rw [h6, h, h14]
    rw [limbs, stride_shift]
  have x9s2 : s2.getReg .x9 = word n &&& 3#64 := by
    have h12 : s2.getReg .x12 = s.getReg .x12 := by
      simp only [s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      repeat rw [if_neg (by decide)]
    have h : s2.getReg .x9 = s2.getReg .x12 &&& 3#64 := by
      simp only [s2, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [if_pos (by rfl)]; simp [signExtend12]
    have h6 : s6.getReg .x9 = s2.getReg .x9 := by
      simp only [s6, s5, s4, s3, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      repeat rw [if_neg (by decide)]
    rw [h, h12, count]
  have x9s6 : s6.getReg .x9 = word n &&& 3#64 := by
    rw [show s6.getReg .x9 = s2.getReg .x9 from rfl]; exact x9s2
  have x16s6 : s6.getReg .x16 = (word n &&& 3#64) &&& 1#64 := by
    have h4 : s4.getReg .x9 = s2.getReg .x9 := by
      simp only [s4, s3, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      repeat rw [if_neg (by decide)]
    have h : s5.getReg .x16 = s4.getReg .x9 &&& 1#64 := by
      simp only [s5, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [if_pos (by rfl)]; simp [signExtend12]
    have h6 : s6.getReg .x16 = s5.getReg .x16 := by
      simp only [s6, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]; repeat rw [if_neg (by decide)]
    rw [h6, h, h4, x9s2] <;> simp
  have hn : n % 2 ^ 64 = n := by
    simp only [Nat.reducePow]; exact Nat.mod_eq_of_lt (by omega)
  have bit16 : (word n &&& 3#64 &&& 1#64).toNat = n % 2 := by
    simp only [word, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow]
    have e3 := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 64) 2
    have e1 := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 64 % 4) 1
    simp only [Nat.reducePow, Nat.reduceSub, hn] at e3 e1
    rw [e3, e1]
    omega
  have bit2 : (word n &&& 3#64) >>> BitVec.toNat (1 : BitVec 64) = BitVec.ofNat 64 ((n / 2) % 2) := by
    apply BitVec.toNat_inj.mp
    rw [show ((word n &&& 3#64) >>> BitVec.toNat (1 : BitVec 64)).toNat = (word n &&& 3#64).toNat / 2 from rfl]
    simp only [word, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow]
    have e3 := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 64) 2
    simp only [Nat.reducePow, Nat.reduceSub, hn] at e3
    rw [e3]
    try simp only [hn]
    omega
  have x17s6 : s6.getReg .x17 = (word n &&& 3#64) >>> 1 := by
    simp only [s6, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    rw [if_pos (by rfl)]
    rw [show s5.regs .x9 = s2.getReg .x9 from rfl, x9s2]
    apply BitVec.toNat_inj.mp; rfl
  have x16s6' : s6.getReg .x16 = BitVec.ofNat 64 (n % 2) := by
    rw [x16s6]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have x17s6' : s6.getReg .x17 = BitVec.ofNat 64 ((n / 2) % 2) := x17s6.trans (by simpa using bit2)
  have x12s6 : s6.getReg .x12 = word (DIMENSION_INPUT_BASE + 8 * (n * n)) := by
    have h12 : s2.getReg .x12 = s.getReg .x12 := by
      simp only [s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      repeat rw [if_neg (by decide)]
    have h3' : s2.getReg .x6 = s0.getReg .x6 := by
      simp only [s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      repeat rw [if_neg (by decide)]
    have h3 : s3.getReg .x12 = s2.getReg .x12 * s0.getReg .x6 := by
      simp only [s3, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [if_pos (by rfl)]
      congr 1
    have h4 : s4.getReg .x12 = s3.getReg .x12 + s3.getReg .x10 := by
      simp only [s4, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [if_pos (by rfl)]
    have h5 : s5.getReg .x12 = s4.getReg .x12 := by
      simp only [s5, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      repeat rw [if_neg (by decide)]
    have h10 : s3.getReg .x10 = s.getReg .x10 := by
      simp only [s4, s3, s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      repeat rw [if_neg (by decide)]
    have h6 : s6.getReg .x12 = s5.getReg .x12 := by
      simp only [s6, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      repeat rw [if_neg (by decide)]
    rw [h6, h5, h4, h3, h12, h10]
    rw [show MachineState.getReg s Reg.x12 = word n from count, x6s0, stride_shift,
      show MachineState.getReg s Reg.x10 = word DIMENSION_INPUT_BASE from src]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; ring
  have same (r : Reg) (hr : r ≠ Reg.x6 ∧ r ≠ Reg.x7 ∧ r ≠ Reg.x9 ∧ r ≠ Reg.x12 ∧ r ≠ Reg.x16 ∧
      r ≠ Reg.x17) : s6.getReg r = s.getReg r := by
    simp only [s6, s5, s4, s3, s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg,
      MachineState.setPC, beq_iff_eq, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2,
      if_false, if_true]
  have x10s6 : s6.getReg .x10 = word DIMENSION_INPUT_BASE := (same .x10 (by decide)).trans src
  have x11s6 : s6.getReg .x11 = word (destination L n 0) := (same .x11 (by decide)).trans dst

  have memS (w : Word) : s6.getMem w = s.getMem w := rfl
  have row0 : RowState L n 0 input s6 := by
    refine ⟨x6s6, x7s6, ?_, x11s6, x12s6, ?_, fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fun _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
    · exact x10s6
    · intro i; rw [memS]; exact inputs i
  have at7o : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 7) := by rw [at6]; decide
  -- stage 1: one leading row when n is odd (branch at index 7)
  obtain ⟨m1, stage1, row1, pcm1, keep1⟩ : ∃ m1, GuardedRuns regions image s6 m1 (if n % 2 = 0 then 1 else 7) (if n % 2 = 0 then 1 else 7) ∧
      RowState L n (n % 2) input m1 ∧ m1.pc = BitVec.ofNat 64 (0x1000 + 4 * 14) ∧
      ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → m1.getReg r = s6.getReg r := by
    by_cases hb : n % 2 = 0
    · obtain ⟨m1, st, row, pcm, kp⟩ := skip_taken (bidx := 7) .x16 (by decide) row0 at7o
        (code_at 7 0x00080e63 (.base (.BEQ .x16 .x0 28)) (by rfl) (by decide)) (by decide)
        (by rw [x16s6', hb]; rfl)
      exact ⟨m1, by simpa [hb] using st, by simpa [hb] using row, pcm, fun r _ _ _ _ => kp r⟩
    · have hn1 : n % 2 = 1 := by omega
      obtain ⟨m1, st, row, pcm, kp⟩ := skip_fall (bidx := 7) access hL hL2 dims pos .x16 row0 at7o
        (code_at 7 0x00080e63 (.base (.BEQ .x16 .x0 28)) (by rfl) (by decide)) (by decide)
        (fun h => hb (by
          rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
          · exact h0
          · rw [h1] at x16s6'
            have z0 : s6.getReg .x0 = (0 : BitVec 64) := by rfl
            rw [z0] at h
            exact absurd (x16s6'.symm.trans h) (by decide)))
        (fun k hk => by simp [Nat.mod_eq_of_lt hk])
      exact ⟨m1, by simpa [hb] using st, by simpa [hn1] using row, pcm, kp⟩
  have pcm1o : m1.pc = BitVec.ofNat 64 (0x1000 + 4 * 14) := by simpa using pcm1
  have x17m1 : m1.getReg .x17 = BitVec.ofNat 64 ((n / 2) % 2) := by
    rw [keep1 .x17 (by decide) (by decide) (by decide) (by decide), x17s6']
  -- stage 2: a pair of leading rows when n / 2 is odd (branch at index 14)
  obtain ⟨m2, stage2, row2, pcm2⟩ : ∃ m2, GuardedRuns regions image m1 m2 (if (n / 2) % 2 = 0 then 1 else 13) (if (n / 2) % 2 = 0 then 1 else 13) ∧
      RowState L n (n % 2 + 2 * ((n / 2) % 2)) input m2 ∧ m2.pc = BitVec.ofNat 64 (0x1000 + 4 * 27) := by
    by_cases hb : (n / 2) % 2 = 0
    · obtain ⟨m2, st, row, pcm⟩ := skip_pair_taken (bidx := 14) .x17 (by decide) row1 pcm1o
        (code_at 14 0x02088a63 (.base (.BEQ .x17 .x0 52)) (by rfl) (by decide)) (by decide) (by rw [x17m1, hb]; rfl)
      exact ⟨m2, by simpa [hb] using st, by simpa [hb] using row, pcm⟩
    · have hn1 : (n / 2) % 2 = 1 := by omega
      obtain ⟨m2, st, row, pcm⟩ := skip_pair_fall (bidx := 14) access hL hL2 dims (by omega) .x17 row1 pcm1o
        (code_at 14 0x02088a63 (.base (.BEQ .x17 .x0 52)) (by rfl) (by decide)) (by decide)
        (fun h => hb (by
          rcases Nat.mod_two_eq_zero_or_one (n / 2) with h0 | h1
          · exact h0
          · rw [h1] at x17m1
            have z0 : m1.getReg .x0 = (0 : BitVec 64) := by rfl
            rw [z0] at h
            exact absurd (x17m1.symm.trans h) (by decide)))
        (fun k hk => pair_rows_code k (by omega))
      exact ⟨m2, by simpa [hb] using st, by simpa [hn1, Nat.mul_one] using row, pcm⟩
  have parity : n % 2 + 2 * ((n / 2) % 2) + 4 * (n / 4) = n := by omega
  -- loop guard at index 27, then the quad loop
  obtain ⟨m3, guard, row3⟩ := loop_entry dims row2 pcm2 parity
  obtain ⟨finish, quads, done, pcd⟩ := copy_quads access hL hL2 dims row3 parity
  have afterLoop : finish.pc = 0x10d4 := pcd
  let f1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let f2 := execInstrBr f1 (.ADDI .x10 .x0 0)
  have fa1 : f1.pc = 0x10d8 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have fa2 : f2.pc = 0x10dc := by change f1.pc + 4 = _; rw [fa1]; rfl
  have setHalt : GuardedRuns regions image finish f1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 53 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image f1 f2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image f1 54 (.base (.ADDI .x10 .x0 0)) (by decide) fa1 rfl) rfl rfl
  have steps := stepsPro |>.thenDo stage1 |>.thenDo stage2 |>.thenDo guard |>.thenDo quads
      |>.thenDo setHalt |>.thenDo setStatus
  have c1 : (if n % 2 = 0 then 1 else 7) = 6 * (n % 2) + 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have c2 : (if (n / 2) % 2 = 0 then 1 else 13) = 12 * ((n / 2) % 2) + 1 := by
    rcases Nat.mod_two_eq_zero_or_one (n / 2) with h | h <;> simp [h]
  have key : 7 + (if n % 2 = 0 then 1 else 7) +
      (if (n / 2) % 2 = 0 then 1 else 13) + 1 + 25 * (n / 4) + 1 + 1 +
      (fuel - (14 + 6 * (n % 2) + 12 * ((n / 2) % 2) + 25 * (n / 4)) + 2) = fuel := by
    rw [c1, c2]; omega
  have halted := steps.halt_success (fetch_of_code image f2 55 (.base (.ECALL)) (by decide) fa2 rfl)
      rfl rfl (fuel - (14 + 6 * (n % 2) + 12 * ((n / 2) % 2) + 25 * (n / 4)) + 1)
  dsimp only
  rw [← key]
  rw [halted]
  rw [c1, c2]
  have hcyc : 8 + (6 * (n % 2) + 1) + (12 * (n / 2 % 2) + 1) + 1 + 25 * (n / 4) + 1 + 1 + 1 =
      14 + 6 * (n % 2) + 12 * (n / 2 % 2) + 25 * (n / 4) := by omega
  exact ⟨rfl, fun i => done.outputs i i.isLt, fun two i => done.high two i i.isLt, hcyc⟩
private theorem run_core {p n L W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (ow : outputLimbs p 34359738360 1 = L) (hL : 0 < L) (hL2 : L ≤ 2)
    (S : Nat) (room : 64 ≤ S - fixedSpaceBits p n image 34359738360 1)
    (enough : 14 + 6 * (n % 2) + 12 * ((n / 2) % 2) + 25 * (n / 4) ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 34359738360 1)
        (some (dimensionRegions p n image S 34359738360 1))
    result.exit = .success ∧ riscvDimensionOutput p n 34359738360 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧
      result.cycles = 14 + 6 * (n % 2) + 12 * ((n / 2) % 2) + 25 * (n / 4) := by
  let initial := riscvDimensionInitial p image basis S 34359738360 1
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination L n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, riscvDimensionEntryBits, destination]
  have inputs : ∀ i : Fin n, initial.getMem (word (source n i.val)) =
      BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
    intro i
    have := Starter.initial_firstColumn image basis hn hp S i
    unfold source at this ⊢
    simpa only [word] using this
  obtain ⟨succeeded, outputs, highs, cycles⟩ := execute_copy initial
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩))
      (copyAccess hn hp ow hL hL2 S room) hL hL2 pos (by omega)
      rfl rfl (congrArg word base) rfl
      (by rw [Starter.riscvDimensionInitial_limbs p image basis S 34359738360 1, ow]) inputs enough
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  obtain ⟨determinant, entries⟩ := input
  have bits_le : riscvDimensionEntryBits p ≤ 32 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    have h4 : p ⌈/⌉ 4 ≤ 16 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
    omega
  have hlt : (basis i ⟨0, pos⟩).natAbs < 2 ^ 32 :=
    lt_of_lt_of_le (entries i ⟨0, pos⟩) (Nat.pow_le_pow_right (by decide) bits_le)
  rcases Nat.lt_or_ge L 2 with hL1 | hL1
  · have eL : L = 1 := by omega
    rw [eL] at base outputs
    unfold riscvDimensionOutput
    rw [ow.trans eL]
    simp only [decodeSigned, Nat.mul_one, Nat.one_mul, Nat.add_zero, base]
    have hd : destination 1 n 0 + 8 * ↑i = destination 1 n ↑i := by unfold destination; ring
    rw [hd]
    show (MachineState.getMem (execute image W initial (some (dimensionRegions p n image S 34359738360 1))).state
        (word (destination 1 n ↑i))).toInt = _
    rw [outputs i]
    exact decode_one _ hlt
  · have eL : L = 2 := by omega
    rw [eL] at base outputs highs
    unfold riscvDimensionOutput
    rw [ow.trans eL]
    simp only [decodeSigned, base, Nat.reduceMul, Nat.mul_comm]
    have hd : destination 2 n 0 + (↑i * 2 + 0) * 8 = destination 2 n ↑i := by unfold destination; ring
    have hh : destination 2 n 0 + (↑i * 2 + (0 + 1)) * 8 = destination 2 n ↑i + 8 := by
      unfold destination; ring
    rw [hd, hh]
    show ↑(MachineState.getMem (execute image W initial (some (dimensionRegions p n image S 34359738360 1))).state
          (word (destination 2 n ↑i))).toNat + 2 ^ 64 *
        (MachineState.getMem (execute image W initial (some (dimensionRegions p n image S 34359738360 1))).state
          (word (destination 2 n ↑i + 8))).toInt = _
    rw [outputs i, highs rfl i]
    exact decode_two _ hlt

theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (room : 64 ≤ S - fixedSpaceBits p n image 34359738360 1)
    (enough : 14 + 6 * (n % 2) + 12 * ((n / 2) % 2) + 25 * (n / 4) ≤ W) (input : RiscvDimensionInput p basis) :
    (execute image W (riscvDimensionInitial p image basis S 34359738360 1)
        (some (dimensionRegions p n image S 34359738360 1))).exit = .success ∧
      riscvDimensionOutput p n 34359738360 1
        (execute image W (riscvDimensionInitial p image basis S 34359738360 1)
          (some (dimensionRegions p n image S 34359738360 1))).state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧
      (execute image W (riscvDimensionInitial p image basis S 34359738360 1)
          (some (dimensionRegions p n image S 34359738360 1))).cycles =
        14 + 6 * (n % 2) + 12 * ((n / 2) % 2) + 25 * (n / 4) := by
  rcases outputLimbs_one_or_two hp with ow | ow
  · exact run_core basis pos hn hp ow (by omega) (by omega) S room enough input
  · exact run_core basis pos hn hp ow (by omega) (by omega) S room enough input

end HermiteSVP.FirstColumnCopy
