import Submission.Input

set_option maxRecDepth 1000000


namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-!
# dim-64 first column copy, v7 (five-row blocks with fixed destination offsets).

The small-`n` loop (v6, 6 cycles/row) is kept for `n < 2`. For `n ≥ 2` the program
peels five-row blocks with *fixed* destination offsets: before each block `a1` points
at the base of the rows it writes, so each row is `ld / srai / sd 16·o+8(a1) /
sd 16·o(a1) / add a0` with no `addi a1` inside the block; the tail of the block
advances `a1` with a shift. Rows are numbered in base 16 through `slli/srli` masks,
so each block costs four branches plus a binary peeling chain (8/4/2/1) for the
remaining rows; see NOTE.md for the cycle model.
-/

set_option maxHeartbeats 1000000
def image : Image := ⟨[
    0x00361313,
    0xff858113,
    0x00167813,
    0x00267893,
    0x00467913,
    0x00867993,
    0xff760193,
    0x2a01c463,
    0x0a098463,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0095bc23,
    0x0085b823,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0295b423,
    0x0285b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0295bc23,
    0x0285b823,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0495b423,
    0x0485b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0495bc23,
    0x0485b823,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0695b423,
    0x0685b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0695bc23,
    0x0685b823,
    0x00650533,
    0x08058593,
    0x04090c63,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0095bc23,
    0x0085b823,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0295b423,
    0x0285b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0295bc23,
    0x0285b823,
    0x00650533,
    0x04058593,
    0x02088863,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0095bc23,
    0x0085b823,
    0x00650533,
    0x02058593,
    0x00080e63,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x00650533,
    0x01058593,
    0x14250663,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0095bc23,
    0x0085b823,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0295b423,
    0x0285b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0295bc23,
    0x0285b823,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0495b423,
    0x0485b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0495bc23,
    0x0485b823,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0695b423,
    0x0685b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0695bc23,
    0x0685b823,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0895b423,
    0x0885b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0895bc23,
    0x0885b823,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0a95b423,
    0x0a85b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0a95bc23,
    0x0a85b823,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0c95b423,
    0x0c85b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0c95bc23,
    0x0c85b823,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0e95b423,
    0x0e85b023,
    0x00650533,
    0x00853403,
    0x43f45493,
    0x0e95bc23,
    0x0e85b823,
    0x00650533,
    0x10058593,
    0xea251ee3,
    0x00100293,
    0x00000513,
    0x00000073,
    0x00371393,
    0x00010613,
    0x02250063,
    0x00853403,
    0x43f45493,
    0x0095b423,
    0x0085b023,
    0x007585b3,
    0x00650533,
    0xfe2512e3,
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
1010 addi a2, a1, -8     a2 = input end pointer (output base - 8)
1014 beq  x9, x0, +32    even k -> 1038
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

Cycles: prologue `6`; each pair `13`; odd pre-row `6 + 1 = 7`; epilogue `3`. So `W(k) = 12 + 6·(k % 2) + 12·((k/2) % 2) + 25·(k/4)` and the maximum at `k = 64` is `412`. -/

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
  pc : s.pc = if index < n then 0x106c else 0x10d0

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

private theorem codeRow (idx : Nat) (h : ∀ k < 6, image.code[idx + k]? = image.code[180 + k]?) :
    ∀ k : Fin 6, (image.code[idx + k]?).bind decodeInstruction = some (rowInstr k) := by
  intro k
  have hh := h k.val k.isLt
  fin_cases k <;> rw [hh] <;> rfl

/-- One row from image index `idx`, with absolute end PC and register preservation. -/
private theorem rowb {L n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (hi : index < n) (row : RowState L n index input s)
    (idx : Nat) (idxlt : idx + 6 < 2 ^ 40) (hcode : ∀ k < 6, image.code[idx + k]? = image.code[180 + k]?)
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    ∃ next, GuardedRuns regions image s next 6 6 ∧ RowState L n (index + 1) input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 6)) ∧
      ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → next.getReg r = s.getReg r := by
  obtain ⟨next, body, row', pcm, keep⟩ := row_body access hL hL2 dims hi row idx idxlt (codeRow idx hcode) pat
  have hpc : next.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 6)) := by
    rw [pcm, pat, pc_add24]; congr 1 <;> omega
  exact ⟨next, body, row', hpc, keep⟩


/-- The destination of row `base + o` with two-limb slots, relative to the base slot. -/
private theorem dest_shift (n base o : Nat) : destination 2 n (base + o) = destination 2 n base + 16 * o := by
  unfold destination; ring

/-- Registers and memory at a row boundary of the fixed-offset path (two-limb slots):
`a1` still points at slot `base` while `a0` has reached row `index ≥ base`. -/
private structure R5 (n index base : Nat) (input : Fin n → Word) (s : State) : Prop where
  strideIn : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination 2 n base)
  stop : s.getReg .x2 = word (DIMENSION_INPUT_BASE + 8 * (n * n))
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination 2 n i.val)) = input i
  high : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination 2 n i.val + 8)) = (input i).sshiftRight 63

/-- `R5` plus the control point: the sixteen-row loop head while rows remain, the
epilogue once every row is copied. -/
private structure AtR5 (n index : Nat) (input : Fin n → Word) (s : State) : Prop extends
    R5 n index index input s where
  pc : s.pc = if index + 16 ≤ n then 0x1170 else 0x12b8

/-- Five instructions: the row at `a0` copied into slot `base + o` relative to a fixed `a1`. -/
private def row5Instr (o : Nat) : Fin 5 → Instruction :=
  ![.base (.LD .x8 .x10 8), .base (.SRAI .x9 .x8 63), .base (.SD .x11 .x9 (BitVec.ofNat 12 (16 * o + 8))),
    .base (.SD .x11 .x8 (BitVec.ofNat 12 (16 * o))), .base (.ADD .x10 .x10 .x6)]

/-- The five straight-line instructions that copy the row at `a0` (row `base + o`) into
slot `base + o` relative to a fixed `a1 = destination 2 n base`, advancing only `a0`. -/
private theorem row5_body {n index base : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess 2 n regions) (hL : 0 < 2) (hL2 : 2 ≤ 2)
    (dims : n ≤ 64) (o : Nat) (ho : o < 16) (hio : index = base + o) (hi : index < n) (row : R5 n index base input s)
    (idx : Nat) (idxlt : idx + 5 < 2 ^ 40)
    (hseH : signExtend12 (BitVec.ofNat 12 (16 * o + 8)) = (16 * o + 8 : Word))
    (hseL : signExtend12 (BitVec.ofNat 12 (16 * o)) = (16 * o : Word))
    (hcode : ∀ k : Fin 5, (image.code[idx + k]?).bind decodeInstruction = some (row5Instr o k))
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ R5 n (index + 1) base input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 5)) ∧
      ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → next.getReg r = s.getReg r := by
  let s1 := execInstrBr s (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x9 .x8 63)
  let s3 := execInstrBr s2 (.SD .x11 .x9 (BitVec.ofNat 12 (16 * o + 8)))
  let s4 := execInstrBr s3 (.SD .x11 .x8 (BitVec.ofNat 12 (16 * o)))
  let next := execInstrBr s4 (.ADD .x10 .x10 .x6)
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
  have e8 : signExtend12 8#12 = 8#64 := by decide
  have e0 : signExtend12 0#12 = 0#64 := by decide
  have eH := hseH
  have eL := hseL
  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; unfold source
    change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; ring
  have storeMem : destination 2 n index + 16 ≤ MEMORY_BYTES :=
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
  have castH : (16 * o + 8 : Word) = word (16 * o + 8) := by simp [word, BitVec.ofNat_add, BitVec.ofNat_mul]
  have castL : (16 * o : Word) = word (16 * o) := by simp [word, BitVec.ofNat_mul]
  have dstIdx : s.getReg .x11 + (16 * o + 8 : Word) = word (destination 2 n index + 8) := by
    rw [hio, castH, row.dst, dest_shift n base o, ← BitVec.ofNat_add]; rfl
  have dstIdx0 : s.getReg .x11 + (16 * o : Word) = word (destination 2 n index) := by
    rw [hio, castL, row.dst, dest_shift n base o, ← BitVec.ofNat_add]
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s idx (.base (.LD .x8 .x10 8)) (by omega) pat (by exact hcode ⟨0, by decide⟩))
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 (idx + 1) (.base (.SRAI .x9 .x8 63)) ((by omega : idx + 1 < idx + 5).trans idxlt) at1' (by exact hcode ⟨1, by decide⟩)) rfl rfl
  have storeHigh : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 (idx + 2) (.base (.SD .x11 .x9 (BitVec.ofNat 12 (16 * o + 8)))) ((by omega : idx + 2 < idx + 5).trans idxlt) at2' (by exact hcode ⟨2, by decide⟩))
    · change regions.permits image (s2.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * o + 8))).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * o + 8))).toNat 8 true = true
      rw [eH, dstIdx]
      exact access.storeHigh index hi
    change (if accessValid (s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * o + 8))) 8 = true then some s3 else none) = _
    rw [eH, dstIdx, if_pos (access_word (address := destination 2 n index + 8) (by linarith [storeMem]) (by
      have : destination 2 n index % 8 = 0 := destination_aligned _ _ _; omega))]
  have store : GuardedRuns regions image s3 s4 1 1 := by
    have same : s3.getReg .x11 = s.getReg .x11 := by
      change (s.setReg .x8 (s.getMem (s.getReg .x10 + signExtend12 8#12))).getReg .x11 = _
      simp [MachineState.getReg, MachineState.setReg]
    apply GuardedRuns.ordinary (fetch_of_code image s3 (idx + 3) (.base (.SD .x11 .x8 (BitVec.ofNat 12 (16 * o)))) ((by omega : idx + 3 < idx + 5).trans idxlt) at3' (by exact hcode ⟨3, by decide⟩))
    · change regions.permits image (s3.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * o))).toNat 8 true = true
      rw [same, eL, dstIdx0]; exact access.store index hi
    change (if accessValid (s3.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * o))) 8 = true then some s4 else none) = _
    rw [same, eL, dstIdx0, if_pos (access_word (address := destination 2 n index) (by linarith [storeMem]) (by
      have : destination 2 n index % 8 = 0 := destination_aligned _ _ _; omega))]
  have advanceSrc : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 (idx + 4) (.base (.ADD .x10 .x10 .x6)) ((by omega : idx + 4 < idx + 5).trans idxlt) at4' (by exact hcode ⟨4, by decide⟩)) rfl rfl
  have signReg : s2.getReg .x9 = (input ⟨index, hi⟩).sshiftRight 63 := by
    have h8 : s1.getReg .x8 = input ⟨index, hi⟩ := by
      change (s.setReg .x8 (s.getMem (s.getReg .x10 + signExtend12 8#12))).getReg .x8 = _
      simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, eq_self_iff_true]
      change MachineState.getMem s (s.getReg .x10 + 8) = _
      rw [srcWord, row.inputs ⟨index, hi⟩]
    change (s1.setReg .x9 (BitVec.sshiftRight (s1.getReg .x8) 63)).getReg .x9 = _
    simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, eq_self_iff_true, ite_true]
    exact congrArg (fun w : Word => w.sshiftRight 63) h8
  have nextRegs (r : Reg) (h : r ≠ .x10) : next.getReg r = s4.getReg r := by
    cases r <;> simp [next, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC] <;>
      try exact absurd rfl h
  have nextX10 : next.getReg .x10 = s4.getReg .x10 + s4.getReg .x6 := by
    simp [next, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  have nextMem : ∀ w : Word, next.getMem w =
      (if w = word (destination 2 n index + 8) then (input ⟨index, hi⟩).sshiftRight 63
      else (if w = word (destination 2 n index) then input ⟨index, hi⟩ else s.getMem w)) := by
    intro w
    have m4 : next.getMem w = s4.getMem w := by simp [next, execInstrBr]
    rw [m4]
    have h8' : s3.getReg .x8 = input ⟨index, hi⟩ := by
      change (s2.setMem (s2.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * o + 8))) (s2.getReg .x9)).getReg .x8 = _
      simp [MachineState.getReg, MachineState.setReg]
      change (s1.setReg .x9 (BitVec.sshiftRight (s1.getReg .x8) 63)).getReg .x8 = _
      simp [MachineState.getReg, MachineState.setReg]
      change (s.setReg .x8 (s.getMem (s.getReg .x10 + signExtend12 8#12))).getReg .x8 = _
      simp [MachineState.getReg, MachineState.setReg]
      change MachineState.getMem s (s.getReg .x10 + signExtend12 8#12) = _
      rw [e8]; change MachineState.getMem s (s.getReg .x10 + 8) = _
      rw [srcWord, row.inputs ⟨index, hi⟩]
    have h2 : s2.getReg .x11 = s.getReg .x11 := rfl
    have h3 : s3.getReg .x11 = s.getReg .x11 := rfl
    show MachineState.getMem ((s.setMem (s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * o + 8))) (s2.getReg .x9)).setMem
        (s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * o))) (s3.getReg .x8)) w = _
    rw [h8', signReg, eH, eL, dstIdx, dstIdx0, readMem_writeMem]
    have hiW : word (destination 2 n index + 8) = word (destination 2 n index) + 8#64 := by
      simp only [word, BitVec.ofNat_add]
    have hne : word (destination 2 n index) + 8#64 ≠ word (destination 2 n index) := by
      rw [← hiW]; exact (high_ne_destination hL hL2 dims hi hi (Nat.le_refl _)).1
    rw [readMem_writeMem, hiW]
    by_cases hhigh : w = word (destination 2 n index) + 8#64
    · rw [if_pos hhigh, if_pos hhigh, hhigh, if_neg (fun h => hne h)]
    · rw [if_neg hhigh]
      by_cases hlow : w = word (destination 2 n index)
      · rw [if_pos hlow, if_neg hhigh]
      · rw [if_neg hlow, if_neg hhigh]
  refine ⟨next, load.thenDo shift |>.thenDo storeHigh |>.thenDo store |>.thenDo advanceSrc, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact nextRegs .x6 (by decide) ▸ row.strideIn
  · rw [nextX10]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.strideIn, ← BitVec.ofNat_add]; apply congrArg word; ring
  · exact nextRegs .x11 (by decide) ▸ row.dst
  · exact nextRegs .x2 (by decide) ▸ row.stop
  · intro i; rw [nextMem]
    simp only [if_neg (source_ne_destination hL2 dims i.isLt hi)]
    have hne : word (source n i.val) ≠ word (destination 2 n index + 8) := by
      have hs := source_lt64 n i.val dims i.isLt
      have h8 : destination 2 n index + 8 < 2^64 := by
        have h := destination_lt64 hL2 dims hi; linarith
      apply encoded_ne hs h8
      obtain ⟨h, _⟩ := address_bounds hL2 dims i.isLt hi
      linarith
    rw [if_neg hne, row.inputs]
  · intro i earlier; by_cases same : i.val = index
    · have hi' : i = ⟨index, hi⟩ := by ext; exact same
      subst i
      have hne := (high_ne_destination hL hL2 dims hi hi (Nat.le_refl _)).1
      rw [nextMem, if_neg (fun h => hne h.symm), if_pos rfl]
    · have ne : word (destination 2 n i.val) ≠ word (destination 2 n index) :=
        destination_ne hL hL2 dims i.isLt hi same
      have neH : word (destination 2 n i.val) ≠ word (destination 2 n index + 8) := fun h =>
        (high_ne_destination hL hL2 dims i.isLt hi (by omega)).1 h.symm
      rw [nextMem, if_neg neH, if_neg ne, row.outputs i (by omega)]
  · intro i earlier; by_cases same : i.val = index
    · have hi' : i = ⟨index, hi⟩ := by ext; exact same
      subst i
      rw [nextMem, if_pos rfl]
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
      rw [nextMem, if_neg ne, if_neg neL, row.high i (by omega)]
  · have pcmem : next.pc = s.pc + 4#64 + 16#64 := by
      simp only [next, s4, s3, s2, s1, execInstrBr, MachineState.setPC, BitVec.add_assoc]
      norm_num
    rw [pcmem, pat, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1 <;> omega
  · intro r h8 h9 h10
    cases r
    all_goals try exact absurd rfl h8
    all_goals try exact absurd rfl h9
    all_goals try exact absurd rfl h10
    all_goals simp [next, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg,
      MachineState.getMem, MachineState.setMem, MachineState.setPC]

/-- One row `base + o` (five instructions) from image index `idx`, with the sign-extension
facts for its two store offsets supplied by the caller (they are concrete per `o`). -/
private theorem row5 {n index base : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess 2 n regions) (dims : n ≤ 64) (o : Nat) (ho : o < 16)
    (hio : index = base + o) (hi : index < n) (row : R5 n index base input s)
    (idx : Nat) (idxlt : idx + 5 < 2 ^ 40)
    (hseH : signExtend12 (BitVec.ofNat 12 (16 * o + 8)) = (16 * o + 8 : Word))
    (hseL : signExtend12 (BitVec.ofNat 12 (16 * o)) = (16 * o : Word))
    (hcode : ∀ k : Fin 5, (image.code[idx + k]?).bind decodeInstruction = some (row5Instr o k))
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ R5 n (index + 1) base input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 5)) ∧
      ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → next.getReg r = s.getReg r :=
  row5_body access (by decide) (by decide) dims o ho hio hi row idx idxlt hseH hseL hcode pat


/-- Sign-extension facts for the literal store offsets of the fixed-offset rows. -/
private theorem se_high (o : Nat) (ho : o < 16) :
    signExtend12 (BitVec.ofNat 12 (16 * o + 8)) = (16 * o + 8 : Word) := by
  interval_cases o <;> decide

private theorem se_low (o : Nat) (ho : o ≤ 16) :
    signExtend12 (BitVec.ofNat 12 (16 * o)) = (16 * o : Word) := by
  interval_cases o <;> decide

private theorem low_word (o : Nat) : (16 * o : Word) = word (16 * o) := by
  apply BitVec.eq_of_toNat_eq; simp [word, BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.reducePow]

/-- Proof-free view of the fixed-offset row instructions. -/
private def row5InstrN (o : Nat) : Nat → Instruction
  | 0 => .base (.LD .x8 .x10 8)
  | 1 => .base (.SRAI .x9 .x8 63)
  | 2 => .base (.SD .x11 .x9 (BitVec.ofNat 12 (16 * o + 8)))
  | 3 => .base (.SD .x11 .x8 (BitVec.ofNat 12 (16 * o)))
  | _ => .base (.ADD .x10 .x10 .x6)

private theorem row5Instr_eq (o : Nat) (k : Fin 5) : row5Instr o k = row5InstrN o k.val := by
  fin_cases k <;> rfl

/-- One fixed-offset row from image index `idx` with slot offset `o`. -/
private theorem row5_at {n index base o : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess 2 n regions) (dims : n ≤ 64)
    (hlt : index < n) (ho : o < 16) (hbase : index = base + o) (row : R5 n index base input s)
    (idx : Nat) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) (idxlt : idx + 5 < 2 ^ 40)
    (hcode : ∀ m < 5, (image.code[idx + m]?).bind decodeInstruction = some (row5InstrN o m)) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ R5 n (index + 1) base input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 5)) ∧
      ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → next.getReg r = s.getReg r :=
  row5 access dims o ho hbase hlt row idx idxlt (se_high o ho) (se_low o (by omega))
    (fun k => (row5Instr_eq o k) ▸ (hcode k.val k.isLt : (image.code[idx + ↑k]?).bind decodeInstruction = some (row5InstrN o ↑k))) pat

/-- `count` fixed-offset rows (slot offsets `o0 … o0+count-1`) from image index `idx`. -/
private theorem rows_block5 {n index base count o0 : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess 2 n regions) (dims : n ≤ 64)
    (hlt : index + count ≤ n) (ho : o0 + count ≤ 16) (row : R5 n index base input s)
    (idx : Nat) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) (idxlt : idx + 5 * count < 2 ^ 40)
    (hbase : index = base + o0)
    (hcode : ∀ m < 5 * count, (image.code[idx + m]?).bind decodeInstruction =
      some (row5InstrN (o0 + m / 5) (m % 5))) :
    ∃ next, GuardedRuns regions image s next (5 * count) (5 * count) ∧
      R5 n (index + count) base input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 5 * count)) ∧
      ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → next.getReg r = s.getReg r := by
  induction count generalizing index idx o0 s with
  | zero => exact ⟨s, GuardedRuns.zero regions image s, row, pat, fun r _ _ _ => rfl⟩
  | succ count ih =>
    have hc1 : ∀ m < 5, (image.code[idx + m]?).bind decodeInstruction = some (row5InstrN o0 m) := by
      intro m hm
      have h := hcode m (by omega)
      rw [Nat.div_eq_of_lt (show m < 5 by omega), Nat.mod_eq_of_lt (show m < 5 by omega)] at h
      exact h
    obtain ⟨mid, first, row1, pcm, keep⟩ :=
      row5_at access dims (hlt := by omega) (ho := by omega) hbase row idx pat (by omega) hc1
    have step : ∀ m < 5 * count, (image.code[idx + 5 + m]?).bind decodeInstruction =
        some (row5InstrN (o0 + 1 + m / 5) (m % 5)) := by
      intro m hm
      have h := hcode (5 + m) (by omega)
      have hd : (5 + m) / 5 = 1 + m / 5 := by omega
      have hm5 : (5 + m) % 5 = m % 5 := by omega
      rw [hd, hm5] at h
      simpa only [Nat.add_assoc] using h
    obtain ⟨next, rest, row2, pcm2, keep2⟩ := ih (index := index + 1) (s := mid) (o0 := o0 + 1)
      (hlt := by omega) (ho := by omega) row1 (idx + 5) pcm (idxlt := by omega) (by omega) step
    refine ⟨next, ?_, ?_, ?_, fun r h8 h9 h10 => (keep2 r h8 h9 h10).trans (keep r h8 h9 h10)⟩
    · simpa [Nat.mul_add, Nat.mul_one, Nat.add_comm] using first.thenDo rest
    · simpa [Nat.add_comm 1 count, Nat.add_assoc] using row2
    · rw [pcm2]; congr 1 <;> omega

/-- `addi a1, a1, 16p` at image index `bidx`. -/
private theorem bump {n index base p : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 64) (hp : p ≤ 16) (hlt : base + p ≤ n)
    (row : R5 n index base input s)
    (bidx : Nat) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * bidx)) (bidxlt : bidx + 1 < 2 ^ 40)
    (hcode : (image.code[bidx]?).bind decodeInstruction =
      some (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 (16 * p))))) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ R5 n index (base + p) input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 1)) ∧
      ∀ r : Reg, r ≠ .x11 → next.getReg r = s.getReg r := by
  let next := execInstrBr s (.ADDI .x11 .x11 (BitVec.ofNat 12 (16 * p)))
  have branch : GuardedRuns regions image s next 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s bidx (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 (16 * p))))
      (by omega) pat hcode) rfl rfl
  have nextX11 : next.getReg .x11 = s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (16 * p)) := by
    simp [next, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  have nextRegs (r : Reg) (h : r ≠ .x11) : next.getReg r = s.getReg r := by
    cases r <;> simp [next, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC] <;>
      try exact absurd rfl h
  have nextMem : ∀ w : Word, next.getMem w = s.getMem w := by
    intro w
    simp [next, execInstrBr, MachineState.getMem, MachineState.setReg, MachineState.setPC]
  have pcNext : next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 1)) := by
    simp only [next, execInstrBr, MachineState.setPC, pat]
    rw [pc_step]; apply congrArg (BitVec.ofNat 64); ring
  have dstNext : next.getReg .x11 = word (destination 2 n (base + p)) := by
    rw [nextX11, row.dst, se_low p hp, low_word, dest_shift n base p, ← BitVec.ofNat_add]
  have rs : R5 n index (base + p) input next := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (nextRegs .x6 (by decide)).trans row.strideIn
    · exact (nextRegs .x10 (by decide)).trans row.src
    · exact dstNext
    · exact (nextRegs .x2 (by decide)).trans row.stop
    · intro i; rw [nextMem _]; exact row.inputs i
    · intro i hi; rw [nextMem _]; exact row.outputs i hi
    · intro i hi; rw [nextMem _]; exact row.high i hi
  exact ⟨next, branch, rs, pcNext, nextRegs⟩

/-- `count` consecutive generic rows from image index `idx` (small-n loop). -/
private theorem rows_block {L n index count : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (hlt : index + count ≤ n) (row : RowState L n index input s)
    (idx : Nat) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) (idxlt : idx + 6 * count < 2 ^ 40)
    (hcode : ∀ k < 6 * count, image.code[idx + k]? = image.code[180 + k % 6]?) :
    ∃ next, GuardedRuns regions image s next (6 * count) (6 * count) ∧
      RowState L n (index + count) input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 6 * count)) := by
  induction count generalizing index idx s with
  | zero => exact ⟨s, GuardedRuns.zero regions image s, row, pat⟩
  | succ count ih =>
    obtain ⟨mid, first, row1, pcm, keep⟩ := rowb access hL hL2 dims (by omega) row idx (by omega)
      (fun k hk => by simpa [Nat.mod_eq_of_lt hk] using hcode k (by omega)) pat
    have step : ∀ k < 6 * count, image.code[idx + 6 + k]? = image.code[180 + k % 6]? := by
      intro k hk; have h := hcode (6 + k) (by omega)
      have hm : (6 + k) % 6 = k % 6 := by omega
      rw [hm] at h; simpa only [Nat.add_assoc] using h
    obtain ⟨next, rest, row2, pcm2⟩ := ih (index := index + 1) (s := mid) (by omega) row1 (idx + 6) pcm
      (by omega) step
    refine ⟨next, ?_, ?_, ?_⟩
    · simpa [Nat.mul_add, Nat.mul_one, Nat.add_comm] using first.thenDo rest
    · simpa only [Nat.add_assoc, Nat.add_comm count 1] using row2
    · rw [pcm2]; apply congrArg (BitVec.ofNat 64); ring

private theorem src_ne_stop {n i : Nat} (dims : n ≤ 64) (hn : 0 < n) (hi : i ≤ n) (hne : i ≠ n) :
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

/-- Row-state transfer across a register/memory-preserving step. -/
private theorem keep_rows {L n index : Nat} {input : Fin n → Word} {s next : State}
    (row : RowState L n index input s)
    (keep : ∀ (r : Reg), next.getReg r = s.getReg r) (mem : ∀ (w : Word), next.getMem w = s.getMem w) :
    RowState L n index input next :=
  ⟨(keep .x6).trans row.strideIn, (keep .x7).trans row.strideOut, (keep .x10).trans row.src,
    (keep .x11).trans row.dst, (keep .x12).trans row.stop,
    fun i => by rw [mem, row.inputs],
    fun i hi => by rw [mem, row.outputs i hi],
    fun h i hi => by rw [mem, row.high h i hi]⟩

private theorem keep_R5 {n index base : Nat} {input : Fin n → Word} {s next : State}
    (row : R5 n index base input s)
    (keep : ∀ (r : Reg), next.getReg r = s.getReg r) (mem : ∀ (w : Word), next.getMem w = s.getMem w) :
    R5 n index base input next :=
  ⟨(keep .x6).trans row.strideIn, (keep .x10).trans row.src, (keep .x11).trans row.dst,
    (keep .x2).trans row.stop,
    fun i => by rw [mem, row.inputs],
    fun i hi => by rw [mem, row.outputs i hi],
    fun i hi => by rw [mem, row.high i hi]⟩

/-- One concrete branch: one cycle, registers and memory unchanged. -/
private theorem branch_plain {s : State} {regions : MemoryRegions}
    (bidx : Nat) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * bidx)) (bidxlt : bidx + 1 < 2 ^ 40)
    (b : Instr) (hbranch : (image.code[bidx]?).bind decodeInstruction = some (.base b))
    (h1 : instructionMemoryAllowed (some regions) image s (.base b) = true)
    (h2 : ordinaryStep s (.base b) = some (execInstrBr s b)) (hcyc : instructionCycles (.base b) = 1)
    (keep : ∀ (r : Reg), (execInstrBr s b).getReg r = s.getReg r)
    (memf : ∀ (w : Word), (execInstrBr s b).getMem w = s.getMem w) :
    ∃ next, next = execInstrBr s b ∧ GuardedRuns regions image s next 1 1 ∧
      (∀ (r : Reg), next.getReg r = s.getReg r) ∧ (∀ (w : Word), next.getMem w = s.getMem w) := by
  let next := execInstrBr s b
  have branch := GuardedRuns.ordinary (fetch_of_code image s bidx (.base b) (by omega) pat hbranch) h1 h2
  rw [hcyc] at branch
  have nextRegs (r : Reg) : next.getReg r = s.getReg r := keep r
  have nextMem : ∀ w : Word, next.getMem w = s.getMem w := by
    intro w; exact memf w
  exact ⟨next, rfl, branch, nextRegs, nextMem⟩

/-- Small-n loop iteration from the guard at 179: 8 cycles, one generic row (180–185), `bne` at 186. -/
private theorem small_step {L n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (hi : index + 1 < n) (row : RowState L n index input s)
    (hx2 : s.getReg .x2 = word (DIMENSION_INPUT_BASE + 8 * (n * n)))
    (pat : s.pc = 0x12cc) :
    ∃ next, GuardedRuns regions image s next 8 8 ∧ RowState L n (index + 1) input next ∧
      next.pc = 0x12cc ∧ next.getReg .x2 = s.getReg .x2 := by
  obtain ⟨after, hn, br, keepA, memA⟩ := branch_plain 179 (by simpa using pat) (by decide)
    (.BEQ .x10 .x2 32) (by rfl) (by rfl) (by rfl) (by decide) (fun r => by dsimp [execInstrBr]; split <;> simp) (fun w => by dsimp [execInstrBr]; split <;> simp)
  have pcAfter : after.pc = 0x12d0 := by
    simp only [hn, execInstrBr, MachineState.setPC, beq_iff_eq, keepA, row.src, hx2]
    rw [if_neg (src_ne_stop dims (by omega) (by omega) (by omega))]
    dsimp only
    rw [pat]
    change BitVec.ofNat 64 (0x1000 + 4 * 179) + 4 = _
    decide
  have rsA : RowState L n index input after := keep_rows row keepA memA
  obtain ⟨pre, body, row', pcm, keep⟩ := rowb access hL hL2 dims (by omega) rsA 180 (by decide)
    (fun k hk => by simp only [Nat.mod_eq_of_lt hk]) pcAfter
  obtain ⟨next, hn2, br2, keepB, memB⟩ := branch_plain 186 (by simpa using pcm) (by decide)
    (.BNE .x10 .x2 (-28)) (by rfl) (by rfl) (by rfl) (by decide) (fun r => by dsimp [execInstrBr]; split <;> simp) (fun w => by dsimp [execInstrBr]; split <;> simp)
  have pcNext : next.pc = 0x12cc := by
    simp only [hn2, execInstrBr, MachineState.setPC, bne_iff_ne, keepB, row'.src, keep .x2 (by decide) (by decide) (by decide) (by decide), keepA .x2, hx2]
    rw [if_pos (src_ne_stop dims (by omega) (by omega) (by omega))]
    rw [pcm]
    change BitVec.ofNat 64 (0x1000 + 4 * 186) + BitVec.signExtend 64 (-28 : BitVec 13) = _
    decide
  have rs : RowState L n (index + 1) input next := keep_rows row' keepB memB
  exact ⟨next, br.thenDo (body.thenDo br2), rs, pcNext, by rw [keepB .x2, keep .x2 (by decide) (by decide) (by decide) (by decide), keepA .x2, hx2]⟩

/-- The last row: processed when the source pointer is one short of the stop, so the back-edge at 186
falls through to `E2 = 187`. -/
private theorem small_last {L n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (hl : index + 1 = n) (row : RowState L n index input s)
    (hx2 : s.getReg .x2 = word (DIMENSION_INPUT_BASE + 8 * (n * n)))
    (pat : s.pc = 0x12cc) :
    ∃ next, GuardedRuns regions image s next 8 8 ∧ RowState L n (index + 1) input next ∧ next.pc = 0x12ec ∧
      next.getReg .x2 = s.getReg .x2 := by
  have hi : index < n := by omega
  obtain ⟨after, hn, br, keepA, memA⟩ := branch_plain 179 (by simpa using pat) (by decide)
    (.BEQ .x10 .x2 32) (by rfl) (by rfl) (by rfl) (by decide) (fun r => by dsimp [execInstrBr]; split <;> simp) (fun w => by dsimp [execInstrBr]; split <;> simp)
  have pcAfter : after.pc = 0x12d0 := by
    simp only [hn, execInstrBr, MachineState.setPC, beq_iff_eq, keepA, row.src, hx2]
    rw [if_neg (src_ne_stop dims (by omega) (by omega) (by omega))]
    dsimp only
    rw [pat]
    change BitVec.ofNat 64 (0x1000 + 4 * 179) + 4 = _
    decide
  have rsA : RowState L n index input after := keep_rows row keepA memA
  obtain ⟨pre, body, row', pcm, keep⟩ := rowb access hL hL2 dims (by omega) rsA 180 (by decide)
    (fun k hk => by simp only [Nat.mod_eq_of_lt hk]) pcAfter
  obtain ⟨next, hn2, br2, keepB, memB⟩ := branch_plain 186 (by simpa using pcm) (by decide)
    (.BNE .x10 .x2 (-28)) (by rfl) (by rfl) (by rfl) (by decide) (fun r => by dsimp [execInstrBr]; split <;> simp) (fun w => by dsimp [execInstrBr]; split <;> simp)
  have hx : pre.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * n)) := by simpa [hl, Nat.mul_comm] using row'.src
  have h2 : pre.getReg .x2 = word (DIMENSION_INPUT_BASE + 8 * (n * n)) := by
    rw [keep .x2 (by decide) (by decide) (by decide) (by decide), keepA .x2]; exact hx2
  have pcNext : next.pc = 0x12ec := by
    simp only [hn2, execInstrBr, MachineState.setPC, bne_iff_ne, hx, h2, if_neg, ne_eq]
    rw [pcm]
    change BitVec.ofNat 64 (0x1000 + 4 * 186) + 4 = _
    decide
  have rs : RowState L n (index + 1) input next := keep_rows row' keepB memB
  exact ⟨next, br.thenDo (body.thenDo br2), rs, pcNext, (keepB .x2).trans ((keep .x2 (by decide) (by decide) (by decide) (by decide)).trans (keepA .x2))⟩

/-- The exit guard at 179 when the source pointer has reached the stop: one cycle to `E2 = 187`. -/
private theorem small_exit {L n : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (row : RowState L n n input s) (pat : s.pc = 0x12cc)
    (hx2 : s.getReg .x2 = word (DIMENSION_INPUT_BASE + 8 * (n * n))) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ RowState L n n input next ∧ next.pc = 0x12ec := by
  obtain ⟨next, hn, br, keep, mem⟩ := branch_plain 179 pat (by decide) (.BEQ .x10 .x2 32) (by rfl) (by rfl) (by rfl) (by decide)
    (fun r => by dsimp [execInstrBr]; split <;> simp) (fun w => by dsimp [execInstrBr]; split <;> simp)
  have pcNext : next.pc = 0x12ec := by
    simp only [hn, execInstrBr, MachineState.setPC, beq_iff_eq, row.src, hx2, if_true]
    rw [pat]
    change BitVec.ofNat 64 (0x1000 + 4 * 179) + BitVec.signExtend 64 (32 : BitVec 13) = _
    decide
  exact ⟨next, br, keep_rows row keep mem, pcNext⟩

/-- The small-n loop from the guard at 179: `cnt` rows starting at `index < n`, `8 * cnt` cycles to `E2 = 187`. -/
private theorem small_loop {L n index cnt : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (row : RowState L n index input s) (pat : s.pc = 0x12cc)
    (hx2 : s.getReg .x2 = word (DIMENSION_INPUT_BASE + 8 * (n * n)))
    (hp : index + cnt = n) (hlt : index < n) :
    ∃ finish, GuardedRuns regions image s finish (8 * cnt) (8 * cnt) ∧
      RowState L n n input finish ∧ finish.pc = 0x12ec ∧ finish.getReg .x2 = s.getReg .x2 := by
  induction cnt generalizing index s with
  | zero => exact absurd (by omega) (by omega)
  | succ cnt ih =>
      by_cases hl : index + 1 = n
      · obtain ⟨next, g, rs, pc, k2⟩ := small_last access hL hL2 dims hl row hx2 pat
        exact ⟨next, by convert g using 1 <;> omega, by rw [hl] at rs; exact rs, pc, k2⟩
      · have hidx : index + 1 < n := by omega
        obtain ⟨finish, rest, done, pc2, keep2⟩ := small_step access hL hL2 dims hidx row hx2 pat
        obtain ⟨finish, rest2, done2, pcd, keep3⟩ := ih (index := index + 1) (s := finish) (hp := by omega) (hlt := by omega) (row := done) (pat := pc2) (hx2 := keep2.trans hx2)
        refine ⟨finish, ?_, done2, pcd, keep3.trans keep2⟩
        simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at rest rest2 ⊢
        exact rest.thenDo rest2

/-- Stage with the bit clear: one cycle to `bidx + 5p + 2`. -/
private theorem stage_taken {n index base p bidx : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (bit : Reg) (row : R5 n index base input s)
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * bidx))
    (off : BitVec 13) (hoff : BitVec.signExtend 64 off = BitVec.ofNat 64 ((5 * p + 2) * 4))
    (hbranch : (image.code[bidx]?).bind decodeInstruction = some (.base (.BEQ bit .x0 off)))
    (hcyc : instructionCycles (.base (.BEQ bit .x0 off)) = 1)
    (hbit : s.getReg bit = s.getReg .x0) (bidxlt : bidx + 5 * p + 2 < 2 ^ 40) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ R5 n index base input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 5 * p + 2)) ∧
      ∀ r : Reg, next.getReg r = s.getReg r := by
  obtain ⟨next, hn, br, keep, mem⟩ := branch_plain bidx pat (by omega) (.BEQ bit .x0 off) hbranch (by rfl) (by rfl) hcyc (fun r => by dsimp [execInstrBr]; split <;> simp) (fun w => by dsimp [execInstrBr]; split <;> simp)
  have pcNext : next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 5 * p + 2)) := by
    simp only [hn, execInstrBr, MachineState.setPC, beq_iff_eq, keep]
    rw [if_pos hbit]
    rw [pat]
    change BitVec.ofNat 64 (0x1000 + 4 * bidx) + BitVec.signExtend 64 off = _
    rw [hoff, ← BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64); ring
  exact ⟨next, br, keep_R5 row keep mem, pcNext, keep⟩

/-- Stage with the bit set: `p` fixed-offset rows and the pointer bump. -/
private theorem stage_fall {n index base p bidx : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess 2 n regions) (dims : n ≤ 64) (bit : Reg)
    (hlt : index + p ≤ n) (hple : p ≤ 15) (row : R5 n index base input s) (hbase : index = base)
    (bidx : Nat) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * bidx))
    (off : BitVec 13) (hoff : BitVec.signExtend 64 off = BitVec.ofNat 64 ((5 * p + 2) * 4))
    (hbranch : (image.code[bidx]?).bind decodeInstruction = some (.base (.BEQ bit .x0 off)))
    (hcyc : instructionCycles (.base (.BEQ bit .x0 off)) = 1)
    (hbit : s.getReg bit ≠ s.getReg .x0) (bidxlt : bidx + 5 * p + 2 < 2 ^ 40)
    (hc : ∀ m < 5 * p, (image.code[bidx + 1 + m]?).bind decodeInstruction =
      some (row5InstrN (m / 5) (m % 5)))
    (hb : (image.code[bidx + 5 * p + 1]?).bind decodeInstruction =
      some (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 (16 * p))))) :
    ∃ next, GuardedRuns regions image s next (5 * p + 2) (5 * p + 2) ∧
      R5 n (index + p) (base + p) input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 5 * p + 2)) ∧
      ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → next.getReg r = s.getReg r := by
  obtain ⟨after, hn, br, keepA, memA⟩ := branch_plain bidx pat (by omega) (.BEQ bit .x0 off) hbranch (by rfl) (by rfl) hcyc (fun r => by dsimp [execInstrBr]; split <;> simp) (fun w => by dsimp [execInstrBr]; split <;> simp)
  have pcAfter : after.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 1)) := by
    simp only [hn, execInstrBr, MachineState.setPC, beq_iff_eq, keepA]
    rw [if_neg hbit, pat]
    rw [pc_step]; apply congrArg (BitVec.ofNat 64); ring
  have rsA : R5 n index base input after := keep_R5 row keepA memA
  obtain ⟨pre, body, row', pcm, keepRows⟩ := rows_block5 (o0 := 0) access dims hlt (by omega) rsA (bidx + 1) pcAfter
    (by omega) (by simpa using hbase) (fun m hm => by simpa using hc m hm)
  obtain ⟨next, bumpR, row2, pcm2, keepB⟩ := bump dims (by omega) (by omega) row' (bidx + 5 * p + 1)
    (by rw [pcm]; apply congrArg (BitVec.ofNat 64); ring) (by omega) hb
  have g : GuardedRuns regions image s next (5 * p + 2) (5 * p + 2) := by
    convert br.thenDo (body.thenDo bumpR) using 1 <;> omega
  exact ⟨next, g, row2, pcm2,
    fun r h8 h9 h10 h11 => (keepB r h11).trans ((keepRows r h8 h9 h10).trans (keepA r))⟩
/-- Block layout: number of fixed-offset rows of the block starting at `start`. -/
@[reducible] private def blockLen (start : Nat) : Nat :=
  if start = 9 then 8 else if start = 51 then 4 else if start = 73 then 2 else if start = 85 then 1 else 16

private theorem blockLen92 : blockLen 92 = 16 := rfl
private theorem blockLen9 : blockLen 9 = 8 := rfl
private theorem blockLen51 : blockLen 51 = 4 := rfl
private theorem blockLen73 : blockLen 73 = 2 := rfl
private theorem blockLen85 : blockLen 85 = 1 := rfl

set_option maxHeartbeats 100000000 in
/-- Every fixed-offset row in the image is the loop's row with the same slot offset. -/
private theorem rows5_code (start o k : Nat)
    (hb : o < 8 ∧ start = 9 ∨ o < 4 ∧ start = 51 ∨ o < 2 ∧ start = 73 ∨ o < 1 ∧ start = 85 ∨ o < 16 ∧ start = 92)
    (hk : k < 5) : image.code[start + 5 * o + k]? = image.code[92 + 5 * o + k]? := by
  rcases hb with ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨ho, rfl⟩ <;>
    interval_cases o <;> interval_cases k <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide <;> decide

set_option maxHeartbeats 100000000 in
/-- The sixteen fixed-offset rows of the loop head (image 92–171). -/
private theorem head_code (m : Nat) (hm : m < 80) :
    (image.code[92 + m]?).bind decodeInstruction = some (row5InstrN (m / 5) (m % 5)) := by
  interval_cases m
  all_goals first | exact code_at (92 + 0) 0x00853403 (row5InstrN (0 / 5) (0 % 5)) (by rfl) (by decide) | exact code_at (92 + 1) 0x43f45493 (row5InstrN (1 / 5) (1 % 5)) (by rfl) (by decide) | exact code_at (92 + 2) 0x0095b423 (row5InstrN (2 / 5) (2 % 5)) (by rfl) (by decide) | exact code_at (92 + 3) 0x0085b023 (row5InstrN (3 / 5) (3 % 5)) (by rfl) (by decide) | exact code_at (92 + 4) 0x00650533 (row5InstrN (4 / 5) (4 % 5)) (by rfl) (by decide) | exact code_at (92 + 5) 0x00853403 (row5InstrN (5 / 5) (5 % 5)) (by rfl) (by decide) | exact code_at (92 + 6) 0x43f45493 (row5InstrN (6 / 5) (6 % 5)) (by rfl) (by decide) | exact code_at (92 + 7) 0x0095bc23 (row5InstrN (7 / 5) (7 % 5)) (by rfl) (by decide) | exact code_at (92 + 8) 0x0085b823 (row5InstrN (8 / 5) (8 % 5)) (by rfl) (by decide) | exact code_at (92 + 9) 0x00650533 (row5InstrN (9 / 5) (9 % 5)) (by rfl) (by decide) | exact code_at (92 + 10) 0x00853403 (row5InstrN (10 / 5) (10 % 5)) (by rfl) (by decide) | exact code_at (92 + 11) 0x43f45493 (row5InstrN (11 / 5) (11 % 5)) (by rfl) (by decide) | exact code_at (92 + 12) 0x0295b423 (row5InstrN (12 / 5) (12 % 5)) (by rfl) (by decide) | exact code_at (92 + 13) 0x0285b023 (row5InstrN (13 / 5) (13 % 5)) (by rfl) (by decide) | exact code_at (92 + 14) 0x00650533 (row5InstrN (14 / 5) (14 % 5)) (by rfl) (by decide) | exact code_at (92 + 15) 0x00853403 (row5InstrN (15 / 5) (15 % 5)) (by rfl) (by decide) | exact code_at (92 + 16) 0x43f45493 (row5InstrN (16 / 5) (16 % 5)) (by rfl) (by decide) | exact code_at (92 + 17) 0x0295bc23 (row5InstrN (17 / 5) (17 % 5)) (by rfl) (by decide) | exact code_at (92 + 18) 0x0285b823 (row5InstrN (18 / 5) (18 % 5)) (by rfl) (by decide) | exact code_at (92 + 19) 0x00650533 (row5InstrN (19 / 5) (19 % 5)) (by rfl) (by decide) | exact code_at (92 + 20) 0x00853403 (row5InstrN (20 / 5) (20 % 5)) (by rfl) (by decide) | exact code_at (92 + 21) 0x43f45493 (row5InstrN (21 / 5) (21 % 5)) (by rfl) (by decide) | exact code_at (92 + 22) 0x0495b423 (row5InstrN (22 / 5) (22 % 5)) (by rfl) (by decide) | exact code_at (92 + 23) 0x0485b023 (row5InstrN (23 / 5) (23 % 5)) (by rfl) (by decide) | exact code_at (92 + 24) 0x00650533 (row5InstrN (24 / 5) (24 % 5)) (by rfl) (by decide) | exact code_at (92 + 25) 0x00853403 (row5InstrN (25 / 5) (25 % 5)) (by rfl) (by decide) | exact code_at (92 + 26) 0x43f45493 (row5InstrN (26 / 5) (26 % 5)) (by rfl) (by decide) | exact code_at (92 + 27) 0x0495bc23 (row5InstrN (27 / 5) (27 % 5)) (by rfl) (by decide) | exact code_at (92 + 28) 0x0485b823 (row5InstrN (28 / 5) (28 % 5)) (by rfl) (by decide) | exact code_at (92 + 29) 0x00650533 (row5InstrN (29 / 5) (29 % 5)) (by rfl) (by decide) | exact code_at (92 + 30) 0x00853403 (row5InstrN (30 / 5) (30 % 5)) (by rfl) (by decide) | exact code_at (92 + 31) 0x43f45493 (row5InstrN (31 / 5) (31 % 5)) (by rfl) (by decide) | exact code_at (92 + 32) 0x0695b423 (row5InstrN (32 / 5) (32 % 5)) (by rfl) (by decide) | exact code_at (92 + 33) 0x0685b023 (row5InstrN (33 / 5) (33 % 5)) (by rfl) (by decide) | exact code_at (92 + 34) 0x00650533 (row5InstrN (34 / 5) (34 % 5)) (by rfl) (by decide) | exact code_at (92 + 35) 0x00853403 (row5InstrN (35 / 5) (35 % 5)) (by rfl) (by decide) | exact code_at (92 + 36) 0x43f45493 (row5InstrN (36 / 5) (36 % 5)) (by rfl) (by decide) | exact code_at (92 + 37) 0x0695bc23 (row5InstrN (37 / 5) (37 % 5)) (by rfl) (by decide) | exact code_at (92 + 38) 0x0685b823 (row5InstrN (38 / 5) (38 % 5)) (by rfl) (by decide) | exact code_at (92 + 39) 0x00650533 (row5InstrN (39 / 5) (39 % 5)) (by rfl) (by decide) | exact code_at (92 + 40) 0x00853403 (row5InstrN (40 / 5) (40 % 5)) (by rfl) (by decide) | exact code_at (92 + 41) 0x43f45493 (row5InstrN (41 / 5) (41 % 5)) (by rfl) (by decide) | exact code_at (92 + 42) 0x0895b423 (row5InstrN (42 / 5) (42 % 5)) (by rfl) (by decide) | exact code_at (92 + 43) 0x0885b023 (row5InstrN (43 / 5) (43 % 5)) (by rfl) (by decide) | exact code_at (92 + 44) 0x00650533 (row5InstrN (44 / 5) (44 % 5)) (by rfl) (by decide) | exact code_at (92 + 45) 0x00853403 (row5InstrN (45 / 5) (45 % 5)) (by rfl) (by decide) | exact code_at (92 + 46) 0x43f45493 (row5InstrN (46 / 5) (46 % 5)) (by rfl) (by decide) | exact code_at (92 + 47) 0x0895bc23 (row5InstrN (47 / 5) (47 % 5)) (by rfl) (by decide) | exact code_at (92 + 48) 0x0885b823 (row5InstrN (48 / 5) (48 % 5)) (by rfl) (by decide) | exact code_at (92 + 49) 0x00650533 (row5InstrN (49 / 5) (49 % 5)) (by rfl) (by decide) | exact code_at (92 + 50) 0x00853403 (row5InstrN (50 / 5) (50 % 5)) (by rfl) (by decide) | exact code_at (92 + 51) 0x43f45493 (row5InstrN (51 / 5) (51 % 5)) (by rfl) (by decide) | exact code_at (92 + 52) 0x0a95b423 (row5InstrN (52 / 5) (52 % 5)) (by rfl) (by decide) | exact code_at (92 + 53) 0x0a85b023 (row5InstrN (53 / 5) (53 % 5)) (by rfl) (by decide) | exact code_at (92 + 54) 0x00650533 (row5InstrN (54 / 5) (54 % 5)) (by rfl) (by decide) | exact code_at (92 + 55) 0x00853403 (row5InstrN (55 / 5) (55 % 5)) (by rfl) (by decide) | exact code_at (92 + 56) 0x43f45493 (row5InstrN (56 / 5) (56 % 5)) (by rfl) (by decide) | exact code_at (92 + 57) 0x0a95bc23 (row5InstrN (57 / 5) (57 % 5)) (by rfl) (by decide) | exact code_at (92 + 58) 0x0a85b823 (row5InstrN (58 / 5) (58 % 5)) (by rfl) (by decide) | exact code_at (92 + 59) 0x00650533 (row5InstrN (59 / 5) (59 % 5)) (by rfl) (by decide) | exact code_at (92 + 60) 0x00853403 (row5InstrN (60 / 5) (60 % 5)) (by rfl) (by decide) | exact code_at (92 + 61) 0x43f45493 (row5InstrN (61 / 5) (61 % 5)) (by rfl) (by decide) | exact code_at (92 + 62) 0x0c95b423 (row5InstrN (62 / 5) (62 % 5)) (by rfl) (by decide) | exact code_at (92 + 63) 0x0c85b023 (row5InstrN (63 / 5) (63 % 5)) (by rfl) (by decide) | exact code_at (92 + 64) 0x00650533 (row5InstrN (64 / 5) (64 % 5)) (by rfl) (by decide) | exact code_at (92 + 65) 0x00853403 (row5InstrN (65 / 5) (65 % 5)) (by rfl) (by decide) | exact code_at (92 + 66) 0x43f45493 (row5InstrN (66 / 5) (66 % 5)) (by rfl) (by decide) | exact code_at (92 + 67) 0x0c95bc23 (row5InstrN (67 / 5) (67 % 5)) (by rfl) (by decide) | exact code_at (92 + 68) 0x0c85b823 (row5InstrN (68 / 5) (68 % 5)) (by rfl) (by decide) | exact code_at (92 + 69) 0x00650533 (row5InstrN (69 / 5) (69 % 5)) (by rfl) (by decide) | exact code_at (92 + 70) 0x00853403 (row5InstrN (70 / 5) (70 % 5)) (by rfl) (by decide) | exact code_at (92 + 71) 0x43f45493 (row5InstrN (71 / 5) (71 % 5)) (by rfl) (by decide) | exact code_at (92 + 72) 0x0e95b423 (row5InstrN (72 / 5) (72 % 5)) (by rfl) (by decide) | exact code_at (92 + 73) 0x0e85b023 (row5InstrN (73 / 5) (73 % 5)) (by rfl) (by decide) | exact code_at (92 + 74) 0x00650533 (row5InstrN (74 / 5) (74 % 5)) (by rfl) (by decide) | exact code_at (92 + 75) 0x00853403 (row5InstrN (75 / 5) (75 % 5)) (by rfl) (by decide) | exact code_at (92 + 76) 0x43f45493 (row5InstrN (76 / 5) (76 % 5)) (by rfl) (by decide) | exact code_at (92 + 77) 0x0e95bc23 (row5InstrN (77 / 5) (77 % 5)) (by rfl) (by decide) | exact code_at (92 + 78) 0x0e85b823 (row5InstrN (78 / 5) (78 % 5)) (by rfl) (by decide) | exact code_at (92 + 79) 0x00650533 (row5InstrN (79 / 5) (79 % 5)) (by rfl) (by decide)

/-- Image facts for a block of `L` fixed-offset rows starting at `start`. -/
private theorem start_code' (start L : Nat) (hL : blockLen start = L)
    (hs : start = 92 ∨ start = 9 ∨ start = 51 ∨ start = 73 ∨ start = 85) :
    ∀ m < 5 * L, (image.code[start + m]?).bind decodeInstruction =
      some (row5InstrN (m / 5) (m % 5)) := by
  intro m hm
  have hdm := Nat.div_add_mod m 5
  have ho : m / 5 < L := by omega
  have hk : m % 5 < 5 := Nat.mod_lt _ (by decide)
  have hb : m / 5 < 8 ∧ start = 9 ∨
      m / 5 < 4 ∧ start = 51 ∨
      m / 5 < 2 ∧ start = 73 ∨
      m / 5 < 1 ∧ start = 85 ∨
      m / 5 < 16 ∧ start = 92 := by
    rw [← hL] at ho
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [blockLen92, blockLen9, blockLen51, blockLen73, blockLen85] at ho
    all_goals first | exact Or.inl ⟨ho, rfl⟩ | exact Or.inr (Or.inl ⟨ho, rfl⟩) | exact Or.inr (Or.inr (Or.inl ⟨ho, rfl⟩)) | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ho, rfl⟩))) | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ho, rfl⟩)))
  have e1 : (m / 5 * 5 + m % 5) / 5 = m / 5 := by omega
  have e2 : (m / 5 * 5 + m % 5) % 5 = m % 5 := by omega
  have hh := head_code (m / 5 * 5 + m % 5) (by omega)
  rw [e1, e2] at hh
  rw [show start + m = start + 5 * (m / 5) + m % 5 by omega]
  rw [rows5_code start (m / 5) (m % 5) hb hk]
  have hij : 92 + 5 * (m / 5) + m % 5 = 92 + (m / 5 * 5 + m % 5) := by omega
  rw [hij]
  exact hh

/-- Image facts for the fixed-offset rows starting at `start`. -/
private theorem start_code (start : Nat)
    (hs : start = 92 ∨ start = 9 ∨ start = 51 ∨ start = 73 ∨ start = 85) :
    ∀ m < 5 * blockLen start, (image.code[start + m]?).bind decodeInstruction =
      some (row5InstrN (m / 5) (m % 5)) := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact start_code' 92 16 rfl (Or.inl rfl)
  · exact start_code' 9 8 rfl (Or.inr (Or.inl rfl))
  · exact start_code' 51 4 rfl (Or.inr (Or.inr (Or.inl rfl)))
  · exact start_code' 73 2 rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact start_code' 85 1 rfl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
/-- One turn of the sixteen-row loop: eighty rows, the pointer bump and the back edge, 82 cycles. -/
private theorem big_iter {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess 2 n regions) (dims : n ≤ 64)
    (hp : index + 16 < n) (row : R5 n index index input s)
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 92)) :
    ∃ next, GuardedRuns regions image s next 82 82 ∧ R5 n (index + 16) (index + 16) input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * 92) := by
  have hlt : 0 < n := by omega
  have key : ∀ idx : Nat, idx = 92 → s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx) →
      ∃ next, GuardedRuns regions image s next 82 82 ∧ R5 n (index + 16) (index + 16) input next ∧
        next.pc = BitVec.ofNat 64 (0x1000 + 4 * idx) := by
    intro idx hidx hpat
    have hL : blockLen idx = 16 := by rw [hidx]; exact blockLen92
    have hc : ∀ m < 5 * 16, (image.code[idx + m]?).bind decodeInstruction =
        some (row5InstrN (0 + m / 5) (m % 5)) := by
      simpa only [Nat.zero_add] using start_code' idx 16 hL (Or.inl hidx)
    obtain ⟨pre, body, row', pcm, keepRows⟩ :=
      rows_block5 (o0 := 0) (count := 16) access dims (by omega) (by omega) row idx hpat (by omega) (by omega) hc
    obtain ⟨mid, bumpR, row2, pcm2, keepB⟩ := bump (regions := regions) (p := 16) dims (by decide) (by omega) row' 172
      (by rw [pcm, hidx]) (by omega)
      (code_at 172 0x10058593 (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 256))) (by rfl) (by decide))
    obtain ⟨next, hn, br2, keepC, memC⟩ := branch_plain (regions := regions) 173 (by simpa using pcm2) (by decide)
      (.BNE .x10 .x2 (-324)) (code_at 173 0xea251ee3 (.base (.BNE .x10 .x2 (-324))) (by rfl) (by decide))
      (by rfl) (by rfl) (by decide) (fun r => by dsimp [execInstrBr]; split <;> simp) (fun w => by dsimp [execInstrBr]; split <;> simp)
    have pcNext : next.pc = BitVec.ofNat 64 (0x1000 + 4 * 92) := by
      simp only [hn, execInstrBr, MachineState.setPC, bne_iff_ne, keepC, row2.src, row2.stop,
        row2.stop]
      have hne : word (DIMENSION_INPUT_BASE + 8 * (n * (index + 16))) ≠
          word (DIMENSION_INPUT_BASE + 8 * (n * n)) :=
        src_ne_stop (n := n) (i := index + 16) dims hlt (by omega : index + 16 ≤ n) (by omega : index + 16 ≠ n)
      rw [if_pos hne]
      simp only [pcm2]
      change BitVec.ofNat 64 (0x1000 + 4 * 173) + BitVec.signExtend 64 (-324 : BitVec 13) = _
      decide
    refine ⟨next, ?_, keep_R5 row2 keepC memC, by rw [hidx]; exact pcNext⟩
    convert body.thenDo (bumpR.thenDo br2) using 1 <;> omega
  exact key 92 rfl pat

private theorem land_pow_two (x b : Nat) : x &&& 2 ^ b = 2 ^ b * ((x / 2 ^ b) % 2) := by
  have tb : ∀ (y j : Nat), y.testBit j = decide ((y / 2 ^ j) % 2 = 1) := by
    intro y j
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases hv : y / 2 ^ j % 2 = 1 <;> simp [hv]
  have key : ∀ j, 0 < j → ((1 : Nat) / 2 ^ j) = 0 := by
    intro j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      have hp : 0 < 2 ^ j := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      exact Nat.div_eq_of_lt (by omega)
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.mul_comm, Nat.testBit_mul_two_pow, tb x i]
  by_cases h1 : i = b
  · subst h1
    rw [Nat.sub_self, tb _ 0]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with hh | hh <;> rw [hh] <;> simp
  · have hb3 : ¬ (b = i) := fun h => h1 h.symm
    rcases Nat.lt_or_ge i b with hlt | hge
    · simp [Nat.not_le.mpr hlt, hb3]
    · rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ b) with h | h <;> rw [h] <;>
        simp [tb, key (i - b) (by omega), hb3]

/-- The mask register for bit `b` of the dimension. -/
private theorem mask_bit (x : Nat) {b : Nat} :
    word x &&& BitVec.ofNat 64 (2 ^ b) = BitVec.ofNat 64 (2 ^ b * ((x / 2 ^ b) % 2)) := by
  rw [word, ← BitVec.ofNat_and, land_pow_two]

/-- From nine dimensions on every precision uses two output limbs per slot. -/
private theorem outputLimbs_two {p : Nat} (hp : 9 ≤ p) (hp2 : p ≤ 64) :
    outputLimbs p 34359738360 1 = 2 := by
  interval_cases p <;> decide

/-- The dimension-minus-nine register is negative exactly for `n ≤ 8`. -/
private theorem blt_small {n : Nat} (h : n ≤ 8) :
    BitVec.slt (word n + BitVec.signExtend 64 (-9 : BitVec 12)) (0 : BitVec 64) = true := by
  interval_cases n <;> decide

private theorem blt_big {n : Nat} (h : 9 ≤ n) (h2 : n ≤ 64) :
    BitVec.slt (word n + BitVec.signExtend 64 (-9 : BitVec 12)) (0 : BitVec 64) = false := by
  interval_cases n <;> decide

/-- The loop guard at 91: one cycle; leaves the row state untouched. -/
private theorem guard91 {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 64) (hle : index ≤ n) (row : R5 n index index input s)
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 91)) :
    ∃ next, GuardedRuns regions image s next 1 1 ∧ R5 n index index input next ∧
      next.pc = (if index = n then BitVec.ofNat 64 (0x1000 + 4 * 174) else BitVec.ofNat 64 (0x1000 + 4 * 92)) := by
  obtain ⟨next, hn, br, keep, mem⟩ := branch_plain 91 pat (by decide) (.BEQ .x10 .x2 332)
    (code_at 91 0x14250663 (.base (.BEQ .x10 .x2 332)) (by rfl) (by decide)) (by rfl) (by rfl) (by decide)
    (fun r => by dsimp [execInstrBr]; split <;> simp) (fun w => by dsimp [execInstrBr]; split <;> simp)
  refine ⟨next, br, keep_R5 row keep mem, ?_⟩
  simp only [hn, execInstrBr, MachineState.setPC, beq_iff_eq, row.src, row.stop]
  by_cases h : index = n
  · simp only [src_eq_stop h, if_true, h, pat]
    decide
  · simp only [src_ne_stop dims (by omega) (by omega : index ≤ n) h, if_false, pat, h]
    rw [pc_step]

/-- The last turn of the sixteen-row loop: eighty rows, the pointer bump and the fall-through
back edge, 82 cycles, ending at the epilogue. -/
private theorem big_last {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess 2 n regions) (dims : n ≤ 64)
    (hp : index + 16 = n) (row : R5 n index index input s)
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 92)) :
    ∃ next, GuardedRuns regions image s next 82 82 ∧ R5 n (index + 16) (index + 16) input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * 174) := by
  have hlt : 0 < n := by omega
  have hL : blockLen 92 = 16 := blockLen92
  have hc : ∀ m < 5 * 16, (image.code[92 + m]?).bind decodeInstruction =
      some (row5InstrN (0 + m / 5) (m % 5)) := by
    simpa only [Nat.zero_add] using start_code' 92 16 hL (Or.inl rfl)
  obtain ⟨pre, body, row', pcm, _⟩ := rows_block5 (o0 := 0) (count := 16) access dims (by omega) (by omega) row 92 pat (by omega) (by omega) hc
  obtain ⟨mid, bumpR, row2, pcm2, keepB⟩ := bump (regions := regions) (p := 16) dims (by decide) (by omega) row' 172
    (by rw [pcm]) (by omega)
    (code_at 172 0x10058593 (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 256))) (by rfl) (by decide))
  obtain ⟨next, hn, br2, keepC, memC⟩ := branch_plain (regions := regions) 173 (by simpa using pcm2) (by decide)
    (.BNE .x10 .x2 (-324)) (code_at 173 0xea251ee3 (.base (.BNE .x10 .x2 (-324))) (by rfl) (by decide))
    (by rfl) (by rfl) (by decide) (fun r => by dsimp [execInstrBr]; split <;> simp) (fun w => by dsimp [execInstrBr]; split <;> simp)
  have pcNext : next.pc = BitVec.ofNat 64 (0x1000 + 4 * 174) := by
    simp only [hn, execInstrBr, MachineState.setPC, bne_iff_ne, keepC, row2.src, row2.stop]
    have heq : word (DIMENSION_INPUT_BASE + 8 * (n * (index + 16))) =
        word (DIMENSION_INPUT_BASE + 8 * (n * n)) := by rw [hp]
    simp only [heq, ne_self_iff_false, if_false, pcm2]
    rw [pc_step]
  refine ⟨next, ?_, keep_R5 row2 keepC memC, pcNext⟩
  convert body.thenDo (bumpR.thenDo br2) using 1 <;> omega

/-- The turns of the sixteen-row loop from the loop head 92: `82 * cnt` cycles, ending at the
epilogue. -/
private theorem big_turns {n index cnt : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess 2 n regions) (dims : n ≤ 64)
    (row : R5 n index index input s) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 92))
    (hp : index + 16 * cnt = n) (hpos : 0 < cnt) :
    ∃ finish, GuardedRuns regions image s finish (82 * cnt) (82 * cnt) ∧
      R5 n n n input finish ∧ finish.pc = BitVec.ofNat 64 (0x1000 + 4 * 174) := by
  rcases cnt with _ | cnt
  · exact absurd hpos (by omega)
  · rcases Nat.eq_zero_or_pos cnt with h1 | h1
    · subst h1
      have hn : index + 16 = n := by simpa using hp
      subst hn
      simpa only [Nat.mul_one] using big_last access dims rfl row pat
    · obtain ⟨next, it, rs2, pcm2⟩ := big_iter access dims (by omega) row pat
      obtain ⟨finish, rest, done, pcd⟩ := big_turns access dims (cnt := cnt) rs2 pcm2 (by omega) (by omega)
      refine ⟨finish, ?_, done, pcd⟩
      convert it.thenDo rest using 1 <;> omega

/-- The sixteen-row loop: one guard cycle, then `82 * cnt` turn cycles, ending at the epilogue. -/
private theorem big_loop {n index cnt : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess 2 n regions) (dims : n ≤ 64)
    (row : R5 n index index input s) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 91))
    (hp : index + 16 * cnt = n) :
    ∃ finish, GuardedRuns regions image s finish (1 + 82 * cnt) (1 + 82 * cnt) ∧
      R5 n n n input finish ∧ finish.pc = BitVec.ofNat 64 (0x1000 + 4 * 174) := by
  rcases cnt with _ | cnt
  · obtain ⟨m, g, rs, pcm⟩ := guard91 dims (by omega) row pat
    have hn0 : index = n := by simpa using hp
    rw [if_pos hn0] at pcm
    exact ⟨m, g, by rw [hn0] at rs; exact rs, pcm⟩
  · obtain ⟨m, g, rs, pcm⟩ := guard91 dims (by omega) row pat
    rw [if_neg (by omega : index ≠ n)] at pcm
    obtain ⟨finish, rest, done, pcd⟩ := big_turns access dims (cnt := cnt + 1) rs pcm (by omega) (by omega)
    refine ⟨finish, ?_, done, pcd⟩
    convert g.thenDo rest using 1 <;> omega

/-- Small path entry: `bltz x3` taken at 7 (one cycle) to 177, then `slli x7, x14, 3` and
`mv x12, x2` put a generic row state at the small loop guard at 179. -/
private theorem small_entry {L n : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (h : n ≤ 8)
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 7)) (h3 : s.getReg .x3 = word n + BitVec.signExtend 64 (-9 : BitVec 12))
    (strideIn : s.getReg .x6 = word (8 * n)) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination L n 0)) (limbs : s.getReg .x14 = word L)
    (stop : s.getReg .x2 = word (DIMENSION_INPUT_BASE + 8 * (n * n)))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    ∃ next, GuardedRuns regions image s next 3 3 ∧ RowState L n 0 input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * 179) ∧ next.getReg .x2 = s.getReg .x2 := by
  let b := execInstrBr s (.BLT .x3 .x0 680)
  let t := execInstrBr b (.SLLI .x7 .x14 3)
  let next := execInstrBr t (.ADDI .x12 .x2 0)
  have gb : GuardedRuns regions image s b 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 7 (.base (.BLT .x3 .x0 680)) (by decide) pat rfl) rfl rfl
  have pb : b.pc = BitVec.ofNat 64 (0x1000 + 4 * 177) := by
    have hs : (word n + BitVec.signExtend 64 (-9 : BitVec 12)).slt (s.getReg .x0) = true := by
      rw [show s.getReg .x0 = (0 : BitVec 64) from rfl]; exact blt_small h
    simp only [b, execInstrBr, MachineState.setPC, h3, hs, if_true, pat]
    decide
  have gt : GuardedRuns regions image b t 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image b 177 (.base (.SLLI .x7 .x14 3)) (by decide) pb rfl) rfl rfl
  have pt : t.pc = BitVec.ofNat 64 (0x1000 + 4 * 178) := by
    change b.pc + 4 = _
    rw [pb]; decide
  have gn : GuardedRuns regions image t next 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image t 178 (.base (.ADDI .x12 .x2 0)) (by decide) pt rfl) rfl rfl
  have kb (x : Reg) (hx7n : x ≠ .x7) : t.getReg x = b.getReg x := by
    cases x
    case x0 => rfl
    all_goals
      simp only [t, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      change (fun r' => if (r' == .x7) = true then b.regs .x14 <<< 3 else b.regs r') _ = _
      first
      | exact absurd rfl hx7n
      | (simp only [beq_self_eq_true, if_true]; rw [if_neg (by decide)])
  have kn (x : Reg) (hx12n : x ≠ .x12) : next.getReg x = t.getReg x := by
    cases x
    case x0 => rfl
    all_goals
      simp only [next, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      change (fun r' => if (r' == .x12) = true then t.regs .x2 + signExtend12 0 else t.regs r') _ = _
      first
      | exact absurd rfl hx12n
      | (simp only [beq_self_eq_true, if_true]; rw [if_neg (by decide)])
  have kbt (r : Reg) : b.getReg r = s.getReg r := by
    simp only [b, execInstrBr]
    split
    · rfl
    · rfl
  have x7 : next.getReg .x7 = word (8 * L) := by
    have h : t.getReg .x7 = b.getReg .x14 <<< 3 := by
      simp only [t, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      change (fun r' => if (r' == .x7) = true then b.regs .x14 <<< 3 else b.regs r') .x7 = _
      simp only [beq_self_eq_true, if_true, MachineState.getReg]
    rw [kn .x7 (by decide), h, kbt, limbs, stride_shift]
  have x12 : next.getReg .x12 = word (DIMENSION_INPUT_BASE + 8 * (n * n)) := by
    have h : next.getReg .x12 = t.getReg .x2 + signExtend12 0 := by
      simp only [next, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      change (fun r' => if (r' == .x12) = true then t.regs .x2 + signExtend12 0 else t.regs r') .x12 = _
      simp only [beq_self_eq_true, if_true, MachineState.getReg]
    rw [h, kb .x2 (by decide), kbt, stop]
    have h0 : signExtend12 (0 : BitVec 12) = 0 := by decide
    rw [h0]; simp
  have kx (r : Reg) (hr : r ≠ .x7) (hr2 : r ≠ .x12) : next.getReg r = s.getReg r := by
    rw [kn r hr2, kb r hr, kbt]
  refine ⟨next, gb.thenDo (gt.thenDo gn), ⟨?_, x7, ?_, ?_, x12, ?_, ?_, ?_⟩, ?_,
    (kn .x2 (by decide)).trans ((kb .x2 (by decide)).trans (kbt .x2))⟩
  · rw [kx .x6 (by decide) (by decide)]; exact strideIn
  · rw [kx .x10 (by decide) (by decide)]; exact src
  · rw [kx .x11 (by decide) (by decide)]; exact dst
  · intro i
    have h10 : next.getReg .x10 = s.getReg .x10 := by rw [kn .x10 (by decide), kb .x10 (by decide), kbt]
    have hm (w : Word) : next.getMem w = s.getMem w := by
      simp only [next, t, b, execInstrBr]; split <;> rfl
    rw [hm]; exact inputs i
  · intro i hi; exact absurd hi (by omega)
  · intro _ i hi; exact absurd hi (by omega)
  · change t.pc + 4 = _
    rw [pt]; decide

/-- A single `and` mask bit of `n` is zero exactly when the bit is clear. -/
private theorem mask_zero {n k : Nat} (hk : k < 8) :
    word n &&& BitVec.ofNat 64 (2 ^ k) = 0 ↔ n / 2 ^ k % 2 = 0 := by
  rw [mask_bit]
  constructor
  · intro h
    have ht : (2 ^ k * (n / 2 ^ k % 2)) % 2 ^ 64 = 0 := by
      rw [← BitVec.toNat_ofNat]; exact congrArg BitVec.toNat h
    have hle : 2 ^ k * (n / 2 ^ k % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
    have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by simpa using hle) hlt)] at ht
    rcases Nat.mul_eq_zero.mp ht with h | h
    · exact absurd h (Nat.ne_of_gt (Nat.pow_pos (n := k) (by decide : 0 < (2 : Nat))))
    · exact h
  · intro h; rw [h, Nat.mul_zero]; rfl

/-- One peel stage for the bit of weight `2 ^ k`: the `beq` at `bidx`, `p = 2 ^ k` fixed rows and the
`a1` bump. `1 + (5 * p + 1) * bit` cycles. -/
private theorem stage7 {n index base p bidx k : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess 2 n regions) (dims : n ≤ 64) (bit : Reg)
    (row : R5 n index base input s) (hbase : index = base) (hp : p = 2 ^ k) (hple : p ≤ 15)
    (hpn : n / 2 ^ k % 2 = 1 → index + p ≤ n) (hbidx : bidx + 5 * p + 2 < 2 ^ 40)
    (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * bidx)) (off : BitVec 13)
    (hoff : BitVec.signExtend 64 off = BitVec.ofNat 64 ((5 * p + 2) * 4))
    (hbranch : (image.code[bidx]?).bind decodeInstruction = some (.base (.BEQ bit .x0 off)))
    (hbit : s.getReg bit = s.getReg .x0 ↔ n / 2 ^ k % 2 = 0)
    (hc : ∀ m < 5 * p, (image.code[bidx + 1 + m]?).bind decodeInstruction = some (row5InstrN (m / 5) (m % 5)))
    (hb : (image.code[bidx + 5 * p + 1]?).bind decodeInstruction =
      some (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 (16 * p))))) :
    ∃ next, GuardedRuns regions image s next (1 + (5 * p + 1) * (n / 2 ^ k % 2)) (1 + (5 * p + 1) * (n / 2 ^ k % 2)) ∧
      R5 n (index + p * (n / 2 ^ k % 2)) (base + p * (n / 2 ^ k % 2)) input next ∧
      next.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 5 * p + 2)) ∧
      ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → next.getReg r = s.getReg r := by
  have hbcyc : instructionCycles (.base (.BEQ bit .x0 off)) = 1 := rfl
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with hbz | hb1
  · obtain ⟨next, g, rs, pcm, keep⟩ := stage_taken (bidx := bidx) bit row pat off hoff hbranch hbcyc (hbit.2 hbz) hbidx
    exact ⟨next, by rw [hbz, Nat.mul_zero, Nat.add_zero]; exact g, by rw [hbz, Nat.mul_zero, Nat.add_zero]; exact rs, pcm, fun r _ _ _ _ => keep r⟩
  · obtain ⟨next, g, rs, pcm, keepB⟩ := stage_fall (bidx := bidx) access dims bit (hpn hb1) hple row hbase bidx pat off hoff
      hbranch hbcyc (fun h => by rw [hbit.1 h] at hb1; exact absurd hb1 (by decide)) hbidx hc hb
    have hb' : base + p = index + p := by rw [← hbase]
    refine ⟨next, ?_, ?_, pcm, fun r h8 h9 h10 h11 => keepB r h8 h9 h10 h11⟩
    · convert g using 1 <;> simp only [hb1, Nat.mul_one] <;> omega
    · simpa only [hb1, Nat.mul_one, ← hbase] using rs

/-- The `R5` invariant at the end of the main path is the generic row state at the last row. -/
private theorem r5_exit {n : Nat} {input : Fin n → Word} {s : State}
    (hx7 : s.getReg .x7 = word (8 * 2)) (hx12 : s.getReg .x12 = s.getReg .x2)
    (row : R5 n n n input s) : RowState 2 n n input s := by
  obtain ⟨h6, h10, h11, h2, hin, hout, hhigh⟩ := row
  exact ⟨h6, hx7, h10, h11, hx12.trans h2, hin, fun i _ => hout i i.isLt, fun _ i _ => hhigh i i.isLt⟩
set_option maxHeartbeats 16000000

private theorem word_sub8 (x : Nat) (hx : 8 ≤ x) (hb : x < 2 ^ 64) :
    ((word x + signExtend12 (-8) : Word)) = word (x - 8) := by
  rw [show signExtend12 (-8) = -(8 : Word) from rfl, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have h1 : 2 ^ 64 - 8 + x = 2 ^ 64 + (x - 8) := by omega
  rw [show BitVec.toNat (8 : Word) = 8 from rfl, h1, Nat.add_mod, Nat.mod_self, Nat.zero_add]
  omega

/-- Epilogue at index `bidx` (`bidx + 2` = `ecall`): `a5 = 1`, `a0 = 0`; two cycles. -/
private theorem epi7 {s : State} {regions : MemoryRegions}
    (bidx : Nat) (pat : s.pc = BitVec.ofNat 64 (0x1000 + 4 * bidx))
    (h1 : (image.code[bidx]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)))
    (h2 : (image.code[bidx + 1]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)))
    (hb : bidx + 2 < 2 ^ 40) :
    ∃ f, GuardedRuns regions image s f 2 2 ∧ f.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 2)) ∧
      f.getReg .x5 = 1 ∧ f.getReg .x10 = 0 ∧ ∀ a, f.getMem a = s.getMem a := by
  let f1 := execInstrBr s (.ADDI .x5 .x0 1)
  let f2 := execInstrBr f1 (.ADDI .x10 .x0 0)
  have fa1 : f1.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 1)) := by
    change s.pc + 4 = _; rw [pat, pc_step]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have fa2 : f2.pc = BitVec.ofNat 64 (0x1000 + 4 * (bidx + 2)) := by
    change f1.pc + 4 = _; rw [fa1, pc_step]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have e1 : GuardedRuns regions image s f1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s bidx (.base (.ADDI .x5 .x0 1)) (by omega) pat h1) rfl rfl
  have e2 : GuardedRuns regions image f1 f2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image f1 (bidx + 1) (.base (.ADDI .x10 .x0 0)) (by omega) fa1 h2) rfl rfl
  have r5 : f2.getReg .x5 = 1 := by
    simp [f2, f1, execInstrBr, MachineState.getReg, MachineState.setReg]
    first | rfl | (dsimp only; repeat' rw [if_neg (by decide)]; rfl)
  have r10 : f2.getReg .x10 = 0 := by
    simp [f2, execInstrBr, MachineState.getReg, MachineState.setReg]
    first | rfl | (dsimp only; repeat' rw [if_neg (by decide)]; rfl)
  have memk : ∀ a, f2.getMem a = s.getMem a := by
    intro a; rfl
  exact ⟨f2, by simpa [Nat.reduceAdd] using e1.thenDo e2, fa2, r5, r10, memk⟩

private theorem execute_copy {L n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions}     (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2) (big : 9 ≤ n → L = 2)
    (pos : 0 < n) (dims : n ≤ 64)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination L n 0)) (count : s.getReg .x12 = word n)
    (limbs : s.getReg .x14 = word L)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i)
    (enough : (if n ≤ 8 then 13 + 8 * n else
      16 + 41 * (n / 8 % 2) + 21 * (n / 4 % 2) + 11 * (n / 2 % 2) + 6 * (n % 2) + 82 * (n / 16)) ≤ fuel) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination L n i.val)) = input i) ∧
      (L = 2 → ∀ i : Fin n, result.state.getMem (word (destination L n i.val + 8)) = (input i).sshiftRight 63) ∧
      result.cycles = if n ≤ 8 then 13 + 8 * n else
      16 + 41 * (n / 8 % 2) + 21 * (n / 4 % 2) + 11 * (n / 2 % 2) + 6 * (n % 2) + 82 * (n / 16) := by
  -- prologue: seven instructions, seven cycles
  let s0 := execInstrBr s (.SLLI .x6 .x12 3)
  let s1 := execInstrBr s0 (.ADDI .x2 .x11 (-8))
  let s2 := execInstrBr s1 (.ANDI .x16 .x12 1)
  let s3 := execInstrBr s2 (.ANDI .x17 .x12 2)
  let s4 := execInstrBr s3 (.ANDI .x18 .x12 4)
  let s5 := execInstrBr s4 (.ANDI .x19 .x12 8)
  let s6 := execInstrBr s5 (.ADDI .x3 .x12 (-9))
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
    (fetch_of_code image s0 1 (.base (.ADDI .x2 .x11 (-8))) (by decide) at0 rfl) rfl rfl
  have e2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 2 (.base (.ANDI .x16 .x12 1)) (by decide) at1 rfl) rfl rfl
  have e3 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 3 (.base (.ANDI .x17 .x12 2)) (by decide) at2 rfl) rfl rfl
  have e4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 4 (.base (.ANDI .x18 .x12 4)) (by decide) at3 rfl) rfl rfl
  have e5 : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 5 (.base (.ANDI .x19 .x12 8)) (by decide) at4 rfl) rfl rfl
  have e6 : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 6 (.base (.ADDI .x3 .x12 (-9))) (by decide) at5 rfl) rfl rfl
  have stepsPro : GuardedRuns regions image s s6 7 7 := by
    simpa [Nat.reduceAdd] using e0.thenDo e1 |>.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo e6
  -- registers after the prologue
  set_option maxRecDepth 8000 in
  have same (r : Reg) (hr : r ≠ Reg.x6 ∧ r ≠ Reg.x2 ∧ r ≠ Reg.x16 ∧ r ≠ Reg.x17 ∧ r ≠ Reg.x18 ∧ r ≠ Reg.x19 ∧
      r ≠ Reg.x3) : s6.getReg r = s.getReg r := by
    simp only [s6, s5, s4, s3, s2, s1, s0, execInstrBr, MachineState.setPC]
    simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
      hr.2.2.2.2.2, if_false, if_true]
  have x6s6 : s6.getReg .x6 = s.getReg .x12 <<< 3 := by
    simp [s6, s5, s4, s3, s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  have x2s6 : s6.getReg .x2 = s.getReg .x11 + signExtend12 (-8) := by
    simp [s6, s5, s4, s3, s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  have x16s6 : s6.getReg .x16 = s.getReg .x12 &&& BitVec.ofNat 64 1 := by
    simp [s6, s5, s4, s3, s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    norm_num [signExtend12]
  have x17s6 : s6.getReg .x17 = s.getReg .x12 &&& BitVec.ofNat 64 2 := by
    simp [s6, s5, s4, s3, s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    norm_num [signExtend12]
  have x18s6 : s6.getReg .x18 = s.getReg .x12 &&& BitVec.ofNat 64 4 := by
    simp [s6, s5, s4, s3, s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    norm_num [signExtend12]
  have x19s6 : s6.getReg .x19 = s.getReg .x12 &&& BitVec.ofNat 64 8 := by
    simp [s6, s5, s4, s3, s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    norm_num [signExtend12]
  have x3s6 : s6.getReg .x3 = s.getReg .x12 + signExtend12 (-9) := by
    simp [s6, s5, s4, s3, s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  have x3w : s6.getReg .x3 = word n + BitVec.signExtend 64 (-9 : BitVec 12) := by rw [x3s6, count]; rfl
  have x6w : s6.getReg .x6 = word (8 * n) := by rw [x6s6, count, stride_shift n]
  have x10w : s6.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [same .x10 (by decide)]; exact src
  have x11w : s6.getReg .x11 = word (destination L n 0) := by rw [same .x11 (by decide)]; exact dst
  have x14w : s6.getReg .x14 = word L := by rw [same .x14 (by decide)]; exact limbs
  have x12w : s6.getReg .x12 = word n := by rw [same .x12 (by decide)]; exact count
  have x2w : s6.getReg .x2 = word (DIMENSION_INPUT_BASE + 8 * (n * n)) := by
    rw [x2s6, dst, word_sub8 (destination L n 0) (by simp [destination]; omega)
      (input_end_lt64 n dims)]
    unfold destination
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := input_end_lt64 n dims; omega)]
    omega
  have at6o : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 7) := by rw [at6]; rfl
  -- the dimension branch at 7
  rcases Nat.lt_or_ge n 9 with hsmall | hbig
  · -- small path
    have hn8 : n ≤ 8 := by omega
    obtain ⟨t, entry, row0, pce, kx2⟩ := small_entry hn8 at6o x3w x6w x10w x11w x14w x2w
      (fun i => by show s.getMem (word (source n i.val)) = input i; exact inputs i)
    have pce' : t.pc = 0x12cc := by rw [pce]; decide
    have row0' : RowState L n 0 input t := row0
    have x2t : t.getReg .x2 = word (DIMENSION_INPUT_BASE + 8 * (n * n)) := by rw [kx2]; exact x2w
    obtain ⟨m, loop, rowN, pcl, keep2⟩ := small_loop (s := t) access hL hL2 dims (cnt := n) (index := 0) row0' pce' x2t (by omega) pos
    have pcx : m.pc = BitVec.ofNat 64 (0x1000 + 4 * 187) := by rw [pcl]; decide
    obtain ⟨m3, epi, pcm3, r5, r10, memk⟩ := epi7 187 pcx (code_at 187 0x00100293 (.base (.ADDI .x5 .x0 1)) (by rfl) (by decide))
      (code_at 188 0x00000513 (.base (.ADDI .x10 .x0 0)) (by rfl) (by decide)) (by decide)
    have steps : GuardedRuns regions image s m3 (7 + 3 + 8 * n + 2) (7 + 3 + 8 * n + 2) :=
      stepsPro.thenDo entry |>.thenDo loop |>.thenDo epi
    rw [if_pos hn8] at enough
    have key : (7 + 3 + 8 * n + 2) + (fuel - (13 + 8 * n) + 1) = fuel := by omega
    have halted := steps.halt_success (fetch_of_code image m3 189 (.base (.ECALL)) (by decide) pcm3 rfl)
      r5 r10 (fuel - (13 + 8 * n))
    dsimp only
    rw [← key, halted, if_pos hn8]
    refine ⟨rfl, fun i => by rw [memk]; exact rowN.outputs i i.isLt,
      fun two i => by rw [memk]; exact rowN.high two i i.isLt, by simp only [halted]; omega⟩
  · -- big path
      have hn9 : 9 ≤ n := hbig
      rw [if_neg (by omega)] at enough
      have hl2 : L = 2 := big hn9
      subst hl2
      have mem6 : ∀ a, s6.getMem a = s.getMem a := by intro a; rfl
      have row6 : R5 n 0 0 input s6 :=
        ⟨x6w, x10w, by simpa using x11w, x2w, fun i => by rw [mem6]; exact inputs i,
          fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      -- the dimension branch at 7, not taken
      obtain ⟨t, ht, brT, keepT, memT⟩ := branch_plain 7 at6o (by decide) (.BLT .x3 .x0 680)
        (code_at 7 0x02a01c463 (.base (.BLT .x3 .x0 680)) (by rfl) (by decide))
        (by rfl) (by rfl) rfl (fun r => by dsimp [execInstrBr]; split <;> simp) (fun w => by dsimp [execInstrBr]; split <;> simp)
      have pcT : t.pc = BitVec.ofNat 64 (0x1000 + 4 * 8) := by
        simp only [ht, execInstrBr, MachineState.setPC, keepT]
        rw [show s6.getReg .x0 = (0 : Word) from rfl, x3w, blt_big hn9 dims]
        simp only [Bool.false_eq_true, if_false]
        rw [at6o]
        rw [pc_step]
      have rowT : R5 n 0 0 input t := keep_R5 row6 keepT memT
      -- the four peel stages
      have b19 : t.getReg .x19 = t.getReg .x0 ↔ n / 2 ^ 3 % 2 = 0 := by
        rw [keepT .x19, keepT .x0]; rw [show s6.getReg .x0 = (0 : Word) from rfl]
        rw [x19s6, count]; exact mask_zero (n := n) (k := 3) (by decide)
      obtain ⟨u1, g1, r1, p1, kp1⟩ := stage7 (p := 8) (k := 3) (bidx := 8) access dims .x19 rowT rfl rfl (by decide) (by intro hb; omega) (by decide) pcT
        (BitVec.ofNat 13 168) (by decide)
        (code_at 8 0x00a098463 (.base (.BEQ .x19 .x0 (BitVec.ofNat 13 168))) (by rfl) (by decide)) b19
        (start_code 9 (Or.inr (Or.inl rfl)))
        (code_at 49 0x008058593 (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 128))) (by rfl) (by decide))
      have b18 : u1.getReg .x18 = u1.getReg .x0 ↔ n / 2 ^ 2 % 2 = 0 := by
        have e0 : u1.getReg .x0 = t.getReg .x0 := kp1 .x0 (by decide) (by decide) (by decide) (by decide)
        rw [kp1 .x18 (by decide) (by decide) (by decide) (by decide), e0, keepT .x0, keepT .x18]
        rw [x18s6, count]; exact mask_zero (n := n) (k := 2) (by decide)
      obtain ⟨u2, g2, r2, p2, kp2⟩ := stage7 (p := 4) (k := 2) (bidx := 50) access dims .x18 r1 rfl rfl (by decide) (by omega) (by decide) p1
        (BitVec.ofNat 13 88) (by decide)
        (code_at 50 0x004090c63 (.base (.BEQ .x18 .x0 (BitVec.ofNat 13 88))) (by rfl) (by decide)) b18
        (start_code 51 (Or.inr (Or.inr (Or.inl rfl))))
        (code_at 71 0x004058593 (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 64))) (by rfl) (by decide))
      have b17 : u2.getReg .x17 = u2.getReg .x0 ↔ n / 2 ^ 1 % 2 = 0 := by
        have e0 : u2.getReg .x0 = t.getReg .x0 := by
          rw [kp2 .x0 (by decide) (by decide) (by decide) (by decide), kp1 .x0 (by decide) (by decide) (by decide) (by decide)]
        rw [kp2 .x17 (by decide) (by decide) (by decide) (by decide), kp1 .x17 (by decide) (by decide) (by decide) (by decide), e0, keepT .x0, keepT .x17]
        rw [x17s6, count]; exact mask_zero (n := n) (k := 1) (by decide)
      obtain ⟨u3, g3, r3, p3, kp3⟩ := stage7 (p := 2) (k := 1) (bidx := 72) access dims .x17 r2 rfl rfl (by decide) (by omega) (by decide) p2
        (BitVec.ofNat 13 48) (by decide)
        (code_at 72 0x002088863 (.base (.BEQ .x17 .x0 (BitVec.ofNat 13 48))) (by rfl) (by decide)) b17
        (start_code 73 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (code_at 83 0x002058593 (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 32))) (by rfl) (by decide))
      have b16 : u3.getReg .x16 = u3.getReg .x0 ↔ n / 2 ^ 0 % 2 = 0 := by
        have e0 : u3.getReg .x0 = t.getReg .x0 := by
          rw [kp3 .x0 (by decide) (by decide) (by decide) (by decide), kp2 .x0 (by decide) (by decide) (by decide) (by decide), kp1 .x0 (by decide) (by decide) (by decide) (by decide)]
        rw [kp3 .x16 (by decide) (by decide) (by decide) (by decide), kp2 .x16 (by decide) (by decide) (by decide) (by decide), kp1 .x16 (by decide) (by decide) (by decide) (by decide), e0, keepT .x0, keepT .x16]
        rw [x16s6, count]; exact mask_zero (n := n) (k := 0) (by decide)
      obtain ⟨u4, g4, r4, p4, kp4⟩ := stage7 (p := 1) (k := 0) (bidx := 84) access dims .x16 r3 rfl rfl (by decide) (by omega) (by decide) p3
        (BitVec.ofNat 13 28) (by decide)
        (code_at 84 0x000080e63 (.base (.BEQ .x16 .x0 (BitVec.ofNat 13 28))) (by rfl) (by decide)) b16
        (start_code 85 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        (code_at 90 0x001058593 (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 16))) (by rfl) (by decide))
      -- rows done by the peel stages: 8*b3 + 4*b2 + 2*b1 + b0; the rest is a multiple of 16
      have idx4 : 8 * (n / 8 % 2) + 4 * (n / 4 % 2) + 2 * (n / 2 % 2) + (n % 2) + 16 * (n / 16) = n := by omega
      have r4' : R5 n (0 + 8 * (n / 2 ^ 3 % 2) + 4 * (n / 2 ^ 2 % 2) + 2 * (n / 2 ^ 1 % 2) + 1 * (n / 2 ^ 0 % 2))
          (0 + 8 * (n / 2 ^ 3 % 2) + 4 * (n / 2 ^ 2 % 2) + 2 * (n / 2 ^ 1 % 2) + 1 * (n / 2 ^ 0 % 2)) input u4 := by
        simpa only [Nat.add_zero] using r4
      have e4 : 0 + 8 * (n / 2 ^ 3 % 2) + 4 * (n / 2 ^ 2 % 2) + 2 * (n / 2 ^ 1 % 2) + 1 * (n / 2 ^ 0 % 2) =
          8 * (n / 8 % 2) + 4 * (n / 4 % 2) + 2 * (n / 2 % 2) + (n % 2) := by
        simp only [Nat.reducePow, Nat.div_one, Nat.mul_one, Nat.add_zero, Nat.reduceMod]; omega
      rw [e4] at r4'
      obtain ⟨finish, loopy, rowF, pcf⟩ := big_loop access dims r4' p4 idx4
      obtain ⟨m3, epi, pcm3, r5, r10, memk⟩ := epi7 174 pcf
        (code_at 174 0x00100293 (.base (.ADDI .x5 .x0 1)) (by rfl) (by decide))
        (code_at 175 0x00000513 (.base (.ADDI .x10 .x0 0)) (by rfl) (by decide)) (by decide)
      have c1 : (1 + (5 * 8 + 1) * (n / 8 % 2)) = 1 + 41 * (n / 8 % 2) := by omega
      have c2 : (1 + (5 * 4 + 1) * (n / 4 % 2)) = 1 + 21 * (n / 4 % 2) := by omega
      have c3 : (1 + (5 * 2 + 1) * (n / 2 % 2)) = 1 + 11 * (n / 2 % 2) := by omega
      have c4 : (1 + (5 * 1 + 1) * (n % 2)) = 1 + 6 * (n % 2) := by omega
      have steps : GuardedRuns regions image s m3
          (7 + 1 + (1 + 41 * (n / 8 % 2)) + (1 + 21 * (n / 4 % 2)) + (1 + 11 * (n / 2 % 2)) + (1 + 6 * (n % 2)) +
            (1 + 82 * (n / 16)) + 2)
          (7 + 1 + (1 + (5 * 8 + 1) * (n / 8 % 2)) + (1 + (5 * 4 + 1) * (n / 4 % 2)) +
            (1 + (5 * 2 + 1) * (n / 2 % 2)) + (1 + (5 * 1 + 1) * (n % 2)) + (1 + 82 * (n / 16)) + 2) := by
        set_option maxRecDepth 100000000 in
        have ht0 : GuardedRuns regions image s6 (execInstrBr s6 (.BLT .x3 .x0 680)) 1 1 := ht ▸ brT
        have brT' : GuardedRuns regions image s6 t 1 1 := ht ▸ ht0
        have steps1 := stepsPro.thenDo brT'
        have steps2 := steps1.thenDo g1
        have steps3 := steps2.thenDo g2
        have steps4 := steps3.thenDo g3
        have steps5 := steps4.thenDo g4
        have steps6 := steps5.thenDo loopy
        simpa only [Nat.reducePow, Nat.div_one, Nat.mul_one] using steps6.thenDo epi
      have key : (7 + 1 + (1 + 41 * (n / 8 % 2)) + (1 + 21 * (n / 4 % 2)) + (1 + 11 * (n / 2 % 2)) + (1 + 6 * (n % 2)) +
          (1 + 82 * (n / 16)) + 2) + (fuel - (16 + 41 * (n / 8 % 2) + 21 * (n / 4 % 2) + 11 * (n / 2 % 2) + 6 * (n % 2) + 82 * (n / 16)) + 1) = fuel := by omega
      have halted := steps.halt_success (fetch_of_code image m3 176 (.base (.ECALL)) (by decide) pcm3 rfl)
        r5 r10 (fuel - (16 + 41 * (n / 8 % 2) + 21 * (n / 4 % 2) + 11 * (n / 2 % 2) + 6 * (n % 2) + 82 * (n / 16)))
      obtain ⟨h6, h10, h11, h2, hin, hout, hhigh⟩ := rowF
      dsimp only
      rw [← key, halted, if_neg (by omega : ¬ n ≤ 8)]
      refine ⟨rfl, fun i => by rw [memk]; exact hout i i.isLt,
        fun _ i => by rw [memk]; exact hhigh i i.isLt, by simp only [halted]; omega⟩


/-- One output limb forces `p ≤ 4`, hence `n ≤ 4`: the big path only ever runs with two limbs. -/
private theorem bigL {p n L : Nat} (ow : outputLimbs p 34359738360 1 = L) (hn : n ≤ p) (hp : p ≤ 64) :
    9 ≤ n → L = 2 := by
  intro h9
  have hp9 : 9 ≤ p := le_trans h9 hn
  have h2 : outputLimbs p 34359738360 1 = 2 := by interval_cases p <;> decide
  rw [← ow, h2]

private theorem run_core {p n L W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (ow : outputLimbs p 34359738360 1 = L) (hL : 0 < L) (hL2 : L ≤ 2)
    (S : Nat) (room : 64 ≤ S - fixedSpaceBits p n image 34359738360 1)
    (enough : (if n ≤ 8 then 13 + 8 * n else 16 + 41 * (n / 8 % 2) + 21 * (n / 4 % 2) + 11 * (n / 2 % 2) + 6 * (n % 2) + 82 * (n / 16)) ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 34359738360 1)
        (some (dimensionRegions p n image S 34359738360 1))
    result.exit = .success ∧ riscvDimensionOutput p n 34359738360 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧
      result.cycles = (if n ≤ 8 then 13 + 8 * n else 16 + 41 * (n / 8 % 2) + 21 * (n / 4 % 2) + 11 * (n / 2 % 2) + 6 * (n % 2) + 82 * (n / 16)) := by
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
      (copyAccess hn hp ow hL hL2 S room) hL hL2 (bigL ow hn hp) pos (by omega)
      rfl rfl (congrArg word base) rfl
      (by rw [Starter.riscvDimensionInitial_limbs p image basis S 34359738360 1, ow]) inputs
      enough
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
    (enough : (if n ≤ 8 then 13 + 8 * n else 16 + 41 * (n / 8 % 2) + 21 * (n / 4 % 2) + 11 * (n / 2 % 2) + 6 * (n % 2) + 82 * (n / 16)) ≤ W) (input : RiscvDimensionInput p basis) :
    (execute image W (riscvDimensionInitial p image basis S 34359738360 1)
        (some (dimensionRegions p n image S 34359738360 1))).exit = .success ∧
      riscvDimensionOutput p n 34359738360 1
        (execute image W (riscvDimensionInitial p image basis S 34359738360 1)
          (some (dimensionRegions p n image S 34359738360 1))).state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧
      (execute image W (riscvDimensionInitial p image basis S 34359738360 1)
          (some (dimensionRegions p n image S 34359738360 1))).cycles =
        (if n ≤ 8 then 13 + 8 * n else 16 + 41 * (n / 8 % 2) + 21 * (n / 4 % 2) + 11 * (n / 2 % 2) + 6 * (n % 2) + 82 * (n / 16)) := by
  rcases outputLimbs_one_or_two hp with ow | ow
  · exact run_core basis pos hn hp ow (by omega) (by omega) S room enough input
  · exact run_core basis pos hn hp ow (by omega) (by omega) S room enough input


end HermiteSVP.FirstColumnCopy
