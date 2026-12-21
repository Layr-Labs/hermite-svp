import Submission.Input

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
  0x00361313, -- slli x6, x12, 3
  0x00371393, -- slli x7, x14, 3
  0x02660633, -- mul  x12, x12, x6
  0x00a60633, -- add  x12, x12, x10
  0x00853403, -- ld   x8, 8(a0)
  0x43f45493, -- srai x9, x8, 63
  0x0095b423, -- sd   x9, 8(a1)
  0x0085b023, -- sd   x8, 0(a1)
  0x00650533, -- add  a0, a0, x6
  0x007585b3, -- add  a1, a1, x7
  0xfec514e3, -- bne  a0, a2, -24
  0x00100293, -- addi t0, zero, 1
  0x00000513, -- addi a0, zero, 0
  0x00000073  -- ecall
], []⟩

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

/-- Control and memory at the row boundary. All source words are preserved.
The copied prefix of the output holds exactly the corresponding source words;
with two-limb slots the upper limbs hold the sign extensions. -/
private structure AtRow (L n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1010 else 0x102c
  strideIn : s.getReg .x6 = word (8 * n)
  strideOut : s.getReg .x7 = word (8 * L)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination L n index)
  stop : s.getReg .x12 = word (DIMENSION_INPUT_BASE + 8 * (n * n))
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination L n i.val)) = input i
  high : L = 2 → ∀ i : Fin n, i.val < index →
    s.getMem (word (destination L n i.val + 8)) = (input i).sshiftRight 63

private theorem row_step {L n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (hi : index < n) (row : AtRow L n index input s) :
    ∃ next, GuardedRuns regions image s next 7 7 ∧ AtRow L n (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x9 .x8 63)
  let s3 := execInstrBr s2 (.SD .x11 .x9 8)
  let s4 := execInstrBr s3 (.SD .x11 .x8 0)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let s6 := execInstrBr s5 (.ADD .x11 .x11 .x7)
  let next := execInstrBr s6 (.BNE .x10 .x12 (-24))

  have pc : s.pc = 0x1010 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1014 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1018 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x101c := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1020 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1024 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x1028 := by change s5.pc + 4 = _; rw [at5]; rfl
  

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

  -- Each instruction is decoded from the submitted image at its actual PC.
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 4 (.base (.LD .x8 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s1 5 (.base (.SRAI .x9 .x8 63)) (by decide) at1 rfl) rfl rfl
  have storeHigh : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 6 (.base (.SD .x11 .x9 8)) (by decide) at2 rfl)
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
    apply GuardedRuns.ordinary (fetch_of_code image s3 7 (.base (.SD .x11 .x8 0)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + 0#64).toNat 8 true = true
      rw [same, BitVec.add_zero, row.dst]; exact access.store index hi
    change (if accessValid (s3.getReg .x11 + 0#64) 8 then some s4 else none) = _
    rw [same, BitVec.add_zero, storeLowOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s4 8 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s5 9 (.base (.ADD .x11 .x11 .x7)) (by decide) at5 rfl) rfl rfl
  have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s6 10 (.base (.BNE .x10 .x12 (-24))) (by decide) at6 rfl) rfl rfl
  have signReg : s2.getReg .x9 = (input ⟨index, hi⟩).sshiftRight 63 := by
    have h8 : s1.getReg .x8 = input ⟨index, hi⟩ := by
      change (s.setReg .x8 (s.getMem (s.getReg .x10 + signExtend12 8#12))).getReg .x8 = _
      simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, eq_self_iff_true]
      change MachineState.getMem s (s.getReg .x10 + 8) = _
      rw [srcWord, row.inputs ⟨index, hi⟩]
    change (s1.setReg .x9 (BitVec.sshiftRight (s1.getReg .x8) 63)).getReg .x9 = _
    simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, eq_self_iff_true, ite_true]
    exact congrArg (fun w : Word => w.sshiftRight 63) h8

  refine ⟨next, load.thenDo shift |>.thenDo storeHigh |>.thenDo store |>.thenDo advanceSrc
      |>.thenDo advanceDst |>.thenDo branch, ?_⟩
  -- The branch continues exactly when the source pointer has not reached the end.
  have srcNext : s6.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 1))) := by
    have h6 : s6.getReg .x10 = s5.getReg .x10 := by rfl
    have h5 : s5.getReg .x10 = s.getReg .x10 + s.getReg .x6 := by rfl
    rw [h6, h5, row.src, row.strideIn, ← BitVec.ofNat_add]; apply congrArg word; ring_nf
  have stopLt : DIMENSION_INPUT_BASE + 8 * (n * n) < 2 ^ 64 := by
    have h := input_end_lt64 n dims
    have e : DIMENSION_INPUT_BASE + 8 * (1 + n * n) = DIMENSION_INPUT_BASE + 8 * (n * n) + 8 := by ring
    rw [e] at h; omega
  have nextPC : next.pc = if index + 1 < n then 0x1010 else 0x102c := by
    by_cases more : index + 1 < n
    · have hlt1 : DIMENSION_INPUT_BASE + 8 * (n * (index + 1)) < 2 ^ 64 :=
        Nat.lt_trans (Nat.add_lt_add_left
          (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
            (show 0 < 8 by decide)) _) stopLt
      have ne : word (DIMENSION_INPUT_BASE + 8 * (n * (index + 1))) ≠
          word (DIMENSION_INPUT_BASE + 8 * (n * n)) := by
        apply encoded_ne hlt1 stopLt
        intro h; have : n * (index + 1) = n * n := by omega
        have := Nat.eq_of_mul_eq_mul_left (show 0 < n by omega) this; omega
      simp only [next, execInstrBr, MachineState.setPC, at6, signExtend13, bne_iff_ne]
      rw [srcNext, show s6.getReg .x12 = s.getReg .x12 from rfl, row.stop, if_pos ne, if_pos more]
      rfl
    · have done : index + 1 = n := by omega
      have hm : n * (index + 1) = n * n := by rw [done]
      simp only [next, execInstrBr, MachineState.setPC]
      rw [srcNext, show s6.getReg .x12 = s.getReg .x12 from rfl, row.stop, hm]
      simp only [MachineState.setPC, at6, signExtend13, bne_iff_ne]
      rw [if_neg (fun h => h rfl)]
      rw [if_neg (by omega : ¬ (index + 1 < n))]
      rfl
  have nextRegs (r : Reg) : next.getReg r = s6.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem : ∀ w : Word, next.getMem w =
      (if w = word (destination L n index + 8) then (input ⟨index, hi⟩).sshiftRight 63
      else (if w = word (destination L n index) then input ⟨index, hi⟩ else s.getMem w)) := by
    intro w
    have afterBranch : next.getMem w = s6.getMem w := by
      dsimp [next, execInstrBr]; split <;> simp
    have m7 : s6.getMem w = s4.getMem w := by simp [s6, s5, execInstrBr]
    rw [afterBranch, m7]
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

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.strideIn
  · rw [nextRegs]; exact row.strideOut
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.strideIn, ← BitVec.ofNat_add]; apply congrArg word; ring_nf
  · rw [nextRegs]; change s.getReg .x11 + s.getReg .x7 = _
    rw [row.dst, row.strideOut, ← BitVec.ofNat_add]; apply congrArg word
    unfold destination; ring_nf
  · rw [nextRegs]; exact row.stop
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
          if_pos rfl]
    · have ne : word (destination L n i.val) ≠ word (destination L n index) :=
        destination_ne hL hL2 dims i.isLt hi same
      have neH : word (destination L n i.val) ≠ word (destination L n index + 8) := fun h =>
        (high_ne_destination hL hL2 dims i.isLt hi (by omega)).1 h.symm
      rw [nextMem, if_neg neH, if_neg ne, row.outputs i (by omega)]
  · intro two i earlier; subst L
    by_cases same : i.val = index
    · subst index; rw [nextMem, if_pos rfl]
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

/-- Compose the checked seven-instruction loop one row at a time. -/
private theorem copy_rows {L n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (dims : n ≤ 64) (initial : AtRow L n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (7 * k) (7 * k) ∧ AtRow L n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access hL hL2 dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {L n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess L n regions) (hL : 0 < L) (hL2 : L ≤ 2)
    (pos : 0 < n) (dims : n ≤ 64)
    (enough : 7 * n + 8 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination L n 0)) (count : s.getReg .x12 = word n)
    (limbs : s.getReg .x14 = word L)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination L n i.val)) = input i) ∧
      (L = 2 → ∀ i : Fin n, result.state.getMem (word (destination L n i.val + 8)) = (input i).sshiftRight 63) ∧
      result.cycles = 7 * n + 8 := by
  let s0 := execInstrBr s (.SLLI .x6 .x12 3)
  let s1 := execInstrBr s0 (.SLLI .x7 .x14 3)
  let s2 := execInstrBr s1 (.MUL .x12 .x12 .x6)
  let start := execInstrBr s2 (.ADD .x12 .x12 .x10)
  have pc0 : s.pc = 0x1000 := pc
  have at0 : s0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc0]; rfl
  have at1 : s1.pc = 0x1008 := by change s0.pc + 4 = _; rw [at0]; rfl
  have at2 : s2.pc = 0x100c := by change s1.pc + 4 = _; rw [at1]; rfl
  have entry1 : GuardedRuns regions image s s0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc0 rfl) rfl rfl
  have entry2 : GuardedRuns regions image s0 s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s0 1 (.base (.SLLI .x7 .x14 3)) (by decide) at0 rfl) rfl rfl
  have entry3 : GuardedRuns regions image s1 s2 1 2 := GuardedRuns.ordinary
    (fetch_of_code image s1 2 (.base (.MUL .x12 .x12 .x6)) (by decide) at1 rfl) rfl rfl
  have entry4 : GuardedRuns regions image s2 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 3 (.base (.ADD .x12 .x12 .x10)) (by decide) at2 rfl) rfl rfl
  have atZero : AtRow L n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, inputs, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    · change s2.pc + 4 = if 0 < n then _ else _; rw [at2, if_pos (by omega)]; rfl
    · change (execInstrBr s (.SLLI .x6 .x12 3)).getReg .x12 <<< 3 = _
      have h : (execInstrBr s (.SLLI .x6 .x12 3)).getReg .x12 = s.getReg .x12 := by
        simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, beq_iff_eq, eq_self_iff_true]
      rw [h, count, stride_shift]
    · change (execInstrBr (execInstrBr s (.SLLI .x6 .x12 3)) (.SLLI .x7 .x14 3)).getReg .x14 <<< 3 = _
      have h : (execInstrBr (execInstrBr s (.SLLI .x6 .x12 3)) (.SLLI .x7 .x14 3)).getReg .x14 =
          s.getReg .x14 := by simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, beq_iff_eq, eq_self_iff_true]
      rw [h, limbs, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa using dst
    · change s2.getReg .x12 + s.getReg .x10 = _
      have hm : s2.getReg .x12 = word n * word (8 * n) := by
        simp only [MachineState.getReg] at count
        simp [s2, s1, s0, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC,
          beq_iff_eq, count, stride_shift, mul_comm]
      rw [hm, src, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      apply congrArg word; ring
  obtain ⟨finish, rows, copied⟩ := copy_rows access hL hL2 dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x102c := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1030 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1034 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 11 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 12 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := entry1.thenDo entry2 |>.thenDo entry3 |>.thenDo entry4 |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 13 (.base .ECALL) (by decide) at2 rfl)
      rfl rfl (fuel - (7 * n + 8) + 1)
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + 7 * n + 1 + 1) + (fuel - (7 * n + 8) + 1 + 1) by omega, halted]
  refine ⟨rfl, fun i => copied.outputs i i.isLt, fun two i => copied.high two i i.isLt, ?_⟩
  simp only
  omega

/-- The copy loop fits the common budget at every dimension and precision
through sixty-four, for either limb count. Additional reserved scratch and
unused cycle fuel do not affect the output. -/
private theorem run_core {p n L W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (ow : outputLimbs p 34359738360 1 = L) (hL : 0 < L) (hL2 : L ≤ 2)
    (S : Nat) (room : 64 ≤ S - fixedSpaceBits p n image 34359738360 1)
    (enough : 7 * n + 8 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 34359738360 1)
        (some (dimensionRegions p n image S 34359738360 1))
    result.exit = .success ∧ riscvDimensionOutput p n 34359738360 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 7 * n + 8 := by
  let initial := riscvDimensionInitial p image basis S 34359738360 1
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination L n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, riscvDimensionEntryBits, BASIS_ROUNDING_BITS, destination]
  have hdata : image.data = [] := rfl
  have inputs : ∀ i : Fin n, initial.getMem (word (source n i.val)) =
      BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
    intro i
    have := Starter.initial_firstColumn image basis hn hp S i
    unfold source at this ⊢
    simpa only [word] using this
  have scratch : (dimensionRegions p n image S 34359738360 1).output.1 = riscvDimensionOutputBase p n := rfl
  obtain ⟨succeeded, outputs, highs, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩))
    (copyAccess hn hp ow hL hL2 S room) hL hL2 pos (by omega) enough
    rfl rfl (congrArg word base) rfl
    (by rw [Starter.riscvDimensionInitial_limbs p image basis S 34359738360 1, ow]) inputs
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
    (enough : 7 * n + 8 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 34359738360 1)
        (some (dimensionRegions p n image S 34359738360 1))
    result.exit = .success ∧ riscvDimensionOutput p n 34359738360 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 7 * n + 8 := by
  rcases outputLimbs_one_or_two hp with ow | ow
  · exact run_core basis pos hn hp ow (by omega) (by omega) S room enough input
  · exact run_core basis pos hn hp ow (by omega) (by omega) S room enough input

end HermiteSVP.FirstColumnCopy
