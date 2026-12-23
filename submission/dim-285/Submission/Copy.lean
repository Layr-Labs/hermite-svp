import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxHeartbeats 4000000

/-- Forty instructions.  `x9` is loaded with `1` and compared against the
ABI-supplied input-limb key `x13`; a mismatch means two input limbs and jumps to
the `(2,3)` loop.  Otherwise `x9` is reloaded with `2` and compared against the
output-limb key `x14`: a match means two output limbs and jumps to the `(1,2)`
loop, and falling through selects the `(1,3)` loop.  Each of the three
straight-line first-column copy loops ends in its own successful HALT. -/
def image : Image := ⟨[
  0x00100493,
  0x02969e63,
  0x00200493,
  0x06970463,
  0x00361313,
  0x00853383,
  0x43f3d413,
  0x0075b023,
  0x0085b423,
  0x0085b823,
  0x00650533,
  0x01858593,
  0xfef592e3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00461313,
  0x00853383,
  0x01053403,
  0x43f45493,
  0x0075b023,
  0x0085b423,
  0x0095b823,
  0x00650533,
  0x01858593,
  0xfef590e3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00361313,
  0x00853383,
  0x43f3d413,
  0x0075b023,
  0x0085b423,
  0x00650533,
  0x01058593,
  0xfef594e3,
  0x00100293,
  0x00000513,
  0x00000073
], []⟩

private abbrev word := BitVec.ofNat 64

/-- The sign limb written by an arithmetic shift of the top input limb. -/
private abbrev signWord (v : Word) : Word := BitVec.sshiftRight v 63

theorem inLimbs_one (p : Nat) (h1 : 1 ≤ p) (h2 : p ≤ 188) : inputLimbs p = 1 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_two (p : Nat) (h1 : 189 ≤ p) (h2 : p ≤ 285) : inputLimbs p = 2 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_two (p : Nat) (h1 : 1 ≤ p) (h2 : p ≤ 32) :
    outputLimbs p 5224708300151659690693646531704663224800 1000000000000 = 2 := by
  have hlog : Nat.log2 ((5224708300151659690693646531704663224800 + 1000000000000 - 1) / 1000000000000) = 92 := by decide
  have hlog2 : Nat.log2 5224708300151659690693646532 = 92 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog, hlog2]
  omega

theorem outLimbs_three (p : Nat) (h1 : 33 ≤ p) (h2 : p ≤ 285) :
    outputLimbs p 5224708300151659690693646531704663224800 1000000000000 = 3 := by
  have hlog : Nat.log2 ((5224708300151659690693646531704663224800 + 1000000000000 - 1) / 1000000000000) = 92 := by decide
  have hlog2 : Nat.log2 5224708300151659690693646532 = 92 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog, hlog2]
  omega

theorem entryBits_le (p : Nat) (h : p ≤ 285) : riscvDimensionEntryBits p ≤ 88 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem entryBits_le_188 (p : Nat) (h : p ≤ 188) : riscvDimensionEntryBits p ≤ 63 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

/-! ### One input limb per entry, three output limbs (CASE_B) -/
namespace L1

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 24 * row
private abbrev word := BitVec.ofNat 64

/-- The sign limb written by `srai x8, x7, 63`. -/
private abbrev signWord (v : Word) : Word := BitVec.sshiftRight v 63

private theorem address_bounds {n i j : Nat} (dims : n ≤ 285) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 24 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  have hj' : j < 285 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

/-- The loop sentinel `destination n n` is the exclusive end of the output
region, one slot past the last coordinate, and is still a legal address. -/
private theorem sentinel_bound {n j : Nat} (dims : n ≤ 285) (hj : j ≤ n) :
    destination n j + 24 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims dims
  have : j ≤ 285 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi_aligned (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi2_aligned (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  storeLo : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  storeHi : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  storeHi2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 33 ≤ p) (hp : p ≤ 188)
    (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000) := by
  have hp1 : 1 ≤ p := by omega
  have iw : inputLimbs p = 1 := inLimbs_one p hp1 hp
  have ow : outputLimbs p 5224708300151659690693646531704663224800 1000000000000 = 3 := outLimbs_three p hlo (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 5224708300151659690693646531704663224800 1000000000000)
        (destination n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 5224708300151659690693646531704663224800 1000000000000)
        (destination n i + 8) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 5224708300151659690693646531704663224800 1000000000000)
        (destination n i + 16) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem read_write_separate {n i j : Nat} (dims : n ≤ 285) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem read_write_separate_hi {n i j : Nat} (dims : n ≤ 285) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j + 8) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem read_write_separate_hi2 {n i j : Nat} (dims : n ≤ 285) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j + 16) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- The arithmetic shift materialises exactly the specified sign limb. -/
private theorem sign_limb (x : Int) (j : Nat) (hj : 1 ≤ j) (lo : -(2:Int)^63 ≤ x)
    (hi : x < (2:Int)^63) : signWord (BitVec.ofInt 64 x) = signedLimb x j := by
  have key := signedLimb_high (x := x) (w := 1) (j := j) (by omega)
    (by simpa using lo) (by simpa using hi) hj
  rw [key]
  congr 1
  all_goals simp [signedLimb]

/-- Control and memory at the row boundary. All source words are preserved.
The copied prefix of the output holds exactly the corresponding source words
together with their two sign limbs. -/
private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1014 else 0x1034
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputsLo : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i
  outputsHi : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = signWord (input i)
  outputsHi2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = signWord (input i)

private theorem row_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 285) (hi : index < n)
    (row : AtRow n index input s) :
    ∃ next, GuardedRuns regions image s next 8 8 ∧ AtRow n (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x8 .x7 63)
  let s3 := execInstrBr s2 (.SD .x11 .x7 0)
  let s4 := execInstrBr s3 (.SD .x11 .x8 8)
  let s5 := execInstrBr s4 (.SD .x11 .x8 16)
  let s6 := execInstrBr s5 (.ADD .x10 .x10 .x6)
  let s7 := execInstrBr s6 (.ADDI .x11 .x11 24)
  let next := execInstrBr s7 (.BNE .x11 .x15 (-28))

  have pc : s.pc = 0x1014 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1018 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x101c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1020 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1024 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1028 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x102c := by change s5.pc + 4 = _; rw [at5]; rfl
  have at7 : s7.pc = 0x1030 := by change s6.pc + 4 = _; rw [at6]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hi hi
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega

  -- All three stores address the current output slot; `x11` is untouched until `s6`.
  have dstLo : s2.getReg .x11 = word (destination n index) := row.dst
  have dstHi : s3.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [row.dst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have dstHi2 : s4.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [row.dst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have storeLoOK : accessValid (s2.getReg .x11) 8 = true := by
    rw [dstLo]; exact access_word (by omega) (destination_aligned _ _)
  have storeHiOK : accessValid (s3.getReg .x11 + 8#64) 8 = true := by
    rw [dstHi]; exact access_word (by omega) (destination_hi_aligned _ _)
  have storeHi2OK : accessValid (s4.getReg .x11 + 16#64) 8 = true := by
    rw [dstHi2]; exact access_word (by omega) (destination_hi2_aligned _ _)

  -- The loaded coordinate and its sign extension.
  have loaded : s1.getReg .x7 = input ⟨index, hi⟩ := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [srcWord]; exact row.inputs ⟨index, hi⟩
  have signed : s2.getReg .x8 = signWord (input ⟨index, hi⟩) := by
    have reduce : s2.getReg .x8 = BitVec.sshiftRight (s1.getReg .x7) 63 := rfl
    rw [reduce, loaded]
  have signed3 : s3.getReg .x8 = signWord (input ⟨index, hi⟩) := signed
  have signed4 : s4.getReg .x8 = signWord (input ⟨index, hi⟩) := signed

  -- Each instruction is decoded from the submitted image at its actual PC.
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 5 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 6 (.base (.SRAI .x8 .x7 63)) (by decide) at1 rfl) rfl rfl
  have storeLo : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 7 (.base (.SD .x11 .x7 0)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, dstLo]; exact access.storeLo index hi
    change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = _
    rw [BitVec.add_zero, storeLoOK]; rfl
  have storeHi : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 8 (.base (.SD .x11 .x8 8)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + 8#64).toNat 8 true = true
      rw [dstHi]; exact access.storeHi index hi
    change (if accessValid (s3.getReg .x11 + 8#64) 8 then some s4 else none) = _
    rw [storeHiOK]; rfl
  have storeHi2 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 9 (.base (.SD .x11 .x8 16)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 16#64).toNat 8 true = true
      rw [dstHi2]; exact access.storeHi2 index hi
    change (if accessValid (s4.getReg .x11 + 16#64) 8 then some s5 else none) = _
    rw [storeHi2OK]; rfl
  have advanceSrc : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 10 (.base (.ADD .x10 .x10 .x6)) (by decide) at5 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s6 s7 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 11 (.base (.ADDI .x11 .x11 24)) (by decide) at6 rfl) rfl rfl
  have branch : GuardedRuns regions image s7 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s7 12 (.base (.BNE .x11 .x15 (-28))) (by decide) at7 rfl) rfl rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLo |>.thenDo storeHi |>.thenDo storeHi2
    |>.thenDo advanceSrc |>.thenDo advanceDst |>.thenDo branch, ?_⟩

  -- The output pointer after this row, and the untouched sentinel.
  have dstNext : s7.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 24 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : s7.getReg .x15 = word (destination n n) := row.limit

  -- The branch continues exactly when there is another row to copy.
  have nextPC : next.pc = if index + 1 < n then 0x1014 else 0x1034 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : s7.getReg .x11 ≠ s7.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, at7, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : s7.getReg .x11 = s7.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, at7]
  have nextRegs (r : Reg) : next.getReg r = s7.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 16) then signWord (input ⟨index, hi⟩)
      else if a = word (destination n index + 8) then signWord (input ⟨index, hi⟩)
      else if a = word (destination n index) then input ⟨index, hi⟩ else s.getMem a := by
    have afterBranch : next.getMem a = s5.getMem a := by
      dsimp [next, execInstrBr, s6, s7]; split <;> simp
    rw [afterBranch]
    change (s4.setMem (s4.getReg .x11 + 16#64) (s4.getReg .x8)).getMem a = _
    rw [readMem_writeMem, dstHi2, signed4]
    change (if a = word (destination n index + 16) then signWord (input ⟨index, hi⟩) else
      (s3.setMem (s3.getReg .x11 + 8#64) (s3.getReg .x8)).getMem a) = _
    rw [readMem_writeMem, dstHi, signed3]
    change (if a = word (destination n index + 16) then signWord (input ⟨index, hi⟩) else
      if a = word (destination n index + 8) then signWord (input ⟨index, hi⟩) else
      (s2.setMem (s2.getReg .x11 + 0#64) (s2.getReg .x7)).getMem a) = _
    rw [BitVec.add_zero, readMem_writeMem, dstLo]
    change (if a = word (destination n index + 16) then signWord (input ⟨index, hi⟩) else
      if a = word (destination n index + 8) then signWord (input ⟨index, hi⟩) else
      if a = word (destination n index) then s1.getReg .x7 else s.getMem a) = _
    rw [loaded]

  -- Writes land strictly past every source word and past every earlier slot.
  have loNeHi : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have loNeHi2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have hiNeHi2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; exact dstNext
  · rw [nextRegs]; exact limitSame
  · intro i
    rw [nextMem, if_neg (read_write_separate_hi2 dims i.isLt hi),
      if_neg (read_write_separate_hi dims i.isLt hi),
      if_neg (read_write_separate dims i.isLt hi), row.inputs]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg loNeHi2, if_neg loNeHi, if_pos rfl]
    · have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi2, if_neg neHi, if_neg neLo, row.outputsLo i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg hiNeHi2, if_pos rfl]
    · have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi2, if_neg neHi, if_neg neLo, row.outputsHi i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi2, if_neg neHi, if_neg neLo, row.outputsHi2 i (by omega)]

/-- Compose the checked eight-instruction loop one row at a time. -/
private theorem copy_rows {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 285)
    (initial : AtRow n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (8 * k) (8 * k) ∧ AtRow n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 285)
    (enough : 8 * n + 8 ≤ fuel)
    (limb : s.getReg .x13 = word 1) (olimb : s.getReg .x14 = word 3)
    (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = signWord (input i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = signWord (input i)) ∧
      result.cycles = 8 * n + 8 := by
  let d0 := execInstrBr s (.ADDI .x9 .x0 1)
  let d1 := execInstrBr d0 (.BNE .x13 .x9 60)
  let d2 := execInstrBr d1 (.ADDI .x9 .x0 2)
  let d3 := execInstrBr d2 (.BEQ .x14 .x9 104)
  let start := execInstrBr d3 (.SLLI .x6 .x12 3)
  have atd0 : d0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have reg9 : d0.getReg .x9 = (1 : Word) := rfl
  have reg13 : d0.getReg .x13 = word 1 := limb
  have heqk : d0.getReg .x13 = d0.getReg .x9 := by rw [reg9, reg13]; rfl
  have atd1 : d1.pc = 0x1008 := by
    simp [d1, execInstrBr, heqk, MachineState.setPC, atd0]
  have d1Regs : ∀ r : Reg, d1.getReg r = d0.getReg r := by
    intro r; dsimp [d1, execInstrBr]; split <;> simp
  have d1Mem : ∀ a : Word, d1.getMem a = d0.getMem a := by
    intro a; dsimp [d1, execInstrBr]; split <;> simp
  have atd2 : d2.pc = 0x100c := by change d1.pc + 4 = _; rw [atd1]; rfl
  have reg9' : d2.getReg .x9 = (2 : Word) := rfl
  have reg14 : d2.getReg .x14 = word 3 := by
    rw [show d2.getReg .x14 = d1.getReg .x14 from rfl, d1Regs,
      show d0.getReg .x14 = s.getReg .x14 from rfl]
    exact olimb
  have hne2 : d2.getReg .x14 ≠ d2.getReg .x9 := by rw [reg9', reg14]; decide
  have atd3 : d3.pc = 0x1010 := by
    simp [d3, execInstrBr, hne2, MachineState.setPC, atd2]
  have d3Regs : ∀ r : Reg, d3.getReg r = d2.getReg r := by
    intro r; dsimp [d3, execInstrBr]; split <;> simp
  have d3Mem : ∀ a : Word, d3.getMem a = d2.getMem a := by
    intro a; dsimp [d3, execInstrBr]; split <;> simp
  have dispatch0 : GuardedRuns regions image s d0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 1)) (by decide) pc rfl) rfl rfl
  have dispatch1 : GuardedRuns regions image d0 d1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d0 1 (.base (.BNE .x13 .x9 60)) (by decide) atd0 rfl) rfl rfl
  have dispatch2 : GuardedRuns regions image d1 d2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d1 2 (.base (.ADDI .x9 .x0 2)) (by decide) atd1 rfl) rfl rfl
  have dispatch3 : GuardedRuns regions image d2 d3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d2 3 (.base (.BEQ .x14 .x9 104)) (by decide) atd2 rfl) rfl rfl
  have entry : GuardedRuns regions image d3 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d3 4 (.base (.SLLI .x6 .x12 3)) (by decide) atd3 rfl) rfl rfl
  have atZero : AtRow n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change d3.pc + 4 = if 0 < n then _ else _; rw [atd3, if_pos (by omega)]; rfl
    · change d3.getReg .x12 <<< 3 = _
      rw [d3Regs, show d2.getReg .x12 = d1.getReg .x12 from rfl, d1Regs,
        show d0.getReg .x12 = s.getReg .x12 from rfl, count, stride_shift]
    · change d3.getReg .x10 = word _
      rw [d3Regs, show d2.getReg .x10 = d1.getReg .x10 from rfl, d1Regs,
        show d0.getReg .x10 = s.getReg .x10 from rfl]; simpa using src
    · change d3.getReg .x11 = word _
      rw [d3Regs, show d2.getReg .x11 = d1.getReg .x11 from rfl, d1Regs,
        show d0.getReg .x11 = s.getReg .x11 from rfl]
      simpa [destination] using dst
    · change d3.getReg .x15 = _
      rw [d3Regs, show d2.getReg .x15 = d1.getReg .x15 from rfl, d1Regs,
        show d0.getReg .x15 = s.getReg .x15 from rfl]; exact limit
    · intro i; change d3.getMem _ = _
      rw [d3Mem, show d2.getMem (word (source n i.val))
        = d1.getMem (word (source n i.val)) from rfl, d1Mem,
        show d0.getMem (word (source n i.val))
        = s.getMem (word (source n i.val)) from rfl]
      exact inputs i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1034 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1038 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x103c := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 13 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 14 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := dispatch0.thenDo dispatch1 |>.thenDo dispatch2 |>.thenDo dispatch3
    |>.thenDo entry |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 15 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (8 * n + 8))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + 1 + 8 * n + 1 + 1) + (fuel - (8 * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputsLo i i.isLt, fun i => copied.outputsHi i i.isLt,
    fun i => copied.outputsHi2 i i.isLt, by dsimp; omega⟩

/-- The same copy loop fits the common budget at every dimension and precision
through the cutoff. Extra reserved scratch and unused cycle fuel do not affect
the output. -/
theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hlo : 33 ≤ p) (hp : p ≤ 188) (S : Nat) (enough : 8 * n + 8 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 5224708300151659690693646531704663224800 1000000000000)
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))
    result.exit = .success ∧ riscvDimensionOutput p n 5224708300151659690693646531704663224800 1000000000000 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 8 * n + 8 := by
  let initial := riscvDimensionInitial p image basis S 5224708300151659690693646531704663224800 1000000000000
  have hp1 : 1 ≤ p := by omega
  have iw : inputLimbs p = 1 := inLimbs_one p hp1 hp
  have ow : outputLimbs p 5224708300151659690693646531704663224800 1000000000000 = 3 := outLimbs_three p hlo (by omega)
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 5224708300151659690693646531704663224800 1000000000000 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initialWords : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 5224708300151659690693646531704663224800 1000000000000 i 0
      (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    rw [h]
    simp [signedLimb]
  have limbKey : initial.getReg .x13 = word 1 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 1
    rw [iw]
  have olimbKey : initial.getReg .x14 = word 3 := by
    change BitVec.ofNat 64 (outputLimbs p 5224708300151659690693646531704663224800 1000000000000) = word 3
    rw [ow]
  obtain ⟨succeeded, outLo, outHi, outHi2, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess pos hn hlo hp S) pos (by omega) enough
    limbKey olimbKey rfl rfl (congrArg word base) rfl (congrArg word limitEq) initialWords
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  -- The entry fits well inside a single signed limb, so the shift is the sign extension.
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 63 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_le_188 p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 63 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 63 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo : -(2:Int)^63 ≤ basis i ⟨0, pos⟩ :=
    le_trans (by norm_num : -(2:Int)^63 ≤ -(2:Int)^63) (abs_lt.mp habs).1.le
  have hhi : basis i ⟨0, pos⟩ < (2:Int)^63 :=
    lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)
  -- All three stored words agree with the specified signed-limb encoding.
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 3 + 0) = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 3 + 1) = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 3 + 2) = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 3 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, outLo i]; simp [signedLimb]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 3 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, outHi i]; exact sign_limb _ 1 (by omega) hlo hhi
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 3 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, outHi2 i]; exact sign_limb _ 2 (by omega) hlo hhi
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 3 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end L1

/-! ### One input limb per entry (`p ≤ 32`), two output limbs -/
namespace L0

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 16 * row
private abbrev word := BitVec.ofNat 64

/-- The sign limb written by `srai x8, x7, 63`. -/
private abbrev signWord (v : Word) : Word := BitVec.sshiftRight v 63

private theorem address_bounds {n i j : Nat} (dims : n ≤ 285) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 16 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  have hj' : j < 285 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

/-- The loop sentinel `destination n n` is the exclusive end of the output
region, one slot past the last coordinate, and is still a legal address. -/
private theorem sentinel_bound {n j : Nat} (dims : n ≤ 285) (hj : j ≤ n) :
    destination n j + 16 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims dims
  have : j ≤ 285 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi_aligned (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  storeLo : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  storeHi : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hp : p ≤ 32)
    (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000) := by
  have hp1 : 1 ≤ p := by omega
  have iw : inputLimbs p = 1 := inLimbs_one p hp1 (by omega)
  have ow : outputLimbs p 5224708300151659690693646531704663224800 1000000000000 = 2 := outLimbs_two p hp1 hp
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 5224708300151659690693646531704663224800 1000000000000)
        (destination n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 5224708300151659690693646531704663224800 1000000000000)
        (destination n i + 8) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem read_write_separate {n i j : Nat} (dims : n ≤ 285) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem read_write_separate_hi {n i j : Nat} (dims : n ≤ 285) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j + 8) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- The arithmetic shift materialises exactly the specified sign limb. -/
private theorem sign_limb (x : Int) (j : Nat) (hj : 1 ≤ j) (lo : -(2:Int)^63 ≤ x)
    (hi : x < (2:Int)^63) : signWord (BitVec.ofInt 64 x) = signedLimb x j := by
  have key := signedLimb_high (x := x) (w := 1) (j := j) (by omega)
    (by simpa using lo) (by simpa using hi) hj
  rw [key]
  congr 1
  all_goals simp [signedLimb]

/-- Control and memory at the row boundary. All source words are preserved.
The copied prefix of the output holds exactly the corresponding source words
together with their single sign limb. -/
private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1078 else 0x1094
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputsLo : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i
  outputsHi : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = signWord (input i)

private theorem row_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 285) (hi : index < n)
    (row : AtRow n index input s) :
    ∃ next, GuardedRuns regions image s next 7 7 ∧ AtRow n (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x8 .x7 63)
  let s3 := execInstrBr s2 (.SD .x11 .x7 0)
  let s4 := execInstrBr s3 (.SD .x11 .x8 8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let s6 := execInstrBr s5 (.ADDI .x11 .x11 16)
  let next := execInstrBr s6 (.BNE .x11 .x15 (-24))

  have pc : s.pc = 0x1078 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x107c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1080 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1084 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1088 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x108c := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x1090 := by change s5.pc + 4 = _; rw [at5]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hi hi
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega

  -- Both stores address the current output slot; `x11` is untouched until `s6`.
  have dstLo : s2.getReg .x11 = word (destination n index) := row.dst
  have dstHi : s3.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [row.dst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have storeLoOK : accessValid (s2.getReg .x11) 8 = true := by
    rw [dstLo]; exact access_word (by omega) (destination_aligned _ _)
  have storeHiOK : accessValid (s3.getReg .x11 + 8#64) 8 = true := by
    rw [dstHi]; exact access_word (by omega) (destination_hi_aligned _ _)

  -- The loaded coordinate and its sign extension.
  have loaded : s1.getReg .x7 = input ⟨index, hi⟩ := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [srcWord]; exact row.inputs ⟨index, hi⟩
  have signed : s2.getReg .x8 = signWord (input ⟨index, hi⟩) := by
    have reduce : s2.getReg .x8 = BitVec.sshiftRight (s1.getReg .x7) 63 := rfl
    rw [reduce, loaded]
  have signed3 : s3.getReg .x8 = signWord (input ⟨index, hi⟩) := signed

  -- Each instruction is decoded from the submitted image at its actual PC.
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 30 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 31 (.base (.SRAI .x8 .x7 63)) (by decide) at1 rfl) rfl rfl
  have storeLo : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 32 (.base (.SD .x11 .x7 0)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, dstLo]; exact access.storeLo index hi
    change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = _
    rw [BitVec.add_zero, storeLoOK]; rfl
  have storeHi : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 33 (.base (.SD .x11 .x8 8)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + 8#64).toNat 8 true = true
      rw [dstHi]; exact access.storeHi index hi
    change (if accessValid (s3.getReg .x11 + 8#64) 8 then some s4 else none) = _
    rw [storeHiOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 34 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 35 (.base (.ADDI .x11 .x11 16)) (by decide) at5 rfl) rfl rfl
  have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 36 (.base (.BNE .x11 .x15 (-24))) (by decide) at6 rfl) rfl rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLo |>.thenDo storeHi
    |>.thenDo advanceSrc |>.thenDo advanceDst |>.thenDo branch, ?_⟩

  -- The output pointer after this row, and the untouched sentinel.
  have dstNext : s6.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 16 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : s6.getReg .x15 = word (destination n n) := row.limit

  -- The branch continues exactly when there is another row to copy.
  have nextPC : next.pc = if index + 1 < n then 0x1078 else 0x1094 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : s6.getReg .x11 ≠ s6.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, at6, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : s6.getReg .x11 = s6.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, at6]
  have nextRegs (r : Reg) : next.getReg r = s6.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 8) then signWord (input ⟨index, hi⟩)
      else if a = word (destination n index) then input ⟨index, hi⟩ else s.getMem a := by
    have afterBranch : next.getMem a = s4.getMem a := by
      dsimp [next, execInstrBr, s5, s6]; split <;> simp
    rw [afterBranch]
    change (s3.setMem (s3.getReg .x11 + 8#64) (s3.getReg .x8)).getMem a = _
    rw [readMem_writeMem, dstHi, signed3]
    change (if a = word (destination n index + 8) then signWord (input ⟨index, hi⟩) else
      (s2.setMem (s2.getReg .x11 + 0#64) (s2.getReg .x7)).getMem a) = _
    rw [BitVec.add_zero, readMem_writeMem, dstLo]
    change (if a = word (destination n index + 8) then signWord (input ⟨index, hi⟩) else
      if a = word (destination n index) then s1.getReg .x7 else s.getMem a) = _
    rw [loaded]

  -- Writes land strictly past every source word and past every earlier slot.
  have loNeHi : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; exact dstNext
  · rw [nextRegs]; exact limitSame
  · intro i
    rw [nextMem, if_neg (read_write_separate_hi dims i.isLt hi),
      if_neg (read_write_separate dims i.isLt hi), row.inputs]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg loNeHi, if_pos rfl]
    · have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi, if_neg neLo, row.outputsLo i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi, if_neg neLo, row.outputsHi i (by omega)]

/-- Compose the checked seven-instruction loop one row at a time. -/
private theorem copy_rows {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 285)
    (initial : AtRow n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (7 * k) (7 * k) ∧ AtRow n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 285)
    (enough : 7 * n + 8 ≤ fuel)
    (limb : s.getReg .x13 = word 1) (olimb : s.getReg .x14 = word 2) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = signWord (input i)) ∧
      result.cycles = 7 * n + 8 := by
  let d0 := execInstrBr s (.ADDI .x9 .x0 1)
  let d1 := execInstrBr d0 (.BNE .x13 .x9 60)
  let d2 := execInstrBr d1 (.ADDI .x9 .x0 2)
  let d3 := execInstrBr d2 (.BEQ .x14 .x9 104)
  let start := execInstrBr d3 (.SLLI .x6 .x12 3)
  have atd0 : d0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have reg9 : d0.getReg .x9 = (1 : Word) := rfl
  have reg13 : d0.getReg .x13 = word 1 := limb
  have heqk : d0.getReg .x13 = d0.getReg .x9 := by rw [reg9, reg13]; rfl
  have atd1 : d1.pc = 0x1008 := by
    simp [d1, execInstrBr, heqk, MachineState.setPC, atd0]
  have d1Regs : ∀ r : Reg, d1.getReg r = d0.getReg r := by
    intro r; dsimp [d1, execInstrBr]; split <;> simp
  have d1Mem : ∀ a : Word, d1.getMem a = d0.getMem a := by
    intro a; dsimp [d1, execInstrBr]; split <;> simp
  have atd2 : d2.pc = 0x100c := by change d1.pc + 4 = _; rw [atd1]; rfl
  have reg9' : d2.getReg .x9 = (2 : Word) := rfl
  have reg14 : d2.getReg .x14 = word 2 := by
    change d1.getReg .x14 = word 2
    rw [d1Regs, show d0.getReg .x14 = s.getReg .x14 from rfl]
    exact olimb
  have heq2 : d2.getReg .x14 = d2.getReg .x9 := by rw [reg9', reg14]; rfl
  have atd3 : d3.pc = 0x1074 := by
    simp [d3, execInstrBr, heq2, MachineState.setPC, atd2, signExtend13]
  have d3Regs : ∀ r : Reg, d3.getReg r = d2.getReg r := by
    intro r; dsimp [d3, execInstrBr]; split <;> simp
  have d3Mem : ∀ a : Word, d3.getMem a = d2.getMem a := by
    intro a; dsimp [d3, execInstrBr]; split <;> simp
  have dispatch0 : GuardedRuns regions image s d0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 1)) (by decide) pc rfl) rfl rfl
  have dispatch1 : GuardedRuns regions image d0 d1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d0 1 (.base (.BNE .x13 .x9 60)) (by decide) atd0 rfl) rfl rfl
  have dispatch2 : GuardedRuns regions image d1 d2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d1 2 (.base (.ADDI .x9 .x0 2)) (by decide) atd1 rfl) rfl rfl
  have dispatch3 : GuardedRuns regions image d2 d3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d2 3 (.base (.BEQ .x14 .x9 104)) (by decide) atd2 rfl) rfl rfl
  have entry : GuardedRuns regions image d3 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d3 29 (.base (.SLLI .x6 .x12 3)) (by decide) atd3 rfl) rfl rfl
  have atZero : AtRow n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega)⟩
    · change d3.pc + 4 = if 0 < n then _ else _; rw [atd3, if_pos (by omega)]; rfl
    · change d3.getReg .x12 <<< 3 = _
      rw [d3Regs, show d2.getReg .x12 = d1.getReg .x12 from rfl, d1Regs,
        show d0.getReg .x12 = s.getReg .x12 from rfl, count, stride_shift]
    · change d3.getReg .x10 = word _
      rw [d3Regs, show d2.getReg .x10 = d1.getReg .x10 from rfl, d1Regs,
        show d0.getReg .x10 = s.getReg .x10 from rfl]; simpa using src
    · change d3.getReg .x11 = word _
      rw [d3Regs, show d2.getReg .x11 = d1.getReg .x11 from rfl, d1Regs,
        show d0.getReg .x11 = s.getReg .x11 from rfl]; simpa [destination] using dst
    · change d3.getReg .x15 = _
      rw [d3Regs, show d2.getReg .x15 = d1.getReg .x15 from rfl, d1Regs,
        show d0.getReg .x15 = s.getReg .x15 from rfl]; exact limit
    · intro i; change d3.getMem _ = _
      rw [d3Mem, show d2.getMem (word (source n i.val))
        = d1.getMem (word (source n i.val)) from rfl, d1Mem,
        show d0.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) from rfl]
      exact inputs i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1094 := by simpa using copied.pc
  let t1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let t2 := execInstrBr t1 (.ADDI .x10 .x0 0)
  have bt1 : t1.pc = 0x1098 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have bt2 : t2.pc = 0x109c := by change t1.pc + 4 = _; rw [bt1]; rfl
  have setHalt : GuardedRuns regions image finish t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 37 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 38 (.base (.ADDI .x10 .x0 0)) (by decide) bt1 rfl) rfl rfl
  have steps := dispatch0.thenDo dispatch1 |>.thenDo dispatch2 |>.thenDo dispatch3
    |>.thenDo entry |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image t2 39 (.base .ECALL) (by decide) bt2 rfl) rfl rfl (fuel - (7 * n + 8))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + 1 + 7 * n + 1 + 1) + (fuel - (7 * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputsLo i i.isLt, fun i => copied.outputsHi i i.isLt,
    by dsimp; omega⟩

/-- The two-output-limb copy loop, reached through the four-instruction
dispatch head when the ABI reports `outputLimbs p = 2`. -/
theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hp : p ≤ 32) (S : Nat) (enough : 7 * n + 8 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 5224708300151659690693646531704663224800 1000000000000)
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))
    result.exit = .success ∧ riscvDimensionOutput p n 5224708300151659690693646531704663224800 1000000000000 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 7 * n + 8 := by
  let initial := riscvDimensionInitial p image basis S 5224708300151659690693646531704663224800 1000000000000
  have hp1 : 1 ≤ p := by omega
  have iw : inputLimbs p = 1 := inLimbs_one p hp1 (by omega)
  have ow : outputLimbs p 5224708300151659690693646531704663224800 1000000000000 = 2 := outLimbs_two p hp1 hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 5224708300151659690693646531704663224800 1000000000000 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initialWords : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 5224708300151659690693646531704663224800 1000000000000 i 0
      (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    rw [h]
    simp [signedLimb]
  have limbKey : initial.getReg .x13 = word 1 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 1
    rw [iw]
  have olimbKey : initial.getReg .x14 = word 2 := by
    change BitVec.ofNat 64 (outputLimbs p 5224708300151659690693646531704663224800 1000000000000) = word 2
    rw [ow]
  obtain ⟨succeeded, outLo, outHi, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess pos hn hp S) pos (by omega) enough
    limbKey olimbKey rfl rfl (congrArg word base) rfl (congrArg word limitEq) initialWords
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  -- The entry fits well inside a single signed limb, so the shift is the sign extension.
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 63 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_le_188 p (by omega))
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 63 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 63 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo : -(2:Int)^63 ≤ basis i ⟨0, pos⟩ := (abs_lt.mp habs).1.le
  have hhi : basis i ⟨0, pos⟩ < (2:Int)^63 := (abs_lt.mp habs).2
  -- Both stored words agree with the specified signed-limb encoding.
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 2 + 0) = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 2 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, outLo i]; simp [signedLimb]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, outHi i]; exact sign_limb _ 1 (by omega) hlo hhi
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 2 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end L0

/-! ### Two input limbs per entry (`189 ≤ p`), three output limbs

Entry `(i,0)` occupies the two words at `source n i` and `source n i + 8`; the
row stride is `16 n`.  The loop stores both input limbs verbatim and a third
sign limb produced by `srai x9, x8, 63`. -/
namespace L2

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * n) + 24 * row

/-- `2 n i + 2 n ≤ 2 n^2` for `i < n`: the row offset of a strict prefix row. -/
private theorem row_offset {n i : Nat} (hi : i < n) : 2 * n * i + 2 * n ≤ 2 * n * n := by
  have hstep := Nat.mul_le_mul_left (2 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 285) : 2 * n * n ≤ 2 * 285 * 285 :=
  Nat.mul_le_mul (by omega) dims

private theorem swap_two (n : Nat) : n * n * 2 = 2 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 285) (hi : i < n) (hj : j < n) :
    source n i + 16 ≤ destination n j ∧ destination n j + 24 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 285 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 285) (hj : j ≤ n) :
    destination n j + 24 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 285 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi_aligned (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi2_aligned (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem source_aligned (n row : Nat) : source n row % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem source_hi_aligned (n row : Nat) : (source n row + 8) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  loadLo : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  loadHi : ∀ i < n, regions.permits image (word (source n i + 8)).toNat 8 false = true
  storeLo : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  storeHi : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  storeHi2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 189 ≤ p)
    (hp : p ≤ 285) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000) := by
  have iw : inputLimbs p = 2 := inLimbs_two p hlo hp
  have ow : outputLimbs p 5224708300151659690693646531704663224800 1000000000000 = 3 := outLimbs_three p (by omega) hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 8) 8
        = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 5224708300151659690693646531704663224800 1000000000000)
        (destination n i) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 5224708300151659690693646531704663224800 1000000000000)
        (destination n i + 8) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 5224708300151659690693646531704663224800 1000000000000)
        (destination n i + 16) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- Reads land strictly below every write. -/
private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 285) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

private theorem stride_shift (n : Nat) : word n <<< 4 = word (16 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 16 = word (16 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- Control and memory at the row boundary. -/
private structure AtRow (n index : Nat) (lo hi : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1044 else 0x1068
  stride : s.getReg .x6 = word (16 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputsLo : ∀ i : Fin n, s.getMem (word (source n i.val)) = lo i
  inputsHi : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = hi i
  outputsLo : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = lo i
  outputsHi : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val + 8)) = hi i
  outputsHi2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = signWord (hi i)

private theorem row_step {n index : Nat} {lo hi : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 285) (hidx : index < n)
    (row : AtRow n index lo hi s) :
    ∃ next, GuardedRuns regions image s next 9 9 ∧ AtRow n (index + 1) lo hi next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.LD .x8 .x10 16)
  let s3 := execInstrBr s2 (.SRAI .x9 .x8 63)
  let s4 := execInstrBr s3 (.SD .x11 .x7 0)
  let s5 := execInstrBr s4 (.SD .x11 .x8 8)
  let s6 := execInstrBr s5 (.SD .x11 .x9 16)
  let s7 := execInstrBr s6 (.ADD .x10 .x10 .x6)
  let s8 := execInstrBr s7 (.ADDI .x11 .x11 24)
  let next := execInstrBr s8 (.BNE .x11 .x15 (-32))

  have pc : s.pc = 0x1044 := row.pc.trans (if_pos hidx)
  have at1 : s1.pc = 0x1048 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x104c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1050 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1054 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1058 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x105c := by change s5.pc + 4 = _; rw [at5]; rfl
  have at7 : s7.pc = 0x1060 := by change s6.pc + 4 = _; rw [at6]; rfl
  have at8 : s8.pc = 0x1064 := by change s7.pc + 4 = _; rw [at7]; rfl

  have srcLo : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have srcHi : s1.getReg .x10 + 16 = word (source n index + 8) := by
    change s.getReg .x10 + 16 = _
    rw [row.src]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have loadLoOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcLo]; exact access_word (by omega) (source_aligned _ _)
  have loadHiOK : accessValid (s1.getReg .x10 + 16) 8 = true := by
    rw [srcHi]; exact access_word (by omega) (source_hi_aligned _ _)

  have dstLo : s3.getReg .x11 = word (destination n index) := row.dst
  have dstHi : s4.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [row.dst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have dstHi2 : s5.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [row.dst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have storeLoOK : accessValid (s3.getReg .x11) 8 = true := by
    rw [dstLo]; exact access_word (by omega) (destination_aligned _ _)
  have storeHiOK : accessValid (s4.getReg .x11 + 8#64) 8 = true := by
    rw [dstHi]; exact access_word (by omega) (destination_hi_aligned _ _)
  have storeHi2OK : accessValid (s5.getReg .x11 + 16#64) 8 = true := by
    rw [dstHi2]; exact access_word (by omega) (destination_hi2_aligned _ _)

  have loadedLo : s1.getReg .x7 = lo ⟨index, hidx⟩ := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [srcLo]; exact row.inputsLo ⟨index, hidx⟩
  have loadedHi : s2.getReg .x8 = hi ⟨index, hidx⟩ := by
    change s1.getMem (s1.getReg .x10 + 16) = _
    rw [srcHi]
    change s.getMem (word (source n index + 8)) = _
    exact row.inputsHi ⟨index, hidx⟩
  have signed : s3.getReg .x9 = signWord (hi ⟨index, hidx⟩) := by
    have reduce : s3.getReg .x9 = BitVec.sshiftRight (s2.getReg .x8) 63 := rfl
    rw [reduce, loadedHi]
  have loadedLo4 : s4.getReg .x7 = lo ⟨index, hidx⟩ := loadedLo
  have loadedHi5 : s5.getReg .x8 = hi ⟨index, hidx⟩ := loadedHi
  have signed6 : s6.getReg .x9 = signWord (hi ⟨index, hidx⟩) := signed

  have load1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 17 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcLo]; exact access.loadLo index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadLoOK]; rfl
  have load2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s1 18 (.base (.LD .x8 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x10 + 16).toNat 8 false = true
      rw [srcHi]; exact access.loadHi index hidx
    change (if accessValid (s1.getReg .x10 + 16) 8 then some s2 else none) = _
    rw [loadHiOK]; rfl
  have shift : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 19 (.base (.SRAI .x9 .x8 63)) (by decide) at2 rfl) rfl rfl
  have storeLo : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s3 20 (.base (.SD .x11 .x7 0)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, dstLo]; exact access.storeLo index hidx
    change (if accessValid (s3.getReg .x11 + 0#64) 8 then some s4 else none) = _
    rw [BitVec.add_zero, storeLoOK]; rfl
  have storeHi : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s4 21 (.base (.SD .x11 .x8 8)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 8#64).toNat 8 true = true
      rw [dstHi]; exact access.storeHi index hidx
    change (if accessValid (s4.getReg .x11 + 8#64) 8 then some s5 else none) = _
    rw [storeHiOK]; rfl
  have storeHi2 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s5 22 (.base (.SD .x11 .x9 16)) (by decide) at5 rfl)
    · change regions.permits image (s5.getReg .x11 + 16#64).toNat 8 true = true
      rw [dstHi2]; exact access.storeHi2 index hidx
    change (if accessValid (s5.getReg .x11 + 16#64) 8 then some s6 else none) = _
    rw [storeHi2OK]; rfl
  have advanceSrc : GuardedRuns regions image s6 s7 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 23 (.base (.ADD .x10 .x10 .x6)) (by decide) at6 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s7 s8 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s7 24 (.base (.ADDI .x11 .x11 24)) (by decide) at7 rfl) rfl rfl
  have branch : GuardedRuns regions image s8 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s8 25 (.base (.BNE .x11 .x15 (-32))) (by decide) at8 rfl) rfl rfl
  refine ⟨next, load1.thenDo load2 |>.thenDo shift |>.thenDo storeLo |>.thenDo storeHi
    |>.thenDo storeHi2 |>.thenDo advanceSrc |>.thenDo advanceDst |>.thenDo branch, ?_⟩

  have dstNext : s8.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 24 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : s8.getReg .x15 = word (destination n n) := row.limit

  have nextPC : next.pc = if index + 1 < n then 0x1044 else 0x1068 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : s8.getReg .x11 ≠ s8.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, at8, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : s8.getReg .x11 = s8.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, at8]
  have nextRegs (r : Reg) : next.getReg r = s8.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 16) then signWord (hi ⟨index, hidx⟩)
      else if a = word (destination n index + 8) then hi ⟨index, hidx⟩
      else if a = word (destination n index) then lo ⟨index, hidx⟩ else s.getMem a := by
    have afterBranch : next.getMem a = s6.getMem a := by
      dsimp [next, execInstrBr, s7, s8]; split <;> simp
    rw [afterBranch]
    change (s5.setMem (s5.getReg .x11 + 16#64) (s5.getReg .x9)).getMem a = _
    rw [readMem_writeMem, dstHi2, show s5.getReg .x9 = signWord (hi ⟨index, hidx⟩) from signed]
    change (if a = word (destination n index + 16) then signWord (hi ⟨index, hidx⟩) else
      (s4.setMem (s4.getReg .x11 + 8#64) (s4.getReg .x8)).getMem a) = _
    rw [readMem_writeMem, dstHi, show s4.getReg .x8 = hi ⟨index, hidx⟩ from loadedHi]
    change (if a = word (destination n index + 16) then signWord (hi ⟨index, hidx⟩) else
      if a = word (destination n index + 8) then hi ⟨index, hidx⟩ else
      (s3.setMem (s3.getReg .x11 + 0#64) (s3.getReg .x7)).getMem a) = _
    rw [BitVec.add_zero, readMem_writeMem, dstLo]
    change (if a = word (destination n index + 16) then signWord (hi ⟨index, hidx⟩) else
      if a = word (destination n index + 8) then hi ⟨index, hidx⟩ else
      if a = word (destination n index) then s1.getReg .x7 else s.getMem a) = _
    rw [loadedLo]

  have loNeHi : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have loNeHi2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have hiNeHi2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; exact dstNext
  · rw [nextRegs]; exact limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr rfl))),
      if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))),
      if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)), row.inputsLo]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inr rfl))),
      if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inl rfl))),
      if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inl rfl)), row.inputsHi]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg loNeHi2, if_neg loNeHi, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi2, if_neg neHi, if_neg neLo, row.outputsLo i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg hiNeHi2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi2, if_neg neHi, if_neg neLo, row.outputsHi i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi2, if_neg neHi, if_neg neLo, row.outputsHi2 i (by omega)]

private theorem copy_rows {n : Nat} {lo hi : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 285)
    (initial : AtRow n 0 lo hi start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (9 * k) (9 * k) ∧ AtRow n k lo hi finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (lo hi : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 285)
    (enough : 9 * n + 6 ≤ fuel)
    (limb : s.getReg .x13 = word 2) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputsLo : ∀ i : Fin n, s.getMem (word (source n i.val)) = lo i)
    (inputsHi : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = hi i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = lo i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = hi i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = signWord (hi i)) ∧
      result.cycles = 9 * n + 6 := by
  let d0 := execInstrBr s (.ADDI .x9 .x0 1)
  let d1 := execInstrBr d0 (.BNE .x13 .x9 60)
  let start := execInstrBr d1 (.SLLI .x6 .x12 4)
  have atd0 : d0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have reg9 : d0.getReg .x9 = (1 : Word) := rfl
  have reg13 : d0.getReg .x13 = word 2 := limb
  have hne : d0.getReg .x13 ≠ d0.getReg .x9 := by rw [reg9, reg13]; decide
  have atd1 : d1.pc = 0x1040 := by
    simp [d1, execInstrBr, hne, MachineState.setPC, atd0, signExtend13]
  have d1Regs : ∀ r : Reg, d1.getReg r = d0.getReg r := by
    intro r; dsimp [d1, execInstrBr]; split <;> simp
  have d1Mem : ∀ a : Word, d1.getMem a = d0.getMem a := by
    intro a; dsimp [d1, execInstrBr]; split <;> simp
  have dispatch0 : GuardedRuns regions image s d0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 1)) (by decide) pc rfl) rfl rfl
  have dispatch1 : GuardedRuns regions image d0 d1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d0 1 (.base (.BNE .x13 .x9 60)) (by decide) atd0 rfl) rfl rfl
  have entry : GuardedRuns regions image d1 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d1 16 (.base (.SLLI .x6 .x12 4)) (by decide) atd1 rfl) rfl rfl
  have atZero : AtRow n 0 lo hi start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change d1.pc + 4 = if 0 < n then _ else _; rw [atd1, if_pos (by omega)]; rfl
    · change d1.getReg .x12 <<< 4 = _
      rw [d1Regs, show d0.getReg .x12 = s.getReg .x12 from rfl, count, stride_shift]
    · change d1.getReg .x10 = word _
      rw [d1Regs, show d0.getReg .x10 = s.getReg .x10 from rfl]; simpa using src
    · change d1.getReg .x11 = word _
      rw [d1Regs, show d0.getReg .x11 = s.getReg .x11 from rfl]; simpa [destination] using dst
    · change d1.getReg .x15 = _
      rw [d1Regs, show d0.getReg .x15 = s.getReg .x15 from rfl]; exact limit
    · intro i; change d1.getMem _ = _
      rw [d1Mem, show d0.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) from rfl]
      exact inputsLo i
    · intro i; change d1.getMem _ = _
      rw [d1Mem, show d0.getMem (word (source n i.val + 8))
        = s.getMem (word (source n i.val + 8)) from rfl]
      exact inputsHi i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1068 := by simpa using copied.pc
  let t1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let t2 := execInstrBr t1 (.ADDI .x10 .x0 0)
  have bt1 : t1.pc = 0x106c := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have bt2 : t2.pc = 0x1070 := by change t1.pc + 4 = _; rw [bt1]; rfl
  have setHalt : GuardedRuns regions image finish t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 26 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 27 (.base (.ADDI .x10 .x0 0)) (by decide) bt1 rfl) rfl rfl
  have steps := dispatch0.thenDo dispatch1 |>.thenDo entry |>.thenDo rows |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image t2 28 (.base .ECALL) (by decide) bt2 rfl) rfl rfl (fuel - (9 * n + 6))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 9 * n + 1 + 1) + (fuel - (9 * n + 6) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputsLo i i.isLt, fun i => copied.outputsHi i i.isLt,
    fun i => copied.outputsHi2 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hlo : 189 ≤ p)
    (hp : p ≤ 285) (S : Nat) (enough : 9 * n + 6 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 5224708300151659690693646531704663224800 1000000000000)
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))
    result.exit = .success ∧ riscvDimensionOutput p n 5224708300151659690693646531704663224800 1000000000000 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 9 * n + 6 := by
  let initial := riscvDimensionInitial p image basis S 5224708300151659690693646531704663224800 1000000000000
  have iw : inputLimbs p = 2 := inLimbs_two p hlo hp
  have ow : outputLimbs p 5224708300151659690693646531704663224800 1000000000000 = 3 := outLimbs_three p (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 5224708300151659690693646531704663224800 1000000000000 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initialLo : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 5224708300151659690693646531704663224800 1000000000000
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initialHi : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 5224708300151659690693646531704663224800 1000000000000
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1)
        = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 2 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 2
    rw [iw]
  obtain ⟨succeeded, outLo, outHi, outHi2, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1)
    (copyAccess pos hn hlo hp S) pos (by omega) enough limbKey rfl rfl (congrArg word base) rfl
    (congrArg word limitEq) initialLo initialHi
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 88 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_le p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 88 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 88 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 2 - 1) ≤ basis i ⟨0, pos⟩ :=
    le_trans (by norm_num : -(2:Int) ^ (64 * 2 - 1) ≤ -(2:Int)^88) (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 2 - 1) :=
    lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 3 + 0) = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 3 + 1) = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 3 + 2) = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 3 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, outLo i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 3 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, outHi i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 3 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, outHi2 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 2) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 3 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end L2

/-- The dispatch covers all three admitted limb-key pairs through the cutoff.
The cycle bound is keyed on `p`, not on `n`: the `(1,3)` path costs `8n + 8`,
which exceeds `9n + 6` at `n = 1`, but `p ≥ 33` holds whenever that path is
taken, so `8n + 8 ≤ 8p + 8 ≤ 9p + 6`. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 285)
    (S : Nat) (enough : 9 * p + 6 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 5224708300151659690693646531704663224800 1000000000000)
      (some (dimensionRegions p n image S 5224708300151659690693646531704663224800 1000000000000))
    result.exit = .success ∧ riscvDimensionOutput p n 5224708300151659690693646531704663224800 1000000000000 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 9 * p + 6 := by
  by_cases hPA : p ≤ 32
  · obtain ⟨halted, out, cyc⟩ := L0.solve basis pos hn hPA S
      (show 7 * n + 8 ≤ W by omega) input
    exact ⟨halted, out, by omega⟩
  · by_cases h188 : p ≤ 188
    · obtain ⟨halted, out, cyc⟩ := L1.solve basis pos hn (by omega) h188 S
        (show 8 * n + 8 ≤ W by omega) input
      exact ⟨halted, out, by omega⟩
    · obtain ⟨halted, out, cyc⟩ := L2.solve basis pos hn (by omega) hp S
        (show 9 * n + 6 ≤ W by omega) input
      exact ⟨halted, out, by omega⟩

end HermiteSVP.FirstColumnCopy
