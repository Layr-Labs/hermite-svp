import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- `x6` holds the input row stride and `x29` the output slot size in bytes (`a4 * 8`), so the
loop needs no counter: its sentinel is the end-of-output address the ABI already supplies in
`x15`. The body is unrolled to two coordinates per trip and the exit test is `bltu` (loop while
the output pointer is strictly below the sentinel). With an odd row count the last trip copies
the final coordinate and then one extra "phantom" coordinate: its load reads the first output
word, and its two stores land in the first two reserved scratch words directly above the output
region, so nothing outside the permitted regions is touched and no real slot is disturbed. The
final ECALL is a successful HALT. -/
def image : Image := ⟨[
  0x00361313, --  0 slli x6,  a2, 3
  0x00371e93, --  1 slli x29, a4, 3
  0x00853383, --  2 ld   x7,  8(a0)     -- LOOP, pc 0x1008
  0x43f3de13, --  3 srai x28, x7, 63
  0x0075b023, --  4 sd   x7,  0(a1)
  0x01c5b423, --  5 sd   x28, 8(a1)
  0x00650533, --  6 add  a0,  a0, x6
  0x01d585b3, --  7 add  a1,  a1, x29
  0x00853383, --  8 ld   x7,  8(a0)
  0x43f3de13, --  9 srai x28, x7, 63
  0x0075b023, -- 10 sd   x7,  0(a1)
  0x01c5b423, -- 11 sd   x28, 8(a1)
  0x00650533, -- 12 add  a0,  a0, x6
  0x01d585b3, -- 13 add  a1,  a1, x29
  0xfcf5e8e3, -- 14 bltu a1,  a5, -48   -- pc 0x1038, target 0x1008
  0x00100293, -- 15 addi t0, zero, 1
  0x00000513, -- 16 addi a0, zero, 0
  0x00000073  -- 17 ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n L row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * (L * row)
private abbrev word := BitVec.ofNat 64

/-- Coordinates actually written: `n` when `n` is even, `n + 1` when it is odd. -/
private def span (n : Nat) : Nat := 2 * ((n + 1) / 2)

private theorem span_le {n i : Nat} (h : i < span n) : i ≤ n := by unfold span at h; omega

private theorem span_ge (n : Nat) : n ≤ span n := by unfold span; omega

private theorem span_odd {n : Nat} (h : n < span n) : n % 2 = 1 := by unfold span at h; omega

private theorem address_bounds {n L i j : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i < n) (hj : j ≤ n) :
    source n i + 8 ≤ destination n L j ∧ destination n L j + 16 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  have hLj : L * j ≤ 2 * 64 := Nat.mul_le_mul hL (hj.trans dims)
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem source_bound {n i : Nat} (dims : n ≤ 64) (hi : i ≤ n) :
    source n i + 8 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims (hi.trans dims)
  unfold source MEMORY_BYTES DIMENSION_INPUT_BASE; omega

private theorem source_aligned (n row : Nat) : source n row % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE; omega

private theorem destination_bound {n L i : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i ≤ n + 1) :
    destination n L i + 16 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims dims
  have hLi : L * i ≤ 2 * 65 := Nat.mul_le_mul hL (by omega)
  unfold destination MEMORY_BYTES DIMENSION_INPUT_BASE; omega

private theorem destination_aligned (n L row : Nat) : destination n L row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_succ (n L row : Nat) :
    destination n L (row + 1) = destination n L row + 8 * L := by
  unfold destination; rw [Nat.mul_succ]; omega

private theorem destination_lt {n L i j : Nat} (hL : 0 < L) (h : i < j) :
    destination n L i + 8 ≤ destination n L j := by
  have := Nat.mul_lt_mul_of_pos_left h hL
  unfold destination; omega

/-- These are the only data addresses touched by the unrolled copy loop. The load index runs
one past the last coordinate because of the phantom row. -/
private structure CopyAccess (n L : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i ≤ n, regions.permits image (word (source n i)).toNat 8 false = true
  storeLow : ∀ i < span n, regions.permits image (word (destination n L i)).toNat 8 true = true
  storeHigh : ∀ i < span n, regions.permits image (word (destination n L i + 8)).toNat 8 true = true

private theorem inputLimbs_one {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem inputBytes_eq {p n : Nat} (iw : inputLimbs p = 1) :
    inputBytes p n = 8 * (1 + n * n) := by
  unfold inputBytes; rw [iw, Nat.mul_one]

private theorem outputBytes_eq {p n L : Nat} (hl : outputLimbs p 2251799813152769 65536 = L) :
    outputBytes p n 2251799813152769 65536 = 8 * (L * n) := by
  unfold outputBytes; rw [hl, Nat.mul_assoc, Nat.mul_comm n L]

private theorem outputBase_eq {p n : Nat} (iw : inputLimbs p = 1) :
    riscvDimensionOutputBase p n = DIMENSION_INPUT_BASE + 8 * (1 + n * n) := by
  unfold riscvDimensionOutputBase; rw [inputBytes_eq iw]

/-- Two reserved scratch words are enough: the phantom row needs both, a one-limb slot width
needs the first for the sign-extension spill of the last coordinate, and an even row count with
two-limb slots needs none. -/
private theorem copyAccess {p n L : Nat} (hn : n ≤ p) (hpos : 0 < n) (hp : p ≤ 64) (S : Nat)
    (hl : outputLimbs p 2251799813152769 65536 = L) (hL : 1 ≤ L ∧ L ≤ 2)
    (hs : (n % 2 = 1 ∨ L = 1) → 16 ≤ (S - fixedSpaceBits p n image 2251799813152769 65536) / 8) :
    CopyAccess n L (dimensionRegions p n image S 2251799813152769 65536) := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have hnl : 1 ≤ L * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have haddr : source n i < 2 ^ 64 := by
      have := source_bound (n := n) (i := i) (by omega) hi
      unfold MEMORY_BYTES at this; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    by_cases last : i = n
    · -- The phantom load reads the first word of the output region.
      have allowed : regionContains (riscvDimensionOutputBase p n,
          outputBytes p n 2251799813152769 65536) (source n i) 8 = true := by
        subst last
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        unfold source
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have hrow := Nat.mul_lt_mul_of_pos_left (show i < n by omega) (show 0 < n by omega)
      have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [inputBytes_eq iw]
        unfold source
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have hle : i ≤ n := span_le hi
    have haddr : destination n L i < 2 ^ 64 := by
      have := destination_bound (n := n) (L := L) (i := i) (by omega) hL.2 (by omega)
      unfold MEMORY_BYTES at this; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    by_cases last : i = n
    · -- The phantom low store lands on the first reserved scratch word.
      have scratch := hs (Or.inl (by subst last; exact span_odd hi))
      have allowed : regionContains (riscvDimensionOutputBase p n +
          outputBytes p n 2251799813152769 65536,
          (S - fixedSpaceBits p n image 2251799813152769 65536) / 8)
          (destination n L i) 8 = true := by
        subst last
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have hLi : L * i < L * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have allowed : regionContains (riscvDimensionOutputBase p n,
          outputBytes p n 2251799813152769 65536) (destination n L i) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have hle : i ≤ n := span_le hi
    have haddr : destination n L i + 8 < 2 ^ 64 := by
      have := destination_bound (n := n) (L := L) (i := i) (by omega) hL.2 (by omega)
      unfold MEMORY_BYTES at this; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    have inOutput : i < n → (L = 2 ∨ i + 1 < n) →
        regionContains (riscvDimensionOutputBase p n,
          outputBytes p n 2251799813152769 65536) (destination n L i + 8) 8 = true := by
      intro hin cases
      simp only [regionContains, decide_eq_true_eq]
      rw [outputBase_eq iw, outputBytes_eq hl]
      unfold destination
      rcases cases with h | h
      · subst h
        have : 2 * (i + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hin
        omega
      · have hstep : L * (i + 1) < L * n := Nat.mul_lt_mul_of_pos_left h hL.1
        have hsucc : L * (i + 1) = L * i + L := Nat.mul_succ L i
        omega
    have inScratch : (n % 2 = 1 ∨ L = 1) → destination n L n ≤ destination n L i + 8 →
        regionContains (riscvDimensionOutputBase p n +
          outputBytes p n 2251799813152769 65536,
          (S - fixedSpaceBits p n image 2251799813152769 65536) / 8)
          (destination n L i + 8) 8 = true := by
      intro which above
      have scratch := hs which
      have hLi : L * i ≤ L * n := Nat.mul_le_mul_left L hle
      simp only [regionContains, decide_eq_true_eq]
      rw [outputBase_eq iw, outputBytes_eq hl]
      unfold destination at above ⊢
      omega
    rcases Nat.lt_or_ge i n with hin | hin
    · rcases (show L = 2 ∨ L = 1 by omega) with h2 | h1
      · simp [MemoryRegions.permits, dimensionRegions, inOutput hin (Or.inl h2)]
      · rcases Nat.lt_or_ge (i + 1) n with hnext | hnext
        · simp [MemoryRegions.permits, dimensionRegions, inOutput hin (Or.inr hnext)]
        · -- One-limb slots spill the last sign extension into the first scratch word.
          have above : destination n L n ≤ destination n L i + 8 := by
            subst h1; unfold destination; omega
          simp [MemoryRegions.permits, dimensionRegions, inScratch (Or.inr h1) above]
    · -- The phantom high store lands on the second reserved scratch word.
      have last : i = n := by omega
      have above : destination n L n ≤ destination n L i + 8 := by subst last; omega
      simp [MemoryRegions.permits, dimensionRegions,
        inScratch (Or.inl (by subst last; exact span_odd hi)) above]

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

private theorem read_write_separate {n L i j : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i < n) (hj : j ≤ n) :
    word (source n i) ≠ word (destination n L j) ∧ word (source n i) ≠ word (destination n L j + 8) := by
  obtain ⟨h, h64⟩ := address_bounds dims hL hi hj
  unfold MEMORY_BYTES at h64
  exact ⟨encoded_ne (by omega) (by omega) (by omega), encoded_ne (by omega) (by omega) (by omega)⟩

private theorem setPC_getReg (s : State) (v : Word) (r : Reg) :
    (s.setPC v).getReg r = s.getReg r := by
  cases r <;> rfl

private theorem branch_regs (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLTU rs1 rs2 off)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split <;> exact setPC_getReg ..

private theorem branch_mem (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (a : Word) :
    (execInstrBr s (.BLTU rs1 rs2 off)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]; split <;> rfl

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem pc_step (m : Nat) : word m + 4 = word (m + 4) := by
  rw [show (4 : BitVec 64) = word 4 from rfl, ← BitVec.ofNat_add]

private theorem destination_end {n L : Nat} (dims : n ≤ 64) (hL : 1 ≤ L ∧ L ≤ 2) (_hpos : 0 < n) :
    destination n L n < 2 ^ 64 := by
  have hsize := Nat.mul_le_mul dims dims
  have hLn : L * n ≤ 2 * 64 := Nat.mul_le_mul hL.2 dims
  unfold destination DIMENSION_INPUT_BASE; omega

/-- Registers and memory between two halves of a trip. All source words are preserved. The
copied prefix of the output holds exactly the corresponding source words; with two-limb slots
it also holds their sign-extension limbs. The program counter is tracked separately because the
same six-instruction half body appears at two code offsets. -/
private structure Rows (n L index : Nat) (input : Fin n → Word) (s : State) : Prop where
  stride : s.getReg .x6 = word (8 * n)
  slot : s.getReg .x29 = word (8 * L)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n L index)
  endp : s.getReg .x15 = word (destination n L n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, i.val < index → s.getMem (word (destination n L i.val)) = input i
  highs : L = 2 → ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n L i.val + 8)) = BitVec.sshiftRight (input i) 63

/-- One of the two six-instruction halves of a trip, at code offset `j`. -/
private theorem half_step {n L index j : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n L regions) (dims : n ≤ 64)
    (hL : 1 ≤ L ∧ L ≤ 2) (hi : index < span n)
    (c0 : (image.code[j]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)))
    (c1 : (image.code[j + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)))
    (c2 : (image.code[j + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x7 0)))
    (c3 : (image.code[j + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x28 8)))
    (c4 : (image.code[j + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (c5 : (image.code[j + 5]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x29)))
    (hj : j + 5 < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (row : Rows n L index input s) :
    ∃ next, GuardedRuns regions image s next 6 6 ∧ Rows n L (index + 1) input next ∧
      next.pc = word (4096 + 4 * (j + 6)) := by
  have hle : index ≤ n := span_le hi
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x28 .x7 63)
  let s3 := execInstrBr s2 (.SD .x11 .x7 0)
  let s4 := execInstrBr s3 (.SD .x11 .x28 8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let next := execInstrBr s5 (.ADD .x11 .x11 .x29)

  have at1 : s1.pc = word (4096 + 4 * (j + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1 <;> omega
  have at2 : s2.pc = word (4096 + 4 * (j + 2)) := by
    change s1.pc + 4 = _; rw [at1, pc_step]; congr 1 <;> omega
  have at3 : s3.pc = word (4096 + 4 * (j + 3)) := by
    change s2.pc + 4 = _; rw [at2, pc_step]; congr 1 <;> omega
  have at4 : s4.pc = word (4096 + 4 * (j + 4)) := by
    change s3.pc + 4 = _; rw [at3, pc_step]; congr 1 <;> omega
  have at5 : s5.pc = word (4096 + 4 * (j + 5)) := by
    change s4.pc + 4 = _; rw [at4, pc_step]; congr 1 <;> omega
  have at6 : next.pc = word (4096 + 4 * (j + 6)) := by
    change s5.pc + 4 = _; rw [at5, pc_step]; congr 1 <;> omega

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have inMemory := destination_bound (n := n) (L := L) (i := index) dims hL.2 (by omega)
  have inMem64 : destination n L index + 16 ≤ 2 ^ 64 := by unfold MEMORY_BYTES at inMemory; omega
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; exact access_word (source_bound dims hle) (source_aligned n index)
  have storeOK : accessValid (s2.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word (by unfold MEMORY_BYTES; omega) (destination_aligned _ _ _)
  have dstHigh : s3.getReg .x11 + 8 = word (destination n L index + 8) := by
    change s.getReg .x11 + word 8 = _
    rw [row.dst, ← BitVec.ofNat_add]
  have storeHighOK : accessValid (s3.getReg .x11 + 8) 8 = true := by
    rw [dstHigh]
    apply access_word (by unfold MEMORY_BYTES; omega)
    have := destination_aligned n L index
    omega
  have loaded : s1.getReg .x7 = s.getMem (word (source n index)) := by
    change s.getMem (s.getReg .x10 + signExtend12 8) = _
    rw [show signExtend12 (8 : BitVec 12) = (8 : BitVec 64) from rfl, srcWord]

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s j (.base (.LD .x7 .x10 8)) (by omega) pc c0)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hle
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 (j + 1) (.base (.SRAI .x28 .x7 63)) (by omega) at1 c1) rfl rfl
  have storeLow : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 (j + 2) (.base (.SD .x11 .x7 0)) (by omega) at2 c2)
    · change regions.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.storeLow index hi
    change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have storeHigh : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 (j + 3) (.base (.SD .x11 .x28 8)) (by omega) at3 c3)
    · change regions.permits image (s3.getReg .x11 + 8).toNat 8 true = true
      rw [dstHigh]; exact access.storeHigh index hi
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [storeHighOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 (j + 4) (.base (.ADD .x10 .x10 .x6)) (by omega) at4 c4) rfl rfl
  have advanceDst : GuardedRuns regions image s5 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 (j + 5) (.base (.ADD .x11 .x11 .x29)) (by omega) at5 c5) rfl rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLow |>.thenDo storeHigh |>.thenDo advanceSrc
    |>.thenDo advanceDst, ?_, at6⟩

  have dstNext : destination n L (index + 1) = destination n L index + 8 * L := destination_succ n L index
  have nextDst : next.getReg .x11 = word (destination n L (index + 1)) := by
    change s5.getReg .x11 + s5.getReg .x29 = _
    change s.getReg .x11 + s.getReg .x29 = _
    rw [row.dst, row.slot, ← BitVec.ofNat_add, dstNext]
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n L index + 8) then
        BitVec.sshiftRight (s.getMem (word (source n index))) 63
      else if a = word (destination n L index) then s.getMem (word (source n index))
      else s.getMem a := by
    change (s3.setMem (s3.getReg .x11 + 8) (s3.getReg .x28)).getMem a = _
    rw [readMem_writeMem, dstHigh]
    have high : s3.getReg .x28 = BitVec.sshiftRight (s.getMem (word (source n index))) 63 := by
      change BitVec.sshiftRight (s1.getReg .x7) (63 : BitVec 6).toNat = _
      rw [loaded]; rfl
    rw [high]
    change (if a = word (destination n L index + 8) then _ else
      (s2.setMem (s2.getReg .x11 + 0#64) (s2.getReg .x7)).getMem a) = _
    rw [readMem_writeMem, BitVec.add_zero]
    have lowAddr : s2.getReg .x11 = word (destination n L index) := row.dst
    have low : s2.getReg .x7 = s.getMem (word (source n index)) := loaded
    rw [low, lowAddr]
    rfl

  refine ⟨?_, ?_, ?_, nextDst, ?_, ?_, ?_, ?_⟩
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x29 = _; exact row.slot
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · change s.getReg .x15 = _; exact row.endp
  · intro i
    have sep := read_write_separate (L := L) dims hL.2 i.isLt hle
    rw [nextMem, if_neg sep.2, if_neg sep.1, row.inputs]
  · intro i earlier
    by_cases same : i.val = index
    · subst same
      have ne : word (destination n L i.val) ≠ word (destination n L i.val + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne, if_pos rfl]
      exact row.inputs i
    · have lt := destination_lt (n := n) hL.1 (show i.val < index by omega)
      have bound := destination_bound (n := n) (L := L) (i := index) dims hL.2 (by omega)
      unfold MEMORY_BYTES at bound
      have ne1 : word (destination n L i.val) ≠ word (destination n L index + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      have ne2 : word (destination n L i.val) ≠ word (destination n L index) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne1, if_neg ne2, row.lows i (by omega)]
  · intro two i earlier
    subst two
    by_cases same : i.val = index
    · subst same
      rw [nextMem, if_pos rfl, row.inputs i]
    · have lt := destination_lt (n := n) (L := 2) (by omega) (show i.val < index by omega)
      have bound := destination_bound (n := n) (L := 2) (i := index) dims (by omega) (by omega)
      unfold MEMORY_BYTES at bound
      have al := destination_aligned n 2 i.val
      have al2 := destination_aligned n 2 index
      have ne1 : word (destination n 2 i.val + 8) ≠ word (destination n 2 index + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      have ne2 : word (destination n 2 i.val + 8) ≠ word (destination n 2 index) := by
        apply encoded_ne (by omega) (by omega)
        unfold destination at *; omega
      rw [nextMem, if_neg ne1, if_neg ne2, row.highs rfl i (by omega)]

/-- One trip: two halves and the `bltu` back edge. -/
private theorem trip_step {n L t : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n L regions) (dims : n ≤ 64)
    (hL : 1 ≤ L ∧ L ≤ 2) (hpos : 0 < n) (ht : 2 * t < n) (hspan : 2 * t + 1 < span n)
    (pc : s.pc = word 0x1008) (row : Rows n L (2 * t) input s) :
    ∃ next, GuardedRuns regions image s next 13 13 ∧ Rows n L (2 * t + 2) input next ∧
      next.pc = if 2 * t + 2 < n then word 0x1008 else word 0x103c := by
  obtain ⟨middle, firstHalf, rowMid, pcMid⟩ :=
    half_step (j := 2) access dims hL (by omega) rfl rfl rfl rfl rfl rfl (by omega)
      (by rw [pc]) row
  obtain ⟨after, secondHalf, rowEnd, pcEnd⟩ :=
    half_step (j := 8) access dims hL hspan rfl rfl rfl rfl rfl rfl (by omega)
      (by rw [pcMid]) rowMid
  have pcAfter : after.pc = word 0x1038 := pcEnd
  let next := execInstrBr after (.BLTU .x11 .x15 (-48))
  have branch : GuardedRuns regions image after next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image after 14 (.base (.BLTU .x11 .x15 (-48))) (by decide) pcAfter rfl) rfl rfl
  have nextRegs (r : Reg) : next.getReg r = after.getReg r := branch_regs after .x11 .x15 (-48) r
  have nextMem (a : Word) : next.getMem a = after.getMem a := branch_mem after .x11 .x15 (-48) a
  refine ⟨next, firstHalf.thenDo secondHalf |>.thenDo branch, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [nextRegs]; exact rowEnd.stride
    · rw [nextRegs]; exact rowEnd.slot
    · rw [nextRegs]; exact rowEnd.src
    · rw [nextRegs]; exact rowEnd.dst
    · rw [nextRegs]; exact rowEnd.endp
    · intro i; rw [nextMem]; exact rowEnd.inputs i
    · intro i earlier; rw [nextMem]; exact rowEnd.lows i earlier
    · intro two i earlier; rw [nextMem]; exact rowEnd.highs two i earlier
  · have endBound := destination_end (L := L) dims hL hpos
    have spanBound : 2 * t + 2 ≤ n + 1 := by have := span_le hspan; omega
    have hereBound : destination n L (2 * t + 2) < 2 ^ 64 := by
      have := destination_bound (n := n) (L := L) (i := 2 * t + 2) dims hL.2 (by omega)
      unfold MEMORY_BYTES at this; omega
    have afterDst : after.getReg .x11 = word (destination n L (2 * t + 2)) := rowEnd.dst
    have afterEnd : after.getReg .x15 = word (destination n L n) := rowEnd.endp
    have nextPc : next.pc =
        if BitVec.ult (after.getReg .x11) (after.getReg .x15) = true
        then word 0x1008 else word 0x103c := by
      dsimp only [next, execInstrBr]
      by_cases taken : BitVec.ult (after.getReg .x11) (after.getReg .x15) = true
      · rw [if_pos taken, if_pos taken]
        change after.pc + signExtend13 (-48) = _
        rw [pcAfter]; decide
      · rw [if_neg taken, if_neg taken]
        change after.pc + 4 = _
        rw [pcAfter]; decide
    rw [nextPc, afterDst, afterEnd]
    by_cases more : 2 * t + 2 < n
    · have ult : BitVec.ult (word (destination n L (2 * t + 2))) (word (destination n L n)) = true := by
        simp only [BitVec.ult, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hereBound,
          Nat.mod_eq_of_lt endBound, decide_eq_true_eq]
        unfold destination
        have := Nat.mul_lt_mul_of_pos_left more hL.1
        omega
      rw [if_pos ult, if_pos more]
    · have ult : ¬ (BitVec.ult (word (destination n L (2 * t + 2)))
          (word (destination n L n)) = true) := by
        simp only [BitVec.ult, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hereBound,
          Nat.mod_eq_of_lt endBound, decide_eq_true_eq, Nat.not_lt]
        unfold destination
        have := Nat.mul_le_mul_left L (show n ≤ 2 * t + 2 by omega)
        omega
      rw [if_neg ult, if_neg more]

/-- Compose the checked thirteen-instruction trip one pair of coordinates at a time. -/
private theorem copy_trips {n L : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n L regions) (dims : n ≤ 64)
    (hL : 1 ≤ L ∧ L ≤ 2) (hpos : 0 < n) (pc : start.pc = word 0x1008)
    (initial : Rows n L 0 input start) (t : Nat) (ht : t ≤ (n + 1) / 2) :
    ∃ finish, GuardedRuns regions image start finish (13 * t) (13 * t) ∧
      Rows n L (2 * t) input finish ∧
      finish.pc = if 2 * t < n then word 0x1008 else word 0x103c := by
  induction t with
  | zero =>
    exact ⟨start, GuardedRuns.zero _ _ _, by simpa using initial, by rw [pc, if_pos (by omega)]⟩
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    have hlt : 2 * t < n := by omega
    rw [if_pos hlt] at pcMid
    obtain ⟨finish, step, row', pc'⟩ :=
      trip_step access dims hL hpos hlt (by unfold span; omega) pcMid row
    refine ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, ?_, ?_⟩
    · simpa only [Nat.mul_succ] using row'
    · simpa only [Nat.mul_succ] using pc'

private theorem execute_copy {n L fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n L regions) (pos : 0 < n) (dims : n ≤ 64)
    (hL : 1 ≤ L ∧ L ≤ 2)
    (enough : 13 * ((n + 1) / 2) + 5 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n L 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word L) (endReg : s.getReg .x15 = word (destination n L n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n L i.val)) = input i) ∧
      (L = 2 → ∀ i : Fin n, result.state.getMem (word (destination n L i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 13 * ((n + 1) / 2) + 5 := by
  let first := execInstrBr s (.SLLI .x6 .x12 3)
  let start := execInstrBr first (.SLLI .x29 .x14 3)
  have at1 : first.pc = word 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : start.pc = word 0x1008 := by change first.pc + 4 = _; rw [at1]; rfl
  have entry1 : GuardedRuns regions image s first 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have entry2 : GuardedRuns regions image first start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image first 1 (.base (.SLLI .x29 .x14 3)) (by decide) at1 rfl) rfl rfl
  have atZero : Rows n L 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega),
      fun _ _ h => False.elim (by omega)⟩
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x14 <<< 3 = _; rw [slot, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
    · change s.getReg .x15 = _; exact endReg
  obtain ⟨finish, rows, copied, pcEnd⟩ :=
    copy_trips access dims hL pos at2 atZero ((n + 1) / 2) (le_refl _)
  rw [if_neg (by omega)] at pcEnd
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at3 : s1.pc = word 0x1040 := by change finish.pc + 4 = _; rw [pcEnd]; rfl
  have at4 : s2.pc = word 0x1044 := by change s1.pc + 4 = _; rw [at3]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 15 (.base (.ADDI .x5 .x0 1)) (by decide) pcEnd rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 16 (.base (.ADDI .x10 .x0 0)) (by decide) at3 rfl) rfl rfl
  have steps := entry1.thenDo entry2 |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 17 (.base .ECALL) (by decide) at4 rfl)
    rfl rfl (fuel - (13 * ((n + 1) / 2) + 5))
  dsimp only
  rw [show fuel = (1 + 1 + 13 * ((n + 1) / 2) + 1 + 1) + (fuel - (13 * ((n + 1) / 2) + 5) + 1) by omega,
    halted]
  refine ⟨rfl, fun i => copied.lows i ?_, fun two i => copied.highs two i ?_, by dsimp; omega⟩
  · have := span_ge n; unfold span at this; have := i.isLt; omega
  · have := span_ge n; unfold span at this; have := i.isLt; omega

/-- A signed word followed by its arithmetic sign extension decodes to the signed word. -/
private theorem sign_extension_decode (y : BitVec 64) :
    (y.toNat : Int) + 2 ^ 64 * ((BitVec.sshiftRight y 63).toInt) = y.toInt := by
  have h1 := BitVec.toInt_eq_msb_cond y
  have h2 : (BitVec.sshiftRight y 63).toInt = y.toInt >>> (63 : Nat) := by
    rw [BitVec.toInt_sshiftRight]
  have lo := BitVec.le_toInt y
  have hi := BitVec.toInt_lt (x := y)
  rw [h2, Int.shiftRight_eq_div_pow]
  push_cast
  cases hm : y.msb
  · simp [hm] at h1
    omega
  · simp [hm] at h1
    omega

/-- The copy loop for a given output slot width `L` (one or two limbs). -/
theorem run_width {p n W L : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 13 * ((n + 1) / 2) + 5 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 2251799813152769 65536 = L) (hL : 1 ≤ L ∧ L ≤ 2)
    (hs : (n % 2 = 1 ∨ L = 1) → 16 ≤ (S - fixedSpaceBits p n image 2251799813152769 65536) / 8) :
    let result := execute image W (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (some (dimensionRegions p n image S 2251799813152769 65536))
    result.exit = .success ∧ riscvDimensionOutput p n 2251799813152769 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 13 * ((n + 1) / 2) + 5 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n L 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have endBase : (dimensionRegions p n image S 2251799813152769 65536).scratch.1
      = destination n L n := by
    have hcomm : 8 * n * L = 8 * (L * n) := by ring
    simp only [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hl,
      destination, Nat.mul_one]
    omega
  obtain ⟨succeeded, lows, highs, cycles⟩ := execute_copy (riscvDimensionInitial p image basis S 2251799813152769 65536)
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess hn pos hp S hl hL hs) pos (by omega) hL enough
    rfl rfl (congrArg word base) rfl (congrArg word hl) (congrArg word endBase)
    (Starter.initial_firstColumn image basis hn hp S)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entries : (basis i ⟨0, pos⟩).natAbs < 2 ^ 32 := by
    have width : riscvDimensionEntryBits p ≤ 32 := by
      have : 0 < p := by omega
      interval_cases p <;> decide
    exact (input.2 i ⟨0, pos⟩).trans_le (Nat.pow_le_pow_right (by omega) width)
  have range : -(2 : Int) ^ 63 ≤ basis i ⟨0, pos⟩ ∧ basis i ⟨0, pos⟩ < 2 ^ 63 := by
    omega
  have exact := BitVec.toInt_ofInt_eq_self (w := 64) (by decide) range.1 range.2
  have lowAddr : riscvDimensionOutputBase p n + 8 * (i.val * L) = destination n L i.val := by
    rw [base]; unfold destination; rw [Nat.mul_comm i.val L]; omega
  rcases (show L = 1 ∨ L = 2 by omega) with one | two
  · subst one
    simp only [riscvDimensionOutput, hl, decodeSigned, lowAddr, Nat.mul_one, Nat.add_zero]
    rw [show riscvDimensionOutputBase p n + 8 * i.val = destination n 1 i.val by
      have := lowAddr; simpa using this, lows i]
    exact exact
  · subst two
    have highAddr : riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) = destination n 2 i.val + 8 := by
      rw [base]; unfold destination; omega
    have lowAddr' : riscvDimensionOutputBase p n + 8 * (i.val * 2) = destination n 2 i.val := lowAddr
    simp only [riscvDimensionOutput, hl, decodeSigned, lowAddr', highAddr, Nat.add_zero]
    rw [lows i, highs rfl i]
    have wide := sign_extension_decode (BitVec.ofInt 64 (basis i ⟨0, pos⟩))
    rw [wide, exact]

end HermiteSVP.FirstColumnCopy
