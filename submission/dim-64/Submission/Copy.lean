import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- `x6` holds the input row stride in bytes (`a2 * 8`), so neither loop needs a counter: the
sentinel is the end-of-output address the ABI already supplies in `x15`. The entry `beq`
dispatches on the output slot width, comparing it against the input limb count in `a3`, which is
one at every covered precision: one-limb slots take the compact tail loop, two-limb slots the
four-row unrolled loop whose output pointer advances by a constant 64 bytes per trip.

With a row count that is not a multiple of four the last two-limb trip copies up to three extra
"phantom" rows. Their loads read the first words of the output region and, in the worst case, the
first reserved scratch word; their stores land in the forty-eight reserved scratch bytes directly
above the output region. Nothing outside the permitted regions is touched and no real slot is
disturbed. The one-limb loop advances by exactly one slot per iteration and overshoots nothing.
Both paths reach the same final ECALL, a successful HALT. -/
def image : Image := ⟨[
  0x00361313, --  0 slli x6,  a2, 3
  0x06d70463, --  1 beq  a4,  a3, +104     -- pc 0x1004, target ONE at 0x106c
  0x00853383, --  2 ld   x7,  8(a0)        -- LOOP, pc 0x1008
  0x43f3de13, --  3 srai x28, x7, 63
  0x0075b023, --  4 sd   x7,  0(a1)
  0x01c5b423, --  5 sd   x28, 8(a1)
  0x00650533, --  6 add  a0,  a0, x6
  0x00853383, --  7 ld   x7,  8(a0)
  0x43f3de13, --  8 srai x28, x7, 63
  0x0075b823, --  9 sd   x7,  16(a1)
  0x01c5bc23, -- 10 sd   x28, 24(a1)
  0x00650533, -- 11 add  a0,  a0, x6
  0x00853383, -- 12 ld   x7,  8(a0)
  0x43f3de13, -- 13 srai x28, x7, 63
  0x0275b023, -- 14 sd   x7,  32(a1)
  0x03c5b423, -- 15 sd   x28, 40(a1)
  0x00650533, -- 16 add  a0,  a0, x6
  0x00853383, -- 17 ld   x7,  8(a0)
  0x43f3de13, -- 18 srai x28, x7, 63
  0x0275b823, -- 19 sd   x7,  48(a1)
  0x03c5bc23, -- 20 sd   x28, 56(a1)
  0x00650533, -- 21 add  a0,  a0, x6
  0x04058593, -- 22 addi a1,  a1, 64
  0xfaf5e6e3, -- 23 bltu a1,  a5, -84      -- pc 0x105c, target 0x1008
  0x00100293, -- 24 addi t0, zero, 1       -- EXIT, pc 0x1060
  0x00000513, -- 25 addi a0, zero, 0
  0x00000073, -- 26 ecall
  0x00853383, -- 27 ld   x7,  8(a0)        -- ONE, pc 0x106c
  0x0075b023, -- 28 sd   x7,  0(a1)
  0x00650533, -- 29 add  a0,  a0, x6
  0x00858593, -- 30 addi a1,  a1, 8
  0xfef5e8e3, -- 31 bltu a1,  a5, -16      -- pc 0x107c, target 0x106c
  0xfe1ff06f  -- 32 jal  x0,  -32          -- pc 0x1080, target EXIT at 0x1060
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n L row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * (L * row)
private abbrev word := BitVec.ofNat 64

/-- Rows actually visited by the four-row unrolled loop: `n` rounded up to a multiple of four. -/
private def span (n : Nat) : Nat := 4 * ((n + 3) / 4)

private theorem span_le {n i : Nat} (h : i < span n) : i ≤ n + 2 := by unfold span at h; omega

private theorem span_ge (n : Nat) : n ≤ span n := by unfold span; omega

private theorem span_over {n i : Nat} (h : i < span n) (hi : n ≤ i) : n % 4 ≠ 0 := by
  unfold span at h; omega

private theorem address_bounds {n L i j : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i < n)
    (hj : j ≤ n + 2) :
    source n i + 8 ≤ destination n L j ∧ destination n L j + 16 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  have hLj : L * j ≤ 2 * 66 := Nat.mul_le_mul hL (by omega)
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem source_bound {n i : Nat} (dims : n ≤ 64) (hi : i ≤ n + 2) :
    source n i + 8 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims (show i ≤ 66 by omega)
  unfold source MEMORY_BYTES DIMENSION_INPUT_BASE; omega

private theorem source_aligned (n row : Nat) : source n row % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE; omega

private theorem destination_bound {n L i : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i ≤ n + 3) :
    destination n L i + 16 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims dims
  have hLi : L * i ≤ 2 * 67 := Nat.mul_le_mul hL (by omega)
  unfold destination MEMORY_BYTES DIMENSION_INPUT_BASE; omega

private theorem destination_aligned (n L row : Nat) : destination n L row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_lt {n L i j : Nat} (hL : 0 < L) (h : i < j) :
    destination n L i + 8 ≤ destination n L j := by
  have := Nat.mul_lt_mul_of_pos_left h hL
  unfold destination; omega

private theorem destination_gap {n i j : Nat} (h : i < j) :
    destination n 2 i + 16 ≤ destination n 2 j := by
  have := Nat.mul_lt_mul_of_pos_left h (show 0 < 2 by omega)
  unfold destination; omega

private theorem destination_end {n L i : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i ≤ n + 3) :
    destination n L i < 2 ^ 64 := by
  have := destination_bound (n := n) (L := L) (i := i) dims hL hi
  unfold MEMORY_BYTES at this; omega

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

/-! ## Permitted accesses

`Access` collects the addresses of the four-row loop and `AccessOne` those of the one-limb loop.
-/

private structure Access (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < span n, regions.permits image (word (source n i)).toNat 8 false = true
  low : ∀ i < span n, regions.permits image (word (destination n 2 i)).toNat 8 true = true
  high : ∀ i < span n, regions.permits image (word (destination n 2 i + 8)).toNat 8 true = true

private structure AccessOne (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  low : ∀ i < n, regions.permits image (word (destination n 1 i)).toNat 8 true = true

/-- Forty-eight reserved scratch bytes are enough for every two-limb overshoot: the three phantom
rows store at most six words above the output region and the furthest phantom load reads the
first of them. A row count divisible by four overshoots nothing and needs no scratch. -/
private theorem access {p n : Nat} (hn : n ≤ p) (hpos : 0 < n) (hp : p ≤ 64) (S : Nat)
    (hl : outputLimbs p 2251799813152769 65536 = 2)
    (hs : n % 4 ≠ 0 → 48 ≤ (S - fixedSpaceBits p n image 2251799813152769 65536) / 8) :
    Access n (dimensionRegions p n image S 2251799813152769 65536) := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have dims : n ≤ 64 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hle : i ≤ n + 2 := span_le hi
    have haddr : source n i < 2 ^ 64 := by
      have := source_bound (n := n) (i := i) dims hle
      unfold MEMORY_BYTES at this; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    rcases Nat.lt_or_ge i n with hin | hin
    · -- Real rows read the input region.
      have hrow := Nat.mul_lt_mul_of_pos_left hin (show 0 < n by omega)
      have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [inputBytes_eq iw]
        unfold source
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · rcases Nat.lt_or_ge i (n + 2) with near | far
      · -- The first two phantom loads read the output region.
        have hrow : n * i ≤ n * n + n := by
          have : n * i ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
          omega
        have allowed : regionContains (riscvDimensionOutputBase p n,
            outputBytes p n 2251799813152769 65536) (source n i) 8 = true := by
          simp only [regionContains, decide_eq_true_eq]
          rw [outputBase_eq iw, outputBytes_eq hl]
          have hrow' : n * n ≤ n * i := Nat.mul_le_mul_left n hin
          unfold source
          omega
        simp [MemoryRegions.permits, dimensionRegions, allowed]
      · -- The last phantom load reads the first reserved scratch word.
        have hi2 : i = n + 2 := by omega
        have scratch := hs (span_over hi hin)
        have allowed : regionContains (riscvDimensionOutputBase p n +
            outputBytes p n 2251799813152769 65536,
            (S - fixedSpaceBits p n image 2251799813152769 65536) / 8) (source n i) 8 = true := by
          subst hi2
          simp only [regionContains, decide_eq_true_eq]
          rw [outputBase_eq iw, outputBytes_eq hl]
          have : n * (n + 2) = n * n + 2 * n := by ring
          unfold source
          omega
        simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have hle : i ≤ n + 2 := span_le hi
    have haddr : destination n 2 i < 2 ^ 64 := destination_end dims (by omega) (by omega)
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    rcases Nat.lt_or_ge i n with hin | hin
    · have allowed : regionContains (riscvDimensionOutputBase p n,
          outputBytes p n 2251799813152769 65536) (destination n 2 i) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have : 2 * (i + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hin
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have scratch := hs (span_over hi hin)
      have allowed : regionContains (riscvDimensionOutputBase p n +
          outputBytes p n 2251799813152769 65536,
          (S - fixedSpaceBits p n image 2251799813152769 65536) / 8)
          (destination n 2 i) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have hge : 2 * n ≤ 2 * i := Nat.mul_le_mul_left 2 hin
        have hlt : 2 * i ≤ 2 * (n + 2) := Nat.mul_le_mul_left 2 hle
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have hle : i ≤ n + 2 := span_le hi
    have haddr : destination n 2 i + 8 < 2 ^ 64 := by
      have := destination_bound (n := n) (L := 2) (i := i) dims (by omega) (by omega)
      unfold MEMORY_BYTES at this; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    rcases Nat.lt_or_ge i n with hin | hin
    · have allowed : regionContains (riscvDimensionOutputBase p n,
          outputBytes p n 2251799813152769 65536) (destination n 2 i + 8) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have : 2 * (i + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hin
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have scratch := hs (span_over hi hin)
      have allowed : regionContains (riscvDimensionOutputBase p n +
          outputBytes p n 2251799813152769 65536,
          (S - fixedSpaceBits p n image 2251799813152769 65536) / 8)
          (destination n 2 i + 8) 8 = true := by
        simp only [regionContains, decide_eq_true_eq]
        rw [outputBase_eq iw, outputBytes_eq hl]
        have hge : 2 * n ≤ 2 * i := Nat.mul_le_mul_left 2 hin
        have hlt : 2 * i ≤ 2 * (n + 2) := Nat.mul_le_mul_left 2 hle
        unfold destination
        omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- One-limb slots are written exactly once each, so the compact loop stays inside the input and
output regions and needs no scratch at all. -/
private theorem accessOne {p n : Nat} (hn : n ≤ p) (hpos : 0 < n) (hp : p ≤ 64) (S : Nat)
    (hl : outputLimbs p 2251799813152769 65536 = 1) :
    AccessOne n (dimensionRegions p n image S 2251799813152769 65536) := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have dims : n ≤ 64 := by omega
  refine ⟨?_, ?_⟩
  · intro i hi
    have haddr : source n i < 2 ^ 64 := by
      have := source_bound (n := n) (i := i) dims (by omega)
      unfold MEMORY_BYTES at this; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      rw [inputBytes_eq iw]
      unfold source
      omega
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have haddr : destination n 1 i < 2 ^ 64 := destination_end dims (by omega) (by omega)
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    have allowed : regionContains (riscvDimensionOutputBase p n,
        outputBytes p n 2251799813152769 65536) (destination n 1 i) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      rw [outputBase_eq iw, outputBytes_eq hl]
      unfold destination
      omega
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-! ## Machine-state plumbing -/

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

private theorem read_write_separate {n L i j : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i < n)
    (hj : j ≤ n + 2) :
    word (source n i) ≠ word (destination n L j) ∧
      word (source n i) ≠ word (destination n L j + 8) := by
  obtain ⟨h, h64⟩ := address_bounds dims hL hi hj
  unfold MEMORY_BYTES at h64
  exact ⟨encoded_ne (by omega) (by omega) (by omega), encoded_ne (by omega) (by omega) (by omega)⟩

private theorem setPC_getReg (s : State) (v : Word) (r : Reg) :
    (s.setPC v).getReg r = s.getReg r := by
  cases r <;> rfl

private theorem setPC_getMem (s : State) (v : Word) (a : Word) :
    (s.setPC v).getMem a = s.getMem a := rfl

private theorem branch_regs (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLTU rs1 rs2 off)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split <;> exact setPC_getReg ..

private theorem beq_regs (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ rs1 rs2 off)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split <;> exact setPC_getReg ..

private theorem beq_mem (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (a : Word) :
    (execInstrBr s (.BEQ rs1 rs2 off)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]; split <;> rfl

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

/-! ## The four-row unrolled loop -/

/-- Registers and memory between rows of a trip. `index` counts the rows already copied and
`base` the row the output pointer still points at, since `a1` only advances once per trip. -/
private structure Rows (n base index : Nat) (input : Fin n → Word) (s : State) : Prop where
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n 2 base)
  endp : s.getReg .x15 = word (destination n 2 n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, i.val < index → s.getMem (word (destination n 2 i.val)) = input i
  highs : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n 2 i.val + 8)) = BitVec.sshiftRight (input i) 63

/-- One five-instruction row of a trip, at code offset `j` and slot offsets `low`/`high`. -/
private theorem row_step {n base index j : Nat} {low high : BitVec 12} {input : Fin n → Word}
    {s : State} {regions : MemoryRegions} (acc : Access n regions) (dims : n ≤ 64)
    (hi : index < span n)
    (c0 : (image.code[j]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)))
    (c1 : (image.code[j + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)))
    (c2 : (image.code[j + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x7 low)))
    (c3 : (image.code[j + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x28 high)))
    (c4 : (image.code[j + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (hj : j + 4 < 2 ^ 40) (pc : s.pc = word (4096 + 4 * j))
    (hlow : s.getReg .x11 + signExtend12 low = word (destination n 2 index))
    (hhigh : s.getReg .x11 + signExtend12 high = word (destination n 2 index + 8))
    (row : Rows n base index input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ Rows n base (index + 1) input next ∧
      next.pc = word (4096 + 4 * (j + 5)) := by
  have hle : index ≤ n + 2 := span_le hi
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x28 .x7 63)
  let s3 := execInstrBr s2 (.SD .x11 .x7 low)
  let s4 := execInstrBr s3 (.SD .x11 .x28 high)
  let next := execInstrBr s4 (.ADD .x10 .x10 .x6)

  have at1 : s1.pc = word (4096 + 4 * (j + 1)) := by
    change s.pc + 4 = _; rw [pc, pc_step]; congr 1 <;> omega
  have at2 : s2.pc = word (4096 + 4 * (j + 2)) := by
    change s1.pc + 4 = _; rw [at1, pc_step]; congr 1 <;> omega
  have at3 : s3.pc = word (4096 + 4 * (j + 3)) := by
    change s2.pc + 4 = _; rw [at2, pc_step]; congr 1 <;> omega
  have at4 : s4.pc = word (4096 + 4 * (j + 4)) := by
    change s3.pc + 4 = _; rw [at3, pc_step]; congr 1 <;> omega
  have at5 : next.pc = word (4096 + 4 * (j + 5)) := by
    change s4.pc + 4 = _; rw [at4, pc_step]; congr 1 <;> omega

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have inMemory := destination_bound (n := n) (L := 2) (i := index) dims (by omega) (by omega)
  have inMem64 : destination n 2 index + 16 ≤ 2 ^ 64 := by unfold MEMORY_BYTES at inMemory; omega
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; exact access_word (source_bound dims hle) (source_aligned n index)
  have lowAddr : s2.getReg .x11 + signExtend12 low = word (destination n 2 index) := hlow
  have highAddr : s3.getReg .x11 + signExtend12 high = word (destination n 2 index + 8) := hhigh
  have storeLowOK : accessValid (s2.getReg .x11 + signExtend12 low) 8 = true := by
    rw [lowAddr]; exact access_word (by unfold MEMORY_BYTES; omega) (destination_aligned _ _ _)
  have storeHighOK : accessValid (s3.getReg .x11 + signExtend12 high) 8 = true := by
    rw [highAddr]
    apply access_word (by unfold MEMORY_BYTES; omega)
    have := destination_aligned n 2 index
    omega
  have loaded : s1.getReg .x7 = s.getMem (word (source n index)) := by
    change s.getMem (s.getReg .x10 + signExtend12 8) = _
    rw [show signExtend12 (8 : BitVec 12) = (8 : BitVec 64) from rfl, srcWord]

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s j (.base (.LD .x7 .x10 8)) (by omega) pc c0)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact acc.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 (j + 1) (.base (.SRAI .x28 .x7 63)) (by omega) at1 c1) rfl rfl
  have storeLow : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s2 (j + 2) (.base (.SD .x11 .x7 low)) (by omega) at2 c2)
    · change regions.permits image (s2.getReg .x11 + signExtend12 low).toNat 8 true = true
      rw [lowAddr]; exact acc.low index hi
    change (if accessValid (s2.getReg .x11 + signExtend12 low) 8 then some s3 else none) = _
    rw [storeLowOK]; rfl
  have storeHigh : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s3 (j + 3) (.base (.SD .x11 .x28 high)) (by omega) at3 c3)
    · change regions.permits image (s3.getReg .x11 + signExtend12 high).toNat 8 true = true
      rw [highAddr]; exact acc.high index hi
    change (if accessValid (s3.getReg .x11 + signExtend12 high) 8 then some s4 else none) = _
    rw [storeHighOK]; rfl
  have advance : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 (j + 4) (.base (.ADD .x10 .x10 .x6)) (by omega) at4 c4) rfl rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLow |>.thenDo storeHigh |>.thenDo advance,
    ?_, at5⟩

  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n 2 index + 8) then
        BitVec.sshiftRight (s.getMem (word (source n index))) 63
      else if a = word (destination n 2 index) then s.getMem (word (source n index))
      else s.getMem a := by
    change (s3.setMem (s3.getReg .x11 + signExtend12 high) (s3.getReg .x28)).getMem a = _
    rw [readMem_writeMem, highAddr]
    have hsign : s3.getReg .x28 = BitVec.sshiftRight (s.getMem (word (source n index))) 63 := by
      change BitVec.sshiftRight (s1.getReg .x7) (63 : BitVec 6).toNat = _
      rw [loaded]; rfl
    rw [hsign]
    change (if a = word (destination n 2 index + 8) then _ else
      (s2.setMem (s2.getReg .x11 + signExtend12 low) (s2.getReg .x7)).getMem a) = _
    rw [readMem_writeMem, lowAddr, show s2.getReg .x7 = s.getMem (word (source n index)) from loaded]
    rfl

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x15 = _; exact row.endp
  · intro i
    have sep := read_write_separate (L := 2) dims (by omega) i.isLt hle
    rw [nextMem, if_neg sep.2, if_neg sep.1, row.inputs]
  · intro i earlier
    by_cases same : i.val = index
    · subst same
      have ne : word (destination n 2 i.val) ≠ word (destination n 2 i.val + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne, if_pos rfl]
      exact row.inputs i
    · have lt := destination_gap (n := n) (show i.val < index by omega)
      have ne1 : word (destination n 2 i.val) ≠ word (destination n 2 index + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      have ne2 : word (destination n 2 i.val) ≠ word (destination n 2 index) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne1, if_neg ne2, row.lows i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst same
      rw [nextMem, if_pos rfl, row.inputs i]
    · have lt := destination_gap (n := n) (show i.val < index by omega)
      have al := destination_aligned n 2 i.val
      have al2 := destination_aligned n 2 index
      have ne1 : word (destination n 2 i.val + 8) ≠ word (destination n 2 index + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      have ne2 : word (destination n 2 i.val + 8) ≠ word (destination n 2 index) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne1, if_neg ne2, row.highs i (by omega)]

/-- One trip: four rows, the constant output-pointer bump and the `bltu` back edge. -/
private theorem trip_step {n t : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (acc : Access n regions) (dims : n ≤ 64) (hpos : 0 < n)
    (ht : 4 * t < n) (pc : s.pc = word 0x1008) (row : Rows n (4 * t) (4 * t) input s) :
    ∃ next, GuardedRuns regions image s next 22 22 ∧ Rows n (4 * t + 4) (4 * t + 4) input next ∧
      next.pc = if 4 * t + 4 < n then word 0x1008 else word 0x1060 := by
  have hspan : 4 * t + 3 < span n := by unfold span; omega
  have hd : ∀ r : Nat, r ≤ 4 → destination n 2 (4 * t + r) = destination n 2 (4 * t) + 16 * r := by
    intro r _
    unfold destination
    have : 2 * (4 * t + r) = 2 * (4 * t) + 2 * r := by ring
    omega
  have step : ∀ (r j after : Nat) (low high : BitVec 12) (u : State),
      r < 4 → j = 2 + 5 * r → after = 4 * t + r + 1 →
      (image.code[j]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)) →
      (image.code[j + 1]?).bind decodeInstruction = some (.base (.SRAI .x28 .x7 63)) →
      (image.code[j + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x7 low)) →
      (image.code[j + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x28 high)) →
      (image.code[j + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) →
      signExtend12 low = word (16 * r) → signExtend12 high = word (16 * r + 8) →
      u.pc = word (4096 + 4 * j) → Rows n (4 * t) (4 * t + r) input u →
      ∃ v, GuardedRuns regions image u v 5 5 ∧ Rows n (4 * t) after input v ∧
        v.pc = word (4096 + 4 * (j + 5)) := by
    intro r j after low high u hr hjr hafter c0 c1 c2 c3 c4 hlo hhi upc urow
    subst hafter
    refine row_step acc dims (by omega) c0 c1 c2 c3 c4 (by omega) upc ?_ ?_ urow
    · rw [urow.dst, hlo, ← BitVec.ofNat_add, hd r (by omega)]
    · rw [urow.dst, hhi, ← BitVec.ofNat_add, hd r (by omega)]
      apply congrArg word
      omega
  obtain ⟨u1, run1, row1, pc1⟩ :=
    step 0 2 (4 * t + 1) 0 8 s (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by rw [pc]) (by simpa using row)
  obtain ⟨u2, run2, row2, pc2⟩ :=
    step 1 7 (4 * t + 2) 16 24 u1 (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by rw [pc1]) row1
  obtain ⟨u3, run3, row3, pc3⟩ :=
    step 2 12 (4 * t + 3) 32 40 u2 (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by rw [pc2]) row2
  obtain ⟨u4, run4, row4, pc4⟩ :=
    step 3 17 (4 * t + 4) 48 56 u3 (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by rw [pc3]) row3
  -- `a1` advances a constant sixty-four bytes, then the back edge is tested.
  let u5 := execInstrBr u4 (.ADDI .x11 .x11 64)
  have at5 : u5.pc = word 0x105c := by change u4.pc + 4 = _; rw [pc4]; rfl
  have bump : GuardedRuns regions image u4 u5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u4 22 (.base (.ADDI .x11 .x11 64)) (by decide) pc4 rfl) rfl rfl
  let next := execInstrBr u5 (.BLTU .x11 .x15 (-84))
  have branch : GuardedRuns regions image u5 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u5 23 (.base (.BLTU .x11 .x15 (-84))) (by decide) at5 rfl) rfl rfl
  have nextRegs (r : Reg) : next.getReg r = u5.getReg r := branch_regs u5 .x11 .x15 (-84) r
  have nextMem (a : Word) : next.getMem a = u5.getMem a := branch_mem u5 .x11 .x15 (-84) a
  have bumpDst : u5.getReg .x11 = word (destination n 2 (4 * t + 4)) := by
    change u4.getReg .x11 + signExtend12 64 = _
    rw [row4.dst, show signExtend12 (64 : BitVec 12) = word 64 from by decide,
      ← BitVec.ofNat_add, hd 4 (by omega)]
  have bumpStride : u5.getReg .x6 = word (8 * n) := row4.stride
  have bumpSrc : u5.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (4 * t + 4))) := row4.src
  have bumpEnd : u5.getReg .x15 = word (destination n 2 n) := row4.endp
  have bumpMem (a : Word) : u5.getMem a = u4.getMem a := rfl
  refine ⟨next, run1.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo bump |>.thenDo branch,
    ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [nextRegs]; exact bumpStride
    · rw [nextRegs]; exact bumpSrc
    · rw [nextRegs, bumpDst]
    · rw [nextRegs]; exact bumpEnd
    · intro i; rw [nextMem, bumpMem]; exact row4.inputs i
    · intro i earlier; rw [nextMem, bumpMem]; exact row4.lows i earlier
    · intro i earlier; rw [nextMem, bumpMem]; exact row4.highs i earlier
  · have hereBound : destination n 2 (4 * t + 4) < 2 ^ 64 :=
      destination_end dims (by omega) (by omega)
    have endBound : destination n 2 n < 2 ^ 64 := destination_end dims (by omega) (by omega)
    have atEnd : u5.getReg .x15 = word (destination n 2 n) := bumpEnd
    have nextPc : next.pc =
        if BitVec.ult (u5.getReg .x11) (u5.getReg .x15) = true
        then word 0x1008 else word 0x1060 := by
      dsimp only [next, execInstrBr]
      by_cases taken : BitVec.ult (u5.getReg .x11) (u5.getReg .x15) = true
      · rw [if_pos taken, if_pos taken]
        change u5.pc + signExtend13 (-84) = _
        rw [at5]; decide
      · rw [if_neg taken, if_neg taken]
        change u5.pc + 4 = _
        rw [at5]; decide
    rw [nextPc, bumpDst, atEnd]
    by_cases more : 4 * t + 4 < n
    · have ult : BitVec.ult (word (destination n 2 (4 * t + 4))) (word (destination n 2 n)) = true := by
        simp only [BitVec.ult, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hereBound,
          Nat.mod_eq_of_lt endBound, decide_eq_true_eq]
        have : 2 * (4 * t + 4) < 2 * n := by omega
        unfold destination
        omega
      rw [if_pos ult, if_pos more]
    · have ult : ¬ (BitVec.ult (word (destination n 2 (4 * t + 4)))
          (word (destination n 2 n)) = true) := by
        simp only [BitVec.ult, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hereBound,
          Nat.mod_eq_of_lt endBound, decide_eq_true_eq, Nat.not_lt]
        have : 2 * n ≤ 2 * (4 * t + 4) := by omega
        unfold destination
        omega
      rw [if_neg ult, if_neg more]

/-- Compose the checked twenty-two-instruction trip four rows at a time. -/
private theorem copy_trips {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (acc : Access n regions) (dims : n ≤ 64) (hpos : 0 < n)
    (pc : start.pc = word 0x1008) (initial : Rows n 0 0 input start) (t : Nat)
    (ht : t ≤ (n + 3) / 4) :
    ∃ finish, GuardedRuns regions image start finish (22 * t) (22 * t) ∧
      Rows n (4 * t) (4 * t) input finish ∧
      finish.pc = if 4 * t < n then word 0x1008 else word 0x1060 := by
  induction t with
  | zero =>
    exact ⟨start, GuardedRuns.zero _ _ _, by simpa using initial, by rw [pc, if_pos (by omega)]⟩
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    have hlt : 4 * t < n := by omega
    rw [if_pos hlt] at pcMid
    obtain ⟨finish, step, row', pc'⟩ := trip_step acc dims hpos hlt pcMid row
    refine ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, ?_, ?_⟩
    · simpa only [Nat.mul_succ] using row'
    · simpa only [Nat.mul_succ] using pc'

/-! ## The one-limb loop -/

private structure RowsOne (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n 1 index)
  endp : s.getReg .x15 = word (destination n 1 n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, i.val < index → s.getMem (word (destination n 1 i.val)) = input i

/-- One five-instruction iteration of the compact loop, including its back edge. -/
private theorem one_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (acc : AccessOne n regions) (dims : n ≤ 64) (hi : index < n)
    (pc : s.pc = word 0x106c) (row : RowsOne n index input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ RowsOne n (index + 1) input next ∧
      next.pc = if index + 1 < n then word 0x106c else word 0x1080 := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let next := execInstrBr s4 (.BLTU .x11 .x15 (-16))

  have at1 : s1.pc = word 0x1070 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = word 0x1074 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = word 0x1078 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = word 0x107c := by change s3.pc + 4 = _; rw [at3]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have inMemory := destination_bound (n := n) (L := 1) (i := index) dims (by omega) (by omega)
  have inMem64 : destination n 1 index + 16 ≤ 2 ^ 64 := by unfold MEMORY_BYTES at inMemory; omega
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; exact access_word (source_bound dims (by omega)) (source_aligned n index)
  have lowAddr : s1.getReg .x11 = word (destination n 1 index) := row.dst
  have storeOK : accessValid (s1.getReg .x11 + 0#64) 8 = true := by
    rw [BitVec.add_zero, lowAddr]
    exact access_word (by unfold MEMORY_BYTES; omega) (destination_aligned _ _ _)
  have loaded : s1.getReg .x7 = s.getMem (word (source n index)) := by
    change s.getMem (s.getReg .x10 + signExtend12 8) = _
    rw [show signExtend12 (8 : BitVec 12) = (8 : BitVec 64) from rfl, srcWord]

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 27 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact acc.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s1 28 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, lowAddr]; exact acc.low index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [storeOK]; rfl
  have advanceSrc : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 29 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 30 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have branch : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 31 (.base (.BLTU .x11 .x15 (-16))) (by decide) at4 rfl) rfl rfl
  have nextRegs (r : Reg) : next.getReg r = s4.getReg r := branch_regs s4 .x11 .x15 (-16) r
  have nextMem (a : Word) : next.getMem a = s4.getMem a := branch_mem s4 .x11 .x15 (-16) a
  have memAfter (a : Word) : s4.getMem a =
      if a = word (destination n 1 index) then s.getMem (word (source n index))
      else s.getMem a := by
    change (s1.setMem (s1.getReg .x11 + 0#64) (s1.getReg .x7)).getMem a = _
    rw [readMem_writeMem, BitVec.add_zero, lowAddr, loaded]
    rfl
  have dstAfter : s4.getReg .x11 = word (destination n 1 (index + 1)) := by
    change s3.getReg .x11 + signExtend12 8 = _
    rw [show s3.getReg .x11 = word (destination n 1 index) from row.dst,
      show signExtend12 (8 : BitVec 12) = word 8 from by decide, ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination
    omega
  have srcAfter : s4.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 1))) := by
    change s2.getReg .x10 + s2.getReg .x6 = _
    rw [show s2.getReg .x10 = s.getReg .x10 from rfl, show s2.getReg .x6 = s.getReg .x6 from rfl,
      row.src, row.stride, ← BitVec.ofNat_add]
    apply congrArg word
    ring
  have strideAfter : s4.getReg .x6 = word (8 * n) := row.stride
  have endAfter : s4.getReg .x15 = word (destination n 1 n) := row.endp
  refine ⟨next, load.thenDo store |>.thenDo advanceSrc |>.thenDo advanceDst |>.thenDo branch,
    ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [nextRegs]; exact strideAfter
    · rw [nextRegs]; exact srcAfter
    · rw [nextRegs]; exact dstAfter
    · rw [nextRegs]; exact endAfter
    · intro i
      have sep := read_write_separate (L := 1) dims (by omega) i.isLt (show index ≤ n + 2 by omega)
      rw [nextMem, memAfter, if_neg sep.1, row.inputs]
    · intro i earlier
      by_cases same : i.val = index
      · subst same
        rw [nextMem, memAfter, if_pos rfl]
        exact row.inputs i
      · have lt := destination_lt (n := n) (L := 1) (by omega) (show i.val < index by omega)
        have bound := destination_bound (n := n) (L := 1) (i := index) dims (by omega) (by omega)
        unfold MEMORY_BYTES at bound
        have ne : word (destination n 1 i.val) ≠ word (destination n 1 index) :=
          encoded_ne (by omega) (by omega) (by omega)
        rw [nextMem, memAfter, if_neg ne]
        exact row.lows i (by omega)
  · have hereBound : destination n 1 (index + 1) < 2 ^ 64 :=
      destination_end dims (by omega) (by omega)
    have endBound : destination n 1 n < 2 ^ 64 := destination_end dims (by omega) (by omega)
    have nextPc : next.pc =
        if BitVec.ult (s4.getReg .x11) (s4.getReg .x15) = true
        then word 0x106c else word 0x1080 := by
      dsimp only [next, execInstrBr]
      by_cases taken : BitVec.ult (s4.getReg .x11) (s4.getReg .x15) = true
      · rw [if_pos taken, if_pos taken]
        change s4.pc + signExtend13 (-16) = _
        rw [at4]; decide
      · rw [if_neg taken, if_neg taken]
        change s4.pc + 4 = _
        rw [at4]; decide
    rw [nextPc, dstAfter, endAfter]
    by_cases more : index + 1 < n
    · have ult : BitVec.ult (word (destination n 1 (index + 1))) (word (destination n 1 n)) = true := by
        simp only [BitVec.ult, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hereBound,
          Nat.mod_eq_of_lt endBound, decide_eq_true_eq]
        unfold destination
        omega
      rw [if_pos ult, if_pos more]
    · have ult : ¬ (BitVec.ult (word (destination n 1 (index + 1)))
          (word (destination n 1 n)) = true) := by
        simp only [BitVec.ult, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hereBound,
          Nat.mod_eq_of_lt endBound, decide_eq_true_eq, Nat.not_lt]
        unfold destination
        omega
      rw [if_neg ult, if_neg more]

private theorem copy_ones {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (acc : AccessOne n regions) (dims : n ≤ 64) (hpos : 0 < n)
    (pc : start.pc = word 0x106c) (initial : RowsOne n 0 input start) (t : Nat) (ht : t ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (5 * t) (5 * t) ∧
      RowsOne n t input finish ∧
      finish.pc = if t < n then word 0x106c else word 0x1080 := by
  induction t with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial, by rw [pc, if_pos (by omega)]⟩
  | succ t ih =>
    obtain ⟨middle, previous, row, pcMid⟩ := ih (by omega)
    have hlt : t < n := by omega
    rw [if_pos hlt] at pcMid
    obtain ⟨finish, step, row', pc'⟩ := one_step acc dims hlt pcMid row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row', pc'⟩

/-! ## Whole runs -/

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

private theorem execute_two {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : Access n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 22 * ((n + 3) / 4) + 5 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 2 0)) (count : s.getReg .x12 = word n)
    (limbs : s.getReg .x13 = word 1) (slot : s.getReg .x14 = word 2)
    (endReg : s.getReg .x15 = word (destination n 2 n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 2 i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 22 * ((n + 3) / 4) + 5 := by
  let first := execInstrBr s (.SLLI .x6 .x12 3)
  let start := execInstrBr first (.BEQ .x14 .x13 104)
  have at1 : first.pc = word 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have firstSlot : first.getReg .x14 = word 2 := slot
  have firstLimbs : first.getReg .x13 = word 1 := limbs
  have at2 : start.pc = word 0x1008 := by
    dsimp only [start, execInstrBr]
    rw [if_neg (show ¬((first.getReg .x14 == first.getReg .x13) = true) by
      rw [firstSlot, firstLimbs]; decide)]
    change first.pc + 4 = _
    rw [at1]; rfl
  have entry1 : GuardedRuns regions image s first 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have entry2 : GuardedRuns regions image first start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image first 1 (.base (.BEQ .x14 .x13 104)) (by decide) at1 rfl) rfl rfl
  have startRegs (r : Reg) : start.getReg r = first.getReg r := beq_regs ..
  have startMem (a : Word) : start.getMem a = first.getMem a := beq_mem ..
  have atZero : Rows n 0 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega)⟩
    · rw [startRegs]
      change s.getReg .x12 <<< 3 = _
      rw [count, stride_shift]
    · rw [startRegs]
      change s.getReg .x10 = word _
      simpa using src
    · rw [startRegs]; exact dst
    · rw [startRegs]; exact endReg
    · intro i
      rw [startMem]
      exact inputs i
  obtain ⟨finish, rows, copied, pcEnd⟩ :=
    copy_trips acc dims pos at2 atZero ((n + 3) / 4) (le_refl _)
  rw [if_neg (by omega)] at pcEnd
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at3 : s1.pc = word 0x1064 := by change finish.pc + 4 = _; rw [pcEnd]; rfl
  have at4 : s2.pc = word 0x1068 := by change s1.pc + 4 = _; rw [at3]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 24 (.base (.ADDI .x5 .x0 1)) (by decide) pcEnd rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 25 (.base (.ADDI .x10 .x0 0)) (by decide) at3 rfl) rfl rfl
  have steps := entry1.thenDo entry2 |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 26 (.base .ECALL) (by decide) at4 rfl)
    rfl rfl (fuel - (22 * ((n + 3) / 4) + 5))
  dsimp only
  rw [show fuel = (1 + 1 + 22 * ((n + 3) / 4) + 1 + 1) + (fuel - (22 * ((n + 3) / 4) + 5) + 1) by
    omega, halted]
  refine ⟨rfl, fun i => copied.lows i ?_, fun i => copied.highs i ?_, by dsimp; omega⟩
  · have := i.isLt; omega
  · have := i.isLt; omega

private theorem execute_one {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (acc : AccessOne n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 5 * n + 6 ≤ fuel)
    (pc : s.pc = word 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 1 0)) (count : s.getReg .x12 = word n)
    (limbs : s.getReg .x13 = word 1) (slot : s.getReg .x14 = word 1)
    (endReg : s.getReg .x15 = word (destination n 1 n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n 1 i.val)) = input i) ∧
      result.cycles = 5 * n + 6 := by
  let first := execInstrBr s (.SLLI .x6 .x12 3)
  let start := execInstrBr first (.BEQ .x14 .x13 104)
  have at1 : first.pc = word 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have firstSlot : first.getReg .x14 = word 1 := slot
  have firstLimbs : first.getReg .x13 = word 1 := limbs
  have at2 : start.pc = word 0x106c := by
    dsimp only [start, execInstrBr]
    rw [if_pos (show (first.getReg .x14 == first.getReg .x13) = true by
      rw [firstSlot, firstLimbs]; decide)]
    change first.pc + signExtend13 104 = _
    rw [at1]; decide
  have entry1 : GuardedRuns regions image s first 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have entry2 : GuardedRuns regions image first start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image first 1 (.base (.BEQ .x14 .x13 104)) (by decide) at1 rfl) rfl rfl
  have startRegs (r : Reg) : start.getReg r = first.getReg r := beq_regs ..
  have startMem (a : Word) : start.getMem a = first.getMem a := beq_mem ..
  have atZero : RowsOne n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega)⟩
    · rw [startRegs]
      change s.getReg .x12 <<< 3 = _
      rw [count, stride_shift]
    · rw [startRegs]
      change s.getReg .x10 = word _
      simpa using src
    · rw [startRegs]; exact dst
    · rw [startRegs]; exact endReg
    · intro i
      rw [startMem]
      exact inputs i
  obtain ⟨loopEnd, loop, copied, pcLoop⟩ := copy_ones acc dims pos at2 atZero n (le_refl _)
  rw [if_neg (by omega)] at pcLoop
  let j0 := execInstrBr loopEnd (.JAL .x0 (-32))
  have atJ : j0.pc = word 0x1060 := by
    change loopEnd.pc + signExtend21 (-32) = _
    rw [pcLoop]; decide
  have jump : GuardedRuns regions image loopEnd j0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image loopEnd 32 (.base (.JAL .x0 (-32))) (by decide) pcLoop rfl) rfl rfl
  have jumpRegs (r : Reg) : j0.getReg r = loopEnd.getReg r := by
    change (loopEnd.setPC _).getReg r = _; exact setPC_getReg ..
  have jumpMem (a : Word) : j0.getMem a = loopEnd.getMem a := by
    change (loopEnd.setPC _).getMem a = _; exact setPC_getMem ..
  let s1 := execInstrBr j0 (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at3 : s1.pc = word 0x1064 := by change j0.pc + 4 = _; rw [atJ]; rfl
  have at4 : s2.pc = word 0x1068 := by change s1.pc + 4 = _; rw [at3]; rfl
  have setHalt : GuardedRuns regions image j0 s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image j0 24 (.base (.ADDI .x5 .x0 1)) (by decide) atJ rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 25 (.base (.ADDI .x10 .x0 0)) (by decide) at3 rfl) rfl rfl
  have steps := entry1.thenDo entry2 |>.thenDo loop |>.thenDo jump |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 26 (.base .ECALL) (by decide) at4 rfl)
    rfl rfl (fuel - (5 * n + 6))
  dsimp only
  rw [show fuel = (1 + 1 + 5 * n + 1 + 1 + 1) + (fuel - (5 * n + 6) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.lows i i.isLt, by dsimp; omega⟩

/-- The two-limb copy loop. -/
theorem run_two {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 22 * ((n + 3) / 4) + 5 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 2251799813152769 65536 = 2)
    (hs : n % 4 ≠ 0 → 48 ≤ (S - fixedSpaceBits p n image 2251799813152769 65536) / 8) :
    let result := execute image W (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (some (dimensionRegions p n image S 2251799813152769 65536))
    result.exit = .success ∧ riscvDimensionOutput p n 2251799813152769 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 22 * ((n + 3) / 4) + 5 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 2 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have endBase : (dimensionRegions p n image S 2251799813152769 65536).scratch.1
      = destination n 2 n := by
    have hcomm : 8 * n * 2 = 8 * (2 * n) := by ring
    simp only [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hl,
      destination, Nat.mul_one]
    omega
  obtain ⟨succeeded, lows, highs, cycles⟩ :=
    execute_two (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (access hn pos hp S hl hs) pos (by omega)
      enough rfl rfl (congrArg word base) rfl (congrArg word iw) (congrArg word hl)
      (congrArg word endBase) (Starter.initial_firstColumn image basis hn hp S)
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
  have lowAddr : riscvDimensionOutputBase p n + 8 * (i.val * 2) = destination n 2 i.val := by
    rw [base]; unfold destination; omega
  have highAddr : riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) = destination n 2 i.val + 8 := by
    rw [base]; unfold destination; omega
  simp only [riscvDimensionOutput, hl, decodeSigned, lowAddr, highAddr, Nat.add_zero]
  rw [lows i, highs i]
  have wide := sign_extension_decode (BitVec.ofInt 64 (basis i ⟨0, pos⟩))
  rw [wide, exact]

/-- The one-limb copy loop. -/
theorem run_one {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 5 * n + 6 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 2251799813152769 65536 = 1) :
    let result := execute image W (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (some (dimensionRegions p n image S 2251799813152769 65536))
    result.exit = .success ∧ riscvDimensionOutput p n 2251799813152769 65536 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 5 * n + 6 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 1 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have endBase : (dimensionRegions p n image S 2251799813152769 65536).scratch.1
      = destination n 1 n := by
    have hcomm : 8 * n * 1 = 8 * (1 * n) := by ring
    simp only [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hl,
      destination, Nat.mul_one]
    omega
  obtain ⟨succeeded, lows, cycles⟩ :=
    execute_one (riscvDimensionInitial p image basis S 2251799813152769 65536)
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (accessOne hn pos hp S hl) pos (by omega)
      enough rfl rfl (congrArg word base) rfl (congrArg word iw) (congrArg word hl)
      (congrArg word endBase) (Starter.initial_firstColumn image basis hn hp S)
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
  have lowAddr : riscvDimensionOutputBase p n + 8 * i.val = destination n 1 i.val := by
    rw [base]; unfold destination; omega
  simp only [riscvDimensionOutput, hl, decodeSigned, Nat.mul_one, Nat.add_zero]
  rw [show riscvDimensionOutputBase p n + 8 * i.val = destination n 1 i.val from lowAddr, lows i]
  exact exact

end HermiteSVP.FirstColumnCopy
