import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 1000000

/-- Copy each signed input word and sign-extend it into its two-word output slot,
processing two coordinates per loop iteration. A parity prologue copies one leading
coordinate when the dimension is odd; a one-time entry check skips the unrolled body
entirely when no full pair remains (dimension 1). The body terminates when the output
pointer reaches the precomputed end address `a1 + 16*k`. -/
def image : Image := ⟨[
  0x00361313, -- 0  slli x6, a2, 3        (x6 = 8*k input row stride)
  0x00461E93, -- 1  slli x29, a2, 4       (x29 = 16*k)
  0x01D58E33, -- 2  add  x28, a1, x29     (x28 = output end = a1 + 16*k)
  0x00167F13, -- 3  andi x30, a2, 1       (x30 = k & 1)
  0x000F0E63, -- 4  beq  x30, x0, +28     (even: skip head, go to entry check)
  0x00853383, -- 5  ld   x7, 8(a0)        head: copy coordinate 0
  0x0075b023, -- 6  sd   x7, 0(a1)
  0x43f3d393, -- 7  srai x7, x7, 63
  0x0075b423, -- 8  sd   x7, 8(a1)
  0x00650533, -- 9  add  a0, a0, x6
  0x01058593, -- 10 addi a1, a1, 16
  0x03C58A63, -- 11 beq  a1, x28, +52     entry check: no pair left -> done
  0x00853383, -- 12 ld   x7, 8(a0)        loop body: two coordinates per iteration
  0x00650533, -- 13 add  a0, a0, x6        (load both before storing: no store/load hazard)
  0x00853E83, -- 14 ld   x29, 8(a0)
  0x00650533, -- 15 add  a0, a0, x6
  0x0075b023, -- 16 sd   x7, 0(a1)
  0x43f3d393, -- 17 srai x7, x7, 63
  0x0075b423, -- 18 sd   x7, 8(a1)
  0x01D5B823, -- 19 sd   x29, 16(a1)
  0x43FEDE93, -- 20 srai x29, x29, 63
  0x01D5BC23, -- 21 sd   x29, 24(a1)
  0x02058593, -- 22 addi a1, a1, 32
  0xFDC59AE3, -- 23 bne  a1, x28, -44     continue while pointer < end
  0x00100293, -- 24 addi t0, zero, 1
  0x00000513, -- 25 addi a0, zero, 0
  0x00000073  -- 26 ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 16 * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n i j : Nat} (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 16 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  storeHigh : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hn : n ≤ p) (hp : p ≤ 64) (hp1 : 1 ≤ p) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 68719476736 1) := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 68719476736 1 = 2 := by interval_cases p <;> decide
  constructor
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
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 68719476736 1)
        (destination n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 68719476736 1)
        (destination n i + 8) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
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

private theorem read_write_separate {n i j : Nat} (dims : n ≤ 64) (hi : i < n) (hj : j < n)
    (limb : Nat) (hl : limb < 2) :
    word (source n i) ≠ word (destination n j + 8 * limb) := by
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

private theorem span_shift (n : Nat) : word n <<< 4 = word (16 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 16 = word (16 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem destination_lt {n j : Nat} (dims : n ≤ 64) (hj : j ≤ n) :
    destination n j < 2 ^ 64 := by
  have hsq : n * n ≤ 64 * 64 := Nat.mul_le_mul dims dims
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_word_ne {n a b : Nat} (dims : n ≤ 64) (ha : a ≤ n) (hb : b ≤ n)
    (hab : a ≠ b) : word (destination n a) ≠ word (destination n b) := by
  apply encoded_ne (destination_lt dims ha) (destination_lt dims hb)
  unfold destination; omega

/-- Loop invariant, taken at the loop-body entry (pc 0x1030) while coordinates
remain, otherwise at the success tail (pc 0x1060). `index` counts coordinates copied. -/
private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1030 else 0x1060
  stride : s.getReg .x6 = word (8 * n)
  aend : s.getReg .x28 = word (destination n n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n index)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i
  outputHigh : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63

/-- State at the one-time entry check (pc 0x102c), before the unrolled body. -/
private structure PreCheck (n base : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = 0x102c
  stride : s.getReg .x6 = word (8 * n)
  aend : s.getReg .x28 = word (destination n n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * base))
  dst : s.getReg .x11 = word (destination n base)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < base → s.getMem (word (destination n i.val)) = input i
  outputHigh : ∀ i : Fin n, i.val < base → s.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63

/-- The entry check `beq a1, x28, done` turns a `PreCheck` into the loop invariant. -/
private theorem check_step {n base : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 64) (hb : base ≤ n) (pre : PreCheck n base input s) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ AtRow n base input t := by
  let next := execInstrBr s (.BEQ .x11 .x28 52)
  have branch : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 11 (.base (.BEQ .x11 .x28 52)) (by decide) pre.pc rfl) rfl rfl
  refine ⟨next, branch, ?_⟩
  have nextPC : next.pc = if base < n then 0x1030 else 0x1060 := by
    by_cases more : base < n
    · have ne : s.getReg .x11 ≠ s.getReg .x28 := by
        rw [pre.dst, pre.aend]; exact destination_word_ne dims hb (le_refl n) (by omega)
      simp [next, execInstrBr, ne, more, MachineState.setPC, pre.pc]
    · have eqn : base = n := by omega
      have heq : s.getReg .x11 = s.getReg .x28 := by rw [pre.dst, pre.aend, eqn]
      simp [next, execInstrBr, heq, more, MachineState.setPC, pre.pc, signExtend13]
  have nextRegs (r : Reg) : next.getReg r = s.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = s.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp
  exact ⟨nextPC, by rw [nextRegs]; exact pre.stride, by rw [nextRegs]; exact pre.aend,
    by rw [nextRegs]; exact pre.src, by rw [nextRegs]; exact pre.dst,
    fun i => by rw [nextMem]; exact pre.inputs i,
    fun i h => by rw [nextMem]; exact pre.outputs i h,
    fun i h => by rw [nextMem]; exact pre.outputHigh i h⟩
/-- Load phase: read both coordinates (into x7, x29) and advance the source pointer twice. -/
private theorem pair_a {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (h2 : index + 2 ≤ n) (row : AtRow n index input s) :
    ∃ m, GuardedRuns regions image s m 4 4 ∧ m.pc = 0x1040 ∧
      m.getReg .x6 = word (8 * n) ∧ m.getReg .x28 = word (destination n n) ∧
      m.getReg .x11 = word (destination n index) ∧
      m.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 2))) ∧
      m.getReg .x7 = input ⟨index, by omega⟩ ∧ m.getReg .x29 = input ⟨index + 1, by omega⟩ ∧
      (∀ a, m.getMem a = s.getMem a) := by
  have hi : index < n := by omega
  have hi1 : index + 1 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.LD .x29 .x10 8)
  let m := execInstrBr s3 (.ADD .x10 .x10 .x6)
  have pc : s.pc = 0x1030 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1034 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1038 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x103c := by change s2.pc + 4 = _; rw [at2]; rfl
  have srcWord0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have srcWord1 : s.getReg .x10 + s.getReg .x6 + 8 = word (source n (index + 1)) := by
    rw [row.src, row.stride]; change word _ + word _ + word 8 = _
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; unfold source; rw [Nat.mul_succ]; omega
  obtain ⟨_, inMemory⟩ := address_bounds dims hi hi
  obtain ⟨_, inMemory1⟩ := address_bounds dims hi1 hi1
  have loadOK0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord0]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have loadOK1 : accessValid (s.getReg .x10 + s.getReg .x6 + 8) 8 = true := by
    rw [srcWord1]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 12 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord0]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK0]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 13 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 14 (.base (.LD .x29 .x10 8)) (by decide) at2 rfl)
    · change regions.permits image (s.getReg .x10 + s.getReg .x6 + 8).toNat 8 false = true
      rw [srcWord1]; exact access.load (index + 1) hi1
    change (if accessValid (s.getReg .x10 + s.getReg .x6 + 8) 8 then some s3 else none) = _
    rw [loadOK1]; rfl
  have r4 : GuardedRuns regions image s3 m 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 15 (.base (.ADD .x10 .x10 .x6)) (by decide) at3 rfl) rfl rfl
  refine ⟨m, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s3.pc + 4 = _; rw [at3]; rfl
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    apply congrArg word; rw [Nat.mul_succ, Nat.mul_succ]; omega
  · change s.getMem (s.getReg .x10 + 8) = _; rw [srcWord0]; exact row.inputs ⟨index, hi⟩
  · change s.getMem (s.getReg .x10 + s.getReg .x6 + 8) = _; rw [srcWord1]; exact row.inputs ⟨index + 1, hi1⟩
  · intro a; rfl

/-- Store phase, part 1: write coordinate `index` (both limbs) and the low limb of `index+1`. -/
private theorem pair_b1 {n index : Nat} {input : Fin n → Word} {s m : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (h2 : index + 2 ≤ n)
    (hmem : ∀ a, m.getMem a = s.getMem a) (mpc : m.pc = 0x1040)
    (mx6 : m.getReg .x6 = word (8 * n)) (mx28 : m.getReg .x28 = word (destination n n))
    (mx11 : m.getReg .x11 = word (destination n index))
    (mx10 : m.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 2))))
    (mx7 : m.getReg .x7 = input ⟨index, by omega⟩) (mx29 : m.getReg .x29 = input ⟨index + 1, by omega⟩) :
    ∃ m2, GuardedRuns regions image m m2 4 4 ∧ m2.pc = 0x1050 ∧
      m2.getReg .x6 = word (8 * n) ∧ m2.getReg .x28 = word (destination n n) ∧
      m2.getReg .x11 = word (destination n index) ∧
      m2.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 2))) ∧
      m2.getReg .x29 = input ⟨index + 1, by omega⟩ ∧
      (∀ a, m2.getMem a =
        (if a = word (destination n index + 16) then input ⟨index + 1, by omega⟩
         else if a = word (destination n index + 8) then (input ⟨index, by omega⟩).sshiftRight 63
         else if a = word (destination n index + 0) then input ⟨index, by omega⟩ else s.getMem a)) := by
  have hi : index < n := by omega
  have hi1 : index + 1 < n := by omega
  let t1 := execInstrBr m (.SD .x11 .x7 0)
  let t2 := execInstrBr t1 (.SRAI .x7 .x7 63)
  let t3 := execInstrBr t2 (.SD .x11 .x7 8)
  let m2 := execInstrBr t3 (.SD .x11 .x29 16)
  have at1 : t1.pc = 0x1044 := by change m.pc + 4 = _; rw [mpc]; rfl
  have at2 : t2.pc = 0x1048 := by change t1.pc + 4 = _; rw [at1]; rfl
  have at3 : t3.pc = 0x104c := by change t2.pc + 4 = _; rw [at2]; rfl
  have word0 : m.getReg .x11 + 0#64 = word (destination n index + 0) := by
    rw [mx11]; exact BitVec.add_zero _
  have highWord : m.getReg .x11 + 8 = word (destination n index + 8) := by
    rw [mx11]; exact (BitVec.ofNat_add ..).symm
  have word16 : m.getReg .x11 + 16 = word (destination n index + 16) := by
    rw [mx11]; exact (BitVec.ofNat_add ..).symm
  have memBound : destination n index + 32 ≤ MEMORY_BYTES := by
    have h := (address_bounds dims hi hi1).2; unfold destination at h ⊢; omega
  have storeOK0 : accessValid (m.getReg .x11) 8 = true := by
    rw [mx11]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (m.getReg .x11 + 8) 8 = true := by
    rw [highWord]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have store16OK : accessValid (m.getReg .x11 + 16) 8 = true := by
    rw [word16]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image m t1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image m 16 (.base (.SD .x11 .x7 0)) (by decide) mpc rfl)
    · change regions.permits image (m.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (m.getReg .x11).toNat 8 true = true
      rw [mx11]; exact access.store index hi
    change (if accessValid (m.getReg .x11 + 0#64) 8 then some t1 else none) = _
    rw [BitVec.add_zero]; change (if accessValid (m.getReg .x11) 8 then some t1 else none) = _
    rw [storeOK0]; rfl
  have r2 : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 17 (.base (.SRAI .x7 .x7 63)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image t2 t3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image t2 18 (.base (.SD .x11 .x7 8)) (by decide) at2 rfl)
    · change regions.permits image (m.getReg .x11 + 8).toNat 8 true = true
      rw [highWord]; exact access.storeHigh index hi
    change (if accessValid (m.getReg .x11 + 8) 8 then some t3 else none) = _
    rw [highOK]; rfl
  have r4 : GuardedRuns regions image t3 m2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image t3 19 (.base (.SD .x11 .x29 16)) (by decide) at3 rfl)
    · change regions.permits image (m.getReg .x11 + 16).toNat 8 true = true
      rw [word16, show destination n index + 16 = destination n (index + 1) by unfold destination; omega]
      exact access.store (index + 1) hi1
    change (if accessValid (m.getReg .x11 + 16) 8 then some m2 else none) = _
    rw [store16OK]; rfl
  refine ⟨m2, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change t3.pc + 4 = _; rw [at3]; rfl
  · change m.getReg .x6 = _; exact mx6
  · change m.getReg .x28 = _; exact mx28
  · change m.getReg .x11 = _; exact mx11
  · change m.getReg .x10 = _; exact mx10
  · change m.getReg .x29 = _; exact mx29
  · intro a
    change ((((m.setMem (m.getReg .x11 + 0#64) (m.getReg .x7)).setMem
      (m.getReg .x11 + 8) ((m.getReg .x7).sshiftRight 63)).setMem
      (m.getReg .x11 + 16) (m.getReg .x29))).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, readMem_writeMem, word16, highWord, word0,
      mx7, mx29, hmem]

/-- Store phase, part 2: write the high limb of coordinate `index+1`, advance the output pointer.
    No branch here — the loop-back branch is handled separately so the term stays shallow. -/
private theorem pair_c {n index : Nat} {input : Fin n → Word} {s m2 : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (h2 : index + 2 ≤ n) (row : AtRow n index input s)
    (hm2 : ∀ a, m2.getMem a =
        (if a = word (destination n index + 16) then input ⟨index + 1, by omega⟩
         else if a = word (destination n index + 8) then (input ⟨index, by omega⟩).sshiftRight 63
         else if a = word (destination n index + 0) then input ⟨index, by omega⟩ else s.getMem a))
    (m2pc : m2.pc = 0x1050) (m2x6 : m2.getReg .x6 = word (8 * n))
    (m2x28 : m2.getReg .x28 = word (destination n n))
    (m2x11 : m2.getReg .x11 = word (destination n index))
    (m2x10 : m2.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 2))))
    (m2x29 : m2.getReg .x29 = input ⟨index + 1, by omega⟩) :
    ∃ w, GuardedRuns regions image m2 w 3 3 ∧ w.pc = 0x105c ∧
      w.getReg .x6 = word (8 * n) ∧ w.getReg .x28 = word (destination n n) ∧
      w.getReg .x11 = word (destination n (index + 2)) ∧
      w.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 2))) ∧
      (∀ i : Fin n, w.getMem (word (source n i.val)) = input i) ∧
      (∀ i : Fin n, i.val < index + 2 → w.getMem (word (destination n i.val)) = input i) ∧
      (∀ i : Fin n, i.val < index + 2 →
        w.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63) := by
  have hi : index < n := by omega
  have hi1 : index + 1 < n := by omega
  let u1 := execInstrBr m2 (.SRAI .x29 .x29 63)
  let u2 := execInstrBr u1 (.SD .x11 .x29 24)
  let w := execInstrBr u2 (.ADDI .x11 .x11 32)
  have at1 : u1.pc = 0x1054 := by change m2.pc + 4 = _; rw [m2pc]; rfl
  have at2 : u2.pc = 0x1058 := by change u1.pc + 4 = _; rw [at1]; rfl
  have word24 : m2.getReg .x11 + 24 = word (destination n index + 24) := by
    rw [m2x11]; exact (BitVec.ofNat_add ..).symm
  have memBound : destination n index + 32 ≤ MEMORY_BYTES := by
    have h := (address_bounds dims hi hi1).2; unfold destination at h ⊢; omega
  have store24OK : accessValid (m2.getReg .x11 + 24) 8 = true := by
    rw [word24]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image m2 u1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image m2 20 (.base (.SRAI .x29 .x29 63)) (by decide) m2pc rfl) rfl rfl
  have r2 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image u1 21 (.base (.SD .x11 .x29 24)) (by decide) at1 rfl)
    · change regions.permits image (m2.getReg .x11 + 24).toNat 8 true = true
      rw [word24, show destination n index + 24 = destination n (index + 1) + 8 by unfold destination; omega]
      exact access.storeHigh (index + 1) hi1
    change (if accessValid (m2.getReg .x11 + 24) 8 then some u2 else none) = _
    rw [store24OK]; rfl
  have r3 : GuardedRuns regions image u2 w 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u2 22 (.base (.ADDI .x11 .x11 32)) (by decide) at2 rfl) rfl rfl
  have memChar (a : Word) : w.getMem a =
      if a = word (destination n index + 24) then (input ⟨index + 1, hi1⟩).sshiftRight 63
      else if a = word (destination n index + 16) then input ⟨index + 1, hi1⟩
      else if a = word (destination n index + 8) then (input ⟨index, hi⟩).sshiftRight 63
      else if a = word (destination n index + 0) then input ⟨index, hi⟩ else s.getMem a := by
    change (m2.setMem (m2.getReg .x11 + 24) ((m2.getReg .x29).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, word24, m2x29, hm2]
  have wlt (w' : Nat) (hw : w' ≤ 24) : destination n index + w' < 2 ^ 64 := by
    unfold MEMORY_BYTES at memBound; omega
  have ne_lo (i : Fin n) (w' : Nat) (hw : w' ≤ 24) (hne : destination n i.val ≠ destination n index + w') :
      word (destination n i.val) ≠ word (destination n index + w') := by
    apply encoded_ne ?_ (wlt w' hw) hne
    have h := (address_bounds dims i.isLt i.isLt).2; unfold MEMORY_BYTES at h; omega
  have ne_hi (i : Fin n) (w' : Nat) (hw : w' ≤ 24) (hne : destination n i.val + 8 ≠ destination n index + w') :
      word (destination n i.val + 8) ≠ word (destination n index + w') := by
    apply encoded_ne ?_ (wlt w' hw) hne
    have h := (address_bounds dims i.isLt i.isLt).2; unfold MEMORY_BYTES at h; omega
  have ne_src (i : Fin n) (w' : Nat) (hw : w' ≤ 24) :
      word (source n i.val) ≠ word (destination n index + w') := by
    obtain ⟨sep, _⟩ := address_bounds dims i.isLt hi
    apply encoded_ne ?_ (wlt w' hw) (by omega)
    have h := wlt 0 (by omega); omega
  refine ⟨w, by simpa using r1.thenDo r2 |>.thenDo r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u2.pc + 4 = _; rw [at2]; rfl
  · change m2.getReg .x6 = _; exact m2x6
  · change m2.getReg .x28 = _; exact m2x28
  · change m2.getReg .x11 + word 32 = _
    rw [m2x11, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  · change m2.getReg .x10 = _; rw [m2x10]
  · intro i
    rw [memChar, if_neg (ne_src i 24 (by omega)), if_neg (ne_src i 16 (by omega)),
      if_neg (ne_src i 8 (by omega)), if_neg (ne_src i 0 (by omega)), row.inputs]
  · intro i earlier
    rw [memChar]
    by_cases e1 : i.val = index + 1
    · rw [if_neg (ne_lo i 24 (by omega) (by unfold destination; omega)),
        show word (destination n i.val) = word (destination n index + 16) by congr 1; unfold destination; omega,
        if_pos rfl, show (⟨index + 1, hi1⟩ : Fin n) = i from Fin.ext e1.symm]
    · by_cases e0 : i.val = index
      · rw [if_neg (ne_lo i 24 (by omega) (by unfold destination; omega)),
          if_neg (ne_lo i 16 (by omega) (by unfold destination; omega)),
          if_neg (ne_lo i 8 (by omega) (by unfold destination; omega)),
          show word (destination n i.val) = word (destination n index + 0) by congr 1; unfold destination; omega,
          if_pos rfl, show (⟨index, hi⟩ : Fin n) = i from Fin.ext e0.symm]
      · rw [if_neg (ne_lo i 24 (by omega) (by unfold destination; omega)),
          if_neg (ne_lo i 16 (by omega) (by unfold destination; omega)),
          if_neg (ne_lo i 8 (by omega) (by unfold destination; omega)),
          if_neg (ne_lo i 0 (by omega) (by unfold destination; omega)), row.outputs i (by omega)]
  · intro i earlier
    rw [memChar]
    by_cases e1 : i.val = index + 1
    · rw [show word (destination n i.val + 8) = word (destination n index + 24) by congr 1; unfold destination; omega,
        if_pos rfl, show (⟨index + 1, hi1⟩ : Fin n) = i from Fin.ext e1.symm]
    · by_cases e0 : i.val = index
      · rw [if_neg (ne_hi i 24 (by omega) (by unfold destination; omega)),
          if_neg (ne_hi i 16 (by omega) (by unfold destination; omega)),
          show word (destination n i.val + 8) = word (destination n index + 8) by congr 1; unfold destination; omega,
          if_pos rfl, show (⟨index, hi⟩ : Fin n) = i from Fin.ext e0.symm]
      · rw [if_neg (ne_hi i 24 (by omega) (by unfold destination; omega)),
          if_neg (ne_hi i 16 (by omega) (by unfold destination; omega)),
          if_neg (ne_hi i 8 (by omega) (by unfold destination; omega)),
          if_neg (ne_hi i 0 (by omega) (by unfold destination; omega)), row.outputHigh i (by omega)]

/-- Loop-back branch: one `bne` instruction, kept shallow (branches over a variable state). -/
private theorem branch_step {n j : Nat} {input : Fin n → Word} {w : State}
    {regions : MemoryRegions} (dims : n ≤ 64) (hjn : j ≤ n)
    (wpc : w.pc = 0x105c) (wx6 : w.getReg .x6 = word (8 * n))
    (wx28 : w.getReg .x28 = word (destination n n))
    (wx11 : w.getReg .x11 = word (destination n j))
    (wx10 : w.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * j)))
    (winputs : ∀ i : Fin n, w.getMem (word (source n i.val)) = input i)
    (woutputs : ∀ i : Fin n, i.val < j → w.getMem (word (destination n i.val)) = input i)
    (woutputHigh : ∀ i : Fin n, i.val < j →
      w.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63) :
    ∃ next, GuardedRuns regions image w next 1 1 ∧ AtRow n j input next := by
  let next := execInstrBr w (.BNE .x11 .x28 (-44))
  have r1 : GuardedRuns regions image w next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image w 23 (.base (.BNE .x11 .x28 (-44))) (by decide) wpc rfl) rfl rfl
  have nextRegs (r : Reg) : next.getReg r = w.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = w.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp
  refine ⟨next, r1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases more : j < n
    · have ne : w.getReg .x11 ≠ w.getReg .x28 := by
        rw [wx11, wx28]; exact destination_word_ne dims (by omega) (le_refl n) (by omega)
      simp [next, execInstrBr, ne, more, MachineState.setPC, wpc, signExtend13]
    · have eqn : j = n := by omega
      have heq : w.getReg .x11 = w.getReg .x28 := by rw [wx11, wx28, eqn]
      simp [next, execInstrBr, heq, more, MachineState.setPC, wpc]
  · rw [nextRegs]; exact wx6
  · rw [nextRegs]; exact wx28
  · rw [nextRegs]; exact wx10
  · rw [nextRegs]; exact wx11
  · intro i; rw [nextMem]; exact winputs i
  · intro i hlt; rw [nextMem]; exact woutputs i hlt
  · intro i hlt; rw [nextMem]; exact woutputHigh i hlt

/-- One unrolled iteration: load phase, two store phases, then the loop-back branch. -/
private theorem pair_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (h2 : index + 2 ≤ n) (row : AtRow n index input s) :
    ∃ next, GuardedRuns regions image s next 12 12 ∧ AtRow n (index + 2) input next := by
  obtain ⟨m, runA, mpc, mx6, mx28, mx11, mx10, mx7, mx29, hmem⟩ := pair_a access dims h2 row
  obtain ⟨m2, runB1, m2pc, m2x6, m2x28, m2x11, m2x10, m2x29, hm2⟩ :=
    pair_b1 access dims h2 hmem mpc mx6 mx28 mx11 mx10 mx7 mx29
  obtain ⟨w, runC, wpc, wx6, wx28, wx11, wx10, winputs, woutputs, woutputHigh⟩ :=
    pair_c access dims h2 row hm2 m2pc m2x6 m2x28 m2x11 m2x10 m2x29
  obtain ⟨next, runBr, row'⟩ :=
    branch_step dims (by omega) wpc wx6 wx28 wx11 wx10 winputs woutputs woutputHigh
  exact ⟨next, by simpa using runA.thenDo runB1 |>.thenDo runC |>.thenDo runBr, row'⟩

/-- Compose pair iterations. -/
private theorem copy_pairs {n base : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (j : Nat) (hj : base + 2 * j ≤ n) (initial : AtRow n base input start) :
    ∃ finish, GuardedRuns regions image start finish (12 * j) (12 * j) ∧ AtRow n (base + 2 * j) input finish := by
  induction j with
  | zero => simpa using ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ j ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := pair_step access dims (by omega) row
    refine ⟨finish, ?_, ?_⟩
    · have e : 12 * (j + 1) = 12 * j + 12 := by ring
      rw [e]; exact previous.thenDo step
    · have e : base + 2 * (j + 1) = base + 2 * j + 2 := by ring
      rw [e]; exact row'

/-- The odd-dimension head copies coordinate 0 before the unrolled loop. -/
private theorem head_step {n : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64) (pos : 0 < n)
    (hpc : s.pc = 0x1014) (hstride : s.getReg .x6 = word (8 * n))
    (haend : s.getReg .x28 = word (destination n n))
    (hsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * 0)))
    (hdst : s.getReg .x11 = word (destination n 0))
    (hin : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    ∃ t, GuardedRuns regions image s t 6 6 ∧ PreCheck n 1 input t := by
  have hi : (0 : Nat) < n := pos
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.SRAI .x7 .x7 63)
  let s4 := execInstrBr s3 (.SD .x11 .x7 8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let next := execInstrBr s5 (.ADDI .x11 .x11 16)
  have at1 : s1.pc = 0x1018 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : s2.pc = 0x101c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1020 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1024 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1028 := by change s4.pc + 4 = _; rw [at4]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n 0) := by
    rw [hsrc]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold source; omega
  have word0 : s.getReg .x11 + 0#64 = word (destination n 0 + 0) := by
    rw [hdst]; exact BitVec.add_zero _
  have highWord : s.getReg .x11 + 8 = word (destination n 0 + 8) := by
    rw [hdst]; exact (BitVec.ofNat_add ..).symm
  obtain ⟨_, inMemory⟩ := address_bounds dims hi hi
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s.getReg .x11) 8 = true := by
    rw [hdst]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s.getReg .x11 + 8) 8 = true := by
    rw [highWord]; apply access_word (by omega); unfold destination DIMENSION_INPUT_BASE; omega
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 5 (.base (.LD .x7 .x10 8)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load 0 hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 6 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [hdst]; exact access.store 0 hi
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero]; change (if accessValid (s.getReg .x11) 8 then some s2 else none) = _
    rw [storeOK]; rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 7 (.base (.SRAI .x7 .x7 63)) (by decide) at2 rfl) rfl rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 8 (.base (.SD .x11 .x7 8)) (by decide) at3 rfl)
    · change regions.permits image (s.getReg .x11 + 8).toNat 8 true = true
      rw [highWord]; exact access.storeHigh 0 hi
    change (if accessValid (s.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [highOK]; rfl
  have r5 : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 9 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have r6 : GuardedRuns regions image s5 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 10 (.base (.ADDI .x11 .x11 16)) (by decide) at5 rfl) rfl rfl
  refine ⟨next, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6, ?_⟩
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n 0 + 8) then (input ⟨0, hi⟩).sshiftRight 63
      else if a = word (destination n 0 + 0) then input ⟨0, hi⟩ else s.getMem a := by
    have afterBranch : next.getMem a = s4.getMem a := by
      dsimp only [next, s5, execInstrBr]; rfl
    rw [afterBranch]
    change ((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 8) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, highWord, word0, srcWord, hin ⟨0, hi⟩]
  have hd8 : destination n 0 + 0 ≠ destination n 0 + 8 := by unfold destination; omega
  have dlt : destination n 0 + 8 < 2 ^ 64 := by
    unfold MEMORY_BYTES at inMemory; unfold destination at inMemory ⊢; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s5.pc + 4 = (0x102c : Word); rw [at5]; rfl
  · change s.getReg .x6 = _; exact hstride
  · change s.getReg .x28 = _; exact haend
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [hsrc, hstride, ← BitVec.ofNat_add]; apply congrArg word; omega
  · change s.getReg .x11 + word 16 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  · intro i
    rw [nextMem,
      if_neg (read_write_separate dims i.isLt hi 1 (by decide)),
      if_neg (read_write_separate dims i.isLt hi 0 (by decide)), hin]
  · intro i hlt
    have e0 : i.val = 0 := by omega
    rw [nextMem, show word (destination n i.val) = word (destination n 0 + 0) by congr 1; unfold destination; omega]
    rw [if_neg (encoded_ne (by omega) dlt hd8), if_pos rfl,
      show (⟨0, hi⟩ : Fin n) = i from Fin.ext e0.symm]
  · intro i hlt
    have e0 : i.val = 0 := by omega
    rw [nextMem, show word (destination n i.val + 8) = word (destination n 0 + 8) by congr 1; unfold destination; omega,
      if_pos rfl, show (⟨0, hi⟩ : Fin n) = i from Fin.ext e0.symm]

/-- Prologue, parity test and optional head reach the entry check with `n % 2` copied. -/
private theorem reach_precheck {n : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 64)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    ∃ t, GuardedRuns regions image s t (5 + 6 * (n % 2)) (5 + 6 * (n % 2)) ∧ PreCheck n (n % 2) input t := by
  let a := execInstrBr s (.SLLI .x6 .x12 3)
  let b := execInstrBr a (.SLLI .x29 .x12 4)
  let c := execInstrBr b (.ADD .x28 .x11 .x29)
  let d := execInstrBr c (.ANDI .x30 .x12 1)
  have pca : a.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have pcb : b.pc = 0x1008 := by change a.pc + 4 = _; rw [pca]; rfl
  have pcc : c.pc = 0x100c := by change b.pc + 4 = _; rw [pcb]; rfl
  have pcd : d.pc = 0x1010 := by change c.pc + 4 = _; rw [pcc]; rfl
  have ga : GuardedRuns regions image s a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have gb : GuardedRuns regions image a b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a 1 (.base (.SLLI .x29 .x12 4)) (by decide) pca rfl) rfl rfl
  have gc : GuardedRuns regions image b c 1 1 := GuardedRuns.ordinary
    (fetch_of_code image b 2 (.base (.ADD .x28 .x11 .x29)) (by decide) pcb rfl) rfl rfl
  have gd : GuardedRuns regions image c d 1 1 := GuardedRuns.ordinary
    (fetch_of_code image c 3 (.base (.ANDI .x30 .x12 1)) (by decide) pcc rfl) rfl rfl
  have dstride : d.getReg .x6 = word (8 * n) := by
    change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
  have daend : d.getReg .x28 = word (destination n n) := by
    change s.getReg .x11 + s.getReg .x12 <<< 4 = _
    rw [dst, count, span_shift, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dsrc : d.getReg .x10 = word DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact src
  have ddst : d.getReg .x11 = word (destination n 0) := by change s.getReg .x11 = _; exact dst
  have din : ∀ i : Fin n, d.getMem (word (source n i.val)) = input i := by
    intro i; change s.getMem _ = _; exact inputs i
  have hand : (d.getReg .x30).toNat = n % 2 := by
    change (s.getReg .x12 &&& word 1).toNat = n % 2
    rw [count, BitVec.toNat_and]
    simp only [word, BitVec.toNat_ofNat]
    rw [Nat.one_mod_two_pow (by omega), Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hz : d.getReg .x0 = 0#64 := rfl
  rcases Nat.even_or_odd n with he | ho
  · have hmod : n % 2 = 0 := Nat.even_iff.mp he
    have h30 : d.getReg .x30 = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [hand, hmod]; rfl
    let e := execInstrBr d (.BEQ .x30 .x0 28)
    have epc : e.pc = 0x102c := by
      simp [e, execInstrBr, h30, hz, MachineState.setPC, pcd, signExtend13]
    have ge : GuardedRuns regions image d e 1 1 := GuardedRuns.ordinary
      (fetch_of_code image d 4 (.base (.BEQ .x30 .x0 28)) (by decide) pcd rfl) rfl rfl
    have eregs (r : Reg) : e.getReg r = d.getReg r := by dsimp [e, execInstrBr]; split <;> simp
    have emem (addr : Word) : e.getMem addr = d.getMem addr := by dsimp [e, execInstrBr]; split <;> simp
    refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmod]; simpa using ga.thenDo gb |>.thenDo gc |>.thenDo gd |>.thenDo ge
    · exact epc
    · rw [eregs]; exact dstride
    · rw [eregs]; exact daend
    · rw [eregs, hmod]; simpa using dsrc
    · rw [eregs, hmod]; simpa [destination] using ddst
    · intro i; rw [emem]; exact din i
    · intro i h; rw [hmod] at h; omega
    · intro i h; rw [hmod] at h; omega
  · have hmod : n % 2 = 1 := Nat.odd_iff.mp ho
    have h30 : d.getReg .x30 ≠ 0#64 := by
      intro hc; have := congrArg BitVec.toNat hc; rw [hand, hmod] at this; simp at this
    let e := execInstrBr d (.BEQ .x30 .x0 28)
    have epc : e.pc = 0x1014 := by
      simp [e, execInstrBr, h30, hz, MachineState.setPC, pcd]
    have ge : GuardedRuns regions image d e 1 1 := GuardedRuns.ordinary
      (fetch_of_code image d 4 (.base (.BEQ .x30 .x0 28)) (by decide) pcd rfl) rfl rfl
    have eregs (r : Reg) : e.getReg r = d.getReg r := by dsimp [e, execInstrBr]; split <;> simp
    have emem (addr : Word) : e.getMem addr = d.getMem addr := by dsimp [e, execInstrBr]; split <;> simp
    obtain ⟨t, htrun, hpre⟩ := head_step (input := input) access dims pos epc
      (by rw [eregs]; exact dstride) (by rw [eregs]; exact daend)
      (by rw [eregs]; exact dsrc)
      (by rw [eregs]; exact ddst) (by intro i; rw [emem]; exact din i)
    refine ⟨t, ?_, ?_⟩
    · rw [hmod]
      have comp := ga.thenDo gb |>.thenDo gc |>.thenDo gd |>.thenDo ge |>.thenDo htrun
      simpa using comp
    · rw [hmod]; exact hpre

/-- The whole image copies the first column and halts within the common budget. -/
private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 6 * n + 9 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63) ∧
      result.cycles = 6 * n + 9 := by
  obtain ⟨p1, reach, pre⟩ := reach_precheck s input access pos dims pc src dst count inputs
  obtain ⟨p2, chk, row0⟩ := check_step dims (by omega) pre
  obtain ⟨finish, loop, copied⟩ := copy_pairs access dims ((n - n % 2) / 2) (by omega) row0
  rw [show n % 2 + 2 * ((n - n % 2) / 2) = n by omega] at copied
  have afterLoop : finish.pc = 0x1060 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1064 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1068 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 24 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 25 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := reach.thenDo chk |>.thenDo loop |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 26 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (6 * n + 9))
  dsimp only
  rw [show fuel = ((5 + 6 * (n % 2)) + 1 + 12 * ((n - n % 2) / 2) + 1 + 1) + (fuel - (6 * n + 9) + 1) by omega,
    halted]
  refine ⟨rfl, fun i => copied.outputs i i.isLt, fun i => copied.outputHigh i i.isLt, ?_⟩
  dsimp; omega
private theorem decode_sign_extension (w : Word) :
    (w.toNat : Int) + (2 : Int)^64 * (w.sshiftRight 63).toInt = w.toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp only [BitVec.toInt_eq_toNat_cond]
  have bound := w.isLt
  split <;> norm_num at * <;> omega

/-- The sign-extending copy loop fits the common budget at every dimension and precision
through 64. Additional reserved scratch and unused cycle fuel do not affect the output. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 6 * n + 9 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 68719476736 1)
      (some (dimensionRegions p n image S 68719476736 1))
    result.exit = .success ∧ riscvDimensionOutput p n 68719476736 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 6 * n + 9 := by
  let initial := riscvDimensionInitial p image basis S 68719476736 1
  have hp1 : 1 ≤ p := by omega
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  obtain ⟨succeeded, outputs, highOutputs, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess hn hp hp1 S) pos (by omega) enough
    rfl rfl (congrArg word base) rfl (Starter.initial_firstColumn image basis hn hp S)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have ow : outputLimbs p 68719476736 1 = 2 := by interval_cases p <;> decide
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.add_zero]
  have addressLow : riscvDimensionOutputBase p n + 8 * (i.val * 2) = destination n i.val := by
    rw [base]; unfold destination; omega
  have addressHigh : riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  rw [addressLow, addressHigh, outputs i, highOutputs i, decode_sign_extension]
  have entry := input.2 i ⟨0, pos⟩
  have bits : riscvDimensionEntryBits p ≤ 34 := by interval_cases p <;> decide
  have entryBound : (basis i ⟨0, pos⟩).natAbs < 2^34 :=
    entry.trans_le (Nat.pow_le_pow_right (by decide) bits)
  have integer : (BitVec.ofInt 64 (basis i ⟨0, pos⟩)).toInt = basis i ⟨0, pos⟩ := by
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  exact integer

end HermiteSVP.FirstColumnCopy
