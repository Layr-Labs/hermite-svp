import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Variable output-limb first-column copy. The program reads the output limb
count from `x14` (set by the harness to `outputLimbs p a b`). When it is two it
runs the sign-extending two-limb copy; when it is one it runs a single-limb copy.
Each loop terminates when the output pointer reaches its precomputed end. -/
def image : Image := ⟨[
  0x00200293, -- 0  addi t0, zero, 2
  0x02571C63, -- 1  bne  x14, t0, +56     (-> one-limb path at index 15)
  0x00361313, -- 2  slli x6, a2, 3        (x6 = 8*k)
  0x00461E93, -- 3  slli x29, a2, 4       (x29 = 16*k)
  0x01D58E33, -- 4  add  x28, a1, x29     (two-limb output end)
  0x00853383, -- 5  ld   x7, 8(a0)
  0x0075B023, -- 6  sd   x7, 0(a1)
  0x43F3D393, -- 7  srai x7, x7, 63
  0x0075B423, -- 8  sd   x7, 8(a1)
  0x00650533, -- 9  add  a0, a0, x6
  0x01058593, -- 10 addi a1, a1, 16
  0xFFC594E3, -- 11 bne  a1, x28, -24
  0x00100293, -- 12 addi t0, zero, 1
  0x00000513, -- 13 addi a0, zero, 0
  0x00000073, -- 14 ecall
  0x00361313, -- 15 slli x6, a2, 3        (x6 = 8*k)
  0x00361E93, -- 16 slli x29, a2, 3       (x29 = 8*k)
  0x01D58E33, -- 17 add  x28, a1, x29     (one-limb output end)
  0x00853383, -- 18 ld   x7, 8(a0)
  0x0075B023, -- 19 sd   x7, 0(a1)
  0x00650533, -- 20 add  a0, a0, x6
  0x00858593, -- 21 addi a1, a1, 8
  0xFFC598E3, -- 22 bne  a1, x28, -16
  0x00100293, -- 23 addi t0, zero, 1
  0x00000513, -- 24 addi a0, zero, 0
  0x00000073  -- 25 ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 16 * row
private def destination1 (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n i j : Nat} (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 16 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem address_bounds1 {n i j : Nat} (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination1 n j ∧ destination1 n j + 8 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destination1 DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination1_aligned (n row : Nat) : destination1 n row % 8 = 0 := by
  unfold destination1 DIMENSION_INPUT_BASE
  omega

/-- Two-limb access set: load each source word, store both output limbs. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  storeHigh : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true

/-- One-limb access set: load each source word, store the single output limb. -/
private structure CopyAccess1 (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, regions.permits image (word (destination1 n i)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hn : n ≤ p) (hp : p ≤ 64) (hp1 : 1 ≤ p)
    (ow : outputLimbs p 34359738360 1 = 2) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 34359738360 1) := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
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
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 34359738360 1)
        (destination n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 34359738360 1)
        (destination n i + 8) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem copyAccess1 {p n : Nat} (hn : n ≤ p) (hp : p ≤ 64) (hp1 : 1 ≤ p)
    (ow : outputLimbs p 34359738360 1 = 1) (S : Nat) :
    CopyAccess1 n (dimensionRegions p n image S 34359738360 1) := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  constructor
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds1 (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds1 (by omega) hi hi
    have haddr : destination1 n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 34359738360 1)
        (destination1 n i) 8 = true := by
      simp [regionContains, destination1, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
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

private theorem read_write_separate1 {n i j : Nat} (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination1 n j) := by
  obtain ⟨h, h64⟩ := address_bounds1 dims hi hj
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

private theorem destination1_lt {n j : Nat} (dims : n ≤ 64) (hj : j ≤ n) :
    destination1 n j < 2 ^ 64 := by
  have hsq : n * n ≤ 64 * 64 := Nat.mul_le_mul dims dims
  unfold destination1 DIMENSION_INPUT_BASE
  omega

private theorem destination_word_ne {n a b : Nat} (dims : n ≤ 64) (ha : a ≤ n) (hb : b ≤ n)
    (hab : a ≠ b) : word (destination n a) ≠ word (destination n b) := by
  apply encoded_ne (destination_lt dims ha) (destination_lt dims hb)
  unfold destination; omega

private theorem destination1_word_ne {n a b : Nat} (dims : n ≤ 64) (ha : a ≤ n) (hb : b ≤ n)
    (hab : a ≠ b) : word (destination1 n a) ≠ word (destination1 n b) := by
  apply encoded_ne (destination1_lt dims ha) (destination1_lt dims hb)
  unfold destination1; omega

/-! ## Two-limb loop (output limb count 2) -/

private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1014 else 0x1030
  stride : s.getReg .x6 = word (8 * n)
  aend : s.getReg .x28 = word (destination n n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n index)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i
  outputHigh : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63

private theorem row_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hi : index < n) (row : AtRow n index input s) :
    ∃ next, GuardedRuns regions image s next 7 7 ∧ AtRow n (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.SRAI .x7 .x7 63)
  let s4 := execInstrBr s3 (.SD .x11 .x7 8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let s6 := execInstrBr s5 (.ADDI .x11 .x11 16)
  let next := execInstrBr s6 (.BNE .x11 .x28 (-24))
  have pc : s.pc = 0x1014 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1018 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x101c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1020 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1024 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1028 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x102c := by change s5.pc + 4 = _; rw [at5]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have highWord : s.getReg .x11 + 8 = word (destination n index + 8) := by
    rw [row.dst]; exact (BitVec.ofNat_add ..).symm
  obtain ⟨separate, inMemory⟩ := address_bounds dims hi hi
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s3.getReg .x11 + 8) 8 = true := by
    change accessValid (s.getReg .x11 + 8) 8 = true
    rw [highWord]; apply access_word (by omega)
    unfold destination DIMENSION_INPUT_BASE; omega
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 5 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 6 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.store index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have extend : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 7 (.base (.SRAI .x7 .x7 63)) (by decide) at2 rfl) rfl rfl
  have storeHigh : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 8 (.base (.SD .x11 .x7 8)) (by decide) at3 rfl)
    · change regions.permits image (s.getReg .x11 + 8).toNat 8 true = true
      rw [highWord]; exact access.storeHigh index hi
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [highOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 9 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 10 (.base (.ADDI .x11 .x11 16)) (by decide) at5 rfl) rfl rfl
  have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 11 (.base (.BNE .x11 .x28 (-24))) (by decide) at6 rfl) rfl rfl
  refine ⟨next, load.thenDo store |>.thenDo extend |>.thenDo storeHigh |>.thenDo advanceSrc
    |>.thenDo advanceDst |>.thenDo branch, ?_⟩
  have dstVal : s6.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 16 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have aendVal : s6.getReg .x28 = word (destination n n) := by
    change s.getReg .x28 = _; exact row.aend
  have nextPC : next.pc = if index + 1 < n then 0x1014 else 0x1030 := by
    by_cases more : index + 1 < n
    · have ne : s6.getReg .x11 ≠ s6.getReg .x28 := by
        rw [dstVal, aendVal]; exact destination_word_ne dims (by omega) (le_refl n) (by omega)
      simp [next, execInstrBr, ne, more, MachineState.setPC, at6, signExtend13]
    · have eqn : index + 1 = n := by omega
      have heq : s6.getReg .x11 = s6.getReg .x28 := by rw [dstVal, aendVal, eqn]
      simp [next, execInstrBr, heq, more, MachineState.setPC, at6]
  have nextRegs (r : Reg) : next.getReg r = s6.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 8) then (input ⟨index, hi⟩).sshiftRight 63
      else if a = word (destination n index) then input ⟨index, hi⟩ else s.getMem a := by
    have afterBranch : next.getMem a = s6.getMem a := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [afterBranch]
    change ((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 8) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, BitVec.add_zero, srcWord, highWord,
      row.dst, row.inputs ⟨index, hi⟩]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (ne : i.val ≠ index ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n index + 8 * other) := by
    have bound := (address_bounds dims hi i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; exact aendVal
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; exact dstVal
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hi 0 (by decide)
    have h1 := read_write_separate dims i.isLt hi 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index
    · subst index; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index
    · subst index; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem copy_rows {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (initial : AtRow n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (7 * k) (7 * k) ∧ AtRow n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

/-! ## One-limb loop (output limb count 1) -/

private structure AtRow1 (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1048 else 0x105c
  stride : s.getReg .x6 = word (8 * n)
  aend : s.getReg .x28 = word (destination1 n n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination1 n index)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination1 n i.val)) = input i

private theorem row_step1 {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess1 n regions) (dims : n ≤ 64)
    (hi : index < n) (row : AtRow1 n index input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ AtRow1 n (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let next := execInstrBr s4 (.BNE .x11 .x28 (-16))
  have pc : s.pc = 0x1048 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x104c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1050 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1054 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1058 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds1 dims hi hi
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word (by omega) (destination1_aligned _ _)
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 18 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 19 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.store index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have advanceSrc : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 20 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 21 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have branch : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 22 (.base (.BNE .x11 .x28 (-16))) (by decide) at4 rfl) rfl rfl
  refine ⟨next, load.thenDo store |>.thenDo advanceSrc |>.thenDo advanceDst |>.thenDo branch, ?_⟩
  have dstVal : s4.getReg .x11 = word (destination1 n (index + 1)) := by
    change s.getReg .x11 + word 8 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination1; omega
  have aendVal : s4.getReg .x28 = word (destination1 n n) := by
    change s.getReg .x28 = _; exact row.aend
  have nextPC : next.pc = if index + 1 < n then 0x1048 else 0x105c := by
    by_cases more : index + 1 < n
    · have ne : s4.getReg .x11 ≠ s4.getReg .x28 := by
        rw [dstVal, aendVal]; exact destination1_word_ne dims (by omega) (le_refl n) (by omega)
      simp [next, execInstrBr, ne, more, MachineState.setPC, at4, signExtend13]
    · have eqn : index + 1 = n := by omega
      have heq : s4.getReg .x11 = s4.getReg .x28 := by rw [dstVal, aendVal, eqn]
      simp [next, execInstrBr, heq, more, MachineState.setPC, at4]
  have nextRegs (r : Reg) : next.getReg r = s4.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination1 n index) then input ⟨index, hi⟩ else s.getMem a := by
    have afterBranch : next.getMem a = s4.getMem a := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [afterBranch]
    change ((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8)))).getMem a = _
    rw [readMem_writeMem, BitVec.add_zero, srcWord, row.dst, row.inputs ⟨index, hi⟩]
  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; exact aendVal
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; exact dstVal
  · intro i
    rw [nextMem]
    have h0 := read_write_separate1 dims i.isLt hi
    rw [if_neg h0, row.inputs]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index
    · subst index; rw [if_pos rfl]
    · have ne := destination1_word_ne dims (le_of_lt i.isLt) (le_of_lt hi) same
      rw [if_neg ne, row.outputs i (by omega)]

private theorem copy_rows1 {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess1 n regions) (dims : n ≤ 64)
    (initial : AtRow1 n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (5 * k) (5 * k) ∧ AtRow1 n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step1 access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

/-! ## Whole-program execution, dispatching on the output limb count -/

private theorem execute_copy2 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 7 * n + 8 ≤ fuel)
    (pc : s.pc = 0x1000) (ol2 : s.getReg .x14 = word 2)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63) ∧
      result.cycles = 7 * n + 8 := by
  let e0 := execInstrBr s (.ADDI .x5 .x0 2)
  let e1 := execInstrBr e0 (.BNE .x14 .x5 56)
  have e0pc : e0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have e1Regs : ∀ r, e1.getReg r = e0.getReg r := by
    intro r; dsimp only [e1, execInstrBr]; split <;> simp
  have e1Mem : ∀ a, e1.getMem a = s.getMem a := by
    intro a; dsimp only [e1, e0, execInstrBr]; split <;> simp
  have e0x5 : e0.getReg .x5 = word 2 := by
    dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_eq, ne_eq, reduceCtorEq,
      not_false_eq_true]
    rw [show MachineState.getReg s Reg.x0 = 0#64 from rfl]; decide
  have e0x14 : e0.getReg .x14 = word 2 := by
    dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
    exact ol2
  have heq : e0.getReg .x14 = e0.getReg .x5 := by rw [e0x14, e0x5]
  have e1pc : e1.pc = 0x1008 := by simp [e1, execInstrBr, heq, MachineState.setPC, e0pc]
  have e1x10 : e1.getReg .x10 = s.getReg .x10 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
  have e1x11 : e1.getReg .x11 = s.getReg .x11 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
  have e1x12 : e1.getReg .x12 = s.getReg .x12 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
  let p1 := execInstrBr e1 (.SLLI .x6 .x12 3)
  let p2 := execInstrBr p1 (.SLLI .x29 .x12 4)
  let start := execInstrBr p2 (.ADD .x28 .x11 .x29)
  have p1pc : p1.pc = 0x100c := by change e1.pc + 4 = _; rw [e1pc]; rfl
  have p2pc : p2.pc = 0x1010 := by change p1.pc + 4 = _; rw [p1pc]; rfl
  have startpc : start.pc = 0x1014 := by change p2.pc + 4 = _; rw [p2pc]; rfl
  have g0 : GuardedRuns regions image s e0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x5 .x0 2)) (by decide) pc rfl) rfl rfl
  have g1 : GuardedRuns regions image e0 e1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e0 1 (.base (.BNE .x14 .x5 56)) (by decide) e0pc rfl) rfl rfl
  have g2 : GuardedRuns regions image e1 p1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e1 2 (.base (.SLLI .x6 .x12 3)) (by decide) e1pc rfl) rfl rfl
  have g3 : GuardedRuns regions image p1 p2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p1 3 (.base (.SLLI .x29 .x12 4)) (by decide) p1pc rfl) rfl rfl
  have g4 : GuardedRuns regions image p2 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p2 4 (.base (.ADD .x28 .x11 .x29)) (by decide) p2pc rfl) rfl rfl
  have entry : GuardedRuns regions image s start 5 5 :=
    g0.thenDo g1 |>.thenDo g2 |>.thenDo g3 |>.thenDo g4
  have atZero : AtRow n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · rw [if_pos (show 0 < n by omega)]; exact startpc
    · change e1.getReg .x12 <<< 3 = _; rw [e1x12, count, stride_shift]
    · change e1.getReg .x11 + e1.getReg .x12 <<< 4 = _
      rw [e1x11, e1x12, count, dst, span_shift, ← BitVec.ofNat_add]
      apply congrArg word; unfold destination; omega
    · change e1.getReg .x10 = word _; rw [e1x10]; simpa using src
    · change e1.getReg .x11 = word _; rw [e1x11]; simpa [destination] using dst
    · intro i
      have hm : start.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) := by
        rw [show start.getMem (word (source n i.val)) = e1.getMem (word (source n i.val)) from rfl]
        exact e1Mem _
      rw [hm]; exact inputs i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1030 := by simpa using copied.pc
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have hat1 : h1.pc = 0x1034 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have hat2 : h2.pc = 0x1038 := by change h1.pc + 4 = _; rw [hat1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 12 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 13 (.base (.ADDI .x10 .x0 0)) (by decide) hat1 rfl) rfl rfl
  have steps := entry.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image h2 14 (.base .ECALL) (by decide) hat2 rfl)
    rfl rfl (fuel - (7 * n + 8))
  dsimp only
  rw [show fuel = (5 + 7 * n + 1 + 1) + (fuel - (7 * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs i i.isLt, fun i => copied.outputHigh i i.isLt, by dsimp; omega⟩

private theorem execute_copy1 {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess1 n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 5 * n + 8 ≤ fuel)
    (pc : s.pc = 0x1000) (ol1 : s.getReg .x14 = word 1)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination1 n 0)) (count : s.getReg .x12 = word n)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination1 n i.val)) = input i) ∧
      result.cycles = 5 * n + 8 := by
  let e0 := execInstrBr s (.ADDI .x5 .x0 2)
  let e1 := execInstrBr e0 (.BNE .x14 .x5 56)
  have e0pc : e0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have e1Regs : ∀ r, e1.getReg r = e0.getReg r := by
    intro r; dsimp only [e1, execInstrBr]; split <;> simp
  have e1Mem : ∀ a, e1.getMem a = s.getMem a := by
    intro a; dsimp only [e1, e0, execInstrBr]; split <;> simp
  have e0x5 : e0.getReg .x5 = word 2 := by
    dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_eq, ne_eq, reduceCtorEq,
      not_false_eq_true]
    rw [show MachineState.getReg s Reg.x0 = 0#64 from rfl]; decide
  have e0x14 : e0.getReg .x14 = word 1 := by
    dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
    exact ol1
  have hne : e0.getReg .x14 ≠ e0.getReg .x5 := by
    rw [e0x14, e0x5]; exact encoded_ne (by decide) (by decide) (by decide)
  have e1pc : e1.pc = 0x103c := by
    simp [e1, execInstrBr, hne, MachineState.setPC, e0pc, signExtend13]
  have e1x10 : e1.getReg .x10 = s.getReg .x10 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
  have e1x11 : e1.getReg .x11 = s.getReg .x11 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
  have e1x12 : e1.getReg .x12 = s.getReg .x12 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
  let p1 := execInstrBr e1 (.SLLI .x6 .x12 3)
  let p2 := execInstrBr p1 (.SLLI .x29 .x12 3)
  let start := execInstrBr p2 (.ADD .x28 .x11 .x29)
  have p1pc : p1.pc = 0x1040 := by change e1.pc + 4 = _; rw [e1pc]; rfl
  have p2pc : p2.pc = 0x1044 := by change p1.pc + 4 = _; rw [p1pc]; rfl
  have startpc : start.pc = 0x1048 := by change p2.pc + 4 = _; rw [p2pc]; rfl
  have g0 : GuardedRuns regions image s e0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x5 .x0 2)) (by decide) pc rfl) rfl rfl
  have g1 : GuardedRuns regions image e0 e1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e0 1 (.base (.BNE .x14 .x5 56)) (by decide) e0pc rfl) rfl rfl
  have g2 : GuardedRuns regions image e1 p1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e1 15 (.base (.SLLI .x6 .x12 3)) (by decide) e1pc rfl) rfl rfl
  have g3 : GuardedRuns regions image p1 p2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p1 16 (.base (.SLLI .x29 .x12 3)) (by decide) p1pc rfl) rfl rfl
  have g4 : GuardedRuns regions image p2 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p2 17 (.base (.ADD .x28 .x11 .x29)) (by decide) p2pc rfl) rfl rfl
  have entry : GuardedRuns regions image s start 5 5 :=
    g0.thenDo g1 |>.thenDo g2 |>.thenDo g3 |>.thenDo g4
  have atZero : AtRow1 n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega)⟩
    · rw [if_pos (show 0 < n by omega)]; exact startpc
    · change e1.getReg .x12 <<< 3 = _; rw [e1x12, count, stride_shift]
    · change e1.getReg .x11 + e1.getReg .x12 <<< 3 = _
      rw [e1x11, e1x12, count, dst, stride_shift, ← BitVec.ofNat_add]
      apply congrArg word; unfold destination1; omega
    · change e1.getReg .x10 = word _; rw [e1x10]; simpa using src
    · change e1.getReg .x11 = word _; rw [e1x11]; simpa [destination1] using dst
    · intro i
      have hm : start.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) := by
        rw [show start.getMem (word (source n i.val)) = e1.getMem (word (source n i.val)) from rfl]
        exact e1Mem _
      rw [hm]; exact inputs i
  obtain ⟨finish, rows, copied⟩ := copy_rows1 access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x105c := by simpa using copied.pc
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have hat1 : h1.pc = 0x1060 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have hat2 : h2.pc = 0x1064 := by change h1.pc + 4 = _; rw [hat1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 23 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 24 (.base (.ADDI .x10 .x0 0)) (by decide) hat1 rfl) rfl rfl
  have steps := entry.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image h2 25 (.base .ECALL) (by decide) hat2 rfl)
    rfl rfl (fuel - (5 * n + 8))
  dsimp only
  rw [show fuel = (5 + 5 * n + 1 + 1) + (fuel - (5 * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs i i.isLt, by dsimp; omega⟩

/-- Extending a word with its sign word preserves its signed integer value. -/
private theorem decode_sign_extension (w : Word) :
    (w.toNat : Int) + (2 : Int)^64 * (w.sshiftRight 63).toInt = w.toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp only [BitVec.toInt_eq_toNat_cond]
  have bound := w.isLt
  split <;> norm_num at * <;> omega

/-- The variable-limb copy fits the common budget at every dimension and precision
through 64, producing the first basis column under the precision's output encoding. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 7 * n + 8 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 34359738360 1)
      (some (dimensionRegions p n image S 34359738360 1))
    result.exit = .success ∧ riscvDimensionOutput p n 34359738360 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 7 * n + 8 := by
  let initial := riscvDimensionInitial p image basis S 34359738360 1
  have hp1 : 1 ≤ p := by omega
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = DIMENSION_INPUT_BASE + 8 * (1 + n * n) := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have x14v : initial.getReg .x14 = word (outputLimbs p 34359738360 1) := rfl
  have x10v : initial.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have x12v : initial.getReg .x12 = word n := rfl
  have pcv : initial.pc = 0x1000 := rfl
  have memv : ∀ i : Fin n, initial.getMem (word (source n i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
    intro i; exact Starter.initial_firstColumn image basis hn hp S i
  have entryBits := input.2
  have olcases : outputLimbs p 34359738360 1 = 1 ∨ outputLimbs p 34359738360 1 = 2 := by
    interval_cases p <;> decide
  rcases olcases with ol | ol
  · have dstv : initial.getReg .x11 = word (destination1 n 0) := by
      show word (riscvDimensionOutputBase p n) = _
      rw [base]; apply congrArg word; unfold destination1; omega
    obtain ⟨succeeded, outputs, cycles⟩ := execute_copy1 (fuel := W) initial
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess1 hn hp hp1 ol S) pos (by omega)
      (by omega) pcv (by rw [x14v, ol]) x10v dstv x12v memv
    refine ⟨succeeded, ?_, cycles.le.trans (by omega)⟩
    funext i
    simp only [riscvDimensionOutput, ol, decodeSigned]
    have addr : riscvDimensionOutputBase p n + 8 * (i.val * 1 + 0) = destination1 n i.val := by
      rw [base]; unfold destination1; omega
    rw [addr, outputs i]
    have ent := entryBits i ⟨0, pos⟩
    have bits : riscvDimensionEntryBits p ≤ 34 := by interval_cases p <;> decide
    have entryBound : (basis i ⟨0, pos⟩).natAbs < 2^34 :=
      ent.trans_le (Nat.pow_le_pow_right (by decide) bits)
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  · have dstv : initial.getReg .x11 = word (destination n 0) := by
      show word (riscvDimensionOutputBase p n) = _
      rw [base]; apply congrArg word; unfold destination; omega
    obtain ⟨succeeded, outputs, highOutputs, cycles⟩ := execute_copy2 (fuel := W) initial
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess hn hp hp1 ol S) pos (by omega)
      (by omega) pcv (by rw [x14v, ol]) x10v dstv x12v memv
    refine ⟨succeeded, ?_, cycles.le⟩
    funext i
    simp only [riscvDimensionOutput, ol, decodeSigned, Nat.add_zero]
    have addressLow : riscvDimensionOutputBase p n + 8 * (i.val * 2) = destination n i.val := by
      rw [base]; unfold destination; omega
    have addressHigh : riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) = destination n i.val + 8 := by
      rw [base]; unfold destination; omega
    rw [addressLow, addressHigh, outputs i, highOutputs i, decode_sign_extension]
    have ent := entryBits i ⟨0, pos⟩
    have bits : riscvDimensionEntryBits p ≤ 34 := by interval_cases p <;> decide
    have entryBound : (basis i ⟨0, pos⟩).natAbs < 2^34 :=
      ent.trans_le (Nat.pow_le_pow_right (by decide) bits)
    have integer : (BitVec.ofInt 64 (basis i ⟨0, pos⟩)).toInt = basis i ⟨0, pos⟩ := by
      apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
    exact integer

end HermiteSVP.FirstColumnCopy
