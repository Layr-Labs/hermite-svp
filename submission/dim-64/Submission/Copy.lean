import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Copy each signed input word and sign-extend it into its two-word output slot.
The loop terminates when the output pointer reaches the precomputed end address
`a1 + 16*k`, avoiding a separate loop counter. -/
def image : Image := ⟨[
  0x00200293, -- 0
  0x16571E63, -- 1
  0x00361313, -- 2
  0x00461E93, -- 3
  0x01D58E33, -- 4
  0x0F000F13, -- 5
  0x41EE0DB3, -- 6
  0x12BDEC63, -- 7
  0x00853383, -- 8
  0x00650533, -- 9
  0x0075B023, -- 10
  0x43F3D393, -- 11
  0x0075B423, -- 12
  0x00853383, -- 13
  0x00650533, -- 14
  0x0075B823, -- 15
  0x43F3D393, -- 16
  0x0075BC23, -- 17
  0x00853383, -- 18
  0x00650533, -- 19
  0x0275B023, -- 20
  0x43F3D393, -- 21
  0x0275B423, -- 22
  0x00853383, -- 23
  0x00650533, -- 24
  0x0275B823, -- 25
  0x43F3D393, -- 26
  0x0275BC23, -- 27
  0x00853383, -- 28
  0x00650533, -- 29
  0x0475B023, -- 30
  0x43F3D393, -- 31
  0x0475B423, -- 32
  0x00853383, -- 33
  0x00650533, -- 34
  0x0475B823, -- 35
  0x43F3D393, -- 36
  0x0475BC23, -- 37
  0x00853383, -- 38
  0x00650533, -- 39
  0x0675B023, -- 40
  0x43F3D393, -- 41
  0x0675B423, -- 42
  0x00853383, -- 43
  0x00650533, -- 44
  0x0675B823, -- 45
  0x43F3D393, -- 46
  0x0675BC23, -- 47
  0x00853383, -- 48
  0x00650533, -- 49
  0x0875B023, -- 50
  0x43F3D393, -- 51
  0x0875B423, -- 52
  0x00853383, -- 53
  0x00650533, -- 54
  0x0875B823, -- 55
  0x43F3D393, -- 56
  0x0875BC23, -- 57
  0x00853383, -- 58
  0x00650533, -- 59
  0x0A75B023, -- 60
  0x43F3D393, -- 61
  0x0A75B423, -- 62
  0x00853383, -- 63
  0x00650533, -- 64
  0x0A75B823, -- 65
  0x43F3D393, -- 66
  0x0A75BC23, -- 67
  0x00853383, -- 68
  0x00650533, -- 69
  0x0C75B023, -- 70
  0x43F3D393, -- 71
  0x0C75B423, -- 72
  0x00853383, -- 73
  0x00650533, -- 74
  0x0C75B823, -- 75
  0x43F3D393, -- 76
  0x0C75BC23, -- 77
  0x00853383, -- 78
  0x00650533, -- 79
  0x0E75B023, -- 80
  0x43F3D393, -- 81
  0x0E75B423, -- 82
  0x0F058593, -- 83
  0xECBDF8E3, -- 84
  0x03C58063, -- 85
  0x00853383, -- 86
  0x0075B023, -- 87
  0x43F3D393, -- 88
  0x0075B423, -- 89
  0x00650533, -- 90
  0x01058593, -- 91
  0xFFC594E3, -- 92
  0x00100293, -- 93
  0x00000513, -- 94
  0x00000073, -- 95
  0x00361313, -- 96
  0x00361E93, -- 97
  0x01D58E33, -- 98
  0x00853383, -- 99
  0x0075B023, -- 100
  0x00650533, -- 101
  0x00858593, -- 102
  0xFFC598E3, -- 103
  0x00100293, -- 104
  0x00000513, -- 105
  0x00000073 -- 106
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

/-- Control and memory at the row boundary. All source words are preserved.
The copied prefix of the output holds exactly the corresponding source words. -/

private def destination1 (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * row

private theorem address_bounds1 {n i j : Nat} (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination1 n j ∧ destination1 n j + 8 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destination1 DIMENSION_INPUT_BASE MEMORY_BYTES
  omega


private theorem destination1_aligned (n row : Nat) : destination1 n row % 8 = 0 := by
  unfold destination1 DIMENSION_INPUT_BASE
  omega

/-- Two-limb access set: load each source word, store both output limbs. -/

private structure CopyAccess1 (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, regions.permits image (word (destination1 n i)).toNat 8 true = true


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


private theorem read_write_separate1 {n i j : Nat} (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination1 n j) := by
  obtain ⟨h, h64⟩ := address_bounds1 dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)


private theorem destination1_lt {n j : Nat} (dims : n ≤ 64) (hj : j ≤ n) :
    destination1 n j < 2 ^ 64 := by
  have hsq : n * n ≤ 64 * 64 := Nat.mul_le_mul dims dims
  unfold destination1 DIMENSION_INPUT_BASE
  omega


private theorem destination1_word_ne {n a b : Nat} (dims : n ≤ 64) (ha : a ≤ n) (hb : b ≤ n)
    (hab : a ≠ b) : word (destination1 n a) ≠ word (destination1 n b) := by
  apply encoded_ne (destination1_lt dims ha) (destination1_lt dims hb)
  unfold destination1; omega

/-! ## Two-limb loop (output limb count 2) -/

private structure QuadMid (n index j : Nat) (fe : Word) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = 0x1020 + 20 * j
  stride : s.getReg .x6 = word (8 * n)
  fastend : s.getReg .x27 = fe
  aend : s.getReg .x28 = word (destination n n)
  dst : s.getReg .x11 = word (destination n index)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + j)))
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index + j → s.getMem (word (destination n i.val)) = input i
  outputHigh : ∀ i : Fin n, i.val < index + j → s.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63

private theorem coord0 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 0 < n) (row : QuadMid n index 0 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 1 fe input next := by
  have hk : index < n := by omega
  have rsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index)) := by
    have h := row.src; simpa using h
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 0)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 8)
  have pc : s.pc = 0x1020 := row.pc
  have at1 : s1.pc = 0x1024 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1028 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x102c := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1030 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index)) := by
    rw [rsrc]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 0#64 = word (destination n (index)) := by
    rw [row.dst, BitVec.add_zero]
  have dhi : s.getReg .x11 + 8 = word (destination n (index) + 8) := by
    rw [row.dst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 0#64) 8 = true := by
    change accessValid (s.getReg .x11 + 0#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 8) 8 = true := by
    change accessValid (s.getReg .x11 + 8) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 8 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 9 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 10 (.base (.SD .x11 .x7 0)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [dlo]; exact access.store (index) hk
    change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 11 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 12 (.base (.SD .x11 .x7 8)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 8).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 8).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index) hk
    change (if accessValid (s4.getReg .x11 + 8) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index) + 8) then (input (⟨index, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index)) then input (⟨index, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 8) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [rsrc, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index
    · have heq : i = (⟨index, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index
    · have heq : i = (⟨index, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord1 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 1 < n) (row : QuadMid n index 1 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 2 fe input next := by
  have hk : index + 1 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 16)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 24)
  have pc : s.pc = 0x1034 := row.pc
  have at1 : s1.pc = 0x1038 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x103c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1040 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1044 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 1)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 16#64 = word (destination n (index + 1)) := by
    rw [row.dst]
    change word (destination n index) + 16#64 = _
    rw [show (16#64 : Word) = word 16 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 24 = word (destination n (index + 1) + 8) := by
    rw [row.dst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 16#64) 8 = true := by
    change accessValid (s.getReg .x11 + 16#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 24) 8 = true := by
    change accessValid (s.getReg .x11 + 24) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 13 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 1) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 14 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 15 (.base (.SD .x11 .x7 16)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 16#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 16#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 1) hk
    change (if accessValid (s2.getReg .x11 + 16#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 16 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 17 (.base (.SD .x11 .x7 24)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 24).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 24).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 1) hk
    change (if accessValid (s4.getReg .x11 + 24) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 1) + 8) then (input (⟨index + 1, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 1)) then input (⟨index + 1, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 16#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 24) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 1, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 1 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 1) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 1
    · have heq : i = (⟨index + 1, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 1
    · have heq : i = (⟨index + 1, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord2 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 2 < n) (row : QuadMid n index 2 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 3 fe input next := by
  have hk : index + 2 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 32)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 40)
  have pc : s.pc = 0x1048 := row.pc
  have at1 : s1.pc = 0x104c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1050 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1054 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1058 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 2)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 32#64 = word (destination n (index + 2)) := by
    rw [row.dst]
    change word (destination n index) + 32#64 = _
    rw [show (32#64 : Word) = word 32 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 40 = word (destination n (index + 2) + 8) := by
    rw [row.dst]; change word _ + word 40 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 32#64) 8 = true := by
    change accessValid (s.getReg .x11 + 32#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 40) 8 = true := by
    change accessValid (s.getReg .x11 + 40) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 18 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 2) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 19 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 20 (.base (.SD .x11 .x7 32)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 32#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 32#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 2) hk
    change (if accessValid (s2.getReg .x11 + 32#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 21 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 22 (.base (.SD .x11 .x7 40)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 40).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 40).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 2) hk
    change (if accessValid (s4.getReg .x11 + 40) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 2) + 8) then (input (⟨index + 2, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 2)) then input (⟨index + 2, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 32#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 40) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 2, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 2 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 2) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 2
    · have heq : i = (⟨index + 2, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 2
    · have heq : i = (⟨index + 2, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord3 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 3 < n) (row : QuadMid n index 3 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 4 fe input next := by
  have hk : index + 3 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 48)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 56)
  have pc : s.pc = 0x105c := row.pc
  have at1 : s1.pc = 0x1060 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1064 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1068 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x106c := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 3)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 48#64 = word (destination n (index + 3)) := by
    rw [row.dst]
    change word (destination n index) + 48#64 = _
    rw [show (48#64 : Word) = word 48 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 56 = word (destination n (index + 3) + 8) := by
    rw [row.dst]; change word _ + word 56 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 48#64) 8 = true := by
    change accessValid (s.getReg .x11 + 48#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 56) 8 = true := by
    change accessValid (s.getReg .x11 + 56) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 23 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 3) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 24 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 25 (.base (.SD .x11 .x7 48)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 48#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 48#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 3) hk
    change (if accessValid (s2.getReg .x11 + 48#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 26 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 27 (.base (.SD .x11 .x7 56)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 56).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 56).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 3) hk
    change (if accessValid (s4.getReg .x11 + 56) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 3) + 8) then (input (⟨index + 3, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 3)) then input (⟨index + 3, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 48#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 56) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 3, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 3 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 3) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 3
    · have heq : i = (⟨index + 3, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 3
    · have heq : i = (⟨index + 3, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord4 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 4 < n) (row : QuadMid n index 4 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 5 fe input next := by
  have hk : index + 4 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 64)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 72)
  have pc : s.pc = 0x1070 := row.pc
  have at1 : s1.pc = 0x1074 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1078 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x107c := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1080 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 4)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 64#64 = word (destination n (index + 4)) := by
    rw [row.dst]
    change word (destination n index) + 64#64 = _
    rw [show (64#64 : Word) = word 64 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 72 = word (destination n (index + 4) + 8) := by
    rw [row.dst]; change word _ + word 72 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 64#64) 8 = true := by
    change accessValid (s.getReg .x11 + 64#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 72) 8 = true := by
    change accessValid (s.getReg .x11 + 72) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 28 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 4) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 29 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 30 (.base (.SD .x11 .x7 64)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 64#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 64#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 4) hk
    change (if accessValid (s2.getReg .x11 + 64#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 31 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 32 (.base (.SD .x11 .x7 72)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 72).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 72).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 4) hk
    change (if accessValid (s4.getReg .x11 + 72) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 4) + 8) then (input (⟨index + 4, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 4)) then input (⟨index + 4, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 64#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 72) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 4, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 4 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 4) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 4
    · have heq : i = (⟨index + 4, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 4
    · have heq : i = (⟨index + 4, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord5 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 5 < n) (row : QuadMid n index 5 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 6 fe input next := by
  have hk : index + 5 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 80)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 88)
  have pc : s.pc = 0x1084 := row.pc
  have at1 : s1.pc = 0x1088 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x108c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1090 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1094 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 5)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 80#64 = word (destination n (index + 5)) := by
    rw [row.dst]
    change word (destination n index) + 80#64 = _
    rw [show (80#64 : Word) = word 80 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 88 = word (destination n (index + 5) + 8) := by
    rw [row.dst]; change word _ + word 88 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 80#64) 8 = true := by
    change accessValid (s.getReg .x11 + 80#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 88) 8 = true := by
    change accessValid (s.getReg .x11 + 88) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 33 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 5) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 34 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 35 (.base (.SD .x11 .x7 80)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 80#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 80#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 5) hk
    change (if accessValid (s2.getReg .x11 + 80#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 36 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 37 (.base (.SD .x11 .x7 88)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 88).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 88).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 5) hk
    change (if accessValid (s4.getReg .x11 + 88) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 5) + 8) then (input (⟨index + 5, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 5)) then input (⟨index + 5, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 80#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 88) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 5, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 5 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 5) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 5
    · have heq : i = (⟨index + 5, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 5
    · have heq : i = (⟨index + 5, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord6 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 6 < n) (row : QuadMid n index 6 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 7 fe input next := by
  have hk : index + 6 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 96)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 104)
  have pc : s.pc = 0x1098 := row.pc
  have at1 : s1.pc = 0x109c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x10a0 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x10a4 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x10a8 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 6)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 96#64 = word (destination n (index + 6)) := by
    rw [row.dst]
    change word (destination n index) + 96#64 = _
    rw [show (96#64 : Word) = word 96 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 104 = word (destination n (index + 6) + 8) := by
    rw [row.dst]; change word _ + word 104 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 96#64) 8 = true := by
    change accessValid (s.getReg .x11 + 96#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 104) 8 = true := by
    change accessValid (s.getReg .x11 + 104) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 38 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 6) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 39 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 40 (.base (.SD .x11 .x7 96)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 96#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 96#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 6) hk
    change (if accessValid (s2.getReg .x11 + 96#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 41 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 42 (.base (.SD .x11 .x7 104)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 104).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 104).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 6) hk
    change (if accessValid (s4.getReg .x11 + 104) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 6) + 8) then (input (⟨index + 6, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 6)) then input (⟨index + 6, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 96#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 104) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 6, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 6 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 6) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 6
    · have heq : i = (⟨index + 6, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 6
    · have heq : i = (⟨index + 6, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord7 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 7 < n) (row : QuadMid n index 7 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 8 fe input next := by
  have hk : index + 7 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 112)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 120)
  have pc : s.pc = 0x10ac := row.pc
  have at1 : s1.pc = 0x10b0 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x10b4 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x10b8 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x10bc := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 7)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 112#64 = word (destination n (index + 7)) := by
    rw [row.dst]
    change word (destination n index) + 112#64 = _
    rw [show (112#64 : Word) = word 112 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 120 = word (destination n (index + 7) + 8) := by
    rw [row.dst]; change word _ + word 120 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 112#64) 8 = true := by
    change accessValid (s.getReg .x11 + 112#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 120) 8 = true := by
    change accessValid (s.getReg .x11 + 120) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 43 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 7) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 44 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 45 (.base (.SD .x11 .x7 112)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 112#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 112#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 7) hk
    change (if accessValid (s2.getReg .x11 + 112#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 46 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 47 (.base (.SD .x11 .x7 120)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 120).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 120).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 7) hk
    change (if accessValid (s4.getReg .x11 + 120) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 7) + 8) then (input (⟨index + 7, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 7)) then input (⟨index + 7, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 112#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 120) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 7, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 7 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 7) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 7
    · have heq : i = (⟨index + 7, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 7
    · have heq : i = (⟨index + 7, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord8 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 8 < n) (row : QuadMid n index 8 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 9 fe input next := by
  have hk : index + 8 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 128)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 136)
  have pc : s.pc = 0x10c0 := row.pc
  have at1 : s1.pc = 0x10c4 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x10c8 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x10cc := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x10d0 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 8)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 128#64 = word (destination n (index + 8)) := by
    rw [row.dst]
    change word (destination n index) + 128#64 = _
    rw [show (128#64 : Word) = word 128 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 136 = word (destination n (index + 8) + 8) := by
    rw [row.dst]; change word _ + word 136 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 128#64) 8 = true := by
    change accessValid (s.getReg .x11 + 128#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 136) 8 = true := by
    change accessValid (s.getReg .x11 + 136) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 48 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 8) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 49 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 50 (.base (.SD .x11 .x7 128)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 128#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 128#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 8) hk
    change (if accessValid (s2.getReg .x11 + 128#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 51 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 52 (.base (.SD .x11 .x7 136)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 136).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 136).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 8) hk
    change (if accessValid (s4.getReg .x11 + 136) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 8) + 8) then (input (⟨index + 8, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 8)) then input (⟨index + 8, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 128#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 136) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 8, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 8 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 8) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 8
    · have heq : i = (⟨index + 8, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 8
    · have heq : i = (⟨index + 8, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord9 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 9 < n) (row : QuadMid n index 9 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 10 fe input next := by
  have hk : index + 9 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 144)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 152)
  have pc : s.pc = 0x10d4 := row.pc
  have at1 : s1.pc = 0x10d8 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x10dc := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x10e0 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x10e4 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 9)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 144#64 = word (destination n (index + 9)) := by
    rw [row.dst]
    change word (destination n index) + 144#64 = _
    rw [show (144#64 : Word) = word 144 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 152 = word (destination n (index + 9) + 8) := by
    rw [row.dst]; change word _ + word 152 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 144#64) 8 = true := by
    change accessValid (s.getReg .x11 + 144#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 152) 8 = true := by
    change accessValid (s.getReg .x11 + 152) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 53 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 9) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 54 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 55 (.base (.SD .x11 .x7 144)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 144#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 144#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 9) hk
    change (if accessValid (s2.getReg .x11 + 144#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 56 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 57 (.base (.SD .x11 .x7 152)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 152).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 152).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 9) hk
    change (if accessValid (s4.getReg .x11 + 152) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 9) + 8) then (input (⟨index + 9, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 9)) then input (⟨index + 9, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 144#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 152) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 9, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 9 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 9) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 9
    · have heq : i = (⟨index + 9, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 9
    · have heq : i = (⟨index + 9, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord10 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 10 < n) (row : QuadMid n index 10 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 11 fe input next := by
  have hk : index + 10 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 160)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 168)
  have pc : s.pc = 0x10e8 := row.pc
  have at1 : s1.pc = 0x10ec := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x10f0 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x10f4 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x10f8 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 10)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 160#64 = word (destination n (index + 10)) := by
    rw [row.dst]
    change word (destination n index) + 160#64 = _
    rw [show (160#64 : Word) = word 160 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 168 = word (destination n (index + 10) + 8) := by
    rw [row.dst]; change word _ + word 168 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 160#64) 8 = true := by
    change accessValid (s.getReg .x11 + 160#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 168) 8 = true := by
    change accessValid (s.getReg .x11 + 168) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 58 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 10) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 59 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 60 (.base (.SD .x11 .x7 160)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 160#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 160#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 10) hk
    change (if accessValid (s2.getReg .x11 + 160#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 61 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 62 (.base (.SD .x11 .x7 168)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 168).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 168).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 10) hk
    change (if accessValid (s4.getReg .x11 + 168) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 10) + 8) then (input (⟨index + 10, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 10)) then input (⟨index + 10, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 160#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 168) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 10, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 10 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 10) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 10
    · have heq : i = (⟨index + 10, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 10
    · have heq : i = (⟨index + 10, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord11 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 11 < n) (row : QuadMid n index 11 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 12 fe input next := by
  have hk : index + 11 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 176)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 184)
  have pc : s.pc = 0x10fc := row.pc
  have at1 : s1.pc = 0x1100 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1104 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1108 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x110c := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 11)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 176#64 = word (destination n (index + 11)) := by
    rw [row.dst]
    change word (destination n index) + 176#64 = _
    rw [show (176#64 : Word) = word 176 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 184 = word (destination n (index + 11) + 8) := by
    rw [row.dst]; change word _ + word 184 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 176#64) 8 = true := by
    change accessValid (s.getReg .x11 + 176#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 184) 8 = true := by
    change accessValid (s.getReg .x11 + 184) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 63 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 11) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 64 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 65 (.base (.SD .x11 .x7 176)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 176#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 176#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 11) hk
    change (if accessValid (s2.getReg .x11 + 176#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 66 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 67 (.base (.SD .x11 .x7 184)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 184).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 184).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 11) hk
    change (if accessValid (s4.getReg .x11 + 184) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 11) + 8) then (input (⟨index + 11, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 11)) then input (⟨index + 11, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 176#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 184) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 11, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 11 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 11) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 11
    · have heq : i = (⟨index + 11, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 11
    · have heq : i = (⟨index + 11, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord12 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 12 < n) (row : QuadMid n index 12 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 13 fe input next := by
  have hk : index + 12 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 192)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 200)
  have pc : s.pc = 0x1110 := row.pc
  have at1 : s1.pc = 0x1114 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1118 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x111c := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1120 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 12)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 192#64 = word (destination n (index + 12)) := by
    rw [row.dst]
    change word (destination n index) + 192#64 = _
    rw [show (192#64 : Word) = word 192 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 200 = word (destination n (index + 12) + 8) := by
    rw [row.dst]; change word _ + word 200 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 192#64) 8 = true := by
    change accessValid (s.getReg .x11 + 192#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 200) 8 = true := by
    change accessValid (s.getReg .x11 + 200) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 68 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 12) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 69 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 70 (.base (.SD .x11 .x7 192)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 192#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 192#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 12) hk
    change (if accessValid (s2.getReg .x11 + 192#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 71 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 72 (.base (.SD .x11 .x7 200)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 200).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 200).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 12) hk
    change (if accessValid (s4.getReg .x11 + 200) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 12) + 8) then (input (⟨index + 12, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 12)) then input (⟨index + 12, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 192#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 200) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 12, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 12 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 12) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 12
    · have heq : i = (⟨index + 12, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 12
    · have heq : i = (⟨index + 12, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord13 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 13 < n) (row : QuadMid n index 13 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 14 fe input next := by
  have hk : index + 13 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 208)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 216)
  have pc : s.pc = 0x1124 := row.pc
  have at1 : s1.pc = 0x1128 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x112c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1130 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1134 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 13)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 208#64 = word (destination n (index + 13)) := by
    rw [row.dst]
    change word (destination n index) + 208#64 = _
    rw [show (208#64 : Word) = word 208 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 216 = word (destination n (index + 13) + 8) := by
    rw [row.dst]; change word _ + word 216 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 208#64) 8 = true := by
    change accessValid (s.getReg .x11 + 208#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 216) 8 = true := by
    change accessValid (s.getReg .x11 + 216) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 73 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 13) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 74 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 75 (.base (.SD .x11 .x7 208)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 208#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 208#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 13) hk
    change (if accessValid (s2.getReg .x11 + 208#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 76 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 77 (.base (.SD .x11 .x7 216)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 216).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 216).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 13) hk
    change (if accessValid (s4.getReg .x11 + 216) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 13) + 8) then (input (⟨index + 13, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 13)) then input (⟨index + 13, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 208#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 216) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 13, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 13 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 13) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 13
    · have heq : i = (⟨index + 13, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 13
    · have heq : i = (⟨index + 13, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem coord14 {n index : Nat} {fe : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 14 < n) (row : QuadMid n index 14 fe input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 15 fe input next := by
  have hk : index + 14 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 224)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 232)
  have pc : s.pc = 0x1138 := row.pc
  have at1 : s1.pc = 0x113c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1140 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1144 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1148 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source n (index + 14)) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dlo : s.getReg .x11 + 224#64 = word (destination n (index + 14)) := by
    rw [row.dst]
    change word (destination n index) + 224#64 = _
    rw [show (224#64 : Word) = word 224 from rfl, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; omega
  have dhi : s.getReg .x11 + 232 = word (destination n (index + 14) + 8) := by
    rw [row.dst]; change word _ + word 232 = _
    rw [← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hk hk
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11 + 224#64) 8 = true := by
    change accessValid (s.getReg .x11 + 224#64) 8 = true
    rw [dlo]; exact access_word (by omega) (destination_aligned _ _)
  have highOK : accessValid (s4.getReg .x11 + 232) 8 = true := by
    change accessValid (s.getReg .x11 + 232) 8 = true
    rw [dhi]; exact access_word (by omega) (by unfold destination DIMENSION_INPUT_BASE; omega)
  have r1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 78 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 14) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 79 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 80 (.base (.SD .x11 .x7 224)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 224#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 224#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 14) hk
    change (if accessValid (s2.getReg .x11 + 224#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 81 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 82 (.base (.SD .x11 .x7 232)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 232).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 232).toNat 8 true = true
      rw [dhi]; exact access.storeHigh (index + 14) hk
    change (if accessValid (s4.getReg .x11 + 232) 8 then some next else none) = _
    rw [highOK]; rfl
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n (index + 14) + 8) then (input (⟨index + 14, hk⟩ : Fin n)).sshiftRight 63
      else if a = word (destination n (index + 14)) then input (⟨index + 14, hk⟩ : Fin n) else s.getMem a := by
    change ((s.setMem (s.getReg .x11 + 224#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 232) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, dlo, dhi, srcWord, row.inputs (⟨index + 14, hk⟩ : Fin n)]
  have different (i : Fin n) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
      (hne : i.val ≠ index + 14 ∨ limb ≠ other) :
      word (destination n i.val + 8 * limb) ≠ word (destination n (index + 14) + 8 * other) := by
    have bound := (address_bounds dims hk i.isLt).2
    unfold MEMORY_BYTES at bound inMemory
    apply encoded_ne (by omega) (by omega)
    unfold destination; omega
  refine ⟨next, by simpa using r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s4.pc + 4 = _; rw [at4]; decide
  · change s.getReg .x6 = _; exact row.stride
  · change s.getReg .x27 = _; exact row.fastend
  · change s.getReg .x28 = _; exact row.aend
  · change s.getReg .x11 = _; exact row.dst
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    rw [nextMem]
    have h0 := read_write_separate dims i.isLt hk 0 (by decide)
    have h1 := read_write_separate dims i.isLt hk 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [if_neg h1, if_neg h0, row.inputs]
  · intro i earlier
    have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
    rw [nextMem, if_neg cross]
    by_cases same : i.val = index + 14
    · have heq : i = (⟨index + 14, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero] at ne
      rw [if_neg ne, row.outputs i (by omega)]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index + 14
    · have heq : i = (⟨index + 14, hk⟩ : Fin n) := Fin.ext same
      subst heq; rw [if_pos rfl]
    · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
      have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
      rw [if_neg ne1, if_neg ne0, row.outputHigh i (by omega)]

private theorem word_sub (a b : Nat) (hba : b ≤ a) (ha : a < 2^64) : word a - word b = word (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2^64 by omega), Nat.mod_eq_of_lt (show a - b < 2^64 by omega)]
  omega

private theorem word_ult (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    BitVec.ult (word a) (word b) = decide (a < b) := by
  simp only [BitVec.ult, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem fastend_ult {n m : Nat} (dims : n ≤ 64) (hm : m ≤ n) :
    BitVec.ult (word (destination n n - 16 * 15)) (word (destination n m)) = decide (n < m + 15) := by
  have sq : n * n ≤ 64 * 64 := Nat.mul_le_mul dims dims
  rw [word_ult _ _ (by unfold destination DIMENSION_INPUT_BASE; omega)
       (by unfold destination DIMENSION_INPUT_BASE; omega)]
  have h : (destination n n - 16 * 15 < destination n m) ↔ (n < m + 15) := by unfold destination; omega
  simp only [h]



private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1158 else 0x1174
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
  have pc : s.pc = 0x1158 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x115c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1160 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1164 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1168 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x116c := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x1170 := by change s5.pc + 4 = _; rw [at5]; rfl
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
    apply GuardedRuns.ordinary (fetch_of_code image s 86 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 87 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.store index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have extend : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 88 (.base (.SRAI .x7 .x7 63)) (by decide) at2 rfl) rfl rfl
  have storeHigh : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 89 (.base (.SD .x11 .x7 8)) (by decide) at3 rfl)
    · change regions.permits image (s.getReg .x11 + 8).toNat 8 true = true
      rw [highWord]; exact access.storeHigh index hi
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [highOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 90 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 91 (.base (.ADDI .x11 .x11 16)) (by decide) at5 rfl) rfl rfl
  have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 92 (.base (.BNE .x11 .x28 (-24))) (by decide) at6 rfl) rfl rfl
  refine ⟨next, load.thenDo store |>.thenDo extend |>.thenDo storeHigh |>.thenDo advanceSrc
    |>.thenDo advanceDst |>.thenDo branch, ?_⟩
  have dstVal : s6.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 16 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have aendVal : s6.getReg .x28 = word (destination n n) := by
    change s.getReg .x28 = _; exact row.aend
  have nextPC : next.pc = if index + 1 < n then 0x1158 else 0x1174 := by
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

/-- Compose the checked eight-instruction loop one row at a time. -/

private theorem copy_rows_from {n base : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (initial : AtRow n base input start) (j : Nat) (hj : base + j ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (7 * j) (7 * j) ∧ AtRow n (base + j) input finish := by
  induction j with
  | zero => exact ⟨start, by simpa using GuardedRuns.zero _ _ _, by simpa using initial⟩
  | succ j ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (show base + j < n by omega) row
    refine ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, ?_⟩
    simpa only [Nat.add_succ] using row'




private structure FastRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index + 15 ≤ n then 0x1020 else 0x1154
  stride : s.getReg .x6 = word (8 * n)
  fastend : s.getReg .x27 = word (destination n n - 240)
  aend : s.getReg .x28 = word (destination n n)
  dst : s.getReg .x11 = word (destination n index)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i
  outputHigh : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63

private theorem hept_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 15 ≤ n) (row : FastRow n index input s) :
    ∃ next, GuardedRuns regions image s next 77 77 ∧ FastRow n (index + 15) input next := by
  have feq : word (destination n n - 240) = word (destination n n - 16 * 15) := by norm_num
  have qm0 : QuadMid n index 0 (word (destination n n - 240)) input s :=
    ⟨by rw [row.pc, if_pos hik]; decide, row.stride, row.fastend, row.aend, row.dst, row.src,
     row.inputs, row.outputs, row.outputHigh⟩
  obtain ⟨m1, g1, q1⟩ := coord0 access dims (by omega) qm0
  obtain ⟨m2, g2, q2⟩ := coord1 access dims (by omega) q1
  obtain ⟨m3, g3, q3⟩ := coord2 access dims (by omega) q2
  obtain ⟨m4, g4, q4⟩ := coord3 access dims (by omega) q3
  obtain ⟨m5, g5, q5⟩ := coord4 access dims (by omega) q4
  obtain ⟨m6, g6, q6⟩ := coord5 access dims (by omega) q5
  obtain ⟨m15, g7, q15⟩ := coord6 access dims (by omega) q6
  obtain ⟨m8, g8, q8⟩ := coord7 access dims (by omega) q15
  obtain ⟨m9, g9, q9⟩ := coord8 access dims (by omega) q8
  obtain ⟨m10, g10, q10⟩ := coord9 access dims (by omega) q9
  obtain ⟨m11, g11, q11⟩ := coord10 access dims (by omega) q10
  obtain ⟨m12, g12, q12⟩ := coord11 access dims (by omega) q11
  obtain ⟨m13, g13, q13⟩ := coord12 access dims (by omega) q12
  obtain ⟨m14, g14, q14⟩ := coord13 access dims (by omega) q13
  obtain ⟨m15, g15, q15⟩ := coord14 access dims (by omega) q14
  let s_addi := execInstrBr m15 (.ADDI .x11 .x11 240)
  let next := execInstrBr s_addi (.BGEU .x27 .x11 (-304))
  have mpc : m15.pc = 0x114c := q15.pc
  have at_addi : s_addi.pc = 0x1150 := by change m15.pc + 4 = _; rw [mpc]; rfl
  have g_addi : GuardedRuns regions image m15 s_addi 1 1 := GuardedRuns.ordinary
    (fetch_of_code image m15 83 (.base (.ADDI .x11 .x11 240)) (by decide) mpc rfl) rfl rfl
  have g_br : GuardedRuns regions image s_addi next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s_addi 84 (.base (.BGEU .x27 .x11 (-304))) (by decide) at_addi rfl) rfl rfl
  have dstVal : s_addi.getReg .x11 = word (destination n (index + 15)) := by
    change m15.getReg .x11 + word 240 = _
    rw [q15.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have feVal : s_addi.getReg .x27 = word (destination n n - 240) := by
    change m15.getReg .x27 = _; exact q15.fastend
  have hult : BitVec.ult (s_addi.getReg .x27) (s_addi.getReg .x11) = decide (n < (index + 15) + 15) := by
    rw [feVal, dstVal, feq]; exact fastend_ult dims (by omega)
  have nextPC : next.pc = if (index + 15) + 15 ≤ n then 0x1020 else 0x1154 := by
    by_cases more : (index + 15) + 15 ≤ n
    · have huf : BitVec.ult (s_addi.getReg .x27) (s_addi.getReg .x11) = false := by
        rw [hult]; simp only [decide_eq_false_iff_not]; omega
      simp [next, execInstrBr, huf, more, MachineState.setPC, at_addi, signExtend13]
    · have hut : BitVec.ult (s_addi.getReg .x27) (s_addi.getReg .x11) = true := by
        rw [hult]; simp only [decide_eq_true_eq]; omega
      simp [next, execInstrBr, hut, more, MachineState.setPC, at_addi]
  have nextRegs (r : Reg) : next.getReg r = s_addi.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = s_addi.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp
  refine ⟨next, by simpa using (g1 |>.thenDo g2 |>.thenDo g3 |>.thenDo g4 |>.thenDo g5 |>.thenDo g6 |>.thenDo g7 |>.thenDo g8 |>.thenDo g9 |>.thenDo g10 |>.thenDo g11 |>.thenDo g12 |>.thenDo g13 |>.thenDo g14 |>.thenDo g15 |>.thenDo g_addi |>.thenDo g_br),
    nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; change m15.getReg .x6 = _; exact q15.stride
  · rw [nextRegs]; exact feVal
  · rw [nextRegs]; change m15.getReg .x28 = _; exact q15.aend
  · rw [nextRegs]; exact dstVal
  · rw [nextRegs]; change m15.getReg .x10 = _; exact q15.src
  · intro i; rw [nextMem]; exact q15.inputs i
  · intro i hlt; rw [nextMem]; exact q15.outputs i (by omega)
  · intro i hlt; rw [nextMem]; exact q15.outputHigh i (by omega)

private theorem copy_hepts {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (initial : FastRow n 0 input start) (g : Nat) (hg : 15 * g ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (77 * g) (77 * g) ∧ FastRow n (15 * g) input finish := by
  induction g with
  | zero => exact ⟨start, by simpa using GuardedRuns.zero _ _ _, by simpa using initial⟩
  | succ g ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := hept_step access dims (by omega) row
    refine ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, ?_⟩
    simpa only [Nat.mul_succ] using row'

private theorem tail_entry {n index : Nat} {input : Fin n → Word} {w : State}
    {regions : MemoryRegions} (dims : n ≤ 64) (hfast : ¬ (index + 15 ≤ n)) (hle : index ≤ n)
    (row : FastRow n index input w) :
    ∃ next, GuardedRuns regions image w next 1 1 ∧ AtRow n index input next := by
  have wpc : w.pc = 0x1154 := by have h := row.pc; rwa [if_neg hfast] at h
  let next := execInstrBr w (.BEQ .x11 .x28 32)
  have g1 : GuardedRuns regions image w next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image w 85 (.base (.BEQ .x11 .x28 32)) (by decide) wpc rfl) rfl rfl
  have dstVal : w.getReg .x11 = word (destination n index) := row.dst
  have aendVal : w.getReg .x28 = word (destination n n) := row.aend
  have nextRegs (r : Reg) : next.getReg r = w.getReg r := by dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = w.getMem a := by dsimp [next, execInstrBr]; split <;> simp
  refine ⟨next, g1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases more : index < n
    · have ne : w.getReg .x11 ≠ w.getReg .x28 := by
        rw [dstVal, aendVal]; exact destination_word_ne dims (by omega) (le_refl n) (by omega)
      simp [next, execInstrBr, ne, more, MachineState.setPC, wpc, signExtend13]
    · have eqn : index = n := by omega
      have heq : w.getReg .x11 = w.getReg .x28 := by rw [dstVal, aendVal, eqn]
      simp [next, execInstrBr, heq, more, MachineState.setPC, wpc, signExtend13]
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; exact aendVal
  · rw [nextRegs]; exact row.src
  · rw [nextRegs]; exact dstVal
  · intro i; rw [nextMem]; exact row.inputs i
  · intro i hlt; rw [nextMem]; exact row.outputs i hlt
  · intro i hlt; rw [nextMem]; exact row.outputHigh i hlt

private structure AtRow1 (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x118c else 0x11a0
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
  have pc : s.pc = 0x118c := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1190 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1194 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1198 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x119c := by change s3.pc + 4 = _; rw [at3]; rfl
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
    apply GuardedRuns.ordinary (fetch_of_code image s 99 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 100 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.store index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have advanceSrc : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 101 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 102 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have branch : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 103 (.base (.BNE .x11 .x28 (-16))) (by decide) at4 rfl) rfl rfl
  refine ⟨next, load.thenDo store |>.thenDo advanceSrc |>.thenDo advanceDst |>.thenDo branch, ?_⟩
  have dstVal : s4.getReg .x11 = word (destination1 n (index + 1)) := by
    change s.getReg .x11 + word 8 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination1; omega
  have aendVal : s4.getReg .x28 = word (destination1 n n) := by
    change s.getReg .x28 = _; exact row.aend
  have nextPC : next.pc = if index + 1 < n then 0x118c else 0x11a0 := by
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
    (enough : 77 * (n / 15) + 7 * (n % 15) + 12 ≤ fuel)
    (pc : s.pc = 0x1000) (ol2 : s.getReg .x14 = word 2)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63) ∧
      result.cycles = 77 * (n / 15) + 7 * (n % 15) + 12 := by
  set fl := 15 * (n / 15) with hfl_def
  have hfln : fl ≤ n := by omega
  have sq : n * n ≤ 64 * 64 := Nat.mul_le_mul dims dims
  -- dispatch: addi x5,x0,2 ; bne x14,x5 (2-limb falls through)
  let e0 := execInstrBr s (.ADDI .x5 .x0 2)
  let e1 := execInstrBr e0 (.BNE .x14 .x5 380)
  have e0pc : e0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have e1Regs : ∀ r, e1.getReg r = e0.getReg r := by
    intro r; dsimp only [e1, execInstrBr]; split <;> simp
  have e1Mem : ∀ a, e1.getMem a = s.getMem a := by
    intro a; dsimp only [e1, e0, execInstrBr]; split <;> simp
  have e0x5 : e0.getReg .x5 = word 2 := by
    dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_eq, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [show MachineState.getReg s Reg.x0 = 0#64 from rfl]; decide
  have e0x14 : e0.getReg .x14 = word 2 := by
    dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    exact ol2
  have heq : e0.getReg .x14 = e0.getReg .x5 := by rw [e0x14, e0x5]
  have e1pc : e1.pc = 0x1008 := by simp [e1, execInstrBr, heq, MachineState.setPC, e0pc]
  have e1x10 : e1.getReg .x10 = s.getReg .x10 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have e1x11 : e1.getReg .x11 = s.getReg .x11 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have e1x12 : e1.getReg .x12 = s.getReg .x12 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have d0 : GuardedRuns regions image s e0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x5 .x0 2)) (by decide) pc rfl) rfl rfl
  have d1 : GuardedRuns regions image e0 e1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e0 1 (.base (.BNE .x14 .x5 380)) (by decide) e0pc rfl) rfl rfl
  -- prologue from e1
  let p1 := execInstrBr e1 (.SLLI .x6 .x12 3)
  let p2 := execInstrBr p1 (.SLLI .x29 .x12 4)
  let p3 := execInstrBr p2 (.ADD .x28 .x11 .x29)
  let p4 := execInstrBr p3 (.ADDI .x30 .x0 240)
  let p5 := execInstrBr p4 (.SUB .x27 .x28 .x30)
  let start := execInstrBr p5 (.BLTU .x27 .x11 312)
  have p1pc : p1.pc = 0x100c := by change e1.pc + 4 = _; rw [e1pc]; rfl
  have p2pc : p2.pc = 0x1010 := by change p1.pc + 4 = _; rw [p1pc]; rfl
  have p3pc : p3.pc = 0x1014 := by change p2.pc + 4 = _; rw [p2pc]; rfl
  have p4pc : p4.pc = 0x1018 := by change p3.pc + 4 = _; rw [p3pc]; rfl
  have p5pc : p5.pc = 0x101c := by change p4.pc + 4 = _; rw [p4pc]; rfl
  have g1 : GuardedRuns regions image e1 p1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e1 2 (.base (.SLLI .x6 .x12 3)) (by decide) e1pc rfl) rfl rfl
  have g2 : GuardedRuns regions image p1 p2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p1 3 (.base (.SLLI .x29 .x12 4)) (by decide) p1pc rfl) rfl rfl
  have g3 : GuardedRuns regions image p2 p3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p2 4 (.base (.ADD .x28 .x11 .x29)) (by decide) p2pc rfl) rfl rfl
  have g4 : GuardedRuns regions image p3 p4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p3 5 (.base (.ADDI .x30 .x0 240)) (by decide) p3pc rfl) rfl rfl
  have g5 : GuardedRuns regions image p4 p5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p4 6 (.base (.SUB .x27 .x28 .x30)) (by decide) p4pc rfl) rfl rfl
  have gbr : GuardedRuns regions image p5 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p5 7 (.base (.BLTU .x27 .x11 312)) (by decide) p5pc rfl) rfl rfl
  have entry : GuardedRuns regions image s start 8 8 :=
    d0.thenDo d1 |>.thenDo g1 |>.thenDo g2 |>.thenDo g3 |>.thenDo g4 |>.thenDo g5 |>.thenDo gbr
  have startReg : ∀ r, start.getReg r = p5.getReg r := by
    intro r; dsimp only [start, execInstrBr]; split <;> simp
  have startMem : ∀ a, start.getMem a = s.getMem a := by
    intro a; dsimp only [start, execInstrBr]; split <;>
      (simp only [p5, p4, p3, p2, p1, execInstrBr, MachineState.getMem_setReg, MachineState.getMem_setPC]; rw [e1Mem])
  have ce12 : e1.getReg .x12 = word n := by rw [e1x12]; exact count
  have ce11 : e1.getReg .x11 = word (destination n 0) := by rw [e1x11]; exact dst
  have ce10 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [e1x10]; exact src
  have x6v : p5.getReg .x6 = word (8 * n) := by
    simp only [p5, p4, p3, p2, p1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [ce12]; show word n <<< 3 = word (8 * n); exact stride_shift n
  have x28v : p5.getReg .x28 = word (destination n n) := by
    simp only [p5, p4, p3, p2, p1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [ce11, ce12]; show word (destination n 0) + word n <<< 4 = _
    rw [span_shift, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have x30v : p5.getReg .x30 = word 240 := by
    simp only [p5, p4, p3, p2, p1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [show MachineState.getReg e1 Reg.x0 = 0#64 from rfl]; decide
  have x11v : p5.getReg .x11 = word (destination n 0) := by
    simp only [p5, p4, p3, p2, p1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]; exact ce11
  have x10v : p5.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * 0)) := by
    simp only [p5, p4, p3, p2, p1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [ce10]; apply congrArg word; omega
  have x27v : p5.getReg .x27 = word (destination n n - 240) := by
    have h : p5.getReg .x27 = p5.getReg .x28 - p5.getReg .x30 := by
      simp only [p5, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [h, x28v, x30v, word_sub _ _ (by unfold destination DIMENSION_INPUT_BASE; omega)
      (by unfold destination DIMENSION_INPUT_BASE; omega)]
  have fr0 : FastRow n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
    · have hult : BitVec.ult (p5.getReg .x27) (p5.getReg .x11) = decide (n < 0 + 15) := by
        rw [x27v, x11v, show word (destination n n - 240) = word (destination n n - 16 * 15) from by norm_num]
        exact fastend_ult dims (Nat.zero_le n)
      by_cases more : 0 + 15 ≤ n
      · have huf : BitVec.ult (p5.getReg .x27) (p5.getReg .x11) = false := by
          rw [hult]; simp only [decide_eq_false_iff_not]; omega
        simp [start, execInstrBr, huf, more, MachineState.setPC, p5pc]
      · have hut : BitVec.ult (p5.getReg .x27) (p5.getReg .x11) = true := by
          rw [hult]; simp only [decide_eq_true_eq]; omega
        simp [start, execInstrBr, hut, more, MachineState.setPC, p5pc, signExtend13]
    · rw [startReg]; exact x6v
    · rw [startReg]; exact x27v
    · rw [startReg]; exact x28v
    · rw [startReg]; exact x11v
    · rw [startReg]; exact x10v
    · intro i; rw [startMem]; exact inputs i
  obtain ⟨fastEnd, fastRuns, fastRow⟩ := copy_hepts access dims fr0 (n / 15) (by omega)
  obtain ⟨tailStart, teRun, atFl⟩ := tail_entry dims (by omega) hfln fastRow
  obtain ⟨finish, rows, copied⟩ := copy_rows_from access dims atFl (n % 15) (by omega)
  have hbase : fl + (n % 15) = n := by omega
  have afterLoop : finish.pc = 0x1174 := by
    have h := copied.pc; rw [hbase, if_neg (by omega)] at h; exact h
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have at1 : h1.pc = 0x1178 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : h2.pc = 0x117c := by change h1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 93 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 94 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := entry.thenDo fastRuns |>.thenDo teRun |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image h2 95 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (77 * (n / 15) + 7 * (n % 15) + 12))
  dsimp only
  rw [show fuel = (8 + 77 * (n / 15) + 1 + 7 * (n % 15) + 1 + 1) + (fuel - (77 * (n / 15) + 7 * (n % 15) + 12) + 1) by omega, halted]
  refine ⟨rfl, fun i => ?_, fun i => ?_, by dsimp; omega⟩
  · have := copied.outputs i; rw [hbase] at this; exact this i.isLt
  · have := copied.outputHigh i; rw [hbase] at this; exact this i.isLt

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
  let e1 := execInstrBr e0 (.BNE .x14 .x5 380)
  have e0pc : e0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have e1Regs : ∀ r, e1.getReg r = e0.getReg r := by
    intro r; dsimp only [e1, execInstrBr]; split <;> simp
  have e1Mem : ∀ a, e1.getMem a = s.getMem a := by
    intro a; dsimp only [e1, e0, execInstrBr]; split <;> simp
  have e0x5 : e0.getReg .x5 = word 2 := by
    dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_eq, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [show MachineState.getReg s Reg.x0 = 0#64 from rfl]; decide
  have e0x14 : e0.getReg .x14 = word 1 := by
    dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    exact ol1
  have hne : e0.getReg .x14 ≠ e0.getReg .x5 := by
    rw [e0x14, e0x5]; exact encoded_ne (by decide) (by decide) (by decide)
  have e1pc : e1.pc = 0x1180 := by
    simp [e1, execInstrBr, hne, MachineState.setPC, e0pc, signExtend13]
  have e1x10 : e1.getReg .x10 = s.getReg .x10 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have e1x11 : e1.getReg .x11 = s.getReg .x11 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have e1x12 : e1.getReg .x12 = s.getReg .x12 := by
    rw [e1Regs]; dsimp only [e0, execInstrBr]
    simp only [MachineState.getReg_setPC, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  let p1 := execInstrBr e1 (.SLLI .x6 .x12 3)
  let p2 := execInstrBr p1 (.SLLI .x29 .x12 3)
  let start := execInstrBr p2 (.ADD .x28 .x11 .x29)
  have p1pc : p1.pc = 0x1184 := by change e1.pc + 4 = _; rw [e1pc]; rfl
  have p2pc : p2.pc = 0x1188 := by change p1.pc + 4 = _; rw [p1pc]; rfl
  have startpc : start.pc = 0x118c := by change p2.pc + 4 = _; rw [p2pc]; rfl
  have d0 : GuardedRuns regions image s e0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x5 .x0 2)) (by decide) pc rfl) rfl rfl
  have d1 : GuardedRuns regions image e0 e1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e0 1 (.base (.BNE .x14 .x5 380)) (by decide) e0pc rfl) rfl rfl
  have g2 : GuardedRuns regions image e1 p1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e1 96 (.base (.SLLI .x6 .x12 3)) (by decide) e1pc rfl) rfl rfl
  have g3 : GuardedRuns regions image p1 p2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p1 97 (.base (.SLLI .x29 .x12 3)) (by decide) p1pc rfl) rfl rfl
  have g4 : GuardedRuns regions image p2 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p2 98 (.base (.ADD .x28 .x11 .x29)) (by decide) p2pc rfl) rfl rfl
  have entry : GuardedRuns regions image s start 5 5 :=
    d0.thenDo d1 |>.thenDo g2 |>.thenDo g3 |>.thenDo g4
  have e1x10' : e1.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [e1x10]; exact src
  have e1x11' : e1.getReg .x11 = word (destination1 n 0) := by rw [e1x11]; exact dst
  have e1x12' : e1.getReg .x12 = word n := by rw [e1x12]; exact count
  have e1Mem' : ∀ i : Fin n, e1.getMem (word (source n i.val)) = input i := by
    intro i; rw [e1Mem]; exact inputs i
  have atZero : AtRow1 n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega)⟩
    · rw [if_pos (show 0 < n by omega)]; exact startpc
    · change e1.getReg .x12 <<< 3 = _; rw [e1x12', stride_shift]
    · change e1.getReg .x11 + e1.getReg .x12 <<< 3 = _
      rw [e1x11', e1x12', stride_shift, ← BitVec.ofNat_add]
      apply congrArg word; unfold destination1; omega
    · change e1.getReg .x10 = word _; rw [e1x10]; simpa using src
    · change e1.getReg .x11 = word _; rw [e1x11]; simpa [destination1] using dst
    · intro i
      have hm : start.getMem (word (source n i.val)) = e1.getMem (word (source n i.val)) := rfl
      rw [hm]; exact e1Mem' i
  obtain ⟨finish, rows, copied⟩ := copy_rows1 access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x11a0 := by simpa using copied.pc
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have hat1 : h1.pc = 0x11a4 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have hat2 : h2.pc = 0x11a8 := by change h1.pc + 4 = _; rw [hat1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 104 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 105 (.base (.ADDI .x10 .x0 0)) (by decide) hat1 rfl) rfl rfl
  have steps := entry.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image h2 106 (.base .ECALL) (by decide) hat2 rfl)
    rfl rfl (fuel - (5 * n + 8))
  dsimp only
  rw [show fuel = (5 + 5 * n + 1 + 1) + (fuel - (5 * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs i i.isLt, by dsimp; omega⟩

private theorem decode_sign_extension (w : Word) :
    (w.toNat : Int) + (2 : Int)^64 * (w.sshiftRight 63).toInt = w.toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp only [BitVec.toInt_eq_toNat_cond]
  have bound := w.isLt
  split <;> norm_num at * <;> omega

/-- The variable-limb copy fits the common budget at every dimension and precision
through 64, producing the first basis column under the precision's output encoding. -/

theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 77 * (n / 15) + 7 * (n % 15) + 12 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 34359738360 1)
      (some (dimensionRegions p n image S 34359738360 1))
    result.exit = .success ∧ riscvDimensionOutput p n 34359738360 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 77 * (n / 15) + 7 * (n % 15) + 12 := by
  let initial := riscvDimensionInitial p image basis S 34359738360 1
  have hp1 : 1 ≤ p := by omega
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have base2 : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have base1 : riscvDimensionOutputBase p n = destination1 n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination1]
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
      show word (riscvDimensionOutputBase p n) = _; rw [base1]
    obtain ⟨succeeded, outputs, cycles⟩ := execute_copy1 (fuel := W) initial
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess1 hn hp hp1 ol S) pos (by omega)
      (by omega) pcv (by rw [x14v, ol]) x10v dstv x12v memv
    refine ⟨succeeded, ?_, cycles.le.trans (by omega)⟩
    funext i
    simp only [riscvDimensionOutput, ol, decodeSigned]
    have addr : riscvDimensionOutputBase p n + 8 * (i.val * 1 + 0) = destination1 n i.val := by
      rw [base1]; unfold destination1; omega
    rw [addr, outputs i]
    have ent := entryBits i ⟨0, pos⟩
    have bits : riscvDimensionEntryBits p ≤ 34 := by interval_cases p <;> decide
    have entryBound : (basis i ⟨0, pos⟩).natAbs < 2^34 :=
      ent.trans_le (Nat.pow_le_pow_right (by decide) bits)
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  · have dstv : initial.getReg .x11 = word (destination n 0) := by
      show word (riscvDimensionOutputBase p n) = _; rw [base2]
    obtain ⟨succeeded, outputs, highOutputs, cycles⟩ := execute_copy2 (fuel := W) initial
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess hn hp hp1 ol S) pos (by omega)
      (by omega) pcv (by rw [x14v, ol]) x10v dstv x12v memv
    refine ⟨succeeded, ?_, cycles.le⟩
    funext i
    simp only [riscvDimensionOutput, ol, decodeSigned, Nat.add_zero]
    have addressLow : riscvDimensionOutputBase p n + 8 * (i.val * 2) = destination n i.val := by
      rw [base2]; unfold destination; omega
    have addressHigh : riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) = destination n i.val + 8 := by
      rw [base2]; unfold destination; omega
    rw [addressLow, addressHigh, outputs i, highOutputs i, decode_sign_extension]
    have ent := entryBits i ⟨0, pos⟩
    have bits : riscvDimensionEntryBits p ≤ 34 := by interval_cases p <;> decide
    have entryBound : (basis i ⟨0, pos⟩).natAbs < 2^34 :=
      ent.trans_le (Nat.pow_le_pow_right (by decide) bits)
    have integer : (BitVec.ofInt 64 (basis i ⟨0, pos⟩)).toInt = basis i ⟨0, pos⟩ := by
      apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
    exact integer

end HermiteSVP.FirstColumnCopy
