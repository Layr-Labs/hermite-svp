import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Copy each signed input word and sign-extend it into its two-word output slot.
The loop terminates when the output pointer reaches the precomputed end address
`a1 + 16*k`, avoiding a separate loop counter. -/
def image : Image := ⟨[
  0x00361313, -- 0  slli x6, a2, 3        (x6 = 8n stride)
  0x00461E93, -- 1  slli x29, a2, 4       (x29 = 16n)
  0x01D58E33, -- 2  add  x28, a1, x29     (x28 = aend = dest + 16n)
  0x00367F13, -- 3  andi x30, a2, 3       (x30 = n % 4)
  0x004F1F13, -- 4  slli x30, x30, 4      (x30 = 16*(n & ~3))
  0x41EE0DB3, -- 5  sub  x27, x28, x30    (x27 = fast_end = aend - 16*(n%4))
  0x05B58E63, -- 6  beq  a1, x27, 92      (if n<4 skip fast loop -> tail entry)
  0x00853383, -- 7  ld   x7, 8(a0)        (fast loop top)
  0x00650533, -- 8  add  a0, a0, x6
  0x0075B023, -- 9  sd   x7, 0(a1)
  0x43F3D393, -- 10 srai x7, x7, 63
  0x0075B423, -- 11 sd   x7, 8(a1)
  0x00853383, -- 12 ld   x7, 8(a0)
  0x00650533, -- 13 add  a0, a0, x6
  0x0075B823, -- 14 sd   x7, 16(a1)
  0x43F3D393, -- 15 srai x7, x7, 63
  0x0075BC23, -- 16 sd   x7, 24(a1)
  0x00853383, -- 17 ld   x7, 8(a0)
  0x00650533, -- 18 add  a0, a0, x6
  0x0275B023, -- 19 sd   x7, 32(a1)
  0x43F3D393, -- 20 srai x7, x7, 63
  0x0275B423, -- 21 sd   x7, 40(a1)
  0x00853383, -- 22 ld   x7, 8(a0)
  0x00650533, -- 23 add  a0, a0, x6
  0x0275B823, -- 24 sd   x7, 48(a1)
  0x43F3D393, -- 25 srai x7, x7, 63
  0x0275BC23, -- 26 sd   x7, 56(a1)
  0x04058593, -- 27 addi a1, a1, 64
  0xFBB596E3, -- 28 bne  a1, x27, -84     (back to fast loop top)
  0x03C58063, -- 29 beq  a1, x28, 32      (tail entry: if done skip tail -> halt)
  0x00853383, -- 30 ld   x7, 8(a0)        (tail loop top)
  0x0075B023, -- 31 sd   x7, 0(a1)
  0x43F3D393, -- 32 srai x7, x7, 63
  0x0075B423, -- 33 sd   x7, 8(a1)
  0x00650533, -- 34 add  a0, a0, x6
  0x01058593, -- 35 addi a1, a1, 16
  0xFFC594E3, -- 36 bne  a1, x28, -24     (back to tail loop top)
  0x00100293, -- 37 addi t0, zero, 1
  0x00000513, -- 38 addi a0, zero, 0
  0x00000073  -- 39 ecall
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

/-- Control and memory at the row boundary. All source words are preserved.
The copied prefix of the output holds exactly the corresponding source words. -/

private structure QuadMid (n index j fastlimit : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = 0x101c + 20 * j
  stride : s.getReg .x6 = word (8 * n)
  fastend : s.getReg .x27 = word (destination n fastlimit)
  aend : s.getReg .x28 = word (destination n n)
  dst : s.getReg .x11 = word (destination n index)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + j)))
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index + j → s.getMem (word (destination n i.val)) = input i
  outputHigh : ∀ i : Fin n, i.val < index + j → s.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63

/-- Copy coordinate `index` of the current 4-group (store offsets 0/8). -/
private theorem coord0 {n index fastlimit : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 0 < n) (row : QuadMid n index 0 fastlimit input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 1 fastlimit input next := by
  have hk : index < n := by omega
  have rsrc : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index)) := by
    have h := row.src; simpa using h
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 0)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 8)
  have pc : s.pc = 0x101c := row.pc
  have at1 : s1.pc = 0x1020 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1024 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1028 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x102c := by change s3.pc + 4 = _; rw [at3]; rfl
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
    apply GuardedRuns.ordinary (fetch_of_code image s 7 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 8 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 9 (.base (.SD .x11 .x7 0)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [dlo]; exact access.store (index) hk
    change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 10 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 11 (.base (.SD .x11 .x7 8)) (by decide) at4 rfl)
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

/-- Copy coordinate `index + 1` of the current 4-group (store offsets 16/24). -/
private theorem coord1 {n index fastlimit : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 1 < n) (row : QuadMid n index 1 fastlimit input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 2 fastlimit input next := by
  have hk : index + 1 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 16)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 24)
  have pc : s.pc = 0x1030 := row.pc
  have at1 : s1.pc = 0x1034 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1038 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x103c := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1040 := by change s3.pc + 4 = _; rw [at3]; rfl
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
    apply GuardedRuns.ordinary (fetch_of_code image s 12 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 1) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 13 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 14 (.base (.SD .x11 .x7 16)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 16#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 16#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 1) hk
    change (if accessValid (s2.getReg .x11 + 16#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 15 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 16 (.base (.SD .x11 .x7 24)) (by decide) at4 rfl)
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

/-- Copy coordinate `index + 2` of the current 4-group (store offsets 32/40). -/
private theorem coord2 {n index fastlimit : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 2 < n) (row : QuadMid n index 2 fastlimit input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 3 fastlimit input next := by
  have hk : index + 2 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 32)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 40)
  have pc : s.pc = 0x1044 := row.pc
  have at1 : s1.pc = 0x1048 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x104c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1050 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1054 := by change s3.pc + 4 = _; rw [at3]; rfl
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
    apply GuardedRuns.ordinary (fetch_of_code image s 17 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 2) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 18 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 19 (.base (.SD .x11 .x7 32)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 32#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 32#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 2) hk
    change (if accessValid (s2.getReg .x11 + 32#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 20 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 21 (.base (.SD .x11 .x7 40)) (by decide) at4 rfl)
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

/-- Copy coordinate `index + 3` of the current 4-group (store offsets 48/56). -/
private theorem coord3 {n index fastlimit : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hik : index + 3 < n) (row : QuadMid n index 3 fastlimit input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ QuadMid n index 4 fastlimit input next := by
  have hk : index + 3 < n := by omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.ADD .x10 .x10 .x6)
  let s3 := execInstrBr s2 (.SD .x11 .x7 48)
  let s4 := execInstrBr s3 (.SRAI .x7 .x7 63)
  let next := execInstrBr s4 (.SD .x11 .x7 56)
  have pc : s.pc = 0x1058 := row.pc
  have at1 : s1.pc = 0x105c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1060 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1064 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1068 := by change s3.pc + 4 = _; rw [at3]; rfl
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
    apply GuardedRuns.ordinary (fetch_of_code image s 22 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load (index + 3) hk
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 23 (.base (.ADD .x10 .x10 .x6)) (by decide) at1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 24 (.base (.SD .x11 .x7 48)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 48#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 48#64).toNat 8 true = true
      rw [dlo]; exact access.store (index + 3) hk
    change (if accessValid (s2.getReg .x11 + 48#64) 8 then some s3 else none) = _
    rw [storeOK]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 25 (.base (.SRAI .x7 .x7 63)) (by decide) at3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 26 (.base (.SD .x11 .x7 56)) (by decide) at4 rfl)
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

private theorem and_three (m : Nat) (h : m < 2^64) : word m &&& word 3 = word (m % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]; simp only [word, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show (3:Nat) < 2^64 by norm_num),
      Nat.mod_eq_of_lt (show m%4 < 2^64 by have := Nat.mod_lt m (show 0<4 by norm_num); omega)]
  rw [show (3:Nat) = 2^2-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem word_sub (a b : Nat) (hba : b ≤ a) (ha : a < 2^64) : word a - word b = word (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2^64 by omega), Nat.mod_eq_of_lt (show a - b < 2^64 by omega)]
  omega

private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1078 else 0x1094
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
    apply GuardedRuns.ordinary (fetch_of_code image s 30 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 31 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.store index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have extend : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 32 (.base (.SRAI .x7 .x7 63)) (by decide) at2 rfl) rfl rfl
  have storeHigh : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 33 (.base (.SD .x11 .x7 8)) (by decide) at3 rfl)
    · change regions.permits image (s.getReg .x11 + 8).toNat 8 true = true
      rw [highWord]; exact access.storeHigh index hi
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [highOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 34 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 35 (.base (.ADDI .x11 .x11 16)) (by decide) at5 rfl) rfl rfl
  have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 36 (.base (.BNE .x11 .x28 (-24))) (by decide) at6 rfl) rfl rfl
  refine ⟨next, load.thenDo store |>.thenDo extend |>.thenDo storeHigh |>.thenDo advanceSrc
    |>.thenDo advanceDst |>.thenDo branch, ?_⟩
  have dstVal : s6.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 16 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have aendVal : s6.getReg .x28 = word (destination n n) := by
    change s.getReg .x28 = _; exact row.aend
  have nextPC : next.pc = if index + 1 < n then 0x1078 else 0x1094 := by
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


private structure FastRow (n index fastlimit : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < fastlimit then 0x101c else 0x1074
  stride : s.getReg .x6 = word (8 * n)
  fastend : s.getReg .x27 = word (destination n fastlimit)
  aend : s.getReg .x28 = word (destination n n)
  dst : s.getReg .x11 = word (destination n index)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i
  outputHigh : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63


private theorem quad_step {n index fastlimit : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hq : index + 4 ≤ fastlimit) (hfn : fastlimit ≤ n) (row : FastRow n index fastlimit input s) :
    ∃ next, GuardedRuns regions image s next 22 22 ∧ FastRow n (index + 4) fastlimit input next := by
  have hilt : index < fastlimit := by omega
  have qm0 : QuadMid n index 0 fastlimit input s :=
    ⟨by rw [row.pc, if_pos hilt]; decide, row.stride, row.fastend, row.aend, row.dst, row.src,
     row.inputs, row.outputs, row.outputHigh⟩
  obtain ⟨m1, g1, q1⟩ := coord0 access dims (by omega) qm0
  obtain ⟨m2, g2, q2⟩ := coord1 access dims (by omega) q1
  obtain ⟨m3, g3, q3⟩ := coord2 access dims (by omega) q2
  obtain ⟨m4, g4, q4⟩ := coord3 access dims (by omega) q3
  let s27 := execInstrBr m4 (.ADDI .x11 .x11 64)
  let next := execInstrBr s27 (.BNE .x11 .x27 (-84))
  have mpc : m4.pc = 0x106c := q4.pc
  have at27 : s27.pc = 0x1070 := by change m4.pc + 4 = _; rw [mpc]; rfl
  have g27 : GuardedRuns regions image m4 s27 1 1 := GuardedRuns.ordinary
    (fetch_of_code image m4 27 (.base (.ADDI .x11 .x11 64)) (by decide) mpc rfl) rfl rfl
  have gbr : GuardedRuns regions image s27 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s27 28 (.base (.BNE .x11 .x27 (-84))) (by decide) at27 rfl) rfl rfl
  have dstVal : s27.getReg .x11 = word (destination n (index + 4)) := by
    change m4.getReg .x11 + word 64 = _
    rw [q4.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have fendVal : s27.getReg .x27 = word (destination n fastlimit) := by
    change m4.getReg .x27 = _; exact q4.fastend
  have nextPC : next.pc = if index + 4 < fastlimit then 0x101c else 0x1074 := by
    by_cases more : index + 4 < fastlimit
    · have ne : s27.getReg .x11 ≠ s27.getReg .x27 := by
        rw [dstVal, fendVal]; exact destination_word_ne dims (by omega) (by omega) (by omega)
      simp [next, execInstrBr, ne, more, MachineState.setPC, at27, signExtend13]
    · have eqn : index + 4 = fastlimit := by omega
      have heq : s27.getReg .x11 = s27.getReg .x27 := by rw [dstVal, fendVal, eqn]
      simp [next, execInstrBr, heq, more, MachineState.setPC, at27]
  have nextRegs (r : Reg) : next.getReg r = s27.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = s27.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp
  refine ⟨next, by simpa using (g1.thenDo g2 |>.thenDo g3 |>.thenDo g4 |>.thenDo g27 |>.thenDo gbr),
    nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; change m4.getReg .x6 = _; exact q4.stride
  · rw [nextRegs]; exact fendVal
  · rw [nextRegs]; change m4.getReg .x28 = _; exact q4.aend
  · rw [nextRegs]; exact dstVal
  · rw [nextRegs]; change m4.getReg .x10 = _; exact q4.src
  · intro i; rw [nextMem]; exact q4.inputs i
  · intro i hlt; rw [nextMem]; exact q4.outputs i (by omega)
  · intro i hlt; rw [nextMem]; exact q4.outputHigh i (by omega)


private theorem copy_quads {n fastlimit : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64) (hfn : fastlimit ≤ n)
    (initial : FastRow n 0 fastlimit input start) (q : Nat) (hq : 4 * q ≤ fastlimit) :
    ∃ finish, GuardedRuns regions image start finish (22 * q) (22 * q) ∧ FastRow n (4 * q) fastlimit input finish := by
  induction q with
  | zero => exact ⟨start, by simpa using GuardedRuns.zero _ _ _, by simpa using initial⟩
  | succ q ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := quad_step access dims (by omega) hfn row
    refine ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, ?_⟩
    simpa only [Nat.mul_succ] using row'


private theorem tail_entry {n fastlimit : Nat} {input : Fin n → Word} {w : State}
    {regions : MemoryRegions} (dims : n ≤ 64) (hfn : fastlimit ≤ n)
    (row : FastRow n fastlimit fastlimit input w) :
    ∃ next, GuardedRuns regions image w next 1 1 ∧ AtRow n fastlimit input next := by
  have wpc : w.pc = 0x1074 := by have h := row.pc; rwa [if_neg (by omega)] at h
  let next := execInstrBr w (.BEQ .x11 .x28 32)
  have g1 : GuardedRuns regions image w next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image w 29 (.base (.BEQ .x11 .x28 32)) (by decide) wpc rfl) rfl rfl
  have dstVal : w.getReg .x11 = word (destination n fastlimit) := row.dst
  have aendVal : w.getReg .x28 = word (destination n n) := row.aend
  have nextRegs (r : Reg) : next.getReg r = w.getReg r := by dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = w.getMem a := by dsimp [next, execInstrBr]; split <;> simp
  refine ⟨next, g1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases more : fastlimit < n
    · have ne : w.getReg .x11 ≠ w.getReg .x28 := by
        rw [dstVal, aendVal]; exact destination_word_ne dims (by omega) (le_refl n) (by omega)
      simp [next, execInstrBr, ne, more, MachineState.setPC, wpc, signExtend13]
    · have eqn : fastlimit = n := by omega
      have heq : w.getReg .x11 = w.getReg .x28 := by rw [dstVal, aendVal, eqn]
      simp [next, execInstrBr, heq, more, MachineState.setPC, wpc, signExtend13]
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; exact aendVal
  · rw [nextRegs]; exact row.src
  · rw [nextRegs]; exact dstVal
  · intro i; rw [nextMem]; exact row.inputs i
  · intro i hlt; rw [nextMem]; exact row.outputs i hlt
  · intro i hlt; rw [nextMem]; exact row.outputHigh i hlt


private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 22 * (n / 4) + 7 * (n % 4) + 11 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63) ∧
      result.cycles = 22 * (n / 4) + 7 * (n % 4) + 11 := by
  set fl := 4 * (n / 4) with hfl_def
  have hfln : fl ≤ n := by omega
  let p1 := execInstrBr s (.SLLI .x6 .x12 3)
  let p2 := execInstrBr p1 (.SLLI .x29 .x12 4)
  let p3 := execInstrBr p2 (.ADD .x28 .x11 .x29)
  let p4 := execInstrBr p3 (.ANDI .x30 .x12 3)
  let p5 := execInstrBr p4 (.SLLI .x30 .x30 4)
  let p6 := execInstrBr p5 (.SUB .x27 .x28 .x30)
  let start := execInstrBr p6 (.BEQ .x11 .x27 92)
  have p1pc : p1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have p2pc : p2.pc = 0x1008 := by change p1.pc + 4 = _; rw [p1pc]; rfl
  have p3pc : p3.pc = 0x100c := by change p2.pc + 4 = _; rw [p2pc]; rfl
  have p4pc : p4.pc = 0x1010 := by change p3.pc + 4 = _; rw [p3pc]; rfl
  have p5pc : p5.pc = 0x1014 := by change p4.pc + 4 = _; rw [p4pc]; rfl
  have p6pc : p6.pc = 0x1018 := by change p5.pc + 4 = _; rw [p5pc]; rfl
  have g1 : GuardedRuns regions image s p1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have g2 : GuardedRuns regions image p1 p2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p1 1 (.base (.SLLI .x29 .x12 4)) (by decide) p1pc rfl) rfl rfl
  have g3 : GuardedRuns regions image p2 p3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p2 2 (.base (.ADD .x28 .x11 .x29)) (by decide) p2pc rfl) rfl rfl
  have g4 : GuardedRuns regions image p3 p4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p3 3 (.base (.ANDI .x30 .x12 3)) (by decide) p3pc rfl) rfl rfl
  have g5 : GuardedRuns regions image p4 p5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p4 4 (.base (.SLLI .x30 .x30 4)) (by decide) p4pc rfl) rfl rfl
  have g6 : GuardedRuns regions image p5 p6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p5 5 (.base (.SUB .x27 .x28 .x30)) (by decide) p5pc rfl) rfl rfl
  have gbeq : GuardedRuns regions image p6 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p6 6 (.base (.BEQ .x11 .x27 92)) (by decide) p6pc rfl) rfl rfl
  have entry : GuardedRuns regions image s start 7 7 :=
    g1.thenDo g2 |>.thenDo g3 |>.thenDo g4 |>.thenDo g5 |>.thenDo g6 |>.thenDo gbeq
  have startReg : ∀ r, start.getReg r = p6.getReg r := by
    intro r; dsimp only [start, execInstrBr]; split <;> simp
  have startMem : ∀ a, start.getMem a = s.getMem a := by
    intro a; dsimp only [start, execInstrBr]; split <;>
      simp only [p6, p5, p4, p3, p2, p1, execInstrBr, MachineState.getMem_setReg,
        MachineState.getMem_setPC]
  have x6v : p6.getReg .x6 = word (8 * n) := by
    simp only [p6, p5, p4, p3, p2, p1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [count]; show word n <<< 3 = word (8 * n); exact stride_shift n
  have x28v : p6.getReg .x28 = word (destination n n) := by
    simp only [p6, p5, p4, p3, p2, p1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [dst, count]; show word (destination n 0) + word n <<< 4 = _
    rw [span_shift, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have x30v : p6.getReg .x30 = word (16 * (n % 4)) := by
    simp only [p6, p5, p4, p3, p2, p1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [count, show signExtend12 3 = word 3 from by decide, and_three n (by omega)]
    show word (n % 4) <<< 4 = _; exact span_shift (n % 4)
  have x11v : p6.getReg .x11 = word (destination n 0) := by
    simp only [p6, p5, p4, p3, p2, p1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]; exact dst
  have x10v : p6.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * 0)) := by
    simp only [p6, p5, p4, p3, p2, p1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [src]; apply congrArg word; omega
  have x27v : p6.getReg .x27 = word (destination n fl) := by
    have h : p6.getReg .x27 = p6.getReg .x28 - p6.getReg .x30 := by
      simp only [p6, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have sq : n * n ≤ 64 * 64 := Nat.mul_le_mul dims dims
    rw [h, x28v, x30v, word_sub _ _ (by unfold destination DIMENSION_INPUT_BASE; omega)
      (by unfold destination DIMENSION_INPUT_BASE; omega)]
    apply congrArg word; unfold destination; omega
  have fr0 : FastRow n 0 fl input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
    · by_cases more : 0 < fl
      · have ne : p6.getReg .x11 ≠ p6.getReg .x27 := by
          rw [x11v, x27v]; exact destination_word_ne dims (Nat.zero_le n) hfln (by omega)
        simp [start, execInstrBr, ne, more, MachineState.setPC, p6pc]
      · have heq : p6.getReg .x11 = p6.getReg .x27 := by rw [x11v, x27v, show fl = 0 by omega]
        simp [start, execInstrBr, heq, more, MachineState.setPC, p6pc, signExtend13]
    · rw [startReg]; exact x6v
    · rw [startReg]; exact x27v
    · rw [startReg]; exact x28v
    · rw [startReg]; exact x11v
    · rw [startReg]; exact x10v
    · intro i; rw [startMem]; exact inputs i
  obtain ⟨fastEnd, fastRuns, fastRow⟩ := copy_quads access dims hfln fr0 (n / 4) (by omega)
  have frEq : FastRow n fl fl input fastEnd := fastRow
  obtain ⟨tailStart, teRun, atFl⟩ := tail_entry dims hfln frEq
  obtain ⟨finish, rows, copied⟩ := copy_rows_from access dims atFl (n % 4) (by omega)
  have hbase : fl + (n % 4) = n := by omega
  have afterLoop : finish.pc = 0x1094 := by
    have h := copied.pc; rw [hbase, if_neg (by omega)] at h; exact h
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have at1 : h1.pc = 0x1098 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : h2.pc = 0x109c := by change h1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish h1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 37 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image h1 h2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h1 38 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := entry.thenDo fastRuns |>.thenDo teRun |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image h2 39 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (22 * (n / 4) + 7 * (n % 4) + 11))
  dsimp only
  rw [show fuel = (7 + 22 * (n / 4) + 1 + 7 * (n % 4) + 1 + 1) + (fuel - (22 * (n / 4) + 7 * (n % 4) + 11) + 1) by omega, halted]
  refine ⟨rfl, fun i => ?_, fun i => ?_, by dsimp; omega⟩
  · have := copied.outputs i; rw [hbase] at this; exact this i.isLt
  · have := copied.outputHigh i; rw [hbase] at this; exact this i.isLt


/-- Extending a word with its sign word preserves its signed integer value. -/
private theorem decode_sign_extension (w : Word) :
    (w.toNat : Int) + (2 : Int)^64 * (w.sshiftRight 63).toInt = w.toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp only [BitVec.toInt_eq_toNat_cond]
  have bound := w.isLt
  split <;> norm_num at * <;> omega

/-- The two-loop sign-extending copy fits the budget at every dimension through 64. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 22 * (n / 4) + 7 * (n % 4) + 11 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 68719476736 1)
      (some (dimensionRegions p n image S 68719476736 1))
    result.exit = .success ∧ riscvDimensionOutput p n 68719476736 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 22 * (n / 4) + 7 * (n % 4) + 11 := by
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
