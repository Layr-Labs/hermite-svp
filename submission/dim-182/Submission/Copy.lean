import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxHeartbeats 1000000

/-- Twelve instructions. `x6` holds the row stride `8k`. The ABI already puts the
exclusive end of the output region in `a5` (`x15`, the scratch base), so the loop
needs no separate counter. Through this cutoff every basis entry occupies one
signed limb while every output coordinate occupies three, so each trip loads the
coordinate, materialises its sign extension with an arithmetic shift, stores the
low limb and the two sign limbs, advances both pointers and branches while the
output pointer has not reached `a5`. The final ECALL is a successful HALT. -/
def image : Image := ⟨[
  0x00361313, -- slli x6, a2, 3
  0x00853383, -- ld   x7, 8(a0)
  0x43f3d413, -- srai x8, x7, 63
  0x0075b023, -- sd   x7, 0(a1)
  0x0085b423, -- sd   x8, 8(a1)
  0x0085b823, -- sd   x8, 16(a1)
  0x00650533, -- add  a0, a0, x6
  0x01858593, -- addi a1, a1, 24
  0xfef592e3, -- bne  a1, a5, -28
  0x00100293, -- addi t0, zero, 1
  0x00000513, -- addi a0, zero, 0
  0x00000073  -- ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 24 * row
private abbrev word := BitVec.ofNat 64

/-- The sign limb written by `srai x8, x7, 63`. -/
private abbrev signWord (v : Word) : Word := BitVec.sshiftRight v 63

private theorem address_bounds {n i j : Nat} (dims : n ≤ 182) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 24 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  have hj' : j < 182 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

/-- The loop sentinel `destination n n` is the exclusive end of the output
region, one slot past the last coordinate, and is still a legal address. -/
private theorem sentinel_bound {n j : Nat} (dims : n ≤ 182) (hj : j ≤ n) :
    destination n j + 24 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims dims
  have : j ≤ 182 := by omega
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

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hp : p ≤ 182)
    (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 1267650600228229401496703205376 1) := by
  have hp1 : 1 ≤ p := by omega
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 1267650600228229401496703205376 1 = 3 := by interval_cases p <;> decide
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
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 1267650600228229401496703205376 1)
        (destination n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 1267650600228229401496703205376 1)
        (destination n i + 8) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 1267650600228229401496703205376 1)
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

private theorem read_write_separate {n i j : Nat} (dims : n ≤ 182) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem read_write_separate_hi {n i j : Nat} (dims : n ≤ 182) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j + 8) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem read_write_separate_hi2 {n i j : Nat} (dims : n ≤ 182) (hi : i < n) (hj : j < n) :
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
  pc : s.pc = if index < n then 0x1004 else 0x1024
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
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 182) (hi : index < n)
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

  have pc : s.pc = 0x1004 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1008 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x100c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1010 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1014 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1018 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x101c := by change s5.pc + 4 = _; rw [at5]; rfl
  have at7 : s7.pc = 0x1020 := by change s6.pc + 4 = _; rw [at6]; rfl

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
    apply GuardedRuns.ordinary (fetch_of_code image s 1 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 2 (.base (.SRAI .x8 .x7 63)) (by decide) at1 rfl) rfl rfl
  have storeLo : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 3 (.base (.SD .x11 .x7 0)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, dstLo]; exact access.storeLo index hi
    change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = _
    rw [BitVec.add_zero, storeLoOK]; rfl
  have storeHi : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 4 (.base (.SD .x11 .x8 8)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + 8#64).toNat 8 true = true
      rw [dstHi]; exact access.storeHi index hi
    change (if accessValid (s3.getReg .x11 + 8#64) 8 then some s4 else none) = _
    rw [storeHiOK]; rfl
  have storeHi2 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 5 (.base (.SD .x11 .x8 16)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 16#64).toNat 8 true = true
      rw [dstHi2]; exact access.storeHi2 index hi
    change (if accessValid (s4.getReg .x11 + 16#64) 8 then some s5 else none) = _
    rw [storeHi2OK]; rfl
  have advanceSrc : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 6 (.base (.ADD .x10 .x10 .x6)) (by decide) at5 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s6 s7 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 7 (.base (.ADDI .x11 .x11 24)) (by decide) at6 rfl) rfl rfl
  have branch : GuardedRuns regions image s7 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s7 8 (.base (.BNE .x11 .x15 (-28))) (by decide) at7 rfl) rfl rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLo |>.thenDo storeHi |>.thenDo storeHi2
    |>.thenDo advanceSrc |>.thenDo advanceDst |>.thenDo branch, ?_⟩

  -- The output pointer after this row, and the untouched sentinel.
  have dstNext : s7.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 24 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : s7.getReg .x15 = word (destination n n) := row.limit

  -- The branch continues exactly when there is another row to copy.
  have nextPC : next.pc = if index + 1 < n then 0x1004 else 0x1024 := by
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
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 182)
    (initial : AtRow n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (8 * k) (8 * k) ∧ AtRow n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 182)
    (enough : 8 * n + 4 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = signWord (input i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = signWord (input i)) ∧
      result.cycles = 8 * n + 4 := by
  let start := execInstrBr s (.SLLI .x6 .x12 3)
  have entry : GuardedRuns regions image s start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have atZero : AtRow n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change s.pc + 4 = if 0 < n then _ else _; rw [pc, if_pos (by omega)]; rfl
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
    · change s.getReg .x15 = _; exact limit
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1024 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1028 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x102c := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 9 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 10 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := entry.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 11 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (8 * n + 4))
  dsimp only
  rw [show fuel = (1 + 8 * n + 1 + 1) + (fuel - (8 * n + 4) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputsLo i i.isLt, fun i => copied.outputsHi i i.isLt,
    fun i => copied.outputsHi2 i i.isLt, by dsimp; omega⟩

/-- The same copy loop fits the common budget at every dimension and precision
through the cutoff. Extra reserved scratch and unused cycle fuel do not affect
the output. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 182)
    (S : Nat) (enough : 8 * n + 4 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 1267650600228229401496703205376 1)
      (some (dimensionRegions p n image S 1267650600228229401496703205376 1))
    result.exit = .success ∧ riscvDimensionOutput p n 1267650600228229401496703205376 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 8 * n + 4 := by
  let initial := riscvDimensionInitial p image basis S 1267650600228229401496703205376 1
  have hp1 : 1 ≤ p := by omega
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 1267650600228229401496703205376 1 = 3 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 1267650600228229401496703205376 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initialWords : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 1267650600228229401496703205376 1 i 0
      (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    rw [h]
    simp [signedLimb]
  obtain ⟨succeeded, outLo, outHi, outHi2, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess pos hn hp S) pos (by omega) enough
    rfl rfl (congrArg word base) rfl (congrArg word limitEq) initialWords
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  -- The entry fits well inside a single signed limb, so the shift is the sign extension.
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 62 := by
    interval_cases p <;> decide
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 62 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 62 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo : -(2:Int)^63 ≤ basis i ⟨0, pos⟩ :=
    le_trans (by norm_num : -(2:Int)^63 ≤ -(2:Int)^62) (abs_lt.mp habs).1.le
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
      (some (dimensionRegions p n image S 1267650600228229401496703205376 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 3 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, outLo i]; simp [signedLimb]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 1267650600228229401496703205376 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 3 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, outHi i]; exact sign_limb _ 1 (by omega) hlo hhi
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 1267650600228229401496703205376 1))).state.getMem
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

end HermiteSVP.FirstColumnCopy
