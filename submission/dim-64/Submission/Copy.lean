import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- `x6` holds the input row stride and `x29` the output slot size in bytes (`a4 * 8`).
Each trip copies one signed coordinate: the low limb, then its sign extension one limb
higher. With one-limb output slots the second store lands on the next slot, which the next
trip overwrites, or on the first scratch word after the last slot. The final ECALL is a
successful HALT. -/
def image : Image := ⟨[
  0x00361313, -- slli x6, a2, 3
  0x00371e93, -- slli x29, a4, 3
  0x00853383, -- ld   x7, 8(a0)
  0x43f3de13, -- srai x28, x7, 63
  0x0075b023, -- sd   x7, 0(a1)
  0x01c5b423, -- sd   x28, 8(a1)
  0x00650533, -- add  a0, a0, x6
  0x01d585b3, -- add  a1, a1, x29
  0xfff60613, -- addi a2, a2, -1
  0xfe0612e3, -- bne  a2, zero, -28
  0x00100293, -- addi t0, zero, 1
  0x00000513, -- addi a0, zero, 0
  0x00000073  -- ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n L row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * (L * row)
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n L i j : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n L j ∧ destination n L j + 16 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  have hLj : L * j ≤ 2 * j := Nat.mul_le_mul_right j hL
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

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

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n L : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  storeLow : ∀ i < n, regions.permits image (word (destination n L i)).toNat 8 true = true
  storeHigh : ∀ i < n, regions.permits image (word (destination n L i + 8)).toNat 8 true = true

private theorem inputLimbs_one {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem copyAccess {p n L : Nat} (hn : n ≤ p) (hpos : 0 < n) (hp : p ≤ 64) (S : Nat)
    (hl : outputLimbs p 34359738360 1 = L) (hL : 1 ≤ L ∧ L ≤ 2)
    (hs : L = 1 → 8 ≤ (S - fixedSpaceBits p n image 34359738360 1) / 8) :
    CopyAccess n L (dimensionRegions p n image S 34359738360 1) := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (L := L) (by omega) (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (L := L) (by omega) (by omega) hi hi
    have haddr : destination n L i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have hLi : L * i < L * n := Nat.mul_lt_mul_of_pos_left hi (by omega)
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 34359738360 1)
        (destination n L i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hl]
      have : L * n = n * L := Nat.mul_comm _ _
      have h8 : 8 * n * L = 8 * (n * L) := by ring
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (L := L) (by omega) (by omega) hi hi
    have haddr : destination n L i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have hLi : L * (i + 1) ≤ L * n := Nat.mul_le_mul_left L hi
    have hLn : L * n = n * L := Nat.mul_comm _ _
    have hsucc : L * (i + 1) = L * i + L := Nat.mul_succ L i
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    by_cases inside : L = 2 ∨ i + 1 < n
    · have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 34359738360 1)
          (destination n L i + 8) 8 = true := by
        simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hl]
        have h8 : 8 * n * L = 8 * (n * L) := by ring
        rcases inside with h | h
        · subst h; omega
        · have : L * (i + 1) < L * n := Nat.mul_lt_mul_of_pos_left h (by omega)
          omega
      simp [MemoryRegions.permits, dimensionRegions, allowed]
    · have h1 : L = 1 := by omega
      have last : i + 1 = n := by omega
      have scratch := hs h1
      have allowed : regionContains (riscvDimensionOutputBase p n + outputBytes p n 34359738360 1,
          (S - fixedSpaceBits p n image 34359738360 1) / 8) (destination n L i + 8) 8 = true := by
        simp only [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hl,
          decide_eq_true_eq]
        subst h1
        constructor <;> nlinarith [last]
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

private theorem read_write_separate {n L i j : Nat} (dims : n ≤ 64) (hL : L ≤ 2) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n L j) ∧ word (source n i) ≠ word (destination n L j + 8) := by
  obtain ⟨h, h64⟩ := address_bounds dims hL hi hj
  unfold MEMORY_BYTES at h64
  exact ⟨encoded_ne (by omega) (by omega) (by omega), encoded_ne (by omega) (by omega) (by omega)⟩

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem decrement {n i : Nat} (hi : i < n) :
    word (n - i) + signExtend12 (-1) = word (n - (i + 1)) := by
  unfold word
  rw [show n - i = (n - (i + 1)) + 1 by omega, BitVec.ofNat_add]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 1 + signExtend12 (-1) = 0#64 from rfl, BitVec.add_zero]

/-- Control and memory at the row boundary. All source words are preserved.
The copied prefix of the output holds exactly the corresponding source words. With
two-limb slots it also holds their sign-extension limbs. -/
private structure AtRow (n L index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1008 else 0x1028
  stride : s.getReg .x6 = word (8 * n)
  slot : s.getReg .x29 = word (8 * L)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n L index)
  count : s.getReg .x12 = word (n - index)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, i.val < index → s.getMem (word (destination n L i.val)) = input i
  highs : L = 2 → ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n L i.val + 8)) = BitVec.sshiftRight (input i) 63

private theorem row_step {n L index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n L regions) (dims : n ≤ 64)
    (hL : 1 ≤ L ∧ L ≤ 2) (hi : index < n)
    (row : AtRow n L index input s) :
    ∃ next, GuardedRuns regions image s next 8 8 ∧ AtRow n L (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x28 .x7 63)
  let s3 := execInstrBr s2 (.SD .x11 .x7 0)
  let s4 := execInstrBr s3 (.SD .x11 .x28 8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let s6 := execInstrBr s5 (.ADD .x11 .x11 .x29)
  let s7 := execInstrBr s6 (.ADDI .x12 .x12 (-1))
  let next := execInstrBr s7 (.BNE .x12 .x0 (-28))

  have pc : s.pc = 0x1008 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x100c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1010 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1014 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1018 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x101c := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x1020 := by change s5.pc + 4 = _; rw [at5]; rfl
  have at7 : s7.pc = 0x1024 := by change s6.pc + 4 = _; rw [at6]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds (L := L) dims hL.2 hi hi
  have inMem64 : destination n L index + 16 ≤ 2 ^ 64 := by unfold MEMORY_BYTES at inMemory; omega
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word (by omega) (destination_aligned _ _ _)
  have dstHigh : s3.getReg .x11 + 8 = word (destination n L index + 8) := by
    change s.getReg .x11 + word 8 = _
    rw [row.dst, ← BitVec.ofNat_add]
  have storeHighOK : accessValid (s3.getReg .x11 + 8) 8 = true := by
    rw [dstHigh]
    apply access_word (by omega)
    have := destination_aligned n L index
    omega
  have loaded : s1.getReg .x7 = input ⟨index, hi⟩ := by
    change s.getMem (s.getReg .x10 + signExtend12 8) = _
    rw [show signExtend12 (8 : BitVec 12) = (8 : BitVec 64) from rfl, srcWord]
    exact row.inputs ⟨index, hi⟩

  -- Each instruction is decoded from the submitted image at its actual PC.
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 2 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 3 (.base (.SRAI .x28 .x7 63)) (by decide) at1 rfl) rfl rfl
  have storeLow : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 4 (.base (.SD .x11 .x7 0)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.storeLow index hi
    change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have storeHigh : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 5 (.base (.SD .x11 .x28 8)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + 8).toNat 8 true = true
      rw [dstHigh]; exact access.storeHigh index hi
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [storeHighOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 6 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 7 (.base (.ADD .x11 .x11 .x29)) (by decide) at5 rfl) rfl rfl
  have countDown : GuardedRuns regions image s6 s7 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 8 (.base (.ADDI .x12 .x12 (-1))) (by decide) at6 rfl) rfl rfl
  have branch : GuardedRuns regions image s7 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s7 9 (.base (.BNE .x12 .x0 (-28))) (by decide) at7 rfl) rfl rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLow |>.thenDo storeHigh |>.thenDo advanceSrc
    |>.thenDo advanceDst |>.thenDo countDown |>.thenDo branch, ?_⟩

  -- The branch continues exactly when there is another row to copy.
  have counter : s7.getReg .x12 = word (n - (index + 1)) := by
    change s.getReg .x12 + signExtend12 (-1) = _; rw [row.count, decrement hi]
  have nextPC : next.pc = if index + 1 < n then 0x1008 else 0x1028 := by
    by_cases more : index + 1 < n
    · have ne := encoded_ne (a := n - (index + 1)) (b := 0) (by omega) (by decide) (by omega)
      change word (n - (index + 1)) ≠ 0#64 at ne
      simp [next, execInstrBr, counter, ne, more, MachineState.setPC, at7,
        show s7.getReg .x0 = 0 from rfl, signExtend13]
    · have done : n - (index + 1) = 0 := by omega
      simp [next, execInstrBr, counter, done, more, MachineState.setPC, at7,
        show s7.getReg .x0 = 0 from rfl, word]
  have nextRegs (r : Reg) : next.getReg r = s7.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n L index + 8) then BitVec.sshiftRight (input ⟨index, hi⟩) 63
      else if a = word (destination n L index) then input ⟨index, hi⟩ else s.getMem a := by
    have afterBranch : next.getMem a = s4.getMem a := by
      dsimp [next, execInstrBr]; split <;> simp [s7, s6, s5, execInstrBr]
    rw [afterBranch]
    change (s3.setMem (s3.getReg .x11 + 8) (s3.getReg .x28)).getMem a = _
    rw [readMem_writeMem, dstHigh]
    have high : s3.getReg .x28 = BitVec.sshiftRight (input ⟨index, hi⟩) 63 := by
      change BitVec.sshiftRight (s1.getReg .x7) (63 : BitVec 6).toNat = _
      rw [loaded]; rfl
    rw [high]
    change (if a = word (destination n L index + 8) then _ else
      (s2.setMem (s2.getReg .x11 + 0#64) (s2.getReg .x7)).getMem a) = _
    rw [readMem_writeMem, BitVec.add_zero]
    have low : s2.getReg .x7 = input ⟨index, hi⟩ := loaded
    have lowAddr : s2.getReg .x11 = word (destination n L index) := row.dst
    rw [low, lowAddr]
    rfl

  have dstNext : destination n L (index + 1) = destination n L index + 8 * L := destination_succ n L index
  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; exact row.slot
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; change s.getReg .x11 + s.getReg .x29 = _
    rw [row.dst, row.slot, ← BitVec.ofNat_add, dstNext]
  · rw [nextRegs]; exact counter
  · intro i
    have sep := read_write_separate (L := L) dims hL.2 i.isLt hi
    rw [nextMem, if_neg sep.2, if_neg sep.1, row.inputs]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      have ne : word (destination n L i.val) ≠ word (destination n L i.val + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne, if_pos rfl]
    · have lt := destination_lt (n := n) hL.1 (show i.val < index by omega)
      have bound := (address_bounds (L := L) dims hL.2 hi i.isLt).2
      unfold MEMORY_BYTES at bound
      have ne1 : word (destination n L i.val) ≠ word (destination n L index + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      have ne2 : word (destination n L i.val) ≠ word (destination n L index) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne1, if_neg ne2, row.lows i (by omega)]
  · intro two i earlier
    subst two
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have lt := destination_lt (n := n) (L := 2) (by omega) (show i.val < index by omega)
      have bound := (address_bounds (L := 2) dims (by omega) hi i.isLt).2
      unfold MEMORY_BYTES at bound
      have al := destination_aligned n 2 i.val
      have al2 := destination_aligned n 2 index
      have ne1 : word (destination n 2 i.val + 8) ≠ word (destination n 2 index + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      have ne2 : word (destination n 2 i.val + 8) ≠ word (destination n 2 index) := by
        apply encoded_ne (by omega) (by omega)
        unfold destination at *; omega
      rw [nextMem, if_neg ne1, if_neg ne2, row.highs rfl i (by omega)]

/-- Compose the checked eight-instruction loop one row at a time. -/
private theorem copy_rows {n L : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n L regions) (dims : n ≤ 64)
    (hL : 1 ≤ L ∧ L ≤ 2)
    (initial : AtRow n L 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (8 * k) (8 * k) ∧ AtRow n L k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims hL (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n L fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n L regions) (pos : 0 < n) (dims : n ≤ 64)
    (hL : 1 ≤ L ∧ L ≤ 2)
    (enough : 8 * n + 5 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n L 0)) (count : s.getReg .x12 = word n)
    (slot : s.getReg .x14 = word L)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n L i.val)) = input i) ∧
      (L = 2 → ∀ i : Fin n, result.state.getMem (word (destination n L i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 8 * n + 5 := by
  let first := execInstrBr s (.SLLI .x6 .x12 3)
  let start := execInstrBr first (.SLLI .x29 .x14 3)
  have at1 : first.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have entry1 : GuardedRuns regions image s first 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have entry2 : GuardedRuns regions image first start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image first 1 (.base (.SLLI .x29 .x14 3)) (by decide) at1 rfl) rfl rfl
  have atZero : AtRow n L 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega),
      fun _ _ h => False.elim (by omega)⟩
    · change first.pc + 4 = if 0 < n then _ else _; rw [at1, if_pos (by omega)]; rfl
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x14 <<< 3 = _; rw [slot, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
    · exact count
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims hL atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1028 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at3 : s1.pc = 0x102c := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at4 : s2.pc = 0x1030 := by change s1.pc + 4 = _; rw [at3]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 10 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 11 (.base (.ADDI .x10 .x0 0)) (by decide) at3 rfl) rfl rfl
  have steps := entry1.thenDo entry2 |>.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 12 (.base .ECALL) (by decide) at4 rfl)
    rfl rfl (fuel - (8 * n + 5))
  dsimp only
  rw [show fuel = (1 + 1 + 8 * n + 1 + 1) + (fuel - (8 * n + 5) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.lows i i.isLt, fun two i => copied.highs two i i.isLt, by dsimp; omega⟩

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
    (S : Nat) (enough : 8 * n + 5 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 34359738360 1 = L) (hL : 1 ≤ L ∧ L ≤ 2)
    (hs : L = 1 → 8 ≤ (S - fixedSpaceBits p n image 34359738360 1) / 8) :
    let result := execute image W (riscvDimensionInitial p image basis S 34359738360 1)
      (some (dimensionRegions p n image S 34359738360 1))
    result.exit = .success ∧ riscvDimensionOutput p n 34359738360 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 8 * n + 5 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n L 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  obtain ⟨succeeded, lows, highs, cycles⟩ := execute_copy (riscvDimensionInitial p image basis S 34359738360 1)
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess hn pos hp S hl hL hs) pos (by omega) hL enough
    rfl rfl (congrArg word base) rfl (congrArg word hl) (Starter.initial_firstColumn image basis hn hp S)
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
