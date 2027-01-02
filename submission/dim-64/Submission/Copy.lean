import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- `x6` holds the input row stride. The submitted ratio `295147905175057858561 / 4294967296` rounds up to
`2 ^ 36`, so every admitted precision through 64 uses two-limb output slots; the destination
therefore advances by the immediate 16 and the loop sentinel is the end-of-output address the
ABI already supplies in `x15`. Each trip copies one signed coordinate: the low limb, then its
sign extension one limb higher, both inside the same output slot. The final ECALL is a
successful HALT. -/
def image : Image := ⟨[
  0x00361313, -- slli x6, a2, 3
  0x00853383, -- ld   x7, 8(a0)
  0x43f3de13, -- srai x28, x7, 63
  0x0075b023, -- sd   x7, 0(a1)
  0x01c5b423, -- sd   x28, 8(a1)
  0x00650533, -- add  a0, a0, x6
  0x01058593, -- addi a1, a1, 16
  0xfef594e3, -- bne  a1, a5, -24
  0x00100293, -- addi t0, zero, 1
  0x00000513, -- addi a0, zero, 0
  0x00000073  -- ecall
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

private theorem destination_succ (n row : Nat) :
    destination n (row + 1) = destination n row + 16 := by
  unfold destination; omega

private theorem destination_lt {n i j : Nat} (h : i < j) :
    destination n i + 8 ≤ destination n j := by
  unfold destination; omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  storeLow : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  storeHigh : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true

private theorem inputLimbs_one {p : Nat} (hp : 0 < p) (hp' : p ≤ 64) : inputLimbs p = 1 := by
  interval_cases p <;> decide

/-- With two-limb slots both stores of every row land inside the output region, so the
copy never needs a scratch word. -/
private theorem copyAccess {p n : Nat} (hn : n ≤ p) (hpos : 0 < n) (hp : p ≤ 64) (S : Nat)
    (hl : outputLimbs p 295147905175057858561 4294967296 = 2) :
    CopyAccess n (dimensionRegions p n image S 295147905175057858561 4294967296) := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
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
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 295147905175057858561 4294967296)
        (destination n i) 8 = true := by
      simp only [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes,
        iw, hl, Nat.mul_one, decide_eq_true_eq]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 295147905175057858561 4294967296)
        (destination n i + 8) 8 = true := by
      simp only [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes,
        iw, hl, Nat.mul_one, decide_eq_true_eq]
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

private theorem read_write_separate {n i j : Nat} (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j) ∧ word (source n i) ≠ word (destination n j + 8) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact ⟨encoded_ne (by omega) (by omega) (by omega), encoded_ne (by omega) (by omega) (by omega)⟩

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem destination_end {n : Nat} (dims : n ≤ 64) (hpos : 0 < n) :
    destination n n < 2 ^ 64 := by
  have hsize := Nat.mul_le_mul dims dims
  unfold destination DIMENSION_INPUT_BASE; omega

/-- Control and memory at the row boundary. All source words are preserved. The copied
prefix of the output holds exactly the corresponding source words together with their
sign-extension limbs. The end address lives in `x15`, which no instruction writes. -/
private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1004 else 0x1020
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n index)
  endp : s.getReg .x15 = word (destination n n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i
  highs : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = BitVec.sshiftRight (input i) 63

private theorem row_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (hi : index < n) (row : AtRow n index input s) :
    ∃ next, GuardedRuns regions image s next 7 7 ∧ AtRow n (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x28 .x7 63)
  let s3 := execInstrBr s2 (.SD .x11 .x7 0)
  let s4 := execInstrBr s3 (.SD .x11 .x28 8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let s6 := execInstrBr s5 (.ADDI .x11 .x11 16)
  let next := execInstrBr s6 (.BNE .x11 .x15 (-24))

  have pc : s.pc = 0x1004 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1008 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x100c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1010 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1014 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1018 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x101c := by change s5.pc + 4 = _; rw [at5]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hi hi
  have inMem64 : destination n index + 16 ≤ 2 ^ 64 := by unfold MEMORY_BYTES at inMemory; omega
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word (by omega) (destination_aligned _ _)
  have dstHigh : s3.getReg .x11 + 8 = word (destination n index + 8) := by
    change s.getReg .x11 + word 8 = _
    rw [row.dst, ← BitVec.ofNat_add]
  have storeHighOK : accessValid (s3.getReg .x11 + 8) 8 = true := by
    rw [dstHigh]
    apply access_word (by omega)
    have := destination_aligned n index
    omega
  have loaded : s1.getReg .x7 = input ⟨index, hi⟩ := by
    change s.getMem (s.getReg .x10 + signExtend12 8) = _
    rw [show signExtend12 (8 : BitVec 12) = (8 : BitVec 64) from rfl, srcWord]
    exact row.inputs ⟨index, hi⟩

  -- Each instruction is decoded from the submitted image at its actual PC.
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 2 (.base (.SRAI .x28 .x7 63)) (by decide) at1 rfl) rfl rfl
  have storeLow : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 3 (.base (.SD .x11 .x7 0)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.storeLow index hi
    change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have storeHigh : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 4 (.base (.SD .x11 .x28 8)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + 8).toNat 8 true = true
      rw [dstHigh]; exact access.storeHigh index hi
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [storeHighOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 5 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 6 (.base (.ADDI .x11 .x11 16)) (by decide) at5 rfl) rfl rfl
  have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 7 (.base (.BNE .x11 .x15 (-24))) (by decide) at6 rfl) rfl rfl
  refine ⟨next, load.thenDo shift |>.thenDo storeLow |>.thenDo storeHigh |>.thenDo advanceSrc
    |>.thenDo advanceDst |>.thenDo branch, ?_⟩

  -- The branch continues exactly when the output pointer has not reached the end address.
  have dstNext : destination n (index + 1) = destination n index + 16 := destination_succ n index
  have endBound := destination_end dims (show 0 < n by omega)
  have s6dst : s6.getReg .x11 = word (destination n (index + 1)) := by
    change s5.getReg .x11 + signExtend12 16 = _
    change s.getReg .x11 + signExtend12 16 = _
    rw [show signExtend12 (16 : BitVec 12) = (16 : BitVec 64) from rfl, row.dst]
    change word _ + word 16 = _
    rw [← BitVec.ofNat_add, dstNext]
  have s6end : s6.getReg .x15 = word (destination n n) := row.endp
  have nextPC : next.pc = if index + 1 < n then 0x1004 else 0x1020 := by
    by_cases more : index + 1 < n
    · have lt : destination n (index + 1) < destination n n := by unfold destination; omega
      have ne := encoded_ne (a := destination n (index + 1)) (b := destination n n)
        (by omega) endBound (by omega)
      simp [next, execInstrBr, s6dst, s6end, ne, more, MachineState.setPC, at6, signExtend13]
    · have eq : index + 1 = n := by omega
      simp [next, execInstrBr, s6dst, s6end, eq, MachineState.setPC, at6]
  have nextRegs (r : Reg) : next.getReg r = s6.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 8) then BitVec.sshiftRight (input ⟨index, hi⟩) 63
      else if a = word (destination n index) then input ⟨index, hi⟩ else s.getMem a := by
    have afterBranch : next.getMem a = s4.getMem a := by
      dsimp [next, execInstrBr]; split <;> simp [s6, s5, execInstrBr]
    rw [afterBranch]
    change (s3.setMem (s3.getReg .x11 + 8) (s3.getReg .x28)).getMem a = _
    rw [readMem_writeMem, dstHigh]
    have high : s3.getReg .x28 = BitVec.sshiftRight (input ⟨index, hi⟩) 63 := by
      change BitVec.sshiftRight (s1.getReg .x7) (63 : BitVec 6).toNat = _
      rw [loaded]; rfl
    rw [high]
    change (if a = word (destination n index + 8) then _ else
      (s2.setMem (s2.getReg .x11 + 0#64) (s2.getReg .x7)).getMem a) = _
    rw [readMem_writeMem, BitVec.add_zero]
    have low : s2.getReg .x7 = input ⟨index, hi⟩ := loaded
    have lowAddr : s2.getReg .x11 = word (destination n index) := row.dst
    rw [low, lowAddr]
    rfl

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; exact s6dst
  · rw [nextRegs]; exact row.endp
  · intro i
    have sep := read_write_separate dims i.isLt hi
    rw [nextMem, if_neg sep.2, if_neg sep.1, row.inputs]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      have ne : word (destination n i.val) ≠ word (destination n i.val + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne, if_pos rfl]
    · have lt := destination_lt (n := n) (show i.val < index by omega)
      have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound
      have ne1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      have ne2 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by omega)
      rw [nextMem, if_neg ne1, if_neg ne2, row.lows i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have lt := destination_lt (n := n) (show i.val < index by omega)
      have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound
      have al := destination_aligned n i.val
      have al2 := destination_aligned n index
      have ne1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by omega)
      have ne2 : word (destination n i.val + 8) ≠ word (destination n index) := by
        apply encoded_ne (by omega) (by omega)
        unfold destination at *; omega
      rw [nextMem, if_neg ne1, if_neg ne2, row.highs i (by omega)]

/-- Compose the checked seven-instruction loop one row at a time. -/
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

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 7 * n + 4 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (endr : s.getReg .x15 = word (destination n n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 7 * n + 4 := by
  let start := execInstrBr s (.SLLI .x6 .x12 3)
  have at1 : start.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have entry1 : GuardedRuns regions image s start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have atZero : AtRow n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega)⟩
    · change s.pc + 4 = if 0 < n then _ else _; rw [pc, if_pos (by omega)]; rfl
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
    · change s.getReg .x15 = word _; exact endr
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1020 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at3 : s1.pc = 0x1024 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at4 : s2.pc = 0x1028 := by change s1.pc + 4 = _; rw [at3]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 8 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 9 (.base (.ADDI .x10 .x0 0)) (by decide) at3 rfl) rfl rfl
  have steps := entry1.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 10 (.base .ECALL) (by decide) at4 rfl)
    rfl rfl (fuel - (7 * n + 4))
  dsimp only
  rw [show fuel = (1 + 7 * n + 1 + 1) + (fuel - (7 * n + 4) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.lows i i.isLt, fun i => copied.highs i i.isLt, by dsimp; omega⟩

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

/-- The copy loop with the uniform two-limb output slots the submitted ratio forces. -/
theorem run_width {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 7 * n + 4 ≤ W) (input : RiscvDimensionInput p basis)
    (hl : outputLimbs p 295147905175057858561 4294967296 = 2) :
    let result := execute image W (riscvDimensionInitial p image basis S 295147905175057858561 4294967296)
      (some (dimensionRegions p n image S 295147905175057858561 4294967296))
    result.exit = .success ∧ riscvDimensionOutput p n 295147905175057858561 4294967296 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 7 * n + 4 := by
  have iw : inputLimbs p = 1 := inputLimbs_one (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have endBase : riscvDimensionOutputBase p n + outputBytes p n 295147905175057858561 4294967296
      = destination n n := by
    simp only [riscvDimensionOutputBase, inputBytes, outputBytes, iw, hl, destination, Nat.mul_one]
    ring
  obtain ⟨succeeded, lows, highs, cycles⟩ :=
    execute_copy (riscvDimensionInitial p image basis S 295147905175057858561 4294967296)
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess hn pos hp S hl) pos (by omega) enough
    rfl rfl (congrArg word base) rfl (congrArg word endBase)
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
  have lowAddr : riscvDimensionOutputBase p n + 8 * (i.val * 2) = destination n i.val := by
    rw [base]; unfold destination; omega
  have highAddr : riscvDimensionOutputBase p n + 8 * (i.val * 2 + 1) = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  simp only [riscvDimensionOutput, hl, decodeSigned, lowAddr, highAddr, Nat.add_zero]
  rw [lows i, highs i]
  have wide := sign_extension_decode (BitVec.ofInt 64 (basis i ⟨0, pos⟩))
  rw [wide, exact]

end HermiteSVP.FirstColumnCopy
