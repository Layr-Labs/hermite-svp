import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Copy each signed input word and sign-extend it into its two-word output slot.
The loop terminates when the output pointer reaches the precomputed end address
`a1 + 16*k`, avoiding a separate loop counter. -/
def image : Image := ⟨[
  0x00361313, -- slli x6, a2, 3        (x6 = 8*k input row stride)
  0x00461E93, -- slli x29, a2, 4       (x29 = 16*k)
  0x01D58E33, -- add  x28, a1, x29     (x28 = output end = a1 + 16*k)
  0x00853383, -- ld   x7, 8(a0)
  0x0075b023, -- sd   x7, 0(a1)
  0x43f3d393, -- srai x7, x7, 63
  0x0075b423, -- sd   x7, 8(a1)
  0x00650533, -- add  a0, a0, x6
  0x01058593, -- addi a1, a1, 16
  0xFFC594E3, -- bne  a1, x28, -24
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
private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x100c else 0x1028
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
  have pc : s.pc = 0x100c := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1010 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1014 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1018 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x101c := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1020 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x1024 := by change s5.pc + 4 = _; rw [at5]; rfl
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
    apply GuardedRuns.ordinary (fetch_of_code image s 3 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 4 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.store index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have extend : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 5 (.base (.SRAI .x7 .x7 63)) (by decide) at2 rfl) rfl rfl
  have storeHigh : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 6 (.base (.SD .x11 .x7 8)) (by decide) at3 rfl)
    · change regions.permits image (s.getReg .x11 + 8).toNat 8 true = true
      rw [highWord]; exact access.storeHigh index hi
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [highOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 7 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 8 (.base (.ADDI .x11 .x11 16)) (by decide) at5 rfl) rfl rfl
  have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 9 (.base (.BNE .x11 .x28 (-24))) (by decide) at6 rfl) rfl rfl
  refine ⟨next, load.thenDo store |>.thenDo extend |>.thenDo storeHigh |>.thenDo advanceSrc
    |>.thenDo advanceDst |>.thenDo branch, ?_⟩
  have dstVal : s6.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 16 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have aendVal : s6.getReg .x28 = word (destination n n) := by
    change s.getReg .x28 = _; exact row.aend
  have nextPC : next.pc = if index + 1 < n then 0x100c else 0x1028 := by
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
private theorem copy_rows {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64) (initial : AtRow n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (7 * k) (7 * k) ∧ AtRow n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 7 * n + 6 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = (input i).sshiftRight 63) ∧
      result.cycles = 7 * n + 6 := by
  let p1 := execInstrBr s (.SLLI .x6 .x12 3)
  let p2 := execInstrBr p1 (.SLLI .x29 .x12 4)
  let start := execInstrBr p2 (.ADD .x28 .x11 .x29)
  have p1pc : p1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have p2pc : p2.pc = 0x1008 := by change p1.pc + 4 = _; rw [p1pc]; rfl
  have startpc : start.pc = 0x100c := by change p2.pc + 4 = _; rw [p2pc]; rfl
  have g1 : GuardedRuns regions image s p1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have g2 : GuardedRuns regions image p1 p2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p1 1 (.base (.SLLI .x29 .x12 4)) (by decide) p1pc rfl) rfl rfl
  have g3 : GuardedRuns regions image p2 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p2 2 (.base (.ADD .x28 .x11 .x29)) (by decide) p2pc rfl) rfl rfl
  have entry : GuardedRuns regions image s start 3 3 := g1.thenDo g2 |>.thenDo g3
  have atZero : AtRow n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · rw [if_pos (show 0 < n by omega)]; exact startpc
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x11 + s.getReg .x12 <<< 4 = _
      rw [dst, count, span_shift, ← BitVec.ofNat_add]
      apply congrArg word; unfold destination; omega
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1028 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x102c := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1030 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 10 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 11 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := entry.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 12 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (7 * n + 6))
  dsimp only
  rw [show fuel = (3 + 7 * n + 1 + 1) + (fuel - (7 * n + 6) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs i i.isLt, fun i => copied.outputHigh i i.isLt, by dsimp; omega⟩

/-- Extending a word with its sign word preserves its signed integer value. -/
private theorem decode_sign_extension (w : Word) :
    (w.toNat : Int) + (2 : Int)^64 * (w.sshiftRight 63).toInt = w.toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp only [BitVec.toInt_eq_toNat_cond]
  have bound := w.isLt
  split <;> norm_num at * <;> omega

/-- The sign-extending copy loop fits the common budget at every dimension and precision
through 64. Additional reserved scratch and unused cycle fuel do not affect the output. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 7 * n + 6 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 68719476736 1)
      (some (dimensionRegions p n image S 68719476736 1))
    result.exit = .success ∧ riscvDimensionOutput p n 68719476736 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 7 * n + 6 := by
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
