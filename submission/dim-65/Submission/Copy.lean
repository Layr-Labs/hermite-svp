import Submission.Input
import Submission.FirstColumn

set_option maxHeartbeats 800000

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- 11-instruction (`44`-byte) first-column copy kernel for `inputLimbs = 1` and
`outputLimbs = 2`. Every row executes 7 instructions:
`LD, SD, SRAI, SD, ADD, ADDI, BNE`. -/
def image : Image := ⟨[
  0x00361313, --  0 (0x1000): slli x6,  x12, 3     (x6 = 8 * k, 1 cyc)
  0x00853483, --  1 (0x1004): ld   x9,  8(x10)     (load input row, 1 cyc)
  0x0095b023, --  2 (0x1008): sd   x9,  0(x11)     (store low limb, 1 cyc)
  0x43f4d493, --  3 (0x100c): srai x9,  x9, 63     (sign extension, 1 cyc)
  0x0095b423, --  4 (0x1010): sd   x9,  8(x11)     (store sign limb, 1 cyc)
  0x00650533, --  5 (0x1014): add  x10, x10, x6    (advance input, 1 cyc)
  0x01058593, --  6 (0x1018): addi x11, x11, 16    (advance output by 16, 1 cyc)
  0xfef594e3, --  7 (0x101c): bne  x11, x15, -24   (loop to 0x1004, 1 cyc)
  0x00100293, --  8 (0x1020): addi x5,  x0, 1      (x5 = 1, 1 cyc)
  0x00000513, --  9 (0x1024): addi x10, x0, 0      (status 0, 1 cyc)
  0x00000073  -- 10 (0x1028): ecall                (halt, 1 cyc)
], []⟩

private def source (k row : Nat) : Nat := DIMENSION_INPUT_BASE + 8 * (1 + k * row)
private def destination (k mo row : Nat) : Nat :=
  DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * mo * row
private abbrev word := BitVec.ofNat 64

private theorem outputBytes_eq (p k a b : Nat) :
    outputBytes p k a b = 8 * (k * outputLimbs p a b) := by
  unfold outputBytes
  ring

private theorem inputBytes_eq_one {p k : Nat} (hmi : inputLimbs p = 1) :
    inputBytes p k = 8 * (1 + k * k) := by
  unfold inputBytes
  rw [hmi]
  ring

/-- Monotonicity of the fixed space charge in the cutoff and dimension. -/
private theorem fixed_le {N p k a b : Nat} (hkp : k ≤ p) (hpN : p ≤ N) :
    fixedSpaceBits p k image a b ≤ fixedSpaceBits N N image a b := by
  have hkN : k ≤ N := hkp.trans hpN
  have hmi : inputLimbs p ≤ inputLimbs N := inputLimbs_mono hpN
  have hmo : outputLimbs p a b ≤ outputLimbs N a b := outputLimbs_mono hpN
  have hsq : k * k ≤ N * N := Nat.mul_le_mul hkN hkN
  have hin : k * k * inputLimbs p ≤ N * N * inputLimbs N := Nat.mul_le_mul hsq hmi
  have hout : k * outputLimbs p a b ≤ N * outputLimbs N a b := Nat.mul_le_mul hkN hmo
  have hin_bytes : inputBytes p k ≤ inputBytes N N := by
    unfold inputBytes
    exact Nat.mul_le_mul_left 8 (Nat.add_le_add_left hin 1)
  have hout_bytes : outputBytes p k a b ≤ outputBytes N N a b := by
    unfold outputBytes
    rw [show 8 * k * outputLimbs p a b = 8 * (k * outputLimbs p a b) by ring,
        show 8 * N * outputLimbs N a b = 8 * (N * outputLimbs N a b) by ring]
    exact Nat.mul_le_mul_left 8 hout
  unfold fixedSpaceBits
  have hsum : image.byteSize + inputBytes p k + outputBytes p k a b ≤
      image.byteSize + inputBytes N N + outputBytes N N a b := by omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 hsum) (33 * WORD_BITS)

private theorem source_lt_destination {k mo i j : Nat} (hi : i < k) (hj : j ≤ k) :
    source k i + 8 ≤ destination k mo j := by
  have hi1 : i + 1 ≤ k := by omega
  have hm := Nat.mul_le_mul_left k hi1
  rw [Nat.mul_succ] at hm
  have hki : k * i + 1 ≤ k * k := by omega
  unfold source destination DIMENSION_INPUT_BASE
  omega

private theorem destination_memory_le {k mo i off : Nat} (hk : k ≤ 1024) (hmo : mo ≤ 3)
    (hi : i ≤ k) (hoff : off ≤ 16) :
    destination k mo i + off + 8 ≤ MEMORY_BYTES := by
  have hsq : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hk hk
  have hmoi : 8 * mo * i ≤ 8 * 3 * 1024 := by
    have h1 : mo ≤ 3 := hmo
    have h2 : i ≤ 1024 := by omega
    calc
      8 * mo * i ≤ 8 * 3 * i := Nat.mul_le_mul_right i (Nat.mul_le_mul_left 8 h1)
      _ ≤ 8 * 3 * 1024 := Nat.mul_le_mul_left (8 * 3) h2
  have hsq8 : 8 * (k * k) ≤ 8 * (1024 * 1024) := Nat.mul_le_mul_left 8 hsq
  unfold destination MEMORY_BYTES DIMENSION_INPUT_BASE
  omega

private theorem destination_memory {k mo i off : Nat} (hk : k ≤ 1024) (hmo : mo ≤ 3)
    (hi : i < k) (hoff : off ≤ 16) :
    destination k mo i + off + 8 ≤ MEMORY_BYTES :=
  destination_memory_le hk hmo (le_of_lt hi) hoff

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    word x ≠ word y := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

private theorem readMem_writeMem (s : State) (addr b v : Word) :
    (s.setMem addr v).getMem b = if b = addr then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem exec_SD_mem (s : State) (rs1 rs2 : Reg) (offset : BitVec 12) (addr : Word) :
    (execInstrBr s (.SD rs1 rs2 offset)).getMem addr =
      if addr = s.getReg rs1 + signExtend12 offset then s.getReg rs2 else s.getMem addr := by
  change (s.setMem (s.getReg rs1 + signExtend12 offset) (s.getReg rs2)).getMem addr = _
  rw [readMem_writeMem]

private theorem exec_LD_mem (s : State) (rd rs1 : Reg) (offset : BitVec 12) (addr : Word) :
    (execInstrBr s (.LD rd rs1 offset)).getMem addr = s.getMem addr := by
  cases rd <;> simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]

private theorem exec_SRAI_mem (s : State) (rd rs1 : Reg) (shamt : BitVec 6) (addr : Word) :
    (execInstrBr s (.SRAI rd rs1 shamt)).getMem addr = s.getMem addr := by
  cases rd <;> simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]

private theorem exec_ADD_mem (s : State) (rd rs1 rs2 : Reg) (addr : Word) :
    (execInstrBr s (.ADD rd rs1 rs2)).getMem addr = s.getMem addr := by
  cases rd <;> simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]

private theorem exec_ADDI_mem (s : State) (rd rs1 : Reg) (imm : BitVec 12) (addr : Word) :
    (execInstrBr s (.ADDI rd rs1 imm)).getMem addr = s.getMem addr := by
  cases rd <;> simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]

private theorem exec_BNE_mem (s : State) (rs1 rs2 : Reg) (offset : BitVec 13) (addr : Word) :
    (execInstrBr s (.BNE rs1 rs2 offset)).getMem addr = s.getMem addr := by
  dsimp [execInstrBr]
  split <;> rfl

private theorem se12_0 : signExtend12 (0 : BitVec 12) = word 0 := by decide
private theorem se12_1 : signExtend12 (1 : BitVec 12) = word 1 := by decide
private theorem se12_8 : signExtend12 (8 : BitVec 12) = word 8 := by decide
private theorem se12_16 : signExtend12 (16 : BitVec 12) = word 16 := by decide

private theorem stride_shift (m : Nat) : word m <<< (3 : Nat) = word (8 * m) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word m * word 8 = word (8 * m)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem source_aligned (k i : Nat) : source k i % 8 = 0 := by
  have hfac : source k i = 8 * (262144 + (1 + k * i)) := by
    unfold source DIMENSION_INPUT_BASE
    ring
  rw [hfac]
  exact Nat.mul_mod_right 8 _

private theorem destination_aligned (k mo i off : Nat)
    (hoff : off = 0 ∨ off = 8) :
    (destination k mo i + off) % 8 = 0 := by
  rcases hoff with rfl | rfl
  · have hfac : destination k mo i + 0 = 8 * (262144 + (1 + k * k) + mo * i) := by
      unfold destination DIMENSION_INPUT_BASE
      ring
    rw [hfac]
    exact Nat.mul_mod_right 8 _
  · have hfac : destination k mo i + 8 = 8 * (262144 + (1 + k * k) + mo * i + 1) := by
      unfold destination DIMENSION_INPUT_BASE
      ring
    rw [hfac]
    exact Nat.mul_mod_right 8 _

private structure CopyAccess (k mo : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < k, regions.permits image (word (source k i)).toNat 8 false = true
  storeLow : ∀ i < k, regions.permits image (word (destination k mo i)).toNat 8 true = true
  storeHigh : ∀ i < k, regions.permits image (word (destination k mo i + 8)).toNat 8 true = true

private theorem copyAccess_mo {N p k S a b : Nat}
    (hkp : k ≤ p) (hpN : p ≤ N) (hN : N ≤ 160)
    (hmi : inputLimbs p = 1)
    (hM : outputLimbs p a b = 2) :
    CopyAccess k 2 (dimensionRegions p k image S a b) := by
  have hkN : k ≤ N := hkp.trans hpN
  have hk1024 : k ≤ 1024 := by omega
  have hbase : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    simp [riscvDimensionOutputBase, inputBytes, hmi]
  have houtBytes : outputBytes p k a b = 8 * (k * 2) := by
    rw [outputBytes_eq, hM]
  have out_contains (i off : Nat) (hi : i < k) (hoff : off + 8 ≤ 8 * 2) :
      regionContains (riscvDimensionOutputBase p k, outputBytes p k a b)
        (destination k 2 i + off) 8 = true := by
    simp only [regionContains, decide_eq_true_eq]
    rw [hbase, houtBytes]
    unfold destination
    have hmul : 8 * 2 * (i + 1) ≤ 8 * (k * 2) := by
      have h1 := Nat.mul_le_mul_left (8 * 2) (show i + 1 ≤ k by omega)
      have heq : 8 * 2 * k = 8 * (k * 2) := by ring
      rwa [heq] at h1
    have hstep : 8 * 2 * i + off + 8 ≤ 8 * 2 * (i + 1) := by omega
    omega
  have hword_lt (x : Nat) (hx : x + 8 ≤ MEMORY_BYTES) : x < 2 ^ 64 := by
    unfold MEMORY_BYTES at hx; omega
  constructor
  · -- load
    intro i hi
    have hi1 : i + 1 ≤ k := by omega
    have hm := Nat.mul_le_mul_left k hi1
    rw [Nat.mul_succ] at hm
    have hki : k * i + 1 ≤ k * k := by omega
    have haddr : source k i + 8 ≤ MEMORY_BYTES := by
      have hsep := source_lt_destination (mo := 2) (j := 0) hi (by omega)
      have hmem := destination_memory (mo := 2) (i := 0) (off := 0) hk1024 (by omega)
        (show 0 < k by omega) (by decide)
      omega
    have haddr64 : source k i < 2 ^ 64 := hword_lt _ haddr
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) (source k i) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      unfold source
      rw [inputBytes_eq_one hmi]
      omega
    have hword : (word (source k i)).toNat = source k i :=
      (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt haddr64)
    rw [hword]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · -- low store
    intro i hi
    have hmem := destination_memory (mo := 2) (i := i) (off := 0) hk1024 (by omega) hi (by decide)
    have haddr64 : destination k 2 i < 2 ^ 64 := hword_lt _ (by omega)
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k a b)
        (destination k 2 i) 8 = true := by
      exact out_contains i 0 hi (by omega)
    have hword : (word (destination k 2 i)).toNat = destination k 2 i :=
      (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt haddr64)
    rw [hword]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · -- high store
    intro i hi
    have hmem := destination_memory (mo := 2) (i := i) (off := 8) hk1024 (by omega) hi (by decide)
    have haddr64 : destination k 2 i + 8 < 2 ^ 64 := hword_lt _ (by omega)
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k a b)
        (destination k 2 i + 8) 8 = true := by
      exact out_contains i 8 hi (by omega)
    have hword : (word (destination k 2 i + 8)).toNat = destination k 2 i + 8 :=
      (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt haddr64)
    rw [hword]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem copyAccess {N p k S a b : Nat} (hkp : k ≤ p) (hpN : p ≤ N) (hN : N ≤ 160)
    (hmi : inputLimbs p = 1)
    (hmo : outputLimbs p a b = 2) :
    CopyAccess k (outputLimbs p a b) (dimensionRegions p k image S a b) := by
  rw [hmo]
  exact copyAccess_mo hkp hpN hN hmi hmo

private structure AtRow (k mo index : Nat) (input : Fin k → Word) (s : State) : Prop where
  pc : s.pc = if index < k then 0x1004 else 0x1020
  strideIn : s.getReg .x6 = word (8 * k)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (k * index))
  dst : s.getReg .x11 = word (destination k mo index)
  endPtr : s.getReg .x15 = word (destination k mo k)
  inputs : ∀ i : Fin k, s.getMem (word (source k i.val)) = input i
  outputsLow : ∀ i : Fin k, i.val < index → s.getMem (word (destination k mo i.val)) = input i
  outputsHigh : ∀ i : Fin k, i.val < index →
    s.getMem (word (destination k mo i.val + 8)) = (input i).sshiftRight 63

private theorem row_step {k mo index : Nat} {input : Fin k → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess k mo regions) (dims : k ≤ 1024)
    (hmo : mo = 2) (hi : index < k) (row : AtRow k mo index input s) :
    ∃ next, GuardedRuns regions image s next 7 7 ∧ AtRow k mo (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x9 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x9 0)
  let s3 := execInstrBr s2 (.SRAI .x9 .x9 63)
  let s4 := execInstrBr s3 (.SD .x11 .x9 8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let s6 := execInstrBr s5 (.ADDI .x11 .x11 16)
  let next := execInstrBr s6 (.BNE .x11 .x15 (-24))
  let rowAddr := destination k mo index
  let inputIdx : Word := input ⟨index, hi⟩
  let signIdx : Word := inputIdx.sshiftRight 63

  have pc : s.pc = 0x1004 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1008 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x100c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1010 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1014 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1018 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x101c := by change s5.pc + 4 = _; rw [at5]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source k index) := by
    rw [row.src]
    change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
    congr 1
    unfold source
    omega
  have dstWord : s.getReg .x11 = word rowAddr := row.dst
  have memSource : s.getMem (word (source k index)) = inputIdx := row.inputs ⟨index, hi⟩

  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]
    apply access_word
    · have hsep := source_lt_destination (mo := mo) (j := 0) hi (by omega)
      have hmem := destination_memory (mo := mo) (i := 0) (off := 0) dims (by omega)
        (show 0 < k by omega) (by decide)
      omega
    · exact source_aligned k index
  have s1x9 : s1.getReg .x9 = inputIdx := by
    change s.getMem (s.getReg .x10 + 8) = inputIdx
    rw [srcWord, memSource]
  have s1x11 : s1.getReg .x11 = word rowAddr := by
    change s.getReg .x11 = word rowAddr
    exact dstWord
  have s2x11 : s2.getReg .x11 = word rowAddr := by
    change s1.getReg .x11 = word rowAddr
    exact s1x11
  have s3x11 : s3.getReg .x11 = word rowAddr := by
    change s2.getReg .x11 = word rowAddr
    exact s2x11
  have s4x11 : s4.getReg .x11 = word rowAddr := by
    change s3.getReg .x11 = word rowAddr
    exact s3x11
  have s5x11 : s5.getReg .x11 = word rowAddr := by
    change s4.getReg .x11 = word rowAddr
    exact s4x11
  have s2x9 : s2.getReg .x9 = inputIdx := by
    change s1.getReg .x9 = inputIdx
    exact s1x9
  have s3x9 : s3.getReg .x9 = signIdx := by
    change (s2.getReg .x9).sshiftRight 63 = signIdx
    rw [s2x9]
  have s4x9 : s4.getReg .x9 = signIdx := by
    change s3.getReg .x9 = signIdx
    exact s3x9
  have s5x6 : s5.getReg .x6 = word (8 * k) := by
    change s.getReg .x6 = word (8 * k)
    exact row.strideIn
  have s6x6 : s6.getReg .x6 = word (8 * k) := by
    change s5.getReg .x6 = word (8 * k)
    exact s5x6
  have s5x10 : s5.getReg .x10 = s.getReg .x10 + s.getReg .x6 := by
    change s4.getReg .x10 + s4.getReg .x6 = _
    have h10 : s4.getReg .x10 = s.getReg .x10 := rfl
    have h6 : s4.getReg .x6 = s.getReg .x6 := rfl
    rw [h10, h6]
  have s6x10 : s6.getReg .x10 = s.getReg .x10 + s.getReg .x6 := by
    change s5.getReg .x10 = _
    exact s5x10
  have s6x15 : s6.getReg .x15 = word (destination k mo k) := by
    change s.getReg .x15 = word (destination k mo k)
    exact row.endPtr
  have storeLowOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [dstWord]
    apply access_word
    · exact destination_memory (mo := mo) (i := index) (off := 0) dims (by omega) hi (by decide)
    · exact destination_aligned k mo index 0 (Or.inl rfl)
  have storeHighOK : accessValid (s3.getReg .x11 + word 8) 8 = true := by
    rw [s3x11, ← BitVec.ofNat_add]
    apply access_word
    · exact destination_memory (mo := mo) (i := index) (off := 8) dims (by omega) hi (by decide)
    · exact destination_aligned k mo index 8 (Or.inr rfl)

  have g1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1 (.base (.LD .x9 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]
      exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]
    rfl
  have g2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 2 (.base (.SD .x11 .x9 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]
      change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [dstWord]
      exact access.storeLow index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeLowOK]
    rfl
  have g3 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 3 (.base (.SRAI .x9 .x9 63)) (by decide) at2 rfl) rfl rfl
  have g4 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 4 (.base (.SD .x11 .x9 8)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + word 8).toNat 8 true = true
      rw [s3x11, ← BitVec.ofNat_add]
      exact access.storeHigh index hi
    change (if accessValid (s3.getReg .x11 + word 8) 8 then some s4 else none) = _
    rw [storeHighOK]
    rfl
  have g5 : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 5 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have g6 : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 6 (.base (.ADDI .x11 .x11 16)) (by decide) at5 rfl) rfl rfl
  have g7 : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 7 (.base (.BNE .x11 .x15 (-24))) (by decide) at6 rfl) rfl rfl

  have steps7 : (1 : Nat) + 1 + 1 + 1 + 1 + 1 + 1 = 7 := by decide
  refine ⟨next, ?_, ?_⟩
  · simpa only [steps7] using
      (((((g1.thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6).thenDo g7

  -- memory after the row's two stores
  have s4mem (addr : Word) : s4.getMem addr =
      if addr = word (rowAddr + 8) then signIdx
      else if addr = word rowAddr then inputIdx
      else s.getMem addr := by
    have h4 : s4.getMem addr =
        if addr = word (rowAddr + 8) then signIdx else s2.getMem addr := by
      have h3m : s3.getMem addr = s2.getMem addr := exec_SRAI_mem s2 .x9 .x9 63 addr
      change (execInstrBr s3 (.SD .x11 .x9 8)).getMem addr = _
      rw [exec_SD_mem, se12_8, s3x11, s3x9, ← BitVec.ofNat_add, h3m]
    have h2 : s2.getMem addr =
        if addr = word rowAddr then inputIdx else s.getMem addr := by
      have h1m : s1.getMem addr = s.getMem addr := exec_LD_mem s .x9 .x10 8 addr
      change (execInstrBr s1 (.SD .x11 .x9 0)).getMem addr = _
      rw [exec_SD_mem, se12_0, s1x11, s1x9, ← BitVec.ofNat_add, Nat.add_zero, h1m]
    rw [h4, h2]

  have nextMem (addr : Word) : next.getMem addr =
      if addr = word (rowAddr + 8) then signIdx
      else if addr = word rowAddr then inputIdx
      else s.getMem addr := by
    have hbr : next.getMem addr = s6.getMem addr := exec_BNE_mem s6 .x11 .x15 (-24) addr
    rw [hbr]
    have h6 : s6.getMem addr = s5.getMem addr := exec_ADDI_mem s5 .x11 .x11 16 addr
    have h5 : s5.getMem addr = s4.getMem addr := exec_ADD_mem s4 .x10 .x10 .x6 addr
    rw [h6, h5, s4mem]

  have nextDst : s6.getReg .x11 = word (destination k mo (index + 1)) := by
    change s5.getReg .x11 + signExtend12 (16 : BitVec 12) = _
    rw [se12_16, s5x11, ← BitVec.ofNat_add]
    apply congrArg word
    unfold rowAddr destination
    rw [hmo]
    ring
  have nextEnd : s6.getReg .x15 = word (destination k mo k) := s6x15

  have nextPC : next.pc = if index + 1 < k then 0x1004 else 0x1020 := by
    by_cases more : index + 1 < k
    · have hmemNext := destination_memory (mo := mo) (i := index + 1) (off := 0) dims (by omega)
        (show index + 1 < k by omega) (by decide)
      have hmemEnd := destination_memory_le (mo := mo) (i := k) (off := 0) dims (by omega)
        (le_refl k) (by decide)
      have hne : word (destination k mo (index + 1)) ≠ word (destination k mo k) := by
        apply encoded_ne
        · have h := hmemNext; unfold MEMORY_BYTES at h; omega
        · have h := hmemEnd; unfold MEMORY_BYTES at h; omega
        · rcases hmo with rfl <;> unfold destination at * <;> omega
      simp [next, execInstrBr, nextDst, nextEnd, hne, more, MachineState.setPC, at6, signExtend13]
    · have heq : index + 1 = k := by omega
      simp [next, execInstrBr, nextDst, nextEnd, heq, MachineState.setPC, at6]

  have nextRegs (r : Reg) : next.getReg r = s6.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp

  have source_mem_ne (i : Fin k) (off : Nat) (hoff : off = 0 ∨ off = 8) :
      word (source k i.val) ≠ word (rowAddr + off) := by
    have hsep := source_lt_destination (mo := mo) (j := index) i.isLt (by omega)
    have hmem := destination_memory (mo := mo) (i := index) (off := off) dims (by omega) hi (by omega)
    rcases hoff with rfl | rfl <;> apply encoded_ne <;>
      unfold rowAddr at * <;> unfold MEMORY_BYTES at * <;> omega

  have prior_ne (i : Fin k) (hl : i.val < index) (off off' : Nat)
      (hoff : off = 0 ∨ off = 8) (hoff' : off' = 0 ∨ off' = 8) :
      word (destination k mo i.val + off) ≠ word (rowAddr + off') := by
    have hmemI := destination_memory (mo := mo) (i := i.val) (off := off) dims (by omega) i.isLt (by omega)
    have hmemRow := destination_memory (mo := mo) (i := index) (off := off') dims (by omega) hi (by omega)
    rcases hoff with rfl | rfl <;> rcases hoff' with rfl | rfl <;>
      apply encoded_ne <;> unfold rowAddr destination at * <;> rw [hmo] at * <;>
      unfold MEMORY_BYTES at * <;> omega

  have current_ne (off off' : Nat)
      (hoff : off = 0 ∨ off = 8) (hoff' : off' = 0 ∨ off' = 8)
      (hne : off ≠ off') : word (rowAddr + off) ≠ word (rowAddr + off') := by
    have hmo3 : mo ≤ 3 := by omega
    have hmem := destination_memory (mo := mo) (i := index) (off := 8) dims hmo3 hi (by decide)
    unfold MEMORY_BYTES at hmem
    rcases hoff with rfl | rfl <;> rcases hoff' with rfl | rfl
    all_goals first
      | exact False.elim (absurd rfl hne)
      | (apply encoded_ne <;> omega)

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]
    exact s6x6
  · rw [nextRegs, s6x10, row.src, row.strideIn, ← BitVec.ofNat_add]
    apply congrArg word
    ring
  · rw [nextRegs]
    exact nextDst
  · rw [nextRegs]
    exact s6x15
  · intro i
    rw [nextMem]
    have hne1 := source_mem_ne i 8 (Or.inr rfl)
    have hne0 : word (source k i.val) ≠ word rowAddr := by
      simpa using source_mem_ne i 0 (Or.inl rfl)
    simp only [hne1, hne0, ite_false]
    exact row.inputs i
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index
    · -- current row, low limb
      have hdest : destination k mo i.val = rowAddr := by simp [rowAddr, same]
      have hii : input i = inputIdx := by
        unfold inputIdx
        congr 1
        exact Fin.ext same
      rw [hdest]
      have hne8 : word rowAddr ≠ word (rowAddr + 8) := by
        simpa using current_ne 0 8 (Or.inl rfl) (Or.inr rfl) (by decide)
      rw [if_neg hne8, if_pos rfl, hii]
    · have hlt : i.val < index := by omega
      have hlow := row.outputsLow i hlt
      have hne8 : word (destination k mo i.val) ≠ word (rowAddr + 8) :=
        prior_ne i hlt 0 8 (Or.inl rfl) (Or.inr rfl)
      have hne0 : word (destination k mo i.val) ≠ word rowAddr :=
        prior_ne i hlt 0 0 (Or.inl rfl) (Or.inl rfl)
      rw [if_neg hne8, if_neg hne0, hlow]
  · intro i earlier
    rw [nextMem]
    by_cases same : i.val = index
    · -- current row, high limb
      have hdest : destination k mo i.val + 8 = rowAddr + 8 := by simp [rowAddr, same]
      have hii : input i = inputIdx := by
        unfold inputIdx
        congr 1
        exact Fin.ext same
      rw [hdest, if_pos rfl, hii]
    · have hlt : i.val < index := by omega
      have hhigh := row.outputsHigh i hlt
      have hne8 : word (destination k mo i.val + 8) ≠ word (rowAddr + 8) :=
        prior_ne i hlt 8 8 (Or.inr rfl) (Or.inr rfl)
      have hne0 : word (destination k mo i.val + 8) ≠ word rowAddr :=
        prior_ne i hlt 8 0 (Or.inr rfl) (Or.inl rfl)
      rw [if_neg hne8, if_neg hne0, hhigh]

private theorem copy_rows {k mo : Nat} {input : Fin k → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess k mo regions) (dims : k ≤ 1024)
    (hmo : mo = 2) (initial : AtRow k mo 0 input start) (m : Nat) (hm : m ≤ k) :
    ∃ finish, GuardedRuns regions image start finish (7 * m) (7 * m) ∧
      AtRow k mo m input finish := by
  induction m with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ m ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims hmo (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

/-- Symbolic execution of the 11-instruction copy kernel for all `1 ≤ k ≤ p ≤ N ≤ 160`
with `inputLimbs p = 1` and `outputLimbs p a b = 2`. -/
theorem run {N p k W S a b : Nat} (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hpN : p ≤ N) (hN : N ≤ 160)
    (hb : 0 < b)
    (hN13 : 13 ≤ N)
    (hM : 6 ^ N ≤ (2 ^ riscvDimensionEntryBits N - 1) * 5 ^ N)
    (hmi : inputLimbs p = 1)
    (hmo : outputLimbs p a b = 2)
    (hgamma : b ^ 2 * (N * (2 ^ riscvDimensionEntryBits N - 1) ^ 2
        - 2 * (2 ^ riscvDimensionEntryBits N - 1) + 1) ≤ a ^ 2)
    (enough : 7 * k + 4 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p k image S a b))
    result.exit = .success ∧
      riscvDimensionOutput p k a b result.state = (fun i : Fin k => basis i ⟨0, hk0⟩) ∧
      result.cycles = 7 * k + 4 := by
  let mo := outputLimbs p a b
  let initial := riscvDimensionInitial p image basis S a b
  let regions := dimensionRegions p k image S a b
  have hk1024 : k ≤ 1024 := by omega
  have hbase : riscvDimensionOutputBase p k = destination k mo 0 := by
    simp [riscvDimensionOutputBase, inputBytes, destination, hmi]
  have hendBase : riscvDimensionOutputBase p k + outputBytes p k a b = destination k mo k := by
    rw [outputBytes_eq, hbase]
    unfold destination
    ring
  have hbase' : riscvDimensionOutputBase p k = destination k (outputLimbs p a b) 0 := hbase
  have hendBase' : riscvDimensionOutputBase p k + outputBytes p k a b =
      destination k (outputLimbs p a b) k := hendBase
  let start := execInstrBr initial (.SLLI .x6 .x12 3)
  have pc0 : initial.pc = 0x1000 := rfl
  have pc1 : start.pc = 0x1004 := by change initial.pc + 4 = _; rw [pc0]; rfl
  have p0 : GuardedRuns regions image initial start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image initial 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc0 rfl) rfl rfl
  have prologue : GuardedRuns regions image initial start 1 1 := p0

  have atZero : AtRow k mo 0 (fun i => BitVec.ofInt 64 (basis i ⟨0, hk0⟩)) start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc1, if_pos hk0]
    · change word k <<< (3 : Nat) = word (8 * k)
      exact stride_shift k
    · change word DIMENSION_INPUT_BASE = word (DIMENSION_INPUT_BASE + 8 * (k * 0))
      simp
    · change BitVec.ofNat 64 (riscvDimensionOutputBase p k) = word (destination k mo 0)
      rw [hbase]
    · change BitVec.ofNat 64 (riscvDimensionOutputBase p k + outputBytes p k a b) =
          word (destination k mo k)
      rw [hendBase]
    · intro i
      -- initial input memory at source k i.value
      have hmem := Starter.initial_firstColumn_limb (p := p) (k := k) (by omega) hk0 hkp
        image basis S a b i 0 (by rw [hmi]; omega)
      have hmem' : initial.getMem (word (source k i.val)) =
          BitVec.ofInt 64 (basis i ⟨0, hk0⟩) := by
        simpa [source, hmi, signedLimb, Nat.mul_comm] using hmem
      change initial.getMem (word (source k i.val)) = _
      exact hmem'
    · exact fun i hi => (Nat.not_lt_zero i.val hi).elim
    · exact fun i hi => (Nat.not_lt_zero i.val hi).elim

  obtain ⟨finish, rows, copied⟩ :=
    copy_rows (copyAccess hkp hpN hN hmi hmo) hk1024 hmo atZero k (le_refl k)
  have afterLoop : finish.pc = 0x1020 := by simpa using copied.pc

  let e1 := execInstrBr finish (.ADDI .x5 .x0 1)
  have pe1 : e1.pc = 0x1024 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have ep1 : GuardedRuns regions image finish e1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 8 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  let e2 := execInstrBr e1 (.ADDI .x10 .x0 0)
  have pe2 : e2.pc = 0x1028 := by change e1.pc + 4 = _; rw [pe1]; rfl
  have ep2 : GuardedRuns regions image e1 e2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e1 9 (.base (.ADDI .x10 .x0 0)) (by decide) pe1 rfl) rfl rfl

  let steps := 7 * k + 3
  have total : GuardedRuns regions image initial e2 steps steps := by
    have h : GuardedRuns regions image initial e2 (1 + 7 * k + 2) (1 + 7 * k + 2) :=
      (prologue.thenDo rows).thenDo (ep1.thenDo ep2)
    have hsteps : 1 + 7 * k + 2 = steps := by dsimp [steps]; omega
    simpa [hsteps] using h
  have halt1 : e2.getReg .x5 = 1 := by
    change BitVec.ofNat 64 (1 : Nat) = word 1
    rfl
  have halted := total.halt_success
    (fetch_of_code image e2 10 (.base .ECALL) (by decide) pe2 rfl)
    halt1 rfl (W - (7 * k + 4))
  have hW : W = steps + ((W - (7 * k + 4)) + 1) := by dsimp [steps]; omega
  dsimp only
  change (execute image W initial (some regions)).exit = .success ∧
    riscvDimensionOutput p k a b (execute image W initial (some regions)).state = _ ∧
    (execute image W initial (some regions)).cycles = 7 * k + 4
  rw [hW, halted]
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    have entry := input.2 i ⟨0, hk0⟩
    have emem : ∀ addr, e2.getMem addr = finish.getMem addr := fun _ => rfl
    dsimp only [riscvDimensionOutput]
    simp only [emem]
    have colmem : ∀ j < outputLimbs p a b,
        finish.getMem (word (riscvDimensionOutputBase p k + 8 * (i.val * outputLimbs p a b + j))) =
          signedLimb (basis i ⟨0, hk0⟩) j := by
      intro j hj
      have hj2 : j < 2 := by omega
      have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl
      · -- limb 0: low store
        have h := copied.outputsLow i i.isLt
        have addr : riscvDimensionOutputBase p k + 8 * (i.val * outputLimbs p a b) =
            destination k (outputLimbs p a b) i.val := by
          rw [hbase']
          unfold destination
          ring
        rw [show i.val * outputLimbs p a b + 0 = i.val * outputLimbs p a b by omega, addr]
        change finish.getMem (word (destination k (outputLimbs p a b) i.val)) =
          BitVec.ofInt 64 (basis i ⟨0, hk0⟩)
        exact h
      · -- limb 1: stored sign extension equals signedLimb 1
        have h := copied.outputsHigh i i.isLt
        have addr : riscvDimensionOutputBase p k + 8 * (i.val * outputLimbs p a b + 1) =
            destination k (outputLimbs p a b) i.val + 8 := by
          rw [hbase']
          unfold destination
          ring
        have hsign := Starter.signLimb_sshiftRight_eq (p := p) (x := basis i ⟨0, hk0⟩) entry
          (j := 1) (by omega)
        have hsign' : (BitVec.ofInt 64 (basis i ⟨0, hk0⟩)).sshiftRight 63 =
            signedLimb (basis i ⟨0, hk0⟩) 1 := by
          simpa [hmi, signedLimb] using hsign
        rw [addr, h]
        exact hsign'
    have hdecode := decodeSigned_congr (outputLimbs p a b)
      (fun j => finish.getMem (word (riscvDimensionOutputBase p k + 8 * (i.val * outputLimbs p a b + j))))
      (signedLimb (basis i ⟨0, hk0⟩))
      (fun j hj => colmem j hj)
    rw [hdecode]
    have hshort := RiscvChallenge.firstColumn_short hk0 hkp hpN hb hN13 hM hgamma basis input
    exact hermite_output_roundTrip hk0 hkp (by omega) hb input hshort.2.2 i
  · dsimp

/-- Layout validity for the 11-instruction kernel with no scratch. -/
theorem layoutValid {N p k S a b : Nat}
    (hkp : k ≤ p) (hpN : p ≤ N) (hN : N ≤ 160)
    (hmiN : inputLimbs N = 1)
    (hmoN : outputLimbs N a b = 2)
    (hS_lo : fixedSpaceBits N N image a b ≤ S)
    (hS_hi : S ≤ 2 ^ 60) :
    DimensionLayoutValid p k image S a b := by
  have hkN : k ≤ N := hkp.trans hpN
  have hmiP : inputLimbs p = 1 := by
    have hle : inputLimbs p ≤ inputLimbs N := inputLimbs_mono hpN
    have hpos := inputLimbs_pos p
    omega
  have hmoP : outputLimbs p a b ≤ 2 := (outputLimbs_mono hpN).trans (by omega)
  have hfixed := fixed_le (a := a) (b := b) hkp hpN
  have hfixedS : fixedSpaceBits p k image a b ≤ S := by omega
  have hsize : image.byteSize = 44 := by decide
  have hdata : Riscv.dataBase image = 2 ^ 64 := by decide
  refine ⟨?_, hfixedS, ?_⟩
  · rw [hsize]
    decide
  · dsimp only [dimensionRegions]
    have hk160 : k ≤ 160 := by omega
    have hsq : k * k ≤ 160 * 160 := Nat.mul_le_mul hk160 hk160
    have hin : inputBytes p k = 8 * (1 + k * k) := inputBytes_eq_one hmiP
    have hout : outputBytes p k a b ≤ 8 * (160 * 2) := by
      rw [outputBytes_eq]
      exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul hk160 hmoP)
    have hscr : (S - fixedSpaceBits p k image a b) / 8 ≤ S :=
      (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    rw [hdata]
    unfold riscvDimensionOutputBase DIMENSION_INPUT_BASE
    omega

end HermiteSVP.FirstColumnCopy
