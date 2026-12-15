import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- 13-instruction adaptive sentinel-loop copy handling both `outputLimbs = 1`
    and `outputLimbs = 2` (with `inputLimbs = 1`): 6*k + 4 cycles when `mo = 1`,
    9*k + 4 cycles when `mo = 2`, 52 code bytes. -/
def image : Image := ⟨[0x00361313, 0x00853383, 0x0075b023, 0x00650533, 0x00858593, 0x00d70863, 0x43f3d393, 0x0075b023, 0x00858593, 0xfef590e3, 0x00100293, 0x00000513, 0x00000073], []⟩

private def source (k row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + k * row)
private def destination (k mo row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * mo * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {k mo i j : Nat} (dims : k ≤ 56) (hmo : mo = 1 ∨ mo = 2)
    (hi : i < k) (hj : j ≤ k) :
    source k i + 8 ≤ destination k mo 0 ∧ destination k mo j + 8 * mo ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < k by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  rcases hmo with rfl | rfl <;> omega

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

private theorem read_write_separate {k mo i j limb : Nat} (dims : k ≤ 56) (hmo : mo = 1 ∨ mo = 2)
    (hi : i < k) (hj : j < k) (hl : limb < mo) :
    word (source k i) ≠ word (destination k mo j + 8 * limb) := by
  obtain ⟨h, h64⟩ := address_bounds (j := j) dims hmo hi (by omega)
  have hj0 : destination k mo 0 ≤ destination k mo j := by unfold destination; omega
  unfold MEMORY_BYTES at h64
  rcases hmo with rfl | rfl <;> exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (addr b v : Word) :
    (s.setMem addr v).getMem b = if b = addr then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (k : Nat) : word k <<< 3 = word (8 * k) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word k * word 8 = word (8 * k)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private structure CopyAccess (k mo : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < k, regions.permits image (word (source k i)).toNat 8 false = true
  storeLow : ∀ i < k, regions.permits image (word (destination k mo i)).toNat 8 true = true
  storeHigh : mo = 2 → ∀ i < k, regions.permits image (word (destination k mo i + 8)).toNat 8 true = true

private theorem copyAccess {p k : Nat} (hk : k ≤ p) (hp : p ≤ 56) (S : Nat) :
    CopyAccess k (outputLimbs p 216282079981964 26917) (dimensionRegions p k image S 216282079981964 26917) := by
  have iw : inputLimbs p = 1 := inputWidth hp
  have ow := outputWidth_cases hp
  constructor
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (j := 0) (by omega) ow hi (by omega)
    have haddr : source k i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) (source k i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < k by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (j := i) (by omega) ow hi (by omega)
    have haddr : destination k (outputLimbs p 216282079981964 26917) i < 2 ^ 64 := by
      unfold MEMORY_BYTES at hend; rcases ow with h1 | h2 <;> omega
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k 216282079981964 26917)
        (destination k (outputLimbs p 216282079981964 26917) i) 8 = true := by
      rcases ow with h1 | h2
      · simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, h1]; omega
      · simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, h2]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro h2 i hi
    obtain ⟨_, hend⟩ := address_bounds (j := i) (by omega) ow hi (by omega)
    have haddr : destination k (outputLimbs p 216282079981964 26917) i + 8 < 2 ^ 64 := by
      unfold MEMORY_BYTES at hend; rw [h2] at hend ⊢; omega
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k 216282079981964 26917)
        (destination k (outputLimbs p 216282079981964 26917) i + 8) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, h2]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private structure AtRow (k mo index : Nat) (input : Fin k → Word) (s : State) : Prop where
  pc : s.pc = if index < k then 0x1004 else 0x1028
  stride : s.getReg .x6 = word (8 * k)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (k * index))
  dst : s.getReg .x11 = word (destination k mo index)
  inLimb : s.getReg .x13 = word 1
  outLimb : s.getReg .x14 = word mo
  endPtr : s.getReg .x15 = word (destination k mo k)
  inputs : ∀ i : Fin k, s.getMem (word (source k i.val)) = input i
  outputs : ∀ i : Fin k, i.val < index → s.getMem (word (destination k mo i.val)) = input i
  outputHigh : mo = 2 → ∀ i : Fin k, i.val < index →
    s.getMem (word (destination k mo i.val + 8)) = (input i).sshiftRight 63

private def rowCost (mo : Nat) : Nat := if mo = 1 then 6 else 9

private theorem row_step {k mo index : Nat} {input : Fin k → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess k mo regions) (dims : k ≤ 56)
    (hmo : mo = 1 ∨ mo = 2) (hi : index < k) (row : AtRow k mo index input s) :
    ∃ next, GuardedRuns regions image s next (rowCost mo) (rowCost mo) ∧
      AtRow k mo (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  have pc : s.pc = 0x1004 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1008 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x100c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1010 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1014 := by change s3.pc + 4 = _; rw [at3]; rfl
  have srcWord : s.getReg .x10 + 8 = word (source k index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds (j := index) dims hmo hi (by omega)
  have hdest0 : destination k mo 0 ≤ destination k mo index := by unfold destination; omega
  have inMemEnd := (address_bounds (j := k) dims hmo hi (le_refl k)).2
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by rcases hmo with rfl | rfl <;> omega)
    unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; apply access_word (by rcases hmo with rfl | rfl <;> omega)
    unfold destination DIMENSION_INPUT_BASE; rcases hmo with rfl | rfl <;> omega
  have g1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have g2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 2 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.storeLow index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have g3 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 3 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl rfl
  have g4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 4 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have s4dst : s4.getReg .x11 = word (destination k mo index + 8) := by
    change s.getReg .x11 + word 8 = _
    rw [row.dst, ← BitVec.ofNat_add]
  rcases hmo with rfl | rfl
  · -- mo = 1: branch taken to 0x1024
    let s5 := s4.setPC 0x1024
    let next := execInstrBr s5 (.BNE .x11 .x15 (-32))
    have g5 : GuardedRuns regions image s4 s5 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s4 5 (.base (.BEQ .x14 .x13 16)) (by decide) at4 rfl) rfl
      change some (execInstrBr s4 (.BEQ .x14 .x13 16)) = some s5
      congr 1
      have cond : (s4.getReg .x14 == s4.getReg .x13) = true := by
        change (s.getReg .x14 == s.getReg .x13) = true
        rw [row.outLimb, row.inLimb]; rfl
      simp only [execInstrBr, cond]; rw [at4]; rfl
    have g6 : GuardedRuns regions image s5 next 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s5 9 (.base (.BNE .x11 .x15 (-32))) (by decide) rfl rfl) rfl rfl
    refine ⟨next, by simpa [rowCost] using ((((g1.thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6, ?_⟩
    have nextDst : s5.getReg .x11 = word (destination k 1 (index + 1)) := by
      change s4.getReg .x11 = _; rw [s4dst]; apply congrArg word; unfold destination; omega
    have nextEnd : s5.getReg .x15 = word (destination k 1 k) := row.endPtr
    have nextPC : next.pc = if index + 1 < k then 0x1004 else 0x1028 := by
      by_cases more : index + 1 < k
      · have inMemNext := (address_bounds (j := index + 1) dims (Or.inl rfl) hi (by omega)).2
        unfold MEMORY_BYTES at inMemNext inMemEnd
        have ne := encoded_ne (x := destination k 1 (index + 1)) (y := destination k 1 k)
          (by omega) (by omega) (by unfold destination; omega)
        have at5 : s5.pc = 0x1024 := rfl
        simp [next, execInstrBr, nextDst, nextEnd, ne, more, MachineState.setPC, at5, signExtend13]
      · have heq : index + 1 = k := by omega
        have at5 : s5.pc = 0x1024 := rfl
        simp [next, execInstrBr, nextDst, nextEnd, heq, MachineState.setPC, at5]
    have nextRegs (r : Reg) : next.getReg r = s5.getReg r := by dsimp [next, execInstrBr]; split <;> simp
    have nextMem (addr : Word) : next.getMem addr =
        if addr = word (destination k 1 index) then input ⟨index, hi⟩ else s.getMem addr := by
      have ab : next.getMem addr = s5.getMem addr := by dsimp [next, execInstrBr]; split <;> simp
      rw [ab]
      change (s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).getMem addr = _
      rw [readMem_writeMem, BitVec.add_zero, srcWord, row.dst, row.inputs ⟨index, hi⟩]
    refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by omega⟩
    · rw [nextRegs]; exact row.stride
    · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
      rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
    · rw [nextRegs]; exact nextDst
    · rw [nextRegs]; exact row.inLimb
    · rw [nextRegs]; exact row.outLimb
    · rw [nextRegs]; exact nextEnd
    · intro i
      have hsep := read_write_separate dims (Or.inl rfl) i.isLt hi (by decide : 0 < 1)
      simp only [Nat.mul_zero, Nat.add_zero] at hsep
      rw [nextMem, if_neg hsep, row.inputs]
    · intro i earlier
      rw [nextMem]
      by_cases same : i.val = index
      · subst index; rw [if_pos rfl]
      · have b1 := (address_bounds (j := i.val) dims (Or.inl rfl) hi (by omega)).2
        unfold MEMORY_BYTES at b1 inMemory
        have ne := encoded_ne (x := destination k 1 i.val) (y := destination k 1 index)
          (by omega) (by omega) (by unfold destination; omega)
        rw [if_neg ne, row.outputs i (by omega)]
  · -- mo = 2: fall through to sign-extend and store high limb
    let s5 := s4.setPC 0x1018
    let s6 := execInstrBr s5 (.SRAI .x7 .x7 63)
    let s7 := execInstrBr s6 (.SD .x11 .x7 0)
    let s8 := execInstrBr s7 (.ADDI .x11 .x11 8)
    let next := execInstrBr s8 (.BNE .x11 .x15 (-32))
    have at6 : s6.pc = 0x101c := rfl
    have at7 : s7.pc = 0x1020 := rfl
    have at8 : s8.pc = 0x1024 := rfl
    have highOK : accessValid (s6.getReg .x11) 8 = true := by
      change accessValid (s4.getReg .x11) 8 = true
      rw [s4dst]; apply access_word (by omega); unfold destination DIMENSION_INPUT_BASE; omega
    have g5 : GuardedRuns regions image s4 s5 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s4 5 (.base (.BEQ .x14 .x13 16)) (by decide) at4 rfl) rfl
      change some (execInstrBr s4 (.BEQ .x14 .x13 16)) = some s5
      congr 1
      have cond : (s4.getReg .x14 == s4.getReg .x13) = false := by
        change (s.getReg .x14 == s.getReg .x13) = false
        rw [row.outLimb, row.inLimb]; rfl
      simp only [execInstrBr, cond]; rw [at4]; rfl
    have g6 : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s5 6 (.base (.SRAI .x7 .x7 63)) (by decide) rfl rfl) rfl rfl
    have g7 : GuardedRuns regions image s6 s7 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s6 7 (.base (.SD .x11 .x7 0)) (by decide) at6 rfl)
      · change regions.permits image (s4.getReg .x11 + 0#64).toNat 8 true = true
        rw [BitVec.add_zero, s4dst]; exact access.storeHigh rfl index hi
      change (if accessValid (s6.getReg .x11 + 0#64) 8 then some s7 else none) = _
      rw [BitVec.add_zero, highOK]; rfl
    have g8 : GuardedRuns regions image s7 s8 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s7 8 (.base (.ADDI .x11 .x11 8)) (by decide) at7 rfl) rfl rfl
    have g9 : GuardedRuns regions image s8 next 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s8 9 (.base (.BNE .x11 .x15 (-32))) (by decide) at8 rfl) rfl rfl
    refine ⟨next, by simpa [rowCost] using (((((((g1.thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6).thenDo g7).thenDo g8).thenDo g9, ?_⟩
    have nextDst : s8.getReg .x11 = word (destination k 2 (index + 1)) := by
      change s4.getReg .x11 + word 8 = _
      rw [s4dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
    have nextEnd : s8.getReg .x15 = word (destination k 2 k) := row.endPtr
    have nextPC : next.pc = if index + 1 < k then 0x1004 else 0x1028 := by
      by_cases more : index + 1 < k
      · have inMemNext := (address_bounds (j := index + 1) dims (Or.inr rfl) hi (by omega)).2
        unfold MEMORY_BYTES at inMemNext inMemEnd
        have ne := encoded_ne (x := destination k 2 (index + 1)) (y := destination k 2 k)
          (by omega) (by omega) (by unfold destination; omega)
        simp [next, execInstrBr, nextDst, nextEnd, ne, more, MachineState.setPC, at8, signExtend13]
      · have heq : index + 1 = k := by omega
        simp [next, execInstrBr, nextDst, nextEnd, heq, MachineState.setPC, at8]
    have nextRegs (r : Reg) : next.getReg r = s8.getReg r := by dsimp [next, execInstrBr]; split <;> simp
    have nextMem (addr : Word) : next.getMem addr =
        if addr = word (destination k 2 index + 8) then (input ⟨index, hi⟩).sshiftRight 63
        else if addr = word (destination k 2 index) then input ⟨index, hi⟩ else s.getMem addr := by
      have ab : next.getMem addr = s8.getMem addr := by dsimp [next, execInstrBr]; split <;> simp
      rw [ab]
      change ((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).setMem
        (s4.getReg .x11 + 0#64) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem addr = _
      rw [readMem_writeMem, readMem_writeMem, BitVec.add_zero, BitVec.add_zero, srcWord, s4dst,
        row.dst, row.inputs ⟨index, hi⟩]
    have different (i : Fin k) (limb other : Nat) (hl : limb < 2) (ho : other < 2)
        (ne : i.val ≠ index ∨ limb ≠ other) :
        word (destination k 2 i.val + 8 * limb) ≠ word (destination k 2 index + 8 * other) := by
      have bound := (address_bounds (j := i.val) dims (Or.inr rfl) hi (by omega)).2
      unfold MEMORY_BYTES at bound inMemory
      apply encoded_ne (by omega) (by omega); unfold destination; omega
    refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [nextRegs]; exact row.stride
    · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
      rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
    · rw [nextRegs]; exact nextDst
    · rw [nextRegs]; exact row.inLimb
    · rw [nextRegs]; exact row.outLimb
    · rw [nextRegs]; exact nextEnd
    · intro i
      have h0 := read_write_separate dims (Or.inr rfl) i.isLt hi (by decide : 0 < 2)
      have h1 := read_write_separate dims (Or.inr rfl) i.isLt hi (by decide : 1 < 2)
      simp only [Nat.mul_zero, Nat.add_zero] at h0
      simp only [Nat.mul_one] at h1
      rw [nextMem, if_neg h1, if_neg h0, row.inputs]
    · intro i earlier
      have cross := different i 0 1 (by decide) (by decide) (Or.inr (by decide))
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at cross
      rw [nextMem, if_neg cross]
      by_cases same : i.val = index
      · subst index; rw [if_pos rfl]
      · have ne := different i 0 0 (by decide) (by decide) (Or.inl same)
        simp only [Nat.mul_zero, Nat.add_zero] at ne
        rw [if_neg ne, row.outputs i (by omega)]
    · intro _ i earlier
      rw [nextMem]
      by_cases same : i.val = index
      · subst index; rw [if_pos rfl]
      · have ne1 := different i 1 1 (by decide) (by decide) (Or.inl same)
        have ne0 := different i 1 0 (by decide) (by decide) (Or.inl same)
        simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at ne1 ne0
        rw [if_neg ne1, if_neg ne0, row.outputHigh rfl i (by omega)]

private theorem copy_rows {k mo : Nat} {input : Fin k → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess k mo regions) (dims : k ≤ 56)
    (hmo : mo = 1 ∨ mo = 2) (initial : AtRow k mo 0 input start) (m : Nat) (hm : m ≤ k) :
    ∃ finish, GuardedRuns regions image start finish (rowCost mo * m) (rowCost mo * m) ∧
      AtRow k mo m input finish := by
  induction m with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ m ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims hmo (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem decode_sign_extension (w : Word) :
    (w.toNat : Int) + (2 : Int) ^ 64 * (w.sshiftRight 63).toInt = w.toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp only [BitVec.toInt_eq_toNat_cond]
  have bound := w.isLt
  split <;> norm_num at * <;> omega

theorem run {p k W : Nat} (basis : Basis k) (pos : 0 < k) (hk : k ≤ p) (hp : p ≤ 56)
    (S : Nat) (enough : 9 * k + 4 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 216282079981964 26917)
      (some (dimensionRegions p k image S 216282079981964 26917))
    result.exit = .success ∧ riscvDimensionOutput p k 216282079981964 26917 result.state =
        (fun i : Fin k => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 9 * k + 4 := by
  let mo := outputLimbs p 216282079981964 26917
  let initial := riscvDimensionInitial p image basis S 216282079981964 26917
  let regions := dimensionRegions p k image S 216282079981964 26917
  have iw : inputLimbs p = 1 := inputWidth hp
  have ow : mo = 1 ∨ mo = 2 := outputWidth_cases hp
  have base : riscvDimensionOutputBase p k = destination k mo 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have endBase : riscvDimensionOutputBase p k + outputBytes p k 216282079981964 26917 = destination k mo k := by
    simp only [riscvDimensionOutputBase, inputBytes, outputBytes, iw, destination, mo]
    ring
  let start := execInstrBr initial (.SLLI .x6 .x12 3)
  have entry : GuardedRuns regions image initial start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image initial 0 (.base (.SLLI .x6 .x12 3)) (by decide) rfl rfl) rfl rfl
  have atZero : AtRow k mo 0 (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) start := by
    refine ⟨?_, ?_, rfl, congrArg word base, ?_, rfl, congrArg word endBase,
      Starter.initial_firstColumn image basis hk hp S,
      fun _ h => False.elim (by omega), fun _ _ h => False.elim (by omega)⟩
    · change (0x1000 : Word) + 4 = if 0 < k then 0x1004 else 0x1028; rw [if_pos pos]; rfl
    · change word k <<< 3 = _; exact stride_shift k
    · change word (inputLimbs p) = word 1; rw [iw]
  obtain ⟨finish, rows, copied⟩ := copy_rows (copyAccess hk hp S) (by omega) ow atZero k (le_refl k)
  have afterLoop : finish.pc = 0x1028 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x102c := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1030 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 10 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 11 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := ((entry.thenDo rows).thenDo setHalt).thenDo setStatus
  have rcLe : rowCost mo ≤ 9 := by unfold rowCost; split <;> omega
  have rckLe : rowCost mo * k ≤ 9 * k := Nat.mul_le_mul_right k rcLe
  have rckLe2 : rowCost (outputLimbs p 216282079981964 26917) * k ≤ 9 * k := rckLe
  have halted := steps.halt_success (fetch_of_code image s2 12 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (W - (rowCost mo * k + 4))
  dsimp only
  change (execute image W initial (some regions)).exit = .success ∧
    riscvDimensionOutput p k 216282079981964 26917 (execute image W initial (some regions)).state = _ ∧
    (execute image W initial (some regions)).cycles ≤ 9 * k + 4
  rw [show W = (1 + rowCost mo * k + 1 + 1) + (W - (rowCost mo * k + 4) + 1) by omega, halted]
  refine ⟨rfl, ?_, by dsimp; omega⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have bits : riscvDimensionEntryBits p ≤ 30 := entryBits_le hp
  have entryBound : (basis i ⟨0, pos⟩).natAbs < 2 ^ 30 :=
    entry.trans_le (Nat.pow_le_pow_right (by decide) bits)
  have integer : (BitVec.ofInt 64 (basis i ⟨0, pos⟩)).toInt = basis i ⟨0, pos⟩ := by
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  rcases ow with h1 | h2
  · simp only [riscvDimensionOutput, show outputLimbs p 216282079981964 26917 = 1 from h1, decodeSigned, Nat.mul_one, Nat.add_zero]
    have addr : riscvDimensionOutputBase p k + 8 * i.val = destination k 1 i.val := by
      have b1 : riscvDimensionOutputBase p k = destination k 1 0 := by simpa [mo, h1] using base
      rw [b1]; unfold destination; omega
    have out1 : finish.getMem (word (destination k 1 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      have := copied.outputs i i.isLt; simpa [mo, h1] using this
    have memS : s2.getMem (word (destination k 1 i.val)) = finish.getMem (word (destination k 1 i.val)) := rfl
    change (s2.getMem (word (riscvDimensionOutputBase p k + 8 * i.val))).toInt = _
    rw [addr, memS, out1, integer]
  · simp only [riscvDimensionOutput, show outputLimbs p 216282079981964 26917 = 2 from h2, decodeSigned, Nat.add_zero]
    have addrLow : riscvDimensionOutputBase p k + 8 * (i.val * 2) = destination k 2 i.val := by
      have b2 : riscvDimensionOutputBase p k = destination k 2 0 := by simpa [mo, h2] using base
      rw [b2]; unfold destination; omega
    have addrHigh : riscvDimensionOutputBase p k + 8 * (i.val * 2 + 1) = destination k 2 i.val + 8 := by
      have b2 : riscvDimensionOutputBase p k = destination k 2 0 := by simpa [mo, h2] using base
      rw [b2]; unfold destination; omega
    have outLow : finish.getMem (word (destination k 2 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      have := copied.outputs i i.isLt; simpa [mo, h2] using this
    have outHigh : finish.getMem (word (destination k 2 i.val + 8)) = (BitVec.ofInt 64 (basis i ⟨0, pos⟩)).sshiftRight 63 := by
      have := copied.outputHigh h2 i i.isLt; simpa [mo, h2] using this
    have memL : s2.getMem (word (destination k 2 i.val)) = finish.getMem (word (destination k 2 i.val)) := rfl
    have memH : s2.getMem (word (destination k 2 i.val + 8)) = finish.getMem (word (destination k 2 i.val + 8)) := rfl
    change ((s2.getMem (word (riscvDimensionOutputBase p k + 8 * (i.val * 2)))).toNat : Int) +
      (2 : Int) ^ 64 * (s2.getMem (word (riscvDimensionOutputBase p k + 8 * (i.val * 2 + 1)))).toInt = _
    rw [addrLow, addrHigh, memL, memH, outLow, outHigh, decode_sign_extension, integer]

end HermiteSVP.FirstColumnCopy
