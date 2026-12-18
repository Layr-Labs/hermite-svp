import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 MidDim

/-- 11-instruction `a5`-sentinel `1 -> 2` limb sign-extending first-column copy. -/
def image : Image := ⟨[
  0x00361313, -- 0 (0x1000): slli x6, a2, 3
  0x00853383, -- 1 (0x1004): ld   x7, 8(a0)
  0x0075b023, -- 2 (0x1008): sd   x7, 0(a1)
  0x43f3d413, -- 3 (0x100c): srai x8, x7, 63
  0x0085b423, -- 4 (0x1010): sd   x8, 8(a1)
  0x00650533, -- 5 (0x1014): add  a0, a0, x6
  0x01058593, -- 6 (0x1018): addi a1, a1, 16
  0xfef594e3, -- 7 (0x101c): bne  a1, a5, -24
  0x00100293, -- 8 (0x1020): addi t0, zero, 1
  0x00000513, -- 9 (0x1024): addi a0, zero, 0
  0x00000073  -- 10(0x1028): ecall
], []⟩

private def source (k row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + k * row)
private def destLo (k row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 16 * row
private def destHi (k row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 16 * row + 8
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {k i j : Nat} (dims : k ≤ 160) (hi : i < k) (hj : j < k) :
    source k i + 8 ≤ destLo k j ∧ destHi k j + 8 ≤ destLo k k ∧ destLo k k < MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < k by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destLo destHi DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destLo_aligned (k row : Nat) : destLo k row % 8 = 0 := by
  unfold destLo DIMENSION_INPUT_BASE; omega

private theorem destHi_aligned (k row : Nat) : destHi k row % 8 = 0 := by
  unfold destHi DIMENSION_INPUT_BASE; omega

private structure CopyAccess (k : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < k, regions.permits image (word (source k i)).toNat 8 false = true
  storeLo : ∀ i < k, regions.permits image (word (destLo k i)).toNat 8 true = true
  storeHi : ∀ i < k, regions.permits image (word (destHi k i)).toNat 8 true = true

private theorem copyAccess {p k a b : Nat} (hk : k ≤ p) (hp : p ≤ 160)
    (hb : 0 < b) (hlo : b * (2 ^ 36 - 1) < a) (hhi : a ≤ b * (2 ^ 60 - 1)) (S : Nat) :
    CopyAccess k (dimensionRegions p k image S a b) := by
  constructor
  · intro i hi
    have hp0 : 0 < p := by omega
    have iw : inputLimbs p = 1 := inputLimbs_eq_one hp0 hp
    obtain ⟨hsep, hhi_end, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source k i < 2 ^ 64 := by unfold destLo destHi MEMORY_BYTES at *; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) (source k i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < k by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have hp0 : 0 < p := by omega
    have iw : inputLimbs p = 1 := inputLimbs_eq_one hp0 hp
    have ow : outputLimbs p a b = 2 := outputLimbs_eq_two hp0 hp hb hlo hhi
    obtain ⟨_, hhi_end, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destLo k i < 2 ^ 64 := by unfold destLo destHi MEMORY_BYTES at *; omega
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k a b)
        (destLo k i) 8 = true := by
      simp [regionContains, destLo, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have hp0 : 0 < p := by omega
    have iw : inputLimbs p = 1 := inputLimbs_eq_one hp0 hp
    have ow : outputLimbs p a b = 2 := outputLimbs_eq_two hp0 hp hb hlo hhi
    obtain ⟨_, hhi_end, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destHi k i < 2 ^ 64 := by unfold destLo destHi MEMORY_BYTES at *; omega
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k a b)
        (destHi k i) 8 = true := by
      simp [regionContains, destHi, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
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

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (k : Nat) : word k <<< 3 = word (8 * k) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word k * word 8 = word (8 * k)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private structure AtRow (k index : Nat) (input : Fin k → Word) (s : State) : Prop where
  pc : s.pc = if index < k then 0x1004 else 0x1020
  stride : s.getReg .x6 = word (8 * k)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (k * index))
  dst : s.getReg .x11 = word (destLo k index)
  sentinel : s.getReg .x15 = word (destLo k k)
  inputs : ∀ i : Fin k, s.getMem (word (source k i.val)) = input i
  outputsLo : ∀ i : Fin k, i.val < index → s.getMem (word (destLo k i.val)) = input i
  outputsHi : ∀ i : Fin k, i.val < index → s.getMem (word (destHi k i.val)) = (input i).sshiftRight 63

private theorem row_step {k index : Nat} {input : Fin k → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess k regions) (dims : k ≤ 160)
    (hi : index < k) (row : AtRow k index input s) :
    ∃ next, GuardedRuns regions image s next 7 7 ∧ AtRow k (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.SRAI .x8 .x7 63)
  let s4 := execInstrBr s3 (.SD .x11 .x8 8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let s6 := execInstrBr s5 (.ADDI .x11 .x11 16)
  let next := execInstrBr s6 (.BNE .x11 .x15 (-24))

  have pc : s.pc = 0x1004 := row.pc.trans (ite_eq_left hi)
  have at1 : s1.pc = 0x1008 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x100c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1010 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1014 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1018 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x101c := by change s5.pc + 4 = _; rw [at5]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source k index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dstHiWord : s.getReg .x11 + 8 = word (destHi k index) := by
    rw [row.dst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; rfl

  obtain ⟨separate, hiBound, endBound⟩ := address_bounds dims hi hi
  have hloMem : destLo k index + 8 ≤ MEMORY_BYTES := by unfold destLo destHi at *; omega
  have hhiMem : destHi k index + 8 ≤ MEMORY_BYTES := by omega

  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeLoOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word hloMem (destLo_aligned _ _)
  have storeHiOK : accessValid (s3.getReg .x11 + 8) 8 = true := by
    change accessValid (s.getReg .x11 + 8) 8 = true
    rw [dstHiWord]; exact access_word hhiMem (destHi_aligned _ _)

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have storeLo : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 2 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.storeLo index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeLoOK]; rfl
  have shiftSign : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 3 (.base (.SRAI .x8 .x7 63)) (by decide) at2 rfl) rfl rfl
  have storeHi : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 4 (.base (.SD .x11 .x8 8)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + 8).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 8).toNat 8 true = true
      rw [dstHiWord]; exact access.storeHi index hi
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [storeHiOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 5 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 6 (.base (.ADDI .x11 .x11 16)) (by decide) at5 rfl) rfl rfl
  have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 7 (.base (.BNE .x11 .x15 (-24))) (by decide) at6 rfl) rfl rfl

  refine ⟨next, load.thenDo storeLo |>.thenDo shiftSign |>.thenDo storeHi
    |>.thenDo advanceSrc |>.thenDo advanceDst |>.thenDo branch, ?_⟩

  have nextDst : s6.getReg .x11 = word (destLo k (index + 1)) := by
    change s.getReg .x11 + word 16 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destLo; omega
  have sent6 : s6.getReg .x15 = word (destLo k k) := row.sentinel

  have nextPC : next.pc = if index + 1 < k then 0x1004 else 0x1020 := by
    by_cases more : index + 1 < k
    · have hlt_end : destLo k k < 2 ^ 64 := by unfold MEMORY_BYTES at endBound; exact endBound
      have hlt_cur : destLo k (index + 1) < 2 ^ 64 := by
        have : destLo k (index + 1) < destLo k k := by unfold destLo; omega
        omega
      have ne := encoded_ne hlt_cur hlt_end (by unfold destLo; omega)
      simp [next, execInstrBr, nextDst, sent6, ne, more, MachineState.setPC, at6, signExtend13]
    · have done : index + 1 = k := by omega
      simp [next, execInstrBr, nextDst, sent6, done, MachineState.setPC, at6]

  have nextRegs (r : Reg) : next.getReg r = s6.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp

  have nextMem (a : Word) :
      next.getMem a =
        if a = word (destHi k index) then (input ⟨index, hi⟩).sshiftRight 63
        else if a = word (destLo k index) then input ⟨index, hi⟩
        else s.getMem a := by
    have afterBranch : next.getMem a = s6.getMem a := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [afterBranch]
    change ((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 8) ((s.getMem (s.getReg .x10 + 8)).sshiftRight 63)).getMem a = _
    rw [readMem_writeMem, readMem_writeMem, BitVec.add_zero, srcWord, dstHiWord, row.dst,
      row.inputs ⟨index, hi⟩]

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; exact nextDst
  · rw [nextRegs]; exact sent6
  · intro i
    obtain ⟨hsep_i, _, hend_i⟩ := address_bounds dims i.isLt hi
    unfold MEMORY_BYTES at hend_i endBound
    have h1 : word (source k i.val) ≠ word (destHi k index) :=
      encoded_ne (by unfold destLo destHi at *; omega) (by unfold destLo destHi at *; omega)
        (by unfold destLo destHi at *; omega)
    have h2 : word (source k i.val) ≠ word (destLo k index) :=
      encoded_ne (by unfold destLo destHi at *; omega) (by unfold destLo destHi at *; omega)
        (by unfold destLo destHi at *; omega)
    rw [nextMem, ite_eq_right h1, ite_eq_right h2, row.inputs]
  · intro i earlier
    obtain ⟨_, hhi_i, hend_i⟩ := address_bounds dims i.isLt hi
    unfold MEMORY_BYTES at hend_i endBound
    have hne_hi : word (destLo k i.val) ≠ word (destHi k index) :=
      encoded_ne (by unfold destLo destHi at *; omega) (by unfold destLo destHi at *; omega)
        (by unfold destLo destHi; omega)
    rw [nextMem, ite_eq_right hne_hi]
    by_cases same : i.val = index
    · subst same; rw [ite_eq_left rfl]
    · have hne_lo : word (destLo k i.val) ≠ word (destLo k index) :=
        encoded_ne (by unfold destLo destHi at *; omega) (by unfold destLo destHi at *; omega)
          (by unfold destLo; omega)
      rw [ite_eq_right hne_lo, row.outputsLo i (by omega)]
  · intro i earlier
    obtain ⟨_, hhi_i, hend_i⟩ := address_bounds dims i.isLt hi
    unfold MEMORY_BYTES at hend_i endBound
    by_cases same : i.val = index
    · subst same; rw [nextMem, ite_eq_left rfl]
    · have hne_hi : word (destHi k i.val) ≠ word (destHi k index) :=
        encoded_ne (by unfold destLo destHi at *; omega) (by unfold destLo destHi at *; omega)
          (by unfold destHi; omega)
      have hne_lo : word (destHi k i.val) ≠ word (destLo k index) :=
        encoded_ne (by unfold destLo destHi at *; omega) (by unfold destLo destHi at *; omega)
          (by unfold destLo destHi; omega)
      rw [nextMem, ite_eq_right hne_hi, ite_eq_right hne_lo, row.outputsHi i (by omega)]

private theorem copy_rows {k : Nat} {input : Fin k → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess k regions) (dims : k ≤ 160)
    (initial : AtRow k 0 input start) (m : Nat) (hm : m ≤ k) :
    ∃ finish, GuardedRuns regions image start finish (7 * m) (7 * m) ∧ AtRow k m input finish := by
  induction m with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ m ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {k fuel : Nat} (s : State) (input : Fin k → Word)
    {regions : MemoryRegions} (access : CopyAccess k regions) (pos : 0 < k) (dims : k ≤ 160)
    (enough : 7 * k + 4 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destLo k 0)) (count : s.getReg .x12 = word k)
    (sentinel : s.getReg .x15 = word (destLo k k))
    (inputs : ∀ i : Fin k, s.getMem (word (source k i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin k, result.state.getMem (word (destLo k i.val)) = input i) ∧
      (∀ i : Fin k, result.state.getMem (word (destHi k i.val)) = (input i).sshiftRight 63) ∧
      result.cycles = 7 * k + 4 := by
  let start := execInstrBr s (.SLLI .x6 .x12 3)
  have entry : GuardedRuns regions image s start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have atZero : AtRow k 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega)⟩
    · change s.pc + 4 = if 0 < k then _ else _; rw [pc, ite_eq_left pos]; rfl
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destLo] using dst
    · exact sentinel
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero k (le_refl k)
  have afterLoop : finish.pc = 0x1020 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1024 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1028 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 8 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 9 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := entry.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 10 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (7 * k + 4))
  dsimp only
  rw [show fuel = (1 + 7 * k + 1 + 1) + (fuel - (7 * k + 4) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputsLo i i.isLt, fun i => copied.outputsHi i i.isLt, by dsimp; omega⟩

/-- Symbolic layout validity for all `1 <= k <= p <= n <= 160`. -/
theorem layoutValid {p k n S a b : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hpn : p ≤ n) (hn : n ≤ 160)
    (hb : 0 < b) (hlo : b * (2 ^ 36 - 1) < a) (hhi : a ≤ b * (2 ^ 60 - 1))
    (hS : 2112 + 8 * (44 + 8 * (1 + n * n) + 16 * n) ≤ S)
    (hS_max : S ≤ 4000000) :
    DimensionLayoutValid p k image S a b := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le hk0 hkp
  have hp160 : p ≤ 160 := hpn.trans hn
  have hkn : k ≤ n := hkp.trans hpn
  have hk2 : k * k ≤ n * n := Nat.mul_le_mul hkn hkn
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp0 hp160
  have ow : outputLimbs p a b = 2 := outputLimbs_eq_two hp0 hp160 hb hlo hhi
  have hbytes : image.byteSize = 44 := rfl
  have hdb : Riscv.dataBase image = 2 ^ 64 := by decide
  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
    inputBytes outputBytes WORD_BITS DIMENSION_INPUT_BASE Riscv.MAX_PROGRAM_BYTES
  dsimp only
  rw [iw, ow, hbytes, hdb]
  omega

/-- Symbolic deterministic execution for all `1 <= k <= p <= 160`. -/
theorem run {p k W S a b : Nat} (basis : Basis k) (pos : 0 < k) (hkp : k ≤ p) (hp : p ≤ 160)
    (hb : 0 < b) (hlo : b * (2 ^ 36 - 1) < a) (hhi : a ≤ b * (2 ^ 60 - 1))
    (enough : 7 * k + 4 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p k image S a b))
    result.exit = .success ∧ riscvDimensionOutput p k a b result.state =
        (fun i : Fin k => basis i ⟨0, pos⟩) ∧ result.cycles = 7 * k + 4 := by
  let initial := riscvDimensionInitial p image basis S a b
  have hp0 : 0 < p := Nat.lt_of_lt_of_le pos hkp
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp0 hp
  have ow : outputLimbs p a b = 2 := outputLimbs_eq_two hp0 hp hb hlo hhi
  have base : riscvDimensionOutputBase p k = destLo k 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destLo]
  have sent : (dimensionRegions p k image S a b).scratch.1 = destLo k k := by
    simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow, destLo]; omega
  obtain ⟨succeeded, outLo, outHi, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩))
    (copyAccess hkp hp hb hlo hhi S) pos (by omega) enough
    rfl rfl (congrArg word base) rfl (congrArg word sent)
    (MidDim.initial_firstColumn image basis hkp hp S)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  simp only [riscvDimensionOutput, ow]
  have addr0 : riscvDimensionOutputBase p k + 8 * (i.val * 2 + 0) = destLo k i.val := by
    rw [base]; unfold destLo; omega
  have addr1 : riscvDimensionOutputBase p k + 8 * (i.val * 2 + 1) = destHi k i.val := by
    rw [base]; unfold destLo destHi; omega
  have entry := input.2 i ⟨0, pos⟩
  obtain ⟨_, bhi⟩ := entryBits_bounds hp0 hp
  have hpow : (basis i ⟨0, pos⟩).natAbs < 2 ^ 56 :=
    entry.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) bhi)
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 56 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hpow
  have h56_63 : (2 : Int) ^ 56 ≤ (2 ^ 63 : Int) := by decide
  have hx_lo : -(2 ^ 63 : Int) ≤ basis i ⟨0, pos⟩ := by
    have := (abs_lt.mp habs).1; linarith
  have hx_hi : basis i ⟨0, pos⟩ < (2 ^ 63 : Int) := by
    have := (abs_lt.mp habs).2; linarith
  apply decodeSigned_two_srai hx_lo hx_hi
  · rw [addr0]; exact outLo i
  · rw [addr1]; exact outHi i

end HermiteSVP.FirstColumnCopy
