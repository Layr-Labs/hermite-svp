import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Straight-line 7-instruction copy for cutoff `N = 2` (`W = 7, S = 2784`).
At `k = 1`, `24(a0)` and `8(a1)` both target the first word `0x200018` of scratch,
while output decoding reads only `0(a1) = 0x200010`. At `k = 2`, `8(a0)` and `24(a0)`
are `B[0,0]` and `B[1,0]`, written to `0(a1)` and `8(a1)`. -/
def image : Image := ⟨[
  0x00853383, -- ld   x7, 8(a0)
  0x01853403, -- ld   x8, 24(a0)
  0x0075b023, -- sd   x7, 0(a1)
  0x0085b423, -- sd   x8, 8(a1)
  0x00100293, -- addi t0, zero, 1
  0x00000513, -- addi a0, zero, 0
  0x00000073  -- ecall
], []⟩

private abbrev word := BitVec.ofNat 64

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem execute_unrolled2 {outBase fuel : Nat} (s : State) {regions : MemoryRegions}
    (enough : 7 ≤ fuel)
    (pc : s.pc = 0x1000)
    (regA0 : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (regA1 : s.getReg .x11 = word outBase)
    (outBound : outBase + 16 ≤ MEMORY_BYTES)
    (outAlign : outBase % 8 = 0)
    (perm0 : regions.permits image (DIMENSION_INPUT_BASE + 8) 8 false = true)
    (perm1 : regions.permits image (DIMENSION_INPUT_BASE + 24) 8 false = true)
    (perm2 : regions.permits image outBase 8 true = true)
    (perm3 : regions.permits image (outBase + 8) 8 true = true) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ addr : Word, result.state.getMem addr =
        if addr = word (outBase + 8) then s.getMem (word (DIMENSION_INPUT_BASE + 24))
        else if addr = word outBase then s.getMem (word (DIMENSION_INPUT_BASE + 8))
        else s.getMem addr) ∧
      result.cycles = 7 := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.LD .x8 .x10 24)
  let s3 := execInstrBr s2 (.SD .x11 .x7 0)
  let s4 := execInstrBr s3 (.SD .x11 .x8 8)
  let s5 := execInstrBr s4 (.ADDI .x5 .x0 1)
  let s6 := execInstrBr s5 (.ADDI .x10 .x0 0)

  have at1 : s1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1014 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x1018 := by change s5.pc + 4 = _; rw [at5]; rfl

  have addr0 : s.getReg .x10 + signExtend12 8 = word (DIMENSION_INPUT_BASE + 8) := by
    rw [regA0]; rfl
  have addr1 : s1.getReg .x10 + signExtend12 24 = word (DIMENSION_INPUT_BASE + 24) := by
    change s.getReg .x10 + signExtend12 24 = _
    rw [regA0]; rfl
  have addr2 : s2.getReg .x11 + signExtend12 0 = word outBase := by
    change s.getReg .x11 + 0#64 = _
    rw [BitVec.add_zero, regA1]
  have addr3 : s3.getReg .x11 + signExtend12 8 = word (outBase + 8) := by
    change s.getReg .x11 + word 8 = _
    rw [regA1, ← BitVec.ofNat_add]

  have toNat0 : (word (DIMENSION_INPUT_BASE + 8)).toNat = DIMENSION_INPUT_BASE + 8 := by decide
  have toNat1 : (word (DIMENSION_INPUT_BASE + 24)).toNat = DIMENSION_INPUT_BASE + 24 := by decide
  have toNat2 : (word outBase).toNat = outBase := by
    have h64 : outBase < 2 ^ 64 := by unfold MEMORY_BYTES at outBound; omega
    exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  have toNat3 : (word (outBase + 8)).toNat = outBase + 8 := by
    have h64 : outBase + 8 < 2 ^ 64 := by unfold MEMORY_BYTES at outBound; omega
    exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)

  have ok0 : accessValid (word (DIMENSION_INPUT_BASE + 8)) 8 = true := by decide
  have ok1 : accessValid (word (DIMENSION_INPUT_BASE + 24)) 8 = true := by decide
  have ok2 : accessValid (word outBase) 8 = true :=
    access_word (by omega) outAlign
  have ok3 : accessValid (word (outBase + 8)) 8 = true :=
    access_word outBound (by omega)

  have step0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 0 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 8).toNat 8 false = true
      rw [addr0, toNat0]; exact perm0
    change (if accessValid (s.getReg .x10 + signExtend12 8) 8 then some s1 else none) = _
    rw [addr0, ok0]; rfl
  have step1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.LD .x8 .x10 24)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x10 + signExtend12 24).toNat 8 false = true
      rw [addr1, toNat1]; exact perm1
    change (if accessValid (s1.getReg .x10 + signExtend12 24) 8 then some s2 else none) = _
    rw [addr1, ok1]; rfl
  have step2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.SD .x11 .x7 0)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + signExtend12 0).toNat 8 true = true
      rw [addr2, toNat2]; exact perm2
    change (if accessValid (s2.getReg .x11 + signExtend12 0) 8 then some s3 else none) = _
    rw [addr2, ok2]; rfl
  have step3 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.SD .x11 .x8 8)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + signExtend12 8).toNat 8 true = true
      rw [addr3, toNat3]; exact perm3
    change (if accessValid (s3.getReg .x11 + signExtend12 8) 8 then some s4 else none) = _
    rw [addr3, ok3]; rfl
  have step4 : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 4 (.base (.ADDI .x5 .x0 1)) (by decide) at4 rfl) rfl rfl
  have step5 : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 5 (.base (.ADDI .x10 .x0 0)) (by decide) at5 rfl) rfl rfl

  have steps := step0.thenDo step1 |>.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5
  have halted := steps.halt_success (fetch_of_code image s6 6 (.base .ECALL) (by decide) at6 rfl)
    rfl rfl (fuel - 7)
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + 1 + 1) + (fuel - 7 + 1) by omega, halted]
  refine ⟨rfl, ?_, rfl⟩
  intro addr
  change ((s.setMem (s2.getReg .x11 + signExtend12 0) (s.getMem (s.getReg .x10 + signExtend12 8))).setMem
    (s3.getReg .x11 + signExtend12 8) (s.getMem (s1.getReg .x10 + signExtend12 24))).getMem addr = _
  rw [readMem_writeMem, readMem_writeMem, addr0, addr1, addr2, addr3]

theorem run {p k W S a b : Nat} (basis : Basis k) (pos : 0 < k) (hk : k ≤ p) (hp : p ≤ 2)
    (ha : 0 < a) (hb : 0 < b) (hceil : a ≤ b * (2 ^ 28 - 1))
    (hS : 2784 ≤ S) (enough : 7 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p k image S a b))
    result.exit = .success ∧ riscvDimensionOutput p k a b result.state =
        (fun i : Fin k => basis i ⟨0, pos⟩) ∧ result.cycles = 7 := by
  let initial := riscvDimensionInitial p image basis S a b
  have iw : inputLimbs p = 1 := inputLimbs_eq_one (by omega)
  have ow : outputLimbs p a b = 1 := outputLimbs_eq_one (by omega) ha hb hceil
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · have hbase : riscvDimensionOutputBase p 1 = DIMENSION_INPUT_BASE + 16 := by
      simp [riscvDimensionOutputBase, inputBytes, iw]
    have hperm0 : (dimensionRegions p 1 image S a b).permits image (DIMENSION_INPUT_BASE + 8) 8 false = true := by
      simp [MemoryRegions.permits, dimensionRegions, regionContains, inputBytes, iw]
    have hperm1 : (dimensionRegions p 1 image S a b).permits image (DIMENSION_INPUT_BASE + 24) 8 false = true := by
      simp [MemoryRegions.permits, dimensionRegions, regionContains, riscvDimensionOutputBase,
        inputBytes, outputBytes, fixedSpaceBits, WORD_BITS, Image.byteSize, image, iw, ow]
      omega
    have hperm2 : (dimensionRegions p 1 image S a b).permits image (DIMENSION_INPUT_BASE + 16) 8 true = true := by
      simp [MemoryRegions.permits, dimensionRegions, regionContains, riscvDimensionOutputBase,
        inputBytes, outputBytes, iw, ow]
    have hperm3 : (dimensionRegions p 1 image S a b).permits image ((DIMENSION_INPUT_BASE + 16) + 8) 8 true = true := by
      simp [MemoryRegions.permits, dimensionRegions, regionContains, riscvDimensionOutputBase,
        inputBytes, outputBytes, fixedSpaceBits, WORD_BITS, Image.byteSize, image, iw, ow]
      omega
    obtain ⟨succeeded, mem, cycles⟩ := execute_unrolled2 (outBase := DIMENSION_INPUT_BASE + 16)
      initial enough rfl rfl (congrArg word hbase)
      (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega)
      (by unfold DIMENSION_INPUT_BASE; omega)
      hperm0 hperm1 hperm2 hperm3
    refine ⟨succeeded, ?_, cycles⟩
    funext i
    have hi : i = ⟨0, by decide⟩ := Subsingleton.elim _ _
    subst hi
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, hbase]
    have hmem := mem (word (DIMENSION_INPUT_BASE + 16))
    have hne : word (DIMENSION_INPUT_BASE + 16) ≠ word ((DIMENSION_INPUT_BASE + 16) + 8) := by decide
    simp only [hne, ↓reduceIte] at hmem
    have hin := Starter.initial_firstColumn image basis hk (by omega) S a b ⟨0, by decide⟩
    dsimp only at hin
    rw [show DIMENSION_INPUT_BASE + 8 * (1 + 1 * 0) = DIMENSION_INPUT_BASE + 8 by rfl] at hin
    rw [hmem, hin]
    exact toInt_ofInt_entry (by omega) input ⟨0, by decide⟩ ⟨0, pos⟩
  · have hbase : riscvDimensionOutputBase p 2 = DIMENSION_INPUT_BASE + 40 := by
      simp [riscvDimensionOutputBase, inputBytes, iw]
    have hperm0 : (dimensionRegions p 2 image S a b).permits image (DIMENSION_INPUT_BASE + 8) 8 false = true := by
      simp [MemoryRegions.permits, dimensionRegions, regionContains, inputBytes, iw]
    have hperm1 : (dimensionRegions p 2 image S a b).permits image (DIMENSION_INPUT_BASE + 24) 8 false = true := by
      simp [MemoryRegions.permits, dimensionRegions, regionContains, inputBytes, iw]
    have hperm2 : (dimensionRegions p 2 image S a b).permits image (DIMENSION_INPUT_BASE + 40) 8 true = true := by
      simp [MemoryRegions.permits, dimensionRegions, regionContains, riscvDimensionOutputBase,
        inputBytes, outputBytes, iw, ow]
    have hperm3 : (dimensionRegions p 2 image S a b).permits image ((DIMENSION_INPUT_BASE + 40) + 8) 8 true = true := by
      simp [MemoryRegions.permits, dimensionRegions, regionContains, riscvDimensionOutputBase,
        inputBytes, outputBytes, iw, ow]
    obtain ⟨succeeded, mem, cycles⟩ := execute_unrolled2 (outBase := DIMENSION_INPUT_BASE + 40)
      initial enough rfl rfl (congrArg word hbase)
      (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega)
      (by unfold DIMENSION_INPUT_BASE; omega)
      hperm0 hperm1 hperm2 hperm3
    refine ⟨succeeded, ?_, cycles⟩
    funext i
    fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, hbase]
      have hmem := mem (word (DIMENSION_INPUT_BASE + 40))
      have hne : word (DIMENSION_INPUT_BASE + 40) ≠ word ((DIMENSION_INPUT_BASE + 40) + 8) := by decide
      simp only [hne, ↓reduceIte] at hmem
      have hin := Starter.initial_firstColumn image basis hk (by omega) S a b ⟨0, by decide⟩
      dsimp only at hin
      rw [show DIMENSION_INPUT_BASE + 8 * (1 + 2 * 0) = DIMENSION_INPUT_BASE + 8 by rfl] at hin
      rw [hmem, hin]
      exact toInt_ofInt_entry (by omega) input ⟨0, by decide⟩ ⟨0, pos⟩
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, hbase]
      have hmem := mem (word ((DIMENSION_INPUT_BASE + 40) + 8))
      simp only [↓reduceIte] at hmem
      have hin := Starter.initial_firstColumn image basis hk (by omega) S a b ⟨1, by decide⟩
      dsimp only at hin
      rw [show DIMENSION_INPUT_BASE + 8 * (1 + 2 * 1) = DIMENSION_INPUT_BASE + 24 by rfl] at hin
      rw [hmem, hin]
      exact toInt_ofInt_entry (by omega) input ⟨1, by decide⟩ ⟨0, pos⟩

end HermiteSVP.FirstColumnCopy
