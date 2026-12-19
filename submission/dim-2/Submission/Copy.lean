import Submission.Input

namespace HermiteSVP.FastCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64

/-- Branchless 7-instruction RV64IM first-column copier for `dim-2`.
For `k = 2`, the two loads read `B[0,0]` (`0x200008`) and `B[1,0]` (`0x200018`) from input
and store them to `out[0]` (`0x200028`) and `out[1]` (`0x200030`) in output.
For `k = 1`, the second load and store both touch `0x200018`, which lies cleanly inside the
32-byte scratch region `[0x200018, 0x200038)` while leaving `out[0]` (`0x200010`) intact. -/
def image : Image := ⟨[
  0x00853383, -- ld   x7, 8(a0)
  0x0075b023, -- sd   x7, 0(a1)
  0x01853383, -- ld   x7, 24(a0)
  0x0075b423, -- sd   x7, 8(a1)
  0x00100293, -- addi x5, x0, 1
  0x00000513, -- addi x10, x0, 0
  0x00000073  -- ecall
], []⟩

abbrev gammaNum : Nat := 88369882802
abbrev gammaDen : Nat := 476743
abbrev spaceVal : Nat := 2784

private abbrev word := BitVec.ofNat 64

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem run_straight {p k : Nat} (basis : Basis k)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2)
    (hload0 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image
      (word 0x200008).toNat 8 false = true)
    (hstore0 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image
      (word (riscvDimensionOutputBase p k)).toNat 8 true = true)
    (hload1 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image
      (word 0x200018).toNat 8 false = true)
    (hstore1 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image
      (word (riscvDimensionOutputBase p k + 8)).toNat 8 true = true)
    (hacc0 : accessValid (word (riscvDimensionOutputBase p k)) 8 = true)
    (hacc1 : accessValid (word (riscvDimensionOutputBase p k + 8)) 8 = true) :
    let regions := dimensionRegions p k image spaceVal gammaNum gammaDen
    let s0 := riscvDimensionInitial p image basis spaceVal gammaNum gammaDen
    let s1 := execInstrBr s0 (.LD .x7 .x10 8)
    let s2 := execInstrBr s1 (.SD .x11 .x7 0)
    let s3 := execInstrBr s2 (.LD .x7 .x10 24)
    let s4 := execInstrBr s3 (.SD .x11 .x7 8)
    let s5 := execInstrBr s4 (.ADDI .x5 .x0 1)
    let s6 := execInstrBr s5 (.ADDI .x10 .x0 0)
    execute image 7 s0 (some regions) = { exit := .success, state := s6, cycles := 7 } := by
  intro regions s0 s1 s2 s3 s4 s5 s6
  have pc0 : s0.pc = 0x1000 := rfl
  have pc1 : s1.pc = 0x1004 := rfl
  have pc2 : s2.pc = 0x1008 := rfl
  have pc3 : s3.pc = 0x100c := rfl
  have pc4 : s4.pc = 0x1010 := rfl
  have pc5 : s5.pc = 0x1014 := rfl
  have pc6 : s6.pc = 0x1018 := rfl

  have a0_0 : s0.getReg .x10 + signExtend12 8 = word 0x200008 := by rfl
  have a1_1 : s1.getReg .x11 + signExtend12 0 = word (riscvDimensionOutputBase p k) := by
    change word (riscvDimensionOutputBase p k) + 0#64 = _
    rw [BitVec.add_zero]
  have a0_2 : s2.getReg .x10 + signExtend12 24 = word 0x200018 := by rfl
  have a1_3 : s3.getReg .x11 + signExtend12 8 = word (riscvDimensionOutputBase p k + 8) := by
    change word (riscvDimensionOutputBase p k) + word 8 = _
    rw [← BitVec.ofNat_add]

  have step0 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x7 .x10 8)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 8).toNat 8 false = true
      rw [a0_0]; exact hload0
    · change (if accessValid (s0.getReg .x10 + signExtend12 8) 8 then some s1 else none) = some s1
      rw [a0_0, show accessValid (word 0x200008) 8 = true by decide]; rfl

  have step1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.SD .x11 .x7 0)) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x11 + signExtend12 0).toNat 8 true = true
      rw [a1_1]; exact hstore0
    · change (if accessValid (s1.getReg .x11 + signExtend12 0) 8 then some s2 else none) = some s2
      rw [a1_1, hacc0]; rfl

  have step2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.LD .x7 .x10 24)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x10 + signExtend12 24).toNat 8 false = true
      rw [a0_2]; exact hload1
    · change (if accessValid (s2.getReg .x10 + signExtend12 24) 8 then some s3 else none) = some s3
      rw [a0_2, show accessValid (word 0x200018) 8 = true by decide]; rfl

  have step3 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.SD .x11 .x7 8)) (by decide) pc3 rfl)
    · change regions.permits image (s3.getReg .x11 + signExtend12 8).toNat 8 true = true
      rw [a1_3]; exact hstore1
    · change (if accessValid (s3.getReg .x11 + signExtend12 8) 8 then some s4 else none) = some s4
      rw [a1_3, hacc1]; rfl

  have step4 : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 4 (.base (.ADDI .x5 .x0 1)) (by decide) pc4 rfl) rfl rfl

  have step5 : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 5 (.base (.ADDI .x10 .x0 0)) (by decide) pc5 rfl) rfl rfl

  have run6 := step0.thenDo step1 |>.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5
  exact run6.halt_success (fetch_of_code image s6 6 (.base .ECALL) (by decide) pc6 rfl) rfl rfl 0

theorem run {p k : Nat} (basis : Basis k) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2)
    (input : RiscvDimensionInput p basis) :
    let result := execute image 7 (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen)
      (some (dimensionRegions p k image spaceVal gammaNum gammaDen))
    result.exit = .success ∧
      riscvDimensionOutput p k gammaNum gammaDen result.state =
        (fun i : Fin k => basis i ⟨0, hk⟩) ∧
      result.cycles = 7 := by
  have hload0 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image
      (word 0x200008).toNat 8 false = true := by
    interval_cases p <;> interval_cases k <;> decide
  have hstore0 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image
      (word (riscvDimensionOutputBase p k)).toNat 8 true = true := by
    interval_cases p <;> interval_cases k <;> decide
  have hload1 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image
      (word 0x200018).toNat 8 false = true := by
    interval_cases p <;> interval_cases k <;> decide
  have hstore1 : (dimensionRegions p k image spaceVal gammaNum gammaDen).permits image
      (word (riscvDimensionOutputBase p k + 8)).toNat 8 true = true := by
    interval_cases p <;> interval_cases k <;> decide
  have hacc0 : accessValid (word (riscvDimensionOutputBase p k)) 8 = true := by
    interval_cases p <;> interval_cases k <;> decide
  have hacc1 : accessValid (word (riscvDimensionOutputBase p k + 8)) 8 = true := by
    interval_cases p <;> interval_cases k <;> decide

  have hexec := run_straight basis hk hkp hp hload0 hstore0 hload1 hstore1 hacc0 hacc1
  dsimp only
  rw [hexec]
  refine ⟨rfl, ?_, rfl⟩
  have ow : outputLimbs p gammaNum gammaDen = 1 := by interval_cases p <;> decide
  have bits : riscvDimensionEntryBits p = 17 := by
    have : 0 < p := by omega
    interval_cases p <;> rfl
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  funext i
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
  have hbound : -(2 : Int) ^ 63 ≤ basis i ⟨0, hk⟩ ∧ basis i ⟨0, hk⟩ < (2 : Int) ^ 63 := by
    have h := input.2 i ⟨0, hk⟩
    rw [bits] at h
    omega
  have hcol := initial_firstColumn image basis hkp hp spaceVal gammaNum gammaDen i
  let s0 := riscvDimensionInitial p image basis spaceVal gammaNum gammaDen
  have mem_eq : (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr s0
      (.LD .x7 .x10 8)) (.SD .x11 .x7 0)) (.LD .x7 .x10 24)) (.SD .x11 .x7 8))
      (.ADDI .x5 .x0 1)) (.ADDI .x10 .x0 0)).getMem
      (word (riscvDimensionOutputBase p k + 8 * i.val)) =
      BitVec.ofInt 64 (basis i ⟨0, hk⟩) := by
    have hbase : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
      simp [riscvDimensionOutputBase, inputBytes, iw]
    change (((s0.setMem (word (riscvDimensionOutputBase p k) + 0#64) (s0.getMem (word 0x200008))).setMem
      (word (riscvDimensionOutputBase p k) + 8#64)
      ((s0.setMem (word (riscvDimensionOutputBase p k) + 0#64) (s0.getMem (word 0x200008))).getMem (word 0x200018)))).getMem
      (word (riscvDimensionOutputBase p k + 8 * i.val)) = _
    rw [BitVec.add_zero]
    have hi : i.val = 0 ∨ (i.val = 1 ∧ k = 2) := by omega
    rcases hi with hi0 | ⟨hi1, hk2⟩
    · have heq : word (riscvDimensionOutputBase p k + 8 * i.val) = word (riscvDimensionOutputBase p k) := by
        rw [hi0]; simp
      have hne : word (riscvDimensionOutputBase p k) ≠ word (riscvDimensionOutputBase p k) + 8#64 := by
        interval_cases p <;> interval_cases k <;> decide
      rw [heq, readMem_writeMem, if_neg hne, readMem_writeMem, if_pos rfl]
      simpa [hi0, DIMENSION_INPUT_BASE] using hcol
    · subst hk2
      have heq : word (riscvDimensionOutputBase p 2 + 8 * i.val) = word (riscvDimensionOutputBase p 2) + 8#64 := by
        rw [hi1]; change _ = word (riscvDimensionOutputBase p 2) + word 8; rw [← BitVec.ofNat_add]
      have hne_in : word 0x200018 ≠ word (riscvDimensionOutputBase p 2) := by
        interval_cases p <;> decide
      rw [heq, readMem_writeMem, if_pos rfl, readMem_writeMem, if_neg hne_in]
      simpa [hi1, DIMENSION_INPUT_BASE] using hcol
  rw [mem_eq]
  exact BitVec.toInt_ofInt_eq_self (by decide) hbound.1 hbound.2

end HermiteSVP.FastCopy
