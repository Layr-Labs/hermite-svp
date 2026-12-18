import Submission.Input

namespace HermiteSVP.FirstColumnCopy
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- At dimension one the second load and store both address the first
scratch word. Both loads precede either store. -/
def image : Image := ⟨[
  0x00853383, -- ld x7, 8(a0)
  0x01853403, -- ld x8, 24(a0)
  0x0075b023, -- sd x7, 0(a1)
  0x0085b423, -- sd x8, 8(a1)
  0x00100293, -- li t0, 1
  0x00000513, -- li a0, 0
  0x00000073  -- ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * row
private abbrev word := BitVec.ofNat 64

private theorem read_write (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem copy {p n : Nat} (s : State) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 2)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) :
    let result := execute image 7 s (some (dimensionRegions p n image 2784 185362385834 1000000))
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) =
        s.getMem (word (source n i.val))) ∧ result.cycles = 7 := by
  let regions := dimensionRegions p n image 2784 185362385834 1000000
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  have pc1 : s1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have step0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 0 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8#64).toNat 8 false = true
      rw [src]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + 8#64) 8 = true := by
        rw [src]
        decide
      change (if accessValid (s.getReg .x10 + 8#64) 8 then some s1 else none) = _
      rw [ok]; rfl
  let s2 := execInstrBr s1 (.LD .x8 .x10 24)
  have pc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have step1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.LD .x8 .x10 24)) (by decide) pc1 rfl)
    · change regions.permits image (s.getReg .x10 + 24#64).toNat 8 false = true
      rw [src]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + 24#64) 8 = true := by
        rw [src]
        decide
      change (if accessValid (s.getReg .x10 + 24#64) 8 then some s2 else none) = _
      rw [ok]; rfl
  let s3 := execInstrBr s2 (.SD .x11 .x7 0)
  have pc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have step2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.SD .x11 .x7 0)) (by decide) pc2 rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 0#64) 8 = true := by
        rw [dst]
        have h : n ≤ 2 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 0#64) 8 then some s3 else none) = _
      rw [ok]; rfl
  let s4 := execInstrBr s3 (.SD .x11 .x8 8)
  have pc4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have step3 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.SD .x11 .x8 8)) (by decide) pc3 rfl)
    · change regions.permits image (s.getReg .x11 + 8#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 8#64) 8 = true := by
        rw [dst]
        have h : n ≤ 2 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 8#64) 8 then some s4 else none) = _
      rw [ok]; rfl
  let s5 := execInstrBr s4 (.ADDI .x5 .x0 1)
  have pc5 : s5.pc = 0x1014 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have step4 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.ADDI .x5 .x0 1)) (by decide) pc4 rfl)
    · rfl
    · rfl
  let s6 := execInstrBr s5 (.ADDI .x10 .x0 0)
  have pc6 : s6.pc = 0x1018 := by change s5.pc + 4 = _; rw [pc5]; rfl
  have step5 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.ADDI .x10 .x0 0)) (by decide) pc5 rfl)
    · rfl
    · rfl
  have steps := step0.thenDo step1 |>.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5
  have halted := steps.halt_success (fetch_of_code image s6 6 (.base .ECALL) (by decide) pc6 rfl)
    rfl rfl 0
  dsimp only
  have done : execute image 7 s (some regions) =
      { exit := .success, state := s6, cycles := 7 } := halted
  unfold regions at done
  rw [done]
  refine ⟨rfl, ?_, rfl⟩
  intro i
  change ((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8#64))).setMem
    (s.getReg .x11 + 8#64) (s.getMem (s.getReg .x10 + 24#64))).getMem _ = _
  rw [read_write, read_write, src, dst]
  have h : n ≤ 2 := by omega
  interval_cases n <;> fin_cases i <;> rfl

theorem run {p n : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 2)
    (input : RiscvDimensionInput p basis) :
    let result := execute image 7 (riscvDimensionInitial p image basis 2784 185362385834 1000000)
      (some (dimensionRegions p n image 2784 185362385834 1000000))
    result.exit = .success ∧ riscvDimensionOutput p n 185362385834 1000000 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 7 := by
  let initial := riscvDimensionInitial p image basis 2784 185362385834 1000000
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  obtain ⟨succeeded, outputs, cycles⟩ := copy initial pos hn hp rfl rfl (congrArg word base)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have ow : outputLimbs p 185362385834 1000000 = 1 := by interval_cases p <;> decide
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, base]
  have eq := (outputs i).trans (Starter.initial_firstColumn image basis hn (by omega) 2784 i)
  refine (congrArg BitVec.toInt eq).trans ?_
  have entry := input.2 i ⟨0, pos⟩
  have bits : riscvDimensionEntryBits p = 17 := by
    have : 0 < p := by omega
    interval_cases p <;> rfl
  rw [bits] at entry
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy
