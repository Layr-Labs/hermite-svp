import Submission.Input

namespace HermiteSVP.FirstColumnCopy
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 4096

/-- Load all slots before storing. The common allocation covers the extra words. -/
def image : Image := ⟨[
  0x00361313, -- .SLLI .x6 .x12 3
  0x00853883, -- .LD .x17 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853903, -- .LD .x18 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853983, -- .LD .x19 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853a03, -- .LD .x20 .x10 8
  0x0115b023, -- .SD .x11 .x17 0
  0x0125b423, -- .SD .x11 .x18 8
  0x0135b823, -- .SD .x11 .x19 16
  0x0145bc23, -- .SD .x11 .x20 24
  0x00100293, -- .ADDI .x5 .x0 1
  0x00000513, -- .ADDI .x10 .x0 0
  0x00000073 -- .ECALL
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * row
private abbrev word := BitVec.ofNat 64

private theorem read_write (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem copy {p n : Nat} (s : State) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 4)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (dim : s.getReg .x12 = word n) :
    let result := execute image 15 s (some (dimensionRegions p n image 3936 262142 1))
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) =
        s.getMem (word (source n i.val))) ∧ result.cycles = 15 := by
  let regions := dimensionRegions p n image 3936 262142 1
  let s1 := execInstrBr s (.SLLI .x6 .x12 3)
  have pc1 : s1.pc = 4100 := by change s.pc + 4 = _; rw [pc]; rfl
  have step0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 (.LD .x17 .x10 8)
  have pc2 : s2.pc = 4104 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have step1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.LD .x17 .x10 8)) (by decide) pc1 rfl)
    · change regions.permits image (s.getReg .x10 + 8#64).toNat 8 false = true
      rw [src]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + 8#64) 8 = true := by
        rw [src]
        have h : n ≤ 4 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + 8#64) 8 then some s2 else none) = _
      rw [ok]; rfl
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  have pc3 : s3.pc = 4108 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have step2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.ADD .x10 .x10 .x6)) (by decide) pc2 rfl)
    · rfl
    · rfl
  let s4 := execInstrBr s3 (.LD .x18 .x10 8)
  have pc4 : s4.pc = 4112 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have step3 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.LD .x18 .x10 8)) (by decide) pc3 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 4 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64) 8 then some s4 else none) = _
      rw [ok]; rfl
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  have pc5 : s5.pc = 4116 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have step4 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.ADD .x10 .x10 .x6)) (by decide) pc4 rfl)
    · rfl
    · rfl
  let s6 := execInstrBr s5 (.LD .x19 .x10 8)
  have pc6 : s6.pc = 4120 := by change s5.pc + 4 = _; rw [pc5]; rfl
  have step5 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.LD .x19 .x10 8)) (by decide) pc5 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 4 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s6 else none) = _
      rw [ok]; rfl
  let s7 := execInstrBr s6 (.ADD .x10 .x10 .x6)
  have pc7 : s7.pc = 4124 := by change s6.pc + 4 = _; rw [pc6]; rfl
  have step6 : GuardedRuns regions image s6 s7 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.ADD .x10 .x10 .x6)) (by decide) pc6 rfl)
    · rfl
    · rfl
  let s8 := execInstrBr s7 (.LD .x20 .x10 8)
  have pc8 : s8.pc = 4128 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have step7 : GuardedRuns regions image s7 s8 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s7 7 (.base (.LD .x20 .x10 8)) (by decide) pc7 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 4 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s8 else none) = _
      rw [ok]; rfl
  let s9 := execInstrBr s8 (.SD .x11 .x17 0)
  have pc9 : s9.pc = 4132 := by change s8.pc + 4 = _; rw [pc8]; rfl
  have step8 : GuardedRuns regions image s8 s9 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s8 8 (.base (.SD .x11 .x17 0)) (by decide) pc8 rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 0#64) 8 = true := by
        rw [dst]
        have h : n ≤ 4 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 0#64) 8 then some s9 else none) = _
      rw [ok]; rfl
  let s10 := execInstrBr s9 (.SD .x11 .x18 8)
  have pc10 : s10.pc = 4136 := by change s9.pc + 4 = _; rw [pc9]; rfl
  have step9 : GuardedRuns regions image s9 s10 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s9 9 (.base (.SD .x11 .x18 8)) (by decide) pc9 rfl)
    · change regions.permits image (s.getReg .x11 + 8#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 8#64) 8 = true := by
        rw [dst]
        have h : n ≤ 4 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 8#64) 8 then some s10 else none) = _
      rw [ok]; rfl
  let s11 := execInstrBr s10 (.SD .x11 .x19 16)
  have pc11 : s11.pc = 4140 := by change s10.pc + 4 = _; rw [pc10]; rfl
  have step10 : GuardedRuns regions image s10 s11 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s10 10 (.base (.SD .x11 .x19 16)) (by decide) pc10 rfl)
    · change regions.permits image (s.getReg .x11 + 16#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 16#64) 8 = true := by
        rw [dst]
        have h : n ≤ 4 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 16#64) 8 then some s11 else none) = _
      rw [ok]; rfl
  let s12 := execInstrBr s11 (.SD .x11 .x20 24)
  have pc12 : s12.pc = 4144 := by change s11.pc + 4 = _; rw [pc11]; rfl
  have step11 : GuardedRuns regions image s11 s12 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s11 11 (.base (.SD .x11 .x20 24)) (by decide) pc11 rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 24#64) 8 = true := by
        rw [dst]
        have h : n ≤ 4 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 24#64) 8 then some s12 else none) = _
      rw [ok]; rfl
  let s13 := execInstrBr s12 (.ADDI .x5 .x0 1)
  have pc13 : s13.pc = 4148 := by change s12.pc + 4 = _; rw [pc12]; rfl
  have step12 : GuardedRuns regions image s12 s13 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s12 12 (.base (.ADDI .x5 .x0 1)) (by decide) pc12 rfl)
    · rfl
    · rfl
  let s14 := execInstrBr s13 (.ADDI .x10 .x0 0)
  have pc14 : s14.pc = 4152 := by change s13.pc + 4 = _; rw [pc13]; rfl
  have step13 : GuardedRuns regions image s13 s14 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s13 13 (.base (.ADDI .x10 .x0 0)) (by decide) pc13 rfl)
    · rfl
    · rfl
  have steps := step0.thenDo step1 |>.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5 |>.thenDo step6 |>.thenDo step7 |>.thenDo step8 |>.thenDo step9 |>.thenDo step10 |>.thenDo step11 |>.thenDo step12 |>.thenDo step13
  have halted := steps.halt_success (fetch_of_code image s14 14 (.base .ECALL) (by decide) pc14 rfl)
    rfl rfl 0
  have done : execute image 15 s (some regions) =
      { exit := .success, state := s14, cycles := 15 } := halted
  unfold regions at done
  dsimp only
  rw [done]
  refine ⟨rfl, ?_, rfl⟩
  intro i
  change ((((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8#64))).setMem (s.getReg .x11 + 8#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 16#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 24#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).getMem (word (destination n i.val)) = _
  rw [src, dst, dim]
  simp only [read_write]
  have h : n ≤ 4 := by omega
  interval_cases n <;> fin_cases i <;> rfl

theorem run {p n : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 4)
    (input : RiscvDimensionInput p basis) :
    let result := execute image 15 (riscvDimensionInitial p image basis 3936 262142 1)
      (some (dimensionRegions p n image 3936 262142 1))
    result.exit = .success ∧ riscvDimensionOutput p n 262142 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 15 := by
  let initial := riscvDimensionInitial p image basis 3936 262142 1
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  obtain ⟨succeeded, outputs, cycles⟩ := copy initial pos hn hp rfl rfl (congrArg word base) rfl
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have ow : outputLimbs p 262142 1 = 1 := by interval_cases p <;> decide
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, base]
  have eq := (outputs i).trans (Starter.initial_firstColumn image basis hn (by omega) 3936 i)
  refine (congrArg BitVec.toInt eq).trans ?_
  have entry := input.2 i ⟨0, pos⟩
  have bits : riscvDimensionEntryBits p = 17 := by
    have : 0 < p := by omega
    interval_cases p <;> rfl
  rw [bits] at entry
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy
