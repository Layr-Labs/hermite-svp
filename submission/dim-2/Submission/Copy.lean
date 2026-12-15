import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Unrolled 8-instruction first-column copy for dim-2:
    copies `B[0,0]`, exits early if `k = a2 = a3 = 1`, else copies `B[1,0]`, then HALTs. -/
def image : Image := ⟨[
  0x00853383, -- 0: ld   x7, 8(a0)
  0x0075b023, -- 1: sd   x7, 0(a1)
  0x00d60663, -- 2: beq  a2, a3, +12 (to 5)
  0x01853383, -- 3: ld   x7, 24(a0)
  0x0075b423, -- 4: sd   x7, 8(a1)
  0x00100293, -- 5: addi t0, zero, 1
  0x00000513, -- 6: addi a0, zero, 0
  0x00000073  -- 7: ecall
], []⟩

private theorem checked_load (s : State) (rd rs : Reg) (offset : BitVec 12)
    (valid : accessValid (s.getReg rs + signExtend12 offset) 8 = true) :
    ordinaryStep s (.base (.LD rd rs offset)) = some (execInstrBr s (.LD rd rs offset)) := by
  change (if accessValid (s.getReg rs + signExtend12 offset) 8 then some _ else none) = _
  rw [valid]; rfl

private theorem checked_store (s : State) (rs rt : Reg) (offset : BitVec 12)
    (valid : accessValid (s.getReg rs + signExtend12 offset) 8 = true) :
    ordinaryStep s (.base (.SD rs rt offset)) = some (execInstrBr s (.SD rs rt offset)) := by
  change (if accessValid (s.getReg rs + signExtend12 offset) 8 then some _ else none) = _
  rw [valid]; rfl

theorem run_one {p : Nat} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (basis : Basis 1) (input : RiscvDimensionInput p basis) :
    let result := execute image 8 (riscvDimensionInitial p image basis 2816 322324057653 1738886)
      (some (dimensionRegions p 1 image 2816 322324057653 1738886))
    result.exit = .success ∧
      riscvDimensionOutput p 1 322324057653 1738886 result.state = (fun i => basis i 0) ∧
      result.cycles ≤ 8 := by
  generalize hInit : riscvDimensionInitial p image basis 2816 322324057653 1738886 = start
  let regions := dimensionRegions p 1 image 2816 322324057653 1738886
  have startPC : start.pc = 0x1000 := by rw [← hInit]; rfl
  have src : start.getReg .x10 = 0x200000 := by rw [← hInit]; rfl
  have dst : start.getReg .x11 = 0x200010 := by
    rw [← hInit]
    exact (show (riscvDimensionInitial p image basis 2816 322324057653 1738886).getReg .x11 =
      BitVec.ofNat 64 (riscvDimensionOutputBase p 1) from rfl).trans (by interval_cases p <;> rfl)
  have count : start.getReg .x12 = 1 := by rw [← hInit]; rfl
  have limbsReg : start.getReg .x13 = 1 := by
    rw [← hInit]
    exact (show (riscvDimensionInitial p image basis 2816 322324057653 1738886).getReg .x13 =
      BitVec.ofNat 64 (inputLimbs p) from rfl).trans (by interval_cases p <;> rfl)
  have m00 : start.getMem 0x200008 = BitVec.ofInt 64 (basis 0 0) := by
    rw [← hInit]
    exact Starter.initial_firstColumn image basis hp1 hp2 2816 (0 : Fin 1)
  have pLoad : regions.permits image (0x200008 : Word).toNat 8 false = true := by
    dsimp [regions]; interval_cases p <;> rfl
  have pStore : regions.permits image (0x200010 : Word).toNat 8 true = true := by
    dsimp [regions]; interval_cases p <;> rfl
  let s1 := execInstrBr start (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := s2.setPC 0x1014
  let s4 := execInstrBr s3 (.ADDI .x5 .x0 1)
  let finish := execInstrBr s4 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1004 := by change start.pc + 4 = _; rw [startPC]; rfl
  have at2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at4 : s4.pc = 0x1018 := rfl
  have at5 : finish.pc = 0x101c := rfl
  have r1 : GuardedRuns regions image start s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image start 0 (.base (.LD .x7 .x10 8)) (by decide) startPC rfl)
    · change regions.permits image (start.getReg .x10 + 8).toNat 8 false = true; rw [src]; exact pLoad
    · apply checked_load; change accessValid (start.getReg .x10 + 8) 8 = true; rw [src]; decide
  have r2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (start.getReg .x11 + 0).toNat 8 true = true; rw [dst]; exact pStore
    · apply checked_store; change accessValid (start.getReg .x11 + 0) 8 = true; rw [dst]; decide
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.BEQ .x12 .x13 12)) (by decide) at2 rfl) rfl
    change some (execInstrBr s2 (.BEQ .x12 .x13 12)) = some s3
    congr 1
    have cond : (s2.getReg .x12 == s2.getReg .x13) = true := by
      change (start.getReg .x12 == start.getReg .x13) = true; rw [count, limbsReg]; rfl
    simp only [execInstrBr, cond]; rw [at2]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 5 (.base (.ADDI .x5 .x0 1)) (by decide) rfl rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 finish 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 6 (.base (.ADDI .x10 .x0 0)) (by decide) at4 rfl) rfl rfl
  have full := (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
  have halted := full.halt_success (fetch_of_code image finish 7 (.base .ECALL) (by decide) at5 rfl) rfl rfl 2
  rw [show 5 + (2 + 1) = 8 by decide] at halted
  have mem0 : finish.getMem 0x200010 = BitVec.ofInt 64 (basis 0 0) := by
    change (start.setMem (start.getReg .x11 + 0) (start.getMem (start.getReg .x10 + 8))).getMem 0x200010 = _
    rw [dst, src]; simpa using m00
  have width : outputLimbs p 322324057653 1738886 = 1 := by interval_cases p <;> rfl
  have base : riscvDimensionOutputBase p 1 = 0x200010 := by interval_cases p <;> rfl
  have bits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  have entry := input.2 0 0
  rw [bits] at entry
  dsimp only
  rw [halted]
  refine ⟨rfl, ?_, by change 6 ≤ 8; decide⟩
  funext i
  fin_cases i
  simp only [riscvDimensionOutput, width, decodeSigned, Nat.zero_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero, base]
  change (finish.getMem (0x200010 : Word)).toInt = basis 0 0
  rw [mem0]
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

theorem run_two (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let result := execute image 8 (riscvDimensionInitial 2 image basis 2816 322324057653 1738886)
      (some (dimensionRegions 2 2 image 2816 322324057653 1738886))
    result.exit = .success ∧
      riscvDimensionOutput 2 2 322324057653 1738886 result.state = (fun i => basis i 0) ∧
      result.cycles ≤ 8 := by
  generalize hInit : riscvDimensionInitial 2 image basis 2816 322324057653 1738886 = start
  let regions := dimensionRegions 2 2 image 2816 322324057653 1738886
  have startPC : start.pc = 0x1000 := by rw [← hInit]; rfl
  have src : start.getReg .x10 = 0x200000 := by rw [← hInit]; rfl
  have dst : start.getReg .x11 = 0x200028 := by rw [← hInit]; rfl
  have count : start.getReg .x12 = 2 := by rw [← hInit]; rfl
  have limbsReg : start.getReg .x13 = 1 := by rw [← hInit]; rfl
  have m00 : start.getMem 0x200008 = BitVec.ofInt 64 (basis 0 0) := by
    rw [← hInit]
    exact Starter.initial_firstColumn image basis (by decide) (by decide) 2816 (0 : Fin 2)
  have m10 : start.getMem 0x200018 = BitVec.ofInt 64 (basis 1 0) := by
    rw [← hInit]
    exact Starter.initial_firstColumn image basis (by decide) (by decide) 2816 (1 : Fin 2)
  let s1 := execInstrBr start (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := s2.setPC 0x100c
  let s4 := execInstrBr s3 (.LD .x7 .x10 24)
  let s5 := execInstrBr s4 (.SD .x11 .x7 8)
  let s6 := execInstrBr s5 (.ADDI .x5 .x0 1)
  let finish := execInstrBr s6 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1004 := by change start.pc + 4 = _; rw [startPC]; rfl
  have at2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at4 : s4.pc = 0x1010 := rfl
  have at5 : s5.pc = 0x1014 := rfl
  have at6 : s6.pc = 0x1018 := rfl
  have at7 : finish.pc = 0x101c := rfl
  have r1 : GuardedRuns regions image start s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image start 0 (.base (.LD .x7 .x10 8)) (by decide) startPC rfl)
    · change regions.permits image (start.getReg .x10 + 8).toNat 8 false = true; rw [src]; rfl
    · apply checked_load; change accessValid (start.getReg .x10 + 8) 8 = true; rw [src]; decide
  have r2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (start.getReg .x11 + 0).toNat 8 true = true; rw [dst]; rfl
    · apply checked_store; change accessValid (start.getReg .x11 + 0) 8 = true; rw [dst]; decide
  have r3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.BEQ .x12 .x13 12)) (by decide) at2 rfl) rfl
    change some (execInstrBr s2 (.BEQ .x12 .x13 12)) = some s3
    congr 1
    have cond : (s2.getReg .x12 == s2.getReg .x13) = false := by
      change (start.getReg .x12 == start.getReg .x13) = false; rw [count, limbsReg]; rfl
    simp only [execInstrBr, cond]; rw [at2]; rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.LD .x7 .x10 24)) (by decide) rfl rfl)
    · change regions.permits image (start.getReg .x10 + 24).toNat 8 false = true; rw [src]; rfl
    · apply checked_load; change accessValid (start.getReg .x10 + 24) 8 = true; rw [src]; decide
  have r5 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.SD .x11 .x7 8)) (by decide) at4 rfl)
    · change regions.permits image (start.getReg .x11 + 8).toNat 8 true = true; rw [dst]; rfl
    · apply checked_store; change accessValid (start.getReg .x11 + 8) 8 = true; rw [dst]; decide
  have r6 : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 5 (.base (.ADDI .x5 .x0 1)) (by decide) at5 rfl) rfl rfl
  have r7 : GuardedRuns regions image s6 finish 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 6 (.base (.ADDI .x10 .x0 0)) (by decide) at6 rfl) rfl rfl
  have full := (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
  have halted := full.halt_success (fetch_of_code image finish 7 (.base .ECALL) (by decide) at7 rfl) rfl rfl 0
  rw [show 7 + (0 + 1) = 8 by decide] at halted
  have mem0 : finish.getMem 0x200028 = BitVec.ofInt 64 (basis 0 0) := by
    change ((start.setMem (start.getReg .x11 + 0) (start.getMem (start.getReg .x10 + 8))).setMem
      (start.getReg .x11 + 8) ((start.setMem (start.getReg .x11 + 0)
        (start.getMem (start.getReg .x10 + 8))).getMem (start.getReg .x10 + 24))).getMem 0x200028 = _
    rw [dst, src]
    simp [MachineState.getMem, MachineState.setMem]
    exact m00
  have mem1 : finish.getMem 0x200030 = BitVec.ofInt 64 (basis 1 0) := by
    change ((start.setMem (start.getReg .x11 + 0) (start.getMem (start.getReg .x10 + 8))).setMem
      (start.getReg .x11 + 8) ((start.setMem (start.getReg .x11 + 0)
        (start.getMem (start.getReg .x10 + 8))).getMem (start.getReg .x10 + 24))).getMem 0x200030 = _
    rw [dst, src]
    simp [MachineState.getMem, MachineState.setMem]
    exact m10
  have e0 := input.2 0 0
  have e1 := input.2 1 0
  have bits : riscvDimensionEntryBits 2 = 17 := rfl
  rw [bits] at e0 e1
  dsimp only
  rw [halted]
  refine ⟨rfl, ?_, by change 8 ≤ 8; decide⟩
  funext i
  fin_cases i
  · change (finish.getMem (0x200028 : Word)).toInt = basis 0 0
    rw [mem0]; apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  · change (finish.getMem (0x200030 : Word)).toInt = basis 1 0
    rw [mem1]; apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy
