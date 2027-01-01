import Submission.DetAccum6
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block4 {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x1020)
   (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
   (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 6))
   (dimstart : s.getReg .x12 = word 6)
   (scrstart : s.getReg .x15 = word (scratchBase6 p))
   (memstart : MemPreserved6 p basis S s)
   (hr0 : s.getReg .x0 = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 3 3 ∧ finish.pc = 0x17ac ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) := by
  let s0 := execInstrBr s ((.JAL .x0 (1920)))
  have pc0 : s0.pc = 0x17a0 := by change s.pc + signExtend21 (1920) = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = word 6 := by change s.getReg .x12 = _; exact dimstart
  have scr0 : s0.getReg .x15 = word (scratchBase6 p) := by change s.getReg .x15 = _; exact scrstart
  have mem0 : MemPreserved6 p basis S s0 := by exact memPreserved6_of_mem (s := s) (t := s0) (by rfl) memstart
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by change s.getReg .x0 = _; exact hr0
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 8 (.base (.JAL .x0 (1920))) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.ADDI .x5 .x0 (6)))
  have pc1 : s1.pc = 0x17a4 := by change s0.pc + 4 = _; rw [pc0]; rfl
  have base1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = word 6 := by change s0.getReg .x12 = _; exact dim0
  have scr1 : s1.getReg .x15 = word (scratchBase6 p) := by change s0.getReg .x15 = _; exact scr0
  have mem1 : MemPreserved6 p basis S s1 := by exact memPreserved6_of_mem (s := s0) (t := s1) (by rfl) mem0
  have q1_0 : s1.getReg .x0 = (0 : BitVec 64) := by change s0.getReg .x0 = _; exact q0_0
  have q1_5 : s1.getReg .x5 = (word 6) := by rfl
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 488 (.base (.ADDI .x5 .x0 (6))) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.BEQ .x12 .x5 (8)))
  have pc2 : s2.pc = 0x17ac := by
    have h12 : s1.getReg .x12 = word 6 := dim1
    have h5 : s1.getReg .x5 = word 6 := q1_5
    simp [s2, execInstrBr, h12, h5, pc1, word]; rfl
  have base2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by dsimp [s2, execInstrBr]; split <;> simp [base1]
  have out2 : s2.getReg .x11 = word (riscvDimensionOutputBase p 6) := by dsimp [s2, execInstrBr]; split <;> simp [out1]
  have dim2 : s2.getReg .x12 = word 6 := by dsimp [s2, execInstrBr]; split <;> simp [dim1]
  have scr2 : s2.getReg .x15 = word (scratchBase6 p) := by dsimp [s2, execInstrBr]; split <;> simp [scr1]
  have mem2 : MemPreserved6 p basis S s2 := by
    apply memPreserved6_of_mem (s := s1) (t := s2) ?_ mem1
    dsimp [s2, execInstrBr]; split <;> rfl
  have q2_0 : s2.getReg .x0 = (0 : BitVec 64) := by dsimp [s2, execInstrBr]; split <;> simp [q1_0]
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 489 (.base (.BEQ .x12 .x5 (8))) (by decide) pc1 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s2 3 3 := by exact ((run0.thenDo run1).thenDo run2)
  generalize s2 = finish at composed pc2 base2 out2 dim2 scr2 mem2 q2_0
  exact ⟨finish, composed, pc2, base2, out2, dim2, scr2, mem2, q2_0⟩

end HermiteSVP.RiscvChallenge
