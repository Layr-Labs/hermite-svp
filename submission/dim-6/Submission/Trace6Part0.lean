import Submission.DetAccum6
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block0 {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x1000)
   (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
   (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 6))
   (dimstart : s.getReg .x12 = word 6)
   (scrstart : s.getReg .x15 = word (scratchBase6 p))
   (memstart : MemPreserved6 p basis S s)
   (hr0 : s.getReg .x0 = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 2 2 ∧ finish.pc = 0x1008 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) := by
  let s0 := execInstrBr s ((.ADDI .x5 .x0 (5)))
  have pc0 : s0.pc = 0x1004 := by change s.pc + 4 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = word 6 := by change s.getReg .x12 = _; exact dimstart
  have scr0 : s0.getReg .x15 = word (scratchBase6 p) := by change s.getReg .x15 = _; exact scrstart
  have mem0 : MemPreserved6 p basis S s0 := by exact memPreserved6_of_mem (s := s) (t := s0) (by rfl) memstart
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by change s.getReg .x0 = _; exact hr0
  have q0_5 : s0.getReg .x5 = (word 5) := by rfl
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 0 (.base (.ADDI .x5 .x0 (5))) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.BEQ .x12 .x5 (684)))
  have pc1 : s1.pc = 0x1008 := by
    simp [s1, execInstrBr, dim0, q0_5, pc0, word]; rfl
  have base1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by dsimp [s1, execInstrBr]; split <;> simp [base0]
  have out1 : s1.getReg .x11 = word (riscvDimensionOutputBase p 6) := by dsimp [s1, execInstrBr]; split <;> simp [out0]
  have dim1 : s1.getReg .x12 = word 6 := by dsimp [s1, execInstrBr]; split <;> simp [dim0]
  have scr1 : s1.getReg .x15 = word (scratchBase6 p) := by dsimp [s1, execInstrBr]; split <;> simp [scr0]
  have mem1 : MemPreserved6 p basis S s1 := by
    apply memPreserved6_of_mem (s := s0) (t := s1) ?_ mem0
    dsimp [s1, execInstrBr]; split <;> rfl
  have q1_0 : s1.getReg .x0 = (0 : BitVec 64) := by dsimp [s1, execInstrBr]; split <;> simp [q0_0]
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 1 (.base (.BEQ .x12 .x5 (684))) (by decide) pc0 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s1 2 2 := by exact (run0.thenDo run1)
  generalize s1 = finish at composed pc1 base1 out1 dim1 scr1 mem1 q1_0
  exact ⟨finish, composed, pc1, base1, out1, dim1, scr1, mem1, q1_0⟩

end HermiteSVP.RiscvChallenge
