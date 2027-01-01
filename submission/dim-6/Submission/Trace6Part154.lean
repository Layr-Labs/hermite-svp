import Submission.DetAccum6
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block154 {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x20fc)
   (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
   (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 6))
   (dimstart : s.getReg .x12 = word 6)
   (scrstart : s.getReg .x15 = word (scratchBase6 p))
   (memstart : MemPreserved6 p basis S s)
   (hr0 : s.getReg .x0 = (0 : BitVec 64))
   (hr13 : s.getReg .x13 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))
   (hr14 : s.getReg .x14 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)))
   (hr19 : s.getReg .x19 = ((((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨4, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨5, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))))
   (hr20 : s.getReg .x20 = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))))
   (hr21 : s.getReg .x21 = ((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))))))
   (hr28 : s.getReg .x28 = (acc6Lo19 basis))
   (hr29 : s.getReg .x29 = (acc6Hi19 basis))
   (hm120 : s.getMem (word (scratchBase6 p + 120)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩))))) :
    ∃ finish, GuardedRuns regions image s finish 4 6 ∧ finish.pc = 0x210c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x19 = ((((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨4, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨5, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))) ∧ finish.getReg .x20 = ((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩))))) ∧ finish.getReg .x21 = (((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))))) ∧ finish.getReg .x28 = (acc6Lo19 basis) ∧ finish.getReg .x29 = (acc6Hi19 basis) := by
  let s0 := execInstrBr s ((.MUL .x20 .x13 .x20))
  have pc0 : s0.pc = 0x2100 := by change s.pc + 4 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = word 6 := by change s.getReg .x12 = _; exact dimstart
  have scr0 : s0.getReg .x15 = word (scratchBase6 p) := by change s.getReg .x15 = _; exact scrstart
  have mem0 : MemPreserved6 p basis S s0 := by exact memPreserved6_of_mem (s := s) (t := s0) (by rfl) memstart
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by change s.getReg .x0 = _; exact hr0
  have q0_14 : s0.getReg .x14 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by change s.getReg .x14 = _; exact hr14
  have q0_19 : s0.getReg .x19 = ((((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨4, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨5, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))) := by change s.getReg .x19 = _; exact hr19
  have q0_20 : s0.getReg .x20 = ((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩))))) := by
    change s.getReg .x13 * s.getReg .x20 = _
    rw [hr13, hr20]
  have q0_21 : s0.getReg .x21 = ((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))))) := by change s.getReg .x21 = _; exact hr21
  have q0_28 : s0.getReg .x28 = (acc6Lo19 basis) := by change s.getReg .x28 = _; exact hr28
  have q0_29 : s0.getReg .x29 = (acc6Hi19 basis) := by change s.getReg .x29 = _; exact hr29
  have m0_120 : s0.getMem (word (scratchBase6 p + 120)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getMem (word (scratchBase6 p + 120)) = _
    exact hm120
  have run0 : GuardedRuns regions image s s0 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1087 (.base (.MUL .x20 .x13 .x20)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.SUB .x21 .x21 .x20))
  have pc1 : s1.pc = 0x2104 := by change s0.pc + 4 = _; rw [pc0]; rfl
  have base1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = word 6 := by change s0.getReg .x12 = _; exact dim0
  have scr1 : s1.getReg .x15 = word (scratchBase6 p) := by change s0.getReg .x15 = _; exact scr0
  have mem1 : MemPreserved6 p basis S s1 := by exact memPreserved6_of_mem (s := s0) (t := s1) (by rfl) mem0
  have q1_0 : s1.getReg .x0 = (0 : BitVec 64) := by change s0.getReg .x0 = _; exact q0_0
  have q1_14 : s1.getReg .x14 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by change s0.getReg .x14 = _; exact q0_14
  have q1_19 : s1.getReg .x19 = ((((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨4, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨5, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))) := by change s0.getReg .x19 = _; exact q0_19
  have q1_21 : s1.getReg .x21 = (((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))))) := by
    change s0.getReg .x21 - s0.getReg .x20 = _
    rw [q0_21, q0_20]
  have q1_28 : s1.getReg .x28 = (acc6Lo19 basis) := by change s0.getReg .x28 = _; exact q0_28
  have q1_29 : s1.getReg .x29 = (acc6Hi19 basis) := by change s0.getReg .x29 = _; exact q0_29
  have m1_120 : s1.getMem (word (scratchBase6 p + 120)) = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s0.getMem (word (scratchBase6 p + 120)) = _
    exact m0_120
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 1088 (.base (.SUB .x21 .x21 .x20)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.LD .x20 .x15 (120)))
  have pc2 : s2.pc = 0x2108 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have base2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = word 6 := by change s1.getReg .x12 = _; exact dim1
  have scr2 : s2.getReg .x15 = word (scratchBase6 p) := by change s1.getReg .x15 = _; exact scr1
  have mem2 : MemPreserved6 p basis S s2 := by exact memPreserved6_of_mem (s := s1) (t := s2) (by rfl) mem1
  have q2_0 : s2.getReg .x0 = (0 : BitVec 64) := by change s1.getReg .x0 = _; exact q1_0
  have q2_14 : s2.getReg .x14 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by change s1.getReg .x14 = _; exact q1_14
  have q2_19 : s2.getReg .x19 = ((((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨4, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨5, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))) := by change s1.getReg .x19 = _; exact q1_19
  have q2_20 : s2.getReg .x20 = (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getMem (s1.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) = _
    rw [scr1]
    rw [scratchAddress6_word p 120 (by decide)]
    change s1.getMem (word (scratchBase6 p + 120)) = _
    exact m1_120
  have q2_21 : s2.getReg .x21 = (((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))))) := by change s1.getReg .x21 = _; exact q1_21
  have q2_28 : s2.getReg .x28 = (acc6Lo19 basis) := by change s1.getReg .x28 = _; exact q1_28
  have q2_29 : s2.getReg .x29 = (acc6Hi19 basis) := by change s1.getReg .x29 = _; exact q1_29
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1089 (.base (.LD .x20 .x15 (120))) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)).toNat 8 false = true
      rw [scr1]
      rw [scratchAddress6_word p 120 (by decide)]
      change regions.permits image (word (scratchBase6 p + 120)).toNat 8 false = true
      exact scratch.permit 120 (by decide) (by decide) false
    · change (if accessValid (s1.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) 8 then some s2 else none) = some s2
      rw [scr1]
      rw [scratchAddress6_word p 120 (by decide)]
      change (if accessValid (word (scratchBase6 p + 120)) 8 then some s2 else none) = some s2
      rw [scratch.valid 120 (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.MUL .x20 .x14 .x20))
  have pc3 : s3.pc = 0x210c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have base3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = word 6 := by change s2.getReg .x12 = _; exact dim2
  have scr3 : s3.getReg .x15 = word (scratchBase6 p) := by change s2.getReg .x15 = _; exact scr2
  have mem3 : MemPreserved6 p basis S s3 := by exact memPreserved6_of_mem (s := s2) (t := s3) (by rfl) mem2
  have q3_0 : s3.getReg .x0 = (0 : BitVec 64) := by change s2.getReg .x0 = _; exact q2_0
  have q3_19 : s3.getReg .x19 = ((((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨4, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨5, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨5, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨4, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))))) := by change s2.getReg .x19 = _; exact q2_19
  have q3_20 : s3.getReg .x20 = ((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩))))) := by
    change s2.getReg .x14 * s2.getReg .x20 = _
    rw [q2_14, q2_20]
  have q3_21 : s3.getReg .x21 = (((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨0, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨1, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨4, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨5, by decide⟩ ⟨0, by decide⟩)))))) := by change s2.getReg .x21 = _; exact q2_21
  have q3_28 : s3.getReg .x28 = (acc6Lo19 basis) := by change s2.getReg .x28 = _; exact q2_28
  have q3_29 : s3.getReg .x29 = (acc6Hi19 basis) := by change s2.getReg .x29 = _; exact q2_29
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 1090 (.base (.MUL .x20 .x14 .x20)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 6 := by exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 scr3 mem3 q3_0 q3_19 q3_20 q3_21 q3_28 q3_29
  exact ⟨finish, composed, pc3, base3, out3, dim3, scr3, mem3, q3_0, q3_19, q3_20, q3_21, q3_28, q3_29⟩

end HermiteSVP.RiscvChallenge
